module

public import MinorDecomp.Mso.WramBuildTree
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM tree-automaton evaluation, witness recovery, and witness decoding

This file implements the deterministic linear-time Word-RAM routines that run a fixed
deterministic bottom-up tree automaton `A : DTA (Fin σ × (Fin nv → Bool))` on the array-encoded
binary tree produced by `WramBuildTree`:

1. **Bottom-up reachability DP (`dpNode`, `dpBottomUp`)**: computes a Boolean reachability table
   `dpS[(nT + 1) * Q]` (with sentinel row `nT` holding `{A.init}`) along the reverse of a
   parent-before-child ordering `tOrder`, matching `DTA.dpReach` in time `O(2^nv · Q² · nT)`.
2. **Accepting state search (`findAccept`)**: scans `q ∈ [0, Q)` at the root `u = 0` for a
   reachable accepting state in time `O(Q)`.
3. **Top-down witness recovery (`recoverNode`, `recoverTopDown`)**: walks `tOrder` forward from the
   root to pick a valid bitmask `val[u] < 2^nv` and child target states `target[l], target[r]`,
   satisfying the hypotheses of `DTA.topDown_sound` in time `O(2^nv · Q² · nT)`.
4. **Witness decoding (`decodeOneSet`, `decodeSets`)**: extracts the `nV` vertex sets and `nE` edge
   sets from `val` via `vertNode` and `edgeNode` into `encodeWitness vLists eLists` at `outAddr`,
   matching `IsWitnessLists` in time `O((nV + 1)(n + 1) + (nE + 1)(m + 1))`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Mso

/-! ## 1. Flattened DTA transition and acceptance tables -/

theorem length_flatMap_const {α β : Type*} (xs : List α) (f : α → List β) (L : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = L) :
    (xs.flatMap f).length = xs.length * L := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf x (List.mem_cons_self ..), ih (fun y hy => hf y (List.mem_cons_of_mem x hy)),
      Nat.add_mul, Nat.one_mul]
    wr_omega

theorem getElem_flatMap_const {α β : Type*} (xs : List α) (f : α → List β) (L : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = L) {i j : ℕ} (hi : i < xs.length) (hj : j < L) :
    (xs.flatMap f)[i * L + j]'(by
      rw [length_flatMap_const xs f L hf]
      have h1 : (i + 1) * L ≤ xs.length * L := Nat.mul_le_mul_right L hi
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega) =
      (f (xs[i]'hi))[j]'(by rw [hf _ (List.getElem_mem hi)]; exact hj) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    have hfx : (f x).length = L := hf x (List.mem_cons_self ..)
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by wr_omega)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hidx : (i' + 1) * L + j = L + (i' * L + j) := by rw [Nat.add_mul, Nat.one_mul]; wr_omega
      rw [List.getElem_append_right (by rw [hfx, hidx]; wr_omega)]
      have hsub : (i' + 1) * L + j - (f x).length = i' * L + j := by rw [hfx, hidx]; wr_omega
      simp only [hsub]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem x hy)) (by simp at hi; wr_omega)

/-- Flattened transition table of a DTA over `Fin σ × (Fin nv → Bool)`.
Entry `((a * 2^nv + v) * Q + ql) * Q + qr` stores `(A.delta (a, decodeBits nv v) ql qr).1`. -/
def deltaTableList {σ nv : ℕ} (A : DTA (Fin σ × (Fin nv → Bool))) : List ℕ :=
  (List.finRange σ).flatMap fun a =>
    (List.finRange (2 ^ nv)).flatMap fun v =>
      (List.finRange A.numStates).flatMap fun ql =>
        (List.finRange A.numStates).map fun qr =>
          (A.delta (a, decodeBits nv v) ql qr).1

/-- Flattened acceptance table of `A`: entry `q` is `1` if `A.accept q`, else `0`. -/
def acceptTableList {σ nv : ℕ} (A : DTA (Fin σ × (Fin nv → Bool))) : List ℕ :=
  (List.finRange A.numStates).map fun q => if A.accept q then 1 else 0

theorem length_deltaTableList {σ nv : ℕ} (A : DTA (Fin σ × (Fin nv → Bool))) :
    (deltaTableList A).length = σ * (2 ^ nv * A.numStates * A.numStates) := by
  unfold deltaTableList
  rw [length_flatMap_const _ _ (2 ^ nv * (A.numStates * A.numStates)) (fun a _ => by
    rw [length_flatMap_const _ _ (A.numStates * A.numStates) (fun v _ => by
      rw [length_flatMap_const _ _ A.numStates (fun ql _ => by simp)]
      simp)]
    simp)]
  simp only [List.length_finRange, Nat.mul_assoc]

theorem deltaTableList_lt {σ nv : ℕ} (A : DTA (Fin σ × (Fin nv → Bool))) :
    ∀ x ∈ deltaTableList A, x < A.numStates := by
  intro x hx
  simp only [deltaTableList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx
  obtain ⟨_, _, _, _, rfl⟩ := hx
  exact (A.delta ..).2

theorem getElem_deltaTableList {σ nv : ℕ} (A : DTA (Fin σ × (Fin nv → Bool)))
    (a : Fin σ) (v : Fin (2 ^ nv)) (ql qr : Fin A.numStates) :
    (deltaTableList A)[a.1 * (2 ^ nv * A.numStates * A.numStates) +
        ((v.1 * A.numStates + ql.1) * A.numStates + qr.1)]'(by
      rw [length_deltaTableList]
      have h1 : (v.1 * A.numStates + ql.1) * A.numStates + qr.1 <
          2 ^ nv * A.numStates * A.numStates := by
        have hv1 : v.1 * A.numStates + ql.1 + 1 ≤ 2 ^ nv * A.numStates := by
          have := Nat.mul_le_mul_right A.numStates (show v.1 + 1 ≤ 2 ^ nv by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
        have hv2 := Nat.mul_le_mul_right A.numStates hv1
        rw [Nat.add_mul, Nat.one_mul] at hv2; wr_omega
      have ha1 := Nat.mul_le_mul_right (2 ^ nv * A.numStates * A.numStates) (show a.1 + 1 ≤ σ by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at ha1; wr_omega) =
      (A.delta (a, decodeBits nv v) ql qr).1 := by
  have hL1 : ∀ x ∈ List.finRange σ,
      ((List.finRange (2 ^ nv)).flatMap fun v' =>
        (List.finRange A.numStates).flatMap fun ql' =>
          (List.finRange A.numStates).map fun qr' => (A.delta (x, decodeBits nv v') ql' qr').1).length =
      2 ^ nv * A.numStates * A.numStates := fun _ _ => by
    rw [length_flatMap_const _ _ (A.numStates * A.numStates) (fun _ _ => by
      rw [length_flatMap_const _ _ A.numStates (fun _ _ => by simp)]; simp)]
    simp [Nat.mul_assoc]
  have hL2 : ∀ v' ∈ List.finRange (2 ^ nv),
      ((List.finRange A.numStates).flatMap fun ql' =>
        (List.finRange A.numStates).map fun qr' => (A.delta (a, decodeBits nv v') ql' qr').1).length =
      A.numStates * A.numStates := fun _ _ => by
    rw [length_flatMap_const _ _ A.numStates (fun _ _ => by simp)]; simp
  have hL3 : ∀ ql' ∈ List.finRange A.numStates,
      ((List.finRange A.numStates).map fun qr' => (A.delta (a, decodeBits nv v) ql' qr').1).length = A.numStates :=
    fun _ _ => by simp
  have hj1 : (v.1 * A.numStates + ql.1) * A.numStates + qr.1 < 2 ^ nv * A.numStates * A.numStates := by
    have hv1 : v.1 * A.numStates + ql.1 + 1 ≤ 2 ^ nv * A.numStates := by
      have := Nat.mul_le_mul_right A.numStates (show v.1 + 1 ≤ 2 ^ nv by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hv2 := Nat.mul_le_mul_right A.numStates hv1
    rw [Nat.add_mul, Nat.one_mul] at hv2; wr_omega
  have hj2 : ql.1 * A.numStates + qr.1 < A.numStates * A.numStates := by
    have := Nat.mul_le_mul_right A.numStates (show ql.1 + 1 ≤ A.numStates by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
  generalize_proofs hpf
  simp only [deltaTableList] at hpf ⊢
  rw [getElem_flatMap_const (List.finRange σ) _ (2 ^ nv * A.numStates * A.numStates) hL1 (by simp) hj1]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]
  have heq_idx : (v.1 * A.numStates + ql.1) * A.numStates + qr.1 =
      v.1 * (A.numStates * A.numStates) + (ql.1 * A.numStates + qr.1) := by ring
  simp only [heq_idx]
  rw [getElem_flatMap_const (List.finRange (2 ^ nv)) _ (A.numStates * A.numStates) hL2 (by simp) hj2]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]
  rw [getElem_flatMap_const (List.finRange A.numStates) _ A.numStates hL3 (by simp) qr.2]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, List.getElem_map]

theorem getElem_deltaTableList_flat {σ nv : ℕ} (A : DTA (Fin σ × (Fin nv → Bool)))
    (a : Fin σ) {idx : ℕ} (hidx : idx < 2 ^ nv * A.numStates * A.numStates) :
    have hQ : 0 < A.numStates := Fin.pos A.init
    have hqr : idx % A.numStates < A.numStates := Nat.mod_lt _ hQ
    have hql : (idx / A.numStates) % A.numStates < A.numStates := Nat.mod_lt _ hQ
    have hv : (idx / A.numStates) / A.numStates < 2 ^ nv := by
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, ← Nat.mul_assoc])
    (deltaTableList A)[a.1 * (2 ^ nv * A.numStates * A.numStates) + idx]'(by
      rw [length_deltaTableList]
      have ha1 := Nat.mul_le_mul_right (2 ^ nv * A.numStates * A.numStates) (show a.1 + 1 ≤ σ by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at ha1; wr_omega) =
      (A.delta (a, decodeBits nv ⟨(idx / A.numStates) / A.numStates, hv⟩)
        ⟨(idx / A.numStates) % A.numStates, hql⟩ ⟨idx % A.numStates, hqr⟩).1 := by
  intro hQ hqr hql hv
  have hdecomp : (((idx / A.numStates) / A.numStates) * A.numStates +
      (idx / A.numStates) % A.numStates) * A.numStates + idx % A.numStates = idx := by
    have h1 := Nat.div_add_mod (idx / A.numStates) A.numStates
    have h2 := Nat.div_add_mod idx A.numStates
    rw [Nat.mul_comm ((idx / A.numStates) / A.numStates), h1, Nat.mul_comm (idx / A.numStates), h2]
  have h := getElem_deltaTableList A a ⟨(idx / A.numStates) / A.numStates, hv⟩
    ⟨(idx / A.numStates) % A.numStates, hql⟩ ⟨idx % A.numStates, hqr⟩
  simpa only [hdecomp] using h

theorem length_acceptTableList {σ nv : ℕ} (A : DTA (Fin σ × (Fin nv → Bool))) :
    (acceptTableList A).length = A.numStates := by
  simp [acceptTableList]

theorem getElem_acceptTableList {σ nv : ℕ} (A : DTA (Fin σ × (Fin nv → Bool)))
    (q : Fin A.numStates) :
    (acceptTableList A)[q.1]'(by rw [length_acceptTableList]; exact q.2) =
      if A.accept q then 1 else 0 := by
  simp [acceptTableList]

/-! ## 2. Bottom-up DP (`dpNode` and `dpBottomUp`) -/

/-- Pure single-step update of `dpS` for index `idx ∈ [0, total)` at node `u`. -/
def dpNodeStep (Q baseD baseL baseR baseU : ℕ) (deltaTbl dpS : List ℕ) (idx : ℕ) : List ℕ :=
  let qr := idx % Q
  let t := idx / Q
  let ql := t % Q
  if 0 < dpS.getD (baseL + ql) 0 ∧ 0 < dpS.getD (baseR + qr) 0 then
    let q := deltaTbl.getD (baseD + idx) 0
    dpS.set (baseU + q) 1
  else dpS

/-- Pure fold of `dpNodeStep` for `0 .. n - 1`. -/
def dpNodeFold (Q baseD baseL baseR baseU : ℕ) (deltaTbl dpS : List ℕ) : ℕ → List ℕ
  | 0 => dpS
  | n + 1 => dpNodeStep Q baseD baseL baseR baseU deltaTbl
      (dpNodeFold Q baseD baseL baseR baseU deltaTbl dpS n) n

theorem dpNodeFold_length (Q baseD baseL baseR baseU : ℕ) (deltaTbl dpS : List ℕ) (n : ℕ) :
    (dpNodeFold Q baseD baseL baseR baseU deltaTbl dpS n).length = dpS.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold dpNodeFold dpNodeStep
    dsimp only
    split_ifs <;> simp [ih]

theorem dpNodeFold_outside (Q baseD baseL baseR baseU : ℕ) (deltaTbl dpS : List ℕ) (n : ℕ)
    (hdt : ∀ i < n, deltaTbl.getD (baseD + i) 0 < Q) {pos : ℕ}
    (hout : pos < baseU ∨ baseU + Q ≤ pos) :
    (dpNodeFold Q baseD baseL baseR baseU deltaTbl dpS n).getD pos 0 = dpS.getD pos 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold dpNodeFold dpNodeStep
    dsimp only
    have hq := hdt n (by wr_omega)
    have ih' := ih (fun i hi => hdt i (by wr_omega))
    split_ifs
    · have hne : baseU + deltaTbl.getD (baseD + n) 0 ≠ pos := by wr_omega
      by_cases hlt : pos < dpS.length
      · have hlen := dpNodeFold_length Q baseD baseL baseR baseU deltaTbl dpS n
        rw [List.getD_eq_getElem _ _ (by simp [hlen, hlt]), List.getElem_set_ne hne,
          ← List.getD_eq_getElem _ _ (by wr_omega), ih']
      · have hlen := dpNodeFold_length Q baseD baseL baseR baseU deltaTbl dpS n
        rw [List.getD_eq_default _ _ (by simp [hlen]; wr_omega),
          List.getD_eq_default _ _ (by wr_omega)]
    · exact ih'

theorem dpNodeFold_inside_iff (Q baseD baseL baseR baseU : ℕ) (deltaTbl dpS : List ℕ) (n : ℕ)
    (hdt : ∀ i < n, deltaTbl.getD (baseD + i) 0 < Q)
    (hlen : baseU + Q ≤ dpS.length)
    (hdisjL : baseL + Q ≤ baseU ∨ baseU + Q ≤ baseL)
    (hdisjR : baseR + Q ≤ baseU ∨ baseU + Q ≤ baseR)
    {q : ℕ} (hq : q < Q) :
    0 < (dpNodeFold Q baseD baseL baseR baseU deltaTbl dpS n).getD (baseU + q) 0 ↔
      0 < dpS.getD (baseU + q) 0 ∨
      ∃ idx < n, 0 < dpS.getD (baseL + (idx / Q) % Q) 0 ∧
        0 < dpS.getD (baseR + idx % Q) 0 ∧
        deltaTbl.getD (baseD + idx) 0 = q := by
  induction n with
  | zero => simp [dpNodeFold]
  | succ n ih =>
    unfold dpNodeFold dpNodeStep
    dsimp only
    have hQ : 0 < Q := by wr_omega
    have hcur_len := dpNodeFold_length Q baseD baseL baseR baseU deltaTbl dpS n
    have hdt' : ∀ i < n, deltaTbl.getD (baseD + i) 0 < Q := fun i hi => hdt i (by wr_omega)
    have hL_eq : (dpNodeFold Q baseD baseL baseR baseU deltaTbl dpS n).getD
        (baseL + (n / Q) % Q) 0 = dpS.getD (baseL + (n / Q) % Q) 0 := by
      have : (n / Q) % Q < Q := Nat.mod_lt _ hQ
      exact dpNodeFold_outside Q baseD baseL baseR baseU deltaTbl dpS n hdt' (by wr_omega)
    have hR_eq : (dpNodeFold Q baseD baseL baseR baseU deltaTbl dpS n).getD
        (baseR + n % Q) 0 = dpS.getD (baseR + n % Q) 0 := by
      have : n % Q < Q := Nat.mod_lt _ hQ
      exact dpNodeFold_outside Q baseD baseL baseR baseU deltaTbl dpS n hdt' (by wr_omega)
    rw [hL_eq, hR_eq]
    have hih := ih hdt'
    split_ifs with hcond
    · by_cases heq : deltaTbl.getD (baseD + n) 0 = q
      · have hpos : baseU + q < (dpNodeFold Q baseD baseL baseR baseU deltaTbl dpS n).length := by
          wr_omega
        rw [heq, List.getD_eq_getElem _ _ (by simp [hpos]), List.getElem_set_self]
        exact ⟨fun _ => Or.inr ⟨n, by wr_omega, hcond.1, hcond.2, heq⟩, fun _ => by wr_omega⟩
      · have hne : baseU + deltaTbl.getD (baseD + n) 0 ≠ baseU + q := by wr_omega
        have hpos : baseU + q < (dpNodeFold Q baseD baseL baseR baseU deltaTbl dpS n).length := by
          wr_omega
        rw [List.getD_eq_getElem _ _ (by simp [hpos]), List.getElem_set_ne hne,
          ← List.getD_eq_getElem _ _ hpos, hih]
        constructor
        · rintro (h0 | ⟨idx, hidx, h1, h2, h3⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨idx, by wr_omega, h1, h2, h3⟩
        · rintro (h0 | ⟨idx, hidx, h1, h2, h3⟩)
          · exact Or.inl h0
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
            · exact Or.inr ⟨idx, hlt, h1, h2, h3⟩
            · exact absurd h3 heq
    · rw [hih]
      constructor
      · rintro (h0 | ⟨idx, hidx, h1, h2, h3⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨idx, by wr_omega, h1, h2, h3⟩
      · rintro (h0 | ⟨idx, hidx, h1, h2, h3⟩)
        · exact Or.inl h0
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
          · exact Or.inr ⟨idx, hlt, h1, h2, h3⟩
          · exact absurd ⟨h1, h2⟩ hcond

/-- Word-RAM procedure executing one bottom-up DP step at node `u` with label `a` and children
`l, r` (each `≤ nT`, where `nT` is the empty-child sentinel). -/
wram_def dpNode (total, Q, a, l, r, u, deltaTbl, dpS) {
  baseD := a * total
  baseL := l * Q
  baseR := r * Q
  baseU := u * Q
  for idx in 0 .. total {
    qr := idx % Q
    t := idx / Q
    ql := t % Q
    dl := mem[dpS + (baseL + ql)]
    if 0 < dl {
      dr := mem[dpS + (baseR + qr)]
      if 0 < dr {
        q := mem[deltaTbl + (baseD + idx)]
        mem[dpS + (baseU + q)] := 1
      }
    }
  }
  return 0
}

structure DpNodeInput where
  a : ℕ
  l : ℕ
  r : ℕ
  u : ℕ
  deltaTbl : List ℕ
  dpS : List ℕ

def dpNodeSpec (w total Q : ℕ) : Spec DpNodeInput where
  pre := fun x args =>
    ⨆ dtAddr : ℕ, ⨆ dpAddr : ℕ,
      ⌜args = [total, Q, x.a, x.l, x.r, x.u, dtAddr, dpAddr] ∧
        0 < Q ∧
        total < 2 ^ w ∧
        Q < 2 ^ w ∧
        x.a * total + total ≤ x.deltaTbl.length ∧
        x.l * Q + Q ≤ x.dpS.length ∧
        x.r * Q + Q ≤ x.dpS.length ∧
        x.u * Q + Q ≤ x.dpS.length ∧
        (∀ i < total, x.deltaTbl.getD (x.a * total + i) 0 < Q)⌝ *
      Assn.list dtAddr x.deltaTbl *
      Assn.list dpAddr x.dpS
  post := fun x args v =>
    ⨆ dtAddr : ℕ, ⨆ dpAddr : ℕ,
      ⌜args = [total, Q, x.a, x.l, x.r, x.u, dtAddr, dpAddr] ∧ v = 0⌝ *
      Assn.list dtAddr x.deltaTbl *
      Assn.list dpAddr (dpNodeFold Q (x.a * total) (x.l * Q) (x.r * Q) (x.u * Q) x.deltaTbl x.dpS total)

theorem dpNode_meets {w total Q : ℕ} {p : Program} {f : ℕ}
    (hw : 2 < 2 ^ w) (hp : p.procs[f]? = some dpNode) :
    Meets w p f ((dpNodeSpec w total Q).withCost fun _ _ => 90 * total + 50) := by
  sep_enter x with hQ htot_w hQ_w hdt_le hl_le hr_le hu_le hdt_lt
  sep_words
  have hdt_w : dtAddr + x.deltaTbl.length ≤ 2 ^ w := by
    by_cases hne : x.deltaTbl = []
    · simp [hne] at *; wr_omega
    · exact (by assumption : x.deltaTbl ≠ [] → _) hne
  have hdp_w : dpAddr + x.dpS.length ≤ 2 ^ w := by
    by_cases hne : x.dpS = []
    · simp [hne] at *; wr_omega
    · exact (by assumption : x.dpS ≠ [] → _) hne
  -- `x.a * total` fits in a word
  have ha_tot_w : x.a * total < 2 ^ w := by
    rcases Nat.eq_zero_or_pos total with rfl | hpos
    · simp
    · wr_omega
  sep_step -- baseD
  subst baseD
  sep_step -- baseL
  subst baseL
  sep_step -- baseR
  subst baseR
  sep_step -- baseU
  subst baseU
  sep_for (fun idx (tmp : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let cur := dpNodeFold Q (x.a * total) (x.l * Q) (x.r * Q) (x.u * Q) x.deltaTbl x.dpS idx
    ⟨[total, Q, x.a, x.l, x.r, x.u, dtAddr, dpAddr,
      x.a * total, x.l * Q, x.r * Q, x.u * Q,
      idx, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2.1, tmp.2.2.2.2.2],
      idx ≤ total,
      70 * (total - idx) + 15,
      [Assn.list dtAddr x.deltaTbl, Assn.list dpAddr cur]⟩)
    with ⟨qr0, t0, ql0, dl0, dr0, q0⟩
  · generalize hcur : dpNodeFold Q (x.a * total) (x.l * Q) (x.r * Q) (x.u * Q) x.deltaTbl x.dpS idx = cur
    have hcur_len : cur.length = x.dpS.length := by rw [← hcur]; exact dpNodeFold_length ..
    have hqr_lt : idx % Q < Q := Nat.mod_lt _ hQ
    have hql_lt : (idx / Q) % Q < Q := Nat.mod_lt _ hQ
    have ht_lt : idx / Q < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) (by wr_omega)
    have hq_lt : x.deltaTbl.getD (x.a * total + idx) 0 < Q := hdt_lt idx (by wr_omega)
    have hstep_eq : dpNodeFold Q (x.a * total) (x.l * Q) (x.r * Q) (x.u * Q) x.deltaTbl x.dpS (idx + 1) =
        dpNodeStep Q (x.a * total) (x.l * Q) (x.r * Q) (x.u * Q) x.deltaTbl cur idx := by
      dsimp only [dpNodeFold]; rw [hcur]
    have hdl_eq : cur[x.l * Q + (idx / Q) % Q]'(by wr_omega) = cur.getD (x.l * Q + (idx / Q) % Q) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hdr_eq : cur[x.r * Q + idx % Q]'(by wr_omega) = cur.getD (x.r * Q + idx % Q) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hq_eq : x.deltaTbl[x.a * total + idx]'(by wr_omega) = x.deltaTbl.getD (x.a * total + idx) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    rw [hstep_eq]; dsimp only [dpNodeStep]
    sep_step -- qr
    sep_step -- t
    sep_step -- ql
    subst ql
    sep_step -- dl
    rw [hdl_eq] at *; try subst dl
    sep_step -- if 0 < dl
    · sep_step -- dr
      rw [hdr_eq] at *; try subst dr
      sep_step -- if 0 < dr
      · simp only [show 0 < cur.getD (x.l * Q + (idx / Q) % Q) 0 ∧ 0 < cur.getD (x.r * Q + idx % Q) 0 by
            wr_omega, ↓reduceIte]
        sep_step -- q
        rw [hq_eq] at *; try subst q
        sep_run
      · simp only [show ¬ (0 < cur.getD (x.l * Q + (idx / Q) % Q) 0 ∧ 0 < cur.getD (x.r * Q + idx % Q) 0) by
            wr_omega, ↓reduceIte]
        sep_run
    · simp only [show ¬ (0 < cur.getD (x.l * Q + (idx / Q) % Q) 0 ∧ 0 < cur.getD (x.r * Q + idx % Q) 0) by
          wr_omega, ↓reduceIte]
      sep_run
  · sep_run

/-- Helper: `T.subtreeAt (AT.pos u)` unfolds to `.node a lT rT` matching `tLabel[u], tLeft[u], tRight[u]`. -/
theorem subtreeAt_arrayTree_node {σ nT : ℕ} {tLabel tLeft tRight : List ℕ} {T : BTree (Fin σ)}
    (AT : IsArrayTreeOf σ nT tLabel tLeft tRight T) (u : Fin nT) :
    ∃ (ha : tLabel[u.1]'(AT.len_label ▸ u.2) < σ),
      T.subtreeAt (AT.pos u) =
        .node ⟨tLabel[u.1]'(AT.len_label ▸ u.2), ha⟩
          (if hl : tLeft[u.1]'(AT.len_left ▸ u.2) < nT then
            T.subtreeAt (AT.pos ⟨tLeft[u.1]'(AT.len_left ▸ u.2), hl⟩)
          else .empty)
          (if hr : tRight[u.1]'(AT.len_right ▸ u.2) < nT then
            T.subtreeAt (AT.pos ⟨tRight[u.1]'(AT.len_right ▸ u.2), hr⟩)
          else .empty) := by
  obtain ⟨ha, hlab⟩ := AT.label_eq u
  refine ⟨ha, ?_⟩
  have hsub_app : ∀ (t : BTree (Fin σ)) (p₁ p₂ : Pos),
      t.subtreeAt (p₁ ++ p₂) = (t.subtreeAt p₁).subtreeAt p₂ := by
    intro t; induction t with
    | empty => intro p₁ p₂; simp [BTree.subtreeAt]
    | node x l r ihl ihr =>
      intro p₁ p₂
      cases p₁ with
      | nil => rfl
      | cons b p₁ => cases b <;> [exact ihl p₁ p₂; exact ihr p₁ p₂]
  have hlab0 : (T.subtreeAt (AT.pos u)).labelAt? [] = some ⟨tLabel[u.1]'(AT.len_label ▸ u.2), ha⟩ := by
    rw [BTree.labelAt?_subtreeAt, List.append_nil]; exact hlab
  cases hst : T.subtreeAt (AT.pos u) with
  | empty => rw [hst] at hlab0; simp [BTree.labelAt?] at hlab0
  | node a' lT rT =>
    rw [hst] at hlab0
    simp only [BTree.labelAt?, Option.some.injEq] at hlab0
    subst hlab0
    congr 1
    · split_ifs with hl
      · rw [AT.left_pos u hl, hsub_app, hst]; simp [BTree.subtreeAt]; cases lT <;> rfl
      · have hnv : ¬ T.ValidPos (AT.pos u ++ [false]) := fun h => hl ((AT.left_iff u).mpr h)
        cases lT with
        | empty => rfl
        | node x l' r' =>
          exfalso; apply hnv
          have h1 : T.labelAt? (AT.pos u ++ [false]) = some x := by
            rw [← BTree.labelAt?_subtreeAt, hst]; rfl
          exact BTree.validPos_of_labelAt?_eq_some h1
    · split_ifs with hr
      · rw [AT.right_pos u hr, hsub_app, hst]; simp [BTree.subtreeAt]; cases rT <;> rfl
      · have hnv : ¬ T.ValidPos (AT.pos u ++ [true]) := fun h => hr ((AT.right_iff u).mpr h)
        cases rT with
        | empty => rfl
        | node x l' r' =>
          exfalso; apply hnv
          have h1 : T.labelAt? (AT.pos u ++ [true]) = some x := by
            rw [← BTree.labelAt?_subtreeAt, hst]; rfl
          exact BTree.validPos_of_labelAt?_eq_some h1

/-- Run bottom-up DP over all `nT` tree nodes in reverse `tOrder` order. -/
wram_def dpBottomUp (dpNodeP : ℕ) (total, Q, initQ, nT, tLabel, tLeft, tRight, tOrder, deltaTbl, dpS) {
  baseInit := nT * Q
  mem[dpS + (baseInit + initQ)] := 1
  for step in 0 .. nT {
    idx := nT - 1 - step
    u := mem[tOrder + idx]
    a := mem[tLabel + u]
    l := mem[tLeft + u]
    r := mem[tRight + u]
    tmp := dpNodeP(total, Q, a, l, r, u, deltaTbl, dpS)
  }
  return 0
}

structure DpBottomUpInput {σ nv : ℕ} (A : DTA (Fin σ × (Fin nv → Bool))) where
  nT : ℕ
  tLabel : List ℕ
  tLeft : List ℕ
  tRight : List ℕ
  tOrder : List ℕ
  T : BTree (Fin σ)
  AT : IsArrayTreeOf σ nT tLabel tLeft tRight T

/-- Invariant for the DP reachability table `dpS` after all nodes have been processed. -/
def DpTableValid {σ nv : ℕ} (A : DTA (Fin σ × (Fin nv → Bool)))
    {nT : ℕ} {tLabel tLeft tRight : List ℕ} {T : BTree (Fin σ)}
    (AT : IsArrayTreeOf σ nT tLabel tLeft tRight T) (dpS : List ℕ) : Prop :=
  dpS.length = (nT + 1) * A.numStates ∧
  (∀ q < A.numStates, 0 < dpS.getD (nT * A.numStates + q) 0 ↔ q = A.init.1) ∧
  (∀ (u : Fin nT) (q : Fin A.numStates),
    0 < dpS.getD (u.1 * A.numStates + q.1) 0 ↔ DTA.dpReach A (T.subtreeAt (AT.pos u)) q = true)

def dpBottomUpSpec {σ nv : ℕ} (w : ℕ) (A : DTA (Fin σ × (Fin nv → Bool))) :
    Spec (DpBottomUpInput A) where
  pre := fun x args =>
    ⨆ tlAddr : ℕ, ⨆ lAddr : ℕ, ⨆ rAddr : ℕ, ⨆ ordAddr : ℕ, ⨆ dtAddr : ℕ, ⨆ dpAddr : ℕ,
      ⌜args = [2 ^ nv * A.numStates * A.numStates, A.numStates, A.init.1,
               x.nT, tlAddr, lAddr, rAddr, ordAddr, dtAddr, dpAddr] ∧
        IsTopOrder x.nT x.tLeft x.tRight x.tOrder ∧
        σ * (2 ^ nv * A.numStates * A.numStates) < 2 ^ w ∧
        (x.nT + 1) * A.numStates < 2 ^ w⌝ *
      Assn.list tlAddr x.tLabel *
      Assn.list lAddr x.tLeft *
      Assn.list rAddr x.tRight *
      Assn.list ordAddr x.tOrder *
      Assn.list dtAddr (deltaTableList A) *
      Assn.free dpAddr ((x.nT + 1) * A.numStates)
  post := fun x args v =>
    ⨆ tlAddr : ℕ, ⨆ lAddr : ℕ, ⨆ rAddr : ℕ, ⨆ ordAddr : ℕ, ⨆ dtAddr : ℕ, ⨆ dpAddr : ℕ,
    ⨆ dpS : List ℕ,
      ⌜args = [2 ^ nv * A.numStates * A.numStates, A.numStates, A.init.1,
               x.nT, tlAddr, lAddr, rAddr, ordAddr, dtAddr, dpAddr] ∧ v = 0 ∧
        DpTableValid A x.AT dpS⌝ *
      Assn.list tlAddr x.tLabel *
      Assn.list lAddr x.tLeft *
      Assn.list rAddr x.tRight *
      Assn.list ordAddr x.tOrder *
      Assn.list dtAddr (deltaTableList A) *
      Assn.list dpAddr dpS

set_option maxHeartbeats 800000 in
theorem dpBottomUp_meets {σ nv w : ℕ} {A : DTA (Fin σ × (Fin nv → Bool))}
    {p : Program} {f dpNodeP : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (dpBottomUp dpNodeP))
    (hnode : Meets w p dpNodeP ((dpNodeSpec w (2 ^ nv * A.numStates * A.numStates) A.numStates).withCost
      fun _ _ => 90 * (2 ^ nv * A.numStates * A.numStates) + 50)) :
    Meets w p f ((dpBottomUpSpec w A).withCost fun x _ =>
      (90 * (2 ^ nv * A.numStates * A.numStates) + 140) * x.nT + 60) := by
  sep_enter x with htop hdt_w_lt hdp_w_lt
  wr_set Q := A.numStates
  wr_set V := 2 ^ nv
  wr_set total := V * Q * Q
  have hQ_pos : 0 < Q := Fin.pos A.init
  have hV_pos : 0 < V := Nat.two_pow_pos nv
  have htot_pos : 0 < total := Nat.mul_pos (Nat.mul_pos hV_pos hQ_pos) hQ_pos
  have hσ_pos : 0 < σ := by
    obtain ⟨ha, _⟩ := x.AT.label_eq ⟨0, x.AT.pos_N⟩; wr_omega
  have htot_w : total < 2 ^ w := by
    have : total ≤ σ * total := Nat.le_mul_of_pos_left total hσ_pos
    wr_omega
  have hQ_w : Q < 2 ^ w := by
    have : Q ≤ (x.nT + 1) * Q := Nat.le_mul_of_pos_left Q (by wr_omega)
    wr_omega
  have hinit_lt : A.init.1 < Q := A.init.2
  have hnTQ_lt : x.nT * Q + Q = (x.nT + 1) * Q := by rw [Nat.add_mul, Nat.one_mul]
  have hnTQ_w : x.nT * A.numStates < 2 ^ w := by dsimp [Q] at *; wr_omega
  sep_words
  have hdp_w : dpAddr + (x.nT + 1) * Q ≤ 2 ^ w :=
    (by assumption : 0 < (x.nT + 1) * Q → _) (Nat.mul_pos (by wr_omega) hQ_pos)
  sep_step -- baseInit := nT * Q
  subst baseInit
  sep_step -- mem[dpS + (baseInit + initQ)] := 1
  wr_set dp0 := (List.replicate ((x.nT + 1) * Q) 0).set (x.nT * Q + A.init.1) 1
  have hdp0_len : dp0.length = (x.nT + 1) * Q := by simp [dp0]
  have hdp0_sent : ∀ q < Q, 0 < dp0.getD (x.nT * Q + q) 0 ↔ q = A.init.1 := by
    intro q hq
    by_cases heq : q = A.init.1
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp [dp0]; wr_omega)]
      simp [dp0]
    · rw [List.getD_eq_getElem _ _ (by simp [dp0]; wr_omega)]
      simp [dp0, List.getElem_set_ne (show x.nT * Q + A.init.1 ≠ x.nT * Q + q by wr_omega)]
      exact heq
  have hord_len : x.tOrder.length = x.nT := htop.1
  have hdp0_zero : ∀ (j : ℕ) (hj : j < x.nT), j < x.nT - 0 →
      ∀ q < Q, dp0.getD ((x.tOrder[j]'(hord_len ▸ hj)) * Q + q) 0 = 0 := by
    intro j hj _ q hq
    have hu : x.tOrder[j]'(hord_len ▸ hj) < x.nT := htop.2.2.1 _ (List.getElem_mem _)
    have huQ : (x.tOrder[j]'(hord_len ▸ hj)) * Q + q < x.nT * Q := by
      have := Nat.mul_le_mul_right Q (show x.tOrder[j]'(hord_len ▸ hj) + 1 ≤ x.nT by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    rw [List.getD_eq_getElem _ _ (by simp [dp0]; wr_omega)]
    simp [dp0, List.getElem_set_ne (show x.nT * Q + A.init.1 ≠ (x.tOrder[j]'(hord_len ▸ hj)) * Q + q by wr_omega)]
  have hcost_step : ∀ (step : ℕ), step < x.nT →
      ((90 * total + 120) * (x.nT - step) + 25 : ℤ) -
      ((90 * total + 120) * (x.nT - (step + 1)) + 25 : ℤ) =
      (90 * total + 120 : ℕ) := by
    intro step hs
    have hnat : (90 * total + 120) * (x.nT - step) =
        (90 * total + 120) * (x.nT - (step + 1)) + (90 * total + 120) := by
      rw [show x.nT - step = (x.nT - (step + 1)) + 1 by wr_omega, Nat.mul_add, Nat.mul_one]
    have h1 : (((90 * total + 120) * (x.nT - step) : ℕ) : ℤ) =
        (((90 * total + 120) * (x.nT - (step + 1)) : ℕ) : ℤ) + ((90 * total + 120 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at h1 ⊢; wr_linarith
  sep_for (fun step (st : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[total, Q, A.init.1, x.nT, tlAddr, lAddr, rAddr, ordAddr, dtAddr, dpAddr, x.nT * Q,
      step, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      step ≤ x.nT ∧ st.1.length = (x.nT + 1) * Q ∧
      (∀ q < Q, 0 < st.1.getD (x.nT * Q + q) 0 ↔ q = A.init.1) ∧
      (∀ (j : ℕ) (hj : j < x.nT), x.nT - step ≤ j →
        ∀ (hu : x.tOrder[j]'(hord_len ▸ hj) < x.nT) (q : Fin Q),
          0 < st.1.getD ((x.tOrder[j]'(hord_len ▸ hj)) * Q + q.1) 0 ↔
            DTA.dpReach A (x.T.subtreeAt (x.AT.pos ⟨x.tOrder[j]'(hord_len ▸ hj), hu⟩)) q = true) ∧
      (∀ (j : ℕ) (hj : j < x.nT), j < x.nT - step →
        ∀ q < Q, st.1.getD ((x.tOrder[j]'(hord_len ▸ hj)) * Q + q) 0 = 0),
      (90 * total + 120) * (x.nT - step) + 25,
      [Assn.list tlAddr x.tLabel, Assn.list lAddr x.tLeft, Assn.list rAddr x.tRight,
       Assn.list ordAddr x.tOrder, Assn.list dtAddr (deltaTableList A),
       Assn.list dpAddr st.1]⟩)
    with ⟨dpCur, idx0, u0, a0, l0, r0, tmp0⟩
  · have hstep_le := hinv
    have hcur_len := hinv_1
    have hcur_sent := hinv_2
    have hcur_done := hinv_3
    have hcur_todo := hinv_4
    have hcs := hcost_step step hhi
    wr_set idx := x.nT - 1 - step
    have hidx_lt : idx < x.nT := by wr_omega
    have hu_lt : x.tOrder[idx]'(hord_len ▸ hidx_lt) < x.nT := htop.2.2.1 _ (List.getElem_mem _)
    wr_set u := x.tOrder[idx]'(hord_len ▸ hidx_lt)
    have htl_len : x.tLabel.length = x.nT := x.AT.len_label
    have hl_len : x.tLeft.length = x.nT := x.AT.len_left
    have hr_len : x.tRight.length = x.nT := x.AT.len_right
    obtain ⟨ha_lt, hnode_eq⟩ := subtreeAt_arrayTree_node x.AT ⟨u, hu_lt⟩
    wr_set a := x.tLabel[u]'(htl_len ▸ hu_lt)
    wr_set l := x.tLeft[u]'(hl_len ▸ hu_lt)
    wr_set r := x.tRight[u]'(hr_len ▸ hu_lt)
    have hl_le_nT : l ≤ x.nT := x.AT.left_le ⟨u, hu_lt⟩
    have hr_le_nT : r ≤ x.nT := x.AT.right_le ⟨u, hu_lt⟩
    have hdt_len : (deltaTableList A).length = σ * total := length_deltaTableList A
    have hdt_fit : a * total + total ≤ (deltaTableList A).length := by
      rw [hdt_len]
      have := Nat.mul_le_mul_right total (show a + 1 ≤ σ by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hlQ_fit : l * Q + Q ≤ dpCur.length := by
      rw [hcur_len]
      have := Nat.mul_le_mul_right Q (show l + 1 ≤ x.nT + 1 by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hrQ_fit : r * Q + Q ≤ dpCur.length := by
      rw [hcur_len]
      have := Nat.mul_le_mul_right Q (show r + 1 ≤ x.nT + 1 by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have huQ_fit : u * Q + Q ≤ dpCur.length := by
      rw [hcur_len]
      have := Nat.mul_le_mul_right Q (show u + 1 ≤ x.nT + 1 by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hdt_elem_lt : ∀ i < total, (deltaTableList A).getD (a * total + i) 0 < Q := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact deltaTableList_lt A _ (List.getElem_mem _)
    sep_step -- idx := nT - 1 - step
    subst idx_1
    have hu_lt_lab : x.tOrder[x.nT - 1 - step]'(by wr_omega) < x.tLabel.length := by
      rw [htl_len]; exact hu_lt
    have hu_lt_l : x.tOrder[x.nT - 1 - step]'(by wr_omega) < x.tLeft.length := by
      rw [hl_len]; exact hu_lt
    have hu_lt_r : x.tOrder[x.nT - 1 - step]'(by wr_omega) < x.tRight.length := by
      rw [hr_len]; exact hu_lt
    sep_step -- u := mem[tOrder + idx]
    try subst u_1
    sep_step -- a := mem[tLabel + u]
    try subst a_1
    sep_step -- l := mem[tLeft + u]
    try subst l_1
    sep_step -- r := mem[tRight + u]
    try subst r_1
    let dnIn : DpNodeInput := ⟨a, l, r, u, deltaTableList A, dpCur⟩
    wr_set dpNext := dpNodeFold Q (a * total) (l * Q) (r * Q) (u * Q) (deltaTableList A) dpCur total
    have hnext_len : dpNext.length = (x.nT + 1) * Q := by
      rw [dpNodeFold_length, hcur_len]
    have hnext_sent : ∀ q < Q, 0 < dpNext.getD (x.nT * Q + q) 0 ↔ q = A.init.1 := by
      intro q hq
      have hu_lt_nT : u * Q + Q ≤ x.nT * Q := by
        have := Nat.mul_le_mul_right Q (show u + 1 ≤ x.nT by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      rw [dpNodeFold_outside Q (a * total) (l * Q) (r * Q) (u * Q) (deltaTableList A) dpCur total
        hdt_elem_lt (by wr_omega)]
      exact hcur_sent q hq
    have hnext_disj : ∀ (w' : ℕ), w' ≠ u → ∀ q < Q,
        dpNext.getD (w' * Q + q) 0 = dpCur.getD (w' * Q + q) 0 := by
      intro w' hne q hq
      have hout : w' * Q + q < u * Q ∨ u * Q + Q ≤ w' * Q + q := by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · left
          have := Nat.mul_le_mul_right Q (show w' + 1 ≤ u by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
        · right
          have := Nat.mul_le_mul_right Q (show u + 1 ≤ w' by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      exact dpNodeFold_outside Q (a * total) (l * Q) (r * Q) (u * Q) (deltaTableList A) dpCur total
        hdt_elem_lt hout
    have hdisjL : l * Q + Q ≤ u * Q ∨ u * Q + Q ≤ l * Q := by
      have hne : l ≠ u := by
        intro heq
        have hl_lt : l < x.nT := by wr_omega
        have hpos := x.AT.left_pos ⟨u, hu_lt⟩ hl_lt
        have heq_f : (⟨l, hl_lt⟩ : Fin x.nT) = ⟨u, hu_lt⟩ := Fin.ext heq
        rw [heq_f] at hpos
        have := congrArg List.length hpos; simp at this
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · left; have := Nat.mul_le_mul_right Q (show l + 1 ≤ u by wr_omega); rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      · right; have := Nat.mul_le_mul_right Q (show u + 1 ≤ l by wr_omega); rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hdisjR : r * Q + Q ≤ u * Q ∨ u * Q + Q ≤ r * Q := by
      have hne : r ≠ u := by
        intro heq
        have hr_lt : r < x.nT := by wr_omega
        have hpos := x.AT.right_pos ⟨u, hu_lt⟩ hr_lt
        have heq_f : (⟨r, hr_lt⟩ : Fin x.nT) = ⟨u, hu_lt⟩ := Fin.ext heq
        rw [heq_f] at hpos
        have := congrArg List.length hpos; simp at this
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · left; have := Nat.mul_le_mul_right Q (show r + 1 ≤ u by wr_omega); rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      · right; have := Nat.mul_le_mul_right Q (show u + 1 ≤ r by wr_omega); rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hl_spec : ∀ ql : Fin Q, 0 < dpCur.getD (l * Q + ql.1) 0 ↔
        DTA.dpReach A (if hl : l < x.nT then x.T.subtreeAt (x.AT.pos ⟨l, hl⟩) else .empty) ql = true := by
      intro ql
      split_ifs with hl
      · have hmem := htop.2.2.2.1 l hl
        obtain ⟨jl, hjl, hjl_eq⟩ := List.getElem_of_mem hmem
        have hjl_gt : idx < jl := by
          have := htop.2.2.2.2 idx jl (hord_len ▸ hidx_lt) hjl
          apply this
          left
          rw [hjl_eq, List.getD_eq_getElem _ _ (by rw [hl_len]; exact hu_lt)]
        have h1 := hcur_done jl (hord_len ▸ hjl) (by wr_omega) (by rw [hjl_eq]; exact hl) ql
        simpa [hjl_eq] using h1
      · have hl_eq : l = x.nT := by wr_omega
        rw [hl_eq, hcur_sent ql.1 ql.2]
        simp [DTA.dpReach, Fin.ext_iff]
    have hr_spec : ∀ qr : Fin Q, 0 < dpCur.getD (r * Q + qr.1) 0 ↔
        DTA.dpReach A (if hr : r < x.nT then x.T.subtreeAt (x.AT.pos ⟨r, hr⟩) else .empty) qr = true := by
      intro qr
      split_ifs with hr
      · have hmem := htop.2.2.2.1 r hr
        obtain ⟨jr, hjr, hjr_eq⟩ := List.getElem_of_mem hmem
        have hjr_gt : idx < jr := by
          have := htop.2.2.2.2 idx jr (hord_len ▸ hidx_lt) hjr
          apply this
          right
          rw [hjr_eq, List.getD_eq_getElem _ _ (by rw [hr_len]; exact hu_lt)]
        have h1 := hcur_done jr (hord_len ▸ hjr) (by wr_omega) (by rw [hjr_eq]; exact hr) qr
        simpa [hjr_eq] using h1
      · have hr_eq : r = x.nT := by wr_omega
        rw [hr_eq, hcur_sent qr.1 qr.2]
        simp [DTA.dpReach, Fin.ext_iff]
    have hu_spec : ∀ q : Fin Q, 0 < dpNext.getD (u * Q + q.1) 0 ↔
        DTA.dpReach A (x.T.subtreeAt (x.AT.pos ⟨u, hu_lt⟩)) q = true := by
      intro q
      rw [dpNodeFold_inside_iff Q (a * total) (l * Q) (r * Q) (u * Q) (deltaTableList A) dpCur total
        hdt_elem_lt huQ_fit hdisjL hdisjR q.2]
      have hzero_u : dpCur.getD (u * Q + q.1) 0 = 0 := hcur_todo idx hidx_lt (by wr_omega) q.1 q.2
      simp only [hzero_u, lt_self_iff_false, false_or]
      rw [hnode_eq]
      simp only [DTA.dpReach, anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨k, hk, hdl, hdr, htr⟩
        have hqr_lt : k % Q < Q := Nat.mod_lt _ hQ_pos
        have hql_lt : (k / Q) % Q < Q := Nat.mod_lt _ hQ_pos
        have hv_lt : (k / Q) / Q < V := by
          rw [Nat.div_div_eq_div_mul]
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, ← Nat.mul_assoc])
        refine ⟨⟨(k / Q) / Q, hv_lt⟩, ⟨(k / Q) % Q, hql_lt⟩, ⟨k % Q, hqr_lt⟩,
          ⟨(hl_spec _).mp hdl, (hr_spec _).mp hdr⟩, ?_⟩
        have hget := getElem_deltaTableList_flat A ⟨a, ha_lt⟩ hk
        rw [List.getD_eq_getElem _ _ (by wr_omega)] at htr
        exact Fin.ext (hget.symm.trans htr)
      · rintro ⟨v, ql, qr, ⟨hql_r, hqr_r⟩, htr⟩
        let k := (v.1 * Q + ql.1) * Q + qr.1
        have hqr2 : qr.1 < Q := qr.2
        have hql2 : ql.1 < Q := ql.2
        have hk : k < total := by
          have hv1 : v.1 * Q + ql.1 + 1 ≤ V * Q := by
            have := Nat.mul_le_mul_right Q (show v.1 + 1 ≤ V by wr_omega)
            rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
          have hv2 := Nat.mul_le_mul_right Q hv1
          rw [Nat.add_mul, Nat.one_mul] at hv2; wr_omega
        have hk_mod : k % Q = qr.1 := by
          dsimp only [k]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hqr2]
        have hk_div : k / Q = v.1 * Q + ql.1 := by
          dsimp only [k]; rw [Nat.mul_comm _ Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hqr2, Nat.add_zero]
        have hk_ql : (k / Q) % Q = ql.1 := by
          rw [hk_div, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hql2]
        refine ⟨k, hk, ?_, ?_, ?_⟩
        · rw [hk_ql]; exact (hl_spec ql).mpr hql_r
        · rw [hk_mod]; exact (hr_spec qr).mpr hqr_r
        · rw [List.getD_eq_getElem _ _ (by wr_omega)]
          have hget := getElem_deltaTableList A ⟨a, ha_lt⟩ v ql qr
          exact hget.trans (congrArg Fin.val htr)
    have hnext_done : ∀ (j : ℕ) (hj : j < x.nT), x.nT - (step + 1) ≤ j →
        ∀ (hu' : x.tOrder[j]'(hord_len ▸ hj) < x.nT) (q : Fin Q),
          0 < dpNext.getD ((x.tOrder[j]'(hord_len ▸ hj)) * Q + q.1) 0 ↔
            DTA.dpReach A (x.T.subtreeAt (x.AT.pos ⟨x.tOrder[j]'(hord_len ▸ hj), hu'⟩)) q = true := by
      intro j hj hge hu' q
      rcases Nat.eq_or_lt_of_le (show idx ≤ j by wr_omega) with rfl | hgt
      · exact hu_spec q
      · have hne : x.tOrder[j]'(hord_len ▸ hj) ≠ u := fun heq => by
          have := (List.Nodup.getElem_inj_iff htop.2.1).mp heq; wr_omega
        rw [hnext_disj _ hne q.1 q.2]
        exact hcur_done j hj (by wr_omega) hu' q
    have hnext_todo : ∀ (j : ℕ) (hj : j < x.nT), j < x.nT - (step + 1) →
        ∀ q < Q, dpNext.getD ((x.tOrder[j]'(hord_len ▸ hj)) * Q + q) 0 = 0 := by
      intro j hj hlt q hq
      have hne : x.tOrder[j]'(hord_len ▸ hj) ≠ u := fun heq => by
        have := (List.Nodup.getElem_inj_iff htop.2.1).mp heq; wr_omega
      rw [hnext_disj _ hne q hq]
      exact hcur_todo j hj (by wr_omega) q hq
    sep_step from dnIn -- dpNodeP
    all_goals first | exact hnext_len | exact hnext_sent | exact hnext_done | exact hnext_todo
  · have hcur_len := hinv_1
    have hcur_sent := hinv_2
    have hcur_done := hinv_3
    have hvalid : DpTableValid A x.AT dpCur := by
      refine ⟨hcur_len, hcur_sent, fun u q => ?_⟩
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem (htop.2.2.2.1 u.1 u.2)
      have h1 := hcur_done j (hord_len ▸ hj) (by wr_omega) (by rw [hjeq]; exact u.2) q
      simpa [hjeq] using h1
    sep_run

/-! ## 3. Accepting state search (`findAccept`) -/

/-- Scan `q ∈ [0, Q)` at the root `u = 0` for a reachable accepting state, returning the first
such `q < Q` or `Q` if none exists. -/
wram_def findAccept (Q, dpS, accTbl) {
  ans := Q
  for q in 0 .. Q {
    if ans == Q {
      d := mem[dpS + q]
      if 0 < d {
        ok := mem[accTbl + q]
        if 0 < ok {
          ans := q
        }
      }
    }
  }
  return ans
}

def findAcceptSpec (w Q : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (dpS, accTbl) args =>
    ⨆ dpAddr : ℕ, ⨆ accAddr : ℕ,
      ⌜args = [Q, dpAddr, accAddr] ∧
        Q < 2 ^ w ∧ Q ≤ dpS.length ∧ accTbl.length = Q⌝ *
      Assn.list dpAddr dpS *
      Assn.list accAddr accTbl
  post := fun (dpS, accTbl) args v =>
    ⨆ dpAddr : ℕ, ⨆ accAddr : ℕ,
      ⌜args = [Q, dpAddr, accAddr] ∧ v ≤ Q ∧
        (v < Q → 0 < dpS.getD v 0 ∧ 0 < accTbl.getD v 0) ∧
        (v = Q → ∀ q < Q, ¬ (0 < dpS.getD q 0 ∧ 0 < accTbl.getD q 0))⌝ *
      Assn.list dpAddr dpS *
      Assn.list accAddr accTbl

theorem findAccept_meets {w Q : ℕ} {p : Program} {f : ℕ}
    (hw : 2 < 2 ^ w) (hp : p.procs[f]? = some findAccept) :
    Meets w p f ((findAcceptSpec w Q).withCost fun _ _ => 70 * Q + 40) := by
  sep_enter ⟨dpS, accTbl⟩ with hQw hdp_le hacc_len
  sep_words
  sep_step -- ans := Q
  sep_for (fun q (st : ℕ × ℕ × ℕ) =>
    ⟨[Q, dpAddr, accAddr, st.1, q, st.2.1, st.2.2],
      q ≤ Q ∧ st.1 ≤ Q ∧
      (st.1 < Q → 0 < dpS.getD st.1 0 ∧ 0 < accTbl.getD st.1 0) ∧
      (st.1 = Q → ∀ j < q, ¬ (0 < dpS.getD j 0 ∧ 0 < accTbl.getD j 0)),
      50 * (Q - q) + 15,
      [Assn.list dpAddr dpS, Assn.list accAddr accTbl]⟩)
    with ⟨ans, d0, ok0⟩
  · have hans_le := hinv_1
    have hans_lt := hinv_2
    have hans_eq := hinv_3
    have hdp_q : dpS[q]'(by wr_omega) = dpS.getD q 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hacc_q : accTbl[q]'(by wr_omega) = accTbl.getD q 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step -- if ans == Q
    · sep_step -- d := mem[dpS + q]
      rw [hdp_q] at *; try subst d
      sep_step -- if 0 < d
      · sep_step -- ok := mem[accTbl + q]
        rw [hacc_q] at *; try subst ok
        sep_step -- if 0 < ok
        · sep_run
        · sep_run
          intro _ j hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact hans_eq (by wr_omega) j hlt
          · wr_omega
      · sep_run
        intro _ j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hans_eq (by wr_omega) j hlt
        · wr_omega
    · sep_run
  · have hans_le := hinv_1
    have hans_lt := hinv_2
    have hans_eq := hinv_3
    sep_run


end MinorDecomp.Mso

end
