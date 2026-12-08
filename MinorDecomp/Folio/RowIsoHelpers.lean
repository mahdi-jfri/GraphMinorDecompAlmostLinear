module

public import MinorDecomp.Folio.TableOpsMath
public import MinorDecomp.Folio.GenericFolioTables
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM row adjacency matrix and row isomorphism checker (Item 1 of Lemma 14.1)

This file implements and verifies deterministic Word-RAM procedures for:
1. `fillAdjMatProg`: fills an `n × n` flat 0/1 adjacency matrix `flatAdjMat G` from `G.encode`
   in `O(n² + m)` steps.
2. `isRowIsoPermProg`: tests `isRowIsoPerm a R₁ R₂ perm` given unpacked adjacency matrices and
   `labelOfName` arrays in `O(rN² + a)` steps.
3. `rowIsoCheckProg`: enumerates `perm ∈ allLists rN rN` via `gfOdomNext` and returns `1` iff
   `rowIsoCheck a R₁ R₂ = true`, leaving a witnessing isomorphism permutation in `perm[0..rN-1]`.
4. `rowIsoMod`: deterministic `Module String` bundling these procedures.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure flat adjacency matrix and `labelOfName` array -/

/-- Flat `G.n × G.n` 0/1 adjacency matrix of `G` (row-major: entry `(u, v)` at `u * G.n + v`). -/
def flatAdjMat (G : Graph) : List ℕ :=
  (List.range G.n).flatMap fun u =>
    (List.range G.n).map fun v => if folioAdjBool G u v then 1 else 0

theorem flatAdjMat_length (G : Graph) : (flatAdjMat G).length = G.n * G.n := by
  unfold flatAdjMat
  rw [List.length_flatMap]
  have hmap : ((List.range G.n).map fun u =>
      ((List.range G.n).map fun v => if folioAdjBool G u v then 1 else 0).length) =
      List.replicate G.n G.n := by
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Prefix adjacency matrix built from the first `k` edges of `G`. -/
def flatAdjMatPrefix (G : Graph) (k : ℕ) : List ℕ :=
  flatAdjMat ⟨G.n, G.edges.take k⟩

theorem flatAdjMat_getElem (G : Graph) {u v : ℕ} (hu : u < G.n) (hv : v < G.n) :
    (flatAdjMat G)[u * G.n + v]'(by rw [flatAdjMat_length]; wr_nlinarith) =
      if folioAdjBool G u v then 1 else 0 := by
  have hget : ∀ (n : ℕ) (f : ℕ → ℕ → ℕ) (a b : ℕ) (ha : a < n) (hb : b < n),
      ((List.range n).flatMap fun r => (List.range n).map fun c => f r c)[a * n + b]'(by
        rw [List.length_flatMap]
        have : ((List.range n).map fun r => ((List.range n).map fun c => f r c).length) =
            List.replicate n n := by
          apply List.ext_getElem (by simp); intro j hj _; simp
        rw [this, List.sum_replicate, smul_eq_mul]; wr_nlinarith) = f a b := by
    intro n f a b ha hb
    have hlen_u : ∀ k ≤ n, ((List.range k).flatMap fun r => (List.range n).map fun c => f r c).length = k * n := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
          ih (by wr_omega), List.length_map, List.length_range, Nat.add_mul, Nat.one_mul]
    have hsplit : List.range n = List.range a ++ a :: ((List.range (n - (a + 1))).map (a + 1 + ·)) := by
      nth_rw 1 [show n = a + (1 + (n - (a + 1))) by wr_omega]
      rw [List.range_add, List.range_add, List.range_one]
      simp [List.map_map, Function.comp_def, Nat.add_assoc]
    have hflat_eq : (List.range n).flatMap (fun r => (List.range n).map fun c => f r c) =
        (List.range a ++ a :: ((List.range (n - (a + 1))).map (a + 1 + ·))).flatMap
          (fun r => (List.range n).map fun c => f r c) :=
      congrArg (fun l => l.flatMap fun r => (List.range n).map fun c => f r c) hsplit
    simp only [hflat_eq, List.flatMap_append, List.flatMap_cons]
    have hpref : ((List.range a).flatMap fun r => (List.range n).map fun c => f r c).length = a * n :=
      hlen_u a (by wr_omega)
    rw [List.getElem_append_right (by wr_omega), List.getElem_append_left (by
      rw [List.length_map, List.length_range]; wr_omega)]
    rw [List.getElem_map, List.getElem_range]
    simp [hpref]
  exact hget G.n (fun r c => if folioAdjBool G r c then 1 else 0) u v hu hv

theorem flatAdjMatPrefix_zero (G : Graph) :
    flatAdjMatPrefix G 0 = List.replicate (G.n * G.n) 0 := by
  apply List.ext_getElem
  · rw [flatAdjMatPrefix, flatAdjMat_length, List.length_replicate]
  · intro idx h1 h2
    rw [List.getElem_replicate]
    have hidx : idx < G.n * G.n := by rwa [List.length_replicate] at h2
    have hn : 0 < G.n := by
      by_contra h; have h0 : G.n = 0 := by wr_omega
      rw [h0] at hidx; simp at hidx
    have hdiv : idx / G.n < G.n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hmod : idx % G.n < G.n := Nat.mod_lt idx hn
    have hidx_eq : (idx / G.n) * G.n + idx % G.n = idx := by
      have := Nat.div_add_mod idx G.n; rw [Nat.mul_comm] at this; exact this
    have hget := flatAdjMat_getElem ⟨G.n, []⟩ hdiv hmod
    simpa [flatAdjMatPrefix, hidx_eq, folioAdjBool] using hget

theorem flatAdjMatPrefix_full (G : Graph) : flatAdjMatPrefix G G.m = flatAdjMat G := by
  unfold flatAdjMatPrefix; simp [Graph.m]

theorem flatAdjMatPrefix_succ (G : Graph) {k : ℕ} (hk : k < G.m)
    (hu : (G.edges[k]'hk).1 < G.n) (hv : (G.edges[k]'hk).2 < G.n) :
    let u := (G.edges[k]'hk).1
    let v := (G.edges[k]'hk).2
    flatAdjMatPrefix G (k + 1) =
      if u = v then flatAdjMatPrefix G k
      else ((flatAdjMatPrefix G k).set (u * G.n + v) 1).set (v * G.n + u) 1 := by
  intro u v
  apply List.ext_getElem
  · split_ifs <;> simp [flatAdjMatPrefix, flatAdjMat_length]
  · intro idx h1 h2
    have hidx : idx < G.n * G.n := by simpa [flatAdjMatPrefix, flatAdjMat_length] using h1
    have hn : 0 < G.n := by wr_omega
    have hdiv : idx / G.n < G.n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hmod : idx % G.n < G.n := Nat.mod_lt idx hn
    have hidx_eq : (idx / G.n) * G.n + idx % G.n = idx := by
      have := Nat.div_add_mod idx G.n; rw [Nat.mul_comm] at this; exact this
    have htake : G.edges.take (k + 1) = G.edges.take k ++ [G.edges[k]'hk] :=
      List.take_succ_eq_append_getElem hk
    have hadj_succ : ∀ a b, folioAdjBool ⟨G.n, G.edges.take (k + 1)⟩ a b =
        (folioAdjBool ⟨G.n, G.edges.take k⟩ a b || (decide (a ≠ b) && decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a)))) := by
      intro a b
      apply Bool.eq_iff_iff.mpr
      simp only [folioAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
        decide_eq_true_eq, List.any_eq_true, htake, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨hab, e, he | rfl, hj⟩
        · exact Or.inl ⟨hab, e, he, hj⟩
        · exact Or.inr ⟨hab, hj⟩
      · rintro (⟨hab, e, he, hj⟩ | ⟨hab, hj⟩)
        · exact ⟨hab, e, Or.inl he, hj⟩
        · exact ⟨hab, G.edges[k]'hk, Or.inr rfl, hj⟩
    have hlhs : (flatAdjMatPrefix G (k + 1))[idx]'h1 =
        if folioAdjBool ⟨G.n, G.edges.take (k + 1)⟩ (idx / G.n) (idx % G.n) then 1 else 0 := by
      simpa [flatAdjMatPrefix, hidx_eq] using flatAdjMat_getElem ⟨G.n, G.edges.take (k + 1)⟩ hdiv hmod
    have hprev : (flatAdjMatPrefix G k)[idx]'(by rw [flatAdjMatPrefix, flatAdjMat_length]; exact hidx) =
        if folioAdjBool ⟨G.n, G.edges.take k⟩ (idx / G.n) (idx % G.n) then 1 else 0 := by
      simpa [flatAdjMatPrefix, hidx_eq] using flatAdjMat_getElem ⟨G.n, G.edges.take k⟩ hdiv hmod
    rw [hlhs, hadj_succ]
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte]
      rw [hprev]
      have hno : ¬ (idx / G.n ≠ idx % G.n ∧ ((v = idx / G.n ∧ v = idx % G.n) ∨ (v = idx % G.n ∧ v = idx / G.n))) := by
        rintro ⟨hne, (⟨h1', h2'⟩ | ⟨h1', h2'⟩)⟩ <;> exact hne (by wr_omega)
      cases h : folioAdjBool ⟨G.n, G.edges.take k⟩ (idx / G.n) (idx % G.n)
      · have hbf : (decide (idx / G.n ≠ idx % G.n) &&
            decide ((v = idx / G.n ∧ v = idx % G.n) ∨ (v = idx % G.n ∧ v = idx / G.n))) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          by_cases heq : idx / G.n = idx % G.n
          · exact Or.inl (not_not.mpr heq)
          · exact Or.inr fun h' => hno ⟨heq, h'⟩
        rw [hbf]; simp
      · simp
    · simp only [huv, ↓reduceIte]
      by_cases hvu : idx = v * G.n + u
      · subst hvu
        rw [List.getElem_set_self (by simp [flatAdjMatPrefix, flatAdjMat_length]; wr_nlinarith)]
        have hdiv_eq : (v * G.n + u) / G.n = v := by
          rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hu]; wr_omega
        have hmod_eq : (v * G.n + u) % G.n = u := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
        rw [hdiv_eq, hmod_eq]
        simp [Ne.symm huv]
      · rw [List.getElem_set_ne (by wr_omega)]
        by_cases huv_i : idx = u * G.n + v
        · subst huv_i
          rw [List.getElem_set_self (by simp [flatAdjMatPrefix, flatAdjMat_length]; wr_nlinarith)]
          have hdiv_eq : (u * G.n + v) / G.n = u := by
            rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hv]; wr_omega
          have hmod_eq : (u * G.n + v) % G.n = v := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
          rw [hdiv_eq, hmod_eq]
          simp [huv]
        · rw [List.getElem_set_ne (by wr_omega), hprev]
          have hno : ¬ ((u = idx / G.n ∧ v = idx % G.n) ∨ (u = idx % G.n ∧ v = idx / G.n)) := by
            rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
            · exact huv_i (by rw [h1', h2', hidx_eq])
            · exact hvu (by rw [h1', h2', hidx_eq])
          cases h : folioAdjBool ⟨G.n, G.edges.take k⟩ (idx / G.n) (idx % G.n)
          · simp [hno]
          · simp

/-- For a valid `ConcreteRow R` on `a` names, `labelOfName a R` is the `a`-word array recording for
each name `i < a` the unique branch `u < R.graph.n` containing `i`, or `R.graph.n` if unused. -/
def labelOfName (a : ℕ) (R : ConcreteRow) : List ℕ :=
  (List.range a).map fun i =>
    match (List.range R.graph.n).find? (fun u => (R.labels.getD u []).contains i) with
    | some u => u
    | none => R.graph.n

theorem labelOfName_length (a : ℕ) (R : ConcreteRow) : (labelOfName a R).length = a := by
  simp [labelOfName]

theorem labelOfName_getElem_eq_iff {a : ℕ} {R : ConcreteRow} (hR : R.IsValid a)
    {i : ℕ} (hi : i < a) {u : ℕ} (hu : u < R.graph.n) :
    (labelOfName a R)[i]'(by simp [labelOfName, hi]) = u ↔ i ∈ R.labels.getD u [] := by
  simp only [labelOfName, List.getElem_map, List.getElem_range]
  cases hf : (List.range R.graph.n).find? (fun w => (R.labels.getD w []).contains i) with
  | none =>
    dsimp only
    constructor
    · intro h; wr_omega
    · intro hmem
      exact absurd (List.contains_iff_mem.mpr hmem)
        (List.find?_eq_none.mp hf u (List.mem_range.mpr hu))
  | some w =>
    dsimp only
    have hw_lt : w < R.graph.n := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hmem_w' : (R.labels.getD w []).contains i = true :=
      List.find?_some (p := fun w => (R.labels.getD w []).contains i) hf
    have hmem_w : i ∈ R.labels.getD w [] := List.contains_iff_mem.mp hmem_w'
    constructor
    · intro h; subst h; exact hmem_w
    · intro hmem_u
      by_contra hne
      exact Finset.disjoint_left.mp (hR.2.2.2 w hw_lt u hu hne)
        (List.mem_toFinset.mpr hmem_w) (List.mem_toFinset.mpr hmem_u)

theorem labelOfName_getElem_le {a : ℕ} {R : ConcreteRow} {i : ℕ} (hi : i < a) :
    (labelOfName a R)[i]'(by simp [labelOfName, hi]) ≤ R.graph.n := by
  simp only [labelOfName, List.getElem_map, List.getElem_range]
  cases hf : (List.range R.graph.n).find? (fun w => (R.labels.getD w []).contains i) with
  | none => exact le_rfl
  | some w => exact le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some hf))

/-- Exact characterization of `isRowIsoPerm a R₁ R₂ perm` in terms of `flatAdjMat` and `labelOfName`. -/
theorem isRowIsoPerm_iff_mat_lbl {a : ℕ} {R₁ R₂ : ConcreteRow}
    (hR₁ : R₁.IsValid a) (hR₂ : R₂.IsValid a) (hn : R₁.graph.n = R₂.graph.n) {perm : List ℕ} :
    isRowIsoPerm a R₁ R₂ perm = true ↔
      isPermOf R₁.graph.n perm = true ∧
      (∀ u < R₁.graph.n, ∀ v < R₁.graph.n,
        (flatAdjMat R₁.graph).getD (u * R₁.graph.n + v) 0 =
          (flatAdjMat R₂.graph).getD (perm.getD u R₁.graph.n * R₁.graph.n + perm.getD v R₁.graph.n) 0) ∧
      (∀ i (hi : i < a),
        let u := (labelOfName a R₁)[i]'(by simp [labelOfName, hi])
        let v := (labelOfName a R₂)[i]'(by simp [labelOfName, hi])
        (u < R₁.graph.n ∧ v = perm.getD u R₁.graph.n) ∨ (u = R₁.graph.n ∧ v = R₁.graph.n)) := by
  have hget_mat : ∀ (G : Graph) {u v : ℕ}, u < G.n → v < G.n →
      (flatAdjMat G).getD (u * G.n + v) 0 = if folioAdjBool G u v then 1 else 0 := by
    intro G u v hu hv
    rw [List.getD_eq_getElem _ _ (by rw [flatAdjMat_length]; wr_nlinarith)]
    exact flatAdjMat_getElem G hu hv
  have hperm_lt : isPermOf R₁.graph.n perm = true → ∀ u < R₁.graph.n, perm.getD u R₁.graph.n < R₁.graph.n :=
    fun hp => (isPermOf_eq_true_iff.mp hp).2.1
  unfold isRowIsoPerm
  simp only [hn, beq_self_eq_true, Bool.true_and]
  rw [Bool.and_eq_true]
  simp only [List.all_eq_true, Bool.and_eq_true, List.mem_range, beq_iff_eq, ← hn]
  constructor
  · rintro ⟨hp, hboth⟩
    refine ⟨hp, fun u hu v hv => ?_, fun i hi => ?_⟩
    · have hpu := hperm_lt hp u hu
      have hpv := hperm_lt hp v hv
      have hadj := (hboth u hu).2 v hv
      rw [hget_mat R₁.graph hu hv, show R₁.graph.n = R₂.graph.n from hn,
        hget_mat R₂.graph (hn ▸ hpu) (hn ▸ hpv), ← hn, hadj]
    · wr_set u := (labelOfName a R₁)[i]'(by simp [labelOfName, hi])
      wr_set v := (labelOfName a R₂)[i]'(by simp [labelOfName, hi])
      have hu_le : u ≤ R₁.graph.n := labelOfName_getElem_le hi
      have hv_le : v ≤ R₁.graph.n := hn ▸ labelOfName_getElem_le hi
      by_cases hult : u < R₁.graph.n
      · left; refine ⟨hult, ?_⟩
        have h1 : i ∈ R₁.labels.getD u [] := (labelOfName_getElem_eq_iff hR₁ hi hult).mp rfl
        have hpu := hperm_lt hp u hult
        have h2 : i ∈ R₂.labels.getD (perm.getD u R₁.graph.n) [] := by
          have := (hboth u hult).1 i hi
          rw [← List.contains_iff_mem, ← this, List.contains_iff_mem]; exact h1
        exact (labelOfName_getElem_eq_iff hR₂ hi (hn ▸ hpu)).mpr h2
      · right; refine ⟨by wr_omega, ?_⟩
        by_contra hvne
        have hvlt : v < R₂.graph.n := by wr_omega
        have h2 : i ∈ R₂.labels.getD v [] := (labelOfName_getElem_eq_iff hR₂ hi hvlt).mp rfl
        have hsurj := (permToEquiv hp).surjective ⟨v, by wr_omega⟩
        obtain ⟨⟨u₀, hu₀⟩, hpu₀⟩ := hsurj
        have hpu₀_val : perm.getD u₀ R₁.graph.n = v := congrArg Fin.val hpu₀
        have h1 : i ∈ R₁.labels.getD u₀ [] := by
          have := (hboth u₀ hu₀).1 i hi
          rw [hpu₀_val] at this
          rw [← List.contains_iff_mem, this, List.contains_iff_mem]; exact h2
        have hu_eq := (labelOfName_getElem_eq_iff hR₁ hi hu₀).mpr h1
        wr_omega
  · rintro ⟨hp, hadj, hlab⟩
    refine ⟨hp, fun u hu => ⟨fun i hi => ?_, fun v hv => ?_⟩⟩
    · have hpu := hperm_lt hp u hu
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem]
      rw [← labelOfName_getElem_eq_iff hR₁ hi hu, ← labelOfName_getElem_eq_iff hR₂ hi (hn ▸ hpu)]
      have hl := hlab i hi
      have hp_inj := (isPermOf_eq_true_iff.mp hp).2.2
      rcases hl with ⟨hult, hveq⟩ | ⟨hueq, hveq⟩
      · constructor
        · intro h; rw [hveq, h]
        · intro h; exact hp_inj _ hult u hu (hveq.symm.trans h)
      · constructor
        · intro h; wr_omega
        · intro h; wr_omega
    · have hpu := hperm_lt hp u hu
      have hpv := hperm_lt hp v hv
      have hm := hadj u hu v hv
      rw [hget_mat R₁.graph hu hv, show R₁.graph.n = R₂.graph.n from hn,
        hget_mat R₂.graph (hn ▸ hpu) (hn ▸ hpv), ← hn] at hm
      cases h1 : folioAdjBool R₁.graph u v <;> cases h2 : folioAdjBool R₂.graph (perm.getD u R₁.graph.n) (perm.getD v R₁.graph.n) <;>
        simp_all

/-! ## Section 2: `fillAdjMatProg` — filling `flatAdjMat G` in `O(n² + m)` -/

/-- Word-RAM procedure filling `flatAdjMat G` at `matPtr[0 .. G.n * G.n - 1]` from `G.encode` at `gPtr`. -/
wram_def fillAdjMatProg (fillP : ℕ) (gPtr, matPtr) {
  n := mem[gPtr]
  m := mem[gPtr + 1]
  nn := n * n
  x := fillP(matPtr, nn, 0)
  j := 0
  while j < m {
    ePos := gPtr + 2 + j + j
    u := mem[ePos]
    v := mem[ePos + 1]
    if u == v {
      skip
    } else {
      mem[matPtr + u * n + v] := 1
      mem[matPtr + v * n + u] := 1
    }
    j := j + 1
  }
  return 0
}

def fillAdjMatSpec (w : ℕ) : Spec Graph where
  pre := fun G args => ⨆ (gPtr : ℕ) (matPtr : ℕ),
    ⌜args = [gPtr, matPtr] ∧
      G.IsValid ∧
      gPtr + G.encode.length < 2 ^ w ∧
      matPtr + G.n * G.n < 2 ^ w ∧
      G.m + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.block matPtr (G.n * G.n)
  post := fun G args r => ⨆ (gPtr : ℕ) (matPtr : ℕ),
    ⌜args = [gPtr, matPtr] ∧ r = 0⌝ *
    Assn.list gPtr G.encode *
    Assn.list matPtr (flatAdjMat G)

def fillAdjMatCost (G : Graph) : ℕ :=
  20 * (G.n * G.n) + 80 * G.m + 100

theorem fillAdjMat_meets {w : ℕ} {prog : Program} {f fillP : ℕ}
    (hp : prog.procs[f]? = some (fillAdjMatProg fillP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w prog f ((fillAdjMatSpec w).withCost fun G _ => fillAdjMatCost G) := by
  sep_enter G with hG hgW hmatW hmW hw1
  refine se_unpack_block (pre := [Assn.list gPtr G.encode]) (post := []) fun mat0 hmat0 => ?_
  have hgn_enc : G.encode = G.n :: G.m :: G.edges.flatMap (fun e => [e.1, e.2]) := rfl
  have hlen_enc : G.encode.length = 2 + 2 * G.m := by
    rw [hgn_enc]; simp [Graph.m]; wr_omega
  sep_step -- n := mem[gPtr]
  sep_step -- m := mem[gPtr + 1]
  have hn_eq : n = G.n := hn
  have hm_eq : m = G.m := hm
  subst hn_eq; subst hm_eq
  sep_step -- nn := n * n
  sep_step from (mat0, 0) -- x := fillP(matPtr, nn, 0)
  sep_apply (show Assn.list matPtr (List.replicate mat0.length 0) =
      Assn.list matPtr (flatAdjMatPrefix G 0) by rw [hmat0, flatAdjMatPrefix_zero])
  sep_step -- j := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ) =>
      let j := st.1; let ePos_ := st.2.1; let u_ := st.2.2.1; let v_ := st.2.2.2
      ⟨[gPtr, matPtr, G.n, G.m, G.n * G.n, 0, j, ePos_, u_, v_],
       j ≤ G.m,
       70 * (G.m - j) + 25,
       [Assn.list gPtr G.encode, Assn.list matPtr (flatAdjMatPrefix G j)]⟩)
    (fun st => G.m - st.1)
    from (0, 0, 0, 0)
    with ⟨j, ePos_, u_, v_⟩
  · have hj_lt : j < G.m := by wr_omega
    have hedge_lt := hG (G.edges[j]'hj_lt) (List.getElem_mem hj_lt)
    have hget_u : G.encode[2 + j + j]'(by wr_omega) = (G.edges[j]'hj_lt).1 := by
      have hidx : 2 + j + j = (2 * j + 1) + 1 := by wr_omega
      change (G.n :: G.m :: G.edges.flatMap (fun e => [e.1, e.2]))[2 + j + j]'_ = _
      simp only [hidx, List.getElem_cons_succ]
      have hflat : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
          (es.flatMap fun e => [e.1, e.2])[2 * k]'(by simp; wr_omega) = (es[k]'hk).1 := by
        intro es; induction es with
        | nil => intro _ hk; simp at hk
        | cons e t ih =>
          intro k hk; cases k with
          | zero => simp
          | succ k => simp only [List.flatMap_cons, List.cons_append, show 2 * (k + 1) = (2 * k + 1) + 1 by wr_omega,
              List.getElem_cons_succ]; exact ih k (by simpa using hk)
      exact hflat G.edges j hj_lt
    have hget_v : G.encode[2 + j + j + 1]'(by wr_omega) = (G.edges[j]'hj_lt).2 := by
      have hidx : 2 + j + j + 1 = ((2 * j + 1) + 1) + 1 := by wr_omega
      change (G.n :: G.m :: G.edges.flatMap (fun e => [e.1, e.2]))[2 + j + j + 1]'_ = _
      simp only [hidx, List.getElem_cons_succ]
      have hflat : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
          (es.flatMap fun e => [e.1, e.2])[2 * k + 1]'(by simp; wr_omega) = (es[k]'hk).2 := by
        intro es; induction es with
        | nil => intro _ hk; simp at hk
        | cons e t ih =>
          intro k hk; cases k with
          | zero => simp
          | succ k => simp only [List.flatMap_cons, List.cons_append, show 2 * (k + 1) = (2 * k + 1) + 1 by wr_omega,
              List.getElem_cons_succ]; exact ih k (by simpa using hk)
      exact hflat G.edges j hj_lt
    have huv_lt1 : (G.edges[j]'hj_lt).1 * G.n + (G.edges[j]'hj_lt).2 < G.n * G.n := by wr_nlinarith
    have huv_lt2 : (G.edges[j]'hj_lt).2 * G.n + (G.edges[j]'hj_lt).1 < G.n * G.n := by wr_nlinarith
    have hmat_len : (flatAdjMatPrefix G j).length = G.n * G.n := flatAdjMat_length _
    sep_step -- ePos
    sep_step -- u
    sep_step -- v
    have hu_eq : u = (G.edges[j]'hj_lt).1 := by
      rw [hu]; simp only [show ePos - gPtr = 2 + j + j by wr_omega]; exact hget_u
    have hv_eq : v = (G.edges[j]'hj_lt).2 := by
      rw [hv]; simp only [show ePos + 1 - gPtr = 2 + j + j + 1 by wr_omega]; exact hget_v
    sep_step -- if u == v
    · have heq : (G.edges[j]'hj_lt).1 = (G.edges[j]'hj_lt).2 := by wr_omega
      have hsucc := flatAdjMatPrefix_succ G hj_lt hedge_lt.1 hedge_lt.2
      simp only [heq, ↓reduceIte] at hsucc
      sep_step -- skip
      sep_apply (congrArg (Assn.list matPtr) hsucc.symm)
      sep_step -- j := j + 1
    · have hne : (G.edges[j]'hj_lt).1 ≠ (G.edges[j]'hj_lt).2 := by wr_omega
      have hsucc := flatAdjMatPrefix_succ G hj_lt hedge_lt.1 hedge_lt.2
      simp only [hne, ↓reduceIte] at hsucc
      have huv_lt1' : u * G.n + v < G.n * G.n := by rw [hu_eq, hv_eq]; exact huv_lt1
      have huv_lt2' : v * G.n + u < G.n * G.n := by rw [hu_eq, hv_eq]; exact huv_lt2
      have huv_len1 : u * G.n + v < (flatAdjMatPrefix G j).length := by rw [hmat_len]; exact huv_lt1'
      have huv_len2 : v * G.n + u < ((flatAdjMatPrefix G j).set (u * G.n + v) 1).length := by
        rw [List.length_set, hmat_len]; exact huv_lt2'
      have huv_w1 : matPtr + u * G.n + v < 2 ^ w := by wr_omega
      have huv_w2 : matPtr + v * G.n + u < 2 ^ w := by wr_omega
      have hmat_len1 : (flatAdjMatPrefix G (j + 1)).length = G.n * G.n := flatAdjMat_length _
      sep_step -- mem[matPtr + u*n + v] := 1
      sep_step -- mem[matPtr + v*n + u] := 1
      sep_step -- reassociate seq
      sep_apply (show Assn.list matPtr (((flatAdjMatPrefix G j).set (u * G.n + v) 1).set (v * G.n + u) 1) =
          Assn.list matPtr (flatAdjMatPrefix G (j + 1)) by rw [hsucc, hu_eq, hv_eq])
      sep_step -- j := j + 1
  · have hjeq : j = G.m := by wr_omega
    subst hjeq
    sep_apply (congrArg (Assn.list matPtr) (flatAdjMatPrefix_full G))
    sep_step -- return 0
  · unfold fillAdjMatCost; push_cast; wr_omega

/-! ## Section 3: `fillLabelOfNameProg` — filling `labelOfName a R` and returning end of `encLists R.labels` -/

/-- Prefix of `labelOfName a R` after processing the first `u` vertices' label lists and the first
`j` entries of vertex `u`'s label list. -/
def labelOfNamePrefix (a : ℕ) (R : ConcreteRow) (u j : ℕ) : List ℕ :=
  (List.range a).map fun i =>
    match (List.range u).find? (fun w => (R.labels.getD w []).contains i) with
    | some w => w
    | none =>
      if u < R.graph.n ∧ ((R.labels.getD u []).take j).contains i then u else R.graph.n

theorem labelOfNamePrefix_zero (a : ℕ) (R : ConcreteRow) :
    labelOfNamePrefix a R 0 0 = List.replicate a R.graph.n := by
  apply List.ext_getElem (by simp [labelOfNamePrefix])
  intro i hi _; simp [labelOfNamePrefix]

theorem labelOfNamePrefix_full (a : ℕ) (R : ConcreteRow) :
    labelOfNamePrefix a R R.graph.n 0 = labelOfName a R := by
  apply List.ext_getElem (by simp [labelOfNamePrefix, labelOfName])
  intro i hi _
  simp only [labelOfNamePrefix, labelOfName, List.getElem_map, List.getElem_range]
  cases (List.range R.graph.n).find? (fun w => (R.labels.getD w []).contains i) <;> simp

theorem labelOfNamePrefix_step_j {a : ℕ} {R : ConcreteRow} (hR : R.IsValid a)
    {u j : ℕ} (hu : u < R.graph.n) (hj : j < (R.labels.getD u []).length) :
    let nm := (R.labels.getD u [])[j]'hj
    labelOfNamePrefix a R u (j + 1) = (labelOfNamePrefix a R u j).set nm u := by
  intro nm
  have hnm_mem : nm ∈ R.labels.getD u [] := List.getElem_mem hj
  have hnm_lt : nm < a := (hR.2.2.1 u hu).2 nm hnm_mem
  apply List.ext_getElem (by simp [labelOfNamePrefix])
  intro i hi _
  have hilt : i < a := by simpa [labelOfNamePrefix] using hi
  by_cases him : i = nm
  · subst him
    rw [List.getElem_set_self (by simp [labelOfNamePrefix, hnm_lt])]
    simp only [labelOfNamePrefix, List.getElem_map, List.getElem_range]
    have hnone : (List.range u).find? (fun w => (R.labels.getD w []).contains nm) = none := by
      rw [List.find?_eq_none]
      intro w hw
      have hw_lt : w < u := List.mem_range.mp hw
      intro hc
      have hmw : nm ∈ R.labels.getD w [] := List.contains_iff_mem.mp hc
      exact Finset.disjoint_left.mp (hR.2.2.2 w (by wr_omega) u hu (by wr_omega))
        (List.mem_toFinset.mpr hmw) (List.mem_toFinset.mpr hnm_mem)
    rw [hnone]
    have hmem_take : ((R.labels.getD u []).take (j + 1)).contains nm = true := by
      rw [List.contains_iff_mem, List.take_succ_eq_append_getElem hj]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    simp only [hu, true_and, hmem_take, ↓reduceIte]
  · rw [List.getElem_set_ne (by wr_omega)]
    simp only [labelOfNamePrefix, List.getElem_map, List.getElem_range]
    cases (List.range u).find? (fun w => (R.labels.getD w []).contains i) with
    | some w => rfl
    | none =>
      have htake : ((R.labels.getD u []).take (j + 1)).contains i =
          ((R.labels.getD u []).take j).contains i := by
        rw [List.take_succ_eq_append_getElem hj]
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem, List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.resolve_right him, Or.inl⟩
      simp only [hu, true_and, htake]

theorem labelOfNamePrefix_next_u {a : ℕ} {R : ConcreteRow} (_hR : R.IsValid a)
    {u : ℕ} (hu : u < R.graph.n) :
    labelOfNamePrefix a R u (R.labels.getD u []).length = labelOfNamePrefix a R (u + 1) 0 := by
  apply List.ext_getElem (by simp [labelOfNamePrefix])
  intro i hi _
  simp only [labelOfNamePrefix, List.getElem_map, List.getElem_range, List.take_length, List.take_zero]
  rw [List.range_succ, List.find?_append]
  cases hf : (List.range u).find? (fun w => (R.labels.getD w []).contains i) with
  | some w => simp
  | none =>
    simp only [Option.none_or, List.find?_cons, List.find?_nil, hu, true_and, List.contains_nil]
    cases (R.labels.getD u []).contains i <;> simp

/-- Helper: length of the first `u` encoded sublists inside `encLists ls`. -/
def encListsPrefixLen (ls : List (List ℕ)) (u : ℕ) : ℕ :=
  1 + ((ls.take u).flatMap encList).length

theorem encListsPrefixLen_zero (ls : List (List ℕ)) : encListsPrefixLen ls 0 = 1 := by
  simp [encListsPrefixLen]

theorem encListsPrefixLen_full (ls : List (List ℕ)) :
    encListsPrefixLen ls ls.length = (encLists ls).length := by
  simp [encListsPrefixLen, encLists]; wr_omega

theorem encListsPrefixLen_succ (ls : List (List ℕ)) {u : ℕ} (hu : u < ls.length) :
    encListsPrefixLen ls (u + 1) = encListsPrefixLen ls u + 1 + (ls.getD u []).length := by
  unfold encListsPrefixLen
  rw [List.take_succ_eq_append_getElem hu, List.flatMap_append, List.flatMap_singleton,
    List.length_append, List.getD_eq_getElem _ _ hu, encList, List.length_cons]
  wr_omega

theorem encLists_getElem_len (ls : List (List ℕ)) {u : ℕ} (hu : u < ls.length) :
    (encLists ls)[encListsPrefixLen ls u]'(by
      have h1 : encListsPrefixLen ls u + 1 ≤ encListsPrefixLen ls (u + 1) := by
        rw [encListsPrefixLen_succ ls hu]; wr_omega
      have h2 : encListsPrefixLen ls (u + 1) ≤ (encLists ls).length := by
        rw [← encListsPrefixLen_full ls]
        unfold encListsPrefixLen
        have htake : ls.flatMap encList = (ls.take (u + 1)).flatMap encList ++ (ls.drop (u + 1)).flatMap encList := by
          conv_lhs => rw [← List.take_append_drop (u + 1) ls]
          exact List.flatMap_append
        rw [List.take_length, htake, List.length_append]
        wr_omega
      wr_omega) = (ls.getD u []).length := by
  have hsplit : ls = ls.take u ++ (ls[u]'hu) :: ls.drop (u + 1) := by
    conv_lhs => rw [← List.take_append_drop u ls]
    congr 1
    exact List.drop_eq_getElem_cons hu
  have hfm : ls.flatMap encList = (ls.take u).flatMap encList ++
      (encList (ls[u]'hu) ++ (ls.drop (u + 1)).flatMap encList) := by
    nth_rw 1 [hsplit]
    rw [List.flatMap_append, List.flatMap_cons]
  have hEq : encLists ls = ls.length :: ((ls.take u).flatMap encList ++
      (encList (ls[u]'hu) ++ (ls.drop (u + 1)).flatMap encList)) := by
    unfold encLists; rw [hfm]
  have hpos : encListsPrefixLen ls u = ((ls.take u).flatMap encList).length + 1 := by
    unfold encListsPrefixLen; wr_omega
  simp only [hEq, hpos, List.getElem_cons_succ, List.getElem_append_right le_rfl, Nat.sub_self,
    encList, List.cons_append, List.getElem_cons_zero, List.getD_eq_getElem _ _ hu]

theorem encLists_getElem_entry (ls : List (List ℕ)) {u j : ℕ} (hu : u < ls.length)
    (hj : j < (ls.getD u []).length) :
    (encLists ls)[encListsPrefixLen ls u + 1 + j]'(by
      have h1 : encListsPrefixLen ls u + 1 + j < encListsPrefixLen ls (u + 1) := by
        rw [encListsPrefixLen_succ ls hu]; wr_omega
      have h2 : encListsPrefixLen ls (u + 1) ≤ (encLists ls).length := by
        rw [← encListsPrefixLen_full ls]
        unfold encListsPrefixLen
        have htake : ls.flatMap encList = (ls.take (u + 1)).flatMap encList ++ (ls.drop (u + 1)).flatMap encList := by
          conv_lhs => rw [← List.take_append_drop (u + 1) ls]
          exact List.flatMap_append
        rw [List.take_length, htake, List.length_append]
        wr_omega
      wr_omega) = (ls.getD u [])[j]'hj := by
  have hsplit : ls = ls.take u ++ (ls[u]'hu) :: ls.drop (u + 1) := by
    conv_lhs => rw [← List.take_append_drop u ls]
    congr 1
    exact List.drop_eq_getElem_cons hu
  have hfm : ls.flatMap encList = (ls.take u).flatMap encList ++
      (encList (ls[u]'hu) ++ (ls.drop (u + 1)).flatMap encList) := by
    nth_rw 1 [hsplit]
    rw [List.flatMap_append, List.flatMap_cons]
  have hEq : encLists ls = ls.length :: ((ls.take u).flatMap encList ++
      (encList (ls[u]'hu) ++ (ls.drop (u + 1)).flatMap encList)) := by
    unfold encLists; rw [hfm]
  have hpos : encListsPrefixLen ls u + 1 + j = (((ls.take u).flatMap encList).length + (j + 1)) + 1 := by
    unfold encListsPrefixLen; wr_omega
  have hj_lt : j < (ls[u]'hu).length := by rwa [List.getD_eq_getElem _ _ hu] at hj
  simp only [hEq, hpos, List.getElem_cons_succ, List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, encList, List.cons_append, List.getElem_append_left hj_lt,
    List.getD_eq_getElem _ _ hu]

/-- Word-RAM procedure filling `labelOfName a R` at `outPtr[0 .. a - 1]` from `encLists R.labels`
at `lblPtr`, and returning `lblPtr + (encLists R.labels).length`. -/
wram_def fillLabelOfNameProg (fillP : ℕ) (a, lblPtr, outPtr) {
  rN := mem[lblPtr]
  x := fillP(outPtr, a, rN)
  pos := lblPtr + 1
  u := 0
  while u < rN {
    len := mem[pos]
    pos := pos + 1
    j := 0
    while j < len {
      nm := mem[pos]
      mem[outPtr + nm] := u
      pos := pos + 1
      j := j + 1
    }
    u := u + 1
  }
  return pos
}

def fillLabelOfNameSpec (w : ℕ) : Spec (ℕ × ConcreteRow) where
  pre := fun (a, R) args => ⨆ (lblPtr : ℕ) (outPtr : ℕ),
    ⌜args = [a, lblPtr, outPtr] ∧
      R.IsValid a ∧
      lblPtr + (encLists R.labels).length < 2 ^ w ∧
      outPtr + a < 2 ^ w ∧
      R.graph.n + 2 < 2 ^ w ∧ a + 2 < 2 ^ w⌝ *
    Assn.list lblPtr (encLists R.labels) *
    Assn.block outPtr a
  post := fun (a, R) args endPtr => ⨆ (lblPtr : ℕ) (outPtr : ℕ),
    ⌜args = [a, lblPtr, outPtr] ∧ endPtr = lblPtr + (encLists R.labels).length⌝ *
    Assn.list lblPtr (encLists R.labels) *
    Assn.list outPtr (labelOfName a R)

def fillLabelOfNameCost (a : ℕ) (R : ConcreteRow) : ℕ :=
  20 * a + 50 * (encLists R.labels).length + 60 * R.graph.n + 100

theorem fillLabelOfName_meets {w : ℕ} {prog : Program} {f fillP : ℕ}
    (hp : prog.procs[f]? = some (fillLabelOfNameProg fillP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w prog f ((fillLabelOfNameSpec w).withCost fun x _ => fillLabelOfNameCost x.1 x.2) := by
  sep_enter ⟨a, R⟩ with hR hlblW houtW hrNW haW
  refine se_unpack_block (pre := [Assn.list lblPtr (encLists R.labels)]) (post := []) fun out0 hout0 => ?_
  have hlen_lbl : R.labels.length = R.graph.n := hR.2.1
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_len_pos : 1 ≤ (encLists R.labels).length := by simp [encLists]
  sep_step -- rN := mem[lblPtr]
  -- first word of `encLists R.labels` is `R.labels.length`
  have hrN_eq : rN = R.labels.length := by rw [‹rN = _›]; rfl
  sep_step from (out0, R.labels.length) -- x := fillP(outPtr, a, rN)
  sep_apply (show Assn.list outPtr (List.replicate out0.length R.labels.length) =
      Assn.list outPtr (labelOfNamePrefix a R 0 0) by rw [hout0, hlen_lbl, labelOfNamePrefix_zero])
  sep_step -- pos := lblPtr + 1
  sep_step -- u := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ) =>
      let u := st.1; let len_ := st.2.1; let j_ := st.2.2.1; let nm_ := st.2.2.2
      ⟨[a, lblPtr, outPtr, R.graph.n, 0, lblPtr + encListsPrefixLen R.labels u, u, len_, j_, nm_],
       u ≤ R.graph.n,
       45 * ((encLists R.labels).length - encListsPrefixLen R.labels u) + 55 * (R.graph.n - u) + 25,
       [Assn.list lblPtr (encLists R.labels), Assn.list outPtr (labelOfNamePrefix a R u 0)]⟩)
    (fun st => R.graph.n - st.1)
    from (0, 0, 0, 0)
    with ⟨u, len_, j_, nm_⟩
  · have hu_lt : u < R.graph.n := by wr_omega
    have hu_ll : u < R.labels.length := by wr_omega
    have hpref_next : encListsPrefixLen R.labels (u + 1) ≤ (encLists R.labels).length := by
      rw [← encListsPrefixLen_full R.labels]
      unfold encListsPrefixLen
      have htake : R.labels.flatMap encList =
          (R.labels.take (u + 1)).flatMap encList ++ (R.labels.drop (u + 1)).flatMap encList := by
        conv_lhs => rw [← List.take_append_drop (u + 1) R.labels]
        exact List.flatMap_append
      rw [List.take_length, htake, List.length_append]
      wr_omega
    have hsucc_len := encListsPrefixLen_succ R.labels hu_ll
    have hget_len := encLists_getElem_len R.labels hu_ll
    sep_step -- len := mem[pos]
    sep_step -- pos := pos + 1
    sep_step -- j := 0
    sep_while
      (fun (st2 : ℕ × ℕ) =>
        let j := st2.1; let nm2 := st2.2
        ⟨[a, lblPtr, outPtr, R.graph.n, 0, lblPtr + encListsPrefixLen R.labels u + 1 + j,
          u, (R.labels.getD u []).length, j, nm2],
         j ≤ (R.labels.getD u []).length,
         40 * ((R.labels.getD u []).length - j) +
           45 * ((encLists R.labels).length - encListsPrefixLen R.labels (u + 1)) +
           55 * (R.graph.n - (u + 1)) + 45,
         [Assn.list lblPtr (encLists R.labels), Assn.list outPtr (labelOfNamePrefix a R u j)]⟩)
      (fun st2 => (R.labels.getD u []).length - st2.1)
      from (0, nm_)
      with ⟨j, nm2⟩
    · have hj_lt : j < (R.labels.getD u []).length := by wr_omega
      have hget_nm := encLists_getElem_entry R.labels hu_ll hj_lt
      have hnm_lt : (R.labels.getD u [])[j]'hj_lt < a :=
        (hR.2.2.1 u hu_lt).2 _ (List.getElem_mem hj_lt)
      have hout_len : (labelOfNamePrefix a R u j).length = a := by simp [labelOfNamePrefix]
      sep_step -- nm := mem[pos]
      have hnm_eq : nm = (R.labels.getD u [])[j]'hj_lt := by
        rw [hnm]; simp only [show encListsPrefixLen R.labels u + j + 1 = encListsPrefixLen R.labels u + 1 + j by wr_omega]
        exact hget_nm
      have hnm_len : nm < (labelOfNamePrefix a R u j).length := by rw [hout_len, hnm_eq]; exact hnm_lt
      sep_step -- mem[outPtr + nm] := u
      sep_apply (show Assn.list outPtr ((labelOfNamePrefix a R u j).set nm u) =
          Assn.list outPtr (labelOfNamePrefix a R u (j + 1)) by
        rw [labelOfNamePrefix_step_j hR hu_lt hj_lt, hnm_eq])
      sep_step -- pos := pos + 1
      sep_step -- j := j + 1
    · have hjeq : j = (R.labels.getD u []).length := by wr_omega
      subst hjeq
      sep_apply (congrArg (Assn.list outPtr) (labelOfNamePrefix_next_u hR hu_lt))
      sep_step -- u := u + 1
  · have hueq : u = R.graph.n := by wr_omega
    subst hueq
    have hfull : encListsPrefixLen R.labels R.graph.n = (encLists R.labels).length := by
      rw [← hlen_lbl, encListsPrefixLen_full]
    sep_apply (congrArg (Assn.list outPtr) (labelOfNamePrefix_full a R))
    sep_step -- return pos
  · unfold fillLabelOfNameCost; rw [encListsPrefixLen_zero]; push_cast; wr_omega


end MinorDecomp
