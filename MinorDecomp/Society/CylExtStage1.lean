module

public import MinorDecomp.Society.CylExtEmit
public import MinorDecomp.Society.CylMath2
import MinorDecomp.Society.CompactAlgoLoop
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.1 (`Cylinder`) — Exterior rendition driver, Stage 1 (prep, simple shadow, planarity,
boundary cycles)

This file composes the verified building blocks of `MinorDecomp/Society/CylExtBuild.lean` into
Stage 1 of the exterior cylindrical rendition builder for **Lemma 8.1 (Cylinder)**
(`lem:promised-cylinder`):

1. `cylCompactMarks`: compacts the exterior-vertex indicator `vMark = extMarksList T.n W C` into
   the bijection arrays `vOld : [0, nExt) → cylExtVerts T A` and `vNew : [0, T.n) → [0, nExt)`.
2. `cylExtPrep`: filters `A_pad.insideEdges` to `< T.m` (yielding `ehFilt = A.insideEdges` and
   `ehMark`), builds `vOld, vNew`, and emits `H_raw = cylExtRawGraph T Ω_T C ehMark vNew nExt`.
3. `cylExtPlanarA`: builds the incidence structure of `H_raw`, computes its simple shadow `H_ext`
   (which satisfies `IsCylExtGraph` by `simpleShadow_cylExtRaw_isCylExtGraph`), runs
   `cylPlanarityAndFilter` on `H_ext` to obtain the 2-hub-filtered planar rotation system `P_0` in
   `p0Buf`, and collapses all intermediate graph/planarity scratch into `Assn.block`.
4. `cylExtPlanarB`: runs `cylFindOuterRim`, `markOuterEven`, and `cylFindInnerRim` on `P_0` to
   locate the outer face dart `(d_out, isEven_out)` for `Ω_T` and the distinct inner vortex face
   dart `(d_in, isEven_in)` for `A.rim`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open MinorDecomp.Planarity

namespace MinorDecomp

section

private lemma ite_pos_s1 {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_neg_s1 {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private lemma free_split_s1 (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  change Assn.list a (List.replicate (m + n) 0) =
    Assn.list a (List.replicate m 0) * Assn.list (a + m) (List.replicate n 0)
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma block_merge_s1 {a b m n : ℕ} (h : a + m = b) :
    Assn.block a m * Assn.block b n = Assn.block a (m + n) := by
  subst h; exact (Assn.block_add a m n).symm

private lemma padList_set_one_s1 {cap : ℕ} {xs : List ℕ} (h : xs.length < cap) (v : ℕ) :
    (Wram.padList cap xs).set xs.length v = Wram.padList cap (xs ++ [v]) := by
  have h1 : cap - xs.length = (cap - (xs.length + 1)) + 1 := by wr_omega
  unfold Wram.padList
  rw [List.set_append, ite_eq_right_iff.mpr (by wr_omega), Nat.sub_self, h1, List.replicate_succ,
    List.set_cons_zero, List.length_append, List.length_singleton, List.append_assoc,
    List.cons_append, List.nil_append]

private lemma length_rimAnswer_encode (A : RimAnswer) :
    A.encode.length =
      (A.rim.length + 1) + (A.rimEdges.length + 1) +
      (A.insideVerts.length + 1) + (A.insideEdges.length + 1) := by
  simp [RimAnswer.encode, encList]; wr_omega

private lemma rimAnswer_encode_split (aPtr : ℕ) (A : RimAnswer) :
    Assn.list aPtr A.encode =
      (aPtr ↦ A.rim.length) * Assn.list (aPtr + 1) A.rim *
      (aPtr + 1 + A.rim.length ↦ A.rimEdges.length) *
      Assn.list (aPtr + 1 + A.rim.length + 1) A.rimEdges *
      (aPtr + 1 + A.rim.length + 1 + A.rimEdges.length ↦ A.insideVerts.length) *
      Assn.list (aPtr + 1 + A.rim.length + 1 + A.rimEdges.length + 1) A.insideVerts *
      (aPtr + 1 + A.rim.length + 1 + A.rimEdges.length + 1 + A.insideVerts.length ↦ A.insideEdges.length) *
      Assn.list (aPtr + 1 + A.rim.length + 1 + A.rimEdges.length + 1 + A.insideVerts.length + 1) A.insideEdges := by
  unfold RimAnswer.encode
  rw [Assn.list_append, Assn.list_append, Assn.list_append]
  simp only [encList, Assn.list_cons, List.length_append, List.length_cons]
  have h1 : aPtr + (A.rim.length + 1) = aPtr + 1 + A.rim.length := by wr_omega
  have h2 : aPtr + (A.rim.length + 1 + (A.rimEdges.length + 1)) =
      aPtr + 1 + A.rim.length + 1 + A.rimEdges.length := by wr_omega
  have h3 : aPtr + (A.rim.length + 1 + (A.rimEdges.length + 1) + (A.insideVerts.length + 1)) =
      aPtr + 1 + A.rim.length + 1 + A.rimEdges.length + 1 + A.insideVerts.length := by wr_omega
  rw [h1, h2, h3]; ac_rfl

private lemma graph_encode_len_s1 (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  have hlen : ∀ (es : List (ℕ × ℕ)), (es.flatMap fun p => [p.1, p.2]).length = 2 * es.length := fun es => by
    induction es with
    | nil => rfl
    | cons _ _ ih => simp [ih]; wr_omega
  simp only [Graph.encode, encPairs, Graph.m, List.length_cons, hlen]; wr_omega

private lemma ptsto_le_block_s1 {a v : ℕ} : (a ↦ v) ≤ Assn.block a 1 := by
  have h : (a ↦ v) = Assn.list a [v] := by simp [Assn.list_cons, Assn.list_nil]
  rw [h]; exact Assn.list_le_block rfl

private lemma incAssn_le_block_s1 {h : ℕ} {G : Graph} (hG : G.IsValid) :
    Wram.incAssn h (h + G.n + 1) (h + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block h (G.n + 1 + 4 * G.m) := by
  unfold Wram.incAssn
  rw [← adj_eq]
  have h1 := Assn.list_le_block (a := h) (l := offsets G.n (Wram.incNbrList G)) (length_offsets ..)
  have h2 := Assn.list_le_block (a := h + G.n + 1) (l := targets G.n (Wram.incNbrList G))
    (Wram.length_targets_incNbrList hG)
  have h3 := Assn.list_le_block (a := h + G.n + 1 + (G.m + G.m))
    (l := targets G.n (Wram.incEidList G)) (Wram.length_targets_incEidList hG)
  calc _ ≤ Assn.block h (G.n + 1) * Assn.block (h + G.n + 1) (G.m + G.m) *
        Assn.block (h + G.n + 1 + (G.m + G.m)) (G.m + G.m) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3
    _ = Assn.block h (G.n + 1 + 4 * G.m) := by
      rw [block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega)]
      congr 1; wr_omega

/-! ## Section 1: `cylCompactMarks` — vertex-index compaction `[0, nExt) ↔ cylExtVerts` -/

/-- Vertices `v < k` with `vMark[v] = 1`, in increasing order. -/
def cylCompactOld (vMark : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).filter fun v => decide (vMark.getD v 0 = 1)

/-- Inverse array `vNew` after scanning `0 .. k - 1` of `vMark` (length `tN`). -/
def cylCompactNew (vMark : List ℕ) (tN : ℕ) : ℕ → List ℕ
  | 0 => List.replicate tN 0
  | k + 1 =>
    let cur := cylCompactNew vMark tN k
    if vMark.getD k 0 = 1 then cur.set k (cylCompactOld vMark k).length
    else cur

theorem cylCompactOld_length_le (vMark : List ℕ) (k : ℕ) :
    (cylCompactOld vMark k).length ≤ k := by
  unfold cylCompactOld
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem cylCompactOld_succ (vMark : List ℕ) (k : ℕ) :
    cylCompactOld vMark (k + 1) =
      cylCompactOld vMark k ++ (if vMark.getD k 0 = 1 then [k] else []) := by
  unfold cylCompactOld
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : vMark.getD k 0 = 1
  · rw [decide_eq_true h, ite_pos_s1 h]; rfl
  · rw [decide_eq_false h, ite_neg_s1 h]; rfl

theorem mem_cylCompactOld_iff (vMark : List ℕ) (k v : ℕ) :
    v ∈ cylCompactOld vMark k ↔ v < k ∧ vMark.getD v 0 = 1 := by
  simp [cylCompactOld]

theorem cylCompactNew_length (vMark : List ℕ) (tN k : ℕ) :
    (cylCompactNew vMark tN k).length = tN := by
  induction k with
  | zero => simp [cylCompactNew]
  | succ k ih =>
    rw [cylCompactNew]
    split_ifs <;> simp [ih]

theorem cylCompact_bijection_aux (vMark : List ℕ) (tN k : ℕ) (hk : k ≤ tN) :
    (∀ i (hi : i < (cylCompactOld vMark k).length),
      (cylCompactNew vMark tN k).getD ((cylCompactOld vMark k)[i]'hi) 0 = i) ∧
    (∀ v < k, vMark.getD v 0 = 1 →
      (cylCompactNew vMark tN k).getD v 0 < (cylCompactOld vMark k).length ∧
      (cylCompactOld vMark k).getD ((cylCompactNew vMark tN k).getD v 0) 0 = v) := by
  induction k with
  | zero =>
    exact ⟨fun i hi => by simp [cylCompactOld] at hi, fun v hv => by wr_omega⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by wr_omega)
    have hlenN := cylCompactNew_length vMark tN k
    have hstep := cylCompactOld_succ vMark k
    by_cases hmk : vMark.getD k 0 = 1
    · rw [ite_pos_s1 hmk] at hstep
      have hnew : cylCompactNew vMark tN (k + 1) =
          (cylCompactNew vMark tN k).set k (cylCompactOld vMark k).length := by
        rw [cylCompactNew]; rw [ite_pos_s1 hmk]
      constructor
      · intro i hi
        by_cases hilt : i < (cylCompactOld vMark k).length
        · have hget : (cylCompactOld vMark (k + 1))[i]'hi = (cylCompactOld vMark k)[i]'hilt := by
            simp only [hstep]; rw [List.getElem_append_left hilt]
          have hvlt : (cylCompactOld vMark k)[i]'hilt < k :=
            ((mem_cylCompactOld_iff vMark k _).mp (List.getElem_mem hilt)).1
          rw [hget, hnew, List.getD_eq_getElem _ _ (by simp [hlenN]; wr_omega),
            List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by wr_omega)]
          exact ih1 i hilt
        · have hieq : i = (cylCompactOld vMark k).length := by
            rw [hstep, List.length_append, List.length_singleton] at hi; wr_omega
          have hget : (cylCompactOld vMark (k + 1))[i]'hi = k := by
            simp only [hstep]; rw [List.getElem_append_right (by wr_omega)]; simp [hieq]
          rw [hget, hnew, List.getD_eq_getElem _ _ (by simp [hlenN]; wr_omega), List.getElem_set_self, hieq]
      · intro v hv hmv
        by_cases hvk : v = k
        · subst hvk
          have hnv : (cylCompactNew vMark tN (v + 1)).getD v 0 = (cylCompactOld vMark v).length := by
            rw [hnew, List.getD_eq_getElem _ _ (by simp [hlenN]; wr_omega), List.getElem_set_self]
          rw [hnv, hstep]
          refine ⟨by simp, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]; simp
        · have hnv : (cylCompactNew vMark tN (k + 1)).getD v 0 = (cylCompactNew vMark tN k).getD v 0 := by
            rw [hnew, List.getD_eq_getElem _ _ (by simp [hlenN]; wr_omega),
              List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by wr_omega)]
          have ⟨h1, h2⟩ := ih2 v (by wr_omega) hmv
          rw [hnv, hstep]
          have h1s : (cylCompactNew vMark tN k).getD v 0 < (cylCompactOld vMark k ++ [k]).length := by
            rw [List.length_append, List.length_singleton]; wr_omega
          refine ⟨h1s, ?_⟩
          rw [List.getD_eq_getElem _ _ h1s, List.getElem_append_left h1, ← List.getD_eq_getElem _ _ h1, h2]
    · rw [ite_neg_s1 hmk, List.append_nil] at hstep
      have hnew : cylCompactNew vMark tN (k + 1) = cylCompactNew vMark tN k := by
        rw [cylCompactNew]; rw [ite_neg_s1 hmk]
      constructor
      · intro i hi
        have hi' : i < (cylCompactOld vMark k).length := hstep ▸ hi
        have hget : (cylCompactOld vMark (k + 1))[i]'hi = (cylCompactOld vMark k)[i]'hi' := by
          simp only [hstep]
        rw [hget, hnew]; exact ih1 i hi'
      · intro v hv hmv
        have hne : v ≠ k := fun hEq => hmk (hEq ▸ hmv)
        rw [hnew, hstep]; exact ih2 v (by wr_omega) hmv

theorem cylCompact_ext_props {T : Graph} {A : RimAnswer} :
    let vMark := extMarksList T.n A.insideVerts A.rim
    let vOld := cylCompactOld vMark T.n
    let vNew := cylCompactNew vMark T.n T.n
    vOld.length ≤ T.n ∧ vNew.length = T.n ∧
    (∀ i < vOld.length, vOld.getD i 0 ∈ cylExtVerts T A) ∧
    (∀ i < vOld.length, vNew.getD (vOld.getD i 0) 0 = i) ∧
    (∀ v ∈ cylExtVerts T A, vNew.getD v 0 < vOld.length ∧ vOld.getD (vNew.getD v 0) 0 = v) := by
  intro vMark vOld vNew
  obtain ⟨h1, h2⟩ := cylCompact_bijection_aux vMark T.n T.n (le_refl _)
  have hmk1 : ∀ v < T.n, vMark.getD v 0 = 1 ↔ v ∈ cylExtVerts T A := fun v hv => by
    have hne := extMarksList_ne_zero_iff (T := T) (A := A) hv
    have h01 : (extMarksList T.n A.insideVerts A.rim).getD v 0 = 0 ∨
        (extMarksList T.n A.insideVerts A.rim).getD v 0 = 1 := by
      simp only [extMarksList]
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
      split_ifs <;> simp
    dsimp only [vMark]
    constructor
    · intro h; exact hne.mp (by wr_omega)
    · intro h; have := hne.mpr h; wr_omega
  refine ⟨cylCompactOld_length_le .., cylCompactNew_length .., ?_, ?_, ?_⟩
  · intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    obtain ⟨hvlt, hmv⟩ := (mem_cylCompactOld_iff vMark T.n _).mp (List.getElem_mem hi)
    exact (hmk1 _ hvlt).mp hmv
  · intro i hi
    rw [List.getD_eq_getElem _ _ hi]; exact h1 i hi
  · intro v hv
    have hvlt : v < T.n := Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1
    exact h2 v hvlt ((hmk1 v hvlt).mpr hv)

/-- Compact exterior-vertex marks `vMark[0..tN)` into `vOld[0..nExt)` and `vNew[0..tN)`. Returns `nExt`. -/
wram_def cylCompactMarks (vMark, tN, vOld, vNew) {
  cnt := 0
  for v in 0 .. tN {
    mk := mem[vMark + v]
    if mk == 1 {
      mem[vOld + cnt] := v
      mem[vNew + v] := cnt
      cnt := cnt + 1
      mk := 0
    } else {
      mk := 0
    }
  }
  return cnt
}

def cylCompactMarksSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun vMark args => ⨆ (vmPtr : ℕ) (voPtr : ℕ) (vnPtr : ℕ),
    ⌜args = [vmPtr, vMark.length, voPtr, vnPtr] ∧
      vmPtr + vMark.length < 2 ^ w ∧ voPtr + vMark.length < 2 ^ w ∧
      vnPtr + vMark.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list vmPtr vMark * Assn.free voPtr vMark.length * Assn.free vnPtr vMark.length
  post := fun vMark args v => ⨆ (vmPtr : ℕ) (voPtr : ℕ) (vnPtr : ℕ),
    let vOld := cylCompactOld vMark vMark.length
    let vNew := cylCompactNew vMark vMark.length vMark.length
    ⌜args = [vmPtr, vMark.length, voPtr, vnPtr] ∧ v = vOld.length ∧ vOld.length ≤ vMark.length⌝ *
    Assn.list vmPtr vMark *
    Assn.list voPtr vOld * Assn.free (voPtr + vOld.length) (vMark.length - vOld.length) *
    Assn.list vnPtr vNew

theorem cylCompactMarks_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylCompactMarks) :
    Meets w p f ((cylCompactMarksSpec w).withCost fun vMark _ => 65 * vMark.length + 30) := by
  sep_enter vMark with hvm hvo hvn hw1
  wr_set tN := vMark.length
  sep_apply (show Assn.free voPtr tN = Assn.list voPtr (Wram.padList tN (cylCompactOld vMark 0)) by
    simp [Assn.free, Wram.padList, cylCompactOld])
  sep_apply (show Assn.free vnPtr tN = Assn.list vnPtr (cylCompactNew vMark tN 0) by
    simp [Assn.free, cylCompactNew])
  sep_step -- cnt := 0
  sep_for fun v =>
    ⟨[vmPtr, tN, voPtr, vnPtr, (cylCompactOld vMark v).length, v, 0],
     v ≤ tN, 50 * (tN - v) + 15,
     [Assn.list vmPtr vMark,
      Assn.list voPtr (Wram.padList tN (cylCompactOld vMark v)),
      Assn.list vnPtr (cylCompactNew vMark tN v)]⟩
  · have hle := cylCompactOld_length_le vMark v
    have hpad_len : (Wram.padList tN (cylCompactOld vMark v)).length = tN := Wram.length_padList (by wr_omega)
    have hnew_len : (cylCompactNew vMark tN v).length = tN := cylCompactNew_length vMark tN v
    have hget : vMark[v]'(by wr_omega) = vMark.getD v 0 := (List.getD_eq_getElem vMark 0 hhi).symm
    sep_step -- mk := mem[vMark + v]
    sep_step -- if mk == 1
    · have hmk1 : vMark.getD v 0 = 1 := by rw [← hget]; exact hcond
      have hstepO : cylCompactOld vMark (v + 1) = cylCompactOld vMark v ++ [v] := by
        rw [cylCompactOld_succ, ite_pos_s1 hmk1]
      have hstepN : cylCompactNew vMark tN (v + 1) =
          (cylCompactNew vMark tN v).set v (cylCompactOld vMark v).length := by
        rw [cylCompactNew, ite_pos_s1 hmk1]
      sep_step; sep_step; sep_step; sep_run
      exact (padList_set_one_s1 (by wr_omega) v).trans (congrArg (Wram.padList tN) hstepO.symm)
    · have hmk_ne : vMark.getD v 0 ≠ 1 := by rw [← hget]; exact hcond
      have hstepO : cylCompactOld vMark (v + 1) = cylCompactOld vMark v := by
        rw [cylCompactOld_succ, ite_neg_s1 hmk_ne, List.append_nil]
      have hstepN : cylCompactNew vMark tN (v + 1) = cylCompactNew vMark tN v := by
        rw [cylCompactNew, ite_neg_s1 hmk_ne]
      sep_apply (show Assn.list voPtr (Wram.padList tN (cylCompactOld vMark v)) =
          Assn.list voPtr (Wram.padList tN (cylCompactOld vMark (v + 1))) by rw [hstepO])
      sep_apply (show Assn.list vnPtr (cylCompactNew vMark tN v) =
          Assn.list vnPtr (cylCompactNew vMark tN (v + 1)) by rw [hstepN])
      sep_run
  · have hle := cylCompactOld_length_le vMark tN
    sep_apply (show Assn.list voPtr (Wram.padList tN (cylCompactOld vMark tN)) =
        Assn.list voPtr (cylCompactOld vMark tN) *
        Assn.free (voPtr + (cylCompactOld vMark tN).length) (tN - (cylCompactOld vMark tN).length) by
      rw [Wram.padList, Assn.list_append]; rfl)
    sep_step -- return cnt

/-! ## Section 2: `cylExtPrep` — filter `A_pad.insideEdges`, build `vOld/vNew`, emit `H_raw` -/

/-- Space (in words) of the `cylExtPrep` output buffer `buf`. -/
def cylExtPrepSpace (tN tM omLen cLen ehLen : ℕ) : ℕ :=
  ehLen + tM + 3 * tN + cylExtRawCap tM omLen cLen

/-- Bundled read-only input `(T, Ω_T, A_pad)` assertion for Stage 1/2 drivers. -/
def cylExtInputAssn (tPtr omPtr aPtr : ℕ) (T : Graph) (Ω_T : List ℕ) (A_pad : RimAnswer) : Assn :=
  Assn.list tPtr T.encode * Assn.list omPtr Ω_T * Assn.list aPtr A_pad.encode

/-- Bundled `cylExtPrep` outputs inside `[buf, buf + cylExtPrepSpace ...)`:
`ehFilt` (at `buf`), `ehMark` (at `buf + ehLen`), `vOld` (at `buf + ehLen + tM`),
`vNew` (at `buf + ehLen + tM + tN`), collapsed `vMark` (`tN`), and `H_raw.encode`
(at `buf + ehLen + tM + 3 * tN`). -/
def cylExtPrepBufAssn (buf : ℕ) (T : Graph) (Ω_T : List ℕ) (A_pad : RimAnswer) : Assn :=
  let ehLen := A_pad.insideEdges.length
  let ehFilt := A_pad.insideEdges.filter (· < T.m)
  let ehMark := markLtPrefix T.m A_pad.insideEdges ehLen
  let vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
  let vOld := cylCompactOld vMark T.n
  let vNew := cylCompactNew vMark T.n T.n
  let H_raw := cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length
  Assn.list buf ehFilt *
  Assn.block (buf + ehFilt.length) (ehLen - ehFilt.length) *
  Assn.list (buf + ehLen) ehMark *
  Assn.list (buf + ehLen + T.m) vOld *
  Assn.block (buf + ehLen + T.m + vOld.length) (T.n - vOld.length) *
  Assn.list (buf + ehLen + T.m + T.n) vNew *
  Assn.block (buf + ehLen + T.m + 2 * T.n) T.n *
  Assn.list (buf + ehLen + T.m + 3 * T.n) H_raw.encode *
  Assn.block (buf + ehLen + T.m + 3 * T.n + H_raw.encode.length)
    (cylExtRawCap T.m Ω_T.length A_pad.rim.length - H_raw.encode.length)

/-- Filter `A_pad.insideEdges`, build `vOld/vNew`, emit `H_raw`, and store `[ehFiltLen, nExt]` at `infoSlot`. -/
wram_def cylExtPrep (filtP marksP compP emitRawP : ℕ) (tPtr, aPtr, omPtr, omLen, buf, infoSlot) {
  tN := mem[tPtr]
  tM := mem[tPtr + 1]
  cLen := mem[aPtr]
  cPtr := aPtr + 1
  rePtr := cPtr + cLen
  reLen := mem[rePtr]
  wPtr := rePtr + 1 + reLen + 1
  wLen := mem[rePtr + 1 + reLen]
  ehLen := mem[wPtr + wLen]
  ehPtr := wPtr + wLen + 1
  ehMark := buf + ehLen
  vOld := ehMark + tM
  vNew := vOld + tN
  vMark := vNew + tN
  hRaw := vMark + tN
  ehFiltLen := filtP(ehPtr, ehLen, tM, buf, ehMark)
  x := marksP(tN, wPtr, wLen, cPtr, cLen, vMark)
  nExt := compP(vMark, tN, vOld, vNew)
  hRawEnd := emitRawP(tPtr, ehMark, vNew, nExt, omPtr, omLen, cPtr, cLen, hRaw)
  mem[infoSlot] := ehFiltLen
  mem[infoSlot + 1] := nExt
  return 0
}

def cylExtPrepSpec (w : ℕ) : Spec (Graph × List ℕ × RimAnswer) where
  pre := fun (T, Ω_T, A_pad) args => ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (buf : ℕ) (infoSlot : ℕ),
    ⌜args = [tPtr, aPtr, omPtr, Ω_T.length, buf, infoSlot] ∧
      (Society.mk T Ω_T).IsValid ∧
      (∀ v ∈ A_pad.rim, v < T.n) ∧ (∀ v ∈ A_pad.insideVerts, v < T.n) ∧
      tPtr + T.encode.length < 2 ^ w ∧ aPtr + A_pad.encode.length < 2 ^ w ∧
      omPtr + Ω_T.length < 2 ^ w ∧
      buf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length < 2 ^ w ∧
      infoSlot + 2 < 2 ^ w ∧ T.n + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad *
    Assn.free buf (cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length) *
    (infoSlot ↦ 0) * (infoSlot + 1 ↦ 0)
  post := fun (T, Ω_T, A_pad) args v => ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (buf : ℕ) (infoSlot : ℕ),
    let ehFiltLen := (A_pad.insideEdges.filter (· < T.m)).length
    let nExt := (cylCompactOld (extMarksList T.n A_pad.insideVerts A_pad.rim) T.n).length
    ⌜args = [tPtr, aPtr, omPtr, Ω_T.length, buf, infoSlot] ∧ v = 0⌝ *
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad *
    cylExtPrepBufAssn buf T Ω_T A_pad *
    (infoSlot ↦ ehFiltLen) * (infoSlot + 1 ↦ nExt)

theorem cylExtPrep_meets {w : ℕ} {p : Program} {f filtP marksP compP emitRawP : ℕ}
    (hp : p.procs[f]? = some (cylExtPrep filtP marksP compP emitRawP))
    (hfilt : Meets w p filtP ((cylFilterLtAndMarkSpec w).withCost fun x _ => 65 * x.1.length + 30))
    (hmarks : Meets w p marksP ((cylBuildExtMarksSpec w).withCost fun x _ =>
      35 * x.1 + 45 * x.2.1.length + 45 * x.2.2.length + 50))
    (hcomp : Meets w p compP ((cylCompactMarksSpec w).withCost fun x _ => 65 * x.length + 30))
    (hemit : Meets w p emitRawP ((cylEmitExtRawSpec w).withCost fun x _ =>
      120 * x.1.m + 100 * x.2.1.length + 100 * x.2.2.1.length + 200)) :
    Meets w p f ((cylExtPrepSpec w).withCost fun x _ =>
      let (T, Ω_T, A_pad) := x
      110 * T.n + 125 * T.m + 105 * Ω_T.length +
        150 * A_pad.rim.length + 50 * A_pad.insideVerts.length + 70 * A_pad.insideEdges.length + 450) := by
  sep_enter ⟨T, Ω_T, A_pad⟩ with hS hClt hWlt htFit haFit homFit hbufFit hinfoFit hn2Fit hw2
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtPrepSpec w).post (T, Ω_T, A_pad) [tPtr, aPtr, omPtr, Ω_T.length, buf, infoSlot] o.value) = postFn
  wr_set ehLen := A_pad.insideEdges.length
  wr_set ehFilt := A_pad.insideEdges.filter (· < T.m)
  wr_set ehMark := markLtPrefix T.m A_pad.insideEdges ehLen
  wr_set vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
  wr_set vOld := cylCompactOld vMark T.n
  wr_set vNew := cylCompactNew vMark T.n T.n
  have hA_len := length_rimAnswer_encode A_pad
  have hbuf' : buf + (ehLen + T.m + 3 * T.n + (2 + 2 * T.m + 4 * Ω_T.length + 4 * A_pad.rim.length)) < 2 ^ w := hbufFit
  sep_apply (show cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad =
      Assn.list tPtr T.encode * Assn.list omPtr Ω_T * Assn.list aPtr A_pad.encode from rfl)
  sep_apply Wram.list_encode_eq tPtr T
  sep_apply rimAnswer_encode_split aPtr A_pad
  have hbuf_sp : Assn.free buf (cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen) =
      Assn.free buf ehLen *
      Assn.free (buf + ehLen) T.m *
      Assn.free (buf + ehLen + T.m) T.n *
      Assn.free (buf + ehLen + T.m + T.n) T.n *
      Assn.free (buf + ehLen + T.m + 2 * T.n) T.n *
      Assn.free (buf + ehLen + T.m + 3 * T.n) (cylExtRawCap T.m Ω_T.length A_pad.rim.length) := by
    have hsp : cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen =
        ehLen + (T.m + (T.n + (T.n + (T.n + cylExtRawCap T.m Ω_T.length A_pad.rim.length)))) := by
      unfold cylExtPrepSpace; wr_omega
    rw [hsp]; repeat rw [free_split_s1]
    have h1 : buf + ehLen + T.m + T.n + T.n = buf + ehLen + T.m + 2 * T.n := by wr_omega
    have h2 : buf + ehLen + T.m + 2 * T.n + T.n = buf + ehLen + T.m + 3 * T.n := by wr_omega
    rw [h1, h2]; ac_rfl
  sep_apply hbuf_sp
  sep_step -- tN
  sep_step -- tM
  sep_apply (Wram.list_encode_eq tPtr T).symm
  sep_step -- cLen
  sep_step -- cPtr
  sep_step -- rePtr
  sep_step -- reLen
  sep_step -- wPtr
  sep_step -- wLen
  sep_step; have hehLen_eq : ehLen_1 = ehLen := hehLen_1
  subst hehLen_eq
  sep_step -- ehPtr
  sep_step -- ehMark
  sep_step; have hvOld_eq : vOld_1 = buf + ehLen + T.m := by wr_omega
  sep_step; have hvNew_eq : vNew_1 = buf + ehLen + T.m + T.n := by wr_omega
  sep_step; have hvMark_eq : vMark_1 = buf + ehLen + T.m + 2 * T.n := by wr_omega
  sep_step; have hhRaw_eq : hRaw = buf + ehLen + T.m + 3 * T.n := by wr_omega
  rw [hvOld_eq, hvNew_eq, hvMark_eq, hhRaw_eq]
  sep_step from (A_pad.insideEdges, T.m) -- ehFiltLen := filtP(...)
  subst ehFiltLen
  sep_step from (T.n, A_pad.insideVerts, A_pad.rim) -- x := marksP(...)
  have hvm_len : vMark.length = T.n := length_extMarksList ..
  sep_apply (show Assn.free (buf + ehLen + T.m) T.n = Assn.free (buf + ehLen + T.m) vMark.length by rw [hvm_len])
  sep_apply (show Assn.free (buf + ehLen + T.m + T.n) T.n = Assn.free (buf + ehLen + T.m + T.n) vMark.length by rw [hvm_len])
  sep_step from vMark -- nExt := compP(...)
  subst nExt
  have hvOld_len_eq : (cylCompactOld vMark vMark.length).length = vOld.length := by rw [hvm_len]
  rw [hvOld_len_eq]
  have hvn_len : vNew.length = T.n := cylCompactNew_length ..
  have hmk_len : ehMark.length = T.m := length_markLtPrefix ..
  have hvo_le : vOld.length ≤ T.n := cylCompactOld_length_le ..
  have hΩ_lt : ∀ v ∈ Ω_T, v < vNew.length := fun v hv => hvn_len ▸ hS.2.2 v hv
  have hC_lt' : ∀ v ∈ A_pad.rim, v < vNew.length := fun v hv => hvn_len ▸ hClt v hv
  have hT_val : T.IsValid := hS.1
  have hraw_cap_fit : buf + ehLen + T.m + 3 * T.n + cylExtRawCap T.m Ω_T.length A_pad.rim.length < 2 ^ w := by
    unfold cylExtRawCap; wr_omega
  sep_apply (show Assn.list (buf + ehLen + T.m + T.n) (cylCompactNew vMark vMark.length vMark.length) =
      Assn.list (buf + ehLen + T.m + T.n) vNew by rw [hvm_len])
  sep_step from (T, Ω_T, A_pad.rim, ehMark, vNew, vOld.length) -- hRawEnd := emitRawP(...)
  subst hRawEnd
  sep_step -- mem[infoSlot] := ehFiltLen
  sep_step -- mem[infoSlot + 1] := nExt
  sep_apply (rimAnswer_encode_split aPtr A_pad).symm
  sep_apply (show Assn.list tPtr T.encode * Assn.list omPtr Ω_T * Assn.list aPtr A_pad.encode =
      cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad from rfl)
  -- Collapse scratch pieces inside `cylExtPrepBufAssn`
  have hfl_le : ehFilt.length ≤ ehLen := List.length_filter_le ..
  sep_apply (show Assn.list buf (Wram.padList ehLen ehFilt) ≤
      Assn.list buf ehFilt * Assn.block (buf + ehFilt.length) (ehLen - ehFilt.length) by
    rw [Wram.padList, Assn.list_append]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (List.length_replicate ..)))
  sep_apply (Assn.list_le_block (a := buf + ehLen + T.m + 2 * T.n) (l := vMark) hvm_len)
  sep_apply (show Assn.free (buf + ehLen + T.m + (cylCompactOld vMark vMark.length).length)
      (vMark.length - (cylCompactOld vMark vMark.length).length) ≤
      Assn.block (buf + ehLen + T.m + vOld.length) (T.n - vOld.length) by
    rw [hvm_len]; exact Assn.list_le_block (List.length_replicate ..))
  sep_apply (show Assn.list (buf + ehLen + T.m) (cylCompactOld vMark vMark.length) =
      Assn.list (buf + ehLen + T.m) vOld by rw [hvm_len])
  sep_apply (show Assn.free (buf + ehLen + T.m + 3 * T.n + (cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length).encode.length)
      (cylExtRawCap T.m Ω_T.length A_pad.rim.length - (cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length).encode.length) ≤
      Assn.block (buf + ehLen + T.m + 3 * T.n + (cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length).encode.length)
      (cylExtRawCap T.m Ω_T.length A_pad.rim.length - (cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length).encode.length) from
    Assn.list_le_block (List.length_replicate ..))
  sep_apply (show
      Assn.list buf ehFilt * Assn.block (buf + ehFilt.length) (ehLen - ehFilt.length) *
      Assn.list (buf + ehLen) ehMark * Assn.list (buf + ehLen + T.m) vOld *
      Assn.block (buf + ehLen + T.m + vOld.length) (T.n - vOld.length) *
      Assn.list (buf + ehLen + T.m + T.n) vNew * Assn.block (buf + ehLen + T.m + 2 * T.n) T.n *
      Assn.list (buf + ehLen + T.m + 3 * T.n) (cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length).encode *
      Assn.block (buf + ehLen + T.m + 3 * T.n + (cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length).encode.length)
        (cylExtRawCap T.m Ω_T.length A_pad.rim.length - (cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length).encode.length) =
      cylExtPrepBufAssn buf T Ω_T A_pad by
    dsimp only [cylExtPrepBufAssn, ehLen, ehFilt, ehMark, vMark, vOld, vNew])
  subst hPost
  sep_step -- return 0

/-! ## Section 3: `cylExtPlanarA` — `incBuild`, `simpleShadow`, `incBuild`, `cylPlanarityAndFilter` -/

/-- Scratch space (in words) used by `cylExtPlanarA` for `H_raw` with `nExt + 2` vertices and
`≤ capE` edges. -/
def cylPlanarAScrSpace (nExt capE : ℕ) : ℕ :=
  (nExt + 3 + 4 * capE) + (2 + 3 * capE + (nExt + 2)) + (nExt + 3 + 4 * capE) +
    planaritySpace (nExt + 2) capE

/-- Build incidence lists for `H_raw` and compute its simple shadow `H_ext` at `hExt`, collapsing
all scratch except `Assn.list hExt H_ext.encode` into two `Assn.block`s. Returns `H_ext.m`. -/
wram_def cylExtShadow (incP shadP : ℕ) (hRawPtr, nExt, capE, hScr, hExt) {
  mRaw := mem[hRawPtr + 1]
  x := incP(hRawPtr, hScr)
  x := shadP(hScr, hScr + nExt + 3, hScr + nExt + 3 + mRaw + mRaw, nExt + 2, mRaw, hExt)
  mExt := mem[hExt + 1]
  return mExt
}

def cylExtShadowSpec (w : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (H_raw, nExt, capE) args => ⨆ (hRawPtr : ℕ) (hScr : ℕ) (hExt : ℕ),
    ⌜args = [hRawPtr, nExt, capE, hScr, hExt] ∧
      H_raw.IsValid ∧ H_raw.n = nExt + 2 ∧ H_raw.m ≤ capE ∧
      hRawPtr + H_raw.encode.length < 2 ^ w ∧
      hScr + (nExt + 3 + 4 * capE) < 2 ^ w ∧
      hExt + (2 + 3 * capE + (nExt + 2)) < 2 ^ w ∧ 4 * capE + 4 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list hRawPtr H_raw.encode *
    Assn.free hScr (nExt + 3 + 4 * capE) *
    Assn.free hExt (2 + 3 * capE + (nExt + 2))
  post := fun (H_raw, nExt, capE) args v =>
    ⨆ (hRawPtr : ℕ) (hScr : ℕ) (hExt : ℕ) (H_ext : Graph),
    ⌜args = [hRawPtr, nExt, capE, hScr, hExt] ∧
      v = H_ext.m ∧ (∃ shOrigE, Wram.IsSimpleShadow H_raw H_ext shOrigE) ∧ H_ext.m ≤ H_raw.m⌝ *
    Assn.list hRawPtr H_raw.encode *
    Assn.block hScr (nExt + 3 + 4 * capE) *
    Assn.list hExt H_ext.encode *
    Assn.block (hExt + H_ext.encode.length) (2 + 3 * capE + (nExt + 2) - H_ext.encode.length)

private lemma cylExtShadow_collapse_tail {hExt nExt capE : ℕ} {H_raw H_ext : Graph} {shOrigE : List ℕ}
    (hRaw_n : H_raw.n = nExt + 2) (hRaw_m : H_raw.m ≤ capE)
    (hSh : Wram.IsSimpleShadow H_raw H_ext shOrigE) (hExt_m : H_ext.m ≤ H_raw.m) :
    Assn.block (hExt + 1 + 1 + (H_ext.m + H_ext.m)) (H_raw.m + H_raw.m - (H_ext.m + H_ext.m)) *
    Assn.list (hExt + 1 + 1 + (H_raw.m + H_raw.m)) shOrigE *
    Assn.block (hExt + 1 + 1 + (H_raw.m + H_raw.m) + H_ext.m) (H_raw.m - H_ext.m) *
    Assn.block (hExt + 1 + 1 + (H_raw.m + H_raw.m) + H_raw.m) H_raw.n *
    Assn.free (hExt + (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n)) (3 * capE - 3 * H_raw.m) ≤
    Assn.block (hExt + H_ext.encode.length) (2 + 3 * capE + (nExt + 2) - H_ext.encode.length) := by
  have hEnc : H_ext.encode.length = 2 + 2 * H_ext.m := graph_encode_len_s1 H_ext
  have h4 := Assn.list_le_block (a := hExt + 1 + 1 + (H_raw.m + H_raw.m)) (l := shOrigE) hSh.2.2.2.1
  have h5 := Assn.free_le_block (hExt + (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n)) (3 * capE - 3 * H_raw.m)
  calc _ ≤ Assn.block (hExt + 1 + 1 + (H_ext.m + H_ext.m)) (H_raw.m + H_raw.m - (H_ext.m + H_ext.m)) *
        Assn.block (hExt + 1 + 1 + (H_raw.m + H_raw.m)) H_ext.m *
        Assn.block (hExt + 1 + 1 + (H_raw.m + H_raw.m) + H_ext.m) (H_raw.m - H_ext.m) *
        Assn.block (hExt + 1 + 1 + (H_raw.m + H_raw.m) + H_raw.m) H_raw.n *
        Assn.block (hExt + (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n)) (3 * capE - 3 * H_raw.m) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h4) le_rfl) le_rfl) h5
    _ = _ := by
      rw [block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega)]
      rw [hEnc]; congr 1
      · wr_omega
      · rw [hRaw_n]; wr_omega

theorem cylExtShadow_meets {w : ℕ} {p : Program} {f incP shadP : ℕ}
    (hp : p.procs[f]? = some (cylExtShadow incP shadP))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hshad : Meets w p shadP ((Wram.simpleShadowSpec w).withCost fun x _ => Wram.simpleShadowCost x.1.n x.1.m)) :
    Meets w p f ((cylExtShadowSpec w).withCost fun x _ => 800 * (x.2.1 + x.2.2 + 3) + 500) := by
  sep_enter ⟨H_raw, nExt, capE⟩ with hRaw_val hRaw_n hRaw_m hrawFit hscrFit hextFit h4c hw3
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtShadowSpec w).post (H_raw, nExt, capE) [hRawPtr, nExt, capE, hScr, hExt] o.value) = postFn
  sep_apply Wram.list_encode_eq hRawPtr H_raw
  sep_step -- mRaw := mem[hRawPtr + 1]
  sep_apply (Wram.list_encode_eq hRawPtr H_raw).symm
  sep_apply (show Assn.free hScr (nExt + 3 + 4 * capE) =
      Assn.free hScr (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m)) *
      Assn.free (hScr + (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m))) (4 * capE - 4 * H_raw.m) by
    conv_lhs => rw [show nExt + 3 + 4 * capE =
      (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m)) + (4 * capE - 4 * H_raw.m) by rw [hRaw_n]; wr_omega]
    exact free_split_s1 ..)
  apply SE.pull_free_to_tank (a := hScr) (n := H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m))
  sep_apply (show Assn.tank hScr (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m)) =
      Assn.tank hScr (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m) + 0) by simp)
  have hraw2 : hRawPtr + 1 + 1 < 2 ^ w := by have := graph_encode_len_s1 H_raw; wr_omega
  sep_step from (H_raw, 0) -- incP(hRawPtr, hScr)
  sep_apply (show Assn.tank (hScr + (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m))) 0 = 1 by
    simp [Assn.tank, Assn.free])
  sep_apply (show Assn.free hExt (2 + 3 * capE + (nExt + 2)) =
      Assn.free hExt (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n) *
      Assn.free (hExt + (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n)) (3 * capE - 3 * H_raw.m) by
    conv_lhs => rw [show 2 + 3 * capE + (nExt + 2) =
      (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n) + (3 * capE - 3 * H_raw.m) by rw [hRaw_n]; wr_omega]
    exact free_split_s1 ..)
  apply SE.pull_free_to_tank (a := hExt) (n := 1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n)
  sep_apply (show Assn.tank hExt (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n) =
      Assn.tank hExt (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n + 0) by simp)
  have hshad_a1 : hScr + nExt + 3 = hScr + H_raw.n + 1 := by rw [hRaw_n]; wr_omega
  have hshad_a2 : hScr + nExt + 3 + H_raw.m + H_raw.m = hScr + H_raw.n + 1 + (H_raw.m + H_raw.m) := by
    rw [hRaw_n]; wr_omega
  unfold Wram.simpleShadowSpec Wram.simpleShadowAssn at hshad
  sep_step from (H_raw, 0) with _ hSh hExt_m -- shadP(...)
  sep_apply (show Assn.tank (hExt + (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n)) 0 = 1 by
    simp [Assn.tank, Assn.free])
  sep_apply Wram.list_encode_eq hExt G'
  sep_step -- mExt := mem[hExt + 1]
  sep_apply (Wram.list_encode_eq hExt G').symm
  sep_apply (show Wram.incAssn hScr (hScr + nExt + 3) (hScr + nExt + 3 + H_raw.m + H_raw.m) H_raw *
      Assn.free (hScr + (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m))) (4 * capE - 4 * H_raw.m) ≤
      Assn.block hScr (nExt + 3 + 4 * capE) by
    rw [hshad_a1, show hScr + H_raw.n + 1 + H_raw.m + H_raw.m = hScr + H_raw.n + 1 + (H_raw.m + H_raw.m) by wr_omega]
    calc _ ≤ Assn.block hScr (H_raw.n + 1 + 4 * H_raw.m) *
          Assn.block (hScr + (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m))) (4 * capE - 4 * H_raw.m) :=
        Assn.mul_le_mul_of_le (incAssn_le_block_s1 hRaw_val) (Assn.free_le_block _ _)
      _ = Assn.block hScr (nExt + 3 + 4 * capE) := by
        rw [block_merge_s1 (by wr_omega)]; congr 1; rw [hRaw_n]; wr_omega)
  sep_apply (cylExtShadow_collapse_tail hRaw_n hRaw_m hSh hExt_m)
  have hcost : Wram.incBuildCost H_raw.n H_raw.m + Wram.simpleShadowCost H_raw.n H_raw.m +
      (H_raw.n + 1 + (H_raw.m + H_raw.m) + (H_raw.m + H_raw.m)) +
      (1 + 1 + (H_raw.m + H_raw.m) + H_raw.m + H_raw.n) + 120 ≤ 800 * (nExt + capE + 3) + 500 := by
    unfold Wram.incBuildCost Wram.simpleShadowCost; rw [hRaw_n]; wr_omega
  have hShEx : ∃ shOrigE, Wram.IsSimpleShadow H_raw G' shOrigE := ⟨origE, hSh⟩
  subst hPost
  sep_step -- return mExt

/-- Build incidence lists for `H_ext` and run `cylPlanarityAndFilter`, collapsing `inc2` and `hPl`
into `Assn.block` and returning `P_0.m`. -/
wram_def cylExtPlanarCore (incP planP : ℕ) (hExt, nExt, mExt, capE, inc2, hPl, p0Buf) {
  x := incP(hExt, inc2)
  m0 := planP(inc2, inc2 + nExt + 3, inc2 + nExt + 3 + mExt + mExt, nExt, mExt, hPl, p0Buf)
  return m0
}

/-- Parameter bundle for `cylExtPlanarCoreSpec`. -/
structure CylPlanarCoreData where
  T : Graph
  Ω_T : List ℕ
  d : ℕ
  A : RimAnswer
  nExt : ℕ
  vOldArr : List ℕ
  vNewArr : List ℕ
  H_ext : Graph
  capE : ℕ

def cylExtPlanarCoreSpec (w : ℕ) : Spec CylPlanarCoreData where
  pre := fun x args => ⨆ (hExt : ℕ) (inc2 : ℕ) (hPl : ℕ) (p0Buf : ℕ),
    ⌜args = [hExt, x.nExt, x.H_ext.m, x.capE, inc2, hPl, p0Buf] ∧
      (Society.mk x.T x.Ω_T).IsValid ∧ 4 ≤ x.Ω_T.length ∧ FourNeighbourOff x.T x.Ω_T ∧
      x.A.IsValid x.T x.Ω_T x.d ∧
      IsCylExtGraph x.T x.Ω_T x.A x.nExt (fun i => x.vOldArr.getD i 0) (fun u => x.vNewArr.getD u 0) x.H_ext ∧
      x.H_ext.IsValid ∧ x.H_ext.n = x.nExt + 2 ∧ x.H_ext.m ≤ x.capE ∧
      hExt + x.H_ext.encode.length < 2 ^ w ∧
      inc2 + (x.nExt + 3 + 4 * x.capE) < 2 ^ w ∧
      hPl + planaritySpace (x.nExt + 2) x.capE < 2 ^ w ∧
      p0Buf + p0BufSpace x.nExt x.capE < 2 ^ w ∧
      inc2 + (x.nExt + 3 + 4 * x.capE) ≤ hPl ∧
      (hPl + planaritySpace (x.nExt + 2) x.capE ≤ p0Buf ∨ p0Buf + p0BufSpace x.nExt x.capE ≤ hPl) ∧
      4 * x.capE + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list hExt x.H_ext.encode *
    Assn.free inc2 (x.nExt + 3 + 4 * x.capE) *
    Assn.free hPl (planaritySpace (x.nExt + 2) x.capE) *
    Assn.free p0Buf (p0BufSpace x.nExt x.capE)
  post := fun x args v => ⨆ (hExt : ℕ) (inc2 : ℕ) (hPl : ℕ) (p0Buf : ℕ) (P_0 : PosRot),
    ⌜args = [hExt, x.nExt, x.H_ext.m, x.capE, inc2, hPl, p0Buf] ∧
      v = P_0.m ∧ P_0.m ≤ x.H_ext.m ∧
      CylP0Props x.T x.Ω_T x.d x.A x.nExt (fun i => x.vOldArr.getD i 0) (fun u => x.vNewArr.getD u 0) P_0⌝ *
    Assn.list hExt x.H_ext.encode *
    Assn.block inc2 (x.nExt + 3 + 4 * x.capE) *
    Assn.block hPl (planaritySpace (x.nExt + 2) x.capE) *
    posRotBufAssn p0Buf x.nExt x.H_ext.m P_0 *
    Assn.block (p0Buf + p0BufSpace x.nExt x.H_ext.m) (p0BufSpace x.nExt x.capE - p0BufSpace x.nExt x.H_ext.m)

theorem cylExtPlanarCore_meets {w : ℕ} {p : Program} {f incP planP : ℕ}
    (hp : p.procs[f]? = some (cylExtPlanarCore incP planP))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hplan : Meets w p planP ((cylPlanarityAndFilterSpec w).withCost fun x _ =>
      8200 * (x.2.2.2.2.1 + x.2.2.2.2.2.2.2.m + 3))) :
    Meets w p f ((cylExtPlanarCoreSpec w).withCost fun x _ => 8600 * (x.nExt + x.capE + 3) + 600) := by
  sep_enter x with
    hS hΩ4 h4n hA hCylExt hExt_val hExt_n hExt_m hextFit hincFit hplFit hp0Fit hdisj_inc hdisj h4c hw4
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtPlanarCoreSpec w).post x [hExt, x.nExt, x.H_ext.m, x.capE, inc2, hPl, p0Buf] o.value) = postFn
  sep_apply (show Assn.free inc2 (x.nExt + 3 + 4 * x.capE) =
      Assn.free inc2 (x.H_ext.n + 1 + (x.H_ext.m + x.H_ext.m) + (x.H_ext.m + x.H_ext.m)) *
      Assn.free (inc2 + (x.H_ext.n + 1 + (x.H_ext.m + x.H_ext.m) + (x.H_ext.m + x.H_ext.m))) (4 * x.capE - 4 * x.H_ext.m) by
    conv_lhs => rw [show x.nExt + 3 + 4 * x.capE =
      (x.H_ext.n + 1 + (x.H_ext.m + x.H_ext.m) + (x.H_ext.m + x.H_ext.m)) + (4 * x.capE - 4 * x.H_ext.m) by rw [hExt_n]; wr_omega]
    exact free_split_s1 ..)
  apply SE.pull_free_to_tank (a := inc2) (n := x.H_ext.n + 1 + (x.H_ext.m + x.H_ext.m) + (x.H_ext.m + x.H_ext.m))
  sep_apply (show Assn.tank inc2 (x.H_ext.n + 1 + (x.H_ext.m + x.H_ext.m) + (x.H_ext.m + x.H_ext.m)) =
      Assn.tank inc2 (x.H_ext.n + 1 + (x.H_ext.m + x.H_ext.m) + (x.H_ext.m + x.H_ext.m) + 0) by simp)
  have hext2 : hExt + 1 + 1 < 2 ^ w := by have := graph_encode_len_s1 x.H_ext; wr_omega
  sep_step from (x.H_ext, 0) -- incP(hExt, inc2)
  sep_apply (show Assn.tank (inc2 + (x.H_ext.n + 1 + (x.H_ext.m + x.H_ext.m) + (x.H_ext.m + x.H_ext.m))) 0 = 1 by
    simp [Assn.tank, Assn.free])
  have hpl_le : planaritySpace (x.nExt + 2) x.H_ext.m ≤ planaritySpace (x.nExt + 2) x.capE := by
    unfold planaritySpace; wr_omega
  have hp0_le : p0BufSpace x.nExt x.H_ext.m ≤ p0BufSpace x.nExt x.capE := by
    unfold p0BufSpace; wr_omega
  sep_apply (show Assn.free hPl (planaritySpace (x.nExt + 2) x.capE) =
      Assn.free hPl (planaritySpace (x.nExt + 2) x.H_ext.m) *
      Assn.free (hPl + planaritySpace (x.nExt + 2) x.H_ext.m)
        (planaritySpace (x.nExt + 2) x.capE - planaritySpace (x.nExt + 2) x.H_ext.m) by
    rw [← free_split_s1, Nat.add_sub_of_le hpl_le])
  sep_apply (show Assn.free p0Buf (p0BufSpace x.nExt x.capE) =
      Assn.free p0Buf (p0BufSpace x.nExt x.H_ext.m) *
      Assn.free (p0Buf + p0BufSpace x.nExt x.H_ext.m) (p0BufSpace x.nExt x.capE - p0BufSpace x.nExt x.H_ext.m) by
    rw [← free_split_s1, Nat.add_sub_of_le hp0_le])
  have hinc2_a1 : inc2 + x.nExt + 3 = inc2 + x.H_ext.n + 1 := by rw [hExt_n]; wr_omega
  have hinc2_a2 : inc2 + x.nExt + 3 + x.H_ext.m + x.H_ext.m = inc2 + x.H_ext.n + 1 + (x.H_ext.m + x.H_ext.m) := by
    rw [hExt_n]; wr_omega
  have hdisj_pl_p0 : hPl + planaritySpace (x.nExt + 2) x.H_ext.m ≤ p0Buf ∨
      p0Buf + p0BufSpace x.nExt x.H_ext.m ≤ hPl := by
    rcases hdisj with h1 | h2
    · left; wr_omega
    · right; wr_omega
  sep_step from (x.T, x.Ω_T, x.d, x.A, x.nExt, (fun i => x.vOldArr.getD i 0),
      (fun u => x.vNewArr.getD u 0), x.H_ext) with hm0_le hP0_props -- m0 := planP(...)
  sep_apply (show Wram.incAssn inc2 (inc2 + x.H_ext.n + 1) (inc2 + x.H_ext.n + 1 + (x.H_ext.m + x.H_ext.m)) x.H_ext *
      Assn.free (inc2 + (x.H_ext.n + 1 + (x.H_ext.m + x.H_ext.m) + (x.H_ext.m + x.H_ext.m))) (4 * x.capE - 4 * x.H_ext.m) ≤
      Assn.block inc2 (x.nExt + 3 + 4 * x.capE) by
    calc _ ≤ Assn.block inc2 (x.H_ext.n + 1 + 4 * x.H_ext.m) *
          Assn.block (inc2 + (x.H_ext.n + 1 + (x.H_ext.m + x.H_ext.m) + (x.H_ext.m + x.H_ext.m))) (4 * x.capE - 4 * x.H_ext.m) :=
        Assn.mul_le_mul_of_le (incAssn_le_block_s1 hExt_val) (Assn.free_le_block _ _)
      _ = Assn.block inc2 (x.nExt + 3 + 4 * x.capE) := by
        rw [block_merge_s1 (by wr_omega)]; congr 1; rw [hExt_n]; wr_omega)
  sep_apply (show Assn.block hPl (planaritySpace (x.nExt + 2) x.H_ext.m) *
      Assn.free (hPl + planaritySpace (x.nExt + 2) x.H_ext.m)
        (planaritySpace (x.nExt + 2) x.capE - planaritySpace (x.nExt + 2) x.H_ext.m) ≤
      Assn.block hPl (planaritySpace (x.nExt + 2) x.capE) by
    calc _ ≤ Assn.block hPl (planaritySpace (x.nExt + 2) x.H_ext.m) *
          Assn.block (hPl + planaritySpace (x.nExt + 2) x.H_ext.m)
            (planaritySpace (x.nExt + 2) x.capE - planaritySpace (x.nExt + 2) x.H_ext.m) :=
        Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)
      _ = Assn.block hPl (planaritySpace (x.nExt + 2) x.capE) := by
        rw [block_merge_s1 rfl, Nat.add_sub_of_le hpl_le])
  sep_apply (Assn.free_le_block (p0Buf + p0BufSpace x.nExt x.H_ext.m)
    (p0BufSpace x.nExt x.capE - p0BufSpace x.nExt x.H_ext.m))
  have hcost : Wram.incBuildCost x.H_ext.n x.H_ext.m +
      (x.H_ext.n + 1 + (x.H_ext.m + x.H_ext.m) + (x.H_ext.m + x.H_ext.m)) +
      8200 * (x.nExt + x.H_ext.m + 3) + 120 ≤ 8600 * (x.nExt + x.capE + 3) + 600 := by
    unfold Wram.incBuildCost; rw [hExt_n]; wr_omega
  subst hPost
  sep_step -- return m0

/-- Run `cylExtShadow` and `cylExtPlanarCore` on `H_raw`, storing `H_ext.m` in `mem[mExtSlot]`
and returning `P_0.m`. -/
wram_def cylExtPlanarA (shadWrapP coreP : ℕ) (hRawPtr, nExt, capE, hScr, p0Buf, mExtSlot) {
  hExt := hScr + nExt + 3 + 4 * capE
  inc2 := hExt + 2 + 3 * capE + nExt + 2
  hPl := inc2 + nExt + 3 + 4 * capE
  mExt := shadWrapP(hRawPtr, nExt, capE, hScr, hExt)
  m0 := coreP(hExt, nExt, mExt, capE, inc2, hPl, p0Buf)
  mem[mExtSlot] := mExt
  return m0
}

/-- Parameter bundle for `cylExtPlanarASpec`. -/
structure CylPlanarAData where
  T : Graph
  Ω_T : List ℕ
  d : ℕ
  A : RimAnswer
  nExt : ℕ
  vOldArr : List ℕ
  vNewArr : List ℕ
  ehMark : List ℕ
  capE : ℕ

def cylExtPlanarASpec (w : ℕ) : Spec CylPlanarAData where
  pre := fun x args => ⨆ (hRawPtr : ℕ) (hScr : ℕ) (p0Buf : ℕ) (mExtSlot : ℕ),
    let H_raw := cylExtRawGraph x.T x.Ω_T x.A.rim x.ehMark x.vNewArr x.nExt
    ⌜args = [hRawPtr, x.nExt, x.capE, hScr, p0Buf, mExtSlot] ∧
      (Society.mk x.T x.Ω_T).IsValid ∧ 4 ≤ x.Ω_T.length ∧ FourNeighbourOff x.T x.Ω_T ∧
      x.A.IsValid x.T x.Ω_T x.d ∧ H_raw.m ≤ x.capE ∧
      (∀ i < x.nExt, x.vOldArr.getD i 0 ∈ cylExtVerts x.T x.A) ∧
      (∀ i < x.nExt, x.vNewArr.getD (x.vOldArr.getD i 0) 0 = i) ∧
      (∀ v ∈ cylExtVerts x.T x.A,
        x.vNewArr.getD v 0 < x.nExt ∧ x.vOldArr.getD (x.vNewArr.getD v 0) 0 = v) ∧
      (∀ j < x.T.m, x.ehMark.getD j 0 = 0 ↔ j ∉ x.A.insideEdges) ∧
      hRawPtr + H_raw.encode.length < 2 ^ w ∧
      hScr + cylPlanarAScrSpace x.nExt x.capE < 2 ^ w ∧
      p0Buf + p0BufSpace x.nExt x.capE < 2 ^ w ∧
      (hScr + cylPlanarAScrSpace x.nExt x.capE ≤ p0Buf ∨ p0Buf + p0BufSpace x.nExt x.capE ≤ hScr) ∧
      mExtSlot < 2 ^ w ∧ 4 * x.capE + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list hRawPtr H_raw.encode *
    Assn.free hScr (cylPlanarAScrSpace x.nExt x.capE) *
    Assn.free p0Buf (p0BufSpace x.nExt x.capE) * (mExtSlot ↦ 0)
  post := fun x args v => ⨆ (hRawPtr : ℕ) (hScr : ℕ) (p0Buf : ℕ) (mExtSlot : ℕ) (mExt : ℕ) (P_0 : PosRot),
    let H_raw := cylExtRawGraph x.T x.Ω_T x.A.rim x.ehMark x.vNewArr x.nExt
    ⌜args = [hRawPtr, x.nExt, x.capE, hScr, p0Buf, mExtSlot] ∧
      v = P_0.m ∧ P_0.m ≤ mExt ∧ mExt ≤ x.capE ∧
      CylP0Props x.T x.Ω_T x.d x.A x.nExt (fun i => x.vOldArr.getD i 0) (fun u => x.vNewArr.getD u 0) P_0⌝ *
    Assn.list hRawPtr H_raw.encode *
    Assn.block hScr (cylPlanarAScrSpace x.nExt x.capE) *
    posRotBufAssn p0Buf x.nExt mExt P_0 *
    Assn.block (p0Buf + p0BufSpace x.nExt mExt) (p0BufSpace x.nExt x.capE - p0BufSpace x.nExt mExt) *
    (mExtSlot ↦ mExt)

theorem cylExtPlanarA_meets {w : ℕ} {p : Program} {f shadWrapP coreP : ℕ}
    (hp : p.procs[f]? = some (cylExtPlanarA shadWrapP coreP))
    (hshadW : Meets w p shadWrapP ((cylExtShadowSpec w).withCost fun x _ => 800 * (x.2.1 + x.2.2 + 3) + 500))
    (hcore : Meets w p coreP ((cylExtPlanarCoreSpec w).withCost fun x _ => 8600 * (x.nExt + x.capE + 3) + 600)) :
    Meets w p f ((cylExtPlanarASpec w).withCost fun x _ =>
      9600 * (x.nExt + x.capE + 3) + 1500) := by
  sep_enter x with
    hS hΩ4 h4n hA hRaw_m hvOld_mem hvNew_vOld hvOld_vNew hehMark hrawFit hscrFit hp0Fit hdisj hmSlot h4c hw4
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtPlanarASpec w).post x [hRawPtr, x.nExt, x.capE, hScr, p0Buf, mExtSlot] o.value) = postFn
  wr_set H_raw := cylExtRawGraph x.T x.Ω_T x.A.rim x.ehMark x.vNewArr x.nExt
  have hRaw_n : H_raw.n = x.nExt + 2 := rfl
  have hRaw_val : H_raw.IsValid := cylExtRawGraph_isValid hS hA (fun v hv => (hvOld_vNew v hv).1) hehMark
  have hscr_unfold : hScr + ((x.nExt + 3 + 4 * x.capE) + (2 + 3 * x.capE + (x.nExt + 2)) +
      (x.nExt + 3 + 4 * x.capE) + 64 * (x.nExt + 2 + x.capE + 2)) < 2 ^ w := hscrFit
  wr_set hExtPtr := hScr + x.nExt + 3 + 4 * x.capE
  wr_set inc2Ptr := hExtPtr + 2 + 3 * x.capE + x.nExt + 2
  wr_set hPlPtr := inc2Ptr + x.nExt + 3 + 4 * x.capE
  have hscr_sp : Assn.free hScr (cylPlanarAScrSpace x.nExt x.capE) =
      Assn.free hScr (x.nExt + 3 + 4 * x.capE) *
      Assn.free hExtPtr (2 + 3 * x.capE + (x.nExt + 2)) *
      Assn.free inc2Ptr (x.nExt + 3 + 4 * x.capE) *
      Assn.free hPlPtr (planaritySpace (x.nExt + 2) x.capE) := by
    have h1 : cylPlanarAScrSpace x.nExt x.capE =
        (x.nExt + 3 + 4 * x.capE) + ((2 + 3 * x.capE + (x.nExt + 2)) +
          ((x.nExt + 3 + 4 * x.capE) + planaritySpace (x.nExt + 2) x.capE)) := by
      unfold cylPlanarAScrSpace; wr_omega
    have hs1 := free_split_s1 hScr (x.nExt + 3 + 4 * x.capE)
      ((2 + 3 * x.capE + (x.nExt + 2)) + ((x.nExt + 3 + 4 * x.capE) + planaritySpace (x.nExt + 2) x.capE))
    have hs2 := free_split_s1 hExtPtr (2 + 3 * x.capE + (x.nExt + 2))
      ((x.nExt + 3 + 4 * x.capE) + planaritySpace (x.nExt + 2) x.capE)
    have hs3 := free_split_s1 inc2Ptr (x.nExt + 3 + 4 * x.capE) (planaritySpace (x.nExt + 2) x.capE)
    have ha1 : hScr + (x.nExt + 3 + 4 * x.capE) = hExtPtr := by dsimp only [hExtPtr]; wr_omega
    have ha2 : hExtPtr + (2 + 3 * x.capE + (x.nExt + 2)) = inc2Ptr := by dsimp only [inc2Ptr]; wr_omega
    have ha3 : inc2Ptr + (x.nExt + 3 + 4 * x.capE) = hPlPtr := by dsimp only [hPlPtr]; wr_omega
    rw [h1, hs1, ha1, hs2, ha2, hs3, ha3]; ac_rfl
  sep_apply hscr_sp
  sep_step; have hhExt_eq : hExt = hExtPtr := by dsimp only [hExtPtr]; wr_omega
  sep_step; have hinc2_eq : inc2 = inc2Ptr := by dsimp only [inc2Ptr, hExtPtr]; wr_omega
  sep_step; have hhPl_eq : hPl = hPlPtr := by dsimp only [hPlPtr, inc2Ptr, hExtPtr]; wr_omega
  rw [hhExt_eq, hinc2_eq, hhPl_eq]
  sep_step from (H_raw, x.nExt, x.capE) with hShEx hExt_m -- mExt := shadWrapP(...)
  obtain ⟨shOrigE, hSh⟩ := hShEx
  have hExt_n : H_ext.n = x.nExt + 2 := hSh.1.trans hRaw_n
  have hExt_val : H_ext.IsValid := hSh.2.1.1
  have hCylExt : IsCylExtGraph x.T x.Ω_T x.A x.nExt (fun i => x.vOldArr.getD i 0) (fun u => x.vNewArr.getD u 0) H_ext :=
    simpleShadow_cylExtRaw_isCylExtGraph hS hΩ4 hA hvOld_mem hvNew_vOld hvOld_vNew hehMark hSh
  have hEnc_le : H_ext.encode.length ≤ 2 + 3 * x.capE + (x.nExt + 2) := by
    rw [graph_encode_len_s1]; wr_omega
  have hplFit : hPlPtr + planaritySpace (x.nExt + 2) x.capE < 2 ^ w := by
    dsimp only [hPlPtr, inc2Ptr, hExtPtr]; unfold planaritySpace; wr_omega
  have hdisj_inc : inc2Ptr + (x.nExt + 3 + 4 * x.capE) ≤ hPlPtr := by
    dsimp only [hPlPtr]; wr_omega
  have hdisj_pl : hPlPtr + planaritySpace (x.nExt + 2) x.capE ≤ p0Buf ∨ p0Buf + p0BufSpace x.nExt x.capE ≤ hPlPtr := by
    rcases hdisj with h1 | h2
    · left; unfold cylPlanarAScrSpace at h1; dsimp only [hPlPtr, inc2Ptr, hExtPtr]; wr_omega
    · right; dsimp only [hPlPtr, inc2Ptr, hExtPtr]; wr_omega
  sep_step from ⟨x.T, x.Ω_T, x.d, x.A, x.nExt, x.vOldArr, x.vNewArr, H_ext, x.capE⟩ with hm0_le hP0_props -- m0 := coreP(...)
  sep_step -- mem[mExtSlot] := mExt
  sep_apply (show
      Assn.block hScr (x.nExt + 3 + 4 * x.capE) *
      Assn.list hExtPtr H_ext.encode *
      Assn.block (hExtPtr + H_ext.encode.length) (2 + 3 * x.capE + (x.nExt + 2) - H_ext.encode.length) *
      Assn.block inc2Ptr (x.nExt + 3 + 4 * x.capE) *
      Assn.block hPlPtr (planaritySpace (x.nExt + 2) x.capE) ≤
      Assn.block hScr (cylPlanarAScrSpace x.nExt x.capE) by
    have hbE := Assn.list_le_block (a := hExtPtr) (l := H_ext.encode) rfl
    calc _ ≤ Assn.block hScr (x.nExt + 3 + 4 * x.capE) *
          Assn.block hExtPtr H_ext.encode.length *
          Assn.block (hExtPtr + H_ext.encode.length) (2 + 3 * x.capE + (x.nExt + 2) - H_ext.encode.length) *
          Assn.block inc2Ptr (x.nExt + 3 + 4 * x.capE) *
          Assn.block hPlPtr (planaritySpace (x.nExt + 2) x.capE) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le le_rfl hbE) le_rfl) le_rfl) le_rfl
      _ = _ := by
        rw [block_merge_s1 (by dsimp only [hExtPtr]; wr_omega), block_merge_s1 (by wr_omega),
          block_merge_s1 (by dsimp only [inc2Ptr, hExtPtr]; wr_omega),
          block_merge_s1 (by dsimp only [hPlPtr, inc2Ptr, hExtPtr]; wr_omega)]
        congr 1; unfold cylPlanarAScrSpace; wr_omega)
  subst hPost
  sep_step -- return m0

/-! ## Section 4: `cylExtPlanarB` — find outer boundary cycle `(d_out, ev_out)` and inner boundary
cycle `(d_in, ev_in)` -/

/-- Unpack the 4 read-only `P_0` arrays needed by `cylFindOuterRim`, `markOuterEven`, `cylFindInnerRim`
from `posRotBufAssn p0Buf nExt mExt P_0`, keeping the untouched pieces in a single opaque remainder. -/
private def cylPosRotBufRestAssn (p0Buf nExt mExt : ℕ) (P_0 : PosRot) : Assn :=
  ⌜P_0.n = nExt ∧ P_0.m ≤ mExt⌝ *
  Assn.list p0Buf (edgeCells P_0.ends) *
  Assn.block (p0Buf + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
  Assn.block (p0Buf + 2 * mExt + nExt + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
  Assn.block (p0Buf + 4 * mExt + nExt + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
  Assn.list (p0Buf + 6 * mExt + nExt + 1) (posRotPrevList P_0) *
  Assn.block (p0Buf + 6 * mExt + nExt + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
  Assn.block (p0Buf + 8 * mExt + nExt + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
  Assn.block (p0Buf + 10 * mExt + nExt + 1) (nExt + mExt + 4)

private lemma cylPosRotBufAssn_split_4 (p0Buf nExt mExt : ℕ) (P_0 : PosRot) :
    posRotBufAssn p0Buf nExt mExt P_0 =
      cylPosRotBufRestAssn p0Buf nExt mExt P_0 *
      Assn.list (p0Buf + 2 * mExt) (posRotOffsets P_0) *
      Assn.list (p0Buf + 2 * mExt + nExt + 1) P_0.rot.flatten *
      Assn.list (p0Buf + 4 * mExt + nExt + 1) (posRotNextList P_0) *
      Assn.list (p0Buf + 8 * mExt + nExt + 1) (posRotOrigList P_0) := by
  unfold posRotBufAssn cylPosRotBufRestAssn; ac_rfl

/-- Mark the outer face even-orbit darts in `isOutBuf` given packed `rOut = 2 * dOut + evOut`. -/
wram_def cylMarkOuterFromPack (markOutP : ℕ) (p0Next, rOut, omLen, isOutBuf) {
  dOut := rOut / 2
  evOut := rOut % 2
  if evOut == 1 {
    x := markOutP(p0Next, dOut, omLen, isOutBuf)
    return 0
  } else {
    if dOut % 2 == 0 {
      x := markOutP(p0Next, dOut + 1, omLen, isOutBuf)
      return 0
    } else {
      x := markOutP(p0Next, dOut - 1, omLen, isOutBuf)
      return 0
    }
  }
}

def cylMarkOuterFromPackSpec (w : ℕ) : Spec (PosRot × ℕ × Bool × ℕ) where
  pre := fun (P_0, d_0, isEven, omLen) args => ⨆ (p0Next : ℕ) (isOut : ℕ),
    ⌜args = [p0Next, 2 * d_0 + isEven.toNat, omLen, isOut] ∧
      P_0.IsValid ∧ d_0 < 2 * P_0.m ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ isOut + 2 * P_0.m < 2 ^ w ∧
      omLen < 2 ^ w ∧ 4 * P_0.m + 4 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list p0Next (posRotNextList P_0) * Assn.free isOut (2 * P_0.m)
  post := fun (P_0, d_0, isEven, omLen) args v => ⨆ (p0Next : ℕ) (isOut : ℕ),
    ⌜args = [p0Next, 2 * d_0 + isEven.toNat, omLen, isOut] ∧ v = 0⌝ *
    Assn.list p0Next (posRotNextList P_0) *
    Assn.list isOut (outerMarkPrefix P_0 d_0 isEven omLen)

theorem cylMarkOuterFromPack_meets {w : ℕ} {p : Program} {f markOutP : ℕ}
    (hp : p.procs[f]? = some (cylMarkOuterFromPack markOutP))
    (hmark : Meets w p markOutP ((markOuterEvenSpec w).withCost fun x _ => 60 * x.2.2.2 + 30)) :
    Meets w p f ((cylMarkOuterFromPackSpec w).withCost fun x _ => 60 * x.2.2.2 + 75) := by
  sep_enter ⟨P_0, d_0, isEven, omLen⟩ with hP0 hd_0 hpN hisO homL h4m hw2
  sep_step; have hdOut_eq : dOut = d_0 := by cases isEven <;> simp at hdOut ⊢ <;> wr_omega
  sep_step; have hevOut_eq : evOut = isEven.toNat := by cases isEven <;> simp at hevOut ⊢ <;> wr_omega
  rw [hdOut_eq, hevOut_eq]
  sep_step -- if evOut == 1
  · have htr : isEven = true := by cases isEven; simp at hcond; rfl
    subst htr
    have hst : d_0 = outerEvenStart d_0 true := rfl
    sep_step from (P_0, d_0, true, omLen)
    sep_step
  · have hfl : isEven = false := by cases isEven; rfl; simp at hcond
    subst hfl
    sep_step -- if dOut % 2 == 0
    · have hst : d_0 + 1 = outerEvenStart d_0 false := by unfold outerEvenStart twin; simp [hcond_1]
      sep_step from (P_0, d_0, false, omLen)
      sep_step
    · have hst : d_0 - 1 = outerEvenStart d_0 false := by unfold outerEvenStart twin; simp [hcond_1]
      sep_step from (P_0, d_0, false, omLen)
      sep_step

/-- Locate outer face dart `rOut = 2 * dOut + evOut` for `Ω_T` and inner vortex face dart
`rIn = 2 * dIn + evIn` for `A.rim`, storing `[rOut, rIn]` at `rimSlot, rimSlot + 1`. -/
wram_def cylExtPlanarB (outRimP markPackP inRimP : ℕ)
    (p0Buf, nExt, mExt, m0, vnPtr, omPtr, omLen, cPtr, cLen, isOutBuf, rimSlot) {
  p0Off := p0Buf + mExt + mExt
  p0Rot := p0Off + nExt + 1
  p0Next := p0Rot + mExt + mExt
  p0Orig := p0Next + 4 * mExt
  rOut := outRimP(p0Off, p0Rot, p0Next, p0Orig, vnPtr, omPtr, omLen)
  x := markPackP(p0Next, rOut, omLen, isOutBuf)
  rIn := inRimP(p0Off, p0Rot, p0Next, p0Orig, vnPtr, cPtr, cLen, isOutBuf)
  mem[rimSlot] := rOut
  mem[rimSlot + 1] := rIn
  return 0
}

/-- Parameter bundle for `cylExtPlanarBSpec`. -/
structure CylPlanarBData where
  T : Graph
  Ω_T : List ℕ
  d : ℕ
  A : RimAnswer
  nExt : ℕ
  vOldArr : List ℕ
  vNewArr : List ℕ
  mExt : ℕ
  P_0 : PosRot

def cylExtPlanarBSpec (w : ℕ) : Spec CylPlanarBData where
  pre := fun x args => ⨆ (p0Buf : ℕ) (vnPtr : ℕ) (omPtr : ℕ) (cPtr : ℕ) (isOutBuf : ℕ) (rimSlot : ℕ),
    ⌜args = [p0Buf, x.nExt, x.mExt, x.P_0.m, vnPtr, omPtr, x.Ω_T.length, cPtr, x.A.rim.length, isOutBuf, rimSlot] ∧
      (Society.mk x.T x.Ω_T).IsValid ∧ 4 ≤ x.Ω_T.length ∧ x.A.IsValid x.T x.Ω_T x.d ∧
      x.P_0.m ≤ x.mExt ∧
      CylP0Props x.T x.Ω_T x.d x.A x.nExt (fun i => x.vOldArr.getD i 0) (fun u => x.vNewArr.getD u 0) x.P_0 ∧
      x.vNewArr.length = x.T.n ∧
      (∀ i < x.nExt, x.vOldArr.getD i 0 ∈ cylExtVerts x.T x.A) ∧
      (∀ i < x.nExt, x.vNewArr.getD (x.vOldArr.getD i 0) 0 = i) ∧
      (∀ v ∈ cylExtVerts x.T x.A,
        x.vNewArr.getD v 0 < x.nExt ∧ x.vOldArr.getD (x.vNewArr.getD v 0) 0 = v) ∧
      p0Buf + p0BufSpace x.nExt x.mExt < 2 ^ w ∧ vnPtr + x.T.n < 2 ^ w ∧
      omPtr + x.Ω_T.length < 2 ^ w ∧ cPtr + x.A.rim.length < 2 ^ w ∧
      isOutBuf + 2 * x.P_0.m < 2 ^ w ∧ rimSlot + 2 < 2 ^ w ∧ 4 * x.mExt + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    posRotBufAssn p0Buf x.nExt x.mExt x.P_0 *
    Assn.list vnPtr x.vNewArr * Assn.list omPtr x.Ω_T * Assn.list cPtr x.A.rim *
    Assn.free isOutBuf (2 * x.P_0.m) * (rimSlot ↦ 0) * (rimSlot + 1 ↦ 0)
  post := fun x args v => ⨆ (p0Buf : ℕ) (vnPtr : ℕ) (omPtr : ℕ) (cPtr : ℕ) (isOutBuf : ℕ) (rimSlot : ℕ)
      (d_out : ℕ) (ev_out : Bool) (d_in : ℕ) (ev_in : Bool),
    ⌜args = [p0Buf, x.nExt, x.mExt, x.P_0.m, vnPtr, omPtr, x.Ω_T.length, cPtr, x.A.rim.length, isOutBuf, rimSlot] ∧
      v = 0 ∧
      ∃ hd_out : d_out < 2 * x.P_0.m, ∃ hd_in : d_in < 2 * x.P_0.m,
        let f_out : Fin x.P_0.toMap.F :=
          if ev_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        let f_in : Fin x.P_0.toMap.F :=
          if ev_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        x.P_0.toMap.faceLength f_out = x.Ω_T.length ∧
        (∀ i : Fin x.Ω_T.length, x.vOldArr.getD (x.P_0.origin ((x.P_0.toMap.faceStep^[i.1] f_out).1 / 2)) 0 = x.Ω_T[i]) ∧
        x.P_0.toMap.faceLength f_in = x.A.rim.length ∧
        (∀ i : Fin x.A.rim.length, x.vOldArr.getD (x.P_0.origin ((x.P_0.toMap.faceStep^[i.1] f_in).1 / 2)) 0 = x.A.rim[i]) ∧
        ¬ x.P_0.toMap.SameFace f_out f_in⌝ *
    posRotBufAssn p0Buf x.nExt x.mExt x.P_0 *
    Assn.list vnPtr x.vNewArr * Assn.list omPtr x.Ω_T * Assn.list cPtr x.A.rim *
    Assn.block isOutBuf (2 * x.P_0.m) *
    (rimSlot ↦ 2 * d_out + ev_out.toNat) * (rimSlot + 1 ↦ 2 * d_in + ev_in.toNat)

theorem cylExtPlanarB_meets {w : ℕ} {p : Program} {f outRimP markPackP inRimP : ℕ}
    (hp : p.procs[f]? = some (cylExtPlanarB outRimP markPackP inRimP))
    (hout : Meets w p outRimP ((cylFindOuterRimSpec w).withCost fun x _ =>
      120 * x.2.2.2.2.2.m + 95 * x.1.length + 120))
    (hmark : Meets w p markPackP ((cylMarkOuterFromPackSpec w).withCost fun x _ => 60 * x.2.2.2 + 75))
    (hin : Meets w p inRimP ((cylFindInnerRimSpec w).withCost fun x _ =>
      120 * x.2.2.2.2.2.1.m + 95 * x.1.length + 160)) :
    Meets w p f ((cylExtPlanarBSpec w).withCost fun x _ =>
      250 * x.P_0.m + 170 * x.Ω_T.length + 110 * x.A.rim.length + 500) := by
  sep_enter x with
    hS hΩ4 hA hm_le hP0_props hvnL hvOld_mem hvNew_vOld hvOld_vNew hp0Fit hvnFit homFit hcFit hisOFit hrimS h4mE hw4
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtPlanarBSpec w).post x
        [p0Buf, x.nExt, x.mExt, x.P_0.m, vnPtr, omPtr, x.Ω_T.length, cPtr, x.A.rim.length, isOutBuf, rimSlot]
        o.value) = postFn
  obtain ⟨hP0, hCl0, _, hP0_n, _, hP0_adj, hP0_rims⟩ := hP0_props
  have hΩ_ext : ∀ v ∈ x.Ω_T, v ∈ cylExtVerts x.T x.A := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hS.2.2 v hv), fun h => by
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      exact hA.2.2.2.2.2.2.2.1 v hW (fun hc => hnC (List.mem_toFinset.mpr hc)) hv⟩
  have hC_ext : ∀ v ∈ x.A.rim, v ∈ cylExtVerts x.T x.A := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hA.2.2.2.1 v hv), fun h =>
      (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hv)⟩
  have hΩ_info : ∀ v ∈ x.Ω_T, v < x.vNewArr.length ∧ x.vNewArr.getD v 0 = x.vNewArr.getD v 0 ∧
      x.vNewArr.getD v 0 < x.nExt ∧ x.vOldArr.getD (x.vNewArr.getD v 0) 0 = v := fun v hv =>
    let h := hvOld_vNew v (hΩ_ext v hv)
    ⟨hvnL ▸ hS.2.2 v hv, rfl, h.1, h.2⟩
  have hC_info : ∀ v ∈ x.A.rim, v < x.vNewArr.length ∧ x.vNewArr.getD v 0 = x.vNewArr.getD v 0 ∧
      x.vNewArr.getD v 0 < x.nExt ∧ x.vOldArr.getD (x.vNewArr.getD v 0) 0 = v := fun v hv =>
    let h := hvOld_vNew v (hC_ext v hv)
    ⟨hvnL ▸ hA.2.2.2.1 v hv, rfl, h.1, h.2⟩
  have hΩ_nd : x.Ω_T.Nodup := hS.2.1
  have hC4 : 4 ≤ x.A.rim.length := hA.2.2.1.1
  have hC_nd : x.A.rim.Nodup := hA.2.2.1.2.1
  have hΩ_consec : ConsecutiveOnSites x.Ω_T (x.Ω_T.getD 0 0) (x.Ω_T.getD 1 0) := by
    refine ⟨⟨0, by wr_omega⟩, Or.inl ⟨?_, ?_⟩⟩
    · exact List.getD_eq_getElem _ _ (by wr_omega)
    · rw [List.getD_eq_getElem _ _ (by wr_omega)]
      congr 1; exact (Nat.mod_eq_of_lt (by wr_omega)).symm
  have hΩ0_mem : x.Ω_T.getD 0 0 ∈ x.Ω_T := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  have hΩ1_mem : x.Ω_T.getD 1 0 ∈ x.Ω_T := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  have hex_out : ∃ d_0 < 2 * x.P_0.m,
      x.P_0.origin d_0 = x.vNewArr.getD (x.Ω_T.getD 0 0) 0 ∧
      x.P_0.target d_0 = x.vNewArr.getD (x.Ω_T.getD 1 0) 0 := by
    have h0 := hΩ_info _ hΩ0_mem
    have h1 := hΩ_info _ hΩ1_mem
    exact hP0_adj _ h0.2.2.1 _ h1.2.2.1 (Or.inr (by dsimp only; rw [h0.2.2.2, h1.2.2.2]; exact hΩ_consec))
  have hC0_mem : x.A.rim.getD 0 0 ∈ x.A.rim := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  have hC1_mem : x.A.rim.getD 1 0 ∈ x.A.rim := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  have hex_in : ∃ d_in < 2 * x.P_0.m,
      x.P_0.origin d_in = x.vNewArr.getD (x.A.rim.getD 0 0) 0 ∧
      x.P_0.target d_in = x.vNewArr.getD (x.A.rim.getD 1 0) 0 := by
    have h0 := hC_info _ hC0_mem
    have h1 := hC_info _ hC1_mem
    obtain ⟨he_m, he_lt, hcyc_e⟩ := hA.2.2.1.2.2.2.2.2 ⟨0, by wr_omega⟩
    have hne01 : x.A.rim.getD 0 0 ≠ x.A.rim.getD 1 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
      intro hEq; exact absurd ((List.Nodup.getElem_inj_iff hC_nd).mp hEq) (by wr_omega)
    have hmod1 : (0 + 1) % x.A.rim.length = 1 := Nat.mod_eq_of_lt (by wr_omega)
    wr_set eid := x.A.rimEdges.getD 0 0
    have hjoinF : Joins ((rimAugGraph x.T x.Ω_T).edge ⟨eid, he_m⟩)
        (x.A.rim.getD 0 0) (x.A.rim.getD 1 0) := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
      dsimp only at hcyc_e
      simpa only [Fin.getElem_fin, hmod1] using hcyc_e
    by_cases hltT : eid < x.T.m
    · have hnotIn : eid ∉ x.A.insideEdges.toFinset := by
        intro hmem
        have heid_mem : eid ∈ x.A.rimEdges := by
          dsimp only [eid]; rw [List.getD_eq_getElem _ _ (by rw [hA.2.2.1.2.2.2.1]; wr_omega)]
          exact List.getElem_mem _
        exact Finset.disjoint_left.mp hA.2.2.2.2.2.2.2.2.2.1 hmem (List.mem_toFinset.mpr heid_mem)
      have hedge : (rimAugGraph x.T x.Ω_T).edge ⟨eid, he_m⟩ = x.T.edge ⟨eid, hltT⟩ := by
        simp [rimAugGraph, Graph.edge, List.getElem_append_left hltT]
      rw [hedge] at hjoinF
      exact hP0_adj _ h0.2.2.1 _ h1.2.2.1 (Or.inl (by dsimp only; rw [h0.2.2.2, h1.2.2.2]; exact ⟨hne01, ⟨eid, hltT⟩, hnotIn, hjoinF⟩))
    · have hidx : eid - x.T.m < x.Ω_T.length := by wr_omega
      have hfin : (⟨eid, he_m⟩ : Fin (rimAugGraph x.T x.Ω_T).m) =
          ⟨x.T.m + (eid - x.T.m), by rw [rimAugGraph_m]; wr_omega⟩ := Fin.ext (by dsimp only; wr_omega)
      have hedge : (rimAugGraph x.T x.Ω_T).edge ⟨eid, he_m⟩ =
          (x.Ω_T[eid - x.T.m]'hidx, x.Ω_T[(eid - x.T.m + 1) % x.Ω_T.length]'(Nat.mod_lt _ (by wr_omega))) := by
        rw [hfin]; exact rimAugGraph_edge_flagged hidx
      rw [hedge] at hjoinF
      exact hP0_adj _ h0.2.2.1 _ h1.2.2.1
        (Or.inr (by
          dsimp only; rw [h0.2.2.2, h1.2.2.2]
          exact ⟨⟨eid - x.T.m, hidx⟩, hjoinF.elim (fun ⟨a, b⟩ => Or.inl ⟨a.symm, b.symm⟩)
            (fun ⟨a, b⟩ => Or.inr ⟨b.symm, a.symm⟩)⟩))
  have houter_ex : ∀ d_0 (hd_0 : d_0 < 2 * x.P_0.m),
      x.P_0.origin d_0 = x.vNewArr.getD (x.Ω_T.getD 0 0) 0 →
      x.P_0.target d_0 = x.vNewArr.getD (x.Ω_T.getD 1 0) 0 →
      ∃ isEven : Bool,
        let f_out : Fin x.P_0.toMap.F :=
          if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        x.P_0.toMap.faceLength f_out = x.Ω_T.length ∧
        ∀ i : Fin x.Ω_T.length, x.vOldArr.getD (x.P_0.origin ((x.P_0.toMap.faceStep^[i.1] f_out).1 / 2)) 0 = x.Ω_T[i] := by
    intro d_0 hd_0 ho0 ht0
    obtain ⟨d_in0, hd_in0, hoi0, hti0⟩ := hex_in
    exact (hP0_rims d_0 hd_0 ho0 ht0 d_in0 hd_in0 hoi0 hti0).1
  sep_apply cylPosRotBufAssn_split_4 p0Buf x.nExt x.mExt x.P_0
  have hp0' : p0Buf + (2 * x.nExt + 11 * x.mExt + 5) < 2 ^ w := hp0Fit
  sep_step; have hpO_eq : p0Off = p0Buf + 2 * x.mExt := by wr_omega
  sep_step; have hpR_eq : p0Rot = p0Buf + 2 * x.mExt + x.nExt + 1 := by wr_omega
  sep_step; have hpN_eq : p0Next = p0Buf + 4 * x.mExt + x.nExt + 1 := by wr_omega
  sep_step; have hpG_eq : p0Orig = p0Buf + 8 * x.mExt + x.nExt + 1 := by wr_omega
  rw [hpO_eq, hpR_eq, hpN_eq, hpG_eq]
  sep_step from (x.Ω_T, x.nExt, (fun i => x.vOldArr.getD i 0), (fun u => x.vNewArr.getD u 0), x.vNewArr, x.P_0)
    with hrOut_ex -- rOut := outRimP(...)
  obtain ⟨hd_out, ho_out, ht_out, hf_out_len, hf_out_lab⟩ := hrOut_ex
  sep_step from (x.P_0, d_0, isEven, x.Ω_T.length) -- markPackP(...)
  have hinner_ctx : ∃ hd_out' : d_0 < 2 * x.P_0.m,
      let f_out : Fin x.P_0.toMap.F :=
        if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      x.P_0.toMap.faceLength f_out = x.Ω_T.length ∧
      ∀ d_in (hd_in : d_in < 2 * x.P_0.m),
        x.P_0.origin d_in = x.vNewArr.getD (x.A.rim.getD 0 0) 0 →
        x.P_0.target d_in = x.vNewArr.getD (x.A.rim.getD 1 0) 0 →
        ∃ isEven_in : Bool,
          let f_in : Fin x.P_0.toMap.F :=
            if isEven_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
            else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
          x.P_0.toMap.faceLength f_in = x.A.rim.length ∧
          (∀ i : Fin x.A.rim.length, x.vOldArr.getD (x.P_0.origin ((x.P_0.toMap.faceStep^[i.1] f_in).1 / 2)) 0 = x.A.rim[i]) ∧
          ¬ x.P_0.toMap.SameFace f_out f_in :=
    ⟨hd_out, hf_out_len, fun d_in hd_in hoi hti =>
      (hP0_rims d_0 hd_out ho_out ht_out d_in hd_in hoi hti).2 isEven ⟨hf_out_len, hf_out_lab⟩⟩
  sep_step from (x.A.rim, x.nExt, (fun i => x.vOldArr.getD i 0), (fun u => x.vNewArr.getD u 0),
      x.vNewArr, x.P_0, d_0, isEven, x.Ω_T.length) with hrIn_ex -- rIn := inRimP(...)
  obtain ⟨_, hd_in, _, _, hf_in_len, hf_in_lab, hf_ne⟩ := hrIn_ex
  sep_step -- mem[rimSlot] := rOut
  sep_step -- mem[rimSlot + 1] := rIn
  sep_apply (cylPosRotBufAssn_split_4 p0Buf x.nExt x.mExt x.P_0).symm
  sep_apply (Assn.list_le_block (a := isOutBuf) (l := outerMarkPrefix x.P_0 d_0 isEven x.Ω_T.length)
    (length_outerMarkPrefix ..))
  subst hPost
  sep_step -- return 0
  sep_exists p0Buf, vnPtr, omPtr, cPtr, isOutBuf, rimSlot, d_0, isEven, d_in, isEven_in
  exact ⟨hd_out, hd_in, hf_out_len, hf_out_lab, hf_in_len, hf_in_lab, hf_ne⟩

/-! ## Section 5: `cylExtPlanarAB` and `cylExtStage1` — full Stage 1 (prep + planarity + boundary
cycle finding) -/

/-- Run `cylExtPlanarA` then `cylExtPlanarB`, storing `[mExt, m0, rOut, rIn]` at `slot .. slot + 3`,
leaving `P_0` in `p0Buf`, and collapsing `planScr` and `isOutBuf` into `Assn.block`. -/
wram_def cylExtPlanarAB (planAP planBP : ℕ)
    (hRawPtr, nExt, capE, planScr, p0Buf, vNewPtr, omPtr, omLen, cPtr, cLen, isOutBuf, slot) {
  m0 := planAP(hRawPtr, nExt, capE, planScr, p0Buf, slot)
  mem[slot + 1] := m0
  mExt := mem[slot]
  x := planBP(p0Buf, nExt, mExt, m0, vNewPtr, omPtr, omLen, cPtr, cLen, isOutBuf, slot + 2)
  return 0
}

/-- Bundled read-only inputs of `cylExtPlanarAB` (1 atom for caller frames). -/
def cylPlanarABRoAssn (hRawPtr vNewPtr omPtr cPtr : ℕ)
    (H_raw : Graph) (vNewArr Ω_T C : List ℕ) : Assn :=
  Assn.list hRawPtr H_raw.encode * Assn.list vNewPtr vNewArr * Assn.list omPtr Ω_T * Assn.list cPtr C

def cylExtPlanarABSpec (w : ℕ) : Spec CylPlanarAData where
  pre := fun x args =>
    ⨆ (hRawPtr : ℕ) (planScr : ℕ) (p0Buf : ℕ) (vNewPtr : ℕ) (omPtr : ℕ) (cPtr : ℕ) (isOutBuf : ℕ) (slot : ℕ),
    let H_raw := cylExtRawGraph x.T x.Ω_T x.A.rim x.ehMark x.vNewArr x.nExt
    ⌜args = [hRawPtr, x.nExt, x.capE, planScr, p0Buf, vNewPtr, omPtr, x.Ω_T.length, cPtr, x.A.rim.length, isOutBuf, slot] ∧
      (Society.mk x.T x.Ω_T).IsValid ∧ 4 ≤ x.Ω_T.length ∧ FourNeighbourOff x.T x.Ω_T ∧
      x.A.IsValid x.T x.Ω_T x.d ∧ H_raw.m ≤ x.capE ∧ x.vNewArr.length = x.T.n ∧
      (∀ i < x.nExt, x.vOldArr.getD i 0 ∈ cylExtVerts x.T x.A) ∧
      (∀ i < x.nExt, x.vNewArr.getD (x.vOldArr.getD i 0) 0 = i) ∧
      (∀ v ∈ cylExtVerts x.T x.A, x.vNewArr.getD v 0 < x.nExt ∧ x.vOldArr.getD (x.vNewArr.getD v 0) 0 = v) ∧
      (∀ j < x.T.m, x.ehMark.getD j 0 = 0 ↔ j ∉ x.A.insideEdges) ∧
      hRawPtr + H_raw.encode.length < 2 ^ w ∧
      planScr + cylPlanarAScrSpace x.nExt x.capE < 2 ^ w ∧
      p0Buf + p0BufSpace x.nExt x.capE < 2 ^ w ∧
      (planScr + cylPlanarAScrSpace x.nExt x.capE ≤ p0Buf ∨ p0Buf + p0BufSpace x.nExt x.capE ≤ planScr) ∧
      vNewPtr + x.T.n < 2 ^ w ∧ omPtr + x.Ω_T.length < 2 ^ w ∧
      cPtr + x.A.rim.length < 2 ^ w ∧ isOutBuf + 2 * x.capE < 2 ^ w ∧
      slot + 4 < 2 ^ w ∧ 4 * x.capE + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    cylPlanarABRoAssn hRawPtr vNewPtr omPtr cPtr H_raw x.vNewArr x.Ω_T x.A.rim *
    Assn.free planScr (cylPlanarAScrSpace x.nExt x.capE) *
    Assn.free p0Buf (p0BufSpace x.nExt x.capE) *
    Assn.free isOutBuf (2 * x.capE) *
    (slot ↦ 0) * (slot + 1 ↦ 0) * (slot + 2 ↦ 0) * (slot + 3 ↦ 0)
  post := fun x args v =>
    ⨆ (hRawPtr : ℕ) (planScr : ℕ) (p0Buf : ℕ) (vNewPtr : ℕ) (omPtr : ℕ) (cPtr : ℕ) (isOutBuf : ℕ) (slot : ℕ)
      (mExt : ℕ) (P_0 : PosRot) (d_out : ℕ) (ev_out : Bool) (d_in : ℕ) (ev_in : Bool),
    let H_raw := cylExtRawGraph x.T x.Ω_T x.A.rim x.ehMark x.vNewArr x.nExt
    ⌜args = [hRawPtr, x.nExt, x.capE, planScr, p0Buf, vNewPtr, omPtr, x.Ω_T.length, cPtr, x.A.rim.length, isOutBuf, slot] ∧
      v = 0 ∧ P_0.m ≤ mExt ∧ mExt ≤ x.capE ∧
      CylP0Props x.T x.Ω_T x.d x.A x.nExt (fun i => x.vOldArr.getD i 0) (fun u => x.vNewArr.getD u 0) P_0 ∧
      ∃ hd_out : d_out < 2 * P_0.m, ∃ hd_in : d_in < 2 * P_0.m,
        let f_out : Fin P_0.toMap.F :=
          if ev_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        let f_in : Fin P_0.toMap.F :=
          if ev_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_out = x.Ω_T.length ∧
        (∀ i : Fin x.Ω_T.length, x.vOldArr.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) 0 = x.Ω_T[i]) ∧
        P_0.toMap.faceLength f_in = x.A.rim.length ∧
        (∀ i : Fin x.A.rim.length, x.vOldArr.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_in).1 / 2)) 0 = x.A.rim[i]) ∧
        ¬ P_0.toMap.SameFace f_out f_in⌝ *
    cylPlanarABRoAssn hRawPtr vNewPtr omPtr cPtr H_raw x.vNewArr x.Ω_T x.A.rim *
    Assn.block planScr (cylPlanarAScrSpace x.nExt x.capE) *
    posRotBufAssn p0Buf x.nExt mExt P_0 *
    Assn.block (p0Buf + p0BufSpace x.nExt mExt) (p0BufSpace x.nExt x.capE - p0BufSpace x.nExt mExt) *
    Assn.block isOutBuf (2 * x.capE) *
    (slot ↦ mExt) * (slot + 1 ↦ P_0.m) * (slot + 2 ↦ 2 * d_out + ev_out.toNat) * (slot + 3 ↦ 2 * d_in + ev_in.toNat)

theorem cylExtPlanarAB_meets {w : ℕ} {p : Program} {f planAP planBP : ℕ}
    (hp : p.procs[f]? = some (cylExtPlanarAB planAP planBP))
    (hplanA : Meets w p planAP ((cylExtPlanarASpec w).withCost fun x _ => 9600 * (x.nExt + x.capE + 3) + 1500))
    (hplanB : Meets w p planBP ((cylExtPlanarBSpec w).withCost fun x _ =>
      250 * x.P_0.m + 170 * x.Ω_T.length + 110 * x.A.rim.length + 500)) :
    Meets w p f ((cylExtPlanarABSpec w).withCost fun x _ =>
      9900 * (x.nExt + x.capE + 3) + 170 * x.Ω_T.length + 110 * x.A.rim.length + 2100) := by
  sep_enter x with
    hS hΩ4 h4n hA hRaw_m hvnL hvOld_mem hvNew_vOld hvOld_vNew hehMark
    hrawFit hscrFit hp0Fit hdisj hvnFit homFit hcFit hisOFit hslotFit h4c hw4
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtPlanarABSpec w).post x
        [hRawPtr, x.nExt, x.capE, planScr, p0Buf, vNewPtr, omPtr, x.Ω_T.length, cPtr, x.A.rim.length, isOutBuf, slot] o.value) = postFn
  wr_set H_raw := cylExtRawGraph x.T x.Ω_T x.A.rim x.ehMark x.vNewArr x.nExt
  sep_apply (show cylPlanarABRoAssn hRawPtr vNewPtr omPtr cPtr H_raw x.vNewArr x.Ω_T x.A.rim =
      Assn.list hRawPtr H_raw.encode * Assn.list vNewPtr x.vNewArr * Assn.list omPtr x.Ω_T * Assn.list cPtr x.A.rim from rfl)
  sep_step from x with hm0_le hmExt_le hP0_props -- m0 := planAP(...)
  sep_step -- mem[slot + 1] := m0
  sep_step -- mExt := mem[slot]
  sep_apply (show Assn.free isOutBuf (2 * x.capE) =
      Assn.free isOutBuf (2 * P_0.m) * Assn.free (isOutBuf + 2 * P_0.m) (2 * x.capE - 2 * P_0.m) by
    rw [← free_split_s1, Nat.add_sub_of_le (by wr_omega)])
  have hp0_mE_fit : p0Buf + p0BufSpace x.nExt mExt < 2 ^ w := by
    have : p0BufSpace x.nExt mExt ≤ p0BufSpace x.nExt x.capE := by unfold p0BufSpace; wr_omega
    wr_omega
  sep_step from ⟨x.T, x.Ω_T, x.d, x.A, x.nExt, x.vOldArr, x.vNewArr, mExt, P_0⟩ with hrims -- x := planBP(...)
  sep_apply (show Assn.list hRawPtr H_raw.encode * Assn.list vNewPtr x.vNewArr * Assn.list omPtr x.Ω_T * Assn.list cPtr x.A.rim =
      cylPlanarABRoAssn hRawPtr vNewPtr omPtr cPtr H_raw x.vNewArr x.Ω_T x.A.rim from rfl)
  sep_apply (show Assn.block isOutBuf (2 * P_0.m) * Assn.free (isOutBuf + 2 * P_0.m) (2 * x.capE - 2 * P_0.m) ≤
      Assn.block isOutBuf (2 * x.capE) by
    calc _ ≤ Assn.block isOutBuf (2 * P_0.m) * Assn.block (isOutBuf + 2 * P_0.m) (2 * x.capE - 2 * P_0.m) :=
        Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)
      _ = Assn.block isOutBuf (2 * x.capE) := by rw [block_merge_s1 (by wr_omega)]; congr 1; wr_omega)
  subst hPost
  sep_step -- return 0

/-- Total scratch space (in words) used by `cylExtStage1`.
Layout inside `[scr, scr + cylExtStage1Space tN tM omLen cLen ehLen)`:
* `info` (8 words): `[ehFiltLen, nExt, mExt, m0, rOut, rIn, 0, 0]`
* `prepBuf` (`cylExtPrepSpace tN tM omLen cLen ehLen`)
* `p0Buf` (`p0BufSpace tN capE`)
* `planScr` (`cylPlanarAScrSpace tN capE`)
* `isOutBuf` (`2 * capE`)
where `capE = tM + 2 * omLen + 2 * cLen`. -/
def cylExtStage1Space (tN tM omLen cLen ehLen : ℕ) : ℕ :=
  let capE := tM + 2 * omLen + 2 * cLen
  8 + cylExtPrepSpace tN tM omLen cLen ehLen +
    p0BufSpace tN capE + cylPlanarAScrSpace tN capE + 2 * capE

/-- Read `A_pad.insideEdges.length` from `A_pad.encode` at `aPtr` (0-call helper to keep
`cylExtStage1` frame small). -/
wram_def cylReadEhLen (aPtr) {
  cLen := mem[aPtr]
  rePtr := aPtr + 1 + cLen
  reLen := mem[rePtr]
  wPtr := rePtr + 1 + reLen + 1
  wLen := mem[rePtr + 1 + reLen]
  ehLen := mem[wPtr + wLen]
  return ehLen
}

def cylReadEhLenSpec (w : ℕ) : Spec RimAnswer where
  pre := fun A_pad args => ⨆ aPtr : ℕ,
    ⌜args = [aPtr] ∧ aPtr + A_pad.encode.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list aPtr A_pad.encode
  post := fun A_pad args v => ⨆ aPtr : ℕ,
    ⌜args = [aPtr] ∧ v = A_pad.insideEdges.length⌝ *
    Assn.list aPtr A_pad.encode

theorem cylReadEhLen_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylReadEhLen) :
    Meets w p f ((cylReadEhLenSpec w).withCost fun _ _ => 50) := by
  sep_enter A_pad with haFit hw1
  have hA_len := length_rimAnswer_encode A_pad
  sep_apply rimAnswer_encode_split aPtr A_pad
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (rimAnswer_encode_split aPtr A_pad).symm
  sep_step

/-- Run `cylReadEhLen` and `cylExtPrep` on `scr + 8`, writing `[ehFiltLen, nExt]` at `scr[0..1]`
and returning `ehLen = A_pad.insideEdges.length`. -/
wram_def cylExtStage1A (readEhP prepP : ℕ) (tPtr, aPtr, omPtr, omLen, scr) {
  ehLen := readEhP(aPtr)
  x := prepP(tPtr, aPtr, omPtr, omLen, scr + 8, scr)
  return ehLen
}

def cylExtStage1ASpec (w : ℕ) : Spec (Graph × List ℕ × RimAnswer) where
  pre := fun (T, Ω_T, A_pad) args => ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (scr : ℕ),
    ⌜args = [tPtr, aPtr, omPtr, Ω_T.length, scr] ∧
      (Society.mk T Ω_T).IsValid ∧
      (∀ v ∈ A_pad.rim, v < T.n) ∧ (∀ v ∈ A_pad.insideVerts, v < T.n) ∧
      tPtr + T.encode.length < 2 ^ w ∧ aPtr + A_pad.encode.length < 2 ^ w ∧
      omPtr + Ω_T.length < 2 ^ w ∧
      scr + 8 + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length < 2 ^ w ∧
      2 * T.m + 4 * Ω_T.length + 4 * A_pad.rim.length + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad *
    (scr ↦ 0) * (scr + 1 ↦ 0) *
    Assn.free (scr + 8) (cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length)
  post := fun (T, Ω_T, A_pad) args v => ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (scr : ℕ),
    let ehFilt := A_pad.insideEdges.filter (· < T.m)
    let vOld := cylCompactOld (extMarksList T.n A_pad.insideVerts A_pad.rim) T.n
    ⌜args = [tPtr, aPtr, omPtr, Ω_T.length, scr] ∧ v = A_pad.insideEdges.length⌝ *
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad *
    (scr ↦ ehFilt.length) * (scr + 1 ↦ vOld.length) *
    cylExtPrepBufAssn (scr + 8) T Ω_T A_pad

theorem cylExtStage1A_meets {w : ℕ} {p : Program} {f readEhP prepP : ℕ}
    (hp : p.procs[f]? = some (cylExtStage1A readEhP prepP))
    (hreadEh : Meets w p readEhP ((cylReadEhLenSpec w).withCost fun _ _ => 50))
    (hprep : Meets w p prepP ((cylExtPrepSpec w).withCost fun x _ =>
      let (T, Ω_T, A_pad) := x
      110 * T.n + 125 * T.m + 105 * Ω_T.length +
        150 * A_pad.rim.length + 50 * A_pad.insideVerts.length + 70 * A_pad.insideEdges.length + 450)) :
    Meets w p f ((cylExtStage1ASpec w).withCost fun x _ =>
      let (T, Ω_T, A_pad) := x
      110 * T.n + 125 * T.m + 105 * Ω_T.length +
        150 * A_pad.rim.length + 50 * A_pad.insideVerts.length + 70 * A_pad.insideEdges.length + 600) := by
  sep_enter ⟨T, Ω_T, A_pad⟩ with hS hClt hWlt htFit haFit homFit hscrFit hcap hw4
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtStage1ASpec w).post (T, Ω_T, A_pad) [tPtr, aPtr, omPtr, Ω_T.length, scr] o.value) = postFn
  sep_apply (show cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad =
      Assn.list tPtr T.encode * Assn.list omPtr Ω_T * Assn.list aPtr A_pad.encode from rfl)
  sep_step from A_pad -- ehLen := readEhP(aPtr)
  sep_apply (show Assn.list tPtr T.encode * Assn.list omPtr Ω_T * Assn.list aPtr A_pad.encode =
      cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad from rfl)
  have hTn2 : T.n + 2 < 2 ^ w := by unfold cylExtPrepSpace cylExtRawCap at hscrFit; wr_omega
  sep_step from (T, Ω_T, A_pad) -- x := prepP(...)
  subst hPost
  sep_step -- return ehLen

/-- Inner 1-call body of `cylExtStage1B`: reads `nExt = mem[scr + 1]` and calls `planABP`. -/
wram_def cylExtStage1BCall (planABP : ℕ)
    (aPtr, omPtr, omLen, scr, hRawPtr, vNewPtr, capE, p0Buf, planScr, isOutBuf, cLen) {
  nExt := mem[scr + 1]
  x := planABP(hRawPtr, nExt, capE, planScr, p0Buf, vNewPtr, omPtr, omLen, aPtr + 1, cLen, isOutBuf, scr + 2)
  return 0
}

/-- Compute Stage-1 buffer pointers and invoke `cylExtStage1BCall`. -/
wram_def cylExtStage1B (callP : ℕ) (tPtr, aPtr, omPtr, omLen, scr, tN, tM, cLen, ehLen) {
  capE := tM + 2 * omLen + 2 * cLen
  prepBuf := scr + 8
  p0Buf := prepBuf + ehLen + 3 * tM + 3 * tN + 4 * omLen + 4 * cLen + 2
  planScr := p0Buf + 2 * tN + 11 * capE + 5
  isOutBuf := planScr + 3 * tN + 11 * capE + 10 + 64 * (tN + capE + 4)
  hRawPtr := prepBuf + ehLen + tM + 3 * tN
  vNewPtr := prepBuf + ehLen + tM + tN
  x := callP(aPtr, omPtr, omLen, scr, hRawPtr, vNewPtr, capE, p0Buf, planScr, isOutBuf, cLen)
  return 0
}

/-- Run `cylExtStage1A` and `cylExtStage1B` from a single scratch buffer `scr`,
storing `[ehFiltLen, nExt, mExt, m0, rOut, rIn]` at `scr[0..5]`, keeping `ehFilt, ehMark, vOld,
vNew` in `prepBuf` and `P_0` in `p0Buf`, and collapsing `H_raw`, `planScr`, and `isOutBuf` into `Assn.block`. -/
wram_def cylExtStage1 (stage1AP stage1BP : ℕ) (tPtr, aPtr, omPtr, omLen, scr) {
  tN := mem[tPtr]
  tM := mem[tPtr + 1]
  cLen := mem[aPtr]
  ehLen := stage1AP(tPtr, aPtr, omPtr, omLen, scr)
  x := stage1BP(tPtr, aPtr, omPtr, omLen, scr, tN, tM, cLen, ehLen)
  return 0
}

/-- Output assertion of `cylExtStage1` on `[scr, scr + cylExtStage1Space ...)`:
keeps `ehFilt, ehMark, vOld, vNew` (from `prepBuf`) and `P_0` (in `p0Buf`) live, collapses
`H_raw`, `planScr`, and `isOutBuf` into `Assn.block`, and stores `[ehFiltLen, nExt, mExt, m0, rOut, rIn]`
at `scr[0..5]`. -/
def cylExtStage1OutAssn (scr : ℕ) (T : Graph) (Ω_T : List ℕ) (A_pad : RimAnswer)
    (mExt : ℕ) (P_0 : PosRot) (d_out : ℕ) (ev_out : Bool) (d_in : ℕ) (ev_in : Bool) : Assn :=
  let ehLen := A_pad.insideEdges.length
  let ehFilt := A_pad.insideEdges.filter (· < T.m)
  let ehMark := markLtPrefix T.m A_pad.insideEdges ehLen
  let vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
  let vOld := cylCompactOld vMark T.n
  let vNew := cylCompactNew vMark T.n T.n
  let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
  let prepBuf := scr + 8
  let p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
  let planScr := p0Buf + p0BufSpace T.n capE
  (scr ↦ ehFilt.length) * (scr + 1 ↦ vOld.length) * (scr + 2 ↦ mExt) * (scr + 3 ↦ P_0.m) *
  (scr + 4 ↦ 2 * d_out + ev_out.toNat) * (scr + 5 ↦ 2 * d_in + ev_in.toNat) *
  Assn.block (scr + 6) 2 *
  Assn.list prepBuf ehFilt *
  Assn.block (prepBuf + ehFilt.length) (ehLen - ehFilt.length) *
  Assn.list (prepBuf + ehLen) ehMark *
  Assn.list (prepBuf + ehLen + T.m) vOld *
  Assn.block (prepBuf + ehLen + T.m + vOld.length) (T.n - vOld.length) *
  Assn.list (prepBuf + ehLen + T.m + T.n) vNew *
  Assn.block (prepBuf + ehLen + T.m + 2 * T.n) (T.n + cylExtRawCap T.m Ω_T.length A_pad.rim.length) *
  posRotBufAssn p0Buf vOld.length mExt P_0 *
  Assn.block (p0Buf + p0BufSpace vOld.length mExt) (p0BufSpace T.n capE - p0BufSpace vOld.length mExt) *
  Assn.block planScr (cylPlanarAScrSpace T.n capE + 2 * capE)

theorem cylExtStage1OutAssn_le_block {scr : ℕ} {T : Graph} {Ω_T : List ℕ} {A_pad : RimAnswer}
    {mExt : ℕ} {P_0 : PosRot} {d_out : ℕ} {ev_out : Bool} {d_in : ℕ} {ev_in : Bool}
    (hP0 : P_0.IsValid)
    (hPn : P_0.n = (cylCompactOld (extMarksList T.n A_pad.insideVerts A_pad.rim) T.n).length)
    (hPm : P_0.m ≤ mExt) (hmExt : mExt ≤ T.m + 2 * Ω_T.length + 2 * A_pad.rim.length) :
    cylExtStage1OutAssn scr T Ω_T A_pad mExt P_0 d_out ev_out d_in ev_in ≤
      Assn.block scr (cylExtStage1Space T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length) := by
  dsimp only [cylExtStage1OutAssn]
  wr_set ehLen := A_pad.insideEdges.length
  wr_set ehFilt := A_pad.insideEdges.filter (· < T.m)
  wr_set ehMark := markLtPrefix T.m A_pad.insideEdges ehLen
  wr_set vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
  wr_set vOld := cylCompactOld vMark T.n
  wr_set vNew := cylCompactNew vMark T.n T.n
  wr_set capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
  have hfl_le : ehFilt.length ≤ ehLen := List.length_filter_le ..
  have hmk_len : ehMark.length = T.m := length_markLtPrefix ..
  have hvo_le : vOld.length ≤ T.n := cylCompactOld_length_le ..
  have hvn_len : vNew.length = T.n := cylCompactNew_length ..
  have hp0_le : p0BufSpace vOld.length mExt ≤ p0BufSpace T.n capE := by unfold p0BufSpace; wr_omega
  have hp0_blk : posRotBufAssn (scr + 8 + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen)
      vOld.length mExt P_0 ≤
      Assn.block (scr + 8 + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen)
        (p0BufSpace vOld.length mExt) := by
    unfold posRotBufAssn
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun _ => ?_
    wr_set p0 := scr + 8 + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
    have h1 := Assn.list_le_block (a := p0) (l := edgeCells P_0.ends) (n := 2 * P_0.m)
      (by rw [length_edgeCells, hP0.ends_len]; wr_omega)
    have h2 := Assn.list_le_block (a := p0 + 2 * mExt) (l := posRotOffsets P_0) (n := vOld.length + 1)
      (by rw [posRotOffsets, length_offsets, hPn])
    have h3 := Assn.list_le_block (a := p0 + 2 * mExt + vOld.length + 1) (l := P_0.rot.flatten) (n := 2 * P_0.m)
      (by rw [hP0.rot_perm.length_eq, List.length_range])
    have h4 := Assn.list_le_block (a := p0 + 4 * mExt + vOld.length + 1) (l := posRotNextList P_0) (n := 2 * P_0.m)
      (by simp [posRotNextList])
    have h5 := Assn.list_le_block (a := p0 + 6 * mExt + vOld.length + 1) (l := posRotPrevList P_0) (n := 2 * P_0.m)
      (by simp [posRotPrevList])
    have h6 := Assn.list_le_block (a := p0 + 8 * mExt + vOld.length + 1) (l := posRotOrigList P_0) (n := 2 * P_0.m)
      (by simp [posRotOrigList])
    have hstep : Assn.list p0 (edgeCells P_0.ends) *
        (Assn.block (p0 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
        (Assn.list (p0 + 2 * mExt) (posRotOffsets P_0) *
        (Assn.list (p0 + 2 * mExt + vOld.length + 1) P_0.rot.flatten *
        (Assn.block (p0 + 2 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
        (Assn.list (p0 + 4 * mExt + vOld.length + 1) (posRotNextList P_0) *
        (Assn.block (p0 + 4 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
        (Assn.list (p0 + 6 * mExt + vOld.length + 1) (posRotPrevList P_0) *
        (Assn.block (p0 + 6 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
        (Assn.list (p0 + 8 * mExt + vOld.length + 1) (posRotOrigList P_0) *
        (Assn.block (p0 + 8 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
        Assn.block (p0 + 10 * mExt + vOld.length + 1) (vOld.length + mExt + 4))))))))))) ≤
        Assn.block p0 (2 * P_0.m) *
        (Assn.block (p0 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
        (Assn.block (p0 + 2 * mExt) (vOld.length + 1) *
        (Assn.block (p0 + 2 * mExt + vOld.length + 1) (2 * P_0.m) *
        (Assn.block (p0 + 2 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
        (Assn.block (p0 + 4 * mExt + vOld.length + 1) (2 * P_0.m) *
        (Assn.block (p0 + 4 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
        (Assn.block (p0 + 6 * mExt + vOld.length + 1) (2 * P_0.m) *
        (Assn.block (p0 + 6 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
        (Assn.block (p0 + 8 * mExt + vOld.length + 1) (2 * P_0.m) *
        (Assn.block (p0 + 8 * mExt + vOld.length + 1 + 2 * P_0.m) (2 * mExt - 2 * P_0.m) *
        Assn.block (p0 + 10 * mExt + vOld.length + 1) (vOld.length + mExt + 4))))))))))) :=
      Assn.mul_le_mul_of_le h1 (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le h2
        (Assn.mul_le_mul_of_le h3 (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le h4
          (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le h5 (Assn.mul_le_mul_of_le le_rfl
            (Assn.mul_le_mul_of_le h6 le_rfl)))))))))
    refine le_trans hstep (le_of_eq ?_)
    simp only [← mul_assoc]
    rw [block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega),
      block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega),
      block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega),
      block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega)]
    congr 1; unfold p0BufSpace; wr_omega
  have hs0 : (scr ↦ ehFilt.length) ≤ Assn.block scr 1 := ptsto_le_block_s1
  have hs1 : (scr + 1 ↦ vOld.length) ≤ Assn.block (scr + 1) 1 := ptsto_le_block_s1
  have hs2 : (scr + 2 ↦ mExt) ≤ Assn.block (scr + 2) 1 := ptsto_le_block_s1
  have hs3 : (scr + 3 ↦ P_0.m) ≤ Assn.block (scr + 3) 1 := ptsto_le_block_s1
  have hs4 : (scr + 4 ↦ 2 * d_out + ev_out.toNat) ≤ Assn.block (scr + 4) 1 := ptsto_le_block_s1
  have hs5 : (scr + 5 ↦ 2 * d_in + ev_in.toNat) ≤ Assn.block (scr + 5) 1 := ptsto_le_block_s1
  have hb1 := Assn.list_le_block (a := scr + 8) (l := ehFilt) rfl
  have hb2 := Assn.list_le_block (a := scr + 8 + ehLen) (l := ehMark) hmk_len
  have hb3 := Assn.list_le_block (a := scr + 8 + ehLen + T.m) (l := vOld) rfl
  have hb4 := Assn.list_le_block (a := scr + 8 + ehLen + T.m + T.n) (l := vNew) hvn_len
  calc _ ≤
      Assn.block scr 1 * Assn.block (scr + 1) 1 * Assn.block (scr + 2) 1 * Assn.block (scr + 3) 1 *
      Assn.block (scr + 4) 1 * Assn.block (scr + 5) 1 * Assn.block (scr + 6) 2 *
      Assn.block (scr + 8) ehFilt.length * Assn.block (scr + 8 + ehFilt.length) (ehLen - ehFilt.length) *
      Assn.block (scr + 8 + ehLen) T.m * Assn.block (scr + 8 + ehLen + T.m) vOld.length *
      Assn.block (scr + 8 + ehLen + T.m + vOld.length) (T.n - vOld.length) *
      Assn.block (scr + 8 + ehLen + T.m + T.n) T.n *
      Assn.block (scr + 8 + ehLen + T.m + 2 * T.n) (T.n + cylExtRawCap T.m Ω_T.length A_pad.rim.length) *
      Assn.block (scr + 8 + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen)
        (p0BufSpace vOld.length mExt) *
      Assn.block (scr + 8 + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen +
        p0BufSpace vOld.length mExt) (p0BufSpace T.n capE - p0BufSpace vOld.length mExt) *
      Assn.block (scr + 8 + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen + p0BufSpace T.n capE)
        (cylPlanarAScrSpace T.n capE + 2 * capE) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                  (Assn.mul_le_mul_of_le hs0 hs1) hs2) hs3) hs4) hs5) le_rfl) hb1) le_rfl) hb2)
              hb3) le_rfl) hb4) le_rfl) hp0_blk) le_rfl) le_rfl
    _ = _ := by
      rw [block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega),
        block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega),
        block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega),
        block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega),
        block_merge_s1 (by wr_omega), block_merge_s1 (by unfold cylExtPrepSpace; wr_omega),
        block_merge_s1 (by unfold cylExtPrepSpace; wr_omega), block_merge_s1 (by unfold cylExtPrepSpace; wr_omega)]
      congr 1; unfold cylExtStage1Space cylExtPrepSpace; dsimp only [capE] at *; wr_omega

def cylExtStage1Spec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ × RimAnswer) where
  pre := fun (T, Ω_T, d, pad, A_pad) args => ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (scr : ℕ),
    ⌜args = [tPtr, aPtr, omPtr, Ω_T.length, scr] ∧
      (Society.mk T Ω_T).IsValid ∧ 4 ≤ Ω_T.length ∧ FourNeighbourOff T Ω_T ∧
      A_pad.IsValid (padLoops T Ω_T pad) Ω_T d ∧
      tPtr + T.encode.length < 2 ^ w ∧ aPtr + A_pad.encode.length < 2 ^ w ∧
      omPtr + Ω_T.length < 2 ^ w ∧
      scr + cylExtStage1Space T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length < 2 ^ w ∧
      4 * (T.m + 2 * Ω_T.length + 2 * A_pad.rim.length) + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad *
    Assn.free scr (cylExtStage1Space T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length)
  post := fun (T, Ω_T, d, pad, A_pad) args v =>
    ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (scr : ℕ)
      (mExt : ℕ) (P_0 : PosRot) (d_out : ℕ) (ev_out : Bool) (d_in : ℕ) (ev_in : Bool),
    let A := unpadRimAnswer T.m pad A_pad
    let vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
    let vOld := cylCompactOld vMark T.n
    let vNew := cylCompactNew vMark T.n T.n
    ⌜args = [tPtr, aPtr, omPtr, Ω_T.length, scr] ∧ v = 0 ∧
      P_0.m ≤ mExt ∧ mExt ≤ T.m + 2 * Ω_T.length + 2 * A_pad.rim.length ∧
      CylP0Props T Ω_T d A vOld.length (fun i => vOld.getD i 0) (fun u => vNew.getD u 0) P_0 ∧
      ∃ hd_out : d_out < 2 * P_0.m, ∃ hd_in : d_in < 2 * P_0.m,
        let f_out : Fin P_0.toMap.F :=
          if ev_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        let f_in : Fin P_0.toMap.F :=
          if ev_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_out = Ω_T.length ∧
        (∀ i : Fin Ω_T.length, vOld.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) 0 = Ω_T[i]) ∧
        P_0.toMap.faceLength f_in = A.rim.length ∧
        (∀ i : Fin A.rim.length, vOld.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_in).1 / 2)) 0 = A.rim[i]) ∧
        ¬ P_0.toMap.SameFace f_out f_in⌝ *
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad *
    cylExtStage1OutAssn scr T Ω_T A_pad mExt P_0 d_out ev_out d_in ev_in

/-- Opaque remainder of `cylExtPrepBufAssn` after pulling out `vNew` and `H_raw` (keeps `cylExtStage1`
frame tiny). -/
private def cylExtPrepKeepAssn (prepBuf : ℕ) (T : Graph) (Ω_T : List ℕ) (A_pad : RimAnswer) : Assn :=
  let ehLen := A_pad.insideEdges.length
  let ehFilt := A_pad.insideEdges.filter (· < T.m)
  let ehMark := markLtPrefix T.m A_pad.insideEdges ehLen
  let vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
  let vOld := cylCompactOld vMark T.n
  let vNew := cylCompactNew vMark T.n T.n
  let H_raw := cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length
  Assn.list prepBuf ehFilt *
  Assn.block (prepBuf + ehFilt.length) (ehLen - ehFilt.length) *
  Assn.list (prepBuf + ehLen) ehMark *
  Assn.list (prepBuf + ehLen + T.m) vOld *
  Assn.block (prepBuf + ehLen + T.m + vOld.length) (T.n - vOld.length) *
  Assn.block (prepBuf + ehLen + T.m + 2 * T.n) T.n *
  Assn.block (prepBuf + ehLen + T.m + 3 * T.n + H_raw.encode.length)
    (cylExtRawCap T.m Ω_T.length A_pad.rim.length - H_raw.encode.length)

private lemma cylExtPrepBufAssn_split (prepBuf : ℕ) (T : Graph) (Ω_T : List ℕ) (A_pad : RimAnswer) :
    let ehLen := A_pad.insideEdges.length
    let ehMark := markLtPrefix T.m A_pad.insideEdges ehLen
    let vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
    let vOld := cylCompactOld vMark T.n
    let vNew := cylCompactNew vMark T.n T.n
    let H_raw := cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length
    cylExtPrepBufAssn prepBuf T Ω_T A_pad =
      cylExtPrepKeepAssn prepBuf T Ω_T A_pad *
      Assn.list (prepBuf + ehLen + T.m + T.n) vNew *
      Assn.list (prepBuf + ehLen + T.m + 3 * T.n) H_raw.encode := by
  unfold cylExtPrepBufAssn cylExtPrepKeepAssn; dsimp only; ac_rfl

/-- Opaque remainder of `cylExtInputAssn` after pulling out `Ω_T` and `A_pad.rim` (1 atom in frame). -/
private def cylExtInputKeepAssn (tPtr aPtr : ℕ) (T : Graph) (A_pad : RimAnswer) : Assn :=
  Assn.list tPtr T.encode *
  (aPtr ↦ A_pad.rim.length) *
  (aPtr + 1 + A_pad.rim.length ↦ A_pad.rimEdges.length) *
  Assn.list (aPtr + 1 + A_pad.rim.length + 1) A_pad.rimEdges *
  (aPtr + 1 + A_pad.rim.length + 1 + A_pad.rimEdges.length ↦ A_pad.insideVerts.length) *
  Assn.list (aPtr + 1 + A_pad.rim.length + 1 + A_pad.rimEdges.length + 1) A_pad.insideVerts *
  (aPtr + 1 + A_pad.rim.length + 1 + A_pad.rimEdges.length + 1 + A_pad.insideVerts.length ↦ A_pad.insideEdges.length) *
  Assn.list (aPtr + 1 + A_pad.rim.length + 1 + A_pad.rimEdges.length + 1 + A_pad.insideVerts.length + 1) A_pad.insideEdges

private lemma cylExtInputAssn_split (tPtr omPtr aPtr : ℕ) (T : Graph) (Ω_T : List ℕ) (A_pad : RimAnswer) :
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad =
      cylExtInputKeepAssn tPtr aPtr T A_pad * Assn.list omPtr Ω_T * Assn.list (aPtr + 1) A_pad.rim := by
  unfold cylExtInputAssn cylExtInputKeepAssn
  rw [rimAnswer_encode_split aPtr A_pad]; ac_rfl

/-- Opaque bundle of untouched frame atoms across `planABP` in `cylExtStage1`. -/
private def cylS1FrameAssn (scr tPtr aPtr : ℕ) (T : Graph) (Ω_T : List ℕ) (A_pad : RimAnswer) : Assn :=
  let ehLen := A_pad.insideEdges.length
  let ehFilt := A_pad.insideEdges.filter (· < T.m)
  let vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
  let vOld := cylCompactOld vMark T.n
  let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
  let prepBuf := scr + 8
  let p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
  let planScr := p0Buf + p0BufSpace T.n capE
  (scr ↦ ehFilt.length) * (scr + 1 ↦ vOld.length) * Assn.free (scr + 6) 2 *
  cylExtInputKeepAssn tPtr aPtr T A_pad *
  cylExtPrepKeepAssn prepBuf T Ω_T A_pad *
  Assn.free (p0Buf + p0BufSpace vOld.length capE) (p0BufSpace T.n capE - p0BufSpace vOld.length capE) *
  Assn.free (planScr + cylPlanarAScrSpace vOld.length capE)
    (cylPlanarAScrSpace T.n capE - cylPlanarAScrSpace vOld.length capE)

/-- Collapse the live pieces at the end of `cylExtStage1` into `cylExtInputAssn * cylExtStage1OutAssn`. -/
private lemma cylExtStage1_collapse_out {scr tPtr omPtr aPtr : ℕ} {T : Graph} {Ω_T : List ℕ} {A_pad : RimAnswer}
    {mExt : ℕ} {P_0 : PosRot} {d_out : ℕ} {ev_out : Bool} {d_in : ℕ} {ev_in : Bool}
    (hRaw_enc_le : (cylExtRawGraph T Ω_T A_pad.rim (markLtPrefix T.m A_pad.insideEdges A_pad.insideEdges.length)
      (cylCompactNew (extMarksList T.n A_pad.insideVerts A_pad.rim) T.n T.n)
      (cylCompactOld (extMarksList T.n A_pad.insideVerts A_pad.rim) T.n).length).encode.length ≤
      cylExtRawCap T.m Ω_T.length A_pad.rim.length)
    (hvo_le : (cylCompactOld (extMarksList T.n A_pad.insideVerts A_pad.rim) T.n).length ≤ T.n)
    (hmExt_le : mExt ≤ T.m + 2 * Ω_T.length + 2 * A_pad.rim.length) :
    let ehLen := A_pad.insideEdges.length
    let ehMark := markLtPrefix T.m A_pad.insideEdges ehLen
    let vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
    let vOld := cylCompactOld vMark T.n
    let vNew := cylCompactNew vMark T.n T.n
    let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
    let prepBuf := scr + 8
    let p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
    let planScr := p0Buf + p0BufSpace T.n capE
    let isOutBuf := planScr + cylPlanarAScrSpace T.n capE
    let H_raw := cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length
    cylS1FrameAssn scr tPtr aPtr T Ω_T A_pad *
    cylPlanarABRoAssn (prepBuf + ehLen + T.m + 3 * T.n) (prepBuf + ehLen + T.m + T.n) omPtr (aPtr + 1)
      H_raw vNew Ω_T A_pad.rim *
    Assn.block planScr (cylPlanarAScrSpace vOld.length capE) *
    posRotBufAssn p0Buf vOld.length mExt P_0 *
    Assn.block (p0Buf + p0BufSpace vOld.length mExt) (p0BufSpace vOld.length capE - p0BufSpace vOld.length mExt) *
    Assn.block isOutBuf (2 * capE) *
    (scr + 2 ↦ mExt) * (scr + 3 ↦ P_0.m) * (scr + 4 ↦ 2 * d_out + ev_out.toNat) * (scr + 5 ↦ 2 * d_in + ev_in.toNat) ≤
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad *
    cylExtStage1OutAssn scr T Ω_T A_pad mExt P_0 d_out ev_out d_in ev_in := by
  dsimp only
  wr_set ehLen := A_pad.insideEdges.length
  wr_set ehFilt := A_pad.insideEdges.filter (· < T.m)
  wr_set ehMark := markLtPrefix T.m A_pad.insideEdges ehLen
  wr_set vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
  wr_set vOld := cylCompactOld vMark T.n
  wr_set vNew := cylCompactNew vMark T.n T.n
  wr_set capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
  wr_set prepBuf := scr + 8
  wr_set p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
  wr_set planScr := p0Buf + p0BufSpace T.n capE
  wr_set isOutBuf := planScr + cylPlanarAScrSpace T.n capE
  wr_set H_raw := cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length
  have h1 : Assn.free (scr + 6) 2 ≤ Assn.block (scr + 6) 2 := Assn.free_le_block (scr + 6) 2
  have h2 :
      Assn.block (prepBuf + ehLen + T.m + 2 * T.n) T.n *
      Assn.list (prepBuf + ehLen + T.m + 3 * T.n) H_raw.encode *
      Assn.block (prepBuf + ehLen + T.m + 3 * T.n + H_raw.encode.length)
        (cylExtRawCap T.m Ω_T.length A_pad.rim.length - H_raw.encode.length) ≤
      Assn.block (prepBuf + ehLen + T.m + 2 * T.n) (T.n + cylExtRawCap T.m Ω_T.length A_pad.rim.length) := by
    have hb := Assn.list_le_block (a := prepBuf + ehLen + T.m + 3 * T.n) (l := H_raw.encode) rfl
    calc _ ≤ _ := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hb) le_rfl
      _ = _ := by
        rw [block_merge_s1 (by wr_omega), block_merge_s1 (by wr_omega)]
        congr 1; wr_omega
  have h3 :
      Assn.block (p0Buf + p0BufSpace vOld.length mExt) (p0BufSpace vOld.length capE - p0BufSpace vOld.length mExt) *
      Assn.free (p0Buf + p0BufSpace vOld.length capE) (p0BufSpace T.n capE - p0BufSpace vOld.length capE) ≤
      Assn.block (p0Buf + p0BufSpace vOld.length mExt) (p0BufSpace T.n capE - p0BufSpace vOld.length mExt) := by
    have hp1 : p0BufSpace vOld.length mExt ≤ p0BufSpace vOld.length capE := by unfold p0BufSpace; wr_omega
    have hp2 : p0BufSpace vOld.length capE ≤ p0BufSpace T.n capE := by unfold p0BufSpace; wr_omega
    calc _ ≤ _ := Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)
      _ = _ := by
        rw [block_merge_s1 (by wr_omega)]
        congr 1; wr_omega
  have h4 :
      Assn.block planScr (cylPlanarAScrSpace vOld.length capE) *
      Assn.free (planScr + cylPlanarAScrSpace vOld.length capE)
        (cylPlanarAScrSpace T.n capE - cylPlanarAScrSpace vOld.length capE) *
      Assn.block isOutBuf (2 * capE) ≤
      Assn.block planScr (cylPlanarAScrSpace T.n capE + 2 * capE) := by
    have hpl_le : cylPlanarAScrSpace vOld.length capE ≤ cylPlanarAScrSpace T.n capE := by
      unfold cylPlanarAScrSpace planaritySpace; wr_omega
    calc _ ≤ _ := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)) le_rfl
      _ = _ := by
        rw [block_merge_s1 rfl, Nat.add_sub_of_le hpl_le, block_merge_s1 rfl]
  have hprep_part :
      cylExtPrepKeepAssn prepBuf T Ω_T A_pad * Assn.list (prepBuf + ehLen + T.m + 3 * T.n) H_raw.encode ≤
      Assn.list prepBuf ehFilt * Assn.block (prepBuf + ehFilt.length) (ehLen - ehFilt.length) *
      Assn.list (prepBuf + ehLen) ehMark * Assn.list (prepBuf + ehLen + T.m) vOld *
      Assn.block (prepBuf + ehLen + T.m + vOld.length) (T.n - vOld.length) *
      Assn.block (prepBuf + ehLen + T.m + 2 * T.n) (T.n + cylExtRawCap T.m Ω_T.length A_pad.rim.length) := by
    unfold cylExtPrepKeepAssn; dsimp only
    have hl :
        (Assn.list prepBuf ehFilt * Assn.block (prepBuf + ehFilt.length) (ehLen - ehFilt.length) *
         Assn.list (prepBuf + ehLen) ehMark * Assn.list (prepBuf + ehLen + T.m) vOld *
         Assn.block (prepBuf + ehLen + T.m + vOld.length) (T.n - vOld.length) *
         Assn.block (prepBuf + ehLen + T.m + 2 * T.n) T.n *
         Assn.block (prepBuf + ehLen + T.m + 3 * T.n + H_raw.encode.length)
           (cylExtRawCap T.m Ω_T.length A_pad.rim.length - H_raw.encode.length)) *
        Assn.list (prepBuf + ehLen + T.m + 3 * T.n) H_raw.encode =
        (Assn.list prepBuf ehFilt * Assn.block (prepBuf + ehFilt.length) (ehLen - ehFilt.length) *
         Assn.list (prepBuf + ehLen) ehMark * Assn.list (prepBuf + ehLen + T.m) vOld *
         Assn.block (prepBuf + ehLen + T.m + vOld.length) (T.n - vOld.length)) *
        (Assn.block (prepBuf + ehLen + T.m + 2 * T.n) T.n *
         Assn.list (prepBuf + ehLen + T.m + 3 * T.n) H_raw.encode *
         Assn.block (prepBuf + ehLen + T.m + 3 * T.n + H_raw.encode.length)
           (cylExtRawCap T.m Ω_T.length A_pad.rim.length - H_raw.encode.length)) := by
      have hcomm : ∀ a b c d : Assn, a * b * c * d = a * (b * d * c) := fun a b c d => by ac_rfl
      exact hcomm _ _ _ _
    rw [hl]
    exact Assn.mul_le_mul_of_le le_rfl h2
  -- Group into ≤ 10 top-level opaque variables so `ac_rfl` is instant!
  wr_set gSlots := (scr ↦ ehFilt.length) * (scr + 1 ↦ vOld.length)
  wr_set gSlots2 := (scr + 2 ↦ mExt) * (scr + 3 ↦ P_0.m) * (scr + 4 ↦ 2 * d_out + ev_out.toNat) * (scr + 5 ↦ 2 * d_in + ev_in.toNat)
  wr_set gRo := Assn.list omPtr Ω_T * Assn.list (aPtr + 1) A_pad.rim
  wr_set gP0 := posRotBufAssn p0Buf vOld.length mExt P_0
  wr_set aF6 := Assn.free (scr + 6) 2
  wr_set aIK := cylExtInputKeepAssn tPtr aPtr T A_pad
  wr_set aPK := cylExtPrepKeepAssn prepBuf T Ω_T A_pad
  wr_set aFP0 := Assn.free (p0Buf + p0BufSpace vOld.length capE) (p0BufSpace T.n capE - p0BufSpace vOld.length capE)
  wr_set aFPl := Assn.free (planScr + cylPlanarAScrSpace vOld.length capE)
    (cylPlanarAScrSpace T.n capE - cylPlanarAScrSpace vOld.length capE)
  wr_set aHR := Assn.list (prepBuf + ehLen + T.m + 3 * T.n) H_raw.encode
  wr_set aVN := Assn.list (prepBuf + ehLen + T.m + T.n) vNew
  wr_set aBPl := Assn.block planScr (cylPlanarAScrSpace vOld.length capE)
  wr_set aBP0 := Assn.block (p0Buf + p0BufSpace vOld.length mExt) (p0BufSpace vOld.length capE - p0BufSpace vOld.length mExt)
  wr_set aBIO := Assn.block isOutBuf (2 * capE)
  have hfr_eq : cylS1FrameAssn scr tPtr aPtr T Ω_T A_pad = gSlots * aF6 * aIK * aPK * aFP0 * aFPl := rfl
  have hro_eq : cylPlanarABRoAssn (prepBuf + ehLen + T.m + 3 * T.n) (prepBuf + ehLen + T.m + T.n) omPtr (aPtr + 1)
        H_raw vNew Ω_T A_pad.rim = aHR * aVN * gRo := by
    unfold cylPlanarABRoAssn; dsimp only [gRo, aHR, aVN]; ac_rfl
  rw [hfr_eq, hro_eq]
  have hfold_s2 : ∀ A : Assn,
      A * (scr + 2 ↦ mExt) * (scr + 3 ↦ P_0.m) * (scr + 4 ↦ 2 * d_out + ev_out.toNat) * (scr + 5 ↦ 2 * d_in + ev_in.toNat) =
      A * gSlots2 := fun A => by dsimp only [gSlots2]; simp only [mul_assoc]
  rw [hfold_s2]
  have hre_l :
      (gSlots * aF6 * aIK * aPK * aFP0 * aFPl) * (aHR * aVN * gRo) * aBPl * gP0 * aBP0 * aBIO * gSlots2 =
      ((aIK * gRo) * (gSlots * gSlots2 * aVN * gP0)) * aF6 * (aPK * aHR) * (aBP0 * aFP0) * (aBPl * aFPl * aBIO) := by
    have hperm : ∀ s1 f6 ik pk fp0 fpl hr vn ro bpl gp0 bp0 bio s2 : Assn,
        (s1 * f6 * ik * pk * fp0 * fpl) * (hr * vn * ro) * bpl * gp0 * bp0 * bio * s2 =
        ((ik * ro) * (s1 * s2 * vn * gp0)) * f6 * (pk * hr) * (bp0 * fp0) * (bpl * fpl * bio) := by
      intro s1 f6 ik pk fp0 fpl hr vn ro bpl gp0 bp0 bio s2
      have hA : (s1 * f6 * ik * pk * fp0 * fpl) * (hr * vn * ro) =
          (s1 * ik * vn * ro) * (f6 * (pk * hr)) * (fp0 * fpl) := by
        have hA1 : s1 * f6 * ik * pk * fp0 * fpl = (s1 * ik) * f6 * pk * (fp0 * fpl) := by ac_rfl
        rw [hA1]; ac_rfl
      have hB : bpl * gp0 * bp0 * bio * s2 = (gp0 * s2) * bp0 * (bpl * bio) := by ac_rfl
      have hC : ∀ x y z u v w : Assn,
          (x * y * z) * u * v * w = (x * u) * y * (z * v * w) := fun _ _ _ _ _ _ => by ac_rfl
      rw [hA]
      have hD : ∀ p q r s t u v w : Assn,
          p * q * r * s * t * u * v * w = (p * t * w) * q * (u * r * s * v) := by
        intro p q r s t u v w
        have h1' : p * q * r * s * t = (p * t) * q * (r * s) := by ac_rfl
        rw [h1']; ac_rfl
      rw [hD (s1 * ik * vn * ro) (f6 * (pk * hr)) (fp0 * fpl) bpl gp0 bp0 bio s2]
      have hE1 : (s1 * ik * vn * ro) * gp0 * s2 = (ik * ro) * (s1 * s2 * vn * gp0) := by ac_rfl
      have hE2 : bp0 * (fp0 * fpl) * bpl * bio = (bp0 * fp0) * (bpl * fpl * bio) := by ac_rfl
      rw [hE1, hE2]; ac_rfl
    exact hperm gSlots aF6 aIK aPK aFP0 aFPl aHR aVN gRo aBPl gP0 aBP0 aBIO gSlots2
  rw [hre_l]
  have hinp_eq : aIK * gRo = cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad := by
    rw [cylExtInputAssn_split tPtr omPtr aPtr T Ω_T A_pad]; dsimp only [aIK, gRo]; exact (mul_assoc _ _ _).symm
  rw [hinp_eq]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le le_rfl h1) hprep_part) h3) h4) (le_of_eq ?_)
  wr_set gPrep := Assn.list prepBuf ehFilt * Assn.block (prepBuf + ehFilt.length) (ehLen - ehFilt.length) *
      Assn.list (prepBuf + ehLen) ehMark * Assn.list (prepBuf + ehLen + T.m) vOld *
      Assn.block (prepBuf + ehLen + T.m + vOld.length) (T.n - vOld.length)
  have hout_eq : cylExtStage1OutAssn scr T Ω_T A_pad mExt P_0 d_out ev_out d_in ev_in =
      gSlots * gSlots2 * Assn.block (scr + 6) 2 * gPrep * aVN *
      Assn.block (prepBuf + ehLen + T.m + 2 * T.n) (T.n + cylExtRawCap T.m Ω_T.length A_pad.rim.length) *
      gP0 *
      Assn.block (p0Buf + p0BufSpace vOld.length mExt) (p0BufSpace T.n capE - p0BufSpace vOld.length mExt) *
      Assn.block planScr (cylPlanarAScrSpace T.n capE + 2 * capE) := by
    unfold cylExtStage1OutAssn
    dsimp only [gSlots, gSlots2, gPrep, gP0, aVN, ehLen, ehFilt, ehMark, vMark, vOld, vNew, capE, prepBuf, p0Buf, planScr]
    simp only [mul_assoc]
  rw [hout_eq]
  wr_set b6 := Assn.block (scr + 6) 2
  wr_set bR := Assn.block (prepBuf + ehLen + T.m + 2 * T.n) (T.n + cylExtRawCap T.m Ω_T.length A_pad.rim.length)
  wr_set bP := Assn.block (p0Buf + p0BufSpace vOld.length mExt) (p0BufSpace T.n capE - p0BufSpace vOld.length mExt)
  wr_set bS := Assn.block planScr (cylPlanarAScrSpace T.n capE + 2 * capE)
  have hfin : ∀ i s1 s2 vn gp b6_ gp_ br bp bs : Assn,
      i * (s1 * s2 * vn * gp) * b6_ * (gp_ * br) * bp * bs =
      i * (s1 * s2 * b6_ * gp_ * vn * br * gp * bp * bs) := by
    intro i s1 s2 vn gp b6_ gp_ br bp bs
    have h1' : (s1 * s2 * vn * gp) * b6_ * (gp_ * br) = (s1 * s2 * b6_ * gp_ * vn * br * gp) := by ac_rfl
    have h2' : ∀ a b c d e f : Assn, a * b * c * d * e * f = a * (b * c * d * e * f) := fun _ _ _ _ _ _ => by ac_rfl
    rw [h2', h1']
  exact hfin _ _ _ _ _ _ _ _ _ _

private lemma cylExtStage1_pack_ab {scr tPtr omPtr aPtr : ℕ} {T : Graph} {Ω_T : List ℕ} {A_pad : RimAnswer}
    (hvo_le : (cylCompactOld (extMarksList T.n A_pad.insideVerts A_pad.rim) T.n).length ≤ T.n) :
    let ehLen := A_pad.insideEdges.length
    let ehFilt := A_pad.insideEdges.filter (· < T.m)
    let ehMark := markLtPrefix T.m A_pad.insideEdges ehLen
    let vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
    let vOld := cylCompactOld vMark T.n
    let vNew := cylCompactNew vMark T.n T.n
    let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
    let prepBuf := scr + 8
    let p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
    let planScr := p0Buf + p0BufSpace T.n capE
    let isOutBuf := planScr + cylPlanarAScrSpace T.n capE
    (scr ↦ ehFilt.length) * (scr + 1 ↦ vOld.length) * Assn.free (scr + 2) 6 *
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad *
    cylExtPrepBufAssn prepBuf T Ω_T A_pad *
    Assn.free p0Buf (p0BufSpace T.n capE + cylPlanarAScrSpace T.n capE + 2 * capE) =
    cylS1FrameAssn scr tPtr aPtr T Ω_T A_pad *
    cylPlanarABRoAssn (prepBuf + ehLen + T.m + 3 * T.n) (prepBuf + ehLen + T.m + T.n) omPtr (aPtr + 1)
      (cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length) vNew Ω_T A_pad.rim *
    Assn.free planScr (cylPlanarAScrSpace vOld.length capE) *
    Assn.free p0Buf (p0BufSpace vOld.length capE) *
    Assn.free isOutBuf (2 * capE) *
    (scr + 2 ↦ 0) * (scr + 3 ↦ 0) * (scr + 4 ↦ 0) * (scr + 5 ↦ 0) := by
  dsimp only
  wr_set ehLen := A_pad.insideEdges.length
  wr_set ehFilt := A_pad.insideEdges.filter (· < T.m)
  wr_set ehMark := markLtPrefix T.m A_pad.insideEdges ehLen
  wr_set vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
  wr_set vOld := cylCompactOld vMark T.n
  wr_set vNew := cylCompactNew vMark T.n T.n
  wr_set capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
  wr_set prepBuf := scr + 8
  wr_set p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
  wr_set planScr := p0Buf + p0BufSpace T.n capE
  wr_set isOutBuf := planScr + cylPlanarAScrSpace T.n capE
  have hp0_le_n : p0BufSpace vOld.length capE ≤ p0BufSpace T.n capE := by unfold p0BufSpace; wr_omega
  have hpl_le_n : cylPlanarAScrSpace vOld.length capE ≤ cylPlanarAScrSpace T.n capE := by
    unfold cylPlanarAScrSpace planaritySpace; wr_omega
  wr_set gSlots := (scr ↦ ehFilt.length) * (scr + 1 ↦ vOld.length)
  wr_set gSlots2 := (scr + 2 ↦ 0) * (scr + 3 ↦ 0) * (scr + 4 ↦ 0) * (scr + 5 ↦ 0)
  wr_set aF6 := Assn.free (scr + 6) 2
  wr_set aIK := cylExtInputKeepAssn tPtr aPtr T A_pad
  wr_set aPK := cylExtPrepKeepAssn prepBuf T Ω_T A_pad
  wr_set aRo := Assn.list omPtr Ω_T * Assn.list (aPtr + 1) A_pad.rim
  wr_set aHR := Assn.list (prepBuf + ehLen + T.m + 3 * T.n) (cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length).encode
  wr_set aVN := Assn.list (prepBuf + ehLen + T.m + T.n) vNew
  wr_set aP0 := Assn.free p0Buf (p0BufSpace vOld.length capE)
  wr_set aFP0 := Assn.free (p0Buf + p0BufSpace vOld.length capE) (p0BufSpace T.n capE - p0BufSpace vOld.length capE)
  wr_set aPl := Assn.free planScr (cylPlanarAScrSpace vOld.length capE)
  wr_set aFPl := Assn.free (planScr + cylPlanarAScrSpace vOld.length capE)
    (cylPlanarAScrSpace T.n capE - cylPlanarAScrSpace vOld.length capE)
  wr_set aIO := Assn.free isOutBuf (2 * capE)
  have h6 : Assn.free (scr + 2) 6 = gSlots2 * aF6 := by
    dsimp only [gSlots2, aF6]; simp [Assn.free, Assn.list]; ac_rfl
  have hTail : Assn.free p0Buf (p0BufSpace T.n capE + cylPlanarAScrSpace T.n capE + 2 * capE) =
      (aP0 * aFP0) * (aPl * aFPl) * aIO := by
    rw [show p0BufSpace T.n capE + cylPlanarAScrSpace T.n capE + 2 * capE =
        p0BufSpace T.n capE + (cylPlanarAScrSpace T.n capE + 2 * capE) by wr_omega,
      free_split_s1, show p0Buf + p0BufSpace T.n capE = planScr from rfl,
      free_split_s1, show planScr + cylPlanarAScrSpace T.n capE = isOutBuf from rfl]
    have hA : Assn.free p0Buf (p0BufSpace T.n capE) = aP0 * aFP0 := by
      dsimp only [aP0, aFP0]; rw [← free_split_s1, Nat.add_sub_of_le hp0_le_n]
    have hB : Assn.free planScr (cylPlanarAScrSpace T.n capE) = aPl * aFPl := by
      dsimp only [aPl, aFPl]; rw [← free_split_s1, Nat.add_sub_of_le hpl_le_n]
    rw [hA, hB]; exact (mul_assoc _ _ _).symm
  have hIn : cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad = aIK * aRo := by
    rw [cylExtInputAssn_split tPtr omPtr aPtr T Ω_T A_pad]; dsimp only [aIK, aRo]; exact mul_assoc _ _ _
  have hPr : cylExtPrepBufAssn prepBuf T Ω_T A_pad = aPK * (aHR * aVN) := by
    rw [cylExtPrepBufAssn_split prepBuf T Ω_T A_pad]
    change aPK * aVN * aHR = aPK * (aHR * aVN)
    rw [mul_assoc, mul_comm aVN aHR]
  have hfr_eq : cylS1FrameAssn scr tPtr aPtr T Ω_T A_pad = gSlots * aF6 * aIK * aPK * aFP0 * aFPl := rfl
  have hro_eq : cylPlanarABRoAssn (prepBuf + ehLen + T.m + 3 * T.n) (prepBuf + ehLen + T.m + T.n) omPtr (aPtr + 1)
      (cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length) vNew Ω_T A_pad.rim = (aHR * aVN) * aRo := by
    unfold cylPlanarABRoAssn; dsimp only [aHR, aVN, aRo]; exact mul_assoc _ _ _
  have hfold_s2 : ∀ A : Assn, A * (scr + 2 ↦ 0) * (scr + 3 ↦ 0) * (scr + 4 ↦ 0) * (scr + 5 ↦ 0) = A * gSlots2 :=
    fun A => by dsimp only [gSlots2]; simp only [mul_assoc]
  rw [hfr_eq, hro_eq, hfold_s2, h6, hIn, hPr, hTail]
  have hp : ∀ s1 s2 f6 ik ro pk hv p0 fp0 pl fpl io : Assn,
      s1 * (s2 * f6) * (ik * ro) * (pk * hv) * ((p0 * fp0) * (pl * fpl) * io) =
      (s1 * f6 * ik * pk * fp0 * fpl) * (hv * ro) * pl * p0 * io * s2 := by
    intro s1 s2 f6 ik ro pk hv p0 fp0 pl fpl io
    have ha : s1 * (s2 * f6) * (ik * ro) * (pk * hv) = (s1 * f6 * ik * pk) * (hv * ro) * s2 := by ac_rfl
    have hb : ((p0 * fp0) * (pl * fpl) * io) = (fp0 * fpl) * (pl * p0 * io) := by ac_rfl
    rw [ha, hb]; ac_rfl
  exact hp gSlots gSlots2 aF6 aIK aRo aPK (aHR * aVN) aP0 aFP0 aPl aFPl aIO

def cylExtStage1BSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ × RimAnswer) where
  pre := fun (T, Ω_T, d, pad, A_pad) args => ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (scr : ℕ),
    let ehLen := A_pad.insideEdges.length
    let ehFilt := A_pad.insideEdges.filter (· < T.m)
    let vOld := cylCompactOld (extMarksList T.n A_pad.insideVerts A_pad.rim) T.n
    let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
    let p0Buf := scr + 8 + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
    ⌜args = [tPtr, aPtr, omPtr, Ω_T.length, scr, T.n, T.m, A_pad.rim.length, ehLen] ∧
      (Society.mk T Ω_T).IsValid ∧ 4 ≤ Ω_T.length ∧ FourNeighbourOff T Ω_T ∧
      A_pad.IsValid (padLoops T Ω_T pad) Ω_T d ∧
      tPtr + T.encode.length < 2 ^ w ∧ aPtr + A_pad.encode.length < 2 ^ w ∧
      omPtr + Ω_T.length < 2 ^ w ∧
      scr + cylExtStage1Space T.n T.m Ω_T.length A_pad.rim.length ehLen < 2 ^ w ∧
      4 * capE + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    (scr ↦ ehFilt.length) * (scr + 1 ↦ vOld.length) * Assn.free (scr + 2) 6 *
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad *
    cylExtPrepBufAssn (scr + 8) T Ω_T A_pad *
    Assn.free p0Buf (p0BufSpace T.n capE + cylPlanarAScrSpace T.n capE + 2 * capE)
  post := fun (T, Ω_T, d, pad, A_pad) args v =>
    ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (scr : ℕ)
      (mExt : ℕ) (P_0 : PosRot) (d_out : ℕ) (ev_out : Bool) (d_in : ℕ) (ev_in : Bool),
    let A := unpadRimAnswer T.m pad A_pad
    let vOld := cylCompactOld (extMarksList T.n A_pad.insideVerts A_pad.rim) T.n
    let vNew := cylCompactNew (extMarksList T.n A_pad.insideVerts A_pad.rim) T.n T.n
    ⌜args = [tPtr, aPtr, omPtr, Ω_T.length, scr, T.n, T.m, A_pad.rim.length, A_pad.insideEdges.length] ∧ v = 0 ∧
      P_0.m ≤ mExt ∧ mExt ≤ T.m + 2 * Ω_T.length + 2 * A_pad.rim.length ∧
      CylP0Props T Ω_T d A vOld.length (fun i => vOld.getD i 0) (fun u => vNew.getD u 0) P_0 ∧
      ∃ hd_out : d_out < 2 * P_0.m, ∃ hd_in : d_in < 2 * P_0.m,
        let f_out : Fin P_0.toMap.F :=
          if ev_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        let f_in : Fin P_0.toMap.F :=
          if ev_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_out = Ω_T.length ∧
        (∀ i : Fin Ω_T.length, vOld.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) 0 = Ω_T[i]) ∧
        P_0.toMap.faceLength f_in = A.rim.length ∧
        (∀ i : Fin A.rim.length, vOld.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_in).1 / 2)) 0 = A.rim[i]) ∧
        ¬ P_0.toMap.SameFace f_out f_in⌝ *
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad *
    cylExtStage1OutAssn scr T Ω_T A_pad mExt P_0 d_out ev_out d_in ev_in

def cylExtStage1BCallSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ × RimAnswer × ℕ) where
  pre := fun (T, Ω_T, d, pad, A_pad, tPtr) args => ⨆ (aPtr : ℕ) (omPtr : ℕ) (scr : ℕ),
    let ehLen := A_pad.insideEdges.length
    let ehFilt := A_pad.insideEdges.filter (· < T.m)
    let vOld := cylCompactOld (extMarksList T.n A_pad.insideVerts A_pad.rim) T.n
    let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
    let prepBuf := scr + 8
    let p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
    let planScr := p0Buf + p0BufSpace T.n capE
    let isOutBuf := planScr + cylPlanarAScrSpace T.n capE
    ⌜args = [aPtr, omPtr, Ω_T.length, scr, prepBuf + ehLen + T.m + 3 * T.n, prepBuf + ehLen + T.m + T.n,
             capE, p0Buf, planScr, isOutBuf, A_pad.rim.length] ∧
      (Society.mk T Ω_T).IsValid ∧ 4 ≤ Ω_T.length ∧ FourNeighbourOff T Ω_T ∧
      A_pad.IsValid (padLoops T Ω_T pad) Ω_T d ∧
      tPtr + T.encode.length < 2 ^ w ∧ aPtr + A_pad.encode.length < 2 ^ w ∧
      omPtr + Ω_T.length < 2 ^ w ∧
      scr + cylExtStage1Space T.n T.m Ω_T.length A_pad.rim.length ehLen < 2 ^ w ∧
      4 * capE + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    (scr ↦ ehFilt.length) * (scr + 1 ↦ vOld.length) * Assn.free (scr + 2) 6 *
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad *
    cylExtPrepBufAssn prepBuf T Ω_T A_pad *
    Assn.free p0Buf (p0BufSpace T.n capE + cylPlanarAScrSpace T.n capE + 2 * capE)
  post := fun (T, Ω_T, d, pad, A_pad, tPtr) args v =>
    ⨆ (aPtr : ℕ) (omPtr : ℕ) (scr : ℕ)
      (mExt : ℕ) (P_0 : PosRot) (d_out : ℕ) (ev_out : Bool) (d_in : ℕ) (ev_in : Bool),
    let A := unpadRimAnswer T.m pad A_pad
    let ehLen := A_pad.insideEdges.length
    let vOld := cylCompactOld (extMarksList T.n A_pad.insideVerts A_pad.rim) T.n
    let vNew := cylCompactNew (extMarksList T.n A_pad.insideVerts A_pad.rim) T.n T.n
    let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
    let prepBuf := scr + 8
    let p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
    let planScr := p0Buf + p0BufSpace T.n capE
    let isOutBuf := planScr + cylPlanarAScrSpace T.n capE
    ⌜args = [aPtr, omPtr, Ω_T.length, scr, prepBuf + ehLen + T.m + 3 * T.n, prepBuf + ehLen + T.m + T.n,
             capE, p0Buf, planScr, isOutBuf, A_pad.rim.length] ∧ v = 0 ∧
      P_0.m ≤ mExt ∧ mExt ≤ capE ∧
      CylP0Props T Ω_T d A vOld.length (fun i => vOld.getD i 0) (fun u => vNew.getD u 0) P_0 ∧
      ∃ hd_out : d_out < 2 * P_0.m, ∃ hd_in : d_in < 2 * P_0.m,
        let f_out : Fin P_0.toMap.F :=
          if ev_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        let f_in : Fin P_0.toMap.F :=
          if ev_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_out = Ω_T.length ∧
        (∀ i : Fin Ω_T.length, vOld.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) 0 = Ω_T[i]) ∧
        P_0.toMap.faceLength f_in = A.rim.length ∧
        (∀ i : Fin A.rim.length, vOld.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_in).1 / 2)) 0 = A.rim[i]) ∧
        ¬ P_0.toMap.SameFace f_out f_in⌝ *
    cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad *
    cylExtStage1OutAssn scr T Ω_T A_pad mExt P_0 d_out ev_out d_in ev_in

section
attribute [local irreducible] cylExtInputAssn cylExtPrepBufAssn cylPlanarABRoAssn
  cylS1FrameAssn cylExtStage1OutAssn posRotBufAssn

theorem cylExtStage1BCall_meets {w : ℕ} {p : Program} {f planABP : ℕ}
    (hp : p.procs[f]? = some (cylExtStage1BCall planABP))
    (hplanAB : Meets w p planABP ((cylExtPlanarABSpec w).withCost fun x _ =>
      9900 * (x.nExt + x.capE + 3) + 170 * x.Ω_T.length + 110 * x.A.rim.length + 2100)) :
    Meets w p f ((cylExtStage1BCallSpec w).withCost fun x _ =>
      let (T, Ω_T, _, _, A_pad, _) := x
      10000 * (T.n + T.m + 2 * Ω_T.length + 2 * A_pad.rim.length + 3) + 2200) := by
  sep_enter ⟨T, Ω_T, d, pad, A_pad, tPtr⟩ with hS hΩ4 h4n hA_pad htFit haFit homFit hscrFit h4c hw4
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtStage1BCallSpec w).post (T, Ω_T, d, pad, A_pad, tPtr)
        [aPtr, omPtr, Ω_T.length, scr,
         scr + 8 + A_pad.insideEdges.length + T.m + 3 * T.n,
         scr + 8 + A_pad.insideEdges.length + T.m + T.n,
         T.m + 2 * Ω_T.length + 2 * A_pad.rim.length,
         scr + 8 + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length,
         scr + 8 + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length +
           p0BufSpace T.n (T.m + 2 * Ω_T.length + 2 * A_pad.rim.length),
         scr + 8 + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length +
           p0BufSpace T.n (T.m + 2 * Ω_T.length + 2 * A_pad.rim.length) +
           cylPlanarAScrSpace T.n (T.m + 2 * Ω_T.length + 2 * A_pad.rim.length),
         A_pad.rim.length] o.value) = postFn
  wr_set A := unpadRimAnswer T.m pad A_pad
  have hA : A.IsValid T Ω_T d := unpadRimAnswer_isValid hS hΩ4 hA_pad
  wr_set ehLen := A_pad.insideEdges.length
  wr_set ehMark := markLtPrefix T.m A_pad.insideEdges ehLen
  wr_set vMark := extMarksList T.n A_pad.insideVerts A_pad.rim
  wr_set vOld := cylCompactOld vMark T.n
  wr_set vNew := cylCompactNew vMark T.n T.n
  wr_set capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
  have ⟨hvo_le, hvn_len, hvOld_mem, hvNew_vOld, hvOld_vNew⟩ := cylCompact_ext_props (T := T) (A := A)
  change vOld.length ≤ T.n at hvo_le
  change vNew.length = T.n at hvn_len
  have hehMark : ∀ j < T.m, ehMark.getD j 0 = 0 ↔ j ∉ A.insideEdges := by
    intro j hj
    simp only [ehMark, markLtPrefix, ehLen, List.take_length, A, unpadRimAnswer]
    rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    simp only [List.mem_filter, decide_eq_true_eq, hj, and_true]
    split_ifs with h <;> simp [h]
  wr_set prepBuf := scr + 8
  wr_set p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
  wr_set planScr := p0Buf + p0BufSpace T.n capE
  wr_set isOutBuf := planScr + cylPlanarAScrSpace T.n capE
  have hscr_unfold : scr + (8 + (ehLen + T.m + 3 * T.n + (2 + 2 * T.m + 4 * Ω_T.length + 4 * A_pad.rim.length)) +
      (2 * T.n + 11 * capE + 5) +
      ((T.n + 3 + 4 * capE) + (2 + 3 * capE + (T.n + 2)) + (T.n + 3 + 4 * capE) + 64 * (T.n + 2 + capE + 2)) +
      2 * capE) < 2 ^ w := hscrFit
  sep_step -- nExt := mem[scr + 1]
  have hpack := cylExtStage1_pack_ab (scr := scr) (tPtr := tPtr) (omPtr := omPtr) (aPtr := aPtr)
    (T := T) (Ω_T := Ω_T) (A_pad := A_pad) hvo_le
  dsimp only at hpack
  have hro_unpad :
      cylPlanarABRoAssn (prepBuf + ehLen + T.m + 3 * T.n) (prepBuf + ehLen + T.m + T.n) omPtr (aPtr + 1)
        (cylExtRawGraph T Ω_T A_pad.rim ehMark vNew vOld.length) vNew Ω_T A_pad.rim =
      cylPlanarABRoAssn (prepBuf + ehLen + T.m + 3 * T.n) (prepBuf + ehLen + T.m + T.n) omPtr (aPtr + 1)
        (cylExtRawGraph T Ω_T A.rim ehMark vNew vOld.length) vNew Ω_T A.rim := rfl
  rw [hro_unpad] at hpack
  sep_apply hpack
  have hRaw_m : (cylExtRawGraph T Ω_T A.rim ehMark vNew vOld.length).m ≤ capE := by
    have hes := extNonLoopEdgesPrefix_length_le T ehMark vNew T.m
    change (extNonLoopEdgesPrefix T ehMark vNew T.edges.length).length ≤ T.edges.length at hes
    simp only [cylExtRawGraph, Graph.m, List.length_append, length_rimAndSpokeEdgesPrefix, A, unpadRimAnswer, capE]
    wr_omega
  have hRaw_enc_le : (cylExtRawGraph T Ω_T A.rim ehMark vNew vOld.length).encode.length ≤
      cylExtRawCap T.m Ω_T.length A_pad.rim.length := by
    rw [graph_encode_len_s1]; unfold cylExtRawCap; dsimp only [capE] at hRaw_m; wr_omega
  have hRawFit : prepBuf + ehLen + T.m + 3 * T.n + (cylExtRawGraph T Ω_T A.rim ehMark vNew vOld.length).encode.length < 2 ^ w := by
    unfold cylExtRawCap at hRaw_enc_le; dsimp only [prepBuf]; wr_omega
  have hA_len := length_rimAnswer_encode A_pad
  have hpl_le_n : cylPlanarAScrSpace vOld.length capE ≤ cylPlanarAScrSpace T.n capE := by
    unfold cylPlanarAScrSpace planaritySpace; wr_omega
  have hp0_le_n : p0BufSpace vOld.length capE ≤ p0BufSpace T.n capE := by unfold p0BufSpace; wr_omega
  have hplFit : planScr + cylPlanarAScrSpace vOld.length capE < 2 ^ w := by
    have h1 : planScr + cylPlanarAScrSpace T.n capE < 2 ^ w := by
      dsimp only [planScr, p0Buf, prepBuf]; unfold cylExtPrepSpace cylExtRawCap p0BufSpace cylPlanarAScrSpace planaritySpace; wr_omega
    wr_omega
  have hp0Fit : p0Buf + p0BufSpace vOld.length capE < 2 ^ w := by
    have h1 : p0Buf + p0BufSpace T.n capE < 2 ^ w := by
      dsimp only [p0Buf, prepBuf]; unfold cylExtPrepSpace cylExtRawCap p0BufSpace; wr_omega
    wr_omega
  have hdisj_pl : planScr + cylPlanarAScrSpace vOld.length capE ≤ p0Buf ∨ p0Buf + p0BufSpace vOld.length capE ≤ planScr := by
    right; dsimp only [planScr]; wr_omega
  have haRimFit : aPtr + 1 + A.rim.length < 2 ^ w := by dsimp only [A, unpadRimAnswer]; wr_omega
  have hisOFit : isOutBuf + 2 * capE < 2 ^ w := by
    dsimp only [isOutBuf, planScr, p0Buf, prepBuf]
    unfold cylExtPrepSpace cylExtRawCap p0BufSpace cylPlanarAScrSpace planaritySpace; wr_omega
  sep_step from ⟨T, Ω_T, d, A, vOld.length, vOld, vNew, ehMark, capE⟩ with _ hm0_le hmExt_le hP0_props hrims -- planABP(...)
  have hcol := cylExtStage1_collapse_out (scr := scr) (tPtr := tPtr) (omPtr := omPtr) (aPtr := aPtr)
    (T := T) (Ω_T := Ω_T) (A_pad := A_pad)
    (mExt := mExt) (P_0 := P_0) (d_out := d_out) (ev_out := ev_out) (d_in := d_in) (ev_in := ev_in)
    hRaw_enc_le hvo_le hmExt_le
  dsimp only at hcol
  rw [hro_unpad] at hcol
  sep_apply hcol
  subst hPost
  sep_step -- return 0

theorem cylExtStage1B_meets {w : ℕ} {p : Program} {f callP : ℕ}
    (hp : p.procs[f]? = some (cylExtStage1B callP))
    (hcall : Meets w p callP ((cylExtStage1BCallSpec w).withCost fun x _ =>
      let (T, Ω_T, _, _, A_pad, _) := x
      10000 * (T.n + T.m + 2 * Ω_T.length + 2 * A_pad.rim.length + 3) + 2200)) :
    Meets w p f ((cylExtStage1BSpec w).withCost fun x _ =>
      let (T, Ω_T, _, _, A_pad) := x
      10000 * (T.n + T.m + 2 * Ω_T.length + 2 * A_pad.rim.length + 3) + 2400) := by
  sep_enter ⟨T, Ω_T, d, pad, A_pad⟩ with hS hΩ4 h4n hA_pad htFit haFit homFit hscrFit h4c hw4
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtStage1BSpec w).post (T, Ω_T, d, pad, A_pad)
        [tPtr, aPtr, omPtr, Ω_T.length, scr, T.n, T.m, A_pad.rim.length, A_pad.insideEdges.length] o.value) = postFn
  wr_set ehLen := A_pad.insideEdges.length
  wr_set capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
  wr_set prepBuf := scr + 8
  wr_set p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
  wr_set planScr := p0Buf + p0BufSpace T.n capE
  wr_set isOutBuf := planScr + cylPlanarAScrSpace T.n capE
  have hscr_unfold : scr + (8 + (ehLen + T.m + 3 * T.n + (2 + 2 * T.m + 4 * Ω_T.length + 4 * A_pad.rim.length)) +
      (2 * T.n + 11 * capE + 5) +
      ((T.n + 3 + 4 * capE) + (2 + 3 * capE + (T.n + 2)) + (T.n + 3 + 4 * capE) + 64 * (T.n + 2 + capE + 2)) +
      2 * capE) < 2 ^ w := hscrFit
  sep_step; have hcapE_eq : capE_1 = capE := by dsimp only [capE]; wr_omega
  sep_step -- prepBuf (inlined)
  sep_step; have hp0B_eq : p0Buf_1 = p0Buf := by dsimp only [p0Buf, prepBuf]; unfold cylExtPrepSpace cylExtRawCap; wr_omega
  sep_step; have hplS_eq : planScr_1 = planScr := by dsimp only [planScr, p0Buf, prepBuf]; unfold p0BufSpace; wr_omega
  sep_step; have hisO_eq : isOutBuf_1 = isOutBuf := by
    dsimp only [isOutBuf, planScr]; unfold cylPlanarAScrSpace planaritySpace; wr_omega
  sep_step; have hhRaw_eq : hRawPtr = prepBuf + ehLen + T.m + 3 * T.n := by wr_omega
  sep_step; have hvNew_eq : vNewPtr = prepBuf + ehLen + T.m + T.n := by wr_omega
  rw [hcapE_eq, hp0B_eq, hplS_eq, hisO_eq, hhRaw_eq, hvNew_eq]
  sep_step from (T, Ω_T, d, pad, A_pad, tPtr) with hm0_le hmExt_le hP0_props hrims -- x := callP(...)
  subst hPost
  sep_step -- return 0

end

theorem cylExtStage1_meets {w : ℕ} {p : Program} {f stage1AP stage1BP : ℕ}
    (hp : p.procs[f]? = some (cylExtStage1 stage1AP stage1BP))
    (hstage1A : Meets w p stage1AP ((cylExtStage1ASpec w).withCost fun x _ =>
      let (T, Ω_T, A_pad) := x
      110 * T.n + 125 * T.m + 105 * Ω_T.length +
        150 * A_pad.rim.length + 50 * A_pad.insideVerts.length + 70 * A_pad.insideEdges.length + 600))
    (hstage1B : Meets w p stage1BP ((cylExtStage1BSpec w).withCost fun x _ =>
      let (T, Ω_T, _, _, A_pad) := x
      10000 * (T.n + T.m + 2 * Ω_T.length + 2 * A_pad.rim.length + 3) + 2400)) :
    Meets w p f ((cylExtStage1Spec w).withCost fun x _ =>
      let (T, Ω_T, _, _, A_pad) := x
      10300 * (T.n + T.m + 2 * Ω_T.length + 2 * A_pad.rim.length + 3) +
        50 * A_pad.insideVerts.length + 70 * A_pad.insideEdges.length + 3200) := by
  sep_enter ⟨T, Ω_T, d, pad, A_pad⟩ with hS hΩ4 h4n hA_pad htFit haFit homFit hscrFit h4c hw4
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExtStage1Spec w).post (T, Ω_T, d, pad, A_pad) [tPtr, aPtr, omPtr, Ω_T.length, scr] o.value) = postFn
  wr_set A := unpadRimAnswer T.m pad A_pad
  have hA : A.IsValid T Ω_T d := unpadRimAnswer_isValid hS hΩ4 hA_pad
  have hClt : ∀ v ∈ A_pad.rim, v < T.n := hA.2.2.2.1
  have hWlt : ∀ v ∈ A_pad.insideVerts, v < T.n := fun v hv => hA.2.2.2.2.2.1 v (List.mem_toFinset.mpr hv)
  wr_set ehLen := A_pad.insideEdges.length
  wr_set capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
  wr_set prepBuf := scr + 8
  wr_set p0Buf := prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen
  have hscr_unfold : scr + (8 + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen +
      (p0BufSpace T.n capE + cylPlanarAScrSpace T.n capE + 2 * capE)) < 2 ^ w := by
    have h1 := hscrFit; unfold cylExtStage1Space at h1; dsimp only [capE, ehLen] at h1 ⊢; wr_omega
  sep_apply (show cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad =
      Assn.list tPtr T.encode * Assn.list omPtr Ω_T * Assn.list aPtr A_pad.encode from rfl)
  sep_apply Wram.list_encode_eq tPtr T
  sep_step; sep_step -- tN, tM
  sep_apply (Wram.list_encode_eq tPtr T).symm
  have hA_cons : Assn.list aPtr A_pad.encode =
      (aPtr ↦ A_pad.rim.length) * Assn.list (aPtr + 1) (A_pad.rim ++ encList A_pad.rimEdges ++ encList A_pad.insideVerts ++ encList A_pad.insideEdges) := by
    unfold RimAnswer.encode encList; simp [Assn.list_cons, List.cons_append]
  sep_apply hA_cons
  sep_step -- cLen
  sep_apply hA_cons.symm
  sep_apply (show Assn.list tPtr T.encode * Assn.list omPtr Ω_T * Assn.list aPtr A_pad.encode =
      cylExtInputAssn tPtr omPtr aPtr T Ω_T A_pad from rfl)
  have hscr_sp1 : Assn.free scr (cylExtStage1Space T.n T.m Ω_T.length A_pad.rim.length ehLen) =
      (scr ↦ 0) * (scr + 1 ↦ 0) * Assn.free (scr + 2) 6 *
      Assn.free prepBuf (cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen) *
      Assn.free p0Buf (p0BufSpace T.n capE + cylPlanarAScrSpace T.n capE + 2 * capE) := by
    have hsp0 : cylExtStage1Space T.n T.m Ω_T.length A_pad.rim.length ehLen =
        2 + (6 + (cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen +
          (p0BufSpace T.n capE + cylPlanarAScrSpace T.n capE + 2 * capE))) := by
      unfold cylExtStage1Space; dsimp only [capE, ehLen]; wr_omega
    have h2 : Assn.free scr 2 = (scr ↦ 0) * (scr + 1 ↦ 0) := by simp [Assn.free, Assn.list]
    have hs1 := free_split_s1 scr 2 (6 + (cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen +
      (p0BufSpace T.n capE + cylPlanarAScrSpace T.n capE + 2 * capE)))
    have hs2 := free_split_s1 (scr + 2) 6 (cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen +
      (p0BufSpace T.n capE + cylPlanarAScrSpace T.n capE + 2 * capE))
    have hs3 := free_split_s1 prepBuf (cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen)
      (p0BufSpace T.n capE + cylPlanarAScrSpace T.n capE + 2 * capE)
    rw [hsp0, hs1, h2, hs2, show scr + 2 + 6 = prepBuf by wr_omega, hs3,
      show prepBuf + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length ehLen = p0Buf from rfl]
    ac_rfl
  sep_apply hscr_sp1
  have hprepFit : scr + 8 + cylExtPrepSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length < 2 ^ w := by
    dsimp only [ehLen] at hscr_unfold; wr_omega
  sep_step from (T, Ω_T, A_pad) -- ehLen := stage1AP(...)
  sep_step from (T, Ω_T, d, pad, A_pad) with hm0_le hmExt_le hP0_props hrims -- x := stage1BP(...)
  subst hPost
  sep_step -- return 0

end

end MinorDecomp
