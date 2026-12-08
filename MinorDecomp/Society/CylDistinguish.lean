module

public import MinorDecomp.Society.CylMath1
public import MinorDecomp.Society.LiftAlgoBridge
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.1 (`Cylinder`) — Hit-branch ordinary-to-cylindrical conversion on the word RAM

This file implements and verifies `cylDistinguish`, the linear-time word-RAM procedure for the hit
branch of **Lemma 8.1 (`Cylinder`)** of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

Given an encoded vortex-free disk rendition `R.encode` of `S` at `rPtr` (length `rLen`) and a free
output buffer of size `rLen + 20` at `outPtr`, `cylDistinguish` writes
`(cylDistRend R).encode` at `outPtr` and returns `(cylDistRend R).encode.length`:

* If `0 < R.cells.length`, copies `R.encode` and sets `center := 0` (exact length `rLen`).
* If `R.cells.length = 0`, applies `NodeMap.addLoop` at `R.outer` (adding 4 flags `F..F+3`,
  updating `t1[outer] := F` and `t1[t1[outer]] := F + 1`, appending 4 entries to each of
  `t0, t1, t2, lab`) and appends one empty monogon cell `[0, 0, 0, F + 2]` with `center := 0`
  (exact length `rLen + 20`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pure cylindrical conversion and validity -/

/-- Convert an vortex-free disk rendition `R` into a cylindrical rendition: if `R.cells ≠ []`, set
`center := 0`; if `R.cells = []` (and `R.outer < R.map.F`), add one loop at `R.outer` via
`NodeMap.addLoop` and place a single empty cell in its fresh monogon face `R.map.F + 2`. -/
def cylDistRend (R : Rendition) : Rendition :=
  if 0 < R.cells.length then
    { R with center := 0 }
  else if h : R.outer < R.map.F then
    { map := R.map.addLoop ⟨R.outer, h⟩
      outer := R.outer
      cells := [⟨[], [], [], R.map.F + 2⟩]
      center := 0 }
  else R

theorem cylDistRend_valid {S : Society} {R : Rendition} {d : ℕ}
    (hR : R.IsRendition S) (hOrd : R.IsOrdinary) :
    (cylDistRend R).IsRendition S ∧
    (cylDistRend R).IsCylindrical ∧
    (cylDistRend R).DepthAtMost S d := by
  unfold cylDistRend
  by_cases hpos : 0 < R.cells.length
  · simp only [hpos, ↓reduceIte]
    refine ⟨hR, ⟨hpos, fun i _ => hOrd _ (List.getElem_mem i.2)⟩, ?_⟩
    intro c hc h4
    exact absurd (hOrd c hc) (by wr_omega)
  · have hnil : R.cells = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
    obtain ⟨ho, hAout⟩ := hR.2.2.2.1
    simp only [hpos, ↓reduceIte, ho, ↓reduceDIte]
    have hM := hR.1
    let x : Fin R.map.F := ⟨R.outer, ho⟩
    let M' := R.map.addLoop x
    have hM' : M'.IsValid := R.map.addLoop_isValid hM x
    have heul' : M'.eulerChar = 2 := (R.map.addLoop_eulerChar hM x).trans hR.2.1
    have hF' : M'.F = R.map.F + 4 := rfl
    have ho' : R.outer < M'.F := by rw [hF']; wr_omega
    have hf2 : R.map.F + 2 < M'.F := by rw [hF']; wr_omega
    have hApOut' : M'.AppearsAround ⟨R.outer, ho'⟩ S.sites :=
      R.map.addLoop_appearsAround_all hM x x hAout
    have hApMon' : M'.AppearsAround ⟨R.map.F + 2, hf2⟩ [] :=
      R.map.addLoop_monogon_appearsAround_nil x
    have hNotSf : ¬ M'.SameFace ⟨R.map.F + 2, hf2⟩ ⟨R.outer, ho'⟩ :=
      Map.addLoop_not_sameFace_new2_old hM.1 x x
    refine ⟨⟨hM', heul', ?_, ⟨ho', hApOut'⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v hv
      exact hR.2.2.1 v ((R.map.addLoop_isNode_iff x v).mp hv)
    · intro c hc
      simp only [List.mem_singleton] at hc; subst hc
      exact ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h, hf2, hApMon'⟩
    · intro c hc hcF hoF
      simp only [List.mem_singleton] at hc; subst hc
      exact hNotSf
    · intro i j hij
      have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2
      exact absurd (Fin.ext (by wr_omega)) hij
    · intro c hc j hj
      simp only [List.mem_singleton] at hc; subst hc; simp at hj
    · intro j hj
      obtain ⟨i, _⟩ := hR.2.2.2.2.2.2.2.2.1 j hj
      have : i.1 < R.cells.length := i.2
      wr_omega
    · intro v hv
      rcases hR.2.2.2.2.2.2.2.2.2.1 v hv with hnode | ⟨c, hc, _⟩
      · exact Or.inl ((R.map.addLoop_isNode_iff x v).mpr hnode)
      · rw [hnil] at hc; simp at hc
    · intro c hc v hv
      simp only [List.mem_singleton] at hc; subst hc; simp at hv
    · intro i j hij
      have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2
      exact absurd (Fin.ext (by wr_omega)) hij
    · refine ⟨by simp, fun i _ => ?_⟩
      simp
    · intro c hc h4
      simp only [List.mem_singleton] at hc; subst hc; simp at h4

/-! ## Pure encoding lemmas for `cylDistRend` -/

theorem cylDistRend_encode_length (R : Rendition) (ho : R.outer < R.map.F) :
    (cylDistRend R).encode.length =
      if 0 < R.cells.length then R.encode.length else R.encode.length + 20 := by
  unfold cylDistRend
  by_cases hpos : 0 < R.cells.length
  · simp only [hpos, ↓reduceIte]
    rw [rendition_encode_length_eq, rendition_encode_length_eq]
  · simp only [hpos, ↓reduceIte, ho, ↓reduceDIte]
    have hnil : R.cells = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
    rw [rendition_encode_length_eq, rendition_encode_length_eq]
    simp only [hnil, List.flatMap_nil, List.flatMap_singleton, Cell.encode, encList,
      List.length_append, List.length_cons, List.length_nil]
    change 4 + 4 * (R.map.F + 4) + 4 = 4 + 4 * R.map.F + 0 + 20
    wr_omega

theorem cylDistRend_encode_pos_cells (R : Rendition) (hpos : 0 < R.cells.length) :
    (cylDistRend R).encode =
      R.encode.take (R.encode.length - 1) ++ [0] := by
  unfold cylDistRend
  simp only [hpos, ↓reduceIte]
  rw [rendition_encode_parts, rendition_encode_parts]
  wr_set pre := [R.map.F] ++ rendT0 R ++ rendT1 R ++ rendT2 R ++ rendLab R ++
    [R.outer, R.cells.length] ++ R.cells.flatMap Cell.encode
  have h1 : (pre ++ [R.center]).length - 1 = pre.length := by simp
  rw [h1, List.take_left]
  rfl

private def addLoopRend (R : Rendition) (ho : R.outer < R.map.F) : Rendition :=
  ⟨R.map.addLoop ⟨R.outer, ho⟩, R.outer, [⟨[], [], [], R.map.F + 2⟩], 0⟩

private lemma rendT0_addLoop (R : Rendition) (ho : R.outer < R.map.F) :
    rendT0 (addLoopRend R ho) =
      rendT0 R ++ [R.map.F + 1, R.map.F, R.map.F + 3, R.map.F + 2] := by
  apply List.ext_getElem
  · simp [addLoopRend, rendT0_length, NodeMap.addLoop, Map.addLoop]
  · intro i hi1 hi2
    have hF : i < R.map.F + 4 := by simpa [addLoopRend, rendT0_length, NodeMap.addLoop, Map.addLoop] using hi1
    have hlhs : (rendT0 (addLoopRend R ho))[i]'hi1 = ((addLoopRend R ho).map.t0 ⟨i, hF⟩).1 := by
      simp [rendT0]
    rw [hlhs]
    dsimp only [addLoopRend, NodeMap.addLoop, Map.addLoop, Map.extT0]
    by_cases hlt : i < R.map.F
    · simp only [hlt, ↓reduceDIte, Map.oldFlag]
      rw [List.getElem_append_left (by simp [rendT0_length, hlt])]
      simp [rendT0]
    · rw [List.getElem_append_right (by simp [rendT0_length]; wr_omega)]
      simp only [hlt, ↓reduceDIte, rendT0_length]
      have hcases : i = R.map.F ∨ i = R.map.F + 1 ∨ i = R.map.F + 2 ∨ i = R.map.F + 3 := by wr_omega
      rcases hcases with rfl | rfl | rfl | rfl
      · simp [Map.newFlag1]
      · have h0 : R.map.F + 1 - R.map.F = 1 := by wr_omega
        simp [h0, Map.newFlag0]
      · have h0 : R.map.F + 2 - R.map.F = 2 := by wr_omega
        simp [h0, Map.newFlag3]
      · have h0 : R.map.F + 3 - R.map.F = 3 := by wr_omega
        simp [h0, Map.newFlag2]

private lemma rendT2_addLoop (R : Rendition) (ho : R.outer < R.map.F) :
    rendT2 (addLoopRend R ho) =
      rendT2 R ++ [R.map.F + 2, R.map.F + 3, R.map.F, R.map.F + 1] := by
  apply List.ext_getElem
  · simp [addLoopRend, rendT2_length, NodeMap.addLoop, Map.addLoop]
  · intro i hi1 hi2
    have hF : i < R.map.F + 4 := by simpa [addLoopRend, rendT2_length, NodeMap.addLoop, Map.addLoop] using hi1
    have hlhs : (rendT2 (addLoopRend R ho))[i]'hi1 = ((addLoopRend R ho).map.t2 ⟨i, hF⟩).1 := by
      simp [rendT2]
    rw [hlhs]
    dsimp only [addLoopRend, NodeMap.addLoop, Map.addLoop, Map.extT2]
    by_cases hlt : i < R.map.F
    · simp only [hlt, ↓reduceDIte, Map.oldFlag]
      rw [List.getElem_append_left (by simp [rendT2_length, hlt])]
      simp [rendT2]
    · rw [List.getElem_append_right (by simp [rendT2_length]; wr_omega)]
      simp only [hlt, ↓reduceDIte, rendT2_length]
      have hcases : i = R.map.F ∨ i = R.map.F + 1 ∨ i = R.map.F + 2 ∨ i = R.map.F + 3 := by wr_omega
      rcases hcases with rfl | rfl | rfl | rfl
      · simp [Map.newFlag2]
      · have h0 : R.map.F + 1 - R.map.F = 1 := by wr_omega
        simp [h0, Map.newFlag3]
      · have h0 : R.map.F + 2 - R.map.F = 2 := by wr_omega
        simp [h0, Map.newFlag0]
      · have h0 : R.map.F + 3 - R.map.F = 3 := by wr_omega
        simp [h0, Map.newFlag1]

private lemma rendLab_addLoop (R : Rendition) (ho : R.outer < R.map.F) :
    let v := (rendLab R).getD R.outer 0
    rendLab (addLoopRend R ho) = rendLab R ++ [v, v, v, v] := by
  dsimp only
  apply List.ext_getElem
  · simp [addLoopRend, rendLab_length, NodeMap.addLoop, Map.addLoop]
  · intro i hi1 hi2
    have hF : i < R.map.F + 4 := by simpa [addLoopRend, rendLab_length, NodeMap.addLoop, Map.addLoop] using hi1
    have hlhs : (rendLab (addLoopRend R ho))[i]'hi1 =
        match (addLoopRend R ho).map.lab ⟨i, hF⟩ with | some v => v + 1 | none => 0 := by
      simp only [rendLab, List.getElem_ofFn]; rfl
    rw [hlhs]
    dsimp only [addLoopRend, NodeMap.addLoop]
    have hv : (rendLab R).getD R.outer 0 =
        match R.map.lab ⟨R.outer, ho⟩ with | some v => v + 1 | none => 0 :=
      rendLab_getD R ⟨R.outer, ho⟩
    by_cases hlt : i < R.map.F
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [rendLab_length]; exact hlt)]
      simp only [rendLab, List.getElem_ofFn]; rfl
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_right (by rw [rendLab_length]; wr_omega)]
      have hcases : i = R.map.F ∨ i = R.map.F + 1 ∨ i = R.map.F + 2 ∨ i = R.map.F + 3 := by wr_omega
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [rendLab_length, Nat.sub_self, List.getElem_cons_zero, hv]
      · simp only [rendLab_length, show R.map.F + 1 - R.map.F = 1 by wr_omega,
          List.getElem_cons_succ, List.getElem_cons_zero, hv]
      · simp only [rendLab_length, show R.map.F + 2 - R.map.F = 2 by wr_omega,
          List.getElem_cons_succ, List.getElem_cons_zero, hv]
      · simp only [rendLab_length, show R.map.F + 3 - R.map.F = 3 by wr_omega,
          List.getElem_cons_succ, List.getElem_cons_zero, hv]

private lemma rendT1_addLoop (R : Rendition) (hCl : R.map.IsClosed) (ho : R.outer < R.map.F) :
    let t1x := (rendT1 R).getD R.outer 0
    rendT1 (addLoopRend R ho) =
      (((rendT1 R).set R.outer R.map.F).set t1x (R.map.F + 1)) ++
        [R.outer, t1x, R.map.F + 3, R.map.F + 2] := by
  dsimp only
  have ht1x_eq : (rendT1 R).getD R.outer 0 = (R.map.t1 ⟨R.outer, ho⟩).1 := rendT1_getD R ⟨R.outer, ho⟩
  have ht1x_ne : (R.map.t1 ⟨R.outer, ho⟩).1 ≠ R.outer := fun h =>
    hCl.t1_ne ⟨R.outer, ho⟩ (Fin.ext h)
  apply List.ext_getElem
  · simp [addLoopRend, rendT1_length, NodeMap.addLoop, Map.addLoop]
  · intro i hi1 hi2
    have hF : i < R.map.F + 4 := by simpa [addLoopRend, rendT1_length, NodeMap.addLoop, Map.addLoop] using hi1
    have hlhs : (rendT1 (addLoopRend R ho))[i]'hi1 = ((addLoopRend R ho).map.t1 ⟨i, hF⟩).1 := by
      simp [rendT1]
    rw [hlhs]
    dsimp only [addLoopRend, NodeMap.addLoop, Map.addLoop]
    by_cases hlt : i < R.map.F
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_left (by simp [rendT1_length, hlt])]
      rw [List.getElem_set, List.getElem_set]
      by_cases hi1' : i = R.outer
      · subst hi1'
        have hne2 : (rendT1 R).getD R.outer 0 ≠ R.outer := by rw [ht1x_eq]; exact ht1x_ne
        simp only [hne2, ↓reduceIte, Map.newFlag0]
      · by_cases hi2' : i = (R.map.t1 ⟨R.outer, ho⟩).1
        · have hne1 : (⟨i, hlt⟩ : Fin R.map.F) ≠ ⟨R.outer, ho⟩ := fun h => hi1' (congrArg Fin.val h)
          have heq2 : (⟨i, hlt⟩ : Fin R.map.F) = R.map.t1 ⟨R.outer, ho⟩ := Fin.ext hi2'
          have hidx2 : (rendT1 R).getD R.outer 0 = i := by rw [ht1x_eq, hi2']
          simp only [heq2, hidx2, ↓reduceIte, Map.newFlag1, hCl.t1_ne ⟨R.outer, ho⟩]
        · have hne1 : (⟨i, hlt⟩ : Fin R.map.F) ≠ ⟨R.outer, ho⟩ := fun h => hi1' (congrArg Fin.val h)
          have hne2 : (⟨i, hlt⟩ : Fin R.map.F) ≠ R.map.t1 ⟨R.outer, ho⟩ := fun h => hi2' (congrArg Fin.val h)
          have hidx1 : R.outer ≠ i := Ne.symm hi1'
          have hidx2 : (rendT1 R).getD R.outer 0 ≠ i := by rw [ht1x_eq]; exact Ne.symm hi2'
          simp only [hne1, hne2, hidx1, hidx2, ↓reduceIte, Map.oldFlag]
          simp only [rendT1, List.getElem_ofFn]
    · simp only [hlt, ↓reduceDIte]
      rw [List.getElem_append_right (by simp [rendT1_length]; wr_omega)]
      have hcases : i = R.map.F ∨ i = R.map.F + 1 ∨ i = R.map.F + 2 ∨ i = R.map.F + 3 := by wr_omega
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.length_set, rendT1_length, Nat.sub_self, List.getElem_cons_zero, ↓reduceIte, Map.oldFlag]
      · simp only [List.length_set, rendT1_length, show R.map.F + 1 - R.map.F = 1 by wr_omega,
          show R.map.F + 1 ≠ R.map.F by wr_omega, List.getElem_cons_succ, List.getElem_cons_zero,
          ↓reduceIte, Map.oldFlag, ht1x_eq]
      · simp only [List.length_set, rendT1_length, show R.map.F + 2 - R.map.F = 2 by wr_omega,
          show R.map.F + 2 ≠ R.map.F by wr_omega, show R.map.F + 2 ≠ R.map.F + 1 by wr_omega,
          List.getElem_cons_succ, List.getElem_cons_zero, ↓reduceIte, Map.newFlag3]
      · simp only [List.length_set, rendT1_length, show R.map.F + 3 - R.map.F = 3 by wr_omega,
          show R.map.F + 3 ≠ R.map.F by wr_omega, show R.map.F + 3 ≠ R.map.F + 1 by wr_omega,
          show R.map.F + 3 ≠ R.map.F + 2 by wr_omega,
          List.getElem_cons_succ, List.getElem_cons_zero, ↓reduceIte, Map.newFlag2]

/-! ## Word-RAM procedures `cylWrite4`, `cylWrite7`, and `cylDistinguish` -/

/-- Write four words `[x0, x1, x2, x3]` at `dst .. dst + 3`. -/
wram_def cylWrite4 (dst, x0, x1, x2, x3) {
  mem[dst] := x0
  mem[dst + 1] := x1
  mem[dst + 2] := x2
  mem[dst + 3] := x3
  return 0
}

def cylWrite4Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (x0, x1, x2, x3) args => ⨆ dst : ℕ,
    ⌜args = [dst, x0, x1, x2, x3] ∧ dst + 4 < 2 ^ w ∧
      x0 < 2 ^ w ∧ x1 < 2 ^ w ∧ x2 < 2 ^ w ∧ x3 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.free dst 4
  post := fun (x0, x1, x2, x3) args v => ⨆ dst : ℕ,
    ⌜args = [dst, x0, x1, x2, x3] ∧ v = 0⌝ *
    Assn.list dst [x0, x1, x2, x3]

theorem cylWrite4_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylWrite4) :
    Meets w p f ((cylWrite4Spec w).withCost fun _ _ => 40) := by
  sep_enter ⟨x0, x1, x2, x3⟩ with hdst hx0 hx1 hx2 hx3 hw1
  sep_apply (show Assn.free dst 4 = (dst ↦ 0) * (dst + 1 ↦ 0) * (dst + 2 ↦ 0) * (dst + 3 ↦ 0) by
    change Assn.list dst [0, 0, 0, 0] = _
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl)
  sep_step; sep_step; sep_step; sep_step
  sep_apply (show (dst ↦ x0) * (dst + 1 ↦ x1) * (dst + 2 ↦ x2) * (dst + 3 ↦ x3) =
      Assn.list dst [x0, x1, x2, x3] by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl)
  sep_run

/-- Write the 7-word empty-cell footer `[outer, 1, 0, 0, 0, F + 2, 0]` at `dst .. dst + 6`. -/
wram_def cylWriteFooter7 (dst, outer, face) {
  mem[dst] := outer
  mem[dst + 1] := 1
  mem[dst + 2] := 0
  mem[dst + 3] := 0
  mem[dst + 4] := 0
  mem[dst + 5] := face
  mem[dst + 6] := 0
  return 0
}

def cylWriteFooter7Spec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (outer, face) args => ⨆ dst : ℕ,
    ⌜args = [dst, outer, face] ∧ dst + 7 < 2 ^ w ∧
      outer < 2 ^ w ∧ face < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.free dst 7
  post := fun (outer, face) args v => ⨆ dst : ℕ,
    ⌜args = [dst, outer, face] ∧ v = 0⌝ *
    Assn.list dst [outer, 1, 0, 0, 0, face, 0]

theorem cylWriteFooter7_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylWriteFooter7) :
    Meets w p f ((cylWriteFooter7Spec w).withCost fun _ _ => 60) := by
  sep_enter ⟨outer, face⟩ with hdst ho hfa hw1
  sep_apply (show Assn.free dst 7 =
      (dst ↦ 0) * (dst + 1 ↦ 0) * (dst + 2 ↦ 0) * (dst + 3 ↦ 0) *
      (dst + 4 ↦ 0) * (dst + 5 ↦ 0) * (dst + 6 ↦ 0) by
    change Assn.list dst [0, 0, 0, 0, 0, 0, 0] = _
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show (dst ↦ outer) * (dst + 1 ↦ 1) * (dst + 2 ↦ 0) * (dst + 3 ↦ 0) *
      (dst + 4 ↦ 0) * (dst + 5 ↦ face) * (dst + 6 ↦ 0) =
      Assn.list dst [outer, 1, 0, 0, 0, face, 0] by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl)
  sep_run

/-- Copy `F` words from `src` to `dst` and append `[v0, v1, v2, v3]` at `dst + F`. -/
wram_def cylCopy4 (copyF w4F : ℕ) (src, F, dst, v0, v1, v2, v3) {
  u := copyF(src, dst, F)
  u := w4F(dst + F, v0, v1, v2, v3)
  return 0
}

def cylCopy4Spec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (xs, v0, v1, v2, v3) args => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, xs.length, dst, v0, v1, v2, v3] ∧
      src + xs.length < 2 ^ w ∧ dst + xs.length + 4 < 2 ^ w ∧
      v0 < 2 ^ w ∧ v1 < 2 ^ w ∧ v2 < 2 ^ w ∧ v3 < 2 ^ w⌝ *
    Assn.list src xs * Assn.free dst (xs.length + 4)
  post := fun (xs, v0, v1, v2, v3) args v => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, xs.length, dst, v0, v1, v2, v3] ∧ v = 0⌝ *
    Assn.list src xs * Assn.list dst (xs ++ [v0, v1, v2, v3])

theorem cylCopy4_meets {w : ℕ} {p : Program} {f copyF w4F : ℕ}
    (hp : p.procs[f]? = some (cylCopy4 copyF w4F))
    (hCopy : Meets w p copyF ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hW4 : Meets w p w4F ((cylWrite4Spec w).withCost fun _ _ => 40)) :
    Meets w p f ((cylCopy4Spec w).withCost fun x _ => 17 * x.1.length + 80) := by
  sep_enter ⟨xs, v0, v1, v2, v3⟩ with hsrc hdst hv0 hv1 hv2 hv3
  sep_apply (show Assn.free dst (xs.length + 4) =
      Assn.list dst (List.replicate xs.length 0) * Assn.free (dst + xs.length) 4 by
    simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate])
  sep_step from (xs, List.replicate xs.length 0)
  sep_step from (v0, v1, v2, v3)
  sep_apply (show Assn.list dst xs * Assn.list (dst + xs.length) [v0, v1, v2, v3] =
      Assn.list dst (xs ++ [v0, v1, v2, v3]) by
    exact (Assn.list_append dst xs [v0, v1, v2, v3]).symm)
  sep_run

/-- Append an empty loop at `R.outer` to a cell-free encoded rendition `R.encode` at `rPtr`,
writing `(cylDistRend R).encode` at `outPtr`. -/
wram_def cylDistAddLoop (cp4F wf7F : ℕ) (rPtr, F, outPtr) {
  F4 := F + F + F + F
  F1 := F + 4
  outer := mem[rPtr + 1 + F4]
  t1x := mem[rPtr + 1 + F + outer]
  lx := mem[rPtr + 1 + F + F + F + outer]
  mem[outPtr] := F1
  u := cp4F(rPtr + 1, F, outPtr + 1, F + 1, F, F + 3, F + 2)
  p1 := outPtr + 1 + F1
  u := cp4F(rPtr + 1 + F, F, p1, outer, t1x, F + 3, F + 2)
  mem[p1 + outer] := F
  mem[p1 + t1x] := F + 1
  p2 := p1 + F1
  u := cp4F(rPtr + 1 + F + F, F, p2, F + 2, F + 3, F, F + 1)
  p3 := p2 + F1
  u := cp4F(rPtr + 1 + F + F + F, F, p3, lx, lx, lx, lx)
  pf := p3 + F1
  u := wf7F(pf, outer, F + 2)
  return 0
}

def cylDistAddLoopSpec (w : ℕ) : Spec (Society × Rendition) where
  pre := fun (S, R) args => ⨆ (rPtr : ℕ) (outPtr : ℕ),
    ⌜args = [rPtr, R.map.F, outPtr] ∧
      R.IsRendition S ∧ R.IsOrdinary ∧ R.cells = [] ∧
      rPtr + R.encode.length < 2 ^ w ∧
      outPtr + R.encode.length + 20 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list rPtr R.encode * Assn.free outPtr (R.encode.length + 20)
  post := fun (_, R) args v => ⨆ (rPtr : ℕ) (outPtr : ℕ),
    ⌜args = [rPtr, R.map.F, outPtr] ∧ v = 0⌝ *
    Assn.list rPtr R.encode *
    Assn.list outPtr (cylDistRend R).encode

theorem cylDistAddLoop_meets {w : ℕ} {p : Program} {f cp4F wf7F : ℕ}
    (hp : p.procs[f]? = some (cylDistAddLoop cp4F wf7F))
    (hCp4 : Meets w p cp4F ((cylCopy4Spec w).withCost fun x _ => 17 * x.1.length + 80))
    (hWf7 : Meets w p wf7F ((cylWriteFooter7Spec w).withCost fun _ _ => 60)) :
    Meets w p f ((cylDistAddLoopSpec w).withCost fun x _ => 70 * x.2.map.F + 600) := by
  sep_enter ⟨S, R⟩ with hR hOrd hnil hrW hoW hw1
  wr_set F := R.map.F
  wr_set rLen := R.encode.length
  obtain ⟨ho, _⟩ := hR.2.2.2.1
  have hrLen_eq : rLen = 4 + 4 * F := by
    have := rendition_encode_length_eq R; rw [hnil] at this; simpa [rLen, F] using this
  have hpos : ¬ 0 < R.cells.length := by simp [hnil]
  have hcat : ∀ (a b : ℕ) (xs ys : List ℕ), b = a + xs.length →
      Assn.list a xs * Assn.list b ys = Assn.list a (xs ++ ys) := fun a b xs ys h => by
    subst h; exact (Assn.list_append a xs ys).symm
  have hpt : ∀ a v, (a ↦ v) = Assn.list a [v] := fun a v => by simp [Assn.list]
  generalize hlT0 : rendT0 R = lT0
  generalize hlT1 : rendT1 R = lT1
  generalize hlT2 : rendT2 R = lT2
  generalize hlLab : rendLab R = lLab
  have hlenT0 : lT0.length = F := hlT0 ▸ rendT0_length R
  have hlenT1 : lT1.length = F := hlT1 ▸ rendT1_length R
  have hlenT2 : lT2.length = F := hlT2 ▸ rendT2_length R
  have hlenLab : lLab.length = F := hlLab ▸ rendLab_length R
  have ht1x_lt : lT1.getD R.outer 0 < F := by
    rw [← hlT1, rendT1_getD R ⟨R.outer, ho⟩]; exact (R.map.t1 ⟨R.outer, ho⟩).2
  generalize ht1x_v : lT1.getD R.outer 0 = t1x_v at ht1x_lt
  generalize hlx_v : lLab.getD R.outer 0 = lx_v
  have ht1x_ge : lT1[R.outer]'(by rw [hlenT1]; exact ho) = t1x_v := by
    rw [← ht1x_v, List.getD_eq_getElem _ 0 (by rw [hlenT1]; exact ho)]
  have hlab_ge : lLab[R.outer]'(by rw [hlenLab]; exact ho) = lx_v := by
    rw [← hlx_v, List.getD_eq_getElem _ 0 (by rw [hlenLab]; exact ho)]
  have hsrc_split : Assn.list rPtr R.encode =
      (rPtr ↦ F) * Assn.list (rPtr + 1) lT0 *
      Assn.list (rPtr + 1 + F) lT1 *
      Assn.list (rPtr + 1 + F + F) lT2 *
      Assn.list (rPtr + 1 + F + F + F) lLab *
      (rPtr + 1 + (F + F + F + F) ↦ R.outer) *
      Assn.list (rPtr + 2 + (F + F + F + F)) [0, R.center] := by
    rw [hpt rPtr F, hpt _ R.outer,
      hcat rPtr _ [F] lT0 (by simp),
      hcat rPtr _ _ lT1 (by simp [hlenT0]; wr_omega),
      hcat rPtr _ _ lT2 (by simp [hlenT0, hlenT1]; wr_omega),
      hcat rPtr _ _ lLab (by simp [hlenT0, hlenT1, hlenT2]; wr_omega),
      hcat rPtr _ _ [R.outer] (by simp [hlenT0, hlenT1, hlenT2, hlenLab]; wr_omega),
      hcat rPtr _ _ [0, R.center] (by simp [hlenT0, hlenT1, hlenT2, hlenLab]; wr_omega)]
    rw [rendition_encode_parts, hnil, hlT0, hlT1, hlT2, hlLab]; simp [F, List.append_assoc]
  generalize hF4p : F + 4 = F4p
  have hfree_split : Assn.free outPtr (rLen + 20) =
      (outPtr ↦ 0) *
      Assn.free (outPtr + 1) F4p *
      Assn.free (outPtr + 1 + F4p) F4p *
      Assn.free (outPtr + 1 + F4p + F4p) F4p *
      Assn.free (outPtr + 1 + F4p + F4p + F4p) F4p *
      Assn.free (outPtr + 1 + F4p + F4p + F4p + F4p) 7 := by
    have hfadd : ∀ a k m, Assn.free a (k + m) = Assn.free a k * Assn.free (a + k) m := fun a k m => by
      simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]
    have htot : rLen + 20 = 1 + F4p + F4p + F4p + F4p + 7 := by wr_omega
    rw [htot, hfadd, hfadd, hfadd, hfadd, hfadd]
    have h1 : Assn.free outPtr 1 = (outPtr ↦ 0) := by simp [Assn.free, Assn.list]
    rw [h1]; simp only [← Nat.add_assoc]
  have hdst_eq :
      (outPtr ↦ F4p) *
      Assn.list (outPtr + 1) (lT0 ++ [F + 1, F, F + 3, F + 2]) *
      Assn.list (outPtr + 1 + F4p) (((lT1 ++ [R.outer, t1x_v, F + 3, F + 2]).set R.outer F).set t1x_v (F + 1)) *
      Assn.list (outPtr + 1 + F4p + F4p) (lT2 ++ [F + 2, F + 3, F, F + 1]) *
      Assn.list (outPtr + 1 + F4p + F4p + F4p) (lLab ++ [lx_v, lx_v, lx_v, lx_v]) *
      Assn.list (outPtr + 1 + F4p + F4p + F4p + F4p) [R.outer, 1, 0, 0, 0, F + 2, 0] =
      Assn.list outPtr (cylDistRend R).encode := by
    have hset_app : ((lT1 ++ [R.outer, t1x_v, F + 3, F + 2]).set R.outer F).set t1x_v (F + 1) =
        ((lT1.set R.outer F).set t1x_v (F + 1)) ++ [R.outer, t1x_v, F + 3, F + 2] := by
      have h1 : R.outer < lT1.length := by wr_omega
      have h2 : t1x_v < (lT1.set R.outer F).length := by simp [hlenT1]; wr_omega
      rw [List.set_append, ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
        List.set_append, ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
    rw [hset_app, hpt outPtr F4p,
      hcat outPtr _ [F4p] _ (by simp),
      hcat outPtr _ _ _ (by simp [hlenT0, ← hF4p]; wr_omega),
      hcat outPtr _ _ _ (by simp [hlenT0, hlenT1, ← hF4p]; wr_omega),
      hcat outPtr _ _ _ (by simp [hlenT0, hlenT1, hlenT2, ← hF4p]; wr_omega),
      hcat outPtr _ _ _ (by simp [hlenT0, hlenT1, hlenT2, hlenLab, ← hF4p]; wr_omega)]
    unfold cylDistRend
    simp only [hpos, ↓reduceIte, ho, ↓reduceDIte]
    change _ = Assn.list outPtr (addLoopRend R ho).encode
    rw [rendition_encode_parts, rendT0_addLoop R ho, rendT1_addLoop R hR.1.1 ho,
      rendT2_addLoop R ho, rendLab_addLoop R ho, hlT0, hlT1, hlT2, hlLab, ht1x_v, hlx_v, ← hF4p]
    simp [addLoopRend, NodeMap.addLoop, Map.addLoop, Cell.encode, encList, F, List.append_assoc]
  sep_apply hsrc_split
  sep_apply hfree_split
  sep_step -- F4
  sep_step -- F1
  sep_step -- outer
  sep_step -- t1x
  sep_step -- lx
  sep_step -- mem[outPtr] := F1
  sep_step from (lT0, F + 1, F, F + 3, F + 2)
  sep_step -- p1
  sep_step from (lT1, R.outer, t1x_v, F + 3, F + 2)
  sep_step -- mem[p1 + outer] := F
  sep_step -- mem[p1 + t1x] := F + 1
  sep_step -- p2
  sep_step from (lT2, F + 2, F + 3, F, F + 1)
  sep_step -- p3
  sep_step from (lLab, lx_v, lx_v, lx_v, lx_v)
  sep_step -- pf
  sep_step from (R.outer, F + 2)
  sep_apply hsrc_split.symm
  sep_apply hdst_eq
  sep_run

/-- Convert an encoded vortex-free disk rendition `R.encode` at `rPtr` (length `rLen`) into
`(cylDistRend R).encode` at `outPtr`, returning the encoded length written. -/
wram_def cylDistinguish (copyF addLoopF : ℕ) (rPtr, rLen, outPtr) {
  F := mem[rPtr]
  F4 := F + F + F + F
  numC := mem[rPtr + 2 + F4]
  if 0 < numC {
    u := copyF(rPtr, outPtr, rLen)
    mem[outPtr + (rLen - 1)] := 0
    return rLen
  } else {
    u := addLoopF(rPtr, F, outPtr)
    return rLen + 20
  }
}

def cylDistinguishSpec (w : ℕ) : Spec (Society × Rendition) where
  pre := fun (S, R) args => ⨆ (rPtr : ℕ) (outPtr : ℕ),
    ⌜args = [rPtr, R.encode.length, outPtr] ∧
      R.IsRendition S ∧ R.IsOrdinary ∧
      rPtr + R.encode.length < 2 ^ w ∧
      outPtr + R.encode.length + 20 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list rPtr R.encode * Assn.free outPtr (R.encode.length + 20)
  post := fun (_, R) args v => ⨆ (rPtr : ℕ) (outPtr : ℕ),
    ⌜args = [rPtr, R.encode.length, outPtr] ∧
      v = (cylDistRend R).encode.length ∧
      v ≤ R.encode.length + 20⌝ *
    Assn.list rPtr R.encode *
    Assn.list outPtr (cylDistRend R).encode *
    Assn.block (outPtr + v) (R.encode.length + 20 - v)

theorem cylDistinguish_meets {w : ℕ} {p : Program} {f copyF addLoopF : ℕ}
    (hp : p.procs[f]? = some (cylDistinguish copyF addLoopF))
    (hCopy : Meets w p copyF ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hAdd : Meets w p addLoopF ((cylDistAddLoopSpec w).withCost fun x _ => 70 * x.2.map.F + 600)) :
    Meets w p f ((cylDistinguishSpec w).withCost fun x _ => 30 * x.2.encode.length + 700) := by
  sep_enter ⟨S, R⟩ with hR hOrd hrW hoW hw1
  wr_set F := R.map.F
  wr_set rLen := R.encode.length
  obtain ⟨ho, _⟩ := hR.2.2.2.1
  have hlen_eq : rLen = 4 + 4 * F + (R.cells.flatMap Cell.encode).length :=
    rendition_encode_length_eq R
  have hF_get : R.encode[0]'(by wr_omega) = F := by
    rw [← List.getD_eq_getElem _ 0, rendition_encode_parts]; rfl
  have hnumC_get : R.encode[2 + (F + F + F + F)]'(by wr_omega) = R.cells.length := by
    have hpre_eq : R.encode =
        ([F] ++ rendT0 R ++ rendT1 R ++ rendT2 R ++ rendLab R ++ [R.outer]) ++
        (R.cells.length :: (R.cells.flatMap Cell.encode ++ [R.center])) := by
      rw [rendition_encode_parts]; simp [F, List.append_assoc]
    have hpre_len : ([F] ++ rendT0 R ++ rendT1 R ++ rendT2 R ++ rendLab R ++ [R.outer]).length =
        2 + (F + F + F + F) := by
      simp [rendT0_length, rendT1_length, rendT2_length, rendLab_length, F]; wr_omega
    rw [← List.getD_eq_getElem _ 0, hpre_eq,
      List.getD_eq_getElem _ 0 (by rw [List.length_append, hpre_len]; simp),
      List.getElem_append_right (by wr_omega)]
    have h0 : 2 + (F + F + F + F) - ([F] ++ rendT0 R ++ rendT1 R ++ rendT2 R ++ rendLab R ++ [R.outer]).length = 0 := by wr_omega
    simp only [h0, List.getElem_cons_zero]
  sep_step -- F := mem[rPtr]
  rw [hF_get] at hF_1; subst hF_1
  sep_step -- F4 := F + F + F + F
  subst hF4
  sep_step -- numC := mem[rPtr + 2 + F4]
  have hnumC' : numC = R.cells.length := by
    rw [hnumC]; convert hnumC_get using 2; wr_omega
  subst hnumC'
  sep_step -- if 0 < numC
  · -- `0 < R.cells.length`
    have hpos : 0 < R.cells.length := hcond
    have hfree_split : Assn.free outPtr (rLen + 20) =
        Assn.list outPtr (List.replicate rLen 0) * Assn.free (outPtr + rLen) 20 := by
      simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]
    sep_apply hfree_split
    sep_step from (R.encode, List.replicate rLen 0) -- copyF
    sep_step -- mem[outPtr + (rLen - 1)] := 0
    have hset : R.encode.set (rLen - 1) 0 = (cylDistRend R).encode := by
      rw [cylDistRend_encode_pos_cells R hpos]
      have h1 : R.encode = R.encode.take (rLen - 1) ++ [R.encode[rLen - 1]'(by wr_omega)] := by
        have := List.take_succ_eq_append_getElem (l := R.encode) (i := rLen - 1) (by wr_omega)
        rw [show rLen - 1 + 1 = R.encode.length by wr_omega, List.take_length] at this
        exact this
      conv_lhs => rw [h1]
      rw [List.set_append]
      have hnot : ¬ rLen - 1 < (R.encode.take (rLen - 1)).length := by simp
      simp only [hnot, ↓reduceIte]
      have h0 : rLen - 1 - (R.encode.take (rLen - 1)).length = 0 := by
        rw [List.length_take, min_eq_left (by wr_omega)]; wr_omega
      rw [h0]; rfl
    have hlen_d : (cylDistRend R).encode.length = rLen := by
      rw [cylDistRend_encode_length R ho]; simp only [hpos, ↓reduceIte]; rfl
    sep_apply (show Assn.list outPtr (R.encode.set (rLen - 1) 0) = Assn.list outPtr (cylDistRend R).encode by
      rw [hset])
    sep_run
    exact le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega))
      (Assn.list_le_block (a := outPtr + rLen) (n := R.encode.length + 20 - rLen) (by simp [rLen])))
      (by rw [mul_comm])
  · -- `R.cells.length = 0`
    have hpos : ¬ 0 < R.cells.length := by wr_omega
    have hnil : R.cells = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
    have hlen_d : (cylDistRend R).encode.length = rLen + 20 := by
      rw [cylDistRend_encode_length R ho]; simp only [hpos, ↓reduceIte]; rfl
    sep_step from (S, R)
    sep_run
    exact le_trans (Assn.credits_le_gc (by wr_omega))
      (by
        have hb : (1 : Assn) ≤ Assn.block (outPtr + (rLen + 20)) (R.encode.length + 20 - (rLen + 20)) := by
          rw [show R.encode.length + 20 - (rLen + 20) = 0 by wr_omega]
          exact Assn.list_le_block (a := outPtr + (rLen + 20)) (l := []) rfl
        have := Assn.mul_le_mul_of_le hb (le_refl Assn.gc)
        simpa using this)

end MinorDecomp
