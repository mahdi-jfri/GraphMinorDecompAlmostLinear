module

public import MinorDecomp.Maps.PasteFace
public import MinorDecomp.Plane.CycleSides
public import MinorDecomp.Statement.Surface
import MinorDecomp.Maps.Surfaces
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Sum
import MinorDecomp.Wram.FastArithHook

/-!
# Splitting a sphere map along a simple separating cycle

Given a closed sphere map `M` (`M.IsClosed`, `M.eulerChar = 2`), a simple cycle `C` (`M.IsCycle C`),
and a chosen side flag `side : Fin M.F`, this file constructs the closed map `M.splitSide` keeping
all flags on `side`'s side of `C` (`M.SameFaceSide C z side`) together with the mirror flags of `C`,
sealing the cut along `C` with a single simple boundary face `splitBdryFlag`.

## Main results

* `Map.splitSide_isClosed`: `M.splitSide` is a closed connected map.
* `Map.splitSide_bdryFace_length`, `Map.splitSide_bdryFace_iff`,
  `Map.splitSide_bdryFace_isSimple`: the cut boundary face has exact length `C.length`, consists
  precisely of the mirror flags of `C`, and is a simple face.
* `Map.splitSide_sameFace_inSide`, `Map.splitSide_faceStep_inSide`: every face on `side`'s side is
  completely unchanged in `M.splitSide`.
* `Map.splitSide_sameVertex_iff`: vertex equivalence in `M.splitSide` agrees with `M.SameVertex`
  (every vertex of `C` stays a single vertex in `M.splitSide`).
* `Map.splitSide_eulerChar_eq_two`: gluing the two opposite sides `splitSide side` and
  `splitSide side'` via `Map.pasteFace` recovers `M`, so by `Map.eulerChar_pasteFace` and
  `Map.eulerChar_le_two`, both halves have `eulerChar = 2`.
* `NodeMap.splitSide_isValid`, `NodeMap.splitSide_appearsAround_bdry`,
  `NodeMap.splitSide_appearsAround_inSide`: lifts the construction to `NodeMap`, keeping every
  untouched face on `side` intact and giving the exact boundary vertex sequence along `C`.
-/

namespace MinorDecomp

/-! ## 1. Normalized cycle orientation and kept flag set -/

@[expose] public section

section SplitDef

variable (M : Map) (C : List (Fin M.F)) (side : Fin M.F)

/-- Side predicate: flag `z` lies on `side`'s side of `C`. -/
def onChosenSide (z : Fin M.F) : Prop :=
  M.SameFaceSide C z side

/-- Flags retained in the `side`-half of `M` cut along `C`: every flag on `side`'s side together
with the mirror flags along `C`. -/
abbrev SplitFlags : Type :=
  { z : Fin M.F // onChosenSide M C side z ∨ M.OnCycle C z }

/-- Normalized cycle flags: for each `i < C.length`, choose the side of edge `C[i]` lying in
`onChosenSide M C side`. -/
noncomputable def normCycleFlag (i : Fin C.length) : Fin M.F :=
  open Classical in
  if onChosenSide M C side C[i] then C[i] else M.t2 C[i]

end SplitDef

end

section SplitHelpers

variable {M : Map} {C : List (Fin M.F)} {side : Fin M.F}

private noncomputable def splitEquiv (M : Map) (C : List (Fin M.F)) (side : Fin M.F) :
    Fin (Nat.card (SplitFlags M C side)) ≃ SplitFlags M C side :=
  (Finite.equivFinOfCardEq rfl).symm

private lemma minimalPeriod_eq_of_periodic {α : Type*} {f : α → α} {x : α} {n : ℕ}
    (hn : 0 < n) (hper : f^[n] x = x) (hmin : ∀ m, 0 < m → m < n → f^[m] x ≠ x) :
    Function.minimalPeriod f x = n := by
  have hle : Function.minimalPeriod f x ≤ n := Function.IsPeriodicPt.minimalPeriod_le hn hper
  have hpos : 0 < Function.minimalPeriod f x := Function.IsPeriodicPt.minimalPeriod_pos hn hper
  by_contra hne
  exact hmin (Function.minimalPeriod f x) hpos (lt_of_le_of_ne hle hne) Function.iterate_minimalPeriod

private lemma nodeMap_lab_eq_of_sameVertex {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
    (h : M.SameVertex a b) : M.lab a = M.lab b := by
  have hgen : ∀ u v : Fin M.F, Relation.EqvGen M.vStep u v → M.lab u = M.lab v := by
    intro u v h
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact (hM.2.1 u).1.symm
      · exact (hM.2.1 u).2.symm
  exact hgen a b (Map.sameVertex_iff_eqvGen.mp h)

private lemma onChosenSide_t0 {z : Fin M.F} :
    onChosenSide M C side (M.t0 z) ↔ onChosenSide M C side z := by
  have h := Relation.EqvGen.rel (r := M.faceStepOff (M.OnCycle C)) z (M.t0 z) (Or.inl (Or.inl rfl))
  exact ⟨fun h1 => Relation.EqvGen.trans _ _ _ h h1, fun h1 => Relation.EqvGen.trans _ _ _ h.symm h1⟩

private lemma onChosenSide_t1 {z : Fin M.F} :
    onChosenSide M C side (M.t1 z) ↔ onChosenSide M C side z := by
  have h := Relation.EqvGen.rel (r := M.faceStepOff (M.OnCycle C)) z (M.t1 z) (Or.inl (Or.inr rfl))
  exact ⟨fun h1 => Relation.EqvGen.trans _ _ _ h h1, fun h1 => Relation.EqvGen.trans _ _ _ h.symm h1⟩

private lemma onChosenSide_t2_of_not_onCycle {z : Fin M.F} (hnot : ¬ M.OnCycle C z) :
    onChosenSide M C side (M.t2 z) ↔ onChosenSide M C side z := by
  have h := Relation.EqvGen.rel (r := M.faceStepOff (M.OnCycle C)) z (M.t2 z) (Or.inr ⟨rfl, hnot⟩)
  exact ⟨fun h1 => Relation.EqvGen.trans _ _ _ h h1, fun h1 => Relation.EqvGen.trans _ _ _ h.symm h1⟩

private lemma onCycle_t0 {z : Fin M.F} : M.OnCycle C (M.t0 z) ↔ M.OnCycle C z :=
  ⟨fun ⟨c, hc, hs⟩ => ⟨c, hc, hs.trans (M.sameEdge_t0 z).symm⟩,
   fun ⟨c, hc, hs⟩ => ⟨c, hc, hs.trans (M.sameEdge_t0 z)⟩⟩

private lemma onCycle_t2 {z : Fin M.F} : M.OnCycle C (M.t2 z) ↔ M.OnCycle C z :=
  ⟨fun ⟨c, hc, hs⟩ => ⟨c, hc, hs.trans (M.sameEdge_t2 z).symm⟩,
   fun ⟨c, hc, hs⟩ => ⟨c, hc, hs.trans (M.sameEdge_t2 z)⟩⟩

private lemma normCycleFlag_sameEdge (i : Fin C.length) :
    M.SameEdge C[i] (normCycleFlag M C side i) := by
  classical
  unfold normCycleFlag
  split_ifs
  · exact M.sameEdge_refl _
  · exact M.sameEdge_t2 _

private lemma normCycleFlag_sameVertex (i : Fin C.length) :
    M.SameVertex C[i] (normCycleFlag M C side i) := by
  classical
  unfold normCycleFlag
  split_ifs
  · exact M.sameVertex_refl _
  · exact M.sameVertex_t2 _

private lemma normCycleFlag_inSide (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (i : Fin C.length) :
    onChosenSide M C side (normCycleFlag M C side i) := by
  classical
  unfold normCycleFlag
  split_ifs with h
  · exact h
  · obtain ⟨_, _, hcov⟩ := M.cycle_two_sides hM hχ hC
    rcases hcov C[i] (List.getElem_mem i.2) side with h1 | h2
    · exact absurd h1.symm h
    · exact h2.symm

private lemma normCycleFlag_t2_not_inSide (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (i : Fin C.length) :
    ¬ onChosenSide M C side (M.t2 (normCycleFlag M C side i)) := by
  classical
  obtain ⟨_, hsep, _⟩ := M.cycle_two_sides hM hχ hC
  have hin := normCycleFlag_inSide (side := side) hM hχ hC i
  intro h2
  have h12 : M.SameFaceSide C (normCycleFlag M C side i) (M.t2 (normCycleFlag M C side i)) :=
    Relation.EqvGen.trans _ side _ hin h2.symm
  unfold normCycleFlag at h12
  split_ifs at h12
  · exact hsep C[i] (List.getElem_mem i.2) h12
  · rw [hM.t2_t2] at h12
    exact hsep C[i] (List.getElem_mem i.2) h12.symm

private lemma normCycleFlag_onCycle (i : Fin C.length) :
    M.OnCycle C (normCycleFlag M C side i) :=
  ⟨C[i], List.getElem_mem i.2, normCycleFlag_sameEdge i⟩

private lemma mirror_classify (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    {z : Fin M.F} (hnot : ¬ onChosenSide M C side z) (hon : M.OnCycle C z) :
    ∃! i : Fin C.length,
      z = M.t2 (normCycleFlag M C side i) ∨ z = M.t0 (M.t2 (normCycleFlag M C side i)) := by
  rcases hon with ⟨c, hc, hse⟩
  rcases List.mem_iff_getElem.mp hc with ⟨idx, hidx, rfl⟩
  let i : Fin C.length := ⟨idx, hidx⟩
  have hse' : M.SameEdge (normCycleFlag M C side i) z :=
    (normCycleFlag_sameEdge i).symm.trans hse
  have hcases := (M.sameEdge_iff hM).mp hse'
  have hin := normCycleFlag_inSide (side := side) hM hχ hC i
  refine ⟨i, ?_, fun j hj => ?_⟩
  · rcases hcases with rfl | rfl | rfl | rfl
    · exact absurd hin hnot
    · exact absurd (onChosenSide_t0.mpr hin) hnot
    · exact Or.inl rfl
    · exact Or.inr rfl
  · by_contra hne
    have hse_j : M.SameEdge C[j] z := by
      rcases hj with rfl | rfl
      · exact (normCycleFlag_sameEdge j).trans (M.sameEdge_t2 _)
      · exact (normCycleFlag_sameEdge j).trans ((M.sameEdge_t2 _).trans (M.sameEdge_t0 _))
    exact hC.2.2.1 j i hne (hse_j.trans hse.symm)

private lemma mirror_disj_t0 (hM : M.IsClosed) (hC : M.IsCycle C)
    (i j : Fin C.length) :
    M.t2 (normCycleFlag M C side i) ≠ M.t0 (M.t2 (normCycleFlag M C side j)) := by
  intro heq
  by_cases hij : i = j
  · subst hij; exact (hM.t0_ne _).symm heq
  · have hse : M.SameEdge C[i] C[j] := by
      have h1 : M.SameEdge C[i] (M.t2 (normCycleFlag M C side i)) :=
        (normCycleFlag_sameEdge i).trans (M.sameEdge_t2 _)
      have h2 : M.SameEdge C[j] (M.t0 (M.t2 (normCycleFlag M C side j))) :=
        (normCycleFlag_sameEdge j).trans ((M.sameEdge_t2 _).trans (M.sameEdge_t0 _))
      rw [heq] at h1
      exact h1.trans h2.symm
    exact hC.2.2.1 i j hij hse

private lemma mirror_t2_inj (hC : M.IsCycle C)
    {i j : Fin C.length} (h : M.t2 (normCycleFlag M C side i) = M.t2 (normCycleFlag M C side j)) :
    i = j := by
  by_contra hij
  have hse : M.SameEdge C[i] C[j] :=
    (normCycleFlag_sameEdge i).trans ((M.sameEdge_t2 _).trans
      (by rw [h]; exact (M.sameEdge_t2 _).symm.trans (normCycleFlag_sameEdge j).symm))
  exact hC.2.2.1 i j hij hse

private noncomputable def splitT0 (M : Map) (C : List (Fin M.F)) (side : Fin M.F)
    (x : Fin (Nat.card (SplitFlags M C side))) : Fin (Nat.card (SplitFlags M C side)) :=
  let e := splitEquiv M C side
  let p := e x
  e.symm ⟨M.t0 p.1, by
    rcases p.2 with h | h
    · exact Or.inl (onChosenSide_t0.mpr h)
    · exact Or.inr (onCycle_t0.mpr h)⟩

private noncomputable def splitT2 (M : Map) (C : List (Fin M.F)) (side : Fin M.F)
    (x : Fin (Nat.card (SplitFlags M C side))) : Fin (Nat.card (SplitFlags M C side)) :=
  let e := splitEquiv M C side
  let p := e x
  e.symm ⟨M.t2 p.1, by
    by_cases hon : M.OnCycle C p.1
    · exact Or.inr (onCycle_t2.mpr hon)
    · rcases p.2 with h | h
      · exact Or.inl ((onChosenSide_t2_of_not_onCycle hon).mpr h)
      · exact absurd h hon⟩

private noncomputable def splitT1 (M : Map) (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    (C : List (Fin M.F)) (hC : M.IsCycle C) (side : Fin M.F)
    (x : Fin (Nat.card (SplitFlags M C side))) : Fin (Nat.card (SplitFlags M C side)) :=
  open Classical in
  let e := splitEquiv M C side
  let p := e x
  if hin : onChosenSide M C side p.1 then
    e.symm ⟨M.t1 p.1, Or.inl (onChosenSide_t1.mpr hin)⟩
  else
    have hon : M.OnCycle C p.1 := p.2.resolve_left hin
    let hex := mirror_classify (side := side) hM hχ hC hin hon
    let i := hex.choose
    if p.1 = M.t2 (normCycleFlag M C side i) then
      let j : Fin C.length := ⟨if i.1 = 0 then C.length - 1 else i.1 - 1, by
        have := hC.1; split_ifs <;> omega⟩
      e.symm ⟨M.t0 (M.t2 (normCycleFlag M C side j)),
        Or.inr (onCycle_t0.mpr (onCycle_t2.mpr (normCycleFlag_onCycle j)))⟩
    else
      let j : Fin C.length := ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hC.1⟩
      e.symm ⟨M.t2 (normCycleFlag M C side j),
        Or.inr (onCycle_t2.mpr (normCycleFlag_onCycle j))⟩

end SplitHelpers

/-! ## 2. Public definitions -/

public section

/-- The closed map obtained by cutting a closed sphere map `M` along a simple cycle `C` and keeping
the side of `side`, sealing the cut along `C` with a single simple boundary face. -/
noncomputable def Map.splitSide (M : Map) (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    (C : List (Fin M.F)) (hC : M.IsCycle C) (side : Fin M.F) : Map where
  F := Nat.card (SplitFlags M C side)
  t0 := splitT0 M C side
  t1 := splitT1 M hM hχ C hC side
  t2 := splitT2 M C side

/-- Embed a flag `z` in `SplitFlags M C side` into `M.splitSide`. -/
noncomputable def Map.splitIn (M : Map) (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    (C : List (Fin M.F)) (hC : M.IsCycle C) (side : Fin M.F)
    (z : Fin M.F) (hz : onChosenSide M C side z ∨ M.OnCycle C z) :
    Fin (M.splitSide hM hχ C hC side).F :=
  (splitEquiv M C side).symm ⟨z, hz⟩

/-- Underlying flag of `M` for a flag of `M.splitSide`. -/
noncomputable def Map.splitOut (M : Map) (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    (C : List (Fin M.F)) (hC : M.IsCycle C) (side : Fin M.F)
    (x : Fin (M.splitSide hM hχ C hC side).F) : Fin M.F :=
  (splitEquiv M C side x).1

/-- The distinguished boundary face flag of `M.splitSide`: `M.t2 (normCycleFlag 0)`. -/
noncomputable def Map.splitBdryFlag (M : Map) (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    (C : List (Fin M.F)) (hC : M.IsCycle C) (side : Fin M.F) :
    Fin (M.splitSide hM hχ C hC side).F :=
  M.splitIn hM hχ C hC side (M.t2 (normCycleFlag M C side ⟨0, hC.1⟩))
    (Or.inr (onCycle_t2.mpr (normCycleFlag_onCycle ⟨0, hC.1⟩)))

/-- `NodeMap` version of `Map.splitSide`, keeping vertex labels from `M`. -/
@[expose] noncomputable def NodeMap.splitSide (M : NodeMap) (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (C : List (Fin M.F)) (hC : M.IsCycle C) (side : Fin M.F) : NodeMap where
  toMap := M.toMap.splitSide hM.1 hχ C hC side
  lab := fun x => M.lab (M.toMap.splitOut hM.1 hχ C hC side x)

end

/-! ## 3. Verification of `Map.splitSide` -/

public section

namespace Map

variable {M : Map} {C : List (Fin M.F)} {side : Fin M.F}

theorem splitOut_splitIn (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (z : Fin M.F) (hz : onChosenSide M C side z ∨ M.OnCycle C z) :
    M.splitOut hM hχ C hC side (M.splitIn hM hχ C hC side z hz) = z := by
  simp [Map.splitOut, Map.splitIn]

theorem splitOut_mem (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (x : Fin (M.splitSide hM hχ C hC side).F) :
    onChosenSide M C side (M.splitOut hM hχ C hC side x) ∨
      M.OnCycle C (M.splitOut hM hχ C hC side x) :=
  (splitEquiv M C side x).2

theorem splitIn_splitOut (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (x : Fin (M.splitSide hM hχ C hC side).F) :
    M.splitIn hM hχ C hC side (M.splitOut hM hχ C hC side x) (splitOut_mem hM hχ hC x) = x :=
  (splitEquiv M C side).symm_apply_apply x

theorem splitOut_injective (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C) :
    Function.Injective (M.splitOut hM hχ C hC side) := by
  intro a b hab
  apply (splitEquiv M C side).injective
  exact Subtype.ext hab

theorem splitSide_t0_out (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (x : Fin (M.splitSide hM hχ C hC side).F) :
    M.splitOut hM hχ C hC side ((M.splitSide hM hχ C hC side).t0 x) =
      M.t0 (M.splitOut hM hχ C hC side x) := by
  simp [Map.splitSide, splitT0, Map.splitOut]

theorem splitSide_t2_out (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (x : Fin (M.splitSide hM hχ C hC side).F) :
    M.splitOut hM hχ C hC side ((M.splitSide hM hχ C hC side).t2 x) =
      M.t2 (M.splitOut hM hχ C hC side x) := by
  simp [Map.splitSide, splitT2, Map.splitOut]

theorem splitSide_t1_inSide (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (x : Fin (M.splitSide hM hχ C hC side).F)
    (hin : onChosenSide M C side (M.splitOut hM hχ C hC side x)) :
    M.splitOut hM hχ C hC side ((M.splitSide hM hχ C hC side).t1 x) =
      M.t1 (M.splitOut hM hχ C hC side x) := by
  classical
  simp only [Map.splitSide, splitT1, Map.splitOut] at hin ⊢
  rw [dite_eq_left hin]
  simp

private lemma splitSide_t1_mirror_t2 (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (i : Fin C.length) :
    let j : Fin C.length := ⟨if i.1 = 0 then C.length - 1 else i.1 - 1, by
      have := hC.1; split_ifs <;> omega⟩
    M.splitOut hM hχ C hC side
      ((M.splitSide hM hχ C hC side).t1
        (M.splitIn hM hχ C hC side (M.t2 (normCycleFlag M C side i))
          (Or.inr (onCycle_t2.mpr (normCycleFlag_onCycle i))))) =
      M.t0 (M.t2 (normCycleFlag M C side j)) := by
  classical
  intro j
  have hnot := normCycleFlag_t2_not_inSide (side := side) hM hχ hC i
  have hon : M.OnCycle C (M.t2 (normCycleFlag M C side i)) :=
    onCycle_t2.mpr (normCycleFlag_onCycle i)
  have hch : (mirror_classify (side := side) hM hχ hC hnot hon).choose = i :=
    ((mirror_classify (side := side) hM hχ hC hnot hon).choose_spec.2 i (Or.inl rfl)).symm
  simp only [Map.splitSide, splitT1, Map.splitOut, Map.splitIn, Equiv.apply_symm_apply]
  rw [dite_eq_right hnot, ite_eq_left (by rw [hch])]
  simp only [Equiv.apply_symm_apply, hch, j]

private lemma splitSide_t1_mirror_t0_t2 (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (i : Fin C.length) :
    let j : Fin C.length := ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hC.1⟩
    M.splitOut hM hχ C hC side
      ((M.splitSide hM hχ C hC side).t1
        (M.splitIn hM hχ C hC side (M.t0 (M.t2 (normCycleFlag M C side i)))
          (Or.inr (onCycle_t0.mpr (onCycle_t2.mpr (normCycleFlag_onCycle i)))))) =
      M.t2 (normCycleFlag M C side j) := by
  classical
  intro j
  have hnot : ¬ onChosenSide M C side (M.t0 (M.t2 (normCycleFlag M C side i))) := fun h =>
    normCycleFlag_t2_not_inSide (side := side) hM hχ hC i (onChosenSide_t0.mp h)
  have hon : M.OnCycle C (M.t0 (M.t2 (normCycleFlag M C side i))) :=
    onCycle_t0.mpr (onCycle_t2.mpr (normCycleFlag_onCycle i))
  have hch : (mirror_classify (side := side) hM hχ hC hnot hon).choose = i :=
    ((mirror_classify (side := side) hM hχ hC hnot hon).choose_spec.2 i (Or.inr rfl)).symm
  have hne : M.t0 (M.t2 (normCycleFlag M C side i)) ≠ M.t2 (normCycleFlag M C side i) :=
    hM.t0_ne _
  simp only [Map.splitSide, splitT1, Map.splitOut, Map.splitIn, Equiv.apply_symm_apply]
  rw [dite_eq_right hnot, ite_eq_right (by rw [hch]; exact hne)]
  simp only [Equiv.apply_symm_apply, hch, j]

theorem splitSide_isClosed (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C) :
    (M.splitSide hM hχ C hC side).IsClosed := by
  classical
  let S := M.splitSide hM hχ C hC side
  have hpos : 0 < S.F := by
    have : Nonempty (SplitFlags M C side) := ⟨⟨side, Or.inl (Relation.EqvGen.refl _)⟩⟩
    exact Nat.card_pos
  have ht0_t0 : ∀ x, S.t0 (S.t0 x) = x := fun x =>
    splitOut_injective hM hχ hC (by rw [splitSide_t0_out, splitSide_t0_out, hM.t0_t0])
  have ht2_t2 : ∀ x, S.t2 (S.t2 x) = x := fun x =>
    splitOut_injective hM hχ hC (by rw [splitSide_t2_out, splitSide_t2_out, hM.t2_t2])
  have ht0_ne : ∀ x, S.t0 x ≠ x := fun x h =>
    hM.t0_ne (M.splitOut hM hχ C hC side x) (by rw [← splitSide_t0_out hM hχ hC x, h])
  have ht2_ne : ∀ x, S.t2 x ≠ x := fun x h =>
    hM.t2_ne (M.splitOut hM hχ C hC side x) (by rw [← splitSide_t2_out hM hχ hC x, h])
  have ht0_t2 : ∀ x, S.t0 (S.t2 x) = S.t2 (S.t0 x) := fun x =>
    splitOut_injective hM hχ hC (by
      rw [splitSide_t0_out, splitSide_t2_out, splitSide_t2_out, splitSide_t0_out, hM.t0_t2])
  have ht0_ne_t2 : ∀ x, S.t0 x ≠ S.t2 x := fun x h =>
    hM.t0_ne_t2 (M.splitOut hM hχ C hC side x)
      (by rw [← splitSide_t0_out hM hχ hC x, ← splitSide_t2_out hM hχ hC x, h])
  have ht1_t1 : ∀ x, S.t1 (S.t1 x) = x := fun x => by
    apply splitOut_injective hM hχ hC
    by_cases hin : onChosenSide M C side (M.splitOut hM hχ C hC side x)
    · have hin1 : onChosenSide M C side (M.splitOut hM hχ C hC side (S.t1 x)) := by
        rw [splitSide_t1_inSide hM hχ hC x hin]; exact onChosenSide_t1.mpr hin
      rw [splitSide_t1_inSide hM hχ hC _ hin1, splitSide_t1_inSide hM hχ hC x hin, hM.t1_t1]
    · have hon : M.OnCycle C (M.splitOut hM hχ C hC side x) :=
        (splitEquiv M C side x).2.resolve_left hin
      obtain ⟨i, hi, _⟩ := mirror_classify (side := side) hM hχ hC hin hon
      rcases hi with hEq | hEq
      · have hx : x = M.splitIn hM hχ C hC side (M.t2 (normCycleFlag M C side i))
            (Or.inr (onCycle_t2.mpr (normCycleFlag_onCycle i))) :=
          splitOut_injective hM hχ hC (by rw [splitOut_splitIn]; exact hEq)
        let j : Fin C.length := ⟨if i.1 = 0 then C.length - 1 else i.1 - 1, by
          have := hC.1; split_ifs <;> omega⟩
        have h1 : S.t1 x = M.splitIn hM hχ C hC side (M.t0 (M.t2 (normCycleFlag M C side j)))
            (Or.inr (onCycle_t0.mpr (onCycle_t2.mpr (normCycleFlag_onCycle j)))) :=
          splitOut_injective hM hχ hC (by rw [hx, splitSide_t1_mirror_t2, splitOut_splitIn])
        rw [h1, splitSide_t1_mirror_t0_t2, hEq]
        congr 2; ext; dsimp only [j]; split_ifs with hi0
        · rw [show C.length - 1 + 1 = C.length by have := hC.1; omega, Nat.mod_self, hi0]
        · rw [show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
      · have hx : x = M.splitIn hM hχ C hC side (M.t0 (M.t2 (normCycleFlag M C side i)))
            (Or.inr (onCycle_t0.mpr (onCycle_t2.mpr (normCycleFlag_onCycle i)))) :=
          splitOut_injective hM hχ hC (by rw [splitOut_splitIn]; exact hEq)
        let j : Fin C.length := ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hC.1⟩
        have h1 : S.t1 x = M.splitIn hM hχ C hC side (M.t2 (normCycleFlag M C side j))
            (Or.inr (onCycle_t2.mpr (normCycleFlag_onCycle j))) :=
          splitOut_injective hM hχ hC (by rw [hx, splitSide_t1_mirror_t0_t2, splitOut_splitIn])
        rw [h1, splitSide_t1_mirror_t2, hEq]
        congr 3; ext; dsimp only [j]
        by_cases hlast : i.1 + 1 = C.length
        · have hmod : (i.1 + 1) % C.length = 0 := by rw [hlast, Nat.mod_self]
          simp [hmod]; omega
        · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp [hmod]
  have ht1_ne : ∀ x, S.t1 x ≠ x := fun x h => by
    by_cases hin : onChosenSide M C side (M.splitOut hM hχ C hC side x)
    · exact hM.t1_ne _ (by rw [← splitSide_t1_inSide hM hχ hC x hin, h])
    · have hon : M.OnCycle C (M.splitOut hM hχ C hC side x) :=
        (splitEquiv M C side x).2.resolve_left hin
      obtain ⟨i, hi, _⟩ := mirror_classify (side := side) hM hχ hC hin hon
      rcases hi with hEq | hEq
      · have hx : x = M.splitIn hM hχ C hC side (M.t2 (normCycleFlag M C side i))
            (Or.inr (onCycle_t2.mpr (normCycleFlag_onCycle i))) :=
          splitOut_injective hM hχ hC (by rw [splitOut_splitIn]; exact hEq)
        have h1 := congrArg (M.splitOut hM hχ C hC side) h
        rw [hx, splitSide_t1_mirror_t2, splitOut_splitIn] at h1
        exact mirror_disj_t0 hM hC i _ h1.symm
      · have hx : x = M.splitIn hM hχ C hC side (M.t0 (M.t2 (normCycleFlag M C side i)))
            (Or.inr (onCycle_t0.mpr (onCycle_t2.mpr (normCycleFlag_onCycle i)))) :=
          splitOut_injective hM hχ hC (by rw [splitOut_splitIn]; exact hEq)
        have h1 := congrArg (M.splitOut hM hχ C hC side) h
        rw [hx, splitSide_t1_mirror_t0_t2, splitOut_splitIn] at h1
        exact mirror_disj_t0 hM hC _ i h1
  have hwalk_in : ∀ (a b : Fin M.F), M.SameFaceSide C a b →
      ∀ (ha : onChosenSide M C side a) (hb : onChosenSide M C side b),
      Relation.EqvGen S.step
        (M.splitIn hM hχ C hC side a (Or.inl ha))
        (M.splitIn hM hχ C hC side b (Or.inl hb)) := by
    intro a b hab
    induction hab with
    | refl _ => intro _ _; exact Relation.EqvGen.refl _
    | symm u v huv ih =>
      intro hv hu
      exact (ih hu hv).symm
    | trans u v w huv hvw ih1 ih2 =>
      intro hu hw
      have hv : onChosenSide M C side v := Relation.EqvGen.trans _ u _ huv.symm hu
      exact Relation.EqvGen.trans _ _ _ (ih1 hu hv) (ih2 hv hw)
    | rel u v huv =>
      intro hu hv
      rcases huv with (rfl | rfl) | ⟨rfl, hnot⟩
      · have hEq : S.t0 (M.splitIn hM hχ C hC side u (Or.inl hu)) =
            M.splitIn hM hχ C hC side (M.t0 u) (Or.inl hv) :=
          splitOut_injective hM hχ hC (by rw [splitSide_t0_out, splitOut_splitIn, splitOut_splitIn])
        exact Relation.EqvGen.rel _ _ (Or.inl hEq.symm)
      · have hEq : S.t1 (M.splitIn hM hχ C hC side u (Or.inl hu)) =
            M.splitIn hM hχ C hC side (M.t1 u) (Or.inl hv) :=
          splitOut_injective hM hχ hC (by
            rw [splitSide_t1_inSide hM hχ hC _ (by rw [splitOut_splitIn]; exact hu),
              splitOut_splitIn, splitOut_splitIn])
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl hEq.symm))
      · have hEq : S.t2 (M.splitIn hM hχ C hC side u (Or.inl hu)) =
            M.splitIn hM hχ C hC side (M.t2 u) (Or.inl hv) :=
          splitOut_injective hM hχ hC (by rw [splitSide_t2_out, splitOut_splitIn, splitOut_splitIn])
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr hEq.symm))
  let s0 : Fin S.F := M.splitIn hM hχ C hC side side (Or.inl (Relation.EqvGen.refl _))
  have hreach_s0 : ∀ x : Fin S.F, Relation.EqvGen S.step x s0 := fun x => by
    by_cases hin : onChosenSide M C side (M.splitOut hM hχ C hC side x)
    · have hx : x = M.splitIn hM hχ C hC side (M.splitOut hM hχ C hC side x) (Or.inl hin) :=
        splitOut_injective hM hχ hC (by rw [splitOut_splitIn])
      rw [hx]
      exact hwalk_in (M.splitOut hM hχ C hC side x) side hin hin (Relation.EqvGen.refl _)
    · have hon : M.OnCycle C (M.splitOut hM hχ C hC side x) :=
        (splitEquiv M C side x).2.resolve_left hin
      obtain ⟨i, hi, _⟩ := mirror_classify (side := side) hM hχ hC hin hon
      have hin2 : onChosenSide M C side (M.splitOut hM hχ C hC side (S.t2 x)) := by
        rw [splitSide_t2_out]
        rcases hi with hEq | hEq
        · rw [hEq, hM.t2_t2]; exact normCycleFlag_inSide hM hχ hC i
        · rw [hEq, ← hM.t0_t2, hM.t2_t2]
          exact onChosenSide_t0.mpr (normCycleFlag_inSide hM hχ hC i)
      have hx2 : S.t2 x = M.splitIn hM hχ C hC side (M.splitOut hM hχ C hC side (S.t2 x)) (Or.inl hin2) :=
        splitOut_injective hM hχ hC (by rw [splitOut_splitIn])
      refine Relation.EqvGen.trans _ (S.t2 x) _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))) ?_
      rw [hx2]
      exact hwalk_in _ side hin2 hin2 (Relation.EqvGen.refl _)
  exact ⟨hpos, fun x => ⟨ht0_t0 x, ht1_t1 x, ht2_t2 x⟩,
    fun x => ⟨ht0_ne x, ht1_ne x, ht2_ne x⟩,
    fun x => ⟨ht0_t2 x, ht0_ne_t2 x⟩,
    fun x y => Relation.EqvGen.trans _ s0 _ (hreach_s0 x) (hreach_s0 y).symm⟩

/-! ## 4. Boundary face structure and untouched `onChosenSide` faces -/

theorem splitSide_bdryFace_iterate (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (k : ℕ) :
    M.splitOut hM hχ C hC side
      ((M.splitSide hM hχ C hC side).faceStep^[k] (M.splitBdryFlag hM hχ C hC side)) =
      M.t2 (normCycleFlag M C side ⟨k % C.length, Nat.mod_lt _ hC.1⟩) := by
  induction k with
  | zero =>
    simp [Map.splitBdryFlag, splitOut_splitIn, Nat.zero_mod]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let S := M.splitSide hM hχ C hC side
    let i : Fin C.length := ⟨k % C.length, Nat.mod_lt _ hC.1⟩
    have hprev : S.faceStep^[k] (M.splitBdryFlag hM hχ C hC side) =
        M.splitIn hM hχ C hC side (M.t2 (normCycleFlag M C side i))
          (Or.inr (onCycle_t2.mpr (normCycleFlag_onCycle i))) :=
      splitOut_injective hM hχ hC (by rw [splitOut_splitIn]; exact ih)
    have ht0 : S.t0 (S.faceStep^[k] (M.splitBdryFlag hM hχ C hC side)) =
        M.splitIn hM hχ C hC side (M.t0 (M.t2 (normCycleFlag M C side i)))
          (Or.inr (onCycle_t0.mpr (onCycle_t2.mpr (normCycleFlag_onCycle i)))) :=
      splitOut_injective hM hχ hC (by rw [splitSide_t0_out, hprev, splitOut_splitIn, splitOut_splitIn])
    change M.splitOut hM hχ C hC side (S.t1 (S.t0 (S.faceStep^[k] (M.splitBdryFlag hM hχ C hC side)))) = _
    rw [ht0, splitSide_t1_mirror_t0_t2]
    congr 2; ext; dsimp only [i]; exact Nat.mod_add_mod k C.length 1

theorem splitSide_bdryFace_length (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C) :
    (M.splitSide hM hχ C hC side).faceLength (M.splitBdryFlag hM hχ C hC side) = C.length := by
  let S := M.splitSide hM hχ C hC side
  let b := M.splitBdryFlag hM hχ C hC side
  have hper : S.faceStep^[C.length] b = b := by
    apply splitOut_injective hM hχ hC
    rw [splitSide_bdryFace_iterate]
    have hidx : (⟨C.length % C.length, Nat.mod_lt _ hC.1⟩ : Fin C.length) = ⟨0, hC.1⟩ :=
      Fin.ext (Nat.mod_self C.length)
    rw [hidx]
    simp [b, Map.splitBdryFlag, splitOut_splitIn]
  have hmin : ∀ m, 0 < m → m < C.length → S.faceStep^[m] b ≠ b := by
    intro m hm0 hmlt hpm
    have h1 := congrArg (M.splitOut hM hχ C hC side) hpm
    rw [splitSide_bdryFace_iterate] at h1
    have hidx : (⟨m % C.length, Nat.mod_lt _ hC.1⟩ : Fin C.length) = ⟨m, hmlt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hmlt)
    rw [hidx] at h1
    simp only [b, Map.splitBdryFlag, splitOut_splitIn] at h1
    have hEq := mirror_t2_inj hC h1
    have := congrArg Fin.val hEq
    dsimp only at this; omega
  exact minimalPeriod_eq_of_periodic hC.1 hper hmin

theorem splitSide_bdryFace_iff (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (x : Fin (M.splitSide hM hχ C hC side).F) :
    (M.splitSide hM hχ C hC side).SameFace (M.splitBdryFlag hM hχ C hC side) x ↔
      ¬ onChosenSide M C side (M.splitOut hM hχ C hC side x) := by
  let S := M.splitSide hM hχ C hC side
  let b := M.splitBdryFlag hM hχ C hC side
  constructor
  · intro hsf
    have hinv : ∀ u v : Fin S.F, S.fStep u v →
        (onChosenSide M C side (M.splitOut hM hχ C hC side u) ↔
         onChosenSide M C side (M.splitOut hM hχ C hC side v)) := by
      intro u v huv
      rcases huv with rfl | rfl
      · rw [splitSide_t0_out]; exact onChosenSide_t0.symm
      · by_cases hu : onChosenSide M C side (M.splitOut hM hχ C hC side u)
        · rw [splitSide_t1_inSide hM hχ hC u hu]
          exact ⟨fun _ => onChosenSide_t1.mpr hu, fun _ => hu⟩
        · have hon : M.OnCycle C (M.splitOut hM hχ C hC side u) :=
            (splitEquiv M C side u).2.resolve_left hu
          obtain ⟨i, hi, _⟩ := mirror_classify (side := side) hM hχ hC hu hon
          have hnot_v : ¬ onChosenSide M C side (M.splitOut hM hχ C hC side (S.t1 u)) := by
            rcases hi with hEq | hEq
            · have hu' : u = M.splitIn hM hχ C hC side (M.t2 (normCycleFlag M C side i))
                  (Or.inr (onCycle_t2.mpr (normCycleFlag_onCycle i))) :=
                splitOut_injective hM hχ hC (by rw [splitOut_splitIn]; exact hEq)
              rw [hu', splitSide_t1_mirror_t2]
              intro h; exact normCycleFlag_t2_not_inSide hM hχ hC _ (onChosenSide_t0.mp h)
            · have hu' : u = M.splitIn hM hχ C hC side (M.t0 (M.t2 (normCycleFlag M C side i)))
                  (Or.inr (onCycle_t0.mpr (onCycle_t2.mpr (normCycleFlag_onCycle i)))) :=
                splitOut_injective hM hχ hC (by rw [splitOut_splitIn]; exact hEq)
              rw [hu', splitSide_t1_mirror_t0_t2]
              exact normCycleFlag_t2_not_inSide hM hχ hC _
          exact ⟨fun h => absurd h hu, fun h => absurd h hnot_v⟩
    have hiff_gen : ∀ u v : Fin S.F, Relation.EqvGen S.fStep u v →
        (onChosenSide M C side (M.splitOut hM hχ C hC side u) ↔
         onChosenSide M C side (M.splitOut hM hχ C hC side v)) := by
      intro u v h
      induction h with
      | refl _ => exact Iff.rfl
      | rel _ _ hr => exact hinv _ _ hr
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hiff := hiff_gen b x (sameFace_iff_eqvGen.mp hsf)
    intro hx
    have hb := hiff.mpr hx
    simp only [b, Map.splitBdryFlag, splitOut_splitIn] at hb
    exact normCycleFlag_t2_not_inSide hM hχ hC ⟨0, hC.1⟩ hb
  · intro hnot
    have hon : M.OnCycle C (M.splitOut hM hχ C hC side x) :=
      (splitEquiv M C side x).2.resolve_left hnot
    obtain ⟨i, hi, _⟩ := mirror_classify (side := side) hM hχ hC hnot hon
    have hstep : M.splitOut hM hχ C hC side (S.faceStep^[i.1] b) =
        M.t2 (normCycleFlag M C side i) := by
      rw [splitSide_bdryFace_iterate]; congr 2; ext; exact Nat.mod_eq_of_lt i.2
    rcases hi with hEq | hEq
    · have hx : x = S.faceStep^[i.1] b := splitOut_injective hM hχ hC (hEq.trans hstep.symm)
      rw [hx]; exact S.sameFace_faceStep_iterate b i.1
    · have hx : x = S.t0 (S.faceStep^[i.1] b) :=
        splitOut_injective hM hχ hC (by rw [splitSide_t0_out, hstep]; exact hEq)
      rw [hx]; exact (S.sameFace_faceStep_iterate b i.1).trans (S.sameFace_t0 _)

theorem splitSide_sameVertex_imp (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    {a b : Fin (M.splitSide hM hχ C hC side).F}
    (hv : (M.splitSide hM hχ C hC side).SameVertex a b) :
    M.SameVertex (M.splitOut hM hχ C hC side a) (M.splitOut hM hχ C hC side b) := by
  let S := M.splitSide hM hχ C hC side
  have hstep : ∀ u v : Fin S.F, S.vStep u v →
      M.SameVertex (M.splitOut hM hχ C hC side u) (M.splitOut hM hχ C hC side v) := by
    intro u v huv
    rcases huv with rfl | rfl
    · by_cases hin : onChosenSide M C side (M.splitOut hM hχ C hC side u)
      · rw [splitSide_t1_inSide hM hχ hC u hin]; exact M.sameVertex_t1 _
      · have hon : M.OnCycle C (M.splitOut hM hχ C hC side u) :=
          (splitEquiv M C side u).2.resolve_left hin
        obtain ⟨i, hi, _⟩ := mirror_classify (side := side) hM hχ hC hin hon
        rcases hi with hEq | hEq
        · have hu : u = M.splitIn hM hχ C hC side (M.t2 (normCycleFlag M C side i))
              (Or.inr (onCycle_t2.mpr (normCycleFlag_onCycle i))) :=
            splitOut_injective hM hχ hC (by rw [splitOut_splitIn]; exact hEq)
          rw [hu, splitSide_t1_mirror_t2, splitOut_splitIn]
          let j : Fin C.length := ⟨if i.1 = 0 then C.length - 1 else i.1 - 1, by
            have := hC.1; split_ifs <;> omega⟩
          have hj_next : (j.1 + 1) % C.length = i.1 := by
            dsimp only [j]; split_ifs with hi0
            · rw [show C.length - 1 + 1 = C.length by have := hC.1; omega, Nat.mod_self, hi0]
            · rw [show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
          have h1 : M.SameVertex (M.t2 (normCycleFlag M C side i)) C[i] :=
            (M.sameVertex_t2 _).symm.trans (normCycleFlag_sameVertex i).symm
          have h2 : M.SameVertex (M.t0 C[j]) C[i] := by
            have hstep_j := hC.2.2.2 j
            have hidx_eq : C[(j.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos j)) = C[i] := by
              congr 1
            exact hidx_eq ▸ hstep_j
          have h3 : M.SameVertex (M.t0 C[j]) (M.t0 (M.t2 (normCycleFlag M C side j))) := by
            unfold normCycleFlag; split_ifs
            · rw [hM.t0_t2]; exact M.sameVertex_t2 _
            · rw [hM.t2_t2]; exact M.sameVertex_refl _
          exact h1.trans (h2.symm.trans h3)
        · have hu : u = M.splitIn hM hχ C hC side (M.t0 (M.t2 (normCycleFlag M C side i)))
              (Or.inr (onCycle_t0.mpr (onCycle_t2.mpr (normCycleFlag_onCycle i)))) :=
            splitOut_injective hM hχ hC (by rw [splitOut_splitIn]; exact hEq)
          rw [hu, splitSide_t1_mirror_t0_t2, splitOut_splitIn]
          let j : Fin C.length := ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hC.1⟩
          have h1 : M.SameVertex (M.t0 (M.t2 (normCycleFlag M C side i))) (M.t0 C[i]) := by
            unfold normCycleFlag; split_ifs
            · rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm
            · rw [hM.t2_t2]; exact M.sameVertex_refl _
          have h2 : M.SameVertex (M.t0 C[i]) C[j] := hC.2.2.2 i
          have h3 : M.SameVertex C[j] (M.t2 (normCycleFlag M C side j)) :=
            (normCycleFlag_sameVertex j).trans (M.sameVertex_t2 _)
          exact h1.trans (h2.trans h3)
    · rw [splitSide_t2_out]; exact M.sameVertex_t2 _
  have hgen : ∀ u v : Fin S.F, Relation.EqvGen S.vStep u v →
      M.SameVertex (M.splitOut hM hχ C hC side u) (M.splitOut hM hχ C hC side v) := by
    intro u v h
    induction h with
    | refl _ => exact M.sameVertex_refl _
    | rel _ _ hr => exact hstep _ _ hr
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact hgen a b (sameVertex_iff_eqvGen.mp hv)

theorem splitSide_bdryFace_isSimple (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C) :
    (M.splitSide hM hχ C hC side).IsSimpleFace (M.splitBdryFlag hM hχ C hC side) := by
  let S := M.splitSide hM hχ C hC side
  let b := M.splitBdryFlag hM hχ C hC side
  refine ⟨fun z hzf hzf2 => ?_, fun i j hij => ?_⟩
  · have hnot := (splitSide_bdryFace_iff hM hχ hC z).mp hzf
    have hnot2 := (splitSide_bdryFace_iff hM hχ hC (S.t2 z)).mp hzf2
    have hon : M.OnCycle C (M.splitOut hM hχ C hC side z) :=
      (splitEquiv M C side z).2.resolve_left hnot
    obtain ⟨k, hk, _⟩ := mirror_classify (side := side) hM hχ hC hnot hon
    rw [splitSide_t2_out] at hnot2
    rcases hk with hEq | hEq
    · rw [hEq, hM.t2_t2] at hnot2
      exact hnot2 (normCycleFlag_inSide hM hχ hC k)
    · rw [hEq, ← hM.t0_t2, hM.t2_t2] at hnot2
      exact hnot2 (onChosenSide_t0.mpr (normCycleFlag_inSide hM hχ hC k))
  · have hlen := splitSide_bdryFace_length (side := side) hM hχ hC
    have hsv := splitSide_sameVertex_imp hM hχ hC hij
    rw [splitSide_bdryFace_iterate, splitSide_bdryFace_iterate] at hsv
    have hi : i.1 < C.length := hlen ▸ i.2
    have hj : j.1 < C.length := hlen ▸ j.2
    have h1 : M.SameVertex C[i.1] (M.t2 (normCycleFlag M C side ⟨i.1 % C.length, Nat.mod_lt _ hC.1⟩)) := by
      have hmod : (⟨i.1 % C.length, Nat.mod_lt _ hC.1⟩ : Fin C.length) = ⟨i.1, hi⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hi)
      rw [hmod]
      exact (normCycleFlag_sameVertex ⟨i.1, hi⟩).trans (M.sameVertex_t2 _)
    have h2 : M.SameVertex C[j.1] (M.t2 (normCycleFlag M C side ⟨j.1 % C.length, Nat.mod_lt _ hC.1⟩)) := by
      have hmod : (⟨j.1 % C.length, Nat.mod_lt _ hC.1⟩ : Fin C.length) = ⟨j.1, hj⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hmod]
      exact (normCycleFlag_sameVertex ⟨j.1, hj⟩).trans (M.sameVertex_t2 _)
    by_contra hne
    have hne' : (⟨i.1, hi⟩ : Fin C.length) ≠ ⟨j.1, hj⟩ :=
      fun h => hne (Fin.ext (congrArg (Fin.val (n := C.length)) h))
    exact hC.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne' (h1.trans (hsv.trans h2.symm))

theorem splitSide_faceStep_inSide (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (x : Fin (M.splitSide hM hχ C hC side).F)
    (hin : onChosenSide M C side (M.splitOut hM hχ C hC side x)) :
    M.splitOut hM hχ C hC side ((M.splitSide hM hχ C hC side).faceStep x) =
      M.faceStep (M.splitOut hM hχ C hC side x) := by
  have hin0 : onChosenSide M C side (M.splitOut hM hχ C hC side ((M.splitSide hM hχ C hC side).t0 x)) := by
    rw [splitSide_t0_out]; exact onChosenSide_t0.mpr hin
  change M.splitOut hM hχ C hC side ((M.splitSide hM hχ C hC side).t1 ((M.splitSide hM hχ C hC side).t0 x)) =
    M.t1 (M.t0 (M.splitOut hM hχ C hC side x))
  rw [splitSide_t1_inSide hM hχ hC _ hin0, splitSide_t0_out]

theorem splitSide_faceStep_iterate_inSide (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (x : Fin (M.splitSide hM hχ C hC side).F)
    (hin : onChosenSide M C side (M.splitOut hM hχ C hC side x)) (k : ℕ) :
    M.splitOut hM hχ C hC side ((M.splitSide hM hχ C hC side).faceStep^[k] x) =
      M.faceStep^[k] (M.splitOut hM hχ C hC side x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hink : onChosenSide M C side
        (M.splitOut hM hχ C hC side ((M.splitSide hM hχ C hC side).faceStep^[k] x)) := by
      have hsf := (M.splitSide hM hχ C hC side).sameFace_faceStep_iterate x k
      by_contra hnot
      exact (splitSide_bdryFace_iff hM hχ hC x).mp
        (((splitSide_bdryFace_iff hM hχ hC _).mpr hnot).trans hsf.symm) hin
    rw [splitSide_faceStep_inSide hM hχ hC _ hink, ih]

theorem splitSide_sameFace_inSide (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    {a b : Fin (M.splitSide hM hχ C hC side).F}
    (ha : onChosenSide M C side (M.splitOut hM hχ C hC side a)) :
    (M.splitSide hM hχ C hC side).SameFace a b ↔
      M.SameFace (M.splitOut hM hχ C hC side a) (M.splitOut hM hχ C hC side b) := by
  let S := M.splitSide hM hχ C hC side
  constructor
  · intro hsf
    have hstep : ∀ u v : Fin S.F, S.fStep u v →
        onChosenSide M C side (M.splitOut hM hχ C hC side u) →
        M.SameFace (M.splitOut hM hχ C hC side u) (M.splitOut hM hχ C hC side v) := by
      intro u v huv hu
      rcases huv with rfl | rfl
      · rw [splitSide_t0_out]; exact M.sameFace_t0 _
      · rw [splitSide_t1_inSide hM hχ hC u hu]; exact M.sameFace_t1 _
    have hgo : ∀ u v : Fin S.F, Relation.EqvGen S.fStep u v →
        onChosenSide M C side (M.splitOut hM hχ C hC side u) →
        M.SameFace (M.splitOut hM hχ C hC side u) (M.splitOut hM hχ C hC side v) := by
      intro u v h
      induction h with
      | refl _ => intro _; exact M.sameFace_refl _
      | rel _ _ hr => intro hu; exact hstep _ _ hr hu
      | symm x y hxy ih =>
        intro hy
        have hx : onChosenSide M C side (M.splitOut hM hχ C hC side x) := by
          have hsf_xy : S.SameFace x y := Quot.eqvGen_sound hxy
          by_contra hnot
          exact ((splitSide_bdryFace_iff hM hχ hC y).mp
            (((splitSide_bdryFace_iff hM hχ hC x).mpr hnot).trans hsf_xy)) hy
        exact (ih hx).symm
      | trans x y z hxy hyz ih1 ih2 =>
        intro hx
        have hy : onChosenSide M C side (M.splitOut hM hχ C hC side y) := by
          have hsf_xy : S.SameFace x y := Quot.eqvGen_sound hxy
          by_contra hnot
          exact ((splitSide_bdryFace_iff hM hχ hC x).mp
            (((splitSide_bdryFace_iff hM hχ hC y).mpr hnot).trans hsf_xy.symm)) hx
        exact (ih1 hx).trans (ih2 hy)
    exact hgo a b (sameFace_iff_eqvGen.mp hsf) ha
  · intro hsf
    have hlift : ∀ u v : Fin M.F, Relation.EqvGen M.fStep u v →
        ∀ (hu : onChosenSide M C side u) (hv : onChosenSide M C side v),
        S.SameFace (M.splitIn hM hχ C hC side u (Or.inl hu))
          (M.splitIn hM hχ C hC side v (Or.inl hv)) := by
      intro u v h
      induction h with
      | refl _ => intro _ _; exact S.sameFace_refl _
      | symm x y hxy ih => intro hy hx; exact (ih hx hy).symm
      | trans x y z hxy hyz ih1 ih2 =>
        intro hx hz
        have hside_xy : M.SameFaceSide C x y := hxy.mono fun _ _ hf => Or.inl hf
        have hy : onChosenSide M C side y := Relation.EqvGen.trans _ x _ hside_xy.symm hx
        exact (ih1 hx hy).trans (ih2 hy hz)
      | rel x y hr =>
        intro hx hy
        rcases hr with rfl | rfl
        · have hEq : S.t0 (M.splitIn hM hχ C hC side x (Or.inl hx)) =
              M.splitIn hM hχ C hC side (M.t0 x) (Or.inl hy) :=
            splitOut_injective hM hχ hC (by rw [splitSide_t0_out, splitOut_splitIn, splitOut_splitIn])
          rw [← hEq]; exact S.sameFace_t0 _
        · have hEq : S.t1 (M.splitIn hM hχ C hC side x (Or.inl hx)) =
              M.splitIn hM hχ C hC side (M.t1 x) (Or.inl hy) :=
            splitOut_injective hM hχ hC (by
              rw [splitSide_t1_inSide hM hχ hC _ (by rw [splitOut_splitIn]; exact hx),
                splitOut_splitIn, splitOut_splitIn])
          rw [← hEq]; exact S.sameFace_t1 _
    have hside_ab : M.SameFaceSide C (M.splitOut hM hχ C hC side a) (M.splitOut hM hχ C hC side b) :=
      (sameFace_iff_eqvGen.mp hsf).mono fun _ _ hf => Or.inl hf
    have hb : onChosenSide M C side (M.splitOut hM hχ C hC side b) :=
      Relation.EqvGen.trans _ _ _ hside_ab.symm ha
    have hsf' := hlift _ _ (sameFace_iff_eqvGen.mp hsf) ha hb
    have ha_eq : a = M.splitIn hM hχ C hC side (M.splitOut hM hχ C hC side a) (Or.inl ha) :=
      splitOut_injective hM hχ hC (by rw [splitOut_splitIn])
    have hb_eq : b = M.splitIn hM hχ C hC side (M.splitOut hM hχ C hC side b) (Or.inl hb) :=
      splitOut_injective hM hχ hC (by rw [splitOut_splitIn])
    rw [ha_eq, hb_eq]; exact hsf'

/-! ## 5. Exact vertex equivalence and Euler characteristic `= 2` -/

theorem splitSide_sameVertex_iff (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (a b : Fin (M.splitSide hM hχ C hC side).F) :
    (M.splitSide hM hχ C hC side).SameVertex a b ↔
      M.SameVertex (M.splitOut hM hχ C hC side a) (M.splitOut hM hχ C hC side b) := by
  classical
  let S := M.splitSide hM hχ C hC side
  constructor
  · exact splitSide_sameVertex_imp hM hχ hC
  · intro hsv
    have hlift_in : ∀ (u : Fin M.F) (hu : onChosenSide M C side u)
        (k : ℕ),
        (∀ j < k, ¬ M.OnCycle C (M.t1 (M.vertexStep^[j] u))) →
        ∃ hk : onChosenSide M C side (M.vertexStep^[k] u),
          S.SameVertex (M.splitIn hM hχ C hC side u (Or.inl hu))
            (M.splitIn hM hχ C hC side (M.vertexStep^[k] u) (Or.inl hk)) := by
      intro u hu k
      induction k with
      | zero => intro _; exact ⟨hu, S.sameVertex_refl _⟩
      | succ k ih =>
        intro hav
        obtain ⟨hk, hsv_k⟩ := ih (fun j hj => hav j (by omega))
        let w := M.vertexStep^[k] u
        have hnot_w1 : ¬ M.OnCycle C (M.t1 w) := hav k (by omega)
        have hw1_in : onChosenSide M C side (M.t1 w) := onChosenSide_t1.mpr hk
        have hw2_in : onChosenSide M C side (M.t2 (M.t1 w)) :=
          (onChosenSide_t2_of_not_onCycle hnot_w1).mpr hw1_in
        have hstep1 : S.t1 (M.splitIn hM hχ C hC side w (Or.inl hk)) =
            M.splitIn hM hχ C hC side (M.t1 w) (Or.inl hw1_in) :=
          splitOut_injective hM hχ hC (by
            rw [splitSide_t1_inSide hM hχ hC _ (by rw [splitOut_splitIn]; exact hk),
              splitOut_splitIn, splitOut_splitIn])
        have hstep2 : S.t2 (M.splitIn hM hχ C hC side (M.t1 w) (Or.inl hw1_in)) =
            M.splitIn hM hχ C hC side (M.t2 (M.t1 w)) (Or.inl hw2_in) :=
          splitOut_injective hM hχ hC (by rw [splitSide_t2_out, splitOut_splitIn, splitOut_splitIn])
        have hvs_eq : M.vertexStep^[k + 1] u = M.t2 (M.t1 w) := by
          rw [Function.iterate_succ_apply']; rfl
        refine ⟨hvs_eq ▸ hw2_in, ?_⟩
        have hstep_sv : S.SameVertex (M.splitIn hM hχ C hC side w (Or.inl hk))
            (M.splitIn hM hχ C hC side (M.vertexStep^[k + 1] u) (Or.inl (hvs_eq ▸ hw2_in))) := by
          have heq : M.splitIn hM hχ C hC side (M.vertexStep^[k + 1] u) (Or.inl (hvs_eq ▸ hw2_in)) =
              S.t2 (S.t1 (M.splitIn hM hχ C hC side w (Or.inl hk))) := by
            rw [hstep1, hstep2]; apply splitOut_injective hM hχ hC
            rw [splitOut_splitIn, splitOut_splitIn, hvs_eq]
          rw [heq]; exact (S.sameVertex_t1 _).trans (S.sameVertex_t2 _)
        exact hsv_k.trans hstep_sv
    by_cases honV : ∃ i : Fin C.length, M.SameVertex (M.splitOut hM hχ C hC side a) C[i]
    · obtain ⟨i, hi_sv⟩ := honV
      let base : Fin S.F := M.splitIn hM hχ C hC side (M.t2 (normCycleFlag M C side i))
        (Or.inr (onCycle_t2.mpr (normCycleFlag_onCycle i)))
      let j_prev : Fin C.length := ⟨if i.1 = 0 then C.length - 1 else i.1 - 1, by
        have := hC.1; split_ifs <;> omega⟩
      have hbase_i : S.SameVertex (M.splitIn hM hχ C hC side (normCycleFlag M C side i)
          (Or.inl (normCycleFlag_inSide hM hχ hC i))) base := by
        have hEq : S.t2 (M.splitIn hM hχ C hC side (normCycleFlag M C side i)
            (Or.inl (normCycleFlag_inSide hM hχ hC i))) = base :=
          splitOut_injective hM hχ hC (by rw [splitSide_t2_out, splitOut_splitIn, splitOut_splitIn])
        rw [← hEq]; exact S.sameVertex_t2 _
      have hbase_j : S.SameVertex (M.splitIn hM hχ C hC side (M.t0 (normCycleFlag M C side j_prev))
          (Or.inl (onChosenSide_t0.mpr (normCycleFlag_inSide hM hχ hC j_prev)))) base := by
        have ht1 : S.t1 base = M.splitIn hM hχ C hC side (M.t0 (M.t2 (normCycleFlag M C side j_prev)))
            (Or.inr (onCycle_t0.mpr (onCycle_t2.mpr (normCycleFlag_onCycle j_prev)))) :=
          splitOut_injective hM hχ hC (by rw [splitSide_t1_mirror_t2, splitOut_splitIn])
        have ht2 : S.t2 (S.t1 base) = M.splitIn hM hχ C hC side (M.t0 (normCycleFlag M C side j_prev))
            (Or.inl (onChosenSide_t0.mpr (normCycleFlag_inSide hM hχ hC j_prev))) :=
          splitOut_injective hM hχ hC (by
            rw [splitSide_t2_out, ht1, splitOut_splitIn, splitOut_splitIn, ← hM.t0_t2, hM.t2_t2])
        rw [← ht2]; exact ((S.sameVertex_t1 base).trans (S.sameVertex_t2 (S.t1 base))).symm
      have hon_at_i : ∀ w : Fin M.F, onChosenSide M C side w → M.SameVertex w C[i] → M.OnCycle C w →
          w = normCycleFlag M C side i ∨ w = M.t0 (normCycleFlag M C side j_prev) := by
        intro w hwin hw_sv ⟨c, hc, hse⟩
        rcases List.mem_iff_getElem.mp hc with ⟨idx, hidx, rfl⟩
        let k : Fin C.length := ⟨idx, hidx⟩
        have hse' : M.SameEdge (normCycleFlag M C side k) w := (normCycleFlag_sameEdge k).symm.trans hse
        rcases (M.sameEdge_iff hM).mp hse' with rfl | rfl | rfl | rfl
        · have hki : k = i := by
            by_contra hne
            exact hC.2.1 k i hne ((normCycleFlag_sameVertex k).trans hw_sv)
          rw [hki]; exact Or.inl rfl
        · let kn : Fin C.length := ⟨(k.1 + 1) % C.length, Nat.mod_lt _ hC.1⟩
          have hkn : kn = i := by
            by_contra hne
            have h1 : M.SameVertex C[kn] (M.t0 (normCycleFlag M C side k)) := by
              have h2 : M.SameVertex (M.t0 C[k]) C[kn] := hC.2.2.2 k
              have h3 : M.SameVertex (M.t0 C[k]) (M.t0 (normCycleFlag M C side k)) := by
                unfold normCycleFlag; split_ifs
                · exact M.sameVertex_refl _
                · rw [hM.t0_t2]; exact M.sameVertex_t2 _
              exact h2.symm.trans h3
            exact hC.2.1 kn i hne (h1.trans hw_sv)
          have hkj : k = j_prev := by
            have hv := congrArg Fin.val hkn; dsimp only [kn] at hv
            ext; dsimp only [j_prev]; split_ifs with hi0
            · rw [hi0] at hv
              have hlt := k.2
              by_cases hlast : k.1 + 1 = C.length
              · omega
              · have := Nat.mod_eq_of_lt (show k.1 + 1 < C.length by omega); omega
            · by_cases hlast : k.1 + 1 = C.length
              · rw [hlast, Nat.mod_self] at hv; omega
              · have := Nat.mod_eq_of_lt (show k.1 + 1 < C.length by omega); omega
          rw [hkj]; exact Or.inr rfl
        · exact absurd hwin (normCycleFlag_t2_not_inSide hM hχ hC k)
        · exact absurd (onChosenSide_t0.mp hwin) (normCycleFlag_t2_not_inSide hM hχ hC k)
      have hto_base : ∀ x : Fin S.F, M.SameVertex (M.splitOut hM hχ C hC side x) C[i] →
          S.SameVertex x base := by
        intro x hx_sv
        suffices h_in : ∀ (u : Fin M.F) (hu : onChosenSide M C side u), M.SameVertex u C[i] →
            S.SameVertex (M.splitIn hM hχ C hC side u (Or.inl hu)) base by
          by_cases hin : onChosenSide M C side (M.splitOut hM hχ C hC side x)
          · have hx_eq : x = M.splitIn hM hχ C hC side (M.splitOut hM hχ C hC side x) (Or.inl hin) :=
              splitOut_injective hM hχ hC (by rw [splitOut_splitIn])
            rw [hx_eq]; exact h_in _ hin hx_sv
          · have hon : M.OnCycle C (M.splitOut hM hχ C hC side x) :=
              (splitEquiv M C side x).2.resolve_left hin
            obtain ⟨k, hk, _⟩ := mirror_classify (side := side) hM hχ hC hin hon
            have hin2 : onChosenSide M C side (M.splitOut hM hχ C hC side (S.t2 x)) := by
              rw [splitSide_t2_out]
              rcases hk with hEq | hEq
              · rw [hEq, hM.t2_t2]; exact normCycleFlag_inSide hM hχ hC k
              · rw [hEq, ← hM.t0_t2, hM.t2_t2]
                exact onChosenSide_t0.mpr (normCycleFlag_inSide hM hχ hC k)
            have hx2_eq : S.t2 x = M.splitIn hM hχ C hC side (M.splitOut hM hχ C hC side (S.t2 x)) (Or.inl hin2) :=
              splitOut_injective hM hχ hC (by rw [splitOut_splitIn])
            refine (S.sameVertex_t2 x).trans ?_
            rw [hx2_eq]
            exact h_in _ hin2 (by rw [splitSide_t2_out]; exact (M.sameVertex_t2 _).symm.trans hx_sv)
        intro u hu hu_sv
        have hu_nc : M.SameVertex u (normCycleFlag M C side i) :=
          hu_sv.trans (normCycleFlag_sameVertex i)
        have hex_hit : ∃ k : ℕ, M.OnCycle C (M.t1 (M.vertexStep^[k] u)) := by
          rcases hM.sameVertex_iff_orbits.mp hu_nc with ⟨k, hk⟩ | ⟨k, hk⟩
          · obtain ⟨m, hm⟩ : ∃ m, M.vertexStep^[m] (normCycleFlag M C side i) =
                M.t1 (M.t2 (normCycleFlag M C side i)) := by
              have hd := hM.vertexStep_pos_period (M.t1 (M.t2 (normCycleFlag M C side i)))
              let d := Function.minimalPeriod M.vertexStep (M.t1 (M.t2 (normCycleFlag M C side i)))
              refine ⟨d - 1, ?_⟩
              have hstep1 : M.vertexStep (M.t1 (M.t2 (normCycleFlag M C side i))) = normCycleFlag M C side i := by
                change M.t2 (M.t1 (M.t1 (M.t2 (normCycleFlag M C side i)))) = normCycleFlag M C side i
                rw [hM.t1_t1, hM.t2_t2]
              have hper : M.vertexStep^[d] (M.t1 (M.t2 (normCycleFlag M C side i))) =
                  M.t1 (M.t2 (normCycleFlag M C side i)) := Function.iterate_minimalPeriod
              have hd_eq : d = (d - 1) + 1 := by omega
              rw [hd_eq, Function.iterate_succ_apply, hstep1] at hper
              exact hper
            refine ⟨m + k, ?_⟩
            rw [Function.iterate_add_apply, hk, hm, hM.t1_t1]
            exact onCycle_t2.mpr (normCycleFlag_onCycle i)
          · obtain ⟨m, hm⟩ := DihedralPair.inv_in_orbit hM.t1_involutive hM.t2_involutive u k
            have h1 : M.t1 (M.vertexStep^[k] (M.t1 u)) = (M.t1 ∘ M.t2)^[k] u := by
              change M.t1 ((M.t2 ∘ M.t1)^[k] (M.t1 u)) = (M.t1 ∘ M.t2)^[k] u
              rw [DihedralPair.left_iterate_comp M.t1 M.t2 k (M.t1 u), hM.t1_t1]
            have h2 : M.vertexStep^[m] u = M.t1 (normCycleFlag M C side i) := by
              change (M.t2 ∘ M.t1)^[m] u = M.t1 (normCycleFlag M C side i)
              rw [hm, ← h1, hk]
            refine ⟨m, ?_⟩
            rw [h2, hM.t1_t1]
            exact normCycleFlag_onCycle i
        let k := Nat.find hex_hit
        have hk_on : M.OnCycle C (M.t1 (M.vertexStep^[k] u)) := Nat.find_spec hex_hit
        have hk_min : ∀ j < k, ¬ M.OnCycle C (M.t1 (M.vertexStep^[j] u)) :=
          fun j hj => Nat.find_min hex_hit hj
        obtain ⟨hk_in, hsv_k⟩ := hlift_in u hu k hk_min
        let w1 := M.t1 (M.vertexStep^[k] u)
        have hw1_in : onChosenSide M C side w1 := onChosenSide_t1.mpr hk_in
        have hw1_sv : M.SameVertex w1 C[i] := by
          have hv_iter : ∀ n, M.SameVertex u (M.vertexStep^[n] u) := by
            intro n; induction n with
            | zero => exact M.sameVertex_refl u
            | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans ((M.sameVertex_t1 _).trans (M.sameVertex_t2 _))
          exact (M.sameVertex_t1 _).symm.trans ((hv_iter k).symm.trans hu_sv)
        have hstep_w1 : S.SameVertex (M.splitIn hM hχ C hC side (M.vertexStep^[k] u) (Or.inl hk_in))
            (M.splitIn hM hχ C hC side w1 (Or.inl hw1_in)) := by
          have hEq : S.t1 (M.splitIn hM hχ C hC side (M.vertexStep^[k] u) (Or.inl hk_in)) =
              M.splitIn hM hχ C hC side w1 (Or.inl hw1_in) :=
            splitOut_injective hM hχ hC (by
              rw [splitSide_t1_inSide hM hχ hC _ (by rw [splitOut_splitIn]; exact hk_in),
                splitOut_splitIn, splitOut_splitIn])
          rw [← hEq]; exact S.sameVertex_t1 _
        rcases hon_at_i w1 hw1_in hw1_sv hk_on with hEq | hEq
        · have hsub : M.splitIn hM hχ C hC side w1 (Or.inl hw1_in) =
              M.splitIn hM hχ C hC side (normCycleFlag M C side i)
                (Or.inl (normCycleFlag_inSide hM hχ hC i)) :=
            splitOut_injective hM hχ hC (by rw [splitOut_splitIn, splitOut_splitIn, hEq])
          exact (hsv_k.trans hstep_w1).trans (hsub ▸ hbase_i)
        · have hsub : M.splitIn hM hχ C hC side w1 (Or.inl hw1_in) =
              M.splitIn hM hχ C hC side (M.t0 (normCycleFlag M C side j_prev))
                (Or.inl (onChosenSide_t0.mpr (normCycleFlag_inSide hM hχ hC j_prev))) :=
            splitOut_injective hM hχ hC (by rw [splitOut_splitIn, splitOut_splitIn, hEq])
          exact (hsv_k.trans hstep_w1).trans (hsub ▸ hbase_j)
      exact (hto_base a hi_sv).trans (hto_base b (hsv.symm.trans hi_sv)).symm
    · push Not at honV
      have hoff : ∀ z : Fin M.F, M.SameVertex (M.splitOut hM hχ C hC side a) z → ¬ M.OnCycle C z := by
        rintro z haz ⟨c, hc, hse⟩
        rcases List.mem_iff_getElem.mp hc with ⟨idx, hidx, rfl⟩
        rcases (M.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
        · exact honV ⟨idx, hidx⟩ haz
        · exact honV ⟨(idx + 1) % C.length, Nat.mod_lt _ hC.1⟩ (haz.trans (hC.2.2.2 ⟨idx, hidx⟩))
        · exact honV ⟨idx, hidx⟩ (haz.trans (M.sameVertex_t2 _).symm)
        · have ht02 : M.SameVertex (M.t0 (M.t2 C[idx])) (M.t0 C[idx]) := by
            rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm
          exact honV ⟨(idx + 1) % C.length, Nat.mod_lt _ hC.1⟩
            ((haz.trans ht02).trans (hC.2.2.2 ⟨idx, hidx⟩))
      have ha_in : onChosenSide M C side (M.splitOut hM hχ C hC side a) :=
        (splitEquiv M C side a).2.resolve_right (hoff _ (M.sameVertex_refl _))
      have hb_in : onChosenSide M C side (M.splitOut hM hχ C hC side b) :=
        (splitEquiv M C side b).2.resolve_right (hoff _ hsv)
      have hv_iter : ∀ n, M.SameVertex (M.splitOut hM hχ C hC side a)
          (M.vertexStep^[n] (M.splitOut hM hχ C hC side a)) := by
        intro n; induction n with
        | zero => exact M.sameVertex_refl _
        | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans ((M.sameVertex_t1 _).trans (M.sameVertex_t2 _))
      have ha_eq : a = M.splitIn hM hχ C hC side (M.splitOut hM hχ C hC side a) (Or.inl ha_in) :=
        splitOut_injective hM hχ hC (by rw [splitOut_splitIn])
      have hb_eq : b = M.splitIn hM hχ C hC side (M.splitOut hM hχ C hC side b) (Or.inl hb_in) :=
        splitOut_injective hM hχ hC (by rw [splitOut_splitIn])
      rcases hM.sameVertex_iff_orbits.mp hsv with ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨hk_in, hsk⟩ := hlift_in (M.splitOut hM hχ C hC side a) ha_in k
          (fun j _ => hoff _ ((hv_iter j).trans (M.sameVertex_t1 _)))
        have hsub : M.splitIn hM hχ C hC side (M.vertexStep^[k] (M.splitOut hM hχ C hC side a)) (Or.inl hk_in) = b :=
          splitOut_injective hM hχ hC (by rw [splitOut_splitIn, hk])
        rw [ha_eq, ← hsub]; exact hsk
      · have ha1_in : onChosenSide M C side (M.t1 (M.splitOut hM hχ C hC side a)) :=
          onChosenSide_t1.mpr ha_in
        have hv_iter1 : ∀ n, M.SameVertex (M.splitOut hM hχ C hC side a)
            (M.vertexStep^[n] (M.t1 (M.splitOut hM hχ C hC side a))) := by
          intro n; induction n with
          | zero => exact M.sameVertex_t1 _
          | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans ((M.sameVertex_t1 _).trans (M.sameVertex_t2 _))
        obtain ⟨hk_in, hsk⟩ := hlift_in (M.t1 (M.splitOut hM hχ C hC side a)) ha1_in k
          (fun j _ => hoff _ ((hv_iter1 j).trans (M.sameVertex_t1 _)))
        have hstep1 : S.t1 a = M.splitIn hM hχ C hC side (M.t1 (M.splitOut hM hχ C hC side a)) (Or.inl ha1_in) :=
          splitOut_injective hM hχ hC (by rw [splitSide_t1_inSide hM hχ hC a ha_in, splitOut_splitIn])
        have hsub : M.splitIn hM hχ C hC side (M.vertexStep^[k] (M.t1 (M.splitOut hM hχ C hC side a))) (Or.inl hk_in) = b :=
          splitOut_injective hM hχ hC (by rw [splitOut_splitIn, hk])
        rw [← hsub]; exact (S.sameVertex_t1 a).trans (hstep1 ▸ hsk)

/-- Gluing `M.splitSide side` and `M.splitSide side'` (for opposite sides) along their boundary
faces recovers a map isomorphic to `M`, hence both halves have `eulerChar = 2`. -/
theorem splitSide_eulerChar_eq_two (hM : M.IsClosed) (hχ : M.eulerChar = 2) (hC : M.IsCycle C) :
    (M.splitSide hM hχ C hC side).eulerChar = 2 := by
  classical
  let i0 : Fin C.length := ⟨0, hC.1⟩
  let side' : Fin M.F := M.t2 (normCycleFlag M C side i0)
  have hopp : ¬ onChosenSide M C side side' := normCycleFlag_t2_not_inSide hM hχ hC i0
  have hside_iff : ∀ z : Fin M.F, onChosenSide M C side' z ↔ ¬ onChosenSide M C side z := by
    intro z
    obtain ⟨_, _, hcov⟩ := M.cycle_two_sides hM hχ hC
    have hcov0 := hcov C[i0] (List.getElem_mem hC.1)
    have hnorm0 : onChosenSide M C side (normCycleFlag M C side i0) :=
      normCycleFlag_inSide hM hχ hC i0
    constructor
    · intro hz' hz
      exact hopp (Relation.EqvGen.trans _ z _ hz'.symm hz)
    · intro hnot
      have hcov_nc : ∀ w, M.SameFaceSide C w (normCycleFlag M C side i0) ∨
          M.SameFaceSide C w side' := fun w => by
        by_cases h0 : onChosenSide M C side C[i0]
        · have hnc0 : normCycleFlag M C side i0 = C[i0] := by
            unfold normCycleFlag; exact ite_eq_left h0
          have hs' : side' = M.t2 C[i0] := by simp [side', hnc0]
          rw [hnc0, hs']; exact hcov0 w
        · have hnc0 : normCycleFlag M C side i0 = M.t2 C[i0] := by
            unfold normCycleFlag; exact ite_eq_right h0
          have hs' : side' = C[i0] := by simp [side', hnc0, hM.t2_t2]
          rw [hnc0, hs']; exact (hcov0 w).symm
      rcases hcov_nc z with h1 | h2
      · exact absurd (Relation.EqvGen.trans _ _ _ h1 hnorm0) hnot
      · exact h2
  have hnc_opp : ∀ i : Fin C.length, normCycleFlag M C side' i = M.t2 (normCycleFlag M C side i) := by
    intro i
    by_cases h : onChosenSide M C side C[i]
    · have h' : ¬ onChosenSide M C side' C[i] := fun hs => (hside_iff C[i]).mp hs h
      simp only [normCycleFlag, ite_eq_left h, ite_eq_right h']
    · have h' : onChosenSide M C side' C[i] := (hside_iff C[i]).mpr h
      simp only [normCycleFlag, ite_eq_right h, ite_eq_left h', hM.t2_t2]
  let S₁ := M.splitSide hM hχ C hC side
  let S₂ := M.splitSide hM hχ C hC side'
  have hS1 := splitSide_isClosed (side := side) hM hχ hC
  have hS2 := splitSide_isClosed (side := side') hM hχ hC
  let x₁ := M.splitBdryFlag hM hχ C hC side
  let x₂ := M.splitBdryFlag hM hχ C hC side'
  have hL : S₁.faceLength x₁ = S₂.faceLength x₂ :=
    (splitSide_bdryFace_length (side := side) hM hχ hC).trans
      (splitSide_bdryFace_length (side := side') hM hχ hC).symm
  have hSimple2 : S₂.IsSimpleFace x₂ := splitSide_bdryFace_isSimple (side := side') hM hχ hC
  let P := S₁.pasteFace S₂ x₁ x₂ hS1 hS2 hL hSimple2
  let toM : PasteFlags S₁ S₂ x₁ x₂ → Fin M.F := fun p =>
    match p with
    | Sum.inl q => M.splitOut hM hχ C hC side q.1
    | Sum.inr q => M.splitOut hM hχ C hC side' q.1
  let fromM : Fin M.F → PasteFlags S₁ S₂ x₁ x₂ := fun z =>
    if h : onChosenSide M C side z then
      Sum.inl ⟨M.splitIn hM hχ C hC side z (Or.inl h),
        fun hsf => (splitSide_bdryFace_iff hM hχ hC _).mp hsf (by rw [splitOut_splitIn]; exact h)⟩
    else
      Sum.inr ⟨M.splitIn hM hχ C hC side' z (Or.inl ((hside_iff z).mpr h)),
        fun hsf => (splitSide_bdryFace_iff hM hχ hC _).mp hsf
          (by rw [splitOut_splitIn]; exact (hside_iff z).mpr h)⟩
  have hleft : Function.LeftInverse fromM toM := by
    rintro (⟨q, hq⟩ | ⟨q, hq⟩)
    · have hq_in : onChosenSide M C side (M.splitOut hM hχ C hC side q) := by
        by_contra hnot; exact hq ((splitSide_bdryFace_iff hM hχ hC q).mpr hnot)
      simp only [toM, fromM, dite_eq_left hq_in]
      congr 1; apply Subtype.ext; exact splitOut_injective hM hχ hC (by rw [splitOut_splitIn])
    · have hq_in' : onChosenSide M C side' (M.splitOut hM hχ C hC side' q) := by
        by_contra hnot; exact hq ((splitSide_bdryFace_iff hM hχ hC q).mpr hnot)
      have hq_not : ¬ onChosenSide M C side (M.splitOut hM hχ C hC side' q) := (hside_iff _).mp hq_in'
      simp only [toM, fromM, dite_eq_right hq_not]
      congr 1; apply Subtype.ext; exact splitOut_injective hM hχ hC (by rw [splitOut_splitIn])
  have hright : Function.RightInverse fromM toM := by
    intro z
    dsimp only [fromM]
    split_ifs <;> simp [toM, splitOut_splitIn]
  let φ : Fin P.F ≃ Fin M.F := (pasteEquiv S₁ S₂ x₁ x₂).trans ⟨toM, fromM, hleft, hright⟩
  have hφ_inL : ∀ (q : Fin S₁.F) (hq : ¬ S₁.SameFace x₁ q),
      φ (pasteInL S₁ S₂ x₁ x₂ hS1 hS2 hL hSimple2 q hq) = M.splitOut hM hχ C hC side q := by
    intro q hq
    rw [pasteInL_eq]; simp [φ, toM]
  have hφ_inR : ∀ (q : Fin S₂.F) (hq : ¬ S₂.SameFace x₂ q),
      φ (pasteInR S₁ S₂ x₁ x₂ hS1 hS2 hL hSimple2 q hq) = M.splitOut hM hχ C hC side' q := by
    intro q hq
    rw [pasteInR_eq]; simp [φ, toM]
  have hcases_P : ∀ z : Fin P.F,
      (∃ (q : Fin S₁.F) (hq : ¬ S₁.SameFace x₁ q), z = pasteInL S₁ S₂ x₁ x₂ hS1 hS2 hL hSimple2 q hq) ∨
      (∃ (q : Fin S₂.F) (hq : ¬ S₂.SameFace x₂ q), z = pasteInR S₁ S₂ x₁ x₂ hS1 hS2 hL hSimple2 q hq) := by
    intro z
    cases hp : pasteEquiv S₁ S₂ x₁ x₂ z with
    | inl q =>
      left; refine ⟨q.1, q.2, ?_⟩
      apply (pasteEquiv S₁ S₂ x₁ x₂).injective
      rw [hp, pasteInL_eq, Equiv.apply_symm_apply]
    | inr q =>
      right; refine ⟨q.1, q.2, ?_⟩
      apply (pasteEquiv S₁ S₂ x₁ x₂).injective
      rw [hp, pasteInR_eq, Equiv.apply_symm_apply]
  have hφ_t0 : ∀ z : Fin P.F, φ (P.t0 z) = M.t0 (φ z) := fun z => by
    rcases hcases_P z with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [pasteFace_t0_L, hφ_inL, hφ_inL, splitSide_t0_out]
    · rw [pasteFace_t0_R, hφ_inR, hφ_inR, splitSide_t0_out]
  have hφ_t1 : ∀ z : Fin P.F, φ (P.t1 z) = M.t1 (φ z) := fun z => by
    rcases hcases_P z with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hin : onChosenSide M C side (M.splitOut hM hχ C hC side q) := by
        by_contra hnot; exact hq ((splitSide_bdryFace_iff hM hχ hC q).mpr hnot)
      rw [pasteFace_t1_L, hφ_inL, hφ_inL, splitSide_t1_inSide hM hχ hC q hin]
    · have hin' : onChosenSide M C side' (M.splitOut hM hχ C hC side' q) := by
        by_contra hnot; exact hq ((splitSide_bdryFace_iff hM hχ hC q).mpr hnot)
      rw [pasteFace_t1_R, hφ_inR, hφ_inR, splitSide_t1_inSide hM hχ hC q hin']
  have hfaceBij_out : ∀ (u : { z : Fin S₁.F // S₁.SameFace x₁ z }),
      M.splitOut hM hχ C hC side' (faceBij hS1 hS2 x₁ x₂ hL u).1 =
        M.t2 (M.splitOut hM hχ C hC side u.1) := by
    intro u
    obtain ⟨⟨i, b⟩, rfl⟩ := (faceFlagsEquiv hS1 x₁).surjective u
    rw [faceBij_apply_equiv]
    cases b
    · simp only [faceFlagsEquiv_apply_false]
      rw [splitSide_bdryFace_iterate, splitSide_bdryFace_iterate, hnc_opp, hM.t2_t2, hM.t2_t2]
      rfl
    · simp only [faceFlagsEquiv_apply_true]
      rw [splitSide_t0_out, splitSide_t0_out, splitSide_bdryFace_iterate, splitSide_bdryFace_iterate,
        hnc_opp, ← hM.t0_t2, hM.t2_t2, hM.t2_t2]
      rfl
  have hφ_t2 : ∀ z : Fin P.F, φ (P.t2 z) = M.t2 (φ z) := fun z => by
    rcases hcases_P z with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · by_cases h : S₁.SameFace x₁ (S₁.t2 q)
      · rw [pasteFace_t2_L_in hS1 hS2 hL hSimple2 q hq h, hφ_inR, hφ_inL,
          splitSide_t2_out, hfaceBij_out ⟨S₁.t2 q, h⟩, splitSide_t2_out, hM.t2_t2]
      · rw [pasteFace_t2_L_out hS1 hS2 hL hSimple2 q hq h, hφ_inL, hφ_inL, splitSide_t2_out]
    · by_cases h : S₂.SameFace x₂ (S₂.t2 q)
      · have hnot1 : ¬ S₁.SameFace x₁ (S₁.t2 ((faceBij hS1 hS2 x₁ x₂ hL).symm ⟨S₂.t2 q, h⟩).1) := by
          intro h'
          have hnot_out := (splitSide_bdryFace_iff (side := side) hM hχ hC _).mp h'
          have h2 := hfaceBij_out ((faceBij hS1 hS2 x₁ x₂ hL).symm ⟨S₂.t2 q, h⟩)
          rw [Equiv.apply_symm_apply, splitSide_t2_out] at h2
          rw [splitSide_t2_out] at hnot_out
          have hEq : M.splitOut hM hχ C hC side ((faceBij hS1 hS2 x₁ x₂ hL).symm ⟨S₂.t2 q, h⟩).1 =
              M.splitOut hM hχ C hC side' q := by
            have := congrArg M.t2 h2; rw [hM.t2_t2, hM.t2_t2] at this; exact this.symm
          rw [hEq] at hnot_out
          have hnot2 : ¬ onChosenSide M C side' (M.t2 (M.splitOut hM hχ C hC side' q)) := by
            have := (splitSide_bdryFace_iff (side := side') hM hχ hC (S₂.t2 q)).mp h
            rwa [splitSide_t2_out] at this
          exact hnot2 ((hside_iff _).mpr hnot_out)
        rw [pasteFace_t2_R_toL hS1 hS2 hL hSimple2 q hq h hnot1, hφ_inL, hφ_inR, splitSide_t2_out]
        have h2 := hfaceBij_out ((faceBij hS1 hS2 x₁ x₂ hL).symm ⟨S₂.t2 q, h⟩)
        rw [Equiv.apply_symm_apply, splitSide_t2_out] at h2
        exact h2.symm
      · rw [pasteFace_t2_R_out hS1 hS2 hL hSimple2 q hq h, hφ_inR, hφ_inR, splitSide_t2_out]
  have hcard_quot : ∀ (r₁ : Fin P.F → Fin P.F → Prop) (r₂ : Fin M.F → Fin M.F → Prop),
      (∀ a b, r₁ a b → r₂ (φ a) (φ b)) →
      (∀ a b, r₂ (φ a) (φ b) → r₁ a b) →
      Nat.card (Quot r₁) = Nat.card (Quot r₂) := by
    intro r₁ r₂ h12 h21
    let f : Quot r₁ → Quot r₂ := Quot.lift (fun x => Quot.mk r₂ (φ x)) (fun a b h => Quot.sound (h12 a b h))
    let g : Quot r₂ → Quot r₁ := Quot.lift (fun y => Quot.mk r₁ (φ.symm y)) (fun a b h =>
      Quot.sound (h21 (φ.symm a) (φ.symm b) (by simpa using h)))
    refine Nat.card_congr ⟨f, g, ?_, ?_⟩
    · intro q; obtain ⟨x, rfl⟩ := Quot.exists_rep q; simp [f, g]
    · intro q; obtain ⟨y, rfl⟩ := Quot.exists_rep q; simp [f, g]
  have hV := hcard_quot P.vStep M.vStep
    (fun a b h => by rcases h with rfl | rfl; exact Or.inl (hφ_t1 a); exact Or.inr (hφ_t2 a))
    (fun a b h => by
      rcases h with h1 | h2
      · left; exact φ.injective (h1.trans (hφ_t1 a).symm)
      · right; exact φ.injective (h2.trans (hφ_t2 a).symm))
  have hE := hcard_quot P.eStep M.eStep
    (fun a b h => by rcases h with rfl | rfl; exact Or.inl (hφ_t0 a); exact Or.inr (hφ_t2 a))
    (fun a b h => by
      rcases h with h1 | h2
      · left; exact φ.injective (h1.trans (hφ_t0 a).symm)
      · right; exact φ.injective (h2.trans (hφ_t2 a).symm))
  have hF := hcard_quot P.fStep M.fStep
    (fun a b h => by rcases h with rfl | rfl; exact Or.inl (hφ_t0 a); exact Or.inr (hφ_t1 a))
    (fun a b h => by
      rcases h with h1 | h2
      · left; exact φ.injective (h1.trans (hφ_t0 a).symm)
      · right; exact φ.injective (h2.trans (hφ_t1 a).symm))
  have hP_chi : P.eulerChar = 2 := by
    rw [← hχ]; unfold Map.eulerChar; rw [hV, hE, hF]
  have hpaste_chi : P.eulerChar = S₁.eulerChar + S₂.eulerChar - 2 :=
    Map.eulerChar_pasteFace hS1 hS2 hL hSimple2
  have hle1 : S₁.eulerChar ≤ 2 := Map.eulerChar_le_two hS1
  have hle2 : S₂.eulerChar ≤ 2 := Map.eulerChar_le_two hS2
  change S₁.eulerChar = 2
  omega

end Map

/-! ## 6. `NodeMap.splitSide` verification -/

namespace NodeMap

variable {M : NodeMap} {C : List (Fin M.F)} {side : Fin M.F}

theorem splitSide_isValid (hM : M.IsValid) (hχ : M.eulerChar = 2) (hC : M.IsCycle C) :
    (M.splitSide hM hχ C hC side).IsValid := by
  refine ⟨Map.splitSide_isClosed hM.1 hχ hC, fun x => ⟨?_, ?_⟩, fun a b v ha hb => ?_⟩
  · change M.lab (M.toMap.splitOut hM.1 hχ C hC side ((M.toMap.splitSide hM.1 hχ C hC side).t1 x)) =
      M.lab (M.toMap.splitOut hM.1 hχ C hC side x)
    have hsv := Map.splitSide_sameVertex_imp (side := side) hM.1 hχ hC
      ((M.toMap.splitSide hM.1 hχ C hC side).sameVertex_t1 x)
    exact nodeMap_lab_eq_of_sameVertex hM hsv.symm
  · exact (congrArg M.lab (Map.splitSide_t2_out (side := side) hM.1 hχ hC x)).trans (hM.2.1 _).2
  · exact (Map.splitSide_sameVertex_iff hM.1 hχ hC a b).mpr (hM.2.2 _ _ v ha hb)

theorem splitSide_eulerChar_eq_two (hM : M.IsValid) (hχ : M.eulerChar = 2) (hC : M.IsCycle C) :
    (M.splitSide hM hχ C hC side).eulerChar = 2 :=
  Map.splitSide_eulerChar_eq_two hM.1 hχ hC

theorem splitSide_isNode_iff (hM : M.IsValid) (hχ : M.eulerChar = 2) (hC : M.IsCycle C) (v : ℕ) :
    (M.splitSide hM hχ C hC side).IsNode v ↔
      ∃ z : Fin M.F, (onChosenSide M.toMap C side z ∨ M.toMap.OnCycle C z) ∧ M.lab z = some v := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨M.toMap.splitOut hM.1 hχ C hC side x, Map.splitOut_mem hM.1 hχ hC x, hx⟩
  · rintro ⟨z, hz, hlab⟩
    exact ⟨M.toMap.splitIn hM.1 hχ C hC side z hz, by
      change M.lab (M.toMap.splitOut hM.1 hχ C hC side (M.toMap.splitIn hM.1 hχ C hC side z hz)) = some v
      rw [Map.splitOut_splitIn]; exact hlab⟩

/-- The boundary face `splitBdryFlag` of `M.splitSide` carries the exact list of labels of `C`
(whenever every flag of `C` is labeled). -/
theorem splitSide_appearsAround_bdry (hM : M.IsValid) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    (ω : List ℕ) (hlen : ω.length = C.length)
    (hlab : ∀ i : Fin C.length, M.lab C[i] = some (ω[i.1]'(hlen.symm ▸ i.2))) :
    (M.splitSide hM hχ C hC side).AppearsAround (M.toMap.splitBdryFlag hM.1 hχ C hC side) ω := by
  let S := M.toMap.splitSide hM.1 hχ C hC side
  let b := M.toMap.splitBdryFlag hM.1 hχ C hC side
  have hfl : S.faceLength b = C.length := Map.splitSide_bdryFace_length hM.1 hχ hC
  refine ⟨b, S.sameFace_refl b, fun i => i.1, fun i j hij => hij,
    fun i => by change i.1 < S.faceLength b; rw [hfl, ← hlen]; exact i.2, fun i => ?_⟩
  change M.lab (M.toMap.splitOut hM.1 hχ C hC side (S.faceStep^[i.1] b)) = some ω[i.1]
  rw [Map.splitSide_bdryFace_iterate]
  have hi : i.1 < C.length := hlen ▸ i.2
  have hmod : (⟨i.1 % C.length, Nat.mod_lt _ hC.1⟩ : Fin C.length) = ⟨i.1, hi⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hi)
  rw [hmod]
  have hsv : M.toMap.SameVertex (C[i.1]'hi) (M.toMap.t2 (normCycleFlag M.toMap C side ⟨i.1, hi⟩)) :=
    (normCycleFlag_sameVertex ⟨i.1, hi⟩).trans (M.toMap.sameVertex_t2 _)
  rw [← nodeMap_lab_eq_of_sameVertex hM hsv]
  exact hlab ⟨i.1, hi⟩

/-- Any face `f` of `M` lying on `onChosenSide M.toMap C side` keeps its exact `AppearsAround`
sequence in `M.splitSide`. -/
theorem splitSide_appearsAround_inSide (hM : M.IsValid) (hχ : M.eulerChar = 2) (hC : M.IsCycle C)
    {f : Fin M.F} (hf : onChosenSide M.toMap C side f) {ω : List ℕ}
    (happ : M.AppearsAround f ω) :
    (M.splitSide hM hχ C hC side).AppearsAround
      (M.toMap.splitIn hM.1 hχ C hC side f (Or.inl hf)) ω := by
  let S := M.toMap.splitSide hM.1 hχ C hC side
  obtain ⟨r, hsf, pos, hsm, hlt, hlab⟩ := happ
  have hr_in : onChosenSide M.toMap C side r := by
    have hside_fr : M.toMap.SameFaceSide C f r :=
      (Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ h => Or.inl h
    exact Relation.EqvGen.trans _ f _ hside_fr.symm hf
  let r' : Fin S.F := M.toMap.splitIn hM.1 hχ C hC side r (Or.inl hr_in)
  have hr'_out : M.toMap.splitOut hM.1 hχ C hC side r' = r := Map.splitOut_splitIn hM.1 hχ hC r _
  have hr'_in : onChosenSide M.toMap C side (M.toMap.splitOut hM.1 hχ C hC side r') :=
    hr'_out.symm ▸ hr_in
  have hsf' : S.SameFace (M.toMap.splitIn hM.1 hχ C hC side f (Or.inl hf)) r' :=
    (Map.splitSide_sameFace_inSide hM.1 hχ hC (by rw [Map.splitOut_splitIn]; exact hf)).mpr
      (by rw [Map.splitOut_splitIn, hr'_out]; exact hsf)
  have hfl_eq : S.faceLength r' = M.toMap.faceLength r := by
    have hper : S.faceStep^[M.toMap.faceLength r] r' = r' := by
      apply Map.splitOut_injective hM.1 hχ hC
      rw [Map.splitSide_faceStep_iterate_inSide hM.1 hχ hC r' hr'_in, hr'_out]
      exact M.toMap.faceStep_iterate_faceLength r
    have hmin : ∀ m, 0 < m → m < M.toMap.faceLength r → S.faceStep^[m] r' ≠ r' := by
      intro m hm0 hmlt hpm
      have h1 := congrArg (M.toMap.splitOut hM.1 hχ C hC side) hpm
      rw [Map.splitSide_faceStep_iterate_inSide hM.1 hχ hC r' hr'_in, hr'_out] at h1
      have hle : M.toMap.faceLength r ≤ m := Function.IsPeriodicPt.minimalPeriod_le hm0 h1
      omega
    exact minimalPeriod_eq_of_periodic (hM.1.faceLength_pos r) hper hmin
  refine ⟨r', hsf', pos, hsm, fun i => hfl_eq ▸ hlt i, fun i => ?_⟩
  change M.lab (M.toMap.splitOut hM.1 hχ C hC side (S.faceStep^[pos i] r')) = some ω[i.1]
  rw [Map.splitSide_faceStep_iterate_inSide hM.1 hχ hC r' hr'_in, hr'_out]
  exact hlab i

end NodeMap

end

end MinorDecomp
