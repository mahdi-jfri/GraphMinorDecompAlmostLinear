/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoRectRefineMath
public import MinorDecomp.Nest.Lemma107LetterMaps
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# The refinement of the programs keeps the sides of old flags

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* refines the annulus outside `C_g` so that every cell gets its
chords. The proof needs more than the chords: two old flags are on the same side of a list of old
flags before and after the refinement, the inner face of a refined cell is on the side of its old
face, and every new flag is on the side of an old flag with the same label (`LetterKeepsSides`, the
facts of `MultiCellStepSfs`). Nest proves them for the refinement it builds. The programs refine
with `refineCellsListDet`, whose `MultiCellStep` (`refineCellsListDet_closed`) says nothing of
sides. Here we prove the three facts for it, so they hold for every kind of band.

1. `RefineSides`: the first and the last fact, for a map `M'` refined from `M`. They hold for one
   added edge (`refineSides_addEdge`, from `addEdge_sameFaceSide_old_iff'` and
   `addEdge_flag_to_old_sfs`) and compose (`RefineSides.trans`).
2. `refineFaceIdx` and `refineCellDet_sides`: one cell. A cell with two terminals gets one edge, a
   cell with three terminals gets three, and the inner face is a new flag of the first edge.
3. `refineCellsListDet_sides`: all cells, by induction along the list.
4. `refineCellsListDet_keepsSides`: the `MultiCellStep` of `refineCellsListDet_closed` keeps the
   sides (`LetterKeepsSides`). `refineOrdCellsDet_self` says that the refinement of the letter
   programs (`refineOrdCellsDet M cells cells.length`) is `refineCellsListDet M cells`.
5. `letterRefineAnnulus_det` and `letterRefineRect_det`: `letterRefineAnnulus_sides` and
   `letterRefineRect` with the maps of the programs, for the setups of both letters.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. The side facts and their composition -/

/-- The side facts of a map `M'` refined from `M` (the first and the last facts of
`LetterKeepsSides`): two old flags are on the same side of a list `Γ` of old flags in `M'` exactly
when they are in `M`, and every flag of `M'` is on the side of an old flag with its label. -/
def RefineSides (M M' : NodeMap) (hF : M.F ≤ M'.F) : Prop :=
  (∀ (Γ : List (Fin M.F)) (a b : Fin M.F),
    M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩)
      ⟨a.1, Nat.lt_of_lt_of_le a.2 hF⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF⟩ ↔ M.SameFaceSide Γ a b) ∧
  ∀ (Γ : List (Fin M.F)) (z : Fin M'.F), ∃ u : Fin M.F,
    M'.SameFaceSide (Γ.map fun w => ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩) z
      ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ∧ M'.lab z = M.lab u

/-- Lifting old flags to the same map does nothing. -/
private theorem map_lift_self {M : NodeMap} (h : M.F ≤ M.F) (Γ : List (Fin M.F)) :
    (Γ.map fun z => (⟨z.1, Nat.lt_of_lt_of_le z.2 h⟩ : Fin M.F)) = Γ := by
  simp

/-- A map is a refinement of itself. -/
theorem refineSides_refl (M : NodeMap) : RefineSides M M le_rfl := by
  refine ⟨fun Γ a b => ?_, fun Γ z => ⟨z, ?_, rfl⟩⟩
  · rw [map_lift_self le_rfl]
  · rw [map_lift_self le_rfl]
    exact Relation.EqvGen.refl _

/-- One added edge keeps the sides: `addEdge_sameFaceSide_old_iff'` and
`addEdge_flag_to_old_sfs`. -/
theorem refineSides_addEdge {M : NodeMap} (hC : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    RefineSides M (M.addEdge x y) (Nat.le_add_right _ _) :=
  ⟨fun Γ a b => addEdge_sameFaceSide_old_iff' hC hxy hne Γ a b,
    fun Γ z => addEdge_flag_to_old_sfs (M := letterBM M) Γ z⟩

/-- The side facts compose: a refinement of a refinement keeps the sides. -/
theorem RefineSides.trans {M₀ M₁ M₂ : NodeMap} {h₁ : M₀.F ≤ M₁.F} {h₂ : M₁.F ≤ M₂.F}
    (s₁ : RefineSides M₀ M₁ h₁) (s₂ : RefineSides M₁ M₂ h₂) :
    RefineSides M₀ M₂ (h₁.trans h₂) := by
  refine ⟨fun Γ a b => ?_, fun Γ z => ?_⟩
  · have h := (s₂.1 (Γ.map fun w : Fin M₀.F => (⟨w.1, Nat.lt_of_lt_of_le w.2 h₁⟩ : Fin M₁.F))
      ⟨a.1, Nat.lt_of_lt_of_le a.2 h₁⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 h₁⟩).trans (s₁.1 Γ a b)
    rw [List.map_map] at h
    exact h
  · obtain ⟨u₁, hz, hl₁⟩ :=
      s₂.2 (Γ.map fun w : Fin M₀.F => (⟨w.1, Nat.lt_of_lt_of_le w.2 h₁⟩ : Fin M₁.F)) z
    obtain ⟨u, hu, hl⟩ := s₁.2 Γ u₁
    have hu' := (s₂.1 (Γ.map fun w : Fin M₀.F => (⟨w.1, Nat.lt_of_lt_of_le w.2 h₁⟩ : Fin M₁.F)) u₁
      ⟨u.1, Nat.lt_of_lt_of_le u.2 h₁⟩).mpr hu
    have h := Relation.EqvGen.trans _ _ _ hz hu'
    rw [List.map_map] at h
    exact ⟨u, h, hl₁.trans hl⟩

/-- Flags on one face are on the same side of any list. -/
private theorem sfs_of_sameFace {M : Map} {Γ : List (Fin M.F)} {a b : Fin M.F}
    (h : M.SameFace a b) : M.SameFaceSide Γ a b :=
  (Map.sameFace_iff_eqvGen.mp h).mono fun _ _ hf => Or.inl hf

/-! ## 2. One cell -/

/-- The index of the inner face of cell `c` after `refineCellDet M c`: the first new flag for two
terminals, the third new flag of the first edge for three terminals, and the old face otherwise (the
closed forms of `refineCellDet_closed`). -/
def refineFaceIdx (M : NodeMap) (c : Cell) : ℕ :=
  if c.ports.length = 2 then M.F else if c.ports.length = 3 then M.F + 2 else c.face

set_option maxHeartbeats 800000 in
/-- **One cell keeps the sides.** The refinement of one non-vortex cell keeps the sides of old
flags, and its inner face, the flag of index `refineFaceIdx M c`, is on the side of the old
face. For two terminals the program adds one edge between the corners. For three terminals it adds
three edges, and the inner face is a new flag of the first one, as in `threeAddEdge_sfs_aux`. -/
theorem refineCellDet_sides {M : NodeMap} (hM : M.IsValid) {c : Cell} (hnd : c.ports.Nodup)
    (hf : c.face < M.F) (happ : M.AppearsAround ⟨c.face, hf⟩ c.ports) :
    ∃ hF : M.F ≤ (refineCellDet M c).F, RefineSides M (refineCellDet M c) hF ∧
      refineFaceIdx M c < (refineCellDet M c).F ∧
      ∀ (Γ : List (Fin M.F)) (z : Fin (refineCellDet M c).F), z.1 = refineFaceIdx M c →
        (refineCellDet M c).SameFaceSide (Γ.map fun w => ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩) z
          ⟨c.face, Nat.lt_of_lt_of_le hf hF⟩ := by
  have hC := hM.1
  let f : Fin M.F := ⟨c.face, hf⟩
  by_cases h23 : c.ports.length = 2 ∨ c.ports.length = 3
  · have hscan := scanFaceCornersDet_spec hM hnd happ
    rcases h23 with h2 | h3
    · -- Two terminals: one edge between the two corners.
      have hres_len : (scanFaceCornersDet M f c.ports).length = 2 := hscan.1.trans h2
      rcases hres_eq : scanFaceCornersDet M f c.ports with _ | ⟨t0, _ | ⟨t1, _ | _⟩⟩
      · simp [hres_eq] at hres_len
      · simp [hres_eq] at hres_len
      · have hdef : refineCellDet M c = M.addEdge t0.2.1 t1.2.1 := by
          unfold refineCellDet
          rw [dite_eq_left ⟨hf, Or.inl h2⟩]
          change refineCellAtCorners M ((scanFaceCornersDet M f c.ports).map fun t => t.2.1) = _
          rw [hres_eq]; rfl
        have ht0 := hscan.2.1 t0 (hres_eq ▸ List.mem_cons_self ..)
        have ht1 := hscan.2.1 t1 (hres_eq ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hp01 : t0.1 < t1.1 := by
          have hpw := hscan.2.2.2.2; rw [hres_eq] at hpw; simpa using hpw
        have huv : t0.2.2 ≠ t1.2.2 := by
          have hnd' := hscan.2.2.1; rw [hres_eq] at hnd'; simpa using hnd'
        have hx₀ : t0.2.1 = M.faceStep^[t0.1] f := ht0.2.1
        have hx₁ : t1.2.1 = M.faceStep^[t1.1] f := ht1.2.1
        have hfx₀ : M.SameFace f t0.2.1 := by
          rw [hx₀]; exact M.toMap.sameFace_faceStep_iterate f t0.1
        have hx₀x₁ : M.SameFaceOrbit t0.2.1 t1.2.1 :=
          ⟨t1.1 - t0.1, by
            rw [hx₀, hx₁, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hp01)]⟩
        have hne₀₁ : t0.2.1 ≠ t1.2.1 := fun h =>
          huv (Option.some.inj (ht0.2.2.1.symm.trans (h ▸ ht1.2.2.1)))
        have hidx : refineFaceIdx M c = M.F := by simp [refineFaceIdx, h2]
        rw [hdef, hidx]
        obtain ⟨hsf0, -, -⟩ := map_addEdge_new_faces' hC hx₀x₁ hne₀₁
        refine ⟨Nat.le_add_right _ _, refineSides_addEdge hC hx₀x₁ hne₀₁,
          by show M.F < M.F + 4; wr_omega, fun Γ z hz => ?_⟩
        have hz' : z = M.toMap.newFlag0 := Fin.ext hz
        subst hz'
        exact Relation.EqvGen.trans _ _ _ (sfs_of_sameFace hsf0)
          ((addEdge_sameFaceSide_old_iff' hC hx₀x₁ hne₀₁ Γ t0.2.1 f).mpr
            (sfs_of_sameFace hfx₀.symm))
      · simp [hres_eq] at hres_len
    · -- Three terminals: three edges, the first between the first two corners.
      have hres_len : (scanFaceCornersDet M f c.ports).length = 3 := hscan.1.trans h3
      rcases hres_eq : scanFaceCornersDet M f c.ports with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩⟩
      · simp [hres_eq] at hres_len
      · simp [hres_eq] at hres_len
      · simp [hres_eq] at hres_len
      · have ht0 := hscan.2.1 t0 (hres_eq ▸ List.mem_cons_self ..)
        have ht1 := hscan.2.1 t1 (hres_eq ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have ht2 := hscan.2.1 t2
          (hres_eq ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have hp01 : t0.1 < t1.1 := by
          have h := hscan.2.2.2.2; rw [hres_eq] at h; simp at h; exact h.1.1
        have hp12 : t1.1 < t2.1 := by
          have h := hscan.2.2.2.2; rw [hres_eq] at h; simp at h; exact h.2
        have hp2L : t2.1 < M.faceLength f := ht2.1
        have hnd3 : t0.2.2 ≠ t1.2.2 ∧ t0.2.2 ≠ t2.2.2 ∧ t1.2.2 ≠ t2.2.2 := by
          have h := hscan.2.2.1; rw [hres_eq] at h; simp at h; exact ⟨h.1.1, h.1.2, h.2⟩
        obtain ⟨huv, huw, hvw⟩ := hnd3
        let x₀ := t0.2.1; let x₁ := t1.2.1; let x₂ := t2.2.1
        have hx₀ : x₀ = M.faceStep^[t0.1] f := ht0.2.1
        have hx₁ : x₁ = M.faceStep^[t1.1] f := ht1.2.1
        have hx₂ : x₂ = M.faceStep^[t2.1] f := ht2.2.1
        have hlab₀ : M.lab x₀ = some t0.2.2 := ht0.2.2.1
        have hlab₁ : M.lab x₁ = some t1.2.2 := ht1.2.2.1
        have hlab₂ : M.lab x₂ = some t2.2.2 := ht2.2.2.1
        have hfx₀ : M.SameFace f x₀ := by
          rw [hx₀]; exact M.toMap.sameFace_faceStep_iterate f t0.1
        have hL₀ : M.faceLength x₀ = M.faceLength f := hC.faceLength_eq_of_sameFace hfx₀
        let k₁ := t1.1 - t0.1
        let k₂ := t2.1 - t1.1
        let k₃ := M.faceLength x₀ - (t2.1 - t0.1)
        have hk₁_lt : k₁ < M.faceLength x₀ := by dsimp only [k₁]; wr_omega
        have hk₁_eq : M.faceStep^[k₁] x₀ = x₁ := by
          dsimp only [k₁]
          rw [hx₀, hx₁, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hp01)]
        have hk₁₂_eq : M.faceStep^[k₁ + k₂] x₀ = x₂ := by
          dsimp only [k₁, k₂]; rw [hx₀, hx₂, ← Function.iterate_add_apply]; congr 1; wr_omega
        have hx₀x₁ : M.SameFaceOrbit x₀ x₁ := ⟨k₁, hk₁_eq⟩
        have hne₀₁ : x₀ ≠ x₁ := fun h => huv (Option.some.inj (hlab₀.symm.trans (h ▸ hlab₁)))
        let M₁ := M.addEdge x₀ x₁
        have hC₁ : M₁.IsClosed := Map.addEdge_isClosed hC hx₀x₁ hne₀₁
        obtain ⟨-, hsf1_n2, -⟩ := map_addEdge_new_faces' hC hx₀x₁ hne₀₁
        let y₁ : Fin M₁.F := M.toMap.oldFlag x₁
        let y₂ : Fin M₁.F := M.toMap.oldFlag x₂
        let y₀ : Fin M₁.F := M.toMap.newFlag2
        have hright1 := Map.addEdge_faceStep_right hC hx₀x₁ hne₀₁ hk₁_lt hk₁_eq
        have hfl1 : M₁.faceLength y₁ = M.faceLength x₀ - k₁ + 1 :=
          (Map.faceLength_addEdge hC hx₀x₁ hne₀₁ hk₁_lt hk₁_eq).2
        have hy₁_to_y₂ : M₁.faceStep^[k₂] y₁ = y₂ := by
          have h := hright1.1 k₂ (by dsimp only [k₁, k₂]; wr_omega)
          simpa only [M₁, y₁, y₂, hk₁₂_eq] using h
        have hy₁_to_y₀ : M₁.faceStep^[k₂ + k₃] y₁ = y₀ := by
          have heq : k₂ + k₃ = M.faceLength x₀ - k₁ := by dsimp only [k₁, k₂, k₃]; wr_omega
          rw [heq]; exact hright1.2
        have hlab1_y₁ : M₁.lab y₁ = some t1.2.2 := by
          simp only [M₁, y₁, Map.oldFlag, x₁.2]; simpa using hlab₁
        have hlab1_y₂ : M₁.lab y₂ = some t2.2.2 := by
          simp only [M₁, y₂, Map.oldFlag, x₂.2]; simpa using hlab₂
        have hlab1_y₀ : M₁.lab y₀ = some t0.2.2 := by
          simp only [M₁, y₀, Map.newFlag2]; simpa using hlab₀
        have hy₁y₂ : M₁.SameFaceOrbit y₁ y₂ := ⟨k₂, hy₁_to_y₂⟩
        have hne1 : y₁ ≠ y₂ := fun h => hvw (Option.some.inj (hlab1_y₁.symm.trans (h ▸ hlab1_y₂)))
        have hk₂_lt1 : k₂ < M₁.faceLength y₁ := by rw [hfl1]; dsimp only [k₁, k₂]; wr_omega
        let M₂ := M₁.addEdge y₁ y₂
        have hC₂ : M₂.IsClosed := Map.addEdge_isClosed hC₁ hy₁y₂ hne1
        let z₂ : Fin M₂.F := M₁.toMap.oldFlag y₂
        let z₀ : Fin M₂.F := M₁.toMap.oldFlag y₀
        have hright2 := Map.addEdge_faceStep_right hC₁ hy₁y₂ hne1 hk₂_lt1 hy₁_to_y₂
        have hz₂_to_z₀ : M₂.faceStep^[k₃] z₂ = z₀ := by
          have h := hright2.1 k₃ (by rw [hfl1]; dsimp only [k₁, k₂, k₃]; wr_omega)
          simpa only [M₂, z₂, z₀, hy₁_to_y₀] using h
        have hlab2_z₂ : M₂.lab z₂ = some t2.2.2 := by
          simp only [M₂, z₂, Map.oldFlag, y₂.2]; simpa using hlab1_y₂
        have hlab2_z₀ : M₂.lab z₀ = some t0.2.2 := by
          simp only [M₂, z₀, Map.oldFlag, y₀.2]; simpa using hlab1_y₀
        have hz₂z₀ : M₂.SameFaceOrbit z₂ z₀ := ⟨k₃, hz₂_to_z₀⟩
        have hne2 : z₂ ≠ z₀ := fun h =>
          huw.symm (Option.some.inj (hlab2_z₂.symm.trans (h ▸ hlab2_z₀)))
        have hdef : refineCellDet M c = M₂.addEdge z₂ z₀ := by
          unfold refineCellDet
          rw [dite_eq_left ⟨hf, Or.inr h3⟩]
          change refineCellAtCorners M ((scanFaceCornersDet M f c.ports).map fun t => t.2.1) = _
          rw [hres_eq]; rfl
        have hidx : refineFaceIdx M c = M.F + 2 := by simp [refineFaceIdx, h3]
        rw [hdef, hidx]
        have s₁ := refineSides_addEdge hC hx₀x₁ hne₀₁
        have s₂₃ := (refineSides_addEdge hC₁ hy₁y₂ hne1).trans (refineSides_addEdge hC₂ hz₂z₀ hne2)
        refine ⟨by show M.F ≤ M.F + 4 + 4 + 4; wr_omega, s₁.trans s₂₃,
          by show M.F + 2 < M.F + 4 + 4 + 4; wr_omega, fun Γ z hz => ?_⟩
        have hz' : z = M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag2) := Fin.ext hz
        subst hz'
        -- In `M₁`, the new flag lies on the face of the old flag of `x₁`, which lies on `f`.
        have h1 : M₁.SameFaceSide (Γ.map fun w => ⟨w.1, Nat.lt_of_lt_of_le w.2 (Nat.le_add_right _ _)⟩)
            M.toMap.newFlag2 ⟨c.face, Nat.lt_of_lt_of_le hf (Nat.le_add_right _ _)⟩ :=
          Relation.EqvGen.trans _ _ _ (sfs_of_sameFace hsf1_n2)
            ((s₁.1 Γ x₁ f).mpr (sfs_of_sameFace
              (hfx₀.trans (Map.IsClosed.sameFace_of_sameFaceOrbit hx₀x₁)).symm))
        have h := (s₂₃.1 _ M.toMap.newFlag2 ⟨c.face, Nat.lt_of_lt_of_le hf (Nat.le_add_right _ _)⟩).mpr h1
        rw [List.map_map] at h
        exact h
      · simp [hres_eq] at hres_len
  · -- No edge for at most one terminal.
    have hdef : refineCellDet M c = M := by
      unfold refineCellDet
      rw [dite_eq_right (fun h => h23 h.2)]
    have h2' : c.ports.length ≠ 2 := fun h => h23 (Or.inl h)
    have h3' : c.ports.length ≠ 3 := fun h => h23 (Or.inr h)
    have hidx : refineFaceIdx M c = c.face := by simp [refineFaceIdx, h2', h3']
    rw [hdef, hidx]
    refine ⟨le_rfl, refineSides_refl M, hf, fun Γ z hz => ?_⟩
    have hz' : z = f := Fin.ext hz
    subst hz'
    exact Relation.EqvGen.refl _

/-! ## 3. All cells -/

set_option maxHeartbeats 800000 in
/-- **All cells keep the sides.** The refinement `refineCellsListDet M cs` keeps the sides of old
flags, and the inner face of cell `k` (the flag of index `refineFaceIdx` of the map before cell
`k`) is on the side of its old face. By induction along the list: the first cell keeps the sides
(`refineCellDet_sides`), the other cells keep their faces and the hypotheses in the refined map
(`refineCellDet_closed`), and the side facts compose. -/
theorem refineCellsListDet_sides {M : NodeMap} (hM : M.IsValid) (cs : List Cell)
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M.F) (hj : cs[j].face < M.F),
        ¬ M.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩) :
    ∃ hF : M.F ≤ (refineCellsListDet M cs).F, RefineSides M (refineCellsListDet M cs) hF ∧
      ∀ (Γ : List (Fin M.F)) (k : Fin cs.length) (hf : cs[k].face < M.F)
        (z : Fin (refineCellsListDet M cs).F),
        z.1 = refineFaceIdx (refineCellsListDet M (cs.take k.1)) cs[k] →
        (refineCellsListDet M cs).SameFaceSide (Γ.map fun w => ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩)
          z ⟨cs[k].face, Nat.lt_of_lt_of_le hf hF⟩ := by
  induction cs generalizing M with
  | nil => exact ⟨le_rfl, refineSides_refl M, fun _ k => Fin.elim0 k⟩
  | cons c rest ih =>
    obtain ⟨hnd, hle, hf, happ⟩ := hcs c List.mem_cons_self
    obtain ⟨hF1, ref1, hV1, -, -, -, -, -, -, -, -, -, hunt1, -⟩ :=
      refineCellDet_closed hM hnd hle hf happ
    obtain ⟨hF1', s₁, hidx1, hC1⟩ := refineCellDet_sides hM hnd hf happ
    let M₁ := refineCellDet M c
    -- The other cells keep their faces and their hypotheses in `M₁`.
    have hrest_unt : ∀ c' ∈ rest, ∀ hcf' : c'.face < M.F,
        ¬ M.SameFace ⟨c.face, hf⟩ ⟨c'.face, hcf'⟩ := by
      intro c' hc' hcf'
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc'
      exact hdist ⟨0, by simp⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ (by simp) hf hcf'
    have hcs1 : ∀ c' ∈ rest, c'.ports.Nodup ∧ c'.ports.length ≤ 3 ∧
        ∃ h : c'.face < M₁.F, M₁.AppearsAround ⟨c'.face, h⟩ c'.ports := by
      intro c' hc'
      obtain ⟨hn', hl', hcf', happ'⟩ := hcs c' (List.mem_cons_of_mem _ hc')
      exact ⟨hn', hl', Nat.lt_of_lt_of_le hcf' hF1,
        (hunt1 ⟨c'.face, hcf'⟩ (hrest_unt c' hc' hcf')).2.2.2.1 _ happ'⟩
    have hdist1 : ∀ i j : Fin rest.length, i ≠ j →
        ∀ (hi : rest[i].face < M₁.F) (hj : rest[j].face < M₁.F),
          ¬ M₁.SameFace ⟨rest[i].face, hi⟩ ⟨rest[j].face, hj⟩ := by
      intro i j hij hi hj
      obtain ⟨_, _, hi0, _⟩ := hcs rest[i] (List.mem_cons_of_mem _ (List.getElem_mem i.2))
      obtain ⟨_, _, hj0, _⟩ := hcs rest[j] (List.mem_cons_of_mem _ (List.getElem_mem j.2))
      have hne0 : ¬ M.SameFace ⟨rest[i].face, hi0⟩ ⟨rest[j].face, hj0⟩ :=
        hdist ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          (fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))) hi0 hj0
      exact ((hunt1 ⟨rest[i].face, hi0⟩
        (hrest_unt rest[i] (List.getElem_mem i.2) hi0)).1 ⟨rest[j].face, hj0⟩).not.mpr hne0
    obtain ⟨hF2, s₂, hC2⟩ := ih hV1 hcs1 hdist1
    refine ⟨hF1.trans hF2, s₁.trans s₂, fun Γ k hfk z hz => ?_⟩
    rcases k with ⟨_ | k, hk⟩
    · -- The first cell: its inner face is on its side in `M₁`, and the rest keeps the sides.
      have hz' : z = ⟨refineFaceIdx M c, Nat.lt_of_lt_of_le hidx1 hF2⟩ := Fin.ext hz
      subst hz'
      have h := (s₂.1 (Γ.map fun w => ⟨w.1, Nat.lt_of_lt_of_le w.2 hF1⟩) ⟨refineFaceIdx M c, hidx1⟩
        ⟨c.face, Nat.lt_of_lt_of_le hf hF1⟩).mpr (hC1 Γ ⟨refineFaceIdx M c, hidx1⟩ rfl)
      rw [List.map_map] at h
      exact h
    · -- A later cell: the induction hypothesis in `M₁`.
      have h := hC2 (Γ.map fun w => ⟨w.1, Nat.lt_of_lt_of_le w.2 hF1⟩)
        ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (Nat.lt_of_lt_of_le hfk hF1) z hz
      rw [List.map_map] at h
      exact h

/-! ## 4. The `MultiCellStep` of the programs keeps the sides -/

set_option maxHeartbeats 800000 in
/-- **The refinement of the programs keeps the sides** (`LetterKeepsSides`). The
`MultiCellStep` of `refineCellsListDet_closed`, whose map is `refineCellsListDet M cs`, keeps the
sides of old flags: its map does (`refineCellsListDet_sides`), and the inner faces of its cells
are the flags of `refineFaceIdx`, by the closed forms. -/
theorem refineCellsListDet_keepsSides {M : NodeMap} (hM : M.IsValid) (cs : List Cell)
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M.F) (hj : cs[j].face < M.F),
        ¬ M.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩) :
    ∃ (ms : MultiCellStep (letterBM M) cs),
      ms.M'.toNodeMap = refineCellsListDet M cs ∧ LetterKeepsSides ms ∧
      ∀ k : Fin cs.length,
        let M_k := refineCellsListDet M (cs.take k.1)
        (cs[k].ports.length = 2 → (ms.refs k).faceA.1 = M_k.F ∧ (ms.refs k).faceB.1 = M_k.F + 2) ∧
        (cs[k].ports.length = 3 → (ms.refs k).faceA.1 = M_k.F + 2) ∧
        (cs[k].ports.length ≠ 2 → cs[k].ports.length ≠ 3 → (ms.refs k).faceA.1 = cs[k].face) ∧
        (∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b →
          ((ms.refs k).chord a b).1 =
            diskRefineChord (refineCellsListDet M cs) [cs[k]] (fun _ => M_k.F) 0 a b) := by
  obtain ⟨ms, hms, hcl⟩ := refineCellsListDet_closed hM cs hcs hdist
  obtain ⟨hF, s, hCk⟩ := refineCellsListDet_sides hM cs hcs hdist
  have hfa : ∀ k : Fin cs.length,
      (ms.refs k).faceA.1 = refineFaceIdx (refineCellsListDet M (cs.take k.1)) cs[k] := by
    intro k
    obtain ⟨h2, h3, h0, -⟩ := hcl k
    unfold refineFaceIdx
    split_ifs with hk2 hk3
    · exact (h2 hk2).1
    · exact h3 hk3
    · exact h0 hk2 hk3
  refine ⟨ms, hms, ?_, hcl⟩
  clear hcl
  rcases ms with ⟨⟨N, real⟩⟩
  dsimp only at hms hfa ⊢
  subst hms
  exact ⟨s.1, fun Γ k hf => hCk Γ k hf _ (hfa k), s.2⟩

/-- The refinement of the letter programs, of all cells with the center out of range, is the
refinement of the list of cells. -/
theorem refineOrdCellsDet_self (M : NodeMap) (cells : List Cell) :
    refineOrdCellsDet M cells cells.length = refineCellsListDet M cells := by
  unfold refineOrdCellsDet
  have hfilt : ((List.finRange cells.length).filter fun i => decide (i.1 ≠ cells.length)) =
      List.finRange cells.length :=
    List.filter_eq_self.mpr fun i _ => by simp [i.2.ne]
  rw [hfilt]
  show refineCellsListDet M ((List.finRange cells.length).map fun i => cells[i]) = _
  congr 1
  exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp

/-! ## 5. The refined annulus and the refined rectangles of the programs -/

section Annulus

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
  {g : Fin s} (rc : RingCropData T hR arcChoice hN g)

/-- **The refined annulus of the programs** (`letterRefineAnnulus_sides` with the map of
the programs). The cells of the annulus outside `C_g` meet the hypotheses of
`refineCellsListDet_keepsSides`, as in `letterRefineAnnulus_sides`. -/
theorem letterRefineAnnulus_det :
    ∃ (ms : MultiCellStep (letterBM rc.M_out) rc.outerCells),
      ms.M'.toNodeMap = refineCellsListDet rc.M_out rc.outerCells ∧ LetterKeepsSides ms ∧
      ∀ k : Fin rc.outerCells.length,
        let M_k := refineCellsListDet rc.M_out (rc.outerCells.take k.1)
        (rc.outerCells[k].ports.length = 2 →
          (ms.refs k).faceA.1 = M_k.F ∧ (ms.refs k).faceB.1 = M_k.F + 2) ∧
        (rc.outerCells[k].ports.length = 3 → (ms.refs k).faceA.1 = M_k.F + 2) ∧
        (rc.outerCells[k].ports.length ≠ 2 → rc.outerCells[k].ports.length ≠ 3 →
          (ms.refs k).faceA.1 = rc.outerCells[k].face) ∧
        (∀ a ∈ rc.outerCells[k].ports, ∀ b ∈ rc.outerCells[k].ports, a ≠ b →
          ((ms.refs k).chord a b).1 =
            diskRefineChord (refineCellsListDet rc.M_out rc.outerCells) [rc.outerCells[k]]
              (fun _ => M_k.F) 0 a b) :=
  refineCellsListDet_keepsSides rc.hM_out_valid rc.outerCells
    (fun c hc => let ⟨hnd, _, _, hf, happ, _, _⟩ := rc.houterCells_props c hc
      ⟨hnd, rc.houterCells_ord c hc, hf, happ⟩)
    rc.houterCells_disj

end Annulus

section Rect

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
  {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
  {Z_g : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
  {st : DrawnIsolatedStrip rc.S_g Z_g m (Nat.le_of_succ_le (Nat.le_of_succ_le hm))}
  (rect : RetainedRectData rc.S_g Z_g m hm st)

/-- **The refined rectangle of the programs** (`letterRefineRect` with the map of the
programs). The cells of the rectangle, pushed to `S`, meet the hypotheses of
`refineCellsListDet_closed`, as in `letterRefineRect`. -/
theorem letterRefineRect_det :
    ∃ (ms : MultiCellStep (letterBM (rectMapLift rc rect)) (liftRectCells rc rect)),
      ms.M'.toNodeMap = refineCellsListDet (rectMapLift rc rect) (liftRectCells rc rect) ∧
      ∀ k : Fin (liftRectCells rc rect).length,
        let M_k := refineCellsListDet (rectMapLift rc rect) ((liftRectCells rc rect).take k.1)
        ((liftRectCells rc rect)[k].ports.length = 2 →
          (ms.refs k).faceA.1 = M_k.F ∧ (ms.refs k).faceB.1 = M_k.F + 2) ∧
        ((liftRectCells rc rect)[k].ports.length = 3 → (ms.refs k).faceA.1 = M_k.F + 2) ∧
        ((liftRectCells rc rect)[k].ports.length ≠ 2 →
          (liftRectCells rc rect)[k].ports.length ≠ 3 →
          (ms.refs k).faceA.1 = (liftRectCells rc rect)[k].face) ∧
        (∀ a ∈ (liftRectCells rc rect)[k].ports, ∀ b ∈ (liftRectCells rc rect)[k].ports, a ≠ b →
          ((ms.refs k).chord a b).1 =
            diskRefineChord (refineCellsListDet (rectMapLift rc rect) (liftRectCells rc rect))
              [(liftRectCells rc rect)[k]] (fun _ => M_k.F) 0 a b) := by
  obtain ⟨hMr_val, _, _, _, _, _, _, _, _, hcsr_props, hcsr_disj, _⟩ := rectMapLift_props rc rect
  exact refineCellsListDet_closed hMr_val _
    (fun c hc => let ⟨hnd, hle, _, _, hf, happ, _⟩ := hcsr_props c hc; ⟨hnd, hle, hf, happ⟩)
    hcsr_disj

end Rect

end

end MinorDecomp
