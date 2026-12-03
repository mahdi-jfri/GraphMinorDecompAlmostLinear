/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.PublicGrid
public import MinorDecomp.Flpsz.FlatWall
import MinorDecomp.Society.Peel
import MinorDecomp.Society.Stars
import MinorDecomp.Maps.KeepSurface
import MinorDecomp.Plane.EdgeOps
import MinorDecomp.Plane.CycleSides
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Disk Plane Graph for `S[D]` with Outer Cycle on `B ∪ Fresh` (the apex-or-folio step of Lemma 14.1)

This file constructs the `PlaneGraph` `Γ` and bounding outer cycle `C_outer` used to form the
normalized `C`-flat decomposition and `FlpszInstance` in the apex-or-folio step of Lemma 14.1:

* Starting from the `ExteriorDiskDrawing` `PG.ED` of the public torso `S = setTorso P.graph Z`,
  we pick a spanning tree `T` of `S[Z \ D]` (`PG.hZD_conn`) and one spoke `(b, w_b)` for each
  `b ∈ B`, peel `ED.map` via `NodeMap.peelToConnectedSubgraph` to `S[D] ∪ T ∪ spokes`, delete the
  `|B| - 1` non-anchor spokes via `Map.deleteEdge_of_not_sameFace` (putting every `b ∈ B` on the
  same face as the hanging tree `T ∪ {s₀}`), and prune `T ∪ {s₀}` leaf-by-leaf via
  `Map.deleteEdge_of_pendant`.
* This produces a valid sphere `NodeMap` `M_D` on `D` realizing `S[D]` with a single face `f_B`
  incident to every vertex of `B`, while keeping every `S[D]`-triangle face from
  `claim_8_A_triple_faces` completely untouched.
* Sprouting fresh labeled leaves `Fresh` (`≥ freshBase`) into `f_B` (`addLabeledLeaf`) and
  applying `NodeMap.addRimCycle` yields a simple `PlaneGraph` `Γ` with vertex set `D ∪ Fresh`,
  outer cycle `C_outer` on `B ∪ Fresh` (`|C_outer| ≥ 4`), `Γ[D] = S[D]`, and
  `Γ.HasFiniteTriangleFace a b c` for every `S[D]`-triangle `{a, b, c}`.

## Main results
* `DiskPlaneGraphData`: bundled `PlaneGraph` `Γ`, outer cycle `C_outer`, fresh vertices `Fresh`,
  and all adjacency / outer-face / triangle-face guarantees.
* `build_disk_planeGraph`: constructs `DiskPlaneGraphData PG freshBase` for any `PG : PublicGridData W`
  and any fresh vertex threshold `freshBase` strictly above `PG.D`.
-/

namespace MinorDecomp

/-! ## Section 1: `NodeMap.addLabeledLeaf` and leaf sprouting on `B` -/

/-- Add a fresh leaf vertex labeled `some u` inside the face of `x`, joined to corner `x`. -/
private abbrev NodeMap.addLabeledLeaf (M : NodeMap) (x : Fin M.F) (u : ℕ) : NodeMap where
  toMap := M.toMap.addLeaf x
  lab z :=
    if h : z.1 < M.F then M.lab ⟨z.1, h⟩
    else if z.1 = M.F ∨ z.1 = M.F + 2 then M.lab x
    else some u

private theorem NodeMap.addLabeledLeaf_isValid {M : NodeMap} (hM : M.IsValid)
    (x : Fin M.F) {u : ℕ} (hu : ¬ M.IsNode u) : (M.addLabeledLeaf x u).IsValid := by
  have hC := hM.1
  let M' := M.addLabeledLeaf x u
  have hlab_old : ∀ w : Fin M.F, M'.lab (M.toMap.oldFlag w) = M.lab w := fun w => by
    simp [M', Map.oldFlag, w.2]
  have hlab_new0 : M'.lab M.toMap.newFlag0 = M.lab x := by simp [M', Map.newFlag0]
  have hlab_new1 : M'.lab M.toMap.newFlag1 = some u := by simp [M', Map.newFlag1]
  have hlab_new2 : M'.lab M.toMap.newFlag2 = M.lab x := by simp [M', Map.newFlag2]
  have hlab_new3 : M'.lab M.toMap.newFlag3 = some u := by simp [M', Map.newFlag3]
  have hlab_t1 : ∀ z : Fin M'.F, M'.lab (M'.t1 z) = M'.lab z := by
    intro z
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · by_cases h1 : w = x
      · subst h1
        rw [show M'.t1 (M.toMap.oldFlag w) = M.toMap.newFlag0 by
          simp [M', addLabeledLeaf, Map.addLeaf, Map.oldFlag, w.2]]
        rw [hlab_new0, hlab_old]
      · by_cases h2 : w = M.t1 x
        · subst h2
          rw [show M'.t1 (M.toMap.oldFlag (M.t1 x)) = M.toMap.newFlag2 by
            simp [M', addLabeledLeaf, Map.addLeaf, Map.oldFlag, (M.t1 x).2, hC.t1_ne x]]
          rw [hlab_new2, hlab_old, (hM.2.1 x).1]
        · rw [show M'.t1 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t1 w) by
            simp [M', addLabeledLeaf, Map.addLeaf, Map.oldFlag, w.2, h1, h2]]
          rw [hlab_old, hlab_old, (hM.2.1 w).1]
    · rw [show M'.t1 M.toMap.newFlag0 = M.toMap.oldFlag x by
        simp [M', addLabeledLeaf, Map.addLeaf, Map.newFlag0], hlab_old, hlab_new0]
    · rw [show M'.t1 M.toMap.newFlag1 = M.toMap.newFlag3 by
        simp [M', addLabeledLeaf, Map.addLeaf, Map.newFlag1], hlab_new3, hlab_new1]
    · rw [show M'.t1 M.toMap.newFlag2 = M.toMap.oldFlag (M.t1 x) by
        simp [M', addLabeledLeaf, Map.addLeaf, Map.newFlag2], hlab_old, (hM.2.1 x).1, hlab_new2]
    · rw [show M'.t1 M.toMap.newFlag3 = M.toMap.newFlag1 by
        simp [M', addLabeledLeaf, Map.addLeaf, Map.newFlag3], hlab_new1, hlab_new3]
  have hlab_t2 : ∀ z : Fin M'.F, M'.lab (M'.t2 z) = M'.lab z := by
    intro z
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · change M'.lab (M.toMap.extT2 (M.toMap.oldFlag w)) = _
      rw [Map.extT2_old, hlab_old, hlab_old, (hM.2.1 w).2]
    · change M'.lab (M.toMap.extT2 M.toMap.newFlag0) = _; rw [Map.extT2_new0, hlab_new2, hlab_new0]
    · change M'.lab (M.toMap.extT2 M.toMap.newFlag1) = _; rw [Map.extT2_new1, hlab_new3, hlab_new1]
    · change M'.lab (M.toMap.extT2 M.toMap.newFlag2) = _; rw [Map.extT2_new2, hlab_new0, hlab_new2]
    · change M'.lab (M.toMap.extT2 M.toMap.newFlag3) = _; rw [Map.extT2_new3, hlab_new1, hlab_new3]
  have hsv_cases : ∀ z : Fin M'.F, ∀ v : ℕ, M'.lab z = some v →
      (∃ w : Fin M.F, M.lab w = some v ∧ M'.SameVertex z (M.toMap.oldFlag w)) ∨
      (v = u ∧ M'.SameVertex z M.toMap.newFlag1) := by
    intro z v hz
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [hlab_old] at hz; exact Or.inl ⟨w, hz, Map.sameVertex_refl _ _⟩
    · rw [hlab_new0] at hz
      refine Or.inl ⟨x, hz, (M'.sameVertex_t1 M.toMap.newFlag0).trans ?_⟩
      rw [show M'.t1 M.toMap.newFlag0 = M.toMap.oldFlag x by
        simp [M', addLabeledLeaf, Map.addLeaf, Map.newFlag0]]
    · rw [hlab_new1] at hz; exact Or.inr ⟨(Option.some.inj hz).symm, Map.sameVertex_refl _ _⟩
    · rw [hlab_new2] at hz
      refine Or.inl ⟨M.t1 x, by rw [(hM.2.1 x).1, hz], (M'.sameVertex_t1 M.toMap.newFlag2).trans ?_⟩
      rw [show M'.t1 M.toMap.newFlag2 = M.toMap.oldFlag (M.t1 x) by
        simp [M', addLabeledLeaf, Map.addLeaf, Map.newFlag2]]
    · rw [hlab_new3] at hz
      refine Or.inr ⟨(Option.some.inj hz).symm, (M'.sameVertex_t1 M.toMap.newFlag3).trans ?_⟩
      rw [show M'.t1 M.toMap.newFlag3 = M.toMap.newFlag1 by
        simp [M', addLabeledLeaf, Map.addLeaf, Map.newFlag3]]
  refine ⟨Map.addLeaf_isClosed hC x, fun z => ⟨hlab_t1 z, hlab_t2 z⟩, fun a b v ha hb => ?_⟩
  rcases hsv_cases a v ha with ⟨wa, hwa, hsa⟩ | ⟨rfl, hsa⟩ <;>
    rcases hsv_cases b v hb with ⟨wb, hwb, hsb⟩ | ⟨heq, hsb⟩
  · exact hsa.trans (((Map.sameVertex_addLeaf_old_iff hC x).mpr (hM.2.2 wa wb v hwa hwb)).trans hsb.symm)
  · subst heq; exact absurd ⟨wa, hwa⟩ hu
  · exact absurd ⟨wb, hwb⟩ hu
  · exact hsa.trans hsb.symm

private theorem NodeMap.addLabeledLeaf_isNode_iff (M : NodeMap) (x : Fin M.F) (u v : ℕ) :
    (M.addLabeledLeaf x u).IsNode v ↔ M.IsNode v ∨ v = u := by
  constructor
  · rintro ⟨z, hz⟩
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · simp only [Map.oldFlag, w.2, ↓reduceDIte] at hz; exact Or.inl ⟨w, hz⟩
    · simp only [Map.newFlag0, lt_self_iff_false, ↓reduceDIte, true_or, ↓reduceIte] at hz
      exact Or.inl ⟨x, hz⟩
    · simp only [Map.newFlag1, show ¬ (M.F + 1 < M.F) by wr_omega, ↓reduceDIte,
        show ¬ (M.F + 1 = M.F ∨ M.F + 1 = M.F + 2) by wr_omega, ↓reduceIte] at hz
      exact Or.inr (Option.some.inj hz).symm
    · simp only [Map.newFlag2, show ¬ (M.F + 2 < M.F) by wr_omega, ↓reduceDIte,
        or_true, ↓reduceIte] at hz
      exact Or.inl ⟨x, hz⟩
    · simp only [Map.newFlag3, show ¬ (M.F + 3 < M.F) by wr_omega, ↓reduceDIte,
        show ¬ (M.F + 3 = M.F ∨ M.F + 3 = M.F + 2) by wr_omega, ↓reduceIte] at hz
      exact Or.inr (Option.some.inj hz).symm
  · rintro (⟨w, hw⟩ | rfl)
    · exact ⟨M.toMap.oldFlag w, by simp [Map.oldFlag, w.2, hw]⟩
    · exact ⟨M.toMap.newFlag1, by simp [Map.newFlag1]⟩

/-- Sprouting a fresh leaf labeled `u` at the first corner `b` of `M.AppearsAround f (b :: rest)`
inserts `u` immediately after `b` in the cyclic order around the same face, while leaving every
other face completely untouched. -/
private theorem NodeMap.addLabeledLeaf_appearsAround_head {M : NodeMap} (hM : M.IsValid)
    {f : Fin M.F} {b : ℕ} {rest : List ℕ} {u : ℕ}
    (hu : ¬ M.IsNode u) (happ : M.AppearsAround f (b :: rest)) :
    ∃ (x : Fin M.F) (f' : Fin (M.addLabeledLeaf x u).F),
      M.SameFace f x ∧
      (M.addLabeledLeaf x u).IsValid ∧
      (M.addLabeledLeaf x u).eulerChar = M.eulerChar ∧
      (∀ v, (M.addLabeledLeaf x u).IsNode v ↔ M.IsNode v ∨ v = u) ∧
      (M.addLabeledLeaf x u).SameFace f' (M.toMap.oldFlag f) ∧
      (M.addLabeledLeaf x u).AppearsAround f' (b :: u :: rest) ∧
      (∀ a b : Fin M.F, (M.addLabeledLeaf x u).SameFace (M.toMap.oldFlag a) (M.toMap.oldFlag b) ↔ M.SameFace a b) ∧
      (∀ z : Fin M.F, ¬ M.SameFace f z →
        (M.addLabeledLeaf x u).faceStep (M.toMap.oldFlag z) = M.toMap.oldFlag (M.faceStep z) ∧
        (M.addLabeledLeaf x u).faceLength (M.toMap.oldFlag z) = M.faceLength z ∧
        (∀ ω', M.AppearsAround z ω' → (M.addLabeledLeaf x u).AppearsAround (M.toMap.oldFlag z) ω')) := by
  have hC := hM.1
  obtain ⟨r, hsf_r, pos, hmono, hlt, hlab⟩ := happ
  let L := M.faceLength r
  have hLpos : 0 < L := hC.faceLength_pos r
  let shift := pos ⟨0, by simp⟩
  let x : Fin M.F := M.faceStep^[shift] r
  have hsfx : M.SameFace f x := hsf_r.trans (M.toMap.sameFace_faceStep_iterate r shift)
  have hLx : M.faceLength x = L := hC.faceLength_eq_of_sameFace (M.toMap.sameFace_faceStep_iterate r shift)
  have hlab_x : M.lab x = some b := by simpa [x, shift] using hlab ⟨0, by simp⟩
  let M' := M.addLabeledLeaf x u
  have hM'v : M'.IsValid := M.addLabeledLeaf_isValid hM x hu
  have hM'χ : M'.eulerChar = M.eulerChar := Map.eulerChar_addLeaf hC x
  have hstep0 : M'.faceStep M.toMap.newFlag2 = M.toMap.newFlag1 := by
    change (M.toMap.addLeaf x).t1 (M.toMap.extT0 M.toMap.newFlag2) = M.toMap.newFlag1
    rw [Map.extT0_new2]; simp [Map.addLeaf, Map.newFlag3, Map.newFlag1]
  have hstep1 : M'.faceStep M.toMap.newFlag1 = M.toMap.oldFlag x := by
    change (M.toMap.addLeaf x).t1 (M.toMap.extT0 M.toMap.newFlag1) = M.toMap.oldFlag x
    rw [Map.extT0_new1]; simp [Map.addLeaf, Map.newFlag0, Map.oldFlag]
  have hpref : ∀ j ≤ L - 1, M'.faceStep^[j] (M.toMap.oldFlag x) = M.toMap.oldFlag (M.faceStep^[j] x) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by wr_omega)]
      change (M.toMap.addLeaf x).t1 (M.toMap.extT0 (M.toMap.oldFlag (M.faceStep^[j] x))) =
        M.toMap.oldFlag (M.faceStep^[j + 1] x)
      rw [Map.extT0_old]
      have hne1 : M.t0 (M.faceStep^[j] x) ≠ x := by
        intro h; exact hC.not_sameFaceOrbit_t0 x ⟨j, hC.t0_injective (by rw [h, hC.t0_t0])⟩
      have hne2 : M.t0 (M.faceStep^[j] x) ≠ M.t1 x := by
        intro h
        have h1 : M.faceStep^[j + 1] x = x := by
          rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = x; rw [h, hC.t1_t1]
        have hlt_per : j + 1 < Function.minimalPeriod M.faceStep x := by
          change j + 1 < M.faceLength x; rw [hLx]; wr_omega
        have hpos_per : 0 < Function.minimalPeriod M.faceStep x := by
          change 0 < M.faceLength x; rw [hLx]; exact hLpos
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hlt_per hpos_per).mp h1
        wr_omega
      simp only [Map.addLeaf, Map.oldFlag, (M.t0 (M.faceStep^[j] x)).2, ↓reduceDIte, hne1, hne2, ↓reduceIte]
      rw [Function.iterate_succ_apply']; rfl
  have hsf_new2_x : M'.SameFace M.toMap.newFlag2 (M.toMap.oldFlag x) :=
    (M'.toMap.sameFace_faceStep M.toMap.newFlag2).trans (by
      rw [hstep0]; exact (M'.toMap.sameFace_faceStep M.toMap.newFlag1).trans (by rw [hstep1]))
  have hfl_new2 : M'.faceLength M.toMap.newFlag2 = L + 2 := by
    rw [hM'v.1.faceLength_eq_of_sameFace hsf_new2_x.symm]
    exact (Map.faceLength_addLeaf hC x).trans (by rw [hLx])
  have hsf_new2_f : M'.SameFace M.toMap.newFlag2 (M.toMap.oldFlag f) :=
    hsf_new2_x.trans ((Map.sameFace_addLeaf_old_iff hC x).mpr hsfx.symm)
  let pos' : Fin (b :: u :: rest).length → ℕ := fun i =>
    if hi0 : i.1 = 0 then 0
    else if hi1 : i.1 = 1 then 1
    else 2 + (pos ⟨i.1 - 1, by have := i.2; simp at this ⊢; wr_omega⟩ - shift)
  have hpos_ge : ∀ (j : Fin (b :: rest).length), shift ≤ pos j := fun j => by
    by_cases hj : j.1 = 0
    · have : j = ⟨0, by simp⟩ := Fin.ext hj; rw [this]
    · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by wr_omega)))
  have happ' : M'.AppearsAround M.toMap.newFlag2 (b :: u :: rest) := by
    refine ⟨M.toMap.newFlag2, M'.toMap.sameFace_refl _, pos', ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only [pos']
      have hij' : i.1 < j.1 := hij
      split_ifs with h1 h2 h3 h4 h5 h6
      all_goals try wr_omega
      · have hlt_p := hmono (show (⟨i.1 - 1, by have := i.2; simp at this ⊢; wr_omega⟩ : Fin (b :: rest).length) <
            ⟨j.1 - 1, by have := j.2; simp at this ⊢; wr_omega⟩ from Fin.mk_lt_mk.mpr (by wr_omega))
        have hge_i := hpos_ge ⟨i.1 - 1, by have := i.2; simp at this ⊢; wr_omega⟩
        wr_omega
    · intro i
      rw [hfl_new2]
      dsimp only [pos']
      split_ifs with h1 h2
      · wr_omega
      · wr_omega
      · have hlt_i := hlt ⟨i.1 - 1, by have := i.2; simp at this ⊢; wr_omega⟩
        wr_omega
    · intro i
      dsimp only [pos']
      split_ifs with h1 h2
      · simp [h1, M', addLabeledLeaf, Map.newFlag2, hlab_x]
      · have hi_eq1 : i = ⟨1, by have := i.2; wr_omega⟩ := Fin.ext h2
        rw [hi_eq1]
        simp only [Function.iterate_one, hstep0, M', Map.newFlag1,
          show ¬ (M.F + 1 < M.F) by wr_omega, ↓reduceDIte,
          show ¬ (M.F + 1 = M.F ∨ M.F + 1 = M.F + 2) by wr_omega, ↓reduceIte]
        rfl
      · let idx : Fin (b :: rest).length := ⟨i.1 - 1, by have := i.2; simp at this ⊢; wr_omega⟩
        have hdiff_lt : pos idx - shift ≤ L - 1 := by have := hlt idx; wr_omega
        have hiter2 : M'.faceStep^[2 + (pos idx - shift)] M.toMap.newFlag2 =
            M'.faceStep^[pos idx - shift] (M.toMap.oldFlag x) := by
          rw [Nat.add_comm 2, Function.iterate_add_apply]
          simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hstep0, hstep1]
        rw [hiter2, hpref (pos idx - shift) hdiff_lt]
        simp only [M', Map.oldFlag, (M.faceStep^[pos idx - shift] x).2, ↓reduceDIte]
        have hiter_r : M.faceStep^[pos idx - shift] x = M.faceStep^[pos idx] r := by
          dsimp only [x]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel (hpos_ge idx)]
        rw [hiter_r, hlab idx]
        have hi_eq : (b :: u :: rest)[i.1]'i.2 = (b :: rest)[idx.1]'idx.2 := by
          obtain ⟨k, hk⟩ : ∃ k, i.1 = k + 2 := ⟨i.1 - 2, by wr_omega⟩
          simp [idx, hk]
        exact congrArg some hi_eq.symm
  refine ⟨x, M.toMap.newFlag2, hsfx, hM'v, hM'χ, M.addLabeledLeaf_isNode_iff x u, hsf_new2_f, happ',
    fun _ _ => Map.sameFace_addLeaf_old_iff hC x, ?_⟩
  intro z hnot_f
  have hnot_x : ¬ M.SameFace x z := fun h => hnot_f (hsfx.trans h)
  have hfs := Map.addLeaf_faceStep_untouched M.toMap x hnot_x
  have hfl := Map.addLeaf_faceLength_untouched M.toMap x hnot_x
  refine ⟨hfs, hfl, fun ω' hω' => ?_⟩
  obtain ⟨r', hsf_r', p', hm', hl', hlb'⟩ := hω'
  have hnot_xr' : ¬ M.SameFace x r' := fun h => hnot_x (h.trans hsf_r'.symm)
  have hiter_r' : ∀ n, M'.faceStep^[n] (M.toMap.oldFlag r') = M.toMap.oldFlag (M.faceStep^[n] r') := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact Map.addLeaf_faceStep_untouched M.toMap x (fun h => hnot_xr' (h.trans (M.toMap.sameFace_faceStep_iterate r' n).symm))
  refine ⟨M.toMap.oldFlag r', (Map.sameFace_addLeaf_old_iff hC x).mpr hsf_r', p', hm', ?_, ?_⟩
  · intro j; rw [Map.addLeaf_faceLength_untouched M.toMap x hnot_xr']; exact hl' j
  · intro j; rw [hiter_r' (p' j)]
    simp [Map.oldFlag, (M.faceStep^[p' j] r').2, hlb' j]

/-- Single-step bundled leaf insertion preserving embedding, `SameVertex`, `SameEdge`, `SameFace`,
and untouched faces. -/
private theorem sproutStep {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {b : ℕ} {rest : List ℕ}
    {u : ℕ} (hu : ¬ M.IsNode u) (ha : M.AppearsAround f (b :: rest)) :
    ∃ (M' : NodeMap) (e : Fin M.F ↪ Fin M'.F) (f' : Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧
      (∀ v, M'.IsNode v ↔ M.IsNode v ∨ v = u) ∧
      (∀ z, M'.lab (e z) = M.lab z) ∧
      (∀ z, M'.t0 (e z) = e (M.t0 z)) ∧
      (∀ z, M'.t2 (e z) = e (M.t2 z)) ∧
      (∀ a b, M'.SameVertex (e a) (e b) ↔ M.SameVertex a b) ∧
      (∀ a b, M'.SameEdge (e a) (e b) ↔ M.SameEdge a b) ∧
      (∀ a b, M'.SameFace (e a) (e b) ↔ M.SameFace a b) ∧
      M'.SameFace f' (e f) ∧
      M'.AppearsAround f' (b :: u :: rest) ∧
      (∀ z : Fin M.F, ¬ M.SameFace f z →
        M'.faceStep (e z) = e (M.faceStep z) ∧
        M'.faceLength (e z) = M.faceLength z ∧
        (∀ ω', M.AppearsAround z ω' → M'.AppearsAround (e z) ω')) := by
  obtain ⟨x, f', _, hMv, hMχ, hN, hsf', happ', hsf_all, hunt⟩ :=
    M.addLabeledLeaf_appearsAround_head hM hu ha
  let e : Fin M.F ↪ Fin (M.addLabeledLeaf x u).F :=
    ⟨M.toMap.oldFlag, fun _ _ h => (M.toMap.oldFlag_inj).mp h⟩
  refine ⟨M.addLabeledLeaf x u, e, f', hMv, hMχ, hN,
    fun z => by change (if h : z.1 < M.F then M.lab ⟨z.1, h⟩ else _) = M.lab z; simp [z.2],
    fun z => M.toMap.extT0_old z,
    fun z => M.toMap.extT2_old z,
    fun a b => Map.sameVertex_addLeaf_old_iff hM.1 x,
    fun a b => ?_, hsf_all, hsf', happ', hunt⟩
  constructor
  · intro hse
    rcases (Map.sameEdge_iff hMv.1).mp hse with h | h | h | h
    · exact ((M.toMap.oldFlag_inj).mp h) ▸ M.toMap.sameEdge_refl a
    · have h0 : M.toMap.oldFlag b = M.toMap.oldFlag (M.t0 a) := h.trans (M.toMap.extT0_old a)
      exact ((M.toMap.oldFlag_inj).mp h0) ▸ M.toMap.sameEdge_t0 a
    · have h2 : M.toMap.oldFlag b = M.toMap.oldFlag (M.t2 a) := h.trans (M.toMap.extT2_old a)
      exact ((M.toMap.oldFlag_inj).mp h2) ▸ M.toMap.sameEdge_t2 a
    · have h02 : M.toMap.oldFlag b = M.toMap.oldFlag (M.t0 (M.t2 a)) :=
        h.trans (by change M.toMap.extT0 (M.toMap.extT2 (M.toMap.oldFlag a)) = _; rw [Map.extT2_old, Map.extT0_old])
      exact ((M.toMap.oldFlag_inj).mp h02) ▸ (M.toMap.sameEdge_t2 a).trans (M.toMap.sameEdge_t0 (M.t2 a))
  · intro hse
    rcases (Map.sameEdge_iff hM.1).mp hse with rfl | rfl | rfl | rfl
    · exact (M.addLabeledLeaf x u).toMap.sameEdge_refl _
    · change (M.addLabeledLeaf x u).SameEdge (M.toMap.oldFlag a) (M.toMap.oldFlag (M.t0 a))
      rw [← M.toMap.extT0_old a]; exact (M.addLabeledLeaf x u).toMap.sameEdge_t0 _
    · change (M.addLabeledLeaf x u).SameEdge (M.toMap.oldFlag a) (M.toMap.oldFlag (M.t2 a))
      rw [← M.toMap.extT2_old a]; exact (M.addLabeledLeaf x u).toMap.sameEdge_t2 _
    · change (M.addLabeledLeaf x u).SameEdge (M.toMap.oldFlag a) (M.toMap.oldFlag (M.t0 (M.t2 a)))
      rw [← M.toMap.extT0_old (M.t2 a), ← M.toMap.extT2_old a]
      exact ((M.addLabeledLeaf x u).toMap.sameEdge_t2 _).trans ((M.addLabeledLeaf x u).toMap.sameEdge_t0 _)

/-- Sprout fresh labeled leaves (`≥ freshBase`) into face `f_B` along a nonempty `Nodup` boundary
list `B_list`, producing `ω` of length `≥ 4` (`ω.Nodup`) with `ω.toFinset = B_list.toFinset ∪ Fresh`
and every cyclic edge `{ω[i], ω[(i + 1) % ω.length]}` touching `Fresh`, while preserving every
other face of `M_D`. -/
private theorem sproutLeavesOnB {M_D : NodeMap} (hMD : M_D.IsValid) (hχ : M_D.eulerChar = 2)
    {f_B : Fin M_D.F} {B_list : List ℕ}
    (hB_ne : 1 ≤ B_list.length) (hB_nd : B_list.Nodup)
    (happ : M_D.AppearsAround f_B B_list)
    {freshBase : ℕ} (hfresh : ∀ v, M_D.IsNode v → v < freshBase) :
    ∃ (M_sp : NodeMap) (emb : Fin M_D.F ↪ Fin M_sp.F) (f_B' : Fin M_sp.F)
      (ω : List ℕ) (Fresh : Finset ℕ),
      M_sp.IsValid ∧ M_sp.eulerChar = 2 ∧
      (∀ u ∈ Fresh, freshBase ≤ u) ∧
      (∀ v, M_sp.IsNode v ↔ M_D.IsNode v ∨ v ∈ Fresh) ∧
      (∀ z, M_sp.lab (emb z) = M_D.lab z) ∧
      (∀ z, M_sp.t0 (emb z) = emb (M_D.t0 z)) ∧
      (∀ z, M_sp.t2 (emb z) = emb (M_D.t2 z)) ∧
      (∀ a b, M_sp.SameVertex (emb a) (emb b) ↔ M_D.SameVertex a b) ∧
      (∀ a b, M_sp.SameEdge (emb a) (emb b) ↔ M_D.SameEdge a b) ∧
      4 ≤ ω.length ∧ ω.Nodup ∧
      ω.toFinset = B_list.toFinset ∪ Fresh ∧
      (∀ i : Fin ω.length,
        ω[i.1]'i.2 ∈ Fresh ∨ ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i)) ∈ Fresh) ∧
      M_sp.AppearsAround f_B' ω ∧
      M_sp.SameFace f_B' (emb f_B) ∧
      (∀ z : Fin M_D.F, ¬ M_D.SameFace f_B z →
        M_sp.faceStep (emb z) = emb (M_D.faceStep z) ∧
        M_sp.faceLength (emb z) = M_D.faceLength z ∧
        (∀ w : Fin M_D.F, M_sp.SameFace (emb z) (emb w) ↔ M_D.SameFace z w) ∧
        (∀ ω', M_D.AppearsAround z ω' → M_sp.AppearsAround (emb z) ω') ∧
        ¬ M_sp.SameFace f_B' (emb z)) := by
  by_cases hB1 : B_list.length = 1
  · -- Single boundary vertex `[b₀]`: sprout 3 fresh leaves `freshBase + 2`, `freshBase + 1`, `freshBase`.
    rcases B_list with _ | ⟨b₀, _ | _⟩
    · simp at hB1
    · obtain ⟨M1, e1, f1, h1v, h1χ, h1N, h1l, h1t0, h1t2, h1sv, h1se, h1sf_all, h1sf, h1app, h1u⟩ :=
        sproutStep hMD (u := freshBase + 2) (fun h => by have := hfresh _ h; wr_omega) happ
      obtain ⟨M2, e2, f2, h2v, h2χ, h2N, h2l, h2t0, h2t2, h2sv, h2se, h2sf_all, h2sf, h2app, h2u⟩ :=
        sproutStep h1v (u := freshBase + 1)
          (fun h => by rcases (h1N _).mp h with h' | h'; have := hfresh _ h'; wr_omega; wr_omega) h1app
      obtain ⟨M3, e3, f3, h3v, h3χ, h3N, h3l, h3t0, h3t2, h3sv, h3se, h3sf_all, h3sf, h3app, h3u⟩ :=
        sproutStep h2v (u := freshBase)
          (fun h => by
            rcases (h2N _).mp h with h' | h'
            · rcases (h1N _).mp h' with h'' | h''; have := hfresh _ h''; wr_omega; wr_omega
            · wr_omega) h2app
      let emb : Fin M_D.F ↪ Fin M3.F := e1.trans (e2.trans e3)
      let ω : List ℕ := [b₀, freshBase, freshBase + 1, freshBase + 2]
      let Fresh : Finset ℕ := {freshBase, freshBase + 1, freshBase + 2}
      have hb0_lt : b₀ < freshBase := by
        apply hfresh
        obtain ⟨r, _, pos, _, _, hlb⟩ := happ
        exact ⟨M_D.faceStep^[pos ⟨0, by simp⟩] r, by simpa using hlb ⟨0, by simp⟩⟩
      have hsf_f3 : M3.SameFace f3 (emb f_B) :=
        h3sf.trans ((h3sf_all _ _).mpr (h2sf.trans ((h2sf_all _ _).mpr h1sf)))
      refine ⟨M3, emb, f3, ω, Fresh, h3v, by rw [h3χ, h2χ, h1χ, hχ],
        fun u hu => by simp only [Fresh, Finset.mem_insert, Finset.mem_singleton] at hu; wr_omega,
        fun v => by
          rw [h3N, h2N, h1N]
          simp only [Fresh, Finset.mem_insert, Finset.mem_singleton]
          tauto,
        fun z => by simp [emb, h3l, h2l, h1l],
        fun z => by simp [emb, h3t0, h2t0, h1t0],
        fun z => by simp [emb, h3t2, h2t2, h1t2],
        fun a b => by simp [emb, h3sv, h2sv, h1sv],
        fun a b => by simp [emb, h3se, h2se, h1se],
        by simp [ω],
        by simp [ω]; wr_omega,
        by ext v; simp [ω, Fresh]; tauto,
        fun i => by
          rcases i with ⟨i, hi⟩
          simp [ω] at hi
          interval_cases i <;> simp [ω, Fresh],
        h3app, hsf_f3, fun z hz => ?_⟩
      have hz1 : ¬ M1.SameFace f1 (e1 z) := fun h => hz ((h1sf_all f_B z).mp (h1sf.symm.trans h))
      have hz2 : ¬ M2.SameFace f2 (e2 (e1 z)) := fun h => hz1 ((h2sf_all f1 (e1 z)).mp (h2sf.symm.trans h))
      have hu1 := h1u z hz
      have hu2 := h2u (e1 z) hz1
      have hu3 := h3u (e2 (e1 z)) hz2
      refine ⟨by simp [emb, hu3.1, hu2.1, hu1.1],
        by simp [emb, hu3.2.1, hu2.2.1, hu1.2.1],
        fun w => by simp [emb, h3sf_all, h2sf_all, h1sf_all],
        fun ω' hω' => hu3.2.2 ω' (hu2.2.2 ω' (hu1.2.2 ω' hω')),
        fun h => hz ((h1sf_all f_B z).mp ((h2sf_all _ _).mp ((h3sf_all _ _).mp (hsf_f3.symm.trans h))))⟩
    · simp at hB1
  · -- At least 2 boundary vertices: sprout one fresh leaf `freshBase + idx` after each `b ∈ B_list`.
    have hB2 : 2 ≤ B_list.length := by wr_omega
    -- Induction on `todo`, maintaining `AppearsAround f_cur (todo ++ done)` where `done` alternates
    -- `[b_0, u_0, b_1, u_1, ...]`.
    have hind : ∀ (todo done : List ℕ) (nextFresh : ℕ),
        (∀ x ∈ todo, x < freshBase) →
        (∀ x ∈ done, x < nextFresh) →
        freshBase ≤ nextFresh →
        todo.Nodup → done.Nodup →
        (∀ x ∈ todo, x ∉ done) →
        (∀ (k : ℕ) (hk : k < done.length), k % 2 = 1 → freshBase ≤ done[k]'hk) →
        Even done.length →
        ∀ (M : NodeMap) (hM : M.IsValid) (hMχ : M.eulerChar = 2)
          (e0 : Fin M_D.F ↪ Fin M.F) (f_cur : Fin M.F),
          (∀ v, M.IsNode v → v < nextFresh) →
          (∀ z, M.lab (e0 z) = M_D.lab z) →
          (∀ z, M.t0 (e0 z) = e0 (M_D.t0 z)) →
          (∀ z, M.t2 (e0 z) = e0 (M_D.t2 z)) →
          (∀ a b, M.SameVertex (e0 a) (e0 b) ↔ M_D.SameVertex a b) →
          (∀ a b, M.SameEdge (e0 a) (e0 b) ↔ M_D.SameEdge a b) →
          (∀ a b, M.SameFace (e0 a) (e0 b) ↔ M_D.SameFace a b) →
          M.SameFace f_cur (e0 f_B) →
          M.AppearsAround f_cur (todo ++ done) →
          (∀ z : Fin M_D.F, ¬ M_D.SameFace f_B z →
            M.faceStep (e0 z) = e0 (M_D.faceStep z) ∧
            M.faceLength (e0 z) = M_D.faceLength z ∧
            (∀ ω', M_D.AppearsAround z ω' → M.AppearsAround (e0 z) ω')) →
          ∃ (M_sp : NodeMap) (emb : Fin M_D.F ↪ Fin M_sp.F) (f_B' : Fin M_sp.F)
            (ω : List ℕ) (FreshNew : Finset ℕ),
            M_sp.IsValid ∧ M_sp.eulerChar = 2 ∧
            (∀ u ∈ FreshNew, nextFresh ≤ u) ∧
            (∀ v, M_sp.IsNode v ↔ M.IsNode v ∨ v ∈ FreshNew) ∧
            (∀ z, M_sp.lab (emb z) = M_D.lab z) ∧
            (∀ z, M_sp.t0 (emb z) = emb (M_D.t0 z)) ∧
            (∀ z, M_sp.t2 (emb z) = emb (M_D.t2 z)) ∧
            (∀ a b, M_sp.SameVertex (emb a) (emb b) ↔ M_D.SameVertex a b) ∧
            (∀ a b, M_sp.SameEdge (emb a) (emb b) ↔ M_D.SameEdge a b) ∧
            (∀ a b, M_sp.SameFace (emb a) (emb b) ↔ M_D.SameFace a b) ∧
            ω.length = done.length + 2 * todo.length ∧
            ω.Nodup ∧
            ω.toFinset = done.toFinset ∪ todo.toFinset ∪ FreshNew ∧
            (∀ (k : ℕ) (hk : k < ω.length), k % 2 = 1 →
              ω[k]'hk ∈ FreshNew ∨ freshBase ≤ ω[k]'hk) ∧
            M_sp.AppearsAround f_B' ω ∧
            M_sp.SameFace f_B' (emb f_B) ∧
            (∀ z : Fin M_D.F, ¬ M_D.SameFace f_B z →
              M_sp.faceStep (emb z) = emb (M_D.faceStep z) ∧
              M_sp.faceLength (emb z) = M_D.faceLength z ∧
              (∀ ω', M_D.AppearsAround z ω' → M_sp.AppearsAround (emb z) ω')) := by
      intro todo
      induction todo with
      | nil =>
        intro done nextFresh _ _ _ _ hnd_done _ hodd_done _ M hM hMχ e0 f_cur _ hl ht0 ht2 hsv hse hsf hsf_f ha hunt
        refine ⟨M, e0, f_cur, done, ∅, hM, hMχ, fun _ h => by simp at h, fun _ => by simp,
          hl, ht0, ht2, hsv, hse, hsf, by simp, hnd_done, by simp,
          fun k hk hodd => Or.inr (hodd_done k hk hodd), by simpa using ha, hsf_f, hunt⟩
      | cons b rest ih =>
        intro done nextFresh htodo_lt hdone_lt hbase_le hnd_t hnd_d hdisj_td hodd_done heven_done
          M hM hMχ e0 f_cur hM_lt hl ht0 ht2 hsv hse hsf hsf_f ha hunt
        rw [List.nodup_cons] at hnd_t
        have hb_lt : b < freshBase := htodo_lt b List.mem_cons_self
        have hnotNode : ¬ M.IsNode nextFresh := fun h => by have := hM_lt _ h; wr_omega
        obtain ⟨M1, e1, f1, h1v, h1χ, h1N, h1l, h1t0, h1t2, h1sv, h1se, h1sf_all, h1sf, h1app, h1u⟩ :=
          sproutStep hM (u := nextFresh) hnotNode (by simpa using ha)
        -- Rotate `(b :: nextFresh :: (rest ++ done))` left by 2 to get `rest ++ (done ++ [b, nextFresh])`!
        have hrot_eq : (b :: nextFresh :: (rest ++ done)).rotate 2 = rest ++ (done ++ [b, nextFresh]) := by
          simp [List.rotate_cons_succ, List.append_assoc]
        have h1app_rot : M1.AppearsAround f1 (rest ++ (done ++ [b, nextFresh])) := by
          rw [← hrot_eq]
          exact NodeMap.appearsAround_rotate h1v.1 2 h1app
        let done' := done ++ [b, nextFresh]
        have hdone'_lt : ∀ x ∈ done', x < nextFresh + 1 := by
          intro x hx; simp only [done', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hx | rfl | rfl
          · have := hdone_lt x hx; wr_omega
          · wr_omega
          · wr_omega
        have hdone'_nd : done'.Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd_d, ?_, ?_⟩
          · simp; wr_omega
          · intro x hx y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact fun h => hdisj_td y List.mem_cons_self (h ▸ hx)
            · intro h; have := hdone_lt x hx; wr_omega
        have hdisj' : ∀ x ∈ rest, x ∉ done' := by
          intro x hxr hxd
          simp only [done', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxd
          rcases hxd with hxd | rfl | rfl
          · exact hdisj_td x (List.mem_cons_of_mem _ hxr) hxd
          · exact hnd_t.1 hxr
          · have := htodo_lt x (List.mem_cons_of_mem _ hxr); wr_omega
        have hodd_done' : ∀ (k : ℕ) (hk : k < done'.length), k % 2 = 1 → freshBase ≤ done'[k]'hk := by
          intro k hk hodd
          obtain ⟨m, hm⟩ := heven_done
          by_cases hkd : k < done.length
          · rw [List.getElem_append_left hkd]; exact hodd_done k hkd hodd
          · rw [List.getElem_append_right (by wr_omega)]
            have hk_sub : k - done.length < 2 := by simp [done'] at hk; wr_omega
            have hk_eq : k - done.length = 1 := by wr_omega
            simp [hk_eq, hbase_le]
        have heven_done' : Even done'.length := by
          obtain ⟨m, hm⟩ := heven_done
          exact ⟨m + 1, by simp [done']; wr_omega⟩
        have hM1_lt : ∀ v, M1.IsNode v → v < nextFresh + 1 := by
          intro v hv
          rcases (h1N v).mp hv with h | rfl
          · have := hM_lt v h; wr_omega
          · wr_omega
        have hsf_f1 : M1.SameFace f1 (e1 (e0 f_B)) := h1sf.trans ((h1sf_all _ _).mpr hsf_f)
        obtain ⟨M_sp, emb, f_B', ω, FreshRest, hspv, hspχ, hFR_ge, hspN, hspl, hspt0, hspt2, hspsv,
          hspse, hspsf, hωlen, hωnd, hωset, hωodd, hωapp, hspsf_f, hspu⟩ :=
          ih done' (nextFresh + 1) (fun x hx => htodo_lt x (List.mem_cons_of_mem _ hx))
            hdone'_lt (by wr_omega) hnd_t.2 hdone'_nd hdisj' hodd_done' heven_done'
            M1 h1v (by rw [h1χ, hMχ]) (e0.trans e1) f1 hM1_lt
            (fun z => by simp [h1l, hl])
            (fun z => by simp [h1t0, ht0])
            (fun z => by simp [h1t2, ht2])
            (fun a b => by simp [h1sv, hsv])
            (fun a b => by simp [h1se, hse])
            (fun a b => by simp [h1sf_all, hsf])
            hsf_f1 h1app_rot
            (fun z hz => by
              have hz_f : ¬ M.SameFace f_cur (e0 z) := fun h => hz ((hsf f_B z).mp (hsf_f.symm.trans h))
              have hu1 := h1u (e0 z) hz_f
              have hu0 := hunt z hz
              exact ⟨by simp [hu1.1, hu0.1], by simp [hu1.2.1, hu0.2.1],
                fun ω' hω' => hu1.2.2 ω' (hu0.2.2 ω' hω')⟩)
        refine ⟨M_sp, emb, f_B', ω, insert nextFresh FreshRest, hspv, hspχ,
          fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact le_refl _
            · exact le_trans (by wr_omega) (hFR_ge u hu'),
          fun v => by
            rw [hspN, h1N, Finset.mem_insert]
            tauto,
          hspl, hspt0, hspt2, hspsv, hspse, hspsf,
          by simp only [done', List.length_append, List.length_cons, List.length_nil] at hωlen ⊢; wr_omega,
          hωnd,
          by
            rw [hωset]
            ext v; simp [done']
            tauto,
          fun k hk hodd => by
            rcases hωodd k hk hodd with h1 | h2
            · exact Or.inl (Finset.mem_insert_of_mem h1)
            · exact Or.inr h2,
          hωapp, hspsf_f, hspu⟩
    have hB_lt : ∀ x ∈ B_list, x < freshBase := by
      intro x hx
      apply hfresh
      obtain ⟨r, _, pos, _, _, hlb⟩ := happ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨M_D.faceStep^[pos ⟨i, hi⟩] r, hlb ⟨i, hi⟩⟩
    obtain ⟨M_sp, emb, f_B', ω, Fresh, hspv, hspχ, hFr_ge, hspN, hspl, hspt0, hspt2, hspsv,
      hspse, hspsf, hωlen, hωnd, hωset, hωodd, hωapp, hsf_f, hspu⟩ :=
      hind B_list [] freshBase hB_lt (fun _ h => by simp at h) le_rfl hB_nd List.nodup_nil
        (fun _ _ h => by simp at h) (fun _ hk => by simp at hk) ⟨0, rfl⟩
        M_D hMD hχ (Function.Embedding.refl _) f_B hfresh
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
        (fun _ _ => Iff.rfl) (M_D.toMap.sameFace_refl _) (by simpa using happ)
        (fun _ _ => ⟨rfl, rfl, fun _ h => h⟩)
    have hω_len_eq : ω.length = 2 * B_list.length := by simpa using hωlen
    have hω_set_eq : ω.toFinset = B_list.toFinset ∪ Fresh := by
      rw [hωset]; simp
    have hmem_Fresh_of_ge : ∀ x ∈ ω, freshBase ≤ x → x ∈ Fresh := by
      intro x hx hge
      have hx_set : x ∈ B_list.toFinset ∪ Fresh := hω_set_eq ▸ List.mem_toFinset.mpr hx
      rcases Finset.mem_union.mp hx_set with hxB | hxF
      · exfalso; have := hB_lt x (List.mem_toFinset.mp hxB); wr_omega
      · exact hxF
    refine ⟨M_sp, emb, f_B', ω, Fresh, hspv, hspχ, hFr_ge, hspN, hspl, hspt0, hspt2, hspsv, hspse,
      by wr_omega, hωnd, hω_set_eq, fun i => ?_, hωapp, hsf_f, fun z hz => ?_⟩
    · by_cases hi_odd : i.1 % 2 = 1
      · left
        rcases hωodd i.1 i.2 hi_odd with h1 | h2
        · exact h1
        · exact hmem_Fresh_of_ge _ (List.getElem_mem i.2) h2
      · right
        have hmod_odd : ((i.1 + 1) % ω.length) % 2 = 1 := by
          have hlt_len : i.1 + 1 < ω.length := by wr_omega
          rw [Nat.mod_eq_of_lt hlt_len]; wr_omega
        rcases hωodd ((i.1 + 1) % ω.length) (Nat.mod_lt _ (by wr_omega)) hmod_odd with h1 | h2
        · exact h1
        · exact hmem_Fresh_of_ge _ (List.getElem_mem _) h2
    · obtain ⟨h1, h2, h3⟩ := hspu z hz
      exact ⟨h1, h2, fun w => hspsf z w, h3, fun h => hz ((hspsf f_B z).mp (hsf_f.symm.trans h))⟩

/-! ## Section 2: Minimal spanning tree of `S[Z \ D]` and forest leaves -/

/-- Simple graph on `ℕ` whose edges are a finite set `E : Finset (Sym2 ℕ)` of non-loop edges. -/
private def edgeSetGraph (E : Finset (Sym2 ℕ)) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ ⟨hne, hm⟩ => ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Every connected finite simple graph `S` on a nonempty `V : Finset ℕ` has a spanning tree
edge set `E : Finset (Sym2 ℕ)`: every edge of `E` is an `S`-edge inside `V`, `(edgeSetGraph E)[V]`
is connected, and every `e = s(u, v) ∈ E` is a bridge of `edgeSetGraph E`. -/
private theorem exists_spanningTree_on_finset (S : SimpleGraph ℕ) (V : Finset ℕ)
    (hconn : (S.induce (V : Set ℕ)).Connected) :
    ∃ E : Finset (Sym2 ℕ),
      (∀ u v, s(u, v) ∈ E → u ∈ V ∧ v ∈ V ∧ S.Adj u v) ∧
      ((edgeSetGraph E).induce (V : Set ℕ)).Connected ∧
      (∀ u v, s(u, v) ∈ E → ¬ (edgeSetGraph (E.erase s(u, v))).Reachable u v) := by
  classical
  let allE : Finset (Sym2 ℕ) :=
    ((V ×ˢ V).filter fun p => S.Adj p.1 p.2).image fun p => s(p.1, p.2)
  have hallE_iff : ∀ u v, s(u, v) ∈ allE ↔ u ∈ V ∧ v ∈ V ∧ S.Adj u v := by
    intro u v
    simp only [allE, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, hb, hab⟩
      · exact ⟨hb, ha, hab.symm⟩
    · rintro ⟨hu, hv, huv⟩
      exact ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩
  let good (E : Finset (Sym2 ℕ)) : Prop :=
    E ⊆ allE ∧ ((edgeSetGraph E).induce (V : Set ℕ)).Connected
  have hallE_good : good allE := by
    refine ⟨Finset.Subset.rfl, ?_⟩
    have : Nonempty (V : Set ℕ) := hconn.nonempty
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := hconn.preconnected a b
    let emb : S.induce (V : Set ℕ) →g (edgeSetGraph allE).induce (V : Set ℕ) :=
      ⟨id, fun {x y} hxy => ⟨Subtype.coe_ne_coe.mpr hxy.ne, (hallE_iff x.1 y.1).mpr ⟨x.2, y.2, hxy⟩⟩⟩
    exact ⟨w.map emb⟩
  let cands : Finset (Finset (Sym2 ℕ)) := allE.powerset.filter fun E => good E
  have hcands_ne : cands.Nonempty :=
    ⟨allE, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hallE_good⟩⟩
  obtain ⟨E, hE_mem, hE_min⟩ := cands.exists_min_image Finset.card hcands_ne
  obtain ⟨hE_pow, hE_sub, hE_conn⟩ := Finset.mem_filter.mp hE_mem
  have hE_valid : ∀ u v, s(u, v) ∈ E → u ∈ V ∧ v ∈ V ∧ S.Adj u v := fun u v huv =>
    (hallE_iff u v).mp (hE_sub huv)
  refine ⟨E, hE_valid, hE_conn, fun u v huv hreach => ?_⟩
  -- If `u` and `v` are still reachable in `E' = E.erase s(u, v)`, then `E'` is still connected on `V`,
  -- contradicting minimality of `E.card`!
  let E' := E.erase s(u, v)
  have hE'_conn : ((edgeSetGraph E').induce (V : Set ℕ)).Connected := by
    have : Nonempty (V : Set ℕ) := hE_conn.nonempty
    obtain ⟨huV, hvV, _⟩ := hE_valid u v huv
    obtain ⟨w_uv⟩ := hreach
    have hw_uv_inV : ∀ {a b : ℕ} (p : (edgeSetGraph E').Walk a b), a ∈ V →
        ∀ x ∈ p.support, x ∈ V := by
      intro a b p ha
      induction p with
      | nil => intro x hx; simp at hx; exact hx ▸ ha
      | @cons p1 p2 _ h12 rest ih =>
        intro x hx
        have hp2 : p2 ∈ V := (hE_valid p1 p2 (Finset.mem_of_mem_erase h12.2)).2.1
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ha
        · exact ih hp2 x hx
    have hlift_V : ∀ {a b : ℕ} (p : (edgeSetGraph E').Walk a b) (ha : a ∈ V) (hb : b ∈ V),
        ((edgeSetGraph E').induce (V : Set ℕ)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
      | @cons p1 p2 p3 h12 rest ih =>
        intro ha hb
        have hp2 : p2 ∈ V := (hE_valid p1 p2 (Finset.mem_of_mem_erase h12.2)).2.1
        exact (show ((edgeSetGraph E').induce (V : Set ℕ)).Adj ⟨p1, ha⟩ ⟨p2, hp2⟩ from h12).reachable.trans
          (ih hp2 hb)
    have hr_uv : ((edgeSetGraph E').induce (V : Set ℕ)).Reachable ⟨u, huV⟩ ⟨v, hvV⟩ :=
      hlift_V w_uv huV hvV
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := hE_conn.preconnected a b
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy rest ih =>
      by_cases heq : s(x.1, y.1) = s(u, v)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have h1 : x = ⟨u, huV⟩ := Subtype.ext hx
          have h2 : y = ⟨v, hvV⟩ := Subtype.ext hy
          exact (h1 ▸ h2 ▸ hr_uv).trans ih
        · have h1 : x = ⟨v, hvV⟩ := Subtype.ext hx
          have h2 : y = ⟨u, huV⟩ := Subtype.ext hy
          exact (h1 ▸ h2 ▸ hr_uv.symm).trans ih
      · have hstep : ((edgeSetGraph E').induce (V : Set ℕ)).Adj x y :=
          ⟨hxy.1, Finset.mem_erase.mpr ⟨heq, hxy.2⟩⟩
        exact hstep.reachable.trans ih
  have hE'_mem : E' ∈ cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hE_sub),
      (Finset.erase_subset _ _).trans hE_sub, hE'_conn⟩
  have hle := hE_min E' hE'_mem
  have hlt : E'.card < E.card := Finset.card_erase_lt_of_mem huv
  wr_omega

/-- Every nonempty acyclic subset `E' ⊆ E_tree` (where every edge of `E_tree` is a bridge and has
endpoints in `insert b₀ V`) has a vertex `v ∈ V` incident to a unique edge `e ∈ E'`. -/
private theorem exists_leaf_of_forest {V : Finset ℕ} {b₀ : ℕ} (_hb₀ : b₀ ∉ V)
    {E_tree E' : Finset (Sym2 ℕ)} (hsub : E' ⊆ E_tree) (hne : E'.Nonempty)
    (hvalid : ∀ u v, s(u, v) ∈ E_tree → u ≠ v ∧ u ∈ insert b₀ V ∧ v ∈ insert b₀ V)
    (hbridge : ∀ u v, s(u, v) ∈ E_tree → ¬ (edgeSetGraph (E_tree.erase s(u, v))).Reachable u v) :
    ∃ v ∈ V, ∃ w ∈ insert b₀ V,
      s(v, w) ∈ E' ∧ ∀ z, s(v, z) ∈ E' → z = w := by
  classical
  -- Consider all simple paths in `edgeSetGraph E'` of length `≥ 1`; pick one of maximum length.
  let hasPathOfLen (k : ℕ) : Prop :=
    ∃ (a b : ℕ) (p : (edgeSetGraph E').Walk a b), p.IsPath ∧ p.length = k
  have hex1 : hasPathOfLen 1 := by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u v =>
      have hne_uv : u ≠ v := (hvalid u v (hsub he)).1
      refine ⟨u, v, SimpleGraph.Walk.cons ⟨hne_uv, he⟩ SimpleGraph.Walk.nil, ?_, rfl⟩
      exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne_uv])
  have hbound : ∀ k, hasPathOfLen k → k ≤ (insert b₀ V).card := by
    rintro k ⟨a, b, p, hp, rfl⟩
    cases p with
    | nil => simp
    | @cons _ v' _ huv rest =>
      have hsub_supp : (SimpleGraph.Walk.cons huv rest).support.toFinset ⊆ insert b₀ V := by
        intro x hx
        rw [List.mem_toFinset] at hx
        have hall : ∀ {s t : ℕ} (q : (edgeSetGraph E').Walk s t),
            s ∈ insert b₀ V → ∀ y ∈ q.support, y ∈ insert b₀ V := by
          intro s t q
          induction q with
          | nil => intro hs y hy; simp at hy; exact hy ▸ hs
          | @cons s1 s2 _ h12 r ih =>
            intro hs y hy
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact hs
            · exact ih (hvalid s1 s2 (hsub h12.2)).2.2 y hy
        exact hall (SimpleGraph.Walk.cons huv rest) (hvalid a v' (hsub huv.2)).2.1 x hx
      have hlen : (SimpleGraph.Walk.cons huv rest).support.length =
          (SimpleGraph.Walk.cons huv rest).length + 1 := SimpleGraph.Walk.length_support _
      have hnd := hp.support_nodup
      have hcard : (SimpleGraph.Walk.cons huv rest).support.toFinset.card =
          (SimpleGraph.Walk.cons huv rest).support.length := List.toFinset_card_of_nodup hnd
      have hle := Finset.card_le_card hsub_supp
      wr_omega
  -- Pick maximum `k` with `hasPathOfLen k`.
  let lens : Finset ℕ := (Finset.range ((insert b₀ V).card + 1)).filter hasPathOfLen
  have hlens_ne : lens.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound 1 hex1; wr_omega), hex1⟩⟩
  let k_max := lens.max' hlens_ne
  have hk_max_mem : k_max ∈ lens := Finset.max'_mem lens hlens_ne
  have hk_max_ge1 : 1 ≤ k_max := Finset.le_max' lens 1 (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hbound 1 hex1; wr_omega), hex1⟩)
  have hno_longer : ∀ k, k_max < k → ¬ hasPathOfLen k := fun k hgt hk => by
    have hmem : k ∈ lens := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound k hk; wr_omega), hk⟩
    have := Finset.le_max' lens k hmem
    wr_omega
  obtain ⟨a, b, p, hp, hplen⟩ := (Finset.mem_filter.mp hk_max_mem).2
  -- Helper: the start vertex `u` of ANY maximum-length simple path `q : Walk u v` (`q.length = k_max ≥ 1`)
  -- has degree 1 in `E'`!
  have hstart_leaf : ∀ {u v : ℕ} (q : (edgeSetGraph E').Walk u v),
      q.IsPath → q.length = k_max →
      ∃ w ∈ insert b₀ V, s(u, w) ∈ E' ∧ ∀ z, s(u, z) ∈ E' → z = w := by
    intro u v q hq hqlen
    cases q with
    | nil => simp at hqlen; wr_omega
    | @cons _ u2 _ h12 rest =>
      refine ⟨u2, (hvalid u u2 (hsub h12.2)).2.2, h12.2, fun z huz => ?_⟩
      have hne_uz : u ≠ z := (hvalid u z (hsub huz)).1
      by_contra hzw
      by_cases hz_mem : z ∈ (SimpleGraph.Walk.cons h12 rest).support
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz_mem
        rcases hz_mem with rfl | hz_rest
        · exact hne_uz rfl
        · have hu_not_rest : u ∉ rest.support := by
            have hnd := hq.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1
          let pref := rest.takeUntil z hz_rest
          have hu_not_pref : u ∉ pref.support := fun h =>
            hu_not_rest (SimpleGraph.Walk.support_takeUntil_subset_support rest hz_rest h)
          have hlift : ∀ {s t : ℕ} (r : (edgeSetGraph E').Walk s t),
              u ∉ r.support → (edgeSetGraph (E_tree.erase s(u, z))).Reachable s t := by
            intro s t r
            induction r with
            | nil => intro _; exact SimpleGraph.Reachable.refl _
            | @cons s1 s2 _ hs12 r' ihr =>
              intro hnot
              rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnot
              have hne_e : s(s1, s2) ≠ s(u, z) := by
                intro heq; rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
                · exact hnot.1 rfl
                · exact hnot.2 (SimpleGraph.Walk.start_mem_support r')
              have hstep : (edgeSetGraph (E_tree.erase s(u, z))).Adj s1 s2 :=
                ⟨hs12.1, Finset.mem_erase.mpr ⟨hne_e, hsub hs12.2⟩⟩
              exact hstep.reachable.trans (ihr hnot.2)
          have hne_12 : s(u, u2) ≠ s(u, z) := by
            intro heq; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact hzw h.symm
            · exact hne_uz h
          have hstep1 : (edgeSetGraph (E_tree.erase s(u, z))).Adj u u2 :=
            ⟨h12.1, Finset.mem_erase.mpr ⟨hne_12, hsub h12.2⟩⟩
          exact hbridge u z (hsub huz) (hstep1.reachable.trans (hlift pref hu_not_pref))
      · have hzu_adj : (edgeSetGraph E').Adj z u := ⟨hne_uz.symm, by rwa [Sym2.eq_swap]⟩
        let q' : (edgeSetGraph E').Walk z v :=
          SimpleGraph.Walk.cons hzu_adj (SimpleGraph.Walk.cons h12 rest)
        have hq'_path : q'.IsPath := SimpleGraph.Walk.IsPath.cons hq hz_mem
        exact hno_longer (k_max + 1) (by wr_omega) ⟨z, v, q', hq'_path, by
          show (SimpleGraph.Walk.cons hzu_adj (SimpleGraph.Walk.cons h12 rest)).length = k_max + 1
          rw [SimpleGraph.Walk.length_cons, hqlen]⟩
  have hab_ne : a ≠ b := by
    intro heq; subst heq
    cases p with
    | nil => simp at hplen; wr_omega
    | cons _ rest =>
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (SimpleGraph.Walk.end_mem_support rest)
  have ha_in : a ∈ insert b₀ V := by
    cases p with
    | nil => simp at hplen; wr_omega
    | cons h12 _ => exact (hvalid _ _ (hsub h12.2)).2.1
  have hb_in : b ∈ insert b₀ V := by
    have hpr_len : p.reverse.length = k_max := by simp [hplen]
    cases hpr : p.reverse with
    | nil => rw [hpr] at hpr_len; simp at hpr_len; wr_omega
    | cons h12 _ => exact (hvalid _ _ (hsub h12.2)).2.1
  by_cases ha : a = b₀
  · have hbV : b ∈ V := by
      rcases Finset.mem_insert.mp hb_in with h | h
      · exact absurd (ha.trans h.symm) hab_ne
      · exact h
    obtain ⟨w, hw, hbw, huniq⟩ := hstart_leaf p.reverse hp.reverse (by simp [hplen])
    exact ⟨b, hbV, w, hw, hbw, huniq⟩
  · have haV : a ∈ V := (Finset.mem_insert.mp ha_in).resolve_left ha
    obtain ⟨w, hw, haw, huniq⟩ := hstart_leaf p hp hplen
    exact ⟨a, haV, w, hw, haw, huniq⟩

/-! ## Section 3: Peeling `ED`, deleting non-anchor spokes, and pruning `T ∪ {s₀}` -/

/-- Local `NodeMap` wrapper around `Map.deleteEdge`. -/
private noncomputable abbrev nmDeleteEdge (M : NodeMap) (x : Fin M.F) : NodeMap where
  toMap := M.toMap.deleteEdge x
  lab z := M.lab (M.toMap.deleteEdgeEquiv x z).1

private theorem nmDeleteEdge_isValid {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (hcl : (M.toMap.deleteEdge x).IsClosed) : (nmDeleteEdge M x).IsValid := by
  refine ⟨hcl, fun z => ⟨?_, ?_⟩, fun a b v ha hb => ?_⟩
  · change M.lab (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t1 z)).1 =
      M.lab (M.toMap.deleteEdgeEquiv x z).1
    have hsv : M.SameVertex (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t1 z)).1
        (M.toMap.deleteEdgeEquiv x z).1 :=
      (Map.deleteEdge_sameVertex_iff hM.1 x _ _).mp ((M.toMap.deleteEdge x).sameVertex_t1 z).symm
    exact hM.lab_eq_of_sameVertex hsv
  · change M.lab (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t2 z)).1 =
      M.lab (M.toMap.deleteEdgeEquiv x z).1
    rw [Map.deleteEdgeEquiv_t2]
    exact (hM.2.1 _).2
  · exact (Map.deleteEdge_sameVertex_iff hM.1 x a b).mpr (hM.2.2 _ _ v ha hb)

/-- Helper: a simple-shadow sphere `NodeMap` on a finite edge set `E : Finset (Sym2 ℕ)`. -/
private structure SimpleEdgeMap (E : Finset (Sym2 ℕ)) where
  M : NodeMap
  hvalid : M.IsValid
  hχ : M.eulerChar = 2
  hflag_edge : ∀ z : Fin M.F, ∃ u v, M.lab z = some u ∧ M.lab (M.t0 z) = some v ∧ u ≠ v ∧ s(u, v) ∈ E
  hedge_real : ∀ u v, s(u, v) ∈ E → ∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v
  huniq : ∀ z₁ z₂ : Fin M.F, ∀ u v,
    M.lab z₁ = some u → M.lab (M.t0 z₁) = some v →
    ((M.lab z₂ = some u ∧ M.lab (M.t0 z₂) = some v) ∨
     (M.lab z₂ = some v ∧ M.lab (M.t0 z₂) = some u)) →
    M.SameEdge z₁ z₂

/-- Transport a `SimpleEdgeMap` along an equality of edge sets while keeping `M` definitionally identical. -/
private def SimpleEdgeMap.cast {E₁ E₂ : Finset (Sym2 ℕ)} (h : E₁ = E₂) (SM : SimpleEdgeMap E₁) :
    SimpleEdgeMap E₂ where
  M := SM.M
  hvalid := SM.hvalid
  hχ := SM.hχ
  hflag_edge := h ▸ SM.hflag_edge
  hedge_real := h ▸ SM.hedge_real
  huniq := SM.huniq

/-- Deleting an edge `s(u, v) ∈ E` from `SM : SimpleEdgeMap E` preserves `SimpleEdgeMap (E.erase s(u, v))`
whenever `M.deleteEdge x` is closed with `eulerChar = 2`. -/
private noncomputable def SimpleEdgeMap.del {E : Finset (Sym2 ℕ)} (SM : SimpleEdgeMap E)
    {u v : ℕ} {x : Fin SM.M.F} (hx1 : SM.M.lab x = some u) (hx2 : SM.M.lab (SM.M.t0 x) = some v)
    (hcl : (SM.M.toMap.deleteEdge x).IsClosed) (hχ' : (SM.M.toMap.deleteEdge x).eulerChar = 2) :
    SimpleEdgeMap (E.erase s(u, v)) where
  M := nmDeleteEdge SM.M x
  hvalid := nmDeleteEdge_isValid SM.hvalid x hcl
  hχ := hχ'
  hflag_edge z := by
    let w := (SM.M.toMap.deleteEdgeEquiv x z).1
    have hw_ne : ¬ SM.M.SameEdge x w := (SM.M.toMap.deleteEdgeEquiv x z).2
    obtain ⟨a, b, ha, hb, hne, hab⟩ := SM.hflag_edge w
    refine ⟨a, b, ha, ?_, hne, Finset.mem_erase.mpr ⟨?_, hab⟩⟩
    · change SM.M.lab (SM.M.toMap.deleteEdgeEquiv x ((SM.M.toMap.deleteEdge x).t0 z)).1 = some b
      rw [Map.deleteEdgeEquiv_t0]; exact hb
    · intro heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw_ne (SM.huniq x w a b hx1 hx2 (Or.inl ⟨ha, hb⟩))
      · exact hw_ne (SM.huniq x w b a hx1 hx2 (Or.inr ⟨ha, hb⟩))
  hedge_real a b hab := by
    obtain ⟨hne_e, habE⟩ := Finset.mem_erase.mp hab
    obtain ⟨w, hw1, hw2⟩ := SM.hedge_real a b habE
    have hnot : ¬ SM.M.SameEdge x w := by
      intro hse
      rcases (Map.sameEdge_iff SM.hvalid.1).mp hse with rfl | rfl | rfl | rfl
      · rw [hx1] at hw1; rw [hx2] at hw2
        exact hne_e (by rw [Option.some.inj hw1, Option.some.inj hw2])
      · rw [hx2] at hw1; rw [SM.hvalid.1.t0_t0, hx1] at hw2
        exact hne_e (by rw [Option.some.inj hw1, Option.some.inj hw2, Sym2.eq_swap])
      · rw [(SM.hvalid.2.1 x).2, hx1] at hw1
        rw [SM.hvalid.1.t0_t2, (SM.hvalid.2.1 (SM.M.t0 x)).2, hx2] at hw2
        exact hne_e (by rw [Option.some.inj hw1, Option.some.inj hw2])
      · rw [SM.hvalid.1.t0_t2, (SM.hvalid.2.1 (SM.M.t0 x)).2, hx2] at hw1
        rw [SM.hvalid.1.t0_t0, (SM.hvalid.2.1 x).2, hx1] at hw2
        exact hne_e (by rw [Option.some.inj hw1, Option.some.inj hw2, Sym2.eq_swap])
    let z := (SM.M.toMap.deleteEdgeEquiv x).symm ⟨w, hnot⟩
    refine ⟨z, ?_, ?_⟩
    · change SM.M.lab (SM.M.toMap.deleteEdgeEquiv x z).1 = some a
      simp [z, hw1]
    · change SM.M.lab (SM.M.toMap.deleteEdgeEquiv x ((SM.M.toMap.deleteEdge x).t0 z)).1 = some b
      rw [Map.deleteEdgeEquiv_t0]; simp [z, hw2]
  huniq z₁ z₂ a b h1a h1b h2 := by
    have h1b' : SM.M.lab (SM.M.t0 (SM.M.toMap.deleteEdgeEquiv x z₁).1) = some b := by
      simpa [nmDeleteEdge, Map.deleteEdgeEquiv_t0] using h1b
    have h2' : (SM.M.lab (SM.M.toMap.deleteEdgeEquiv x z₂).1 = some a ∧
        SM.M.lab (SM.M.t0 (SM.M.toMap.deleteEdgeEquiv x z₂).1) = some b) ∨
        (SM.M.lab (SM.M.toMap.deleteEdgeEquiv x z₂).1 = some b ∧
        SM.M.lab (SM.M.t0 (SM.M.toMap.deleteEdgeEquiv x z₂).1) = some a) := by
      simpa [nmDeleteEdge, Map.deleteEdgeEquiv_t0] using h2
    exact (Map.deleteEdge_sameEdge_iff SM.hvalid.1 x z₁ z₂).mpr
      (SM.huniq _ _ a b h1a h1b' h2')

/-- Helper: in a `SimpleEdgeMap E`, every walk in `edgeSetGraph (E.erase s(u, v))` lifts to
`Relation.EqvGen (SM.M.toMap.stepAvoidEdge x)` between flags at the endpoints. -/
private theorem SimpleEdgeMap.lift_walk_avoidEdge {E : Finset (Sym2 ℕ)} (SM : SimpleEdgeMap E)
    {u v : ℕ} {x : Fin SM.M.F} (hx1 : SM.M.lab x = some u) (hx2 : SM.M.lab (SM.M.t0 x) = some v)
    {a b : ℕ} (w : (edgeSetGraph (E.erase s(u, v))).Walk a b)
    {fa fb : Fin SM.M.F} (hfa : SM.M.lab fa = some a) (hfb : SM.M.lab fb = some b) :
    Relation.EqvGen (SM.M.toMap.stepAvoidEdge x) fa fb := by
  induction w generalizing fa with
  | nil => exact Map.stepAvoidEdge_of_sameVertex (SM.hvalid.2.2 fa fb _ hfa hfb)
  | @cons p1 p2 p3 h12 rest ih =>
    obtain ⟨hne_e, h12E⟩ := Finset.mem_erase.mp h12.2
    obtain ⟨e, he1, he2⟩ := SM.hedge_real p1 p2 h12E
    have hne_se : ¬ SM.M.SameEdge x e := by
      intro hse
      rcases (Map.sameEdge_iff SM.hvalid.1).mp hse with rfl | rfl | rfl | rfl
      · rw [hx1] at he1; rw [hx2] at he2
        exact hne_e (by rw [Option.some.inj he1, Option.some.inj he2])
      · rw [hx2] at he1; rw [SM.hvalid.1.t0_t0, hx1] at he2
        exact hne_e (by rw [Option.some.inj he1, Option.some.inj he2, Sym2.eq_swap])
      · rw [(SM.hvalid.2.1 x).2, hx1] at he1
        rw [SM.hvalid.1.t0_t2, (SM.hvalid.2.1 (SM.M.t0 x)).2, hx2] at he2
        exact hne_e (by rw [Option.some.inj he1, Option.some.inj he2])
      · rw [SM.hvalid.1.t0_t2, (SM.hvalid.2.1 (SM.M.t0 x)).2, hx2] at he1
        rw [SM.hvalid.1.t0_t0, (SM.hvalid.2.1 x).2, hx1] at he2
        exact hne_e (by rw [Option.some.inj he1, Option.some.inj he2, Sym2.eq_swap])
    have hstep1 : Relation.EqvGen (SM.M.toMap.stepAvoidEdge x) fa e :=
      Map.stepAvoidEdge_of_sameVertex (SM.hvalid.2.2 fa e p1 hfa he1)
    have hstep2 : Relation.EqvGen (SM.M.toMap.stepAvoidEdge x) e (SM.M.t0 e) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hne_se⟩)
    exact Relation.EqvGen.trans _ e _ hstep1
      (Relation.EqvGen.trans _ (SM.M.t0 e) _ hstep2 (ih he2 hfb))

/-- Helper: in a `SimpleEdgeMap E`, `Nat.card (Quot SM.M.eStep) = E.card`. -/
private theorem SimpleEdgeMap.card_eStep_ge_two {E : Finset (Sym2 ℕ)} (SM : SimpleEdgeMap E)
    (hE2 : 2 ≤ E.card) : 2 ≤ Nat.card (Quot SM.M.toMap.eStep) := by
  obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp (by wr_omega : 1 < E.card)
  induction e1 using Sym2.ind with | _ a1 b1 =>
  induction e2 using Sym2.ind with | _ a2 b2 =>
  obtain ⟨z1, h1a, h1b⟩ := SM.hedge_real a1 b1 he1
  obtain ⟨z2, h2a, h2b⟩ := SM.hedge_real a2 b2 he2
  have hne_q : Quot.mk SM.M.toMap.eStep z1 ≠ Quot.mk SM.M.toMap.eStep z2 := by
    intro hse
    rcases (Map.sameEdge_iff SM.hvalid.1).mp hse with rfl | rfl | rfl | rfl
    · rw [h1a] at h2a; rw [h1b] at h2b
      exact hne (by rw [Option.some.inj h2a, Option.some.inj h2b])
    · rw [h1b] at h2a; rw [SM.hvalid.1.t0_t0, h1a] at h2b
      exact hne (by rw [Option.some.inj h2a, Option.some.inj h2b, Sym2.eq_swap])
    · rw [(SM.hvalid.2.1 z1).2, h1a] at h2a
      rw [SM.hvalid.1.t0_t2, (SM.hvalid.2.1 (SM.M.t0 z1)).2, h1b] at h2b
      exact hne (by rw [Option.some.inj h2a, Option.some.inj h2b])
    · rw [SM.hvalid.1.t0_t2, (SM.hvalid.2.1 (SM.M.t0 z1)).2, h1b] at h2a
      rw [SM.hvalid.1.t0_t0, (SM.hvalid.2.1 z1).2, h1a] at h2b
      exact hne (by rw [Option.some.inj h2a, Option.some.inj h2b, Sym2.eq_swap])
  by_contra hlt
  have hsub : Subsingleton (Quot SM.M.toMap.eStep) := Finite.card_le_one_iff_subsingleton.mp (by wr_omega)
  exact hne_q (Subsingleton.elim _ _)

/-- Helper: deleting an edge `x` whose endpoints are NOT both in `D` leaves every `D`-face `f_T`
(every flag of `f_T` labeled in `D`) completely untouched (`faceStep`, `faceLength`, `AppearsAround`),
provided `M.deleteEdge x` is closed. -/
private theorem deleteEdge_preserves_D_face {M : NodeMap} (hM : M.IsValid) {D : Finset ℕ}
    {x f_T : Fin M.F}
    (hx_notD : (∀ u ∈ D, M.lab x ≠ some u) ∨ (∀ u ∈ D, M.lab (M.t0 x) ≠ some u))
    (hfT_inD : ∀ w : Fin M.F, M.SameFace f_T w → ∃ u ∈ D, M.lab w = some u)
    (hcl : (M.toMap.deleteEdge x).IsClosed) :
    ∃ (hfT_surv : ¬ M.SameEdge x f_T),
      let M' := nmDeleteEdge M x
      let f_T' : Fin M'.F := (M.toMap.deleteEdgeEquiv x).symm ⟨f_T, hfT_surv⟩
      (∀ w : Fin M.F, M.SameFace f_T w → ¬ M.SameEdge x w) ∧
      (∀ n : ℕ, (M.toMap.deleteEdgeEquiv x (M'.faceStep^[n] f_T')).1 = M.faceStep^[n] f_T) ∧
      M'.faceLength f_T' = M.faceLength f_T ∧
      (∀ ω : List ℕ, M.AppearsAround f_T ω → M'.AppearsAround f_T' ω) ∧
      (¬ M.SameFace x f_T ∧ ¬ M.SameFace (M.t2 x) f_T) := by
  have hnot_sf_x : ¬ M.SameFace x f_T := by
    intro hsf
    rcases hx_notD with hx1 | hx2
    · obtain ⟨u, huD, hlu⟩ := hfT_inD x hsf.symm
      exact hx1 u huD hlu
    · obtain ⟨u, huD, hlu⟩ := hfT_inD (M.t0 x) (hsf.symm.trans (M.toMap.sameFace_t0 x))
      exact hx2 u huD hlu
  have hnot_sf_t2 : ¬ M.SameFace (M.t2 x) f_T := by
    intro hsf
    rcases hx_notD with hx1 | hx2
    · obtain ⟨u, huD, hlu⟩ := hfT_inD (M.t2 x) hsf.symm
      rw [(hM.2.1 x).2] at hlu
      exact hx1 u huD hlu
    · obtain ⟨u, huD, hlu⟩ := hfT_inD (M.t0 (M.t2 x)) (hsf.symm.trans (M.toMap.sameFace_t0 (M.t2 x)))
      rw [hM.1.t0_t2, (hM.2.1 (M.t0 x)).2] at hlu
      exact hx2 u huD hlu
  have hsurv_all : ∀ w : Fin M.F, M.SameFace f_T w → ¬ M.SameEdge x w := by
    intro w hsf hse
    rcases (Map.sameEdge_iff hM.1).mp hse with rfl | rfl | rfl | rfl
    · exact hnot_sf_x hsf.symm
    · exact hnot_sf_x ((M.toMap.sameFace_t0 x).trans hsf.symm)
    · exact hnot_sf_t2 hsf.symm
    · exact hnot_sf_t2 ((M.toMap.sameFace_t0 (M.t2 x)).trans hsf.symm)
  have hfT_surv : ¬ M.SameEdge x f_T := hsurv_all f_T (M.toMap.sameFace_refl _)
  let M' := nmDeleteEdge M x
  let f_T' : Fin M'.F := (M.toMap.deleteEdgeEquiv x).symm ⟨f_T, hfT_surv⟩
  have hstep_pres : ∀ z : Fin M'.F, M.SameFace f_T (M.toMap.deleteEdgeEquiv x z).1 →
      (M.toMap.deleteEdgeEquiv x (M'.faceStep z)).1 = M.faceStep (M.toMap.deleteEdgeEquiv x z).1 := by
    intro z hsf
    change (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t1 ((M.toMap.deleteEdge x).t0 z))).1 =
      M.t1 (M.t0 (M.toMap.deleteEdgeEquiv x z).1)
    have hnot_t1 : ¬ M.SameEdge x (M.t1 (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t0 z)).1) := by
      rw [Map.deleteEdgeEquiv_t0]
      exact hsurv_all _ (hsf.trans ((M.toMap.sameFace_t0 _).trans (M.toMap.sameFace_t1 _)))
    rw [Map.deleteEdgeEquiv_t1_of_not_sameEdge M.toMap x _ hnot_t1, Map.deleteEdgeEquiv_t0]
  have hiter : ∀ n : ℕ, (M.toMap.deleteEdgeEquiv x (M'.faceStep^[n] f_T')).1 = M.faceStep^[n] f_T := by
    intro n
    induction n with
    | zero => simp [f_T']
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [hstep_pres _ (by rw [ih]; exact M.toMap.sameFace_faceStep_iterate f_T n), ih]
  have hfl : M'.faceLength f_T' = M.faceLength f_T := by
    unfold Map.faceLength
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    constructor
    · intro h
      have := congrArg (fun z => (M.toMap.deleteEdgeEquiv x z).1) h
      rwa [hiter n, show (M.toMap.deleteEdgeEquiv x f_T').1 = f_T by simp [f_T']] at this
    · intro h
      apply (M.toMap.deleteEdgeEquiv x).injective
      apply Subtype.ext
      rw [hiter n, show (M.toMap.deleteEdgeEquiv x f_T').1 = f_T by simp [f_T']]
      exact h
  refine ⟨hfT_surv, hsurv_all, hiter, hfl, fun ω hω => ?_, hnot_sf_x, hnot_sf_t2⟩
  obtain ⟨r, hsfr, pos, hmono, hlt, hlb⟩ := hω
  have hr_surv : ¬ M.SameEdge x r := hsurv_all r hsfr
  let r' : Fin M'.F := (M.toMap.deleteEdgeEquiv x).symm ⟨r, hr_surv⟩
  -- `r` is in `f_T`'s face, so `r'` is in `f_T'`'s face in `M'` (since `f_T`-orbit and `t1`-orbit stay untouched!).
  have hiter_r : ∀ n : ℕ, (M.toMap.deleteEdgeEquiv x (M'.faceStep^[n] r')).1 = M.faceStep^[n] r := by
    intro n
    induction n with
    | zero => simp [r']
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [hstep_pres _ (by rw [ih]; exact hsfr.trans (M.toMap.sameFace_faceStep_iterate r n)), ih]
  have hsf_r' : M'.SameFace f_T' r' := by
    rcases hM.1.sameFace_iff_orbits.mp hsfr with ⟨k, hk⟩ | ⟨k, hk⟩
    · have heq : M'.faceStep^[k] f_T' = r' := by
        apply (M.toMap.deleteEdgeEquiv x).injective; apply Subtype.ext
        rw [hiter k, show (M.toMap.deleteEdgeEquiv x r').1 = r by simp [r']]; exact hk
      exact heq ▸ M'.toMap.sameFace_faceStep_iterate f_T' k
    · have ht0_eq : (M.toMap.deleteEdgeEquiv x (M'.t0 f_T')).1 = M.t0 f_T := by
        rw [Map.deleteEdgeEquiv_t0]; simp [f_T']
      have hiter_t0 : ∀ n, (M.toMap.deleteEdgeEquiv x (M'.faceStep^[n] (M'.t0 f_T'))).1 =
          M.faceStep^[n] (M.t0 f_T) := by
        intro n
        induction n with
        | zero => exact ht0_eq
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          rw [hstep_pres _ (by rw [ih]; exact (M.toMap.sameFace_t0 f_T).trans (M.toMap.sameFace_faceStep_iterate _ n)), ih]
      have heq : M'.faceStep^[k] (M'.t0 f_T') = r' := by
        apply (M.toMap.deleteEdgeEquiv x).injective; apply Subtype.ext
        rw [hiter_t0 k, show (M.toMap.deleteEdgeEquiv x r').1 = r by simp [r']]; exact hk
      exact (M'.toMap.sameFace_t0 f_T').trans (heq ▸ M'.toMap.sameFace_faceStep_iterate (M'.t0 f_T') k)
  refine ⟨r', hsf_r', pos, hmono, fun i => ?_, fun i => ?_⟩
  · change pos i < (M.toMap.deleteEdge x).faceLength r'
    rw [hcl.faceLength_eq_of_sameFace hsf_r']
    change pos i < M'.faceLength f_T'
    rw [hfl, ← hM.1.faceLength_eq_of_sameFace hsfr]
    exact hlt i
  · change M.lab (M.toMap.deleteEdgeEquiv x (M'.faceStep^[pos i] r')).1 = some ω[i]
    rw [hiter_r (pos i)]
    exact hlb i

open Classical in
/-- Core map-surgery theorem: given `PG : PublicGridData W`, peel `PG.ED.map` to `S[D]`, producing
a valid sphere `SimpleEdgeMap E_D` (`M_D`) and a face `f_B` incident to every vertex of `PG.B`,
while preserving every `S[D]`-triangle face as a length-3 face distinct from `f_B`. -/
private theorem peel_and_prune_to_D {G_clean : Graph} {q : ℕ}
    {W : Wall G_clean (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16)}
    (PG : PublicGridData W) :
    let S := setTorso W.compassSociety.graph PG.Z
    let E_D : Finset (Sym2 ℕ) :=
      ((PG.D ×ˢ PG.D).filter fun p : ℕ × ℕ => S.Adj p.1 p.2).image fun p : ℕ × ℕ => s(p.1, p.2)
    ∃ (SM : SimpleEdgeMap E_D) (f_B : Fin SM.M.F),
      (∀ v, SM.M.IsNode v ↔ v ∈ PG.D) ∧
      (∀ b ∈ PG.B, ∃ z : Fin SM.M.F, SM.M.SameFace f_B z ∧ SM.M.lab z = some b) ∧
      (∀ a ∈ PG.D, ∀ b ∈ PG.D, ∀ c ∈ PG.D, S.Adj a b → S.Adj b c → S.Adj c a →
        ∃ f_T : Fin SM.M.F, ¬ SM.M.SameFace f_B f_T ∧
          SM.M.faceLength f_T = 3 ∧ SM.M.AppearsAround f_T [a, b, c]) := by
  classical
  let S := setTorso W.compassSociety.graph PG.Z
  let D := PG.D
  let B := PG.B
  let Z := PG.Z
  let ED := PG.ED
  have hD_sub_Z : D ⊆ Z := PG.hD_sub.trans Finset.sdiff_subset
  let E_D : Finset (Sym2 ℕ) := ((D ×ˢ D).filter fun p => S.Adj p.1 p.2).image fun p => s(p.1, p.2)
  have hED_iff : ∀ u v, s(u, v) ∈ E_D ↔ u ∈ D ∧ v ∈ D ∧ S.Adj u v := by
    intro u v
    simp only [E_D, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, hb, hab⟩
      · exact ⟨hb, ha, hab.symm⟩
    · rintro ⟨hu, hv, huv⟩
      exact ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩
  -- `|D| ≥ 576` so `E_D` has at least 2 edges and every `d ∈ D` has an `S[D]`-neighbor.
  have hD_ge3 : 3 ≤ D.card := by
    have hsub3 : ({PG.Part ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩, PG.Part ⟨0, by wr_omega⟩ ⟨1, by wr_omega⟩,
        PG.Part ⟨0, by wr_omega⟩ ⟨2, by wr_omega⟩} : Finset (Finset ℕ)).biUnion id ⊆ D := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq] at hx
      rcases hx with ⟨_, rfl | rfl | rfl, hx⟩ <;> exact PG.hP_sub _ _ hx
    obtain ⟨v0, hv0⟩ := PG.hP_ne ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩
    obtain ⟨v1, hv1⟩ := PG.hP_ne ⟨0, by wr_omega⟩ ⟨1, by wr_omega⟩
    obtain ⟨v2, hv2⟩ := PG.hP_ne ⟨0, by wr_omega⟩ ⟨2, by wr_omega⟩
    have h01 : v0 ≠ v1 := fun h => Finset.disjoint_left.mp
      (PG.hP_disj _ _ _ _ (fun he => by have := congrArg (fun p => p.2.1) he; dsimp only at this; wr_omega)) hv0 (h ▸ hv1)
    have h02 : v0 ≠ v2 := fun h => Finset.disjoint_left.mp
      (PG.hP_disj _ _ _ _ (fun he => by have := congrArg (fun p => p.2.1) he; dsimp only at this; wr_omega)) hv0 (h ▸ hv2)
    have h12 : v1 ≠ v2 := fun h => Finset.disjoint_left.mp
      (PG.hP_disj _ _ _ _ (fun he => by have := congrArg (fun p => p.2.1) he; dsimp only at this; wr_omega)) hv1 (h ▸ hv2)
    have hsub : ({v0, v1, v2} : Finset ℕ) ⊆ D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact PG.hP_sub _ _ ‹_›
    calc 3 = ({v0, v1, v2} : Finset ℕ).card := by
          rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
      _ ≤ D.card := Finset.card_le_card hsub
  have hD_has_nbr : ∀ d ∈ D, ∃ d' ∈ D, S.Adj d d' := by
    intro d hd
    have hother : (D.erase d).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hd]; wr_omega)
    obtain ⟨y, hy⟩ := hother
    obtain ⟨w⟩ := PG.hD_conn.preconnected ⟨d, hd⟩ ⟨y, Finset.mem_of_mem_erase hy⟩
    cases w with
    | nil => exact absurd rfl (Finset.ne_of_mem_erase hy).symm
    | @cons _ d' _ hdd' _ => exact ⟨d'.1, d'.2, hdd'⟩
  have hED_card_ge2 : 2 ≤ E_D.card := by
    obtain ⟨u0, hu0, v0, hv0, h01⟩ := PG.hP_adj (⟨0, by wr_omega⟩, ⟨0, by wr_omega⟩) (⟨0, by wr_omega⟩, ⟨1, by wr_omega⟩)
      (by dsimp only [CellGridAdj]; wr_omega)
    obtain ⟨u1, hu1, v1, hv1, h12⟩ := PG.hP_adj (⟨0, by wr_omega⟩, ⟨1, by wr_omega⟩) (⟨0, by wr_omega⟩, ⟨2, by wr_omega⟩)
      (by dsimp only [CellGridAdj]; wr_omega)
    have he1 : s(u0, v0) ∈ E_D := (hED_iff u0 v0).mpr ⟨PG.hP_sub _ _ hu0, PG.hP_sub _ _ hv0, h01⟩
    have he2 : s(u1, v1) ∈ E_D := (hED_iff u1 v1).mpr ⟨PG.hP_sub _ _ hu1, PG.hP_sub _ _ hv1, h12⟩
    have hne : s(u0, v0) ≠ s(u1, v1) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.disjoint_left.mp
          (PG.hP_disj _ _ _ _ (fun he => by have := congrArg (fun p => p.2.1) he; dsimp only at this; wr_omega)) hu0 (h1 ▸ hu1)
      · exact Finset.disjoint_left.mp
          (PG.hP_disj _ _ _ _ (fun he => by have := congrArg (fun p => p.2.1) he; dsimp only at this; wr_omega)) hu0 (h1 ▸ hv1)
    calc 2 = ({s(u0, v0), s(u1, v1)} : Finset (Sym2 ℕ)).card := (Finset.card_pair hne).symm
      _ ≤ E_D.card := Finset.card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
  -- Step 1: Build spanning tree `E_T` of `S[Z \ D]`, pick anchor `b₀ ∈ B`, and one spoke `(b, w_b)` per `b ∈ B`.
  obtain ⟨E_T, hET_valid, hET_conn, hET_bridge⟩ := exists_spanningTree_on_finset S (Z \ D) PG.hZD_conn
  have hMarks_sub_ZD : PG.Marks ⊆ Z \ D := fun m hm =>
    Finset.mem_sdiff.mpr ⟨PG.hMarks_sub hm, fun hmD => (Finset.mem_sdiff.mp (PG.hD_sub hmD)).2 hm⟩
  have hB_nbr : ∀ b ∈ B, ∃ w ∈ Z \ D, S.Adj b w := fun b hb => by
    obtain ⟨_, m, hm, hbm⟩ := (PG.hB_def b).mp hb
    exact ⟨m, hMarks_sub_ZD hm, hbm⟩
  let spokeTarget : ∀ b, b ∈ B → ℕ := fun b hb => (hB_nbr b hb).choose
  have hspokeTarget : ∀ b (hb : b ∈ B), spokeTarget b hb ∈ Z \ D ∧ S.Adj b (spokeTarget b hb) :=
    fun b hb => (hB_nbr b hb).choose_spec
  obtain ⟨b₀, hb₀⟩ := PG.hB_ne
  let w₀ := spokeTarget b₀ hb₀
  have hw₀_ZD : w₀ ∈ Z \ D := (hspokeTarget b₀ hb₀).1
  have hb₀w₀ : S.Adj b₀ w₀ := (hspokeTarget b₀ hb₀).2
  have hb₀_notZD : b₀ ∉ Z \ D := fun h => (Finset.mem_sdiff.mp h).2 (PG.hB_sub hb₀)
  let E_tree : Finset (Sym2 ℕ) := insert s(b₀, w₀) E_T
  let nonAnchorSpokes : Finset (Sym2 ℕ) :=
    (B.erase b₀).attach.image fun ⟨b, hb⟩ => s(b, spokeTarget b (Finset.mem_of_mem_erase hb))
  let E_init : Finset (Sym2 ℕ) := E_D ∪ E_tree ∪ nonAnchorSpokes
  have hE_tree_valid : ∀ u v, s(u, v) ∈ E_tree → u ≠ v ∧ u ∈ insert b₀ (Z \ D) ∧ v ∈ insert b₀ (Z \ D) ∧ S.Adj u v := by
    intro u v huv
    rcases Finset.mem_insert.mp huv with heq | hT
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hb₀w₀.ne, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hw₀_ZD, hb₀w₀⟩
      · exact ⟨hb₀w₀.ne.symm, Finset.mem_insert_of_mem hw₀_ZD, Finset.mem_insert_self _ _, hb₀w₀.symm⟩
    · obtain ⟨hu, hv, huv'⟩ := hET_valid u v hT
      exact ⟨huv'.ne, Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hv, huv'⟩
  have hE_tree_bridge : ∀ u v, s(u, v) ∈ E_tree → ¬ (edgeSetGraph (E_tree.erase s(u, v))).Reachable u v := by
    intro u v huv hreach
    rcases Finset.mem_insert.mp huv with heq | hT
    · -- `s(u, v) = s(b₀, w₀)` is the ONLY edge in `E_tree` incident to `b₀`!
      have hno_b0 : ∀ a b, (edgeSetGraph (E_tree.erase s(b₀, w₀))).Adj a b → a ≠ b₀ ∧ b ≠ b₀ := by
        intro a b hab
        obtain ⟨hne_e, hmem⟩ := Finset.mem_erase.mp hab.2
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact absurd h1 hne_e
        · obtain ⟨ha, hb, _⟩ := hET_valid a b h2
          exact ⟨fun h => hb₀_notZD (h ▸ ha), fun h => hb₀_notZD (h ▸ hb)⟩
      have hno_walk : ∀ {a b : ℕ} (q : (edgeSetGraph (E_tree.erase s(b₀, w₀))).Walk a b),
          a = b₀ → b = w₀ → False := by
        intro a b q ha hb
        cases q with
        | nil => exact hb₀w₀.ne (ha.symm.trans hb)
        | cons h1 _ => exact (hno_b0 _ _ h1).1 ha
      rw [heq] at hreach
      obtain ⟨w⟩ := hreach
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno_walk w rfl rfl
      · exact hno_walk w.reverse rfl rfl
    · -- `s(u, v) ∈ E_T`: `b₀` has degree 1 in `E_tree.erase s(u, v)`, so any simple path between `u, v ∈ Z \ D` avoids `b₀`!
      obtain ⟨hu, hv, _⟩ := hET_valid u v hT
      obtain ⟨w⟩ := hreach
      let p := w.toPath
      have hp_no_b0 : ∀ x ∈ p.1.support, x ≠ b₀ := by
        intro x hx hxb
        subst x
        -- `b₀` cannot be an endpoint (`u, v ∈ Z \ D`), so `b₀` would be an internal vertex of a simple path,
        -- hence have 2 distinct neighbors in `E_tree`, impossible since `w₀` is its unique neighbor!
        have hb0_ne_u : b₀ ≠ u := fun h => hb₀_notZD (h ▸ hu)
        have hb0_ne_v : b₀ ≠ v := fun h => hb₀_notZD (h ▸ hv)
        have huniq_b0 : ∀ z, (edgeSetGraph (E_tree.erase s(u, v))).Adj b₀ z → z = w₀ := by
          intro z hbz
          rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hbz.2) with heq | hT'
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
            · rfl
            · exact absurd h1 hb₀w₀.ne
          · exact absurd (hET_valid b₀ z hT').1 hb₀_notZD
        have hdeg2 : ∀ {s t : ℕ} (q : (edgeSetGraph (E_tree.erase s(u, v))).Walk s t),
            q.IsPath → b₀ ∈ q.support → b₀ ≠ s → b₀ ≠ t → False := by
          intro s t q hq hmem hns hnt
          induction q with
          | nil => simp at hmem; exact hns hmem
          | @cons s1 s2 s3 h12 rest ih =>
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · exact hns rfl
            · by_cases hs2 : s2 = b₀
              · subst hs2
                cases rest with
                | nil => exact hnt rfl
                | @cons _ s4 _ h24 rest' =>
                  have hs1_eq : s1 = w₀ := huniq_b0 s1 h12.symm
                  have hs4_eq : s4 = w₀ := huniq_b0 s4 h24
                  have hnd := hq.support_nodup
                  rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.1 (by rw [hs1_eq, ← hs4_eq]; exact SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons h24 rest') |> fun _ => by simp [SimpleGraph.Walk.support_cons])
              · exact ih hq.of_cons hmem' (Ne.symm hs2) hnt
        exact hdeg2 p.1 p.2 hx hb0_ne_u hb0_ne_v
      have hlift : ∀ {s t : ℕ} (q : (edgeSetGraph (E_tree.erase s(u, v))).Walk s t),
          (∀ x ∈ q.support, x ≠ b₀) → (edgeSetGraph (E_T.erase s(u, v))).Reachable s t := by
        intro s t q
        induction q with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons s1 s2 _ h12 rest ih =>
          intro hno
          have hs1 : s1 ≠ b₀ := hno s1 (SimpleGraph.Walk.start_mem_support _)
          have hs2 : s2 ≠ b₀ := hno s2 (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
          obtain ⟨hne_e, hmem⟩ := Finset.mem_erase.mp h12.2
          have hmem_T : s(s1, s2) ∈ E_T := by
            rcases Finset.mem_insert.mp hmem with heq | hT'
            · rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact absurd rfl hs1
              · exact absurd rfl hs2
            · exact hT'
          have hstep : (edgeSetGraph (E_T.erase s(u, v))).Adj s1 s2 :=
            ⟨h12.1, Finset.mem_erase.mpr ⟨hne_e, hmem_T⟩⟩
          exact hstep.reachable.trans (ih fun x hx => hno x (List.mem_cons_of_mem _ hx))
      exact hET_bridge u v hT (hlift p.1 hp_no_b0)
  have hE_init_S : ∀ u v, s(u, v) ∈ E_init → u ∈ Z ∧ v ∈ Z ∧ S.Adj u v := by
    intro u v huv
    rcases Finset.mem_union.mp huv with h1 | hsp
    · rcases Finset.mem_union.mp h1 with hD | hT
      · obtain ⟨hu, hv, huv'⟩ := (hED_iff u v).mp hD
        exact ⟨hD_sub_Z hu, hD_sub_Z hv, huv'⟩
      · obtain ⟨_, hu, hv, huv'⟩ := hE_tree_valid u v hT
        have hsub : insert b₀ (Z \ D) ⊆ Z := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hD_sub_Z (PG.hB_sub hb₀)
          · exact (Finset.mem_sdiff.mp hx).1
        exact ⟨hsub hu, hsub hv, huv'⟩
    · simp only [nonAnchorSpokes, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hsp
      obtain ⟨b, hb, heq⟩ := hsp
      have hbB := Finset.mem_of_mem_erase hb
      obtain ⟨hwZD, hbw⟩ := hspokeTarget b hbB
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hD_sub_Z (PG.hB_sub hbB), (Finset.mem_sdiff.mp hwZD).1, hbw⟩
      · exact ⟨(Finset.mem_sdiff.mp hwZD).1, hD_sub_Z (PG.hB_sub hbB), hbw.symm⟩
  -- Step 2: Peel `ED.map` via `NodeMap.peelToConnectedSubgraph` keeping non-rim edges in `E_init`.
  let isNonRim (z : Fin ED.map.F) : Prop :=
    ∀ i : Fin W.compassSociety.sites.length, ¬ ED.map.SameEdge z (ED.map.faceStep^[i.1] ED.f_out)
  let keep (z : Fin ED.map.F) : Prop :=
    isNonRim z ∧ ∃ u v, ED.map.lab z = some u ∧ ED.map.lab (ED.map.t0 z) = some v ∧ s(u, v) ∈ E_init
  have hkeep_se : ∀ a b, ED.map.SameEdge a b → (keep a ↔ keep b) := by
    have hdir : ∀ a b, ED.map.SameEdge a b → keep a → keep b := by
      rintro a b hab ⟨hnr, u, v, ha1, ha2, huv⟩
      refine ⟨fun i hse => hnr i (hab.trans hse), ?_⟩
      rcases (Map.sameEdge_iff ED.isValid.1).mp hab with rfl | rfl | rfl | rfl
      · exact ⟨u, v, ha1, ha2, huv⟩
      · exact ⟨v, u, ha2, by rw [ED.isValid.1.t0_t0]; exact ha1, by rwa [Sym2.eq_swap]⟩
      · exact ⟨u, v, by rw [(ED.isValid.2.1 a).2]; exact ha1,
          by rw [ED.isValid.1.t0_t2, (ED.isValid.2.1 (ED.map.t0 a)).2]; exact ha2, huv⟩
      · exact ⟨v, u, by rw [ED.isValid.1.t0_t2, (ED.isValid.2.1 (ED.map.t0 a)).2]; exact ha2,
          by rw [ED.isValid.1.t0_t0, (ED.isValid.2.1 a).2]; exact ha1, by rwa [Sym2.eq_swap]⟩
    exact fun a b hab => ⟨hdir a b hab, hdir b a hab.symm⟩
  have hkeep_real : ∀ u v, s(u, v) ∈ E_init →
      ∃ z : Fin ED.map.F, keep z ∧ ED.map.lab z = some u ∧ ED.map.lab (ED.map.t0 z) = some v := by
    intro u v huv
    obtain ⟨_, _, hS⟩ := hE_init_S u v huv
    obtain ⟨z, hz1, hz2, hnr, _⟩ := ED.extEdge u v hS
    exact ⟨z, ⟨hnr, u, v, hz1, hz2, huv⟩, hz1, hz2⟩
  have hkeep_ne : ∃ z, keep z := by
    obtain ⟨z, hz, _, _⟩ := hkeep_real b₀ w₀ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
    exact ⟨z, hz⟩
  have hkeep_conn : ∀ a b : Fin ED.map.F, keep a → keep b →
      ∃ w : ED.map.toMap.graph.Walk (Quot.mk ED.map.toMap.vStep a) (Quot.mk ED.map.toMap.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin ED.map.F, keep z ∧
          ((Quot.mk ED.map.toMap.vStep z = u ∧ Quot.mk ED.map.toMap.vStep (ED.map.t0 z) = v) ∨
           (Quot.mk ED.map.toMap.vStep z = v ∧ Quot.mk ED.map.toMap.vStep (ED.map.t0 z) = u)) := by
    -- Lift any walk in `edgeSetGraph E_init` to a walk in `ED.map.toMap.graph` using only kept edges!
    have hlift : ∀ {x y : ℕ} (p : (edgeSetGraph E_init).Walk x y)
        {fx fy : Fin ED.map.F}, ED.map.lab fx = some x → ED.map.lab fy = some y →
        ∃ w : ED.map.toMap.graph.Walk (Quot.mk ED.map.toMap.vStep fx) (Quot.mk ED.map.toMap.vStep fy),
          ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin ED.map.F, keep z ∧
            ((Quot.mk ED.map.toMap.vStep z = u ∧ Quot.mk ED.map.toMap.vStep (ED.map.t0 z) = v) ∨
             (Quot.mk ED.map.toMap.vStep z = v ∧ Quot.mk ED.map.toMap.vStep (ED.map.t0 z) = u)) := by
      intro x y p
      induction p with
      | nil =>
        intro fx fy hfx hfy
        have hq : Quot.mk ED.map.toMap.vStep fx = Quot.mk ED.map.toMap.vStep fy :=
          ED.isValid.2.2 fx fy _ hfx hfy
        have hq_nil : ∀ {a b : Quot ED.map.toMap.vStep} (_ : a = b),
            ∃ w : ED.map.toMap.graph.Walk a b, ∀ u v, s(u, v) ∈ w.edges → False := by
          rintro a _ rfl; exact ⟨SimpleGraph.Walk.nil, by simp⟩
        obtain ⟨w, hw⟩ := hq_nil hq
        exact ⟨w, fun u v huv => False.elim (hw u v huv)⟩
      | @cons p1 p2 p3 h12 rest ih =>
        intro fx fy hfx hfy
        obtain ⟨z, hz_keep, hz1, hz2⟩ := hkeep_real p1 p2 h12.2
        have hq1 : Quot.mk ED.map.toMap.vStep fx = Quot.mk ED.map.toMap.vStep z :=
          ED.isValid.2.2 fx z p1 hfx hz1
        have hne_q : Quot.mk ED.map.toMap.vStep z ≠ Quot.mk ED.map.toMap.vStep (ED.map.t0 z) := by
          intro h; have := ED.isValid.lab_eq_of_sameVertex h
          rw [hz1, hz2] at this; exact h12.1 (Option.some.inj this)
        have hadj_q : ED.map.toMap.graph.Adj (Quot.mk ED.map.toMap.vStep fx)
            (Quot.mk ED.map.toMap.vStep (ED.map.t0 z)) :=
          ⟨hq1 ▸ hne_q, z, Or.inl ⟨hq1.symm, rfl⟩⟩
        obtain ⟨w_rest, hw_rest⟩ := ih hz2 hfy
        refine ⟨SimpleGraph.Walk.cons hadj_q w_rest, fun u v huv => ?_⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at huv
        rcases huv with heq | hmem
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨z, hz_keep, Or.inl ⟨hq1.symm, rfl⟩⟩
          · exact ⟨z, hz_keep, Or.inr ⟨hq1.symm, rfl⟩⟩
        · exact hw_rest u v hmem
    -- Every vertex of `Z = D ∪ (Z \ D)` reaches `b₀` in `edgeSetGraph E_init`!
    have hreach_b0 : ∀ v ∈ Z, (edgeSetGraph E_init).Reachable v b₀ := by
      intro v hvZ
      by_cases hvD : v ∈ D
      · obtain ⟨w⟩ := PG.hD_conn.preconnected ⟨v, hvD⟩ ⟨b₀, PG.hB_sub hb₀⟩
        let emb : S.induce (D : Set ℕ) →g edgeSetGraph E_init :=
          ⟨Subtype.val, fun {x y} hxy => ⟨Subtype.coe_ne_coe.mpr hxy.ne, Finset.mem_union_left _ (Finset.mem_union_left _
            ((hED_iff x.1 y.1).mpr ⟨x.2, y.2, hxy⟩))⟩⟩
        exact ⟨w.map emb⟩
      · have hvZD : v ∈ Z \ D := Finset.mem_sdiff.mpr ⟨hvZ, hvD⟩
        obtain ⟨w⟩ := hET_conn.preconnected ⟨v, hvZD⟩ ⟨w₀, hw₀_ZD⟩
        let emb : (edgeSetGraph E_T).induce ((Z \ D : Finset ℕ) : Set ℕ) →g edgeSetGraph E_init :=
          ⟨Subtype.val, fun {x y} hxy => ⟨hxy.1, Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_insert_of_mem hxy.2))⟩⟩
        have hstep : (edgeSetGraph E_init).Adj w₀ b₀ :=
          ⟨hb₀w₀.ne.symm, Finset.mem_union_left _ (Finset.mem_union_right _
            (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _))⟩
        exact SimpleGraph.Reachable.trans ⟨w.map emb⟩ hstep.reachable
    intro a b ha hb
    obtain ⟨_, ua, _, hua, _, hua_e⟩ := ha
    obtain ⟨_, ub, _, hub, _, hub_e⟩ := hb
    have huaZ : ua ∈ Z := (hE_init_S _ _ hua_e).1
    have hubZ : ub ∈ Z := (hE_init_S _ _ hub_e).1
    obtain ⟨p⟩ := (hreach_b0 ua huaZ).trans (hreach_b0 ub hubZ).symm
    exact hlift p hua hub
  obtain ⟨M1, e1, hM1v, hM1χ, h1l, h1t0, h1t2, h1sv, h1se, h1f⟩ :=
    ED.map.peelToConnectedSubgraph ED.isValid ED.eulerChar hkeep_se hkeep_ne hkeep_conn
  let SM1 : SimpleEdgeMap E_init :=
    { M := M1
      hvalid := hM1v
      hχ := hM1χ
      hflag_edge := fun z => by
        obtain ⟨hnr, u, v, hu, hv, huv⟩ := (e1.symm z).2
        have hne : u ≠ v := (hE_init_S u v huv).2.2.ne
        refine ⟨u, v, ?_, ?_, hne, huv⟩
        · have := h1l (e1.symm z); simpa using this.trans hu
        · have ht0_eq : (e1.symm (M1.t0 z)).1 = ED.map.t0 (e1.symm z).1 := by
            simpa using h1t0 (e1.symm z)
          have := h1l (e1.symm (M1.t0 z))
          rw [Equiv.apply_symm_apply, ht0_eq] at this
          exact this.trans hv
      hedge_real := fun u v huv => by
        obtain ⟨w, hw_k, hw1, hw2⟩ := hkeep_real u v huv
        refine ⟨e1 ⟨w, hw_k⟩, (h1l ⟨w, hw_k⟩).trans hw1, ?_⟩
        have ht0_eq := h1t0 ⟨w, hw_k⟩
        have hl := h1l (e1.symm (M1.t0 (e1 ⟨w, hw_k⟩)))
        rw [Equiv.apply_symm_apply, ht0_eq] at hl
        exact hl.trans hw2
      huniq := fun z1 z2 u v h1a h1b h2 => by
        let w1 := e1.symm z1
        let w2 := e1.symm z2
        have hw1_eq : e1 w1 = z1 := Equiv.apply_symm_apply e1 z1
        have hw2_eq : e1 w2 = z2 := Equiv.apply_symm_apply e1 z2
        have hl1 : ED.map.lab w1.1 = some u := by
          have := h1l w1; rw [hw1_eq] at this; exact this.symm.trans h1a
        have hl10 : ED.map.lab (ED.map.t0 w1.1) = some v := by
          have ht0_eq := h1t0 w1; have hl := h1l (e1.symm (M1.t0 (e1 w1)))
          rw [Equiv.apply_symm_apply, ht0_eq, hw1_eq] at hl
          exact hl.symm.trans h1b
        have hl2 : (ED.map.lab w2.1 = some u ∧ ED.map.lab (ED.map.t0 w2.1) = some v) ∨
            (ED.map.lab w2.1 = some v ∧ ED.map.lab (ED.map.t0 w2.1) = some u) := by
          have h2l : ED.map.lab w2.1 = M1.lab z2 := by have := h1l w2; rw [hw2_eq] at this; exact this.symm
          have h2l0 : ED.map.lab (ED.map.t0 w2.1) = M1.lab (M1.t0 z2) := by
            have ht0_eq := h1t0 w2; have hl := h1l (e1.symm (M1.t0 (e1 w2)))
            rw [Equiv.apply_symm_apply, ht0_eq, hw2_eq] at hl
            exact hl.symm
          rwa [h2l, h2l0]
        have hse_ED := ED.nonRim_unique w1.1 w2.1 w1.2.1 (fun _ _ h => by cases h)
          w2.2.1 (fun _ _ h => by cases h) u v hl1 hl10 hl2
        have := (h1se w1 w2).mpr hse_ED
        rwa [hw1_eq, hw2_eq] at this }
  -- Every `S[D]`-triangle face from `claim_8_A_triple_faces` survives intact in `SM1`!
  have hTri_SM1 : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, S.Adj a b → S.Adj b c → S.Adj c a →
      ∃ f_T : Fin SM1.M.F,
        SM1.M.faceLength f_T = 3 ∧
        (∀ w : Fin SM1.M.F, SM1.M.SameFace f_T w → ∃ u ∈ D, SM1.M.lab w = some u) ∧
        SM1.M.AppearsAround f_T [a, b, c] := by
    intro a ha b hb c hc hab hbc hca
    have h4_simple : ∀ U : Finset ℕ, U.Nonempty → U ⊆ Z → Disjoint U W.compassSociety.sites.toFinset →
        4 ≤ (simpleNbrs S Z U).card := by
      intro U hU hUZ hUd
      have h4U := PG.h4 U hU hUZ hUd
      have heq : simpleNbrs S Z U = torsoNbrs W.compassSociety.graph Z U := by
        ext v; simp [simpleNbrs, torsoNbrs, S, Z]
      rwa [heq]
    obtain ⟨f0, hfl0, hno0, _, hall0, happ0⟩ :=
      claim_8_A_triple_faces ED h4_simple (hD_sub_Z ha) (hD_sub_Z hb) (hD_sub_Z hc) hab hbc hca
    have hall0_keep : ∀ w : Fin ED.map.F, ED.map.SameFace f0 w → keep w := by
      intro w hsf
      have hlab_inD : ∀ y : Fin ED.map.F, ED.map.SameFace f0 y → ∃ u ∈ D, ED.map.lab y = some u := by
        intro y hsy
        rcases hall0 y hsy with h | h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
        · exact ⟨c, hc, h⟩
      obtain ⟨u, huD, hlu⟩ := hlab_inD w hsf
      obtain ⟨v, hvD, hlv⟩ := hlab_inD (ED.map.t0 w) (hsf.trans (ED.map.toMap.sameFace_t0 w))
      have hnr : isNonRim w := by
        intro i hse
        have hlab_out : ED.map.lab (ED.map.faceStep^[i.1] ED.f_out) = some W.compassSociety.sites[i] :=
          ED.f_out_lab i
        have hΩ_notD : ∀ x ∈ W.compassSociety.sites, x ∉ D := fun x hx hxD =>
          (Finset.mem_sdiff.mp (PG.hD_sub hxD)).2 (PG.hΩ_sub_Marks (List.mem_toFinset.mpr hx))
        rcases (Map.sameEdge_iff ED.isValid.1).mp hse with h | h | h | h
        · rw [h, hlu] at hlab_out; exact hΩ_notD _ (List.getElem_mem i.2) (Option.some.inj hlab_out ▸ huD)
        · rw [h, hlv] at hlab_out; exact hΩ_notD _ (List.getElem_mem i.2) (Option.some.inj hlab_out ▸ hvD)
        · rw [h, (ED.isValid.2.1 w).2, hlu] at hlab_out
          exact hΩ_notD _ (List.getElem_mem i.2) (Option.some.inj hlab_out ▸ huD)
        · rw [h, ED.isValid.1.t0_t2, (ED.isValid.2.1 (ED.map.t0 w)).2, hlv] at hlab_out
          exact hΩ_notD _ (List.getElem_mem i.2) (Option.some.inj hlab_out ▸ hvD)
      obtain ⟨u', v', hu', hv', hS'⟩ := ED.nonRim_simple w hnr (fun _ _ h => by cases h)
      have hu_eq : u' = u := Option.some.inj (hu'.symm.trans hlu)
      have hv_eq : v' = v := Option.some.inj (hv'.symm.trans hlv)
      subst hu_eq; subst hv_eq
      exact ⟨hnr, u', v', hu', hv', Finset.mem_union_left _ (Finset.mem_union_left _ ((hED_iff u' v').mpr ⟨huD, hvD, hS'⟩))⟩
    have hf0_keep : keep f0 := hall0_keep f0 (ED.map.toMap.sameFace_refl _)
    obtain ⟨_, hfl1, hsf1, happ1⟩ := h1f ⟨f0, hf0_keep⟩ hall0_keep
    refine ⟨e1 ⟨f0, hf0_keep⟩, hfl1.trans hfl0, fun w hsfw => ?_, ?_⟩
    · have hsf0 : ED.map.SameFace f0 (e1.symm w).1 :=
        (hsf1 (e1.symm w)).mp (by simpa using hsfw)
      have hlw : SM1.M.lab w = ED.map.lab (e1.symm w).1 := by simpa using h1l (e1.symm w)
      rw [hlw]
      rcases hall0 _ hsf0 with h | h | h
      · exact ⟨a, ha, h⟩
      · exact ⟨b, hb, h⟩
      · exact ⟨c, hc, h⟩
    · rcases happ0 with h | h
      · exact happ1 [a, b, c] h
      · have hrev := (ED.isValid.appearsAround_reverse_iff).mpr h
        have hrot : ([a, c, b].reverse).rotate 2 = [a, b, c] := rfl
        have habc : ED.map.AppearsAround f0 [a, b, c] := by
          rw [← hrot]; exact NodeMap.appearsAround_rotate ED.isValid.1 2 hrev
        exact happ1 [a, b, c] habc
  -- Step 3: Delete all non-anchor spokes one by one via `Map.deleteEdge_of_not_sameFace`!
  have hdel_spokes : ∀ (k : ℕ) (Del : Finset ℕ), Del ⊆ B.erase b₀ → Del.card = k →
      let RemSp := ((B.erase b₀) \ Del).attach.image fun ⟨b, hb⟩ =>
        s(b, spokeTarget b (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hb).1))
      ∃ SM : SimpleEdgeMap (E_D ∪ E_tree ∪ RemSp),
        (∀ b ∈ Del, ∃ (z_b z_w : Fin SM.M.F) (w : ℕ),
          SM.M.lab z_b = some b ∧ w ∈ Z \ D ∧ SM.M.lab z_w = some w ∧ SM.M.SameFace z_b z_w) ∧
        (∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, S.Adj a b → S.Adj b c → S.Adj c a →
          ∃ f_T : Fin SM.M.F,
            SM.M.faceLength f_T = 3 ∧
            (∀ w : Fin SM.M.F, SM.M.SameFace f_T w → ∃ u ∈ D, SM.M.lab w = some u) ∧
            SM.M.AppearsAround f_T [a, b, c]) := by
    intro k
    induction k with
    | zero =>
      intro Del hDel hcard
      have hDel_empty : Del = ∅ := Finset.card_eq_zero.mp hcard
      subst hDel_empty
      have hRem_eq : ((B.erase b₀) \ ∅).attach.image (fun ⟨b, hb⟩ =>
          s(b, spokeTarget b (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hb).1))) = nonAnchorSpokes := by
        ext e; simp [nonAnchorSpokes]
      dsimp only
      rw [hRem_eq]
      exact ⟨SM1, fun _ h => by simp at h, hTri_SM1⟩
    | succ k ih =>
      intro Del hDel hcard
      obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by wr_omega : 0 < Del.card)
      let Del0 := Del.erase b'
      have hDel0_sub : Del0 ⊆ B.erase b₀ := (Finset.erase_subset _ _).trans hDel
      have hDel0_card : Del0.card = k := by rw [Finset.card_erase_of_mem hb']; wr_omega
      obtain ⟨SM0, hInv0, hTri0⟩ := ih Del0 hDel0_sub hDel0_card
      have hb'_B0 : b' ∈ B.erase b₀ := hDel hb'
      have hb'_B : b' ∈ B := Finset.mem_of_mem_erase hb'_B0
      have hb'_ne : b' ≠ b₀ := Finset.ne_of_mem_erase hb'_B0
      let w' := spokeTarget b' hb'_B
      have hw'_ZD : w' ∈ Z \ D := (hspokeTarget b' hb'_B).1
      have hb'w' : S.Adj b' w' := (hspokeTarget b' hb'_B).2
      let RemSp0 := ((B.erase b₀) \ Del0).attach.image fun ⟨b, hb⟩ =>
        s(b, spokeTarget b (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hb).1))
      let RemSp1 := ((B.erase b₀) \ Del).attach.image fun ⟨b, hb⟩ =>
        s(b, spokeTarget b (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hb).1))
      have hsp_in0 : s(b', w') ∈ E_D ∪ E_tree ∪ RemSp0 := by
        refine Finset.mem_union_right _ ?_
        simp only [RemSp0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨b', Finset.mem_sdiff.mpr ⟨hb'_B0, Finset.notMem_erase _ _⟩, rfl⟩
      have hErase_eq : (E_D ∪ E_tree ∪ RemSp0).erase s(b', w') = E_D ∪ E_tree ∪ RemSp1 := by
        ext e
        simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hne, (hD | hT) | hR⟩
          · exact Or.inl (Or.inl hD)
          · exact Or.inl (Or.inr hT)
          · right
            simp only [RemSp0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hR
            obtain ⟨b, hb, rfl⟩ := hR
            simp only [RemSp1, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            refine ⟨b, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1, fun hbD => ?_⟩, rfl⟩
            have hbb' : b = b' := by
              by_contra hnb
              exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_erase.mpr ⟨hnb, hbD⟩)
            subst hbb'; exact hne rfl
        · rintro ((hD | hT) | hR)
          · refine ⟨fun heq => ?_, Or.inl (Or.inl hD)⟩
            rw [heq] at hD; exact (Finset.mem_sdiff.mp hw'_ZD).2 ((hED_iff b' w').mp hD).2.1
          · refine ⟨fun heq => ?_, Or.inl (Or.inr hT)⟩
            rw [heq] at hT
            rcases Finset.mem_insert.mp hT with h1 | h2
            · rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
              · exact hb'_ne h
              · exact (Finset.mem_sdiff.mp hw₀_ZD).2 (h ▸ PG.hB_sub hb'_B)
            · exact (Finset.mem_sdiff.mp (hET_valid b' w' h2).1).2 (PG.hB_sub hb'_B)
          · simp only [RemSp1, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hR
            obtain ⟨b, hb, rfl⟩ := hR
            have hb_notD : b ∉ Del := (Finset.mem_sdiff.mp hb).2
            have hb_ne : b ≠ b' := fun h => hb_notD (h ▸ hb')
            refine ⟨fun heq => ?_, Or.inr ?_⟩
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h, _⟩ | ⟨_, h⟩
              · exact hb_ne h
              · exact (Finset.mem_sdiff.mp (hspokeTarget b (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hb).1)).1).2
                  (h ▸ PG.hB_sub hb'_B)
            · simp only [RemSp0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨b, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1,
                fun h => hb_notD (Finset.mem_of_mem_erase h)⟩, rfl⟩
      obtain ⟨x, hx1, hx2⟩ := SM0.hedge_real b' w' hsp_in0
      -- `x` is NOT a bridge (cycle `b' —S[D]— b₀ —s₀— w₀ —E_T— w'`) → `¬ SM0.M.SameFace x (SM0.M.t2 x)`!
      have hnot_bridge : ¬ SM0.M.toMap.IsBridge x := by
        intro hbr
        apply hbr
        have hmem_er : ∀ u v, (u ∈ D ∧ v ∈ D ∧ S.Adj u v) ∨ s(u, v) ∈ E_tree →
            s(u, v) ∈ (E_D ∪ E_tree ∪ RemSp0).erase s(b', w') := by
          intro u v h
          rw [hErase_eq]
          rcases h with hD | hT
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hED_iff u v).mpr hD))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hT)
        obtain ⟨w1⟩ := PG.hD_conn.preconnected ⟨b', PG.hB_sub hb'_B⟩ ⟨b₀, PG.hB_sub hb₀⟩
        let emb1 : S.induce (D : Set ℕ) →g edgeSetGraph ((E_D ∪ E_tree ∪ RemSp0).erase s(b', w')) :=
          ⟨Subtype.val, fun {p q} hpq => ⟨Subtype.coe_ne_coe.mpr hpq.ne, hmem_er p.1 q.1 (Or.inl ⟨p.2, q.2, hpq⟩)⟩⟩
        have hstep_s0 : (edgeSetGraph ((E_D ∪ E_tree ∪ RemSp0).erase s(b', w'))).Adj b₀ w₀ :=
          ⟨hb₀w₀.ne, hmem_er b₀ w₀ (Or.inr (Finset.mem_insert_self _ _))⟩
        obtain ⟨w2⟩ := hET_conn.preconnected ⟨w₀, hw₀_ZD⟩ ⟨w', hw'_ZD⟩
        let emb2 : (edgeSetGraph E_T).induce ((Z \ D : Finset ℕ) : Set ℕ) →g
            edgeSetGraph ((E_D ∪ E_tree ∪ RemSp0).erase s(b', w')) :=
          ⟨Subtype.val, fun {p q} hpq => ⟨hpq.1, hmem_er p.1 q.1 (Or.inr (Finset.mem_insert_of_mem hpq.2))⟩⟩
        let w_full := (w1.map emb1).append (SimpleGraph.Walk.cons hstep_s0 (w2.map emb2))
        exact SM0.lift_walk_avoidEdge hx1 hx2 w_full hx1 hx2
      have hnf : ¬ SM0.M.SameFace x (SM0.M.t2 x) := fun h =>
        hnot_bridge ((Map.isBridge_iff_sameFace_t2 SM0.hvalid.1 SM0.hχ x).mpr h)
      have hE2 : 2 ≤ Nat.card (Quot SM0.M.toMap.eStep) := SM0.card_eStep_ge_two
        (le_trans hED_card_ge2 (Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)))
      obtain ⟨hcl, _, hsf_del, _, hχ_del, _⟩ := Map.deleteEdge_of_not_sameFace SM0.hvalid.1 x hE2 hnf
      let SM1_raw := SM0.del hx1 hx2 hcl (hχ_del.trans SM0.hχ)
      let SM1' : SimpleEdgeMap (E_D ∪ E_tree ∪ RemSp1) := SM1_raw.cast hErase_eq
      -- Note: `SM0.M.t1 x` (at `b'`) and `SM0.M.t1 (SM0.M.t0 x)` (at `w'`) BOTH survive `deleteEdge x`!
      have ht1x_surv : ¬ SM0.M.SameEdge x (SM0.M.t1 x) := by
        intro hse
        rcases (Map.sameEdge_iff SM0.hvalid.1).mp hse with h | h | h | h
        · exact SM0.hvalid.1.t1_ne x h
        · have := (SM0.hvalid.2.1 x).1; rw [h, hx2, hx1] at this; exact hb'w'.ne (Option.some.inj this).symm
        · exact hnf (h ▸ SM0.M.toMap.sameFace_t1 x)
        · have := (SM0.hvalid.2.1 x).1
          rw [h, SM0.hvalid.1.t0_t2, (SM0.hvalid.2.1 (SM0.M.t0 x)).2, hx2, hx1] at this
          exact hb'w'.ne (Option.some.inj this).symm
      have ht1t0x_surv : ¬ SM0.M.SameEdge x (SM0.M.t1 (SM0.M.t0 x)) := by
        intro hse
        rcases (Map.sameEdge_iff SM0.hvalid.1).mp hse with h | h | h | h
        · have := (SM0.hvalid.2.1 (SM0.M.t0 x)).1; rw [h, hx1, hx2] at this; exact hb'w'.ne (Option.some.inj this)
        · exact SM0.hvalid.1.t1_ne (SM0.M.t0 x) h
        · have := (SM0.hvalid.2.1 (SM0.M.t0 x)).1
          rw [h, (SM0.hvalid.2.1 x).2, hx1, hx2] at this; exact hb'w'.ne (Option.some.inj this)
        · exact hnf ((SM0.M.toMap.sameFace_t0 x).trans ((h ▸ SM0.M.toMap.sameFace_t1 (SM0.M.t0 x)).trans
            (SM0.M.toMap.sameFace_t0 (SM0.M.t2 x)).symm))
      let u_b' : Fin SM1_raw.M.F := (SM0.M.toMap.deleteEdgeEquiv x).symm ⟨SM0.M.t1 x, ht1x_surv⟩
      let u_w' : Fin SM1_raw.M.F := (SM0.M.toMap.deleteEdgeEquiv x).symm ⟨SM0.M.t1 (SM0.M.t0 x), ht1t0x_surv⟩
      have hu_b'_lab : SM1_raw.M.lab u_b' = some b' := by
        change SM0.M.lab (SM0.M.toMap.deleteEdgeEquiv x u_b').1 = some b'
        simp [u_b', (SM0.hvalid.2.1 x).1, hx1]
      have hu_w'_lab : SM1_raw.M.lab u_w' = some w' := by
        change SM0.M.lab (SM0.M.toMap.deleteEdgeEquiv x u_w').1 = some w'
        simp [u_w', (SM0.hvalid.2.1 (SM0.M.t0 x)).1, hx2]
      have hInv_raw : ∀ b ∈ Del, ∃ (z_b z_w : Fin SM1_raw.M.F) (w : ℕ),
          SM1_raw.M.lab z_b = some b ∧ w ∈ Z \ D ∧ SM1_raw.M.lab z_w = some w ∧ SM1_raw.M.SameFace z_b z_w := by
        intro b hb
        by_cases hbb' : b = b'
        · subst hbb'
          refine ⟨u_b', u_w', w', hu_b'_lab, hw'_ZD, hu_w'_lab, (hsf_del u_b' u_w').mpr (Or.inl ?_)⟩
          simp only [u_b', u_w', Equiv.apply_symm_apply]
          exact (SM0.M.toMap.sameFace_t1 x).symm.trans ((SM0.M.toMap.sameFace_t0 x).trans (SM0.M.toMap.sameFace_t1 (SM0.M.t0 x)))
        · obtain ⟨zb, zw, w, hzb, hwZD, hzw, hsf0⟩ := hInv0 b (Finset.mem_erase.mpr ⟨hbb', hb⟩)
          have hzb_surv : ¬ SM0.M.SameEdge x zb := by
            intro hse
            rcases (Map.sameEdge_iff SM0.hvalid.1).mp hse with rfl | rfl | rfl | rfl
            · rw [hx1] at hzb; exact hbb' (Option.some.inj hzb).symm
            · rw [hx2] at hzb; exact (Finset.mem_sdiff.mp hw'_ZD).2 (Option.some.inj hzb ▸ PG.hB_sub (Finset.mem_of_mem_erase (hDel hb)))
            · rw [(SM0.hvalid.2.1 x).2, hx1] at hzb; exact hbb' (Option.some.inj hzb).symm
            · rw [SM0.hvalid.1.t0_t2, (SM0.hvalid.2.1 (SM0.M.t0 x)).2, hx2] at hzb
              exact (Finset.mem_sdiff.mp hw'_ZD).2 (Option.some.inj hzb ▸ PG.hB_sub (Finset.mem_of_mem_erase (hDel hb)))
          let zb' : Fin SM1_raw.M.F := (SM0.M.toMap.deleteEdgeEquiv x).symm ⟨zb, hzb_surv⟩
          have hzb'_lab : SM1_raw.M.lab zb' = some b := by
            change SM0.M.lab (SM0.M.toMap.deleteEdgeEquiv x zb').1 = some b; simp [zb', hzb]
          by_cases hzw_se : SM0.M.SameEdge x zw
          · -- `zw` lies on edge `x`, so `zb` is `SameFace` with `x` or `t2 x`; after merging, `zb'` is `SameFace` with `u_w'`!
            have hsf_x_or : SM0.M.SameFace x zb ∨ SM0.M.SameFace (SM0.M.t2 x) zb := by
              rcases (Map.sameEdge_iff SM0.hvalid.1).mp hzw_se with rfl | rfl | rfl | rfl
              · exact Or.inl hsf0.symm
              · exact Or.inl ((SM0.M.toMap.sameFace_t0 x).trans hsf0.symm)
              · exact Or.inr hsf0.symm
              · exact Or.inr ((SM0.M.toMap.sameFace_t0 (SM0.M.t2 x)).trans hsf0.symm)
            have huw_sf : SM0.M.SameFace x (SM0.M.toMap.deleteEdgeEquiv x u_w').1 := by
              simp only [u_w', Equiv.apply_symm_apply]
              exact (SM0.M.toMap.sameFace_t0 x).trans (SM0.M.toMap.sameFace_t1 (SM0.M.t0 x))
            refine ⟨zb', u_w', w', hzb'_lab, hw'_ZD, hu_w'_lab, (hsf_del zb' u_w').mpr ?_⟩
            rcases hsf_x_or with h1 | h2
            · exact Or.inl (by simp only [zb', Equiv.apply_symm_apply]; exact h1.symm.trans huw_sf)
            · exact Or.inr (Or.inr ⟨by simp only [zb', Equiv.apply_symm_apply]; exact h2, huw_sf⟩)
          · let zw' : Fin SM1_raw.M.F := (SM0.M.toMap.deleteEdgeEquiv x).symm ⟨zw, hzw_se⟩
            have hzw'_lab : SM1_raw.M.lab zw' = some w := by
              change SM0.M.lab (SM0.M.toMap.deleteEdgeEquiv x zw').1 = some w; simp [zw', hzw]
            exact ⟨zb', zw', w, hzb'_lab, hwZD, hzw'_lab, (hsf_del zb' zw').mpr (Or.inl (by simpa [zb', zw'] using hsf0))⟩
      have hTri_raw : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, S.Adj a b → S.Adj b c → S.Adj c a →
          ∃ f_T : Fin SM1_raw.M.F,
            SM1_raw.M.faceLength f_T = 3 ∧
            (∀ w : Fin SM1_raw.M.F, SM1_raw.M.SameFace f_T w → ∃ u ∈ D, SM1_raw.M.lab w = some u) ∧
            SM1_raw.M.AppearsAround f_T [a, b, c] := by
        intro a ha b hb c hc hab hbc hca
        obtain ⟨f0, hfl0, hall0, happ0⟩ := hTri0 a ha b hb c hc hab hbc hca
        have hx_notD : ∀ u ∈ D, SM0.M.lab (SM0.M.t0 x) ≠ some u := fun u hu h =>
          (Finset.mem_sdiff.mp hw'_ZD).2 (Option.some.inj (hx2.symm.trans h) ▸ hu)
        obtain ⟨hsurv, _, _, hfl', happ', hnot_x, hnot_t2⟩ :=
          deleteEdge_preserves_D_face SM0.hvalid (Or.inr hx_notD) hall0 hcl
        let f_T' : Fin SM1_raw.M.F := (SM0.M.toMap.deleteEdgeEquiv x).symm ⟨f0, hsurv⟩
        refine ⟨f_T', hfl'.trans hfl0, fun w hsfw => ?_, happ' [a, b, c] happ0⟩
        rcases (hsf_del f_T' w).mp hsfw with h1 | ⟨h2, _⟩ | ⟨h2, _⟩
        · exact hall0 _ (by simpa [f_T'] using h1)
        · exact absurd (by simpa [f_T'] using h2) hnot_x
        · exact absurd (by simpa [f_T'] using h2) hnot_t2
      exact ⟨SM1', hInv_raw, hTri_raw⟩
  obtain ⟨SM2_raw, hInv2_raw, hTri2_raw⟩ := hdel_spokes (B.erase b₀).card (B.erase b₀) Finset.Subset.rfl rfl
  have hRemEmpty : ((B.erase b₀) \ (B.erase b₀)).attach.image (fun ⟨b, hb⟩ =>
      s(b, spokeTarget b (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hb).1))) = ∅ := by
    simp
  have hE2_eq : E_D ∪ E_tree ∪ ((B.erase b₀) \ (B.erase b₀)).attach.image (fun ⟨b, hb⟩ =>
      s(b, spokeTarget b (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hb).1))) = E_D ∪ E_tree := by
    rw [hRemEmpty, Finset.union_empty]
  let SM2 : SimpleEdgeMap (E_D ∪ E_tree) := SM2_raw.cast hE2_eq
  have hInv2 : ∀ b ∈ B.erase b₀, ∃ (z_b z_w : Fin SM2.M.F) (w : ℕ),
      SM2.M.lab z_b = some b ∧ w ∈ Z \ D ∧ SM2.M.lab z_w = some w ∧ SM2.M.SameFace z_b z_w := hInv2_raw
  have hTri2 : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, S.Adj a b → S.Adj b c → S.Adj c a →
      ∃ f_T : Fin SM2.M.F,
        SM2.M.faceLength f_T = 3 ∧
        (∀ w : Fin SM2.M.F, SM2.M.SameFace f_T w → ∃ u ∈ D, SM2.M.lab w = some u) ∧
        SM2.M.AppearsAround f_T [a, b, c] := hTri2_raw
  -- Step 4: In `SM2` (edges `E_D ∪ E_tree`), EVERY edge of `E_tree` is a bridge, so ALL flags at `Z \ D`
  -- lie on ONE single face `f_B_2 := SM2.M.t1 s₀` (which is an `S[D]`-flag at `b₀`), and EVERY `b ∈ B`
  -- has an `S[D]`-flag on `f_B_2`!
  have htree_bridge_SM2 : ∀ z : Fin SM2.M.F, ∀ u v, SM2.M.lab z = some u → SM2.M.lab (SM2.M.t0 z) = some v →
      s(u, v) ∈ E_tree → SM2.M.SameFace z (SM2.M.t2 z) := by
    intro z u v hu hv huv
    rw [← Map.isBridge_iff_sameFace_t2 SM2.hvalid.1 SM2.hχ z]
    intro hreach
    -- Show `u` and `v` would be reachable in `edgeSetGraph (E_tree.erase s(u, v))`, contradicting `hE_tree_bridge`!
    -- Project every vertex of `D` to `b₀`! Every edge of `E_D` collapses to `b₀ = b₀`, and every edge of `E_tree.erase s(u, v)` stays itself!
    let proj : ℕ → ℕ := fun x => if x ∈ D then b₀ else x
    have hproj_step : ∀ a b : Fin SM2.M.F, SM2.M.toMap.stepAvoidEdge z a b →
        ∀ pa pb, SM2.M.lab a = some pa → SM2.M.lab b = some pb →
        (edgeSetGraph (E_tree.erase s(u, v))).Reachable (proj pa) (proj pb) := by
      intro a b hab pa pb hpa hpb
      rcases hab with hvstep | ⟨rfl, hne_se⟩
      · have heq := Option.some.inj (hpa.symm.trans ((SM2.hvalid.lab_eq_of_sameVertex (Quot.sound hvstep)).trans hpb))
        subst heq; exact SimpleGraph.Reachable.refl _
      · obtain ⟨a1, b1, ha1, hb1, hne1, he1⟩ := SM2.hflag_edge a
        have hpa_eq : pa = a1 := Option.some.inj (hpa.symm.trans ha1)
        have hpb_eq : pb = b1 := Option.some.inj (hpb.symm.trans hb1)
        subst hpa_eq; subst hpb_eq
        rcases Finset.mem_union.mp he1 with hD | hT
        · obtain ⟨haD, hbD, _⟩ := (hED_iff pa pb).mp hD
          simp [proj, haD, hbD]
        · have hne_e : s(pa, pb) ≠ s(u, v) := by
            intro heq; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne_se (SM2.huniq z a pa pb hu hv (Or.inl ⟨ha1, hb1⟩))
            · exact hne_se (SM2.huniq z a pb pa hu hv (Or.inr ⟨ha1, hb1⟩))
          have hpa_p : proj pa = pa := by
            dsimp only [proj]; split_ifs with hD
            · rcases Finset.mem_insert.mp (hE_tree_valid pa pb hT).2.1 with rfl | hZD
              · rfl
              · exact absurd hD (Finset.mem_sdiff.mp hZD).2
            · rfl
          have hpb_p : proj pb = pb := by
            dsimp only [proj]; split_ifs with hD
            · rcases Finset.mem_insert.mp (hE_tree_valid pa pb hT).2.2.1 with rfl | hZD
              · rfl
              · exact absurd hD (Finset.mem_sdiff.mp hZD).2
            · rfl
          rw [hpa_p, hpb_p]
          exact (show (edgeSetGraph (E_tree.erase s(u, v))).Adj pa pb from
            ⟨hne1, Finset.mem_erase.mpr ⟨hne_e, hT⟩⟩).reachable
    have hproj_eqv : ∀ a b : Fin SM2.M.F, Relation.EqvGen (SM2.M.toMap.stepAvoidEdge z) a b →
        ∀ pa pb, SM2.M.lab a = some pa → SM2.M.lab b = some pb →
        (edgeSetGraph (E_tree.erase s(u, v))).Reachable (proj pa) (proj pb) := by
      intro a b h
      induction h with
      | refl c => intro pa pb h1 h2; rw [Option.some.inj (h1.symm.trans h2)]
      | rel c d hcd => exact hproj_step c d hcd
      | symm c d _ ih => intro pa pb h1 h2; exact (ih pb pa h2 h1).symm
      | trans c d e _ _ ih1 ih2 =>
        intro pa pe h1 h2
        obtain ⟨pd, _, hd, _, _, _⟩ := SM2.hflag_edge d
        exact (ih1 pa pd h1 hd).trans (ih2 pd pe hd h2)
    have hpu : proj u = u := by
      dsimp only [proj]; split_ifs with hD
      · rcases Finset.mem_insert.mp (hE_tree_valid u v huv).2.1 with rfl | hZD
        · rfl
        · exact absurd hD (Finset.mem_sdiff.mp hZD).2
      · rfl
    have hpv : proj v = v := by
      dsimp only [proj]; split_ifs with hD
      · rcases Finset.mem_insert.mp (hE_tree_valid u v huv).2.2.1 with rfl | hZD
        · rfl
        · exact absurd hD (Finset.mem_sdiff.mp hZD).2
      · rfl
    have hru := hproj_eqv z (SM2.M.t0 z) hreach u v hu hv
    rw [hpu, hpv] at hru
    exact hE_tree_bridge u v huv hru
  -- Now every flag at `Z \ D` is `SameFace` with `s₀`!
  obtain ⟨s₀, hs0_1, hs0_2⟩ := SM2.hedge_real b₀ w₀ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hall_ZD_sameFace : ∀ z : Fin SM2.M.F, ∀ w ∈ Z \ D, SM2.M.lab z = some w → SM2.M.SameFace s₀ z := by
    -- First, all flags at the SAME vertex `w ∈ Z \ D` are `SameFace` (since every edge at `w` is in `E_tree` → `SameFace y (t2 y)`!).
    have hsameV_sf : ∀ w ∈ Z \ D, ∀ a b : Fin SM2.M.F,
        SM2.M.lab a = some w → SM2.M.lab b = some w → SM2.M.SameFace a b := by
      intro w hw a b ha hb
      have hv := Map.sameVertex_iff_eqvGen.mp (SM2.hvalid.2.2 a b w ha hb)
      have hlab_v : ∀ c : Fin SM2.M.F, SM2.M.SameVertex a c → SM2.M.lab c = some w := fun c h =>
        (SM2.hvalid.lab_eq_of_sameVertex h).symm.trans ha
      suffices ∀ c d : Fin SM2.M.F, Relation.EqvGen SM2.M.toMap.vStep c d →
          SM2.M.SameVertex a c → SM2.M.SameFace c d from this a b hv (SM2.M.toMap.sameVertex_refl a)
      intro c d h
      induction h with
      | refl _ => intro _; exact SM2.M.toMap.sameFace_refl _
      | symm _ _ hcd ih => intro hac; exact (ih (hac.trans (Map.sameVertex_iff_eqvGen.mpr hcd.symm))).symm
      | trans _ _ _ h1 _ ih1 ih2 => intro hac; exact (ih1 hac).trans (ih2 (hac.trans (Map.sameVertex_iff_eqvGen.mpr h1)))
      | rel c d hcd =>
        intro hac
        rcases hcd with rfl | rfl
        · exact SM2.M.toMap.sameFace_t1 c
        · obtain ⟨u, v, hu, hv, _, he⟩ := SM2.hflag_edge c
          have hcw : u = w := Option.some.inj (hu.symm.trans (hlab_v c hac))
          subst hcw
          have hT : s(u, v) ∈ E_tree := by
            rcases Finset.mem_union.mp he with hD | hT
            · exact absurd ((hED_iff u v).mp hD).1 (Finset.mem_sdiff.mp hw).2
            · exact hT
          exact htree_bridge_SM2 c u v hu hv hT
    intro z w hw hzw
    obtain ⟨p⟩ := hET_conn.preconnected ⟨w₀, hw₀_ZD⟩ ⟨w, hw⟩
    have hwalk_sf : ∀ {a b : ((Z \ D : Finset ℕ) : Set ℕ)}
        (q : ((edgeSetGraph E_T).induce ((Z \ D : Finset ℕ) : Set ℕ)).Walk a b),
        ∀ fa fb : Fin SM2.M.F, SM2.M.lab fa = some a.1 → SM2.M.lab fb = some b.1 → SM2.M.SameFace fa fb := by
      intro a b q
      induction q with
      | @nil p0 => intro fa fb h1 h2; exact hsameV_sf p0.1 p0.2 fa fb h1 h2
      | @cons p1 p2 _ h12 rest ih =>
        intro fa fb h1 h2
        obtain ⟨e, he1, he2⟩ := SM2.hedge_real p1.1 p2.1 (Finset.mem_union_right _ (Finset.mem_insert_of_mem h12.2))
        exact (hsameV_sf p1.1 p1.2 fa e h1 he1).trans ((SM2.M.toMap.sameFace_t0 e).trans (ih (SM2.M.t0 e) fb he2 h2))
    exact (SM2.M.toMap.sameFace_t0 s₀).trans (hwalk_sf p (SM2.M.t0 s₀) z hs0_2 hzw)
  -- Pick an `S[D]`-flag `f_B_2` at `b₀` on the face of `s₀`!
  have ht1s0_not_se : ¬ SM2.M.SameEdge s₀ (SM2.M.t1 s₀) := by
    intro hse
    rcases (Map.sameEdge_iff SM2.hvalid.1).mp hse with h | h | h | h
    · exact SM2.hvalid.1.t1_ne s₀ h
    · have := (SM2.hvalid.2.1 s₀).1; rw [h, hs0_2, hs0_1] at this; exact hb₀w₀.ne (Option.some.inj this).symm
    · obtain ⟨d', hd', hb0d'⟩ := hD_has_nbr b₀ (PG.hB_sub hb₀)
      obtain ⟨e_d, hed1, hed2⟩ := SM2.hedge_real b₀ d' (Finset.mem_union_left _ ((hED_iff b₀ d').mpr ⟨PG.hB_sub hb₀, hd', hb0d'⟩))
      have hsv : SM2.M.SameVertex s₀ e_d := SM2.hvalid.2.2 s₀ e_d b₀ hs0_1 hed1
      have hcls : ∀ a b : Fin SM2.M.F, SM2.M.toMap.vStep a b →
          ((a = s₀ ∨ a = SM2.M.t2 s₀) ↔ (b = s₀ ∨ b = SM2.M.t2 s₀)) := by
        intro a b hab
        rcases hab with rfl | rfl
        · constructor
          · rintro (rfl | rfl)
            · exact Or.inr h
            · rw [← h, SM2.hvalid.1.t1_t1]; exact Or.inl rfl
          · rintro (h1 | h2)
            · right; rw [← h, ← h1, SM2.hvalid.1.t1_t1]
            · left; exact SM2.hvalid.1.t1_injective (h2.trans h.symm)
        · constructor
          · rintro (rfl | rfl)
            · exact Or.inr rfl
            · rw [SM2.hvalid.1.t2_t2]; exact Or.inl rfl
          · rintro (h1 | h2)
            · right; rw [← h1, SM2.hvalid.1.t2_t2]
            · left; exact SM2.hvalid.1.t2_injective h2
      have hed_in : e_d = s₀ ∨ e_d = SM2.M.t2 s₀ := by
        have hv := Map.sameVertex_iff_eqvGen.mp hsv
        have himp : ∀ a b, Relation.EqvGen SM2.M.toMap.vStep a b →
            ((a = s₀ ∨ a = SM2.M.t2 s₀) ↔ (b = s₀ ∨ b = SM2.M.t2 s₀)) := by
          intro a b hab; induction hab with
          | refl _ => exact Iff.rfl
          | rel c d hcd => exact hcls c d hcd
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact (himp s₀ e_d hv).mp (Or.inl rfl)
      rcases hed_in with rfl | rfl
      · rw [hs0_2] at hed2; exact (Finset.mem_sdiff.mp hw₀_ZD).2 (Option.some.inj hed2 ▸ hd')
      · rw [SM2.hvalid.1.t0_t2, (SM2.hvalid.2.1 (SM2.M.t0 s₀)).2, hs0_2] at hed2
        exact (Finset.mem_sdiff.mp hw₀_ZD).2 (Option.some.inj hed2 ▸ hd')
    · have := (SM2.hvalid.2.1 s₀).1
      rw [h, SM2.hvalid.1.t0_t2, (SM2.hvalid.2.1 (SM2.M.t0 s₀)).2, hs0_2, hs0_1] at this
      exact hb₀w₀.ne (Option.some.inj this).symm
  let f_B2 : Fin SM2.M.F := SM2.M.t1 s₀
  have hfB2_inED : ∃ u v, SM2.M.lab f_B2 = some u ∧ SM2.M.lab (SM2.M.t0 f_B2) = some v ∧ s(u, v) ∈ E_D := by
    obtain ⟨u, v, hu, hv, _, he⟩ := SM2.hflag_edge f_B2
    have hu_eq : u = b₀ := Option.some.inj (hu.symm.trans ((SM2.hvalid.2.1 s₀).1.trans hs0_1))
    rw [hu_eq] at hu he
    rcases Finset.mem_union.mp he with hD | hT
    · exact ⟨b₀, v, hu, hv, hD⟩
    · rcases Finset.mem_insert.mp hT with heq | hT'
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact absurd (SM2.huniq s₀ f_B2 b₀ w₀ hs0_1 hs0_2 (Or.inl ⟨hu, hv⟩)) ht1s0_not_se
        · exact absurd h1 hb₀w₀.ne
      · exact absurd (hET_valid b₀ v hT').1 hb₀_notZD
  have hB_on_fB2 : ∀ b ∈ B, ∃ z : Fin SM2.M.F, SM2.M.SameFace f_B2 z ∧ SM2.M.lab z = some b ∧
      ∃ u v, SM2.M.lab z = some u ∧ SM2.M.lab (SM2.M.t0 z) = some v ∧ s(u, v) ∈ E_D := by
    intro b hb
    by_cases hbb0 : b = b₀
    · subst hbb0
      obtain ⟨u, v, hu, hv, hD⟩ := hfB2_inED
      exact ⟨f_B2, SM2.M.toMap.sameFace_refl _, (SM2.hvalid.2.1 s₀).1.trans hs0_1, u, v, hu, hv, hD⟩
    · obtain ⟨zb, zw, w, hzb, hwZD, hzw, hsf⟩ := hInv2 b (Finset.mem_erase.mpr ⟨hbb0, hb⟩)
      have hsf_s0 : SM2.M.SameFace s₀ zb := (hall_ZD_sameFace zw w hwZD hzw).trans hsf.symm
      obtain ⟨u, v, hu, hv, _, he⟩ := SM2.hflag_edge zb
      have hu_eq : u = b := Option.some.inj (hu.symm.trans hzb)
      rw [hu_eq] at hu he
      have hED_zb : s(b, v) ∈ E_D := by
        rcases Finset.mem_union.mp he with hD | hT
        · exact hD
        · exfalso
          rcases Finset.mem_insert.mp (hE_tree_valid b v hT).2.1 with h1 | h2
          · exact hbb0 h1
          · exact (Finset.mem_sdiff.mp h2).2 (PG.hB_sub hb)
      exact ⟨zb, (SM2.M.toMap.sameFace_t1 s₀).symm.trans hsf_s0, hzb, b, v, hu, hv, hED_zb⟩
  -- Step 5: Prune `E_tree` leaf-by-leaf via `Map.deleteEdge_of_pendant`!
  have hprune : ∀ (k : ℕ) (E_rem : Finset (Sym2 ℕ)), E_rem ⊆ E_tree → E_rem.card = k →
      ∀ (SM : SimpleEdgeMap (E_D ∪ E_rem)) (f_cur : Fin SM.M.F),
        (∃ u v, SM.M.lab f_cur = some u ∧ SM.M.lab (SM.M.t0 f_cur) = some v ∧ s(u, v) ∈ E_D) →
        (∀ b ∈ B, ∃ z : Fin SM.M.F, SM.M.SameFace f_cur z ∧ SM.M.lab z = some b ∧
          ∃ u v, SM.M.lab z = some u ∧ SM.M.lab (SM.M.t0 z) = some v ∧ s(u, v) ∈ E_D) →
        (∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, S.Adj a b → S.Adj b c → S.Adj c a →
          ∃ f_T : Fin SM.M.F, ¬ SM.M.SameFace f_cur f_T ∧
            SM.M.faceLength f_T = 3 ∧
            (∀ w : Fin SM.M.F, SM.M.SameFace f_T w → ∃ u ∈ D, SM.M.lab w = some u) ∧
            SM.M.AppearsAround f_T [a, b, c]) →
        ∃ (SM_D : SimpleEdgeMap E_D) (f_B : Fin SM_D.M.F),
          (∀ b ∈ B, ∃ z : Fin SM_D.M.F, SM_D.M.SameFace f_B z ∧ SM_D.M.lab z = some b) ∧
          (∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, S.Adj a b → S.Adj b c → S.Adj c a →
            ∃ f_T : Fin SM_D.M.F, ¬ SM_D.M.SameFace f_B f_T ∧
              SM_D.M.faceLength f_T = 3 ∧ SM_D.M.AppearsAround f_T [a, b, c]) := by
    intro k
    induction k with
    | zero =>
      intro E_rem _ hcard SM f_cur _ hB_on hTri
      have hE0 : E_rem = ∅ := Finset.card_eq_zero.mp hcard
      subst hE0
      let SM_D : SimpleEdgeMap E_D := SM.cast (Finset.union_empty E_D)
      refine ⟨SM_D, f_cur, ?_, ?_⟩
      · intro b hb; obtain ⟨z, hsf, hl, _⟩ := hB_on b hb; exact ⟨z, hsf, hl⟩
      · intro a ha b hb c hc hab hbc hca
        obtain ⟨f_T, hnf, hfl, _, happ⟩ := hTri a ha b hb c hc hab hbc hca
        exact ⟨f_T, hnf, hfl, happ⟩
    | succ k ih =>
      intro E_rem hsub hcard SM f_cur hf_inED hB_on hTri
      have hne : E_rem.Nonempty := Finset.card_pos.mp (by wr_omega)
      obtain ⟨v, hvZD, w, hw_in, hvw_rem, hv_uniq⟩ :=
        exists_leaf_of_forest hb₀_notZD hsub hne
          (fun a b hab => let h := hE_tree_valid a b hab; ⟨h.1, h.2.1, h.2.2.1⟩) hE_tree_bridge
      obtain ⟨x, hx1, hx2⟩ := SM.hedge_real v w (Finset.mem_union_right _ hvw_rem)
      -- `v ∈ Z \ D` has NO `E_D`-edges and a UNIQUE `E_rem`-edge `s(v, w)`, so `x` is pendant at `v`!
      have hx_pend : SM.M.t1 x = SM.M.t2 x := by
        have hse_t1 : SM.M.SameEdge x (SM.M.t1 x) := by
          obtain ⟨u1, v1, hu1, hv1, _, he1⟩ := SM.hflag_edge (SM.M.t1 x)
          have hu1_eq : u1 = v := Option.some.inj (hu1.symm.trans ((SM.hvalid.2.1 x).1.trans hx1))
          rw [hu1_eq] at hu1 he1
          have hv1_rem : s(v, v1) ∈ E_rem := by
            rcases Finset.mem_union.mp he1 with hD | hR
            · exact absurd ((hED_iff v v1).mp hD).1 (Finset.mem_sdiff.mp hvZD).2
            · exact hR
          have hv1_eq : v1 = w := hv_uniq v1 hv1_rem
          rw [hv1_eq] at hv1
          exact SM.huniq x (SM.M.t1 x) v w hx1 hx2 (Or.inl ⟨hu1, hv1⟩)
        rcases (Map.sameEdge_iff SM.hvalid.1).mp hse_t1 with h | h | h | h
        · exact absurd h (SM.hvalid.1.t1_ne x)
        · exfalso; have := (SM.hvalid.2.1 x).1; rw [h, hx2, hx1] at this
          exact (hE_tree_valid v w (hsub hvw_rem)).1 (Option.some.inj this).symm
        · exact h
        · exfalso; have := (SM.hvalid.2.1 x).1
          rw [h, SM.hvalid.1.t0_t2, (SM.hvalid.2.1 (SM.M.t0 x)).2, hx2, hx1] at this
          exact (hE_tree_valid v w (hsub hvw_rem)).1 (Option.some.inj this).symm
      have hE2 : 2 ≤ Nat.card (Quot SM.M.toMap.eStep) := SM.card_eStep_ge_two
        (le_trans hED_card_ge2 (Finset.card_le_card Finset.subset_union_left))
      obtain ⟨hcl, _, hsf_del, _, hχ_del, _⟩ :=
        Map.deleteEdge_of_pendant SM.hvalid.1 x hE2 (Or.inl hx_pend)
      have hErase_eq : (E_D ∪ E_rem).erase s(v, w) = E_D ∪ E_rem.erase s(v, w) := by
        ext e; simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hne, hD | hR⟩
          · exact Or.inl hD
          · exact Or.inr ⟨hne, hR⟩
        · rintro (hD | ⟨hne, hR⟩)
          · refine ⟨fun heq => ?_, Or.inl hD⟩
            rw [heq] at hD; exact (Finset.mem_sdiff.mp hvZD).2 ((hED_iff v w).mp hD).1
          · exact ⟨hne, Or.inr hR⟩
      let SM_raw := SM.del hx1 hx2 hcl (hχ_del.trans SM.hχ)
      have hsurv_of_ED : ∀ z : Fin SM.M.F,
          (∃ a b, SM.M.lab z = some a ∧ SM.M.lab (SM.M.t0 z) = some b ∧ s(a, b) ∈ E_D) →
          ¬ SM.M.SameEdge x z := by
        rintro z ⟨a, b, ha, hb, hab⟩ hse
        have haD := ((hED_iff a b).mp hab).1
        have hbD := ((hED_iff a b).mp hab).2.1
        rcases (Map.sameEdge_iff SM.hvalid.1).mp hse with rfl | rfl | rfl | rfl
        · rw [hx1] at ha; exact (Finset.mem_sdiff.mp hvZD).2 (Option.some.inj ha ▸ haD)
        · rw [SM.hvalid.1.t0_t0, hx1] at hb; exact (Finset.mem_sdiff.mp hvZD).2 (Option.some.inj hb ▸ hbD)
        · rw [(SM.hvalid.2.1 x).2, hx1] at ha; exact (Finset.mem_sdiff.mp hvZD).2 (Option.some.inj ha ▸ haD)
        · rw [SM.hvalid.1.t0_t0, (SM.hvalid.2.1 x).2, hx1] at hb
          exact (Finset.mem_sdiff.mp hvZD).2 (Option.some.inj hb ▸ hbD)
      have hf_surv : ¬ SM.M.SameEdge x f_cur := hsurv_of_ED f_cur hf_inED
      let f_cur' : Fin SM_raw.M.F := (SM.M.toMap.deleteEdgeEquiv x).symm ⟨f_cur, hf_surv⟩
      have hf'_inED : ∃ a b, SM_raw.M.lab f_cur' = some a ∧ SM_raw.M.lab (SM_raw.M.t0 f_cur') = some b ∧ s(a, b) ∈ E_D := by
        obtain ⟨a, b, ha, hb, hab⟩ := hf_inED
        refine ⟨a, b, ?_, ?_, hab⟩
        · change SM.M.lab (SM.M.toMap.deleteEdgeEquiv x f_cur').1 = some a; simp [f_cur', ha]
        · change SM.M.lab (SM.M.toMap.deleteEdgeEquiv x ((SM.M.toMap.deleteEdge x).t0 f_cur')).1 = some b
          rw [Map.deleteEdgeEquiv_t0]; simp [hb]
      have hB_on' : ∀ b ∈ B, ∃ z : Fin SM_raw.M.F, SM_raw.M.SameFace f_cur' z ∧ SM_raw.M.lab z = some b ∧
          ∃ a c, SM_raw.M.lab z = some a ∧ SM_raw.M.lab (SM_raw.M.t0 z) = some c ∧ s(a, c) ∈ E_D := by
        intro b hb
        obtain ⟨z, hsf, hlb, a, c, ha, hc, hac⟩ := hB_on b hb
        have hz_surv : ¬ SM.M.SameEdge x z := hsurv_of_ED z ⟨a, c, ha, hc, hac⟩
        let z' : Fin SM_raw.M.F := (SM.M.toMap.deleteEdgeEquiv x).symm ⟨z, hz_surv⟩
        refine ⟨z', (hsf_del f_cur' z').mpr (by simpa [f_cur', z'] using hsf),
          by change SM.M.lab (SM.M.toMap.deleteEdgeEquiv x z').1 = some b; simp [z', hlb],
          a, c, by change SM.M.lab (SM.M.toMap.deleteEdgeEquiv x z').1 = some a; simp [z', ha],
          by change SM.M.lab (SM.M.toMap.deleteEdgeEquiv x ((SM.M.toMap.deleteEdge x).t0 z')).1 = some c
             rw [Map.deleteEdgeEquiv_t0]; simp [hc], hac⟩
      have hTri' : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, S.Adj a b → S.Adj b c → S.Adj c a →
          ∃ f_T : Fin SM_raw.M.F, ¬ SM_raw.M.SameFace f_cur' f_T ∧
            SM_raw.M.faceLength f_T = 3 ∧
            (∀ z : Fin SM_raw.M.F, SM_raw.M.SameFace f_T z → ∃ u ∈ D, SM_raw.M.lab z = some u) ∧
            SM_raw.M.AppearsAround f_T [a, b, c] := by
        intro a ha b hb c hc hab hbc hca
        obtain ⟨f0, hnf0, hfl0, hall0, happ0⟩ := hTri a ha b hb c hc hab hbc hca
        have hx_notD : ∀ u ∈ D, SM.M.lab x ≠ some u := fun u hu h =>
          (Finset.mem_sdiff.mp hvZD).2 (Option.some.inj (hx1.symm.trans h) ▸ hu)
        obtain ⟨hsurv, _, _, hfl', happ', _, _⟩ :=
          deleteEdge_preserves_D_face SM.hvalid (Or.inl hx_notD) hall0 hcl
        let f_T' : Fin SM_raw.M.F := (SM.M.toMap.deleteEdgeEquiv x).symm ⟨f0, hsurv⟩
        refine ⟨f_T', fun h => hnf0 (by simpa [f_cur', f_T'] using (hsf_del f_cur' f_T').mp h),
          hfl'.trans hfl0, fun z hsfz => hall0 _ (by simpa [f_T'] using (hsf_del f_T' z).mp hsfz),
          happ' [a, b, c] happ0⟩
      let SM_next : SimpleEdgeMap (E_D ∪ E_rem.erase s(v, w)) := SM_raw.cast hErase_eq
      exact ih (E_rem.erase s(v, w)) ((Finset.erase_subset _ _).trans hsub)
        (by rw [Finset.card_erase_of_mem hvw_rem]; wr_omega) SM_next f_cur' hf'_inED hB_on' hTri'
  -- Notice `f_B2` is NOT in any `S[D]`-triangle face `f_T` (since `f_B2` is `SameFace` with `s₀` whose `t0` is `w₀ ∉ D`!)
  have hTri2_off_fB2 : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, S.Adj a b → S.Adj b c → S.Adj c a →
      ∃ f_T : Fin SM2.M.F, ¬ SM2.M.SameFace f_B2 f_T ∧
        SM2.M.faceLength f_T = 3 ∧
        (∀ w : Fin SM2.M.F, SM2.M.SameFace f_T w → ∃ u ∈ D, SM2.M.lab w = some u) ∧
        SM2.M.AppearsAround f_T [a, b, c] := by
    intro a ha b hb c hc hab hbc hca
    obtain ⟨f_T, hfl, hall, happ⟩ := hTri2 a ha b hb c hc hab hbc hca
    refine ⟨f_T, fun hsf => ?_, hfl, hall, happ⟩
    have hsf_t0 : SM2.M.SameFace f_T (SM2.M.t0 s₀) :=
      hsf.symm.trans ((SM2.M.toMap.sameFace_t1 s₀).symm.trans (SM2.M.toMap.sameFace_t0 s₀))
    obtain ⟨u, huD, hlu⟩ := hall (SM2.M.t0 s₀) hsf_t0
    exact (Finset.mem_sdiff.mp hw₀_ZD).2 (Option.some.inj (hs0_2.symm.trans hlu) ▸ huD)
  obtain ⟨SM_D, f_B, hB_on_D, hTri_D⟩ :=
    hprune E_tree.card E_tree Finset.Subset.rfl rfl SM2 f_B2 hfB2_inED hB_on_fB2 hTri2_off_fB2
  refine ⟨SM_D, f_B, ?_, hB_on_D, hTri_D⟩
  intro v
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨a, _, ha, _, _, hab⟩ := SM_D.hflag_edge z
    exact (Option.some.inj (hz.symm.trans ha)) ▸ ((hED_iff a _).mp hab).1
  · intro hvD
    obtain ⟨d', hd', hdd'⟩ := hD_has_nbr v hvD
    obtain ⟨z, hz, _⟩ := SM_D.hedge_real v d' ((hED_iff v d').mpr ⟨hvD, hd', hdd'⟩)
    exact ⟨z, hz⟩

/-! ## Section 4: Extracting `B_list`, `addRimCycle`, and `DiskPlaneGraphData` -/

/-- Extract a `Nodup` list `B_list` of all elements of `B` in their first-occurrence cyclic order
around face `f_B`. -/
private theorem extract_B_list {M : NodeMap} (hM : M.IsValid) {f_B : Fin M.F} {B : Finset ℕ}
    (hB_ne : B.Nonempty)
    (hB_on : ∀ b ∈ B, ∃ z : Fin M.F, M.SameFace f_B z ∧ M.lab z = some b) :
    ∃ B_list : List ℕ,
      1 ≤ B_list.length ∧ B_list.Nodup ∧ B_list.toFinset = B ∧ M.AppearsAround f_B B_list := by
  classical
  have hB_orbit : ∀ b ∈ B, ∃ k < M.faceLength f_B, M.lab (M.faceStep^[k] f_B) = some b := by
    intro b hb
    obtain ⟨z, hsf, hz⟩ := hB_on b hb
    rcases hM.1.corner_orbit_split hsf with ⟨horb, _⟩ | ⟨_, horb⟩
    · obtain ⟨k, hk, heq⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit horb
      exact ⟨k, hk, heq ▸ hz⟩
    · obtain ⟨k, hk, heq⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit horb
      exact ⟨k, hk, heq ▸ ((hM.2.1 z).1.trans hz)⟩
  let firstPos : ∀ b, b ∈ B → ℕ := fun b hb => Nat.find (hB_orbit b hb)
  have hfp_spec : ∀ b (hb : b ∈ B), firstPos b hb < M.faceLength f_B ∧
      M.lab (M.faceStep^[firstPos b hb] f_B) = some b := fun b hb => Nat.find_spec (hB_orbit b hb)
  let idxSet : Finset ℕ := B.attach.image fun ⟨b, hb⟩ => firstPos b hb
  let sortedIdx : List ℕ := idxSet.sort (· ≤ ·)
  let B_list : List ℕ := sortedIdx.map fun k => (M.lab (M.faceStep^[k] f_B)).getD 0
  have hsort_mem : ∀ k, k ∈ sortedIdx ↔ k ∈ idxSet := fun k => Finset.mem_sort (· ≤ ·)
  have hsort_nd : sortedIdx.Nodup := Finset.sort_nodup idxSet (· ≤ ·)
  have hsort_sorted : sortedIdx.Pairwise (· < ·) := by
    have hle : sortedIdx.Pairwise (· ≤ ·) := Finset.pairwise_sort idxSet (· ≤ ·)
    exact (List.Pairwise.and hle hsort_nd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hfp_inj : ∀ k ∈ sortedIdx, ∃ b ∈ B, M.lab (M.faceStep^[k] f_B) = some b ∧ k < M.faceLength f_B := by
    intro k hk
    obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_image.mp ((hsort_mem k).mp hk)
    exact ⟨b, hb, (hfp_spec b hb).2, (hfp_spec b hb).1⟩
  have hB_list_nd : B_list.Nodup := by
    refine List.Nodup.map_on ?_ hsort_nd
    intro k1 hk1 k2 hk2 heq
    obtain ⟨b1, hb1, hl1, _⟩ := hfp_inj k1 hk1
    obtain ⟨b2, hb2, hl2, _⟩ := hfp_inj k2 hk2
    have hb_eq : b1 = b2 := by
      have h1 : (M.lab (M.faceStep^[k1] f_B)).getD 0 = b1 := by rw [hl1]; rfl
      have h2 : (M.lab (M.faceStep^[k2] f_B)).getD 0 = b2 := by rw [hl2]; rfl
      wr_omega
    subst hb_eq
    obtain ⟨⟨b1', hb1'⟩, _, hk1_eq⟩ := Finset.mem_image.mp ((hsort_mem k1).mp hk1)
    obtain ⟨⟨b2', hb2'⟩, _, hk2_eq⟩ := Finset.mem_image.mp ((hsort_mem k2).mp hk2)
    dsimp only at hk1_eq hk2_eq
    have h1' : b1' = b1 := Option.some.inj ((hfp_spec b1' hb1').2.symm.trans (hk1_eq.symm ▸ hl1))
    have h2' : b2' = b1 := Option.some.inj ((hfp_spec b2' hb2').2.symm.trans (hk2_eq.symm ▸ hl2))
    subst h1'; subst h2'
    exact hk1_eq.symm.trans hk2_eq
  have hB_list_set : B_list.toFinset = B := by
    ext b
    simp only [B_list, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨b', hb', hl', _⟩ := hfp_inj k hk
      rw [hl']; exact hb'
    · intro hb
      refine ⟨firstPos b hb, (hsort_mem _).mpr (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
      rw [(hfp_spec b hb).2]; rfl
  have hB_list_len : 1 ≤ B_list.length := by
    obtain ⟨b, hb⟩ := hB_ne
    have hmem : b ∈ B_list := List.mem_toFinset.mp (hB_list_set.symm ▸ hb)
    exact List.length_pos_iff_exists_mem.mpr ⟨b, hmem⟩
  have hB_app : M.AppearsAround f_B B_list := by
    let pos : Fin B_list.length → ℕ := fun i => sortedIdx[i.1]'(by simpa [B_list] using i.2)
    refine ⟨f_B, M.toMap.sameFace_refl _, pos, ?_, ?_, ?_⟩
    · intro i j hij
      exact List.pairwise_iff_getElem.mp hsort_sorted i.1 j.1 (by simpa [B_list] using i.2)
        (by simpa [B_list] using j.2) hij
    · intro i
      exact (hfp_inj _ (List.getElem_mem _)).choose_spec.2.2
    · intro i
      obtain ⟨b, _, hl, _⟩ := hfp_inj (pos i) (List.getElem_mem _)
      change M.lab (M.faceStep^[pos i] f_B) = some (B_list[i.1]'i.2)
      simp only [B_list, List.getElem_map]
      change M.lab (M.faceStep^[pos i] f_B) = some ((M.lab (M.faceStep^[pos i] f_B)).getD 0)
      rw [hl]; rfl
  exact ⟨B_list, hB_list_len, hB_list_nd, hB_list_set, hB_app⟩

@[expose] public section

/-- Bundled disk `PlaneGraph` `Γ` on `PG.D ∪ Fresh` with bounding outer cycle `C_outer` on
`PG.B ∪ Fresh` (`4 ≤ C_outer.length`), matching `S[PG.D]` inside `PG.D` and preserving every
`S[PG.D]`-triangle face as a finite triangular face of `Γ`. -/
structure DiskPlaneGraphData {G_clean : Graph} {q : ℕ}
    {W : Wall G_clean (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16)}
    (PG : PublicGridData W) (freshBase : ℕ) where
  /-- The disk plane graph `Γ`. -/
  Γ : PlaneGraph
  /-- Bounding outer cycle `C_outer` of `Γ`. -/
  C_outer : List (Fin Γ.map.F)
  /-- Fresh rim vertices `≥ freshBase` added outside `PG.D`. -/
  Fresh : Finset ℕ
  /-- Every fresh vertex is at least `freshBase`. -/
  hFresh_ge : ∀ u ∈ Fresh, freshBase ≤ u
  /-- Vertex set of `Γ` is `PG.D ∪ Fresh`. -/
  hΓ_verts : Γ.verts = PG.D ∪ Fresh
  /-- `C_outer` bounds `Γ.outerFace`. -/
  hC_bounds : Γ.BoundsOuterFace C_outer
  /-- Vertices of `C_outer` are exactly `PG.B ∪ Fresh`. -/
  hC_verts : ∀ v, Γ.OnCycleVert C_outer v ↔ v ∈ PG.B ∪ Fresh
  /-- Vertices on `Γ.outerFace` are exactly `PG.B ∪ Fresh`. -/
  hC_onOuter : ∀ v, Γ.OnOuterFace v ↔ v ∈ PG.B ∪ Fresh
  /-- Inside `PG.D`, `Γ.adj` agrees with the public torso `S`. -/
  hΓ_adj_D : ∀ u ∈ PG.D, ∀ v ∈ PG.D,
    Γ.adj.Adj u v ↔ (setTorso W.compassSociety.graph PG.Z).Adj u v
  /-- Every edge of `Γ` touching `Fresh` has both endpoints in `PG.B ∪ Fresh`. -/
  hΓ_adj_fresh : ∀ u v, Γ.adj.Adj u v → (u ∈ Fresh ∨ v ∈ Fresh) →
    u ∈ PG.B ∪ Fresh ∧ v ∈ PG.B ∪ Fresh
  /-- Every fresh vertex reaches `PG.B` along `C_outer` inside `PG.B ∪ Fresh`. -/
  hC_conn_fresh : ∀ u ∈ Fresh, ∃ b ∈ PG.B, ∃ w : Γ.adj.Walk u b,
    ∀ x ∈ w.support, x ∈ PG.B ∪ Fresh
  /-- Every `S[PG.D]`-triangle `{a, b, c}` bounds a finite triangular face of `Γ`. -/
  hΓ_tri : ∀ a ∈ PG.D, ∀ b ∈ PG.D, ∀ c ∈ PG.D,
    (setTorso W.compassSociety.graph PG.Z).Adj a b →
    (setTorso W.compassSociety.graph PG.Z).Adj b c →
    (setTorso W.compassSociety.graph PG.Z).Adj c a →
    Γ.HasFiniteTriangleFace a b c

end

set_option maxHeartbeats 800000 in
/-- **Build the disk `PlaneGraph` `Γ` for `S[PG.D]` (the apex-or-folio step of Lemma 14.1):**
Given `PG : PublicGridData W` and any `freshBase` strictly above every vertex of `PG.D`,
constructs `DiskPlaneGraphData PG freshBase`. -/
public theorem build_disk_planeGraph {G_clean : Graph} {q : ℕ}
    {W : Wall G_clean (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16)}
    (PG : PublicGridData W) (freshBase : ℕ) (hfresh : ∀ v ∈ PG.D, v < freshBase) :
    Nonempty (DiskPlaneGraphData PG freshBase) := by
  classical
  let S := setTorso W.compassSociety.graph PG.Z
  let D := PG.D
  let B := PG.B
  let E_D : Finset (Sym2 ℕ) := ((D ×ˢ D).filter fun p => S.Adj p.1 p.2).image fun p => s(p.1, p.2)
  have hED_iff : ∀ u v, s(u, v) ∈ E_D ↔ u ∈ D ∧ v ∈ D ∧ S.Adj u v := by
    intro u v
    simp only [E_D, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, hb, hab⟩
      · exact ⟨hb, ha, hab.symm⟩
    · rintro ⟨hu, hv, huv⟩
      exact ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩
  -- 1. Peel and prune `PG.ED` to `SM_D` on `E_D` with face `f_B` touching all of `B`.
  obtain ⟨SM_D, f_B, hMD_nodes, hB_on, hTri_D⟩ := peel_and_prune_to_D PG
  -- 2. Extract cyclic `Nodup` boundary list `B_list` around `f_B`.
  obtain ⟨B_list, hBl_len, hBl_nd, hBl_set, hBl_app⟩ := extract_B_list SM_D.hvalid PG.hB_ne hB_on
  -- 3. Sprout fresh labeled leaves (`≥ freshBase`) into `f_B` to get `ω` (`4 ≤ ω.length`, `ω.Nodup`).
  obtain ⟨M_sp, emb_sp, f_B', ω, Fresh, hspv, hspχ, hFr_ge, hspN, hspl, hspt0, hspt2, hspsv,
    hspse, hω4, hωnd, hωset, hωedge_fr, hωapp, hsf_sp, hspu⟩ :=
    sproutLeavesOnB SM_D.hvalid SM_D.hχ hBl_len hBl_nd hBl_app (fun v hv => hfresh v ((hMD_nodes v).mp hv))
  -- 4. Carve the rim cycle on `ω` via `NodeMap.addRimCycle`!
  obtain ⟨M_rim, emb_rim, f_out', hrimv, hrimχ, hrimN, hriml, hrimt0, hrimt2, hrimsv, hrimse,
    hrimu, hfl_out, happ_out, hrim_vdisj, hrim_edisj, hrim_fdisj⟩ :=
    M_sp.addRimCycle hspv hω4 hωnd hωapp
  let emb : Fin SM_D.M.F ↪ Fin M_rim.F := emb_sp.trans emb_rim
  have hemb_l : ∀ z, M_rim.lab (emb z) = SM_D.M.lab z := fun z => (hriml _).trans (hspl z)
  have hemb_t0 : ∀ z, M_rim.t0 (emb z) = emb (SM_D.M.t0 z) := fun z => (hrimt0 _).trans (congrArg emb_rim (hspt0 z))
  have hemb_t2 : ∀ z, M_rim.t2 (emb z) = emb (SM_D.M.t2 z) := fun z => (hrimt2 _).trans (congrArg emb_rim (hspt2 z))
  have hemb_se : ∀ a b, M_rim.SameEdge (emb a) (emb b) ↔ SM_D.M.SameEdge a b := fun a b =>
    (hrimse _ _).trans (hspse a b)
  -- Characterize the labels along `f_out'`: `happ_out : M_rim.AppearsAround f_out' ω` and `faceLength f_out' = ω.length`!
  obtain ⟨r_out, hsf_rout, pos_out, hmono_out, hlt_out, hlab_out⟩ := happ_out
  have hfl_rout : M_rim.faceLength r_out = ω.length :=
    (hrimv.1.faceLength_eq_of_sameFace hsf_rout).trans hfl_out
  have hpos_out_eq : ∀ i : Fin ω.length, pos_out i = i.1 := by
    have hge : ∀ i : Fin ω.length, i.1 ≤ pos_out i := by
      intro ⟨i, hi⟩
      induction i with
      | zero => dsimp only; wr_omega
      | succ i ih =>
        have h1 := ih (by wr_omega)
        have h2 := hmono_out (show (⟨i, by wr_omega⟩ : Fin ω.length) < ⟨i + 1, hi⟩ from Fin.mk_lt_mk.mpr (by wr_omega))
        dsimp only at h1 ⊢; wr_omega
    have hle : ∀ d (i : Fin ω.length), i.1 + d = ω.length → pos_out i + d ≤ ω.length := by
      intro d
      induction d with
      | zero => intro i hi; wr_omega
      | succ d ih =>
        intro i hi
        by_cases hlast : i.1 + 1 = ω.length
        · have := hlt_out i; rw [hfl_rout] at this; wr_omega
        · have hnext := ih ⟨i.1 + 1, by wr_omega⟩ (by change i.1 + 1 + d = ω.length; wr_omega)
          have h2 := hmono_out (show i < ⟨i.1 + 1, by wr_omega⟩ from Fin.mk_lt_mk.mpr (by wr_omega))
          wr_omega
    intro i
    have h1 := hge i
    have h2 := hle (ω.length - i.1) i (by wr_omega)
    wr_omega
  have hrout_lab : ∀ i : Fin ω.length, M_rim.lab (M_rim.faceStep^[i.1] r_out) = some ω[i] := fun i => by
    have := hlab_out i; rwa [hpos_out_eq i] at this
  have hrout_t0_lab : ∀ i : Fin ω.length,
      M_rim.lab (M_rim.t0 (M_rim.faceStep^[i.1] r_out)) =
        some (ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (by wr_omega))) := by
    intro i
    have h1 : M_rim.lab (M_rim.t0 (M_rim.faceStep^[i.1] r_out)) =
        M_rim.lab (M_rim.faceStep (M_rim.faceStep^[i.1] r_out)) := (hrimv.2.1 _).1.symm
    rw [h1, ← Function.iterate_succ_apply' M_rim.faceStep i.1 r_out,
      ← M_rim.toMap.faceStep_iterate_mod_faceLength r_out (i.1 + 1), hfl_rout]
    exact hrout_lab ⟨(i.1 + 1) % ω.length, Nat.mod_lt _ (by wr_omega)⟩
  -- Every rim flag `faceStep^[i] r_out` is `SameEdge` with `faceStep^[j] f_out'` for some `j`, hence disjoint from `emb_rim`!
  have hrout_edisj : ∀ (i : Fin ω.length) (z : Fin M_sp.F),
      ¬ M_rim.SameEdge (M_rim.faceStep^[i.1] r_out) (emb_rim z) := by
    intro i z hse
    have hsf_i : M_rim.SameFace f_out' (M_rim.faceStep^[i.1] r_out) :=
      hsf_rout.trans (M_rim.toMap.sameFace_faceStep_iterate r_out i.1)
    rcases hrimv.1.sameFace_iff_orbits.mp hsf_i with horb | horb
    · obtain ⟨j, hj, heq⟩ := hrimv.1.exists_lt_faceLength_of_sameFaceOrbit horb
      rw [hfl_out] at hj
      exact hrim_edisj ⟨j, hj⟩ z (heq ▸ hse)
    · have horb_t0 : M_rim.SameFaceOrbit f_out' (M_rim.t0 (M_rim.faceStep^[i.1] r_out)) :=
        hrimv.1.sameFaceOrbit_t0_iff.mp horb
      obtain ⟨j, hj, heq⟩ := hrimv.1.exists_lt_faceLength_of_sameFaceOrbit horb_t0
      rw [hfl_out] at hj
      exact hrim_edisj ⟨j, hj⟩ z (heq ▸ ((M_rim.toMap.sameEdge_t0 _).symm.trans hse))
  -- Define `BaseMap` `bmap` on `M_rim` where `real z` iff `z` lies on an `E_D`-edge OR a rim edge of `r_out`!
  let isRimEdge (z : Fin M_rim.F) : Prop :=
    ∃ i : Fin ω.length, M_rim.SameEdge z (M_rim.faceStep^[i.1] r_out)
  let isDEdge (z : Fin M_rim.F) : Prop :=
    ∃ w : Fin SM_D.M.F, M_rim.SameEdge z (emb w)
  let bmap : BaseMap :=
    { toNodeMap := M_rim
      real := fun z => decide (isRimEdge z ∨ isDEdge z) }
  have hDisj_D_Fr : Disjoint D Fresh := by
    rw [Finset.disjoint_left]; intro x hxD hxF
    have h1 := hfresh x hxD; have h2 := hFr_ge x hxF; wr_omega
  have hωset_eq : ω.toFinset = B ∪ Fresh := by rw [hωset, hBl_set]
  have hrim_ends : ∀ (z : Fin M_rim.F) (i : Fin ω.length),
      M_rim.SameEdge z (M_rim.faceStep^[i.1] r_out) →
      let u := ω[i.1]'i.2
      let v := ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (by wr_omega))
      (M_rim.lab z = some u ∧ M_rim.lab (M_rim.t0 z) = some v) ∨
      (M_rim.lab z = some v ∧ M_rim.lab (M_rim.t0 z) = some u) := by
    intro z i hse
    rcases (Map.sameEdge_iff hrimv.1).mp hse.symm with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hrout_lab i, hrout_t0_lab i⟩
    · exact Or.inr ⟨hrout_t0_lab i, by rw [hrimv.1.t0_t0]; exact hrout_lab i⟩
    · exact Or.inl ⟨(hrimv.2.1 _).2.trans (hrout_lab i),
        by rw [hrimv.1.t0_t2, (hrimv.2.1 _).2]; exact hrout_t0_lab i⟩
    · exact Or.inr ⟨by rw [hrimv.1.t0_t2, (hrimv.2.1 _).2]; exact hrout_t0_lab i,
        by rw [hrimv.1.t0_t0, (hrimv.2.1 _).2]; exact hrout_lab i⟩
  have hD_ends : ∀ (z : Fin M_rim.F) (w : Fin SM_D.M.F),
      M_rim.SameEdge z (emb w) →
      ∃ u v, M_rim.lab z = some u ∧ M_rim.lab (M_rim.t0 z) = some v ∧ u ∈ D ∧ v ∈ D ∧ S.Adj u v := by
    intro z w hse
    obtain ⟨a, b, ha, hb, _, hab⟩ := SM_D.hflag_edge w
    obtain ⟨haD, hbD, hSab⟩ := (hED_iff a b).mp hab
    have hl_emb : M_rim.lab (emb w) = some a := (hemb_l w).trans ha
    have hl_t0 : M_rim.lab (M_rim.t0 (emb w)) = some b := by rw [hemb_t0, hemb_l]; exact hb
    rcases (Map.sameEdge_iff hrimv.1).mp hse.symm with rfl | rfl | rfl | rfl
    · exact ⟨a, b, hl_emb, hl_t0, haD, hbD, hSab⟩
    · exact ⟨b, a, hl_t0, by rw [hrimv.1.t0_t0]; exact hl_emb, hbD, haD, hSab.symm⟩
    · exact ⟨a, b, (hrimv.2.1 _).2.trans hl_emb,
        by rw [hrimv.1.t0_t2, (hrimv.2.1 _).2]; exact hl_t0, haD, hbD, hSab⟩
    · exact ⟨b, a, by rw [hrimv.1.t0_t2, (hrimv.2.1 _).2]; exact hl_t0,
        by rw [hrimv.1.t0_t0, (hrimv.2.1 _).2]; exact hl_emb, hbD, haD, hSab.symm⟩
  have hω_inj := List.nodup_iff_injective_getElem.mp hωnd
  have hbmap_valid : bmap.IsValid := by
    refine ⟨hrimv, fun z => ⟨?_, ?_⟩, fun z hz => ?_, fun z1 z2 hz1 hz2 hpair => ?_⟩
    · simp only [bmap, decide_eq_decide]
      constructor
      · rintro (⟨i, hi⟩ | ⟨w, hw⟩)
        · exact Or.inl ⟨i, (M_rim.toMap.sameEdge_t0 z).trans hi⟩
        · exact Or.inr ⟨w, (M_rim.toMap.sameEdge_t0 z).trans hw⟩
      · rintro (⟨i, hi⟩ | ⟨w, hw⟩)
        · exact Or.inl ⟨i, (M_rim.toMap.sameEdge_t0 z).symm.trans hi⟩
        · exact Or.inr ⟨w, (M_rim.toMap.sameEdge_t0 z).symm.trans hw⟩
    · simp only [bmap, decide_eq_decide]
      constructor
      · rintro (⟨i, hi⟩ | ⟨w, hw⟩)
        · exact Or.inl ⟨i, (M_rim.toMap.sameEdge_t2 z).trans hi⟩
        · exact Or.inr ⟨w, (M_rim.toMap.sameEdge_t2 z).trans hw⟩
      · rintro (⟨i, hi⟩ | ⟨w, hw⟩)
        · exact Or.inl ⟨i, (M_rim.toMap.sameEdge_t2 z).symm.trans hi⟩
        · exact Or.inr ⟨w, (M_rim.toMap.sameEdge_t2 z).symm.trans hw⟩
    · simp only [bmap, decide_eq_true_eq] at hz
      rcases hz with ⟨i, hi⟩ | ⟨w, hw⟩
      · have hne : ω[i.1]'i.2 ≠ ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (by wr_omega)) := by
          intro heq
          have hfin : i = ⟨(i.1 + 1) % ω.length, Nat.mod_lt _ (by wr_omega)⟩ := hω_inj heq
          have hval := congrArg Fin.val hfin
          dsimp only at hval
          by_cases hlast : i.1 + 1 < ω.length
          · rw [Nat.mod_eq_of_lt hlast] at hval; wr_omega
          · have : i.1 + 1 = ω.length := by wr_omega
            rw [this, Nat.mod_self] at hval; wr_omega
        rcases hrim_ends z i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨by simp, by simp, fun h => hne (Option.some.inj h)⟩
        · rw [h1, h2]; exact ⟨by simp, by simp, fun h => hne (Option.some.inj h).symm⟩
      · obtain ⟨u, v, hu, hv, _, _, hS⟩ := hD_ends z w hw
        rw [hu, hv]; exact ⟨by simp, by simp, fun h => hS.ne (Option.some.inj h)⟩
    · simp only [bmap, decide_eq_true_eq] at hz1 hz2
      rcases hz1 with ⟨i1, hi1⟩ | ⟨w1, hw1⟩ <;> rcases hz2 with ⟨i2, hi2⟩ | ⟨w2, hw2⟩
      · -- Both on the rim: `4 ≤ ω.length` and `ω.Nodup` force `i1 = i2`!
        have hpair1 : s(M_rim.lab z1, M_rim.lab (M_rim.t0 z1)) =
            s(some (ω[i1.1]'i1.2), some (ω[(i1.1 + 1) % ω.length]'(Nat.mod_lt _ (by wr_omega)))) := by
          rcases hrim_ends z1 i1 hi1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
        have hpair2 : s(M_rim.lab z2, M_rim.lab (M_rim.t0 z2)) =
            s(some (ω[i2.1]'i2.2), some (ω[(i2.1 + 1) % ω.length]'(Nat.mod_lt _ (by wr_omega)))) := by
          rcases hrim_ends z2 i2 hi2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
        rw [hpair1, hpair2, Sym2.eq_iff] at hpair
        have hi_eq : i1 = i2 := by
          rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hω_inj (Option.some.inj ha)
          · have h1 := congrArg Fin.val (@hω_inj i1 ⟨(i2.1 + 1) % ω.length, Nat.mod_lt _ (by wr_omega)⟩ (Option.some.inj ha))
            have h2 := congrArg Fin.val (@hω_inj ⟨(i1.1 + 1) % ω.length, Nat.mod_lt _ (by wr_omega)⟩ i2 (Option.some.inj hb))
            dsimp only at h1 h2
            have hmod : (i2.1 + 2) % ω.length = i2.1 % ω.length := by
              rw [show i2.1 + 2 = (i2.1 + 1) + 1 by wr_omega, Nat.add_mod, ← h1,
                Nat.mod_eq_of_lt (by wr_omega : 1 < ω.length), h2, Nat.mod_eq_of_lt i2.2]
            rw [Nat.mod_eq_of_lt i2.2] at hmod
            by_cases hlt2 : i2.1 + 2 < ω.length
            · rw [Nat.mod_eq_of_lt hlt2] at hmod; wr_omega
            · have hsub : i2.1 + 2 = (i2.1 + 2 - ω.length) + ω.length := by wr_omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at hmod; wr_omega
        subst hi_eq
        exact hi1.trans hi2.symm
      · -- One on rim, one in `D`: impossible because every rim edge touches `Fresh` (disjoint from `D`)!
        exfalso
        obtain ⟨u, v, hu, hv, huD, hvD, _⟩ := hD_ends z2 w2 hw2
        have hpair1 : s(M_rim.lab z1, M_rim.lab (M_rim.t0 z1)) =
            s(some (ω[i1.1]'i1.2), some (ω[(i1.1 + 1) % ω.length]'(Nat.mod_lt _ (by wr_omega)))) := by
          rcases hrim_ends z1 i1 hi1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
        rw [hpair1, hu, hv, Sym2.eq_iff] at hpair
        rcases hωedge_fr i1 with hfr | hfr <;>
          rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Finset.disjoint_left.mp hDisj_D_Fr huD (Option.some.inj ha ▸ hfr)
        · exact Finset.disjoint_left.mp hDisj_D_Fr hvD (Option.some.inj ha ▸ hfr)
        · exact Finset.disjoint_left.mp hDisj_D_Fr hvD (Option.some.inj hb ▸ hfr)
        · exact Finset.disjoint_left.mp hDisj_D_Fr huD (Option.some.inj hb ▸ hfr)
      · -- Symmetric: one in `D`, one on rim!
        exfalso
        obtain ⟨u, v, hu, hv, huD, hvD, _⟩ := hD_ends z1 w1 hw1
        have hpair2 : s(M_rim.lab z2, M_rim.lab (M_rim.t0 z2)) =
            s(some (ω[i2.1]'i2.2), some (ω[(i2.1 + 1) % ω.length]'(Nat.mod_lt _ (by wr_omega)))) := by
          rcases hrim_ends z2 i2 hi2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
        rw [hu, hv, hpair2, Sym2.eq_iff] at hpair
        rcases hωedge_fr i2 with hfr | hfr <;>
          rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Finset.disjoint_left.mp hDisj_D_Fr huD (Option.some.inj ha.symm ▸ hfr)
        · exact Finset.disjoint_left.mp hDisj_D_Fr hvD (Option.some.inj hb.symm ▸ hfr)
        · exact Finset.disjoint_left.mp hDisj_D_Fr hvD (Option.some.inj hb.symm ▸ hfr)
        · exact Finset.disjoint_left.mp hDisj_D_Fr huD (Option.some.inj ha.symm ▸ hfr)
      · -- Both in `D`: reduce to `SM_D.huniq`!
        obtain ⟨u1, v1, hu1, hv1, _, _, _⟩ := hD_ends z1 w1 hw1
        obtain ⟨u2, v2, hu2, hv2, _, _, _⟩ := hD_ends z2 w2 hw2
        rw [hu1, hv1, hu2, hv2, Sym2.eq_iff] at hpair
        have he1 : (M_rim.lab (emb w1) = some u1 ∧ M_rim.lab (M_rim.t0 (emb w1)) = some v1) ∨
            (M_rim.lab (emb w1) = some v1 ∧ M_rim.lab (M_rim.t0 (emb w1)) = some u1) := by
          rcases (Map.sameEdge_iff hrimv.1).mp hw1 with h | h | h | h
          · rw [h]; exact Or.inl ⟨hu1, hv1⟩
          · rw [h]; exact Or.inr ⟨hv1, by rw [hrimv.1.t0_t0]; exact hu1⟩
          · rw [h]; exact Or.inl ⟨(hrimv.2.1 _).2.trans hu1, by rw [hrimv.1.t0_t2, (hrimv.2.1 _).2]; exact hv1⟩
          · rw [h]; exact Or.inr ⟨by rw [hrimv.1.t0_t2, (hrimv.2.1 _).2]; exact hv1,
              by rw [hrimv.1.t0_t0, (hrimv.2.1 _).2]; exact hu1⟩
        have he2 : (M_rim.lab (emb w2) = some u2 ∧ M_rim.lab (M_rim.t0 (emb w2)) = some v2) ∨
            (M_rim.lab (emb w2) = some v2 ∧ M_rim.lab (M_rim.t0 (emb w2)) = some u2) := by
          rcases (Map.sameEdge_iff hrimv.1).mp hw2 with h | h | h | h
          · rw [h]; exact Or.inl ⟨hu2, hv2⟩
          · rw [h]; exact Or.inr ⟨hv2, by rw [hrimv.1.t0_t0]; exact hu2⟩
          · rw [h]; exact Or.inl ⟨(hrimv.2.1 _).2.trans hu2, by rw [hrimv.1.t0_t2, (hrimv.2.1 _).2]; exact hv2⟩
          · rw [h]; exact Or.inr ⟨by rw [hrimv.1.t0_t2, (hrimv.2.1 _).2]; exact hv2,
              by rw [hrimv.1.t0_t0, (hrimv.2.1 _).2]; exact hu2⟩
        have h1' : (SM_D.M.lab w1 = some u1 ∧ SM_D.M.lab (SM_D.M.t0 w1) = some v1) ∨
            (SM_D.M.lab w1 = some v1 ∧ SM_D.M.lab (SM_D.M.t0 w1) = some u1) := by
          simpa [hemb_l, hemb_t0] using he1
        have h2' : (SM_D.M.lab w2 = some u2 ∧ SM_D.M.lab (SM_D.M.t0 w2) = some v2) ∨
            (SM_D.M.lab w2 = some v2 ∧ SM_D.M.lab (SM_D.M.t0 w2) = some u2) := by
          simpa [hemb_l, hemb_t0] using he2
        have hse_D : SM_D.M.SameEdge w1 w2 := by
          rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have h1 := Option.some.inj ha; have h2 := Option.some.inj hb
            subst h1; subst h2
            rcases h1' with ⟨a1, b1⟩ | ⟨a1, b1⟩
            · exact SM_D.huniq w1 w2 u1 v1 a1 b1 h2'
            · exact SM_D.huniq w1 w2 v1 u1 a1 b1 h2'.symm
          · have h1 := Option.some.inj ha; have h2 := Option.some.inj hb
            subst h1; subst h2
            rcases h1' with ⟨a1, b1⟩ | ⟨a1, b1⟩
            · exact SM_D.huniq w1 w2 u1 v1 a1 b1 h2'.symm
            · exact SM_D.huniq w1 w2 v1 u1 a1 b1 h2'
        exact hw1.trans (((hemb_se w1 w2).mpr hse_D).trans hw2.symm)
  let Γ : PlaneGraph :=
    { map := bmap
      outerFace := r_out
      map_valid := hbmap_valid
      map_sphere := hrimχ.trans hspχ }
  let C_outer : List (Fin Γ.map.F) := (List.finRange ω.length).map fun i => M_rim.faceStep^[i.1] r_out
  have hC_len : C_outer.length = ω.length := by simp [C_outer]
  have hC_get : ∀ i : Fin C_outer.length,
      C_outer[i] = M_rim.faceStep^[i.1] r_out := fun i => by simp [C_outer]
  have hC_bounds : Γ.BoundsOuterFace C_outer := by
    refine ⟨⟨⟨by rw [hC_len]; wr_omega, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro i j hij hsv
      rw [hC_get i, hC_get j] at hsv
      have hlab := hrimv.lab_eq_of_sameVertex hsv
      rw [hrout_lab ⟨i.1, hC_len ▸ i.2⟩, hrout_lab ⟨j.1, hC_len ▸ j.2⟩] at hlab
      have hfin := hω_inj (Option.some.inj hlab)
      exact hij (Fin.ext (by simpa using congrArg Fin.val hfin))
    · intro i j hij hse
      rw [hC_get i, hC_get j] at hse
      have hpair : s(M_rim.lab (M_rim.faceStep^[i.1] r_out), M_rim.lab (M_rim.t0 (M_rim.faceStep^[i.1] r_out))) =
          s(M_rim.lab (M_rim.faceStep^[j.1] r_out), M_rim.lab (M_rim.t0 (M_rim.faceStep^[j.1] r_out))) := by
        rcases (Map.sameEdge_iff hrimv.1).mp hse with h | h | h | h
        · rw [h]
        · rw [h, hrimv.1.t0_t0, Sym2.eq_swap]
        · rw [h, (hrimv.2.1 _).2, hrimv.1.t0_t2, (hrimv.2.1 _).2]
        · rw [h, hrimv.1.t0_t0, hrimv.1.t0_t2, (hrimv.2.1 _).2, (hrimv.2.1 _).2, Sym2.eq_swap]
      rw [hrout_lab ⟨i.1, hC_len ▸ i.2⟩, hrout_t0_lab ⟨i.1, hC_len ▸ i.2⟩,
        hrout_lab ⟨j.1, hC_len ▸ j.2⟩, hrout_t0_lab ⟨j.1, hC_len ▸ j.2⟩, Sym2.eq_iff] at hpair
      rcases hpair with ⟨ha, _⟩ | ⟨ha, hb⟩
      · exact hij (Fin.ext (by simpa using congrArg Fin.val (hω_inj (Option.some.inj ha))))
      · have h1 := congrArg Fin.val (@hω_inj ⟨i.1, hC_len ▸ i.2⟩ ⟨(j.1 + 1) % ω.length, Nat.mod_lt _ (by wr_omega)⟩ (Option.some.inj ha))
        have h2 := congrArg Fin.val (@hω_inj ⟨(i.1 + 1) % ω.length, Nat.mod_lt _ (by wr_omega)⟩ ⟨j.1, hC_len ▸ j.2⟩ (Option.some.inj hb))
        dsimp only at h1 h2
        have hj_lt : j.1 < ω.length := hC_len ▸ j.2
        have hmod : (j.1 + 2) % ω.length = j.1 % ω.length := by
          rw [show j.1 + 2 = (j.1 + 1) + 1 by wr_omega, Nat.add_mod, ← h1,
            Nat.mod_eq_of_lt (by wr_omega : 1 < ω.length), h2, Nat.mod_eq_of_lt hj_lt]
        rw [Nat.mod_eq_of_lt hj_lt] at hmod
        by_cases hlt2 : j.1 + 2 < ω.length
        · rw [Nat.mod_eq_of_lt hlt2] at hmod; wr_omega
        · have hsub : j.1 + 2 = (j.1 + 2 - ω.length) + ω.length := by wr_omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at hmod; wr_omega
    · intro i
      let inext : Fin C_outer.length := ⟨(i.1 + 1) % C_outer.length, Nat.mod_lt _ (Fin.pos i)⟩
      change M_rim.SameVertex (M_rim.t0 C_outer[i]) C_outer[inext]
      rw [hC_get i, hC_get inext]
      dsimp only [inext]
      have hmod_step : M_rim.faceStep^[(i.1 + 1) % C_outer.length] r_out = M_rim.faceStep^[i.1 + 1] r_out := by
        have hm : (i.1 + 1) % C_outer.length = (i.1 + 1) % M_rim.faceLength r_out :=
          congrArg ((i.1 + 1) % ·) (hC_len.trans hfl_rout.symm)
        rw [hm, M_rim.toMap.faceStep_iterate_mod_faceLength]
      rw [hmod_step, Function.iterate_succ_apply']
      exact M_rim.toMap.sameVertex_t1 _
    · intro c hc
      rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
      simp only [Γ, bmap, decide_eq_true_eq]
      exact Or.inl ⟨i, M_rim.toMap.sameEdge_refl _⟩
    · intro z hsfz
      rcases hrimv.1.sameFace_iff_orbits.mp hsfz with horb | horb
      · obtain ⟨k, hk, rfl⟩ := hrimv.1.exists_lt_faceLength_of_sameFaceOrbit horb
        rw [hfl_rout] at hk
        exact ⟨M_rim.faceStep^[k] r_out, List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩,
          M_rim.toMap.sameEdge_refl _⟩
      · have horb0 := hrimv.1.sameFaceOrbit_t0_iff.mp horb
        obtain ⟨k, hk, heq⟩ := hrimv.1.exists_lt_faceLength_of_sameFaceOrbit horb0
        rw [hfl_rout] at hk
        exact ⟨M_rim.faceStep^[k] r_out, List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩,
          heq ▸ (M_rim.toMap.sameEdge_t0 z).symm⟩
  have hC_verts : ∀ v, Γ.OnCycleVert C_outer v ↔ v ∈ B ∪ Fresh := by
    intro v
    rw [← hωset_eq, List.mem_toFinset]
    constructor
    · rintro ⟨c, hc, hlab⟩
      rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
      rw [hrout_lab i] at hlab
      exact Option.some.inj hlab ▸ List.getElem_mem i.2
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      exact ⟨M_rim.faceStep^[i] r_out, List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩,
        hrout_lab ⟨i, hi⟩⟩
  have hC_onOuter : ∀ v, Γ.OnOuterFace v ↔ v ∈ B ∪ Fresh := by
    intro v
    rw [← hC_verts v]
    constructor
    · rintro ⟨x, hsf, hx⟩
      obtain ⟨c, hc, hse⟩ := hC_bounds.2 x hsf
      rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
      rcases hrim_ends x i hse.symm with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1] at hx
        exact ⟨M_rim.faceStep^[i.1] r_out, hc, (hrout_lab i).trans hx⟩
      · rw [h1] at hx
        let j : Fin ω.length := ⟨(i.1 + 1) % ω.length, Nat.mod_lt _ (by wr_omega)⟩
        exact ⟨M_rim.faceStep^[j.1] r_out, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩,
          (hrout_lab j).trans hx⟩
    · rintro ⟨c, hc, hlab⟩
      rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
      exact ⟨M_rim.faceStep^[i.1] r_out, M_rim.toMap.sameFace_faceStep_iterate r_out i.1, hlab⟩
  have hΓ_verts : Γ.verts = D ∪ Fresh := by
    ext v
    rw [Γ.mem_verts_iff]
    change M_rim.IsNode v ↔ v ∈ D ∪ Fresh
    rw [hrimN, hspN, hMD_nodes, Finset.mem_union]
  have hΓ_adj_D : ∀ u ∈ D, ∀ v ∈ D, Γ.adj.Adj u v ↔ S.Adj u v := by
    intro u hu v hv
    constructor
    · rintro ⟨z, hz_real, hzu, hzv⟩
      simp only [Γ, bmap, decide_eq_true_eq] at hz_real
      rcases hz_real with ⟨i, hi⟩ | ⟨w, hw⟩
      · exfalso
        rcases hrim_ends z i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hωedge_fr i with hfr | hfr
        · exact Finset.disjoint_left.mp hDisj_D_Fr hu (Option.some.inj (hzu.symm.trans h1) ▸ hfr)
        · exact Finset.disjoint_left.mp hDisj_D_Fr hv (Option.some.inj (hzv.symm.trans h2) ▸ hfr)
        · exact Finset.disjoint_left.mp hDisj_D_Fr hv (Option.some.inj (hzv.symm.trans h2) ▸ hfr)
        · exact Finset.disjoint_left.mp hDisj_D_Fr hu (Option.some.inj (hzu.symm.trans h1) ▸ hfr)
      · obtain ⟨u', v', hu', hv', _, _, hS'⟩ := hD_ends z w hw
        have h1 : u' = u := Option.some.inj (hu'.symm.trans hzu)
        have h2 : v' = v := Option.some.inj (hv'.symm.trans hzv)
        subst h1; subst h2; exact hS'
    · intro huv
      obtain ⟨w, hw1, hw2⟩ := SM_D.hedge_real u v ((hED_iff u v).mpr ⟨hu, hv, huv⟩)
      refine ⟨emb w, ?_, (hemb_l w).trans hw1, by rw [hemb_t0, hemb_l]; exact hw2⟩
      simp only [Γ, bmap, decide_eq_true_eq]
      exact Or.inr ⟨w, M_rim.toMap.sameEdge_refl _⟩
  have hΓ_adj_fresh : ∀ u v, Γ.adj.Adj u v → (u ∈ Fresh ∨ v ∈ Fresh) → u ∈ B ∪ Fresh ∧ v ∈ B ∪ Fresh := by
    rintro u v ⟨z, hz_real, hzu, hzv⟩ hfr
    simp only [Γ, bmap, decide_eq_true_eq] at hz_real
    rcases hz_real with ⟨i, hi⟩ | ⟨w, hw⟩
    · rcases hrim_ends z i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu_eq : u = ω[i.1]'i.2 := Option.some.inj (hzu.symm.trans h1)
        have hv_eq : v = ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (by wr_omega)) := Option.some.inj (hzv.symm.trans h2)
        rw [← hωset_eq, hu_eq, hv_eq]
        exact ⟨List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _)⟩
      · have hv_eq : v = ω[i.1]'i.2 := Option.some.inj (hzv.symm.trans h2)
        have hu_eq : u = ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (by wr_omega)) := Option.some.inj (hzu.symm.trans h1)
        rw [← hωset_eq, hu_eq, hv_eq]
        exact ⟨List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _)⟩
    · exfalso
      obtain ⟨u', v', hu', hv', huD, hvD, _⟩ := hD_ends z w hw
      have h1 : u' = u := Option.some.inj (hu'.symm.trans hzu)
      have h2 : v' = v := Option.some.inj (hv'.symm.trans hzv)
      subst h1; subst h2
      rcases hfr with h | h
      · exact Finset.disjoint_left.mp hDisj_D_Fr huD h
      · exact Finset.disjoint_left.mp hDisj_D_Fr hvD h
  have hC_conn_fresh : ∀ u ∈ Fresh, ∃ b ∈ B, ∃ w : Γ.adj.Walk u b, ∀ x ∈ w.support, x ∈ B ∪ Fresh := by
    have hstep_rim : ∀ i : Fin ω.length,
        Γ.adj.Adj (ω[i.1]'i.2) (ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (by wr_omega))) := fun i =>
      ⟨M_rim.faceStep^[i.1] r_out, by simp only [Γ, bmap, decide_eq_true_eq]; exact Or.inl ⟨i, M_rim.toMap.sameEdge_refl _⟩,
        hrout_lab i, hrout_t0_lab i⟩
    have hwalk_idx : ∀ (d : ℕ) (i : Fin ω.length),
        ∃ w : Γ.adj.Walk (ω[i.1]'i.2) (ω[(i.1 + d) % ω.length]'(Nat.mod_lt _ (by wr_omega))),
          ∀ x ∈ w.support, x ∈ B ∪ Fresh := by
      intro d
      induction d with
      | zero =>
        intro i
        have hmod : (i.1 + 0) % ω.length = i.1 := by simp [Nat.mod_eq_of_lt i.2]
        refine ⟨SimpleGraph.Walk.nil.copy rfl (by congr 1; exact hmod.symm), fun x hx => ?_⟩
        simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        rw [hx, ← hωset_eq]; exact List.mem_toFinset.mpr (List.getElem_mem i.2)
      | succ d ih =>
        intro i
        let i1 : Fin ω.length := ⟨(i.1 + 1) % ω.length, Nat.mod_lt _ (by wr_omega)⟩
        obtain ⟨w1, hw1⟩ := ih i1
        have hmod : (i1.1 + d) % ω.length = (i.1 + (d + 1)) % ω.length := by
          dsimp only [i1]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; wr_omega
        refine ⟨(SimpleGraph.Walk.cons (hstep_rim i) w1).copy rfl (by congr 1), fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [← hωset_eq]; exact List.mem_toFinset.mpr (List.getElem_mem i.2)
        · exact hw1 x hx
    intro u hu
    obtain ⟨b, hb⟩ := PG.hB_ne
    have hu_mem : u ∈ ω := List.mem_toFinset.mp (hωset_eq.symm ▸ Finset.mem_union_right _ hu)
    have hb_mem : b ∈ ω := List.mem_toFinset.mp (hωset_eq.symm ▸ Finset.mem_union_left _ hb)
    obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu_mem
    obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hb_mem
    let d := (ib + ω.length - iu) % ω.length
    obtain ⟨w, hw⟩ := hwalk_idx d ⟨iu, hiu⟩
    have hmod : (iu + d) % ω.length = ib := by
      dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show iu + (ib + ω.length - iu) = ib + ω.length by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt hib]
    exact ⟨ω[ib]'hib, hb, w.copy rfl (by congr 1), fun x hx => hw x (by simpa [SimpleGraph.Walk.support_copy] using hx)⟩
  have hΓ_tri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, S.Adj a b → S.Adj b c → S.Adj c a →
      Γ.HasFiniteTriangleFace a b c := by
    intro a ha b hb c hc hab hbc hca
    obtain ⟨f_T, hnf_D, hfl_D, happ_D⟩ := hTri_D a ha b hb c hc hab hbc hca
    obtain ⟨hfs_sp, hfl_sp, hsf_sp_iff, happ_sp, hnf_sp⟩ := hspu f_T hnf_D
    obtain ⟨hfs_rim, hfl_rim, hsf_rim_iff, happ_rim⟩ := hrimu (emb_sp f_T) hnf_sp
    have hnf_out : ¬ M_rim.SameFace (emb f_T) r_out := fun h =>
      hrim_fdisj (emb_sp f_T) hnf_sp (hsf_rout.trans h.symm)
    refine ⟨emb f_T, hnf_out, hfl_rim.trans (hfl_sp.trans hfl_D),
      happ_rim [a, b, c] (happ_sp [a, b, c] happ_D), fun z hsfz => ?_⟩
    -- Every flag `z` of `emb f_T` is an `E_D`-flag, hence `bmap.real z = true`!
    -- Since `faceLength (emb f_T) = 3` and `faceStep` matches `emb (SM_D.M.faceStep ...)`, every flag of `emb f_T`
    -- is `emb (SM_D.M.faceStep^[k] f_T)` or `M_rim.t0 (emb (SM_D.M.faceStep^[k] f_T))`!
    have hiter : ∀ n, M_rim.faceStep^[n] (emb f_T) = emb (SM_D.M.faceStep^[n] f_T) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        have hnot_D : ¬ SM_D.M.SameFace f_B (SM_D.M.faceStep^[n] f_T) := fun h =>
          hnf_D (h.trans (SM_D.M.toMap.sameFace_faceStep_iterate f_T n).symm)
        obtain ⟨hfs_sp', _, _, _, hnf_sp'⟩ := hspu (SM_D.M.faceStep^[n] f_T) hnot_D
        obtain ⟨hfs_rim', _, _, _⟩ := hrimu (emb_sp (SM_D.M.faceStep^[n] f_T)) hnf_sp'
        exact hfs_rim'.trans (congrArg emb_rim hfs_sp')
    rcases hrimv.1.sameFace_iff_orbits.mp hsfz with ⟨k, rfl⟩ | horb
    · rw [hiter k]; simp only [Γ, bmap, decide_eq_true_eq]
      exact Or.inr ⟨SM_D.M.faceStep^[k] f_T, M_rim.toMap.sameEdge_refl _⟩
    · obtain ⟨k, hk⟩ := hrimv.1.sameFaceOrbit_t0_iff.mp horb
      rw [hiter k] at hk
      have hz_eq : z = M_rim.t0 (emb (SM_D.M.faceStep^[k] f_T)) := by
        rw [hk, hrimv.1.t0_t0]
      rw [hz_eq]; simp only [Γ, bmap, decide_eq_true_eq]
      exact Or.inr ⟨SM_D.M.faceStep^[k] f_T, (M_rim.toMap.sameEdge_t0 _).symm⟩
  exact ⟨{
    Γ := Γ
    C_outer := C_outer
    Fresh := Fresh
    hFresh_ge := hFr_ge
    hΓ_verts := hΓ_verts
    hC_bounds := hC_bounds
    hC_verts := hC_verts
    hC_onOuter := hC_onOuter
    hΓ_adj_D := hΓ_adj_D
    hΓ_adj_fresh := hΓ_adj_fresh
    hC_conn_fresh := hC_conn_fresh
    hΓ_tri := hΓ_tri }⟩

end MinorDecomp

