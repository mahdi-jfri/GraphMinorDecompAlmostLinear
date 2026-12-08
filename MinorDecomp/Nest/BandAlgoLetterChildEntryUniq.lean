/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterChildCyl
import MinorDecomp.Wram.FastArithHook

/-!
# The words of the child cylinder do not depend on the chosen child

The child cylinder program `l107ChildCylCore` says that it writes the words of *some* child
`chData` of the band data (an `L107SphereChildData` of the closed form that `l107ChildOf` builds).
The letter certificates speak of one fixed child, `(d.l107ChildOf …).some`. At level `m = 0` the
two give the same words: both are equal to the words `letterChildCylDet` of the closed forms
(`BandSphereData.letterChildCylDet_eq_of_data`), and these do not mention the child.

This file states it as `letterChildCyl_encode_eq`.
-/

namespace MinorDecomp

public section

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-- **Two children of the closed form give the same words** at level `0`. Each one gives the words
`letterChildCylDet` of the same closed-form inputs (`letterChildCylDet_eq_of_data`). We pick these
inputs here: the level cycles and the core edge masks as lists of the band data, and the faces and
chords of the kept cells as moved by the peel. -/
theorem letterChildCyl_encode_eq {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P)
    (hmq : 0 + 3 * n = 3 * n) {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}
    (o : Fin κ.openings)
    (X Y : (d.sph o).L107SphereChildData 0 (3 * n) (by wr_omega)
      (setList S.graph.n (d.ctrV 0 Z₂ side o)) (setList S.graph.m (d.ctrE 0 Z₂ side o)) (d.rev o)
      (l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o))
      (l107ChildSetList S.graph.m (d.holeE 0 Z₂ side o))
      (l107ChildTracedMap (l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o))
        (l107ChildSetList S.graph.m (d.holeE 0 Z₂ side o)) ((d.sph o).l107PeelMap 0 (by wr_omega))
        ((d.sph o).l107PeelOuterF 0 (by wr_omega)).1
        ⟨(d.sph o).l107PeelCtrPorts 0 (by wr_omega), setList S.graph.n (d.ctrV 0 Z₂ side o),
          setList S.graph.m (d.ctrE 0 Z₂ side o), ((d.sph o).l107PeelCenterF 0 (by wr_omega)).1⟩
        ((d.sph o).l107PeelOrdCells 0 (by wr_omega)) ((d.sph o).l107PeelIsInt 0 (by wr_omega))
        ((d.sph o).l107PeelOrdCells_face_lt 0 (by wr_omega)))) :
    encodeCylinder X.ch.T_c X.ch.hR_c X.ch.arcChoice_c X.ch.hN_c (d.childRay hP hmq X.ch) =
      encodeCylinder Y.ch.T_c Y.ch.hR_c Y.ch.arcChoice_c Y.ch.hN_c (d.childRay hP hmq Y.ch) := by
  classical
  have hm0 : 0 ≤ 3 * n := Nat.zero_le _
  let survKs := (d.sph o).l107PeelSurvKs 0
  let Ds : List Cycle := List.ofFn fun i : Fin (3 * n) => (d.sph o).D ⟨i.1, by wr_omega⟩
  let coreE : List (List ℕ) := List.ofFn fun i : Fin (3 * n) =>
    List.ofFn fun e : Fin S.graph.m =>
      if ∃ k : Fin (d.sph o).cells.length, onChosenSide (d.sph o).M.toMap
          ((d.sph o).Γ ⟨i.1, by wr_omega⟩) (d.sph o).fOpen ((d.sph o).refs k).faceA ∧
          e.1 ∈ (d.sph o).cells[k].edges then 1 else 0
  let ordFaceAs : List ℕ := List.ofFn fun j : Fin survKs.length =>
    ((d.sph o).l107PeelOtn 0 hm0 ((d.sph o).refs survKs[j]).faceA).1
  let ordFaceBs : List ℕ := List.ofFn fun j : Fin survKs.length =>
    ((d.sph o).l107PeelOtn 0 hm0 ((d.sph o).refs survKs[j]).faceB).1
  let ordChord : ℕ → ℕ → ℕ → ℕ := fun j a b =>
    if h : j < survKs.length then
      ((d.sph o).l107PeelOtn 0 hm0 (((d.sph o).refs survKs[j]).chord a b)).1
    else 0
  have hDs : ∀ i : Fin (3 * n), Ds.getD i.1 ⟨[], []⟩ = (d.sph o).D ⟨i.1, by wr_omega⟩ := by
    intro i
    rw [List.getD_eq_getElem _ _ (by simp [Ds])]
    simp only [Ds, List.getElem_ofFn]
  have hcoreE : ∀ i : Fin (3 * n), ∀ e < S.graph.m, (coreE.getD i.1 []).getD e 0 = 1 ↔
      ∃ k : Fin (d.sph o).cells.length, onChosenSide (d.sph o).M.toMap
        ((d.sph o).Γ ⟨i.1, by wr_omega⟩) (d.sph o).fOpen ((d.sph o).refs k).faceA ∧
        e ∈ (d.sph o).cells[k].edges := by
    intro i e he
    rw [List.getD_eq_getElem coreE [] (by simp [coreE])]
    simp only [coreE, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa using he), List.getElem_ofFn]
    split_ifs with h
    · simpa using h
    · simpa using h
  have hfA : ∀ j (hj : j < survKs.length),
      (d.sph o).l107PeelIsInt 0 hm0
        ⟨j, ((d.sph o).l107PeelOrdCells_length 0 hm0).symm ▸ hj⟩ = true →
      ordFaceAs.getD j 0 = ((d.sph o).l107PeelOtn 0 hm0 ((d.sph o).refs survKs[j]).faceA).1 := by
    intro j hj _
    rw [List.getD_eq_getElem _ _ (by simpa [ordFaceAs] using hj)]
    simp [ordFaceAs]
  have hfB : ∀ j (hj : j < survKs.length),
      (d.sph o).l107PeelIsInt 0 hm0
        ⟨j, ((d.sph o).l107PeelOrdCells_length 0 hm0).symm ▸ hj⟩ = true →
      ordFaceBs.getD j 0 = ((d.sph o).l107PeelOtn 0 hm0 ((d.sph o).refs survKs[j]).faceB).1 := by
    intro j hj _
    rw [List.getD_eq_getElem _ _ (by simpa [ordFaceBs] using hj)]
    simp [ordFaceBs]
  have hchord : ∀ j (hj : j < survKs.length),
      (d.sph o).l107PeelIsInt 0 hm0
        ⟨j, ((d.sph o).l107PeelOrdCells_length 0 hm0).symm ▸ hj⟩ = true →
      ∀ a ∈ (d.sph o).cells[survKs[j]].ports, ∀ b ∈ (d.sph o).cells[survKs[j]].ports, a ≠ b →
      ordChord j a b =
        ((d.sph o).l107PeelOtn 0 hm0 (((d.sph o).refs survKs[j]).chord a b)).1 := by
    intro j hj _ a _ b _ _
    simp only [ordChord, dite_eq_left hj]
  have hX := d.letterChildCylDet_eq_of_data hP hmq o X (Ds := Ds) (coreE := coreE)
    (ordFaceAs := ordFaceAs) (ordFaceBs := ordFaceBs) (ordChord := ordChord)
    (isInt := (d.sph o).l107PeelIsInt 0 hm0)
    (hord_f_lt := (d.sph o).l107PeelOrdCells_face_lt 0 hm0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl) hfA hfB hchord hDs hcoreE rfl
  have hY := d.letterChildCylDet_eq_of_data hP hmq o Y (Ds := Ds) (coreE := coreE)
    (ordFaceAs := ordFaceAs) (ordFaceBs := ordFaceBs) (ordChord := ordChord)
    (isInt := (d.sph o).l107PeelIsInt 0 hm0)
    (hord_f_lt := (d.sph o).l107PeelOrdCells_face_lt 0 hm0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl) hfA hfB hchord hDs hcoreE rfl
  exact hX.symm.trans hY

end BandSphereData

end

end MinorDecomp
