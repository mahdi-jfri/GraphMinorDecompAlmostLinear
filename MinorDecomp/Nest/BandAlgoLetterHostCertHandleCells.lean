/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHostCertHandleMap
public import MinorDecomp.Nest.LetterHandleHost
import all MinorDecomp.Nest.CycleSplit
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The host of a handle band, from the program's map: the host

The data `D` of `exists_handleHostMapData` give a host (`HandleHostMapData.exists_letterHost`)
whose rendition is `D.toRendition`. Here we show that this rendition is the host that the program
builds (`letterHandleHostDet_isHost`).

1. *The cells.* The mathematics lists the cells of the near side and of each far side by a test
   on `Fin`, and moves each cell to the face of its embedding. The program lists them by a test on
   its side tables and moves them by its flag tables. The lists agree (`near_cells`,
   `farA_cells`, `farRA_cells`, `farRB_cells`), since the side tables read the sides
   (`lcPeelDet_side`) and the embeddings take the values of the flag tables.
2. *The rendition* (`toRendition_eq`) and *the host* (`letterHandleHostDet_isHost`).
-/

namespace MinorDecomp.HandleHostCert

open MinorDecomp MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.HandleHost MinorDecomp.LetterHostCert

public section

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  {A : NodeMap} {e : NodeMapIso sph.M A}
  (I : LetterHandleHostInput S Z Vout Eout (sph.transportIso e))

/-! ## 1. The cells -/

/-- A cell of the annulus is not kept exactly when one of its two faces is on the far side, since
the far side is the part off the kept sides of the four chords (`FourChordFar.onChosenSide_iff`). -/
theorem not_keptA_iff (k : Fin I.Ma.cells.length) :
    ¬ IsKeptA I k ↔ onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceA ∨
      onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceB := by
  refine ⟨HandleHostMapData.farA_side, fun h hk => ?_⟩
  rcases h with h | h <;> obtain ⟨-, h1, h2, h3, h4⟩ := ((farA I).onChosenSide_iff _).mp h <;>
    rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> contradiction

theorem not_keptRA_iff (k : Fin I.MA.cells.length) :
    ¬ IsKeptRA I k ↔ onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceA ∨
      onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceB := by
  refine ⟨HandleHostMapData.farRA_side, fun h hk => ?_⟩
  rcases h with h | h <;> obtain ⟨-, h1, h2⟩ := ((farRA I).onChosenSide_iff _).mp h <;>
    rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> contradiction

theorem not_keptRB_iff (k : Fin I.MB.cells.length) :
    ¬ IsKeptRB I k ↔ onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceA ∨
      onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceB := by
  refine ⟨HandleHostMapData.farRB_side, fun h hk => ?_⟩
  rcases h with h | h <;> obtain ⟨-, h1, h2⟩ := ((farRB I).onChosenSide_iff _).mp h <;>
    rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> contradiction

variable {I}

private theorem getD_map_finRange {n : ℕ} (g : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    ((List.finRange n).map g).getD k 0 = g ⟨k, hk⟩ :=
  getD_finRange_map g ⟨k, hk⟩

open Classical in
/-- The cells of the near side, as the program lists them. -/
theorem near_cells (D : HandleHostMapData I)
    (hN : ∀ f h1 h2, (D.embNear f h1 h2).1 = liftP I 3 ((peelN sph).2.2.1.getD (e.e.symm f).1 0)) :
    D.nearIdx.map D.nearCellOf =
      ((List.range sph.cells.length).filter fun k =>
          decide ((peelN sph).2.1.getD
            (((List.finRange sph.cells.length).map fun t => (sph.refs t).faceA.1).getD k 0) 0 = 1)).map
        (fun k =>
          let c := sph.cells.getD k emptyCell
          Cell.mk c.ports c.verts c.edges (liftP I 3 ((peelN sph).2.2.1.getD
            (((List.finRange sph.cells.length).map fun t => (sph.refs t).faceA.1).getD k 0) 0))) := by
  unfold HandleHostMapData.nearIdx
  refine finRange_filter_map _ _ _ _ (fun k => ?_) (fun k hk => ?_)
  · rw [getD_map_finRange (n := sph.cells.length) _ k.2]
    exact decide_eq_decide.mpr
      ((e.sameFaceSide_iff (sph.Γ (BandSphere.top n)) (sph.refs ⟨k.1, k.2⟩).faceA sph.fOut).trans
        (lcPeelDet_side sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) sph.fOut _).symm)
  · unfold HandleHostMapData.nearCellOf
    rw [dite_eq_left (of_decide_eq_true hk), hN,
      show ((sph.transportIso e).refs k).faceA = e.e (sph.refs ⟨k.1, k.2⟩).faceA from rfl,
      Equiv.symm_apply_apply]
    dsimp only
    rw [getD_map_finRange (n := sph.cells.length) _ k.2,
      List.getD_eq_getElem sph.cells emptyCell k.2]
    rfl

open Classical in
/-- The cells of the far side of the annulus, as the program lists them. -/
theorem farA_cells (D : HandleHostMapData I)
    (hA : ∀ f hf, (D.embFarA f hf).1 = liftP I 0 ((peelA I).2.2.1.getD f.1 0)) :
    D.farAIdx.map D.farACellOf =
      lhFarCells I.Ma.cells ((List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceA.1)
        ((List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceB.1)
        (peelA I).2.1 (peelA I).2.2.1 (liftP I 0) := by
  have hside := lcPeelDet_side (farA I).hM (farA I).hχ (farA I).isCycle (farA I).side
  unfold HandleHostMapData.farAIdx lhFarCells
  refine finRange_filter_map _ _ _ _ (fun k => ?_) (fun k hk => ?_)
  · rw [getD_finRange_map, getD_finRange_map]
    exact decide_eq_decide.mpr ((not_keptA_iff I k).trans (or_congr (hside _).symm (hside _).symm))
  · unfold HandleHostMapData.farACellOf
    rw [farCell_eq _ _ _ _ _ _ _ hside ((not_keptA_iff I k).mp (of_decide_eq_true hk)) D.embFarA hA,
      getD_finRange_map, getD_finRange_map, List.getD_eq_getElem _ _ k.2]
    rfl

open Classical in
/-- The cells of the middle of the rectangle of `A`, as the program lists them. -/
theorem farRA_cells (D : HandleHostMapData I)
    (hRA : ∀ f hf, (D.embFarRA f hf).1 = liftP I 1 ((peelRA I).2.2.1.getD f.1 0)) :
    D.farRAIdx.map D.farRACellOf =
      lhFarCells I.MA.cells ((List.finRange I.MA.cells.length).map fun k => (I.MA.refs k).faceA.1)
        ((List.finRange I.MA.cells.length).map fun k => (I.MA.refs k).faceB.1)
        (peelRA I).2.1 (peelRA I).2.2.1 (liftP I 1) := by
  have hside := lcPeelDet_side (farRA I).hM (farRA I).hχ (farRA I).isCycle (farRA I).side
  unfold HandleHostMapData.farRAIdx lhFarCells
  refine finRange_filter_map _ _ _ _ (fun k => ?_) (fun k hk => ?_)
  · rw [getD_finRange_map, getD_finRange_map]
    exact decide_eq_decide.mpr ((not_keptRA_iff I k).trans (or_congr (hside _).symm (hside _).symm))
  · unfold HandleHostMapData.farRACellOf
    rw [farCell_eq _ _ _ _ _ _ _ hside ((not_keptRA_iff I k).mp (of_decide_eq_true hk)) D.embFarRA
      hRA, getD_finRange_map, getD_finRange_map, List.getD_eq_getElem _ _ k.2]
    rfl

open Classical in
/-- The cells of the middle of the rectangle of `B`, as the program lists them. -/
theorem farRB_cells (D : HandleHostMapData I)
    (hRB : ∀ f hf, (D.embFarRB f hf).1 = liftP I 2 ((peelRB I).2.2.1.getD f.1 0)) :
    D.farRBIdx.map D.farRBCellOf =
      lhFarCells I.MB.cells ((List.finRange I.MB.cells.length).map fun k => (I.MB.refs k).faceA.1)
        ((List.finRange I.MB.cells.length).map fun k => (I.MB.refs k).faceB.1)
        (peelRB I).2.1 (peelRB I).2.2.1 (liftP I 2) := by
  have hside := lcPeelDet_side (farRB I).hM (farRB I).hχ (farRB I).isCycle (farRB I).side
  unfold HandleHostMapData.farRBIdx lhFarCells
  refine finRange_filter_map _ _ _ _ (fun k => ?_) (fun k hk => ?_)
  · rw [getD_finRange_map, getD_finRange_map]
    exact decide_eq_decide.mpr ((not_keptRB_iff I k).trans (or_congr (hside _).symm (hside _).symm))
  · unfold HandleHostMapData.farRBCellOf
    rw [farCell_eq _ _ _ _ _ _ _ hside ((not_keptRB_iff I k).mp (of_decide_eq_true hk)) D.embFarRB
      hRB, getD_finRange_map, getD_finRange_map, List.getD_eq_getElem _ _ k.2]
    rfl

/-! ## 2. The rendition and the host -/

/-- **The rendition of `D` is the host of the program**, when the map, the outer face, the hole
and the embeddings of `D` take the values of the program. -/
theorem toRendition_eq (D : HandleHostMapData I) (hM : D.M = (pastes I).1)
    (ho : D.outer.1 = liftP I 0 ((peelA I).2.2.1.getD I.fsite.1 0))
    (hh : D.hole.1 = liftP I 3 (peelN sph).2.2.2)
    (hN : ∀ f h1 h2, (D.embNear f h1 h2).1 = liftP I 3 ((peelN sph).2.2.1.getD (e.e.symm f).1 0))
    (hA : ∀ f hf, (D.embFarA f hf).1 = liftP I 0 ((peelA I).2.2.1.getD f.1 0))
    (hRA : ∀ f hf, (D.embFarRA f hf).1 = liftP I 1 ((peelRA I).2.2.1.getD f.1 0))
    (hRB : ∀ f hf, (D.embFarRB f hf).1 = liftP I 2 ((peelRB I).2.2.1.getD f.1 0)) :
    D.toRendition = hostH I := by
  unfold HandleHostMapData.toRendition HandleHostMapData.allCells HandleHostMapData.holeCell hostH
  rw [ho, hh, near_cells D hN, farA_cells D hA, farRA_cells D hRA, farRB_cells D hRB,
    BandSphere.transportIso_topList, hM]

/-- **The host of a handle band, from the program's map.** When the data of the program are those
of `I` (`LetterHandleHostMatch`), the rendition that the program builds is a host of the sphere
`sph` of the program, with its vortex cell first. -/
theorem letterHandleHostDet_isHost {cr : LetterHandleCropDet} {rc : Fin 2 → LetterCrossRectDet}
    {rfA : LetterRefinedDet} {rfR : Fin 2 → LetterRefinedDet} {sp : LetterHandleSphereDet}
    (hm : LetterHandleHostMatch I cr rc rfA rfR sp) :
    ∃ H : LetterHost S Z Vout Eout sph .handle,
      H.host = (letterHandleHostDet cr rc rfA rfR sp).H ∧ H.hole.1 = 0 := by
  obtain ⟨D, hM, ho, hh, hN, hA, hRA, hRB⟩ := exists_handleHostMapData I
  obtain ⟨H, hH, hH0⟩ := D.exists_letterHost
  refine ⟨LetterHost.ofTransportIso e H, ?_, ?_⟩
  · rw [(LetterHost.ofTransportIso_host e H).1, hH, toRendition_eq D hM ho hh hN hA hRA hRB,
      letterHandleHostDet_H I hm]
  · rw [(LetterHost.ofTransportIso_host e H).2, hH0]

end

end MinorDecomp.HandleHostCert
