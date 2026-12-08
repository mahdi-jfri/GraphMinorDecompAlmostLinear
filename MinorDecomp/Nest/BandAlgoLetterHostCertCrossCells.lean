/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHostCertCrossMap
public import MinorDecomp.Nest.LetterCrossHost
import all MinorDecomp.Nest.CycleSplit
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The host of a crosscap band, from the program's map: the host

The data `D` of `exists_crossHostMapData` give a host (`CrossHostMapData.exists_letterHost`)
whose rendition is `D.toRendition`. Here we show that this rendition is the host that the program
builds (`letterCrossHostDet_isHost`).

1. *The cells.* The mathematics lists the cells of the near side and of each far side by a test
   on `Fin`, and moves each cell to the face of its embedding. The program lists them by a test on
   its side tables and moves them by its flag tables. The lists agree (`near_cells`,
   `farA_cells`, `farR_cells`), since the side tables read the sides (`lcPeelDet_side`) and the
   embeddings take the values of the flag tables.
2. *The rendition* (`toRendition_eq`) and *the host* (`letterCrossHostDet_isHost`).
-/

namespace MinorDecomp.CrossHostCert

open MinorDecomp MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.LetterHostCert

public section

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  {A : NodeMap} {e : NodeMapIso sph.M A}
  (I : LetterCrossHostInput S Z Vout Eout (sph.transportIso e))

/-! ## 1. The cells -/

/-- A cell of the annulus is not kept exactly when one of its two faces is on the far side, since
the far side is the part off the kept sides of the two chords (`TwoChordFar.onChosenSide_iff`). -/
theorem not_keptA_iff (k : Fin I.Ma.cells.length) :
    ¬ I.IsKeptA k ↔ onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceA ∨
      onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceB := by
  refine ⟨LetterCrossHostInput.CrossHostMapData.farA_side, fun h hk => ?_⟩
  rcases h with h | h <;> obtain ⟨-, h1, h2⟩ := (I.farA.onChosenSide_iff _).mp h <;>
    rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> contradiction

theorem not_keptR_iff (k : Fin I.Mr.cells.length) :
    ¬ I.IsKeptR k ↔ onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceA ∨
      onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceB := by
  refine ⟨LetterCrossHostInput.CrossHostMapData.farR_side, fun h hk => ?_⟩
  rcases h with h | h <;> obtain ⟨-, h1, h2⟩ := (I.farR.onChosenSide_iff _).mp h <;>
    rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> contradiction

variable {I}

private theorem getD_map_finRange {n : ℕ} (g : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    ((List.finRange n).map g).getD k 0 = g ⟨k, hk⟩ :=
  getD_finRange_map g ⟨k, hk⟩

open Classical in
/-- The cells of the near side, as the program lists them. -/
theorem near_cells (D : LetterCrossHostInput.CrossHostMapData I)
    (hN : ∀ f h1 h2, (D.embNear f h1 h2).1 = (st3 I).2.2 ((peelN sph).2.2.1.getD (e.e.symm f).1 0)) :
    D.nearIdx.map D.nearCellOf =
      ((List.range sph.cells.length).filter fun k =>
          decide ((peelN sph).2.1.getD
            (((List.finRange sph.cells.length).map fun t => (sph.refs t).faceA.1).getD k 0) 0 = 1)).map
        (fun k =>
          let c := sph.cells.getD k emptyCell
          Cell.mk c.ports c.verts c.edges ((st3 I).2.2 ((peelN sph).2.2.1.getD
            (((List.finRange sph.cells.length).map fun t => (sph.refs t).faceA.1).getD k 0) 0))) := by
  unfold LetterCrossHostInput.CrossHostMapData.nearIdx
  refine finRange_filter_map _ _ _ _ (fun k => ?_) (fun k hk => ?_)
  · rw [getD_map_finRange (n := sph.cells.length) _ k.2]
    exact decide_eq_decide.mpr
      ((e.sameFaceSide_iff (sph.Γ (BandSphere.top n)) (sph.refs ⟨k.1, k.2⟩).faceA sph.fOut).trans
        (lcPeelDet_side sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) sph.fOut _).symm)
  · unfold LetterCrossHostInput.CrossHostMapData.nearCellOf
    rw [dite_eq_left (of_decide_eq_true hk), hN,
      show ((sph.transportIso e).refs k).faceA = e.e (sph.refs ⟨k.1, k.2⟩).faceA from rfl,
      Equiv.symm_apply_apply]
    dsimp only
    rw [getD_map_finRange (n := sph.cells.length) _ k.2,
      List.getD_eq_getElem sph.cells emptyCell k.2]
    rfl

open Classical in
/-- The cells of the far side of the annulus, as the program lists them. -/
theorem farA_cells (D : LetterCrossHostInput.CrossHostMapData I)
    (hA : ∀ f hf, (D.embFarA f hf).1 =
      (st3 I).2.1 ((st2 I).2.1 ((st1 I).2.2 ((peelA I).2.2.1.getD f.1 0)))) :
    D.farAIdx.map D.farACellOf =
      lhFarCells I.Ma.cells ((List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceA.1)
        ((List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceB.1)
        (peelA I).2.1 (peelA I).2.2.1 (fun x => (st3 I).2.1 ((st2 I).2.1 ((st1 I).2.2 x))) := by
  have hside := lcPeelDet_side I.farA.hM I.farA.hχ I.farA.isCycle I.farA.side
  unfold LetterCrossHostInput.CrossHostMapData.farAIdx lhFarCells
  refine finRange_filter_map _ _ _ _ (fun k => ?_) (fun k hk => ?_)
  · rw [getD_finRange_map, getD_finRange_map]
    exact decide_eq_decide.mpr ((not_keptA_iff I k).trans (or_congr (hside _).symm (hside _).symm))
  · unfold LetterCrossHostInput.CrossHostMapData.farACellOf
    rw [farCell_eq _ _ _ _ _ _ (fun x => (st3 I).2.1 ((st2 I).2.1 ((st1 I).2.2 x))) hside
      ((not_keptA_iff I k).mp (of_decide_eq_true hk)) D.embFarA hA,
      getD_finRange_map, getD_finRange_map, List.getD_eq_getElem _ _ k.2]
    rfl

open Classical in
/-- The cells of the middle of the rectangle, as the program lists them. -/
theorem farR_cells (D : LetterCrossHostInput.CrossHostMapData I)
    (hR : ∀ f hf, (D.embFarR f hf).1 = (st3 I).2.1 ((st2 I).2.2 ((peelR I).2.2.1.getD f.1 0))) :
    D.farRIdx.map D.farRCellOf =
      lhFarCells I.Mr.cells ((List.finRange I.Mr.cells.length).map fun k => (I.Mr.refs k).faceA.1)
        ((List.finRange I.Mr.cells.length).map fun k => (I.Mr.refs k).faceB.1)
        (peelR I).2.1 (peelR I).2.2.1 (fun x => (st3 I).2.1 ((st2 I).2.2 x)) := by
  have hside := lcPeelDet_side I.farR.hM I.farR.hχ I.farR.isCycle I.farR.side
  unfold LetterCrossHostInput.CrossHostMapData.farRIdx lhFarCells
  refine finRange_filter_map _ _ _ _ (fun k => ?_) (fun k hk => ?_)
  · rw [getD_finRange_map, getD_finRange_map]
    exact decide_eq_decide.mpr ((not_keptR_iff I k).trans (or_congr (hside _).symm (hside _).symm))
  · unfold LetterCrossHostInput.CrossHostMapData.farRCellOf
    rw [farCell_eq _ _ _ _ _ _ (fun x => (st3 I).2.1 ((st2 I).2.2 x)) hside
      ((not_keptR_iff I k).mp (of_decide_eq_true hk)) D.embFarR hR,
      getD_finRange_map, getD_finRange_map, List.getD_eq_getElem _ _ k.2]
    rfl

/-! ## 2. The rendition and the host -/

/-- **The rendition of `D` is the host of the program**, when the map, the outer face, the hole
and the embeddings of `D` take the values of the program. -/
theorem toRendition_eq (D : LetterCrossHostInput.CrossHostMapData I) (hM : D.M = (st3 I).1)
    (ho : D.outer.1 = (st3 I).2.1 ((st2 I).2.1 ((st1 I).2.2 ((peelA I).2.2.1.getD I.fsite.1 0))))
    (hh : D.hole.1 = (st3 I).2.2 (peelN sph).2.2.2)
    (hN : ∀ f h1 h2, (D.embNear f h1 h2).1 = (st3 I).2.2 ((peelN sph).2.2.1.getD (e.e.symm f).1 0))
    (hA : ∀ f hf, (D.embFarA f hf).1 =
      (st3 I).2.1 ((st2 I).2.1 ((st1 I).2.2 ((peelA I).2.2.1.getD f.1 0))))
    (hR : ∀ f hf, (D.embFarR f hf).1 = (st3 I).2.1 ((st2 I).2.2 ((peelR I).2.2.1.getD f.1 0))) :
    D.toRendition = hostC I := by
  unfold LetterCrossHostInput.CrossHostMapData.toRendition
    LetterCrossHostInput.CrossHostMapData.allCells LetterCrossHostInput.CrossHostMapData.holeCell
    hostC
  rw [ho, hh, near_cells D hN, farA_cells D hA, farR_cells D hR, BandSphere.transportIso_topList,
    hM]

/-- **The host of a crosscap band, from the program's map.** When the data of the program are
those of `I` (`LetterCrossHostMatch`), the rendition that the program builds is a host of the
sphere `sph` of the program, with its vortex cell first. -/
theorem letterCrossHostDet_isHost {cr : LetterCrossCropDet} {rc2 : LetterCrossRectDet}
    {rf : LetterCrossRefineDet} {sp : LetterCrossSphereDet}
    (hm : LetterCrossHostMatch I cr rc2 rf sp) :
    ∃ H : LetterHost S Z Vout Eout sph .crosscap,
      H.host = (letterCrossHostDet cr rc2 rf sp).H ∧ H.hole.1 = 0 := by
  obtain ⟨D, hM, ho, hh, hN, hA, hR⟩ := exists_crossHostMapData I
  obtain ⟨H, hH, hH0⟩ := D.exists_letterHost
  refine ⟨LetterHost.ofTransportIso e H, ?_, ?_⟩
  · rw [(LetterHost.ofTransportIso_host e H).1, hH, toRendition_eq D hM ho hh hN hA hR,
      letterCrossHostDet_H I hm]
  · rw [(LetterHost.ofTransportIso_host e H).2, hH0]

end

end MinorDecomp.CrossHostCert
