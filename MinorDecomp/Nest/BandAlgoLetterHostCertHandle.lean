/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHostCertNear
public import MinorDecomp.Nest.LetterHandleHostCells
import Mathlib.Data.List.GetD
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# The host of a handle band, from the program's map: the program in the terms of the proof

The program of a handle band (`letterHandleHostDet`) builds the host from the data it has: the
corners and sides of the skeleton, the cuts of the annulus and of the two rectangles along their
far cycles, and the cut of the traced sphere along its top trace. The proof (`buildHandleHostMap`)
builds the host from the same objects, named in the terms of a `LetterHandleHostInput I`. This
file says when the data of the program are those of `I` (`LetterHandleHostMatch`), and then
writes the host of the program with the objects of `I` (`letterHandleHostDet_H`).

1. *The far cycles.* The far cycle of the program (`lhFarCycleDet`) at the chords of the proof is
   the far cycle of the proof, for four chords (`lhFarCycleDet_four`) and for two
   (`lhFarCycleDet_two`). The chords themselves are matched as for the crosscap
   (`LetterCrossChordDet.Matches`, in `BandAlgoLetterHostCertNear.lean`).
2. *The program in the terms of `I`* (`letterHandleHostDet_H`).
-/

namespace MinorDecomp.HandleHostCert

open MinorDecomp MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.HandleHost MinorDecomp.LetterHostCert

@[expose] public section

/-! ## 1. The far cycles -/

/-- **The far cycle of four chords** of the program is that of `FourChordFar`. -/
theorem lhFarCycleDet_four {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {ch1 ch2 ch3 ch4 : LetterChord M f Ω} (F : FourChordFar ch1 ch2 ch3 ch4) :
    lhFarCycleDet M f Ω.length [(ch1.i₁, ch1.i₂, ch1.Φ.map Fin.val),
      (ch2.i₁, ch2.i₂, ch2.Φ.map Fin.val), (ch3.i₁, ch3.i₂, ch3.Φ.map Fin.val),
      (ch4.i₁, ch4.i₂, ch4.Φ.map Fin.val)] = (F.C, F.side) := by
  simp [lhFarCycleDet, List.range_succ, FourChordFar.C, FourChordFar.side, arcRevFlags,
    revFlags, FourChordFar.s41, FourChordFar.s12, FourChordFar.s23, FourChordFar.s34,
    LetterKind.lcFlagsFin_map_val]

/-- **The far cycle of two chords** of the program is that of `TwoChordFar`. -/
theorem lhFarCycleDet_two {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {ch1 ch2 : LetterChord M f Ω} (F : TwoChordFar ch1 ch2) :
    lhFarCycleDet M f Ω.length [(ch1.i₁, ch1.i₂, ch1.Φ.map Fin.val),
      (ch2.i₁, ch2.i₂, ch2.Φ.map Fin.val)] = (F.C, F.side) := by
  simp [lhFarCycleDet, List.range_succ, TwoChordFar.C, TwoChordFar.side, TwoChordFar.revFlags,
    TwoChordFar.s12, TwoChordFar.s21, LetterKind.lcFlagsFin_map_val]

/-! ## 2. The program in the terms of `I` -/

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  {A : NodeMap} {e : NodeMapIso sph.M A}

/-- **The data of the program are those of `I`.** The program of a handle band reads its maps,
faces, cells, chords and boundaries from records (`LetterHandleCropDet`, `LetterCrossRectDet`,
`LetterRefinedDet`, `LetterHandleSphereDet`). The host input `I` of the proof is for the sphere
`sph` moved along an isomorphism `e` of its map. Here the records hold the objects of `I`: the
refined annulus and rectangles with their faces, cells and two faces of each cell, the eight
chords, the boundaries, and the sphere `sph` with its top trace and the first face of each cell. -/
structure LetterHandleHostMatch (I : LetterHandleHostInput S Z Vout Eout (sph.transportIso e))
    (cr : LetterHandleCropDet) (rc : Fin 2 → LetterCrossRectDet) (rfA : LetterRefinedDet)
    (rfR : Fin 2 → LetterRefinedDet) (sp : LetterHandleSphereDet) : Prop where
  hMa : rfA.M = I.Ma.M
  hfa : sp.fa = I.fa.1
  hΩc : sp.Ωc.length = I.Ωa.length
  hMaCells : cr.ring.outerCells = I.Ma.cells
  hMaFaceAs : rfA.faceAs = (List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceA.1
  hMaFaceBs : rfA.faceBs = (List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceB.1
  hfsite : cr.ring.outer_out = I.fsite.1
  hMA : (rfR 0).M = I.MA.M
  hMB : (rfR 1).M = I.MB.M
  hfA : (rc 0).f_rect = I.fA.1
  hfB : (rc 1).f_rect = I.fB.1
  hΛA : (sp.Λ 0).length = I.ΩA.length
  hΛB : (sp.Λ 1).length = I.ΩB.length
  hMACells : (rc 0).rectCells = I.MA.cells
  hMBCells : (rc 1).rectCells = I.MB.cells
  hMAFaceAs : (rfR 0).faceAs = (List.finRange I.MA.cells.length).map fun k => (I.MA.refs k).faceA.1
  hMAFaceBs : (rfR 0).faceBs = (List.finRange I.MA.cells.length).map fun k => (I.MA.refs k).faceB.1
  hMBFaceAs : (rfR 1).faceAs = (List.finRange I.MB.cells.length).map fun k => (I.MB.refs k).faceA.1
  hMBFaceBs : (rfR 1).faceBs = (List.finRange I.MB.cells.length).map fun k => (I.MB.refs k).faceB.1
  hW1 : sp.W1.Matches I.W1
  hW2 : sp.W2.Matches I.W2
  hW3 : sp.W3.Matches I.W3
  hW4 : sp.W4.Matches I.W4
  hSA1 : (sp.S1 0).Matches I.SA1
  hSA2 : (sp.S2 0).Matches I.SA2
  hSB1 : (sp.S1 1).Matches I.SB1
  hSB2 : (sp.S2 1).Matches I.SB2
  hXbA : sp.Xb 0 = XbA I
  hXbB : sp.Xb 1 = XbB I
  hYbA : sp.Yb 0 = YbA I
  hYbB : sp.Yb 1 = YbB I
  hinXA : (rc 0).inX = I.inXA
  hinXB : (rc 1).inX = I.inXB
  hinYA : (rc 0).inY = I.inYA
  hinYB : (rc 1).inY = I.inYB
  hsM : sp.A_sph = sph.M
  hfOut : sp.fOut = sph.fOut.1
  hΓ : sp.lv.Γ.getD (sp.lv.Γ.length - 1) [] = (sph.Γ (BandSphere.top n)).map Fin.val
  hsCells : sp.sphCells = sph.cells
  hsFaceAs : sp.sphFaceAs = (List.finRange sph.cells.length).map fun k => (sph.refs k).faceA.1

variable (I : LetterHandleHostInput S Z Vout Eout (sph.transportIso e))

/-- The skeleton of the program, with the corners and sides of the proof. -/
noncomputable abbrev skel : NodeMap :=
  handleBandSkelDet (c0 I) (c1 I) (c2 I) (c3 I) (c4 I) (c5 I) (c6 I) (c7 I)
    (sX1 I) (sG1 I) (sX2 I) (sG2 I) (sY1 I) (sG3 I) (sY2 I) (sG4 I)
    (sR1 I) (sL1 I) (sR2 I) (sL2 I)

/-- The cut of the annulus along its far cycle. -/
noncomputable abbrev peelA : NodeMap × List ℕ × List ℕ × ℕ :=
  lcPeelDet I.Ma.M (farA I).C (farA I).side

/-- The cut of the rectangle of `A` along its far cycle. -/
noncomputable abbrev peelRA : NodeMap × List ℕ × List ℕ × ℕ :=
  lcPeelDet I.MA.M (farRA I).C (farRA I).side

/-- The cut of the rectangle of `B` along its far cycle. -/
noncomputable abbrev peelRB : NodeMap × List ℕ × List ℕ × ℕ :=
  lcPeelDet I.MB.M (farRB I).C (farRB I).side

/-- The flag at which the program pastes the near side: it starts at the corner `c1` of the
opening face of the skeleton and goes on along the long side `sR1`. -/
noncomputable def flagN : ℕ :=
  if h : (peelN sph).2.2.1.getD sph.fOut.1 0 < (peelN sph).1.F then
    lcAlignFlag (peelN sph).1 ⟨_, h⟩ (c1 I) ((sR1 I ++ [c4 I]).headD 0) else 0

/-- The four pastes of the program. -/
noncomputable def pastes : NodeMap × (ℕ → ℕ) × List (ℕ → ℕ) :=
  letterPasteRingDet (skel I)
    [(0, (peelA I).1, lhcRot (peelA I) (letterSeg (XbA I) I.W4.startLab (c0 I)).length),
     (2, (peelRA I).1, lhcRot (peelRA I) (letterSeg (XbA I) I.SA1.startLab (c0 I)).length),
     (10, (peelRB I).1, lhcRot (peelRB I) (letterSeg (XbB I) I.SB1.startLab (c2 I)).length),
     (32, (peelN sph).1, flagN I)]

/-- The lift to the host of the flags of the piece `i` (`0`: the annulus, `1`, `2`: the
rectangles, `3`: the sphere). -/
noncomputable def liftP (i : ℕ) : ℕ → ℕ := (pastes I).2.2.getD i id

/-- **The host of the program, in the terms of `I`.** -/
noncomputable def hostH : Rendition :=
  ⟨(pastes I).1, liftP I 0 ((peelA I).2.2.1.getD I.fsite.1 0),
    ⟨sph.topList, sph.topList, [], liftP I 3 (peelN sph).2.2.2⟩ ::
      (((List.range sph.cells.length).filter fun k =>
          decide ((peelN sph).2.1.getD
            (((List.finRange sph.cells.length).map fun t => (sph.refs t).faceA.1).getD k 0) 0 = 1)).map
          (fun k =>
            let c := sph.cells.getD k emptyCell
            Cell.mk c.ports c.verts c.edges (liftP I 3 ((peelN sph).2.2.1.getD
              (((List.finRange sph.cells.length).map fun t => (sph.refs t).faceA.1).getD k 0) 0))) ++
        lhFarCells I.Ma.cells
          ((List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceA.1)
          ((List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceB.1)
          (peelA I).2.1 (peelA I).2.2.1 (liftP I 0) ++
        lhFarCells I.MA.cells
          ((List.finRange I.MA.cells.length).map fun k => (I.MA.refs k).faceA.1)
          ((List.finRange I.MA.cells.length).map fun k => (I.MA.refs k).faceB.1)
          (peelRA I).2.1 (peelRA I).2.2.1 (liftP I 1) ++
        lhFarCells I.MB.cells
          ((List.finRange I.MB.cells.length).map fun k => (I.MB.refs k).faceA.1)
          ((List.finRange I.MB.cells.length).map fun k => (I.MB.refs k).faceB.1)
          (peelRB I).2.1 (peelRB I).2.2.1 (liftP I 2)), 0⟩

private theorem getD_eq_c {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] :=
  List.getD_eq_getElem _ _ h

/-- **The host of the program is `hostH`** when the data of the program are those of `I`. -/
theorem letterHandleHostDet_H {cr : LetterHandleCropDet} {rc : Fin 2 → LetterCrossRectDet}
    {rfA : LetterRefinedDet} {rfR : Fin 2 → LetterRefinedDet} {sp : LetterHandleSphereDet}
    (hm : LetterHandleHostMatch I cr rc rfA rfR sp) :
    (letterHandleHostDet cr rc rfA rfR sp).H = hostH I := by
  have h0 : I.inXA.getD (max (I.inXA.idxOf I.W4.startLab) (I.inXA.idxOf I.SA1.startLab)) 0 =
      c0 I := getD_eq_c (iXA0_lt I)
  have h1 : I.inXA.getD (min (I.inXA.idxOf I.W1.endLab) (I.inXA.idxOf I.SA2.endLab)) 0 =
      c1 I := getD_eq_c (iXA1_lt I)
  have h2 : I.inXB.getD (max (I.inXB.idxOf I.W1.startLab) (I.inXB.idxOf I.SB1.startLab)) 0 =
      c2 I := getD_eq_c (iXB0_lt I)
  have h3 : I.inXB.getD (min (I.inXB.idxOf I.W2.endLab) (I.inXB.idxOf I.SB2.endLab)) 0 =
      c3 I := getD_eq_c (iXB1_lt I)
  have h4 : I.inYA.getD (max (I.inYA.idxOf I.W2.startLab) (I.inYA.idxOf I.SA2.startLab)) 0 =
      c4 I := getD_eq_c (iYA0_lt I)
  have h5 : I.inYA.getD (min (I.inYA.idxOf I.W3.endLab) (I.inYA.idxOf I.SA1.endLab)) 0 =
      c5 I := getD_eq_c (iYA1_lt I)
  have h6 : I.inYB.getD (max (I.inYB.idxOf I.W3.startLab) (I.inYB.idxOf I.SB2.startLab)) 0 =
      c6 I := getD_eq_c (iYB0_lt I)
  have h7 : I.inYB.getD (min (I.inYB.idxOf I.W4.endLab) (I.inYB.idxOf I.SB1.endLab)) 0 =
      c7 I := getD_eq_c (iYB1_lt I)
  -- the four cuts of the program are those of `I`
  have hpA : (if hfa : sp.fa < rfA.M.F then
      lcPeelDet rfA.M (lhFarCycleDet rfA.M ⟨sp.fa, hfa⟩ sp.Ωc.length
        [(sp.W1.i1, sp.W1.i2, sp.W1.Φ), (sp.W2.i1, sp.W2.i2, sp.W2.Φ),
          (sp.W3.i1, sp.W3.i2, sp.W3.Φ), (sp.W4.i1, sp.W4.i2, sp.W4.Φ)]).1
        (lhFarCycleDet rfA.M ⟨sp.fa, hfa⟩ sp.Ωc.length
        [(sp.W1.i1, sp.W1.i2, sp.W1.Φ), (sp.W2.i1, sp.W2.i2, sp.W2.Φ),
          (sp.W3.i1, sp.W3.i2, sp.W3.Φ), (sp.W4.i1, sp.W4.i2, sp.W4.Φ)]).2
      else (rfA.M, [], [], 0)) = peelA I := by
    rw [hm.hMa, hm.hfa, dite_eq_left I.fa.2, Fin.eta, hm.hΩc, chd_of_matches hm.hW1,
      chd_of_matches hm.hW2, chd_of_matches hm.hW3, chd_of_matches hm.hW4,
      lhFarCycleDet_four (farA I)]
  have hpRA : (if hfr : (rc 0).f_rect < (rfR 0).M.F then
      lcPeelDet (rfR 0).M (lhFarCycleDet (rfR 0).M ⟨(rc 0).f_rect, hfr⟩ (sp.Λ 0).length
        [((sp.S2 0).i1, (sp.S2 0).i2, (sp.S2 0).Φ), ((sp.S1 0).i1, (sp.S1 0).i2, (sp.S1 0).Φ)]).1
        (lhFarCycleDet (rfR 0).M ⟨(rc 0).f_rect, hfr⟩ (sp.Λ 0).length
        [((sp.S2 0).i1, (sp.S2 0).i2, (sp.S2 0).Φ), ((sp.S1 0).i1, (sp.S1 0).i2, (sp.S1 0).Φ)]).2
      else ((rfR 0).M, [], [], 0)) = peelRA I := by
    rw [hm.hMA, hm.hfA, dite_eq_left I.fA.2, Fin.eta, hm.hΛA, chd_of_matches hm.hSA2,
      chd_of_matches hm.hSA1, lhFarCycleDet_two (farRA I)]
  have hpRB : (if hfr : (rc 1).f_rect < (rfR 1).M.F then
      lcPeelDet (rfR 1).M (lhFarCycleDet (rfR 1).M ⟨(rc 1).f_rect, hfr⟩ (sp.Λ 1).length
        [((sp.S2 1).i1, (sp.S2 1).i2, (sp.S2 1).Φ), ((sp.S1 1).i1, (sp.S1 1).i2, (sp.S1 1).Φ)]).1
        (lhFarCycleDet (rfR 1).M ⟨(rc 1).f_rect, hfr⟩ (sp.Λ 1).length
        [((sp.S2 1).i1, (sp.S2 1).i2, (sp.S2 1).Φ), ((sp.S1 1).i1, (sp.S1 1).i2, (sp.S1 1).Φ)]).2
      else ((rfR 1).M, [], [], 0)) = peelRB I := by
    rw [hm.hMB, hm.hfB, dite_eq_left I.fB.2, Fin.eta, hm.hΛB, chd_of_matches hm.hSB2,
      chd_of_matches hm.hSB1, lhFarCycleDet_two (farRB I)]
  have hpN : (if hft : sp.fOut < sp.A_sph.F then
      lcPeelDet sp.A_sph (lcFlagsFin sp.A_sph (sp.lv.Γ.getD (sp.lv.Γ.length - 1) [])) ⟨sp.fOut, hft⟩
      else (sp.A_sph, [], [], 0)) = peelN sph := by
    rw [hm.hsM, hm.hfOut, dite_eq_left sph.fOut.2, Fin.eta, hm.hΓ, LetterKind.lcFlagsFin_map_val]
  unfold letterHandleHostDet lhHostRend
  dsimp only
  rw [hpA, hpRA, hpRB, hpN, hm.hsM]
  simp only [hm.hMaCells, hm.hMaFaceAs, hm.hMaFaceBs, hm.hfsite,
    hm.hMACells, hm.hMBCells, hm.hMAFaceAs, hm.hMAFaceBs,
    hm.hMBFaceAs, hm.hMBFaceBs, hm.hXbA, hm.hXbB, hm.hYbA, hm.hYbB, hm.hinXA, hm.hinXB, hm.hinYA,
    hm.hinYB, hm.hfOut, hm.hΓ, hm.hsCells, hm.hsFaceAs,
    lhStart_of_matches hm.hW1, lhStart_of_matches hm.hW2, lhStart_of_matches hm.hW3,
    lhStart_of_matches hm.hW4, lhStart_of_matches hm.hSA1, lhStart_of_matches hm.hSA2,
    lhStart_of_matches hm.hSB1, lhStart_of_matches hm.hSB2,
    lhEnd_of_matches hm.hW1, lhEnd_of_matches hm.hW2, lhEnd_of_matches hm.hW3,
    lhEnd_of_matches hm.hW4, lhEnd_of_matches hm.hSA1, lhEnd_of_matches hm.hSA2,
    lhEnd_of_matches hm.hSB1, lhEnd_of_matches hm.hSB2,
    hm.hW1.2.1, hm.hW2.2.1, hm.hW3.2.1, hm.hW4.2.1, hm.hSA1.2.1, hm.hSA2.2.1, hm.hSB1.2.1,
    hm.hSB2.2.1, h0, h1, h2, h3, h4, h5, h6, h7, topNodes_eq, Fin.val_zero, Fin.val_one,
    Nat.reduceAdd]
  simp only [hostH, pastes, liftP, skel, flagN, lhcRot, sX1, sX2, sY1, sY2, sG1, sG2, sG3, sG4,
    sR1, sL1, sR2, sL2, iXA0, iXA1, iXB0, iXB1, iYA0, iYA1, iYB0, iYB1]

end

end MinorDecomp.HandleHostCert
