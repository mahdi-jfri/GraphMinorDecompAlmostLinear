/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHostCertNear
public import MinorDecomp.Nest.LetterCrossHostCells
import Mathlib.Data.List.GetD
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# The host of a crosscap band, from the program's map: the program in the terms of the proof

The program of a crosscap band (`letterCrossHostDet`) builds the host from the data it has: the
corners and sides of the skeleton, the cuts of the annulus and of the rectangle along their far
cycles, and the cut of the traced sphere along its top trace. The proof (`buildCrossHostMap`)
builds the host from the same objects, named in the terms of a `LetterCrossHostInput I`. This
file says when the data of the program are those of `I` (`LetterCrossHostMatch`), and then
writes the host of the program with the objects of `I` (`letterCrossHostDet_H`).

1. *The far cycles.* The far cycle of the program (`lcTwoChordCycleDet`) at two chords of the
   proof is the far cycle of the proof (`lcTwoChordCycleDet_eq`). The program counts the steps
   along the face modulo its length, which changes nothing, since the face has the length of its
   labels.
2. *The program in the terms of `I`* (`letterCrossHostDet_H`).
-/

namespace MinorDecomp.CrossHostCert

open MinorDecomp MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.LetterHostCert

@[expose] public section

/-! ## 1. The far cycles -/

/-- **The far cycle of two chords** of the program is that of `TwoChordFar`. -/
theorem lcTwoChordCycleDet_eq {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {ch1 ch2 : LetterChord M f Ω} (F : TwoChordFar ch1 ch2) :
    lcTwoChordCycleDet M f Ω.length ch1.i₁ ch1.i₂ ch2.i₁ ch2.i₂ (ch1.Φ.map Fin.val)
      (ch2.Φ.map Fin.val) = (F.C, F.side) := by
  have hlen : M.faceLength f = Ω.length := by
    have := congrArg List.length F.hΩ
    simpa [NodeMap.faceLabs, Map.faceFlags] using this
  have harc : ∀ a s, ((List.range s).map fun d => M.faceStep^[(a + d) % Ω.length] f) =
      letterArcFlags M.toMap f a s := by
    intro a s
    unfold letterArcFlags
    refine List.map_congr_left fun d _ => ?_
    rw [← hlen, M.toMap.faceStep_iterate_mod_faceLength]
  unfold lcTwoChordCycleDet
  dsimp only
  rw [harc, harc, LetterKind.lcFlagsFin_map_val, LetterKind.lcFlagsFin_map_val]
  rfl

/-! ## 2. The program in the terms of `I` -/

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  {A : NodeMap} {e : NodeMapIso sph.M A}

/-- **The data of the program are those of `I`.** The program of a crosscap band reads its maps,
faces, cells, chords and boundaries from records (`LetterCrossCropDet`, `LetterCrossRectDet`,
`LetterCrossRefineDet`, `LetterCrossSphereDet`). The host input `I` of the proof is for the sphere
`sph` moved along an isomorphism `e` of its map. Here the records hold the objects of `I`: the
refined annulus and rectangle with their faces, cells and two faces of each cell, the four
chords, the boundaries, and the sphere `sph` with its top trace and the first face of each cell. -/
structure LetterCrossHostMatch (I : LetterCrossHostInput S Z Vout Eout (sph.transportIso e))
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet)
    (sp : LetterCrossSphereDet) : Prop where
  hMa : rf.M_A = I.Ma.M
  hfa : sp.fa = I.fa.1
  hΩc : sp.Ωc.length = I.Ωa.length
  hMaCells : cr.outerCells = I.Ma.cells
  hMaFaceAs : rf.faceAs_A = (List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceA.1
  hMaFaceBs : rf.faceBs_A = (List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceB.1
  hfsite : cr.outer_out = I.fsite.1
  hMr : rf.M_R = I.Mr.M
  hfr : rc2.f_rect = I.fr.1
  hΛ : sp.Λ.length = I.Ωr.length
  hMrCells : rc2.rectCells = I.Mr.cells
  hMrFaceAs : rf.faceAs_R = (List.finRange I.Mr.cells.length).map fun k => (I.Mr.refs k).faceA.1
  hMrFaceBs : rf.faceBs_R = (List.finRange I.Mr.cells.length).map fun k => (I.Mr.refs k).faceB.1
  hW1 : sp.W1.Matches I.W1
  hW2 : sp.W2.Matches I.W2
  hS1 : sp.S1.Matches I.S1
  hS2 : sp.S2.Matches I.S2
  hXb : sp.Xb = I.Xb
  hinX : rc2.inX = I.inX
  hinY : rc2.inY = I.inY
  hyR : rc2.yR = I.yR
  hy1 : rc2.y1 = I.y1
  hsM : sp.A_sph = sph.M
  hfOut : sp.fOut = sph.fOut.1
  hΓ : sp.Γ.getD (sp.Γ.length - 1) [] = (sph.Γ (BandSphere.top n)).map Fin.val
  hsCells : sp.sphCells = sph.cells
  hsFaceAs : sp.sphFaceAs = (List.finRange sph.cells.length).map fun k => (sph.refs k).faceA.1

variable (I : LetterCrossHostInput S Z Vout Eout (sph.transportIso e))

/-- The skeleton of the program, with the corners and sides of the proof. -/
noncomputable abbrev skel : NodeMap :=
  crosscapBandSkelDet I.c0 I.c1 I.c2 I.c3 I.sX I.sG1 I.sY I.sG2 I.sR I.sL

/-- The cut of the annulus along its far cycle. -/
noncomputable abbrev peelA : NodeMap × List ℕ × List ℕ × ℕ :=
  lcPeelDet I.Ma.M I.farA.C I.farA.side

/-- The cut of the rectangle along its far cycle. -/
noncomputable abbrev peelR : NodeMap × List ℕ × List ℕ × ℕ :=
  lcPeelDet I.Mr.M I.farR.C I.farR.side

/-- The flag at which the program pastes the near side: it starts at the corner `c1` of the
opening face of the skeleton and goes on along the long side `sR`. -/
noncomputable abbrev flagN : ℕ := nearFlag sph I.c1 ((I.sR ++ [I.c3]).headD 0)

/-- The first paste of the program: the far side of the annulus into the face `0`. -/
noncomputable def st1 : NodeMap × (ℕ → ℕ) × (ℕ → ℕ) :=
  lcPasteNDet (skel I) (peelA I).1 0 (lhcRot (peelA I) (letterSeg I.Xb I.W2.startLab I.c0).length)

/-- The second paste: the middle of the rectangle into the face `2`. -/
noncomputable def st2 : NodeMap × (ℕ → ℕ) × (ℕ → ℕ) :=
  lcPasteNDet (st1 I).1 (peelR I).1 ((st1 I).2.1 2)
    (lhcRot (peelR I) (letterSeg I.Xb I.S1.startLab I.c0).length)

/-- The third paste: the near side of the sphere into the face `16`. -/
noncomputable def st3 : NodeMap × (ℕ → ℕ) × (ℕ → ℕ) :=
  lcPasteNDet (st2 I).1 (peelN sph).1 ((st2 I).2.1 ((st1 I).2.1 16)) (flagN I)

/-- **The host of the program, in the terms of `I`.** -/
noncomputable def hostC : Rendition :=
  ⟨(st3 I).1, (st3 I).2.1 ((st2 I).2.1 ((st1 I).2.2 ((peelA I).2.2.1.getD I.fsite.1 0))),
    ⟨sph.topList, sph.topList, [], (st3 I).2.2 (peelN sph).2.2.2⟩ ::
      (((List.range sph.cells.length).filter fun k =>
          decide ((peelN sph).2.1.getD
            (((List.finRange sph.cells.length).map fun t => (sph.refs t).faceA.1).getD k 0) 0 = 1)).map
          (fun k =>
            let c := sph.cells.getD k emptyCell
            Cell.mk c.ports c.verts c.edges ((st3 I).2.2 ((peelN sph).2.2.1.getD
              (((List.finRange sph.cells.length).map fun t => (sph.refs t).faceA.1).getD k 0) 0))) ++
        lhFarCells I.Ma.cells
          ((List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceA.1)
          ((List.finRange I.Ma.cells.length).map fun k => (I.Ma.refs k).faceB.1)
          (peelA I).2.1 (peelA I).2.2.1 (fun x => (st3 I).2.1 ((st2 I).2.1 ((st1 I).2.2 x))) ++
        lhFarCells I.Mr.cells
          ((List.finRange I.Mr.cells.length).map fun k => (I.Mr.refs k).faceA.1)
          ((List.finRange I.Mr.cells.length).map fun k => (I.Mr.refs k).faceB.1)
          (peelR I).2.1 (peelR I).2.2.1 (fun x => (st3 I).2.1 ((st2 I).2.2 x))), 0⟩

private theorem getD_eq_c {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] :=
  List.getD_eq_getElem _ _ h

private theorem nds_getD_zero {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (W : LetterChord M f Ω) :
    W.nds.getD 0 0 = W.startLab := by
  unfold LetterChord.startLab
  rw [List.getD_eq_getElem _ _ (by have := W.hlen; wr_omega), W.hfirst]

private theorem nds_getLastD {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (W : LetterChord M f Ω) :
    W.nds.getLastD 0 = W.endLab := by
  unfold LetterChord.endLab
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, W.hlen,
    show W.Φ.length + 1 - 1 = W.Φ.length by wr_omega, List.getElem?_eq_getElem (by rw [W.hlen]; wr_omega),
    Option.getD_some, W.hlast]

private theorem lcBankSeg_eq (bank : List ℕ) (u v : ℕ) : lcBankSeg bank u v = letterSeg bank u v :=
  rfl

-- The program reads its pastes through `let (Q, l, r) := …`, so the two sides read the same pastes
-- in two ways. With the pastes, cuts and skeleton kept closed, `rfl` checks that the two readings
-- agree without computing the maps.
attribute [local irreducible] lcPasteNDet lcPeelDet crosscapBandSkelDet in
/-- **The host of the program is `hostC`** when the data of the program are those of `I`. -/
theorem letterCrossHostDet_H {cr : LetterCrossCropDet} {rc2 : LetterCrossRectDet}
    {rf : LetterCrossRefineDet} {sp : LetterCrossSphereDet}
    (hm : LetterCrossHostMatch I cr rc2 rf sp) :
    (letterCrossHostDet cr rc2 rf sp).H = hostC I := by
  have h0 : I.inX.getD (max (I.inX.idxOf I.W2.startLab) (I.inX.idxOf I.S1.startLab)) 0 = I.c0 :=
    getD_eq_c I.iX0_lt
  have h1 : I.inX.getD (min (I.inX.idxOf I.W1.endLab) (I.inX.idxOf I.S2.endLab)) 0 = I.c1 :=
    getD_eq_c I.iX1_lt
  have h2 : I.inY.getD (min (I.inY.idxOf I.W1.startLab) (I.inY.idxOf I.S1.endLab)) 0 = I.c2 :=
    getD_eq_c I.iY1_lt
  have h3 : I.inY.getD (max (I.inY.idxOf I.W2.endLab) (I.inY.idxOf I.S2.startLab)) 0 = I.c3 :=
    getD_eq_c I.iY0_lt
  -- the three cuts of the program are those of `I`
  have hpA : (if hfa : sp.fa < rf.M_A.F then
      lcPeelDet rf.M_A (lcTwoChordCycleDet rf.M_A ⟨sp.fa, hfa⟩ sp.Ωc.length
        sp.W1.i1 sp.W1.i2 sp.W2.i1 sp.W2.i2 sp.W1.Φ sp.W2.Φ).1
        (lcTwoChordCycleDet rf.M_A ⟨sp.fa, hfa⟩ sp.Ωc.length
        sp.W1.i1 sp.W1.i2 sp.W2.i1 sp.W2.i2 sp.W1.Φ sp.W2.Φ).2
      else (rf.M_A, [], [], 0)) = peelA I := by
    rw [hm.hMa, hm.hfa, dite_eq_left I.fa.2, Fin.eta, hm.hΩc, hm.hW1.1, hm.hW1.2.2.1,
      hm.hW1.2.2.2, hm.hW2.1, hm.hW2.2.2.1, hm.hW2.2.2.2, lcTwoChordCycleDet_eq I.farA]
  have hpR : (if hfr : rc2.f_rect < rf.M_R.F then
      lcPeelDet rf.M_R (lcTwoChordCycleDet rf.M_R ⟨rc2.f_rect, hfr⟩ sp.Λ.length
        sp.S2.i1 sp.S2.i2 sp.S1.i1 sp.S1.i2 sp.S2.Φ sp.S1.Φ).1
        (lcTwoChordCycleDet rf.M_R ⟨rc2.f_rect, hfr⟩ sp.Λ.length
        sp.S2.i1 sp.S2.i2 sp.S1.i1 sp.S1.i2 sp.S2.Φ sp.S1.Φ).2
      else (rf.M_R, [], [], 0)) = peelR I := by
    rw [hm.hMr, hm.hfr, dite_eq_left I.fr.2, Fin.eta, hm.hΛ, hm.hS1.1, hm.hS1.2.2.1,
      hm.hS1.2.2.2, hm.hS2.1, hm.hS2.2.2.1, hm.hS2.2.2.2, lcTwoChordCycleDet_eq I.farR]
  have hpN : (if hft : sp.fOut < sp.A_sph.F then
      lcPeelDet sp.A_sph (lcFlagsFin sp.A_sph (sp.Γ.getD (sp.Γ.length - 1) [])) ⟨sp.fOut, hft⟩
      else (sp.A_sph, [], [], 0)) = peelN sph := by
    rw [hm.hsM, hm.hfOut, dite_eq_left sph.fOut.2, Fin.eta, hm.hΓ, LetterKind.lcFlagsFin_map_val]
  unfold letterCrossHostDet
  dsimp only
  rw [hpA, hpR, hpN, hm.hsM]
  simp only [hm.hMaCells, hm.hMaFaceAs, hm.hMaFaceBs, hm.hfsite, hm.hMrCells, hm.hMrFaceAs,
    hm.hMrFaceBs, hm.hXb, hm.hinX, hm.hinY, hm.hyR, hm.hy1, hm.hfOut, hm.hΓ, hm.hsCells,
    hm.hsFaceAs, hm.hW1.2.1, hm.hW2.2.1, hm.hS1.2.1, hm.hS2.2.1, nds_getD_zero, nds_getLastD,
    lcBankSeg_eq, h0, h1, h2, h3, topNodes_eq]
  simp only [hostC, st1, st2, st3, skel, flagN, nearFlag, lcAlignFlag, lhcRot, lhFarCells,
    LetterCrossHostInput.sX, LetterCrossHostInput.sY, LetterCrossHostInput.sG1,
    LetterCrossHostInput.sG2, LetterCrossHostInput.sR, LetterCrossHostInput.sL,
    LetterCrossHostInput.iX0, LetterCrossHostInput.iX1, LetterCrossHostInput.iY0,
    LetterCrossHostInput.iY1, LetterCrossHostInput.Yb]
  rfl

end

end MinorDecomp.CrossHostCert
