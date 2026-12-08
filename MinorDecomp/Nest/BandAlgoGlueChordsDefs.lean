/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsFour
import MinorDecomp.Wram.FastArithHook

/-!
# Glue Procedures for Chord Pieces: Top-Level Definitions & Bundles

Shared input/pointer structures, bundled heap ownership assertions, validity predicates,
and helper lemmas for the split top-level `lcBuildChordPieces` procedures (`lcBuildChordPiecesA`,
`lcBuildChordPiecesB`, `lcBuildChordPieces`).
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std Nest

/-! ## 1. Input, Pointer Bundle, and Derived Sub-Inputs -/

@[expose] public section

/-- Full input of `lcBuildChordPieces`. -/
structure BuildChordPiecesInput where
  banks : CrossBanksInput
  paths : CrossChordPathsInput
  railA : Path
  railB : Path
  M_R : NodeMap
  f_rect : ℕ
  hfRect : f_rect < M_R.F
  isNodeA : List ℕ
  edgeCellA : List ℕ
  chordTabA : List ℕ
  isNodeR : List ℕ
  edgeCellR : List ℕ
  chordTabR : List ℕ
  rTankW1 : ℕ
  rTankS1 : ℕ
  rTankW2 : ℕ
  rTankS2 : ℕ
  capFlat : ℕ

/-- All 10 descriptor pointer bundles for `lcBuildChordPieces`. -/
structure BuildChordPiecesPtrs where
  bp : BanksBufPtrs
  pp : PathsBufPtrs
  rp : RailsBufPtrs
  mA : MapDescPtrs
  mR : MapDescPtrs
  bW1 : PieceBufPtrs
  bS1 : PieceBufPtrs
  bW2 : PieceBufPtrs
  bS2 : PieceBufPtrs
  ro : RingOutBufPtrs

/-- Traced boundary-node list of a chord piece input. -/
def lcPieceNds (inP : TracePeelChordInput) : List ℕ :=
  (tracePathDet inP.P (fun v => decide (inP.isNodeTab.getD v 0 ≠ 0))
    (fun e => inP.edgeCellTab.getD e 0) (chordLookup10 inP.chordTab)).2

/-- Glue flag `g` of a chord piece input. -/
noncomputable def lcPieceGlue (inP : TracePeelChordInput) : ℕ :=
  let tr := tracePathDet inP.P (fun v => decide (inP.isNodeTab.getD v 0 ≠ 0))
    (fun e => inP.edgeCellTab.getD e 0) (chordLookup10 inP.chordTab)
  let ch := lcBuildChordPiece inP.M inP.f inP.Ω tr.1 tr.2
  if h : ch.bdry < ch.piece.F then
    lcGlueFlagVal ch.piece ⟨ch.bdry, h⟩ ch.piece.F inP.target inP.useT1 else 0

/-- 6-word metadata list `[i1, i2, piece.F, bdry, g, |nds|]` of a chord piece input. -/
noncomputable def lcPieceMeta (inP : TracePeelChordInput) : List ℕ :=
  let tr := tracePathDet inP.P (fun v => decide (inP.isNodeTab.getD v 0 ≠ 0))
    (fun e => inP.edgeCellTab.getD e 0) (chordLookup10 inP.chordTab)
  let ch := lcBuildChordPiece inP.M inP.f inP.Ω tr.1 tr.2
  [ch.i1, ch.i2, ch.piece.F, ch.bdry, lcPieceGlue inP, tr.2.length]

/-- Derived `TwoPiecesAInput` from `BuildChordPiecesInput`. -/
abbrev buildChordPiecesTwoA (x : BuildChordPiecesInput) : TwoPiecesAInput :=
  ⟨x.banks, x.paths, x.isNodeA, x.edgeCellA, x.chordTabA, x.rTankW1, x.rTankW2⟩

/-- Derived `TwoPiecesRInput` from `BuildChordPiecesInput`. -/
abbrev buildChordPiecesTwoR (x : BuildChordPiecesInput) : TwoPiecesRInput :=
  ⟨x.banks, x.railA, x.railB, x.M_R, x.f_rect, x.hfRect,
    x.isNodeR, x.edgeCellR, x.chordTabR, x.rTankS1, x.rTankS2⟩

/-- Derived `RunRing4OutInput` from `BuildChordPiecesInput`. -/
noncomputable abbrev buildChordPiecesRingOut (x : BuildChordPiecesInput) : RunRing4OutInput :=
  let dA := twoPiecesADerived (buildChordPiecesTwoA x)
  let dR := twoPiecesRDerived (buildChordPiecesTwoR x)
  let inW1 := dA.2.2.2.2.1
  let inW2 := dA.2.2.2.2.2
  let inS1 := dR.2.1
  let inS2 := dR.2.2
  ⟨x.banks, lcPieceNds inW1, lcPieceNds inS1, lcPieceNds inW2, lcPieceNds inS2,
    lcPieceMeta inW1, lcPieceMeta inS1, lcPieceMeta inW2, lcPieceMeta inS2,
    lcPieceGlue inW1, lcPieceGlue inS1, lcPieceGlue inW2, lcPieceGlue inS2, x.capFlat⟩

/-! ## 2. Bundled Heap Ownership Assertions -/

/-- Pre-owned boundaries descriptor and buffers. -/
def lcBanksOwnPre (x : CrossBanksInput) (pBanks : ℕ) (bp : BanksBufPtrs) : Assn :=
  Assn.list pBanks (banksDescList x bp) *
  Assn.list bp.pOmG x.Ω_g * Assn.list bp.pInX x.inX * Assn.list bp.pInY x.inY *
  Assn.list bp.pInR x.inR * Assn.list bp.pInL x.inL *
  Assn.free bp.pLOm x.Ω_g.length *
  Assn.free bp.pXb (x.inX.length + 2) * Assn.free bp.pYb (x.inY.length + 2) *
  Assn.free bp.pInG1 x.Ω_g.length * Assn.free bp.pInG2 x.Ω_g.length *
  Assn.free bp.pOmC x.Ω_g.length *
  Assn.free bp.pLam ((x.inX.length + 2) + x.inR.length + (x.inY.length + 2) + x.inL.length) *
  Assn.free bp.pBMeta 3

/-- Post-owned boundaries buffers untouched after `lcRunCrossBanks`. -/
def lcBanksRestPost (x : CrossBanksInput) (bp : BanksBufPtrs) (L_Ω inG1 inG2 : List ℕ) : Assn :=
  Assn.list bp.pOmG x.Ω_g * Assn.list bp.pInX x.inX * Assn.list bp.pInY x.inY *
  Assn.list bp.pLOm L_Ω *
  Assn.free (bp.pInG1 + inG1.length) (x.Ω_g.length - inG1.length) *
  Assn.free (bp.pInG2 + inG2.length) (x.Ω_g.length - inG2.length)

/-- Post-owned boundaries buffers read by `lcRunRing4Out`. -/
def lcBanksRing4Post (x : CrossBanksInput) (bp : BanksBufPtrs)
    (Xb Yb inG1 inG2 : List ℕ) (fa : ℕ) : Assn :=
  Assn.list bp.pXb Xb * Assn.list bp.pYb Yb *
  Assn.list bp.pInG1 inG1 * Assn.list bp.pInG2 inG2 *
  Assn.list bp.pInR x.inR * Assn.list bp.pInL x.inL *
  Assn.list bp.pBMeta [fa, inG1.length, inG2.length]

/-- Full post-owned boundaries buffers. -/
def lcBanksOwnPost (x : CrossBanksInput) (pBanks : ℕ) (bp : BanksBufPtrs) : Assn :=
  let L_Ω := x.Ω_g.rotate (x.Ω_g.idxOf x.x0)
  let a0 := L_Ω.idxOf x.x1
  let b0 := L_Ω.idxOf x.y1
  let Xb := [x.x1] ++ x.inX ++ [x.xR]
  let Yb := [x.y1] ++ x.inY.reverse ++ [x.yR]
  let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
  let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
  let Ωc := Xb ++ inG1 ++ Yb ++ inG2
  let Λ := Xb ++ x.inR ++ Yb.reverse ++ x.inL
  let fa := (x.M_A.faceStep^[x.Ω_g.idxOf x.x1] ⟨x.hole_out, x.hHole⟩).1
  Assn.list pBanks (banksDescList x bp) *
  Assn.list bp.pOmC Ωc * Assn.list bp.pLam Λ *
  lcBanksRing4Post x bp Xb Yb inG1 inG2 fa *
  lcBanksRestPost x bp L_Ω inG1 inG2

/-- Pre-owned paths descriptor and buffers. -/
def lcPathsOwnPre (x : CrossChordPathsInput) (pPaths : ℕ) (pp : PathsBufPtrs) : Assn :=
  Assn.list pPaths (pathsDescList x pp) *
  Assn.list pp.pCiV x.Ci.verts * Assn.list pp.pCiE x.Ci.edges * Assn.list pp.pOmM x.omMask *
  Assn.list pp.pRXaV x.radXa.verts * Assn.list pp.pRXaE x.radXa.edges *
  Assn.list pp.pRYaV x.radYa.verts * Assn.list pp.pRYaE x.radYa.edges *
  Assn.list pp.pRXbV x.radXb.verts * Assn.list pp.pRXbE x.radXb.edges *
  Assn.list pp.pRYbV x.radYb.verts * Assn.list pp.pRYbE x.radYb.edges *
  Assn.free pp.pRingM x.nG *
  Assn.free pp.pArcGV (x.Ci.verts.length + 1) * Assn.free pp.pArcGE x.Ci.verts.length *
  Assn.free pp.pArcWV (x.Ci.verts.length + 1) * Assn.free pp.pArcWE x.Ci.verts.length *
  Assn.free pp.pW1V x.capW1V * Assn.free pp.pW1E x.capW1E *
  Assn.free pp.pW2V x.capW2V * Assn.free pp.pW2E x.capW2E * Assn.free pp.pPLen 2

/-- Post-owned `W1`/`W2` path descriptor and buffers read by `lcRunTwoPiecesA`. -/
def lcPathsW1W2Post (x : CrossChordPathsInput) (pPaths : ℕ) (pp : PathsBufPtrs)
    (pW1 pW2 : Path) : Assn :=
  Assn.list pPaths (pathsDescList x pp) *
  Assn.list pp.pW1V pW1.verts * Assn.list pp.pW1E pW1.edges *
  Assn.list pp.pW2V pW2.verts * Assn.list pp.pW2E pW2.edges *
  Assn.list pp.pPLen [pW1.edges.length, pW2.edges.length]

/-- Post-owned paths buffers untouched after `lcRunCrossPaths`. -/
def lcPathsRestPost (x : CrossChordPathsInput) (pp : PathsBufPtrs)
    (rMask : List ℕ) (arcG arcW pW1 pW2 : Path) : Assn :=
  Assn.list pp.pCiV x.Ci.verts * Assn.list pp.pCiE x.Ci.edges * Assn.list pp.pOmM x.omMask *
  Assn.list pp.pRXaV x.radXa.verts * Assn.list pp.pRXaE x.radXa.edges *
  Assn.list pp.pRYaV x.radYa.verts * Assn.list pp.pRYaE x.radYa.edges *
  Assn.list pp.pRXbV x.radXb.verts * Assn.list pp.pRXbE x.radXb.edges *
  Assn.list pp.pRYbV x.radYb.verts * Assn.list pp.pRYbE x.radYb.edges *
  Assn.list pp.pRingM rMask *
  Assn.list pp.pArcGV arcG.verts * Assn.block (pp.pArcGV + arcG.verts.length) (x.Ci.verts.length + 1 - arcG.verts.length) *
  Assn.list pp.pArcGE arcG.edges * Assn.block (pp.pArcGE + arcG.edges.length) (x.Ci.verts.length - arcG.edges.length) *
  Assn.list pp.pArcWV arcW.verts * Assn.block (pp.pArcWV + arcW.verts.length) (x.Ci.verts.length + 1 - arcW.verts.length) *
  Assn.list pp.pArcWE arcW.edges * Assn.block (pp.pArcWE + arcW.edges.length) (x.Ci.verts.length - arcW.edges.length) *
  Assn.free (pp.pW1V + pW1.verts.length) (x.capW1V - pW1.verts.length) *
  Assn.free (pp.pW1E + pW1.edges.length) (x.capW1E - pW1.edges.length) *
  Assn.free (pp.pW2V + pW2.verts.length) (x.capW2V - pW2.verts.length) *
  Assn.free (pp.pW2E + pW2.edges.length) (x.capW2E - pW2.edges.length)

/-- Full post-owned paths buffers. -/
def lcPathsOwnPost (x : CrossChordPathsInput) (pPaths : ℕ) (pp : PathsBufPtrs) : Assn :=
  let rMask := markListMask x.nG x.Ci.verts
  let axA := lastIdxInMask rMask x.radXa.verts
  let ayA := lastIdxInMask rMask x.radYa.verts
  let axB := lastIdxInMask rMask x.radXb.verts
  let ayB := lastIdxInMask rMask x.radYb.verts
  let fXA := bandCutDet x.radXa x.omMask
  let fYA := bandCutDet x.radYa x.omMask
  let fXB := bandCutDet x.radXb x.omMask
  let fYB := bandCutDet x.radYb x.omMask
  let uA := x.radXa.verts.getD axA 0
  let vA := x.radYa.verts.getD ayA 0
  let uB := x.radXb.verts.getD axB 0
  let vB := x.radYb.verts.getD ayB 0
  let arcG := lcCycleArcAvoiding x.Ci uB vA [uA, vB]
  let arcW := lcCycleArcAvoiding x.Ci vB uA [uB, vA]
  let pW1 := lcChordPathDet x.radYa ayA fYA arcG x.radXb axB fXB
  let pW2 := lcChordPathDet x.radXa axA fXA arcW x.radYb ayB fYB
  lcPathsW1W2Post x pPaths pp pW1 pW2 * lcPathsRestPost x pp rMask arcG arcW pW1 pW2

/-- Pre-owned paths descriptor and buffers. -/
def lcRailsOwnPre (railA railB : Path) (fRect pRails : ℕ) (rp : RailsBufPtrs) : Assn :=
  Assn.list pRails (railsDescList railA railB fRect rp) *
  Assn.list rp.pRaV railA.verts * Assn.list rp.pRaE railA.edges *
  Assn.list rp.pRbV railB.verts * Assn.list rp.pRbE railB.edges *
  Assn.free rp.pRbRV railB.verts.length * Assn.free rp.pRbRE railB.edges.length

/-- Post-owned paths descriptor and buffers (with `railB.reverse` populated). -/
def lcRailsOwnPost (railA railB : Path) (fRect pRails : ℕ) (rp : RailsBufPtrs) : Assn :=
  Assn.list pRails (railsDescList railA railB fRect rp) *
  Assn.list rp.pRaV railA.verts * Assn.list rp.pRaE railA.edges *
  Assn.list rp.pRbV railB.verts * Assn.list rp.pRbE railB.edges *
  Assn.list rp.pRbRV railB.reverse.verts * Assn.list rp.pRbRE railB.reverse.edges

/-- Descriptor + `(t0, t1)` tables of `M_A`. -/
def lcMapAT01Own (M_A : NodeMap) (pMapA : ℕ) (mA : MapDescPtrs) : Assn :=
  Assn.list pMapA [mA.pIN, mA.pEC, mA.pCh, mA.pT0, mA.pT1, mA.pT2, mA.pLb, M_A.F] *
  Assn.list mA.pT0 (mapT0Table M_A.toMap) * Assn.list mA.pT1 (mapT1Table M_A.toMap)

/-- Remaining tables of `M_A`. -/
def lcMapARestOwn (x : BuildChordPiecesInput) (mA : MapDescPtrs) : Assn :=
  Assn.list mA.pIN x.isNodeA * Assn.list mA.pEC x.edgeCellA * Assn.list mA.pCh x.chordTabA *
  Assn.list mA.pT2 (mapT2Table x.banks.M_A.toMap) * Assn.list mA.pLb (nodeMapLabEnc x.banks.M_A)

/-- Full owned tables of `M_A`. -/
def lcMapAOwn (x : BuildChordPiecesInput) (pMapA : ℕ) (mA : MapDescPtrs) : Assn :=
  lcMapAT01Own x.banks.M_A pMapA mA * lcMapARestOwn x mA

/-- Full owned tables of `M_R`. -/
def lcMapROwn (x : BuildChordPiecesInput) (pMapR : ℕ) (mR : MapDescPtrs) : Assn :=
  Assn.list pMapR [mR.pIN, mR.pEC, mR.pCh, mR.pT0, mR.pT1, mR.pT2, mR.pLb, x.M_R.F] *
  Assn.list mR.pIN x.isNodeR * Assn.list mR.pEC x.edgeCellR * Assn.list mR.pCh x.chordTabR *
  Assn.list mR.pT0 (mapT0Table x.M_R.toMap) * Assn.list mR.pT1 (mapT1Table x.M_R.toMap) *
  Assn.list mR.pT2 (mapT2Table x.M_R.toMap) * Assn.list mR.pLb (nodeMapLabEnc x.M_R)

/-- Pre-owned cycle-output descriptor and scratch/output buffers. -/
def lcRingOutOwnPre (capFlat pRingOut : ℕ) (ro : RingOutBufPtrs) : Assn :=
  Assn.list pRingOut [ro.pIdx12, ro.pCorners, ro.pOffs, ro.pFlat, ro.pGlue] *
  Assn.free ro.pIdx12 12 * Assn.free ro.pCorners 8 * Assn.free ro.pOffs 13 *
  Assn.free ro.pFlat capFlat * Assn.free ro.pGlue 4

/-- Post-owned cycle-output descriptor and populated corners, 12 edge lists, and `[g0..g3]`. -/
def lcRingOutOwnPost (x : BuildChordPiecesInput) (pRingOut : ℕ) (ro : RingOutBufPtrs) : Assn :=
  let rOut := buildChordPiecesRingOut x
  let rIn := runRing4Input rOut
  let edges := lcCrossRing4Edges rIn
  Assn.list pRingOut [ro.pIdx12, ro.pCorners, ro.pOffs, ro.pFlat, ro.pGlue] *
  Assn.list ro.pIdx12 (lcRing4Idx8 rIn ++ lcRing4B4 rIn) *
  Assn.list ro.pCorners (lcCrossRing4Corners rIn) *
  Assn.list ro.pOffs (csrListOffs edges) *
  Assn.list ro.pFlat edges.flatten *
  Assn.free (ro.pFlat + edges.flatten.length) (x.capFlat - edges.flatten.length) *
  Assn.list ro.pGlue [rOut.g0, rOut.g1, rOut.g2, rOut.g3]

/-! ## 3. Pure Validity Predicates -/

/-- Pure preconditions and word-size bounds for the boundaries step (`lcRunCrossBanks`). -/
def lcBanksValid (w : ℕ) (x : CrossBanksInput) (pBanks : ℕ) (bp : BanksBufPtrs) : Prop :=
  let L_Ω := x.Ω_g.rotate (x.Ω_g.idxOf x.x0)
  let a0 := L_Ω.idxOf x.x1
  let b0 := L_Ω.idxOf x.y1
  let lenXb := x.inX.length + 2
  let lenYb := x.inY.length + 2
  let lenLam := lenXb + x.inR.length + lenYb + x.inL.length
  a0 + lenXb ≤ b0 ∧ b0 + lenYb ≤ x.Ω_g.length ∧
  pBanks + 24 < 2 ^ w ∧
  bp.pOmG + x.Ω_g.length < 2 ^ w ∧ bp.pInX + x.inX.length < 2 ^ w ∧
  bp.pInY + x.inY.length < 2 ^ w ∧ bp.pInR + x.inR.length < 2 ^ w ∧
  bp.pInL + x.inL.length < 2 ^ w ∧
  bp.pLOm + x.Ω_g.length < 2 ^ w ∧ bp.pXb + lenXb < 2 ^ w ∧
  bp.pYb + lenYb < 2 ^ w ∧ bp.pInG1 + x.Ω_g.length < 2 ^ w ∧
  bp.pInG2 + x.Ω_g.length < 2 ^ w ∧ bp.pOmC + x.Ω_g.length < 2 ^ w ∧
  bp.pLam + lenLam < 2 ^ w ∧ bp.pBMeta + 3 < 2 ^ w ∧
  2 * x.Ω_g.length + 2 < 2 ^ w ∧ x.x0 < 2 ^ w ∧ x.x1 < 2 ^ w ∧
  x.xR < 2 ^ w ∧ x.y1 < 2 ^ w ∧ x.yR < 2 ^ w

/-- Pure preconditions and word-size bounds for the cross-paths step (`lcRunCrossPaths`). -/
def lcPathsValid (w : ℕ) (x : CrossChordPathsInput) (pPaths : ℕ) (pp : PathsBufPtrs) : Prop :=
  let rMask := markListMask x.nG x.Ci.verts
  let axA := lastIdxInMask rMask x.radXa.verts
  let ayA := lastIdxInMask rMask x.radYa.verts
  let axB := lastIdxInMask rMask x.radXb.verts
  let ayB := lastIdxInMask rMask x.radYb.verts
  let fXA := bandCutDet x.radXa x.omMask
  let fYA := bandCutDet x.radYa x.omMask
  let fXB := bandCutDet x.radXb x.omMask
  let fYB := bandCutDet x.radYb x.omMask
  let uA := x.radXa.verts.getD axA 0
  let vA := x.radYa.verts.getD ayA 0
  let uB := x.radXb.verts.getD axB 0
  let vB := x.radYb.verts.getD ayB 0
  let arcG := lcCycleArcAvoiding x.Ci uB vA [uA, vB]
  let arcW := lcCycleArcAvoiding x.Ci vB uA [uB, vA]
  let pathW1 := lcChordPathDet x.radYa ayA fYA arcG x.radXb axB fXB
  let pathW2 := lcChordPathDet x.radXa axA fXA arcW x.radYb ayB fYB
  x.Ci.edges.length = x.Ci.verts.length ∧ 0 < x.Ci.verts.length ∧
  (∀ v ∈ x.radXa.verts, v < x.nG ∧ v < x.omMask.length) ∧
  (∀ v ∈ x.radYa.verts, v < x.nG ∧ v < x.omMask.length) ∧
  (∀ v ∈ x.radXb.verts, v < x.nG ∧ v < x.omMask.length) ∧
  (∀ v ∈ x.radYb.verts, v < x.nG ∧ v < x.omMask.length) ∧
  axA ≤ fXA ∧ fXA < x.radXa.verts.length ∧ fXA ≤ x.radXa.edges.length ∧
  ayA ≤ fYA ∧ fYA < x.radYa.verts.length ∧ fYA ≤ x.radYa.edges.length ∧
  axB ≤ fXB ∧ fXB < x.radXb.verts.length ∧ fXB ≤ x.radXb.edges.length ∧
  ayB ≤ fYB ∧ fYB < x.radYb.verts.length ∧ fYB ≤ x.radYb.edges.length ∧
  uA ∈ x.Ci.verts ∧ vA ∈ x.Ci.verts ∧ uB ∈ x.Ci.verts ∧ vB ∈ x.Ci.verts ∧
  pathW1.verts.length ≤ x.capW1V ∧ pathW1.edges.length ≤ x.capW1E ∧
  pathW2.verts.length ≤ x.capW2V ∧ pathW2.edges.length ≤ x.capW2E ∧
  pPaths + 27 < 2 ^ w ∧
  pp.pCiV + x.Ci.verts.length < 2 ^ w ∧ pp.pCiE + x.Ci.verts.length < 2 ^ w ∧
  pp.pOmM + x.omMask.length < 2 ^ w ∧ pp.pRingM + x.nG < 2 ^ w ∧
  pp.pRXaV + x.radXa.verts.length < 2 ^ w ∧ pp.pRXaE + x.radXa.edges.length < 2 ^ w ∧
  pp.pRYaV + x.radYa.verts.length < 2 ^ w ∧ pp.pRYaE + x.radYa.edges.length < 2 ^ w ∧
  pp.pRXbV + x.radXb.verts.length < 2 ^ w ∧ pp.pRXbE + x.radXb.edges.length < 2 ^ w ∧
  pp.pRYbV + x.radYb.verts.length < 2 ^ w ∧ pp.pRYbE + x.radYb.edges.length < 2 ^ w ∧
  pp.pArcGV + x.Ci.verts.length + 1 < 2 ^ w ∧ pp.pArcGE + x.Ci.verts.length < 2 ^ w ∧
  pp.pArcWV + x.Ci.verts.length + 1 < 2 ^ w ∧ pp.pArcWE + x.Ci.verts.length < 2 ^ w ∧
  pp.pW1V + x.capW1V < 2 ^ w ∧ pp.pW1E + x.capW1E < 2 ^ w ∧
  pp.pW2V + x.capW2V < 2 ^ w ∧ pp.pW2E + x.capW2E < 2 ^ w ∧
  pp.pPLen + 2 < 2 ^ w ∧ 2 * x.Ci.verts.length + 2 < 2 ^ w

/-- Pure word-size bounds for the paths and map descriptors (`M_A`, `M_R`). -/
def lcRailsMapsValid (w : ℕ) (x : BuildChordPiecesInput)
    (pRails pMapA pMapR : ℕ) (rp : RailsBufPtrs) (mA mR : MapDescPtrs) : Prop :=
  x.railA.edges.length + 1 = x.railA.verts.length ∧
  x.railB.edges.length + 1 = x.railB.verts.length ∧
  pRails + 9 < 2 ^ w ∧ pMapA + 8 < 2 ^ w ∧ pMapR + 8 < 2 ^ w ∧
  rp.pRaV + x.railA.verts.length < 2 ^ w ∧ rp.pRaE + x.railA.edges.length < 2 ^ w ∧
  rp.pRbV + x.railB.verts.length < 2 ^ w ∧ rp.pRbE + x.railB.edges.length < 2 ^ w ∧
  rp.pRbRV + x.railB.verts.length < 2 ^ w ∧ rp.pRbRE + x.railB.edges.length < 2 ^ w ∧
  mA.pIN + x.isNodeA.length < 2 ^ w ∧ mA.pEC + x.edgeCellA.length < 2 ^ w ∧
  mA.pCh + x.chordTabA.length < 2 ^ w ∧ mA.pT0 + x.banks.M_A.F < 2 ^ w ∧
  mA.pT1 + x.banks.M_A.F < 2 ^ w ∧ mA.pT2 + x.banks.M_A.F < 2 ^ w ∧
  mA.pLb + x.banks.M_A.F < 2 ^ w ∧
  mR.pIN + x.isNodeR.length < 2 ^ w ∧ mR.pEC + x.edgeCellR.length < 2 ^ w ∧
  mR.pCh + x.chordTabR.length < 2 ^ w ∧ mR.pT0 + x.M_R.F < 2 ^ w ∧
  mR.pT1 + x.M_R.F < 2 ^ w ∧ mR.pT2 + x.M_R.F < 2 ^ w ∧
  mR.pLb + x.M_R.F < 2 ^ w

/-- Pure preconditions and word-size bounds for the cycle-4 output step (`lcRunRing4Out`). -/
def lcRing4OutValid (w : ℕ) (x : BuildChordPiecesInput) (pRingOut : ℕ) (ro : RingOutBufPtrs) :
    Prop :=
  let rOut := buildChordPiecesRingOut x
  let rIn := runRing4Input rOut
  2 ≤ rOut.ndsW1.length ∧ 2 ≤ rOut.ndsS1.length ∧
  2 ≤ rOut.ndsW2.length ∧ 2 ≤ rOut.ndsS2.length ∧
  rOut.ndsW2.getD 0 0 ∈ rIn.Xb ∧ rOut.ndsS1.getD 0 0 ∈ rIn.Xb ∧
  rOut.ndsW1.getLastD 0 ∈ rIn.Xb ∧ rOut.ndsS2.getLastD 0 ∈ rIn.Xb ∧
  rOut.ndsW1.getD 0 0 ∈ rIn.Yb ∧ rOut.ndsS1.getLastD 0 ∈ rIn.Yb ∧
  rOut.ndsW2.getLastD 0 ∈ rIn.Yb ∧ rOut.ndsS2.getD 0 0 ∈ rIn.Yb ∧
  (lcCrossRing4Edges rIn).flatten.length ≤ x.capFlat ∧
  pRingOut + 5 < 2 ^ w ∧ ro.pIdx12 + 12 < 2 ^ w ∧ ro.pCorners + 8 < 2 ^ w ∧
  ro.pOffs + 13 < 2 ^ w ∧ ro.pFlat + x.capFlat < 2 ^ w ∧
  ro.pGlue + 4 < 2 ^ w

/-- Pure preconditions and word-size bounds for `lcBuildChordPieces`. -/
def lcBuildChordPiecesValid (w : ℕ) (x : BuildChordPiecesInput) (ptrs : BuildChordPiecesPtrs)
    (pBanks pPaths pRails pMapA pMapR pW1 pS1 pW2 pS2 pRingOut : ℕ) : Prop :=
  let dA := twoPiecesADerived (buildChordPiecesTwoA x)
  let dR := twoPiecesRDerived (buildChordPiecesTwoR x)
  lcBanksValid w x.banks pBanks ptrs.bp ∧
  lcPathsValid w x.paths pPaths ptrs.pp ∧
  lcRailsMapsValid w x pRails pMapA pMapR ptrs.rp ptrs.mA ptrs.mR ∧
  lcPieceBufValid w dA.2.2.2.2.1 pW1 ptrs.bW1 ∧
  lcPieceBufValid w dR.2.1 pS1 ptrs.bS1 ∧
  lcPieceBufValid w dA.2.2.2.2.2 pW2 ptrs.bW2 ∧
  lcPieceBufValid w dR.2.2 pS2 ptrs.bS2 ∧
  lcRing4OutValid w x pRingOut ptrs.ro ∧
  27 < 2 ^ w

end

/-! ## 4. Shared Helper Lemmas & Irreducible Frame Box -/

public section

/-- Irreducible wrapper so `sep_frame` never unfolds idle heap bundles during `isDefEq`. -/
irreducible_def lcSepBox (A : Assn) : Assn := A

theorem lcSepBox_eq (A : Assn) : lcSepBox A = A := by rw [lcSepBox_def]

theorem lcPieceNds_length_le (inP : TracePeelChordInput) :
    (lcPieceNds inP).length ≤ inP.P.verts.length := by
  simp only [lcPieceNds, tracePathDet, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem lcPieceBufValid_ptrs {w : ℕ} {inP : TracePeelChordInput} {pPiece : ℕ}
    {b : PieceBufPtrs} (h : lcPieceBufValid w inP pPiece b) :
    pPiece + 14 < 2 ^ w ∧ b.pNds + (lcPieceNds inP).length < 2 ^ w ∧ b.pMeta + 6 < 2 ^ w := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpPce, _, hpNds, _, _, _, _, _, _, _,
    _, _, _, _, hpMt, _, _⟩
  exact ⟨hpPce, Nat.lt_of_le_of_lt (Nat.add_le_add_left (lcPieceNds_length_le inP) _) hpNds, hpMt⟩

theorem lcBanks_lam_len (x : CrossBanksInput) :
    let Xb := [x.x1] ++ x.inX ++ [x.xR]
    let Yb := [x.y1] ++ x.inY.reverse ++ [x.yR]
    (Xb ++ x.inR ++ Yb.reverse ++ x.inL).length =
      (x.inX.length + 2) + x.inR.length + (x.inY.length + 2) + x.inL.length := by
  simp [List.length_append]; wr_omega

theorem lcBanks_inG1_len_le (x : CrossBanksInput) :
    let L_Ω := x.Ω_g.rotate (x.Ω_g.idxOf x.x0)
    let a0 := L_Ω.idxOf x.x1
    let b0 := L_Ω.idxOf x.y1
    let Xb := [x.x1] ++ x.inX ++ [x.xR]
    ((L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))).length ≤ x.Ω_g.length := by
  simp only [List.length_take, List.length_drop, List.length_rotate]; wr_omega

theorem lcBanks_inG2_len_le (x : CrossBanksInput)
    (hab : (x.Ω_g.rotate (x.Ω_g.idxOf x.x0)).idxOf x.x1 + (x.inX.length + 2) ≤
      (x.Ω_g.rotate (x.Ω_g.idxOf x.x0)).idxOf x.y1)
    (hbl : (x.Ω_g.rotate (x.Ω_g.idxOf x.x0)).idxOf x.y1 + (x.inY.length + 2) ≤ x.Ω_g.length) :
    let L_Ω := x.Ω_g.rotate (x.Ω_g.idxOf x.x0)
    let a0 := L_Ω.idxOf x.x1
    let b0 := L_Ω.idxOf x.y1
    let Yb := [x.y1] ++ x.inY.reverse ++ [x.yR]
    ((L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)).length ≤ x.Ω_g.length := by
  simp only [List.length_append, List.length_drop, List.length_take, List.length_rotate,
    List.length_reverse, List.length_singleton] at *
  wr_omega

theorem lcPieceMeta_len (inP : TracePeelChordInput) : (lcPieceMeta inP).length = 6 := rfl

theorem lcPieceMeta_get4 (inP : TracePeelChordInput) :
    (lcPieceMeta inP)[4]'(by simp [lcPieceMeta_len]) = lcPieceGlue inP := rfl

theorem lcPieceMeta_get5 (inP : TracePeelChordInput) :
    (lcPieceMeta inP)[5]? = some (lcPieceNds inP).length := rfl

theorem lcPieceBufOwnPost_eq (inP : TracePeelChordInput) (pPiece : ℕ) (b : PieceBufPtrs) :
    lcPieceBufOwnPost inP pPiece b =
      Assn.list pPiece [b.pPhi, b.pNds, b.pRing, b.pCyc, b.pOnC, b.pTank, b.pCycA, b.pKept,
        b.pOTN, b.pNT0, b.pNT1, b.pNT2, b.pNLab, b.pMeta] *
      Assn.list b.pNds (lcPieceNds inP) * Assn.list b.pMeta (lcPieceMeta inP) *
      lcPieceBufRestPost inP b := rfl

theorem lcRunRing4Input_Xb_len (x : RunRing4OutInput) :
    (runRing4Input x).Xb.length = x.banks.inX.length + 2 := by
  simp [runRing4Input]

theorem lcRunRing4Input_Yb_len (x : RunRing4OutInput) :
    (runRing4Input x).Yb.length = x.banks.inY.length + 2 := by
  simp [runRing4Input]

end

end MinorDecomp
