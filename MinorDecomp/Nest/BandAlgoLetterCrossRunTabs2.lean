/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunTabs
public import MinorDecomp.Nest.BandAlgoLetterCrossCertStrip
public import MinorDecomp.Nest.BandAlgoGluePiece2
public import MinorDecomp.Nest.BandAlgoGlueMap
public import MinorDecomp.Nest.BandAlgoLetterCrossCertOut
public import MinorDecomp.Nest.BandAlgoGluePlanarRef
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Table Layouts for Stages (d)–(f) of the Crosscap Letter Program (`BandAlgoLetterCrossRunTabs2`)

Defines the pointer records, descriptor layouts, word-size fit predicates, and separation-logic
table assertions for the second half of the deterministic crosscap Lemma 10.7 pipeline
(`letterCrossDet`, `Nest/BandAlgoLetterCrossDet.lean`):

- **Strip validity**: `LcRunValidStrip idx st` (the exact pure postcondition on `st` from
  `BandAlgoLetterCrossCertStrip.lean` matching `lemma107CrossRunPost`).
- **Stage (d) (`lcRunSphere`, calls 18–21)**: `lcRunSphChordTab`, `LcRunSpherePtrs`,
  `lcRunSphereDesc`, `lcRunSphereTabs`, `LcRunSpherePtrs.Fits` (tables of
  `letterCrossSphereDet idx cr rc2 rf`, immutable once written).
- **Stage (e) (`lcRunHost`, calls 22–24)**: `LcRunHostPtrs`, `lcRunHostDesc`, `lcRunHostTabs`,
  `LcRunHostPtrs.Fits` (encoded projective-plane host rendition `H.encode` and `holeIdx` of
  `letterCrossHostDet cr rc2 rf sp`).
- **Stage (f) auxiliaries and child cylinder callee (`lcRunOut`, calls 25–29)**:
  `LcRunOutAuxPtrs`, `lcRunOutAuxDesc`, `lcRunOutAuxTabs`, `LcRunOutAuxPtrs.Fits`, and the
  fixed-form callee specification `lcRunChildCylSpec` for call 29 (writing
  `(letterCrossDet idx st).cyl'` under `Lemma107Pre wallBandStepD idx`, `idx.ℓ = .crosscap`,
  `LcRunValidStrip idx st` and `LcRunSphChordOk idx st`), with its memory `lcRunChildCylSpace`
  and time `lcRunChildCylCost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 0. Strip Postcondition Predicate (`LcRunValidStrip`) -/

/-- Exact pure strip-output validity predicate shared by Stages (d)–(f), `lcRunChildCylSpec`, and
`lemma107CrossRunPost`. -/
noncomputable def LcRunValidStrip (idx : Lemma107Idx) (st : LetterCrossStripOut) : Prop :=
  ∃ (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK),
    LetterCrossStripValid idx hn hs hc_room hK cc st

/-! ## 1. Stage (d): Sphere Tables (`lcRunSphereTabs`) -/

/-- Parameterized 10-word-per-cell flat chord table of `sp.sphCells` produced by the four calls
to `lcPieceCells` during Stage (d) (`lcRunSphere`). -/
noncomputable def lcRunSphChordTabOf (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (rf : LetterCrossRefineDet) (sp : LetterCrossSphereDet) : List ℕ :=
  let Xb := sp.Xb; let Yb := sp.Yb; let inG1 := sp.inG1; let inG2 := sp.inG2
  let W1 := sp.W1; let S1 := sp.S1; let W2 := sp.W2; let S2 := sp.S2
  let pwA := Xb.idxOf (W2.nds.getD 0 0); let pcA := Xb.idxOf (S1.nds.getD 0 0)
  let pwB := Xb.idxOf (W1.nds.getLastD 0); let pcB := Xb.idxOf (S2.nds.getLastD 0)
  let qwA := Yb.idxOf (W1.nds.getD 0 0); let qcA := Yb.idxOf (S1.nds.getLastD 0)
  let qwB := Yb.idxOf (W2.nds.getLastD 0); let qcB := Yb.idxOf (S2.nds.getD 0 0)
  let b0p := max pwB pcB; let b1p := min qwA qcA; let b2p := min pwA pcA; let b3p := max qwB qcB
  let inO0 := (lcSlice Yb (b1p + 1) (qwA + 1) ++ W1.nds.tail.dropLast ++ lcSlice Xb pwB b0p).reverse
  let inO1 := (lcSlice Xb (b2p + 1) (pcA + 1) ++ S1.nds.tail.dropLast ++
    (lcSlice Yb (b1p + 1) (qcA + 1)).reverse).reverse
  let inO2 := lcSlice Xb (b2p + 1) (pwA + 1) ++ W2.nds.tail.dropLast ++ lcSlice Yb qwB b3p
  let inO3 := ((lcSlice Xb pcB b0p).reverse ++ S2.nds.tail.dropLast.reverse ++
    lcSlice Yb qcB b3p).reverse
  let B4 := letterRing4SkelDet rc2.xR rc2.y1 rc2.x1 rc2.yR
    (Xb.getD b0p 0) (Yb.getD b1p 0) (Xb.getD b2p 0) (Yb.getD b3p 0)
    inG1 rc2.inL inG2.reverse rc2.inR.reverse inO0 inO1 inO2 inO3
    (lcSlice Xb (b0p + 1) (Xb.length - 1)).reverse (lcSlice Yb 1 b1p)
    (lcSlice Xb 1 b2p) (lcSlice Yb (b3p + 1) (Yb.length - 1)).reverse
  let g0 := if h : W1.bdry < W1.piece.F then
    (W1.piece.faceStep^[lcFindFaceRot W1.piece ⟨W1.bdry, h⟩ W1.piece.F rc2.xR] ⟨W1.bdry, h⟩).1 else 0
  let g1 := if h : S1.bdry < S1.piece.F then
    (S1.piece.faceStep^[lcFindFaceRot S1.piece ⟨S1.bdry, h⟩ S1.piece.F rc2.y1] ⟨S1.bdry, h⟩).1 else 0
  let g2 := if h : W2.bdry < W2.piece.F then
    (W2.piece.t1 (W2.piece.faceStep^[lcFindFaceRot W2.piece ⟨W2.bdry, h⟩ W2.piece.F rc2.x1] ⟨W2.bdry, h⟩)).1 else 0
  let g3 := if h : S2.bdry < S2.piece.F then
    (S2.piece.t1 (S2.piece.faceStep^[lcFindFaceRot S2.piece ⟨S2.bdry, h⟩ S2.piece.F rc2.yR] ⟨S2.bdry, h⟩)).1 else 0
  let (P1, l1, r1) := lcPasteNDet B4 W1.piece 2 g0
  let (P2, l2, r2) := lcPasteNDet P1 S1.piece (l1 6) g1
  let (P3, l3, r3) := lcPasteNDet P2 W2.piece (l2 (l1 10)) g2
  let (_, l4, r4) := lcPasteNDet P3 S2.piece (l3 (l2 (l1 14))) g3
  let mp0 := W1.otn.map fun y => l4 (l3 (l2 (r1 y)))
  let mp1 := S1.otn.map fun y => l4 (l3 (r2 y))
  let mp2 := W2.otn.map fun y => l4 (r3 y)
  let mp3 := S2.otn.map fun y => r4 y
  let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
  let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
  let o1 := lcPieceRecPref [] cr.outerCells rf.faceAs_A rf.faceBs_A W1.side mp0 chA cr.outerCells.length
  let o2 := lcPieceRecPref o1 rc2.rectCells rf.faceAs_R rf.faceBs_R S1.side mp1 chR rc2.rectCells.length
  let o3 := lcPieceRecPref o2 cr.outerCells rf.faceAs_A rf.faceBs_A W2.side mp2 chA cr.outerCells.length
  let o4 := lcPieceRecPref o3 rc2.rectCells rf.faceAs_R rf.faceBs_R S2.side mp3 chR rc2.rectCells.length
  (o4.map (·.2.2.2)).flatten

/-- Deterministic 10-word-per-cell flat chord table of `sp.sphCells` produced by the four calls
to `lcPieceCells` during Stage (d) (`lcRunSphere`). -/
noncomputable def lcRunSphChordTab (idx : Lemma107Idx) (st : LetterCrossStripOut) : List ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  lcRunSphChordTabOf cr rc2 rf (letterCrossSphereDet idx cr rc2 rf)

/-- Pointers to the descriptor and 42 immutable output tables of Stage (d) (`lcRunSphere`). -/
structure LcRunSpherePtrs where
  pDesc : ℕ
  pXb : ℕ
  pYb : ℕ
  pInG1 : ℕ
  pInG2 : ℕ
  pOmC : ℕ
  pLam : ℕ
  pW1Phi : ℕ
  pW1Nds : ℕ
  pS1Phi : ℕ
  pS1Nds : ℕ
  pW2Phi : ℕ
  pW2Nds : ℕ
  pS2Phi : ℕ
  pS2Nds : ℕ
  pSphT0 : ℕ
  pSphT1 : ℕ
  pSphT2 : ℕ
  pSphLb : ℕ
  pSphNodeMask : ℕ
  pSphEdgeCell : ℕ
  pSphFace : ℕ
  pSphNp : ℕ
  pSphPF : ℕ
  pSphPO : ℕ
  pSphVF : ℕ
  pSphVO : ℕ
  pSphEF : ℕ
  pSphEO : ℕ
  pSphFA : ℕ
  pSphFB : ℕ
  pSphChord : ℕ
  pDVFlat : ℕ
  pDVOffs : ℕ
  pDEFlat : ℕ
  pDEOffs : ℕ
  pGamFlat : ℕ
  pGamOffs : ℕ
  pInVAll : ℕ
  pInEAll : ℕ
  pCoreEAll : ℕ
  pCoreVTop : ℕ
  pCoreETop : ℕ

/-- 75-word descriptor written at `pt.pDesc` by Stage (d):
- slots `0..41`: the 42 table pointers in field order (`pXb` .. `pCoreETop`);
- slots `42..44`: flags `sp.fa, sp.fOpen, sp.fOut`;
- slots `45..50`: boundary and gap lengths `|Xb|, |Yb|, |inG1|, |inG2|, |Ωc|, |Λ|`;
- slots `51..66`: chord-piece scalars `(i1, i2, |Φ|, |nds|)` for `W1, S1, W2, S2`;
- slots `67..71`: sphere sizes `A_sph.F, |sphCells|, |sphPorts.flatten|, |sphVerts.flatten|,
  |sphEdges.flatten|`;
- slots `72..74`: level totals `|(D.map Cycle.verts).flatten|, |(D.map Cycle.edges).flatten|,
  |Γ.flatten|`. -/
noncomputable def lcRunSphereDesc (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) : List ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  let dvs := sp.D.map Cycle.verts
  let des := sp.D.map Cycle.edges
  [ pt.pXb, pt.pYb, pt.pInG1, pt.pInG2, pt.pOmC, pt.pLam,
    pt.pW1Phi, pt.pW1Nds, pt.pS1Phi, pt.pS1Nds, pt.pW2Phi, pt.pW2Nds, pt.pS2Phi, pt.pS2Nds,
    pt.pSphT0, pt.pSphT1, pt.pSphT2, pt.pSphLb, pt.pSphNodeMask, pt.pSphEdgeCell,
    pt.pSphFace, pt.pSphNp, pt.pSphPF, pt.pSphPO, pt.pSphVF, pt.pSphVO, pt.pSphEF, pt.pSphEO,
    pt.pSphFA, pt.pSphFB, pt.pSphChord,
    pt.pDVFlat, pt.pDVOffs, pt.pDEFlat, pt.pDEOffs, pt.pGamFlat, pt.pGamOffs,
    pt.pInVAll, pt.pInEAll, pt.pCoreEAll, pt.pCoreVTop, pt.pCoreETop,
    sp.fa, sp.fOpen, sp.fOut,
    sp.Xb.length, sp.Yb.length, sp.inG1.length, sp.inG2.length, sp.Ωc.length, sp.Λ.length,
    sp.W1.i1, sp.W1.i2, sp.W1.Φ.length, sp.W1.nds.length,
    sp.S1.i1, sp.S1.i2, sp.S1.Φ.length, sp.S1.nds.length,
    sp.W2.i1, sp.W2.i2, sp.W2.Φ.length, sp.W2.nds.length,
    sp.S2.i1, sp.S2.i2, sp.S2.Φ.length, sp.S2.nds.length,
    sp.A_sph.F, sp.sphCells.length, sps.flatten.length, svs.flatten.length, ses.flatten.length,
    dvs.flatten.length, des.flatten.length, sp.Γ.flatten.length ]

/-- Stage (d) output memory ownership: descriptor plus all 42 tables of
`letterCrossSphereDet idx cr rc2 rf` (boundaries, gaps, four chord traces, child sphere `A_sph`
tables/cells/faces/chords, all `3n + 2` level cycles `D_i` and traces `Γ_i`, and masks). -/
noncomputable def lcRunSphereTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) : Assn :=
  let G := idx.S.graph
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  let dvs := sp.D.map Cycle.verts
  let des := sp.D.map Cycle.edges
  Assn.list pt.pDesc (lcRunSphereDesc idx st pt) *
  Assn.list pt.pXb sp.Xb *
  Assn.list pt.pYb sp.Yb *
  Assn.list pt.pInG1 sp.inG1 *
  Assn.list pt.pInG2 sp.inG2 *
  Assn.list pt.pOmC sp.Ωc *
  Assn.list pt.pLam sp.Λ *
  Assn.list pt.pW1Phi sp.W1.Φ *
  Assn.list pt.pW1Nds sp.W1.nds *
  Assn.list pt.pS1Phi sp.S1.Φ *
  Assn.list pt.pS1Nds sp.S1.nds *
  Assn.list pt.pW2Phi sp.W2.Φ *
  Assn.list pt.pW2Nds sp.W2.nds *
  Assn.list pt.pS2Phi sp.S2.Φ *
  Assn.list pt.pS2Nds sp.S2.nds *
  Assn.list pt.pSphT0 (mapT0Table sp.A_sph.toMap) *
  Assn.list pt.pSphT1 (mapT1Table sp.A_sph.toMap) *
  Assn.list pt.pSphT2 (mapT2Table sp.A_sph.toMap) *
  Assn.list pt.pSphLb (nodeMapLabEnc sp.A_sph) *
  Assn.list pt.pSphNodeMask (lcNodeMaskDet sp.A_sph G.n) *
  Assn.list pt.pSphEdgeCell (lcEdgeCellTabDet sp.sphCells G.m) *
  Assn.list pt.pSphFace (sp.sphCells.map Cell.face) *
  Assn.list pt.pSphNp (sp.sphCells.map fun c => c.ports.length) *
  Assn.list pt.pSphPF sps.flatten *
  Assn.list pt.pSphPO (csrListOffs sps) *
  Assn.list pt.pSphVF svs.flatten *
  Assn.list pt.pSphVO (csrListOffs svs) *
  Assn.list pt.pSphEF ses.flatten *
  Assn.list pt.pSphEO (csrListOffs ses) *
  Assn.list pt.pSphFA sp.sphFaceAs *
  Assn.list pt.pSphFB sp.sphFaceBs *
  Assn.list pt.pSphChord (lcRunSphChordTab idx st) *
  Assn.list pt.pDVFlat dvs.flatten *
  Assn.list pt.pDVOffs (csrListOffs dvs) *
  Assn.list pt.pDEFlat des.flatten *
  Assn.list pt.pDEOffs (csrListOffs des) *
  Assn.list pt.pGamFlat sp.Γ.flatten *
  Assn.list pt.pGamOffs (csrListOffs sp.Γ) *
  Assn.list pt.pInVAll sp.insideV.flatten *
  Assn.list pt.pInEAll sp.insideE.flatten *
  Assn.list pt.pCoreEAll sp.coreE.flatten *
  Assn.list pt.pCoreVTop sp.coreVTop *
  Assn.list pt.pCoreETop sp.coreETop

/-- Word-size fit condition for every Stage (d) table. -/
def LcRunSpherePtrs.Fits (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) (w : ℕ) : Prop :=
  let G := idx.S.graph
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  let dvs := sp.D.map Cycle.verts
  let des := sp.D.map Cycle.edges
  let L := 3 * idx.n + 2
  pt.pDesc + 75 < 2 ^ w ∧
  pt.pXb + sp.Xb.length < 2 ^ w ∧ pt.pYb + sp.Yb.length < 2 ^ w ∧
  pt.pInG1 + sp.inG1.length < 2 ^ w ∧ pt.pInG2 + sp.inG2.length < 2 ^ w ∧
  pt.pOmC + sp.Ωc.length < 2 ^ w ∧ pt.pLam + sp.Λ.length < 2 ^ w ∧
  pt.pW1Phi + sp.W1.Φ.length < 2 ^ w ∧ pt.pW1Nds + sp.W1.nds.length < 2 ^ w ∧
  pt.pS1Phi + sp.S1.Φ.length < 2 ^ w ∧ pt.pS1Nds + sp.S1.nds.length < 2 ^ w ∧
  pt.pW2Phi + sp.W2.Φ.length < 2 ^ w ∧ pt.pW2Nds + sp.W2.nds.length < 2 ^ w ∧
  pt.pS2Phi + sp.S2.Φ.length < 2 ^ w ∧ pt.pS2Nds + sp.S2.nds.length < 2 ^ w ∧
  pt.pSphT0 + sp.A_sph.F < 2 ^ w ∧ pt.pSphT1 + sp.A_sph.F < 2 ^ w ∧
  pt.pSphT2 + sp.A_sph.F < 2 ^ w ∧ pt.pSphLb + sp.A_sph.F < 2 ^ w ∧
  pt.pSphNodeMask + G.n < 2 ^ w ∧ pt.pSphEdgeCell + G.m < 2 ^ w ∧
  pt.pSphFace + sp.sphCells.length < 2 ^ w ∧ pt.pSphNp + sp.sphCells.length < 2 ^ w ∧
  pt.pSphPF + sps.flatten.length < 2 ^ w ∧ pt.pSphPO + sp.sphCells.length + 1 < 2 ^ w ∧
  pt.pSphVF + svs.flatten.length < 2 ^ w ∧ pt.pSphVO + sp.sphCells.length + 1 < 2 ^ w ∧
  pt.pSphEF + ses.flatten.length < 2 ^ w ∧ pt.pSphEO + sp.sphCells.length + 1 < 2 ^ w ∧
  pt.pSphFA + sp.sphFaceAs.length < 2 ^ w ∧ pt.pSphFB + sp.sphFaceBs.length < 2 ^ w ∧
  pt.pSphChord + 10 * sp.sphCells.length < 2 ^ w ∧
  pt.pDVFlat + dvs.flatten.length < 2 ^ w ∧ pt.pDVOffs + L + 1 < 2 ^ w ∧
  pt.pDEFlat + des.flatten.length < 2 ^ w ∧ pt.pDEOffs + L + 1 < 2 ^ w ∧
  pt.pGamFlat + sp.Γ.flatten.length < 2 ^ w ∧ pt.pGamOffs + L + 1 < 2 ^ w ∧
  pt.pInVAll + sp.insideV.flatten.length < 2 ^ w ∧
  pt.pInEAll + sp.insideE.flatten.length < 2 ^ w ∧
  pt.pCoreEAll + sp.coreE.flatten.length < 2 ^ w ∧
  pt.pCoreVTop + G.n < 2 ^ w ∧ pt.pCoreETop + G.m < 2 ^ w

/-! ## 2. Stage (e): Projective-Plane Host Tables (`lcRunHostTabs`) -/

/-- Pointers to the descriptor and encoded host rendition written by Stage (e) (`lcRunHost`). -/
structure LcRunHostPtrs where
  pDesc : ℕ
  pHostEnc : ℕ

/-- 3-word descriptor written at `pt.pDesc` by Stage (e): `[pHostEnc, H.encode.length, holeIdx]`. -/
noncomputable def lcRunHostDesc (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunHostPtrs) : List ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let hs := letterCrossHostDet cr rc2 rf sp
  [ pt.pHostEnc, hs.H.encode.length, hs.holeIdx.1 ]

/-- Stage (e) output memory ownership: descriptor plus encoded host rendition `H.encode` of
`letterCrossHostDet cr rc2 rf sp`. -/
noncomputable def lcRunHostTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunHostPtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let hs := letterCrossHostDet cr rc2 rf sp
  Assn.list pt.pDesc (lcRunHostDesc idx st pt) *
  Assn.list pt.pHostEnc hs.H.encode

/-- Word-size fit condition for Stage (e). -/
def LcRunHostPtrs.Fits (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunHostPtrs) (w : ℕ) : Prop :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let hs := letterCrossHostDet cr rc2 rf sp
  pt.pDesc + 3 < 2 ^ w ∧ pt.pHostEnc + hs.H.encode.length < 2 ^ w

/-! ## 3. Stage (f) Auxiliary Output Tables and Child Cylinder Callee (`lcRunChildCylSpec`) -/

/-- Pointers to the 6 Stage (f) band-output arrays read by Call 29 (`lcRunChildCylSpec`):
`opening`, `voutMask`, `eoutMask`, `cut`, `join`, `sel`. -/
structure LcRunOutAuxPtrs where
  pDesc : ℕ
  pOpening : ℕ
  pVout : ℕ
  pEout : ℕ
  pCut : ℕ
  pJoin : ℕ
  pSel : ℕ

/-- 7-word descriptor written at `pt.pDesc` before Call 29:
`[pOpening, pVout, pEout, pCut, pJoin, pSel, out.opening.length]`. -/
noncomputable def lcRunOutAuxDesc (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunOutAuxPtrs) : List ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let out := letterCrossOutDet idx cr rc2 sp
  [ pt.pOpening, pt.pVout, pt.pEout, pt.pCut, pt.pJoin, pt.pSel, out.opening.length ]

/-- Memory ownership of the 6 Stage (f) band-output arrays read by Call 29. -/
noncomputable def lcRunOutAuxTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunOutAuxPtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let out := letterCrossOutDet idx cr rc2 sp
  Assn.list pt.pDesc (lcRunOutAuxDesc idx st pt) *
  Assn.list pt.pOpening out.opening *
  Assn.list pt.pVout out.voutMask *
  Assn.list pt.pEout out.eoutMask *
  Assn.list pt.pCut out.cut *
  Assn.list pt.pJoin out.join *
  Assn.list pt.pSel out.sel

/-- Word-size fit condition for the 6 Stage (f) auxiliary output arrays. -/
def LcRunOutAuxPtrs.Fits (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunOutAuxPtrs) (w : ℕ) : Prop :=
  let G := idx.S.graph
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let out := letterCrossOutDet idx cr rc2 sp
  pt.pDesc + 7 < 2 ^ w ∧
  pt.pOpening + out.opening.length < 2 ^ w ∧
  pt.pVout + G.n < 2 ^ w ∧
  pt.pEout + G.m < 2 ^ w ∧
  pt.pCut + idx.n < 2 ^ w ∧
  pt.pJoin + idx.n < 2 ^ w ∧
  pt.pSel + idx.n < 2 ^ w

/-- **The chord table of stage (d) reads the chords of the sphere** of `letterCrossSphereDet`, as
`lpPackSphereWords` reads it: the face lists have one entry per cell, the table has ten words per
cell, and `lpChordLookup10` of the table gives `sp.sphChord` on every pair of terminals of a cell.
Stage (d) proves it. -/
noncomputable def LcRunSphChordOk (idx : Lemma107Idx) (st : LetterCrossStripOut) : Prop :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  sp.sphFaceAs.length = sp.sphCells.length ∧ sp.sphFaceBs.length = sp.sphCells.length ∧
    10 * sp.sphCells.length ≤ (lcRunSphChordTab idx st).length ∧
    ∀ k < sp.sphCells.length, ∀ a ∈ (sp.sphCells.getD k emptyCell).ports,
      ∀ b ∈ (sp.sphCells.getD k emptyCell).ports,
        lpChordLookup10 (lcRunSphChordTab idx st) k a b = sp.sphChord k a b

/-- The memory of call 29: linear in the words of the cylinder (`cylLen`), the words of the
sphere (`sphLen`) and the number `nG` of gap radial paths, as `l107ChildCylCore` and the packing of
the sphere need. -/
def lcRunChildCylSpace (n cylLen sphLen nG : ℕ) : ℕ :=
  400 * (n + 1) * (cylLen + sphLen + nG + 1)

/-- The time of call 29, in the same form as its memory. -/
def lcRunChildCylCost (n cylLen sphLen nG : ℕ) : ℕ :=
  60000 * (n + 1) * (cylLen + sphLen + nG + 1)

/-- **Fixed-form specification of Call 29 (`lcRunChildCylSpec`)**: takes the crosscap input,
Stage (d) sphere tables, Stage (f) band-output tables, and a free bump-allocator buffer at `hpCyl`
under the pure hypotheses `Lemma107Pre wallBandStepD idx`, `idx.ℓ = .crosscap`,
`LcRunValidStrip idx st` and `LcRunSphChordOk idx st`, and writes
`cyl' = (letterCrossDet idx st).cyl'` at `pCyl`, storing `(pCyl, cyl'.length)` at
`(hpCyl, hpCyl + 1)` and returning `v ≤ hpCyl + cylSpace`. The memory `cylSpace` is
`lcRunChildCylSpace` of the lengths of the cylinder words, of the sphere words
`lpSphereWords (lcSphRec idx.n sp out.opening)`, and of the `idx.n` gap radial paths; the time is
`lcRunChildCylCost` of the same lengths (by `Spec.withCost`). -/
noncomputable def lcRunChildCylSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunInputPtrs × LcRunSpherePtrs ×
      LcRunOutAuxPtrs × ℕ) where
  pre := fun (idx, st, ptIn, ptSp, ptAux, rem) args =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let out := letterCrossOutDet idx cr rc2 sp
    let sphLen := (lpSphereWords (lcSphRec idx.n sp out.opening)).length
    let cylSpace := lcRunChildCylSpace idx.n idx.cylEnc.length sphLen idx.n
    ⨆ (hpCyl : ℕ),
      ⌜args = [idx.n, ptIn.cylPtr, ptIn.gapPtr, ptSp.pDesc, ptAux.pDesc, hpCyl] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .crosscap ∧ LcRunValidStrip idx st ∧
        LcRunSphChordOk idx st ∧ ptIn.Fits idx w ∧ ptSp.Fits idx st w ∧ ptAux.Fits idx st w ∧
        hpCyl + cylSpace + rem < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      lcRunInputTabs idx ptIn *
      lcRunSphereTabs idx st ptSp *
      lcRunOutAuxTabs idx st ptAux *
      Assn.free hpCyl (cylSpace + rem)
  post := fun (idx, st, ptIn, ptSp, ptAux, rem) args v =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let out := letterCrossOutDet idx cr rc2 sp
    let sphLen := (lpSphereWords (lcSphRec idx.n sp out.opening)).length
    let cylSpace := lcRunChildCylSpace idx.n idx.cylEnc.length sphLen idx.n
    let cyl' := (letterCrossDet idx st).cyl'
    ⨆ (hpCyl : ℕ) (pCyl : ℕ),
      ⌜args = [idx.n, ptIn.cylPtr, ptIn.gapPtr, ptSp.pDesc, ptAux.pDesc, hpCyl] ∧
        hpCyl + 2 ≤ pCyl ∧ pCyl + cyl'.length ≤ v ∧ v ≤ hpCyl + cylSpace⌝ *
      lcRunInputTabs idx ptIn *
      lcRunSphereTabs idx st ptSp *
      lcRunOutAuxTabs idx st ptAux *
      (hpCyl ↦ pCyl) * (hpCyl + 1 ↦ cyl'.length) *
      Assn.block (hpCyl + 2) (pCyl - (hpCyl + 2)) *
      Assn.list pCyl cyl' *
      Assn.block (pCyl + cyl'.length) (v - (pCyl + cyl'.length)) *
      Assn.free v rem

end

end MinorDecomp
