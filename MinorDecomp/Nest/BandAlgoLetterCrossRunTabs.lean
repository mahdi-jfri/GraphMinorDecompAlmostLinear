/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossDet
public import MinorDecomp.Nest.BandAlgoGlueRefine
public import MinorDecomp.Nest.L107ChildPeelLabN
public import WordRAM.Sep.Layout
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Table Layouts for Stages (a)–(c) of the Crosscap Letter Program (`BandAlgoLetterCrossRunTabs`)

Defines the pointer records, descriptor layouts, word-size fit predicates, and separation-logic
table assertions for the inputs and first three stages of the deterministic crosscap Lemma 10.7
pipeline (`letterCrossDet`, `Nest/BandAlgoLetterCrossDet.lean`):

- **Inputs**: `LcRunInputPtrs`, `lcRunInputTabs` (cylinder parts `idx.cylEnc`, linkage
  `idx.linkEnc`, gap radial path indices `idx.gapEnc`, matching `lemma107Spec`).
- **Stage (a) (`lcRunCrop`, calls 1–10)**: `LcRunCropPtrs`, `lcRunCropDesc`, `lcRunCropTabs`
  (tables of `letterCrossCropDet idx`, immutable once written).
- **Stage (b) (`lcRunRect`, calls 12–16)**: `LcRunRectPtrs`, `lcRunRectDesc`, `lcRunRectTabs`
  (tables of `letterCrossRectDet idx cr st`, immutable once written).
- **Stage (c) (`lcRunRefine`, call 17)**: `LcRunRefinePtrs`, `lcRunRefineDesc`, `lcRunRefineTabs`
  (tables of `letterCrossRefineDet cr rc2`, immutable once written).

Every table is stored in the exact format produced by its writing procedure and expected by its
downstream readers:
- Maps use `mapT0Table`/`mapT1Table`/`mapT2Table` (length `M.F`, equal to `tab M.F M.t*N`) and
  `nodeMapLabEnc` (length `M.F`, equal to `tab M.F M.labN`).
- Cell lists use unpadded CSR arrays (`cells.map Cell.face`, `cells.map (·.ports.length)`,
  `(cells.map Cell.ports).flatten`, `csrListOffs (cells.map Cell.ports)`, and similarly for
  `verts` and `edges`).
- Refined chord tables use the 10-word-per-cell layout `lcRefineChordTabDet` written by
  `lcRefineTabs`.
- Each stage writes a flat descriptor array at `pt.pDesc` holding its table pointers and scalar
  metadata so later stages can take a single descriptor pointer per earlier stage.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 0. Input Words (`lcRunInputTabs`) -/

/-- Pointers to the three read-only input buffers of `lemma107Spec`. -/
structure LcRunInputPtrs where
  cylPtr : ℕ
  linkPtr : ℕ
  gapPtr : ℕ

/-- Input memory ownership: encoded cylinder, linkage transaction, and gap radial path indices. -/
noncomputable def lcRunInputTabs (idx : Lemma107Idx) (pt : LcRunInputPtrs) : Assn :=
  Assn.list pt.cylPtr idx.cylEnc *
  Assn.list pt.linkPtr idx.linkEnc *
  Assn.list pt.gapPtr idx.gapEnc

/-- Word-size fit condition for the input buffers. -/
def LcRunInputPtrs.Fits (idx : Lemma107Idx) (pt : LcRunInputPtrs) (w : ℕ) : Prop :=
  pt.cylPtr + idx.cylEnc.length < 2 ^ w ∧
  pt.linkPtr + idx.linkEnc.length < 2 ^ w ∧
  pt.gapPtr + idx.n < 2 ^ w

/-! ## 1. Stage (a): Restriction Tables (`lcRunCropTabs`) -/

/-- Pointers to the descriptor and 26 immutable output tables of Stage (a) (`lcRunCrop`). -/
structure LcRunCropPtrs where
  pDesc : ℕ
  pOmG : ℕ
  pVMask : ℕ
  pEMask : ℕ
  pOutT0 : ℕ
  pOutT1 : ℕ
  pOutT2 : ℕ
  pOutLb : ℕ
  pOutFace : ℕ
  pOutNp : ℕ
  pOutPF : ℕ
  pOutPO : ℕ
  pOutVF : ℕ
  pOutVO : ℕ
  pOutEF : ℕ
  pOutEO : ℕ
  pSgG : ℕ
  pSgSites : ℕ
  pR0Verts : ℕ
  pKeptV : ℕ
  pKeptE : ℕ
  pBX0 : ℕ
  pBY0 : ℕ
  pXsub : ℕ
  pYsub : ℕ
  pPcrop : ℕ
  pMCI0 : ℕ

/-- 46-word descriptor written at `pt.pDesc` by Stage (a):
- slots `0..25`: the 26 table pointers in field order (`pOmG` .. `pMCI0`);
- slots `26..32`: scalars `g, x0, xLast, yFirst, yLast, outer_out, hole_out`;
- slots `33..45`: lengths `|Ω_g|, M_out.F, |outerCells|, |S_g.graph.encode|, S_g.graph.n,
  S_g.graph.m, |r0Verts|, |X_sub|, |Y_sub|, |P_crop.encode|, |outerCells.ports.flatten|,
  |outerCells.verts.flatten|, |outerCells.edges.flatten|`. -/
noncomputable def lcRunCropDesc (idx : Lemma107Idx) (pt : LcRunCropPtrs) : List ℕ :=
  let cr := letterCrossCropDet idx
  let r0 := idx.c + 1
  let r0Len := if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts.length else 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  [ pt.pOmG, pt.pVMask, pt.pEMask,
    pt.pOutT0, pt.pOutT1, pt.pOutT2, pt.pOutLb,
    pt.pOutFace, pt.pOutNp, pt.pOutPF, pt.pOutPO, pt.pOutVF, pt.pOutVO, pt.pOutEF, pt.pOutEO,
    pt.pSgG, pt.pSgSites, pt.pR0Verts,
    pt.pKeptV, pt.pKeptE, pt.pBX0, pt.pBY0, pt.pXsub, pt.pYsub, pt.pPcrop, pt.pMCI0,
    cr.g, cr.x0, cr.xLast, cr.yFirst, cr.yLast, cr.outer_out, cr.hole_out,
    cr.Ω_g.length, cr.M_out.F, cr.outerCells.length, cr.S_g.graph.encode.length,
    cr.S_g.graph.n, cr.S_g.graph.m, r0Len, cr.X_sub.length, cr.Y_sub.length, cr.P_crop.encode.length,
    ops.flatten.length, ovs.flatten.length, oes.flatten.length ]

/-- Stage (a) output memory ownership: descriptor plus all 26 tables of `letterCrossCropDet idx`. -/
noncomputable def lcRunCropTabs (idx : Lemma107Idx) (pt : LcRunCropPtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let r0 := idx.c + 1
  let r0Verts := (if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  Assn.list pt.pDesc (lcRunCropDesc idx pt) *
  Assn.list pt.pOmG cr.Ω_g *
  Assn.list pt.pVMask cr.vMask_g *
  Assn.list pt.pEMask cr.eMask_g *
  Assn.list pt.pOutT0 (mapT0Table cr.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table cr.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table cr.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc cr.M_out) *
  Assn.list pt.pOutFace (cr.outerCells.map Cell.face) *
  Assn.list pt.pOutNp (cr.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOutPF ops.flatten *
  Assn.list pt.pOutPO (csrListOffs ops) *
  Assn.list pt.pOutVF ovs.flatten *
  Assn.list pt.pOutVO (csrListOffs ovs) *
  Assn.list pt.pOutEF oes.flatten *
  Assn.list pt.pOutEO (csrListOffs oes) *
  Assn.list pt.pSgG cr.S_g.graph.encode *
  Assn.list pt.pSgSites cr.S_g.sites *
  Assn.list pt.pR0Verts r0Verts *
  Assn.list pt.pKeptV cr.keptV *
  Assn.list pt.pKeptE cr.keptE *
  Assn.list pt.pBX0 cr.bX0 *
  Assn.list pt.pBY0 cr.bY0 *
  Assn.list pt.pXsub cr.X_sub *
  Assn.list pt.pYsub cr.Y_sub *
  Assn.list pt.pPcrop cr.P_crop.encode *
  Assn.list pt.pMCI0 cr.mCI0

/-- Word-size fit condition for every Stage (a) table. -/
def LcRunCropPtrs.Fits (idx : Lemma107Idx) (pt : LcRunCropPtrs) (w : ℕ) : Prop :=
  let cr := letterCrossCropDet idx
  let r0 := idx.c + 1
  let r0Len := if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts.length else 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  pt.pDesc + 46 < 2 ^ w ∧
  pt.pOmG + cr.Ω_g.length < 2 ^ w ∧
  pt.pVMask + idx.S.graph.n < 2 ^ w ∧
  pt.pEMask + idx.S.graph.m < 2 ^ w ∧
  pt.pOutT0 + cr.M_out.F < 2 ^ w ∧ pt.pOutT1 + cr.M_out.F < 2 ^ w ∧
  pt.pOutT2 + cr.M_out.F < 2 ^ w ∧ pt.pOutLb + cr.M_out.F < 2 ^ w ∧
  pt.pOutFace + cr.outerCells.length < 2 ^ w ∧ pt.pOutNp + cr.outerCells.length < 2 ^ w ∧
  pt.pOutPF + ops.flatten.length < 2 ^ w ∧ pt.pOutPO + cr.outerCells.length + 1 < 2 ^ w ∧
  pt.pOutVF + ovs.flatten.length < 2 ^ w ∧ pt.pOutVO + cr.outerCells.length + 1 < 2 ^ w ∧
  pt.pOutEF + oes.flatten.length < 2 ^ w ∧ pt.pOutEO + cr.outerCells.length + 1 < 2 ^ w ∧
  pt.pSgG + cr.S_g.graph.encode.length < 2 ^ w ∧
  pt.pSgSites + cr.S_g.sites.length < 2 ^ w ∧
  pt.pR0Verts + r0Len < 2 ^ w ∧
  pt.pKeptV + cr.keptV.length < 2 ^ w ∧ pt.pKeptE + cr.keptE.length < 2 ^ w ∧
  pt.pBX0 + idx.r < 2 ^ w ∧ pt.pBY0 + idx.r < 2 ^ w ∧
  pt.pXsub + cr.X_sub.length < 2 ^ w ∧ pt.pYsub + cr.Y_sub.length < 2 ^ w ∧
  pt.pPcrop + cr.P_crop.encode.length < 2 ^ w ∧
  pt.pMCI0 + cr.mCI0.length < 2 ^ w

/-! ## 2. Stage (b): Rectangle Cut Tables (`lcRunRectTabs`) -/

/-- Pointers to the descriptor and 22 immutable output tables of Stage (b) (`lcRunRect`). -/
structure LcRunRectPtrs where
  pDesc : ℕ
  pZl : ℕ
  pZMask : ℕ
  pSelAll : ℕ
  pRailsS : ℕ
  pRectT0 : ℕ
  pRectT1 : ℕ
  pRectT2 : ℕ
  pRectLb : ℕ
  pRectFace : ℕ
  pRectNp : ℕ
  pRectPF : ℕ
  pRectPO : ℕ
  pRectVF : ℕ
  pRectVO : ℕ
  pRectEF : ℕ
  pRectEO : ℕ
  pRectVMask : ℕ
  pRectEMask : ℕ
  pInX : ℕ
  pInR : ℕ
  pInY : ℕ
  pInL : ℕ

/-- 38-word descriptor written at `pt.pDesc` by Stage (b):
- slots `0..21`: the 22 table pointers in field order (`pZl` .. `pInL`);
- slots `22..29`: `|Zl|, |(Transaction.mk rails_S).encode|, M_rect.F, f_rect, |rectCells|,
  |rectCells.ports.flatten|, |rectCells.verts.flatten|, |rectCells.edges.flatten|`;
- slots `30..33`: corner vertices `x1, xR, yR, y1`;
- slots `34..37`: interior segment lengths `|inX|, |inR|, |inY|, |inL|`. -/
noncomputable def lcRunRectDesc (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) : List ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  [ pt.pZl, pt.pZMask, pt.pSelAll, pt.pRailsS,
    pt.pRectT0, pt.pRectT1, pt.pRectT2, pt.pRectLb,
    pt.pRectFace, pt.pRectNp, pt.pRectPF, pt.pRectPO,
    pt.pRectVF, pt.pRectVO, pt.pRectEF, pt.pRectEO,
    pt.pRectVMask, pt.pRectEMask, pt.pInX, pt.pInR, pt.pInY, pt.pInL,
    rc2.Zl.length, (Transaction.mk rc2.rails_S).encode.length,
    rc2.M_rect.F, rc2.f_rect, rc2.rectCells.length,
    rps.flatten.length, rvs.flatten.length, res.flatten.length,
    rc2.x1, rc2.xR, rc2.yR, rc2.y1,
    rc2.inX.length, rc2.inR.length, rc2.inY.length, rc2.inL.length ]

/-- Stage (b) output memory ownership: descriptor plus all 22 tables of
`letterCrossRectDet idx (letterCrossCropDet idx) st`. -/
noncomputable def lcRunRectTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  Assn.list pt.pDesc (lcRunRectDesc idx st pt) *
  Assn.list pt.pZl rc2.Zl *
  Assn.list pt.pZMask (markListMask idx.S.graph.n rc2.Zl) *
  Assn.list pt.pSelAll rc2.selAll *
  Assn.list pt.pRailsS (Transaction.mk rc2.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect) *
  Assn.list pt.pRectFace (rc2.rectCells.map Cell.face) *
  Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRectPF rps.flatten *
  Assn.list pt.pRectPO (csrListOffs rps) *
  Assn.list pt.pRectVF rvs.flatten *
  Assn.list pt.pRectVO (csrListOffs rvs) *
  Assn.list pt.pRectEF res.flatten *
  Assn.list pt.pRectEO (csrListOffs res) *
  Assn.list pt.pRectVMask rc2.rectVMask *
  Assn.list pt.pRectEMask rc2.rectEMask *
  Assn.list pt.pInX rc2.inX *
  Assn.list pt.pInR rc2.inR *
  Assn.list pt.pInY rc2.inY *
  Assn.list pt.pInL rc2.inL

/-- Word-size fit condition for every Stage (b) table. -/
def LcRunRectPtrs.Fits (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) (w : ℕ) : Prop :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  pt.pDesc + 38 < 2 ^ w ∧
  pt.pZl + rc2.Zl.length < 2 ^ w ∧
  pt.pZMask + idx.S.graph.n < 2 ^ w ∧
  pt.pSelAll + rc2.selAll.length < 2 ^ w ∧
  pt.pRailsS + (Transaction.mk rc2.rails_S).encode.length < 2 ^ w ∧
  pt.pRectT0 + rc2.M_rect.F < 2 ^ w ∧ pt.pRectT1 + rc2.M_rect.F < 2 ^ w ∧
  pt.pRectT2 + rc2.M_rect.F < 2 ^ w ∧ pt.pRectLb + rc2.M_rect.F < 2 ^ w ∧
  pt.pRectFace + rc2.rectCells.length < 2 ^ w ∧ pt.pRectNp + rc2.rectCells.length < 2 ^ w ∧
  pt.pRectPF + rps.flatten.length < 2 ^ w ∧ pt.pRectPO + rc2.rectCells.length + 1 < 2 ^ w ∧
  pt.pRectVF + rvs.flatten.length < 2 ^ w ∧ pt.pRectVO + rc2.rectCells.length + 1 < 2 ^ w ∧
  pt.pRectEF + res.flatten.length < 2 ^ w ∧ pt.pRectEO + rc2.rectCells.length + 1 < 2 ^ w ∧
  pt.pRectVMask + idx.S.graph.n < 2 ^ w ∧ pt.pRectEMask + idx.S.graph.m < 2 ^ w ∧
  pt.pInX + rc2.inX.length < 2 ^ w ∧ pt.pInR + rc2.inR.length < 2 ^ w ∧
  pt.pInY + rc2.inY.length < 2 ^ w ∧ pt.pInL + rc2.inL.length < 2 ^ w

/-! ## 3. Stage (c): Refinement Tables (`lcRunRefineTabs`) -/

/-- Pointers to the descriptor and 14 immutable output tables of Stage (c) (`lcRunRefine`). -/
structure LcRunRefinePtrs where
  pDesc : ℕ
  pAT0 : ℕ
  pAT1 : ℕ
  pAT2 : ℕ
  pALb : ℕ
  pFaceAsA : ℕ
  pFaceBsA : ℕ
  pChordA : ℕ
  pRT0 : ℕ
  pRT1 : ℕ
  pRT2 : ℕ
  pRLb : ℕ
  pFaceAsR : ℕ
  pFaceBsR : ℕ
  pChordR : ℕ

/-- 16-word descriptor written at `pt.pDesc` by Stage (c):
- slots `0..13`: the 14 table pointers in field order (`pAT0` .. `pChordR`);
- slots `14..15`: refined flag counts `rf.M_A.F, rf.M_R.F`. -/
noncomputable def lcRunRefineDesc (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRefinePtrs) : List ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  [ pt.pAT0, pt.pAT1, pt.pAT2, pt.pALb, pt.pFaceAsA, pt.pFaceBsA, pt.pChordA,
    pt.pRT0, pt.pRT1, pt.pRT2, pt.pRLb, pt.pFaceAsR, pt.pFaceBsR, pt.pChordR,
    rf.M_A.F, rf.M_R.F ]

/-- Stage (c) output memory ownership: descriptor plus all 14 tables of
`letterCrossRefineDet cr rc2` (refined annulus `M_A`, refined rectangle `M_R`, face-A/face-B
arrays, and 10-word-per-cell chord tables `lcRefineChordTabDet`). -/
noncomputable def lcRunRefineTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRefinePtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  Assn.list pt.pDesc (lcRunRefineDesc idx st pt) *
  Assn.list pt.pAT0 (mapT0Table rf.M_A.toMap) *
  Assn.list pt.pAT1 (mapT1Table rf.M_A.toMap) *
  Assn.list pt.pAT2 (mapT2Table rf.M_A.toMap) *
  Assn.list pt.pALb (nodeMapLabEnc rf.M_A) *
  Assn.list pt.pFaceAsA rf.faceAs_A *
  Assn.list pt.pFaceBsA rf.faceBs_A *
  Assn.list pt.pChordA (lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length) *
  Assn.list pt.pRT0 (mapT0Table rf.M_R.toMap) *
  Assn.list pt.pRT1 (mapT1Table rf.M_R.toMap) *
  Assn.list pt.pRT2 (mapT2Table rf.M_R.toMap) *
  Assn.list pt.pRLb (nodeMapLabEnc rf.M_R) *
  Assn.list pt.pFaceAsR rf.faceAs_R *
  Assn.list pt.pFaceBsR rf.faceBs_R *
  Assn.list pt.pChordR (lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length)

/-- Word-size fit condition for every Stage (c) table. -/
def LcRunRefinePtrs.Fits (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRefinePtrs) (w : ℕ) : Prop :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  pt.pDesc + 16 < 2 ^ w ∧
  pt.pAT0 + rf.M_A.F < 2 ^ w ∧ pt.pAT1 + rf.M_A.F < 2 ^ w ∧
  pt.pAT2 + rf.M_A.F < 2 ^ w ∧ pt.pALb + rf.M_A.F < 2 ^ w ∧
  pt.pFaceAsA + cr.outerCells.length < 2 ^ w ∧ pt.pFaceBsA + cr.outerCells.length < 2 ^ w ∧
  pt.pChordA + 10 * cr.outerCells.length < 2 ^ w ∧
  pt.pRT0 + rf.M_R.F < 2 ^ w ∧ pt.pRT1 + rf.M_R.F < 2 ^ w ∧
  pt.pRT2 + rf.M_R.F < 2 ^ w ∧ pt.pRLb + rf.M_R.F < 2 ^ w ∧
  pt.pFaceAsR + rc2.rectCells.length < 2 ^ w ∧ pt.pFaceBsR + rc2.rectCells.length < 2 ^ w ∧
  pt.pChordR + 10 * rc2.rectCells.length < 2 ^ w

end

end MinorDecomp
