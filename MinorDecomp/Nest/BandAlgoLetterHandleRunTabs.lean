/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleDet
public import MinorDecomp.Nest.BandAlgoGlueRefine
public import MinorDecomp.Surface.Lemma101Contracts
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Table Layouts for Stages (a)–(c) of `bandLetterHandleRun`

Defines the pointer records, descriptor lists, word-size fit predicates, and separation-logic
table assertions for the input and the first three stages of the handle letter Word-RAM program
(`letterHandleDet` in `Nest/BandAlgoLetterHandleDet.lean`):

- `LhRunInputPtrs` / `lhRunInputTabs`: input cylinder, linkage, and gap radial path words.
- `LhRunCropPtrs` / `lhRunCropTabs`: Stage (a) (`lhRunCrop`) outputs for `letterHandleCropDet idx`.
- `LhRunRectPtrs` / `lhRunRectTabs`: Stage (b) (`lhRunRect`) outputs for one family's
  `LetterCrossRectDet` (`letterStripRectDet`).
- `LhRunRefOnePtrs` / `lhRunRefOneTabs` and `LhRunRefinePtrs` / `lhRunRefineTabs`: Stage (c)
  (`lhRunRefine`) outputs for the three refined maps (`rfA`, `rfR 0`, `rfR 1`) of `letterRefineDet`.

Every stage leaves previous stages' tables intact and read-only: Stage (c) copies each map's
tables into fresh `cap`-sized buffers before refining in place, so `lhRunInputTabs`,
`lhRunCropTabs`, `lhRunRectTabs`, and `lhRunRefineTabs` can be framed together across Stages
(d)–(f) without aliasing.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 0. Input Words (`lhRunInputTabs`) -/

/-- Pointer record for the read-only input arrays of `bandLetterHandleRun`. -/
structure LhRunInputPtrs where
  cylPtr : ℕ
  linkPtr : ℕ
  gapPtr : ℕ

/-- Owned input words of `bandLetterHandleRun`: cylinder `encParts`, linkage `Transaction.encode`,
and gap radial path indices. -/
noncomputable def lhRunInputTabs (idx : Lemma107Idx) (pt : LhRunInputPtrs) : Assn :=
  Assn.list pt.cylPtr idx.cylEnc *
  Assn.list pt.linkPtr idx.linkEnc *
  Assn.list pt.gapPtr idx.gapEnc

/-- Word-size fit condition for the input pointers. -/
def LhRunInputPtrs.Fits (pt : LhRunInputPtrs) (idx : Lemma107Idx) (w : ℕ) : Prop :=
  pt.cylPtr + idx.cylEnc.length < 2 ^ w ∧
  pt.linkPtr + idx.linkEnc.length < 2 ^ w ∧
  pt.gapPtr + idx.n < 2 ^ w

/-! ## 1. Stage (a): Restriction Tables (`lhRunCropTabs`) -/

/-- Pointer record for the outputs of Stage (a) (`lhRunCrop`) computing `letterHandleCropDet idx`. -/
structure LhRunCropPtrs where
  pDesc : ℕ
  pOutT0 : ℕ
  pOutT1 : ℕ
  pOutT2 : ℕ
  pOutLb : ℕ
  pOCFace : ℕ
  pOCNp : ℕ
  pOCPF : ℕ
  pOCPO : ℕ
  pOCVF : ℕ
  pOCVO : ℕ
  pOCEF : ℕ
  pOCEO : ℕ
  pSgG : ℕ
  pSgSites : ℕ
  pXSubA : ℕ
  pYSubA : ℕ
  pXSubB : ℕ
  pYSubB : ℕ
  pPcropA : ℕ
  pPcropB : ℕ
  pR0Verts : ℕ
  pMCI0 : ℕ
  pKeptV : ℕ
  pKeptE : ℕ
  pOmG : ℕ
  pOmMask : ℕ
  pB0 : ℕ
  pVMask : ℕ
  pEMask : ℕ

/-- The 52-word descriptor written at `pt.pDesc` summarizing Stage (a) scalars (indices `0..22`)
and table pointers (indices `23..51`). -/
noncomputable def LhRunCropPtrs.desc (pt : LhRunCropPtrs) (idx : Lemma107Idx) : List ℕ :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0VertsLen := (lhRing idx (idx.c + 1)).verts.length
  let ops := rc.outerCells.map Cell.ports
  let ovs := rc.outerCells.map Cell.verts
  let oes := rc.outerCells.map Cell.edges
  [rc.g, idx.s, idx.K, idx.R.cells.length, idx.S.graph.n, idx.S.graph.m,
   rc.M_out.F, rc.outer_out, rc.hole_out, rc.outerCells.length,
   rc.keptV.length, rc.keptE.length, rc.Ω_g.length,
   (cr.X_sub 0).length, (cr.Y_sub 0).length, (cr.P_crop 0).encode.length,
   (cr.X_sub 1).length, (cr.Y_sub 1).length, (cr.P_crop 1).encode.length,
   r0VertsLen, ops.flatten.length, ovs.flatten.length, oes.flatten.length,
   pt.pOutT0, pt.pOutT1, pt.pOutT2, pt.pOutLb,
   pt.pOCFace, pt.pOCNp, pt.pOCPF, pt.pOCPO, pt.pOCVF, pt.pOCVO, pt.pOCEF, pt.pOCEO,
   pt.pSgG, pt.pSgSites, pt.pXSubA, pt.pYSubA, pt.pXSubB, pt.pYSubB,
   pt.pPcropA, pt.pPcropB, pt.pR0Verts, pt.pMCI0,
   pt.pKeptV, pt.pKeptE, pt.pOmG, pt.pOmMask, pt.pB0, pt.pVMask, pt.pEMask]

/-- Owned output tables of Stage (a) (`lhRunCrop`) for `cr := letterHandleCropDet idx`.
All map tables (`M_out`) are in exact plain form (`mapT0Table`, `mapT1Table`, `mapT2Table`,
`nodeMapLabEnc`), and all `outerCells` arrays are exact (unpadded). -/
noncomputable def lhRunCropTabs (idx : Lemma107Idx) (pt : LhRunCropPtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
  let ops := rc.outerCells.map Cell.ports
  let ovs := rc.outerCells.map Cell.verts
  let oes := rc.outerCells.map Cell.edges
  Assn.list pt.pDesc (pt.desc idx) *
  Assn.list pt.pOutT0 (mapT0Table rc.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table rc.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table rc.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc rc.M_out) *
  Assn.list pt.pOCFace (rc.outerCells.map Cell.face) *
  Assn.list pt.pOCNp (rc.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOCPF ops.flatten *
  Assn.list pt.pOCPO (csrListOffs ops) *
  Assn.list pt.pOCVF ovs.flatten *
  Assn.list pt.pOCVO (csrListOffs ovs) *
  Assn.list pt.pOCEF oes.flatten *
  Assn.list pt.pOCEO (csrListOffs oes) *
  Assn.list pt.pSgG rc.S_g.graph.encode *
  Assn.list pt.pSgSites rc.S_g.sites *
  Assn.list pt.pXSubA (cr.X_sub 0) *
  Assn.list pt.pYSubA (cr.Y_sub 0) *
  Assn.list pt.pXSubB (cr.X_sub 1) *
  Assn.list pt.pYSubB (cr.Y_sub 1) *
  Assn.list pt.pPcropA (cr.P_crop 0).encode *
  Assn.list pt.pPcropB (cr.P_crop 1).encode *
  Assn.list pt.pR0Verts r0Verts *
  Assn.list pt.pMCI0 rc.mCI0 *
  Assn.list pt.pKeptV rc.keptV *
  Assn.list pt.pKeptE rc.keptE *
  Assn.list pt.pOmG rc.Ω_g *
  Assn.list pt.pOmMask rc.omMask *
  Assn.list pt.pB0 rc.b0 *
  Assn.list pt.pVMask rc.vMask_g *
  Assn.list pt.pEMask rc.eMask_g

/-- Word-size fit condition for every output pointer of Stage (a). -/
def LhRunCropPtrs.Fits (pt : LhRunCropPtrs) (idx : Lemma107Idx) (w : ℕ) : Prop :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0Len := (lhRing idx (idx.c + 1)).verts.length
  let ops := rc.outerCells.map Cell.ports
  let ovs := rc.outerCells.map Cell.verts
  let oes := rc.outerCells.map Cell.edges
  pt.pDesc + 52 < 2 ^ w ∧
  pt.pOutT0 + rc.M_out.F < 2 ^ w ∧ pt.pOutT1 + rc.M_out.F < 2 ^ w ∧
  pt.pOutT2 + rc.M_out.F < 2 ^ w ∧ pt.pOutLb + rc.M_out.F < 2 ^ w ∧
  pt.pOCFace + rc.outerCells.length < 2 ^ w ∧ pt.pOCNp + rc.outerCells.length < 2 ^ w ∧
  pt.pOCPF + ops.flatten.length < 2 ^ w ∧ pt.pOCPO + rc.outerCells.length + 1 < 2 ^ w ∧
  pt.pOCVF + ovs.flatten.length < 2 ^ w ∧ pt.pOCVO + rc.outerCells.length + 1 < 2 ^ w ∧
  pt.pOCEF + oes.flatten.length < 2 ^ w ∧ pt.pOCEO + rc.outerCells.length + 1 < 2 ^ w ∧
  pt.pSgG + rc.S_g.graph.encode.length < 2 ^ w ∧ pt.pSgSites + rc.S_g.sites.length < 2 ^ w ∧
  pt.pXSubA + (cr.X_sub 0).length < 2 ^ w ∧ pt.pYSubA + (cr.Y_sub 0).length < 2 ^ w ∧
  pt.pXSubB + (cr.X_sub 1).length < 2 ^ w ∧ pt.pYSubB + (cr.Y_sub 1).length < 2 ^ w ∧
  pt.pPcropA + (cr.P_crop 0).encode.length < 2 ^ w ∧
  pt.pPcropB + (cr.P_crop 1).encode.length < 2 ^ w ∧
  pt.pR0Verts + r0Len < 2 ^ w ∧ pt.pMCI0 + rc.mCI0.length < 2 ^ w ∧
  pt.pKeptV + rc.keptV.length < 2 ^ w ∧ pt.pKeptE + rc.keptE.length < 2 ^ w ∧
  pt.pOmG + rc.Ω_g.length < 2 ^ w ∧ pt.pOmMask + idx.S.graph.n < 2 ^ w ∧
  pt.pB0 + 4 * idx.r < 2 ^ w ∧
  pt.pVMask + idx.S.graph.n < 2 ^ w ∧ pt.pEMask + idx.S.graph.m < 2 ^ w

/-! ## 2. Stage (b): Rectangle Tables (`lhRunRectTabs`) -/

/-- Pointer record for the outputs of Stage (b) (`lhRunRect`) for one strip family (`LetterCrossRectDet`). -/
structure LhRunRectPtrs where
  pDesc : ℕ
  pZl : ℕ
  pZMask : ℕ
  pSelAll : ℕ
  pRailsS : ℕ
  pRectT0 : ℕ
  pRectT1 : ℕ
  pRectT2 : ℕ
  pRectLb : ℕ
  pRCFace : ℕ
  pRCNp : ℕ
  pRCPF : ℕ
  pRCPO : ℕ
  pRCVF : ℕ
  pRCVO : ℕ
  pRCEF : ℕ
  pRCEO : ℕ
  pRVMask : ℕ
  pREMask : ℕ
  pInX : ℕ
  pInR : ℕ
  pInY : ℕ
  pInL : ℕ

/-- The 38-word descriptor written at `pt.pDesc` summarizing Stage (b) scalars (indices `0..15`)
and table pointers (indices `16..37`) for one family's rectangle `rc`. -/
def LhRunRectPtrs.desc (pt : LhRunRectPtrs) (rc : LetterCrossRectDet) : List ℕ :=
  let ops := rc.rectCells.map Cell.ports
  let ovs := rc.rectCells.map Cell.verts
  let oes := rc.rectCells.map Cell.edges
  [rc.Zl.length, (Transaction.mk rc.rails_S).encode.length,
   rc.M_rect.F, rc.f_rect, rc.rectCells.length,
   rc.x1, rc.xR, rc.yR, rc.y1,
   rc.inX.length, rc.inR.length, rc.inY.length, rc.inL.length,
   ops.flatten.length, ovs.flatten.length, oes.flatten.length,
   pt.pZl, pt.pZMask, pt.pSelAll, pt.pRailsS,
   pt.pRectT0, pt.pRectT1, pt.pRectT2, pt.pRectLb,
   pt.pRCFace, pt.pRCNp, pt.pRCPF, pt.pRCPO, pt.pRCVF, pt.pRCVO, pt.pRCEF, pt.pRCEO,
   pt.pRVMask, pt.pREMask, pt.pInX, pt.pInR, pt.pInY, pt.pInL]

/-- Owned output tables of Stage (b) (`lhRunRect`) for one strip family's `rc : LetterCrossRectDet`
(typically `letterHandleRectDet idx cr st φ`). `M_rect` tables are in exact plain form
(`mapT0Table`, `mapT1Table`, `mapT2Table`, `nodeMapLabEnc`), and `rectCells` arrays are exact. -/
def lhRunRectTabs (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) : Assn :=
  let ops := rc.rectCells.map Cell.ports
  let ovs := rc.rectCells.map Cell.verts
  let oes := rc.rectCells.map Cell.edges
  Assn.list pt.pDesc (pt.desc rc) *
  Assn.list pt.pZl rc.Zl *
  Assn.list pt.pZMask (markListMask G.n rc.Zl) *
  Assn.list pt.pSelAll rc.selAll *
  Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
  Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
  Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRCPF ops.flatten *
  Assn.list pt.pRCPO (csrListOffs ops) *
  Assn.list pt.pRCVF ovs.flatten *
  Assn.list pt.pRCVO (csrListOffs ovs) *
  Assn.list pt.pRCEF oes.flatten *
  Assn.list pt.pRCEO (csrListOffs oes) *
  Assn.list pt.pRVMask rc.rectVMask *
  Assn.list pt.pREMask rc.rectEMask *
  Assn.list pt.pInX rc.inX *
  Assn.list pt.pInR rc.inR *
  Assn.list pt.pInY rc.inY *
  Assn.list pt.pInL rc.inL

/-- Word-size fit condition for every output pointer of Stage (b) for one family. -/
def LhRunRectPtrs.Fits (pt : LhRunRectPtrs) (G : Graph) (rc : LetterCrossRectDet) (w : ℕ) : Prop :=
  let ops := rc.rectCells.map Cell.ports
  let ovs := rc.rectCells.map Cell.verts
  let oes := rc.rectCells.map Cell.edges
  pt.pDesc + 38 < 2 ^ w ∧
  pt.pZl + rc.Zl.length < 2 ^ w ∧ pt.pZMask + G.n < 2 ^ w ∧
  pt.pSelAll + rc.selAll.length < 2 ^ w ∧
  pt.pRailsS + (Transaction.mk rc.rails_S).encode.length < 2 ^ w ∧
  pt.pRectT0 + rc.M_rect.F < 2 ^ w ∧ pt.pRectT1 + rc.M_rect.F < 2 ^ w ∧
  pt.pRectT2 + rc.M_rect.F < 2 ^ w ∧ pt.pRectLb + rc.M_rect.F < 2 ^ w ∧
  pt.pRCFace + rc.rectCells.length < 2 ^ w ∧ pt.pRCNp + rc.rectCells.length < 2 ^ w ∧
  pt.pRCPF + ops.flatten.length < 2 ^ w ∧ pt.pRCPO + rc.rectCells.length + 1 < 2 ^ w ∧
  pt.pRCVF + ovs.flatten.length < 2 ^ w ∧ pt.pRCVO + rc.rectCells.length + 1 < 2 ^ w ∧
  pt.pRCEF + oes.flatten.length < 2 ^ w ∧ pt.pRCEO + rc.rectCells.length + 1 < 2 ^ w ∧
  pt.pRVMask + rc.rectVMask.length < 2 ^ w ∧ pt.pREMask + rc.rectEMask.length < 2 ^ w ∧
  pt.pInX + rc.inX.length < 2 ^ w ∧ pt.pInR + rc.inR.length < 2 ^ w ∧
  pt.pInY + rc.inY.length < 2 ^ w ∧ pt.pInL + rc.inL.length < 2 ^ w

/-! ## 3. Stage (c): Refined Map Tables (`lhRunRefineTabs`) -/

/-- Pointer record for one refined map `rf := letterRefineDet M0 cells` (its plain map tables,
cell face arrays `faceAs`/`faceBs`, 10-word chord table, node mask, and edge-to-cell table). -/
structure LhRunRefOnePtrs where
  pDesc : ℕ
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLb : ℕ
  pFA : ℕ
  pFB : ℕ
  pCh : ℕ
  pIsNode : ℕ
  pEdgeCell : ℕ

/-- The 11-word descriptor written at `pt.pDesc` for one refined map `rf := letterRefineDet M0 cells`:
scalars `[rf.M.F, cells.length]` (indices `0..1`) and pointers (indices `2..10`). -/
def LhRunRefOnePtrs.desc (pt : LhRunRefOnePtrs) (M0 : NodeMap) (cells : List Cell) : List ℕ :=
  let rf := letterRefineDet M0 cells
  [rf.M.F, cells.length,
   pt.pT0, pt.pT1, pt.pT2, pt.pLb, pt.pFA, pt.pFB, pt.pCh, pt.pIsNode, pt.pEdgeCell]

/-- Owned output tables for one refined map `rf := letterRefineDet M0 cells`.
The refined map's tables are in exact plain form (`mapT0Table`, `mapT1Table`, `mapT2Table`,
`nodeMapLabEnc`, which equals `tab rf.M.F rf.M.*`), ready for `lcChordPiece`, `lcFaceStepPow`,
`lcFindFaceRotProc`, `"bandTraceRail"`, `lcPieceCells`, and `lhFarCells`. -/
def lhRunRefOneTabs (G : Graph) (M0 : NodeMap) (cells : List Cell) (pt : LhRunRefOnePtrs) : Assn :=
  let rf := letterRefineDet M0 cells
  Assn.list pt.pDesc (pt.desc M0 cells) *
  Assn.list pt.pT0 (mapT0Table rf.M.toMap) *
  Assn.list pt.pT1 (mapT1Table rf.M.toMap) *
  Assn.list pt.pT2 (mapT2Table rf.M.toMap) *
  Assn.list pt.pLb (nodeMapLabEnc rf.M) *
  Assn.list pt.pFA rf.faceAs *
  Assn.list pt.pFB rf.faceBs *
  Assn.list pt.pCh (lcRefineChordTabDet M0.F rf.M cells cells.length) *
  Assn.list pt.pIsNode (lcNodeMaskDet rf.M G.n) *
  Assn.list pt.pEdgeCell (lcEdgeCellTabDet cells G.m)

/-- Word-size fit condition for one refined map's output pointers. -/
def LhRunRefOnePtrs.Fits (pt : LhRunRefOnePtrs) (G : Graph) (M0 : NodeMap) (cells : List Cell)
    (w : ℕ) : Prop :=
  let rf := letterRefineDet M0 cells
  pt.pDesc + 11 < 2 ^ w ∧
  pt.pT0 + rf.M.F < 2 ^ w ∧ pt.pT1 + rf.M.F < 2 ^ w ∧
  pt.pT2 + rf.M.F < 2 ^ w ∧ pt.pLb + rf.M.F < 2 ^ w ∧
  pt.pFA + cells.length < 2 ^ w ∧ pt.pFB + cells.length < 2 ^ w ∧
  pt.pCh + 10 * cells.length < 2 ^ w ∧
  pt.pIsNode + G.n < 2 ^ w ∧ pt.pEdgeCell + G.m < 2 ^ w

/-- Pointer record for all three refined maps of Stage (c) (`lhRunRefine`): the outer annulus
`rfA`, family A's rectangle `rfR 0`, and family B's rectangle `rfR 1`. -/
structure LhRunRefinePtrs where
  ann : LhRunRefOnePtrs
  recA : LhRunRefOnePtrs
  recB : LhRunRefOnePtrs

/-- Owned output tables of Stage (c) (`lhRunRefine`) for the annulus and both rectangles. -/
noncomputable def lhRunRefineTabs (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (pt : LhRunRefinePtrs) : Assn :=
  lhRunRefOneTabs idx.S.graph cr.ring.M_out cr.ring.outerCells pt.ann *
  lhRunRefOneTabs idx.S.graph (rc 0).M_rect (rc 0).rectCells pt.recA *
  lhRunRefOneTabs idx.S.graph (rc 1).M_rect (rc 1).rectCells pt.recB

/-- Word-size fit condition for all three refined maps of Stage (c). -/
def LhRunRefinePtrs.Fits (pt : LhRunRefinePtrs) (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (w : ℕ) : Prop :=
  pt.ann.Fits idx.S.graph cr.ring.M_out cr.ring.outerCells w ∧
  pt.recA.Fits idx.S.graph (rc 0).M_rect (rc 0).rectCells w ∧
  pt.recB.Fits idx.S.graph (rc 1).M_rect (rc 1).rectCells w

end

end MinorDecomp
