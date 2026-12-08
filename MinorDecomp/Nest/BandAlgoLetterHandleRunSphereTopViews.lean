/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereTopLemmas
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): Views of the Tables for the Calls of `lhRunSphereBack`

The calls of `lhRunSphereBack` read a few lists of the tables of stages (a) to (c): the cell
tables of the outer annulus and of the two rectangles (`lhRunSphereCells`), the descriptors and
the first path of the restricted graph (`lhRunSphPackLvlIn`), and the cylinder, the selectors, the
paths and the cycle `b0` (`lhRunSphereLevels`). Each lemma here writes a table as the lists that a
call reads and the rest, which the call does not touch.

The last lemma, `lhRunSphTop_levels_view`, gathers what the level loop reads into
`lhRunSphLevelsInAssn`: the lists above, the tables of the unpacked sphere map, and the cell
tables of the sphere. It uses the agreement facts of `BandAlgoLetterHandleRunSphereMainFacts.lean`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterPasteRingDet letterRing8SkelDet lhRunSphPieceRecs lhRunSphChordTab

@[expose] public section

/-! ## 1. The rests -/

/-- The restriction tables without their descriptor (a copy of `lhRunCropTabsTail`, whose body is
not exposed). -/
noncomputable def lhRunSphTopCropTail (idx : Lemma107Idx) (pt : LhRunCropPtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
  let ops := rc.outerCells.map Cell.ports
  let ovs := rc.outerCells.map Cell.verts
  let oes := rc.outerCells.map Cell.edges
  Assn.list pt.pOutT0 (mapT0Table rc.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table rc.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table rc.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc rc.M_out) *
  Assn.list pt.pOCFace (rc.outerCells.map Cell.face) *
  Assn.list pt.pOCNp (rc.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOCPF ops.flatten * Assn.list pt.pOCPO (csrListOffs ops) *
  Assn.list pt.pOCVF ovs.flatten * Assn.list pt.pOCVO (csrListOffs ovs) *
  Assn.list pt.pOCEF oes.flatten * Assn.list pt.pOCEO (csrListOffs oes) *
  Assn.list pt.pSgG rc.S_g.graph.encode * Assn.list pt.pSgSites rc.S_g.sites *
  Assn.list pt.pXSubA (cr.X_sub 0) * Assn.list pt.pYSubA (cr.Y_sub 0) *
  Assn.list pt.pXSubB (cr.X_sub 1) * Assn.list pt.pYSubB (cr.Y_sub 1) *
  Assn.list pt.pPcropA (cr.P_crop 0).encode * Assn.list pt.pPcropB (cr.P_crop 1).encode *
  Assn.list pt.pR0Verts r0Verts * Assn.list pt.pMCI0 rc.mCI0 *
  Assn.list pt.pKeptV rc.keptV * Assn.list pt.pKeptE rc.keptE *
  Assn.list pt.pOmG rc.Ω_g * Assn.list pt.pOmMask rc.omMask * Assn.list pt.pB0 rc.b0 *
  Assn.list pt.pVMask rc.vMask_g * Assn.list pt.pEMask rc.eMask_g

/-- The input tables without the cylinder. -/
noncomputable def lhRunSphTopInRest (idx : Lemma107Idx) (pt : LhRunInputPtrs) : Assn :=
  Assn.list pt.linkPtr idx.linkEnc * Assn.list pt.gapPtr idx.gapEnc

/-- The tail of the restriction tables without the first restricted path and the cycle `b0`. -/
noncomputable def lhRunSphTopCropRest (idx : Lemma107Idx) (pt : LhRunCropPtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
  let ops := rc.outerCells.map Cell.ports
  let ovs := rc.outerCells.map Cell.verts
  let oes := rc.outerCells.map Cell.edges
  Assn.list pt.pOutT0 (mapT0Table rc.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table rc.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table rc.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc rc.M_out) *
  Assn.list pt.pOCFace (rc.outerCells.map Cell.face) *
  Assn.list pt.pOCNp (rc.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOCPF ops.flatten * Assn.list pt.pOCPO (csrListOffs ops) *
  Assn.list pt.pOCVF ovs.flatten * Assn.list pt.pOCVO (csrListOffs ovs) *
  Assn.list pt.pOCEF oes.flatten * Assn.list pt.pOCEO (csrListOffs oes) *
  Assn.list pt.pSgG rc.S_g.graph.encode * Assn.list pt.pSgSites rc.S_g.sites *
  Assn.list pt.pXSubA (cr.X_sub 0) * Assn.list pt.pYSubA (cr.Y_sub 0) *
  Assn.list pt.pXSubB (cr.X_sub 1) * Assn.list pt.pYSubB (cr.Y_sub 1) *
  Assn.list pt.pPcropB (cr.P_crop 1).encode *
  Assn.list pt.pR0Verts r0Verts * Assn.list pt.pMCI0 rc.mCI0 *
  Assn.list pt.pKeptV rc.keptV * Assn.list pt.pKeptE rc.keptE *
  Assn.list pt.pOmG rc.Ω_g * Assn.list pt.pOmMask rc.omMask *
  Assn.list pt.pVMask rc.vMask_g * Assn.list pt.pEMask rc.eMask_g

/-- The tail of the restriction tables without the cell tables of the outer annulus. -/
noncomputable def lhRunSphTopCropRestC (idx : Lemma107Idx) (pt : LhRunCropPtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
  Assn.list pt.pOutT0 (mapT0Table rc.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table rc.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table rc.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc rc.M_out) *
  Assn.list pt.pOCNp (rc.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pSgG rc.S_g.graph.encode * Assn.list pt.pSgSites rc.S_g.sites *
  Assn.list pt.pXSubA (cr.X_sub 0) * Assn.list pt.pYSubA (cr.Y_sub 0) *
  Assn.list pt.pXSubB (cr.X_sub 1) * Assn.list pt.pYSubB (cr.Y_sub 1) *
  Assn.list pt.pPcropA (cr.P_crop 0).encode * Assn.list pt.pPcropB (cr.P_crop 1).encode *
  Assn.list pt.pR0Verts r0Verts * Assn.list pt.pMCI0 rc.mCI0 *
  Assn.list pt.pKeptV rc.keptV * Assn.list pt.pKeptE rc.keptE *
  Assn.list pt.pOmG rc.Ω_g * Assn.list pt.pOmMask rc.omMask * Assn.list pt.pB0 rc.b0 *
  Assn.list pt.pVMask rc.vMask_g * Assn.list pt.pEMask rc.eMask_g

/-- The tables of one rectangle without its descriptor, selectors and paths. -/
noncomputable def lhRunSphTopRectRest (G : Graph) (rc : LetterCrossRectDet)
    (pt : LhRunRectPtrs) : Assn :=
  let ops := rc.rectCells.map Cell.ports
  let ovs := rc.rectCells.map Cell.verts
  let oes := rc.rectCells.map Cell.edges
  Assn.list pt.pZl rc.Zl * Assn.list pt.pZMask (markListMask G.n rc.Zl) *
  Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
  Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
  Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRCPF ops.flatten * Assn.list pt.pRCPO (csrListOffs ops) *
  Assn.list pt.pRCVF ovs.flatten * Assn.list pt.pRCVO (csrListOffs ovs) *
  Assn.list pt.pRCEF oes.flatten * Assn.list pt.pRCEO (csrListOffs oes) *
  Assn.list pt.pRVMask rc.rectVMask * Assn.list pt.pREMask rc.rectEMask *
  Assn.list pt.pInX rc.inX * Assn.list pt.pInR rc.inR *
  Assn.list pt.pInY rc.inY * Assn.list pt.pInL rc.inL

/-- The tables of one rectangle without its cell tables. -/
noncomputable def lhRunSphTopRectRestC (G : Graph) (rc : LetterCrossRectDet)
    (pt : LhRunRectPtrs) : Assn :=
  Assn.list pt.pDesc (pt.desc rc) *
  Assn.list pt.pZl rc.Zl * Assn.list pt.pZMask (markListMask G.n rc.Zl) *
  Assn.list pt.pSelAll rc.selAll * Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
  Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRVMask rc.rectVMask * Assn.list pt.pREMask rc.rectEMask *
  Assn.list pt.pInX rc.inX * Assn.list pt.pInR rc.inR *
  Assn.list pt.pInY rc.inY * Assn.list pt.pInL rc.inL

/-- The tables of one refined map without its descriptor and its cell tables. -/
noncomputable def lhRunSphTopRefRest (G : Graph) (M0 : NodeMap) (cells : List Cell)
    (pt : LhRunRefOnePtrs) : Assn :=
  let rf := letterRefineDet M0 cells
  Assn.list pt.pT0 (mapT0Table rf.M.toMap) *
  Assn.list pt.pT1 (mapT1Table rf.M.toMap) *
  Assn.list pt.pT2 (mapT2Table rf.M.toMap) *
  Assn.list pt.pLb (nodeMapLabEnc rf.M) *
  Assn.list pt.pIsNode (lcNodeMaskDet rf.M G.n) *
  Assn.list pt.pEdgeCell (lcEdgeCellTabDet cells G.m)

/-- The cell tables of the sphere that the level loop does not read. -/
noncomputable def lhRunSphTopKeepRest (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (hp4 : ℕ) : Assn :=
  let sp := lhSpD idx st
  let q := lhRunSphCellsQPtrs hp4 (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st)
    (lhRunSphMain_capV idx st) (lhRunSphMain_capE idx st)
  let sps := sp.sphCells.map Cell.ports
  Assn.list q.qFace (sp.sphCells.map Cell.face) *
  Assn.list q.qNp (sp.sphCells.map fun c => c.ports.length) *
  Assn.list q.qPF sps.flatten * Assn.list q.qPO (csrListOffs sps) *
  Assn.list q.qFB sp.sphFaceBs

end

/-! ## 2. The views -/

/-- The restriction tables are the descriptor and the tail. -/
public theorem lhRunSphTop_crop_split (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    lhRunCropTabs idx pt = Assn.list pt.pDesc (pt.desc idx) * lhRunSphTopCropTail idx pt := by
  unfold lhRunCropTabs lhRunSphTopCropTail
  simp only [mul_assoc]

/-- The input tables are the cylinder and the rest. -/
public theorem lhRunSphTop_input_view (idx : Lemma107Idx) (pt : LhRunInputPtrs) :
    lhRunInputTabs idx pt = Assn.list pt.cylPtr idx.cylEnc * lhRunSphTopInRest idx pt := by
  unfold lhRunInputTabs lhRunSphTopInRest
  simp only [mul_assoc]

/-- The tail of the restriction tables is the first restricted path, the cycle `b0`, and the rest.
-/
public theorem lhRunSphTop_crop_view (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    lhRunSphTopCropTail idx pt =
      Assn.list pt.pPcropA ((letterHandleCropDet idx).P_crop 0).encode *
      Assn.list pt.pB0 (letterHandleCropDet idx).ring.b0 * lhRunSphTopCropRest idx pt := by
  unfold lhRunSphTopCropTail lhRunSphTopCropRest
  dsimp only
  ac_rfl

/-- The tables of a rectangle are its descriptor, its selectors, its paths, and the rest. -/
public theorem lhRunSphTop_rect_view (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) :
    lhRunRectTabs G rc pt =
      Assn.list pt.pDesc (pt.desc rc) * Assn.list pt.pSelAll rc.selAll *
      Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode * lhRunSphTopRectRest G rc pt := by
  unfold lhRunRectTabs lhRunSphTopRectRest
  dsimp only
  ac_rfl

/-- The tail of the restriction tables and of the refined annulus hold the cell tables of the
annulus that `lhRunSphereCells` reads. -/
public theorem lhRunSphTop_cellsA_view (idx : Lemma107Idx) (pt : LhRunCropPtrs)
    (pA : LhRunRefOnePtrs) :
    lhRunSphTopCropTail idx pt *
      lhRunSphRefOneTail idx.S.graph (letterHandleCropDet idx).ring.M_out
        (letterHandleCropDet idx).ring.outerCells pA =
      lhRunSphSrcAssn (lhRunSphMain_srcCellsA idx) (lhRunSphSrcPtrsA pt pA) *
      (lhRunSphTopCropRestC idx pt *
        lhRunSphTopRefRest idx.S.graph (letterHandleCropDet idx).ring.M_out
          (letterHandleCropDet idx).ring.outerCells pA) := by
  unfold lhRunSphTopCropTail lhRunSphRefOneTail lhRunSphSrcAssn lhRunSphMain_srcCellsA
    lhRunSphSrcPtrsA lhRunSphTopCropRestC lhRunSphTopRefRest
  dsimp only
  ac_rfl

/-- The tables of a rectangle and of its refined map hold the cell tables of the rectangle that
`lhRunSphereCells` reads. -/
public theorem lhRunSphTop_cellsR_view (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (φ : Fin 2) (pt : LhRunRectPtrs) (pR : LhRunRefOnePtrs) :
    lhRunRectTabs idx.S.graph (lhRcD idx st φ) pt *
      lhRunSphRefOneTail idx.S.graph (lhRcD idx st φ).M_rect (lhRcD idx st φ).rectCells pR =
      lhRunSphSrcAssn (lhRunSphMain_srcCellsR idx st φ) (lhRunSphSrcPtrsR pt pR) *
      (lhRunSphTopRectRestC idx.S.graph (lhRcD idx st φ) pt *
        lhRunSphTopRefRest idx.S.graph (lhRcD idx st φ).M_rect (lhRcD idx st φ).rectCells
          pR) := by
  unfold lhRunRectTabs lhRunSphRefOneTail lhRunSphSrcAssn lhRunSphMain_srcCellsR
    lhRunSphSrcPtrsR lhRunSphTopRectRestC lhRunSphTopRefRest
  dsimp only
  ac_rfl

/-- The tail of the refine tables is the tails of its three maps. -/
public theorem lhRunSphTop_refTail_eq (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (pt : LhRunRefinePtrs) :
    lhRunSphRefTail idx cr rc pt =
      lhRunSphRefOneTail idx.S.graph cr.ring.M_out cr.ring.outerCells pt.ann *
      lhRunSphRefOneTail idx.S.graph (rc 0).M_rect (rc 0).rectCells pt.recA *
      lhRunSphRefOneTail idx.S.graph (rc 1).M_rect (rc 1).rectCells pt.recB := rfl

/-- The lists that the level loop reads, gathered into `lhRunSphLevelsInAssn`. The cell tables of
the sphere come from `lhRunSphereCells` in the form of its records; the agreement facts of
`BandAlgoLetterHandleRunSphereMainFacts.lean` turn them into the tables of the sphere. -/
public theorem lhRunSphTop_levels_view (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (f : LhRunSphereFacts idx st) (pf : LhRunSphPasteFacts idx st)
    (hfo : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (pRf : LhRunRefinePtrs) (po : LhRunChordBuildPtrs) (hp2 hp3 hp4 remC remL : ℕ) :
    Assn.list pIn.cylPtr idx.cylEnc *
    Assn.list pRc0.pSelAll (lhRcD idx st 0).selAll *
    Assn.list pRc1.pSelAll (lhRcD idx st 1).selAll *
    Assn.list pCr.pB0 (letterHandleCropDet idx).ring.b0 *
    Assn.list pRc0.pRailsS (Transaction.mk (lhRcD idx st 0).rails_S).encode *
    Assn.list pRc1.pRailsS (Transaction.mk (lhRcD idx st 1).rails_S).encode *
    Assn.list hp3 (mapT0Table (lhSpD idx st).A_sph.toMap) *
    Assn.list (hp3 + (lhSpD idx st).A_sph.F) (mapT1Table (lhSpD idx st).A_sph.toMap) *
    Assn.list (hp3 + 2 * (lhSpD idx st).A_sph.F) (mapT2Table (lhSpD idx st).A_sph.toMap) *
    Assn.list (hp3 + 3 * (lhSpD idx st).A_sph.F) (nodeMapLabEnc (lhSpD idx st).A_sph) *
    Assn.list (hp3 + 5 * (lhSpD idx st).A_sph.F)
      (lcNodeMaskDet (lhSpD idx st).A_sph idx.S.graph.n) *
    lhRunSphCellsKeepAssn
      (lhRunSphCellsRecs (lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 remC))
      idx.S.graph.m hp4 (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st)
      (lhRunSphMain_capV idx st) (lhRunSphMain_capE idx st) =
    lhRunSphLevelsInAssn (lhRunSphMain_levelsIn idx st ⟨_, hfo⟩ pIn pCr pRc0 pRc1 hp3 hp4 remL) *
    lhRunSphTopKeepRest idx st hp4 := by
  have hO := lhRunSphMain_cellsRecs_eq idx st pCr pRc0 pRc1 pRf po hp2 remC pf
  have hEdgePtr : lhRunSphCellsEdgePtr hp4 (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st)
      (lhRunSphMain_capV idx st) (lhRunSphMain_capE idx st) =
      (lhRunSphCellsQPtrs hp4 (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st)
        (lhRunSphMain_capV idx st) (lhRunSphMain_capE idx st)).qEO +
      lhRunSphMain_capN idx st + 1 := by
    dsimp only [lhRunSphCellsEdgePtr, lhRunSphCellsQPtrs]; wr_omega
  have hChEq : ((lhRunSphPieceRecs (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx)
      (lhRfR idx st) (lhSpD idx st)).map (·.2.2.2)).flatten =
      lhRunSphChordTab (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st)
        (lhSpD idx st) := by
    unfold lhRunSphChordTab; rfl
  have hcyl : encParts (lhRunSphMain_cylPs idx) = idx.cylEnc := rfl
  unfold lhRunSphCellsKeepAssn lhRunSphLevelsInAssn lhRunSphTopKeepRest
  dsimp only [lhRunSphMain_levelsIn]
  rw [hO, f.hRecs_cells, f.hRecs_faceAs, f.hRecs_faceBs, hEdgePtr, hChEq, hcyl]
  ac_rfl

end MinorDecomp
