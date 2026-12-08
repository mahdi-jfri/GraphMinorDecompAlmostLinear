/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunOutPrims
public import MinorDecomp.Nest.BandAlgoLayersMain
public import MinorDecomp.Nest.BandAlgoGlueHost
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (f) Preparation Part 1: Opening, Rectangle Union, and Outstanding Masks (`lhRunOutPart1`)

Builds the first batch of Stage (f) tables from the restricted graph, rectangle, and sphere
descriptors:

1. `out.opening` at `pOpen := pAuxDesc + 7 + n + m + 3 * idx.n` (`lhRunOutOpening`),
2. `portsMask := markListMask n out.opening` at `pPortsMask := pOpen + opLen` (`"bl.markSlice"`),
3. `rectVMask` and `rectEMask` (`"lcOrMasks"` × 2),
4. `graphEdgeU` and `graphEdgeV` (`lhRunOutUnpackEdges`),
5. `out.voutMask` at `pAuxDesc + 7` and `out.eoutMask` at `pAuxDesc + 7 + n` (`"bandOutMasks"`).

Dead scratch arrays (`rectVMask`, `rectEMask`, `edgeU`, `edgeV`) are immediately collapsed into
`Assn.block (pPortsMask + n) (n + 3 * m)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Table-Splitting Helpers Keeping `sep_step` Small -/

private noncomputable def lhRunOutP1CropRest (idx : Lemma107Idx) (pt : LhRunCropPtrs) : Assn :=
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
  Assn.list pt.pOmG rc.Ω_g * Assn.list pt.pOmMask rc.omMask * Assn.list pt.pB0 rc.b0

private noncomputable def lhRunOutP1RectRest (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) : Assn :=
  let ops := rc.rectCells.map Cell.ports
  let ovs := rc.rectCells.map Cell.verts
  let oes := rc.rectCells.map Cell.edges
  Assn.list pt.pZl rc.Zl * Assn.list pt.pSelAll rc.selAll *
  Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
  Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
  Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRCPF ops.flatten * Assn.list pt.pRCPO (csrListOffs ops) *
  Assn.list pt.pRCVF ovs.flatten * Assn.list pt.pRCVO (csrListOffs ovs) *
  Assn.list pt.pRCEF oes.flatten * Assn.list pt.pRCEO (csrListOffs oes) *
  Assn.list pt.pInX rc.inX * Assn.list pt.pInY rc.inY

private noncomputable def lhRunOutP1SphPre (sp : LetterHandleSphereDet) (pt : LhRunSpherePtrs) : Assn :=
  Assn.list pt.pChDesc (pt.chDesc sp) *
  Assn.list pt.pXbA (sp.Xb 0) * Assn.list pt.pYbA (sp.Yb 0) * Assn.list pt.pLamA (sp.Λ 0) *
  Assn.list pt.pXbB (sp.Xb 1) * Assn.list pt.pYbB (sp.Yb 1) * Assn.list pt.pLamB (sp.Λ 1) *
  Assn.list pt.pOmC sp.Ωc

private noncomputable def lhRunOutP1SphPost (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunSpherePtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx st
  let rfA := lhRfA idx
  let rfR := lhRfR idx st
  let sp := lhSpD idx st
  let G := idx.S.graph
  let top := 3 * idx.n + 1
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  let dvs := sp.D.map Cycle.verts
  let des := sp.D.map Cycle.edges
  lhRunChordTabs sp.W1 pt.w1 * lhRunChordTabs sp.W2 pt.w2 *
  lhRunChordTabs sp.W3 pt.w3 * lhRunChordTabs sp.W4 pt.w4 *
  lhRunChordTabs (sp.S1 0) pt.sA1 * lhRunChordTabs (sp.S2 0) pt.sA2 *
  lhRunChordTabs (sp.S1 1) pt.sB1 * lhRunChordTabs (sp.S2 1) pt.sB2 *
  Assn.list pt.pSphT0 (mapT0Table sp.A_sph.toMap) *
  Assn.list pt.pSphT1 (mapT1Table sp.A_sph.toMap) *
  Assn.list pt.pSphT2 (mapT2Table sp.A_sph.toMap) *
  Assn.list pt.pSphLb (nodeMapLabEnc sp.A_sph) *
  Assn.list pt.pSphLabTab (nodeMapLabTable sp.A_sph) *
  Assn.list pt.pSphIsNode (lcNodeMaskDet sp.A_sph G.n) *
  Assn.list pt.pSCFace (sp.sphCells.map Cell.face) *
  Assn.list pt.pSCNp (sp.sphCells.map fun c => c.ports.length) *
  Assn.list pt.pSCPF sps.flatten * Assn.list pt.pSCPO (csrListOffs sps) *
  Assn.list pt.pSCVF svs.flatten * Assn.list pt.pSCVO (csrListOffs svs) *
  Assn.list pt.pSCEF ses.flatten * Assn.list pt.pSCEO (csrListOffs ses) *
  Assn.list pt.pSCFA sp.sphFaceAs * Assn.list pt.pSCFB sp.sphFaceBs *
  Assn.list pt.pSCCh (lhRunSphChordTab cr rc rfA rfR sp) *
  Assn.list pt.pSphEdgeCell (lcEdgeCellTabDet sp.sphCells G.m) *
  Assn.list pt.pDVFlat dvs.flatten * Assn.list pt.pDVOffs (csrListOffs dvs) *
  Assn.list pt.pDEFlat des.flatten * Assn.list pt.pDEOffs (csrListOffs des) *
  Assn.list pt.pGamFlat sp.lv.Γ.flatten * Assn.list pt.pGamOffs (csrListOffs sp.lv.Γ) *
  Assn.list pt.pInV sp.lv.insideV.flatten *
  Assn.list pt.pInE sp.lv.insideE.flatten *
  Assn.list pt.pCoreE sp.lv.coreE.flatten *
  Assn.list pt.pCoreVTop sp.lv.coreVTop *
  Assn.list pt.pCoreETop sp.lv.coreETop *
  Assn.list pt.pGamTop (sp.lv.Γ.getD top []) *
  Assn.list pt.pDTopV (sp.D.getD top ⟨[], []⟩).verts

private noncomputable def lhRunOutP1SphRest (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunSpherePtrs) : Assn :=
  lhRunOutP1SphPre (lhSpD idx st) pt * lhRunOutP1SphPost idx st pt

private lemma lhRunOut_ac4_pull2 {a b c d : Assn} :
    a * b * c * d = a * c * d * b := by ac_rfl

private theorem lhRunOut_p1_split_crop (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    lhRunCropTabs idx pt =
      Assn.list pt.pDesc (pt.desc idx) *
      Assn.list pt.pVMask (letterHandleCropDet idx).ring.vMask_g *
      Assn.list pt.pEMask (letterHandleCropDet idx).ring.eMask_g *
      lhRunOutP1CropRest idx pt := by
  unfold lhRunCropTabs lhRunOutP1CropRest; dsimp only
  have hL :
      Assn.list pt.pDesc (pt.desc idx) *
      Assn.list pt.pOutT0 (mapT0Table (letterHandleCropDet idx).ring.M_out.toMap) *
      Assn.list pt.pOutT1 (mapT1Table (letterHandleCropDet idx).ring.M_out.toMap) *
      Assn.list pt.pOutT2 (mapT2Table (letterHandleCropDet idx).ring.M_out.toMap) *
      Assn.list pt.pOutLb (nodeMapLabEnc (letterHandleCropDet idx).ring.M_out) *
      Assn.list pt.pOCFace ((letterHandleCropDet idx).ring.outerCells.map Cell.face) *
      Assn.list pt.pOCNp ((letterHandleCropDet idx).ring.outerCells.map fun c => c.ports.length) *
      Assn.list pt.pOCPF ((letterHandleCropDet idx).ring.outerCells.map Cell.ports).flatten *
      Assn.list pt.pOCPO (csrListOffs ((letterHandleCropDet idx).ring.outerCells.map Cell.ports)) *
      Assn.list pt.pOCVF ((letterHandleCropDet idx).ring.outerCells.map Cell.verts).flatten *
      Assn.list pt.pOCVO (csrListOffs ((letterHandleCropDet idx).ring.outerCells.map Cell.verts)) *
      Assn.list pt.pOCEF ((letterHandleCropDet idx).ring.outerCells.map Cell.edges).flatten *
      Assn.list pt.pOCEO (csrListOffs ((letterHandleCropDet idx).ring.outerCells.map Cell.edges)) *
      Assn.list pt.pSgG (letterHandleCropDet idx).ring.S_g.graph.encode *
      Assn.list pt.pSgSites (letterHandleCropDet idx).ring.S_g.sites *
      Assn.list pt.pXSubA ((letterHandleCropDet idx).X_sub 0) *
      Assn.list pt.pYSubA ((letterHandleCropDet idx).Y_sub 0) *
      Assn.list pt.pXSubB ((letterHandleCropDet idx).X_sub 1) *
      Assn.list pt.pYSubB ((letterHandleCropDet idx).Y_sub 1) *
      Assn.list pt.pPcropA ((letterHandleCropDet idx).P_crop 0).encode *
      Assn.list pt.pPcropB ((letterHandleCropDet idx).P_crop 1).encode *
      Assn.list pt.pR0Verts
        ((lhRing idx (idx.c + 1)).verts.map fun v => (letterHandleCropDet idx).ring.vInv.getD v 0) *
      Assn.list pt.pMCI0 (letterHandleCropDet idx).ring.mCI0 *
      Assn.list pt.pKeptV (letterHandleCropDet idx).ring.keptV *
      Assn.list pt.pKeptE (letterHandleCropDet idx).ring.keptE *
      Assn.list pt.pOmG (letterHandleCropDet idx).ring.Ω_g *
      Assn.list pt.pOmMask (letterHandleCropDet idx).ring.omMask *
      Assn.list pt.pB0 (letterHandleCropDet idx).ring.b0 =
      Assn.list pt.pDesc (pt.desc idx) * lhRunOutP1CropRest idx pt := by
    unfold lhRunOutP1CropRest; simp only [mul_assoc]
  rw [hL]
  exact lhRunOut_ac4_pull2

private theorem lhRunOut_p1_split_rect (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) :
    lhRunRectTabs G rc pt =
      Assn.list pt.pDesc (pt.desc rc) *
      Assn.list pt.pZMask (markListMask G.n rc.Zl) *
      Assn.list pt.pRVMask rc.rectVMask *
      Assn.list pt.pREMask rc.rectEMask *
      Assn.list pt.pInL rc.inL *
      Assn.list pt.pInR rc.inR *
      lhRunOutP1RectRest rc pt := by
  have h : ∀ (d zl zm sa rs t0 t1 t2 lb cf cn cpf cpo cvf cvo cef ceo rv re ix ir iy il : Assn),
      d * zl * zm * sa * rs * t0 * t1 * t2 * lb * cf * cn * cpf * cpo * cvf * cvo * cef * ceo *
        rv * re * ix * ir * iy * il =
      d * zm * rv * re * il * ir *
        (zl * sa * rs * t0 * t1 * t2 * lb * cf * cn * cpf * cpo * cvf * cvo * cef * ceo * ix * iy) := by
    intros; ac_rfl
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem lhRunOut_p1_split_sph (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunSpherePtrs) :
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := lhRfA idx
    let rfR := lhRfR idx st
    let sp := lhSpD idx st
    lhRunSphereTabs idx cr rc rfA rfR pt =
      Assn.list pt.pDesc (pt.desc idx sp) *
      Assn.list pt.pInG1 sp.inG1 * Assn.list pt.pInG2 sp.inG2 *
      Assn.list pt.pInG3 sp.inG3 * Assn.list pt.pInG4 sp.inG4 *
      lhRunOutP1SphRest idx st pt := by
  dsimp only
  wr_set sp := lhSpD idx st
  have hL :
      lhRunSphereTabs idx (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st) pt =
        Assn.list pt.pDesc (pt.desc idx sp) * lhRunOutP1SphPre sp pt *
        Assn.list pt.pInG1 sp.inG1 * Assn.list pt.pInG2 sp.inG2 *
        Assn.list pt.pInG3 sp.inG3 * Assn.list pt.pInG4 sp.inG4 *
        lhRunOutP1SphPost idx st pt := by
    unfold lhRunSphereTabs lhRunOutP1SphPre lhRunOutP1SphPost
    simp only [mul_assoc]
    rfl
  rw [hL]
  unfold lhRunOutP1SphRest
  have h : ∀ (d pre g1 g2 g3 g4 post : Assn),
      d * pre * g1 * g2 * g3 * g4 * post = d * g1 * g2 * g3 * g4 * (pre * post) := by
    intros; ac_rfl
  exact h _ _ _ _ _ _ _

/-! ## 2. Procedure `lhRunOutPart1` and Specification -/

@[expose] public section

/-- Stage (f) Preparation Part 1: writes `out.opening`, `portsMask`, `out.voutMask`, and
`out.eoutMask` into the contiguous scratch region rooted at `pAuxDesc`. Returns `out.opening.length`. -/
wram_def lhRunOutPart1 (openAllP markSliceP orMasksP unpackEdgesP outMasksP : ℕ)
    (nIdx, cylPtr, pCropDesc, pr0Desc, pr1Desc, pSpDesc, pAuxDesc) {
  n := mem[pCropDesc + 4]
  m := mem[pCropDesc + 5]
  pVMask := mem[pCropDesc + 50]
  pEMask := mem[pCropDesc + 51]
  pZMask0 := mem[pr0Desc + 17]
  pRVMask0 := mem[pr0Desc + 32]
  pREMask0 := mem[pr0Desc + 33]
  pRVMask1 := mem[pr1Desc + 32]
  pREMask1 := mem[pr1Desc + 33]
  pVout := pAuxDesc + 7
  pEout := pVout + n
  pOpen := pEout + m + 3 * nIdx
  opLen := openAllP(pr0Desc, pr1Desc, pSpDesc, pOpen)
  pPortsMask := pOpen + opLen
  pRectV := pPortsMask + n
  pRectE := pRectV + n
  pEdgeU := pRectE + m
  pEdgeV := pEdgeU + m
  t := markSliceP(pOpen, 0, opLen, pPortsMask, n)
  t := orMasksP(pRVMask0, pRVMask1, n, pRectV)
  t := orMasksP(pREMask0, pREMask1, m, pRectE)
  t := unpackEdgesP(cylPtr, m, pEdgeU, pEdgeV)
  t := outMasksP(n, m, pEdgeU, pEdgeV, pVMask, pZMask0, pRectV, pPortsMask, pEMask, pRectE,
    pVout, pEout)
  return opLen
}

/-- Specification of `lhRunOutPart1`. -/
noncomputable def lhRunOutPart1Spec (w : ℕ) :
    Spec (Lemma107Idx × LetterHandleStripOut × LhRunInputPtrs × LhRunCropPtrs ×
      LhRunRectPtrs × LhRunRectPtrs × LhRunSpherePtrs) where
  pre := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptSp) args =>
    let G := idx.S.graph
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := lhRfA idx
    let rfR := lhRfR idx st
    let out := lhOutD idx st
    ⨆ (pAuxDesc : ℕ),
      let pVout := pAuxDesc + 7
      let pEout := pVout + G.n
      let pOpen := pEout + G.m + 3 * idx.n
      ⌜args = [idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc, ptSp.pDesc, pAuxDesc] ∧
        LhRunOutFacts idx st ∧
        ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧
        pr0.Fits G (rc 0) w ∧ pr1.Fits G (rc 1) w ∧
        ptSp.Fits idx cr rc rfA rfR w ∧
        pOpen + out.opening.length + 2 * G.n + 3 * G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs G (rc 0) pr0 *
      lhRunRectTabs G (rc 1) pr1 *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      Assn.free pVout G.n * Assn.free pEout G.m *
      Assn.free pOpen (out.opening.length + 2 * G.n + 3 * G.m)
  post := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptSp) args ret =>
    let G := idx.S.graph
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := lhRfA idx
    let rfR := lhRfR idx st
    let out := lhOutD idx st
    ⨆ (pAuxDesc : ℕ),
      let pVout := pAuxDesc + 7
      let pEout := pVout + G.n
      let pOpen := pEout + G.m + 3 * idx.n
      let pPortsMask := pOpen + out.opening.length
      ⌜args = [idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc, ptSp.pDesc, pAuxDesc] ∧
        ret = out.opening.length⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs G (rc 0) pr0 *
      lhRunRectTabs G (rc 1) pr1 *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      Assn.list pVout out.voutMask * Assn.list pEout out.eoutMask *
      Assn.list pOpen out.opening *
      Assn.list pPortsMask (markListMask G.n out.opening) *
      Assn.block (pPortsMask + G.n) (G.n + 3 * G.m)

/-- Cost of `lhRunOutPart1`: `O(G.n + G.m + 1)`. -/
def lhRunOutPart1Cost (n m : ℕ) : ℕ := 300 * n + 300 * m + 800

end

/-! ## 3. Verification Theorem `lhRunOutPart1_meets` -/

set_option maxHeartbeats 1600000 in
attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleOutDet lhRunOutP1CropRest lhRunOutP1RectRest lhRunOutP1SphRest in
public theorem lhRunOutPart1_meets {w : ℕ} {p : Program}
    {fn openAllP markSliceP orMasksP unpackEdgesP outMasksP : ℕ}
    (hp : p.procs[fn]? = some (lhRunOutPart1 openAllP markSliceP orMasksP unpackEdgesP outMasksP))
    (hopen : Meets w p openAllP ((lhRunOutOpeningSpec w).withCost fun x _ =>
      lhRunOutOpeningCost (lhOutD x.1 x.2.1).opening.length))
    (hms : Meets w p markSliceP ((layerMarkSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30))
    (hor : Meets w p orMasksP ((lcOrMasksSpec w).withCost fun x _ => lcOrMasksCost x.1))
    (hunp : Meets w p unpackEdgesP ((lhRunOutUnpackEdgesSpec w).withCost fun idx _ =>
      lhRunOutUnpackEdgesCost idx.S.graph.m))
    (houtM : Meets w p outMasksP ((layerOutMasksSpec w).withCost fun x _ =>
      110 * x.G.n + 130 * x.G.m + 60)) :
    Meets w p fn ((lhRunOutPart1Spec w).withCost fun x _ =>
      lhRunOutPart1Cost x.1.S.graph.n x.1.S.graph.m) := by
  sep_enter ⟨idx, st, ptIn, ptCrop, pr0, pr1, ptSp⟩ with
    hF hfIn hfCrop hfr0 hfr1 hfSp hpEndW hw2
  dsimp only [lhRunOutPart1Cost]
  wr_set G := idx.S.graph
  wr_set cr := letterHandleCropDet idx
  wr_set rc := lhRcD idx st
  wr_set rfA := lhRfA idx
  wr_set rfR := lhRfR idx st
  wr_set sp := lhSpD idx st
  wr_set out := lhOutD idx st
  wr_set pVoutV := pAuxDesc + 7
  wr_set pEoutV := pVoutV + G.n
  wr_set pOpenV := pEoutV + G.m + 3 * idx.n
  wr_set opLenV := out.opening.length
  wr_set pPortsMaskV := pOpenV + opLenV
  wr_set pRectVV := pPortsMaskV + G.n
  wr_set pRectEV := pRectVV + G.n
  wr_set pEdgeUV := pRectEV + G.m
  wr_set pEdgeVV := pEdgeUV + G.m
  have hGnEq : idx.S.graph.n = G.n := rfl
  have hGmEq : idx.S.graph.m = G.m := rfl
  have hpEndW' : pAuxDesc + 7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length +
      2 * G.n + 3 * G.m < 2 ^ w := hpEndW
  -- Extract fit bounds from descriptors.
  obtain ⟨hfCyl, -, -⟩ := hfIn
  obtain ⟨hCrDesc, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hCrVM, hCrEM⟩ := hfCrop
  obtain ⟨hR0Desc, -, hR0ZM, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR0VM, hR0EM, -, hR0InR, -,
    hR0InL⟩ := hfr0
  obtain ⟨hR1Desc, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR1VM, hR1EM, -, hR1InR, -,
    hR1InL⟩ := hfr1
  obtain ⟨hSpDesc, -, -, -, -, -, -, -, -, hSpG1, hSpG2, hSpG3, hSpG4, -⟩ := hfSp
  have hSpG1' : ptSp.pInG1 + sp.inG1.length < 2 ^ w := hSpG1
  have hSpG2' : ptSp.pInG2 + sp.inG2.length < 2 ^ w := hSpG2
  have hSpG3' : ptSp.pInG3 + sp.inG3.length < 2 ^ w := hSpG3
  have hSpG4' : ptSp.pInG4 + sp.inG4.length < 2 ^ w := hSpG4
  have hOpW : ∀ v ∈ out.opening, v < 2 ^ w := fun v hv => by
    have h1 := hF.hOp_lt v hv
    have h2 := hF.hGn_le
    wr_omega
  -- Split input tables into touched atoms + opaque rests.
  sep_apply (show lhRunInputTabs idx ptIn =
      Assn.list ptIn.cylPtr idx.cylEnc * Assn.list ptIn.linkPtr idx.linkEnc *
      Assn.list ptIn.gapPtr idx.gapEnc from rfl)
  sep_apply (lhRunOut_p1_split_crop idx ptCrop)
  sep_apply (lhRunOut_p1_split_rect G (rc 0) pr0)
  sep_apply (lhRunOut_p1_split_rect G (rc 1) pr1)
  sep_apply (lhRunOut_p1_split_sph idx st ptSp)
  -- Split the contiguous free workspace at `pOpenV`.
  have hfreeSplit : Assn.free pOpenV (opLenV + 2 * G.n + 3 * G.m) =
      Assn.free pOpenV opLenV * Assn.free pPortsMaskV G.n * Assn.free pRectVV G.n *
      Assn.free pRectEV G.m * Assn.free pEdgeUV G.m * Assn.free pEdgeVV G.m := by
    rw [show opLenV + 2 * G.n + 3 * G.m = opLenV + (G.n + (G.n + (G.m + (G.m + G.m)))) by wr_omega]
    rw [lhRunOut_free_add, lhRunOut_free_add, lhRunOut_free_add, lhRunOut_free_add, lhRunOut_free_add]
    simp only [pPortsMaskV, pRectVV, pRectEV, pEdgeUV, pEdgeVV, mul_assoc, Nat.add_assoc]
  sep_apply hfreeSplit
  have hdlCr : (ptCrop.desc idx).length = 52 := rfl
  have hdlR0 : (pr0.desc (rc 0)).length = 38 := rfl
  have hdlR1 : (pr1.desc (rc 1)).length = 38 := rfl
  -- Step 1: read descriptors, substitute loaded values, then compute pointers.
  iterate 9 sep_step
  obtain rfl : n = G.n := by assumption
  obtain rfl : m = G.m := by assumption
  obtain rfl : pVMask = ptCrop.pVMask := by assumption
  obtain rfl : pEMask = ptCrop.pEMask := by assumption
  obtain rfl : pZMask0 = pr0.pZMask := by assumption
  obtain rfl : pRVMask0 = pr0.pRVMask := by assumption
  obtain rfl : pREMask0 = pr0.pREMask := by assumption
  obtain rfl : pRVMask1 = pr1.pRVMask := by assumption
  obtain rfl : pREMask1 = pr1.pREMask := by assumption
  iterate 3 sep_step
  try subst pEout
  try subst pOpen
  -- Step 2: `lhRunOutOpening` (bundle `lhRunOutOpenReadTabs` for the call).
  have hpackOpen :
      Assn.list pr0.pDesc (pr0.desc (rc 0)) *
      Assn.list pr1.pDesc (pr1.desc (rc 1)) *
      Assn.list ptSp.pDesc (ptSp.desc idx sp) *
      Assn.list pr0.pInL (rc 0).inL * Assn.list pr0.pInR (rc 0).inR *
      Assn.list pr1.pInL (rc 1).inL * Assn.list pr1.pInR (rc 1).inR *
      Assn.list ptSp.pInG1 sp.inG1 * Assn.list ptSp.pInG2 sp.inG2 *
      Assn.list ptSp.pInG3 sp.inG3 * Assn.list ptSp.pInG4 sp.inG4 =
      lhRunOutOpenReadTabs idx st pr0 pr1 ptSp := rfl
  sep_apply hpackOpen
  sep_step from (idx, st, pr0, pr1, ptSp)
  try subst opLen
  sep_apply hpackOpen.symm
  -- Compute remaining scratch pointers.
  iterate 5 sep_step
  try subst pPortsMask
  try subst pRectV
  try subst pRectE
  try subst pEdgeU
  try subst pEdgeV
  -- Step 3: `layerMarkSlice` for `portsMask`.
  sep_apply (show Assn.free pPortsMaskV G.n = Assn.list pPortsMaskV (List.replicate G.n 0) from rfl)
  sep_step from (out.opening, 0, opLenV, List.replicate G.n 0)
  have hpmEq : ((out.opening.drop 0).take opLenV).foldl
      (fun a v => if v < a.length then a.set v 1 else a) (List.replicate G.n 0) =
      markListMask G.n out.opening := by
    rw [List.drop_zero, List.take_length]
    exact lhRunOut_markListMask_foldl G.n out.opening
  rw [hpmEq]
  -- Step 4 & 5: `lcOrMasks` for `rectVMask` and `rectEMask`.
  have hrV0L : (rc 0).rectVMask.length = G.n := hF.hrectV0_len
  have hrV1L : (rc 1).rectVMask.length = G.n := hF.hrectV1_len
  have hrE0L : (rc 0).rectEMask.length = G.m := hF.hrectE0_len
  have hrE1L : (rc 1).rectEMask.length = G.m := hF.hrectE1_len
  sep_step from (G.n, (rc 0).rectVMask, (rc 1).rectVMask)
  sep_step from (G.m, (rc 0).rectEMask, (rc 1).rectEMask)
  -- Step 6: `lhRunOutUnpackEdges`.
  sep_step from idx
  -- Step 7: `layerOutMasks`.
  have hGEdges : ∀ e : Fin G.m, (G.edge e).1 < G.n ∧ (G.edge e).2 < G.n := hF.hG_edges
  have hpmL : (markListMask G.n out.opening).length = G.n := by simp [markListMask]
  have hzmL : (markListMask G.n (rc 0).Zl).length = G.n := by simp [markListMask]
  have horVL : (orMasks G.n (rc 0).rectVMask (rc 1).rectVMask).length = G.n := orMasks_length _ _ _
  have horEL : (orMasks G.m (rc 0).rectEMask (rc 1).rectEMask).length = G.m := orMasks_length _ _ _
  have hvmL : cr.ring.vMask_g.length = G.n := hF.hvMask_len
  have hemL : cr.ring.eMask_g.length = G.m := hF.heMask_len
  sep_step from (⟨G, cr.ring.vMask_g, markListMask G.n (rc 0).Zl,
    orMasks G.n (rc 0).rectVMask (rc 1).rectVMask, markListMask G.n out.opening,
    cr.ring.eMask_g, orMasks G.m (rc 0).rectEMask (rc 1).rectEMask⟩ : OutMasksInput)
  -- Identify `voutMask` and `eoutMask` with `out.voutMask` / `out.eoutMask`.
  have hvoutEq : bandVoutMaskDet G.n cr.ring.vMask_g (markListMask G.n (rc 0).Zl)
      (orMasks G.n (rc 0).rectVMask (rc 1).rectVMask) (markListMask G.n out.opening) =
      out.voutMask := by
    dsimp only [out, lhOutD, G, cr, rc]
    unfold letterHandleOutDet; rfl
  have heoutEq : bandEoutMaskDet G cr.ring.eMask_g (markListMask G.n (rc 0).Zl)
      (orMasks G.m (rc 0).rectEMask (rc 1).rectEMask) = out.eoutMask := by
    dsimp only [out, lhOutD, G, cr, rc]
    unfold letterHandleOutDet; rfl
  rw [hvoutEq, heoutEq]
  -- Collapse the 4 dead scratch arrays into one `Assn.block (pPortsMaskV + G.n) (G.n + 3 * G.m)`.
  have hdeadBlk :
      Assn.list pRectVV (orMasks G.n (rc 0).rectVMask (rc 1).rectVMask) *
      Assn.list pRectEV (orMasks G.m (rc 0).rectEMask (rc 1).rectEMask) *
      Assn.list pEdgeUV (graphEdgeU G) *
      Assn.list pEdgeVV (graphEdgeV G) ≤
      Assn.block (pPortsMaskV + G.n) (G.n + 3 * G.m) := by
    have hUL : (graphEdgeU G).length = G.m := by simp [graphEdgeU]
    have hVL : (graphEdgeV G).length = G.m := by simp [graphEdgeV]
    calc _ ≤ Assn.block pRectVV G.n * Assn.block pRectEV G.m *
              Assn.block pEdgeUV G.m * Assn.block pEdgeVV G.m :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.list_le_block horVL) (Assn.list_le_block horEL))
            (Assn.list_le_block hUL)) (Assn.list_le_block hVL)
      _ ≤ Assn.block pRectVV (G.n + G.m) * Assn.block pEdgeUV G.m * Assn.block pEdgeVV G.m :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (lhRunOut_block_add pRectVV G.n G.m) le_rfl) le_rfl
      _ ≤ Assn.block pRectVV (G.n + G.m + G.m) * Assn.block pEdgeVV G.m :=
          Assn.mul_le_mul_of_le (by
            have : pEdgeUV = pRectVV + (G.n + G.m) := by dsimp only [pEdgeUV, pRectEV]; wr_omega
            rw [this]; exact lhRunOut_block_add pRectVV (G.n + G.m) G.m) le_rfl
      _ ≤ Assn.block pRectVV (G.n + G.m + G.m + G.m) := by
          have : pEdgeVV = pRectVV + (G.n + G.m + G.m) := by dsimp only [pEdgeVV, pEdgeUV, pRectEV]; wr_omega
          rw [this]; exact lhRunOut_block_add pRectVV (G.n + G.m + G.m) G.m
      _ = Assn.block (pPortsMaskV + G.n) (G.n + 3 * G.m) := by
          dsimp only [pRectVV]; congr 1; wr_omega
  sep_apply hdeadBlk
  -- Re-fold input tables.
  sep_apply (show Assn.list ptIn.cylPtr idx.cylEnc * Assn.list ptIn.linkPtr idx.linkEnc *
      Assn.list ptIn.gapPtr idx.gapEnc = lhRunInputTabs idx ptIn from rfl)
  sep_apply (lhRunOut_p1_split_crop idx ptCrop).symm
  sep_apply (lhRunOut_p1_split_rect G (rc 0) pr0).symm
  sep_apply (lhRunOut_p1_split_rect G (rc 1) pr1).symm
  sep_apply (lhRunOut_p1_split_sph idx st ptSp).symm
  have hOpLe : opLenV ≤ G.n := hF.hOp_len
  have hOpLe' : (lhOutD idx st).opening.length ≤ G.n := hF.hOp_len
  dsimp only [lhRunOutOpeningCost, lcOrMasksCost, lhRunOutUnpackEdgesCost]
  sep_run

end MinorDecomp
