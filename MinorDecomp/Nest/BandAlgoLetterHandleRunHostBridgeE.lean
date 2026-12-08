/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostBridgeD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Top-Level Bridge, Part E (`BandAlgoLetterHandleRunHostBridgeE`)

Table split `allTabs_split_doEmit`, Call 4 → Call 5 → `lhRunHostTabs` heap transitions
(`doPaste_to_afterPaste`, `doEmit_roTabs_eq`, `doEmit_to_hostTabs`), and the total linear
running-time bound `lhRunHost_cost_le` (`≤ lhRunHostCost idx st = 150000 * S`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible]
  letterHandleCropDet letterHandleRectDet letterRefineDet letterHandleSphereDet letterHandleHostDet
  lhRunHostSize lhRunHostSpace lhRunHostCost lcPeelDet lhFarCycleDet letterPasteRingDet
  lhRunHostB lhRunHostPcs lhRunHostFarA lhRunHostFarR lhRunHostNear
  lhRunHostCorners lhRunHostEdgeLists

@[expose] public section

/-! ## 1. Table Split for Call 5 (`lhRunHostDoEmit`) -/

private lemma list_cons2 (p a b : ℕ) :
    Assn.list p [a] * Assn.list (p + 1) [b] = Assn.list p [a, b] := by
  simp [Assn.list]

private lemma list_split4_3_1 (p a b c d : ℕ) :
    Assn.list p [a, b, c, d] = Assn.list p [a, b, c] * Assn.list (p + 3) [d] := by
  simp [Assn.list, mul_assoc]

/-- The Stage (a)–(d) read-only tables read by Call 5 (`lhRunHostDoEmit`). -/
noncomputable def LhRunHostCtx.doEmitRoCore (c : LhRunHostCtx) : Assn :=
  let ops := c.cr.ring.outerCells.map Cell.ports
  let ovs := c.cr.ring.outerCells.map Cell.verts
  let oes := c.cr.ring.outerCells.map Cell.edges
  let r0ps := (c.rc 0).rectCells.map Cell.ports
  let r0vs := (c.rc 0).rectCells.map Cell.verts
  let r0es := (c.rc 0).rectCells.map Cell.edges
  let r1ps := (c.rc 1).rectCells.map Cell.ports
  let r1vs := (c.rc 1).rectCells.map Cell.verts
  let r1es := (c.rc 1).rectCells.map Cell.edges
  let sps := c.sp.sphCells.map Cell.ports
  let svs := c.sp.sphCells.map Cell.verts
  let ses := c.sp.sphCells.map Cell.edges
  Assn.list c.ptCrop.pDesc (c.ptCrop.desc c.idx) *
  Assn.list c.ptCrop.pOCPF ops.flatten * Assn.list c.ptCrop.pOCPO (csrListOffs ops) *
  Assn.list c.ptCrop.pOCVF ovs.flatten * Assn.list c.ptCrop.pOCVO (csrListOffs ovs) *
  Assn.list c.ptCrop.pOCEF oes.flatten * Assn.list c.ptCrop.pOCEO (csrListOffs oes) *
  Assn.list c.pr0.pDesc (c.pr0.desc (c.rc 0)) *
  Assn.list c.pr0.pRCPF r0ps.flatten * Assn.list c.pr0.pRCPO (csrListOffs r0ps) *
  Assn.list c.pr0.pRCVF r0vs.flatten * Assn.list c.pr0.pRCVO (csrListOffs r0vs) *
  Assn.list c.pr0.pRCEF r0es.flatten * Assn.list c.pr0.pRCEO (csrListOffs r0es) *
  Assn.list c.pr1.pDesc (c.pr1.desc (c.rc 1)) *
  Assn.list c.pr1.pRCPF r1ps.flatten * Assn.list c.pr1.pRCPO (csrListOffs r1ps) *
  Assn.list c.pr1.pRCVF r1vs.flatten * Assn.list c.pr1.pRCVO (csrListOffs r1vs) *
  Assn.list c.pr1.pRCEF r1es.flatten * Assn.list c.pr1.pRCEO (csrListOffs r1es) *
  Assn.list c.ptRef.ann.pDesc (c.ptRef.ann.desc c.cr.ring.M_out c.cr.ring.outerCells) *
  Assn.list c.ptRef.ann.pFA c.rfA.faceAs * Assn.list c.ptRef.ann.pFB c.rfA.faceBs *
  Assn.list c.ptRef.recA.pDesc (c.ptRef.recA.desc (c.rc 0).M_rect (c.rc 0).rectCells) *
  Assn.list c.ptRef.recA.pFA (c.rfR 0).faceAs * Assn.list c.ptRef.recA.pFB (c.rfR 0).faceBs *
  Assn.list c.ptRef.recB.pDesc (c.ptRef.recB.desc (c.rc 1).M_rect (c.rc 1).rectCells) *
  Assn.list c.ptRef.recB.pFA (c.rfR 1).faceAs * Assn.list c.ptRef.recB.pFB (c.rfR 1).faceBs *
  Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) *
  Assn.list c.ptSp.pSphLb (nodeMapLabEnc c.sp.A_sph) *
  Assn.list c.ptSp.pSCPF sps.flatten * Assn.list c.ptSp.pSCPO (csrListOffs sps) *
  Assn.list c.ptSp.pSCVF svs.flatten * Assn.list c.ptSp.pSCVO (csrListOffs svs) *
  Assn.list c.ptSp.pSCEF ses.flatten * Assn.list c.ptSp.pSCEO (csrListOffs ses) *
  Assn.list c.ptSp.pSCFA c.sp.sphFaceAs *
  Assn.list c.ptSp.pGamTop (c.sp.lv.Γ.getD (3 * c.idx.n + 1) [])

private lemma mul_split_mid2 (a b m1 m2 : Assn) : a * m1 * b * m2 = (a * b) * (m1 * m2) := by ac_rfl

private lemma mul_split_sp_emit (a m1 b m2 c m3 d e : Assn) :
    a * m1 * b * m2 * c * m3 * d * e = (a * b * c * d) * (m1 * m2 * m3 * e) := by ac_rfl

private lemma mul_split7_doEmit (a1 r1 a2 r2 a3 r3 a4 r4 a5 r5 a6 r6 a7 r7 : Assn) :
    (a1 * r1) * (a2 * r2) * (a3 * r3) * ((a4 * r4) * (a5 * r5) * (a6 * r6)) * (a7 * r7) =
    (a1 * a2 * a3 * a4 * a5 * a6 * a7) * (r1 * r2 * r3 * r4 * r5 * r6 * r7) := by ac_rfl

private lemma refOne_emit_split (G : Graph) (M0 : NodeMap) (cells : List Cell)
    (pt : LhRunRefOnePtrs) :
    let rf := letterRefineDet M0 cells
    ∃ R, lhRunRefOneTabs G M0 cells pt =
      (Assn.list pt.pDesc (pt.desc M0 cells) *
      Assn.list pt.pFA rf.faceAs * Assn.list pt.pFB rf.faceBs) * R := by
  let rf := letterRefineDet M0 cells
  let m1 :=
    Assn.list pt.pT0 (mapT0Table rf.M.toMap) * Assn.list pt.pT1 (mapT1Table rf.M.toMap) *
    Assn.list pt.pT2 (mapT2Table rf.M.toMap) * Assn.list pt.pLb (nodeMapLabEnc rf.M)
  let m2 :=
    Assn.list pt.pCh (lcRefineChordTabDet M0.F rf.M cells cells.length) *
    Assn.list pt.pIsNode (lcNodeMaskDet rf.M G.n) *
    Assn.list pt.pEdgeCell (lcEdgeCellTabDet cells G.m)
  have hEq : lhRunRefOneTabs G M0 cells pt =
      Assn.list pt.pDesc (pt.desc M0 cells) * m1 *
      (Assn.list pt.pFA rf.faceAs * Assn.list pt.pFB rf.faceBs) * m2 := by
    unfold lhRunRefOneTabs; dsimp only [rf, m1, m2]; simp only [← mul_assoc]
  refine ⟨m1 * m2, ?_⟩
  rw [hEq, mul_split_mid2]; simp only [← mul_assoc]; rfl

private lemma rect_emit_split (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) :
    let ops := rc.rectCells.map Cell.ports
    let ovs := rc.rectCells.map Cell.verts
    let oes := rc.rectCells.map Cell.edges
    ∃ R, lhRunRectTabs G rc pt =
      (Assn.list pt.pDesc (pt.desc rc) *
      Assn.list pt.pRCPF ops.flatten * Assn.list pt.pRCPO (csrListOffs ops) *
      Assn.list pt.pRCVF ovs.flatten * Assn.list pt.pRCVO (csrListOffs ovs) *
      Assn.list pt.pRCEF oes.flatten * Assn.list pt.pRCEO (csrListOffs oes)) * R := by
  let rMid1 :=
    Assn.list pt.pZl rc.Zl * Assn.list pt.pZMask (markListMask G.n rc.Zl) *
    Assn.list pt.pSelAll rc.selAll * Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode *
    Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
    Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
    Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
    Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
    Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
    Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length)
  let rMid2 :=
    Assn.list pt.pRVMask rc.rectVMask * Assn.list pt.pREMask rc.rectEMask *
    Assn.list pt.pInX rc.inX * Assn.list pt.pInR rc.inR *
    Assn.list pt.pInY rc.inY * Assn.list pt.pInL rc.inL
  let rKeep :=
    Assn.list pt.pRCPF (rc.rectCells.map Cell.ports).flatten *
    Assn.list pt.pRCPO (csrListOffs (rc.rectCells.map Cell.ports)) *
    Assn.list pt.pRCVF (rc.rectCells.map Cell.verts).flatten *
    Assn.list pt.pRCVO (csrListOffs (rc.rectCells.map Cell.verts)) *
    Assn.list pt.pRCEF (rc.rectCells.map Cell.edges).flatten *
    Assn.list pt.pRCEO (csrListOffs (rc.rectCells.map Cell.edges))
  have hEq : lhRunRectTabs G rc pt =
      Assn.list pt.pDesc (pt.desc rc) * rMid1 * rKeep * rMid2 := by
    unfold lhRunRectTabs; dsimp only [rMid1, rMid2, rKeep]; simp only [← mul_assoc]
  refine ⟨rMid1 * rMid2, ?_⟩
  rw [hEq, mul_split_mid2]
  dsimp only [rKeep]; simp only [← mul_assoc]

/-- Split `c.allTabs` into `c.doEmitRoCore` and an opaque framed remainder. -/
theorem LhRunHostCtx.allTabs_split_doEmit (c : LhRunHostCtx) :
    ∃ R : Assn, c.allTabs = c.doEmitRoCore * R := by
  let aCr : Assn :=
    Assn.list c.ptCrop.pDesc (c.ptCrop.desc c.idx) *
    Assn.list c.ptCrop.pOCPF (c.cr.ring.outerCells.map Cell.ports).flatten *
    Assn.list c.ptCrop.pOCPO (csrListOffs (c.cr.ring.outerCells.map Cell.ports)) *
    Assn.list c.ptCrop.pOCVF (c.cr.ring.outerCells.map Cell.verts).flatten *
    Assn.list c.ptCrop.pOCVO (csrListOffs (c.cr.ring.outerCells.map Cell.verts)) *
    Assn.list c.ptCrop.pOCEF (c.cr.ring.outerCells.map Cell.edges).flatten *
    Assn.list c.ptCrop.pOCEO (csrListOffs (c.cr.ring.outerCells.map Cell.edges))
  have hCr : ∃ R, lhRunCropTabs c.idx c.ptCrop = aCr * R := by
    let rc := c.cr.ring
    let cMid1 :=
      Assn.list c.ptCrop.pOutT0 (mapT0Table rc.M_out.toMap) *
      Assn.list c.ptCrop.pOutT1 (mapT1Table rc.M_out.toMap) *
      Assn.list c.ptCrop.pOutT2 (mapT2Table rc.M_out.toMap) *
      Assn.list c.ptCrop.pOutLb (nodeMapLabEnc rc.M_out) *
      Assn.list c.ptCrop.pOCFace (rc.outerCells.map Cell.face) *
      Assn.list c.ptCrop.pOCNp (rc.outerCells.map fun x => x.ports.length)
    let cMid2 :=
      Assn.list c.ptCrop.pSgG rc.S_g.graph.encode *
      Assn.list c.ptCrop.pSgSites rc.S_g.sites *
      Assn.list c.ptCrop.pXSubA (c.cr.X_sub 0) * Assn.list c.ptCrop.pYSubA (c.cr.Y_sub 0) *
      Assn.list c.ptCrop.pXSubB (c.cr.X_sub 1) * Assn.list c.ptCrop.pYSubB (c.cr.Y_sub 1) *
      Assn.list c.ptCrop.pPcropA (c.cr.P_crop 0).encode *
      Assn.list c.ptCrop.pPcropB (c.cr.P_crop 1).encode *
      Assn.list c.ptCrop.pR0Verts
        ((lhRing c.idx (c.idx.c + 1)).verts.map fun v => rc.vInv.getD v 0) *
      Assn.list c.ptCrop.pMCI0 rc.mCI0 * Assn.list c.ptCrop.pKeptV rc.keptV *
      Assn.list c.ptCrop.pKeptE rc.keptE * Assn.list c.ptCrop.pOmG rc.Ω_g *
      Assn.list c.ptCrop.pOmMask rc.omMask * Assn.list c.ptCrop.pB0 rc.b0 *
      Assn.list c.ptCrop.pVMask rc.vMask_g * Assn.list c.ptCrop.pEMask rc.eMask_g
    let cKeep :=
      Assn.list c.ptCrop.pOCPF (rc.outerCells.map Cell.ports).flatten *
      Assn.list c.ptCrop.pOCPO (csrListOffs (rc.outerCells.map Cell.ports)) *
      Assn.list c.ptCrop.pOCVF (rc.outerCells.map Cell.verts).flatten *
      Assn.list c.ptCrop.pOCVO (csrListOffs (rc.outerCells.map Cell.verts)) *
      Assn.list c.ptCrop.pOCEF (rc.outerCells.map Cell.edges).flatten *
      Assn.list c.ptCrop.pOCEO (csrListOffs (rc.outerCells.map Cell.edges))
    have hEq : lhRunCropTabs c.idx c.ptCrop =
        Assn.list c.ptCrop.pDesc (c.ptCrop.desc c.idx) * cMid1 * cKeep * cMid2 := by
      unfold lhRunCropTabs; dsimp only [cMid1, cMid2, cKeep, rc]; simp only [← mul_assoc]
    refine ⟨cMid1 * cMid2, ?_⟩
    rw [hEq, mul_split_mid2]
    dsimp only [aCr, cKeep, rc]; simp only [← mul_assoc]
  rcases hCr with ⟨RCr, hCr⟩
  rcases rect_emit_split c.idx.S.graph (c.rc 0) c.pr0 with ⟨RR0, hR0⟩
  rcases rect_emit_split c.idx.S.graph (c.rc 1) c.pr1 with ⟨RR1, hR1⟩
  rcases refOne_emit_split c.idx.S.graph c.cr.ring.M_out c.cr.ring.outerCells c.ptRef.ann with ⟨RfA, hRfA⟩
  rcases refOne_emit_split c.idx.S.graph (c.rc 0).M_rect (c.rc 0).rectCells c.ptRef.recA with ⟨Rf0, hRf0⟩
  rcases refOne_emit_split c.idx.S.graph (c.rc 1).M_rect (c.rc 1).rectCells c.ptRef.recB with ⟨Rf1, hRf1⟩
  let aSp : Assn :=
    Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) *
    Assn.list c.ptSp.pSphLb (nodeMapLabEnc c.sp.A_sph) *
    Assn.list c.ptSp.pSCPF (c.sp.sphCells.map Cell.ports).flatten *
    Assn.list c.ptSp.pSCPO (csrListOffs (c.sp.sphCells.map Cell.ports)) *
    Assn.list c.ptSp.pSCVF (c.sp.sphCells.map Cell.verts).flatten *
    Assn.list c.ptSp.pSCVO (csrListOffs (c.sp.sphCells.map Cell.verts)) *
    Assn.list c.ptSp.pSCEF (c.sp.sphCells.map Cell.edges).flatten *
    Assn.list c.ptSp.pSCEO (csrListOffs (c.sp.sphCells.map Cell.edges)) *
    Assn.list c.ptSp.pSCFA c.sp.sphFaceAs *
    Assn.list c.ptSp.pGamTop (c.sp.lv.Γ.getD (3 * c.idx.n + 1) [])
  have hSp : ∃ R, lhRunSphereTabs c.idx c.cr c.rc c.rfA c.rfR c.ptSp = aSp * R := by
    let spMid1 :=
      Assn.list c.ptSp.pChDesc (c.ptSp.chDesc c.sp) *
      Assn.list c.ptSp.pXbA (c.sp.Xb 0) * Assn.list c.ptSp.pYbA (c.sp.Yb 0) *
      Assn.list c.ptSp.pLamA (c.sp.Λ 0) * Assn.list c.ptSp.pXbB (c.sp.Xb 1) *
      Assn.list c.ptSp.pYbB (c.sp.Yb 1) * Assn.list c.ptSp.pLamB (c.sp.Λ 1) *
      Assn.list c.ptSp.pOmC c.sp.Ωc *
      Assn.list c.ptSp.pInG1 c.sp.inG1 * Assn.list c.ptSp.pInG2 c.sp.inG2 *
      Assn.list c.ptSp.pInG3 c.sp.inG3 * Assn.list c.ptSp.pInG4 c.sp.inG4 *
      lhRunChordTabs c.sp.W1 c.ptSp.w1 * lhRunChordTabs c.sp.W2 c.ptSp.w2 *
      lhRunChordTabs c.sp.W3 c.ptSp.w3 * lhRunChordTabs c.sp.W4 c.ptSp.w4 *
      lhRunChordTabs (c.sp.S1 0) c.ptSp.sA1 * lhRunChordTabs (c.sp.S2 0) c.ptSp.sA2 *
      lhRunChordTabs (c.sp.S1 1) c.ptSp.sB1 * lhRunChordTabs (c.sp.S2 1) c.ptSp.sB2 *
      Assn.list c.ptSp.pSphT0 (mapT0Table c.sp.A_sph.toMap) *
      Assn.list c.ptSp.pSphT1 (mapT1Table c.sp.A_sph.toMap) *
      Assn.list c.ptSp.pSphT2 (mapT2Table c.sp.A_sph.toMap)
    let spMid2 :=
      Assn.list c.ptSp.pSphLabTab (nodeMapLabTable c.sp.A_sph) *
      Assn.list c.ptSp.pSphIsNode (lcNodeMaskDet c.sp.A_sph c.idx.S.graph.n) *
      Assn.list c.ptSp.pSCFace (c.sp.sphCells.map Cell.face) *
      Assn.list c.ptSp.pSCNp (c.sp.sphCells.map fun x => x.ports.length)
    let spKeep :=
      Assn.list c.ptSp.pSCPF (c.sp.sphCells.map Cell.ports).flatten *
      Assn.list c.ptSp.pSCPO (csrListOffs (c.sp.sphCells.map Cell.ports)) *
      Assn.list c.ptSp.pSCVF (c.sp.sphCells.map Cell.verts).flatten *
      Assn.list c.ptSp.pSCVO (csrListOffs (c.sp.sphCells.map Cell.verts)) *
      Assn.list c.ptSp.pSCEF (c.sp.sphCells.map Cell.edges).flatten *
      Assn.list c.ptSp.pSCEO (csrListOffs (c.sp.sphCells.map Cell.edges)) *
      Assn.list c.ptSp.pSCFA c.sp.sphFaceAs
    let spMid3 :=
      Assn.list c.ptSp.pSCFB c.sp.sphFaceBs *
      Assn.list c.ptSp.pSCCh (lhRunSphChordTab c.cr c.rc c.rfA c.rfR c.sp) *
      Assn.list c.ptSp.pSphEdgeCell (lcEdgeCellTabDet c.sp.sphCells c.idx.S.graph.m) *
      Assn.list c.ptSp.pDVFlat (c.sp.D.map Cycle.verts).flatten *
      Assn.list c.ptSp.pDVOffs (csrListOffs (c.sp.D.map Cycle.verts)) *
      Assn.list c.ptSp.pDEFlat (c.sp.D.map Cycle.edges).flatten *
      Assn.list c.ptSp.pDEOffs (csrListOffs (c.sp.D.map Cycle.edges)) *
      Assn.list c.ptSp.pGamFlat c.sp.lv.Γ.flatten *
      Assn.list c.ptSp.pGamOffs (csrListOffs c.sp.lv.Γ) *
      Assn.list c.ptSp.pInV c.sp.lv.insideV.flatten *
      Assn.list c.ptSp.pInE c.sp.lv.insideE.flatten *
      Assn.list c.ptSp.pCoreE c.sp.lv.coreE.flatten *
      Assn.list c.ptSp.pCoreVTop c.sp.lv.coreVTop *
      Assn.list c.ptSp.pCoreETop c.sp.lv.coreETop
    have hEq : lhRunSphereTabs c.idx c.cr c.rc c.rfA c.rfR c.ptSp =
        Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) * spMid1 *
        Assn.list c.ptSp.pSphLb (nodeMapLabEnc c.sp.A_sph) * spMid2 *
        spKeep * spMid3 *
        Assn.list c.ptSp.pGamTop (c.sp.lv.Γ.getD (3 * c.idx.n + 1) []) *
        Assn.list c.ptSp.pDTopV (c.sp.D.getD (3 * c.idx.n + 1) ⟨[], []⟩).verts := by
      unfold lhRunSphereTabs; dsimp only [spMid1, spMid2, spKeep, spMid3]; simp only [← mul_assoc]
    refine ⟨spMid1 * spMid2 * spMid3 *
      Assn.list c.ptSp.pDTopV (c.sp.D.getD (3 * c.idx.n + 1) ⟨[], []⟩).verts, ?_⟩
    rw [hEq, mul_split_sp_emit]
    dsimp only [aSp, spKeep]; simp only [← mul_assoc]
  rcases hSp with ⟨RSp, hSp⟩
  refine ⟨RCr * RR0 * RR1 * RfA * Rf0 * Rf1 * RSp, ?_⟩
  have hCore : c.doEmitRoCore =
      aCr *
      (Assn.list c.pr0.pDesc (c.pr0.desc (c.rc 0)) *
        Assn.list c.pr0.pRCPF ((c.rc 0).rectCells.map Cell.ports).flatten *
        Assn.list c.pr0.pRCPO (csrListOffs ((c.rc 0).rectCells.map Cell.ports)) *
        Assn.list c.pr0.pRCVF ((c.rc 0).rectCells.map Cell.verts).flatten *
        Assn.list c.pr0.pRCVO (csrListOffs ((c.rc 0).rectCells.map Cell.verts)) *
        Assn.list c.pr0.pRCEF ((c.rc 0).rectCells.map Cell.edges).flatten *
        Assn.list c.pr0.pRCEO (csrListOffs ((c.rc 0).rectCells.map Cell.edges))) *
      (Assn.list c.pr1.pDesc (c.pr1.desc (c.rc 1)) *
        Assn.list c.pr1.pRCPF ((c.rc 1).rectCells.map Cell.ports).flatten *
        Assn.list c.pr1.pRCPO (csrListOffs ((c.rc 1).rectCells.map Cell.ports)) *
        Assn.list c.pr1.pRCVF ((c.rc 1).rectCells.map Cell.verts).flatten *
        Assn.list c.pr1.pRCVO (csrListOffs ((c.rc 1).rectCells.map Cell.verts)) *
        Assn.list c.pr1.pRCEF ((c.rc 1).rectCells.map Cell.edges).flatten *
        Assn.list c.pr1.pRCEO (csrListOffs ((c.rc 1).rectCells.map Cell.edges))) *
      (Assn.list c.ptRef.ann.pDesc (c.ptRef.ann.desc c.cr.ring.M_out c.cr.ring.outerCells) *
        Assn.list c.ptRef.ann.pFA c.rfA.faceAs * Assn.list c.ptRef.ann.pFB c.rfA.faceBs) *
      (Assn.list c.ptRef.recA.pDesc (c.ptRef.recA.desc (c.rc 0).M_rect (c.rc 0).rectCells) *
        Assn.list c.ptRef.recA.pFA (c.rfR 0).faceAs * Assn.list c.ptRef.recA.pFB (c.rfR 0).faceBs) *
      (Assn.list c.ptRef.recB.pDesc (c.ptRef.recB.desc (c.rc 1).M_rect (c.rc 1).rectCells) *
        Assn.list c.ptRef.recB.pFA (c.rfR 1).faceAs * Assn.list c.ptRef.recB.pFB (c.rfR 1).faceBs) *
      aSp := by
    unfold LhRunHostCtx.doEmitRoCore; dsimp only [aCr, aSp]; simp only [← mul_assoc]
  rw [hCore]
  unfold LhRunHostCtx.allTabs lhRunRefineTabs
  rw [hCr, hR0, hR1, hRfA, hRf0, hRf1, hSp]
  exact mul_split7_doEmit aCr RCr _ RR0 _ RR1 _ RfA _ Rf0 _ Rf1 aSp RSp

/-! ## 2. Call 4 → Call 5 → `lhRunHostTabs` Heap Transitions -/

/-- Slice 2–6 tables carried from Calls 3–4 into Call 5 (`lhRunHostDoEmit`), excluding `junk`. -/
noncomputable def LhRunHostCtx.pasteEmitCarry (c : LhRunHostCtx) (pFinal : ℕ) : Assn :=
  let farA := lhRunHostFarA c.idx c.st
  let farRA := lhRunHostFarR c.idx c.st 0
  let farRB := lhRunHostFarR c.idx c.st 1
  let nearP := lhRunHostNear c.idx c.st
  let res := letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)
  let pTrack := c.pBuf + 770 * c.S
  Assn.list (c.hp + 6) [nearP.2.2.2, pFinal] *
  Assn.list (c.hp + 10) [farA.1.F, farRA.1.F, farRB.1.F] *
  Assn.list (c.pBuf + 560 * c.S) farA.2.1 * Assn.list (c.pBuf + 562 * c.S) farA.2.2.1 *
  Assn.list (c.pBuf + 620 * c.S) farRA.2.1 * Assn.list (c.pBuf + 622 * c.S) farRA.2.2.1 *
  Assn.list (c.pBuf + 680 * c.S) farRB.2.1 * Assn.list (c.pBuf + 682 * c.S) farRB.2.2.1 *
  Assn.list (c.pBuf + 740 * c.S) nearP.2.1 * Assn.list (c.pBuf + 742 * c.S) nearP.2.2.1 *
  Assn.list (pTrack + 4) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
  Assn.list (pTrack + 4 + farA.1.F) ((List.range farRA.1.F).map (res.2.2.getD 1 id)) *
  Assn.list (pTrack + 4 + farA.1.F + farRA.1.F) ((List.range farRB.1.F).map (res.2.2.getD 2 id)) *
  Assn.list (pTrack + 4 + farA.1.F + farRA.1.F + farRB.1.F)
    ((List.range nearP.1.F).map (res.2.2.getD 3 id)) *
  Assn.list pFinal res.1.encode

/-- Rewire Call 4 (`lhRunHostDoPaste`) postcondition + `c.peelEmitKeep` (excluding `junk`) into
`c.doPasteRoCore * c.pasteEmitCarry pFinal * Assn.gc`. -/
theorem LhRunHostCtx.doPaste_to_afterPaste (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st)
    (pFinal ret : ℕ) :
    let xPa := c.doPasteIn hf
    let f := xPa.sl.paste.flags
    let res := letterPasteRingDet xPa.sl.paste.B xPa.sl.paste.pcs
    let pTrack := c.pBuf + 770 * c.S
    xPa.headRo * xPa.sl.paste.flagTabs * xPa.sl.paste.mapTabs *
    Assn.list (c.hp + 3) [f.farA_bdry.1, f.farRA_bdry.1, f.farRB_bdry.1] *
    Assn.list (c.hp + 10) [f.farA.F, f.farRA.F, f.farRB.F, f.nearM.F] *
    Assn.list (c.hp + 7) [pFinal] *
    Assn.block pTrack 4 *
    Assn.list (pTrack + 4) ((List.range f.farA.F).map (res.2.2.getD 0 id)) *
    Assn.list (pTrack + 4 + f.farA.F) ((List.range f.farRA.F).map (res.2.2.getD 1 id)) *
    Assn.list (pTrack + 4 + f.farA.F + f.farRA.F)
      ((List.range f.farRB.F).map (res.2.2.getD 2 id)) *
    Assn.list (pTrack + 4 + f.farA.F + f.farRA.F + f.farRB.F)
      ((List.range f.nearM.F).map (res.2.2.getD 3 id)) *
    Assn.block (pTrack + xPa.sl.paste.trackLen) (10 * c.S - xPa.sl.paste.trackLen) *
    Assn.block (c.pBuf + 780 * c.S) c.S *
    Assn.list pFinal res.1.encode *
    Assn.free ret (c.pBuf + 781 * c.S + 2100 * c.S - ret) *
    c.peelEmitKeep ≤
    c.doPasteRoCore * c.pasteEmitCarry pFinal * Assn.gc := by
  intro xPa f res pTrack
  wr_set tLen := xPa.sl.paste.trackLen
  have hB : xPa.sl.paste.B = lhRunHostB c.idx c.st := c.doPaste_B hf
  have hPcs : xPa.sl.paste.pcs = lhRunHostPcs c.idx c.st := c.doPaste_pcs hf
  have hRes : res = letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st) := by
    dsimp only [res]; rw [hB, hPcs]
  rw [hRes]
  let headKeep : Assn :=
    Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) *
    Assn.list c.ptSp.pChDesc (c.ptSp.chDesc c.sp) *
    Assn.list c.ptSp.w4.pNds c.sp.W4.nds *
    Assn.list c.ptSp.sA1.pNds (c.sp.S1 0).nds *
    Assn.list c.ptSp.sB1.pNds (c.sp.S1 1).nds
  let otnNTab : Assn := Assn.list (c.hp + 16 + 742 * c.S) (lhRunHostNear c.idx c.st).2.2.1
  let headDrop : Assn := Assn.list (c.hp + 16 + 260 * c.S + 26) (lhRunHostCorners c.idx c.st)
  have hHeadEq : xPa.headRo = headKeep * headDrop * otnNTab := by
    unfold xPa doPasteIn LhRunHostDoPasteIn.headRo; dsimp only [headKeep, headDrop, otnNTab]
  let xbKeep : Assn := Assn.list c.ptSp.pXbA (c.sp.Xb 0) * Assn.list c.ptSp.pXbB (c.sp.Xb 1)
  let flagDrop : Assn :=
    Assn.list (c.hp + 16 + 260 * c.S + 47) (lhRunHostEdgeLists c.idx c.st).flatten *
    Assn.list (c.hp + 16 + 260 * c.S + 34) (csrListOffs (lhRunHostEdgeLists c.idx c.st)) *
    Assn.list (c.hp + 16 + 563 * c.S)
      (tab (lhRunHostFarA c.idx c.st).1.F (lhRunHostFarA c.idx c.st).1.t0N) *
    Assn.list (c.hp + 16 + 564 * c.S)
      (tab (lhRunHostFarA c.idx c.st).1.F (lhRunHostFarA c.idx c.st).1.t1N) *
    Assn.list (c.hp + 16 + 623 * c.S)
      (tab (lhRunHostFarR c.idx c.st 0).1.F (lhRunHostFarR c.idx c.st 0).1.t0N) *
    Assn.list (c.hp + 16 + 624 * c.S)
      (tab (lhRunHostFarR c.idx c.st 0).1.F (lhRunHostFarR c.idx c.st 0).1.t1N) *
    Assn.list (c.hp + 16 + 683 * c.S)
      (tab (lhRunHostFarR c.idx c.st 1).1.F (lhRunHostFarR c.idx c.st 1).1.t0N) *
    Assn.list (c.hp + 16 + 684 * c.S)
      (tab (lhRunHostFarR c.idx c.st 1).1.F (lhRunHostFarR c.idx c.st 1).1.t1N) *
    Assn.list (c.hp + 16 + 743 * c.S)
      (tab (lhRunHostNear c.idx c.st).1.F (lhRunHostNear c.idx c.st).1.t0N) *
    Assn.list (c.hp + 16 + 744 * c.S)
      (tab (lhRunHostNear c.idx c.st).1.F (lhRunHostNear c.idx c.st).1.t1N) *
    Assn.list (c.hp + 16 + 745 * c.S)
      (tab (lhRunHostNear c.idx c.st).1.F (lhRunHostNear c.idx c.st).1.labN)
  have hFlagEq : xPa.sl.paste.flagTabs = xbKeep * flagDrop := by
    unfold xPa doPasteIn lhRunHostMkPasteFlags LhRunHostPasteIn.flagTabs
    dsimp only [xbKeep, flagDrop, LhRunHostCtx.pBuf]; ac_rfl
  let sidesKeep : Assn :=
    Assn.list (c.pBuf + 560 * c.S) (lhRunHostFarA c.idx c.st).2.1 *
    Assn.list (c.pBuf + 562 * c.S) (lhRunHostFarA c.idx c.st).2.2.1 *
    Assn.list (c.pBuf + 620 * c.S) (lhRunHostFarR c.idx c.st 0).2.1 *
    Assn.list (c.pBuf + 622 * c.S) (lhRunHostFarR c.idx c.st 0).2.2.1 *
    Assn.list (c.pBuf + 680 * c.S) (lhRunHostFarR c.idx c.st 1).2.1 *
    Assn.list (c.pBuf + 682 * c.S) (lhRunHostFarR c.idx c.st 1).2.2.1 *
    Assn.list (c.pBuf + 740 * c.S) (lhRunHostNear c.idx c.st).2.1
  have hPeelEq : c.peelEmitKeep =
      Assn.list (c.hp + 6) [(lhRunHostNear c.idx c.st).2.2.2] * sidesKeep := by
    unfold peelEmitKeep; dsimp only [sidesKeep]; simp only [mul_assoc]
  let mpKeep : Assn :=
    Assn.list (pTrack + 4)
      ((List.range (lhRunHostFarA c.idx c.st).1.F).map
        ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 0 id)) *
    Assn.list (pTrack + 4 + (lhRunHostFarA c.idx c.st).1.F)
      ((List.range (lhRunHostFarR c.idx c.st 0).1.F).map
        ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 1 id)) *
    Assn.list (pTrack + 4 + (lhRunHostFarA c.idx c.st).1.F + (lhRunHostFarR c.idx c.st 0).1.F)
      ((List.range (lhRunHostFarR c.idx c.st 1).1.F).map
        ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 2 id)) *
    Assn.list (pTrack + 4 + (lhRunHostFarA c.idx c.st).1.F + (lhRunHostFarR c.idx c.st 0).1.F +
        (lhRunHostFarR c.idx c.st 1).1.F)
      ((List.range (lhRunHostNear c.idx c.st).1.F).map
        ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 3 id))
  have hRoCoreEq : c.doPasteRoCore = headKeep * xbKeep := by
    unfold doPasteRoCore; dsimp only [headKeep, xbKeep]; simp only [mul_assoc]
  have hCarryEq : c.pasteEmitCarry pFinal =
      Assn.list (c.hp + 6) [(lhRunHostNear c.idx c.st).2.2.2, pFinal] *
      Assn.list (c.hp + 10) [(lhRunHostFarA c.idx c.st).1.F, (lhRunHostFarR c.idx c.st 0).1.F,
        (lhRunHostFarR c.idx c.st 1).1.F] *
      sidesKeep * otnNTab * mpKeep *
      Assn.list pFinal (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).1.encode := by
    unfold pasteEmitCarry; dsimp only [sidesKeep, otnNTab, mpKeep, pTrack, LhRunHostCtx.pBuf]
    simp only [mul_assoc]
  have hMapND : Assn.NoDebt xPa.sl.paste.mapTabs := by
    unfold LhRunHostPasteIn.mapTabs
    repeat first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul
  have hDrop : Assn.NoDebt
      (headDrop * flagDrop * xPa.sl.paste.mapTabs *
       Assn.list (c.hp + 3) [f.farA_bdry.1, f.farRA_bdry.1, f.farRB_bdry.1] *
       Assn.list (c.hp + 10 + 3) [(lhRunHostNear c.idx c.st).1.F] *
       Assn.block pTrack 4 *
       Assn.block (pTrack + tLen) (10 * c.S - tLen) *
       Assn.block (c.pBuf + 780 * c.S) c.S *
       Assn.free ret (c.pBuf + 781 * c.S + 2100 * c.S - ret)) := by
    dsimp only [headDrop, flagDrop]
    repeat first | exact hMapND | exact Assn.noDebt_list _ _ | exact Assn.noDebt_block _ _ |
      apply Assn.NoDebt.mul
  refine le_trans (le_of_eq ?_) (Assn.mul_le_mul_gc hDrop)
  have h2 : Assn.list (c.hp + 6) [(lhRunHostNear c.idx c.st).2.2.2] *
      Assn.list (c.hp + 7) [pFinal] =
      Assn.list (c.hp + 6) [(lhRunHostNear c.idx c.st).2.2.2, pFinal] := by
    have h67 : c.hp + 6 + 1 = c.hp + 7 := by wr_omega
    rw [← h67]; exact list_cons2 (c.hp + 6) (lhRunHostNear c.idx c.st).2.2.2 pFinal
  have h4 : Assn.list (c.hp + 10) [f.farA.F, f.farRA.F, f.farRB.F, f.nearM.F] =
      Assn.list (c.hp + 10) [(lhRunHostFarA c.idx c.st).1.F, (lhRunHostFarR c.idx c.st 0).1.F,
        (lhRunHostFarR c.idx c.st 1).1.F] *
      Assn.list (c.hp + 10 + 3) [(lhRunHostNear c.idx c.st).1.F] :=
    list_split4_3_1 (c.hp + 10) (lhRunHostFarA c.idx c.st).1.F
      (lhRunHostFarR c.idx c.st 0).1.F (lhRunHostFarR c.idx c.st 1).1.F
      (lhRunHostNear c.idx c.st).1.F
  have hMp0 : Assn.list (pTrack + 4)
        ((List.range f.farA.F).map
          ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 0 id)) =
      Assn.list (pTrack + 4)
        ((List.range (lhRunHostFarA c.idx c.st).1.F).map
          ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 0 id)) := rfl
  have hMp1 : Assn.list (pTrack + 4 + f.farA.F)
        ((List.range f.farRA.F).map
          ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 1 id)) =
      Assn.list (pTrack + 4 + (lhRunHostFarA c.idx c.st).1.F)
        ((List.range (lhRunHostFarR c.idx c.st 0).1.F).map
          ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 1 id)) := rfl
  have hMp2 : Assn.list (pTrack + 4 + f.farA.F + f.farRA.F)
        ((List.range f.farRB.F).map
          ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 2 id)) =
      Assn.list (pTrack + 4 + (lhRunHostFarA c.idx c.st).1.F + (lhRunHostFarR c.idx c.st 0).1.F)
        ((List.range (lhRunHostFarR c.idx c.st 1).1.F).map
          ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 2 id)) := rfl
  have hMp3 : Assn.list (pTrack + 4 + f.farA.F + f.farRA.F + f.farRB.F)
        ((List.range f.nearM.F).map
          ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 3 id)) =
      Assn.list (pTrack + 4 + (lhRunHostFarA c.idx c.st).1.F + (lhRunHostFarR c.idx c.st 0).1.F +
          (lhRunHostFarR c.idx c.st 1).1.F)
        ((List.range (lhRunHostNear c.idx c.st).1.F).map
          ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 3 id)) := rfl
  rw [hHeadEq, hFlagEq, hPeelEq, hRoCoreEq, hCarryEq, h4, ← h2, hMp0, hMp1, hMp2, hMp3]
  dsimp only [mpKeep]
  ac_rfl

/-- Exact equality assembling Call 5's `roTabs` from `c.doEmitRoCore` and `c.pasteEmitCarry`. -/
theorem LhRunHostCtx.doEmit_roTabs_eq (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st)
    (pFinal : ℕ) :
    c.doEmitRoCore * c.pasteEmitCarry pFinal = (c.doEmitIn pFinal).roTabs := by
  have hΓv : (lcFlagsFin c.sp.A_sph (c.sp.lv.Γ.getD (3 * c.idx.n + 1) [])).map Fin.val =
      c.sp.lv.Γ.getD (3 * c.idx.n + 1) [] :=
    glue_lcFlagsFin_map_val c.sp.A_sph _ hf.hNear.2.2.2.2.1
  have hLb : nodeMapLabEnc c.sp.A_sph = tab c.sp.A_sph.F c.sp.A_sph.labN := rfl
  let farA := lhRunHostFarA c.idx c.st
  let farRA := lhRunHostFarR c.idx c.st 0
  let farRB := lhRunHostFarR c.idx c.st 1
  let nearP := lhRunHostNear c.idx c.st
  let res := letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)
  let pTrack := c.pBuf + 770 * c.S
  let gA : Assn :=
    Assn.list c.ptCrop.pDesc (c.ptCrop.desc c.idx) *
    Assn.list c.ptCrop.pOCPF (c.cr.ring.outerCells.map Cell.ports).flatten *
    Assn.list c.ptCrop.pOCPO (csrListOffs (c.cr.ring.outerCells.map Cell.ports)) *
    Assn.list c.ptCrop.pOCVF (c.cr.ring.outerCells.map Cell.verts).flatten *
    Assn.list c.ptCrop.pOCVO (csrListOffs (c.cr.ring.outerCells.map Cell.verts)) *
    Assn.list c.ptCrop.pOCEF (c.cr.ring.outerCells.map Cell.edges).flatten *
    Assn.list c.ptCrop.pOCEO (csrListOffs (c.cr.ring.outerCells.map Cell.edges)) *
    Assn.list c.ptRef.ann.pDesc (c.ptRef.ann.desc c.cr.ring.M_out c.cr.ring.outerCells) *
    Assn.list c.ptRef.ann.pFA c.rfA.faceAs * Assn.list c.ptRef.ann.pFB c.rfA.faceBs
  let gRA : Assn :=
    Assn.list c.pr0.pDesc (c.pr0.desc (c.rc 0)) *
    Assn.list c.pr0.pRCPF ((c.rc 0).rectCells.map Cell.ports).flatten *
    Assn.list c.pr0.pRCPO (csrListOffs ((c.rc 0).rectCells.map Cell.ports)) *
    Assn.list c.pr0.pRCVF ((c.rc 0).rectCells.map Cell.verts).flatten *
    Assn.list c.pr0.pRCVO (csrListOffs ((c.rc 0).rectCells.map Cell.verts)) *
    Assn.list c.pr0.pRCEF ((c.rc 0).rectCells.map Cell.edges).flatten *
    Assn.list c.pr0.pRCEO (csrListOffs ((c.rc 0).rectCells.map Cell.edges)) *
    Assn.list c.ptRef.recA.pDesc (c.ptRef.recA.desc (c.rc 0).M_rect (c.rc 0).rectCells) *
    Assn.list c.ptRef.recA.pFA (c.rfR 0).faceAs * Assn.list c.ptRef.recA.pFB (c.rfR 0).faceBs
  let gRB : Assn :=
    Assn.list c.pr1.pDesc (c.pr1.desc (c.rc 1)) *
    Assn.list c.pr1.pRCPF ((c.rc 1).rectCells.map Cell.ports).flatten *
    Assn.list c.pr1.pRCPO (csrListOffs ((c.rc 1).rectCells.map Cell.ports)) *
    Assn.list c.pr1.pRCVF ((c.rc 1).rectCells.map Cell.verts).flatten *
    Assn.list c.pr1.pRCVO (csrListOffs ((c.rc 1).rectCells.map Cell.verts)) *
    Assn.list c.pr1.pRCEF ((c.rc 1).rectCells.map Cell.edges).flatten *
    Assn.list c.pr1.pRCEO (csrListOffs ((c.rc 1).rectCells.map Cell.edges)) *
    Assn.list c.ptRef.recB.pDesc (c.ptRef.recB.desc (c.rc 1).M_rect (c.rc 1).rectCells) *
    Assn.list c.ptRef.recB.pFA (c.rfR 1).faceAs * Assn.list c.ptRef.recB.pFB (c.rfR 1).faceBs
  let gN : Assn :=
    Assn.list c.ptSp.pSphLb (nodeMapLabEnc c.sp.A_sph) *
    Assn.list c.ptSp.pSCPF (c.sp.sphCells.map Cell.ports).flatten *
    Assn.list c.ptSp.pSCPO (csrListOffs (c.sp.sphCells.map Cell.ports)) *
    Assn.list c.ptSp.pSCVF (c.sp.sphCells.map Cell.verts).flatten *
    Assn.list c.ptSp.pSCVO (csrListOffs (c.sp.sphCells.map Cell.verts)) *
    Assn.list c.ptSp.pSCEF (c.sp.sphCells.map Cell.edges).flatten *
    Assn.list c.ptSp.pSCEO (csrListOffs (c.sp.sphCells.map Cell.edges)) *
    Assn.list c.ptSp.pSCFA c.sp.sphFaceAs *
    Assn.list c.ptSp.pGamTop (c.sp.lv.Γ.getD (3 * c.idx.n + 1) [])
  have hCore : c.doEmitRoCore =
      Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) * gA * gRA * gRB * gN := by
    let cA :=
      Assn.list c.ptCrop.pDesc (c.ptCrop.desc c.idx) *
      Assn.list c.ptCrop.pOCPF (c.cr.ring.outerCells.map Cell.ports).flatten *
      Assn.list c.ptCrop.pOCPO (csrListOffs (c.cr.ring.outerCells.map Cell.ports)) *
      Assn.list c.ptCrop.pOCVF (c.cr.ring.outerCells.map Cell.verts).flatten *
      Assn.list c.ptCrop.pOCVO (csrListOffs (c.cr.ring.outerCells.map Cell.verts)) *
      Assn.list c.ptCrop.pOCEF (c.cr.ring.outerCells.map Cell.edges).flatten *
      Assn.list c.ptCrop.pOCEO (csrListOffs (c.cr.ring.outerCells.map Cell.edges))
    let cRA :=
      Assn.list c.pr0.pDesc (c.pr0.desc (c.rc 0)) *
      Assn.list c.pr0.pRCPF ((c.rc 0).rectCells.map Cell.ports).flatten *
      Assn.list c.pr0.pRCPO (csrListOffs ((c.rc 0).rectCells.map Cell.ports)) *
      Assn.list c.pr0.pRCVF ((c.rc 0).rectCells.map Cell.verts).flatten *
      Assn.list c.pr0.pRCVO (csrListOffs ((c.rc 0).rectCells.map Cell.verts)) *
      Assn.list c.pr0.pRCEF ((c.rc 0).rectCells.map Cell.edges).flatten *
      Assn.list c.pr0.pRCEO (csrListOffs ((c.rc 0).rectCells.map Cell.edges))
    let cRB :=
      Assn.list c.pr1.pDesc (c.pr1.desc (c.rc 1)) *
      Assn.list c.pr1.pRCPF ((c.rc 1).rectCells.map Cell.ports).flatten *
      Assn.list c.pr1.pRCPO (csrListOffs ((c.rc 1).rectCells.map Cell.ports)) *
      Assn.list c.pr1.pRCVF ((c.rc 1).rectCells.map Cell.verts).flatten *
      Assn.list c.pr1.pRCVO (csrListOffs ((c.rc 1).rectCells.map Cell.verts)) *
      Assn.list c.pr1.pRCEF ((c.rc 1).rectCells.map Cell.edges).flatten *
      Assn.list c.pr1.pRCEO (csrListOffs ((c.rc 1).rectCells.map Cell.edges))
    let rA :=
      Assn.list c.ptRef.ann.pDesc (c.ptRef.ann.desc c.cr.ring.M_out c.cr.ring.outerCells) *
      Assn.list c.ptRef.ann.pFA c.rfA.faceAs * Assn.list c.ptRef.ann.pFB c.rfA.faceBs
    let rRA :=
      Assn.list c.ptRef.recA.pDesc (c.ptRef.recA.desc (c.rc 0).M_rect (c.rc 0).rectCells) *
      Assn.list c.ptRef.recA.pFA (c.rfR 0).faceAs * Assn.list c.ptRef.recA.pFB (c.rfR 0).faceBs
    let rRB :=
      Assn.list c.ptRef.recB.pDesc (c.ptRef.recB.desc (c.rc 1).M_rect (c.rc 1).rectCells) *
      Assn.list c.ptRef.recB.pFA (c.rfR 1).faceAs * Assn.list c.ptRef.recB.pFB (c.rfR 1).faceBs
    have h1 : c.doEmitRoCore =
        cA * cRA * cRB * rA * rRA * rRB *
        Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) * gN := by
      unfold doEmitRoCore; dsimp only [cA, cRA, cRB, rA, rRA, rRB, gN]; simp only [← mul_assoc]
    have hgA : gA = cA * rA := by dsimp only [gA, cA, rA]; simp only [← mul_assoc]
    have hgRA : gRA = cRA * rRA := by dsimp only [gRA, cRA, rRA]; simp only [← mul_assoc]
    have hgRB : gRB = cRB * rRB := by dsimp only [gRB, cRB, rRB]; simp only [← mul_assoc]
    clear_value cA cRA cRB rA rRA rRB gN
    rw [h1, hgA, hgRA, hgRB]; ac_rfl
  have hbA : (c.doEmitIn pFinal).cells.far3.bA.roTabs =
      gA * Assn.list (c.pBuf + 560 * c.S) farA.2.1 * Assn.list (c.pBuf + 562 * c.S) farA.2.2.1 *
      Assn.list (pTrack + 4) ((List.range farA.1.F).map (res.2.2.getD 0 id)) := by
    unfold doEmitIn lhRunHostMkEmitIn LhRunHostEmitOneIn.roTabs
    dsimp only [gA, farA, res, pTrack, LhRunHostCtx.pBuf]; ac_rfl
  have hbRA : (c.doEmitIn pFinal).cells.far3.bRA.roTabs =
      gRA * Assn.list (c.pBuf + 620 * c.S) farRA.2.1 * Assn.list (c.pBuf + 622 * c.S) farRA.2.2.1 *
      Assn.list (pTrack + 4 + farA.1.F) ((List.range farRA.1.F).map (res.2.2.getD 1 id)) := by
    unfold doEmitIn lhRunHostMkEmitIn LhRunHostEmitOneIn.roTabs
    dsimp only [gRA, farA, farRA, res, pTrack, LhRunHostCtx.pBuf]; ac_rfl
  have hbRB : (c.doEmitIn pFinal).cells.far3.bRB.roTabs =
      gRB * Assn.list (c.pBuf + 680 * c.S) farRB.2.1 * Assn.list (c.pBuf + 682 * c.S) farRB.2.2.1 *
      Assn.list (pTrack + 4 + farA.1.F + farRA.1.F)
        ((List.range farRB.1.F).map (res.2.2.getD 2 id)) := by
    unfold doEmitIn lhRunHostMkEmitIn LhRunHostEmitOneIn.roTabs
    dsimp only [gRB, farA, farRA, farRB, res, pTrack, LhRunHostCtx.pBuf]; ac_rfl
  have hNear : (c.doEmitIn pFinal).cells.nearD.roTabs =
      gN * Assn.list (c.pBuf + 740 * c.S) nearP.2.1 * Assn.list (c.pBuf + 742 * c.S) nearP.2.2.1 *
      Assn.list (pTrack + 4 + farA.1.F + farRA.1.F + farRB.1.F)
        ((List.range nearP.1.F).map (res.2.2.getD 3 id)) := by
    unfold doEmitIn lhRunHostMkEmitIn LhRunHostEmitNearDIn.roTabs LhRunHostEmitNearDIn.roBase
    dsimp only [gN, farA, farRA, farRB, nearP, res, pTrack, LhRunHostCtx.pBuf]
    rw [hΓv, hLb]; ac_rfl
  clear_value gA gRA gRB gN
  rw [hCore]
  unfold LhRunHostDoEmitIn.roTabs LhRunHostEmitFar3In.roTabs
  rw [hbA, hbRA, hbRB, hNear]
  unfold pasteEmitCarry
  change _ = Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) *
    Assn.list (c.hp + 6) [nearP.2.2.2, pFinal] *
    Assn.list (c.hp + 10) [((List.range farA.1.F).map (res.2.2.getD 0 id)).length,
      ((List.range farRA.1.F).map (res.2.2.getD 1 id)).length,
      ((List.range farRB.1.F).map (res.2.2.getD 2 id)).length] * _ * _ *
    Assn.list pFinal res.1.encode
  simp only [List.length_map, List.length_range]
  dsimp only [pTrack, farA, farRA, farRB, nearP, res]
  simp only [Nat.add_assoc]
  ac_rfl

/-- Rewire Call 5's postcondition + `pasteEmitCarry` + `junk` + unused `hp+14..15` into
`lhRunHostTabs c.hs c.ptHost * Assn.gc`. -/
theorem LhRunHostCtx.doEmit_to_hostTabs (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st)
    {pFinal ret : ℕ} {junk : Assn}
    (hJunk : Assn.list pFinal
        (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).1.encode * junk ≤
      Assn.block (c.pBuf + 781 * c.S) (ret - (c.pBuf + 781 * c.S))) :
    let xE := c.doEmitIn pFinal
    let pHEnc := c.pBuf + 2903 * c.S
    let hEnc := xE.hostRend.encode
    c.pasteEmitCarry pFinal * junk *
    Assn.list c.hp [hEnc.length, 0, pHEnc] *
    Assn.block (c.hp + 8) 2 *
    Assn.block (c.pBuf + 2881 * c.S) c.S *
    Assn.block (c.pBuf + 2882 * c.S) c.S *
    Assn.block (c.pBuf + 2883 * c.S) (20 * c.S) *
    Assn.list pHEnc hEnc *
    Assn.block (pHEnc + hEnc.length) (300 * c.S - hEnc.length) *
    Assn.free (c.hp + 14) 2 ≤
    lhRunHostTabs c.hs c.ptHost * Assn.gc := by
  intro xE pHEnc hEnc
  have hH : xE.hostRend = c.hs.H := c.doEmit_hostRend hf pFinal
  have hHole : c.hs.holeIdx.1 = 0 := hf.hPaste.2.2.1
  have hTabs : Assn.list c.hp [hEnc.length, 0, pHEnc] * Assn.list pHEnc hEnc =
      lhRunHostTabs c.hs c.ptHost := by
    unfold lhRunHostTabs LhRunHostPtrs.desc LhRunHostCtx.ptHost
    dsimp only [hEnc, pHEnc]
    rw [hH, hHole]
  let farA := lhRunHostFarA c.idx c.st
  let farRA := lhRunHostFarR c.idx c.st 0
  let farRB := lhRunHostFarR c.idx c.st 1
  let nearP := lhRunHostNear c.idx c.st
  let res := letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)
  let pTrack := c.pBuf + 770 * c.S
  let carryRest : Assn :=
    Assn.list (c.hp + 6) [nearP.2.2.2, pFinal] *
    Assn.list (c.hp + 10) [farA.1.F, farRA.1.F, farRB.1.F] *
    Assn.list (c.pBuf + 560 * c.S) farA.2.1 * Assn.list (c.pBuf + 562 * c.S) farA.2.2.1 *
    Assn.list (c.pBuf + 620 * c.S) farRA.2.1 * Assn.list (c.pBuf + 622 * c.S) farRA.2.2.1 *
    Assn.list (c.pBuf + 680 * c.S) farRB.2.1 * Assn.list (c.pBuf + 682 * c.S) farRB.2.2.1 *
    Assn.list (c.pBuf + 740 * c.S) nearP.2.1 * Assn.list (c.pBuf + 742 * c.S) nearP.2.2.1 *
    Assn.list (pTrack + 4) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
    Assn.list (pTrack + 4 + farA.1.F) ((List.range farRA.1.F).map (res.2.2.getD 1 id)) *
    Assn.list (pTrack + 4 + farA.1.F + farRA.1.F) ((List.range farRB.1.F).map (res.2.2.getD 2 id)) *
    Assn.list (pTrack + 4 + farA.1.F + farRA.1.F + farRB.1.F)
      ((List.range nearP.1.F).map (res.2.2.getD 3 id))
  have hCarryEq : c.pasteEmitCarry pFinal = carryRest * Assn.list pFinal res.1.encode := rfl
  let restDrop : Assn :=
    carryRest *
    Assn.block (c.hp + 8) 2 *
    Assn.block (c.pBuf + 2881 * c.S) c.S *
    Assn.block (c.pBuf + 2882 * c.S) c.S *
    Assn.block (c.pBuf + 2883 * c.S) (20 * c.S) *
    Assn.block (pHEnc + hEnc.length) (300 * c.S - hEnc.length) *
    Assn.free (c.hp + 14) 2
  have hLhsEq :
      c.pasteEmitCarry pFinal * junk *
      Assn.list c.hp [hEnc.length, 0, pHEnc] *
      Assn.block (c.hp + 8) 2 *
      Assn.block (c.pBuf + 2881 * c.S) c.S *
      Assn.block (c.pBuf + 2882 * c.S) c.S *
      Assn.block (c.pBuf + 2883 * c.S) (20 * c.S) *
      Assn.list pHEnc hEnc *
      Assn.block (pHEnc + hEnc.length) (300 * c.S - hEnc.length) *
      Assn.free (c.hp + 14) 2 =
      lhRunHostTabs c.hs c.ptHost *
      (restDrop * (Assn.list pFinal res.1.encode * junk)) := by
    rw [hCarryEq, ← hTabs]
    dsimp only [restDrop]
    ac_rfl
  rw [hLhsEq]
  have hND : Assn.NoDebt (restDrop * Assn.block (c.pBuf + 781 * c.S) (ret - (c.pBuf + 781 * c.S))) := by
    dsimp only [restDrop, carryRest]
    repeat first | exact Assn.noDebt_list _ _ | exact Assn.noDebt_block _ _ | apply Assn.NoDebt.mul
  refine le_trans ?_ (Assn.mul_le_mul_gc hND)
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hJunk)

/-! ## 3. Linear Total Cost Bound (`≤ lhRunHostCost idx st`) -/

private lemma peelMapSideCost_eq (F len : ℕ) :
    peelMapSideCost F len = 510 * F + 325 * len + 495 := by
  unfold peelMapSideCost peelMapScanCost peelMapBuildCost
    markCycleFlagsCost traceSideScanCost alignCycleBySideCost
    collectKeptFlagsCost copyPeeledTablesCost rewirePeelT1Cost
  wr_omega

private lemma ctx_size_bounds (c : LhRunHostCtx) :
    let cellFlat (cs : List Cell) : ℕ :=
      cs.length + (cs.map Cell.ports).flatten.length +
      (cs.map Cell.verts).flatten.length + (cs.map Cell.edges).flatten.length
    c.rfA.M.F + (c.rfR 0).M.F + (c.rfR 1).M.F + c.sp.A_sph.F ≤ c.S ∧
    (c.sp.Xb 0).length + (c.sp.Yb 0).length + (c.sp.Λ 0).length +
      (c.sp.Xb 1).length + (c.sp.Yb 1).length + (c.sp.Λ 1).length + c.sp.Ωc.length ≤ c.S ∧
    (c.rc 0).inX.length + (c.rc 1).inX.length + (c.rc 0).inY.length + (c.rc 1).inY.length ≤ c.S ∧
    c.sp.W1.Φ.length + c.sp.W2.Φ.length + c.sp.W3.Φ.length + c.sp.W4.Φ.length +
      (c.sp.S1 0).Φ.length + (c.sp.S2 0).Φ.length +
      (c.sp.S1 1).Φ.length + (c.sp.S2 1).Φ.length ≤ c.S ∧
    c.sp.W1.nds.length + c.sp.W2.nds.length + c.sp.W3.nds.length + c.sp.W4.nds.length +
      (c.sp.S1 0).nds.length + (c.sp.S2 0).nds.length +
      (c.sp.S1 1).nds.length + (c.sp.S2 1).nds.length ≤ c.S ∧
    cellFlat c.cr.ring.outerCells + cellFlat (c.rc 0).rectCells +
      cellFlat (c.rc 1).rectCells + cellFlat c.sp.sphCells ≤ c.S ∧
    (c.sp.lv.Γ.getD (3 * c.idx.n + 1) []).length ≤ c.S := by
  have h := lhRunHostSize_bounds c.idx c.st
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

private lemma doSkelCost_le (c : LhRunHostCtx) {w : ℕ} (hP : c.Pre w) :
    lhRunHostDoSkelCost c.doSkelIn ≤ 9000 * c.S := by
  have hS12 : 12 ≤ c.S := lhRunHostSize_ge_12 hP.hFacts
  have hSz := ctx_size_bounds c
  have hFl := c.edges_flatten_le hP
  have hEd : c.doSkelIn.skel.toEdgesIn.edges = lhRunHostEdgeLists c.idx c.st := c.doSkelIn_edges
  unfold lhRunHostDoSkelCost lhRunHostSkelCost lhRunHostSkelListsCost
    lhHostListsCost lhRunHostSkelEdgesCost lhRunHostSkelMapCost
  rw [hEd]
  change 540 * ((c.rc 0).inX.length + (c.rc 1).inX.length + (c.rc 0).inY.length +
      (c.rc 1).inY.length) + 1800 + 600 +
    (60 * ((c.rc 0).inX.length + (c.rc 1).inX.length + (c.rc 0).inY.length + (c.rc 1).inY.length) +
     1800 * ((c.sp.Xb 0).length + (c.sp.Xb 1).length + (c.sp.Yb 0).length + (c.sp.Yb 1).length) +
     160 * (c.sp.W1.nds.length + c.sp.W2.nds.length + c.sp.W3.nds.length + c.sp.W4.nds.length +
       (c.sp.S1 0).nds.length + (c.sp.S2 0).nds.length +
       (c.sp.S1 1).nds.length + (c.sp.S2 1).nds.length) + 7000) +
    (900 * (lhRunHostEdgeLists c.idx c.st).flatten.length + 17000) + 200 + 100 ≤ 9000 * c.S
  have h2 := hSz.2.1
  have h3 := hSz.2.2.1
  have h5 := hSz.2.2.2.2.1
  wr_omega

private lemma doPeelsCost_le (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    lhRunHostDoPeelsCost (c.doPeelsIn hf) ≤ 12000 * c.S := by
  have hS12 : 12 ≤ c.S := lhRunHostSize_ge_12 hf
  have hSz := ctx_size_bounds c
  rcases hf.hFarA with ⟨_, hA⟩
  rcases hf.hFarR 0 with ⟨_, hR0⟩
  rcases hf.hFarR 1 with ⟨_, hR1⟩
  have htcA := lhFarCycleDet_length_le c.rfA.M ⟨c.sp.fa, c.hfa hf⟩ c.sp.Ωc.length
    (lhRunHostFarAChs c.sp) hA.2.2.1 (fun x hx => (hA.2.2.2.1 x hx).2.2)
  have htcR0 := lhFarCycleDet_length_le (c.rfR 0).M ⟨(c.rc 0).f_rect, c.hfr0 hf⟩ (c.sp.Λ 0).length
    (lhRunHostFarRChs c.sp 0) hR0.2.2.1 (fun x hx => (hR0.2.2.2.1 x hx).2.2)
  have htcR1 := lhFarCycleDet_length_le (c.rfR 1).M ⟨(c.rc 1).f_rect, c.hfr1 hf⟩ (c.sp.Λ 1).length
    (lhRunHostFarRChs c.sp 1) hR1.2.2.1 (fun x hx => (hR1.2.2.2.1 x hx).2.2)
  have hFL_A : ((lhRunHostFarAChs c.sp).map (·.2.2)).flatten.length =
      c.sp.W1.Φ.length + c.sp.W2.Φ.length + c.sp.W3.Φ.length + c.sp.W4.Φ.length := by
    simp [lhRunHostFarAChs, Nat.add_assoc]
  have hFL_R0 : ((lhRunHostFarRChs c.sp 0).map (·.2.2)).flatten.length =
      (c.sp.S2 0).Φ.length + (c.sp.S1 0).Φ.length := by
    simp [lhRunHostFarRChs]
  have hFL_R1 : ((lhRunHostFarRChs c.sp 1).map (·.2.2)).flatten.length =
      (c.sp.S2 1).Φ.length + (c.sp.S1 1).Φ.length := by
    simp [lhRunHostFarRChs]
  have hL_A : (lhRunHostFarAChs c.sp).length = 4 := rfl
  have hL_R0 : (lhRunHostFarRChs c.sp 0).length = 2 := rfl
  have hL_R1 : (lhRunHostFarRChs c.sp 1).length = 2 := rfl
  rw [hFL_A, hL_A] at htcA
  rw [hFL_R0, hL_R0] at htcR0
  rw [hFL_R1, hL_R1] at htcR1
  unfold lhRunHostDoPeelsCost lhRunHostDoPeelACost lhRunHostDoPeelRCost lhRunHostDoPeelNCost
    lhRunHostPackCh4Cost lhRunHostPackCh2Cost lhRunHostPeelFarSliceCost
    lhRunHostPeelFarCost lhRunHostPeelNearCost lhFarCycleProcCost
    lcPeelCycleCost lcPeelNearMapCost
  dsimp only [LhRunHostCtx.doPeelsIn]
  rw [peelMapSideCost_eq, peelMapSideCost_eq, peelMapSideCost_eq, peelMapSideCost_eq]
  rw [hFL_A, hFL_R0, hFL_R1, hL_A, hL_R0, hL_R1]
  have h1 := hSz.1
  have h2 := hSz.2.1
  have h4 := hSz.2.2.2.1
  have h7 := hSz.2.2.2.2.2.2
  wr_omega

private lemma doPasteCost_le (c : LhRunHostCtx) {w : ℕ} (hP : c.Pre w) :
    lhRunHostDoPasteCost (c.doPasteIn hP.hFacts) ≤ 65000 * c.S := by
  have hf := hP.hFacts
  have hS12 : 12 ≤ c.S := lhRunHostSize_ge_12 hf
  have hSz := ctx_size_bounds c
  have hPF := c.peel_F_sum_le hf
  have htot := c.totF_le hP
  have hB := c.doPaste_B hf
  have hPcs := c.doPaste_pcs hf
  unfold lhRunHostDoPasteCost lhRunHostPasteSliceCost lhRunHostPasteCost
    lhHostFlagsCost lhRunHostInitTrackCost LhRunHostPasteIn.trackLen
  rw [hB, hPcs]
  change (650 * (c.sp.Xb 0).length + 350 * (c.sp.Xb 1).length +
      170 * (lhRunHostNear c.idx c.st).1.F + 640) +
    (35 * ((lhRunHostFarA c.idx c.st).1.F + (lhRunHostFarR c.idx c.st 0).1.F +
      (lhRunHostFarR c.idx c.st 1).1.F + (lhRunHostNear c.idx c.st).1.F) + 250) +
    4 * (700 * lhRunPasteTotF (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st) +
      120 * (4 + (lhRunHostFarA c.idx c.st).1.F + (lhRunHostFarR c.idx c.st 0).1.F +
        (lhRunHostFarR c.idx c.st 1).1.F + (lhRunHostNear c.idx c.st).1.F) + 1120) +
    400 + 300 + 300 ≤ 65000 * c.S
  have h2 := hSz.2.1
  wr_omega

private lemma doEmitCost_le (c : LhRunHostCtx) {w : ℕ} (hP : c.Pre w) (pFinal : ℕ) :
    lhRunHostDoEmitCost (c.doEmitIn pFinal) ≤ 10000 * c.S := by
  have hf := hP.hFacts
  have hS12 : 12 ≤ c.S := lhRunHostSize_ge_12 hf
  have hSz := ctx_size_bounds c
  dsimp only at hSz
  have hResF : (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).1.F ≤
      21 * c.S :=
    (letterPasteRingDet_F_le _ _).trans (c.totF_le hP)
  have hΓL : (lcFlagsFin c.sp.A_sph (c.sp.lv.Γ.getD (3 * c.idx.n + 1) [])).length =
      (c.sp.lv.Γ.getD (3 * c.idx.n + 1) []).length :=
    glue_lcFlagsFin_length c.sp.A_sph _ hf.hNear.2.2.2.2.1
  have hEnc := c.emit_rest_enc_le pFinal
  have hRestEnc : ((c.doEmitIn pFinal).cells.rest.flatMap Cell.encode).length ≤ 4 * c.S := by
    have heq : ((c.doEmitIn pFinal).cells.rest.flatMap Cell.encode).length =
        ((c.doEmitIn pFinal).cells.nearD.near.emN.flatMap Cell.encode).length +
        ((c.doEmitIn pFinal).cells.far3.bA.emitted.flatMap Cell.encode).length +
        ((c.doEmitIn pFinal).cells.far3.bRA.emitted.flatMap Cell.encode).length +
        ((c.doEmitIn pFinal).cells.far3.bRB.emitted.flatMap Cell.encode).length := by
      simp [LhRunHostEmitCellsIn.rest, LhRunHostEmitFar3In.emitted, List.flatMap_append,
        List.length_append, Nat.add_assoc]
    wr_omega
  have hHMapEnc : (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).1.encode.length =
      1 + 4 * (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).1.F :=
    nodeMap_encode_length_eq _
  unfold lhRunHostDoEmitCost lhRunHostEmitCellsCost lhRunHostEmitNearDCost
    lcRunHostEmitNearCost lcFlagLabelsCost lhRunHostEmitFar3Cost lhRunHostEmitOneCost
    lcEmitFarCellsCost lcRunHostEmitRendCost lcBuildHostRendCost
  dsimp only [LhRunHostDoEmitIn.rendIn, LcRunHostEmitNearIn.topNodes]
  rw [List.length_map]
  change (40 * (lcFlagsFin c.sp.A_sph (c.sp.lv.Γ.getD (3 * c.idx.n + 1) [])).length + 20 +
      (45 * c.sp.sphCells.length + 20) +
      (350 * c.sp.sphCells.length + 60 * ((c.sp.sphCells.map Cell.ports).flatten.length +
        (c.sp.sphCells.map Cell.verts).flatten.length +
        (c.sp.sphCells.map Cell.edges).flatten.length) + 80) + 120 + 200 +
      ((350 * c.cr.ring.outerCells.length + 60 * ((c.cr.ring.outerCells.map Cell.ports).flatten.length +
          (c.cr.ring.outerCells.map Cell.verts).flatten.length +
          (c.cr.ring.outerCells.map Cell.edges).flatten.length) + 80 + 160) +
       (350 * (c.rc 0).rectCells.length + 60 * (((c.rc 0).rectCells.map Cell.ports).flatten.length +
          ((c.rc 0).rectCells.map Cell.verts).flatten.length +
          ((c.rc 0).rectCells.map Cell.edges).flatten.length) + 80 + 160) +
       (350 * (c.rc 1).rectCells.length + 60 * (((c.rc 1).rectCells.map Cell.ports).flatten.length +
          ((c.rc 1).rectCells.map Cell.verts).flatten.length +
          ((c.rc 1).rectCells.map Cell.edges).flatten.length) + 80 + 160) + 80) + 120) +
    (60 * (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).1.encode.length +
     120 * (lcFlagsFin c.sp.A_sph (c.sp.lv.Γ.getD (3 * c.idx.n + 1) [])).length +
     60 * ((c.doEmitIn pFinal).cells.rest.flatMap Cell.encode).length + 300 + 160) + 300 ≤
    10000 * c.S
  rw [hΓL, hHMapEnc]
  have h6 := hSz.2.2.2.2.2.1
  have h7 := hSz.2.2.2.2.2.2
  wr_omega

/-- Combined linear cost of all 5 Stage (e) calls plus `lhRunHost` overhead fits in
`lhRunHostCost c.idx c.st = 150000 * c.S`. -/
theorem LhRunHostCtx.lhRunHost_cost_le (c : LhRunHostCtx) {w : ℕ} (hP : c.Pre w) (pFinal : ℕ) :
    lhRunHostReadSizeCost + lhRunHostDoSkelCost c.doSkelIn +
      lhRunHostDoPeelsCost (c.doPeelsIn hP.hFacts) +
      lhRunHostDoPasteCost (c.doPasteIn hP.hFacts) +
      lhRunHostDoEmitCost (c.doEmitIn pFinal) + 500 ≤
    lhRunHostCost c.idx c.st := by
  have hS12 : 12 ≤ c.S := lhRunHostSize_ge_12 hP.hFacts
  have h1 := doSkelCost_le c hP
  have h2 := doPeelsCost_le c hP.hFacts
  have h3 := doPasteCost_le c hP
  have h4 := doEmitCost_le c hP pFinal
  unfold lhRunHostReadSizeCost lhRunHostCost
  change _ ≤ 150000 * c.S
  wr_omega

end

end MinorDecomp
