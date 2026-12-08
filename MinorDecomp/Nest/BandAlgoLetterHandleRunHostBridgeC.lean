/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostBridgeB
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts2
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Top-Level Bridge, Part C (`BandAlgoLetterHandleRunHostBridgeC`)

Call 4 (`lhRunHostDoPaste`) input constructor, `B`/`pcs` equalities, skeleton/paste size bounds
(`B.F ≤ 20 * S`, `totF ≤ 21 * S`, `lhRunHostPasteSpace ≤ 2100 * S`), table split
`allTabs_split_doPaste`, `Ok` proof `doPaste_ok`, and Slice 1–5 output-to-input heap transition
`doSkel_doPeels_to_doPaste`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible]
  letterHandleCropDet letterHandleRectDet letterRefineDet letterHandleSphereDet letterHandleHostDet
  lhRunHostSize lhRunHostSpace lcPeelDet lhFarCycleDet letterPasteRingDet lhRunHostB lhRunHostPcs
  lhRunHostFarA lhRunHostFarR lhRunHostNear lhRunHostCorners lhRunHostEdgeLists

@[expose] public section

/-! ## 1. Helper Bounds & Peel-Fact Projections -/

theorem LhRunHostCtx.hfarABdry (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    (lhRunHostFarA c.idx c.st).2.2.2 < (lhRunHostFarA c.idx c.st).1.F := by
  rcases hf.hFarA with ⟨_, h⟩; exact h.2.2.2.2.2.2.1

theorem LhRunHostCtx.hfarRABdry (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    (lhRunHostFarR c.idx c.st 0).2.2.2 < (lhRunHostFarR c.idx c.st 0).1.F := by
  rcases hf.hFarR 0 with ⟨_, h⟩; exact h.2.2.2.2.2.2.1

theorem LhRunHostCtx.hfarRBBdry (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    (lhRunHostFarR c.idx c.st 1).2.2.2 < (lhRunHostFarR c.idx c.st 1).1.F := by
  rcases hf.hFarR 1 with ⟨_, h⟩; exact h.2.2.2.2.2.2.1

theorem LhRunHostCtx.hfOutNear (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    (lhRunHostNear c.idx c.st).2.2.1.getD c.sp.fOut 0 < (lhRunHostNear c.idx c.st).1.F :=
  hf.hNear.2.2.2.2.2.2.2.1

theorem LhRunHostCtx.B_F_eq (c : LhRunHostCtx) :
    (lhRunHostB c.idx c.st).F = 48 + 4 * (lhRunHostEdgeLists c.idx c.st).flatten.length := by
  unfold lhRunHostB
  have h := lcRun_mkBandSkelDet_F handleBaseMap handleBaseVCls (lhRunHostCorners c.idx c.st)
    (lhRunHostEdgeLists c.idx c.st) (by simp [lhRunHostEdgeLists])
  simpa [handleBaseMap] using h

theorem LhRunHostCtx.edges_flatten_le (c : LhRunHostCtx) {w : ℕ} (hP : c.Pre w) :
    (lhRunHostEdgeLists c.idx c.st).flatten.length ≤ 4 * c.S := by
  have hok := (c.doSkel_ok hP).hSkelOk.2.2.1
  have h := lhRunHostSkelEdges_flatten_le_cap c.doSkelIn.skel.toEdgesIn hok
  rw [c.doSkelIn_edges] at h
  exact h

theorem LhRunHostCtx.B_F_bounds (c : LhRunHostCtx) {w : ℕ} (hP : c.Pre w) :
    32 ≤ (lhRunHostB c.idx c.st).F ∧ (lhRunHostB c.idx c.st).F ≤ 20 * c.S := by
  have hS12 : 12 ≤ c.S := lhRunHostSize_ge_12 hP.hFacts
  have hfl := c.edges_flatten_le hP
  have hBF := c.B_F_eq
  wr_omega

private lemma add4_le_of_le {a1 a2 a3 a4 b1 b2 b3 b4 S : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (hS : b1 + b2 + b3 + b4 ≤ S) : a1 + a2 + a3 + a4 ≤ S := by wr_omega

theorem LhRunHostCtx.peel_F_sum_le (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    (lhRunHostFarA c.idx c.st).1.F + (lhRunHostFarR c.idx c.st 0).1.F +
    (lhRunHostFarR c.idx c.st 1).1.F + (lhRunHostNear c.idx c.st).1.F ≤ c.S := by
  rcases hf.hFarA with ⟨_, hA⟩
  rcases hf.hFarR 0 with ⟨_, hR0⟩
  rcases hf.hFarR 1 with ⟨_, hR1⟩
  have hN := hf.hNear
  have hSz : c.rfA.M.F + (c.rfR 0).M.F + (c.rfR 1).M.F + c.sp.A_sph.F ≤ c.S :=
    (lhRunHostSize_bounds c.idx c.st).1
  exact add4_le_of_le hA.2.2.2.2.2.1 hR0.2.2.2.2.2.1 hR1.2.2.2.2.2.1 hN.2.2.2.2.2.2.1 hSz

theorem LhRunHostCtx.totF_le (c : LhRunHostCtx) {w : ℕ} (hP : c.Pre w) :
    lhRunPasteTotF (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st) ≤ 21 * c.S := by
  have hBF := (c.B_F_bounds hP).2
  have hPF := c.peel_F_sum_le hP.hFacts
  have htot : lhRunPasteTotF (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st) =
      (lhRunHostB c.idx c.st).F + (lhRunHostFarA c.idx c.st).1.F +
      (lhRunHostFarR c.idx c.st 0).1.F + (lhRunHostFarR c.idx c.st 1).1.F +
      (lhRunHostNear c.idx c.st).1.F := by
    unfold lhRunPasteTotF lhRunHostPcs
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    wr_omega
  wr_omega

theorem LhRunHostCtx.pasteSpace_le (c : LhRunHostCtx) {w : ℕ} (hP : c.Pre w) :
    lhRunPasteRingSpace (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st) ≤ 2100 * c.S := by
  have hS12 : 12 ≤ c.S := lhRunHostSize_ge_12 hP.hFacts
  have htot := c.totF_le hP
  have hsp : lhRunPasteRingSpace (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st) =
      4 * (7 * lhRunPasteTotF (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st) + 3) := by
    unfold lhRunPasteRingSpace lhRunHostPcs
    simp only [List.length_cons, List.length_nil]
  wr_omega

/-! ## 2. Call 4 (`lhRunHostDoPaste`) Constructor and Equalities -/

/-- Polymorphic builder for `LhHostFlagsInput` (keeps `farA..nearP` opaque to the kernel). -/
def lhRunHostMkPasteFlags (XbA XbB : List ℕ) (w4Start sa1Start sb1Start fOut : ℕ)
    (cs : List ℕ) (es : List (List ℕ))
    (farA farRA farRB nearP : NodeMap × List ℕ × List ℕ × ℕ)
    (hA : farA.2.2.2 < farA.1.F) (hRA : farRA.2.2.2 < farRA.1.F)
    (hRB : farRB.2.2.2 < farRB.1.F) (hN : nearP.2.2.1.getD fOut 0 < nearP.1.F) :
    LhHostFlagsInput where
  XbA := XbA
  XbB := XbB
  w4Start := w4Start
  sa1Start := sa1Start
  sb1Start := sb1Start
  c0 := cs.getD 0 0
  c1 := cs.getD 1 0
  c2 := cs.getD 2 0
  c4 := cs.getD 4 0
  sR1 := es.getD 8 []
  edgesFlat := es.flatten
  edgesOffs := csrListOffs es
  farA := farA.1
  capA := farA.1.F
  farA_bdry := ⟨farA.2.2.2, hA⟩
  farRA := farRA.1
  capRA := farRA.1.F
  farRA_bdry := ⟨farRA.2.2.2, hRA⟩
  farRB := farRB.1
  capRB := farRB.1.F
  farRB_bdry := ⟨farRB.2.2.2, hRB⟩
  nearM := nearP.1
  capN := nearP.1.F
  fOut_near := ⟨nearP.2.2.1.getD fOut 0, hN⟩

/-- Input record for Call 4 (`lhRunHostDoPaste`). -/
noncomputable def LhRunHostCtx.doPasteIn (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    LhRunHostDoPasteIn :=
  let S := c.S
  let pBuf := c.pBuf
  let fl := lhRunHostMkPasteFlags (c.sp.Xb 0) (c.sp.Xb 1)
    (lhStart c.sp.W4) (lhStart (c.sp.S1 0)) (lhStart (c.sp.S1 1)) c.sp.fOut
    (lhRunHostCorners c.idx c.st) (lhRunHostEdgeLists c.idx c.st)
    (lhRunHostFarA c.idx c.st) (lhRunHostFarR c.idx c.st 0)
    (lhRunHostFarR c.idx c.st 1) (lhRunHostNear c.idx c.st)
    (c.hfarABdry hf) (c.hfarRABdry hf) (c.hfarRBBdry hf) (c.hfOutNear hf)
  { sl := {
      paste := {
        flags := fl
        B := lhRunHostB c.idx c.st
        rem := 2100 * S - lhRunPasteRingSpace (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)
        pXbA := c.ptSp.pXbA, pXbB := c.ptSp.pXbB
        pFlat := pBuf + 260 * S + 47, pOffs := pBuf + 260 * S + 34
        pAT0 := pBuf + 563 * S, pAT1 := pBuf + 564 * S, pEncA := pBuf + 565 * S
        pRAT0 := pBuf + 623 * S, pRAT1 := pBuf + 624 * S, pEncRA := pBuf + 625 * S
        pRBT0 := pBuf + 683 * S, pRBT1 := pBuf + 684 * S, pEncRB := pBuf + 685 * S
        pNT0 := pBuf + 743 * S, pNT1 := pBuf + 744 * S
        pNLb := pBuf + 745 * S, pEncN := pBuf + 746 * S
        pB := pBuf, pTrack := pBuf + 770 * S, hp0 := pBuf + 781 * S
        pOutPtr := c.hp + 7, pScr := pBuf + 780 * S
      }
      hp := c.hp, S := S
    }
    spD := c.ptSp.desc c.idx c.sp
    chD := c.ptSp.chDesc c.sp
    w4Nds := c.sp.W4.nds
    sa1Nds := (c.sp.S1 0).nds
    sb1Nds := (c.sp.S1 1).nds
    corners := lhRunHostCorners c.idx c.st
    otnN := (lhRunHostNear c.idx c.st).2.2.1
    fOut := c.sp.fOut
    pSpD := c.ptSp.pDesc
    pChD := c.ptSp.pChDesc
    pW4N := c.ptSp.w4.pNds
    pSA1N := c.ptSp.sA1.pNds
    pSB1N := c.ptSp.sB1.pNds }

theorem LhRunHostCtx.doPaste_B (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    (c.doPasteIn hf).sl.paste.B = lhRunHostB c.idx c.st := rfl

theorem LhRunHostCtx.doPaste_pcs (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    (c.doPasteIn hf).sl.paste.pcs = lhRunHostPcs c.idx c.st := by
  have hfa := c.hfarABdry hf
  have hfra := c.hfarRABdry hf
  have hfrb := c.hfarRBBdry hf
  have hfn := c.hfOutNear hf
  unfold doPasteIn lhRunHostMkPasteFlags LhRunHostPasteIn.pcs lhRunHostPcs lhRunHostXFlags
  dsimp only
  simp only [hfa, hfra, hfrb, hfn, dite_true]

/-! ## 3. Table Split & `Ok` Proof for Call 4 (`lhRunHostDoPaste`) -/

/-- The 7 Stage (d) read-only tables read by Call 4 (`lhRunHostDoPaste`). -/
noncomputable def LhRunHostCtx.doPasteRoCore (c : LhRunHostCtx) : Assn :=
  Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) *
  Assn.list c.ptSp.pChDesc (c.ptSp.chDesc c.sp) *
  Assn.list c.ptSp.w4.pNds c.sp.W4.nds *
  Assn.list c.ptSp.sA1.pNds (c.sp.S1 0).nds *
  Assn.list c.ptSp.sB1.pNds (c.sp.S1 1).nds *
  Assn.list c.ptSp.pXbA (c.sp.Xb 0) *
  Assn.list c.ptSp.pXbB (c.sp.Xb 1)

private lemma mul_split_sp_paste (d cd xa m1 xb m2 w4p w4n sa1p sa1n m3 sb1p sb1n m4 t : Assn) :
    d * cd * xa * m1 * xb * m2 * (w4p * w4n) * (sa1p * sa1n) * m3 * (sb1p * sb1n) * m4 * t =
    (d * cd * w4n * sa1n * sb1n * xa * xb) * (m1 * m2 * w4p * sa1p * m3 * sb1p * m4 * t) := by
  ac_rfl

private lemma mul_pull_last (a b c d e f : Assn) :
    a * b * c * d * (e * f) = e * (a * b * c * d * f) := by ac_rfl

/-- Split `c.allTabs` into `c.doPasteRoCore` and an opaque framed remainder. -/
theorem LhRunHostCtx.allTabs_split_doPaste (c : LhRunHostCtx) :
    ∃ R : Assn, c.allTabs = c.doPasteRoCore * R := by
  let m1 : Assn := Assn.list c.ptSp.pYbA (c.sp.Yb 0) * Assn.list c.ptSp.pLamA (c.sp.Λ 0)
  let m2 : Assn :=
    Assn.list c.ptSp.pYbB (c.sp.Yb 1) * Assn.list c.ptSp.pLamB (c.sp.Λ 1) *
    Assn.list c.ptSp.pOmC c.sp.Ωc *
    Assn.list c.ptSp.pInG1 c.sp.inG1 * Assn.list c.ptSp.pInG2 c.sp.inG2 *
    Assn.list c.ptSp.pInG3 c.sp.inG3 * Assn.list c.ptSp.pInG4 c.sp.inG4 *
    lhRunChordTabs c.sp.W1 c.ptSp.w1 * lhRunChordTabs c.sp.W2 c.ptSp.w2 *
    lhRunChordTabs c.sp.W3 c.ptSp.w3
  let spTail : Assn :=
    let sps := c.sp.sphCells.map Cell.ports
    let svs := c.sp.sphCells.map Cell.verts
    let ses := c.sp.sphCells.map Cell.edges
    let dvs := c.sp.D.map Cycle.verts
    let des := c.sp.D.map Cycle.edges
    Assn.list c.ptSp.pSphT0 (mapT0Table c.sp.A_sph.toMap) *
    Assn.list c.ptSp.pSphT1 (mapT1Table c.sp.A_sph.toMap) *
    Assn.list c.ptSp.pSphT2 (mapT2Table c.sp.A_sph.toMap) *
    Assn.list c.ptSp.pSphLb (nodeMapLabEnc c.sp.A_sph) *
    Assn.list c.ptSp.pSphLabTab (nodeMapLabTable c.sp.A_sph) *
    Assn.list c.ptSp.pSphIsNode (lcNodeMaskDet c.sp.A_sph c.idx.S.graph.n) *
    Assn.list c.ptSp.pSCFace (c.sp.sphCells.map Cell.face) *
    Assn.list c.ptSp.pSCNp (c.sp.sphCells.map fun cl => cl.ports.length) *
    Assn.list c.ptSp.pSCPF sps.flatten * Assn.list c.ptSp.pSCPO (csrListOffs sps) *
    Assn.list c.ptSp.pSCVF svs.flatten * Assn.list c.ptSp.pSCVO (csrListOffs svs) *
    Assn.list c.ptSp.pSCEF ses.flatten * Assn.list c.ptSp.pSCEO (csrListOffs ses) *
    Assn.list c.ptSp.pSCFA c.sp.sphFaceAs * Assn.list c.ptSp.pSCFB c.sp.sphFaceBs *
    Assn.list c.ptSp.pSCCh (lhRunSphChordTab c.cr c.rc c.rfA c.rfR c.sp) *
    Assn.list c.ptSp.pSphEdgeCell (lcEdgeCellTabDet c.sp.sphCells c.idx.S.graph.m) *
    Assn.list c.ptSp.pDVFlat dvs.flatten * Assn.list c.ptSp.pDVOffs (csrListOffs dvs) *
    Assn.list c.ptSp.pDEFlat des.flatten * Assn.list c.ptSp.pDEOffs (csrListOffs des) *
    Assn.list c.ptSp.pGamFlat c.sp.lv.Γ.flatten * Assn.list c.ptSp.pGamOffs (csrListOffs c.sp.lv.Γ) *
    Assn.list c.ptSp.pInV c.sp.lv.insideV.flatten * Assn.list c.ptSp.pInE c.sp.lv.insideE.flatten *
    Assn.list c.ptSp.pCoreE c.sp.lv.coreE.flatten * Assn.list c.ptSp.pCoreVTop c.sp.lv.coreVTop *
    Assn.list c.ptSp.pCoreETop c.sp.lv.coreETop *
    Assn.list c.ptSp.pGamTop (c.sp.lv.Γ.getD (3 * c.idx.n + 1) []) *
    Assn.list c.ptSp.pDTopV (c.sp.D.getD (3 * c.idx.n + 1) ⟨[], []⟩).verts
  have hHead : lhRunSphereTabs c.idx c.cr c.rc c.rfA c.rfR c.ptSp =
      Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) *
      Assn.list c.ptSp.pChDesc (c.ptSp.chDesc c.sp) *
      Assn.list c.ptSp.pXbA (c.sp.Xb 0) * m1 *
      Assn.list c.ptSp.pXbB (c.sp.Xb 1) * m2 *
      lhRunChordTabs c.sp.W4 c.ptSp.w4 *
      lhRunChordTabs (c.sp.S1 0) c.ptSp.sA1 * lhRunChordTabs (c.sp.S2 0) c.ptSp.sA2 *
      lhRunChordTabs (c.sp.S1 1) c.ptSp.sB1 * lhRunChordTabs (c.sp.S2 1) c.ptSp.sB2 * spTail := by
    unfold lhRunSphereTabs; dsimp only [m1, m2, spTail]; simp only [← mul_assoc]
  have hSp : ∃ R, lhRunSphereTabs c.idx c.cr c.rc c.rfA c.rfR c.ptSp = c.doPasteRoCore * R := by
    refine ⟨m1 * m2 *
      Assn.list c.ptSp.w4.pPhi c.sp.W4.Φ *
      Assn.list c.ptSp.sA1.pPhi (c.sp.S1 0).Φ *
      lhRunChordTabs (c.sp.S2 0) c.ptSp.sA2 *
      Assn.list c.ptSp.sB1.pPhi (c.sp.S1 1).Φ *
      lhRunChordTabs (c.sp.S2 1) c.ptSp.sB2 * spTail, ?_⟩
    rw [hHead]; unfold doPasteRoCore
    exact mul_split_sp_paste _ _ _ m1 _ m2 _ _ _ _ (lhRunChordTabs (c.sp.S2 0) c.ptSp.sA2) _ _
      (lhRunChordTabs (c.sp.S2 1) c.ptSp.sB2) spTail
  rcases hSp with ⟨Rsp, hRsp⟩
  refine ⟨lhRunCropTabs c.idx c.ptCrop * lhRunRectTabs c.idx.S.graph (c.rc 0) c.pr0 *
    lhRunRectTabs c.idx.S.graph (c.rc 1) c.pr1 * lhRunRefineTabs c.idx c.cr c.rc c.ptRef * Rsp, ?_⟩
  unfold allTabs
  rw [hRsp]
  exact mul_pull_last _ _ _ _ _ _

private lemma csrListOffs_slice8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : List ℕ) :
    let es := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
    let offs := csrListOffs es
    offs.length = 13 ∧
    (es.flatten.drop (offs.getD 8 0)).take (offs.getD 9 0 - offs.getD 8 0) = a8 ∧
    offs.getD 8 0 ≤ offs.getD 9 0 ∧
    offs.getD 9 0 ≤ es.flatten.length := by
  dsimp only
  have hlen : (csrListOffs [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]).length = 13 := by
    simp [csrListOffs]
  have h8 : (csrListOffs [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]).getD 8 0 =
      a0.length + a1.length + a2.length + a3.length +
      a4.length + a5.length + a6.length + a7.length := by
    simp [csrListOffs, List.take_succ_cons, List.sum_cons, Nat.add_assoc]
  have h9 : (csrListOffs [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]).getD 9 0 =
      a0.length + a1.length + a2.length + a3.length +
      a4.length + a5.length + a6.length + a7.length + a8.length := by
    simp [csrListOffs, List.take_succ_cons, List.sum_cons, Nat.add_assoc]
  have hflat : [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11].flatten =
      (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7) ++ (a8 ++ (a9 ++ a10 ++ a11)) := by
    simp [List.append_assoc]
  have hpref : (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7).length =
      a0.length + a1.length + a2.length + a3.length +
      a4.length + a5.length + a6.length + a7.length := by
    simp [List.length_append, Nat.add_assoc]
  refine ⟨hlen, ?_, ?_, ?_⟩
  · rw [h8, h9, hflat, ← hpref, List.drop_left, Nat.add_sub_cancel_left, List.take_left]
  · rw [h8, h9]; wr_omega
  · rw [h9, hflat, List.length_append, hpref, List.length_append]; wr_omega

private lemma csrListOffs_slice8_len12 (es : List (List ℕ)) (hlen : es.length = 12) :
    let offs := csrListOffs es
    offs.length = 13 ∧
    (es.flatten.drop (offs.getD 8 0)).take (offs.getD 9 0 - offs.getD 8 0) = es.getD 8 [] ∧
    offs.getD 8 0 ≤ offs.getD 9 0 ∧
    offs.getD 9 0 ≤ es.flatten.length := by
  match es, hlen with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11], _ =>
    exact csrListOffs_slice8 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11

private lemma doPaste_arith (hp S w fl BF fA fRA fRB fN totF otnNL : ℕ)
    (hS : 12 ≤ S) (hfl : fl ≤ 4 * S) (hBF : BF ≤ 20 * S)
    (hfS : fA + fRA + fRB + fN ≤ S) (htot : totF ≤ 21 * S) (hotn : otnNL ≤ S)
    (hh : hp + (16 + 3203 * S) < 2 ^ w) :
    let pBuf := hp + 16
    4 + fA + fRA + fRB + fN ≤ 10 * S ∧
    pBuf + 260 * S + 47 + fl < 2 ^ w ∧
    pBuf + 260 * S + 34 + 13 < 2 ^ w ∧
    pBuf + 563 * S + fA < 2 ^ w ∧ pBuf + 564 * S + fA < 2 ^ w ∧
    pBuf + 565 * S + 1 + 4 * fA < 2 ^ w ∧
    pBuf + 623 * S + fRA < 2 ^ w ∧ pBuf + 624 * S + fRA < 2 ^ w ∧
    pBuf + 625 * S + 1 + 4 * fRA < 2 ^ w ∧
    pBuf + 683 * S + fRB < 2 ^ w ∧ pBuf + 684 * S + fRB < 2 ^ w ∧
    pBuf + 685 * S + 1 + 4 * fRB < 2 ^ w ∧
    pBuf + 743 * S + fN < 2 ^ w ∧ pBuf + 744 * S + fN < 2 ^ w ∧
    pBuf + 745 * S + fN < 2 ^ w ∧ pBuf + 746 * S + 1 + 4 * fN < 2 ^ w ∧
    pBuf + 1 + 4 * BF < 2 ^ w ∧
    pBuf + 770 * S + (4 + fA + fRA + fRB + fN) < 2 ^ w ∧
    pBuf + 781 * S + 2100 * S < 2 ^ w ∧
    hp + 7 + 1 < 2 ^ w ∧
    pBuf + 780 * S + 12 < 2 ^ w ∧
    2 * totF + 2 < 2 ^ w ∧
    32 < 2 ^ w ∧
    pBuf + 2881 * S < 2 ^ w ∧
    pBuf + 742 * S + otnNL < 2 ^ w := by
  dsimp only
  wr_omega

theorem LhRunHostCtx.doPaste_ok (c : LhRunHostCtx) {w : ℕ} (hP : c.Pre w) :
    (c.doPasteIn hP.hFacts).Ok w := by
  have hf := hP.hFacts
  have hS12 : 12 ≤ c.S := lhRunHostSize_ge_12 hf
  have hHeap : c.hp + (16 + 3203 * c.S) < 2 ^ w := by
    have := hP.hHeap; unfold lhRunHostSpace at this; exact this
  have hCrop := hP.hCrop; have hSp := hP.hSp
  dsimp only [LhRunCropPtrs.Fits] at hCrop
  dsimp only [LhRunSpherePtrs.Fits, LhRunChordPtrs.Fits] at hSp
  have hGnW : c.idx.S.graph.n < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSpS := lhRunHost_spDesc_slots c.ptSp c.idx c.sp
  have hChA := lhRunHost_chDesc_slotsA c.ptSp c.sp
  have hChB := lhRunHost_chDesc_slotsB c.ptSp c.sp
  have hL := hf.hLists
  have hN := hf.hNear
  have hPt := hf.hPaste
  have hSt := hf.hStarts
  have hfl := c.edges_flatten_le hP
  have hBF := c.B_F_bounds hP
  have hPF := c.peel_F_sum_le hf
  have htot := c.totF_le hP
  have hspLe := c.pasteSpace_le hP
  have hpcsEq := c.doPaste_pcs hf
  have hOtnL : (lhRunHostNear c.idx c.st).2.2.1.length = c.sp.A_sph.F := hN.2.2.2.2.2.2.2.2.2.2.1
  have hOtnS : (lhRunHostNear c.idx c.st).2.2.1.length ≤ c.S := by
    have hSz1 := (lhRunHostSize_bounds c.idx c.st).1
    dsimp only at hSz1
    rw [hOtnL]
    exact le_trans (Nat.le_add_left _ _) hSz1
  have hAr := doPaste_arith c.hp c.S w (lhRunHostEdgeLists c.idx c.st).flatten.length
    (lhRunHostB c.idx c.st).F (lhRunHostFarA c.idx c.st).1.F (lhRunHostFarR c.idx c.st 0).1.F
    (lhRunHostFarR c.idx c.st 1).1.F (lhRunHostNear c.idx c.st).1.F
    (lhRunPasteTotF (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st))
    (lhRunHostNear c.idx c.st).2.2.1.length
    hS12 hfl hBF.2 hPF htot hOtnS hHeap
  have hEsLen : (lhRunHostEdgeLists c.idx c.st).length = 12 := by
    unfold lhRunHostEdgeLists; rfl
  have hSlice8 := csrListOffs_slice8_len12 (lhRunHostEdgeLists c.idx c.st) hEsLen
  have hCorLen : (lhRunHostCorners c.idx c.st).length = 8 := by
    unfold lhRunHostCorners; simp [lhHostCorners]
  have hCorLt : ∀ i < 8, (lhRunHostCorners c.idx c.st).getD i 0 < c.idx.S.graph.n := by
    intro i hi
    have hlt : i < (lhRunHostCorners c.idx c.st).length := by wr_omega
    rw [List.getD_eq_getElem _ _ hlt]
    exact hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
      (List.getElem_mem hlt)
  have hNextLt : (((lhRunHostEdgeLists c.idx c.st).getD 8 [] ++
      [(lhRunHostCorners c.idx c.st).getD 4 0]).headD 0) + 1 < 2 ^ w := by
    cases hs : (lhRunHostEdgeLists c.idx c.st).getD 8 [] with
    | nil =>
      simp only [List.nil_append, List.headD_cons]
      exact Nat.lt_of_le_of_lt (hCorLt 4 (by decide)) hGnW
    | cons a as =>
      simp only [List.cons_append, List.headD_cons]
      have ha : a ∈ (lhRunHostEdgeLists c.idx c.st).flatten := by
        rw [List.mem_flatten]
        refine ⟨(lhRunHostEdgeLists c.idx c.st).getD 8 [], ?_, by rw [hs]; exact List.mem_cons_self⟩
        have h8lt : 8 < (lhRunHostEdgeLists c.idx c.st).length := by wr_omega
        rw [List.getD_eq_getElem _ _ h8lt]
        exact List.getElem_mem h8lt
      exact Nat.lt_of_le_of_lt
        (hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a ha)
        hGnW
  have hSpaceEq : lhRunHostPasteSpace (c.doPasteIn hf).sl.paste +
      (c.doPasteIn hf).sl.paste.rem = 2100 * c.S := by
    unfold lhRunHostPasteSpace
    rw [c.doPaste_B hf, hpcsEq]
    exact Nat.add_sub_of_le hspLe
  have hPasteOk : (c.doPasteIn hf).sl.paste.Ok w := by
    unfold LhRunHostPasteIn.Ok
    dsimp only
    rw [c.doPaste_B hf, hpcsEq]
    dsimp only [doPasteIn, lhRunHostMkPasteFlags]
    refine ⟨hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hSlice8.1, hSlice8.2.1, hSlice8.2.2.1, hSlice8.2.2.2,
      le_rfl, le_rfl, le_rfl, le_rfl, hPt.1, hBF.1,
      hSp.2.2.1, hSp.2.2.2.2.2.1,
      hAr.2.1, hAr.2.2.1,
      hAr.2.2.2.1, hAr.2.2.2.2.1, hAr.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.1, hAr.2.2.2.2.2.2.2.1, hAr.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.1, hAr.2.2.2.2.2.2.2.2.2.2.1, hAr.2.2.2.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.1, hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [Nat.add_assoc]
         change c.pBuf + 781 * c.S +
           (lhRunHostPasteSpace (c.doPasteIn hf).sl.paste + (c.doPasteIn hf).sl.paste.rem) < 2 ^ w
         rw [hSpaceEq]
         exact hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      Nat.lt_trans hSt.1 hGnW, Nat.lt_trans hSt.2.1 hGnW, Nat.lt_trans hSt.2.2 hGnW,
      Nat.lt_trans (hCorLt 0 (by decide)) hGnW,
      Nat.lt_of_le_of_lt (hCorLt 1 (by decide)) hGnW,
      Nat.lt_trans (hCorLt 2 (by decide)) hGnW,
      Nat.lt_of_le_of_lt (hCorLt 4 (by decide)) hGnW,
      hNextLt, hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hSlOk : (c.doPasteIn hf).sl.Ok w := {
    hS12 := hS12
    hPasteOk := hPasteOk
    hTrackLe := hAr.1
    hSpaceEq := hSpaceEq
    hpFlat := rfl, hpOffs := rfl
    hpAT0 := rfl, hpAT1 := rfl, hpEncA := rfl
    hpRAT0 := rfl, hpRAT1 := rfl, hpEncRA := rfl
    hpRBT0 := rfl, hpRBT1 := rfl, hpEncRB := rfl
    hpNT0 := rfl, hpNT1 := rfl, hpNLb := rfl, hpEncN := rfl
    hpB := rfl, hpTrack := rfl, hp0 := rfl, hpOutPtr := rfl, hpScr := rfl
    hSliceW := hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  }
  exact {
    hSlOk := hSlOk
    hSpDL := by dsimp only [doPasteIn]; rw [hSpS.1]; decide
    hSp0 := hSpS.2.1
    hSp3 := hSpS.2.2.2.2.1
    hSp14 := hSpS.2.2.2.2.2.2.2.2.2.2.1
    hSp23 := hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSp24 := hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSp27 := hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hChDL := by dsimp only [doPasteIn]; rw [hChA.1]; decide
    hCh23 := hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hCh29 := hChB.2.2.2.2.2.1
    hCh41 := hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hW4Pos := hL.2.2.2.1
    hW40 := rfl
    hSA1Pos := hL.2.2.2.2.1
    hSA10 := rfl
    hSB1Pos := hL.2.2.2.2.2.2.1
    hSB10 := rfl
    hCorL := by dsimp only [doPasteIn]; rw [hCorLen]; decide
    hCor0 := rfl, hCor1 := rfl, hCor2 := rfl, hCor4 := rfl
    hfOutB := by dsimp only [doPasteIn]; rw [hOtnL]; exact hN.1
    hOtnN := rfl
    hpSpDW := by dsimp only [doPasteIn]; rw [hSpS.1]; exact hSp.1
    hpChDW := by dsimp only [doPasteIn]; rw [hChA.1]; exact hSp.2.1
    hpW4W := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
    hpSA1W := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
    hpSB1W := hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
    hOtnNW := hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  }

/-! ## 4. Slice 1–5 Heap Transition (`doSkel` + `doPeels` → `doPaste`) -/

/-- The 8 peeled output tables kept alive across Call 4 (`lhRunHostDoPaste`) for Call 5
(`lhRunHostDoEmit`): `bdryN` at `hp + 6`, `sideA/otnA`, `sideRA/otnRA`, `sideRB/otnRB`, and
`sideN`. (`otnN` is inside `doPaste.headRo` and returned intact by Call 4.) -/
noncomputable def LhRunHostCtx.peelEmitKeep (c : LhRunHostCtx) : Assn :=
  let farA := lhRunHostFarA c.idx c.st
  let farRA := lhRunHostFarR c.idx c.st 0
  let farRB := lhRunHostFarR c.idx c.st 1
  let nearP := lhRunHostNear c.idx c.st
  let pBuf := c.pBuf
  let S := c.S
  Assn.list (c.hp + 6) [nearP.2.2.2] *
  Assn.list (pBuf + 560 * S) farA.2.1 * Assn.list (pBuf + 562 * S) farA.2.2.1 *
  Assn.list (pBuf + 620 * S) farRA.2.1 * Assn.list (pBuf + 622 * S) farRA.2.2.1 *
  Assn.list (pBuf + 680 * S) farRB.2.1 * Assn.list (pBuf + 682 * S) farRB.2.2.1 *
  Assn.list (pBuf + 740 * S) nearP.2.1

private lemma buf_add (p S a b c : ℕ) (h : a + b = c) : p + a * S + b * S = p + c * S := by
  rw [← h, Nat.add_assoc, ← Nat.add_mul]

private lemma list_cons3 (a x y z : ℕ) :
    Assn.list a [x] * Assn.list (a + 1) [y] * Assn.list (a + 2) [z] =
      Assn.list a [x, y, z] := by
  simp only [Assn.list, mul_one, mul_assoc]

private lemma list_cons4 (a x y z u : ℕ) :
    Assn.list a [x] * Assn.list (a + 1) [y] * Assn.list (a + 2) [z] * Assn.list (a + 3) [u] =
      Assn.list a [x, y, z, u] := by
  simp only [Assn.list, mul_one, mul_assoc]

private lemma peelFarSlice_outTabs_split (x : LhRunHostPeelFarSliceIn) :
    let pl := x.peel.peel
    ∃ G, Assn.NoDebt G ∧ x.outTabs =
      Assn.list x.peel.pBdry [pl.2.2.2] * Assn.list x.pFOut [pl.1.F] *
      Assn.list x.pSlice pl.2.1 * Assn.list (x.pSlice + 2 * x.S) pl.2.2.1 *
      Assn.list (x.pSlice + 3 * x.S) (tab pl.1.F pl.1.t0N) *
      Assn.list (x.pSlice + 4 * x.S) (tab pl.1.F pl.1.t1N) *
      Assn.list (x.pSlice + 5 * x.S) pl.1.encode * G := by
  refine ⟨Assn.block (x.pSlice + x.peel.M.F) (2 * x.S - x.peel.M.F) *
    Assn.block (x.pSlice + 2 * x.S + x.peel.M.F) (x.S - x.peel.M.F) *
    Assn.block (x.pSlice + 3 * x.S + x.peel.peel.1.F) (x.S - x.peel.peel.1.F) *
    Assn.block (x.pSlice + 4 * x.S + x.peel.peel.1.F) (x.S - x.peel.peel.1.F) *
    Assn.block (x.pSlice + 5 * x.S + x.peel.peel.1.encode.length)
      (5 * x.S - x.peel.peel.1.encode.length),
    by repeat first | exact Assn.noDebt_block _ _ | apply Assn.NoDebt.mul, ?_⟩
  unfold LhRunHostPeelFarSliceIn.outTabs; dsimp only; ac_rfl

private lemma doPeelN_outTabs_split (x : LhRunHostDoPeelNIn) :
    let pSlice := x.hp + 16 + 740 * x.S
    let pl := x.peel.peel
    ∃ G, Assn.NoDebt G ∧ x.outTabs =
      Assn.list (x.hp + 6) [pl.2.2.2] * Assn.list (x.hp + 13) [pl.1.F] *
      Assn.list pSlice pl.2.1 * Assn.list (pSlice + 2 * x.S) pl.2.2.1 *
      Assn.list (pSlice + 3 * x.S) (tab pl.1.F pl.1.t0N) *
      Assn.list (pSlice + 4 * x.S) (tab pl.1.F pl.1.t1N) *
      Assn.list (pSlice + 5 * x.S) (tab pl.1.F pl.1.labN) *
      Assn.list (pSlice + 6 * x.S) pl.1.encode * G := by
  let pSlice := x.hp + 16 + 740 * x.S
  let F := x.peel.A_sph.F
  let pl := x.peel.peel
  refine ⟨Assn.block (pSlice + F) (2 * x.S - F) *
    Assn.block (pSlice + 2 * x.S + F) (x.S - F) *
    Assn.block (pSlice + 3 * x.S + pl.1.F) (x.S - pl.1.F) *
    Assn.block (pSlice + 4 * x.S + pl.1.F) (x.S - pl.1.F) *
    Assn.block (pSlice + 5 * x.S + pl.1.F) (x.S - pl.1.F) *
    Assn.block (pSlice + 6 * x.S + pl.1.encode.length) (5 * x.S - pl.1.encode.length) *
    Assn.block (pSlice + 11 * x.S) (19 * x.S),
    by repeat first | exact Assn.noDebt_block _ _ | apply Assn.NoDebt.mul, ?_⟩
  unfold LhRunHostDoPeelNIn.outTabs; dsimp only [pSlice, F, pl]; ac_rfl

/-- Rewire `doPasteRoCore` + `doSkel` post-tables + `doPeels` post-tables into the exact
read-only input of `lhRunHostDoPaste`, plus `c.peelEmitKeep` and `Assn.gc` (absorbing all
intermediate Slice 1–5 trailing blocks). -/
theorem LhRunHostCtx.doSkel_doPeels_to_doPaste (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    let xS := c.doSkelIn
    let xP := c.doPeelsIn hf
    let xPa := c.doPasteIn hf
    let pBuf := c.pBuf
    let S := c.S
    let pScr := pBuf + 260 * S
    let fl := xS.skel.toEdgesIn.edges.flatten
    c.doPasteRoCore *
    (Assn.list pBuf xS.skel.B.encode *
     Assn.block (pBuf + xS.skel.B.encode.length) (260 * S - xS.skel.B.encode.length) *
     Assn.block pScr 26 *
     Assn.list (pScr + 26) (lhHostCorners xS.skel.toSkelListsIn.toListsIn) *
     Assn.list (pScr + 34) (csrListOffs xS.skel.toEdgesIn.edges) *
     Assn.list (pScr + 47) fl *
     Assn.block (pScr + 47 + fl.length) (300 * S - 47 - fl.length)) *
    (xP.doA.sl.outTabs * Assn.block (pBuf + 560 * S + 10 * S) (50 * S) *
     xP.doRA.sl.outTabs * Assn.block (pBuf + 620 * S + 10 * S) (50 * S) *
     xP.doRB.sl.outTabs * Assn.block (pBuf + 680 * S + 10 * S) (50 * S) *
     xP.doN.outTabs) ≤
    xPa.headRo * xPa.sl.paste.flagTabs * xPa.sl.paste.mapTabs *
    Assn.list (c.hp + 3)
      [xPa.sl.paste.flags.farA_bdry.1, xPa.sl.paste.flags.farRA_bdry.1,
       xPa.sl.paste.flags.farRB_bdry.1] *
    Assn.list (c.hp + 10)
      [xPa.sl.paste.flags.farA.F, xPa.sl.paste.flags.farRA.F,
       xPa.sl.paste.flags.farRB.F, xPa.sl.paste.flags.nearM.F] *
    c.peelEmitKeep * Assn.gc := by
  intro xS xP xPa pBuf S pScr fl
  have hPA := c.doPeels_peelA hf
  have hPRA := c.doPeels_peelRA hf
  have hPRB := c.doPeels_peelRB hf
  have hPN := c.doPeels_peelN hf
  have hB : xS.skel.B = lhRunHostB c.idx c.st := c.doSkelIn_B
  have hC : lhHostCorners xS.skel.toSkelListsIn.toListsIn = lhRunHostCorners c.idx c.st := by
    unfold lhRunHostCorners; exact congrArg lhHostCorners c.doSkelIn_toListsIn
  have hE : xS.skel.toEdgesIn.edges = lhRunHostEdgeLists c.idx c.st := c.doSkelIn_edges
  rcases peelFarSlice_outTabs_split xP.doA.sl with ⟨GA, hGA, hEA⟩
  rcases peelFarSlice_outTabs_split xP.doRA.sl with ⟨GRA, hGRA, hERA⟩
  rcases peelFarSlice_outTabs_split xP.doRB.sl with ⟨GRB, hGRB, hERB⟩
  rcases doPeelN_outTabs_split xP.doN with ⟨GN, hGN, hEN⟩
  rw [hB, hC, hEA, hERA, hERB, hEN]
  rw [hPA, hPRA, hPRB, hPN]
  dsimp only [pScr, fl, pBuf, S, LhRunHostCtx.pBuf]
  rw [hE]
  change _ ≤ _
  have hBdry3 :
      Assn.list (c.hp + 3) [(lhRunHostFarA c.idx c.st).2.2.2] *
      Assn.list (c.hp + 4) [(lhRunHostFarR c.idx c.st 0).2.2.2] *
      Assn.list (c.hp + 5) [(lhRunHostFarR c.idx c.st 1).2.2.2] =
      Assn.list (c.hp + 3) [(lhRunHostFarA c.idx c.st).2.2.2,
        (lhRunHostFarR c.idx c.st 0).2.2.2, (lhRunHostFarR c.idx c.st 1).2.2.2] := by
    simpa [Nat.add_assoc] using list_cons3 (c.hp + 3) (lhRunHostFarA c.idx c.st).2.2.2
      (lhRunHostFarR c.idx c.st 0).2.2.2 (lhRunHostFarR c.idx c.st 1).2.2.2
  have hF4 :
      Assn.list (c.hp + 10) [(lhRunHostFarA c.idx c.st).1.F] *
      Assn.list (c.hp + 11) [(lhRunHostFarR c.idx c.st 0).1.F] *
      Assn.list (c.hp + 12) [(lhRunHostFarR c.idx c.st 1).1.F] *
      Assn.list (c.hp + 13) [(lhRunHostNear c.idx c.st).1.F] =
      Assn.list (c.hp + 10) [(lhRunHostFarA c.idx c.st).1.F, (lhRunHostFarR c.idx c.st 0).1.F,
        (lhRunHostFarR c.idx c.st 1).1.F, (lhRunHostNear c.idx c.st).1.F] := by
    simpa [Nat.add_assoc] using list_cons4 (c.hp + 10) (lhRunHostFarA c.idx c.st).1.F
      (lhRunHostFarR c.idx c.st 0).1.F (lhRunHostFarR c.idx c.st 1).1.F
      (lhRunHostNear c.idx c.st).1.F
  have hDrop : Assn.NoDebt
      (Assn.block (c.hp + 16 + (lhRunHostB c.idx c.st).encode.length)
          (260 * c.S - (lhRunHostB c.idx c.st).encode.length) *
       Assn.block (c.hp + 16 + 260 * c.S) 26 *
       Assn.block (c.hp + 16 + 260 * c.S + 47 + (lhRunHostEdgeLists c.idx c.st).flatten.length)
          (300 * c.S - 47 - (lhRunHostEdgeLists c.idx c.st).flatten.length) *
       Assn.block (c.hp + 16 + 560 * c.S + 10 * c.S) (50 * c.S) *
       Assn.block (c.hp + 16 + 620 * c.S + 10 * c.S) (50 * c.S) *
       Assn.block (c.hp + 16 + 680 * c.S + 10 * c.S) (50 * c.S) *
       GA * GRA * GRB * GN) := by
    repeat first | exact hGA | exact hGRA | exact hGRB | exact hGN |
      exact Assn.noDebt_block _ _ | apply Assn.NoDebt.mul
  refine le_trans (le_of_eq ?_) (Assn.mul_le_mul_gc hDrop)
  unfold xPa xP doPeelsIn doPasteIn lhRunHostMkPasteFlags doPasteRoCore peelEmitKeep
    LhRunHostDoPasteIn.headRo LhRunHostPasteIn.flagTabs LhRunHostPasteIn.mapTabs
  dsimp only [LhRunHostCtx.pBuf]
  rw [buf_add (c.hp + 16) c.S 560 2 562 rfl, buf_add (c.hp + 16) c.S 560 3 563 rfl,
    buf_add (c.hp + 16) c.S 560 4 564 rfl, buf_add (c.hp + 16) c.S 560 5 565 rfl,
    buf_add (c.hp + 16) c.S 620 2 622 rfl, buf_add (c.hp + 16) c.S 620 3 623 rfl,
    buf_add (c.hp + 16) c.S 620 4 624 rfl, buf_add (c.hp + 16) c.S 620 5 625 rfl,
    buf_add (c.hp + 16) c.S 680 2 682 rfl, buf_add (c.hp + 16) c.S 680 3 683 rfl,
    buf_add (c.hp + 16) c.S 680 4 684 rfl, buf_add (c.hp + 16) c.S 680 5 685 rfl,
    buf_add (c.hp + 16) c.S 740 2 742 rfl, buf_add (c.hp + 16) c.S 740 3 743 rfl,
    buf_add (c.hp + 16) c.S 740 4 744 rfl, buf_add (c.hp + 16) c.S 740 5 745 rfl,
    buf_add (c.hp + 16) c.S 740 6 746 rfl, ← hBdry3, ← hF4]
  ac_rfl

end

end MinorDecomp
