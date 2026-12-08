/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostBridgeA
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDoPaste
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Top-Level Bridge, Part B (`BandAlgoLetterHandleRunHostBridgeB`)

Call 3 (`lhRunHostDoPeels`) input constructor, peel-equality lemmas (`farA`, `farRA`, `farRB`,
`near`), table-splitting lemma `allTabs_split_doPeels`, and `Ok` proof `doPeels_ok` for Stage (e)
(`lhRunHost`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible]
  letterHandleCropDet letterHandleRectDet letterRefineDet letterHandleSphereDet letterHandleHostDet
  lhRunHostSize lhRunHostSpace lcPeelDet lhFarCycleDet

@[expose] public section

/-! ## 1. Call 3 (`lhRunHostDoPeels`) Constructor and Peel Equalities -/

theorem LhRunHostCtx.hfa (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    c.sp.fa < c.rfA.M.F := by
  rcases hf.hFarA with ⟨h, _⟩; exact h

theorem LhRunHostCtx.hfr0 (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    (c.rc 0).f_rect < (c.rfR 0).M.F := by
  rcases hf.hFarR 0 with ⟨h, _⟩; exact h

theorem LhRunHostCtx.hfr1 (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    (c.rc 1).f_rect < (c.rfR 1).M.F := by
  rcases hf.hFarR 1 with ⟨h, _⟩; exact h

theorem LhRunHostCtx.hfOut (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    c.sp.fOut < c.sp.A_sph.F :=
  hf.hNear.1

/-- Input record for Call 3 (`lhRunHostDoPeels`). -/
noncomputable def LhRunHostCtx.doPeelsIn (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    LhRunHostDoPeelsIn :=
  let hfa : c.sp.fa < c.rfA.M.F := c.hfa hf
  let hfr0 : (c.rc 0).f_rect < (c.rfR 0).M.F := c.hfr0 hf
  let hfr1 : (c.rc 1).f_rect < (c.rfR 1).M.F := c.hfr1 hf
  let hfOut : c.sp.fOut < c.sp.A_sph.F := c.hfOut hf
  let top := 3 * c.idx.n + 1
  let pBuf := c.pBuf
  let S := c.S
  let mkFarA : LhRunHostDoPeelAIn := {
    pack := {
      chD := c.ptSp.chDesc c.sp
      i10 := c.sp.W1.i1, i20 := c.sp.W1.i2, Φ0 := c.sp.W1.Φ
      i11 := c.sp.W2.i1, i21 := c.sp.W2.i2, Φ1 := c.sp.W2.Φ
      i12 := c.sp.W3.i1, i22 := c.sp.W3.i2, Φ2 := c.sp.W3.Φ
      i13 := c.sp.W4.i1, i23 := c.sp.W4.i2, Φ3 := c.sp.W4.Φ
      cap := 2 * S
      pChD := c.ptSp.pChDesc
      pPhi0 := c.ptSp.w1.pPhi, pPhi1 := c.ptSp.w2.pPhi
      pPhi2 := c.ptSp.w3.pPhi, pPhi3 := c.ptSp.w4.pPhi
      pI1 := pBuf + 560 * S + 10 * S
      pI2 := pBuf + 560 * S + 10 * S + 4
      pPhiO := pBuf + 560 * S + 10 * S + 8
      pPhiF := pBuf + 560 * S + 10 * S + 13
    }
    sl := {
      peel := {
        M := c.rfA.M
        f := ⟨c.sp.fa, hfa⟩
        len := c.sp.Ωc.length
        chs := lhRunHostFarAChs c.sp
        capCyc := 8 * S
        pT0 := c.ptRef.ann.pT0, pT1 := c.ptRef.ann.pT1
        pT2 := c.ptRef.ann.pT2, pLab := c.ptRef.ann.pLb
        pI1 := pBuf + 560 * S + 10 * S
        pI2 := pBuf + 560 * S + 10 * S + 4
        pPhiF := pBuf + 560 * S + 10 * S + 13
        pPhiO := pBuf + 560 * S + 10 * S + 8
        pSide := pBuf + 560 * S
        pOTN := pBuf + 560 * S + 2 * S
        pNT0 := pBuf + 560 * S + 3 * S
        pNT1 := pBuf + 560 * S + 4 * S
        pBdry := c.hp + 3
        pEnc := pBuf + 560 * S + 5 * S
        pScr := pBuf + 560 * S + 20 * S
      }
      rfD := c.ptRef.ann.desc c.cr.ring.M_out c.cr.ring.outerCells
      pRfD := c.ptRef.ann.pDesc
      pSlice := pBuf + 560 * S
      pFOut := c.hp + 10
      S := S
    }
    spD := c.ptSp.desc c.idx c.sp
    pSpD := c.ptSp.pDesc
    hp := c.hp
  }
  let mkFarR (φ : Fin 2) (hfr : (c.rc φ).f_rect < (c.rfR φ).M.F)
      (pr : LhRunRectPtrs) (ptRf : LhRunRefOnePtrs) (s1 s2 : LhRunChordPtrs)
      (oLam o0 o1 pSlice pBdry pFOut : ℕ) : LhRunHostDoPeelRIn := {
    pack := {
      chD := c.ptSp.chDesc c.sp
      o0 := o0, o1 := o1
      i10 := (c.sp.S2 φ).i1, i20 := (c.sp.S2 φ).i2, Φ0 := (c.sp.S2 φ).Φ
      i11 := (c.sp.S1 φ).i1, i21 := (c.sp.S1 φ).i2, Φ1 := (c.sp.S1 φ).Φ
      cap := 2 * S
      pChD := c.ptSp.pChDesc
      pPhi0 := s2.pPhi, pPhi1 := s1.pPhi
      pI1 := pSlice + 10 * S
      pI2 := pSlice + 10 * S + 2
      pPhiO := pSlice + 10 * S + 4
      pPhiF := pSlice + 10 * S + 7
    }
    sl := {
      peel := {
        M := (c.rfR φ).M
        f := ⟨(c.rc φ).f_rect, hfr⟩
        len := (c.sp.Λ φ).length
        chs := lhRunHostFarRChs c.sp φ
        capCyc := 8 * S
        pT0 := ptRf.pT0, pT1 := ptRf.pT1, pT2 := ptRf.pT2, pLab := ptRf.pLb
        pI1 := pSlice + 10 * S
        pI2 := pSlice + 10 * S + 2
        pPhiF := pSlice + 10 * S + 7
        pPhiO := pSlice + 10 * S + 4
        pSide := pSlice
        pOTN := pSlice + 2 * S
        pNT0 := pSlice + 3 * S
        pNT1 := pSlice + 4 * S
        pBdry := pBdry
        pEnc := pSlice + 5 * S
        pScr := pSlice + 20 * S
      }
      rfD := ptRf.desc (c.rc φ).M_rect (c.rc φ).rectCells
      pRfD := ptRf.pDesc
      pSlice := pSlice
      pFOut := pFOut
      S := S
    }
    rcD := pr.desc (c.rc φ)
    spD := c.ptSp.desc c.idx c.sp
    pRcD := pr.pDesc
    pSpD := c.ptSp.pDesc
    oLam := oLam
  }
  let mkNear : LhRunHostDoPeelNIn := {
    peel := {
      A_sph := c.sp.A_sph
      Γ_top := c.sp.lv.Γ.getD top []
      fOut := c.sp.fOut
      hfOut := hfOut
      pT0 := c.ptSp.pSphT0, pT1 := c.ptSp.pSphT1
      pT2 := c.ptSp.pSphT2, pLab := c.ptSp.pSphLb
      pGamTop := c.ptSp.pGamTop
      pSide := pBuf + 740 * S
      pOTN := pBuf + 740 * S + 2 * S
      pNT0 := pBuf + 740 * S + 3 * S
      pNT1 := pBuf + 740 * S + 4 * S
      pNLab := pBuf + 740 * S + 5 * S
      pBdry := c.hp + 6
      pEnc := pBuf + 740 * S + 6 * S
      pScr := pBuf + 740 * S + 11 * S
    }
    spD := c.ptSp.desc c.idx c.sp
    pSpD := c.ptSp.pDesc
    hp := c.hp
    S := S
  }
  { doA := mkFarA
    doRA := mkFarR 0 hfr0 c.pr0 c.ptRef.recA c.ptSp.sA1 c.ptSp.sA2 2 30 24
      (pBuf + 620 * S) (c.hp + 4) (c.hp + 11)
    doRB := mkFarR 1 hfr1 c.pr1 c.ptRef.recB c.ptSp.sB1 c.ptSp.sB2 5 42 36
      (pBuf + 680 * S) (c.hp + 5) (c.hp + 12)
    doN := mkNear }

theorem LhRunHostCtx.doPeels_peelA (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    (c.doPeelsIn hf).doA.sl.peel.peel = lhRunHostFarA c.idx c.st := by
  have hfa : c.sp.fa < c.rfA.M.F := c.hfa hf
  unfold doPeelsIn LhRunHostPeelFarIn.peel lhRunHostFarA
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd hfa h

theorem LhRunHostCtx.doPeels_peelRA (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    (c.doPeelsIn hf).doRA.sl.peel.peel = lhRunHostFarR c.idx c.st 0 := by
  have hfr0 : (c.rc 0).f_rect < (c.rfR 0).M.F := c.hfr0 hf
  unfold doPeelsIn LhRunHostPeelFarIn.peel lhRunHostFarR
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd hfr0 h

theorem LhRunHostCtx.doPeels_peelRB (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    (c.doPeelsIn hf).doRB.sl.peel.peel = lhRunHostFarR c.idx c.st 1 := by
  have hfr1 : (c.rc 1).f_rect < (c.rfR 1).M.F := c.hfr1 hf
  unfold doPeelsIn LhRunHostPeelFarIn.peel lhRunHostFarR
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd hfr1 h

theorem LhRunHostCtx.doPeels_peelN (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    (c.doPeelsIn hf).doN.peel.peel = lhRunHostNear c.idx c.st := by
  have hfOut : c.sp.fOut < c.sp.A_sph.F := c.hfOut hf
  have hΓlen : c.sp.lv.Γ.length = 3 * c.idx.n + 2 := hf.hNear.2.2.2.1
  have htop : c.sp.lv.Γ.length - 1 = 3 * c.idx.n + 1 := by wr_omega
  unfold doPeelsIn LhRunHostPeelNearIn.peel lhRunHostNear
  dsimp only
  split_ifs with h
  · exact congrArg (fun k => lcPeelDet c.sp.A_sph
      (lcFlagsFin c.sp.A_sph (c.sp.lv.Γ.getD k [])) ⟨c.sp.fOut, h⟩) htop.symm
  · exact absurd hfOut h

/-! ## 2. Table Split for Call 3 (`lhRunHostDoPeels`) -/

private lemma mul_split6_doPeels (c0 aR0 rR0 aR1 rR1 aFA rFA aF0 rF0 aF1 rF1 spH spT rSp : Assn) :
    c0 * (aR0 * rR0) * (aR1 * rR1) * ((aFA * rFA) * (aF0 * rF0) * (aF1 * rF1)) * ((spH * spT) * rSp) =
    (spH * aFA * aF0 * aF1 * aR0 * aR1 * spT) * (c0 * rR0 * rR1 * rFA * rF0 * rF1 * rSp) := by ac_rfl

private lemma mul_split_sp_peels (p1 p2 pre w1p w1n w2p w2n w3p w3n w4p w4n
    sa1p sa1n sa2p sa2n sb1p sb1n sb2p sb2n mp mid gt dt : Assn) :
    p1 * p2 * pre * (w1p * w1n) * (w2p * w2n) * (w3p * w3n) * (w4p * w4n) *
      (sa1p * sa1n) * (sa2p * sa2n) * (sb1p * sb1n) * (sb2p * sb2n) * mp * mid * gt * dt =
    ((p1 * p2) * (w1p * w2p * w3p * w4p * sa2p * sa1p * sb2p * sb1p * mp * gt)) *
      (pre * w1n * w2n * w3n * w4n * sa1n * sa2n * sb1n * sb2n * mid * dt) := by ac_rfl

/-- Split `c.allTabs` into the read-only tables of Call 3 (`lhRunHostDoPeels`) and an opaque
framed remainder. -/
theorem LhRunHostCtx.allTabs_split_doPeels (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st) :
    ∃ R : Assn, c.allTabs = (c.doPeelsIn hf).roTabs * R := by
  have hRef1 : ∀ (G : Graph) (M0 : NodeMap) (cells : List Cell) (pt : LhRunRefOnePtrs),
      ∃ R, lhRunRefOneTabs G M0 cells pt =
        let rf := letterRefineDet M0 cells
        (Assn.list pt.pDesc (pt.desc M0 cells) *
        Assn.list pt.pT0 (mapT0Table rf.M.toMap) * Assn.list pt.pT1 (mapT1Table rf.M.toMap) *
        Assn.list pt.pT2 (mapT2Table rf.M.toMap) * Assn.list pt.pLb (nodeMapLabEnc rf.M)) * R := by
    intro G M0 cells pt
    let rf := letterRefineDet M0 cells
    refine ⟨Assn.list pt.pFA rf.faceAs * Assn.list pt.pFB rf.faceBs *
      Assn.list pt.pCh (lcRefineChordTabDet M0.F rf.M cells cells.length) *
      Assn.list pt.pIsNode (lcNodeMaskDet rf.M G.n) *
      Assn.list pt.pEdgeCell (lcEdgeCellTabDet cells G.m), ?_⟩
    unfold lhRunRefOneTabs; dsimp only [rf]; simp only [← mul_assoc]
  have hRect : ∀ (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs),
      ∃ R, lhRunRectTabs G rc pt = Assn.list pt.pDesc (pt.desc rc) * R := by
    intro G rc pt
    refine ⟨Assn.list pt.pZl rc.Zl * Assn.list pt.pZMask (markListMask G.n rc.Zl) *
      Assn.list pt.pSelAll rc.selAll * Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode *
      Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
      Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
      Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
      Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
      Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
      Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
      Assn.list pt.pRCPF (rc.rectCells.map Cell.ports).flatten *
      Assn.list pt.pRCPO (csrListOffs (rc.rectCells.map Cell.ports)) *
      Assn.list pt.pRCVF (rc.rectCells.map Cell.verts).flatten *
      Assn.list pt.pRCVO (csrListOffs (rc.rectCells.map Cell.verts)) *
      Assn.list pt.pRCEF (rc.rectCells.map Cell.edges).flatten *
      Assn.list pt.pRCEO (csrListOffs (rc.rectCells.map Cell.edges)) *
      Assn.list pt.pRVMask rc.rectVMask * Assn.list pt.pREMask rc.rectEMask *
      Assn.list pt.pInX rc.inX * Assn.list pt.pInR rc.inR *
      Assn.list pt.pInY rc.inY * Assn.list pt.pInL rc.inL, ?_⟩
    unfold lhRunRectTabs; dsimp only; simp only [← mul_assoc]
  have hR0 := hRect c.idx.S.graph (c.rc 0) c.pr0
  have hR1 := hRect c.idx.S.graph (c.rc 1) c.pr1
  let spH : Assn :=
    Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) *
    Assn.list c.ptSp.pChDesc (c.ptSp.chDesc c.sp)
  let spT : Assn :=
    Assn.list c.ptSp.w1.pPhi c.sp.W1.Φ * Assn.list c.ptSp.w2.pPhi c.sp.W2.Φ *
    Assn.list c.ptSp.w3.pPhi c.sp.W3.Φ * Assn.list c.ptSp.w4.pPhi c.sp.W4.Φ *
    Assn.list c.ptSp.sA2.pPhi (c.sp.S2 0).Φ * Assn.list c.ptSp.sA1.pPhi (c.sp.S1 0).Φ *
    Assn.list c.ptSp.sB2.pPhi (c.sp.S2 1).Φ * Assn.list c.ptSp.sB1.pPhi (c.sp.S1 1).Φ *
    (Assn.list c.ptSp.pSphT0 (mapT0Table c.sp.A_sph.toMap) *
     Assn.list c.ptSp.pSphT1 (mapT1Table c.sp.A_sph.toMap) *
     Assn.list c.ptSp.pSphT2 (mapT2Table c.sp.A_sph.toMap) *
     Assn.list c.ptSp.pSphLb (nodeMapLabEnc c.sp.A_sph)) *
    Assn.list c.ptSp.pGamTop (c.sp.lv.Γ.getD (3 * c.idx.n + 1) [])
  have hSp : ∃ R, lhRunSphereTabs c.idx c.cr c.rc c.rfA c.rfR c.ptSp = (spH * spT) * R := by
    let spPre : Assn :=
      Assn.list c.ptSp.pXbA (c.sp.Xb 0) * Assn.list c.ptSp.pYbA (c.sp.Yb 0) *
      Assn.list c.ptSp.pLamA (c.sp.Λ 0) * Assn.list c.ptSp.pXbB (c.sp.Xb 1) *
      Assn.list c.ptSp.pYbB (c.sp.Yb 1) * Assn.list c.ptSp.pLamB (c.sp.Λ 1) *
      Assn.list c.ptSp.pOmC c.sp.Ωc *
      Assn.list c.ptSp.pInG1 c.sp.inG1 * Assn.list c.ptSp.pInG2 c.sp.inG2 *
      Assn.list c.ptSp.pInG3 c.sp.inG3 * Assn.list c.ptSp.pInG4 c.sp.inG4
    let spMap : Assn :=
      Assn.list c.ptSp.pSphT0 (mapT0Table c.sp.A_sph.toMap) *
      Assn.list c.ptSp.pSphT1 (mapT1Table c.sp.A_sph.toMap) *
      Assn.list c.ptSp.pSphT2 (mapT2Table c.sp.A_sph.toMap) *
      Assn.list c.ptSp.pSphLb (nodeMapLabEnc c.sp.A_sph)
    let spMid : Assn :=
      let sps := c.sp.sphCells.map Cell.ports
      let svs := c.sp.sphCells.map Cell.verts
      let ses := c.sp.sphCells.map Cell.edges
      let dvs := c.sp.D.map Cycle.verts
      let des := c.sp.D.map Cycle.edges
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
      Assn.list c.ptSp.pCoreETop c.sp.lv.coreETop
    have hTail : lhRunSphereTabs c.idx c.cr c.rc c.rfA c.rfR c.ptSp =
        Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) *
        Assn.list c.ptSp.pChDesc (c.ptSp.chDesc c.sp) * spPre *
        lhRunChordTabs c.sp.W1 c.ptSp.w1 * lhRunChordTabs c.sp.W2 c.ptSp.w2 *
        lhRunChordTabs c.sp.W3 c.ptSp.w3 * lhRunChordTabs c.sp.W4 c.ptSp.w4 *
        lhRunChordTabs (c.sp.S1 0) c.ptSp.sA1 * lhRunChordTabs (c.sp.S2 0) c.ptSp.sA2 *
        lhRunChordTabs (c.sp.S1 1) c.ptSp.sB1 * lhRunChordTabs (c.sp.S2 1) c.ptSp.sB2 *
        spMap * spMid *
        Assn.list c.ptSp.pGamTop (c.sp.lv.Γ.getD (3 * c.idx.n + 1) []) *
        Assn.list c.ptSp.pDTopV (c.sp.D.getD (3 * c.idx.n + 1) ⟨[], []⟩).verts := by
      unfold lhRunSphereTabs; dsimp only [spPre, spMap, spMid]; simp only [← mul_assoc]
    refine ⟨spPre *
      Assn.list c.ptSp.w1.pNds c.sp.W1.nds * Assn.list c.ptSp.w2.pNds c.sp.W2.nds *
      Assn.list c.ptSp.w3.pNds c.sp.W3.nds * Assn.list c.ptSp.w4.pNds c.sp.W4.nds *
      Assn.list c.ptSp.sA1.pNds (c.sp.S1 0).nds * Assn.list c.ptSp.sA2.pNds (c.sp.S2 0).nds *
      Assn.list c.ptSp.sB1.pNds (c.sp.S1 1).nds * Assn.list c.ptSp.sB2.pNds (c.sp.S2 1).nds *
      spMid * Assn.list c.ptSp.pDTopV (c.sp.D.getD (3 * c.idx.n + 1) ⟨[], []⟩).verts, ?_⟩
    rw [hTail]; unfold lhRunChordTabs
    exact mul_split_sp_peels _ _ spPre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ spMap spMid _ _
  rcases hRef1 c.idx.S.graph c.cr.ring.M_out c.cr.ring.outerCells c.ptRef.ann with ⟨Rfa, hRfa⟩
  rcases hRef1 c.idx.S.graph (c.rc 0).M_rect (c.rc 0).rectCells c.ptRef.recA with ⟨Rfr0, hRfr0⟩
  rcases hRef1 c.idx.S.graph (c.rc 1).M_rect (c.rc 1).rectCells c.ptRef.recB with ⟨Rfr1, hRfr1⟩
  rcases hR0 with ⟨Rr0, hRr0⟩; rcases hR1 with ⟨Rr1, hRr1⟩; rcases hSp with ⟨Rsp, hRsp⟩
  refine ⟨lhRunCropTabs c.idx c.ptCrop * Rr0 * Rr1 * Rfa * Rfr0 * Rfr1 * Rsp, ?_⟩
  have hRo : (c.doPeelsIn hf).roTabs =
      spH *
      (Assn.list c.ptRef.ann.pDesc (c.ptRef.ann.desc c.cr.ring.M_out c.cr.ring.outerCells) *
        Assn.list c.ptRef.ann.pT0 (mapT0Table c.rfA.M.toMap) *
        Assn.list c.ptRef.ann.pT1 (mapT1Table c.rfA.M.toMap) *
        Assn.list c.ptRef.ann.pT2 (mapT2Table c.rfA.M.toMap) *
        Assn.list c.ptRef.ann.pLb (nodeMapLabEnc c.rfA.M)) *
      (Assn.list c.ptRef.recA.pDesc (c.ptRef.recA.desc (c.rc 0).M_rect (c.rc 0).rectCells) *
        Assn.list c.ptRef.recA.pT0 (mapT0Table (c.rfR 0).M.toMap) *
        Assn.list c.ptRef.recA.pT1 (mapT1Table (c.rfR 0).M.toMap) *
        Assn.list c.ptRef.recA.pT2 (mapT2Table (c.rfR 0).M.toMap) *
        Assn.list c.ptRef.recA.pLb (nodeMapLabEnc (c.rfR 0).M)) *
      (Assn.list c.ptRef.recB.pDesc (c.ptRef.recB.desc (c.rc 1).M_rect (c.rc 1).rectCells) *
        Assn.list c.ptRef.recB.pT0 (mapT0Table (c.rfR 1).M.toMap) *
        Assn.list c.ptRef.recB.pT1 (mapT1Table (c.rfR 1).M.toMap) *
        Assn.list c.ptRef.recB.pT2 (mapT2Table (c.rfR 1).M.toMap) *
        Assn.list c.ptRef.recB.pLb (nodeMapLabEnc (c.rfR 1).M)) *
      Assn.list c.pr0.pDesc (c.pr0.desc (c.rc 0)) *
      Assn.list c.pr1.pDesc (c.pr1.desc (c.rc 1)) * spT := by
    unfold doPeelsIn LhRunHostDoPeelsIn.roTabs LhRunHostPeelFarSliceIn.mapRo
    dsimp only [spH, spT]
    simp only [← mul_assoc]
  rw [hRo]
  unfold allTabs lhRunRefineTabs
  rw [hRfa, hRfr0, hRfr1, hRr0, hRr1, hRsp]
  exact mul_split6_doPeels _ _ Rr0 _ Rr1 _ Rfa _ Rfr0 _ Rfr1 spH spT Rsp

/-! ## 3. `Ok` Proof for Call 3 (`lhRunHostDoPeels`) -/

private lemma add4_le {a b c d S : ℕ} (h : a + b + c + d ≤ S) :
    a ≤ S ∧ b ≤ S ∧ c ≤ S ∧ d ≤ S := by wr_omega

private lemma add7_le {a b c d e f g S : ℕ} (h : a + b + c + d + e + f + g ≤ S) :
    c ≤ S ∧ f ≤ S ∧ g ≤ S := by wr_omega

private lemma add8_phi_le {a b c d e f g h S : ℕ}
    (hs : a + b + c + d + e + f + g + h ≤ S) :
    a + b + c + d ≤ S ∧ f + e ≤ S ∧ h + g ≤ S := by wr_omega

private lemma farCycle_le_8S {k len phi S tc : ℕ}
    (hk : k ≤ 4) (hlen : len ≤ S) (hphi : phi ≤ S) (h : tc ≤ k * len + phi) :
    tc ≤ 8 * S := by
  have : k * len ≤ 4 * S := Nat.mul_le_mul hk hlen
  wr_omega

private lemma doPeels_far_arith (hp S w off F len phiSum pBdry pFOut : ℕ)
    (hS : 12 ≤ S) (hF : F ≤ S) (hlen : len ≤ S) (hphi : phiSum ≤ S)
    (hoff : off ≤ 680) (hbd : pBdry ≤ hp + 6) (hfo : pFOut ≤ hp + 13)
    (hh : hp + (16 + 3203 * S) < 2 ^ w) :
    let pSl := hp + 16 + off * S
    4 ≤ S ∧
    phiSum ≤ 2 * S ∧
    pSl + 10 * S + 4 < 2 ^ w ∧
    pSl + 10 * S + 4 + 4 < 2 ^ w ∧
    pSl + 10 * S + 8 + 5 < 2 ^ w ∧
    pSl + 10 * S + 13 + 2 * S < 2 ^ w ∧
    pSl + 10 * S + 2 < 2 ^ w ∧
    pSl + 10 * S + 2 + 2 < 2 ^ w ∧
    pSl + 10 * S + 4 + 3 < 2 ^ w ∧
    pSl + 10 * S + 7 + 2 * S < 2 ^ w ∧
    48 < 2 ^ w ∧
    2 * len < 2 ^ w ∧
    F + 4 < 2 ^ w ∧
    pSl + 10 * S + 13 + phiSum < 2 ^ w ∧
    pSl + 10 * S + 7 + phiSum < 2 ^ w ∧
    pSl + F + F < 2 ^ w ∧
    pSl + 2 * S + F < 2 ^ w ∧
    pSl + 3 * S + F < 2 ^ w ∧
    pSl + 4 * S + F < 2 ^ w ∧
    pBdry + 1 < 2 ^ w ∧
    pSl + 5 * S + (1 + 4 * F) < 2 ^ w ∧
    pSl + 20 * S + (2 + 2 * (8 * S) + 4 * F) < 2 ^ w ∧
    2 < 2 ^ w ∧
    pFOut + 1 < 2 ^ w ∧
    pSl + 60 * S < 2 ^ w := by
  dsimp only
  have h1 : off * S ≤ 680 * S := Nat.mul_le_mul_right S hoff
  wr_omega

private lemma doPeels_near_arith (hp S w F gam : ℕ)
    (hS : 12 ≤ S) (hF : F ≤ S) (hgam : gam ≤ S) (hh : hp + (16 + 3203 * S) < 2 ^ w) :
    let pSl := hp + 16 + 740 * S
    4 ≤ S ∧
    F + 4 < 2 ^ w ∧
    pSl + F + F < 2 ^ w ∧
    pSl + 2 * S + F < 2 ^ w ∧
    pSl + 3 * S + F < 2 ^ w ∧
    pSl + 4 * S + F < 2 ^ w ∧
    pSl + 5 * S + F < 2 ^ w ∧
    hp + 6 + 1 < 2 ^ w ∧
    pSl + 6 * S + (1 + 4 * F) < 2 ^ w ∧
    pSl + 11 * S + (gam + 3 * F) < 2 ^ w ∧
    2 < 2 ^ w ∧
    hp + 16 + 770 * S < 2 ^ w := by
  dsimp only
  wr_omega

theorem LhRunHostCtx.doPeels_ok (c : LhRunHostCtx) {w : ℕ} (hP : c.Pre w) :
    (c.doPeelsIn hP.hFacts).Ok w := by
  have hf := hP.hFacts
  have hS12 : 12 ≤ c.S := lhRunHostSize_ge_12 hf
  have hHeap : c.hp + (16 + 3203 * c.S) < 2 ^ w := by
    have := hP.hHeap; unfold lhRunHostSpace at this; exact this
  have hSz := lhRunHostSize_bounds c.idx c.st
  have hRc0 := hP.hRc0; have hRc1 := hP.hRc1
  have hRef := hP.hRef; have hSp := hP.hSp
  dsimp only [LhRunRectPtrs.Fits] at hRc0 hRc1
  dsimp only [LhRunRefinePtrs.Fits, LhRunRefOnePtrs.Fits] at hRef
  dsimp only [LhRunSpherePtrs.Fits, LhRunChordPtrs.Fits] at hSp
  have hRc0S := lhRunHost_rcDesc_slots c.pr0 (c.rc 0)
  have hRc1S := lhRunHost_rcDesc_slots c.pr1 (c.rc 1)
  have hRfAS := lhRunHost_rfDesc_slots c.ptRef.ann c.cr.ring.M_out c.cr.ring.outerCells
  have hRfR0S := lhRunHost_rfDesc_slots c.ptRef.recA (c.rc 0).M_rect (c.rc 0).rectCells
  have hRfR1S := lhRunHost_rfDesc_slots c.ptRef.recB (c.rc 1).M_rect (c.rc 1).rectCells
  have hSpS := lhRunHost_spDesc_slots c.ptSp c.idx c.sp
  have hChA := lhRunHost_chDesc_slotsA c.ptSp c.sp
  have hChB := lhRunHost_chDesc_slotsB c.ptSp c.sp
  rcases hf.hFarA with ⟨hfa, hFA⟩
  rcases hf.hFarR 0 with ⟨hfr0, hFR0⟩
  rcases hf.hFarR 1 with ⟨hfr1, hFR1⟩
  have hN := hf.hNear
  have hFs := add4_le hSz.1
  have hLs := add7_le hSz.2.1
  have hPs := add8_phi_le hSz.2.2.2.1
  have hGam_S : (c.sp.lv.Γ.getD (3 * c.idx.n + 1) []).length ≤ c.S := hSz.2.2.2.2.2.2.1
  have hTcA : (lhFarCycleDet c.rfA.M ⟨c.sp.fa, hfa⟩ c.sp.Ωc.length
      (lhRunHostFarAChs c.sp)).1.length ≤ 8 * c.S := by
    have hle := lhFarCycleDet_length_le c.rfA.M ⟨c.sp.fa, hfa⟩ c.sp.Ωc.length
      (lhRunHostFarAChs c.sp) hFA.2.2.1 (fun x hx => (hFA.2.2.2.1 x hx).2.2)
    simp only [lhRunHostFarAChs, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, Nat.add_assoc] at hle
    exact farCycle_le_8S (by decide) hLs.2.2 (by simpa [Nat.add_assoc] using hPs.1) hle
  have hTcR0 : (lhFarCycleDet (c.rfR 0).M ⟨(c.rc 0).f_rect, hfr0⟩ (c.sp.Λ 0).length
      (lhRunHostFarRChs c.sp 0)).1.length ≤ 8 * c.S := by
    have hle := lhFarCycleDet_length_le (c.rfR 0).M ⟨(c.rc 0).f_rect, hfr0⟩
      (c.sp.Λ 0).length (lhRunHostFarRChs c.sp 0) hFR0.2.2.1 (fun x hx => (hFR0.2.2.2.1 x hx).2.2)
    simp only [lhRunHostFarRChs, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append] at hle
    exact farCycle_le_8S (by decide) hLs.1 hPs.2.1 hle
  have hTcR1 : (lhFarCycleDet (c.rfR 1).M ⟨(c.rc 1).f_rect, hfr1⟩ (c.sp.Λ 1).length
      (lhRunHostFarRChs c.sp 1)).1.length ≤ 8 * c.S := by
    have hle := lhFarCycleDet_length_le (c.rfR 1).M ⟨(c.rc 1).f_rect, hfr1⟩
      (c.sp.Λ 1).length (lhRunHostFarRChs c.sp 1) hFR1.2.2.1 (fun x hx => (hFR1.2.2.2.1 x hx).2.2)
    simp only [lhRunHostFarRChs, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append] at hle
    exact farCycle_le_8S (by decide) hLs.2.1 hPs.2.2 hle
  have hArA := doPeels_far_arith c.hp c.S w 560 c.rfA.M.F c.sp.Ωc.length
    (c.sp.W1.Φ.length + c.sp.W2.Φ.length + c.sp.W3.Φ.length + c.sp.W4.Φ.length)
    (c.hp + 3) (c.hp + 10) hS12 hFs.1 hLs.2.2 hPs.1
    (by decide) (Nat.add_le_add_left (by decide) _) (Nat.add_le_add_left (by decide) _) hHeap
  have hArR0 := doPeels_far_arith c.hp c.S w 620 (c.rfR 0).M.F (c.sp.Λ 0).length
    ((c.sp.S2 0).Φ.length + (c.sp.S1 0).Φ.length)
    (c.hp + 4) (c.hp + 11) hS12 hFs.2.1 hLs.1 hPs.2.1
    (by decide) (Nat.add_le_add_left (by decide) _) (Nat.add_le_add_left (by decide) _) hHeap
  have hArR1 := doPeels_far_arith c.hp c.S w 680 (c.rfR 1).M.F (c.sp.Λ 1).length
    ((c.sp.S2 1).Φ.length + (c.sp.S1 1).Φ.length)
    (c.hp + 5) (c.hp + 12) hS12 hFs.2.2.1 hLs.2.1 hPs.2.2
    (by decide) (Nat.add_le_add_left (by decide) _) (Nat.add_le_add_left (by decide) _) hHeap
  have hArN := doPeels_near_arith c.hp c.S w c.sp.A_sph.F
    (c.sp.lv.Γ.getD (3 * c.idx.n + 1) []).length hS12 hFs.2.2.2 hGam_S hHeap
  have hAOk : (c.doPeelsIn hf).doA.Ok w := {
    hPackOk := by
      dsimp only [LhRunHostPackCh4In.Ok, doPeelsIn]
      refine ⟨hChA.1,
        hChA.2.1, hChA.2.2.1, hChA.2.2.2.1, hChA.2.2.2.2.2.1,
        hChA.2.2.2.2.2.2.2.1, hChA.2.2.2.2.2.2.2.2.1,
        hChA.2.2.2.2.2.2.2.2.2.1, hChA.2.2.2.2.2.2.2.2.2.2.2.1,
        hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hArA.2.1, hSp.2.1,
        hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
        hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
        hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
        hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
        hArA.2.2.1, hArA.2.2.2.1, hArA.2.2.2.2.1, hArA.2.2.2.2.2.1,
        hArA.2.2.2.2.2.2.2.2.2.2.1⟩
    hSlOk := {
      hS4 := hArA.1
      hFS := hFs.1
      hPeelOk := by
        dsimp only [LhRunHostPeelFarIn.Ok, doPeelsIn, lhRunHostPeelFarScrSize]
        have hflA : ((lhRunHostFarAChs c.sp).map (·.2.2)).flatten.length =
            c.sp.W1.Φ.length + c.sp.W2.Φ.length + c.sp.W3.Φ.length + c.sp.W4.Φ.length := by
          simp [lhRunHostFarAChs, Nat.add_assoc]
        refine ⟨hFA.1, hFA.2.1, hFA.2.2.2.2.1, by simp [lhRunHostFarAChs],
          hFA.2.2.2.1, hTcA, hArA.2.2.2.2.2.2.2.2.2.2.2.1, hArA.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hRef.1.2.1, hRef.1.2.2.1, hRef.1.2.2.2.1, hRef.1.2.2.2.2.1,
          by simp [lhRunHostFarAChs]; exact hArA.2.2.1,
          by simp [lhRunHostFarAChs]; exact hArA.2.2.2.1,
          by rw [hflA]; exact hArA.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by simp [lhRunHostFarAChs]; exact hArA.2.2.2.2.1,
          hArA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      hRfDL := by dsimp only [doPeelsIn]; rw [hRfAS.1]; decide
      hRf0 := hRfAS.2.1, hRf2 := hRfAS.2.2.1, hRf3 := hRfAS.2.2.2.1
      hRf4 := hRfAS.2.2.2.2.1, hRf5 := hRfAS.2.2.2.2.2.1
      hpSide := rfl, hpOTN := rfl, hpNT0 := rfl, hpNT1 := rfl, hpEnc := rfl
      hpScr := rfl, hCapCyc := rfl
      hpRfDW := by dsimp only [doPeelsIn]; rw [hRfAS.1]; exact hRef.1.1
      hpFOutW := hArA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hSliceW := hArA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    }
    hChsEq := rfl
    hSpDL := by dsimp only [doPeelsIn]; rw [hSpS.1]; decide
    hSp6 := hSpS.2.2.2.2.2.2.2.1
    hSp11 := hSpS.2.2.2.2.2.2.2.2.1
    hSp23 := hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpSlice := rfl, hpBdry := rfl, hpFOut := rfl, hPackCap := rfl
    hpI1 := rfl, hpI2 := rfl, hpPhiO := rfl, hpPhiF := rfl
    hpPeelI1 := rfl, hpPeelI2 := rfl, hpPeelPhiF := rfl, hpPeelPhiO := rfl
    hpSpDW := by dsimp only [doPeelsIn]; rw [hSpS.1]; exact hSp.1
  }
  have hRAOk : (c.doPeelsIn hf).doRA.Ok w := {
    hPackOk := by
      dsimp only [LhRunHostPackCh2In.Ok, doPeelsIn]
      refine ⟨hChA.1, by decide, by decide,
        hChB.2.2.2.2.2.2.1, hChB.2.2.2.2.2.2.2.1,
        hChB.2.2.2.2.2.2.2.2.1, hChB.2.2.2.2.2.2.2.2.2.2.1,
        hChB.1, hChB.2.1, hChB.2.2.1, hChB.2.2.2.2.1,
        hArR0.2.1, hSp.2.1,
        hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
        hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
        hArR0.2.2.2.2.2.2.1, hArR0.2.2.2.2.2.2.2.1, hArR0.2.2.2.2.2.2.2.2.1,
        hArR0.2.2.2.2.2.2.2.2.2.1, hArR0.2.2.2.2.2.2.2.2.2.2.1⟩
    hSlOk := {
      hS4 := hArR0.1
      hFS := hFs.2.1
      hPeelOk := by
        dsimp only [LhRunHostPeelFarIn.Ok, doPeelsIn, lhRunHostPeelFarScrSize]
        have hflR0 : ((lhRunHostFarRChs c.sp 0).map (·.2.2)).flatten.length =
            (c.sp.S2 0).Φ.length + (c.sp.S1 0).Φ.length := by
          simp [lhRunHostFarRChs]
        refine ⟨hFR0.1, hFR0.2.1, hFR0.2.2.2.2.1, by simp [lhRunHostFarRChs],
          hFR0.2.2.2.1, hTcR0, hArR0.2.2.2.2.2.2.2.2.2.2.2.1, hArR0.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hRef.2.1.2.1, hRef.2.1.2.2.1, hRef.2.1.2.2.2.1, hRef.2.1.2.2.2.2.1,
          by simp [lhRunHostFarRChs]; exact hArR0.2.2.2.2.2.2.1,
          by simp [lhRunHostFarRChs]; exact hArR0.2.2.2.2.2.2.2.1,
          by rw [hflR0]; exact hArR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by simp [lhRunHostFarRChs]; exact hArR0.2.2.2.2.2.2.2.2.1,
          hArR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      hRfDL := by dsimp only [doPeelsIn]; rw [hRfR0S.1]; decide
      hRf0 := hRfR0S.2.1, hRf2 := hRfR0S.2.2.1, hRf3 := hRfR0S.2.2.2.1
      hRf4 := hRfR0S.2.2.2.2.1, hRf5 := hRfR0S.2.2.2.2.2.1
      hpSide := rfl, hpOTN := rfl, hpNT0 := rfl, hpNT1 := rfl, hpEnc := rfl
      hpScr := rfl, hCapCyc := rfl
      hpRfDW := by dsimp only [doPeelsIn]; rw [hRfR0S.1]; exact hRef.2.1.1
      hpFOutW := hArR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hSliceW := hArR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    }
    hChsEq := rfl
    hRcDL := by dsimp only [doPeelsIn]; rw [hRc0S.1]; decide
    hRc3 := hRc0S.2.1
    hSpDL := by dsimp only [doPeelsIn]; rw [hSpS.1]; decide
    hoLam := by dsimp only [doPeelsIn]; rw [hSpS.1]; decide
    hSpLam := hSpS.2.2.2.1
    hSp23 := hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hPackCap := rfl, hpI1 := rfl, hpI2 := rfl, hpPhiO := rfl, hpPhiF := rfl
    hpPeelI1 := rfl, hpPeelI2 := rfl, hpPeelPhiF := rfl, hpPeelPhiO := rfl
    hpRcDW := by dsimp only [doPeelsIn]; rw [hRc0S.1]; exact hRc0.1
    hpSpDW := by dsimp only [doPeelsIn]; rw [hSpS.1]; exact hSp.1
  }
  have hRBOk : (c.doPeelsIn hf).doRB.Ok w := {
    hPackOk := by
      dsimp only [LhRunHostPackCh2In.Ok, doPeelsIn]
      refine ⟨hChA.1, by decide, by decide,
        hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hChB.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hArR1.2.1, hSp.2.1,
        hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
        hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
        hArR1.2.2.2.2.2.2.1, hArR1.2.2.2.2.2.2.2.1, hArR1.2.2.2.2.2.2.2.2.1,
        hArR1.2.2.2.2.2.2.2.2.2.1, hArR1.2.2.2.2.2.2.2.2.2.2.1⟩
    hSlOk := {
      hS4 := hArR1.1
      hFS := hFs.2.2.1
      hPeelOk := by
        dsimp only [LhRunHostPeelFarIn.Ok, doPeelsIn, lhRunHostPeelFarScrSize]
        have hflR1 : ((lhRunHostFarRChs c.sp 1).map (·.2.2)).flatten.length =
            (c.sp.S2 1).Φ.length + (c.sp.S1 1).Φ.length := by
          simp [lhRunHostFarRChs]
        refine ⟨hFR1.1, hFR1.2.1, hFR1.2.2.2.2.1, by simp [lhRunHostFarRChs],
          hFR1.2.2.2.1, hTcR1, hArR1.2.2.2.2.2.2.2.2.2.2.2.1, hArR1.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hRef.2.2.2.1, hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.1,
          by simp [lhRunHostFarRChs]; exact hArR1.2.2.2.2.2.2.1,
          by simp [lhRunHostFarRChs]; exact hArR1.2.2.2.2.2.2.2.1,
          by rw [hflR1]; exact hArR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by simp [lhRunHostFarRChs]; exact hArR1.2.2.2.2.2.2.2.2.1,
          hArR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hArR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      hRfDL := by dsimp only [doPeelsIn]; rw [hRfR1S.1]; decide
      hRf0 := hRfR1S.2.1, hRf2 := hRfR1S.2.2.1, hRf3 := hRfR1S.2.2.2.1
      hRf4 := hRfR1S.2.2.2.2.1, hRf5 := hRfR1S.2.2.2.2.2.1
      hpSide := rfl, hpOTN := rfl, hpNT0 := rfl, hpNT1 := rfl, hpEnc := rfl
      hpScr := rfl, hCapCyc := rfl
      hpRfDW := by dsimp only [doPeelsIn]; rw [hRfR1S.1]; exact hRef.2.2.1
      hpFOutW := hArR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hSliceW := hArR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    }
    hChsEq := rfl
    hRcDL := by dsimp only [doPeelsIn]; rw [hRc1S.1]; decide
    hRc3 := hRc1S.2.1
    hSpDL := by dsimp only [doPeelsIn]; rw [hSpS.1]; decide
    hoLam := by dsimp only [doPeelsIn]; rw [hSpS.1]; decide
    hSpLam := hSpS.2.2.2.2.2.2.1
    hSp23 := hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hPackCap := rfl, hpI1 := rfl, hpI2 := rfl, hpPhiO := rfl, hpPhiF := rfl
    hpPeelI1 := rfl, hpPeelI2 := rfl, hpPeelPhiF := rfl, hpPeelPhiO := rfl
    hpRcDW := by dsimp only [doPeelsIn]; rw [hRc1S.1]; exact hRc1.1
    hpSpDW := by dsimp only [doPeelsIn]; rw [hSpS.1]; exact hSp.1
  }
  have hNOk : (c.doPeelsIn hf).doN.Ok w := {
    hS4 := hArN.1
    hFS := hFs.2.2.2
    hGamS := hGam_S
    hPeelOk := by
      dsimp only [LhRunHostPeelNearIn.Ok, doPeelsIn, lhRunHostPeelNearScrSize]
      refine ⟨hN.2.1, hN.2.2.1, hN.2.2.2.2.2.1, hN.2.2.2.2.1, hArN.2.1,
        hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hArN.2.2.1, hArN.2.2.2.1, hArN.2.2.2.2.1, hArN.2.2.2.2.2.1, hArN.2.2.2.2.2.2.1,
        hArN.2.2.2.2.2.2.2.1, hArN.2.2.2.2.2.2.2.2.1, hArN.2.2.2.2.2.2.2.2.2.1,
        hArN.2.2.2.2.2.2.2.2.2.2.1⟩
    hSpDL := by dsimp only [doPeelsIn]; rw [hSpS.1]; decide
    hSp12 := hSpS.2.2.2.2.2.2.2.2.2.1
    hSp14 := hSpS.2.2.2.2.2.2.2.2.2.2.1
    hSp19 := hSpS.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSp35 := hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSp36 := hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSp37 := hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSp38 := hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSp64 := hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hpSide := rfl, hpOTN := rfl, hpNT0 := rfl, hpNT1 := rfl
    hpNLab := rfl, hpBdry := rfl, hpEnc := rfl, hpScr := rfl
    hpSpDW := by dsimp only [doPeelsIn]; rw [hSpS.1]; exact hSp.1
    hSliceW := hArN.2.2.2.2.2.2.2.2.2.2.2
  }
  exact {
    hAOk := hAOk, hRAOk := hRAOk, hRBOk := hRBOk, hNOk := hNOk
    hSRA := rfl, hSRB := rfl, hSN := rfl
    hpSpRA := rfl, hSpRA := rfl, hpSpRB := rfl, hSpRB := rfl, hpSpN := rfl, hSpN := rfl
    hpChRA := rfl, hChRA := rfl, hpChRB := rfl, hChRB := rfl, hpN := rfl
    hoLamA := rfl, ho0A := rfl, ho1A := rfl
    hpSliceRA := rfl, hpBdryRA := rfl, hpFOutRA := rfl
    hoLamB := rfl, ho0B := rfl, ho1B := rfl
    hpSliceRB := rfl, hpBdryRB := rfl, hpFOutRB := rfl
  }

end

end MinorDecomp
