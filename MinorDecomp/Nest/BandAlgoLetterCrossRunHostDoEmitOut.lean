/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoEmitNear
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Emitter Wrapper 2: Annulus Outer Far Cells (`lcRunHostDoEmitOut`)

Reads Stage (a) `pCrDesc`, Stage (c) `pRfDesc`, and the 13-word `lcRunHostCore` summary header
`pCore`, then calls `lcEmitFarCells` (1 callee call) to append `lcRunHostFarACells idx st` after
`lcRunHostNearCells idx st` in `pEmitScr + 254 * S` and update `[cnt, pos]` at `pEmitScr + 252 * S`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Linear cost of `lcRunHostDoEmitOut`. -/
noncomputable def lcRunHostDoEmitOutCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  10000 * lcRunHostSize idx st

/-- One-call descriptor-reading wrapper around `lcEmitFarCells` for `cr.outerCells`. -/
wram_def lcRunHostDoEmitOut (emitFarCellsP : ℕ) (pCrDesc, pRfDesc, pCore, S, pEmitScr) {
  pOutPF := mem[pCrDesc + 9]
  pOutPO := mem[pCrDesc + 10]
  pOutVF := mem[pCrDesc + 11]
  pOutVO := mem[pCrDesc + 12]
  pOutEF := mem[pCrDesc + 13]
  pOutEO := mem[pCrDesc + 14]
  nOut := mem[pCrDesc + 35]
  pFAA := mem[pRfDesc + 4]
  pFBA := mem[pRfDesc + 5]
  pMpA := mem[pCore + 1]
  pSideA := mem[pCore + 9]
  pOtnA := mem[pCore + 10]
  c := emitFarCellsP(nOut, pOutPF, pOutPO, pOutVF, pOutVO, pOutEF, pOutEO,
    pFAA, pFBA, pSideA, pOtnA, pMpA, pEmitScr + 254 * S, pEmitScr + 252 * S)
  return c
}

/-- Specification of `lcRunHostDoEmitOut`. -/
noncomputable def lcRunHostDoEmitOutSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunCropPtrs × LcRunRefinePtrs) where
  pre := fun (idx, st, ptCr, ptRf) args =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let near := lcRunHostNear idx st
    let gt := sp.Γ.getD (3 * idx.n + 1) []
    let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
    let ops := cr.outerCells.map Cell.ports
    let ovs := cr.outerCells.map Cell.verts
    let oes := cr.outerCells.map Cell.edges
    let emN := lcRunHostNearCells idx st
    let emNEnc := emN.flatMap Cell.encode
    ⨆ (pCore : ℕ) (pHMap : ℕ) (pEmitScr : ℕ),
      ⌜args = [ptCr.pDesc, ptRf.pDesc, pCore, S, pEmitScr] ∧
        LcRunHostFacts idx st ∧
        ptCr.Fits idx w ∧ ptRf.Fits idx st w ∧
        pCore + 38 + 15694 * S < 2 ^ w ∧
        pEmitScr + 280 * S < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
      Assn.list ptCr.pOutPF ops.flatten * Assn.list ptCr.pOutPO (csrListOffs ops) *
      Assn.list ptCr.pOutVF ovs.flatten * Assn.list ptCr.pOutVO (csrListOffs ovs) *
      Assn.list ptCr.pOutEF oes.flatten * Assn.list ptCr.pOutEO (csrListOffs oes) *
      Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
      Assn.list ptRf.pFaceAsA rf.faceAs_A * Assn.list ptRf.pFaceBsA rf.faceBs_A *
      Assn.list pCore [pHMap,
        pCore + 38 + 6268 * S + 3,
        pCore + 38 + 6268 * S + 3 + farA.1.F,
        pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
        near.2.2.2, pCore + 38 + 1757 * S, gt.length,
        pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
        pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
        pCore + 38 + 1627 * S, pCore + 38 + 1629 * S] *
      Assn.list (pCore + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
      Assn.list (pCore + 38 + 1577 * S) farA.2.1 *
      Assn.list (pCore + 38 + 1579 * S) farA.2.2.1 *
      Assn.list (pEmitScr + 252 * S) [emN.length, emNEnc.length] *
      Assn.list (pEmitScr + 254 * S) (emNEnc ++ List.replicate (20 * S - emNEnc.length) 0)
  post := fun (idx, st, ptCr, ptRf) args ret =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let near := lcRunHostNear idx st
    let gt := sp.Γ.getD (3 * idx.n + 1) []
    let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
    let ops := cr.outerCells.map Cell.ports
    let ovs := cr.outerCells.map Cell.verts
    let oes := cr.outerCells.map Cell.edges
    let emNA := lcRunHostNearCells idx st ++ lcRunHostFarACells idx st
    let emNAEnc := emNA.flatMap Cell.encode
    ⨆ (pCore : ℕ) (pHMap : ℕ) (pEmitScr : ℕ),
      ⌜args = [ptCr.pDesc, ptRf.pDesc, pCore, S, pEmitScr] ∧ ret = emNA.length⌝ *
      Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
      Assn.list ptCr.pOutPF ops.flatten * Assn.list ptCr.pOutPO (csrListOffs ops) *
      Assn.list ptCr.pOutVF ovs.flatten * Assn.list ptCr.pOutVO (csrListOffs ovs) *
      Assn.list ptCr.pOutEF oes.flatten * Assn.list ptCr.pOutEO (csrListOffs oes) *
      Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
      Assn.list ptRf.pFaceAsA rf.faceAs_A * Assn.list ptRf.pFaceBsA rf.faceBs_A *
      Assn.list pCore [pHMap,
        pCore + 38 + 6268 * S + 3,
        pCore + 38 + 6268 * S + 3 + farA.1.F,
        pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
        near.2.2.2, pCore + 38 + 1757 * S, gt.length,
        pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
        pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
        pCore + 38 + 1627 * S, pCore + 38 + 1629 * S] *
      Assn.list (pCore + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
      Assn.list (pCore + 38 + 1577 * S) farA.2.1 *
      Assn.list (pCore + 38 + 1579 * S) farA.2.2.1 *
      Assn.list (pEmitScr + 252 * S) [emNA.length, emNAEnc.length] *
      Assn.list (pEmitScr + 254 * S) (emNAEnc ++ List.replicate (20 * S - emNAEnc.length) 0)

end

/-! ## Private Kernel-Opaque Abstract Proof -/

private structure DoEmitOutAuxIn where
  ef : LcEmitFarCellsInput
  S : ℕ
  DCr : List ℕ
  DRf : List ℕ
  DHdr : List ℕ
  pCrDesc : ℕ
  pRfDesc : ℕ
  pCore : ℕ
  pEmitScr : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pFA : ℕ
  pFB : ℕ
  pMp : ℕ
  pSide : ℕ
  pOtn : ℕ

private def DoEmitOutAuxIn.Ok (x : DoEmitOutAuxIn) (w : ℕ) : Prop :=
  let nc := x.ef.cells.length
  let ps := x.ef.cells.map Cell.ports
  let vs := x.ef.cells.map Cell.verts
  let es := x.ef.cells.map Cell.edges
  let emitted := lhFarCells x.ef.cells x.ef.fAs x.ef.fBs x.ef.side x.ef.otn
    (fun z => x.ef.mpTab.getD z 0)
  1 ≤ x.S ∧
  x.ef.padP = [] ∧ x.ef.padV = [] ∧ x.ef.padE = [] ∧
  x.ef.pref.length + x.ef.mOut = 20 * x.S ∧
  nc ≤ x.S ∧
  ps.flatten.length + vs.flatten.length + es.flatten.length ≤ x.S ∧
  x.ef.fAs.length = nc ∧ x.ef.fBs.length = nc ∧
  (∀ u ∈ x.ef.fAs, u < x.ef.side.length ∧ u < x.ef.otn.length) ∧
  (∀ u ∈ x.ef.fBs, u < x.ef.side.length ∧ u < x.ef.otn.length) ∧
  (∀ u ∈ x.ef.otn, u < x.ef.mpTab.length) ∧
  (emitted.flatMap Cell.encode).length ≤ x.ef.mOut ∧
  x.ef.cnt0 + nc < 2 ^ w ∧
  x.DCr.length = 46 ∧
  x.DCr.getD 9 0 = x.pPF ∧ x.DCr.getD 10 0 = x.pPO ∧
  x.DCr.getD 11 0 = x.pVF ∧ x.DCr.getD 12 0 = x.pVO ∧
  x.DCr.getD 13 0 = x.pEF ∧ x.DCr.getD 14 0 = x.pEO ∧
  x.DCr.getD 35 0 = nc ∧
  x.DRf.length = 16 ∧ x.DRf.getD 4 0 = x.pFA ∧ x.DRf.getD 5 0 = x.pFB ∧
  x.DHdr.length = 13 ∧ x.DHdr.getD 1 0 = x.pMp ∧
  x.DHdr.getD 9 0 = x.pSide ∧ x.DHdr.getD 10 0 = x.pOtn ∧
  x.pCrDesc + 46 < 2 ^ w ∧ x.pRfDesc + 16 < 2 ^ w ∧ x.pCore + 13 < 2 ^ w ∧
  x.pPF + ps.flatten.length < 2 ^ w ∧ x.pPO + nc + 1 < 2 ^ w ∧
  x.pVF + vs.flatten.length < 2 ^ w ∧ x.pVO + nc + 1 < 2 ^ w ∧
  x.pEF + es.flatten.length < 2 ^ w ∧ x.pEO + nc + 1 < 2 ^ w ∧
  x.pFA + nc < 2 ^ w ∧ x.pFB + nc < 2 ^ w ∧
  x.pSide + x.ef.side.length < 2 ^ w ∧ x.pOtn + x.ef.otn.length < 2 ^ w ∧
  x.pMp + x.ef.mpTab.length < 2 ^ w ∧
  x.pEmitScr + 280 * x.S < 2 ^ w ∧ 4 < 2 ^ w

private def doEmitOutAuxSpec (w : ℕ) : Spec DoEmitOutAuxIn where
  pre := fun x args =>
    let ps := x.ef.cells.map Cell.ports
    let vs := x.ef.cells.map Cell.verts
    let es := x.ef.cells.map Cell.edges
    ⌜args = [x.pCrDesc, x.pRfDesc, x.pCore, x.S, x.pEmitScr] ∧ x.Ok w⌝ *
    Assn.list x.pCrDesc x.DCr *
    Assn.list x.pPF ps.flatten * Assn.list x.pPO (csrListOffs ps) *
    Assn.list x.pVF vs.flatten * Assn.list x.pVO (csrListOffs vs) *
    Assn.list x.pEF es.flatten * Assn.list x.pEO (csrListOffs es) *
    Assn.list x.pRfDesc x.DRf *
    Assn.list x.pFA x.ef.fAs * Assn.list x.pFB x.ef.fBs *
    Assn.list x.pCore x.DHdr *
    Assn.list x.pMp x.ef.mpTab *
    Assn.list x.pSide x.ef.side *
    Assn.list x.pOtn x.ef.otn *
    Assn.list (x.pEmitScr + 252 * x.S) [x.ef.cnt0, x.ef.pref.length] *
    Assn.list (x.pEmitScr + 254 * x.S) (x.ef.pref ++ List.replicate x.ef.mOut 0)
  post := fun x args ret =>
    let ps := x.ef.cells.map Cell.ports
    let vs := x.ef.cells.map Cell.verts
    let es := x.ef.cells.map Cell.edges
    let emitted := lhFarCells x.ef.cells x.ef.fAs x.ef.fBs x.ef.side x.ef.otn
      (fun z => x.ef.mpTab.getD z 0)
    let emEnc := emitted.flatMap Cell.encode
    ⌜args = [x.pCrDesc, x.pRfDesc, x.pCore, x.S, x.pEmitScr] ∧
      ret = x.ef.cnt0 + emitted.length⌝ *
    Assn.list x.pCrDesc x.DCr *
    Assn.list x.pPF ps.flatten * Assn.list x.pPO (csrListOffs ps) *
    Assn.list x.pVF vs.flatten * Assn.list x.pVO (csrListOffs vs) *
    Assn.list x.pEF es.flatten * Assn.list x.pEO (csrListOffs es) *
    Assn.list x.pRfDesc x.DRf *
    Assn.list x.pFA x.ef.fAs * Assn.list x.pFB x.ef.fBs *
    Assn.list x.pCore x.DHdr *
    Assn.list x.pMp x.ef.mpTab *
    Assn.list x.pSide x.ef.side *
    Assn.list x.pOtn x.ef.otn *
    Assn.list (x.pEmitScr + 252 * x.S) [x.ef.cnt0 + emitted.length, x.ef.pref.length + emEnc.length] *
    Assn.list (x.pEmitScr + 254 * x.S)
      ((x.ef.pref ++ emEnc) ++ List.replicate (x.ef.mOut - emEnc.length) 0)

private theorem getElem_eq_getD_deo {l : List ℕ} {i v : ℕ} (hi : i < l.length)
    (h : l.getD i 0 = v) : l[i]'hi = v := by
  rwa [List.getD_eq_getElem _ _ hi] at h

set_option maxHeartbeats 600000 in
private theorem doEmitOutAux_meets {w : ℕ} {p : Program} {fn emitFarCellsP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoEmitOut emitFarCellsP))
    (hEF : Meets w p emitFarCellsP ((lcEmitFarCellsSpec w).withCost fun x _ =>
      lcEmitFarCellsCost x.cells)) :
    Meets w p fn ((doEmitOutAuxSpec w).withCost fun x _ => 10000 * x.S) := by
  sep_enter x with hOk
  obtain ⟨hS1, hpP, hpV, hpE, hBufSum, hncLe, hFlatLe, hFAL, hFBL, hFAIn, hFBIn, hOtnIn, hEmLe,
    hCntW, hDCrL, hc9, hc10, hc11, hc12, hc13, hc14, hc35,
    hDRfL, hr4, hr5, hDHdrL, hd1, hd9, hd10,
    hCrD, hRfD, hCoreD, hPFW, hPOW, hVFW, hVOW, hEFW, hEOW, hFAW, hFBW,
    hSideW, hOtnW, hMpW, hEmitW, hw4⟩ := hOk
  have gc9 : x.DCr[9]'(by wr_omega) = x.pPF := getElem_eq_getD_deo (by wr_omega) hc9
  have gc10 : x.DCr[10]'(by wr_omega) = x.pPO := getElem_eq_getD_deo (by wr_omega) hc10
  have gc11 : x.DCr[11]'(by wr_omega) = x.pVF := getElem_eq_getD_deo (by wr_omega) hc11
  have gc12 : x.DCr[12]'(by wr_omega) = x.pVO := getElem_eq_getD_deo (by wr_omega) hc12
  have gc13 : x.DCr[13]'(by wr_omega) = x.pEF := getElem_eq_getD_deo (by wr_omega) hc13
  have gc14 : x.DCr[14]'(by wr_omega) = x.pEO := getElem_eq_getD_deo (by wr_omega) hc14
  have gc35 : x.DCr[35]'(by wr_omega) = x.ef.cells.length := getElem_eq_getD_deo (by wr_omega) hc35
  have gr4 : x.DRf[4]'(by wr_omega) = x.pFA := getElem_eq_getD_deo (by wr_omega) hr4
  have gr5 : x.DRf[5]'(by wr_omega) = x.pFB := getElem_eq_getD_deo (by wr_omega) hr5
  have gd1 : x.DHdr[1]'(by wr_omega) = x.pMp := getElem_eq_getD_deo (by wr_omega) hd1
  have gd9 : x.DHdr[9]'(by wr_omega) = x.pSide := getElem_eq_getD_deo (by wr_omega) hd9
  have gd10 : x.DHdr[10]'(by wr_omega) = x.pOtn := getElem_eq_getD_deo (by wr_omega) hd10
  clear hc9 hc10 hc11 hc12 hc13 hc14 hc35 hr4 hr5 hd1 hd9 hd10
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst hpOutPF hpOutPO hpOutVF hpOutVO hpOutEF hpOutEO hnOut hpFAA hpFBA hpMpA hpSideA hpOtnA
  simp only [gc9, gc10, gc11, gc12, gc13, gc14, gc35, gr4, gr5, gd1, gd9, gd10]
  clear gc9 gc10 gc11 gc12 gc13 gc14 gc35 gr4 gr5 gd1 gd9 gd10 hDCrL hDRfL hDHdrL hCrD hRfD hCoreD
  sep_apply (show Assn.list x.pPF (x.ef.cells.map Cell.ports).flatten =
      Assn.list x.pPF ((x.ef.cells.map Cell.ports).flatten ++ x.ef.padP) by simp [hpP])
  sep_apply (show Assn.list x.pVF (x.ef.cells.map Cell.verts).flatten =
      Assn.list x.pVF ((x.ef.cells.map Cell.verts).flatten ++ x.ef.padV) by simp [hpV])
  sep_apply (show Assn.list x.pEF (x.ef.cells.map Cell.edges).flatten =
      Assn.list x.pEF ((x.ef.cells.map Cell.edges).flatten ++ x.ef.padE) by simp [hpE])
  have hPFW' : x.pPF + ((x.ef.cells.map Cell.ports).flatten ++ x.ef.padP).length < 2 ^ w := by
    rw [hpP, List.append_nil]; exact hPFW
  have hVFW' : x.pVF + ((x.ef.cells.map Cell.verts).flatten ++ x.ef.padV).length < 2 ^ w := by
    rw [hpV, List.append_nil]; exact hVFW
  have hEFW' : x.pEF + ((x.ef.cells.map Cell.edges).flatten ++ x.ef.padE).length < 2 ^ w := by
    rw [hpE, List.append_nil]; exact hEFW
  have hOutW : x.pEmitScr + 254 * x.S + x.ef.pref.length + x.ef.mOut < 2 ^ w := by wr_omega
  have hCurW : x.pEmitScr + 252 * x.S + 2 < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  sep_step from x.ef
  clear hFAL hFBL hFAIn hFBIn hOtnIn hEmLe hCntW hPFW hPOW hVFW hVOW hEFW hEOW hFAW hFBW
    hSideW hOtnW hMpW hPFW' hVFW' hEFW' hOutW hCurW hw2 hEmitW hw4
  sep_apply (show Assn.list x.pPF ((x.ef.cells.map Cell.ports).flatten ++ x.ef.padP) =
      Assn.list x.pPF (x.ef.cells.map Cell.ports).flatten by simp [hpP])
  sep_apply (show Assn.list x.pVF ((x.ef.cells.map Cell.verts).flatten ++ x.ef.padV) =
      Assn.list x.pVF (x.ef.cells.map Cell.verts).flatten by simp [hpV])
  sep_apply (show Assn.list x.pEF ((x.ef.cells.map Cell.edges).flatten ++ x.ef.padE) =
      Assn.list x.pEF (x.ef.cells.map Cell.edges).flatten by simp [hpE])
  have hCost : lcEmitFarCellsCost x.ef.cells + 300 ≤ 10000 * x.S := by
    dsimp only [lcEmitFarCellsCost]; wr_omega
  dsimp only [doEmitOutAuxSpec]
  sep_run

/-! ## Bridge to `lcRunHostDoEmitOutSpec` -/

private theorem meets_adapt_deo {α β : Type} {w : ℕ} {p : Program} {fn : ℕ} {S : Spec α} {S' : Spec β}
    (hS : Meets w p fn S)
    (H : ∀ y args h c, S'.pre y args h c →
      ∃ x, S.pre x args h c ∧ ∀ v, S.post x args v ≤ S'.post y args v) :
    Meets w p fn S' := by
  obtain ⟨body, hproc, ht⟩ := hS
  refine ⟨body, hproc, fun y args st ω h hf c hp hd hin hok hw => ?_⟩
  obtain ⟨hρ, hp⟩ := Assn.pure_mul_apply.mp hp
  obtain ⟨x, hx, hpost⟩ := H y args h c hp
  obtain ⟨o, st', k, h', c', hrun, hq, rest⟩ :=
    ht x args st ω h hf c (Assn.pure_mul_apply.mpr ⟨hρ, hx⟩) hd hin hok hw
  exact ⟨o, st', k, h', c', hrun, Assn.mul_le_mul_of_le (hpost _) le_rfl _ _ hq, rest⟩

private theorem list46_deo_getD
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
     a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37,
      a38, a39, a40, a41, a42, a43, a44, a45]
    L.length = 46 ∧ L.getD 9 0 = a9 ∧ L.getD 10 0 = a10 ∧ L.getD 11 0 = a11 ∧
      L.getD 12 0 = a12 ∧ L.getD 13 0 = a13 ∧ L.getD 14 0 = a14 ∧ L.getD 35 0 = a35 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem list16_deo_getD
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]
    L.length = 16 ∧ L.getD 4 0 = a4 ∧ L.getD 5 0 = a5 :=
  ⟨rfl, rfl, rfl⟩

private theorem list13_deo_getD (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
    L.length = 13 ∧ L.getD 1 0 = a1 ∧ L.getD 9 0 = a9 ∧ L.getD 10 0 = a10 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem lcRunHostSize_deo_bounds (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let S := lcRunHostSize idx st
    1 ≤ S ∧ rf.M_A.F ≤ S ∧ cr.outerCells.length ≤ S ∧
    (cr.outerCells.map Cell.ports).flatten.length +
      (cr.outerCells.map Cell.verts).flatten.length +
      (cr.outerCells.map Cell.edges).flatten.length ≤ S := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lhFarCells_len_le_deo (cs : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ) :
    (lhFarCells cs fAs fBs side otn mp).length ≤ cs.length := by
  unfold lhFarCells
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet lcRunHostSize lcRunHostB lcRunHostFarA
  lcRunHostFarR lcRunHostNear lcRunHostPcs lcRunHostRestCells letterPasteRingDet

private theorem nearA_enc_le_rest (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    ((lcRunHostNearCells idx st).flatMap Cell.encode).length +
      ((lcRunHostFarACells idx st).flatMap Cell.encode).length ≤
      ((lcRunHostRestCells idx st).flatMap Cell.encode).length := by
  have hEq : lcRunHostRestCells idx st =
      lcRunHostNearCells idx st ++ lcRunHostFarACells idx st ++ lcRunHostFarRCells idx st := by
    unfold lcRunHostRestCells lcRunHostNearCells lcRunHostFarACells lcRunHostFarRCells; rfl
  rw [hEq, List.flatMap_append, List.flatMap_append, List.length_append, List.length_append]
  wr_omega

/-- Correctness and linear cost of `lcRunHostDoEmitOut`. -/
public theorem lcRunHostDoEmitOut_meets {w : ℕ} {p : Program} {fn emitFarCellsP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoEmitOut emitFarCellsP))
    (hEF : Meets w p emitFarCellsP ((lcEmitFarCellsSpec w).withCost fun x _ =>
      lcEmitFarCellsCost x.cells)) :
    Meets w p fn ((lcRunHostDoEmitOutSpec w).withCost fun x _ =>
      lcRunHostDoEmitOutCost x.1 x.2.1) := by
  refine meets_adapt_deo (doEmitOutAux_meets hproc hEF)
    fun ⟨idx, st, ptCr, ptRf⟩ args h c hpre => ?_
  dsimp only [Spec.withCost, lcRunHostDoEmitOutSpec, lcRunHostDoEmitOutCost] at hpre ⊢
  obtain ⟨h1, h2, c1, c2, hdisj, hunion, hc, hsp, hcost⟩ := hpre
  simp only [Assn.iSup_apply] at hsp
  obtain ⟨pCore, pHMap, pEmitScr, hpre'⟩ := hsp
  simp only [mul_assoc] at hpre'
  obtain ⟨⟨hargs, hFacts, hCrF, hRfF, hCoreW, hEmitW, hw4⟩, hmem⟩ := Assn.pure_mul_apply.mp hpre'
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set S := lcRunHostSize idx st
  wr_set farA := lcRunHostFarA idx st
  wr_set farR := lcRunHostFarR idx st
  wr_set near := lcRunHostNear idx st
  wr_set gt := sp.Γ.getD (3 * idx.n + 1) []
  wr_set res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
  obtain ⟨hS1, hMA_le, hOutCL, hOutFlat⟩ := lcRunHostSize_deo_bounds idx st
  obtain ⟨_, hFA⟩ := hFacts.hFarA
  have hA_le : farA.1.F ≤ S := le_trans hFA.2.2.2.2.2.2.2.2.2.2.2.1 hMA_le
  let mpATab : List ℕ := (List.range farA.1.F).map (res.2.2.getD 0 id)
  let emN := lcRunHostNearCells idx st
  let emNEnc := emN.flatMap Cell.encode
  let ef : LcEmitFarCellsInput :=
    { cells := cr.outerCells, padP := [], padV := [], padE := [],
      fAs := rf.faceAs_A, fBs := rf.faceBs_A,
      side := farA.2.1, otn := farA.2.2.1, mpTab := mpATab,
      cnt0 := emN.length, pref := emNEnc, mOut := 20 * S - emNEnc.length }
  have hEmEq : lhFarCells cr.outerCells rf.faceAs_A rf.faceBs_A farA.2.1 farA.2.2.1
      (fun z => mpATab.getD z 0) = lcRunHostFarACells idx st := by
    unfold lcRunHostFarACells
    dsimp only [mpATab]
    exact lcRunHost_lhFarCells_range_map cr.outerCells rf.faceAs_A rf.faceBs_A
      farA.2.1 farA.2.2.1 farA.1.F (res.2.2.getD 0 id)
      hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun u hu => by rw [hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
      (fun u hu => by rw [hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
      hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hdr : List ℕ := [pHMap,
    pCore + 38 + 6268 * S + 3,
    pCore + 38 + 6268 * S + 3 + farA.1.F,
    pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
    near.2.2.2, pCore + 38 + 1757 * S, gt.length,
    pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
    pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
    pCore + 38 + 1627 * S, pCore + 38 + 1629 * S]
  let x : DoEmitOutAuxIn :=
    { ef := ef, S := S, DCr := lcRunCropDesc idx ptCr, DRf := lcRunRefineDesc idx st ptRf,
      DHdr := hdr, pCrDesc := ptCr.pDesc, pRfDesc := ptRf.pDesc, pCore := pCore, pEmitScr := pEmitScr,
      pPF := ptCr.pOutPF, pPO := ptCr.pOutPO, pVF := ptCr.pOutVF, pVO := ptCr.pOutVO,
      pEF := ptCr.pOutEF, pEO := ptCr.pOutEO, pFA := ptRf.pFaceAsA, pFB := ptRf.pFaceBsA,
      pMp := pCore + 38 + 6268 * S + 3, pSide := pCore + 38 + 1577 * S, pOtn := pCore + 38 + 1579 * S }
  have hRestLe : ((lcRunHostRestCells idx st).flatMap Cell.encode).length ≤ 20 * S :=
    hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNAEncLe : emNEnc.length + ((lcRunHostFarACells idx st).flatMap Cell.encode).length ≤ 20 * S :=
    le_trans (nearA_enc_le_rest idx st) hRestLe
  refine ⟨x, ?_, fun v => ?_⟩
  · refine ⟨h1, h2, c1, c2, hdisj, hunion, hc, ?_, hcost⟩
    dsimp only [doEmitOutAuxSpec]
    simp only [mul_assoc]
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs, ?_⟩, hmem⟩
    have hCoreW' : pCore + 38 + 15694 * S < 2 ^ w := hCoreW
    have hEmitW' : pEmitScr + 280 * S < 2 ^ w := hEmitW
    have hMpLen : mpATab.length = farA.1.F := by simp [mpATab]
    have hEmNLen : emN.length ≤ 2 * S := by
      have h1 : emN.length ≤ sp.sphCells.length := lhFarCells_len_le_deo _ _ _ _ _ _
      have h2 : sp.sphCells.length ≤ 2 * S := hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.2.1
      wr_omega
    have hDCr := list46_deo_getD (ptCr.pOmG) (ptCr.pVMask) (ptCr.pEMask)
      (ptCr.pOutT0) (ptCr.pOutT1) (ptCr.pOutT2) (ptCr.pOutLb)
      (ptCr.pOutFace) (ptCr.pOutNp) (ptCr.pOutPF) (ptCr.pOutPO) (ptCr.pOutVF) (ptCr.pOutVO)
      (ptCr.pOutEF) (ptCr.pOutEO) (ptCr.pSgG) (ptCr.pSgSites) (ptCr.pR0Verts)
      (ptCr.pKeptV) (ptCr.pKeptE) (ptCr.pBX0) (ptCr.pBY0) (ptCr.pXsub) (ptCr.pYsub)
      (ptCr.pPcrop) (ptCr.pMCI0) (cr.g) (cr.x0) (cr.xLast) (cr.yFirst) (cr.yLast)
      (cr.outer_out) (cr.hole_out) (cr.Ω_g.length) (cr.M_out.F) (cr.outerCells.length)
      (cr.S_g.graph.encode.length) (cr.S_g.graph.n) (cr.S_g.graph.m)
      (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0)
      (cr.X_sub.length) (cr.Y_sub.length) (cr.P_crop.encode.length)
      ((cr.outerCells.map Cell.ports).flatten.length)
      ((cr.outerCells.map Cell.verts).flatten.length)
      ((cr.outerCells.map Cell.edges).flatten.length)
    have hDRf := list16_deo_getD (ptRf.pAT0) (ptRf.pAT1) (ptRf.pAT2) (ptRf.pALb)
      (ptRf.pFaceAsA) (ptRf.pFaceBsA) (ptRf.pChordA)
      (ptRf.pRT0) (ptRf.pRT1) (ptRf.pRT2) (ptRf.pRLb)
      (ptRf.pFaceAsR) (ptRf.pFaceBsR) (ptRf.pChordR) (rf.M_A.F) (rf.M_R.F)
    have hDHdr := list13_deo_getD pHMap (pCore + 38 + 6268 * S + 3)
      (pCore + 38 + 6268 * S + 3 + farA.1.F)
      (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
      near.2.2.2 (pCore + 38 + 1757 * S) gt.length
      (pCore + 38 + 2007 * S) (pCore + 38 + 2507 * S)
      (pCore + 38 + 1577 * S) (pCore + 38 + 1579 * S)
      (pCore + 38 + 1627 * S) (pCore + 38 + 1629 * S)
    have hSideW : pCore + 38 + 1577 * S + farA.2.1.length < 2 ^ w := by
      rw [hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; wr_omega
    have hOtnW : pCore + 38 + 1579 * S + farA.2.2.1.length < 2 ^ w := by
      rw [hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; wr_omega
    have hMpW : pCore + 38 + 6268 * S + 3 + mpATab.length < 2 ^ w := by
      rw [hMpLen]; wr_omega
    have hCore13 : pCore + 13 < 2 ^ w := by wr_omega
    have hCntBound : emN.length + cr.outerCells.length < 2 ^ w := by
      have : cr.outerCells.length ≤ S := hOutCL; wr_omega
    refine ⟨hS1, rfl, rfl, rfl, by dsimp only [x, ef]; wr_omega, hOutCL, hOutFlat,
      hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun u hu => ⟨by rw [hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
        by rw [hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu⟩,
      fun u hu => ⟨by rw [hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu,
        by rw [hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu⟩,
      fun u hu => by rw [hMpLen]; exact hFA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
      by dsimp only [x, ef]; rw [hEmEq]; wr_omega,
      hCntBound,
      hDCr.1, hDCr.2.1, hDCr.2.2.1, hDCr.2.2.2.1, hDCr.2.2.2.2.1, hDCr.2.2.2.2.2.1,
      hDCr.2.2.2.2.2.2.1, hDCr.2.2.2.2.2.2.2,
      hDRf.1, hDRf.2.1, hDRf.2.2,
      hDHdr.1, hDHdr.2.1, hDHdr.2.2.1, hDHdr.2.2.2,
      hCrF.1, hRfF.1, hCore13,
      hCrF.2.2.2.2.2.2.2.2.2.2.1, hCrF.2.2.2.2.2.2.2.2.2.2.2.1,
      hCrF.2.2.2.2.2.2.2.2.2.2.2.2.1, hCrF.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hCrF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hCrF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRfF.2.2.2.2.2.1, hRfF.2.2.2.2.2.2.1,
      hSideW, hOtnW, hMpW, hEmitW', hw4⟩
  · intro h' c' hq
    simp only [doEmitOutAuxSpec, Assn.iSup_apply] at hq ⊢
    refine ⟨pCore, pHMap, pEmitScr, ?_⟩
    dsimp only [x, ef, hdr, mpATab] at hq
    rw [hEmEq] at hq
    have hLen : emN.length + (lcRunHostFarACells idx st).length =
        (lcRunHostNearCells idx st ++ lcRunHostFarACells idx st).length := by simp [emN]
    have hEnc : emNEnc ++ (lcRunHostFarACells idx st).flatMap Cell.encode =
        (lcRunHostNearCells idx st ++ lcRunHostFarACells idx st).flatMap Cell.encode := by
      simp [emNEnc, emN]
    have hEncL : emNEnc.length + ((lcRunHostFarACells idx st).flatMap Cell.encode).length =
        ((lcRunHostNearCells idx st ++ lcRunHostFarACells idx st).flatMap Cell.encode).length := by
      rw [← hEnc, List.length_append]
    have hSub : 20 * S - emNEnc.length - ((lcRunHostFarACells idx st).flatMap Cell.encode).length =
        20 * S - ((lcRunHostNearCells idx st ++ lcRunHostFarACells idx st).flatMap Cell.encode).length := by
      rw [← hEncL]; wr_omega
    rw [hLen, hEnc, hEncL, hSub] at hq
    exact hq

end MinorDecomp
