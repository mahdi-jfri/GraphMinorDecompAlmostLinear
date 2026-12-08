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
# Stage (e) Emitter Wrapper 3: Rectangle Far Cells (`lcRunHostDoEmitRec`)

Reads Stage (b) `pRcDesc`, Stage (c) `pRfDesc`, and the 13-word `lcRunHostCore` summary header
`pCore`, then calls `lcEmitFarCells` (1 callee call) to append `lcRunHostFarRCells idx st` after
`lcRunHostNearCells idx st ++ lcRunHostFarACells idx st` in `pEmitScr + 254 * S`, completing
`lcRunHostRestCells idx st` and updating `[cnt, pos]` at `pEmitScr + 252 * S`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Linear cost of `lcRunHostDoEmitRec`. -/
noncomputable def lcRunHostDoEmitRecCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  10000 * lcRunHostSize idx st

/-- One-call descriptor-reading wrapper around `lcEmitFarCells` for `rc2.rectCells`. -/
wram_def lcRunHostDoEmitRec (emitFarCellsP : ℕ) (pRcDesc, pRfDesc, pCore, S, pEmitScr) {
  pRectPF := mem[pRcDesc + 10]
  pRectPO := mem[pRcDesc + 11]
  pRectVF := mem[pRcDesc + 12]
  pRectVO := mem[pRcDesc + 13]
  pRectEF := mem[pRcDesc + 14]
  pRectEO := mem[pRcDesc + 15]
  nRect := mem[pRcDesc + 26]
  pFAR := mem[pRfDesc + 11]
  pFBR := mem[pRfDesc + 12]
  pMpR := mem[pCore + 2]
  pSideR := mem[pCore + 11]
  pOtnR := mem[pCore + 12]
  c := emitFarCellsP(nRect, pRectPF, pRectPO, pRectVF, pRectVO, pRectEF, pRectEO,
    pFAR, pFBR, pSideR, pOtnR, pMpR, pEmitScr + 254 * S, pEmitScr + 252 * S)
  return c
}

/-- Specification of `lcRunHostDoEmitRec`. -/
noncomputable def lcRunHostDoEmitRecSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunRectPtrs × LcRunRefinePtrs) where
  pre := fun (idx, st, ptRc, ptRf) args =>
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
    let rps := rc2.rectCells.map Cell.ports
    let rvs := rc2.rectCells.map Cell.verts
    let resE := rc2.rectCells.map Cell.edges
    let emNA := lcRunHostNearCells idx st ++ lcRunHostFarACells idx st
    let emNAEnc := emNA.flatMap Cell.encode
    ⨆ (pCore : ℕ) (pHMap : ℕ) (pEmitScr : ℕ),
      ⌜args = [ptRc.pDesc, ptRf.pDesc, pCore, S, pEmitScr] ∧
        LcRunHostFacts idx st ∧
        ptRc.Fits idx st w ∧ ptRf.Fits idx st w ∧
        pCore + 38 + 15694 * S < 2 ^ w ∧
        pEmitScr + 280 * S < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
      Assn.list ptRc.pRectPF rps.flatten * Assn.list ptRc.pRectPO (csrListOffs rps) *
      Assn.list ptRc.pRectVF rvs.flatten * Assn.list ptRc.pRectVO (csrListOffs rvs) *
      Assn.list ptRc.pRectEF resE.flatten * Assn.list ptRc.pRectEO (csrListOffs resE) *
      Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
      Assn.list ptRf.pFaceAsR rf.faceAs_R * Assn.list ptRf.pFaceBsR rf.faceBs_R *
      Assn.list pCore [pHMap,
        pCore + 38 + 6268 * S + 3,
        pCore + 38 + 6268 * S + 3 + farA.1.F,
        pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
        near.2.2.2, pCore + 38 + 1757 * S, gt.length,
        pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
        pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
        pCore + 38 + 1627 * S, pCore + 38 + 1629 * S] *
      Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F)
        ((List.range farR.1.F).map (res.2.2.getD 1 id)) *
      Assn.list (pCore + 38 + 1627 * S) farR.2.1 *
      Assn.list (pCore + 38 + 1629 * S) farR.2.2.1 *
      Assn.list (pEmitScr + 252 * S) [emNA.length, emNAEnc.length] *
      Assn.list (pEmitScr + 254 * S) (emNAEnc ++ List.replicate (20 * S - emNAEnc.length) 0)
  post := fun (idx, st, ptRc, ptRf) args ret =>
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
    let rps := rc2.rectCells.map Cell.ports
    let rvs := rc2.rectCells.map Cell.verts
    let resE := rc2.rectCells.map Cell.edges
    let rest := lcRunHostRestCells idx st
    let restEnc := rest.flatMap Cell.encode
    ⨆ (pCore : ℕ) (pHMap : ℕ) (pEmitScr : ℕ),
      ⌜args = [ptRc.pDesc, ptRf.pDesc, pCore, S, pEmitScr] ∧ ret = rest.length⌝ *
      Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
      Assn.list ptRc.pRectPF rps.flatten * Assn.list ptRc.pRectPO (csrListOffs rps) *
      Assn.list ptRc.pRectVF rvs.flatten * Assn.list ptRc.pRectVO (csrListOffs rvs) *
      Assn.list ptRc.pRectEF resE.flatten * Assn.list ptRc.pRectEO (csrListOffs resE) *
      Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
      Assn.list ptRf.pFaceAsR rf.faceAs_R * Assn.list ptRf.pFaceBsR rf.faceBs_R *
      Assn.list pCore [pHMap,
        pCore + 38 + 6268 * S + 3,
        pCore + 38 + 6268 * S + 3 + farA.1.F,
        pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
        near.2.2.2, pCore + 38 + 1757 * S, gt.length,
        pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
        pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
        pCore + 38 + 1627 * S, pCore + 38 + 1629 * S] *
      Assn.list (pCore + 38 + 6268 * S + 3 + farA.1.F)
        ((List.range farR.1.F).map (res.2.2.getD 1 id)) *
      Assn.list (pCore + 38 + 1627 * S) farR.2.1 *
      Assn.list (pCore + 38 + 1629 * S) farR.2.2.1 *
      Assn.list (pEmitScr + 252 * S) [rest.length, restEnc.length] *
      Assn.list (pEmitScr + 254 * S) (restEnc ++ List.replicate (20 * S - restEnc.length) 0)

end

/-! ## Private Kernel-Opaque Abstract Proof -/

private structure DoEmitRecAuxIn where
  ef : LcEmitFarCellsInput
  S : ℕ
  DRc : List ℕ
  DRf : List ℕ
  DHdr : List ℕ
  pRcDesc : ℕ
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

private def DoEmitRecAuxIn.Ok (x : DoEmitRecAuxIn) (w : ℕ) : Prop :=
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
  x.DRc.length = 38 ∧
  x.DRc.getD 10 0 = x.pPF ∧ x.DRc.getD 11 0 = x.pPO ∧
  x.DRc.getD 12 0 = x.pVF ∧ x.DRc.getD 13 0 = x.pVO ∧
  x.DRc.getD 14 0 = x.pEF ∧ x.DRc.getD 15 0 = x.pEO ∧
  x.DRc.getD 26 0 = nc ∧
  x.DRf.length = 16 ∧ x.DRf.getD 11 0 = x.pFA ∧ x.DRf.getD 12 0 = x.pFB ∧
  x.DHdr.length = 13 ∧ x.DHdr.getD 2 0 = x.pMp ∧
  x.DHdr.getD 11 0 = x.pSide ∧ x.DHdr.getD 12 0 = x.pOtn ∧
  x.pRcDesc + 38 < 2 ^ w ∧ x.pRfDesc + 16 < 2 ^ w ∧ x.pCore + 13 < 2 ^ w ∧
  x.pPF + ps.flatten.length < 2 ^ w ∧ x.pPO + nc + 1 < 2 ^ w ∧
  x.pVF + vs.flatten.length < 2 ^ w ∧ x.pVO + nc + 1 < 2 ^ w ∧
  x.pEF + es.flatten.length < 2 ^ w ∧ x.pEO + nc + 1 < 2 ^ w ∧
  x.pFA + nc < 2 ^ w ∧ x.pFB + nc < 2 ^ w ∧
  x.pSide + x.ef.side.length < 2 ^ w ∧ x.pOtn + x.ef.otn.length < 2 ^ w ∧
  x.pMp + x.ef.mpTab.length < 2 ^ w ∧
  x.pEmitScr + 280 * x.S < 2 ^ w ∧ 4 < 2 ^ w

private def doEmitRecAuxSpec (w : ℕ) : Spec DoEmitRecAuxIn where
  pre := fun x args =>
    let ps := x.ef.cells.map Cell.ports
    let vs := x.ef.cells.map Cell.verts
    let es := x.ef.cells.map Cell.edges
    ⌜args = [x.pRcDesc, x.pRfDesc, x.pCore, x.S, x.pEmitScr] ∧ x.Ok w⌝ *
    Assn.list x.pRcDesc x.DRc *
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
    ⌜args = [x.pRcDesc, x.pRfDesc, x.pCore, x.S, x.pEmitScr] ∧
      ret = x.ef.cnt0 + emitted.length⌝ *
    Assn.list x.pRcDesc x.DRc *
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

private theorem getElem_eq_getD_der {l : List ℕ} {i v : ℕ} (hi : i < l.length)
    (h : l.getD i 0 = v) : l[i]'hi = v := by
  rwa [List.getD_eq_getElem _ _ hi] at h

set_option maxHeartbeats 600000 in
private theorem doEmitRecAux_meets {w : ℕ} {p : Program} {fn emitFarCellsP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoEmitRec emitFarCellsP))
    (hEF : Meets w p emitFarCellsP ((lcEmitFarCellsSpec w).withCost fun x _ =>
      lcEmitFarCellsCost x.cells)) :
    Meets w p fn ((doEmitRecAuxSpec w).withCost fun x _ => 10000 * x.S) := by
  sep_enter x with hOk
  obtain ⟨hS1, hpP, hpV, hpE, hBufSum, hncLe, hFlatLe, hFAL, hFBL, hFAIn, hFBIn, hOtnIn, hEmLe,
    hCntW, hDRcL, hc10, hc11, hc12, hc13, hc14, hc15, hc26,
    hDRfL, hr11, hr12, hDHdrL, hd2, hd11, hd12,
    hRcD, hRfD, hCoreD, hPFW, hPOW, hVFW, hVOW, hEFW, hEOW, hFAW, hFBW,
    hSideW, hOtnW, hMpW, hEmitW, hw4⟩ := hOk
  have gc10 : x.DRc[10]'(by wr_omega) = x.pPF := getElem_eq_getD_der (by wr_omega) hc10
  have gc11 : x.DRc[11]'(by wr_omega) = x.pPO := getElem_eq_getD_der (by wr_omega) hc11
  have gc12 : x.DRc[12]'(by wr_omega) = x.pVF := getElem_eq_getD_der (by wr_omega) hc12
  have gc13 : x.DRc[13]'(by wr_omega) = x.pVO := getElem_eq_getD_der (by wr_omega) hc13
  have gc14 : x.DRc[14]'(by wr_omega) = x.pEF := getElem_eq_getD_der (by wr_omega) hc14
  have gc15 : x.DRc[15]'(by wr_omega) = x.pEO := getElem_eq_getD_der (by wr_omega) hc15
  have gc26 : x.DRc[26]'(by wr_omega) = x.ef.cells.length := getElem_eq_getD_der (by wr_omega) hc26
  have gr11 : x.DRf[11]'(by wr_omega) = x.pFA := getElem_eq_getD_der (by wr_omega) hr11
  have gr12 : x.DRf[12]'(by wr_omega) = x.pFB := getElem_eq_getD_der (by wr_omega) hr12
  have gd2 : x.DHdr[2]'(by wr_omega) = x.pMp := getElem_eq_getD_der (by wr_omega) hd2
  have gd11 : x.DHdr[11]'(by wr_omega) = x.pSide := getElem_eq_getD_der (by wr_omega) hd11
  have gd12 : x.DHdr[12]'(by wr_omega) = x.pOtn := getElem_eq_getD_der (by wr_omega) hd12
  clear hc10 hc11 hc12 hc13 hc14 hc15 hc26 hr11 hr12 hd2 hd11 hd12
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst hpRectPF hpRectPO hpRectVF hpRectVO hpRectEF hpRectEO hnRect hpFAR hpFBR hpMpR hpSideR hpOtnR
  simp only [gc10, gc11, gc12, gc13, gc14, gc15, gc26, gr11, gr12, gd2, gd11, gd12]
  clear gc10 gc11 gc12 gc13 gc14 gc15 gc26 gr11 gr12 gd2 gd11 gd12 hDRcL hDRfL hDHdrL hRcD hRfD hCoreD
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
  dsimp only [doEmitRecAuxSpec]
  sep_run

/-! ## Bridge to `lcRunHostDoEmitRecSpec` -/

private theorem meets_adapt_der {α β : Type} {w : ℕ} {p : Program} {fn : ℕ} {S : Spec α} {S' : Spec β}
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

private theorem list38_der_getD
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
     a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37]
    L.length = 38 ∧ L.getD 10 0 = a10 ∧ L.getD 11 0 = a11 ∧ L.getD 12 0 = a12 ∧
      L.getD 13 0 = a13 ∧ L.getD 14 0 = a14 ∧ L.getD 15 0 = a15 ∧ L.getD 26 0 = a26 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem list16_der_getD
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]
    L.length = 16 ∧ L.getD 11 0 = a11 ∧ L.getD 12 0 = a12 :=
  ⟨rfl, rfl, rfl⟩

private theorem list13_der_getD (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
    L.length = 13 ∧ L.getD 2 0 = a2 ∧ L.getD 11 0 = a11 ∧ L.getD 12 0 = a12 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem lcRunHostSize_der_bounds (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let S := lcRunHostSize idx st
    1 ≤ S ∧ rf.M_A.F ≤ S ∧ rf.M_R.F ≤ S ∧ cr.outerCells.length ≤ S ∧ rc2.rectCells.length ≤ S ∧
    (rc2.rectCells.map Cell.ports).flatten.length +
      (rc2.rectCells.map Cell.verts).flatten.length +
      (rc2.rectCells.map Cell.edges).flatten.length ≤ S := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lhFarCells_len_le_der (cs : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ) :
    (lhFarCells cs fAs fBs side otn mp).length ≤ cs.length := by
  unfold lhFarCells
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet lcRunHostSize lcRunHostB lcRunHostFarA
  lcRunHostFarR lcRunHostNear lcRunHostPcs lcRunHostRestCells letterPasteRingDet

private theorem restCells_split_der (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    lcRunHostRestCells idx st =
      (lcRunHostNearCells idx st ++ lcRunHostFarACells idx st) ++ lcRunHostFarRCells idx st := by
  unfold lcRunHostRestCells lcRunHostNearCells lcRunHostFarACells lcRunHostFarRCells; rfl

/-- Correctness and linear cost of `lcRunHostDoEmitRec`. -/
public theorem lcRunHostDoEmitRec_meets {w : ℕ} {p : Program} {fn emitFarCellsP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoEmitRec emitFarCellsP))
    (hEF : Meets w p emitFarCellsP ((lcEmitFarCellsSpec w).withCost fun x _ =>
      lcEmitFarCellsCost x.cells)) :
    Meets w p fn ((lcRunHostDoEmitRecSpec w).withCost fun x _ =>
      lcRunHostDoEmitRecCost x.1 x.2.1) := by
  refine meets_adapt_der (doEmitRecAux_meets hproc hEF)
    fun ⟨idx, st, ptRc, ptRf⟩ args h c hpre => ?_
  dsimp only [Spec.withCost, lcRunHostDoEmitRecSpec, lcRunHostDoEmitRecCost] at hpre ⊢
  obtain ⟨h1, h2, c1, c2, hdisj, hunion, hc, hsp, hcost⟩ := hpre
  simp only [Assn.iSup_apply] at hsp
  obtain ⟨pCore, pHMap, pEmitScr, hpre'⟩ := hsp
  simp only [mul_assoc] at hpre'
  obtain ⟨⟨hargs, hFacts, hRcF, hRfF, hCoreW, hEmitW, hw4⟩, hmem⟩ := Assn.pure_mul_apply.mp hpre'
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
  obtain ⟨hS1, hMA_le, hMR_le, hOutCL, hRecCL, hRecFlat⟩ := lcRunHostSize_der_bounds idx st
  obtain ⟨_, hFA⟩ := hFacts.hFarA
  obtain ⟨_, hFR⟩ := hFacts.hFarR
  have hA_le : farA.1.F ≤ S := le_trans hFA.2.2.2.2.2.2.2.2.2.2.2.1 hMA_le
  have hR_le : farR.1.F ≤ S := le_trans hFR.2.2.2.2.2.2.2.2.2.2.2.1 hMR_le
  let mpRTab : List ℕ := (List.range farR.1.F).map (res.2.2.getD 1 id)
  let emNA := lcRunHostNearCells idx st ++ lcRunHostFarACells idx st
  let emNAEnc := emNA.flatMap Cell.encode
  let ef : LcEmitFarCellsInput :=
    { cells := rc2.rectCells, padP := [], padV := [], padE := [],
      fAs := rf.faceAs_R, fBs := rf.faceBs_R,
      side := farR.2.1, otn := farR.2.2.1, mpTab := mpRTab,
      cnt0 := emNA.length, pref := emNAEnc, mOut := 20 * S - emNAEnc.length }
  have hEmEq : lhFarCells rc2.rectCells rf.faceAs_R rf.faceBs_R farR.2.1 farR.2.2.1
      (fun z => mpRTab.getD z 0) = lcRunHostFarRCells idx st := by
    unfold lcRunHostFarRCells
    dsimp only [mpRTab]
    exact lcRunHost_lhFarCells_range_map rc2.rectCells rf.faceAs_R rf.faceBs_R
      farR.2.1 farR.2.2.1 farR.1.F (res.2.2.getD 1 id)
      hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun u hu => by rw [hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
      (fun u hu => by rw [hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
      hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hdr : List ℕ := [pHMap,
    pCore + 38 + 6268 * S + 3,
    pCore + 38 + 6268 * S + 3 + farA.1.F,
    pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
    near.2.2.2, pCore + 38 + 1757 * S, gt.length,
    pCore + 38 + 2007 * S, pCore + 38 + 2507 * S,
    pCore + 38 + 1577 * S, pCore + 38 + 1579 * S,
    pCore + 38 + 1627 * S, pCore + 38 + 1629 * S]
  let x : DoEmitRecAuxIn :=
    { ef := ef, S := S, DRc := lcRunRectDesc idx st ptRc, DRf := lcRunRefineDesc idx st ptRf,
      DHdr := hdr, pRcDesc := ptRc.pDesc, pRfDesc := ptRf.pDesc, pCore := pCore, pEmitScr := pEmitScr,
      pPF := ptRc.pRectPF, pPO := ptRc.pRectPO, pVF := ptRc.pRectVF, pVO := ptRc.pRectVO,
      pEF := ptRc.pRectEF, pEO := ptRc.pRectEO, pFA := ptRf.pFaceAsR, pFB := ptRf.pFaceBsR,
      pMp := pCore + 38 + 6268 * S + 3 + farA.1.F,
      pSide := pCore + 38 + 1627 * S, pOtn := pCore + 38 + 1629 * S }
  have hRestEq := restCells_split_der idx st
  have hRestLe : ((lcRunHostRestCells idx st).flatMap Cell.encode).length ≤ 20 * S :=
    hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNAEncSum : emNAEnc.length + ((lcRunHostFarRCells idx st).flatMap Cell.encode).length =
      ((lcRunHostRestCells idx st).flatMap Cell.encode).length := by
    rw [hRestEq, List.flatMap_append, List.length_append]
  refine ⟨x, ?_, fun v => ?_⟩
  · refine ⟨h1, h2, c1, c2, hdisj, hunion, hc, ?_, hcost⟩
    dsimp only [doEmitRecAuxSpec]
    simp only [mul_assoc]
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs, ?_⟩, hmem⟩
    have hCoreW' : pCore + 38 + 15694 * S < 2 ^ w := hCoreW
    have hEmitW' : pEmitScr + 280 * S < 2 ^ w := hEmitW
    have hMpLen : mpRTab.length = farR.1.F := by simp [mpRTab]
    have hEmNALen : emNA.length ≤ 3 * S := by
      have h1 : (lcRunHostNearCells idx st).length ≤ sp.sphCells.length := lhFarCells_len_le_der _ _ _ _ _ _
      have h2 : (lcRunHostFarACells idx st).length ≤ cr.outerCells.length := lhFarCells_len_le_der _ _ _ _ _ _
      have h3 : sp.sphCells.length ≤ 2 * S := hFacts.hSizes.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h4 : cr.outerCells.length ≤ S := hOutCL
      dsimp only [emNA]; rw [List.length_append]; wr_omega
    have hDRc := list38_der_getD (ptRc.pZl) (ptRc.pZMask) (ptRc.pSelAll) (ptRc.pRailsS)
      (ptRc.pRectT0) (ptRc.pRectT1) (ptRc.pRectT2) (ptRc.pRectLb)
      (ptRc.pRectFace) (ptRc.pRectNp) (ptRc.pRectPF) (ptRc.pRectPO)
      (ptRc.pRectVF) (ptRc.pRectVO) (ptRc.pRectEF) (ptRc.pRectEO)
      (ptRc.pRectVMask) (ptRc.pRectEMask) (ptRc.pInX) (ptRc.pInR) (ptRc.pInY) (ptRc.pInL)
      (rc2.Zl.length) ((Transaction.mk rc2.rails_S).encode.length)
      (rc2.M_rect.F) (rc2.f_rect) (rc2.rectCells.length)
      ((rc2.rectCells.map Cell.ports).flatten.length)
      ((rc2.rectCells.map Cell.verts).flatten.length)
      ((rc2.rectCells.map Cell.edges).flatten.length)
      (rc2.x1) (rc2.xR) (rc2.yR) (rc2.y1)
      (rc2.inX.length) (rc2.inR.length) (rc2.inY.length) (rc2.inL.length)
    have hDRf := list16_der_getD (ptRf.pAT0) (ptRf.pAT1) (ptRf.pAT2) (ptRf.pALb)
      (ptRf.pFaceAsA) (ptRf.pFaceBsA) (ptRf.pChordA)
      (ptRf.pRT0) (ptRf.pRT1) (ptRf.pRT2) (ptRf.pRLb)
      (ptRf.pFaceAsR) (ptRf.pFaceBsR) (ptRf.pChordR) (rf.M_A.F) (rf.M_R.F)
    have hDHdr := list13_der_getD pHMap (pCore + 38 + 6268 * S + 3)
      (pCore + 38 + 6268 * S + 3 + farA.1.F)
      (pCore + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
      near.2.2.2 (pCore + 38 + 1757 * S) gt.length
      (pCore + 38 + 2007 * S) (pCore + 38 + 2507 * S)
      (pCore + 38 + 1577 * S) (pCore + 38 + 1579 * S)
      (pCore + 38 + 1627 * S) (pCore + 38 + 1629 * S)
    have hSideW : pCore + 38 + 1627 * S + farR.2.1.length < 2 ^ w := by
      rw [hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; wr_omega
    have hOtnW : pCore + 38 + 1629 * S + farR.2.2.1.length < 2 ^ w := by
      rw [hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; wr_omega
    have hMpW : pCore + 38 + 6268 * S + 3 + farA.1.F + mpRTab.length < 2 ^ w := by
      rw [hMpLen]; wr_omega
    have hCore13 : pCore + 13 < 2 ^ w := by wr_omega
    have hCntBound : emNA.length + rc2.rectCells.length < 2 ^ w := by
      have : rc2.rectCells.length ≤ S := hRecCL; wr_omega
    refine ⟨hS1, rfl, rfl, rfl, by dsimp only [x, ef]; wr_omega, hRecCL, hRecFlat,
      hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun u hu => ⟨by rw [hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
        by rw [hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu⟩,
      fun u hu => ⟨by rw [hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu,
        by rw [hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu⟩,
      fun u hu => by rw [hMpLen]; exact hFR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
      by dsimp only [x, ef]; rw [hEmEq]; wr_omega,
      hCntBound,
      hDRc.1, hDRc.2.1, hDRc.2.2.1, hDRc.2.2.2.1, hDRc.2.2.2.2.1, hDRc.2.2.2.2.2.1,
      hDRc.2.2.2.2.2.2.1, hDRc.2.2.2.2.2.2.2,
      hDRf.1, hDRf.2.1, hDRf.2.2,
      hDHdr.1, hDHdr.2.1, hDHdr.2.2.1, hDHdr.2.2.2,
      hRcF.1, hRfF.1, hCore13,
      hRcF.2.2.2.2.2.2.2.2.2.2.2.1, hRcF.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRcF.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRcF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRcF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRcF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRfF.2.2.2.2.2.2.2.2.2.2.2.2.1, hRfF.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hSideW, hOtnW, hMpW, hEmitW', hw4⟩
  · intro h' c' hq
    simp only [doEmitRecAuxSpec, Assn.iSup_apply] at hq ⊢
    refine ⟨pCore, pHMap, pEmitScr, ?_⟩
    dsimp only [x, ef, hdr, mpRTab] at hq
    rw [hEmEq] at hq
    have hLen : emNA.length + (lcRunHostFarRCells idx st).length =
        (lcRunHostRestCells idx st).length := by
      rw [hRestEq]; simp [emNA]; wr_omega
    have hEnc : emNAEnc ++ (lcRunHostFarRCells idx st).flatMap Cell.encode =
        (lcRunHostRestCells idx st).flatMap Cell.encode := by
      rw [hRestEq]; simp [emNAEnc, emNA, List.append_assoc]
    have hSub : 20 * S - emNAEnc.length - ((lcRunHostFarRCells idx st).flatMap Cell.encode).length =
        20 * S - ((lcRunHostRestCells idx st).flatMap Cell.encode).length := by
      wr_omega
    rw [hLen, hEnc, hNAEncSum, hSub] at hq
    exact hq

end MinorDecomp
