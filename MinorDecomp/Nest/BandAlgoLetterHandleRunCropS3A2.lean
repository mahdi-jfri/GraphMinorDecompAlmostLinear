/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropS3A1
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Assembly Part 3A2: Peel Finish & Handoff Write (`BandAlgoLetterHandleRunCropS3A2`)

Second half of Stage 3A: calls `lhRunCropPeelFinish` to compute exact `nodeMapLabEnc M_out` and
`[outer_out, hole_out]`, writes the 18-word Stage 3A handoff table at `hp2`, and returns
`hp3a := hp2 + 18 + lhRunCropS3A1Used idx`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input bundle for Stage 3A2. -/
structure LhRunCropStage3A2In where
  idx : Lemma107Idx
  facts : LhRunCropFacts idx
  pCyl : ℕ
  s1 : LhRunCropS1Ptrs
  s2 : LhRunCropS2Ptrs
  side : List ℕ
  cycA : List ℕ
  vInv : List ℕ
  eInv : List ℕ

/-- Stage 3A2: calls `lhRunCropPeelFinish`, writes the 18-word handoff table at `hp2`, and returns
`hp3a`. -/
wram_def lhRunCropStage3A2 (peelFinish : ℕ) (pHdr, pS1, pS2, hp2, fOut) {
  n := mem[pHdr + 3]
  m := mem[pHdr + 4]
  FT := mem[pHdr + 10]
  outerFlag := mem[pHdr + 11]
  pLbt := mem[pS1 + 0]
  pT2 := mem[pS1 + 3]
  gLen := mem[pS2 + 0]
  q0 := hp2 + 18
  pSideOut := q0 + FT
  pCycA3 := pSideOut + 2 * FT
  pKeptF := pCycA3 + gLen
  pOTN := pKeptF + FT
  pOutT0 := pOTN + FT
  pOutT1 := pOutT0 + FT
  pOutT2 := pOutT1 + FT
  pOutLb := pOutT2 + 2 * FT
  pKeptV := pOutLb + FT
  pVInv := pKeptV + n
  pKeptE := pVInv + n
  pEInv := pKeptE + m
  pSgG := pEInv + m
  pSgSites := pSgG + 2 + 2 * m
  pXSubA := pSgSites + 2 * gLen
  pYSubA := pXSubA + gLen
  pLensA := pYSubA + gLen
  pMCI0 := pLensA + 2
  pMeta := pMCI0 + n
  pOutHdr := pMeta + 4
  hp3a := pOutHdr + 2
  r2 := peelFinish(outerFlag, fOut, pKeptF, pLbt, pOutLb, pOTN, pCycA3, pT2, pOutHdr)
  mem[hp2 + 0] := pSideOut
  mem[hp2 + 1] := pOTN
  mem[hp2 + 2] := pOutT0
  mem[hp2 + 3] := pOutT1
  mem[hp2 + 4] := pOutT2
  mem[hp2 + 5] := pOutLb
  mem[hp2 + 6] := pSgG
  mem[hp2 + 7] := pSgSites
  mem[hp2 + 8] := pXSubA
  mem[hp2 + 9] := pYSubA
  mem[hp2 + 10] := pMCI0
  mem[hp2 + 11] := pKeptV
  mem[hp2 + 12] := pKeptE
  mem[hp2 + 13] := pVInv
  mem[hp2 + 14] := pEInv
  mem[hp2 + 15] := pMeta
  mem[hp2 + 16] := pOutHdr
  mem[hp2 + 17] := pLensA
  return hp3a
}

/-- Specification of `lhRunCropStage3A2`. -/
noncomputable def lhRunCropStage3A2Spec (w : ℕ) : Spec LhRunCropStage3A2In where
  pre := fun x args =>
    let idx := x.idx
    let hf := x.facts
    let rc := (letterHandleCropDet idx).ring
    let FT := idx.T.map.F
    let n := idx.S.graph.n
    let m := idx.S.graph.m
    let gLen := rc.Ω_g.length
    let keptF := keptFlagsBySide idx.T.map.toMap rc.sideOut_g
    let used := lhRunCropS3A1Used idx
    ⨆ (pHdr : ℕ) (pS1 : ℕ) (pS2 : ℕ) (hp2 : ℕ),
      let q0 := hp2 + 18
      let s3a := lhRunCropS3APtrsAt q0 FT gLen n m
      ⌜args = [pHdr, pS1, pS2, hp2, rc.M_out.F] ∧
        x.s1.Fits idx w ∧
        pHdr + 19 < 2 ^ w ∧
        pS1 + 15 < 2 ^ w ∧
        pS2 + 9 < 2 ^ w ∧
        hp2 + 18 + used < 2 ^ w ∧
        LhRunCropS3A1Pure idx x.side x.cycA x.vInv x.eInv ∧
        10 < 2 ^ w⌝ *
      Assn.list pHdr (lhRunCropHdrList idx hf x.pCyl) *
      Assn.list pS1 x.s1.toList *
      Assn.list pS2 (x.s2.toList idx) *
      Assn.list x.s1.pLbt (tab FT idx.T.map.labN) *
      Assn.list x.s1.pT2 (mapT2Table idx.T.map.toMap) *
      Assn.free hp2 18 *
      Assn.list (q0 + 3 * FT) x.cycA *
      Assn.list (q0 + 3 * FT + gLen) (keptF.map Fin.val) *
      Assn.free (q0 + 3 * FT + gLen + rc.M_out.F) (FT - rc.M_out.F) *
      Assn.list s3a.pOTN (oldToNewTable idx.T.map.toMap x.side) *
      Assn.free s3a.pOutLb FT *
      Assn.free s3a.pOutHdr 2
  post := fun x args ret =>
    let idx := x.idx
    let hf := x.facts
    let rc := (letterHandleCropDet idx).ring
    let FT := idx.T.map.F
    let n := idx.S.graph.n
    let m := idx.S.graph.m
    let gLen := rc.Ω_g.length
    let used := lhRunCropS3A1Used idx
    ⨆ (pHdr : ℕ) (pS1 : ℕ) (pS2 : ℕ) (hp2 : ℕ),
      let q0 := hp2 + 18
      let s3a := lhRunCropS3APtrsAt q0 FT gLen n m
      ⌜args = [pHdr, pS1, pS2, hp2, rc.M_out.F] ∧
        ret = hp2 + 18 + used⌝ *
      Assn.list pHdr (lhRunCropHdrList idx hf x.pCyl) *
      Assn.list pS1 x.s1.toList *
      Assn.list pS2 (x.s2.toList idx) *
      Assn.list x.s1.pLbt (tab FT idx.T.map.labN) *
      Assn.list x.s1.pT2 (mapT2Table idx.T.map.toMap) *
      Assn.list hp2 s3a.toList *
      Assn.block (q0 + 3 * FT) gLen *
      Assn.block (q0 + 3 * FT + gLen) FT *
      Assn.list s3a.pOTN (oldToNewTable idx.T.map.toMap x.side) *
      Assn.list s3a.pOutLb (nodeMapLabEnc rc.M_out) *
      Assn.free (s3a.pOutLb + rc.M_out.F) (FT - rc.M_out.F) *
      Assn.list s3a.pOutHdr [rc.outer_out, rc.hole_out]

end

private lemma lhRun_s3a2_free_list18 (p : ℕ) :
    Assn.free p 18 = Assn.list p [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

private lemma lhRun_s3a2_fits {hp2 FT gLen n m W : ℕ}
    (hSp : hp2 + 18 + (10 * FT + 3 * n + 4 * m + 5 * gLen + 10) < W) :
    let q0 := hp2 + 18
    let q1 := q0 + 10 * FT + gLen
    q0 < W ∧ q0 + FT < W ∧ q0 + 3 * FT < W ∧ q0 + 3 * FT + gLen < W ∧
    q0 + 3 * FT + gLen + FT < W ∧ q0 + 4 * FT + gLen + FT < W ∧
    q0 + 5 * FT + gLen + FT < W ∧ q0 + 6 * FT + gLen + FT < W ∧
    q0 + 7 * FT + gLen + 2 * FT < W ∧ q0 + 9 * FT + gLen + FT < W ∧
    q1 + n < W ∧ q1 + 2 * n < W ∧ q1 + 2 * n + m < W ∧ q1 + 2 * n + 2 * m < W ∧
    q1 + 2 * n + 2 * m + 2 < W ∧ q1 + 2 * n + 4 * m + 2 < W ∧
    q1 + 2 * n + 4 * m + 2 + 2 * gLen < W ∧ q1 + 2 * n + 4 * m + 2 + 3 * gLen < W ∧
    q1 + 2 * n + 4 * m + 2 + 4 * gLen < W ∧ q1 + 2 * n + 4 * m + 4 + 4 * gLen < W ∧
    q1 + 3 * n + 4 * m + 4 + 4 * gLen < W ∧ q1 + 3 * n + 4 * m + 8 + 4 * gLen < W ∧
    q1 + 3 * n + 4 * m + 8 + 4 * gLen + 2 < W ∧
    2 * FT < W ∧ 2 * m < W ∧ 2 * gLen < W := by
  dsimp only; wr_omega

private lemma lhRun_s3a2_cost_le {FT cylLen : ℕ} (hFT : 1 + 4 * FT ≤ cylLen) :
    lhRunCropPeelFinishCost FT ≤ 200 * cylLen + 200 := by
  dsimp only [lhRunCropPeelFinishCost, cropMapIdxSliceCost]; wr_omega

set_option maxHeartbeats 600000 in
public theorem lhRunCropStage3A2_meets {w : ℕ} {p : Program}
    {fn peelFinish : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage3A2 peelFinish))
    (hPF : Meets w p peelFinish ((lhRunCropPeelFinishSpec w).withCost fun x _ =>
      lhRunCropPeelFinishCost x.M.F)) :
    Meets w p fn ((lhRunCropStage3A2Spec w).withCost fun x _ =>
      lhRunCropS3A2Cost x.idx.cylEnc.length) := by
  sep_enter x with hS1Fits hpHdr hpS1 hpS2 hSpFit hPure hw10
  rcases x with ⟨idx, hf, pCyl, s1, s2, side, cycA, vInv, eInv⟩
  dsimp only [lhRunCropStage3A2Spec, Spec.withCost, lhRunCropS3A2Cost, lhRunCropS3A1Used,
    LhRunCropS3A1Pure, lhRunCropS3APtrsAt] at *
  have hFT_le := (lhRunCrop_cyl_dims idx hf).2.2.2.1
  have hpLbt := hS1Fits.1
  have hpT2 := hS1Fits.2.2.2.1
  generalize hcr_def : letterHandleCropDet idx = cr at *
  generalize hrc_def : cr.ring = rc at *
  have hHdrL : (lhRunCropHdrList idx hf pCyl).length = 19 := by simp [lhRunCropHdrList]
  have hS1L : s1.toList.length = 15 := rfl
  have hS2L : (s2.toList idx).length = 9 := rfl
  generalize hcylLen : idx.cylEnc.length = cylLen at *
  generalize hHdrList_def : lhRunCropHdrList idx hf pCyl = hdrList at *
  generalize hS1List_def : s1.toList = s1List at *
  generalize hS2List_def : s2.toList idx = s2List at *
  have hH3 : hdrList[3]'(by wr_omega) = idx.S.graph.n := by subst hdrList; rfl
  have hH4 : hdrList[4]'(by wr_omega) = idx.S.graph.m := by subst hdrList; rfl
  have hH10 : hdrList[10]'(by wr_omega) = idx.T.map.F := by subst hdrList; rfl
  have hH11 : hdrList[11]'(by wr_omega) = idx.T.outerFlag.1 := by subst hdrList; rfl
  have hL0 : s1List[0]'(by wr_omega) = s1.pLbt := by subst s1List; rfl
  have hL3 : s1List[3]'(by wr_omega) = s1.pT2 := by subst s1List; rfl
  have hB0 : s2List[0]'(by wr_omega) = rc.Ω_g.length := by
    subst s2List; exact (lhRun_s2_get0 s2 idx _).trans (by rw [hcr_def, hrc_def])
  let FT := idx.T.map.F
  let n := idx.S.graph.n
  let m := idx.S.graph.m
  let gLen := rc.Ω_g.length
  let q0 := hp2 + 18
  let q1 := q0 + 10 * FT + gLen
  let used := 10 * FT + 3 * n + 4 * m + 5 * gLen + 10
  -- Read 4 hdr + 2 s1 + 1 s2 fields
  sep_step; rw [hH3]
  sep_step; rw [hH4]
  sep_step; rw [hH10]
  sep_step; rw [hH11]
  clear hH3 hH4 hH10 hH11
  sep_step; rw [hL0]
  sep_step; rw [hL3]
  clear hL0 hL3
  sep_step; rw [hB0]
  clear hB0
  -- Pre-prove all fit bounds BEFORE pointer arithmetic
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14,
    hf15, hf16, hf17, hf18, hf19, hf20, hf21, hf22, h2FT, h2m, h2g⟩ := lhRun_s3a2_fits hSpFit
  -- Pointer arithmetic (depth 0!)
  sep_step -- q0 := hp2 + 18
  sep_step; subst pSideOut
  sep_step; rw [show hp2 + 18 + FT + 2 * FT = q0 + 3 * FT by dsimp only [q0, FT]; wr_omega] at hpCycA3; subst pCycA3
  sep_step; subst pKeptF
  sep_step; rw [show q0 + 3 * FT + gLen + FT = q0 + 4 * FT + gLen by dsimp only [FT]; wr_omega] at hpOTN; subst pOTN
  sep_step; rw [show q0 + 4 * FT + gLen + FT = q0 + 5 * FT + gLen by dsimp only [FT]; wr_omega] at hpOutT0; subst pOutT0
  sep_step; rw [show q0 + 5 * FT + gLen + FT = q0 + 6 * FT + gLen by dsimp only [FT]; wr_omega] at hpOutT1; subst pOutT1
  sep_step; rw [show q0 + 6 * FT + gLen + FT = q0 + 7 * FT + gLen by dsimp only [FT]; wr_omega] at hpOutT2; subst pOutT2
  sep_step; rw [show q0 + 7 * FT + gLen + 2 * FT = q0 + 9 * FT + gLen by dsimp only [FT]; wr_omega] at hpOutLb; subst pOutLb
  sep_step; rw [show q0 + 9 * FT + gLen + FT = q1 by dsimp only [q1, FT]; wr_omega] at hpKeptV; subst pKeptV
  sep_step; subst pVInv
  sep_step; rw [show q1 + n + n = q1 + 2 * n by dsimp only [n]; wr_omega] at hpKeptE; subst pKeptE
  sep_step; subst pEInv
  sep_step; rw [show q1 + 2 * n + m + m = q1 + 2 * n + 2 * m by dsimp only [m]; wr_omega] at hpSgG; subst pSgG
  sep_step; rw [show q1 + 2 * n + 2 * m + 2 + 2 * m = q1 + 2 * n + 4 * m + 2 by dsimp only [m]; wr_omega] at hpSgSites; subst pSgSites
  sep_step; subst pXSubA
  sep_step; rw [show q1 + 2 * n + 4 * m + 2 + 2 * gLen + gLen = q1 + 2 * n + 4 * m + 2 + 3 * gLen by dsimp only [gLen]; wr_omega] at hpYSubA; subst pYSubA
  sep_step; rw [show q1 + 2 * n + 4 * m + 2 + 3 * gLen + gLen = q1 + 2 * n + 4 * m + 2 + 4 * gLen by dsimp only [gLen]; wr_omega] at hpLensA; subst pLensA
  sep_step; rw [show q1 + 2 * n + 4 * m + 2 + 4 * gLen + 2 = q1 + 2 * n + 4 * m + 4 + 4 * gLen by wr_omega] at hpMCI0; subst pMCI0
  sep_step; rw [show q1 + 2 * n + 4 * m + 4 + 4 * gLen + n = q1 + 3 * n + 4 * m + 4 + 4 * gLen by dsimp only [n]; wr_omega] at hpMeta; subst pMeta
  sep_step; rw [show q1 + 3 * n + 4 * m + 4 + 4 * gLen + 4 = q1 + 3 * n + 4 * m + 8 + 4 * gLen by wr_omega] at hpOutHdr; subst pOutHdr
  sep_step; rw [show q1 + 3 * n + 4 * m + 8 + 4 * gLen + 2 = hp2 + 18 + used by dsimp only [used, q1, q0]; wr_omega] at hhp3a; subst hp3a
  -- Call lhRunCropPeelFinish
  have hFout_le := hPure.1
  have hside_iff := hPure.2.2.1
  have hcycAL := hPure.2.2.2.1
  have hcycAPos := hPure.2.2.2.2.1
  have hf0Lt := hPure.2.2.2.2.2.1
  have hOuterEq := hPure.2.2.2.2.2.2.1
  have hHoleEq := hPure.2.2.2.2.2.2.2.1
  have hKeptFL := hPure.2.2.2.2.2.2.2.2.1
  have hLabEq := hPure.2.2.2.2.2.2.2.2.2.1
  have hpCycA_f : q0 + 3 * FT + cycA.length < 2 ^ w := by rw [hcycAL]; exact hf3
  have hPF' := lhRun_meets_fix hPF
    ⟨idx.T.map, side, rc.sideOut_g, cycA, idx.T.outerFlag, rc.M_out.F,
      rc.outer_out, rc.hole_out, nodeMapLabEnc rc.M_out⟩
  dsimp only [lhRunCropPeelFinishSpec, Spec.withCost] at hPF'
  clear hPF
  sep_step from ()
  clear hPF' hpCycA_f hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14
    hf15 hf16 hf17 hf18 hf19 hf20 hf21 hf22 h2FT h2m h2g
  -- Write 18-word handoff table at hp2 (reducing List.set on each store)
  sep_apply (lhRun_s3a2_free_list18 hp2)
  iterate 18 (sep_step; dsimp only [List.set])
  have hCostPF : lhRunCropPeelFinishCost idx.T.map.F ≤ 200 * cylLen + 200 :=
    lhRun_s3a2_cost_le hFT_le
  rw [hcycAL]
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    LhRunCropS3APtrs.toList, lhRunCropS3APtrsAt, used, q1, q0, FT, n, m, gLen, Expr.size]
  sep_exists pHdr, pS1, pS2, hp2

end MinorDecomp
