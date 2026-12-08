/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunMainB
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Handle Driver Helper: Stage (c) (`BandAlgoLetterHandleRunMainC`)

Wraps Stage (c) (`lhRunRefine`, footprint-upgraded via `lhRunRefine_bound`) into a single helper
procedure `lhRunMainStageC` for `bandLetterHandleRun`. Calls `lhRunRefine` at `hp3`, reads
`(gn, gm, fA, ncA, fR0, ncR0, fR1, ncR1)` to compute `(pRefR0, pRefR1, hp4)`, writes
`(pRefR0, pRefR1)` at `(pOut, pOut + 1)`, and returns `hp4`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Upper bound on the heap words carved from `hp3` by Stage (c) (`lhRunRefine`). -/
noncomputable def lhRunMainStageCCap (C_strip : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  (530000 * C_strip idx.p + 6601000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)

/-- Upper bound on the total step cost of `lhRunMainStageC`. -/
noncomputable def lhRunMainStageCCostCap (C_strip : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  (32000000 * C_strip idx.p + 400015000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)

/-- Helper procedure running Stage (c) (`refineP`) at `hp3`, computing `(pRefR0, pRefR1, hp4)`,
storing `(pRefR0, pRefR1)` at `(pOut, pOut + 1)`, and returning `hp4`. -/
wram_def lhRunMainStageC (refineP : ℕ) (pCrop, hp2, pRect1, hp3, pOut) {
  pRef := refineP(pCrop, hp2, pRect1, hp3)
  gn := mem[pCrop + 4]
  gm := mem[pCrop + 5]
  fA := mem[pCrop + 6]
  ncA := mem[pCrop + 9]
  fR0 := mem[hp2 + 2]
  ncR0 := mem[hp2 + 4]
  fR1 := mem[pRect1 + 2]
  ncR1 := mem[pRect1 + 4]
  pRefR0 := pRef + 4 * fA + 66 * ncA + gn + gm + 11
  pRefR1 := pRefR0 + 4 * fR0 + 66 * ncR0 + gn + gm + 11
  hp4 := pRefR1 + 4 * fR1 + 66 * ncR1 + gn + gm + 11
  mem[pOut] := pRefR0
  mem[pOut + 1] := pRefR1
  return hp4
}

/-- Specification of `lhRunMainStageC`: consumes Stage (a)–(b) tables, two writable output cells
at `(pOut, pOut + 1)`, and `lhRunMainStageCCap C_strip idx + rem` free words at `hp3`, produces
`lhRunRefineTabs` with `po.ann.pDesc = hp3`, writes `(po.recA.pDesc, po.recB.pDesc)` at
`(pOut, pOut + 1)`, and returns `hp4` with `hp3 ≤ hp4 ≤ hp3 + lhRunMainStageCCap C_strip idx`. -/
noncomputable def lhRunMainStageCSpec (w : ℕ) (C_strip : ℕ → ℕ) :
    Spec (Lemma107Idx × LetterHandleStripOut × ℕ) where
  pre := fun (idx, st, rem) args =>
    ⨆ (ptCrop : LhRunCropPtrs) (pr0 : LhRunRectPtrs) (pr1 : LhRunRectPtrs) (hp3 : ℕ)
      (pOut : ℕ) (s1 : ℕ) (s2 : ℕ),
      ⌜args = [ptCrop.pDesc, pr0.pDesc, pr1.pDesc, hp3, pOut] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧ lhRunStripPost idx st ∧
        ptCrop.Fits idx w ∧
        pr0.Fits idx.S.graph (lhRcD idx st 0) w ∧
        pr1.Fits idx.S.graph (lhRcD idx st 1) w ∧
        pOut + 2 < 2 ^ w ∧
        (lhRcD idx st 0).M_rect.F + (lhRcD idx st 0).rectCells.length +
          ((lhRcD idx st 0).rectCells.map Cell.edges).flatten.length +
        ((lhRcD idx st 1).M_rect.F + (lhRcD idx st 1).rectCells.length +
          ((lhRcD idx st 1).rectCells.map Cell.edges).flatten.length) ≤
          lhRunMainStageBCap C_strip idx ∧
        hp3 + lhRunMainStageCCap C_strip idx + rem < 2 ^ w⌝ *
      (pOut ↦ s1) * (pOut + 1 ↦ s2) *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (lhRcD idx st 0) pr0 *
      lhRunRectTabs idx.S.graph (lhRcD idx st 1) pr1 *
      Assn.free hp3 (lhRunMainStageCCap C_strip idx + rem)
  post := fun (idx, st, rem) args ret =>
    ⨆ (ptCrop : LhRunCropPtrs) (pr0 : LhRunRectPtrs) (pr1 : LhRunRectPtrs) (hp3 : ℕ)
      (pOut : ℕ) (hp4 : ℕ) (po : LhRunRefinePtrs),
      ⌜args = [ptCrop.pDesc, pr0.pDesc, pr1.pDesc, hp3, pOut] ∧
        ret = hp4 ∧
        hp3 ≤ hp4 ∧ hp4 ≤ hp3 + lhRunMainStageCCap C_strip idx ∧
        ptCrop.Fits idx w ∧
        pr0.Fits idx.S.graph (lhRcD idx st 0) w ∧
        pr1.Fits idx.S.graph (lhRcD idx st 1) w ∧
        po.ann.pDesc = hp3 ∧
        po.Fits idx (letterHandleCropDet idx) (lhRcD idx st) w ∧
        lhRefineTabsCard idx st ≤ lhRunMainStageCCap C_strip idx⌝ *
      (pOut ↦ po.recA.pDesc) * (pOut + 1 ↦ po.recB.pDesc) *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (lhRcD idx st 0) pr0 *
      lhRunRectTabs idx.S.graph (lhRcD idx st 1) pr1 *
      lhRunRefineTabs idx (letterHandleCropDet idx) (lhRcD idx st) po *
      Assn.free hp4 rem * Assn.gc

end

section ProofC

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  cylParts encParts Lemma107Idx.cylEnc

private lemma lhRunMainC_cropDesc_get (idx : Lemma107Idx) (pt : LhRunCropPtrs)
    {CD : List ℕ} (h : pt.desc idx = CD) :
    let rc := (letterHandleCropDet idx).ring
    CD.length = 52 ∧
    CD.getD 4 0 = idx.S.graph.n ∧ CD.getD 5 0 = idx.S.graph.m ∧
    CD.getD 6 0 = rc.M_out.F ∧ CD.getD 9 0 = rc.outerCells.length := by
  subst h
  obtain ⟨hL, h4, h5, h6, h9, -, -, -⟩ := lhRunMain_cropDesc_slots idx pt
  exact ⟨hL, h4, h5, h6, h9⟩

private lemma lhRunMainC_rectDesc_get (rc : LetterCrossRectDet) (pt : LhRunRectPtrs)
    {RD : List ℕ} (h : pt.desc rc = RD) :
    RD.length = 38 ∧ RD.getD 2 0 = rc.M_rect.F ∧ RD.getD 4 0 = rc.rectCells.length := by
  subst h; exact lhRunMain_rectDesc_slots rc pt

private lemma lhRunMainC_cropFits_pDesc {idx : Lemma107Idx} {pt : LhRunCropPtrs} {w : ℕ}
    (h : pt.Fits idx w) : pt.pDesc + 52 < 2 ^ w := h.1

private lemma lhRunMainC_rectFits_pDesc {G : Graph} {rc : LetterCrossRectDet} {pt : LhRunRectPtrs}
    {w : ℕ} (h : pt.Fits G rc w) : pt.pDesc + 38 < 2 ^ w := h.1

/-- Unit-coefficient budget summary for Stage (c). -/
private lemma lhRunMainC_budgets (C_strip : ℕ → ℕ) (idx : Lemma107Idx)
    (st : LetterHandleStripOut) (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx)
    (hrcBound :
      (lhRcD idx st 0).M_rect.F + (lhRcD idx st 0).rectCells.length +
        ((lhRcD idx st 0).rectCells.map Cell.edges).flatten.length +
      ((lhRcD idx st 1).M_rect.F + (lhRcD idx st 1).rectCells.length +
        ((lhRcD idx st 1).rectCells.map Cell.edges).flatten.length) ≤
        lhRunMainStageBCap C_strip idx) :
    let rc := (letterHandleCropDet idx).ring
    LhRunCropFacts idx ∧
    bandRefineMapSpace (lhRunRefAnn idx) =
      4 * rc.M_out.F + 66 * rc.outerCells.length + idx.S.graph.n + idx.S.graph.m + 11 ∧
    bandRefineMapSpace (lhRunRefRect idx st 0) =
      4 * (lhRcD idx st 0).M_rect.F + 66 * (lhRcD idx st 0).rectCells.length +
        idx.S.graph.n + idx.S.graph.m + 11 ∧
    bandRefineMapSpace (lhRunRefRect idx st 1) =
      4 * (lhRcD idx st 1).M_rect.F + 66 * (lhRcD idx st 1).rectCells.length +
        idx.S.graph.n + idx.S.graph.m + 11 ∧
    lhRunRefineSpace idx st ≤ lhRunMainStageCCap C_strip idx ∧
    lhRunRefineCost idx st + 400 ≤ lhRunMainStageCCostCap C_strip idx ∧
    66 ≤ lhRunMainStageCCap C_strip idx := by
  obtain ⟨hf, hn_le, hm_le, -, -, -, -, -, -, -, -, hMF, hOcL, hOcE, -, -, -, -⟩ :=
    lhRunMain_crop_bounds C_strip idx hℓ hpre
  wr_set inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1
  have hinPos : 1 ≤ inSz := by wr_omega
  have hBCap : lhRunMainStageBCap C_strip idx = (8000 * C_strip idx.p + 100000) * inSz := rfl
  rw [hBCap] at hrcBound
  refine ⟨hf, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · dsimp only [lhRunRefineSpace, bandRefineMapSpace, lhRunRefAnn, lhRunRefRect, lhRunMainStageCCap]
    change _ ≤ (530000 * C_strip idx.p + 6601000) * inSz
    have h1 : (530000 * C_strip idx.p + 6601000) * inSz =
        66 * ((8000 * C_strip idx.p + 100000) * inSz) +
        2000 * (C_strip idx.p * inSz) + 1000 * inSz := by ring
    wr_omega
  · dsimp only [lhRunRefineCost, bandRefineMapCost, lhRunRefAnn, lhRunRefRect, lhRunMainStageCCostCap]
    change _ ≤ (32000000 * C_strip idx.p + 400015000) * inSz
    have h1 : (32000000 * C_strip idx.p + 400015000) * inSz =
        4000 * ((8000 * C_strip idx.p + 100000) * inSz) + 15000 * inSz := by ring
    wr_omega
  · dsimp only [lhRunMainStageCCap]
    exact Nat.le_trans (by wr_omega : 66 ≤ 6601000 * inSz)
      (Nat.mul_le_mul_right inSz (Nat.le_add_left _ _))

attribute [local irreducible] lhRunRefineSpace lhRunRefineCost lhRunMainStageBCap
  lhRunMainStageCCap lhRunMainStageCCostCap
  lhRunCropTabs lhRunRectTabs lhRunRefineTabs
  LhRunCropPtrs.Fits LhRunRectPtrs.Fits LhRunRefinePtrs.Fits lhRunStripPost

set_option maxHeartbeats 400000 in
/-- Verification of `lhRunMainStageC` against `lhRunMainStageCSpec`. -/
public theorem lhRunMainStageC_meets {w : ℕ} {p : Program} {fn refineP : ℕ} {C_strip : ℕ → ℕ}
    (hproc : p.procs[fn]? = some (lhRunMainStageC refineP))
    (hRefine : Meets w p refineP ((lhRunRefineSpec w).withCost fun x _ => lhRunRefineCost x.1 x.2)) :
    Meets w p fn ((lhRunMainStageCSpec w C_strip).withCost fun x _ =>
      lhRunMainStageCCostCap C_strip x.1) := by
  have hRefineB := lhRunRefine_bound hRefine
  clear hRefine
  sep_enter ⟨idx, st, rem⟩ with hpre hℓ hstPost hptCropF hpr0F hpr1F hpOutF hrcBound hhp3Fit
  obtain ⟨hf, hRefA_eq, hRefR0_eq, hRefR1_eq, hRefSpCap, hRefCostCap, h66Cap⟩ :=
    lhRunMainC_budgets C_strip idx st hℓ hpre hrcBound
  clear hpre hℓ hrcBound
  -- 1. Split free[hp3] and call Stage (c): lhRunRefine
  let slackC := lhRunMainStageCCap C_strip idx - lhRunRefineSpace idx st
  have hFree3 : Assn.free hp3 (lhRunMainStageCCap C_strip idx + rem) =
      Assn.free hp3 (lhRunRefineSpace idx st) *
      Assn.free (hp3 + lhRunRefineSpace idx st) rem *
      Assn.free (hp3 + lhRunRefineSpace idx st + rem) slackC := by
    have hsum : lhRunMainStageCCap C_strip idx + rem =
        lhRunRefineSpace idx st + (rem + slackC) := by dsimp only [slackC]; wr_omega
    rw [hsum, Assn.free_add', Assn.free_add', ← mul_assoc]
  sep_apply hFree3
  have hRefFit : hp3 + lhRunRefineSpace idx st < 2 ^ w := by wr_omega
  sep_step from (idx, st)
  have hRefCard : lhRefineTabsCard idx st ≤ lhRunMainStageCCap C_strip idx := by
    have h0 : lhRefineTabsCard idx st ≤ lhRunRefineSpace idx st := by assumption
    wr_omega
  clear hFree3 hRefFit hRefineB hf hstPost hptCropF hpr0F hpr1F
  -- 2. Read (gn, gm, fA, ncA, fR0, ncR0, fR1, ncR1) and compute pRefR0, pRefR1, hp4
  have hpc1_eq : ptc.pDesc = ptCrop.pDesc := (by assumption : ptCrop.pDesc = ptc.pDesc).symm
  have hpr0_eq : pr0_1.pDesc = pr0.pDesc := (by assumption : pr0.pDesc = pr0_1.pDesc).symm
  have hpr1_eq : pr1_1.pDesc = pr1.pDesc := (by assumption : pr1.pDesc = pr1_1.pDesc).symm
  sep_apply (lhRunMain_cropTabs_split_desc idx ptc)
  sep_apply (lhRunMain_rectTabs_split_desc idx.S.graph (lhRcD idx st 0) pr0_1)
  sep_apply (lhRunMain_rectTabs_split_desc idx.S.graph (lhRcD idx st 1) pr1_1)
  generalize hCD_eq : ptc.desc idx = CD
  generalize hRD0_eq : pr0_1.desc (lhRcD idx st 0) = RD0
  generalize hRD1_eq : pr1_1.desc (lhRcD idx st 1) = RD1
  obtain ⟨hCDL, hCD4, hCD5, hCD6, hCD9⟩ := lhRunMainC_cropDesc_get idx ptc hCD_eq
  obtain ⟨hRDL0, hRD0_2, hRD0_4⟩ := lhRunMainC_rectDesc_get (lhRcD idx st 0) pr0_1 hRD0_eq
  obtain ⟨hRDL1, hRD1_2, hRD1_4⟩ := lhRunMainC_rectDesc_get (lhRcD idx st 1) pr1_1 hRD1_eq
  have hpCrop52 : ptCrop.pDesc + 52 < 2 ^ w := by
    have hF : ptc.Fits idx w := by assumption
    rw [← hpc1_eq]; exact lhRunMainC_cropFits_pDesc hF
  have hpRect0_38 : pr0.pDesc + 38 < 2 ^ w := by
    have hF : pr0_1.Fits idx.S.graph (lhRcD idx st 0) w := by assumption
    rw [← hpr0_eq]; exact lhRunMainC_rectFits_pDesc hF
  have hpRect1_38 : pr1.pDesc + 38 < 2 ^ w := by
    have hF : pr1_1.Fits idx.S.graph (lhRcD idx st 1) w := by assumption
    rw [← hpr1_eq]; exact lhRunMainC_rectFits_pDesc hF
  sep_apply (show Assn.list ptc.pDesc CD = Assn.list ptCrop.pDesc CD by rw [hpc1_eq])
  sep_apply (show Assn.list pr0_1.pDesc RD0 = Assn.list pr0.pDesc RD0 by rw [hpr0_eq])
  sep_apply (show Assn.list pr1_1.pDesc RD1 = Assn.list pr1.pDesc RD1 by rw [hpr1_eq])
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hCD4' : CD[4]'(by wr_omega) = idx.S.graph.n := by rw [← List.getD_eq_getElem CD 0 (by wr_omega), hCD4]
  have hCD5' : CD[5]'(by wr_omega) = idx.S.graph.m := by rw [← List.getD_eq_getElem CD 0 (by wr_omega), hCD5]
  have hCD6' : CD[6]'(by wr_omega) = (letterHandleCropDet idx).ring.M_out.F := by
    rw [← List.getD_eq_getElem CD 0 (by wr_omega), hCD6]
  have hCD9' : CD[9]'(by wr_omega) = (letterHandleCropDet idx).ring.outerCells.length := by
    rw [← List.getD_eq_getElem CD 0 (by wr_omega), hCD9]
  have hRD0_2' : RD0[2]'(by wr_omega) = (lhRcD idx st 0).M_rect.F := by
    rw [← List.getD_eq_getElem RD0 0 (by wr_omega), hRD0_2]
  have hRD0_4' : RD0[4]'(by wr_omega) = (lhRcD idx st 0).rectCells.length := by
    rw [← List.getD_eq_getElem RD0 0 (by wr_omega), hRD0_4]
  have hRD1_2' : RD1[2]'(by wr_omega) = (lhRcD idx st 1).M_rect.F := by
    rw [← List.getD_eq_getElem RD1 0 (by wr_omega), hRD1_2]
  have hRD1_4' : RD1[4]'(by wr_omega) = (lhRcD idx st 1).rectCells.length := by
    rw [← List.getD_eq_getElem RD1 0 (by wr_omega), hRD1_4]
  have hRefSpSum : lhRunRefineSpace idx st =
      bandRefineMapSpace (lhRunRefAnn idx) + bandRefineMapSpace (lhRunRefRect idx st 0) +
      bandRefineMapSpace (lhRunRefRect idx st 1) := by unfold lhRunRefineSpace; rfl
  have hRefA_eq' : bandRefineMapSpace (lhRunRefAnn idx) =
      4 * CD[6]'(by wr_omega) + 66 * CD[9]'(by wr_omega) + CD[4]'(by wr_omega) + CD[5]'(by wr_omega) + 11 := by
    rw [hCD6', hCD9', hCD4', hCD5', hRefA_eq]
  have hRefR0_eq' : bandRefineMapSpace (lhRunRefRect idx st 0) =
      4 * RD0[2]'(by wr_omega) + 66 * RD0[4]'(by wr_omega) + CD[4]'(by wr_omega) + CD[5]'(by wr_omega) + 11 := by
    rw [hRD0_2', hRD0_4', hCD4', hCD5', hRefR0_eq]
  have hRefR1_eq' : bandRefineMapSpace (lhRunRefRect idx st 1) =
      4 * RD1[2]'(by wr_omega) + 66 * RD1[4]'(by wr_omega) + CD[4]'(by wr_omega) + CD[5]'(by wr_omega) + 11 := by
    rw [hRD1_2', hRD1_4', hCD4', hCD5', hRefR1_eq]
  clear hCD4 hCD5 hCD6 hCD9 hRD0_2 hRD0_4 hRD1_2 hRD1_4
    hCD4' hCD5' hCD6' hCD9' hRD0_2' hRD0_4' hRD1_2' hRD1_4'
    hRefA_eq hRefR0_eq hRefR1_eq hpCrop52 hpRect0_38 hpRect1_38
  sep_step; sep_step; sep_step
  sep_apply (show Assn.list ptCrop.pDesc CD * lhRunCropTabsTail idx ptc =
      lhRunCropTabs idx ptc by rw [← hpc1_eq, ← hCD_eq, lhRunMain_cropTabs_split_desc])
  sep_apply (show Assn.list pr0.pDesc RD0 * lhRunRectTabsTail idx.S.graph (lhRcD idx st 0) pr0_1 =
      lhRunRectTabs idx.S.graph (lhRcD idx st 0) pr0_1 by
        rw [← hpr0_eq, ← hRD0_eq, lhRunMain_rectTabs_split_desc])
  sep_apply (show Assn.list pr1.pDesc RD1 * lhRunRectTabsTail idx.S.graph (lhRcD idx st 1) pr1_1 =
      lhRunRectTabs idx.S.graph (lhRcD idx st 1) pr1_1 by
        rw [← hpr1_eq, ← hRD1_eq, lhRunMain_rectTabs_split_desc])
  -- 3. Store (pRefR0, pRefR1) at (pOut, pOut + 1) and return hp4
  sep_step; sep_step
  have hpR0_eq : pRefR0 = po.recA.pDesc := by
    have h0 : po.recA.pDesc = hp3 + bandRefineMapSpace (lhRunRefAnn idx) := by assumption
    wr_omega
  have hpR1_eq : pRefR1 = po.recB.pDesc := by
    have h0 : po.recB.pDesc = hp3 + bandRefineMapSpace (lhRunRefAnn idx) +
        bandRefineMapSpace (lhRunRefRect idx st 0) := by assumption
    wr_omega
  have hhp4_eq : hp4 = hp3 + lhRunRefineSpace idx st := by wr_omega
  sep_apply (show (pOut ↦ pRefR0) * (pOut + 1 ↦ pRefR1) =
      (pOut ↦ po.recA.pDesc) * (pOut + 1 ↦ po.recB.pDesc) by rw [hpR0_eq, hpR1_eq])
  refine SE.ret (v := hp3 + lhRunRefineSpace idx st) (n := 2)
    ((EvalsTo.reg 16).congr_val hhp4_eq) rfl rfl ?_
  dsimp only [lhRunMainStageCSpec]
  sep_exists ptc, pr0_1, pr1_1, hp3, pOut, (hp3 + lhRunRefineSpace idx st), po

end ProofC

end MinorDecomp
