/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunMainAux
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Handle Driver Helper: Stage (b) (`BandAlgoLetterHandleRunMainB`)

Wraps Stage (b) (`lhRunRect`, footprint-upgraded via `lhRunRect_bound`) into a single helper
procedure `lhRunMainStageB` for `bandLetterHandleRun`. Computes `hp3 = hp2 + lhRunMainRectAlloc`,
saves `pRect1` at `mem[hp1]`, keeps two scratch cells at `(hp1 + 1, hp1 + 2)` for `lhRunMainStageC`,
drops all strip-only tables into `Assn.gc`, and returns `hp3`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Upper bound on the heap words carved from `hp2` by Stage (b) (`lhRunRect`). -/
noncomputable def lhRunMainStageBCap (C_strip : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  (8000 * C_strip idx.p + 100000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)

/-- Upper bound on the total step cost of `lhRunMainStageB`. -/
noncomputable def lhRunMainStageBCostCap (C_strip : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  (2000000 * C_strip idx.p + 25002000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)

/-- Helper procedure running Stage (b) (`rectP`) at `hp2`, computing `hp3`, storing `pRect1` at
`mem[hp1]`, and returning `hp3`. -/
wram_def lhRunMainStageB (rectP : ℕ) (n, pCrop, hp1, hp2) {
  pRect1 := rectP(n, pCrop, hp1, hp2)
  gn := mem[pCrop + 4]
  gm := mem[pCrop + 5]
  ng := mem[pCrop + 10]
  mg := mem[pCrop + 11]
  tx2Len := mem[pCrop + 18]
  out2Buf := mem[hp1 + 4]
  xq2Len := mem[out2Buf]
  yq2Len := mem[out2Buf + 1]
  r2Len := mem[out2Buf + 6]
  rectSz1 := 3 + 4 * mg + 3 * ng + 2 * tx2Len
  rectSz1 := rectSz1 + xq2Len + yq2Len + r2Len
  rectSz1 := rectSz1 + gn + gm + n
  hp3 := pRect1 + 2000 * rectSz1
  mem[hp1] := pRect1
  return hp3
}

/-- Specification of `lhRunMainStageB`: consumes the Stage (a) and Stage 2a tables and
`lhRunMainStageBCap C_strip idx + rem` free words at `hp2`, drops the strip-only tables into
`Assn.gc`, writes `pr1.pDesc` at `hp1` while retaining two writable scratch words at
`(hp1 + 1, hp1 + 2)`, and returns `hp3` with `hp2 ≤ hp3 ≤ hp2 + lhRunMainStageBCap C_strip idx`. -/
noncomputable def lhRunMainStageBSpec (w : ℕ) (C_strip : ℕ → ℕ) :
    Spec (Lemma107Idx × LetterHandleStripOut × ℕ) where
  pre := fun (idx, st, rem) args =>
    let rc := (letterHandleCropDet idx).ring
    ⨆ (ptCrop : LhRunCropPtrs) (hp1 : ℕ) (mzOut : ℕ) (q1Out : ℕ) (out1Buf : ℕ)
      (q2Out : ℕ) (out2Buf : ℕ) (hp3 : ℕ) (hp2 : ℕ) (rPtr1 : ℕ) (rPtr2 : ℕ),
      ⌜args = [idx.n, ptCrop.pDesc, hp1, hp2] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧ lhRunStripPost idx st ∧
        ptCrop.Fits idx w ∧
        hp1 + 6 < 2 ^ w ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        q1Out + st.st₁.Q_orig.encode.length < 2 ^ w ∧
        out1Buf + flatBlockOutSpace rc.S_g.graph.n rc.S_g.graph.m rc.S_g.sites.length < 2 ^ w ∧
        rPtr1 + st.st₁.R_st.encode.length < 2 ^ w ∧
        q2Out + st.st₂.Q_orig.encode.length < 2 ^ w ∧
        out2Buf + flatBlockOutSpace rc.S_g.graph.n rc.S_g.graph.m rc.S_g.sites.length < 2 ^ w ∧
        rPtr2 + st.st₂.R_st.encode.length < 2 ^ w ∧
        st.st₁.R_st.encode.length + st.st₂.R_st.encode.length ≤ lhRunStripSpace C_strip idx ∧
        hp2 + lhRunMainStageBCap C_strip idx + rem < 2 ^ w⌝ *
      lhRunCropTabs idx ptCrop *
      Assn.list hp1 [mzOut, q1Out, out1Buf, q2Out, out2Buf, hp2] *
      Assn.list mzOut st.M_Z *
      Assn.list q1Out st.st₁.Q_orig.encode *
      lhRunStripHitMem out1Buf hp3 rc.S_g st.st₁ rPtr1 *
      Assn.list q2Out st.st₂.Q_orig.encode *
      lhRunStripHitMem out2Buf hp2 rc.S_g st.st₂ rPtr2 *
      Assn.free hp2 (lhRunMainStageBCap C_strip idx + rem)
  post := fun (idx, st, rem) args ret =>
    ⨆ (ptCrop : LhRunCropPtrs) (hp1 : ℕ) (hp2 : ℕ) (hp3 : ℕ)
      (pr0 : LhRunRectPtrs) (pr1 : LhRunRectPtrs) (s1 : ℕ) (s2 : ℕ),
      ⌜args = [idx.n, ptCrop.pDesc, hp1, hp2] ∧
        ret = hp3 ∧
        hp2 ≤ hp3 ∧ hp3 ≤ hp2 + lhRunMainStageBCap C_strip idx ∧
        hp1 + 6 < 2 ^ w ∧
        ptCrop.Fits idx w ∧
        pr0.pDesc = hp2 ∧ pr0.Fits idx.S.graph (lhRcD idx st 0) w ∧
        pr1.Fits idx.S.graph (lhRcD idx st 1) w ∧
        (lhRcD idx st 0).M_rect.F + (lhRcD idx st 0).rectCells.length +
          ((lhRcD idx st 0).rectCells.map Cell.edges).flatten.length +
        ((lhRcD idx st 1).M_rect.F + (lhRcD idx st 1).rectCells.length +
          ((lhRcD idx st 1).rectCells.map Cell.edges).flatten.length) ≤
          lhRunMainStageBCap C_strip idx ∧
        lhRectTabsCard idx.S.graph (lhRcD idx st 0) +
          lhRectTabsCard idx.S.graph (lhRcD idx st 1) ≤ lhRunMainStageBCap C_strip idx⌝ *
      (hp1 ↦ pr1.pDesc) * (hp1 + 1 ↦ s1) * (hp1 + 2 ↦ s2) *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (lhRcD idx st 0) pr0 *
      lhRunRectTabs idx.S.graph (lhRcD idx st 1) pr1 *
      Assn.free hp3 rem * Assn.gc

end

section ProofB

attribute [local irreducible] letterHandleCropDet letterHandleRectDet
  cylParts encParts Lemma107Idx.cylEnc

private instance lhRunMainB_affine_stripHitMem {outBuf hpEnd : ℕ} {S : Society}
    {sp : LetterStripPart} {rPtr : ℕ} :
    Affine (lhRunStripHitMem outBuf hpEnd S sp rPtr) := by
  refine ⟨?_⟩
  unfold lhRunStripHitMem; dsimp only
  repeat apply Assn.NoDebt.mul
  all_goals first
    | exact Assn.noDebt_pointsTo _ _
    | exact Assn.noDebt_list _ _
    | exact Assn.noDebt_block _ _

private instance lhRunMainB_affine_stripHitTail {outBuf hpEnd : ℕ} {S : Society}
    {sp : LetterStripPart} {rPtr : ℕ} :
    Affine (lhRunStripHitTail outBuf hpEnd S sp rPtr) :=
  ⟨lhRunMain_stripHitTail_noDebt outBuf hpEnd S sp rPtr⟩

private lemma lhRunMainB_cropDesc_get (idx : Lemma107Idx) (pt : LhRunCropPtrs)
    {CD : List ℕ} (h : pt.desc idx = CD) :
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    CD.length = 52 ∧
    CD.getD 4 0 = idx.S.graph.n ∧ CD.getD 5 0 = idx.S.graph.m ∧
    CD.getD 10 0 = rc.keptV.length ∧ CD.getD 11 0 = rc.keptE.length ∧
    CD.getD 18 0 = (cr.P_crop 1).encode.length := by
  subst h
  obtain ⟨hL, h4, h5, -, -, h10, h11, h18⟩ := lhRunMain_cropDesc_slots idx pt
  exact ⟨hL, h4, h5, h10, h11, h18⟩

private lemma lhRunMainB_cropFits_pDesc {idx : Lemma107Idx} {pt : LhRunCropPtrs} {w : ℕ}
    (h : pt.Fits idx w) : pt.pDesc + 52 < 2 ^ w := h.1

/-- Unit-coefficient budget summary for Stage (b). -/
private lemma lhRunMainB_budgets (C_strip : ℕ → ℕ) (idx : Lemma107Idx)
    (st : LetterHandleStripOut) (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx)
    (hst : lhRunStripPost idx st)
    (hR_le : st.st₁.R_st.encode.length + st.st₂.R_st.encode.length ≤ lhRunStripSpace C_strip idx) :
    let rc := (letterHandleCropDet idx).ring
    LhRunCropFacts idx ∧
    rc.keptV.length = rc.S_g.graph.n ∧ rc.keptE.length = rc.S_g.graph.m ∧
    st.st₁.XQ.length ≤ rc.S_g.sites.length ∧ st.st₁.YQ.length ≤ rc.S_g.sites.length ∧
    st.st₂.XQ.length ≤ rc.S_g.sites.length ∧ st.st₂.YQ.length ≤ rc.S_g.sites.length ∧
    st.st₁.M_V.length = rc.S_g.graph.n ∧ st.st₁.M_E.length = rc.S_g.graph.m ∧
    st.st₂.M_V.length = rc.S_g.graph.n ∧ st.st₂.M_E.length = rc.S_g.graph.m ∧
    (subOrigV rc.S_g.graph.n (markPred st.st₁.M_V)).length ≤ rc.S_g.graph.n ∧
    (maskOrigE rc.S_g.graph st.st₁.M_E).length ≤ rc.S_g.graph.m ∧
    (subOrigV rc.S_g.graph.n (markPred st.st₂.M_V)).length ≤ rc.S_g.graph.n ∧
    (maskOrigE rc.S_g.graph st.st₂.M_E).length ≤ rc.S_g.graph.m ∧
    lhRunRectSpace idx st ≤ lhRunMainRectAlloc idx st ∧
    lhRunMainRectAlloc idx st ≤ lhRunMainStageBCap C_strip idx ∧
    lhRunRectCost idx st + 400 ≤ lhRunMainStageBCostCap C_strip idx := by
  obtain ⟨hf, -, -, -, -, -, -, hKV, hKE, -, -, -, -, -, -, -, -, -⟩ :=
    lhRunMain_crop_bounds C_strip idx hℓ hpre
  obtain ⟨hX1, hY1, hX2, hY2, hMV1, hME1, hMV2, hME2, hOV1, hOE1, hOV2, hOE2,
    hSpLe, -, hAllocB, hCostB⟩ := lhRunMain_strip_rect_bounds C_strip idx st hℓ hpre hst hR_le
  wr_set inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1
  have hinPos : 1 ≤ inSz := by wr_omega
  have h400 : 400 ≤ 1000 * inSz := by wr_omega
  have hCostCap : lhRunRectCost idx st + 400 ≤ lhRunMainStageBCostCap C_strip idx := by
    have h1 := Nat.add_le_add hCostB h400
    rw [← Nat.add_mul] at h1
    refine Nat.le_trans h1 ?_
    dsimp only [lhRunMainStageBCostCap]
    exact Nat.mul_le_mul_right inSz (by wr_omega)
  exact ⟨hf, hKV, hKE, hX1, hY1, hX2, hY2, hMV1, hME1, hMV2, hME2, hOV1, hOE1, hOV2, hOE2,
    hSpLe, hAllocB, hCostCap⟩

attribute [local irreducible] lhRunRectSpace lhRunRectCost lhRunRectSz0 lhRunMainRectSz1
  lhRunMainRectAlloc lhRunStripSpace lhRunMainStageBCap lhRunMainStageBCostCap
  lhRunCropTabs lhRunRectTabs lhRunStripHitMem LhRunCropPtrs.Fits LhRunRectPtrs.Fits lhRunStripPost

set_option maxHeartbeats 400000 in
/-- Verification of `lhRunMainStageB` against `lhRunMainStageBSpec`. -/
public theorem lhRunMainStageB_meets {w : ℕ} {p : Program} {fn rectP : ℕ} {C_strip : ℕ → ℕ}
    (hproc : p.procs[fn]? = some (lhRunMainStageB rectP))
    (hRect : Meets w p rectP ((lhRunRectSpec w).withCost fun x _ => lhRunRectCost x.1 x.2)) :
    Meets w p fn ((lhRunMainStageBSpec w C_strip).withCost fun x _ =>
      lhRunMainStageBCostCap C_strip x.1) := by
  have hRectB := lhRunRect_bound hRect
  clear hRect
  sep_enter ⟨idx, st, rem⟩ with hpre hℓ hstPost hptCropF hhp1_6 hmzF hq1F hob1F hr1F
    hq2F hob2F hr2F hR_le hhp2Fit
  obtain ⟨hf, hKV, hKE, hX1, hY1, hX2, hY2, hMV1, hME1, hMV2, hME2, hOV1, hOE1, hOV2, hOE2,
    hRectSpLe, hAllocCap, hCostCap⟩ :=
    lhRunMainB_budgets C_strip idx st hℓ hpre hstPost hR_le
  -- 1. Split free[hp2] and call Stage (b): lhRunRect
  let slackB := lhRunMainStageBCap C_strip idx - lhRunMainRectAlloc idx st
  have hFree2 : Assn.free hp2 (lhRunMainStageBCap C_strip idx + rem) =
      Assn.free hp2 (lhRunRectSpace idx st) *
      Assn.free (hp2 + lhRunRectSpace idx st) (lhRunMainRectAlloc idx st - lhRunRectSpace idx st) *
      Assn.free (hp2 + lhRunMainRectAlloc idx st) rem *
      Assn.free (hp2 + lhRunMainRectAlloc idx st + rem) slackB := by
    have hsum : lhRunMainStageBCap C_strip idx + rem = lhRunRectSpace idx st +
        ((lhRunMainRectAlloc idx st - lhRunRectSpace idx st) + (rem + slackB)) := by
      dsimp only [slackB]; wr_omega
    rw [hsum, Assn.free_add', Assn.free_add', Assn.free_add', ← mul_assoc, ← mul_assoc]
    have haddr : hp2 + lhRunRectSpace idx st + (lhRunMainRectAlloc idx st - lhRunRectSpace idx st) =
        hp2 + lhRunMainRectAlloc idx st := by wr_omega
    rw [haddr]
  sep_apply hFree2
  have hob1_8 : out1Buf + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length +
      (letterHandleCropDet idx).ring.S_g.graph.n + (letterHandleCropDet idx).ring.S_g.graph.m < 2 ^ w := by
    unfold flatBlockOutSpace at hob1F; wr_omega
  have hob2_8 : out2Buf + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length +
      (letterHandleCropDet idx).ring.S_g.graph.n + (letterHandleCropDet idx).ring.S_g.graph.m < 2 ^ w := by
    unfold flatBlockOutSpace at hob2F; wr_omega
  have hRectFit : hp2 + lhRunRectSpace idx st < 2 ^ w := by wr_omega
  sep_step from (idx, st)
  have hpRect1_eq : pRect1 = hp2 + 2000 * lhRunRectSz0 idx st := by assumption
  have hrcBound :
      (lhRcD idx st 0).M_rect.F + (lhRcD idx st 0).rectCells.length +
        ((lhRcD idx st 0).rectCells.map Cell.edges).flatten.length +
      ((lhRcD idx st 1).M_rect.F + (lhRcD idx st 1).rectCells.length +
        ((lhRcD idx st 1).rectCells.map Cell.edges).flatten.length) ≤
        lhRunMainStageBCap C_strip idx := by
    have h0 : (lhRcD idx st 0).M_rect.F + (lhRcD idx st 0).rectCells.length +
          ((lhRcD idx st 0).rectCells.map Cell.edges).flatten.length +
        ((lhRcD idx st 1).M_rect.F + (lhRcD idx st 1).rectCells.length +
          ((lhRcD idx st 1).rectCells.map Cell.edges).flatten.length) ≤
        lhRunRectSpace idx st := by assumption
    wr_omega
  have hrcCard : lhRectTabsCard idx.S.graph (lhRcD idx st 0) +
      lhRectTabsCard idx.S.graph (lhRcD idx st 1) ≤ lhRunMainStageBCap C_strip idx := by
    have h0 : lhRectTabsCard idx.S.graph (lhRcD idx st 0) +
        lhRectTabsCard idx.S.graph (lhRcD idx st 1) ≤ lhRunRectSpace idx st := by assumption
    wr_omega
  clear hX1 hY1 hX2 hY2 hMV1 hME1 hMV2 hME2 hOV1 hOE1 hOV2 hOE2
    hmzF hq1F hob1F hr1F hq2F hob2F hr2F hR_le hob1_8 hob2_8 hRectFit hFree2 hRectB hpre hℓ hf
  -- 2. Read (gn, gm, ng, mg, tx2Len, out2Buf, xq2Len, yq2Len, r2Len) and compute hp3
  have hpc_eq : ptCrop_1.pDesc = ptCrop.pDesc := (by assumption : ptCrop.pDesc = ptCrop_1.pDesc).symm
  sep_apply (lhRunMain_cropTabs_split_desc idx ptCrop_1)
  sep_apply (lhRunMain_stripHit_split_hdr out2Buf_1 newHp (letterHandleCropDet idx).ring.S_g st.st₂ rPtr2_1)
  generalize hCD_eq : ptCrop_1.desc idx = CD
  obtain ⟨hCDL, hCD4, hCD5, hCD10, hCD11, hCD18⟩ := lhRunMainB_cropDesc_get idx ptCrop_1 hCD_eq
  have hpCrop52 : ptCrop.pDesc + 52 < 2 ^ w := by
    have hF : ptCrop_1.Fits idx w := by assumption
    rw [← hpc_eq]; exact lhRunMainB_cropFits_pDesc hF
  sep_apply (show Assn.list ptCrop_1.pDesc CD = Assn.list ptCrop.pDesc CD by rw [hpc_eq])
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hout2Buf_2
  subst out2Buf_2
  sep_step; sep_step; sep_step
  subst xq2Len; subst yq2Len; subst r2Len
  have hCD4' : CD[4]'(by wr_omega) = idx.S.graph.n := by rw [← List.getD_eq_getElem CD 0 (by wr_omega), hCD4]
  have hCD5' : CD[5]'(by wr_omega) = idx.S.graph.m := by rw [← List.getD_eq_getElem CD 0 (by wr_omega), hCD5]
  have hCD10' : CD[10]'(by wr_omega) = (letterHandleCropDet idx).ring.S_g.graph.n := by
    rw [← List.getD_eq_getElem CD 0 (by wr_omega), hCD10, hKV]
  have hCD11' : CD[11]'(by wr_omega) = (letterHandleCropDet idx).ring.S_g.graph.m := by
    rw [← List.getD_eq_getElem CD 0 (by wr_omega), hCD11, hKE]
  have hCD18' : CD[18]'(by wr_omega) = ((letterHandleCropDet idx).P_crop 1).encode.length := by
    rw [← List.getD_eq_getElem CD 0 (by wr_omega), hCD18]
  have hRectSz1Eq : 3 + 4 * CD[11]'(by wr_omega) +
      3 * CD[10]'(by wr_omega) + 2 * CD[18]'(by wr_omega) +
      st.st₂.XQ.length + st.st₂.YQ.length + st.st₂.R_st.encode.length +
      CD[4]'(by wr_omega) + CD[5]'(by wr_omega) + idx.n = lhRunMainRectSz1 idx st := by
    rw [hCD4', hCD5', hCD10', hCD11', hCD18']; unfold lhRunMainRectSz1; rfl
  have hAllocDef : lhRunMainRectAlloc idx st =
      2000 * lhRunRectSz0 idx st + 2000 * lhRunMainRectSz1 idx st := by
    unfold lhRunMainRectAlloc; rfl
  clear hCD4 hCD5 hCD10 hCD11 hCD18 hCD4' hCD5' hCD10' hCD11' hCD18' hKV hKE
  sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.list ptCrop.pDesc CD * lhRunCropTabsTail idx ptCrop_1 =
      lhRunCropTabs idx ptCrop_1 by rw [← hpc_eq, ← hCD_eq, lhRunMain_cropTabs_split_desc])
  -- 3. Store pRect1 at mem[hp1] and return hp3
  sep_apply (show Assn.list hp1 [mzOut_1, q1Out_1, out1Buf_1, q2Out_1, out2Buf_1, newHp] =
      (hp1 ↦ mzOut_1) * (hp1 + 1 ↦ q1Out_1) * (hp1 + 2 ↦ out1Buf_1) *
      Assn.list (hp1 + 3) [q2Out_1, out2Buf_1, newHp] by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc])
  sep_step
  have hhp3v_eq : hp3_2 = hp2 + lhRunMainRectAlloc idx st := by wr_omega
  have hpr1_eq : pr1.pDesc = pRect1 := by
    have h0 : pr1.pDesc = hp2 + 2000 * lhRunRectSz0 idx st := by assumption
    wr_omega
  sep_apply (show (hp1 ↦ pRect1) = (hp1 ↦ pr1.pDesc) by rw [hpr1_eq])
  refine SE.ret (v := hp2 + lhRunMainRectAlloc idx st) (n := 2)
    ((EvalsTo.reg 15).congr_val hhp3v_eq) rfl rfl ?_
  dsimp only [lhRunMainStageBSpec]
  sep_exists ptCrop_1, hp1, hp2, (hp2 + lhRunMainRectAlloc idx st), pr0, pr1, q1Out_1, out1Buf_1

end ProofB

end MinorDecomp
