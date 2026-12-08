/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunMainAux
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stages (b) + (c) Driver (`lcRunMainStageBC`)

Two-call sub-procedure of `bandLetterCrossRun` running Stage (b) (`lcRunRect`) followed by
Stage (c) (`lcRunRefine`):

- `lcRunMainStageBC`: reads `(mzOut, qOut, outBuf)` from `hp1`, calls `rectP` at `hp2`, computes
  `hp3 := hp2 + lcRunMainRectAlloc idx st` via 2-term arithmetic steps, calls `refineP` at `hp3`,
  computes `hp4 := hp3 + lcRunRefineSpace idx st`, stores `pRef` at `hp1`, and returns `hp4`.
- `lcRunMainStageBCSpec`: takes a strip-independent linear heap cap `lcRunMainStageBCCap C_strip idx`
  and cost cap `lcRunMainStageBCCostCap C_strip idx` (using the footprint bound from `lcRunRect_bound`
  internally to bound Stage (c) after Stage (b) runs); delivers `lcRunCropTabs`, `lcRunRectTabs`,
  `lcRunRefineTabs`, `(hp1 ↦ ptRef.pDesc)`, `hp2 ≤ ret ≤ hp2 + lcRunMainStageBCCap C_strip idx`,
  and `Assn.free ret rem`.
- `lcRunMainStageBC_meets`: verifies `lcRunMainStageBC` with explicit linear space and cost.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Linear heap-space cap (independent of `st` and `rc2`) for `lcRunMainStageBC`. -/
noncomputable def lcRunMainStageBCCap (C_strip : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  (670000 * C_strip idx.p + 4025000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)

/-- Explicit linear time-cost cap (independent of `st` and `rc2`) for `lcRunMainStageBC`. -/
noncomputable def lcRunMainStageBCCostCap (C_strip : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  (42500000 * C_strip idx.p + 255215000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)

/-- Sub-procedure of `bandLetterCrossRun` executing Stage (b) (`rectP`) and Stage (c) (`refineP`).
Stores `pRef` at `hp1` and returns `hp4 = hp2 + lcRunMainRectAlloc idx st + lcRunRefineSpace idx st`. -/
wram_def lcRunMainStageBC (rectP refineP : ℕ) (n, gn, gm, pCrop, hp1, hp2) {
  mzOut := mem[hp1]
  qOut := mem[hp1 + 1]
  outBuf := mem[hp1 + 2]
  pRect := rectP(n, gn, gm, pCrop, mzOut, qOut, outBuf, hp2)
  ng := mem[pCrop + 37]
  mg := mem[pCrop + 38]
  txLen := mem[pCrop + 42]
  xqLen := mem[outBuf]
  yqLen := mem[outBuf + 1]
  rLen := mem[outBuf + 6]
  s := 3 + 4 * mg
  s := s + 3 * ng
  s := s + 2 * txLen
  s := s + xqLen
  s := s + yqLen
  s := s + rLen
  s := s + gn
  s := s + gm
  s := s + n
  hp3 := hp2 + 38 + 2000 * s
  pRef := refineP(gn, gm, pCrop, pRect, hp3)
  fA := mem[pCrop + 34]
  ncA := mem[pCrop + 35]
  fR := mem[pRect + 24]
  ncR := mem[pRect + 26]
  hp4 := hp3 + 38
  hp4 := hp4 + 4 * fA
  hp4 := hp4 + 66 * ncA
  hp4 := hp4 + 4 * fR
  hp4 := hp4 + 66 * ncR
  hp4 := hp4 + 2 * gn
  hp4 := hp4 + 2 * gm
  mem[hp1] := pRef
  return hp4
}

/-- Specification of `lcRunMainStageBC`. -/
noncomputable def lcRunMainStageBCSpec (w : ℕ) (C_strip : ℕ → ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × ℕ) where
  pre := fun (idx, st, rem) args =>
    let cr := letterCrossCropDet idx
    ⨆ (ptCrop : LcRunCropPtrs) (hp1 : ℕ) (hp2 : ℕ) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ)
      (rPtr : ℕ),
      ⌜args = [idx.n, idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, hp1, hp2] ∧
        idx.ℓ = .crosscap ∧ Lemma107Pre wallBandStepD idx ∧ LcRunValidStrip idx st ∧
        st.R_st.encode.length ≤ lcRunStripSpace C_strip idx ∧
        ptCrop.Fits idx w ∧
        hp1 + 4 < 2 ^ w ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        qOut + st.Q_orig.encode.length < 2 ^ w ∧
        outBuf + flatBlockOutSpace cr.S_g.graph.n cr.S_g.graph.m cr.S_g.sites.length < 2 ^ w ∧
        rPtr + st.R_st.encode.length < 2 ^ w ∧
        hp2 + lcRunMainStageBCCap C_strip idx + rem < 2 ^ w⌝ *
      lcRunCropTabs idx ptCrop *
      Assn.list hp1 [mzOut, qOut, outBuf, hp2] *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      lcRunStripHitMem outBuf hp2 cr.S_g st rPtr *
      Assn.free hp2 (lcRunMainStageBCCap C_strip idx + rem)
  post := fun (idx, st, rem) args ret =>
    ⨆ (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs)
      (hp1 : ℕ) (hp2 : ℕ),
      ⌜args = [idx.n, idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, hp1, hp2] ∧
        ptCrop.Fits idx w ∧
        ptRect.pDesc = hp2 ∧ ptRect.Fits idx st w ∧
        ptRef.Fits idx st w ∧
        hp2 ≤ ret ∧ ret ≤ hp2 + lcRunMainStageBCCap C_strip idx ∧
        lcRectTabsCard idx st + lcRefineTabsCard idx st ≤ lcRunMainStageBCCap C_strip idx⌝ *
      lcRunCropTabs idx ptCrop *
      lcRunRectTabs idx st ptRect *
      lcRunRefineTabs idx st ptRef *
      (hp1 ↦ ptRef.pDesc) *
      Assn.free ret rem * Assn.gc

end

section StageBCProof

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  lcRunRectSpace lcRunRectCost lcRunRefineSpace lcRunRefineCost
  lcRunMainRectAlloc lcRunMainRectSz lcRunStripSpace
  cylParts encParts Lemma107Idx.cylEnc

private instance lcRunBC_affine_stripHitTail {outBuf newHp : ℕ} {S : Society}
    {st : LetterCrossStripOut} {rPtr : ℕ} :
    Affine (lcRunStripHitTail outBuf newHp S st rPtr) :=
  ⟨lcRunMain_stripHitTail_noDebt outBuf newHp S st rPtr⟩

private lemma lcRunBC_lin (a b c x : ℕ) : (a * c + b) * x = a * (c * x) + b * x := by ring

private lemma lcRunBC_cropDesc_get (idx : Lemma107Idx) (pt : LcRunCropPtrs)
    {CD : List ℕ} (h : lcRunCropDesc idx pt = CD) :
    let cr := letterCrossCropDet idx
    CD.length = 46 ∧
    CD.getD 34 0 = cr.M_out.F ∧ CD.getD 35 0 = cr.outerCells.length ∧
    CD.getD 37 0 = cr.S_g.graph.n ∧ CD.getD 38 0 = cr.S_g.graph.m ∧
    CD.getD 42 0 = cr.P_crop.encode.length := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma lcRunBC_rectDesc_get (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) {RD : List ℕ} (h : lcRunRectDesc idx st pt = RD) :
    let rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st
    RD.length = 38 ∧
    RD.getD 24 0 = rc2.M_rect.F ∧ RD.getD 26 0 = rc2.rectCells.length := by
  subst h; exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
/-- Verification of `lcRunMainStageBC` with explicit strip-independent linear space and cost caps. -/
public theorem lcRunMainStageBC_meets {w : ℕ} {p : Program} {fn rectP refineP : ℕ}
    {C_strip : ℕ → ℕ}
    (hproc : p.procs[fn]? = some (lcRunMainStageBC rectP refineP))
    (hRect : Meets w p rectP ((lcRunRectSpec w).withCost fun x _ => lcRunRectCost x.1 x.2))
    (hRefine : Meets w p refineP ((lcRunRefineSpec w).withCost fun x _ => lcRunRefineCost x.1 x.2)) :
    Meets w p fn ((lcRunMainStageBCSpec w C_strip).withCost fun x _ =>
      lcRunMainStageBCCostCap C_strip x.1) := by
  have hRectB := lcRunRect_bound hRect
  have hRefineB := lcRunRefine_bound hRefine
  clear hRect hRefine
  sep_enter ⟨idx, st, rem⟩ with hℓ hpre hval hR_le hptCF hhp1_4 hmzF hqF hobF hrF hhp2Fit
  have hcf := lcRunCropFacts_of idx hℓ hpre
  obtain ⟨hsf, hRefA, hRefR, hXle, hYle, hOVle, hOEle, hRectSpLe, hRectSzB, hRectAllocB,
    hRectCostB⟩ := lcRunMain_strip_rect_bounds C_strip idx st hℓ hpre hval hR_le
  have hRectAllocB0 := hRectAllocB
  have hCapEq : lcRunMainStageBCCap C_strip idx =
      670000 * (C_strip idx.p * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) +
      4025000 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    unfold lcRunMainStageBCCap; exact lcRunBC_lin _ _ _ _
  have hCostCapEq : lcRunMainStageBCCostCap C_strip idx =
      42500000 * (C_strip idx.p * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)) +
      255215000 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    unfold lcRunMainStageBCCostCap; exact lcRunBC_lin _ _ _ _
  rw [lcRunBC_lin] at hRectSzB hRectAllocB hRectCostB
  -- 1. Read (mzOut, qOut, outBuf) from hp1 and call rectP
  sep_step; sep_step; sep_step
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hmzOut_1 hqOut_1 houtBuf_1
  subst mzOut_1; subst qOut_1; subst outBuf_1
  let rem1 := lcRunMainStageBCCap C_strip idx + rem - lcRunMainRectAlloc idx st
  have hFree0 : Assn.free hp2 (lcRunMainStageBCCap C_strip idx + rem) =
      Assn.free hp2 (lcRunRectSpace idx st) *
      Assn.free (hp2 + lcRunRectSpace idx st) (lcRunMainRectAlloc idx st - lcRunRectSpace idx st) *
      Assn.free (hp2 + lcRunMainRectAlloc idx st) rem1 := by
    have hsum : lcRunMainStageBCCap C_strip idx + rem =
        lcRunRectSpace idx st + ((lcRunMainRectAlloc idx st - lcRunRectSpace idx st) + rem1) := by
      wr_omega
    rw [hsum, Assn.free_add', Assn.free_add', ← mul_assoc]
    have ha1 : hp2 + lcRunRectSpace idx st + (lcRunMainRectAlloc idx st - lcRunRectSpace idx st) =
        hp2 + lcRunMainRectAlloc idx st := by wr_omega
    rw [ha1]
  sep_apply hFree0
  have hRectFit : hp2 + lcRunRectSpace idx st < 2 ^ w := by wr_omega
  sep_step from (idx, st)
  have hrcBound :
      (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect.F +
      (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells.length +
      ((letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells.map Cell.edges).flatten.length ≤
        lcRunRectSpace idx st := by assumption
  have hRectCard : lcRectTabsCard idx st ≤ lcRunRectSpace idx st := by assumption
  -- 2. Read (ng, mg, txLen, xqLen, yqLen, rLen) and compute hp3
  have hpc_eq : ptCrop_1.pDesc = ptCrop.pDesc := (by assumption : ptCrop.pDesc = ptCrop_1.pDesc).symm
  sep_apply (lcRunMain_cropTabs_split_desc idx ptCrop_1)
  sep_apply (lcRunMain_stripHit_split_hdr outBuf newHp (letterCrossCropDet idx).S_g st rPtr_1)
  generalize hCD_eq : lcRunCropDesc idx ptCrop_1 = CD
  obtain ⟨hCDL, -, -, hCD37, hCD38, hCD42⟩ := lcRunBC_cropDesc_get idx ptCrop_1 hCD_eq
  have hpCrop46 : ptCrop.pDesc + 46 < 2 ^ w := by
    have hF : ptCrop_1.Fits idx w := by assumption
    rw [← hpc_eq]; exact hF.1
  sep_apply (show Assn.list ptCrop_1.pDesc CD = Assn.list ptCrop.pDesc CD by rw [hpc_eq])
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst xqLen; subst yqLen; subst rLen
  have hCD37' : CD[37]'(by wr_omega) = (letterCrossCropDet idx).S_g.graph.n := by
    rw [← List.getD_eq_getElem CD 0 (by wr_omega), hCD37]
  have hCD38' : CD[38]'(by wr_omega) = (letterCrossCropDet idx).S_g.graph.m := by
    rw [← List.getD_eq_getElem CD 0 (by wr_omega), hCD38]
  have hCD42' : CD[42]'(by wr_omega) = (letterCrossCropDet idx).P_crop.encode.length := by
    rw [← List.getD_eq_getElem CD 0 (by wr_omega), hCD42]
  have hAllocDef : lcRunMainRectAlloc idx st = 38 + 2000 * lcRunMainRectSz idx st := by
    unfold lcRunMainRectAlloc; rfl
  have hSzDef : lcRunMainRectSz idx st =
      3 + 4 * CD[38]'(by wr_omega) + 3 * CD[37]'(by wr_omega) + 2 * CD[42]'(by wr_omega) +
      st.XQ.length + st.YQ.reverse.length + st.R_st.encode.length +
      idx.S.graph.n + idx.S.graph.m + idx.n := by
    rw [hCD37', hCD38', hCD42']; unfold lcRunMainRectSz; dsimp only; rw [List.length_reverse]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.list ptCrop.pDesc CD * lcRunCropTabsTail idx ptCrop_1 =
      lcRunCropTabs idx ptCrop_1 by rw [← hpc_eq, ← hCD_eq, lcRunMain_cropTabs_split_desc])
  -- 3. Bound Stage (c) using `hrcBound`, split remaining free heap, and call refineP
  obtain ⟨hRefSpEq, hRefSpB, hRefCostB⟩ :=
    lcRunMain_refine_bounds C_strip idx st hℓ hpre hrcBound (hRectSpLe.trans hRectAllocB0)
  rw [lcRunBC_lin] at hRefSpB hRefCostB
  let hp4v := hp2 + lcRunMainRectAlloc idx st + lcRunRefineSpace idx st
  let slack := rem1 - (lcRunRefineSpace idx st + rem)
  have hFree1 : Assn.free (hp2 + lcRunMainRectAlloc idx st) rem1 =
      Assn.free (hp2 + lcRunMainRectAlloc idx st) (lcRunRefineSpace idx st) *
      Assn.free hp4v rem * Assn.free (hp4v + rem) slack := by
    have hsum : rem1 = lcRunRefineSpace idx st + (rem + slack) := by wr_omega
    rw [hsum, Assn.free_add', Assn.free_add', ← mul_assoc]
  sep_apply hFree1
  have hRefFit : hp2 + lcRunMainRectAlloc idx st + lcRunRefineSpace idx st < 2 ^ w := by wr_omega
  sep_step from (idx, st)
  have hRefCard : lcRefineTabsCard idx st ≤ lcRunRefineSpace idx st := by assumption
  -- 4. Read (fA, ncA, fR, ncR) and compute hp4 = hp4v
  have hpc2_eq : ptCrop_2.pDesc = ptCrop.pDesc := (by assumption : ptCrop.pDesc = ptCrop_2.pDesc).symm
  have hpr2_eq : ptRect_1.pDesc = hp2 := (by assumption : hp2 = ptRect_1.pDesc).symm
  sep_apply (lcRunMain_cropTabs_split_desc idx ptCrop_2)
  sep_apply (lcRunMain_rectTabs_split_desc idx st ptRect_1)
  generalize hCD1_eq : lcRunCropDesc idx ptCrop_2 = CD1
  generalize hRD1_eq : lcRunRectDesc idx st ptRect_1 = RD1
  obtain ⟨hCDL1, hCD1_34, hCD1_35, -, -, -⟩ := lcRunBC_cropDesc_get idx ptCrop_2 hCD1_eq
  obtain ⟨hRDL1, hRD1_24, hRD1_26⟩ := lcRunBC_rectDesc_get idx st ptRect_1 hRD1_eq
  have hpCrop2_46 : ptCrop.pDesc + 46 < 2 ^ w := by
    have hF : ptCrop_2.Fits idx w := by assumption
    rw [← hpc2_eq]; exact hF.1
  have hpRect2_38 : hp2 + 38 < 2 ^ w := by
    have hF : ptRect_1.Fits idx st w := by assumption
    rw [← hpr2_eq]; exact hF.1
  sep_apply (show Assn.list ptCrop_2.pDesc CD1 = Assn.list ptCrop.pDesc CD1 by rw [hpc2_eq])
  sep_apply (show Assn.list ptRect_1.pDesc RD1 = Assn.list hp2 RD1 by rw [hpr2_eq])
  sep_step; sep_step; sep_step; sep_step
  have hCD1_34' : CD1[34]'(by wr_omega) = (letterCrossCropDet idx).M_out.F := by
    rw [← List.getD_eq_getElem CD1 0 (by wr_omega), hCD1_34]
  have hCD1_35' : CD1[35]'(by wr_omega) = (letterCrossCropDet idx).outerCells.length := by
    rw [← List.getD_eq_getElem CD1 0 (by wr_omega), hCD1_35]
  have hRD1_24' : RD1[24]'(by wr_omega) = (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect.F := by
    rw [← List.getD_eq_getElem RD1 0 (by wr_omega), hRD1_24]
  have hRD1_26' : RD1[26]'(by wr_omega) = (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells.length := by
    rw [← List.getD_eq_getElem RD1 0 (by wr_omega), hRD1_26]
  have hRefSpEq' : lcRunRefineSpace idx st =
      38 + 4 * CD1[34]'(by wr_omega) + 66 * CD1[35]'(by wr_omega) +
      4 * RD1[24]'(by wr_omega) + 66 * RD1[26]'(by wr_omega) +
      2 * idx.S.graph.n + 2 * idx.S.graph.m := by
    rw [hCD1_34', hCD1_35', hRD1_24', hRD1_26']; exact hRefSpEq
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.list ptCrop.pDesc CD1 * lcRunCropTabsTail idx ptCrop_2 =
      lcRunCropTabs idx ptCrop_2 by rw [← hpc2_eq, ← hCD1_eq, lcRunMain_cropTabs_split_desc])
  sep_apply (show Assn.list hp2 RD1 * lcRunRectTabsTail idx st ptRect_1 =
      lcRunRectTabs idx st ptRect_1 by rw [← hpr2_eq, ← hRD1_eq, lcRunMain_rectTabs_split_desc])
  -- 5. Store pRef at hp1 and return hp4v
  sep_apply (show Assn.list hp1 [mzOut, qOut, outBuf, hp2] =
      (hp1 ↦ mzOut) * Assn.list (hp1 + 1) [qOut, outBuf, hp2] by simp [Assn.list_cons])
  sep_step
  refine SE.ret (v := hp4v) (n := 2)
    ((EvalsTo.reg 23).congr_val (show hp4_5 = hp4v by dsimp only [hp4v]; wr_omega)) rfl rfl ?_
  dsimp only [lcRunMainStageBCSpec]
  sep_exists ptCrop_2, ptRect_1, ptRef, hp1, hp2

end StageBCProof

end MinorDecomp
