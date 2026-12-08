/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunMainFootprintBase
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Heap Footprint Bounds for Handle Stages 2a, (b), and (c) (`BandAlgoLetterHandleRunMainFootprint`)

Uses `tri_dom_sub` and the handle table footprint lemmas in `BandAlgoLetterHandleRunMainFootprintBase`
to strengthen the specs of `lhRunStrip`, `lhRunRect`, and `lhRunRefine`:

- `lhRunStrip_bound`: derives `0 < rem → hp ≤ newHp`, `rPtr1 + st.st₁.R_st.encode.length < 2 ^ w`,
  `rPtr2 + st.st₂.R_st.encode.length < 2 ^ w`, and
  `st.st₁.R_st.encode.length + st.st₂.R_st.encode.length ≤ lhRunStripSpace C idx`.
- `lhRunRect_bound`: derives `ptCrop.Fits idx w` and the combined `M_rect.F + rectCells.length +
  (rectCells.map Cell.edges).flatten.length` bound for both families `0, 1` against
  `lhRunRectSpace idx st`.
- `lhRunRefine_bound`: derives `ptc.Fits idx w ∧ pr0.Fits ... w ∧ pr1.Fits ... w` in `post`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Strengthened Stage 2a, (b), and (c) Specifications -/

/-- `lhRunStripSpec` strengthened with `0 < rem → hp ≤ newHp`, both rendition-pointer fits, and
the combined rendition-length bound against `lhRunStripSpace C idx`. -/
noncomputable def lhRunStripBoundSpec (w : ℕ) (C : ℕ → ℕ) :
    Spec (Lemma107Idx × LhRunInputPtrs × LhRunCropPtrs × ℕ) where
  pre := (lhRunStripSpec w C).pre
  post := fun (idx, ptIn, ptCrop, rem) args ret =>
    ⨆ (hp : ℕ) (mzOut : ℕ) (q1Out : ℕ) (out1Buf : ℕ) (q2Out : ℕ) (out2Buf : ℕ)
      (hp3 : ℕ) (newHp : ℕ) (rPtr1 : ℕ) (rPtr2 : ℕ) (st : LetterHandleStripOut),
      let cr := letterHandleCropDet idx
      let rc := cr.ring
      let ng := rc.S_g.graph.n
      let mg := rc.S_g.graph.m
      let sLen := rc.S_g.sites.length
      let tx1Len := (cr.P_crop 0).encode.length
      let tx2Len := (cr.P_crop 1).encode.length
      ⌜args = [idx.p, idx.n, ptCrop.pDesc, hp] ∧
        ret = newHp ∧
        hp + 6 < 2 ^ w ∧
        mzOut = hp + 6 ∧
        q1Out = mzOut + ng ∧
        out1Buf = q1Out + tx1Len ∧
        q2Out = out1Buf + flatBlockOutSpace ng mg sLen ∧
        out2Buf = q2Out + tx2Len ∧
        hp3 ≤ hp + lhRunStripSpace C idx ∧
        (0 < rem → hp ≤ newHp) ∧
        newHp ≤ hp + lhRunStripSpace C idx ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        q1Out + st.st₁.Q_orig.encode.length < 2 ^ w ∧
        out1Buf + 8 + 2 * sLen + ng + mg < 2 ^ w ∧
        q2Out + st.st₂.Q_orig.encode.length < 2 ^ w ∧
        out2Buf + 8 + 2 * sLen + ng + mg < 2 ^ w ∧
        rPtr1 + st.st₁.R_st.encode.length < 2 ^ w ∧
        rPtr2 + st.st₂.R_st.encode.length < 2 ^ w ∧
        st.st₁.R_st.encode.length + st.st₂.R_st.encode.length ≤ lhRunStripSpace C idx ∧
        lhRunStripPost idx st⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      Assn.list hp [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
      Assn.list mzOut st.M_Z *
      Assn.list q1Out st.st₁.Q_orig.encode *
      Assn.block (q1Out + st.st₁.Q_orig.encode.length) (tx1Len - st.st₁.Q_orig.encode.length) *
      lhRunStripHitMem out1Buf hp3 rc.S_g st.st₁ rPtr1 *
      Assn.list q2Out st.st₂.Q_orig.encode *
      Assn.block (q2Out + st.st₂.Q_orig.encode.length) (tx2Len - st.st₂.Q_orig.encode.length) *
      lhRunStripHitMem out2Buf newHp rc.S_g st.st₂ rPtr2 *
      Assn.free newHp rem

/-- `lhRunRectSpec` strengthened with `ptCrop.Fits idx w` and the combined footprint bound for both
rectangles `lhRcD idx st 0` and `lhRcD idx st 1`. -/
noncomputable def lhRunRectBoundSpec (w : ℕ) : Spec (Lemma107Idx × LetterHandleStripOut) where
  pre := fun (idx, st) args =>
    let rc := (letterHandleCropDet idx).ring
    let ng := rc.S_g.graph.n
    let mg := rc.S_g.graph.m
    let sLen := rc.S_g.sites.length
    ⨆ (ptCrop : LhRunCropPtrs) (pStripDesc : ℕ) (mzOut : ℕ) (q1Out : ℕ) (out1Buf : ℕ)
      (q2Out : ℕ) (out2Buf : ℕ) (hp3 : ℕ) (newHp : ℕ) (rPtr1 : ℕ) (rPtr2 : ℕ) (hp : ℕ),
      ⌜args = [idx.n, ptCrop.pDesc, pStripDesc, hp] ∧
        LhRunCropFacts idx ∧
        lhRunStripPost idx st ∧
        ptCrop.Fits idx w ∧
        pStripDesc + 6 < 2 ^ w ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        q1Out + st.st₁.Q_orig.encode.length < 2 ^ w ∧
        out1Buf + flatBlockOutSpace ng mg sLen < 2 ^ w ∧
        rPtr1 + st.st₁.R_st.encode.length < 2 ^ w ∧
        q2Out + st.st₂.Q_orig.encode.length < 2 ^ w ∧
        out2Buf + flatBlockOutSpace ng mg sLen < 2 ^ w ∧
        rPtr2 + st.st₂.R_st.encode.length < 2 ^ w ∧
        st.st₁.XQ.length ≤ sLen ∧ st.st₁.YQ.length ≤ sLen ∧
        st.st₂.XQ.length ≤ sLen ∧ st.st₂.YQ.length ≤ sLen ∧
        st.st₁.M_V.length = ng ∧ st.st₁.M_E.length = mg ∧
        st.st₂.M_V.length = ng ∧ st.st₂.M_E.length = mg ∧
        (subOrigV ng (markPred st.st₁.M_V)).length ≤ ng ∧
        (maskOrigE rc.S_g.graph st.st₁.M_E).length ≤ mg ∧
        (subOrigV ng (markPred st.st₂.M_V)).length ≤ ng ∧
        (maskOrigE rc.S_g.graph st.st₂.M_E).length ≤ mg ∧
        hp + lhRunRectSpace idx st < 2 ^ w⌝ *
      lhRunCropTabs idx ptCrop *
      Assn.list pStripDesc [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
      Assn.list mzOut st.M_Z *
      Assn.list q1Out st.st₁.Q_orig.encode *
      lhRunStripHitMem out1Buf hp3 rc.S_g st.st₁ rPtr1 *
      Assn.list q2Out st.st₂.Q_orig.encode *
      lhRunStripHitMem out2Buf newHp rc.S_g st.st₂ rPtr2 *
      Assn.free hp (lhRunRectSpace idx st)
  post := fun (idx, st) args ret =>
    let rc := (letterHandleCropDet idx).ring
    let rc0 := lhRcD idx st 0
    let rc1 := lhRcD idx st 1
    ⨆ (ptCrop : LhRunCropPtrs) (pStripDesc : ℕ) (mzOut : ℕ) (q1Out : ℕ) (out1Buf : ℕ)
      (q2Out : ℕ) (out2Buf : ℕ) (hp3 : ℕ) (newHp : ℕ) (rPtr1 : ℕ) (rPtr2 : ℕ) (hp : ℕ)
      (pr0 : LhRunRectPtrs) (pr1 : LhRunRectPtrs),
      ⌜args = [idx.n, ptCrop.pDesc, pStripDesc, hp] ∧
        ret = hp + 2000 * lhRunRectSz0 idx st ∧
        ptCrop.Fits idx w ∧
        pr0.pDesc = hp ∧
        pr1.pDesc = hp + 2000 * lhRunRectSz0 idx st ∧
        pr0.Fits idx.S.graph rc0 w ∧
        pr1.Fits idx.S.graph rc1 w ∧
        rc0.M_rect.F + rc0.rectCells.length + (rc0.rectCells.map Cell.edges).flatten.length +
          (rc1.M_rect.F + rc1.rectCells.length + (rc1.rectCells.map Cell.edges).flatten.length) ≤
          lhRunRectSpace idx st ∧
        lhRectTabsCard idx.S.graph rc0 + lhRectTabsCard idx.S.graph rc1 ≤
          lhRunRectSpace idx st⌝ *
      lhRunCropTabs idx ptCrop *
      Assn.list pStripDesc [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
      Assn.list mzOut st.M_Z *
      Assn.list q1Out st.st₁.Q_orig.encode *
      lhRunStripHitMem out1Buf hp3 rc.S_g st.st₁ rPtr1 *
      Assn.list q2Out st.st₂.Q_orig.encode *
      lhRunStripHitMem out2Buf newHp rc.S_g st.st₂ rPtr2 *
      lhRunRectTabs idx.S.graph rc0 pr0 *
      lhRunRectTabs idx.S.graph rc1 pr1

/-- `lhRunRefineSpec` strengthened with `ptc.Fits idx w ∧ pr0.Fits ... w ∧ pr1.Fits ... w` in `post`. -/
noncomputable def lhRunRefineBoundSpec (w : ℕ) : Spec (Lemma107Idx × LetterHandleStripOut) where
  pre := fun (idx, st) args =>
    ⨆ (ptc : LhRunCropPtrs) (pr0 : LhRunRectPtrs) (pr1 : LhRunRectPtrs) (hp : ℕ),
      ⌜args = [ptc.pDesc, pr0.pDesc, pr1.pDesc, hp] ∧
        LhRunCropFacts idx ∧
        lhRunStripPost idx st ∧
        ptc.Fits idx w ∧ pr0.Fits idx.S.graph (lhRcD idx st 0) w ∧
        pr1.Fits idx.S.graph (lhRcD idx st 1) w ∧ hp + lhRunRefineSpace idx st < 2 ^ w⌝ *
      lhRunCropTabs idx ptc * lhRunRectTabs idx.S.graph (lhRcD idx st 0) pr0 *
      lhRunRectTabs idx.S.graph (lhRcD idx st 1) pr1 * Assn.free hp (lhRunRefineSpace idx st)
  post := fun (idx, st) args ret =>
    ⨆ (ptc : LhRunCropPtrs) (pr0 : LhRunRectPtrs) (pr1 : LhRunRectPtrs) (hp : ℕ)
      (po : LhRunRefinePtrs),
      ⌜args = [ptc.pDesc, pr0.pDesc, pr1.pDesc, hp] ∧ ret = hp ∧
        ptc.Fits idx w ∧ pr0.Fits idx.S.graph (lhRcD idx st 0) w ∧
        pr1.Fits idx.S.graph (lhRcD idx st 1) w ∧
        po.ann.pDesc = hp ∧
        po.recA.pDesc = hp + bandRefineMapSpace (lhRunRefAnn idx) ∧
        po.recB.pDesc = hp + bandRefineMapSpace (lhRunRefAnn idx) +
          bandRefineMapSpace (lhRunRefRect idx st 0) ∧
        po.Fits idx (letterHandleCropDet idx) (lhRcD idx st) w ∧
        lhRefineTabsCard idx st ≤ lhRunRefineSpace idx st⌝ *
      lhRunCropTabs idx ptc * lhRunRectTabs idx.S.graph (lhRcD idx st 0) pr0 *
      lhRunRectTabs idx.S.graph (lhRcD idx st 1) pr1 *
      lhRunRefineTabs idx (letterHandleCropDet idx) (lhRcD idx st) po

end

/-! ## 2. Footprint Upgrade Proofs -/

section BoundProofs

attribute [local irreducible] letterHandleCropDet letterHandleRectDet
  cylParts encParts Lemma107Idx.cylEnc

private lemma lhRend_encode_pos (R : Rendition) : 0 < R.encode.length := by
  unfold Rendition.encode; simp

private lemma lhStripHit_split_rend (outBuf hpEnd : ℕ) (S : Society) (sp : LetterStripPart)
    (rPtr : ℕ) :
    ∃ rest : Assn, lhRunStripHitMem outBuf hpEnd S sp rPtr = rest * Assn.list rPtr sp.R_st.encode := by
  refine ⟨_, rfl⟩

/-- Upgrade any `Meets` proof for `lhRunStripSpec` to `lhRunStripBoundSpec` using `tri_dom_sub`. -/
public theorem lhRunStrip_bound {w : ℕ} {C : ℕ → ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lhRunStripSpec w C).withCost fun x _ => lhRunStripCost C x.1)) :
    Meets w p f ((lhRunStripBoundSpec w C).withCost fun x _ => lhRunStripCost C x.1) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨idx, ptIn, ptCrop, rem⟩ args st ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (idx, ptIn, ptCrop, rem) args) st ω h0 hf c0 hP hd hin hok hw
  obtain ⟨-, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lhRunStripSpec] at hpre hq
  obtain ⟨hpre0, hcr, cpre0, ccr, -, rfl, -, hpre1, ⟨rfl, -⟩⟩ := hpre
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  rw [hpre0_eq] at hsub
  obtain ⟨hp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  have hpre3 : (⌜args = [idx.p, idx.n, ptCrop.pDesc, hp0] ∧
      Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧
      ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧
      hp0 + lhRunStripSpace C idx + rem < 2 ^ w⌝ *
      ((lhRunInputTabs idx ptIn * lhRunCropTabs idx ptCrop) *
        Assn.free hp0 (lhRunStripSpace C idx + rem))) hpre0 cpre0 := by
    simpa only [mul_assoc] using hpre2
  obtain ⟨⟨hargs0, -, -, -, -, hhp0⟩, hpreA⟩ := Assn.pure_mul_apply.mp hpre3
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨mzOut, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨q1Out, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨out1Buf, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨q2Out, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨out2Buf, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨hp3, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨newHp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨rPtr1, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨rPtr2, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨stOut, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [idx.p, idx.n, ptCrop.pDesc, hp] ∧ o.value = newHp ∧
      hp + 6 < 2 ^ w ∧ mzOut = hp + 6 ∧
      q1Out = mzOut + (letterHandleCropDet idx).ring.S_g.graph.n ∧
      out1Buf = q1Out + ((letterHandleCropDet idx).P_crop 0).encode.length ∧
      q2Out = out1Buf + flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m (letterHandleCropDet idx).ring.S_g.sites.length ∧
      out2Buf = q2Out + ((letterHandleCropDet idx).P_crop 1).encode.length ∧
      hp3 ≤ hp + lhRunStripSpace C idx ∧ newHp ≤ hp + lhRunStripSpace C idx ∧
      mzOut + stOut.M_Z.length < 2 ^ w ∧ q1Out + stOut.st₁.Q_orig.encode.length < 2 ^ w ∧
      out1Buf + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length +
        (letterHandleCropDet idx).ring.S_g.graph.n + (letterHandleCropDet idx).ring.S_g.graph.m < 2 ^ w ∧
      q2Out + stOut.st₂.Q_orig.encode.length < 2 ^ w ∧
      out2Buf + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length +
        (letterHandleCropDet idx).ring.S_g.graph.n + (letterHandleCropDet idx).ring.S_g.graph.m < 2 ^ w ∧
      lhRunStripPost idx stOut⌝ *
      (lhRunInputTabs idx ptIn * lhRunCropTabs idx ptCrop *
        Assn.list hp [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list q1Out stOut.st₁.Q_orig.encode *
        Assn.block (q1Out + stOut.st₁.Q_orig.encode.length)
          (((letterHandleCropDet idx).P_crop 0).encode.length - stOut.st₁.Q_orig.encode.length) *
        lhRunStripHitMem out1Buf hp3 (letterHandleCropDet idx).ring.S_g stOut.st₁ rPtr1 *
        Assn.list q2Out stOut.st₂.Q_orig.encode *
        Assn.block (q2Out + stOut.st₂.Q_orig.encode.length)
          (((letterHandleCropDet idx).P_crop 1).encode.length - stOut.st₂.Q_orig.encode.length) *
        lhRunStripHitMem out2Buf newHp (letterHandleCropDet idx).ring.S_g stOut.st₂ rPtr2 *
        Assn.free newHp rem)) h1 c1 := by
    simpa only [mul_assoc, lhRunStripPost] using hq2
  obtain ⟨⟨hargs1, hret, hhp6, hmz, hq1, hob1, hq2e, hob2, hhp3Le, hnewLe, hmzF, hq1F, hob1F,
    hq2F, hob2F, hstPost⟩, hqBody⟩ := Assn.pure_mul_apply.mp hq3
  have ehp : hp = hp0 := by
    have := hargs1.symm.trans hargs0; simp only [List.cons.injEq] at this; exact this.2.2.2.1
  subst ehp
  have hsub1 : ∀ a, h1 a ≠ none → hpre0 a ≠ none := fun a ha => hsub a (lcUnion_ne_none_left ha)
  obtain ⟨DA, hDA⟩ :=
    lcFixedDom_exists_mul (lhFixedDom_inputTabs idx ptIn) (lhFixedDom_cropTabs idx ptCrop)
  obtain ⟨hitNoR1, hHitEq1⟩ := lhStripHit_split_rend out1Buf hp3 (letterHandleCropDet idx).ring.S_g stOut.st₁ rPtr1
  obtain ⟨hitNoR2, hHitEq2⟩ := lhStripHit_split_rend out2Buf newHp (letterHandleCropDet idx).ring.S_g stOut.st₂ rPtr2
  have hqReord : ((lhRunInputTabs idx ptIn * lhRunCropTabs idx ptCrop) *
      ((Assn.list rPtr1 stOut.st₁.R_st.encode * Assn.list rPtr2 stOut.st₂.R_st.encode) *
        Assn.free newHp rem) *
      (Assn.list hp [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list q1Out stOut.st₁.Q_orig.encode *
        Assn.block (q1Out + stOut.st₁.Q_orig.encode.length)
          (((letterHandleCropDet idx).P_crop 0).encode.length - stOut.st₁.Q_orig.encode.length) *
        hitNoR1 *
        Assn.list q2Out stOut.st₂.Q_orig.encode *
        Assn.block (q2Out + stOut.st₂.Q_orig.encode.length)
          (((letterHandleCropDet idx).P_crop 1).encode.length - stOut.st₂.Q_orig.encode.length) *
        hitNoR2)) h1 c1 := by
    have heq : lhRunInputTabs idx ptIn * lhRunCropTabs idx ptCrop *
        Assn.list hp [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list q1Out stOut.st₁.Q_orig.encode *
        Assn.block (q1Out + stOut.st₁.Q_orig.encode.length)
          (((letterHandleCropDet idx).P_crop 0).encode.length - stOut.st₁.Q_orig.encode.length) *
        lhRunStripHitMem out1Buf hp3 (letterHandleCropDet idx).ring.S_g stOut.st₁ rPtr1 *
        Assn.list q2Out stOut.st₂.Q_orig.encode *
        Assn.block (q2Out + stOut.st₂.Q_orig.encode.length)
          (((letterHandleCropDet idx).P_crop 1).encode.length - stOut.st₂.Q_orig.encode.length) *
        lhRunStripHitMem out2Buf newHp (letterHandleCropDet idx).ring.S_g stOut.st₂ rPtr2 *
        Assn.free newHp rem =
      (lhRunInputTabs idx ptIn * lhRunCropTabs idx ptCrop) *
      ((Assn.list rPtr1 stOut.st₁.R_st.encode * Assn.list rPtr2 stOut.st₂.R_st.encode) *
        Assn.free newHp rem) *
      (Assn.list hp [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list q1Out stOut.st₁.Q_orig.encode *
        Assn.block (q1Out + stOut.st₁.Q_orig.encode.length)
          (((letterHandleCropDet idx).P_crop 0).encode.length - stOut.st₁.Q_orig.encode.length) *
        hitNoR1 *
        Assn.list q2Out stOut.st₂.Q_orig.encode *
        Assn.block (q2Out + stOut.st₂.Q_orig.encode.length)
          (((letterHandleCropDet idx).P_crop 1).encode.length - stOut.st₂.Q_orig.encode.length) *
        hitNoR2) := by
      rw [hHitEq1, hHitEq2]; ac_rfl
    exact heq ▸ hqBody
  have hAll := lcFixedDom_in_free hDA hpreA hqReord hsub1
    (lcOwns_mul (lcOwns_mul (owns_list rPtr1 stOut.st₁.R_st.encode)
      (owns_list rPtr2 stOut.st₂.R_st.encode)) (lcOwns_free newHp rem))
  have hR1sub : Set.Ico rPtr1 (rPtr1 + stOut.st₁.R_st.encode.length) ⊆
      Set.Ico hp (hp + (lhRunStripSpace C idx + rem)) := fun a ha => hAll (Or.inl (Or.inl ha))
  have hR2sub : Set.Ico rPtr2 (rPtr2 + stOut.st₂.R_st.encode.length) ⊆
      Set.Ico hp (hp + (lhRunStripSpace C idx + rem)) := fun a ha => hAll (Or.inl (Or.inr ha))
  have hTsub : Set.Ico newHp (newHp + rem) ⊆
      Set.Ico hp (hp + (lhRunStripSpace C idx + rem)) := fun a ha => hAll (Or.inr ha)
  obtain ⟨_, _, _, _, -, -, -, ⟨_, hB, _, _, -, -, -, -, hhB⟩, -⟩ := hqReord
  have hD12_T : Disjoint (Set.Ico rPtr1 (rPtr1 + stOut.st₁.R_st.encode.length) ∪
      Set.Ico rPtr2 (rPtr2 + stOut.st₂.R_st.encode.length)) (Set.Ico newHp (newHp + rem)) :=
    disjoint_of_owns (lcOwns_mul (owns_list rPtr1 stOut.st₁.R_st.encode)
      (owns_list rPtr2 stOut.st₂.R_st.encode)) (lcOwns_free newHp rem) hhB
  obtain ⟨hR12, _, cR12, _, -, -, -, hhR12, -⟩ := hhB
  have hD12 : Disjoint (Set.Ico rPtr1 (rPtr1 + stOut.st₁.R_st.encode.length))
      (Set.Ico rPtr2 (rPtr2 + stOut.st₂.R_st.encode.length)) :=
    disjoint_of_owns (owns_list rPtr1 stOut.st₁.R_st.encode)
      (owns_list rPtr2 stOut.st₂.R_st.encode) hhR12
  have hD1T : Disjoint (Set.Ico rPtr1 (rPtr1 + stOut.st₁.R_st.encode.length))
      (Set.Ico newHp (newHp + rem)) :=
    Set.disjoint_left.mpr fun a ha1 haT => Set.disjoint_left.mp hD12_T (Or.inl ha1) haT
  have hD2T : Disjoint (Set.Ico rPtr2 (rPtr2 + stOut.st₂.R_st.encode.length))
      (Set.Ico newHp (newHp + rem)) :=
    Set.disjoint_left.mpr fun a ha2 haT => Set.disjoint_left.mp hD12_T (Or.inr ha2) haT
  have hNewGe : 0 < rem → hp ≤ newHp := fun hrem => by
    have hm := hTsub (a := newHp) (by simp only [Set.mem_Ico]; wr_omega)
    simp only [Set.mem_Ico] at hm; wr_omega
  have hR_le : stOut.st₁.R_st.encode.length + stOut.st₂.R_st.encode.length ≤ lhRunStripSpace C idx := by
    have := lhFinset_Ico_card_disj3 hR1sub hR2sub hTsub hD12 hD1T hD2T; wr_omega
  have hR1_fit : rPtr1 + stOut.st₁.R_st.encode.length < 2 ^ w := by
    have hpos := lhRend_encode_pos stOut.st₁.R_st
    have hmem := hR1sub (a := rPtr1 + stOut.st₁.R_st.encode.length - 1) (by simp only [Set.mem_Ico]; wr_omega)
    simp only [Set.mem_Ico] at hmem; wr_omega
  have hR2_fit : rPtr2 + stOut.st₂.R_st.encode.length < 2 ^ w := by
    have hpos := lhRend_encode_pos stOut.st₂.R_st
    have hmem := hR2sub (a := rPtr2 + stOut.st₂.R_st.encode.length - 1) (by simp only [Set.mem_Ico]; wr_omega)
    simp only [Set.mem_Ico] at hmem; wr_omega
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lhRunStripBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr ⟨mzOut,
    (Assn.iSup_apply _ _ _).mpr ⟨q1Out, (Assn.iSup_apply _ _ _).mpr ⟨out1Buf,
    (Assn.iSup_apply _ _ _).mpr ⟨q2Out, (Assn.iSup_apply _ _ _).mpr ⟨out2Buf,
    (Assn.iSup_apply _ _ _).mpr ⟨hp3, (Assn.iSup_apply _ _ _).mpr ⟨newHp,
    (Assn.iSup_apply _ _ _).mpr ⟨rPtr1, (Assn.iSup_apply _ _ _).mpr ⟨rPtr2,
    (Assn.iSup_apply _ _ _).mpr ⟨stOut, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hre : (⌜args = [idx.p, idx.n, ptCrop.pDesc, hp] ∧ o.value = newHp ∧
      hp + 6 < 2 ^ w ∧ mzOut = hp + 6 ∧
      q1Out = mzOut + (letterHandleCropDet idx).ring.S_g.graph.n ∧
      out1Buf = q1Out + ((letterHandleCropDet idx).P_crop 0).encode.length ∧
      q2Out = out1Buf + flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m (letterHandleCropDet idx).ring.S_g.sites.length ∧
      out2Buf = q2Out + ((letterHandleCropDet idx).P_crop 1).encode.length ∧
      hp3 ≤ hp + lhRunStripSpace C idx ∧ (0 < rem → hp ≤ newHp) ∧
      newHp ≤ hp + lhRunStripSpace C idx ∧
      mzOut + stOut.M_Z.length < 2 ^ w ∧ q1Out + stOut.st₁.Q_orig.encode.length < 2 ^ w ∧
      out1Buf + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length +
        (letterHandleCropDet idx).ring.S_g.graph.n + (letterHandleCropDet idx).ring.S_g.graph.m < 2 ^ w ∧
      q2Out + stOut.st₂.Q_orig.encode.length < 2 ^ w ∧
      out2Buf + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length +
        (letterHandleCropDet idx).ring.S_g.graph.n + (letterHandleCropDet idx).ring.S_g.graph.m < 2 ^ w ∧
      rPtr1 + stOut.st₁.R_st.encode.length < 2 ^ w ∧
      rPtr2 + stOut.st₂.R_st.encode.length < 2 ^ w ∧
      stOut.st₁.R_st.encode.length + stOut.st₂.R_st.encode.length ≤ lhRunStripSpace C idx ∧
      lhRunStripPost idx stOut⌝ *
      (lhRunInputTabs idx ptIn * lhRunCropTabs idx ptCrop *
        Assn.list hp [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list q1Out stOut.st₁.Q_orig.encode *
        Assn.block (q1Out + stOut.st₁.Q_orig.encode.length)
          (((letterHandleCropDet idx).P_crop 0).encode.length - stOut.st₁.Q_orig.encode.length) *
        lhRunStripHitMem out1Buf hp3 (letterHandleCropDet idx).ring.S_g stOut.st₁ rPtr1 *
        Assn.list q2Out stOut.st₂.Q_orig.encode *
        Assn.block (q2Out + stOut.st₂.Q_orig.encode.length)
          (((letterHandleCropDet idx).P_crop 1).encode.length - stOut.st₂.Q_orig.encode.length) *
        lhRunStripHitMem out2Buf newHp (letterHandleCropDet idx).ring.S_g stOut.st₂ rPtr2 *
        Assn.free newHp rem)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hargs1, hret, hhp6, hmz, hq1, hob1, hq2e, hob2, hhp3Le, hNewGe,
      hnewLe, hmzF, hq1F, hob1F, hq2F, hob2F, hR1_fit, hR2_fit, hR_le, hstPost⟩, hqBody⟩
  simpa only [mul_assoc] using hre

private lemma lhAddrLt_stripHit {w outBuf hpEnd : ℕ} {S : Society} {sp : LetterStripPart} {rPtr : ℕ}
    (hob : outBuf + flatBlockOutSpace S.graph.n S.graph.m S.sites.length < 2 ^ w)
    (hrF : rPtr + sp.R_st.encode.length < 2 ^ w)
    (hX : sp.XQ.length ≤ S.sites.length) (hY : sp.YQ.length ≤ S.sites.length)
    (hMV : sp.M_V.length = S.graph.n) (hME : sp.M_E.length = S.graph.m)
    (hOV : (subOrigV S.graph.n (markPred sp.M_V)).length ≤ S.graph.n)
    (hOE : (maskOrigE S.graph sp.M_E).length ≤ S.graph.m) :
    LcAddrLt w (lhRunStripHitMem outBuf hpEnd S sp rPtr) := by
  dsimp only [flatBlockOutSpace] at hob
  unfold lhRunStripHitMem; dsimp only
  repeat apply lcAddrLt_mul
  all_goals
    first
    | (apply lcAddrLt_pointsTo; wr_omega)
    | (apply lcAddrLt_list; exact hrF)
    | (apply lcAddrLt_list; (try rw [hMV]); (try rw [hME]); wr_omega)
    | (apply lcAddrLt_block; wr_omega)

/-- Upgrade any `Meets` proof for `lhRunRectSpec` to `lhRunRectBoundSpec` using `tri_dom_sub`. -/
public theorem lhRunRect_bound {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lhRunRectSpec w).withCost fun x _ => lhRunRectCost x.1 x.2)) :
    Meets w p f ((lhRunRectBoundSpec w).withCost fun x _ => lhRunRectCost x.1 x.2) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨idx, stOut⟩ args st ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨hreg, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lhRunRectBoundSpec] at hpre
  obtain ⟨hpre0, hcr, cpre0, ccr, -, rfl, rfl, hpre1, ⟨rfl, rfl⟩⟩ := hpre
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  obtain ⟨ptCrop0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  obtain ⟨pSD0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨mzOut0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨q1Out0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨out1Buf0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨q2Out0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨out2Buf0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨hp30, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨newHp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨rPtr10, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨rPtr20, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨hp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  have hpre3 : (⌜args = [idx.n, ptCrop0.pDesc, pSD0, hp0] ∧
      LhRunCropFacts idx ∧ lhRunStripPost idx stOut ∧ ptCrop0.Fits idx w ∧
      pSD0 + 6 < 2 ^ w ∧ mzOut0 + stOut.M_Z.length < 2 ^ w ∧
      q1Out0 + stOut.st₁.Q_orig.encode.length < 2 ^ w ∧
      out1Buf0 + flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m (letterHandleCropDet idx).ring.S_g.sites.length < 2 ^ w ∧
      rPtr10 + stOut.st₁.R_st.encode.length < 2 ^ w ∧
      q2Out0 + stOut.st₂.Q_orig.encode.length < 2 ^ w ∧
      out2Buf0 + flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
        (letterHandleCropDet idx).ring.S_g.graph.m (letterHandleCropDet idx).ring.S_g.sites.length < 2 ^ w ∧
      rPtr20 + stOut.st₂.R_st.encode.length < 2 ^ w ∧
      stOut.st₁.XQ.length ≤ (letterHandleCropDet idx).ring.S_g.sites.length ∧
      stOut.st₁.YQ.length ≤ (letterHandleCropDet idx).ring.S_g.sites.length ∧
      stOut.st₂.XQ.length ≤ (letterHandleCropDet idx).ring.S_g.sites.length ∧
      stOut.st₂.YQ.length ≤ (letterHandleCropDet idx).ring.S_g.sites.length ∧
      stOut.st₁.M_V.length = (letterHandleCropDet idx).ring.S_g.graph.n ∧
      stOut.st₁.M_E.length = (letterHandleCropDet idx).ring.S_g.graph.m ∧
      stOut.st₂.M_V.length = (letterHandleCropDet idx).ring.S_g.graph.n ∧
      stOut.st₂.M_E.length = (letterHandleCropDet idx).ring.S_g.graph.m ∧
      (subOrigV (letterHandleCropDet idx).ring.S_g.graph.n (markPred stOut.st₁.M_V)).length ≤
        (letterHandleCropDet idx).ring.S_g.graph.n ∧
      (maskOrigE (letterHandleCropDet idx).ring.S_g.graph stOut.st₁.M_E).length ≤
        (letterHandleCropDet idx).ring.S_g.graph.m ∧
      (subOrigV (letterHandleCropDet idx).ring.S_g.graph.n (markPred stOut.st₂.M_V)).length ≤
        (letterHandleCropDet idx).ring.S_g.graph.n ∧
      (maskOrigE (letterHandleCropDet idx).ring.S_g.graph stOut.st₂.M_E).length ≤
        (letterHandleCropDet idx).ring.S_g.graph.m ∧
      hp0 + lhRunRectSpace idx stOut < 2 ^ w⌝ *
      (lhRunCropTabs idx ptCrop0 *
        Assn.list pSD0 [mzOut0, q1Out0, out1Buf0, q2Out0, out2Buf0, newHp0] *
        Assn.list mzOut0 stOut.M_Z *
        Assn.list q1Out0 stOut.st₁.Q_orig.encode *
        lhRunStripHitMem out1Buf0 hp30 (letterHandleCropDet idx).ring.S_g stOut.st₁ rPtr10 *
        Assn.list q2Out0 stOut.st₂.Q_orig.encode *
        lhRunStripHitMem out2Buf0 newHp0 (letterHandleCropDet idx).ring.S_g stOut.st₂ rPtr20 *
        Assn.free hp0 (lhRunRectSpace idx stOut))) hpre0 cpre0 := by
    simpa only [mul_assoc] using hpre2
  obtain ⟨⟨hargs0, hcf, hstPost, hpt0F, hpSD0, hmz0F, hq10F, hob10F, hr10F, hq20F, hob20F, hr20F,
    hX1, hY1, hX2, hY2, hMV1, hME1, hMV2, hME2, hOV1, hOE1, hOV2, hOE2, hhp0F⟩, hpreA⟩ :=
    Assn.pure_mul_apply.mp hpre3
  have hob10F' : out1Buf0 + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length +
      (letterHandleCropDet idx).ring.S_g.graph.n + (letterHandleCropDet idx).ring.S_g.graph.m < 2 ^ w := by
    dsimp only [flatBlockOutSpace] at hob10F; wr_omega
  have hob20F' : out2Buf0 + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length +
      (letterHandleCropDet idx).ring.S_g.graph.n + (letterHandleCropDet idx).ring.S_g.graph.m < 2 ^ w := by
    dsimp only [flatBlockOutSpace] at hob20F; wr_omega
  have hP' : (⌜st.regs = argRegs args⌝ *
      ((lhRunRectSpec w).withCost fun x _ => lhRunRectCost x.1 x.2).pre (idx, stOut) args)
      (hpre0.union Heap.empty) (cpre0 + lhRunRectCost idx stOut) := by
    refine Assn.pure_mul_apply.mpr ⟨hreg, hpre0, Heap.empty, cpre0, lhRunRectCost idx stOut,
      fun _ => Or.inr rfl, rfl, rfl, ?_, rfl, rfl⟩
    dsimp only [lhRunRectSpec]
    refine (Assn.iSup_apply _ _ _).mpr ⟨ptCrop0, (Assn.iSup_apply _ _ _).mpr ⟨pSD0,
      (Assn.iSup_apply _ _ _).mpr ⟨mzOut0, (Assn.iSup_apply _ _ _).mpr ⟨q1Out0,
      (Assn.iSup_apply _ _ _).mpr ⟨out1Buf0, (Assn.iSup_apply _ _ _).mpr ⟨q2Out0,
      (Assn.iSup_apply _ _ _).mpr ⟨out2Buf0, (Assn.iSup_apply _ _ _).mpr ⟨hp30,
      (Assn.iSup_apply _ _ _).mpr ⟨newHp0, (Assn.iSup_apply _ _ _).mpr ⟨rPtr10,
      (Assn.iSup_apply _ _ _).mpr ⟨rPtr20, (Assn.iSup_apply _ _ _).mpr ⟨hp0, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    have hpack : (⌜args = [idx.n, ptCrop0.pDesc, pSD0, hp0] ∧
        lhRunStripPost idx stOut ∧ ptCrop0.Fits idx w ∧ pSD0 + 6 < 2 ^ w ∧
        mzOut0 + stOut.M_Z.length < 2 ^ w ∧ q1Out0 + stOut.st₁.Q_orig.encode.length < 2 ^ w ∧
        out1Buf0 + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length +
          (letterHandleCropDet idx).ring.S_g.graph.n + (letterHandleCropDet idx).ring.S_g.graph.m < 2 ^ w ∧
        rPtr10 + stOut.st₁.R_st.encode.length < 2 ^ w ∧
        q2Out0 + stOut.st₂.Q_orig.encode.length < 2 ^ w ∧
        out2Buf0 + 8 + 2 * (letterHandleCropDet idx).ring.S_g.sites.length +
          (letterHandleCropDet idx).ring.S_g.graph.n + (letterHandleCropDet idx).ring.S_g.graph.m < 2 ^ w ∧
        rPtr20 + stOut.st₂.R_st.encode.length < 2 ^ w ∧
        hp0 + lhRunRectSpace idx stOut < 2 ^ w⌝ *
        (lhRunCropTabs idx ptCrop0 *
          Assn.list pSD0 [mzOut0, q1Out0, out1Buf0, q2Out0, out2Buf0, newHp0] *
          Assn.list mzOut0 stOut.M_Z * Assn.list q1Out0 stOut.st₁.Q_orig.encode *
          lhRunStripHitMem out1Buf0 hp30 (letterHandleCropDet idx).ring.S_g stOut.st₁ rPtr10 *
          Assn.list q2Out0 stOut.st₂.Q_orig.encode *
          lhRunStripHitMem out2Buf0 newHp0 (letterHandleCropDet idx).ring.S_g stOut.st₂ rPtr20 *
          Assn.free hp0 (lhRunRectSpace idx stOut))) hpre0 cpre0 :=
      Assn.pure_mul_apply.mpr ⟨⟨hargs0, hstPost, hpt0F, hpSD0, hmz0F, hq10F, hob10F', hr10F,
        hq20F, hob20F', hr20F, hhp0F⟩, hpreA⟩
    simpa only [mul_assoc, lhRunStripPost] using hpack
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (idx, stOut) args) st ω (hpre0.union Heap.empty) hf _ hP' hd hin hok hw
  rw [hpre0_eq] at hsub
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  dsimp only [Spec.withCost, lhRunRectSpec] at hq1
  obtain ⟨ptCrop, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨pSD, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨mzOut, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨q1Out, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨out1Buf, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨q2Out, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨out2Buf, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨hp3, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨newHp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨rPtr1, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨rPtr2, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨pr0, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨pr1, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [idx.n, ptCrop.pDesc, pSD, hp] ∧
      o.value = hp + 2000 * lhRunRectSz0 idx stOut ∧
      pr0.pDesc = hp ∧ pr1.pDesc = hp + 2000 * lhRunRectSz0 idx stOut ∧
      pr0.Fits idx.S.graph (lhRcD idx stOut 0) w ∧
      pr1.Fits idx.S.graph (lhRcD idx stOut 1) w⌝ *
      (lhRunCropTabs idx ptCrop *
        Assn.list pSD [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
        Assn.list mzOut stOut.M_Z * Assn.list q1Out stOut.st₁.Q_orig.encode *
        lhRunStripHitMem out1Buf hp3 (letterHandleCropDet idx).ring.S_g stOut.st₁ rPtr1 *
        Assn.list q2Out stOut.st₂.Q_orig.encode *
        lhRunStripHitMem out2Buf newHp (letterHandleCropDet idx).ring.S_g stOut.st₂ rPtr2 *
        lhRunRectTabs idx.S.graph (lhRcD idx stOut 0) pr0 *
        lhRunRectTabs idx.S.graph (lhRcD idx stOut 1) pr1)) h1 c1 := by
    simpa only [mul_assoc] using hq2
  obtain ⟨⟨hargs1, hret, hpr0D, hpr1D, hpr0F, hpr1F⟩, hqBody⟩ := Assn.pure_mul_apply.mp hq3
  have hsub1 : ∀ a, h1 a ≠ none → hpre0 a ≠ none := fun a ha => hsub a (lcUnion_ne_none_left ha)
  have hCardPre := lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul
    (lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul
      (lhHeapCard_cropTabs idx ptCrop0)
      (lcHeapCard_list pSD0 [mzOut0, q1Out0, out1Buf0, q2Out0, out2Buf0, newHp0]))
      (lcHeapCard_list mzOut0 stOut.M_Z))
      (lcHeapCard_list q1Out0 stOut.st₁.Q_orig.encode))
      (lhHeapCard_stripHitMem out1Buf0 hp30 (letterHandleCropDet idx).ring.S_g stOut.st₁ rPtr10))
      (lcHeapCard_list q2Out0 stOut.st₂.Q_orig.encode))
      (lhHeapCard_stripHitMem out2Buf0 newHp0 (letterHandleCropDet idx).ring.S_g stOut.st₂ rPtr20))
    (lcHeapCard_free hp0 (lhRunRectSpace idx stOut))
  have hCardPost := lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul
    (lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul
      (lhHeapCard_cropTabs idx ptCrop)
      (lcHeapCard_list pSD [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp]))
      (lcHeapCard_list mzOut stOut.M_Z))
      (lcHeapCard_list q1Out stOut.st₁.Q_orig.encode))
      (lhHeapCard_stripHitMem out1Buf hp3 (letterHandleCropDet idx).ring.S_g stOut.st₁ rPtr1))
      (lcHeapCard_list q2Out stOut.st₂.Q_orig.encode))
      (lhHeapCard_stripHitMem out2Buf newHp (letterHandleCropDet idx).ring.S_g stOut.st₂ rPtr2))
      (lhHeapCard_rectTabs idx.S.graph (lhRcD idx stOut 0) pr0))
    (lhHeapCard_rectTabs idx.S.graph (lhRcD idx stOut 1) pr1)
  have hLe := lcHeapCard_le_of_sub hCardPost hCardPre hqBody hpreA hsub1
  have hrcCard : lhRectTabsCard idx.S.graph (lhRcD idx stOut 0) +
      lhRectTabsCard idx.S.graph (lhRcD idx stOut 1) ≤ lhRunRectSpace idx stOut := by
    simp only [List.length_cons, List.length_nil] at hLe; wr_omega
  have hrcBound :
      (lhRcD idx stOut 0).M_rect.F + (lhRcD idx stOut 0).rectCells.length +
        ((lhRcD idx stOut 0).rectCells.map Cell.edges).flatten.length +
      ((lhRcD idx stOut 1).M_rect.F + (lhRcD idx stOut 1).rectCells.length +
        ((lhRcD idx stOut 1).rectCells.map Cell.edges).flatten.length) ≤
        lhRunRectSpace idx stOut := by
    dsimp only [lhRectTabsCard] at hrcCard; wr_omega
  have hAddrPre := lcAddrLt_mul (lcAddrLt_mul (lcAddrLt_mul (lcAddrLt_mul (lcAddrLt_mul
    (lcAddrLt_mul (lcAddrLt_mul
      (lhAddrLt_cropTabs hcf hpt0F)
      (lcAddrLt_list (xs := [mzOut0, q1Out0, out1Buf0, q2Out0, out2Buf0, newHp0]) (by simpa using hpSD0)))
      (lcAddrLt_list hmz0F))
      (lcAddrLt_list hq10F))
      (lhAddrLt_stripHit (hpEnd := hp30) hob10F hr10F hX1 hY1 hMV1 hME1 hOV1 hOE1))
      (lcAddrLt_list hq20F))
      (lhAddrLt_stripHit (hpEnd := newHp0) hob20F hr20F hX2 hY2 hMV2 hME2 hOV2 hOE2))
    (lcAddrLt_free hhp0F)
  have hAddr1 : ∀ a, h1 a ≠ none → a + 1 < 2 ^ w :=
    fun a ha => hAddrPre hpre0 cpre0 hpreA a (hsub1 a ha)
  have hin1 : h1.In st'.mem := fun a v hv =>
    hin' a v (by rw [Heap.union_apply, Heap.union_apply, hv]; rfl)
  have hwo' := (Runs.wordsOk hrun hw).1.2
  obtain ⟨hc1, _, _, _, hhc1, -, hAc1, -, hinc1, -⟩ := lcPeel_mul (by
    simpa only [mul_assoc] using hqBody : (lhRunCropTabs idx ptCrop *
      (Assn.list pSD [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
        Assn.list mzOut stOut.M_Z * Assn.list q1Out stOut.st₁.Q_orig.encode *
        lhRunStripHitMem out1Buf hp3 (letterHandleCropDet idx).ring.S_g stOut.st₁ rPtr1 *
        Assn.list q2Out stOut.st₂.Q_orig.encode *
        lhRunStripHitMem out2Buf newHp (letterHandleCropDet idx).ring.S_g stOut.st₂ rPtr2 *
        lhRunRectTabs idx.S.graph (lhRcD idx stOut 0) pr0 *
        lhRunRectTabs idx.S.graph (lhRcD idx stOut 1) pr1)) h1 c1) hAddr1 hin1
  have hptCropF : ptCrop.Fits idx w := lhCropTabs_fits_of_addrLt hcf hhc1 hAc1 hinc1 hwo'
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lhRunRectBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨ptCrop, (Assn.iSup_apply _ _ _).mpr ⟨pSD,
    (Assn.iSup_apply _ _ _).mpr ⟨mzOut, (Assn.iSup_apply _ _ _).mpr ⟨q1Out,
    (Assn.iSup_apply _ _ _).mpr ⟨out1Buf, (Assn.iSup_apply _ _ _).mpr ⟨q2Out,
    (Assn.iSup_apply _ _ _).mpr ⟨out2Buf, (Assn.iSup_apply _ _ _).mpr ⟨hp3,
    (Assn.iSup_apply _ _ _).mpr ⟨newHp, (Assn.iSup_apply _ _ _).mpr ⟨rPtr1,
    (Assn.iSup_apply _ _ _).mpr ⟨rPtr2, (Assn.iSup_apply _ _ _).mpr ⟨hp,
    (Assn.iSup_apply _ _ _).mpr ⟨pr0, (Assn.iSup_apply _ _ _).mpr ⟨pr1, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hre : (⌜args = [idx.n, ptCrop.pDesc, pSD, hp] ∧
      o.value = hp + 2000 * lhRunRectSz0 idx stOut ∧
      ptCrop.Fits idx w ∧ pr0.pDesc = hp ∧ pr1.pDesc = hp + 2000 * lhRunRectSz0 idx stOut ∧
      pr0.Fits idx.S.graph (lhRcD idx stOut 0) w ∧
      pr1.Fits idx.S.graph (lhRcD idx stOut 1) w ∧
      (lhRcD idx stOut 0).M_rect.F + (lhRcD idx stOut 0).rectCells.length +
        ((lhRcD idx stOut 0).rectCells.map Cell.edges).flatten.length +
      ((lhRcD idx stOut 1).M_rect.F + (lhRcD idx stOut 1).rectCells.length +
        ((lhRcD idx stOut 1).rectCells.map Cell.edges).flatten.length) ≤
        lhRunRectSpace idx stOut ∧
      lhRectTabsCard idx.S.graph (lhRcD idx stOut 0) +
        lhRectTabsCard idx.S.graph (lhRcD idx stOut 1) ≤ lhRunRectSpace idx stOut⌝ *
      (lhRunCropTabs idx ptCrop *
        Assn.list pSD [mzOut, q1Out, out1Buf, q2Out, out2Buf, newHp] *
        Assn.list mzOut stOut.M_Z * Assn.list q1Out stOut.st₁.Q_orig.encode *
        lhRunStripHitMem out1Buf hp3 (letterHandleCropDet idx).ring.S_g stOut.st₁ rPtr1 *
        Assn.list q2Out stOut.st₂.Q_orig.encode *
        lhRunStripHitMem out2Buf newHp (letterHandleCropDet idx).ring.S_g stOut.st₂ rPtr2 *
        lhRunRectTabs idx.S.graph (lhRcD idx stOut 0) pr0 *
        lhRunRectTabs idx.S.graph (lhRcD idx stOut 1) pr1)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hargs1, hret, hptCropF, hpr0D, hpr1D, hpr0F, hpr1F, hrcBound, hrcCard⟩, hqBody⟩
  simpa only [mul_assoc] using hre

/-- Upgrade any `Meets` proof for `lhRunRefineSpec` to `lhRunRefineBoundSpec` using `tri_dom_sub`. -/
public theorem lhRunRefine_bound {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lhRunRefineSpec w).withCost fun x _ => lhRunRefineCost x.1 x.2)) :
    Meets w p f ((lhRunRefineBoundSpec w).withCost fun x _ => lhRunRefineCost x.1 x.2) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨idx, stOut⟩ args st ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨hreg, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lhRunRefineBoundSpec] at hpre
  obtain ⟨hpre0, hcr, cpre0, ccr, -, rfl, rfl, hpre1, ⟨rfl, rfl⟩⟩ := hpre
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  obtain ⟨ptc0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  obtain ⟨pr00, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨pr10, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨hp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  have hpre3 : (⌜args = [ptc0.pDesc, pr00.pDesc, pr10.pDesc, hp0] ∧
      LhRunCropFacts idx ∧ lhRunStripPost idx stOut ∧
      ptc0.Fits idx w ∧ pr00.Fits idx.S.graph (lhRcD idx stOut 0) w ∧
      pr10.Fits idx.S.graph (lhRcD idx stOut 1) w ∧ hp0 + lhRunRefineSpace idx stOut < 2 ^ w⌝ *
      (lhRunCropTabs idx ptc0 * lhRunRectTabs idx.S.graph (lhRcD idx stOut 0) pr00 *
        lhRunRectTabs idx.S.graph (lhRcD idx stOut 1) pr10 *
        Assn.free hp0 (lhRunRefineSpace idx stOut))) hpre0 cpre0 := by
    simpa only [mul_assoc] using hpre2
  obtain ⟨⟨hargs0, hcf, hstPost, hptc0F, hpr00F, hpr10F, hhp0F⟩, hpreA⟩ := Assn.pure_mul_apply.mp hpre3
  have hP' : (⌜st.regs = argRegs args⌝ *
      ((lhRunRefineSpec w).withCost fun x _ => lhRunRefineCost x.1 x.2).pre (idx, stOut) args)
      (hpre0.union Heap.empty) (cpre0 + lhRunRefineCost idx stOut) := by
    refine Assn.pure_mul_apply.mpr ⟨hreg, hpre0, Heap.empty, cpre0, lhRunRefineCost idx stOut,
      fun _ => Or.inr rfl, rfl, rfl, ?_, rfl, rfl⟩
    dsimp only [lhRunRefineSpec]
    refine (Assn.iSup_apply _ _ _).mpr ⟨ptc0, (Assn.iSup_apply _ _ _).mpr ⟨pr00,
      (Assn.iSup_apply _ _ _).mpr ⟨pr10, (Assn.iSup_apply _ _ _).mpr ⟨hp0, ?_⟩⟩⟩⟩
    have hpack : (⌜args = [ptc0.pDesc, pr00.pDesc, pr10.pDesc, hp0] ∧
        lhRunStripPost idx stOut ∧ ptc0.Fits idx w ∧
        pr00.Fits idx.S.graph (lhRcD idx stOut 0) w ∧
        pr10.Fits idx.S.graph (lhRcD idx stOut 1) w ∧ hp0 + lhRunRefineSpace idx stOut < 2 ^ w⌝ *
        (lhRunCropTabs idx ptc0 * lhRunRectTabs idx.S.graph (lhRcD idx stOut 0) pr00 *
          lhRunRectTabs idx.S.graph (lhRcD idx stOut 1) pr10 *
          Assn.free hp0 (lhRunRefineSpace idx stOut))) hpre0 cpre0 :=
      Assn.pure_mul_apply.mpr ⟨⟨hargs0, hstPost, hptc0F, hpr00F, hpr10F, hhp0F⟩, hpreA⟩
    simpa only [mul_assoc, lhRunStripPost] using hpack
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (idx, stOut) args) st ω (hpre0.union Heap.empty) hf _ hP' hd hin hok hw
  rw [hpre0_eq] at hsub
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  dsimp only [Spec.withCost, lhRunRefineSpec] at hq1
  obtain ⟨ptc, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨pr0, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨pr1, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨po, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [ptc.pDesc, pr0.pDesc, pr1.pDesc, hp] ∧ o.value = hp ∧
      po.ann.pDesc = hp ∧
      po.recA.pDesc = hp + bandRefineMapSpace (lhRunRefAnn idx) ∧
      po.recB.pDesc = hp + bandRefineMapSpace (lhRunRefAnn idx) +
        bandRefineMapSpace (lhRunRefRect idx stOut 0) ∧
      po.Fits idx (letterHandleCropDet idx) (lhRcD idx stOut) w⌝ *
      (lhRunCropTabs idx ptc * lhRunRectTabs idx.S.graph (lhRcD idx stOut 0) pr0 *
        lhRunRectTabs idx.S.graph (lhRcD idx stOut 1) pr1 *
        lhRunRefineTabs idx (letterHandleCropDet idx) (lhRcD idx stOut) po)) h1 c1 := by
    simpa only [mul_assoc] using hq2
  obtain ⟨⟨hargs1, hret, hannD, hrecAD, hrecBD, hpoF⟩, hqBody⟩ := Assn.pure_mul_apply.mp hq3
  have hsub1 : ∀ a, h1 a ≠ none → hpre0 a ≠ none := fun a ha => hsub a (lcUnion_ne_none_left ha)
  have hAddrPre := lcAddrLt_mul (lcAddrLt_mul (lcAddrLt_mul
    (lhAddrLt_cropTabs hcf hptc0F) (lhAddrLt_rectTabs hpr00F))
    (lhAddrLt_rectTabs hpr10F)) (lcAddrLt_free hhp0F)
  have hAddr1 : ∀ a, h1 a ≠ none → a + 1 < 2 ^ w :=
    fun a ha => hAddrPre hpre0 cpre0 hpreA a (hsub1 a ha)
  have hin1 : h1.In st'.mem := fun a v hv =>
    hin' a v (by rw [Heap.union_apply, Heap.union_apply, hv]; rfl)
  have hwo' := (Runs.wordsOk hrun hw).1.2
  obtain ⟨hA, hR, _, _, hhA, hhR, hAA, hAR, hinA, hinR⟩ := lcPeel_mul hqBody hAddr1 hin1
  obtain ⟨hCR, hR1, _, _, hhCR, hhR1, hACR, hAR1, hinCR, hinR1⟩ := lcPeel_mul hhA hAA hinA
  obtain ⟨hC, hR0, _, _, hhC, hhR0, hAC, hAR0, hinC, hinR0⟩ := lcPeel_mul hhCR hACR hinCR
  have hptcF : ptc.Fits idx w := lhCropTabs_fits_of_addrLt hcf hhC hAC hinC hwo'
  have hpr0F : pr0.Fits idx.S.graph (lhRcD idx stOut 0) w :=
    lhRectTabs_fits_of_addrLt hhR0 hAR0 hinR0 hwo'
  have hpr1F : pr1.Fits idx.S.graph (lhRcD idx stOut 1) w :=
    lhRectTabs_fits_of_addrLt hhR1 hAR1 hinR1 hwo'
  have hRefCard : lhRefineTabsCard idx stOut ≤ lhRunRefineSpace idx stOut := by
    have hCardPre := lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul
      (lhHeapCard_cropTabs idx ptc0) (lhHeapCard_rectTabs idx.S.graph (lhRcD idx stOut 0) pr00))
      (lhHeapCard_rectTabs idx.S.graph (lhRcD idx stOut 1) pr10))
      (lcHeapCard_free hp0 (lhRunRefineSpace idx stOut))
    have hCardPost := lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul
      (lhHeapCard_cropTabs idx ptc) (lhHeapCard_rectTabs idx.S.graph (lhRcD idx stOut 0) pr0))
      (lhHeapCard_rectTabs idx.S.graph (lhRcD idx stOut 1) pr1))
      (lhHeapCard_refineTabs idx stOut po)
    have hLe := lcHeapCard_le_of_sub hCardPost hCardPre hqBody hpreA hsub1
    wr_omega
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lhRunRefineBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨ptc, (Assn.iSup_apply _ _ _).mpr ⟨pr0,
    (Assn.iSup_apply _ _ _).mpr ⟨pr1, (Assn.iSup_apply _ _ _).mpr ⟨hp,
    (Assn.iSup_apply _ _ _).mpr ⟨po, ?_⟩⟩⟩⟩⟩
  have hre : (⌜args = [ptc.pDesc, pr0.pDesc, pr1.pDesc, hp] ∧ o.value = hp ∧
      ptc.Fits idx w ∧ pr0.Fits idx.S.graph (lhRcD idx stOut 0) w ∧
      pr1.Fits idx.S.graph (lhRcD idx stOut 1) w ∧
      po.ann.pDesc = hp ∧
      po.recA.pDesc = hp + bandRefineMapSpace (lhRunRefAnn idx) ∧
      po.recB.pDesc = hp + bandRefineMapSpace (lhRunRefAnn idx) +
        bandRefineMapSpace (lhRunRefRect idx stOut 0) ∧
      po.Fits idx (letterHandleCropDet idx) (lhRcD idx stOut) w ∧
      lhRefineTabsCard idx stOut ≤ lhRunRefineSpace idx stOut⌝ *
      (lhRunCropTabs idx ptc * lhRunRectTabs idx.S.graph (lhRcD idx stOut 0) pr0 *
        lhRunRectTabs idx.S.graph (lhRcD idx stOut 1) pr1 *
        lhRunRefineTabs idx (letterHandleCropDet idx) (lhRcD idx stOut) po)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hargs1, hret, hptcF, hpr0F, hpr1F, hannD, hrecAD, hrecBD, hpoF, hRefCard⟩, hqBody⟩
  simpa only [mul_assoc] using hre

end BoundProofs

end MinorDecomp
