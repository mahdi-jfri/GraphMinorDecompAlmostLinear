/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunMainFootprintBase
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Heap Footprint Bounds for Stages 2a, (b), and (c) (`BandAlgoLetterCrossRunMainFootprint`)

Uses `tri_dom_sub` and the footprint primitives in `BandAlgoLetterCrossRunMainFootprintBase` to
strengthen the specs of `lcRunStrip`, `lcRunRect`, and `lcRunRefine`:

- `lcRunStrip_bound`: derives `rPtr + st.R_st.encode.length < 2 ^ w` and
  `st.R_st.encode.length ≤ lcRunStripSpace C idx` from `lcRunStripSpec`.
- `lcRunRect_bound`: derives `ptCrop.Fits idx w` and
  `rc2.M_rect.F + rc2.rectCells.length + (rc2.rectCells.map Cell.edges).flatten.length ≤ lcRunRectSpace idx st`
  from `lcRunRectSpec`.
- `lcRunRefine_bound`: derives `ptCrop.Fits idx w ∧ ptRect.Fits idx st w` from `lcRunRefineSpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Strengthened Stage (a), 2a, (b), and (c) Specifications -/

/-- `lcRunCropSpec` strengthened with `0 < rem → hp ≤ newHp` (from `tri_dom_sub` on `Assn.free newHp rem`). -/
noncomputable def lcRunCropBoundSpec (w : ℕ) : Spec (Lemma107Idx × LcRunInputPtrs × ℕ) where
  pre := (lcRunCropSpec w).pre
  post := fun (idx, inPt, rem) args newHp =>
    ⨆ (hp : ℕ) (crPt : LcRunCropPtrs),
      ⌜args = [inPt.cylPtr, idx.cylEnc.length, inPt.linkPtr, idx.linkEnc.length,
               idx.c + Wall.lemma106L idx.p + 1, idx.c + 1, idx.r, hp] ∧
        crPt.pDesc = hp ∧ crPt.Fits idx w ∧
        (0 < rem → hp ≤ newHp) ∧
        newHp ≤ hp + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length ∧
        lcCropTabsCard idx ≤ lcRunCropSpace idx.cylEnc.length idx.linkEnc.length⌝ *
      lcRunInputTabs idx inPt *
      lcRunCropTabs idx crPt *
      Assn.free newHp rem * Assn.gc

/-- `lcRunStripSpec` strengthened with `0 < rem → hp ≤ newHp`, `rPtr + st.R_st.encode.length < 2 ^ w`,
`st.R_st.encode.length ≤ lcRunStripSpace C idx`, and `LcRunValidStrip idx st`. -/
noncomputable def lcRunStripBoundSpec (w : ℕ) (C : ℕ → ℕ) :
    Spec (Lemma107Idx × LcRunInputPtrs × LcRunCropPtrs × ℕ) where
  pre := (lcRunStripSpec w C).pre
  post := fun (idx, ptIn, ptCrop, rem) args ret =>
    ⨆ (hp : ℕ) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (st : LetterCrossStripOut),
      let cr := letterCrossCropDet idx
      ⌜args = [idx.p, idx.n, ptCrop.pDesc, hp] ∧
        ret = newHp ∧
        hp + 4 < 2 ^ w ∧
        mzOut = hp + 5 ∧
        qOut = mzOut + cr.S_g.graph.n ∧
        outBuf = qOut + cr.P_crop.encode.length ∧
        (0 < rem → hp ≤ newHp) ∧
        newHp ≤ hp + lcRunStripSpace C idx ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        qOut + st.Q_orig.encode.length < 2 ^ w ∧
        outBuf + 8 + 2 * cr.S_g.sites.length + cr.S_g.graph.n + cr.S_g.graph.m < 2 ^ w ∧
        rPtr + st.R_st.encode.length < 2 ^ w ∧
        st.R_st.encode.length ≤ lcRunStripSpace C idx ∧
        LcRunValidStrip idx st⌝ *
      lcRunInputTabs idx ptIn *
      lcRunCropTabs idx ptCrop *
      Assn.list hp [mzOut, qOut, outBuf, newHp] *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      Assn.block (qOut + st.Q_orig.encode.length)
        (cr.P_crop.encode.length - st.Q_orig.encode.length) *
      lcRunStripHitMem outBuf newHp cr.S_g st rPtr *
      Assn.free newHp rem

/-- `lcRunRectSpec` strengthened with `ptCrop.Fits idx w` and the footprint bound on `rc2`. -/
noncomputable def lcRunRectBoundSpec (w : ℕ) : Spec (Lemma107Idx × LetterCrossStripOut) where
  pre := fun (idx, st) args =>
    let cr := letterCrossCropDet idx
    ⨆ (ptCrop : LcRunCropPtrs) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (hp : ℕ),
      ⌜args = [idx.n, idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, mzOut, qOut, outBuf, hp] ∧
        LcRunCropFacts idx ∧
        LcRunStripFacts idx st ∧
        ptCrop.Fits idx w ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        qOut + st.Q_orig.encode.length < 2 ^ w ∧
        outBuf + flatBlockOutSpace cr.S_g.graph.n cr.S_g.graph.m cr.S_g.sites.length < 2 ^ w ∧
        st.XQ.length ≤ cr.S_g.sites.length ∧ st.YQ.length ≤ cr.S_g.sites.length ∧
        (subOrigV cr.S_g.graph.n (markPred st.M_V)).length ≤ cr.S_g.graph.n ∧
        (maskOrigE cr.S_g.graph st.M_E).length ≤ cr.S_g.graph.m ∧
        rPtr + st.R_st.encode.length < 2 ^ w ∧
        hp + lcRunRectSpace idx st < 2 ^ w⌝ *
      lcRunCropTabs idx ptCrop *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      lcRunStripHitMem outBuf newHp cr.S_g st rPtr *
      Assn.free hp (lcRunRectSpace idx st)
  post := fun (idx, st) args ret =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    ⨆ (ptCrop : LcRunCropPtrs) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (hp : ℕ) (ptRect : LcRunRectPtrs),
      ⌜args = [idx.n, idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, mzOut, qOut, outBuf, hp] ∧
        ret = hp ∧ ptCrop.Fits idx w ∧ ptRect.pDesc = hp ∧ ptRect.Fits idx st w ∧
        rc2.M_rect.F + rc2.rectCells.length + (rc2.rectCells.map Cell.edges).flatten.length ≤
          lcRunRectSpace idx st ∧
        lcRectTabsCard idx st ≤ lcRunRectSpace idx st⌝ *
      lcRunCropTabs idx ptCrop *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      lcRunStripHitMem outBuf newHp cr.S_g st rPtr *
      lcRunRectTabs idx st ptRect

/-- `lcRunRefineSpec` strengthened with `ptCrop.Fits idx w ∧ ptRect.Fits idx st w` in `post`. -/
noncomputable def lcRunRefineBoundSpec (w : ℕ) : Spec (Lemma107Idx × LetterCrossStripOut) where
  pre := fun (idx, st) args =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    ⨆ (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (hp : ℕ),
      ⌜args = [idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, ptRect.pDesc, hp] ∧
        LcRunCropFacts idx ∧
        LcRunStripFacts idx st ∧
        LcRunRefineMapFacts idx.S.graph cr.M_out cr.outerCells ∧
        LcRunRefineMapFacts idx.S.graph rc2.M_rect rc2.rectCells ∧
        ptCrop.Fits idx w ∧ ptRect.Fits idx st w ∧
        hp + lcRunRefineSpace idx st < 2 ^ w⌝ *
      lcRunCropTabs idx ptCrop *
      lcRunRectTabs idx st ptRect *
      Assn.free hp (lcRunRefineSpace idx st)
  post := fun (idx, st) args ret =>
    ⨆ (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (hp : ℕ) (ptRef : LcRunRefinePtrs),
      ⌜args = [idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, ptRect.pDesc, hp] ∧
        ret = hp ∧ ptCrop.Fits idx w ∧ ptRect.Fits idx st w ∧
        ptRef.pDesc = hp ∧ ptRef.Fits idx st w ∧
        lcRefineTabsCard idx st ≤ lcRunRefineSpace idx st⌝ *
      lcRunCropTabs idx ptCrop *
      lcRunRectTabs idx st ptRect *
      lcRunRefineTabs idx st ptRef

end

/-! ## 2. Footprint Upgrade Theorems -/

section BoundProofs

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  cylParts encParts Lemma107Idx.cylEnc

/-- Upgrade any `Meets` proof for `lcRunCropSpec` to `lcRunCropBoundSpec` using `tri_dom_sub`. -/
public theorem lcRunCrop_bound {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lcRunCropSpec w).withCost fun x _ =>
      lcRunCropCost x.1.cylEnc.length x.1.linkEnc.length)) :
    Meets w p f ((lcRunCropBoundSpec w).withCost fun x _ =>
      lcRunCropCost x.1.cylEnc.length x.1.linkEnc.length) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨idx, inPt, rem⟩ args st ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (idx, inPt, rem) args) st ω h0 hf c0 hP hd hin hok hw
  obtain ⟨-, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lcRunCropSpec] at hpre hq
  obtain ⟨hpre0, hcr, cpre0, ccr, -, rfl, -, hpre1, ⟨rfl, -⟩⟩ := hpre
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  rw [hpre0_eq] at hsub
  obtain ⟨hp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  have hpre3 : (⌜args = [inPt.cylPtr, idx.cylEnc.length, inPt.linkPtr, idx.linkEnc.length,
        idx.c + Wall.lemma106L idx.p + 1, idx.c + 1, idx.r, hp0] ∧
      LcRunCropFacts idx ∧ inPt.Fits idx w ∧
      hp0 + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + rem < 2 ^ w ∧
      idx.cylEnc.length + idx.cylEnc.length < 2 ^ w ∧
      9 + 2 * idx.s + 2 * idx.r + 2 < 2 ^ w ∧ 46 < 2 ^ w⌝ *
      (lcRunInputTabs idx inPt *
        Assn.free hp0 (lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + rem))) hpre0 cpre0 := by
    simpa only [mul_assoc] using hpre2
  obtain ⟨⟨hargs0, -⟩, hpreA⟩ := Assn.pure_mul_apply.mp hpre3
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨crPt, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [inPt.cylPtr, idx.cylEnc.length, inPt.linkPtr, idx.linkEnc.length,
        idx.c + Wall.lemma106L idx.p + 1, idx.c + 1, idx.r, hp] ∧
      crPt.pDesc = hp ∧ crPt.Fits idx w ∧
      o.value ≤ hp + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length⌝ *
      (lcRunInputTabs idx inPt * lcRunCropTabs idx crPt * Assn.free o.value rem * Assn.gc)) h1 c1 := by
    simpa only [mul_assoc] using hq2
  obtain ⟨⟨hargs1, hpD, hcrF, hnewLe⟩, hqBody⟩ := Assn.pure_mul_apply.mp hq3
  have ehp : hp = hp0 := by
    have := hargs1.symm.trans hargs0; simp only [List.cons.injEq] at this
    exact this.2.2.2.2.2.2.2.1
  subst ehp
  have hsub1 : ∀ a, h1 a ≠ none → hpre0 a ≠ none := fun a ha => hsub a (lcUnion_ne_none_left ha)
  obtain ⟨DA, hDA⟩ := lcFixedDom_inputTabs idx inPt
  have hqReord : (lcRunInputTabs idx inPt * Assn.free o.value rem *
      (lcRunCropTabs idx crPt * Assn.gc)) h1 c1 := by
    have heq : lcRunInputTabs idx inPt * lcRunCropTabs idx crPt * Assn.free o.value rem * Assn.gc =
        lcRunInputTabs idx inPt * Assn.free o.value rem * (lcRunCropTabs idx crPt * Assn.gc) := by
      ac_rfl
    exact heq ▸ hqBody
  have hTsub := lcFixedDom_in_free hDA hpreA hqReord hsub1 (lcOwns_free o.value rem)
  have hNewGe : 0 < rem → hp ≤ o.value := fun hrem => by
    have hm := hTsub (a := o.value) (by simp only [Set.mem_Ico]; wr_omega)
    simp only [Set.mem_Ico] at hm; wr_omega
  have hCropCard : lcCropTabsCard idx ≤ lcRunCropSpace idx.cylEnc.length idx.linkEnc.length := by
    obtain ⟨h1a, _h1b, c1a, _c1b, -, rfl, -, hh1a, -⟩ := hqBody
    have hCardPre := lcHeapCard_mul (lcHeapCard_inputTabs idx inPt)
      (lcHeapCard_free hp (lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + rem))
    have hCardPost := lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_inputTabs idx inPt)
      (lcHeapCard_cropTabs idx crPt)) (lcHeapCard_free o.value rem)
    have hLe := lcHeapCard_le_of_sub hCardPost hCardPre hh1a hpreA
      (fun a ha => hsub1 a (lcUnion_ne_none_left ha))
    wr_omega
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lcRunCropBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr ⟨crPt, ?_⟩⟩
  have hre : (⌜args = [inPt.cylPtr, idx.cylEnc.length, inPt.linkPtr, idx.linkEnc.length,
        idx.c + Wall.lemma106L idx.p + 1, idx.c + 1, idx.r, hp] ∧
      crPt.pDesc = hp ∧ crPt.Fits idx w ∧ (0 < rem → hp ≤ o.value) ∧
      o.value ≤ hp + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length ∧
      lcCropTabsCard idx ≤ lcRunCropSpace idx.cylEnc.length idx.linkEnc.length⌝ *
      (lcRunInputTabs idx inPt * lcRunCropTabs idx crPt * Assn.free o.value rem * Assn.gc)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hargs1, hpD, hcrF, hNewGe, hnewLe, hCropCard⟩, hqBody⟩
  simpa only [mul_assoc] using hre

/-- Upgrade any `Meets` proof for `lcRunStripSpec` to `lcRunStripBoundSpec` using `tri_dom_sub`. -/
public theorem lcRunStrip_bound {w : ℕ} {C : ℕ → ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lcRunStripSpec w C).withCost fun x _ => lcRunStripCost C x.1)) :
    Meets w p f ((lcRunStripBoundSpec w C).withCost fun x _ => lcRunStripCost C x.1) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨idx, ptIn, ptCrop, rem⟩ args st ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (idx, ptIn, ptCrop, rem) args) st ω h0 hf c0 hP hd hin hok hw
  obtain ⟨-, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lcRunStripSpec] at hpre hq
  obtain ⟨hpre0, hcr, cpre0, ccr, -, rfl, -, hpre1, ⟨rfl, -⟩⟩ := hpre
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  rw [hpre0_eq] at hsub
  obtain ⟨hp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  have hpre3 : (⌜args = [idx.p, idx.n, ptCrop.pDesc, hp0] ∧
      Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .crosscap ∧
      ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧
      hp0 + lcRunStripSpace C idx + rem < 2 ^ w⌝ *
      ((lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCrop) *
        Assn.free hp0 (lcRunStripSpace C idx + rem))) hpre0 cpre0 := by
    simpa only [mul_assoc] using hpre2
  obtain ⟨⟨hargs0, -, -, -, -, hhp0⟩, hpreA⟩ := Assn.pure_mul_apply.mp hpre3
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨mzOut, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨qOut, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨outBuf, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨newHp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨rPtr, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨stOut, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [idx.p, idx.n, ptCrop.pDesc, hp] ∧ o.value = newHp ∧
      hp + 4 < 2 ^ w ∧ mzOut = hp + 5 ∧
      qOut = mzOut + (letterCrossCropDet idx).S_g.graph.n ∧
      outBuf = qOut + (letterCrossCropDet idx).P_crop.encode.length ∧
      newHp ≤ hp + lcRunStripSpace C idx ∧
      mzOut + stOut.M_Z.length < 2 ^ w ∧ qOut + stOut.Q_orig.encode.length < 2 ^ w ∧
      outBuf + 8 + 2 * (letterCrossCropDet idx).S_g.sites.length +
        (letterCrossCropDet idx).S_g.graph.n + (letterCrossCropDet idx).S_g.graph.m < 2 ^ w ∧
      LcRunValidStrip idx stOut⌝ *
      (lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCrop *
        Assn.list hp [mzOut, qOut, outBuf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        Assn.block (qOut + stOut.Q_orig.encode.length)
          ((letterCrossCropDet idx).P_crop.encode.length - stOut.Q_orig.encode.length) *
        lcRunStripHitMem outBuf newHp (letterCrossCropDet idx).S_g stOut rPtr *
        Assn.free newHp rem)) h1 c1 := by
    simpa only [mul_assoc, LcRunValidStrip] using hq2
  obtain ⟨⟨hargs1, hret, hhp4, hmz, hqout, hob, hnewLe, hmzF, hqF, hobF, hval⟩, hqBody⟩ :=
    Assn.pure_mul_apply.mp hq3
  have ehp : hp = hp0 := by
    have := hargs1.symm.trans hargs0; simp only [List.cons.injEq] at this; exact this.2.2.2.1
  subst ehp
  have hsub1 : ∀ a, h1 a ≠ none → hpre0 a ≠ none := fun a ha => hsub a (lcUnion_ne_none_left ha)
  obtain ⟨DA, hDA⟩ :=
    lcFixedDom_exists_mul (lcFixedDom_inputTabs idx ptIn) (lcFixedDom_cropTabs idx ptCrop)
  let hitNoR : Assn :=
    let n := (letterCrossCropDet idx).S_g.graph.n
    let m := (letterCrossCropDet idx).S_g.graph.m
    let sLen := (letterCrossCropDet idx).S_g.sites.length
    let origV := subOrigV n (markPred stOut.M_V)
    let origE := maskOrigE (letterCrossCropDet idx).S_g.graph stOut.M_E
    (outBuf ↦ stOut.XQ.length) * (outBuf + 1 ↦ stOut.YQ.reverse.length) *
    (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
    (outBuf + 5 ↦ rPtr) * (outBuf + 6 ↦ stOut.R_st.encode.length) * (outBuf + 7 ↦ newHp) *
    Assn.list (outBuf + 8) stOut.XQ *
    Assn.block (outBuf + 8 + stOut.XQ.length) (sLen - stOut.XQ.length) *
    Assn.list (outBuf + 8 + sLen) stOut.YQ.reverse *
    Assn.block (outBuf + 8 + sLen + stOut.YQ.reverse.length) (sLen - stOut.YQ.reverse.length) *
    Assn.list (outBuf + 8 + 2 * sLen) stOut.M_V *
    Assn.list (outBuf + 8 + 2 * sLen + n) stOut.M_E *
    Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
    Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
    Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
    Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length)
  have hHitEq : lcRunStripHitMem outBuf newHp (letterCrossCropDet idx).S_g stOut rPtr =
      hitNoR * Assn.list rPtr stOut.R_st.encode := rfl
  have hqReord : ((lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCrop) *
      (Assn.list rPtr stOut.R_st.encode * Assn.free newHp rem) *
      (Assn.list hp [mzOut, qOut, outBuf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        Assn.block (qOut + stOut.Q_orig.encode.length)
          ((letterCrossCropDet idx).P_crop.encode.length - stOut.Q_orig.encode.length) *
        hitNoR)) h1 c1 := by
    have heq : lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCrop *
        Assn.list hp [mzOut, qOut, outBuf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        Assn.block (qOut + stOut.Q_orig.encode.length)
          ((letterCrossCropDet idx).P_crop.encode.length - stOut.Q_orig.encode.length) *
        lcRunStripHitMem outBuf newHp (letterCrossCropDet idx).S_g stOut rPtr *
        Assn.free newHp rem =
      (lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCrop) *
      (Assn.list rPtr stOut.R_st.encode * Assn.free newHp rem) *
      (Assn.list hp [mzOut, qOut, outBuf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        Assn.block (qOut + stOut.Q_orig.encode.length)
          ((letterCrossCropDet idx).P_crop.encode.length - stOut.Q_orig.encode.length) *
        hitNoR) := by
      rw [hHitEq]; ac_rfl
    exact heq ▸ hqBody
  have hBoth := lcFixedDom_in_free hDA hpreA hqReord hsub1
    (lcOwns_mul (owns_list rPtr stOut.R_st.encode) (lcOwns_free newHp rem))
  have hRsub : Set.Ico rPtr (rPtr + stOut.R_st.encode.length) ⊆
      Set.Ico hp (hp + (lcRunStripSpace C idx + rem)) := fun a ha => hBoth (Or.inl ha)
  have hTsub : Set.Ico newHp (newHp + rem) ⊆
      Set.Ico hp (hp + (lcRunStripSpace C idx + rem)) := fun a ha => hBoth (Or.inr ha)
  have hDisj : Disjoint (Set.Ico rPtr (rPtr + stOut.R_st.encode.length))
      (Set.Ico newHp (newHp + rem)) := by
    obtain ⟨hAB, _hC, _cAB, _cC, -, -, -, ⟨_hA, hB, _cA, _cB, -, -, -, -, hhB⟩, -⟩ := hqReord
    exact disjoint_of_owns (owns_list rPtr stOut.R_st.encode) (lcOwns_free newHp rem) hhB
  have hNewGe : 0 < rem → hp ≤ newHp := fun hrem => by
    have hm := hTsub (a := newHp) (by simp only [Set.mem_Ico]; wr_omega)
    simp only [Set.mem_Ico] at hm; wr_omega
  have hR_le : stOut.R_st.encode.length ≤ lcRunStripSpace C idx := by
    have := lcFinset_Ico_card_disj2 hRsub hTsub hDisj; wr_omega
  have hR_fit : rPtr + stOut.R_st.encode.length < 2 ^ w := by
    have hpos := lcRend_encode_pos stOut.R_st
    have hmem := hRsub (a := rPtr + stOut.R_st.encode.length - 1) (by simp only [Set.mem_Ico]; wr_omega)
    simp only [Set.mem_Ico] at hmem; wr_omega
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lcRunStripBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr ⟨mzOut,
    (Assn.iSup_apply _ _ _).mpr ⟨qOut, (Assn.iSup_apply _ _ _).mpr ⟨outBuf,
    (Assn.iSup_apply _ _ _).mpr ⟨newHp, (Assn.iSup_apply _ _ _).mpr ⟨rPtr,
    (Assn.iSup_apply _ _ _).mpr ⟨stOut, ?_⟩⟩⟩⟩⟩⟩⟩
  have hre : (⌜args = [idx.p, idx.n, ptCrop.pDesc, hp] ∧ o.value = newHp ∧
      hp + 4 < 2 ^ w ∧ mzOut = hp + 5 ∧
      qOut = mzOut + (letterCrossCropDet idx).S_g.graph.n ∧
      outBuf = qOut + (letterCrossCropDet idx).P_crop.encode.length ∧
      (0 < rem → hp ≤ newHp) ∧
      newHp ≤ hp + lcRunStripSpace C idx ∧
      mzOut + stOut.M_Z.length < 2 ^ w ∧ qOut + stOut.Q_orig.encode.length < 2 ^ w ∧
      outBuf + 8 + 2 * (letterCrossCropDet idx).S_g.sites.length +
        (letterCrossCropDet idx).S_g.graph.n + (letterCrossCropDet idx).S_g.graph.m < 2 ^ w ∧
      rPtr + stOut.R_st.encode.length < 2 ^ w ∧
      stOut.R_st.encode.length ≤ lcRunStripSpace C idx ∧
      LcRunValidStrip idx stOut⌝ *
      (lcRunInputTabs idx ptIn * lcRunCropTabs idx ptCrop *
        Assn.list hp [mzOut, qOut, outBuf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        Assn.block (qOut + stOut.Q_orig.encode.length)
          ((letterCrossCropDet idx).P_crop.encode.length - stOut.Q_orig.encode.length) *
        lcRunStripHitMem outBuf newHp (letterCrossCropDet idx).S_g stOut rPtr *
        Assn.free newHp rem)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hargs1, hret, hhp4, hmz, hqout, hob, hNewGe, hnewLe, hmzF, hqF, hobF,
      hR_fit, hR_le, hval⟩, hqBody⟩
  simpa only [mul_assoc] using hre

/-- Upgrade any `Meets` proof for `lcRunRectSpec` to `lcRunRectBoundSpec` using `tri_dom_sub`. -/
public theorem lcRunRect_bound {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lcRunRectSpec w).withCost fun x _ => lcRunRectCost x.1 x.2)) :
    Meets w p f ((lcRunRectBoundSpec w).withCost fun x _ => lcRunRectCost x.1 x.2) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨idx, stOut⟩ args st ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨hreg, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lcRunRectBoundSpec] at hpre
  obtain ⟨hpre0, hcr, cpre0, ccr, -, rfl, rfl, hpre1, ⟨rfl, rfl⟩⟩ := hpre
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  obtain ⟨ptCrop0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  obtain ⟨mzOut0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨qOut0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨outBuf0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨newHp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨rPtr0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨hp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  have hpre3 : (⌜args = [idx.n, idx.S.graph.n, idx.S.graph.m, ptCrop0.pDesc, mzOut0, qOut0, outBuf0, hp0] ∧
      LcRunCropFacts idx ∧ LcRunStripFacts idx stOut ∧ ptCrop0.Fits idx w ∧
      mzOut0 + stOut.M_Z.length < 2 ^ w ∧ qOut0 + stOut.Q_orig.encode.length < 2 ^ w ∧
      outBuf0 + flatBlockOutSpace (letterCrossCropDet idx).S_g.graph.n
        (letterCrossCropDet idx).S_g.graph.m (letterCrossCropDet idx).S_g.sites.length < 2 ^ w ∧
      stOut.XQ.length ≤ (letterCrossCropDet idx).S_g.sites.length ∧
      stOut.YQ.length ≤ (letterCrossCropDet idx).S_g.sites.length ∧
      (subOrigV (letterCrossCropDet idx).S_g.graph.n (markPred stOut.M_V)).length ≤
        (letterCrossCropDet idx).S_g.graph.n ∧
      (maskOrigE (letterCrossCropDet idx).S_g.graph stOut.M_E).length ≤
        (letterCrossCropDet idx).S_g.graph.m ∧
      rPtr0 + stOut.R_st.encode.length < 2 ^ w ∧
      hp0 + lcRunRectSpace idx stOut < 2 ^ w⌝ *
      (lcRunCropTabs idx ptCrop0 * Assn.list mzOut0 stOut.M_Z *
        Assn.list qOut0 stOut.Q_orig.encode *
        lcRunStripHitMem outBuf0 newHp0 (letterCrossCropDet idx).S_g stOut rPtr0 *
        Assn.free hp0 (lcRunRectSpace idx stOut))) hpre0 cpre0 := by
    simpa only [mul_assoc] using hpre2
  obtain ⟨⟨hargs0, hcf, hsf, hpt0F, hmz0F, hq0F, hob0F, hXle, hYle, hOVle, hOEle, hr0F, hhp0F⟩, hpreA⟩ :=
    Assn.pure_mul_apply.mp hpre3
  have hob0F' : outBuf0 + 8 + 2 * (letterCrossCropDet idx).S_g.sites.length +
      (letterCrossCropDet idx).S_g.graph.n + (letterCrossCropDet idx).S_g.graph.m < 2 ^ w := by
    dsimp only [flatBlockOutSpace] at hob0F; wr_omega
  have hP' : (⌜st.regs = argRegs args⌝ *
      ((lcRunRectSpec w).withCost fun x _ => lcRunRectCost x.1 x.2).pre (idx, stOut) args)
      (hpre0.union Heap.empty) (cpre0 + lcRunRectCost idx stOut) := by
    refine Assn.pure_mul_apply.mpr ⟨hreg, hpre0, Heap.empty, cpre0, lcRunRectCost idx stOut,
      fun _ => Or.inr rfl, rfl, rfl, ?_, rfl, rfl⟩
    dsimp only [lcRunRectSpec]
    refine (Assn.iSup_apply _ _ _).mpr ⟨ptCrop0, (Assn.iSup_apply _ _ _).mpr ⟨mzOut0,
      (Assn.iSup_apply _ _ _).mpr ⟨qOut0, (Assn.iSup_apply _ _ _).mpr ⟨outBuf0,
      (Assn.iSup_apply _ _ _).mpr ⟨newHp0, (Assn.iSup_apply _ _ _).mpr ⟨rPtr0,
      (Assn.iSup_apply _ _ _).mpr ⟨hp0, ?_⟩⟩⟩⟩⟩⟩⟩
    have hpack : (⌜args = [idx.n, idx.S.graph.n, idx.S.graph.m, ptCrop0.pDesc, mzOut0, qOut0, outBuf0, hp0] ∧
        LcRunStripFacts idx stOut ∧ ptCrop0.Fits idx w ∧
        mzOut0 + stOut.M_Z.length < 2 ^ w ∧ qOut0 + stOut.Q_orig.encode.length < 2 ^ w ∧
        outBuf0 + 8 + 2 * (letterCrossCropDet idx).S_g.sites.length +
          (letterCrossCropDet idx).S_g.graph.n + (letterCrossCropDet idx).S_g.graph.m < 2 ^ w ∧
        rPtr0 + stOut.R_st.encode.length < 2 ^ w ∧
        hp0 + lcRunRectSpace idx stOut < 2 ^ w⌝ *
        (lcRunCropTabs idx ptCrop0 * Assn.list mzOut0 stOut.M_Z *
          Assn.list qOut0 stOut.Q_orig.encode *
          lcRunStripHitMem outBuf0 newHp0 (letterCrossCropDet idx).S_g stOut rPtr0 *
          Assn.free hp0 (lcRunRectSpace idx stOut))) hpre0 cpre0 :=
      Assn.pure_mul_apply.mpr ⟨⟨hargs0, hsf, hpt0F, hmz0F, hq0F, hob0F', hr0F, hhp0F⟩, hpreA⟩
    simpa only [mul_assoc] using hpack
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (idx, stOut) args) st ω (hpre0.union Heap.empty) hf _ hP' hd hin hok hw
  rw [hpre0_eq] at hsub
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  dsimp only [Spec.withCost, lcRunRectSpec] at hq1
  obtain ⟨ptCrop, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨mzOut, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨qOut, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨outBuf, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨newHp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨rPtr, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨ptRect, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [idx.n, idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, mzOut, qOut, outBuf, hp] ∧
      o.value = hp ∧ ptRect.pDesc = hp ∧ ptRect.Fits idx stOut w⌝ *
      (lcRunCropTabs idx ptCrop * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        lcRunStripHitMem outBuf newHp (letterCrossCropDet idx).S_g stOut rPtr *
        lcRunRectTabs idx stOut ptRect)) h1 c1 := by
    simpa only [mul_assoc] using hq2
  obtain ⟨⟨hargs1, hret, hpDesc, hptRF⟩, hqBody⟩ := Assn.pure_mul_apply.mp hq3
  have hsub1 : ∀ a, h1 a ≠ none → hpre0 a ≠ none := fun a ha => hsub a (lcUnion_ne_none_left ha)
  have hCardPre := lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul
    (lcHeapCard_cropTabs idx ptCrop0) (lcHeapCard_list mzOut0 stOut.M_Z))
    (lcHeapCard_list qOut0 stOut.Q_orig.encode))
    (lcHeapCard_stripHitMem outBuf0 newHp0 (letterCrossCropDet idx).S_g stOut rPtr0))
    (lcHeapCard_free hp0 (lcRunRectSpace idx stOut))
  have hCardPost := lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul
    (lcHeapCard_cropTabs idx ptCrop) (lcHeapCard_list mzOut stOut.M_Z))
    (lcHeapCard_list qOut stOut.Q_orig.encode))
    (lcHeapCard_stripHitMem outBuf newHp (letterCrossCropDet idx).S_g stOut rPtr))
    (lcHeapCard_rectTabs idx stOut ptRect)
  have hLe := lcHeapCard_le_of_sub hCardPost hCardPre hqBody hpreA hsub1
  have hrcBound : (letterCrossRectDet idx (letterCrossCropDet idx) stOut).M_rect.F +
      (letterCrossRectDet idx (letterCrossCropDet idx) stOut).rectCells.length +
      ((letterCrossRectDet idx (letterCrossCropDet idx) stOut).rectCells.map Cell.edges).flatten.length ≤
        lcRunRectSpace idx stOut := by
    dsimp only [lcRectTabsCard] at hLe; wr_omega
  have hAddrHit : LcAddrLt w (lcRunStripHitMem outBuf0 newHp0 (letterCrossCropDet idx).S_g stOut rPtr0) := by
    have hMVL := hsf.hMV_len; have hMEL := hsf.hME_len
    dsimp only [flatBlockOutSpace] at hob0F
    unfold lcRunStripHitMem; dsimp only
    repeat apply lcAddrLt_mul
    all_goals
      first
      | (apply lcAddrLt_pointsTo; wr_omega)
      | (apply lcAddrLt_list; exact hr0F)
      | (apply lcAddrLt_list; (try rw [List.length_reverse]); (try rw [hMVL]); (try rw [hMEL]); wr_omega)
      | (apply lcAddrLt_block; (try rw [List.length_reverse]); wr_omega)
  have hAddrPre := lcAddrLt_mul (lcAddrLt_mul (lcAddrLt_mul (lcAddrLt_mul
    (lcAddrLt_cropTabs hcf hpt0F) (lcAddrLt_list hmz0F)) (lcAddrLt_list hq0F)) hAddrHit)
    (lcAddrLt_free hhp0F)
  have hAddr1 : ∀ a, h1 a ≠ none → a + 1 < 2 ^ w :=
    fun a ha => hAddrPre hpre0 cpre0 hpreA a (hsub1 a ha)
  have hin1 : h1.In st'.mem := fun a v hv =>
    hin' a v (by rw [Heap.union_apply, Heap.union_apply, hv]; rfl)
  have hwo' := (Runs.wordsOk hrun hw).1.2
  obtain ⟨hc1, _hrest, _cc1, _crest, hhc1, -, hAc1, -, hinc1, -⟩ := lcPeel_mul (by
    simpa only [mul_assoc] using hqBody : (lcRunCropTabs idx ptCrop *
      (Assn.list mzOut stOut.M_Z * Assn.list qOut stOut.Q_orig.encode *
       lcRunStripHitMem outBuf newHp (letterCrossCropDet idx).S_g stOut rPtr *
       lcRunRectTabs idx stOut ptRect)) h1 c1) hAddr1 hin1
  have hptCropF : ptCrop.Fits idx w := lcCropTabs_fits_of_addrLt hcf hhc1 hAc1 hinc1 hwo'
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lcRunRectBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨ptCrop, (Assn.iSup_apply _ _ _).mpr ⟨mzOut,
    (Assn.iSup_apply _ _ _).mpr ⟨qOut, (Assn.iSup_apply _ _ _).mpr ⟨outBuf,
    (Assn.iSup_apply _ _ _).mpr ⟨newHp, (Assn.iSup_apply _ _ _).mpr ⟨rPtr,
    (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr ⟨ptRect, ?_⟩⟩⟩⟩⟩⟩⟩⟩
  have hre : (⌜args = [idx.n, idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, mzOut, qOut, outBuf, hp] ∧
      o.value = hp ∧ ptCrop.Fits idx w ∧ ptRect.pDesc = hp ∧ ptRect.Fits idx stOut w ∧
      (letterCrossRectDet idx (letterCrossCropDet idx) stOut).M_rect.F +
        (letterCrossRectDet idx (letterCrossCropDet idx) stOut).rectCells.length +
        ((letterCrossRectDet idx (letterCrossCropDet idx) stOut).rectCells.map Cell.edges).flatten.length ≤
          lcRunRectSpace idx stOut ∧
      lcRectTabsCard idx stOut ≤ lcRunRectSpace idx stOut⌝ *
      (lcRunCropTabs idx ptCrop * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        lcRunStripHitMem outBuf newHp (letterCrossCropDet idx).S_g stOut rPtr *
        lcRunRectTabs idx stOut ptRect)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hargs1, hret, hptCropF, hpDesc, hptRF, hrcBound, by wr_omega⟩, hqBody⟩
  simpa only [mul_assoc] using hre

/-- Upgrade any `Meets` proof for `lcRunRefineSpec` to `lcRunRefineBoundSpec` using `tri_dom_sub`. -/
public theorem lcRunRefine_bound {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lcRunRefineSpec w).withCost fun x _ => lcRunRefineCost x.1 x.2)) :
    Meets w p f ((lcRunRefineBoundSpec w).withCost fun x _ => lcRunRefineCost x.1 x.2) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨idx, stOut⟩ args st ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨hreg, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lcRunRefineBoundSpec] at hpre
  obtain ⟨hpre0, hcr, cpre0, ccr, -, rfl, rfl, hpre1, ⟨rfl, rfl⟩⟩ := hpre
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  obtain ⟨ptCrop0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  obtain ⟨ptRect0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨hp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  have hpre3 : (⌜args = [idx.S.graph.n, idx.S.graph.m, ptCrop0.pDesc, ptRect0.pDesc, hp0] ∧
      LcRunCropFacts idx ∧ LcRunStripFacts idx stOut ∧
      LcRunRefineMapFacts idx.S.graph (letterCrossCropDet idx).M_out (letterCrossCropDet idx).outerCells ∧
      LcRunRefineMapFacts idx.S.graph (letterCrossRectDet idx (letterCrossCropDet idx) stOut).M_rect
        (letterCrossRectDet idx (letterCrossCropDet idx) stOut).rectCells ∧
      ptCrop0.Fits idx w ∧ ptRect0.Fits idx stOut w ∧
      hp0 + lcRunRefineSpace idx stOut < 2 ^ w⌝ *
      (lcRunCropTabs idx ptCrop0 * lcRunRectTabs idx stOut ptRect0 *
        Assn.free hp0 (lcRunRefineSpace idx stOut))) hpre0 cpre0 := by
    simpa only [mul_assoc] using hpre2
  obtain ⟨⟨hargs0, hcf, hsf, hrA, hrR, hptC0, hptR0, hhp0F⟩, hpreA⟩ := Assn.pure_mul_apply.mp hpre3
  have hP' : (⌜st.regs = argRegs args⌝ *
      ((lcRunRefineSpec w).withCost fun x _ => lcRunRefineCost x.1 x.2).pre (idx, stOut) args)
      (hpre0.union Heap.empty) (cpre0 + lcRunRefineCost idx stOut) := by
    refine Assn.pure_mul_apply.mpr ⟨hreg, hpre0, Heap.empty, cpre0, lcRunRefineCost idx stOut,
      fun _ => Or.inr rfl, rfl, rfl, ?_, rfl, rfl⟩
    dsimp only [lcRunRefineSpec]
    refine (Assn.iSup_apply _ _ _).mpr ⟨ptCrop0, (Assn.iSup_apply _ _ _).mpr ⟨ptRect0,
      (Assn.iSup_apply _ _ _).mpr ⟨hp0, ?_⟩⟩⟩
    have hpack : (⌜args = [idx.S.graph.n, idx.S.graph.m, ptCrop0.pDesc, ptRect0.pDesc, hp0] ∧
        LcRunRefineMapFacts idx.S.graph (letterCrossCropDet idx).M_out (letterCrossCropDet idx).outerCells ∧
        LcRunRefineMapFacts idx.S.graph (letterCrossRectDet idx (letterCrossCropDet idx) stOut).M_rect
          (letterCrossRectDet idx (letterCrossCropDet idx) stOut).rectCells ∧
        ptCrop0.Fits idx w ∧ ptRect0.Fits idx stOut w ∧
        hp0 + lcRunRefineSpace idx stOut < 2 ^ w⌝ *
        (lcRunCropTabs idx ptCrop0 * lcRunRectTabs idx stOut ptRect0 *
          Assn.free hp0 (lcRunRefineSpace idx stOut))) hpre0 cpre0 :=
      Assn.pure_mul_apply.mpr ⟨⟨hargs0, hrA, hrR, hptC0, hptR0, hhp0F⟩, hpreA⟩
    simpa only [mul_assoc] using hpack
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (idx, stOut) args) st ω (hpre0.union Heap.empty) hf _ hP' hd hin hok hw
  rw [hpre0_eq] at hsub
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  dsimp only [Spec.withCost, lcRunRefineSpec] at hq1
  obtain ⟨ptCrop, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨ptRect, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨ptRef, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, ptRect.pDesc, hp] ∧
      o.value = hp ∧ ptRef.pDesc = hp ∧ ptRef.Fits idx stOut w⌝ *
      (lcRunCropTabs idx ptCrop * lcRunRectTabs idx stOut ptRect *
        lcRunRefineTabs idx stOut ptRef)) h1 c1 := by
    simpa only [mul_assoc] using hq2
  obtain ⟨⟨hargs1, hret, hpDesc, hptRefF⟩, hqBody⟩ := Assn.pure_mul_apply.mp hq3
  have hsub1 : ∀ a, h1 a ≠ none → hpre0 a ≠ none := fun a ha => hsub a (lcUnion_ne_none_left ha)
  have hrm := lcRunRect_masks_len_of_facts idx stOut hsf
  have hAddrPre := lcAddrLt_mul (lcAddrLt_mul (lcAddrLt_cropTabs hcf hptC0)
    (lcAddrLt_rectTabs hrm hptR0)) (lcAddrLt_free hhp0F)
  have hAddr1 : ∀ a, h1 a ≠ none → a + 1 < 2 ^ w :=
    fun a ha => hAddrPre hpre0 cpre0 hpreA a (hsub1 a ha)
  have hin1 : h1.In st'.mem := fun a v hv =>
    hin' a v (by rw [Heap.union_apply, Heap.union_apply, hv]; rfl)
  have hwo' := (Runs.wordsOk hrun hw).1.2
  obtain ⟨hcr, _href, _ccr, _cref, hhcr, -, hAcr, -, hincr, -⟩ := lcPeel_mul hqBody hAddr1 hin1
  obtain ⟨hc1, hr1, _cc1, _cr1, hhc1, hhr1, hAc1, hAr1, hinc1, hinr1⟩ := lcPeel_mul hhcr hAcr hincr
  have hptCropF : ptCrop.Fits idx w := lcCropTabs_fits_of_addrLt hcf hhc1 hAc1 hinc1 hwo'
  have hptRectF : ptRect.Fits idx stOut w := lcRectTabs_fits_of_addrLt hrm hhr1 hAr1 hinr1 hwo'
  have hRefCard : lcRefineTabsCard idx stOut ≤ lcRunRefineSpace idx stOut := by
    have hCardPre := lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_cropTabs idx ptCrop0)
      (lcHeapCard_rectTabs idx stOut ptRect0)) (lcHeapCard_free hp0 (lcRunRefineSpace idx stOut))
    have hCardPost := lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_cropTabs idx ptCrop)
      (lcHeapCard_rectTabs idx stOut ptRect)) (lcHeapCard_refineTabs idx stOut ptRef)
    have hLe := lcHeapCard_le_of_sub hCardPost hCardPre hqBody hpreA hsub1
    wr_omega
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lcRunRefineBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨ptCrop, (Assn.iSup_apply _ _ _).mpr ⟨ptRect,
    (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr ⟨ptRef, ?_⟩⟩⟩⟩
  have hre : (⌜args = [idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, ptRect.pDesc, hp] ∧
      o.value = hp ∧ ptCrop.Fits idx w ∧ ptRect.Fits idx stOut w ∧
      ptRef.pDesc = hp ∧ ptRef.Fits idx stOut w ∧
      lcRefineTabsCard idx stOut ≤ lcRunRefineSpace idx stOut⌝ *
      (lcRunCropTabs idx ptCrop * lcRunRectTabs idx stOut ptRect *
        lcRunRefineTabs idx stOut ptRef)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hargs1, hret, hptCropF, hptRectF, hpDesc, hptRefF, hRefCard⟩, hqBody⟩
  simpa only [mul_assoc] using hre

end BoundProofs

end MinorDecomp
