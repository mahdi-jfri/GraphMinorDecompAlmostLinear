/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunMainFootprintBase
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Heap Footprint Bounds for Planar Stages 2a, (b), and (c) (`BandAlgoPlanarRunMainFootprint`)

Uses `tri_dom_sub` and the table footprint primitives in `BandAlgoPlanarRunMainFootprintBase` to
strengthen `lpRunStripSpec`, `lpRunRectSpec`, and `lpRunRefBandSpec`:

- `lpRunStrip_bound`: derives `0 < rem → hp ≤ newHp`, `rPtr + st.R_st.encode.length < 2 ^ w`,
  and `st.R_st.encode.length ≤ lpRunStripSpace C I` from `lpRunStripSpec`.
- `lpRunRect_bound`: derives `ptCrop.Fits I w` and `lpRectTabsCard I st ≤ lpRunRectSpace I st`
  from `lpRunRectSpec`.
- `lpRunRefBand_bound`: derives `ptCrop.Fits I w`, `ptRect.Fits I st w`, and
  `lpRefBandTabsCard I st surfCh ≤ lpRunRefBandSpace I st` from `lpRunRefBandSpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Strengthened Stage 2a, (b), and (c) Specifications -/

/-- `lpRunStripSpec` strengthened with `0 < rem → hp ≤ newHp`,
`rPtr + st.R_st.encode.length < 2 ^ w`, and `st.R_st.encode.length ≤ lpRunStripSpace C I`. -/
noncomputable def lpRunStripBoundSpec (w : ℕ) (C : ℕ → ℕ) :
    Spec (Lemma107PlanarInput × ℕ × LpRunCropPtrs × ℕ) where
  pre := (lpRunStripSpec w C).pre
  post := fun (I, inPtr, ptCrop, rem) args ret =>
    ⨆ (hp : ℕ) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (st : PlanarStripOut),
      let cr := planarCropDet I
      ⌜args = [I.p, I.n, ptCrop.pDesc, hp] ∧
        ret = newHp ∧
        hp + 4 < 2 ^ w ∧
        mzOut = hp + 4 ∧
        qOut = mzOut + cr.S_g.graph.n ∧
        outBuf = qOut + cr.P_crop.encode.length ∧
        (0 < rem → hp ≤ newHp) ∧
        newHp ≤ hp + lpRunStripSpace C I ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        qOut + st.Q_orig.encode.length < 2 ^ w ∧
        outBuf + 8 + 2 * cr.S_g.sites.length + cr.S_g.graph.n + cr.S_g.graph.m < 2 ^ w ∧
        rPtr + st.R_st.encode.length < 2 ^ w ∧
        st.R_st.encode.length ≤ lpRunStripSpace C I ∧
        (∃ cc : PlanarCropCert I,
          PlanarStripPost (planarStripInput cc cr.Gd_crop cr.mCI0 rem) st)⌝ *
      Assn.list inPtr I.enc *
      lpRunCropTabs I ptCrop *
      Assn.list hp [mzOut, qOut, outBuf, newHp] *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      Assn.block (qOut + st.Q_orig.encode.length)
        (cr.P_crop.encode.length - st.Q_orig.encode.length) *
      lpRunStripHitMem outBuf newHp cr.S_g st rPtr *
      Assn.free newHp rem

/-- `lpRunRectSpec` strengthened with `ptCrop.Fits I w` and
`lpRectTabsCard I st ≤ lpRunRectSpace I st`. -/
noncomputable def lpRunRectBoundSpec (w : ℕ) : Spec (Lemma107PlanarInput × PlanarStripOut) where
  pre := fun (I, st) args =>
    let cr := planarCropDet I
    ⨆ (ptCrop : LpRunCropPtrs) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (hp : ℕ),
      ⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop.pDesc, mzOut, qOut, outBuf, hp] ∧
        (∃ (cc : PlanarCropCert I) (rem : ℕ),
          PlanarStripPost (planarStripInput cc cr.Gd_crop cr.mCI0 rem) st) ∧
        ptCrop.Fits I w ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        qOut + st.Q_orig.encode.length < 2 ^ w ∧
        outBuf + flatBlockOutSpace cr.S_g.graph.n cr.S_g.graph.m cr.S_g.sites.length < 2 ^ w ∧
        st.XQ.length ≤ cr.S_g.sites.length ∧ st.YQ.length ≤ cr.S_g.sites.length ∧
        (subOrigV cr.S_g.graph.n (markPred st.M_V)).length ≤ cr.S_g.graph.n ∧
        (maskOrigE cr.S_g.graph st.M_E).length ≤ cr.S_g.graph.m ∧
        rPtr + st.R_st.encode.length < 2 ^ w ∧
        hp + lpRunRectSpace I st < 2 ^ w⌝ *
      lpRunCropTabs I ptCrop *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      lpRunStripHitMem outBuf newHp cr.S_g st rPtr *
      Assn.free hp (lpRunRectSpace I st)
  post := fun (I, st) args ret =>
    let cr := planarCropDet I
    ⨆ (ptCrop : LpRunCropPtrs) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (newHp : ℕ) (rPtr : ℕ)
      (hp : ℕ) (ptRect : LpRunRectPtrs),
      ⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop.pDesc, mzOut, qOut, outBuf, hp] ∧
        ret = hp ∧ ptCrop.Fits I w ∧ ptRect.pDesc = hp ∧ ptRect.Fits I st w ∧
        lpRectTabsCard I st ≤ lpRunRectSpace I st⌝ *
      lpRunCropTabs I ptCrop *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      lpRunStripHitMem outBuf newHp cr.S_g st rPtr *
      lpRunRectTabs I st ptRect

/-- `lpRunRefBandSpec` strengthened with `ptCrop.Fits I w`, `ptRect.Fits I st w`, and
`lpRefBandTabsCard I st surfCh ≤ lpRunRefBandSpace I st`. -/
noncomputable def lpRunRefBandBoundSpec (w : ℕ) : Spec (Lemma107PlanarInput × PlanarStripOut) where
  pre := (lpRunRefBandSpec w).pre
  post := fun (I, st) args ret =>
    let cr := planarCropDet I
    let rc2 := planarRectDet I cr st
    let rb := planarRefBandDet cr rc2
    ⨆ (ptCrop : LpRunCropPtrs) (ptRect : LpRunRectPtrs) (hp : ℕ)
      (ptRef : LpRunRefBandPtrs) (surfCh : List ℕ),
      ⌜args = [I.S.graph.n, I.S.graph.m, ptCrop.pDesc, ptRect.pDesc, hp] ∧
        ret = hp ∧ ptCrop.Fits I w ∧ ptRect.Fits I st w ∧
        ptRef.pDesc = hp ∧ LpSurfChordOk rb surfCh ∧ ptRef.Fits I st w ∧
        lpRefBandTabsCard I st surfCh ≤ lpRunRefBandSpace I st⌝ *
      lpRunCropTabs I ptCrop *
      lpRunRectTabs I st ptRect *
      lpRunRefBandTabs I st ptRef surfCh

end

/-! ## 2. Footprint Upgrade Theorems -/

section PlanarBoundProofs

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet
  cylParts encParts Lemma107PlanarInput.enc

/-- Upgrade any `Meets` proof for `lpRunStripSpec` to `lpRunStripBoundSpec` using `tri_dom_sub`. -/
public theorem lpRunStrip_bound {w : ℕ} {p : Program} {f : ℕ} {C : ℕ → ℕ}
    (h : Meets w p f ((lpRunStripSpec w C).withCost fun x _ => lpRunStripCost C x.1)) :
    Meets w p f ((lpRunStripBoundSpec w C).withCost fun x _ => lpRunStripCost C x.1) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨I, inPtr, ptCrop, rem⟩ args st ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (I, inPtr, ptCrop, rem) args) st ω h0 hf c0 hP hd hin hok hw
  obtain ⟨-, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lpRunStripBoundSpec, lpRunStripSpec] at hpre hq
  obtain ⟨hpre0, hcr, cpre0, ccr, -, rfl, -, hpre1, ⟨rfl, -⟩⟩ := hpre
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  rw [hpre0_eq] at hsub
  obtain ⟨hp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  have hpre3 : (⌜args = [I.p, I.n, ptCrop.pDesc, hp0] ∧ I.Pre lemma107PlanarD ∧
      inPtr + I.enc.length < 2 ^ w ∧ ptCrop.Fits I w ∧
      hp0 + lpRunStripSpace C I + rem < 2 ^ w⌝ *
      ((Assn.list inPtr I.enc * lpRunCropTabs I ptCrop) *
        Assn.free hp0 (lpRunStripSpace C I + rem))) hpre0 cpre0 := by
    simpa only [mul_assoc] using hpre2
  obtain ⟨⟨hargs0, -, -, -, hhp0F⟩, hpreA⟩ := Assn.pure_mul_apply.mp hpre3
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨mzOut, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨qOut, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨outBuf, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨newHp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨rPtr, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨stOut, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [I.p, I.n, ptCrop.pDesc, hp] ∧ o.value = newHp ∧
      hp + 4 < 2 ^ w ∧ mzOut = hp + 4 ∧
      qOut = mzOut + (planarCropDet I).S_g.graph.n ∧
      outBuf = qOut + (planarCropDet I).P_crop.encode.length ∧
      newHp ≤ hp + lpRunStripSpace C I ∧
      mzOut + stOut.M_Z.length < 2 ^ w ∧ qOut + stOut.Q_orig.encode.length < 2 ^ w ∧
      outBuf + 8 + 2 * (planarCropDet I).S_g.sites.length +
        (planarCropDet I).S_g.graph.n + (planarCropDet I).S_g.graph.m < 2 ^ w ∧
      (∃ cc : PlanarCropCert I,
        PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) stOut)⌝ *
      (Assn.list inPtr I.enc * lpRunCropTabs I ptCrop *
        Assn.list hp [mzOut, qOut, outBuf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        Assn.block (qOut + stOut.Q_orig.encode.length)
          ((planarCropDet I).P_crop.encode.length - stOut.Q_orig.encode.length) *
        lpRunStripHitMem outBuf newHp (planarCropDet I).S_g stOut rPtr *
        Assn.free newHp rem)) h1 c1 := by
    simpa only [mul_assoc] using hq2
  obtain ⟨⟨hargs1, hret, hhp4, hmz, hqout, hob, hnewLe, hmzF, hqF, hobF, hpost⟩, hqBody⟩ :=
    Assn.pure_mul_apply.mp hq3
  have ehp : hp = hp0 := by
    have := hargs1.symm.trans hargs0; simp only [List.cons.injEq] at this; exact this.2.2.2.1
  subst ehp
  have hsub1 : ∀ a, h1 a ≠ none → hpre0 a ≠ none := fun a ha => hsub a (lcUnion_ne_none_left ha)
  obtain ⟨DA, hDA⟩ :=
    lcFixedDom_exists_mul ⟨_, lcFixedDom_list inPtr I.enc⟩ (lpFixedDom_cropTabs I ptCrop)
  let hitNoR : Assn :=
    let n := (planarCropDet I).S_g.graph.n
    let m := (planarCropDet I).S_g.graph.m
    let sLen := (planarCropDet I).S_g.sites.length
    let origV := subOrigV n (markPred stOut.M_V)
    let origE := maskOrigE (planarCropDet I).S_g.graph stOut.M_E
    (outBuf ↦ stOut.XQ.length) * (outBuf + 1 ↦ stOut.YQ.length) *
    (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
    (outBuf + 5 ↦ rPtr) * (outBuf + 6 ↦ stOut.R_st.encode.length) * (outBuf + 7 ↦ newHp) *
    Assn.list (outBuf + 8) stOut.XQ *
    Assn.block (outBuf + 8 + stOut.XQ.length) (sLen - stOut.XQ.length) *
    Assn.list (outBuf + 8 + sLen) stOut.YQ *
    Assn.block (outBuf + 8 + sLen + stOut.YQ.length) (sLen - stOut.YQ.length) *
    Assn.list (outBuf + 8 + 2 * sLen) stOut.M_V *
    Assn.list (outBuf + 8 + 2 * sLen + n) stOut.M_E *
    Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
    Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
    Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
    Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length)
  have hHitEq : lpRunStripHitMem outBuf newHp (planarCropDet I).S_g stOut rPtr =
      hitNoR * Assn.list rPtr stOut.R_st.encode := rfl
  have hqReord : ((Assn.list inPtr I.enc * lpRunCropTabs I ptCrop) *
      (Assn.list rPtr stOut.R_st.encode * Assn.free newHp rem) *
      (Assn.list hp [mzOut, qOut, outBuf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        Assn.block (qOut + stOut.Q_orig.encode.length)
          ((planarCropDet I).P_crop.encode.length - stOut.Q_orig.encode.length) *
        hitNoR)) h1 c1 := by
    have heq : Assn.list inPtr I.enc * lpRunCropTabs I ptCrop *
        Assn.list hp [mzOut, qOut, outBuf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        Assn.block (qOut + stOut.Q_orig.encode.length)
          ((planarCropDet I).P_crop.encode.length - stOut.Q_orig.encode.length) *
        lpRunStripHitMem outBuf newHp (planarCropDet I).S_g stOut rPtr *
        Assn.free newHp rem =
      (Assn.list inPtr I.enc * lpRunCropTabs I ptCrop) *
      (Assn.list rPtr stOut.R_st.encode * Assn.free newHp rem) *
      (Assn.list hp [mzOut, qOut, outBuf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        Assn.block (qOut + stOut.Q_orig.encode.length)
          ((planarCropDet I).P_crop.encode.length - stOut.Q_orig.encode.length) *
        hitNoR) := by
      rw [hHitEq]; ac_rfl
    exact heq ▸ hqBody
  have hBoth := lcFixedDom_in_free hDA hpreA hqReord hsub1
    (lcOwns_mul (owns_list rPtr stOut.R_st.encode) (lcOwns_free newHp rem))
  have hRsub : Set.Ico rPtr (rPtr + stOut.R_st.encode.length) ⊆
      Set.Ico hp (hp + (lpRunStripSpace C I + rem)) := fun a ha => hBoth (Or.inl ha)
  have hTsub : Set.Ico newHp (newHp + rem) ⊆
      Set.Ico hp (hp + (lpRunStripSpace C I + rem)) := fun a ha => hBoth (Or.inr ha)
  have hDisj : Disjoint (Set.Ico rPtr (rPtr + stOut.R_st.encode.length))
      (Set.Ico newHp (newHp + rem)) := by
    obtain ⟨hAB, _hC, _cAB, _cC, -, -, -, ⟨_hA, hB, _cA, _cB, -, -, -, -, hhB⟩, -⟩ := hqReord
    exact disjoint_of_owns (owns_list rPtr stOut.R_st.encode) (lcOwns_free newHp rem) hhB
  have hNewGe : 0 < rem → hp ≤ newHp := fun hrem => by
    have hm := hTsub (a := newHp) (by simp only [Set.mem_Ico]; wr_omega)
    simp only [Set.mem_Ico] at hm; wr_omega
  have hR_le : stOut.R_st.encode.length ≤ lpRunStripSpace C I := by
    have := lcFinset_Ico_card_disj2 hRsub hTsub hDisj; wr_omega
  have hR_fit : rPtr + stOut.R_st.encode.length < 2 ^ w := by
    have hpos := lcRend_encode_pos stOut.R_st
    have hmem := hRsub (a := rPtr + stOut.R_st.encode.length - 1) (by simp only [Set.mem_Ico]; wr_omega)
    simp only [Set.mem_Ico] at hmem; wr_omega
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lpRunStripBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr ⟨mzOut,
    (Assn.iSup_apply _ _ _).mpr ⟨qOut, (Assn.iSup_apply _ _ _).mpr ⟨outBuf,
    (Assn.iSup_apply _ _ _).mpr ⟨newHp, (Assn.iSup_apply _ _ _).mpr ⟨rPtr,
    (Assn.iSup_apply _ _ _).mpr ⟨stOut, ?_⟩⟩⟩⟩⟩⟩⟩
  have hre : (⌜args = [I.p, I.n, ptCrop.pDesc, hp] ∧ o.value = newHp ∧
      hp + 4 < 2 ^ w ∧ mzOut = hp + 4 ∧
      qOut = mzOut + (planarCropDet I).S_g.graph.n ∧
      outBuf = qOut + (planarCropDet I).P_crop.encode.length ∧
      (0 < rem → hp ≤ newHp) ∧
      newHp ≤ hp + lpRunStripSpace C I ∧
      mzOut + stOut.M_Z.length < 2 ^ w ∧ qOut + stOut.Q_orig.encode.length < 2 ^ w ∧
      outBuf + 8 + 2 * (planarCropDet I).S_g.sites.length +
        (planarCropDet I).S_g.graph.n + (planarCropDet I).S_g.graph.m < 2 ^ w ∧
      rPtr + stOut.R_st.encode.length < 2 ^ w ∧
      stOut.R_st.encode.length ≤ lpRunStripSpace C I ∧
      (∃ cc : PlanarCropCert I,
        PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) stOut)⌝ *
      (Assn.list inPtr I.enc * lpRunCropTabs I ptCrop *
        Assn.list hp [mzOut, qOut, outBuf, newHp] * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        Assn.block (qOut + stOut.Q_orig.encode.length)
          ((planarCropDet I).P_crop.encode.length - stOut.Q_orig.encode.length) *
        lpRunStripHitMem outBuf newHp (planarCropDet I).S_g stOut rPtr *
        Assn.free newHp rem)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hargs1, hret, hhp4, hmz, hqout, hob, hNewGe, hnewLe, hmzF, hqF, hobF,
      hR_fit, hR_le, hpost⟩, hqBody⟩
  simpa only [mul_assoc] using hre

/-- Upgrade any `Meets` proof for `lpRunRectSpec` to `lpRunRectBoundSpec` using `tri_dom_sub`. -/
public theorem lpRunRect_bound {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lpRunRectSpec w).withCost fun x _ => lpRunRectCost x.1 x.2)) :
    Meets w p f ((lpRunRectBoundSpec w).withCost fun x _ => lpRunRectCost x.1 x.2) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨I, stOut⟩ args st ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨hreg, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lpRunRectBoundSpec] at hpre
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
  have hpre3 : (⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop0.pDesc, mzOut0, qOut0, outBuf0, hp0] ∧
      (∃ (cc : PlanarCropCert I) (rem : ℕ),
        PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) stOut) ∧
      ptCrop0.Fits I w ∧
      mzOut0 + stOut.M_Z.length < 2 ^ w ∧ qOut0 + stOut.Q_orig.encode.length < 2 ^ w ∧
      outBuf0 + flatBlockOutSpace (planarCropDet I).S_g.graph.n
        (planarCropDet I).S_g.graph.m (planarCropDet I).S_g.sites.length < 2 ^ w ∧
      stOut.XQ.length ≤ (planarCropDet I).S_g.sites.length ∧
      stOut.YQ.length ≤ (planarCropDet I).S_g.sites.length ∧
      (subOrigV (planarCropDet I).S_g.graph.n (markPred stOut.M_V)).length ≤
        (planarCropDet I).S_g.graph.n ∧
      (maskOrigE (planarCropDet I).S_g.graph stOut.M_E).length ≤
        (planarCropDet I).S_g.graph.m ∧
      rPtr0 + stOut.R_st.encode.length < 2 ^ w ∧
      hp0 + lpRunRectSpace I stOut < 2 ^ w⌝ *
      (lpRunCropTabs I ptCrop0 * Assn.list mzOut0 stOut.M_Z *
        Assn.list qOut0 stOut.Q_orig.encode *
        lpRunStripHitMem outBuf0 newHp0 (planarCropDet I).S_g stOut rPtr0 *
        Assn.free hp0 (lpRunRectSpace I stOut))) hpre0 cpre0 := by
    simpa only [mul_assoc] using hpre2
  obtain ⟨⟨hargs0, hspost, hpt0F, hmz0F, hq0F, hob0F, hXle, hYle, hOVle, hOEle, hr0F, hhp0F⟩, hpreA⟩ :=
    Assn.pure_mul_apply.mp hpre3
  have hob0F' : outBuf0 + 8 + 2 * (planarCropDet I).S_g.sites.length +
      (planarCropDet I).S_g.graph.n + (planarCropDet I).S_g.graph.m < 2 ^ w := by
    dsimp only [flatBlockOutSpace] at hob0F; wr_omega
  have hP' : (⌜st.regs = argRegs args⌝ *
      ((lpRunRectSpec w).withCost fun x _ => lpRunRectCost x.1 x.2).pre (I, stOut) args)
      (hpre0.union Heap.empty) (cpre0 + lpRunRectCost I stOut) := by
    refine Assn.pure_mul_apply.mpr ⟨hreg, hpre0, Heap.empty, cpre0, lpRunRectCost I stOut,
      fun _ => Or.inr rfl, rfl, rfl, ?_, rfl, rfl⟩
    dsimp only [lpRunRectSpec]
    refine (Assn.iSup_apply _ _ _).mpr ⟨ptCrop0, (Assn.iSup_apply _ _ _).mpr ⟨mzOut0,
      (Assn.iSup_apply _ _ _).mpr ⟨qOut0, (Assn.iSup_apply _ _ _).mpr ⟨outBuf0,
      (Assn.iSup_apply _ _ _).mpr ⟨newHp0, (Assn.iSup_apply _ _ _).mpr ⟨rPtr0,
      (Assn.iSup_apply _ _ _).mpr ⟨hp0, ?_⟩⟩⟩⟩⟩⟩⟩
    have hpack : (⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop0.pDesc, mzOut0, qOut0, outBuf0, hp0] ∧
        (∃ (cc : PlanarCropCert I) (rem : ℕ),
          PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) stOut) ∧
        ptCrop0.Fits I w ∧
        mzOut0 + stOut.M_Z.length < 2 ^ w ∧ qOut0 + stOut.Q_orig.encode.length < 2 ^ w ∧
        outBuf0 + 8 + 2 * (planarCropDet I).S_g.sites.length +
          (planarCropDet I).S_g.graph.n + (planarCropDet I).S_g.graph.m < 2 ^ w ∧
        rPtr0 + stOut.R_st.encode.length < 2 ^ w ∧
        hp0 + lpRunRectSpace I stOut < 2 ^ w⌝ *
        (lpRunCropTabs I ptCrop0 * Assn.list mzOut0 stOut.M_Z *
          Assn.list qOut0 stOut.Q_orig.encode *
          lpRunStripHitMem outBuf0 newHp0 (planarCropDet I).S_g stOut rPtr0 *
          Assn.free hp0 (lpRunRectSpace I stOut))) hpre0 cpre0 :=
      Assn.pure_mul_apply.mpr ⟨⟨hargs0, hspost, hpt0F, hmz0F, hq0F, hob0F', hr0F, hhp0F⟩, hpreA⟩
    simpa only [mul_assoc] using hpack
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (I, stOut) args) st ω (hpre0.union Heap.empty) hf _ hP' hd hin hok hw
  rw [hpre0_eq] at hsub
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  dsimp only [Spec.withCost, lpRunRectSpec] at hq1
  obtain ⟨ptCrop, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨mzOut, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨qOut, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨outBuf, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨newHp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨rPtr, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨ptRect, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop.pDesc, mzOut, qOut, outBuf, hp] ∧
      o.value = hp ∧ ptRect.pDesc = hp ∧ ptRect.Fits I stOut w⌝ *
      (lpRunCropTabs I ptCrop * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        lpRunStripHitMem outBuf newHp (planarCropDet I).S_g stOut rPtr *
        lpRunRectTabs I stOut ptRect)) h1 c1 := by
    simpa only [mul_assoc] using hq2
  obtain ⟨⟨hargs1, hret, hpDesc, hptRF⟩, hqBody⟩ := Assn.pure_mul_apply.mp hq3
  have hsub1 : ∀ a, h1 a ≠ none → hpre0 a ≠ none := fun a ha => hsub a (lcUnion_ne_none_left ha)
  have hCardPre := lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul
    (lpHeapCard_cropTabs I ptCrop0) (lcHeapCard_list mzOut0 stOut.M_Z))
    (lcHeapCard_list qOut0 stOut.Q_orig.encode))
    (lpHeapCard_stripHitMem outBuf0 newHp0 (planarCropDet I).S_g stOut rPtr0))
    (lcHeapCard_free hp0 (lpRunRectSpace I stOut))
  have hCardPost := lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_mul
    (lpHeapCard_cropTabs I ptCrop) (lcHeapCard_list mzOut stOut.M_Z))
    (lcHeapCard_list qOut stOut.Q_orig.encode))
    (lpHeapCard_stripHitMem outBuf newHp (planarCropDet I).S_g stOut rPtr))
    (lpHeapCard_rectTabs I stOut ptRect)
  have hLe := lcHeapCard_le_of_sub hCardPost hCardPre hqBody hpreA hsub1
  have hrcBound : lpRectTabsCard I stOut ≤ lpRunRectSpace I stOut := by wr_omega
  obtain ⟨cc0, rem0, hst0⟩ := hspost
  have hsf := lpRunRectStripFacts_of_post cc0 hst0
  have hMVL : stOut.M_V.length = (planarCropDet I).S_g.graph.n := hsf.hMV_len
  have hMEL : stOut.M_E.length = (planarCropDet I).S_g.graph.m := hsf.hME_len
  have hAddrHit : LcAddrLt w (lpRunStripHitMem outBuf0 newHp0 (planarCropDet I).S_g stOut rPtr0) := by
    dsimp only [flatBlockOutSpace] at hob0F
    unfold lpRunStripHitMem; dsimp only
    repeat apply lcAddrLt_mul
    all_goals
      first
      | (apply lcAddrLt_pointsTo; wr_omega)
      | (apply lcAddrLt_list; exact hr0F)
      | (apply lcAddrLt_list; (try rw [hMVL]); (try rw [hMEL]); wr_omega)
      | (apply lcAddrLt_block; wr_omega)
  have hAddrPre := lcAddrLt_mul (lcAddrLt_mul (lcAddrLt_mul (lcAddrLt_mul
    (lpAddrLt_cropTabs hpt0F) (lcAddrLt_list hmz0F)) (lcAddrLt_list hq0F)) hAddrHit)
    (lcAddrLt_free hhp0F)
  have hAddr1 : ∀ a, h1 a ≠ none → a + 1 < 2 ^ w :=
    fun a ha => hAddrPre hpre0 cpre0 hpreA a (hsub1 a ha)
  have hin1 : h1.In st'.mem := fun a v hv =>
    hin' a v (by rw [Heap.union_apply, Heap.union_apply, hv]; rfl)
  have hwo' := (Runs.wordsOk hrun hw).1.2
  obtain ⟨hc1, _hrest, _cc1, _crest, hhc1, -, hAc1, -, hinc1, -⟩ := lcPeel_mul (by
    simpa only [mul_assoc] using hqBody : (lpRunCropTabs I ptCrop *
      (Assn.list mzOut stOut.M_Z * Assn.list qOut stOut.Q_orig.encode *
       lpRunStripHitMem outBuf newHp (planarCropDet I).S_g stOut rPtr *
       lpRunRectTabs I stOut ptRect)) h1 c1) hAddr1 hin1
  have hptCropF : ptCrop.Fits I w := lpCropTabs_fits_of_addrLt hhc1 hAc1 hinc1 hwo'
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lpRunRectBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨ptCrop, (Assn.iSup_apply _ _ _).mpr ⟨mzOut,
    (Assn.iSup_apply _ _ _).mpr ⟨qOut, (Assn.iSup_apply _ _ _).mpr ⟨outBuf,
    (Assn.iSup_apply _ _ _).mpr ⟨newHp, (Assn.iSup_apply _ _ _).mpr ⟨rPtr,
    (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr ⟨ptRect, ?_⟩⟩⟩⟩⟩⟩⟩⟩
  have hre : (⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop.pDesc, mzOut, qOut, outBuf, hp] ∧
      o.value = hp ∧ ptCrop.Fits I w ∧ ptRect.pDesc = hp ∧ ptRect.Fits I stOut w ∧
      lpRectTabsCard I stOut ≤ lpRunRectSpace I stOut⌝ *
      (lpRunCropTabs I ptCrop * Assn.list mzOut stOut.M_Z *
        Assn.list qOut stOut.Q_orig.encode *
        lpRunStripHitMem outBuf newHp (planarCropDet I).S_g stOut rPtr *
        lpRunRectTabs I stOut ptRect)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hargs1, hret, hptCropF, hpDesc, hptRF, hrcBound⟩, hqBody⟩
  simpa only [mul_assoc] using hre

/-- Upgrade any `Meets` proof for `lpRunRefBandSpec` to `lpRunRefBandBoundSpec` using
`tri_dom_sub`. -/
public theorem lpRunRefBand_bound {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((lpRunRefBandSpec w).withCost fun x _ => lpRunRefBandCost x.1 x.2)) :
    Meets w p f ((lpRunRefBandBoundSpec w).withCost fun x _ => lpRunRefBandCost x.1 x.2) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨I, stOut⟩ args st ω h0 hf c0 hP hd hin hok hw => ?_⟩
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩ :=
    tri_dom_sub (ht (I, stOut) args) st ω h0 hf c0 hP hd hin hok hw
  obtain ⟨-, hpre⟩ := Assn.pure_mul_apply.mp hP
  dsimp only [Spec.withCost, lpRunRefBandBoundSpec, lpRunRefBandSpec] at hpre hq
  obtain ⟨hpre0, hcr, cpre0, ccr, -, rfl, -, hpre1, ⟨rfl, -⟩⟩ := hpre
  have hpre0_eq : hpre0.union Heap.empty = hpre0 := by
    funext a; rw [Heap.union_apply]; cases hpre0 a <;> rfl
  rw [hpre0_eq] at hsub
  obtain ⟨ptCrop0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre1
  obtain ⟨ptRect0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  obtain ⟨hp0, hpre2⟩ := (Assn.iSup_apply _ _ _).mp hpre2
  have hpre3 : (⌜args = [I.S.graph.n, I.S.graph.m, ptCrop0.pDesc, ptRect0.pDesc, hp0] ∧
      I.Pre lemma107PlanarD ∧
      (∃ (cc : PlanarCropCert I) (rem : ℕ),
        PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) stOut) ∧
      ptCrop0.Fits I w ∧ ptRect0.Fits I stOut w ∧
      hp0 + lpRunRefBandSpace I stOut < 2 ^ w⌝ *
      (lpRunCropTabs I ptCrop0 * lpRunRectTabs I stOut ptRect0 *
        Assn.free hp0 (lpRunRefBandSpace I stOut))) hpre0 cpre0 := by
    simpa only [mul_assoc] using hpre2
  obtain ⟨⟨hargs0, _, hspost, hptC0, hptR0, hhp0F⟩, hpreA⟩ := Assn.pure_mul_apply.mp hpre3
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq1, hgc⟩ := hq
  obtain ⟨ptCrop, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq1
  obtain ⟨ptRect, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨hp, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨ptRef, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  obtain ⟨surfCh, hq2⟩ := (Assn.iSup_apply _ _ _).mp hq2
  have hq3 : (⌜args = [I.S.graph.n, I.S.graph.m, ptCrop.pDesc, ptRect.pDesc, hp] ∧
      o.value = hp ∧ ptRef.pDesc = hp ∧
      LpSurfChordOk (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) stOut)) surfCh ∧
      ptRef.Fits I stOut w⌝ *
      (lpRunCropTabs I ptCrop * lpRunRectTabs I stOut ptRect *
        lpRunRefBandTabs I stOut ptRef surfCh)) h1 c1 := by
    simpa only [mul_assoc] using hq2
  obtain ⟨⟨hargs1, hret, hpDesc, hchOk, hptRefF⟩, hqBody⟩ := Assn.pure_mul_apply.mp hq3
  have hsub1 : ∀ a, h1 a ≠ none → hpre0 a ≠ none := fun a ha => hsub a (lcUnion_ne_none_left ha)
  have hCardPre := lcHeapCard_mul (lcHeapCard_mul (lpHeapCard_cropTabs I ptCrop0)
    (lpHeapCard_rectTabs I stOut ptRect0)) (lcHeapCard_free hp0 (lpRunRefBandSpace I stOut))
  have hCardPost := lcHeapCard_mul (lcHeapCard_mul (lpHeapCard_cropTabs I ptCrop)
    (lpHeapCard_rectTabs I stOut ptRect)) (lpHeapCard_refBandTabs I stOut ptRef surfCh)
  have hLe := lcHeapCard_le_of_sub hCardPost hCardPre hqBody hpreA hsub1
  have hrbBound : lpRefBandTabsCard I stOut surfCh ≤ lpRunRefBandSpace I stOut := by wr_omega
  obtain ⟨cc0, rem0, hst0⟩ := hspost
  have hrm := (lpRect_len_facts I stOut hst0).2
  have hAddrPre := lcAddrLt_mul (lcAddrLt_mul (lpAddrLt_cropTabs hptC0)
    (lpAddrLt_rectTabs hrm hptR0)) (lcAddrLt_free hhp0F)
  have hAddr1 : ∀ a, h1 a ≠ none → a + 1 < 2 ^ w :=
    fun a ha => hAddrPre hpre0 cpre0 hpreA a (hsub1 a ha)
  have hin1 : h1.In st'.mem := fun a v hv =>
    hin' a v (by rw [Heap.union_apply, Heap.union_apply, hv]; rfl)
  have hwo' := (Runs.wordsOk hrun hw).1.2
  obtain ⟨hcr, _href, _ccr, _cref, hhcr, -, hAcr, -, hincr, -⟩ := lcPeel_mul hqBody hAddr1 hin1
  obtain ⟨hc1, hr1, _cc1, _cr1, hhc1, hhr1, hAc1, hAr1, hinc1, hinr1⟩ := lcPeel_mul hhcr hAcr hincr
  have hptCropF : ptCrop.Fits I w := lpCropTabs_fits_of_addrLt hhc1 hAc1 hinc1 hwo'
  have hptRectF : ptRect.Fits I stOut w := lpRectTabs_fits_of_addrLt hrm hhr1 hAr1 hinr1 hwo'
  refine ⟨o, st', k, h1.union h2, c1 + c2, hrun, ?_, hd', hin', hok', hk⟩
  refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, hgc⟩
  dsimp only [Spec.withCost, lpRunRefBandBoundSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨ptCrop, (Assn.iSup_apply _ _ _).mpr ⟨ptRect,
    (Assn.iSup_apply _ _ _).mpr ⟨hp, (Assn.iSup_apply _ _ _).mpr ⟨ptRef,
    (Assn.iSup_apply _ _ _).mpr ⟨surfCh, ?_⟩⟩⟩⟩⟩
  have hre : (⌜args = [I.S.graph.n, I.S.graph.m, ptCrop.pDesc, ptRect.pDesc, hp] ∧
      o.value = hp ∧ ptCrop.Fits I w ∧ ptRect.Fits I stOut w ∧
      ptRef.pDesc = hp ∧
      LpSurfChordOk (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) stOut)) surfCh ∧
      ptRef.Fits I stOut w ∧
      lpRefBandTabsCard I stOut surfCh ≤ lpRunRefBandSpace I stOut⌝ *
      (lpRunCropTabs I ptCrop * lpRunRectTabs I stOut ptRect *
        lpRunRefBandTabs I stOut ptRef surfCh)) h1 c1 :=
    Assn.pure_mul_apply.mpr ⟨⟨hargs1, hret, hptCropF, hptRectF, hpDesc, hchOk, hptRefF, hrbBound⟩, hqBody⟩
  simpa only [mul_assoc] using hre

end PlanarBoundProofs

end MinorDecomp
