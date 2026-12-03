/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunStrip
public import MinorDecomp.Nest.BandAlgoPlanarRunRect
public import MinorDecomp.Nest.BandAlgoPlanarRunRefBand
public import MinorDecomp.Nest.BandAlgoLetterCrossRunMainFootprintBase
import WordRAM.Sep.Tactic

/-!
# Planar Table Footprint Primitives (`BandAlgoPlanarRunMainFootprintBase`)

Provides exact owned-cell counts, deterministic-domain lemmas, and `.Fits` recovery lemmas for the
planar Stage (a), Stage 2a, Stage (b), and Stage (c) table assertions, reusing the generic Word-RAM
footprint machinery from `BandAlgoLetterCrossRunMainFootprintBase`:

- `lpCropTabsCard`, `lpStripHitCard`, `lpRectTabsCard`, `lpRefBandTabsCard`: exact owned-cell
  counts independent of heap pointer placements.
- `lpFixedDom_cropTabs`, `lpAddrLt_cropTabs`, `lpCropTabs_fits_of_addrLt`.
- `lpAddrLt_rectTabs`, `lpRectTabs_fits_of_addrLt`.
- `lpHeapCard_cropTabs`, `lpHeapCard_stripHitMem`, `lpHeapCard_rectTabs`, `lpHeapCard_refBandTabs`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Exact owned-cell count of `lpRunCropTabs I pt` (independent of `pt`). -/
noncomputable def lpCropTabsCard (I : Lemma107PlanarInput) : ℕ :=
  let cr := planarCropDet I
  let r0 := I.c + 1
  let r0Verts := (if h : r0 < I.s then (I.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  49 + cr.Ω_g.length + cr.vMask_g.length + cr.eMask_g.length +
  cr.M_out.F + cr.M_out.F + cr.M_out.F + cr.M_out.F +
  cr.outerCells.length + cr.outerCells.length +
  ops.flatten.length + (cr.outerCells.length + 1) +
  ovs.flatten.length + (cr.outerCells.length + 1) +
  oes.flatten.length + (cr.outerCells.length + 1) +
  cr.S_g.graph.encode.length + cr.S_g.sites.length + r0Verts.length +
  cr.keptV.length + cr.keptE.length + cr.bRay.length + cr.bX0.length + cr.bY0.length +
  cr.X_sub.length + cr.Y_sub.length + cr.P_crop.encode.length +
  cr.Gd_crop.encode.length + cr.mCI0.length

/-- Exact owned-cell count of `lpRunStripHitMem outBuf newHp S st rPtr` (independent of pointers). -/
noncomputable def lpStripHitCard (S : Society) (st : PlanarStripOut) : ℕ :=
  let n := S.graph.n; let m := S.graph.m; let sLen := S.sites.length
  let origV := subOrigV n (markPred st.M_V); let origE := maskOrigE S.graph st.M_E
  1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  st.XQ.length + (sLen - st.XQ.length) + st.YQ.length + (sLen - st.YQ.length) +
  st.M_V.length + st.M_E.length +
  origV.length + (n - origV.length) + origE.length + (m - origE.length) + st.R_st.encode.length

/-- Exact owned-cell count of `lpRunRectTabs I st pt` (independent of `pt`). -/
noncomputable def lpRectTabsCard (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  38 + rc2.Zl.length + rc2.zMask.length + rc2.selAll.length +
  (Transaction.mk rc2.rails_S).encode.length +
  rc2.M_rect.F + rc2.M_rect.F + rc2.M_rect.F + rc2.M_rect.F +
  rc2.rectCells.length + rc2.rectCells.length +
  rps.flatten.length + (rc2.rectCells.length + 1) +
  rvs.flatten.length + (rc2.rectCells.length + 1) +
  res.flatten.length + (rc2.rectCells.length + 1) +
  rc2.rectVMask.length + rc2.rectEMask.length +
  rc2.inX.length + rc2.inR.length + rc2.inY.length + rc2.inL.length

/-- Exact owned-cell count of `lpRunRefBandTabs I st pt surfCh` (independent of `pt`). -/
noncomputable def lpRefBandTabsCard (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (surfCh : List ℕ) : ℕ :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  let sps := rb.surfCells.map Cell.ports
  let svs := rb.surfCells.map Cell.verts
  let ses := rb.surfCells.map Cell.edges
  28 + rb.M_ref.F + rb.M_ref.F + rb.M_ref.F + rb.M_ref.F +
  rb.surfCells.length + rb.surfCells.length +
  sps.flatten.length + (rb.surfCells.length + 1) +
  svs.flatten.length + (rb.surfCells.length + 1) +
  ses.flatten.length + (rb.surfCells.length + 1) +
  rb.surfFaceAs.length + rb.surfFaceBs.length + surfCh.length +
  rb.inG1.length + rb.inG2.length

end

/-! ## 1. Unconditional Length Facts -/

private lemma lp_list_end_lt_single {w p : ℕ} {xs : List ℕ} {h : Heap} {c : ℤ}
    (hh : Assn.list p xs h c) (hAddr : ∀ a, h a ≠ none → a + 1 < 2 ^ w)
    (hp : p < 2 ^ w) : p + xs.length < 2 ^ w := by
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · wr_omega
  · have hmem : p + xs.length - 1 ∈ Set.Ico p (p + xs.length) := by simp only [Set.mem_Ico]; wr_omega
    have := hAddr (p + xs.length - 1) (owns_list p xs h c hh _ hmem); wr_omega

private lemma lp_list_elem_lt_single {w p : ℕ} {xs : List ℕ} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hh : Assn.list p xs h c) (hin : h.In mem) (hwo : ∀ a, mem a < 2 ^ w)
    {i : ℕ} (hi : i < xs.length) : xs[i] < 2 ^ w := by
  rw [Assn.list_eq_cells] at hh; obtain ⟨rfl, -⟩ := hh
  have hmem : p + i ∈ Set.Ico p (p + xs.length) := by simp only [Set.mem_Ico]; wr_omega
  have heq : Heap.restrict (Set.Ico p (p + xs.length)) (fun a => xs.getD (a - p) 0) (p + i) =
      some (xs[i]) := by
    rw [Heap.restrict_apply_of_mem hmem]; simp [hi]
  rw [← hin (p + i) (xs[i]) heq]; exact hwo (p + i)

public lemma lpCrop_len_facts (I : Lemma107PlanarInput) :
    let cr := planarCropDet I
    cr.vMask_g.length = I.S.graph.n ∧ cr.eMask_g.length = I.S.graph.m ∧
    cr.bRay.length = I.K ∧ cr.bX0.length = I.r ∧ cr.bY0.length = I.r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [planarCropDet, innerSideVertMask, markListMask_length]
  · simp [planarCropDet, innerSideEdgeMask, markListMask_length]
  · simp [planarCropDet]
  · simp [planarCropDet]
  · simp [planarCropDet]

public lemma lpRect_zMask_len (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    (planarRectDet I (planarCropDet I) st).zMask.length = I.S.graph.n := by
  simp [planarRectDet, markListMask_length]

public lemma lpRect_len_facts (I : Lemma107PlanarInput) (st : PlanarStripOut)
    {cc : PlanarCropCert I} {rem : ℕ}
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) st) :
    let rc2 := planarRectDet I (planarCropDet I) st
    rc2.zMask.length = I.S.graph.n ∧
    rc2.rectVMask.length = I.S.graph.n ∧
    rc2.rectEMask.length = I.S.graph.m :=
  ⟨lpRect_zMask_len I st, lpRunRect_masks_len_of_facts I st (lpRunRectStripFacts_of_post cc hst)⟩

/-! ## 2. Table Footprint Lemmas -/

section PlanarTabFootprints

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet
  cylParts encParts Lemma107PlanarInput.enc

public lemma lpFixedDom_cropTabs (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    ∃ D, LcFixedDom D (lpRunCropTabs I pt) := by
  unfold lpRunCropTabs; repeat first | exact ⟨_, lcFixedDom_list _ _⟩ | apply lcFixedDom_exists_mul

public lemma lpAddrLt_cropTabs {w : ℕ} {I : Lemma107PlanarInput} {pt : LpRunCropPtrs}
    (hF : pt.Fits I w) : LcAddrLt w (lpRunCropTabs I pt) := by
  obtain ⟨hvL, heL, hbRL, hbXL, hbYL⟩ := lpCrop_len_facts I
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩ := hF
  have hDL : (lpRunCropDesc I pt).length = 49 := rfl
  unfold lpRunCropTabs; dsimp only
  repeat first
    | (apply lcAddrLt_list; first
        | (rw [hDL]; exact h0)
        | exact h1 | (rw [hvL]; exact h2) | (rw [heL]; exact h3)
        | (rw [mapT0Table_length]; exact h4) | (rw [mapT1Table_length]; exact h5)
        | (rw [mapT2Table_length]; exact h6) | (rw [nodeMapLabEnc_length]; exact h7)
        | (rw [List.length_map]; exact h8) | (rw [List.length_map]; exact h9)
        | exact h10 | (simp only [csrListOffs, List.length_ofFn, List.length_map]; wr_omega)
        | exact h12 | exact h14 | exact h16 | exact h17
        | (simp only [List.length_map]; split_ifs at h18 ⊢ <;> simpa using h18)
        | exact h19 | exact h20 | (rw [hbRL]; exact h21) | (rw [hbXL]; exact h22)
        | (rw [hbYL]; exact h23) | exact h24 | exact h25 | exact h26 | exact h27 | exact h28)
    | apply lcAddrLt_mul

/-- Recover `pt.Fits I w` for `lpRunCropTabs` from strict address bounds and `WordsOk`. -/
public lemma lpCropTabs_fits_of_addrLt {w : ℕ} {I : Lemma107PlanarInput} {pt : LpRunCropPtrs}
    {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hh : lpRunCropTabs I pt h c)
    (hAddr : ∀ a, h a ≠ none → a + 1 < 2 ^ w)
    (hin : h.In mem) (hwo : ∀ a, mem a < 2 ^ w) : pt.Fits I w := by
  obtain ⟨hvL, heL, hbRL, hbXL, hbYL⟩ := lpCrop_len_facts I
  unfold lpRunCropTabs at hh
  obtain ⟨h, h28, c, c28, hh, hh28, hAddr, hA28, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h27, c, c27, hh, hh27, hAddr, hA27, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h26, c, c26, hh, hh26, hAddr, hA26, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h25, c, c25, hh, hh25, hAddr, hA25, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h24, c, c24, hh, hh24, hAddr, hA24, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h23, c, c23, hh, hh23, hAddr, hA23, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h22, c, c22, hh, hh22, hAddr, hA22, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h21, c, c21, hh, hh21, hAddr, hA21, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h20, c, c20, hh, hh20, hAddr, hA20, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h19, c, c19, hh, hh19, hAddr, hA19, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h18, c, c18, hh, hh18, hAddr, hA18, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h17, c, c17, hh, hh17, hAddr, hA17, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h16, c, c16, hh, hh16, hAddr, hA16, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h15, c, c15, hh, hh15, hAddr, hA15, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h14, c, c14, hh, hh14, hAddr, hA14, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h13, c, c13, hh, hh13, hAddr, hA13, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h12, c, c12, hh, hh12, hAddr, hA12, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h11, c, c11, hh, hh11, hAddr, hA11, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h10, c, c10, hh, hh10, hAddr, hA10, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h9, c, c9, hh, hh9, hAddr, hA9, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h8, c, c8, hh, hh8, hAddr, hA8, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h7, c, c7, hh, hh7, hAddr, hA7, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h6, c, c6, hh, hh6, hAddr, hA6, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h5, c, c5, hh, hh5, hAddr, hA5, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h4, c, c4, hh, hh4, hAddr, hA4, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h3, c, c3, hh, hh3, hAddr, hA3, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h2, c, c2, hh, hh2, hAddr, hA2, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h0, h1, c0, c1, hh0, hh1, hA0, hA1, hin0, -⟩ := lcPeel_mul hh hAddr hin
  have hDL : (lpRunCropDesc I pt).length = 49 := rfl
  have hpD : pt.pDesc + 49 < 2 ^ w := by
    have hmem : pt.pDesc + 48 ∈ Set.Ico pt.pDesc (pt.pDesc + (lpRunCropDesc I pt).length) := by
      simp only [Set.mem_Ico, hDL]; wr_omega
    have := hA0 (pt.pDesc + 48) (owns_list _ _ h0 c0 hh0 _ hmem); wr_omega
  have hs : ∀ i (hi : i < 49), (lpRunCropDesc I pt)[i]'(by wr_omega) < 2 ^ w := fun i hi =>
    lp_list_elem_lt_single hh0 hin0 hwo (by wr_omega)
  dsimp only [LpRunCropPtrs.Fits]
  refine ⟨hpD,
    lp_list_end_lt_single hh1 hA1 (hs 0 (by wr_omega)),
    by rw [← hvL]; exact lp_list_end_lt_single hh2 hA2 (hs 1 (by wr_omega)),
    by rw [← heL]; exact lp_list_end_lt_single hh3 hA3 (hs 2 (by wr_omega)),
    by rw [← mapT0Table_length]; exact lp_list_end_lt_single hh4 hA4 (hs 3 (by wr_omega)),
    by rw [← mapT1Table_length]; exact lp_list_end_lt_single hh5 hA5 (hs 4 (by wr_omega)),
    by rw [← mapT2Table_length]; exact lp_list_end_lt_single hh6 hA6 (hs 5 (by wr_omega)),
    by rw [← nodeMapLabEnc_length]; exact lp_list_end_lt_single hh7 hA7 (hs 6 (by wr_omega)),
    by simpa using lp_list_end_lt_single hh8 hA8 (hs 7 (by wr_omega)),
    by simpa using lp_list_end_lt_single hh9 hA9 (hs 8 (by wr_omega)),
    lp_list_end_lt_single hh10 hA10 (hs 9 (by wr_omega)),
    by have := lp_list_end_lt_single hh11 hA11 (hs 10 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    lp_list_end_lt_single hh12 hA12 (hs 11 (by wr_omega)),
    by have := lp_list_end_lt_single hh13 hA13 (hs 12 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    lp_list_end_lt_single hh14 hA14 (hs 13 (by wr_omega)),
    by have := lp_list_end_lt_single hh15 hA15 (hs 14 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    lp_list_end_lt_single hh16 hA16 (hs 15 (by wr_omega)),
    lp_list_end_lt_single hh17 hA17 (hs 16 (by wr_omega)),
    by have := lp_list_end_lt_single hh18 hA18 (hs 17 (by wr_omega)); simp only [List.length_map] at this; split_ifs at this ⊢ <;> simpa using this,
    lp_list_end_lt_single hh19 hA19 (hs 18 (by wr_omega)),
    lp_list_end_lt_single hh20 hA20 (hs 19 (by wr_omega)),
    by rw [← hbRL]; exact lp_list_end_lt_single hh21 hA21 (hs 20 (by wr_omega)),
    by rw [← hbXL]; exact lp_list_end_lt_single hh22 hA22 (hs 21 (by wr_omega)),
    by rw [← hbYL]; exact lp_list_end_lt_single hh23 hA23 (hs 22 (by wr_omega)),
    lp_list_end_lt_single hh24 hA24 (hs 23 (by wr_omega)),
    lp_list_end_lt_single hh25 hA25 (hs 24 (by wr_omega)),
    lp_list_end_lt_single hh26 hA26 (hs 25 (by wr_omega)),
    lp_list_end_lt_single hh27 hA27 (hs 26 (by wr_omega)),
    lp_list_end_lt_single hh28 hA28 (hs 27 (by wr_omega))⟩

public lemma lpAddrLt_rectTabs {w : ℕ} {I : Lemma107PlanarInput} {st : PlanarStripOut}
    {pt : LpRunRectPtrs}
    (hrm : (planarRectDet I (planarCropDet I) st).rectVMask.length = I.S.graph.n ∧
      (planarRectDet I (planarCropDet I) st).rectEMask.length = I.S.graph.m)
    (hF : pt.Fits I st w) : LcAddrLt w (lpRunRectTabs I st pt) := by
  have hzL := lpRect_zMask_len I st
  obtain ⟨hvL, heL⟩ := hrm
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22⟩ := hF
  have hDL : (lpRunRectDesc I st pt).length = 38 := rfl
  unfold lpRunRectTabs; dsimp only
  repeat first
    | (apply lcAddrLt_list; first
        | (rw [hDL]; exact h0)
        | exact h1 | (rw [hzL]; exact h2)
        | exact h3 | exact h4
        | (rw [mapT0Table_length]; exact h5) | (rw [mapT1Table_length]; exact h6)
        | (rw [mapT2Table_length]; exact h7) | (rw [nodeMapLabEnc_length]; exact h8)
        | (rw [List.length_map]; exact h9) | (rw [List.length_map]; exact h10)
        | exact h11 | (simp only [csrListOffs, List.length_ofFn, List.length_map]; wr_omega)
        | exact h13 | exact h15
        | (rw [hvL]; exact h17) | (rw [heL]; exact h18)
        | exact h19 | exact h20 | exact h21 | exact h22)
    | apply lcAddrLt_mul

/-- Recover `pt.Fits I st w` for `lpRunRectTabs` from strict address bounds and `WordsOk`. -/
public lemma lpRectTabs_fits_of_addrLt {w : ℕ} {I : Lemma107PlanarInput} {st : PlanarStripOut}
    {pt : LpRunRectPtrs} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hrm : (planarRectDet I (planarCropDet I) st).rectVMask.length = I.S.graph.n ∧
      (planarRectDet I (planarCropDet I) st).rectEMask.length = I.S.graph.m)
    (hh : lpRunRectTabs I st pt h c)
    (hAddr : ∀ a, h a ≠ none → a + 1 < 2 ^ w)
    (hin : h.In mem) (hwo : ∀ a, mem a < 2 ^ w) : pt.Fits I st w := by
  have hzL := lpRect_zMask_len I st
  obtain ⟨hvL, heL⟩ := hrm
  unfold lpRunRectTabs at hh
  obtain ⟨h, h22, c, c22, hh, hh22, hAddr, hA22, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h21, c, c21, hh, hh21, hAddr, hA21, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h20, c, c20, hh, hh20, hAddr, hA20, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h19, c, c19, hh, hh19, hAddr, hA19, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h18, c, c18, hh, hh18, hAddr, hA18, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h17, c, c17, hh, hh17, hAddr, hA17, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h16, c, c16, hh, hh16, hAddr, hA16, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h15, c, c15, hh, hh15, hAddr, hA15, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h14, c, c14, hh, hh14, hAddr, hA14, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h13, c, c13, hh, hh13, hAddr, hA13, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h12, c, c12, hh, hh12, hAddr, hA12, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h11, c, c11, hh, hh11, hAddr, hA11, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h10, c, c10, hh, hh10, hAddr, hA10, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h9, c, c9, hh, hh9, hAddr, hA9, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h8, c, c8, hh, hh8, hAddr, hA8, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h7, c, c7, hh, hh7, hAddr, hA7, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h6, c, c6, hh, hh6, hAddr, hA6, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h5, c, c5, hh, hh5, hAddr, hA5, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h4, c, c4, hh, hh4, hAddr, hA4, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h3, c, c3, hh, hh3, hAddr, hA3, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h2, c, c2, hh, hh2, hAddr, hA2, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h0, h1, c0, c1, hh0, hh1, hA0, hA1, hin0, -⟩ := lcPeel_mul hh hAddr hin
  have hDL : (lpRunRectDesc I st pt).length = 38 := rfl
  have hpD : pt.pDesc + 38 < 2 ^ w := by
    have hmem : pt.pDesc + 37 ∈ Set.Ico pt.pDesc (pt.pDesc + (lpRunRectDesc I st pt).length) := by
      simp only [Set.mem_Ico, hDL]; wr_omega
    have := hA0 (pt.pDesc + 37) (owns_list _ _ h0 c0 hh0 _ hmem); wr_omega
  have hs : ∀ i (hi : i < 38), (lpRunRectDesc I st pt)[i]'(by wr_omega) < 2 ^ w := fun i hi =>
    lp_list_elem_lt_single hh0 hin0 hwo (by wr_omega)
  dsimp only [LpRunRectPtrs.Fits]
  refine ⟨hpD,
    lp_list_end_lt_single hh1 hA1 (hs 0 (by wr_omega)),
    by rw [← hzL]; exact lp_list_end_lt_single hh2 hA2 (hs 1 (by wr_omega)),
    lp_list_end_lt_single hh3 hA3 (hs 2 (by wr_omega)),
    lp_list_end_lt_single hh4 hA4 (hs 3 (by wr_omega)),
    by rw [← mapT0Table_length]; exact lp_list_end_lt_single hh5 hA5 (hs 4 (by wr_omega)),
    by rw [← mapT1Table_length]; exact lp_list_end_lt_single hh6 hA6 (hs 5 (by wr_omega)),
    by rw [← mapT2Table_length]; exact lp_list_end_lt_single hh7 hA7 (hs 6 (by wr_omega)),
    by rw [← nodeMapLabEnc_length]; exact lp_list_end_lt_single hh8 hA8 (hs 7 (by wr_omega)),
    by simpa using lp_list_end_lt_single hh9 hA9 (hs 8 (by wr_omega)),
    by simpa using lp_list_end_lt_single hh10 hA10 (hs 9 (by wr_omega)),
    lp_list_end_lt_single hh11 hA11 (hs 10 (by wr_omega)),
    by have := lp_list_end_lt_single hh12 hA12 (hs 11 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    lp_list_end_lt_single hh13 hA13 (hs 12 (by wr_omega)),
    by have := lp_list_end_lt_single hh14 hA14 (hs 13 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    lp_list_end_lt_single hh15 hA15 (hs 14 (by wr_omega)),
    by have := lp_list_end_lt_single hh16 hA16 (hs 15 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    by rw [← hvL]; exact lp_list_end_lt_single hh17 hA17 (hs 16 (by wr_omega)),
    by rw [← heL]; exact lp_list_end_lt_single hh18 hA18 (hs 17 (by wr_omega)),
    lp_list_end_lt_single hh19 hA19 (hs 18 (by wr_omega)),
    lp_list_end_lt_single hh20 hA20 (hs 19 (by wr_omega)),
    lp_list_end_lt_single hh21 hA21 (hs 20 (by wr_omega)),
    lp_list_end_lt_single hh22 hA22 (hs 21 (by wr_omega))⟩

public lemma lpHeapCard_cropTabs (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    LcHeapCard (lpCropTabsCard I) (lpRunCropTabs I pt) := by
  have hDL : (lpRunCropDesc I pt).length = 49 := rfl
  have h0 : LcHeapCard 49 (Assn.list pt.pDesc (lpRunCropDesc I pt)) := by
    rw [← hDL]; exact lcHeapCard_list _ _
  have hT0 : LcHeapCard (planarCropDet I).M_out.F
      (Assn.list pt.pOutT0 (mapT0Table (planarCropDet I).M_out.toMap)) := by
    rw [← mapT0Table_length]; exact lcHeapCard_list _ _
  have hT1 : LcHeapCard (planarCropDet I).M_out.F
      (Assn.list pt.pOutT1 (mapT1Table (planarCropDet I).M_out.toMap)) := by
    rw [← mapT1Table_length]; exact lcHeapCard_list _ _
  have hT2 : LcHeapCard (planarCropDet I).M_out.F
      (Assn.list pt.pOutT2 (mapT2Table (planarCropDet I).M_out.toMap)) := by
    rw [← mapT2Table_length]; exact lcHeapCard_list _ _
  have hLb : LcHeapCard (planarCropDet I).M_out.F
      (Assn.list pt.pOutLb (nodeMapLabEnc (planarCropDet I).M_out)) := by
    rw [← nodeMapLabEnc_length]; exact lcHeapCard_list _ _
  have hF : LcHeapCard (planarCropDet I).outerCells.length
      (Assn.list pt.pOutFace ((planarCropDet I).outerCells.map Cell.face)) := by
    simpa using lcHeapCard_list pt.pOutFace ((planarCropDet I).outerCells.map Cell.face)
  have hNp : LcHeapCard (planarCropDet I).outerCells.length
      (Assn.list pt.pOutNp ((planarCropDet I).outerCells.map fun c => c.ports.length)) := by
    simpa using lcHeapCard_list pt.pOutNp ((planarCropDet I).outerCells.map fun c => c.ports.length)
  have hPO : LcHeapCard ((planarCropDet I).outerCells.length + 1)
      (Assn.list pt.pOutPO (csrListOffs ((planarCropDet I).outerCells.map Cell.ports))) := by
    simpa [csrListOffs] using
      lcHeapCard_list pt.pOutPO (csrListOffs ((planarCropDet I).outerCells.map Cell.ports))
  have hVO : LcHeapCard ((planarCropDet I).outerCells.length + 1)
      (Assn.list pt.pOutVO (csrListOffs ((planarCropDet I).outerCells.map Cell.verts))) := by
    simpa [csrListOffs] using
      lcHeapCard_list pt.pOutVO (csrListOffs ((planarCropDet I).outerCells.map Cell.verts))
  have hEO : LcHeapCard ((planarCropDet I).outerCells.length + 1)
      (Assn.list pt.pOutEO (csrListOffs ((planarCropDet I).outerCells.map Cell.edges))) := by
    simpa [csrListOffs] using
      lcHeapCard_list pt.pOutEO (csrListOffs ((planarCropDet I).outerCells.map Cell.edges))
  unfold lpCropTabsCard lpRunCropTabs; dsimp only
  repeat first
    | exact h0 | exact hT0 | exact hT1 | exact hT2 | exact hLb
    | exact hF | exact hNp | exact hPO | exact hVO | exact hEO
    | exact lcHeapCard_list _ _
    | apply lcHeapCard_mul

public lemma lpHeapCard_stripHitMem (outBuf newHp : ℕ) (S : Society) (st : PlanarStripOut)
    (rPtr : ℕ) :
    LcHeapCard (lpStripHitCard S st) (lpRunStripHitMem outBuf newHp S st rPtr) := by
  unfold lpStripHitCard lpRunStripHitMem; dsimp only
  repeat first
    | exact lcHeapCard_pointsTo _ _ | exact lcHeapCard_list _ _ | exact lcHeapCard_block _ _
    | apply lcHeapCard_mul

public lemma lpHeapCard_rectTabs (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) :
    LcHeapCard (lpRectTabsCard I st) (lpRunRectTabs I st pt) := by
  let rc2 := planarRectDet I (planarCropDet I) st
  have hDL : (lpRunRectDesc I st pt).length = 38 := rfl
  have h0 : LcHeapCard 38 (Assn.list pt.pDesc (lpRunRectDesc I st pt)) := by
    rw [← hDL]; exact lcHeapCard_list _ _
  have hT0 : LcHeapCard rc2.M_rect.F (Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap)) := by
    rw [← mapT0Table_length]; exact lcHeapCard_list _ _
  have hT1 : LcHeapCard rc2.M_rect.F (Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap)) := by
    rw [← mapT1Table_length]; exact lcHeapCard_list _ _
  have hT2 : LcHeapCard rc2.M_rect.F (Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap)) := by
    rw [← mapT2Table_length]; exact lcHeapCard_list _ _
  have hLb : LcHeapCard rc2.M_rect.F (Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect)) := by
    rw [← nodeMapLabEnc_length]; exact lcHeapCard_list _ _
  have hF : LcHeapCard rc2.rectCells.length
      (Assn.list pt.pRectFace (rc2.rectCells.map Cell.face)) := by
    simpa using lcHeapCard_list pt.pRectFace (rc2.rectCells.map Cell.face)
  have hNp : LcHeapCard rc2.rectCells.length
      (Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length)) := by
    simpa using lcHeapCard_list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length)
  have hPO : LcHeapCard (rc2.rectCells.length + 1)
      (Assn.list pt.pRectPO (csrListOffs (rc2.rectCells.map Cell.ports))) := by
    simpa [csrListOffs] using
      lcHeapCard_list pt.pRectPO (csrListOffs (rc2.rectCells.map Cell.ports))
  have hVO : LcHeapCard (rc2.rectCells.length + 1)
      (Assn.list pt.pRectVO (csrListOffs (rc2.rectCells.map Cell.verts))) := by
    simpa [csrListOffs] using
      lcHeapCard_list pt.pRectVO (csrListOffs (rc2.rectCells.map Cell.verts))
  have hEO : LcHeapCard (rc2.rectCells.length + 1)
      (Assn.list pt.pRectEO (csrListOffs (rc2.rectCells.map Cell.edges))) := by
    simpa [csrListOffs] using
      lcHeapCard_list pt.pRectEO (csrListOffs (rc2.rectCells.map Cell.edges))
  unfold lpRectTabsCard lpRunRectTabs; dsimp only
  repeat first
    | exact h0 | exact hT0 | exact hT1 | exact hT2 | exact hLb
    | exact hF | exact hNp | exact hPO | exact hVO | exact hEO
    | exact lcHeapCard_list _ _
    | apply lcHeapCard_mul

public lemma lpHeapCard_refBandTabs (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRefBandPtrs) (surfCh : List ℕ) :
    LcHeapCard (lpRefBandTabsCard I st surfCh) (lpRunRefBandTabs I st pt surfCh) := by
  let rb := planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)
  have hDL : (lpRunRefBandDesc I st pt).length = 28 := rfl
  have h0 : LcHeapCard 28 (Assn.list pt.pDesc (lpRunRefBandDesc I st pt)) := by
    rw [← hDL]; exact lcHeapCard_list _ _
  have hT0 : LcHeapCard rb.M_ref.F (Assn.list pt.pRefT0 (mapT0Table rb.M_ref.toMap)) := by
    rw [← mapT0Table_length]; exact lcHeapCard_list _ _
  have hT1 : LcHeapCard rb.M_ref.F (Assn.list pt.pRefT1 (mapT1Table rb.M_ref.toMap)) := by
    rw [← mapT1Table_length]; exact lcHeapCard_list _ _
  have hT2 : LcHeapCard rb.M_ref.F (Assn.list pt.pRefT2 (mapT2Table rb.M_ref.toMap)) := by
    rw [← mapT2Table_length]; exact lcHeapCard_list _ _
  have hLb : LcHeapCard rb.M_ref.F (Assn.list pt.pRefLb (nodeMapLabEnc rb.M_ref)) := by
    rw [← nodeMapLabEnc_length]; exact lcHeapCard_list _ _
  have hF : LcHeapCard rb.surfCells.length
      (Assn.list pt.pSurfFace (rb.surfCells.map Cell.face)) := by
    simpa using lcHeapCard_list pt.pSurfFace (rb.surfCells.map Cell.face)
  have hNp : LcHeapCard rb.surfCells.length
      (Assn.list pt.pSurfNp (rb.surfCells.map fun c => c.ports.length)) := by
    simpa using lcHeapCard_list pt.pSurfNp (rb.surfCells.map fun c => c.ports.length)
  have hPO : LcHeapCard (rb.surfCells.length + 1)
      (Assn.list pt.pSurfPO (csrListOffs (rb.surfCells.map Cell.ports))) := by
    simpa [csrListOffs] using
      lcHeapCard_list pt.pSurfPO (csrListOffs (rb.surfCells.map Cell.ports))
  have hVO : LcHeapCard (rb.surfCells.length + 1)
      (Assn.list pt.pSurfVO (csrListOffs (rb.surfCells.map Cell.verts))) := by
    simpa [csrListOffs] using
      lcHeapCard_list pt.pSurfVO (csrListOffs (rb.surfCells.map Cell.verts))
  have hEO : LcHeapCard (rb.surfCells.length + 1)
      (Assn.list pt.pSurfEO (csrListOffs (rb.surfCells.map Cell.edges))) := by
    simpa [csrListOffs] using
      lcHeapCard_list pt.pSurfEO (csrListOffs (rb.surfCells.map Cell.edges))
  unfold lpRefBandTabsCard lpRunRefBandTabs; dsimp only
  repeat first
    | exact h0 | exact hT0 | exact hT1 | exact hT2 | exact hLb
    | exact hF | exact hNp | exact hPO | exact hVO | exact hEO
    | exact lcHeapCard_list _ _
    | apply lcHeapCard_mul

end PlanarTabFootprints

end MinorDecomp
