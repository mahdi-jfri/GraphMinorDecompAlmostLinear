/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCrop
public import MinorDecomp.Nest.BandAlgoLetterHandleRunRect
public import MinorDecomp.Nest.BandAlgoLhRunRefine
public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs2
public import MinorDecomp.Nest.BandAlgoLetterCrossRunMainFootprintBase
import WordRAM.Sep.Tactic

/-!
# Heap Footprint Primitives for Handle Stage Bounds (`BandAlgoLetterHandleRunMainFootprintBase`)

Handle-specific table footprint lemmas built on the generic Word-RAM domain/cardinality/address
combinators of `BandAlgoLetterCrossRunMainFootprintBase`:

- `lhCropTabsCard`, `lhStripHitCard`, `lhRectTabsCard`: exact owned-cell counts for Stage (a),
  Stage 2a, and Stage (b) tables.
- `lhFixedDom_inputTabs`, `lhFixedDom_cropTabs`, `lhFinset_Ico_card_disj3`: deterministic-domain
  and 3-interval disjointness helpers for `lhRunStrip_bound`.
- `lhAddrLt_cropTabs`, `lhAddrLt_rectTabs`, `lhCropTabs_fits_of_addrLt`,
  `lhRectTabs_fits_of_addrLt`: recover `.Fits` across Stage (b) and Stage (c) calls.
- `lhHeapCard_cropTabs`, `lhHeapCard_stripHitMem`, `lhHeapCard_rectTabs`: exact cardinality
  witnesses for `lhRunRect_bound`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Exact owned-cell count of `lhRunCropTabs idx pt` (independent of `pt`). -/
noncomputable def lhCropTabsCard (idx : Lemma107Idx) : ℕ :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
  let ops := rc.outerCells.map Cell.ports
  let ovs := rc.outerCells.map Cell.verts
  let oes := rc.outerCells.map Cell.edges
  52 +
  rc.M_out.F + rc.M_out.F + rc.M_out.F + rc.M_out.F +
  rc.outerCells.length + rc.outerCells.length +
  ops.flatten.length + (rc.outerCells.length + 1) +
  ovs.flatten.length + (rc.outerCells.length + 1) +
  oes.flatten.length + (rc.outerCells.length + 1) +
  rc.S_g.graph.encode.length + rc.S_g.sites.length +
  (cr.X_sub 0).length + (cr.Y_sub 0).length +
  (cr.X_sub 1).length + (cr.Y_sub 1).length +
  (cr.P_crop 0).encode.length + (cr.P_crop 1).encode.length +
  r0Verts.length + rc.mCI0.length +
  rc.keptV.length + rc.keptE.length +
  rc.Ω_g.length + rc.omMask.length + rc.b0.length +
  rc.vMask_g.length + rc.eMask_g.length

/-- Exact owned-cell count of `lhRunStripHitMem outBuf hpEnd S sp rPtr` (independent of pointers). -/
noncomputable def lhStripHitCard (S : Society) (sp : LetterStripPart) : ℕ :=
  let n := S.graph.n; let m := S.graph.m; let sLen := S.sites.length
  let origV := subOrigV n (markPred sp.M_V); let origE := maskOrigE S.graph sp.M_E
  1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  sp.XQ.length + (sLen - sp.XQ.length) + sp.YQ.length + (sLen - sp.YQ.length) +
  sp.M_V.length + sp.M_E.length +
  origV.length + (n - origV.length) + origE.length + (m - origE.length) + sp.R_st.encode.length

/-- Exact owned-cell count of `lhRunRectTabs G rc pt` (independent of `pt`). -/
noncomputable def lhRectTabsCard (G : Graph) (rc : LetterCrossRectDet) : ℕ :=
  let ops := rc.rectCells.map Cell.ports
  let ovs := rc.rectCells.map Cell.verts
  let oes := rc.rectCells.map Cell.edges
  38 + rc.Zl.length + G.n + rc.selAll.length +
  (Transaction.mk rc.rails_S).encode.length +
  rc.M_rect.F + rc.M_rect.F + rc.M_rect.F + rc.M_rect.F +
  rc.rectCells.length + rc.rectCells.length +
  ops.flatten.length + (rc.rectCells.length + 1) +
  ovs.flatten.length + (rc.rectCells.length + 1) +
  oes.flatten.length + (rc.rectCells.length + 1) +
  rc.rectVMask.length + rc.rectEMask.length +
  rc.inX.length + rc.inR.length + rc.inY.length + rc.inL.length

/-- Exact owned-cell count of `lhRunRefOneTabs G M0 cells pt` (independent of `pt`). -/
def lhRefOneTabsCard (G : Graph) (M0 : NodeMap) (cells : List Cell) : ℕ :=
  let rf := letterRefineDet M0 cells
  11 + rf.M.F + rf.M.F + rf.M.F + rf.M.F +
  rf.faceAs.length + rf.faceBs.length +
  (lcRefineChordTabDet M0.F rf.M cells cells.length).length +
  (lcNodeMaskDet rf.M G.n).length + (lcEdgeCellTabDet cells G.m).length

/-- Exact owned-cell count of `lhRunRefineTabs idx cr rc pt` (independent of `pt`). -/
noncomputable def lhRefineTabsCard (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx st
  lhRefOneTabsCard idx.S.graph cr.ring.M_out cr.ring.outerCells +
  lhRefOneTabsCard idx.S.graph (rc 0).M_rect (rc 0).rectCells +
  lhRefOneTabsCard idx.S.graph (rc 1).M_rect (rc 1).rectCells

end

/-! ## 1. Helper Lemmas -/

public lemma lhFinset_Ico_card_disj3 {a₁ n₁ a₂ n₂ a₃ n₃ hp L : ℕ}
    (h1 : Set.Ico a₁ (a₁ + n₁) ⊆ Set.Ico hp (hp + L))
    (h2 : Set.Ico a₂ (a₂ + n₂) ⊆ Set.Ico hp (hp + L))
    (h3 : Set.Ico a₃ (a₃ + n₃) ⊆ Set.Ico hp (hp + L))
    (hd12 : Disjoint (Set.Ico a₁ (a₁ + n₁)) (Set.Ico a₂ (a₂ + n₂)))
    (hd13 : Disjoint (Set.Ico a₁ (a₁ + n₁)) (Set.Ico a₃ (a₃ + n₃)))
    (hd23 : Disjoint (Set.Ico a₂ (a₂ + n₂)) (Set.Ico a₃ (a₃ + n₃))) :
    n₁ + n₂ + n₃ ≤ L := by
  have hsub : Finset.Ico a₁ (a₁ + n₁) ∪ Finset.Ico a₂ (a₂ + n₂) ∪ Finset.Ico a₃ (a₃ + n₃) ⊆
      Finset.Ico hp (hp + L) := by
    intro x hx; simp only [Finset.mem_union, Finset.mem_Ico] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact h1 hx
    · exact h2 hx
    · exact h3 hx
  have hf12 : Disjoint (Finset.Ico a₁ (a₁ + n₁)) (Finset.Ico a₂ (a₂ + n₂)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Set.disjoint_left.mp hd12 (Finset.mem_Ico.mp hx1) (Finset.mem_Ico.mp hx2)
  have hf12_3 : Disjoint (Finset.Ico a₁ (a₁ + n₁) ∪ Finset.Ico a₂ (a₂ + n₂))
      (Finset.Ico a₃ (a₃ + n₃)) :=
    Finset.disjoint_left.mpr fun x hx12 hx3 => by
      rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · exact Set.disjoint_left.mp hd13 (Finset.mem_Ico.mp hx1) (Finset.mem_Ico.mp hx3)
      · exact Set.disjoint_left.mp hd23 (Finset.mem_Ico.mp hx2) (Finset.mem_Ico.mp hx3)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hf12_3, Finset.card_union_of_disjoint hf12,
    Nat.card_Ico, Nat.card_Ico, Nat.card_Ico, Nat.card_Ico] at hcard
  wr_omega

private lemma list_end_lt_single {w p : ℕ} {xs : List ℕ} {h : Heap} {c : ℤ}
    (hh : Assn.list p xs h c) (hAddr : ∀ a, h a ≠ none → a + 1 < 2 ^ w)
    (hp : p < 2 ^ w) : p + xs.length < 2 ^ w := by
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · wr_omega
  · have hmem : p + xs.length - 1 ∈ Set.Ico p (p + xs.length) := by simp only [Set.mem_Ico]; wr_omega
    have := hAddr (p + xs.length - 1) (owns_list p xs h c hh _ hmem); wr_omega

private lemma list_elem_lt_single {w p : ℕ} {xs : List ℕ} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hh : Assn.list p xs h c) (hin : h.In mem) (hwo : ∀ a, mem a < 2 ^ w)
    {i : ℕ} (hi : i < xs.length) : xs[i]'hi < 2 ^ w := by
  rw [Assn.list_eq_cells] at hh
  obtain ⟨rfl, -⟩ := hh
  have hmem : p + i ∈ Set.Ico p (p + xs.length) := by simp only [Set.mem_Ico]; wr_omega
  have hv : Heap.restrict (Set.Ico p (p + xs.length)) (fun a => xs.getD (a - p) 0) (p + i) =
      some (xs.getD (p + i - p) 0) := Heap.restrict_apply_of_mem hmem
  have hval := hin (p + i) (xs.getD (p + i - p) 0) hv
  rw [Nat.add_sub_cancel_left, List.getD_eq_getElem xs 0 hi] at hval
  rw [← hval]; exact hwo (p + i)

/-- Length equalities for the four fixed-length restriction masks/bounds in `lhRunCropTabs`. -/
public lemma lhCrop_mask_lens {idx : Lemma107Idx} (hf : LhRunCropFacts idx) :
    let rc := (letterHandleCropDet idx).ring
    rc.omMask.length = idx.S.graph.n ∧
    rc.b0.length = 4 * idx.r ∧
    rc.vMask_g.length = idx.S.graph.n ∧
    rc.eMask_g.length = idx.S.graph.m := by
  obtain ⟨-, -, -, -, -, -, hom, -, -, hv, he, -, -, -, -, -, -, -, -, hb0, -⟩ := hf.hCrop
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hom]; exact markListMask_length ..
  · rw [hb0]; simp
  · rw [hv]; unfold innerSideVertMask; exact markListMask_length ..
  · rw [he]; unfold innerSideEdgeMask; exact markListMask_length ..

/-! ## 2. Table Footprint Lemmas -/

section TabFootprints

attribute [local irreducible] letterHandleCropDet letterHandleRectDet
  cylParts encParts Lemma107Idx.cylEnc

public lemma lhFixedDom_inputTabs (idx : Lemma107Idx) (pt : LhRunInputPtrs) :
    ∃ D, LcFixedDom D (lhRunInputTabs idx pt) := by
  unfold lhRunInputTabs
  exact lcFixedDom_exists_mul
    (lcFixedDom_exists_mul ⟨_, lcFixedDom_list _ _⟩ ⟨_, lcFixedDom_list _ _⟩)
    ⟨_, lcFixedDom_list _ _⟩

public lemma lhFixedDom_cropTabs (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    ∃ D, LcFixedDom D (lhRunCropTabs idx pt) := by
  unfold lhRunCropTabs; dsimp only
  repeat first | exact ⟨_, lcFixedDom_list _ _⟩ | apply lcFixedDom_exists_mul

public lemma lhAddrLt_cropTabs {w : ℕ} {idx : Lemma107Idx} {pt : LhRunCropPtrs}
    (hf : LhRunCropFacts idx) (hF : pt.Fits idx w) :
    LcAddrLt w (lhRunCropTabs idx pt) := by
  obtain ⟨homL, hb0L, hvL, heL⟩ := lhCrop_mask_lens hf
  dsimp only [LhRunCropPtrs.Fits] at hF
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩ := hF
  have hd0 : LcAddrLt w (Assn.list pt.pDesc (pt.desc idx)) := lcAddrLt_list h0
  unfold lhRunCropTabs; dsimp only
  repeat first | exact hd0 | apply lcAddrLt_mul
  all_goals
    apply lcAddrLt_list
    first
    | (rw [mapT0Table_length]; exact h1)
    | (rw [mapT1Table_length]; exact h2)
    | (rw [mapT2Table_length]; exact h3)
    | (rw [nodeMapLabEnc_length]; exact h4)
    | (rw [List.length_map]; exact h5)
    | (rw [List.length_map]; exact h6)
    | exact h7
    | (simp only [csrListOffs, List.length_ofFn, List.length_map]; wr_omega)
    | exact h9
    | exact h11
    | exact h13
    | exact h14
    | exact h15
    | exact h16
    | exact h17
    | exact h18
    | exact h19
    | exact h20
    | exact h22
    | exact h23
    | exact h24
    | exact h25
    | (rw [homL]; exact h26)
    | (rw [hb0L]; exact h27)
    | (rw [hvL]; exact h28)
    | (rw [heL]; exact h29)

public lemma lhCropTabs_fits_of_addrLt {w : ℕ} {idx : Lemma107Idx} {pt : LhRunCropPtrs}
    {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hf : LhRunCropFacts idx) (hh : lhRunCropTabs idx pt h c)
    (hAddr : ∀ a, h a ≠ none → a + 1 < 2 ^ w)
    (hin : h.In mem) (hwo : ∀ a, mem a < 2 ^ w) : pt.Fits idx w := by
  obtain ⟨homL, hb0L, hvL, heL⟩ := lhCrop_mask_lens hf
  unfold lhRunCropTabs at hh
  obtain ⟨h, h29, c, c29, hh, hh29, hAddr, hA29, hin, -⟩ := lcPeel_mul hh hAddr hin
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
  have hDL : (pt.desc idx).length = 52 := rfl
  have hpD : pt.pDesc + 52 < 2 ^ w := by
    have hmem : pt.pDesc + 51 ∈ Set.Ico pt.pDesc (pt.pDesc + (pt.desc idx).length) := by
      simp only [Set.mem_Ico, hDL]; wr_omega
    have := hA0 (pt.pDesc + 51) (owns_list _ _ h0 c0 hh0 _ hmem); wr_omega
  have hs : ∀ i (hi : i < 52), (pt.desc idx)[i]'(by wr_omega) < 2 ^ w := fun i hi =>
    list_elem_lt_single hh0 hin0 hwo (by wr_omega)
  dsimp only [LhRunCropPtrs.Fits]
  refine ⟨hpD,
    by rw [← mapT0Table_length]; exact list_end_lt_single hh1 hA1 (hs 23 (by wr_omega)),
    by rw [← mapT1Table_length]; exact list_end_lt_single hh2 hA2 (hs 24 (by wr_omega)),
    by rw [← mapT2Table_length]; exact list_end_lt_single hh3 hA3 (hs 25 (by wr_omega)),
    by rw [← nodeMapLabEnc_length]; exact list_end_lt_single hh4 hA4 (hs 26 (by wr_omega)),
    by simpa using list_end_lt_single hh5 hA5 (hs 27 (by wr_omega)),
    by simpa using list_end_lt_single hh6 hA6 (hs 28 (by wr_omega)),
    list_end_lt_single hh7 hA7 (hs 29 (by wr_omega)),
    by have := list_end_lt_single hh8 hA8 (hs 30 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    list_end_lt_single hh9 hA9 (hs 31 (by wr_omega)),
    by have := list_end_lt_single hh10 hA10 (hs 32 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    list_end_lt_single hh11 hA11 (hs 33 (by wr_omega)),
    by have := list_end_lt_single hh12 hA12 (hs 34 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    list_end_lt_single hh13 hA13 (hs 35 (by wr_omega)),
    list_end_lt_single hh14 hA14 (hs 36 (by wr_omega)),
    list_end_lt_single hh15 hA15 (hs 37 (by wr_omega)),
    list_end_lt_single hh16 hA16 (hs 38 (by wr_omega)),
    list_end_lt_single hh17 hA17 (hs 39 (by wr_omega)),
    list_end_lt_single hh18 hA18 (hs 40 (by wr_omega)),
    list_end_lt_single hh19 hA19 (hs 41 (by wr_omega)),
    list_end_lt_single hh20 hA20 (hs 42 (by wr_omega)),
    by simpa using list_end_lt_single hh21 hA21 (hs 43 (by wr_omega)),
    list_end_lt_single hh22 hA22 (hs 44 (by wr_omega)),
    list_end_lt_single hh23 hA23 (hs 45 (by wr_omega)),
    list_end_lt_single hh24 hA24 (hs 46 (by wr_omega)),
    list_end_lt_single hh25 hA25 (hs 47 (by wr_omega)),
    by rw [← homL]; exact list_end_lt_single hh26 hA26 (hs 48 (by wr_omega)),
    by rw [← hb0L]; exact list_end_lt_single hh27 hA27 (hs 49 (by wr_omega)),
    by rw [← hvL]; exact list_end_lt_single hh28 hA28 (hs 50 (by wr_omega)),
    by rw [← heL]; exact list_end_lt_single hh29 hA29 (hs 51 (by wr_omega))⟩

public lemma lhAddrLt_rectTabs {w : ℕ} {G : Graph} {rc : LetterCrossRectDet} {pt : LhRunRectPtrs}
    (hF : pt.Fits G rc w) :
    LcAddrLt w (lhRunRectTabs G rc pt) := by
  dsimp only [LhRunRectPtrs.Fits] at hF
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22⟩ := hF
  have hd0 : LcAddrLt w (Assn.list pt.pDesc (pt.desc rc)) := lcAddrLt_list h0
  unfold lhRunRectTabs; dsimp only
  repeat first | exact hd0 | apply lcAddrLt_mul
  all_goals
    apply lcAddrLt_list
    first
    | exact h1
    | (rw [markListMask_length]; exact h2)
    | exact h3
    | exact h4
    | (rw [mapT0Table_length]; exact h5)
    | (rw [mapT1Table_length]; exact h6)
    | (rw [mapT2Table_length]; exact h7)
    | (rw [nodeMapLabEnc_length]; exact h8)
    | (rw [List.length_map]; exact h9)
    | (rw [List.length_map]; exact h10)
    | exact h11
    | (simp only [csrListOffs, List.length_ofFn, List.length_map]; wr_omega)
    | exact h13
    | exact h15
    | exact h17
    | exact h18
    | exact h19
    | exact h20
    | exact h21
    | exact h22

public lemma lhRectTabs_fits_of_addrLt {w : ℕ} {G : Graph} {rc : LetterCrossRectDet}
    {pt : LhRunRectPtrs} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hh : lhRunRectTabs G rc pt h c)
    (hAddr : ∀ a, h a ≠ none → a + 1 < 2 ^ w)
    (hin : h.In mem) (hwo : ∀ a, mem a < 2 ^ w) : pt.Fits G rc w := by
  unfold lhRunRectTabs at hh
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
  have hDL : (pt.desc rc).length = 38 := rfl
  have hpD : pt.pDesc + 38 < 2 ^ w := by
    have hmem : pt.pDesc + 37 ∈ Set.Ico pt.pDesc (pt.pDesc + (pt.desc rc).length) := by
      simp only [Set.mem_Ico, hDL]; wr_omega
    have := hA0 (pt.pDesc + 37) (owns_list _ _ h0 c0 hh0 _ hmem); wr_omega
  have hs : ∀ i (hi : i < 38), (pt.desc rc)[i]'(by wr_omega) < 2 ^ w := fun i hi =>
    list_elem_lt_single hh0 hin0 hwo (by wr_omega)
  dsimp only [LhRunRectPtrs.Fits]
  refine ⟨hpD,
    list_end_lt_single hh1 hA1 (hs 16 (by wr_omega)),
    by rw [← markListMask_length G.n]; exact list_end_lt_single hh2 hA2 (hs 17 (by wr_omega)),
    list_end_lt_single hh3 hA3 (hs 18 (by wr_omega)),
    list_end_lt_single hh4 hA4 (hs 19 (by wr_omega)),
    by rw [← mapT0Table_length]; exact list_end_lt_single hh5 hA5 (hs 20 (by wr_omega)),
    by rw [← mapT1Table_length]; exact list_end_lt_single hh6 hA6 (hs 21 (by wr_omega)),
    by rw [← mapT2Table_length]; exact list_end_lt_single hh7 hA7 (hs 22 (by wr_omega)),
    by rw [← nodeMapLabEnc_length]; exact list_end_lt_single hh8 hA8 (hs 23 (by wr_omega)),
    by simpa using list_end_lt_single hh9 hA9 (hs 24 (by wr_omega)),
    by simpa using list_end_lt_single hh10 hA10 (hs 25 (by wr_omega)),
    list_end_lt_single hh11 hA11 (hs 26 (by wr_omega)),
    by have := list_end_lt_single hh12 hA12 (hs 27 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    list_end_lt_single hh13 hA13 (hs 28 (by wr_omega)),
    by have := list_end_lt_single hh14 hA14 (hs 29 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    list_end_lt_single hh15 hA15 (hs 30 (by wr_omega)),
    by have := list_end_lt_single hh16 hA16 (hs 31 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    list_end_lt_single hh17 hA17 (hs 32 (by wr_omega)),
    list_end_lt_single hh18 hA18 (hs 33 (by wr_omega)),
    list_end_lt_single hh19 hA19 (hs 34 (by wr_omega)),
    list_end_lt_single hh20 hA20 (hs 35 (by wr_omega)),
    list_end_lt_single hh21 hA21 (hs 36 (by wr_omega)),
    list_end_lt_single hh22 hA22 (hs 37 (by wr_omega))⟩

public lemma lhHeapCard_cropTabs (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    LcHeapCard (lhCropTabsCard idx) (lhRunCropTabs idx pt) := by
  unfold lhRunCropTabs lhCropTabsCard; dsimp only
  have hL : (pt.desc idx).length = 52 := rfl
  have h0 := lcHeapCard_list pt.pDesc (pt.desc idx); rw [hL] at h0
  repeat first | exact h0 | apply lcHeapCard_mul
  all_goals
    first
    | exact lcHeapCard_list _ _
    | (convert lcHeapCard_list _ _ using 1;
       simp only [mapT0Table_length, mapT1Table_length, mapT2Table_length, nodeMapLabEnc_length,
         List.length_map, csrListOffs, List.length_ofFn])

public lemma lhHeapCard_stripHitMem (outBuf hpEnd : ℕ) (S : Society) (sp : LetterStripPart)
    (rPtr : ℕ) : LcHeapCard (lhStripHitCard S sp) (lhRunStripHitMem outBuf hpEnd S sp rPtr) := by
  unfold lhRunStripHitMem lhStripHitCard; dsimp only
  repeat first
    | apply lcHeapCard_pointsTo
    | apply lcHeapCard_list
    | apply lcHeapCard_block
    | apply lcHeapCard_mul

public lemma lhHeapCard_rectTabs (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) :
    LcHeapCard (lhRectTabsCard G rc) (lhRunRectTabs G rc pt) := by
  unfold lhRunRectTabs lhRectTabsCard; dsimp only
  have hL : (pt.desc rc).length = 38 := rfl
  have h0 := lcHeapCard_list pt.pDesc (pt.desc rc); rw [hL] at h0
  repeat first | exact h0 | apply lcHeapCard_mul
  all_goals
    first
    | exact lcHeapCard_list _ _
    | (convert lcHeapCard_list _ _ using 1;
        simp only [mapT0Table_length, mapT1Table_length, mapT2Table_length, nodeMapLabEnc_length,
          List.length_map, csrListOffs, List.length_ofFn, markListMask_length])

public lemma lhHeapCard_refOneTabs (G : Graph) (M0 : NodeMap) (cells : List Cell)
    (pt : LhRunRefOnePtrs) :
    LcHeapCard (lhRefOneTabsCard G M0 cells) (lhRunRefOneTabs G M0 cells pt) := by
  unfold lhRunRefOneTabs lhRefOneTabsCard; dsimp only
  have hL : (pt.desc M0 cells).length = 11 := rfl
  have h0 := lcHeapCard_list pt.pDesc (pt.desc M0 cells); rw [hL] at h0
  repeat first | exact h0 | apply lcHeapCard_mul
  all_goals
    first
    | exact lcHeapCard_list _ _
    | (convert lcHeapCard_list _ _ using 1;
       simp only [mapT0Table_length, mapT1Table_length, mapT2Table_length, nodeMapLabEnc_length])

public lemma lhHeapCard_refineTabs (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunRefinePtrs) :
    LcHeapCard (lhRefineTabsCard idx st)
      (lhRunRefineTabs idx (letterHandleCropDet idx) (lhRcD idx st) pt) := by
  unfold lhRunRefineTabs lhRefineTabsCard
  exact lcHeapCard_mul (lcHeapCard_mul (lhHeapCard_refOneTabs _ _ _ _)
    (lhHeapCard_refOneTabs _ _ _ _)) (lhHeapCard_refOneTabs _ _ _ _)

end TabFootprints

end MinorDecomp
