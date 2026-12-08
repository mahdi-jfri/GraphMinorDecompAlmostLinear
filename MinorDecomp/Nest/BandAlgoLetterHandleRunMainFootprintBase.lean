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
import MinorDecomp.Wram.FastArithHook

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
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
  let ops := rc.outerCells.map Cell.ports
  let ovs := rc.outerCells.map Cell.verts
  let oes := rc.outerCells.map Cell.edges
  let rest : List (ℕ × List ℕ) :=
    [(pt.pOutT0, mapT0Table rc.M_out.toMap), (pt.pOutT1, mapT1Table rc.M_out.toMap),
     (pt.pOutT2, mapT2Table rc.M_out.toMap), (pt.pOutLb, nodeMapLabEnc rc.M_out),
     (pt.pOCFace, rc.outerCells.map Cell.face), (pt.pOCNp, rc.outerCells.map fun c => c.ports.length),
     (pt.pOCPF, ops.flatten), (pt.pOCPO, csrListOffs ops),
     (pt.pOCVF, ovs.flatten), (pt.pOCVO, csrListOffs ovs),
     (pt.pOCEF, oes.flatten), (pt.pOCEO, csrListOffs oes),
     (pt.pSgG, rc.S_g.graph.encode), (pt.pSgSites, rc.S_g.sites),
     (pt.pXSubA, cr.X_sub 0), (pt.pYSubA, cr.Y_sub 0),
     (pt.pXSubB, cr.X_sub 1), (pt.pYSubB, cr.Y_sub 1),
     (pt.pPcropA, (cr.P_crop 0).encode), (pt.pPcropB, (cr.P_crop 1).encode),
     (pt.pR0Verts, r0Verts), (pt.pMCI0, rc.mCI0),
     (pt.pKeptV, rc.keptV), (pt.pKeptE, rc.keptE),
     (pt.pOmG, rc.Ω_g), (pt.pOmMask, rc.omMask), (pt.pB0, rc.b0),
     (pt.pVMask, rc.vMask_g), (pt.pEMask, rc.eMask_g)]
  obtain ⟨hpD, hk⟩ := lcListFold_fits rest 52 29 rfl rfl 23 (by decide) rfl hh hAddr hin hwo
  dsimp only [LhRunCropPtrs.Fits]
  refine ⟨hpD (by decide),
    by rw [← mapT0Table_length]; exact hk 0 (by decide),
    by rw [← mapT1Table_length]; exact hk 1 (by decide),
    by rw [← mapT2Table_length]; exact hk 2 (by decide),
    by rw [← nodeMapLabEnc_length]; exact hk 3 (by decide),
    lcMap_len_lt (hk 4 (by decide)),
    lcMap_len_lt (hk 5 (by decide)),
    hk 6 (by decide),
    lcCsrOffs_map_lt (hk 7 (by decide)),
    hk 8 (by decide),
    lcCsrOffs_map_lt (hk 9 (by decide)),
    hk 10 (by decide),
    lcCsrOffs_map_lt (hk 11 (by decide)),
    hk 12 (by decide),
    hk 13 (by decide),
    hk 14 (by decide),
    hk 15 (by decide),
    hk 16 (by decide),
    hk 17 (by decide),
    hk 18 (by decide),
    hk 19 (by decide),
    lcMap_len_lt (hk 20 (by decide)),
    hk 21 (by decide),
    hk 22 (by decide),
    hk 23 (by decide),
    hk 24 (by decide),
    by rw [← homL]; exact hk 25 (by decide),
    by rw [← hb0L]; exact hk 26 (by decide),
    by rw [← hvL]; exact hk 27 (by decide),
    by rw [← heL]; exact hk 28 (by decide)⟩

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
  let ops := rc.rectCells.map Cell.ports
  let ovs := rc.rectCells.map Cell.verts
  let oes := rc.rectCells.map Cell.edges
  let rest : List (ℕ × List ℕ) :=
    [(pt.pZl, rc.Zl), (pt.pZMask, markListMask G.n rc.Zl),
     (pt.pSelAll, rc.selAll), (pt.pRailsS, (Transaction.mk rc.rails_S).encode),
     (pt.pRectT0, mapT0Table rc.M_rect.toMap), (pt.pRectT1, mapT1Table rc.M_rect.toMap),
     (pt.pRectT2, mapT2Table rc.M_rect.toMap), (pt.pRectLb, nodeMapLabEnc rc.M_rect),
     (pt.pRCFace, rc.rectCells.map Cell.face), (pt.pRCNp, rc.rectCells.map fun c => c.ports.length),
     (pt.pRCPF, ops.flatten), (pt.pRCPO, csrListOffs ops),
     (pt.pRCVF, ovs.flatten), (pt.pRCVO, csrListOffs ovs),
     (pt.pRCEF, oes.flatten), (pt.pRCEO, csrListOffs oes),
     (pt.pRVMask, rc.rectVMask), (pt.pREMask, rc.rectEMask),
     (pt.pInX, rc.inX), (pt.pInR, rc.inR), (pt.pInY, rc.inY), (pt.pInL, rc.inL)]
  obtain ⟨hpD, hk⟩ := lcListFold_fits rest 38 22 rfl rfl 16 (by decide) rfl hh hAddr hin hwo
  dsimp only [LhRunRectPtrs.Fits]
  refine ⟨hpD (by decide),
    hk 0 (by decide),
    by rw [← markListMask_length G.n]; exact hk 1 (by decide),
    hk 2 (by decide),
    hk 3 (by decide),
    by rw [← mapT0Table_length]; exact hk 4 (by decide),
    by rw [← mapT1Table_length]; exact hk 5 (by decide),
    by rw [← mapT2Table_length]; exact hk 6 (by decide),
    by rw [← nodeMapLabEnc_length]; exact hk 7 (by decide),
    lcMap_len_lt (hk 8 (by decide)),
    lcMap_len_lt (hk 9 (by decide)),
    hk 10 (by decide),
    lcCsrOffs_map_lt (hk 11 (by decide)),
    hk 12 (by decide),
    lcCsrOffs_map_lt (hk 13 (by decide)),
    hk 14 (by decide),
    lcCsrOffs_map_lt (hk 15 (by decide)),
    hk 16 (by decide),
    hk 17 (by decide),
    hk 18 (by decide),
    hk 19 (by decide),
    hk 20 (by decide),
    hk 21 (by decide)⟩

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
