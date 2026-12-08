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
import MinorDecomp.Wram.FastArithHook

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
  let cr := planarCropDet I
  let r0 := I.c + 1
  let r0Verts := (if h : r0 < I.s then (I.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  let rest : List (ℕ × List ℕ) :=
    [(pt.pOmG, cr.Ω_g), (pt.pVMask, cr.vMask_g), (pt.pEMask, cr.eMask_g),
     (pt.pOutT0, mapT0Table cr.M_out.toMap), (pt.pOutT1, mapT1Table cr.M_out.toMap),
     (pt.pOutT2, mapT2Table cr.M_out.toMap), (pt.pOutLb, nodeMapLabEnc cr.M_out),
     (pt.pOutFace, cr.outerCells.map Cell.face), (pt.pOutNp, cr.outerCells.map fun c => c.ports.length),
     (pt.pOutPF, ops.flatten), (pt.pOutPO, csrListOffs ops),
     (pt.pOutVF, ovs.flatten), (pt.pOutVO, csrListOffs ovs),
     (pt.pOutEF, oes.flatten), (pt.pOutEO, csrListOffs oes),
     (pt.pSgG, cr.S_g.graph.encode), (pt.pSgSites, cr.S_g.sites), (pt.pR0Verts, r0Verts),
     (pt.pKeptV, cr.keptV), (pt.pKeptE, cr.keptE),
     (pt.pBRay, cr.bRay), (pt.pBX0, cr.bX0), (pt.pBY0, cr.bY0),
     (pt.pXsub, cr.X_sub), (pt.pYsub, cr.Y_sub),
     (pt.pPcrop, cr.P_crop.encode), (pt.pGdcrop, cr.Gd_crop.encode), (pt.pMCI0, cr.mCI0)]
  obtain ⟨hpD, hk⟩ := lcListFold_fits rest 49 28 rfl rfl 0 (by decide) rfl hh hAddr hin hwo
  dsimp only [LpRunCropPtrs.Fits]
  refine ⟨hpD (by decide),
    hk 0 (by decide),
    by rw [← hvL]; exact hk 1 (by decide),
    by rw [← heL]; exact hk 2 (by decide),
    by rw [← mapT0Table_length]; exact hk 3 (by decide),
    by rw [← mapT1Table_length]; exact hk 4 (by decide),
    by rw [← mapT2Table_length]; exact hk 5 (by decide),
    by rw [← nodeMapLabEnc_length]; exact hk 6 (by decide),
    lcMap_len_lt (hk 7 (by decide)),
    lcMap_len_lt (hk 8 (by decide)),
    hk 9 (by decide),
    lcCsrOffs_map_lt (hk 10 (by decide)),
    hk 11 (by decide),
    lcCsrOffs_map_lt (hk 12 (by decide)),
    hk 13 (by decide),
    lcCsrOffs_map_lt (hk 14 (by decide)),
    hk 15 (by decide),
    hk 16 (by decide),
    by have := lcMap_len_lt (hk 17 (by decide)); dsimp only [rest, r0] at this; split_ifs at this ⊢ <;> simpa using this,
    hk 18 (by decide),
    hk 19 (by decide),
    by rw [← hbRL]; exact hk 20 (by decide),
    by rw [← hbXL]; exact hk 21 (by decide),
    by rw [← hbYL]; exact hk 22 (by decide),
    hk 23 (by decide),
    hk 24 (by decide),
    hk 25 (by decide),
    hk 26 (by decide),
    hk 27 (by decide)⟩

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
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  let rest : List (ℕ × List ℕ) :=
    [(pt.pZl, rc2.Zl), (pt.pZMask, rc2.zMask),
     (pt.pSelAll, rc2.selAll), (pt.pRailsS, (Transaction.mk rc2.rails_S).encode),
     (pt.pRectT0, mapT0Table rc2.M_rect.toMap), (pt.pRectT1, mapT1Table rc2.M_rect.toMap),
     (pt.pRectT2, mapT2Table rc2.M_rect.toMap), (pt.pRectLb, nodeMapLabEnc rc2.M_rect),
     (pt.pRectFace, rc2.rectCells.map Cell.face), (pt.pRectNp, rc2.rectCells.map fun c => c.ports.length),
     (pt.pRectPF, rps.flatten), (pt.pRectPO, csrListOffs rps),
     (pt.pRectVF, rvs.flatten), (pt.pRectVO, csrListOffs rvs),
     (pt.pRectEF, res.flatten), (pt.pRectEO, csrListOffs res),
     (pt.pRectVMask, rc2.rectVMask), (pt.pRectEMask, rc2.rectEMask),
     (pt.pInX, rc2.inX), (pt.pInR, rc2.inR), (pt.pInY, rc2.inY), (pt.pInL, rc2.inL)]
  obtain ⟨hpD, hk⟩ := lcListFold_fits rest 38 22 rfl rfl 0 (by decide) rfl hh hAddr hin hwo
  dsimp only [LpRunRectPtrs.Fits]
  refine ⟨hpD (by decide),
    hk 0 (by decide),
    by rw [← hzL]; exact hk 1 (by decide),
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
    by rw [← hvL]; exact hk 16 (by decide),
    by rw [← heL]; exact hk 17 (by decide),
    hk 18 (by decide),
    hk 19 (by decide),
    hk 20 (by decide),
    hk 21 (by decide)⟩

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
