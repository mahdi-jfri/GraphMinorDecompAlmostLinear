/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereMainValidA

import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import MinorDecomp.Nest.BandAlgoLetterHandleRunMainAux
import MinorDecomp.Nest.BandAlgoPlanarRunSpheresDefs
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Handle Main Pure Lemmas — Part 4b: Levels Validity, Output Fits, and `LhRunSphereNeeds`

Proves `lhRunSphMain_levelsValid_of`, `lhRunSphMain_ptSp_fits_of`, and assembles the full
`LhRunSphereNeeds` bundle (`lhRunSphMain_needs_of`) needed to weaken `lhRunSphereSpec` to
`lhRunMainSphereSpec`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

private def lhRunSphMain_dummyPoB : LhRunChordBuildPtrs :=
  let c : LhRunChordPtrs := { pPhi := 0, pNds := 0 }
  { pChDesc := 0, pXbA := 0, pYbA := 0, pLamA := 0, pXbB := 0, pYbB := 0, pLamB := 0,
    pOmC := 0, pInG1 := 0, pInG2 := 0, pInG3 := 0, pInG4 := 0,
    w1 := c, w2 := c, w3 := c, w4 := c, sA1 := c, sA2 := c, sB1 := c, sB2 := c,
    pXs := 0, pCorners := 0, pOffs := 0, pFlat := 0,
    pPieces := 0, piecePtrs := [], pSides := 0, sidePtrs := [], pOtns := 0, otnPtrs := [] }

private lemma lhRunSphMain_take_mono (L : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    (L.take a).sum ≤ (L.take b).sum := by
  induction L generalizing a b with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => wr_omega
      | succ b =>
        simp only [List.take_succ_cons, List.sum_cons]
        exact Nat.add_le_add_left (ih (by wr_omega)) x

private lemma lhRunSphMain_rayOff_mono (rIn : LhRunSphPrepRaysInput) {j : ℕ} (hj : j < 8) :
    lhRunSphPrepRayOff rIn j +
      ((lhRunSphPrepRads rIn).getD j ⟨[], []⟩).verts.length +
      ((lhRunSphPrepRads rIn).getD j ⟨[], []⟩).edges.length ≤
    lhRunSphPrepRayOff rIn 8 := by
  unfold lhRunSphPrepRayOff
  wr_set L := (lhRunSphPrepRads rIn).map fun P => P.verts.length + P.edges.length
  have hL8 : L.length = 8 := by simp [L, lhRunSphPrepRads, lhRunSphPrepRayIdxs]
  have hstep : (L.take (j + 1)).sum = (L.take j).sum + L.getD j 0 := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
      List.sum_append, List.sum_singleton, List.getD_eq_getElem _ _ (by wr_omega)]
  have hle := lhRunSphMain_take_mono L (show j + 1 ≤ 8 by wr_omega)
  rw [hstep, List.getD_eq_getElem _ _ (by wr_omega)] at hle
  have hget : L[j]'(by wr_omega) =
      ((lhRunSphPrepRads rIn).getD j ⟨[], []⟩).verts.length +
      ((lhRunSphPrepRads rIn).getD j ⟨[], []⟩).edges.length := by
    dsimp only [L]
    rw [List.getElem_map,
      ← List.getD_eq_getElem _ ⟨[], []⟩ (by simp [lhRunSphPrepRads, lhRunSphPrepRayIdxs]; exact hj)]
  rw [hget] at hle
  dsimp only
  have hle' := Nat.add_le_add_left hle ((lhRunSphPrepRing rIn).verts.length + (lhRunSphPrepRing rIn).edges.length)
  dsimp only [L] at hle'
  rw [← List.map_take, ← List.map_take] at hle'
  wr_omega

private lemma lhRunSphMain_railOff_mono (rails : List Path) (hlen : rails.length = 4)
    {j : ℕ} (hj : j < 4) :
    lhRunSphPrepRailOff rails j + (rails.getD j ⟨[], []⟩).verts.length +
      (rails.getD j ⟨[], []⟩).edges.length ≤ lhRunSphPrepRailOff rails 4 := by
  unfold lhRunSphPrepRailOff
  wr_set L := rails.map fun P => P.verts.length + P.edges.length
  have hL4 : L.length = 4 := by simp [L, hlen]
  have hstep : (L.take (j + 1)).sum = (L.take j).sum + L.getD j 0 := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
      List.sum_append, List.sum_singleton, List.getD_eq_getElem _ _ (by wr_omega)]
  have hle := lhRunSphMain_take_mono L (show j + 1 ≤ 4 by wr_omega)
  rw [hstep, List.getD_eq_getElem _ _ (by wr_omega)] at hle
  have hget : L[j]'(by wr_omega) =
      (rails.getD j ⟨[], []⟩).verts.length + (rails.getD j ⟨[], []⟩).edges.length := by
    dsimp only [L]
    rw [List.getElem_map, ← List.getD_eq_getElem _ ⟨[], []⟩ (by wr_omega)]
  rw [hget] at hle
  dsimp only [L] at hle
  rw [← List.map_take, ← List.map_take] at hle
  wr_omega

private lemma lhRunSphTraceRaw_len_le (x : LhRunSphTraceMaskInput) :
    (lhRunSphTraceRaw x).length ≤ x.D.verts.length :=
  lhRunSphMain_traceCycleDet_len_le x.D
    (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
    (fun e => x.edgeCellTab.getD e 0)
    (chordLookup10 x.chordTab)

private lemma lhRunSphMain_b0_length (idx : Lemma107Idx) :
    (letterHandleCropDet idx).ring.b0.length = 4 * idx.r := by
  unfold letterHandleCropDet letterRingCropDet; simp

private lemma lhRunSphMain_nodeMask_len (M : NodeMap) (n : ℕ) :
    (lcNodeMaskDet M n).length = n := by
  unfold lcNodeMaskDet
  have h : ∀ (l acc : List ℕ), (l.foldl (fun acc z =>
      let c := M.labN z
      if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc) acc).length =
      acc.length := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, ih]; split_ifs <;> simp
  rw [h, List.length_replicate]

private lemma lhRunSphMain_edgeCellTab_len (cells : List Cell) (m : ℕ) :
    (lcEdgeCellTabDet cells m).length = m := by
  unfold lcEdgeCellTabDet
  have hInner : ∀ (k : ℕ) (es acc : List ℕ),
      (es.foldl (fun a e => if e < a.length then a.set e k else a) acc).length = acc.length := by
    intro k es; induction es with
    | nil => intro acc; rfl
    | cons e es ih =>
      intro acc; simp only [List.foldl_cons, ih]; split_ifs <;> simp
  have hOuter : ∀ (ks acc : List ℕ),
      (ks.foldl (fun acc k => (cells.getD k emptyCell).edges.foldl
        (fun a e => if e < a.length then a.set e k else a) acc) acc).length = acc.length := by
    intro ks; induction ks with
    | nil => intro acc; rfl
    | cons k ks ih => intro acc; simp only [List.foldl_cons, ih, hInner]
  rw [hOuter, List.length_replicate]

public section

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet in
/-- Validity bundle for `lhRunSphereLevels` on the Stage (d) input `lhRunSphMain_levelsIn`. -/
theorem lhRunSphMain_levelsValid_of (w : ℕ) (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (hInFits : pIn.Fits idx w) (hCrFits : pCr.Fits idx w)
    (hRc0Fits : pRc0.Fits idx.S.graph (lhRcD idx st 0) w)
    (hRc1Fits : pRc1.Fits idx.S.graph (lhRcD idx st 1) w)
    (hfo : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F)
    (hp3 pLvlIn pLvlOut rem : ℕ)
    (hw128 : 128 < 2 ^ w) (hpLvlIn : pLvlIn + 33 < 2 ^ w) (hpLvlOut : pLvlOut + 17 < 2 ^ w)
    (hhpFit : hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n +
      lhRunSphTopCellsSpace idx st + lhRunSphTopLvlSpace idx st + rem < 2 ^ w) :
    LhRunSphLevelsValid w
      (lhRunSphMain_levelsIn idx st ⟨_, hfo⟩ pIn pCr pRc0 pRc1 hp3
        (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n) rem)
      pLvlIn
      (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n +
        lhRunSphTopCellsSpace idx st)
      pLvlOut := by
  have f := lhRunSphereFacts_of idx hℓ hpre hst
  obtain ⟨hCapN_ge, -, hCapV_ge, hCapE_ge, hChTabLen⟩ :=
    lhRunSphMain_cellsCap_bounds idx hℓ hpre hst pCr pRc0 pRc1
  wr_set hp4 := hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n
  wr_set hp5 := hp4 + lhRunSphTopCellsSpace idx st
  have hhp4 : hp4 = hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n := rfl
  have hhp5 : hp5 = hp4 + lhRunSphTopCellsSpace idx st := rfl
  wr_set xLvls := lhRunSphMain_levelsIn idx st ⟨_, hfo⟩ pIn pCr pRc0 pRc1 hp3 hp4 rem
  have hx_n : xLvls.n = idx.n := rfl
  have hx_s : xLvls.s = idx.s := rfl
  have hx_K : xLvls.K = idx.K := rfl
  have hx_r : xLvls.r = idx.r := rfl
  have hx_g : xLvls.g = (letterHandleCropDet idx).ring.g := rfl
  have hx_N : xLvls.N = idx.S.graph.n := rfl
  have hx_M : xLvls.M = idx.S.graph.m := rfl
  have hx_cylPs : xLvls.cylPs = lhRunSphMain_cylPs idx := rfl
  have hCylPsLen : (lhRunSphMain_cylPs idx).length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length :=
    cylParts_length idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hCylLen_ge : (lhRunSphMain_cylPs idx).length + 2 ≤ idx.cylEnc.length := by
    change (lhRunSphMain_cylPs idx).length + 2 ≤ (encParts (lhRunSphMain_cylPs idx)).length
    unfold encParts
    rw [List.length_append, List.length_cons, partStarts_length]
    wr_omega
  have hCylFit : pIn.cylPtr + idx.cylEnc.length < 2 ^ w := hInFits.1
  have h8nFit : 8 * idx.n < 2 ^ w := by
    have h1 := hRc0Fits.2.2.2.1; rw [f.hSelAll_len 0] at h1; wr_omega
  have hB0Len : (letterHandleCropDet idx).ring.b0.length = 4 * idx.r :=
    lhRunSphMain_b0_length idx
  have hB0Fit : pCr.pB0 + 4 * idx.r < 2 ^ w :=
    hCrFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h4rFit : 4 * idx.r < 2 ^ w := by wr_omega
  have hLvlsEq := lhRunSphMain_levels_eq idx st f hfo pIn pCr pRc0 pRc1 hp3 hp4 rem
  have hLvSp : lhRunSphLevelsSpace xLvls = lhRunSphTopLvlSpace idx st :=
    lhRunSphTopLvlSpace_eq idx st hfo pIn pCr pRc0 pRc1 hp3 hp4 rem
  have hhp5_fit : hp5 + lhRunSphLevelsSpace xLvls < 2 ^ w := by rw [hLvSp]; wr_omega
  have hD_le_capD : ∀ D ∈ lhRunSphLevelsDs xLvls, D.verts.length ≤ xLvls.capD := by
    intro D hD
    rw [hLvlsEq.1] at hD
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hD
    have hj' : j < 3 * idx.n + 2 := by rw [← f.hD_len]; exact hj
    obtain ⟨_, _, _, hDl⟩ := lhRunSphMain_midEdge_and_capD idx hℓ hpre hst j hj'
    have hEqD := lhRunSphMain_levelsDAt_eq idx st f hfo pIn pCr pRc0 pRc1 hp3 hp4 rem j hj'
    rw [← List.getD_eq_getElem _ ⟨[], []⟩ hj, ← hEqD]
    exact hDl
  have hG_le_capD : ∀ g ∈ lhRunSphLevelsGams xLvls, g.length ≤ xLvls.capD := by
    intro g hg
    unfold lhRunSphLevelsGams at hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hj
    have hj' : j < 3 * idx.n + 2 := hj
    have htr := lhRunSphTraceRaw_len_le (lhRunSphLevelsTrIn xLvls j)
    have hDmem : lhRunSphLevelsDAt xLvls j ∈ lhRunSphLevelsDs xLvls := by
      unfold lhRunSphLevelsDs; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj', rfl⟩
    exact htr.trans (hD_le_capD _ hDmem)
  refine {
    hR0Len := f.hRails_len 0
    hR1Len := f.hRails_len 1
    hStep := fun i hi => by
      have hi' : i < 3 * idx.n + 2 := hi
      have hn10 := f.hn10
      have hRayCap := lhRunSphMain_prepRayCap_le idx st i
      have hRailCap := lhRunSphMain_prepRailCap_le idx st i
      obtain ⟨hCMem, hAB⟩ := lhRunSphMain_levelContacts idx hℓ hpre hst i hi'
      obtain ⟨_, hCapMid, hCapD, hDlen⟩ := lhRunSphMain_midEdge_and_capD idx hℓ hpre hst i hi'
      wr_set pt := lhRunSphLevelsOutPtrs xLvls hp5
      wr_set nLv := 3 * xLvls.n + 2
      wr_set perScr := lhRunSphLevelStepScratch xLvls.capRayBuf xLvls.capRailBuf xLvls.capMid
        xLvls.capD xLvls.capCi xLvls.N xLvls.A_sph.F
      wr_set pTxOff0 := pt.pDTopV + xLvls.capD
      wr_set pTxOff1 := pTxOff0 + 8 * xLvls.n
      wr_set pCoreVScr := pTxOff1 + 8 * xLvls.n
      wr_set pStepOut := pCoreVScr + nLv * xLvls.N
      wr_set pAllScr := pStepOut + 2
      wr_set pStepScr := pAllScr + i * perScr
      have hAllEnd : pAllScr + nLv * perScr = hp5 + lhRunSphLevelsSpace xLvls := by
        dsimp only [pAllScr, pStepOut, pCoreVScr, pTxOff1, pTxOff0, pt,
          lhRunSphLevelsOutPtrs, lhRunSphLevelsSpace, nLv, perScr]
        wr_omega
      have hStepScrFit : pStepScr + perScr < 2 ^ w := by
        have h1 : (i + 1) * perScr ≤ nLv * perScr := Nat.mul_le_mul_right perScr (by wr_omega)
        have h2 : pStepScr + perScr = pAllScr + (i + 1) * perScr := by
          dsimp only [pStepScr]; ring
        wr_omega
      have hStepOutFit : pStepOut + 2 < 2 ^ w := by
        have : pStepOut + 2 = pAllScr := rfl
        have : pAllScr ≤ pStepScr := Nat.le_add_right _ _
        wr_omega
      have hoffD_le : (((lhRunSphLevelsDs xLvls).take i).map fun D => D.verts.length).sum ≤
          i * xLvls.capD := lhRunSphMain_take_sum_le _ _ _ hD_le_capD i
      have hoffG_le : (((lhRunSphLevelsGams xLvls).take i).map List.length).sum ≤
          i * xLvls.capD := lhRunSphMain_take_sum_le _ _ _ hG_le_capD i
      have hD_i_eq : lhRunSphLevelsDAt xLvls i = (lhSpD idx st).D.getD i ⟨[], []⟩ :=
        lhRunSphMain_levelsDAt_eq idx st f hfo pIn pCr pRc0 pRc1 hp3 hp4 rem i hi'
      have hCi_eq : lhRunSphPrepRing
          ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
           xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩ =
          lhRingAtDet idx (letterHandleCropDet idx) i := by
        have hlt : (letterHandleCropDet idx).ring.g + 1 + i < idx.s := by have := f.hg_room; wr_omega
        have h1 := cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P
          ⟨(letterHandleCropDet idx).ring.g + 1 + i, hlt⟩
        have h2 := cylParts_getD_ringEdges idx.T idx.hR idx.arcChoice idx.hN idx.P
          ⟨(letterHandleCropDet idx).ring.g + 1 + i, hlt⟩
        unfold lhRunSphPrepRing lhRingAtDet lhRing
        rw [dite_eq_left hlt]
        cases hC : idx.C ⟨(letterHandleCropDet idx).ring.g + 1 + i, hlt⟩ with
        | mk vs es =>
          simp only [hC] at h1 h2
          dsimp only [xLvls, lhRunSphMain_levelsIn]
          simp only [Nat.add_assoc] at h1 h2 ⊢
          rw [h1, h2]
      have hCiLenLe : (lhRunSphPrepRing
          ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
           xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩).verts.length ≤ xLvls.capCi :=
        lhRunSphMain_encParts_part_le (lhRunSphMain_cylPs idx) _
      have hStepScr_eq : perScr = 79 + xLvls.capRayBuf + 12 + xLvls.capRailBuf + xLvls.N +
          lhRunSphOneCycleScratch xLvls.capCi xLvls.capMid +
          lhRunSphTraceScratch xLvls.capD xLvls.A_sph.F := rfl
      have hRaysVal : LhRunSphPrepRaysValid w
          ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
           xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩
          xLvls.pt.pCyl xLvls.pt.pSel0 xLvls.pt.pSel1 xLvls.pt.pB0 pStepScr (pStepScr + 79) := by
        refine {
          hCiV := by dsimp only; rw [hx_cylPs, hCylPsLen]; have := f.hg_room; wr_omega
          hCiE := by dsimp only; rw [hx_cylPs, hCylPsLen]; have := f.hg_room; wr_omega
          hSel0 := by dsimp only; rw [show xLvls.sel0.length = 8 * idx.n from f.hSelAll_len 0]; wr_omega
          hSel1 := by dsimp only; rw [show xLvls.sel1.length = 8 * idx.n from f.hSelAll_len 1]; wr_omega
          hSelLt := by
            dsimp only
            refine ⟨f.hSel_lt 0 (2 + i) (by wr_omega), ?_, f.hSel_lt 1 (2 + i) (by wr_omega), ?_⟩
            · rw [hx_n]; exact f.hSel_lt 0 (8 * idx.n - 3 - i) (by wr_omega)
            · rw [hx_n]; exact f.hSel_lt 1 (8 * idx.n - 3 - i) (by wr_omega)
          h4rK := f.h4r_le_K
          h4rB0 := by dsimp only; rw [show xLvls.b0.length = 4 * idx.r from hB0Len]; exact le_rfl
          hRayPs := by dsimp only; rw [hx_cylPs, hCylPsLen]; wr_omega
          hCap := hRayCap
          hpCyl := hCylFit
          hpSel0 := hRc0Fits.2.2.2.1
          hpSel1 := hRc1Fits.2.2.2.1
          hpB0 := by dsimp only; rw [show xLvls.b0.length = 4 * idx.r from hB0Len]; exact hB0Fit
          hpMeta := by wr_omega
          hpBuf := by dsimp only; wr_omega
          hBounds := by
            dsimp only
            have h1 : xLvls.cylPs.length = (lhRunSphMain_cylPs idx).length := congrArg List.length hx_cylPs
            refine ⟨?_, ?_, ?_, ?_⟩ <;> wr_omega
        }
      have hRailsVal : LhRunSphPrepRailsValid w
          ⟨xLvls.rails0, xLvls.rails1, xLvls.n, i, xLvls.capRailBuf⟩
          xLvls.pt.pRails0 xLvls.pt.pRails1 pTxOff0 pTxOff1
          (pStepScr + 79 + xLvls.capRayBuf) (pStepScr + 79 + xLvls.capRayBuf + 12) := by
        refine {
          ha0 := by dsimp only; rw [show xLvls.rails0.length = 8 * idx.n from f.hRails_len 0]; wr_omega
          hb0 := by dsimp only; rw [show xLvls.rails0.length = 8 * idx.n from f.hRails_len 0]; wr_omega
          ha1 := by dsimp only; rw [show xLvls.rails1.length = 8 * idx.n from f.hRails_len 1]; wr_omega
          hb1 := by dsimp only; rw [show xLvls.rails1.length = 8 * idx.n from f.hRails_len 1]; wr_omega
          hEL := fun k hk => by
            unfold lhRunSphPrepRailsList
            dsimp only [xLvls, lhRunSphMain_levelsIn]
            match k, hk with
            | 0, _ => exact (f.hRail_path 0 (2 + i) (by wr_omega)).1
            | 1, _ => exact (f.hRail_path 0 (8 * idx.n - 3 - i) (by wr_omega)).1
            | 2, _ => exact (f.hRail_path 1 (2 + i) (by wr_omega)).1
            | 3, _ => exact (f.hRail_path 1 (8 * idx.n - 3 - i) (by wr_omega)).1
          hCap := hRailCap
          hpRails0 := hRc0Fits.2.2.2.2.1
          hpRails1 := hRc1Fits.2.2.2.2.1
          hpTxOff0 := by
            dsimp only
            rw [show xLvls.rails0.length = 8 * idx.n from f.hRails_len 0]
            have : pTxOff0 + 8 * xLvls.n ≤ pAllScr := by
              dsimp only [pAllScr, pStepOut, pCoreVScr, pTxOff1]; wr_omega
            wr_omega
          hpTxOff1 := by
            dsimp only
            rw [show xLvls.rails1.length = 8 * idx.n from f.hRails_len 1]
            have : pTxOff1 + 8 * xLvls.n ≤ pAllScr := by
              dsimp only [pAllScr, pStepOut, pCoreVScr]; wr_omega
            wr_omega
          hpOut := by wr_omega
          hpBuf := by dsimp only; wr_omega
          hn := by dsimp only; rw [hx_n]; exact h8nFit
          hw1 := by wr_omega
        }
      have hRayCap' : lhRunSphPrepRayOff
          ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
           xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩ 8 ≤ xLvls.capRayBuf := hRayCap
      have hRailCap' : lhRunSphPrepRailOff
          (lhRunSphPrepRailsList ⟨xLvls.rails0, xLvls.rails1, xLvls.n, i, xLvls.capRailBuf⟩) 4 ≤
          xLvls.capRailBuf := hRailCap
      have hOneVal :
          let rIn : LhRunSphPrepRaysInput :=
            ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
             xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩
          let mIn : LhRunSphPrepRailsInput := ⟨xLvls.rails0, xLvls.rails1, xLvls.n, i, xLvls.capRailBuf⟩
          let pRayMeta := pStepScr
          let pRayBuf := pRayMeta + 79
          let pRailOut := pRayBuf + xLvls.capRayBuf
          let pRailBuf := pRailOut + 12
          let pMask := pRailBuf + xLvls.capRailBuf
          let pOneScr := pMask + xLvls.N
          let Ci := lhRunSphPrepRing rIn
          let rads := lhRunSphPrepRads rIn
          let rails := lhRunSphPrepRailsList mIn
          LhRunSphOneCycleValid w
            ⟨Ci, xLvls.N, rads, lhRunSphPrepRadVPtrs rIn pRayBuf, lhRunSphPrepRadEPtrs rIn pRayBuf,
             lhRunSphPrepBVals rIn, rails, lhRunSphPrepRailVPtrs rails pRailBuf,
             lhRunSphPrepRailEPtrs rails pRailBuf, xLvls.capD, xLvls.capMid⟩
            pRayBuf (pRayBuf + Ci.verts.length) pMask (pRayMeta + 3) (pRayMeta + 11) (pRayMeta + 19)
            (pRayMeta + 27) pRailOut (pRailOut + 4) (pRailOut + 8)
            (pt.pDVFlat + (((lhRunSphLevelsDs xLvls).take i).map fun D => D.verts.length).sum)
            (pt.pDEFlat + (((lhRunSphLevelsDs xLvls).take i).map fun D => D.verts.length).sum)
            pOneScr := by
        have hRadProps : ∀ j < 8,
            let rIn : LhRunSphPrepRaysInput :=
              ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
               xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩
            0 < ((lhRunSphPrepRads rIn).getD j ⟨[], []⟩).verts.length ∧
            (∀ v ∈ ((lhRunSphPrepRads rIn).getD j ⟨[], []⟩).verts, v < idx.S.graph.n) := by
          intro j hj
          have h4rK := f.h4r_le_K
          have hRayOk : ∀ q < 4 * idx.r,
              0 < ((lhRunSphMain_cylPs idx).getD (9 + 2 * idx.s + q) []).length ∧
              ∀ v ∈ (lhRunSphMain_cylPs idx).getD (9 + 2 * idx.s + q) [], v < idx.S.graph.n := by
            intro q hq
            have hqK : q < idx.K := by wr_omega
            have h1 := cylParts_getD_rayVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨q, hqK⟩
            have h2 := f.hRad_path q hq
            unfold lhRay at h2
            rw [dite_eq_left hqK] at h2
            have hveq : (lhRunSphMain_cylPs idx).getD (9 + 2 * idx.s + q) [] = (idx.P ⟨q, hqK⟩).verts := by
              simpa [lhRunSphMain_cylPs, Nat.add_assoc] using h1
            rw [hveq]; exact ⟨by wr_omega, h2.2⟩
          have hs0a := f.hSel_lt 0 (2 + i) (by wr_omega)
          have hs0b := f.hSel_lt 0 (8 * idx.n - 3 - i) (by wr_omega)
          have hs1a := f.hSel_lt 1 (2 + i) (by wr_omega)
          have hs1b := f.hSel_lt 1 (8 * idx.n - 3 - i) (by wr_omega)
          dsimp only
          unfold lhRunSphPrepRads lhRunSphPrepRayIdxs
          dsimp only [xLvls, lhRunSphMain_levelsIn]
          match j, hj with
          | 0, _ => exact hRayOk _ (by change lhSelDet (lhRcD idx st) 0 (2 + i) < 4 * idx.r; wr_omega)
          | 1, _ => exact hRayOk _ (by change lhSelDet (lhRcD idx st) 0 _ < 4 * idx.r; wr_omega)
          | 2, _ => exact hRayOk _ (by change idx.r + lhSelDet (lhRcD idx st) 1 (2 + i) < 4 * idx.r; wr_omega)
          | 3, _ => exact hRayOk _ (by change idx.r + lhSelDet (lhRcD idx st) 1 _ < 4 * idx.r; wr_omega)
          | 4, _ => exact hRayOk _ (by change 3 * idx.r - 1 - lhSelDet (lhRcD idx st) 0 (2 + i) < 4 * idx.r; wr_omega)
          | 5, _ => exact hRayOk _ (by change 3 * idx.r - 1 - lhSelDet (lhRcD idx st) 0 _ < 4 * idx.r; wr_omega)
          | 6, _ => exact hRayOk _ (by change 4 * idx.r - 1 - lhSelDet (lhRcD idx st) 1 (2 + i) < 4 * idx.r; wr_omega)
          | 7, _ => exact hRayOk _ (by change 4 * idx.r - 1 - lhSelDet (lhRcD idx st) 1 _ < 4 * idx.r; wr_omega)
        refine {
          hEL := by rw [hCi_eq]; exact (f.hRing_props i (by wr_omega)).1
          hCPos := by rw [hCi_eq]; exact (f.hRing_props i (by wr_omega)).2.1
          hCVLt := by rw [hCi_eq]; exact (f.hRing_props i (by wr_omega)).2.2
          hR8 := rfl
          hRVP8 := by simp [lhRunSphPrepRadVPtrs]
          hREP8 := by simp [lhRunSphPrepRadEPtrs]
          hB8 := rfl
          hM4 := rfl
          hMVP4 := by simp [lhRunSphPrepRailVPtrs]
          hMEP4 := by simp [lhRunSphPrepRailEPtrs]
          hRadPos := fun j hj => (hRadProps j hj).1
          hRadLt := fun j hj => (hRadProps j hj).2
          hCMem := hCMem
          hAB := hAB
          hRailEL := hRailsVal.hEL
          hCapMid := hCapMid
          hCapD := hCapD
          hpCV := by
            dsimp only
            have h0 : (lhRunSphPrepRing
                ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
                 xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩).verts.length +
                (lhRunSphPrepRing
                ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
                 xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩).edges.length ≤
                lhRunSphPrepRayOff
                ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
                 xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩ 8 := by
              unfold lhRunSphPrepRayOff; dsimp only; wr_omega
            wr_omega
          hpCE := by
            dsimp only
            have h0 : (lhRunSphPrepRing
                ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
                 xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩).verts.length +
                (lhRunSphPrepRing
                ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
                 xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩).edges.length ≤
                lhRunSphPrepRayOff
                ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
                 xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩ 8 := by
              unfold lhRunSphPrepRayOff; dsimp only; wr_omega
            have hEL : (lhRunSphPrepRing
                ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
                 xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩).edges.length =
                (lhRunSphPrepRing
                ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
                 xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩).verts.length := by
              rw [hCi_eq]; exact (f.hRing_props i (by wr_omega)).1
            wr_omega
          hpMask := by dsimp only; wr_omega
          hpRadVP := by wr_omega
          hpRadVL := by wr_omega
          hpRadEP := by wr_omega
          hpBVals := by wr_omega
          hpRailVP := by wr_omega
          hpRailEP := by wr_omega
          hpRailLen := by wr_omega
          hRadVFit := fun j hj => by
            dsimp only
            unfold lhRunSphPrepRadVPtrs
            rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
            have hm := lhRunSphMain_rayOff_mono
              ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
               xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩ hj
            wr_omega
          hRadEFit := fun j hj => by
            dsimp only
            unfold lhRunSphPrepRadEPtrs
            rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
            have hm := lhRunSphMain_rayOff_mono
              ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
               xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩ hj
            wr_omega
          hRailVFit := fun j hj => by
            dsimp only
            unfold lhRunSphPrepRailVPtrs
            rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
            have hm := lhRunSphMain_railOff_mono
              (lhRunSphPrepRailsList ⟨xLvls.rails0, xLvls.rails1, xLvls.n, i, xLvls.capRailBuf⟩) rfl hj
            wr_omega
          hRailEFit := fun j hj => by
            dsimp only
            unfold lhRunSphPrepRailEPtrs
            rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
            have hm := lhRunSphMain_railOff_mono
              (lhRunSphPrepRailsList ⟨xLvls.rails0, xLvls.rails1, xLvls.n, i, xLvls.capRailBuf⟩) rfl hj
            wr_omega
          hpOutV := by
            dsimp only
            have h1 : (i + 1) * xLvls.capD ≤ nLv * xLvls.capD := Nat.mul_le_mul_right _ (by wr_omega)
            have h2 : pt.pDVFlat + nLv * xLvls.capD ≤ pAllScr := by
              dsimp only [pAllScr, pStepOut, pCoreVScr, pTxOff1, pTxOff0, pt, lhRunSphLevelsOutPtrs, nLv]; wr_omega
            have h3 : i * xLvls.capD + xLvls.capD = (i + 1) * xLvls.capD := by ring
            wr_omega
          hpOutE := by
            dsimp only
            have h1 : (i + 1) * xLvls.capD ≤ nLv * xLvls.capD := Nat.mul_le_mul_right _ (by wr_omega)
            have h2 : pt.pDEFlat + nLv * xLvls.capD ≤ pAllScr := by
              dsimp only [pAllScr, pStepOut, pCoreVScr, pTxOff1, pTxOff0, pt, lhRunSphLevelsOutPtrs, nLv]; wr_omega
            have h3 : i * xLvls.capD + xLvls.capD = (i + 1) * xLvls.capD := by ring
            wr_omega
          hpScratch := by
            dsimp only
            have hscr : lhRunSphOneCycleScratch
                (lhRunSphPrepRing ⟨xLvls.cylPs, xLvls.s, xLvls.K, xLvls.r, xLvls.n, xLvls.g, i,
                  xLvls.sel0, xLvls.sel1, xLvls.b0, xLvls.capRayBuf⟩).verts.length xLvls.capMid ≤
                lhRunSphOneCycleScratch xLvls.capCi xLvls.capMid := by
              unfold lhRunSphOneCycleScratch; wr_omega
            wr_omega
          hw2L := by
            dsimp only
            have hscr : 2 * xLvls.capCi + 2 ≤ lhRunSphOneCycleScratch xLvls.capCi xLvls.capMid := by
              unfold lhRunSphOneCycleScratch; wr_omega
            wr_omega
          hNlt := by dsimp only; wr_omega
        }
      have hTrVal :
          let pTrScr := pStepScr + 79 + xLvls.capRayBuf + 12 + xLvls.capRailBuf + xLvls.N +
            lhRunSphOneCycleScratch xLvls.capCi xLvls.capMid
          let pCVSlot := if i = 3 * xLvls.n + 1 then pt.pCoreVTop else pCoreVScr + i * xLvls.N
          LhRunSphTraceMaskValid w (lhRunSphLevelsTrIn xLvls i)
            xLvls.pt.pSphT0 xLvls.pt.pSphT1 xLvls.pt.pSphT2 xLvls.pt.pSphLb
            xLvls.pt.pSCVF xLvls.pt.pSCVO xLvls.pt.pSCEF xLvls.pt.pSCEO xLvls.pt.pSCFA
            xLvls.pt.pSphIsNode xLvls.pt.pSphEdgeCell xLvls.pt.pSCCh
            (pt.pDVFlat + (((lhRunSphLevelsDs xLvls).take i).map fun D => D.verts.length).sum)
            (pt.pDEFlat + (((lhRunSphLevelsDs xLvls).take i).map fun D => D.verts.length).sum)
            (pt.pGamFlat + (((lhRunSphLevelsGams xLvls).take i).map List.length).sum)
            (pt.pInV + i * xLvls.N) (pt.pInE + i * xLvls.M) pCVSlot (pt.pCoreE + i * xLvls.M)
            pTrScr := by
        have hGamEq : lhRunSphTraceRaw (lhRunSphLevelsTrIn xLvls i) = (lhSpD idx st).lv.Γ.getD i [] := by
          have h1 : (lhRunSphLevelsGams xLvls).getD i [] = lhRunSphTraceRaw (lhRunSphLevelsTrIn xLvls i) := by
            unfold lhRunSphLevelsGams
            rw [List.getD_eq_getElem _ _ (by simp; exact hi'), List.getElem_map, List.getElem_range]
          rw [← h1, hLvlsEq.2.1]
        have hUnpDef : lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n =
            5 * (lhSpD idx st).A_sph.F + idx.S.graph.n := rfl
        have hCellsDef : lhRunSphTopCellsSpace idx st =
            26 + 17 * lhRunSphMain_capN idx st + lhRunSphMain_capP idx st +
            lhRunSphMain_capV idx st + lhRunSphMain_capE idx st + idx.S.graph.m := rfl
        have hOutBounds : pt.pDVFlat + nLv * xLvls.capD ≤ pAllScr ∧
            pt.pDEFlat + nLv * xLvls.capD ≤ pAllScr ∧
            pt.pGamFlat + nLv * xLvls.capD ≤ pAllScr ∧
            pt.pInV + nLv * xLvls.N ≤ pAllScr ∧
            pt.pInE + nLv * xLvls.M ≤ pAllScr ∧
            pt.pCoreE + nLv * xLvls.M ≤ pAllScr ∧
            pt.pCoreVTop + xLvls.N ≤ pAllScr ∧
            pCoreVScr + nLv * xLvls.N ≤ pAllScr := by
          dsimp only [pAllScr, pStepOut, pCoreVScr, pTxOff1, pTxOff0, pt, lhRunSphLevelsOutPtrs, nLv]
          wr_omega
        refine {
          hClosed := f.hA_valid.1
          hEL := by dsimp only [lhRunSphLevelsTrIn]; rw [hD_i_eq]; exact f.hD_edges i hi'
          hFA_len := f.hsphFaceAs_len
          hFA_lt := f.hsphFaceAs_lt
          hDV_lt := fun v hv => by
            dsimp only [lhRunSphLevelsTrIn] at hv ⊢
            rw [hD_i_eq] at hv
            rw [lhRunSphMain_nodeMask_len]; exact f.hD_verts_lt i hi' v hv
          hDE_lt := fun e he => by
            dsimp only [lhRunSphLevelsTrIn] at he ⊢
            rw [hD_i_eq] at he
            have hpos := lhRunSphMain_D_edge_cell_pos idx hst i hi' he
            have hlt := lcRun_edgeCellTab_lt (lhSpD idx st).sphCells idx.S.graph.m e hpos
            refine ⟨by rw [lhRunSphMain_edgeCellTab_len]; exact f.hD_edges_lt i hi' e he,
              by dsimp only [xLvls, lhRunSphMain_levelsIn]; rw [hChTabLen]; wr_omega⟩
          hGam_lt := fun z hz => by rw [hGamEq] at hz; exact f.hΓ_lt i hi' z hz
          hCapGam := hDlen
          hpT0 := by dsimp only [lhRunSphLevelsTrIn, xLvls, lhRunSphMain_levelsIn]; wr_omega
          hpT1 := by dsimp only [lhRunSphLevelsTrIn, xLvls, lhRunSphMain_levelsIn]; wr_omega
          hpT2 := by dsimp only [lhRunSphLevelsTrIn, xLvls, lhRunSphMain_levelsIn]; wr_omega
          hpLb := by dsimp only [lhRunSphLevelsTrIn, xLvls, lhRunSphMain_levelsIn]; wr_omega
          hpCVFlat := by dsimp only [lhRunSphLevelsTrIn, xLvls, lhRunSphMain_levelsIn, lhRunSphCellsQPtrs]; wr_omega
          hpCVOffs := by dsimp only [lhRunSphLevelsTrIn, xLvls, lhRunSphMain_levelsIn, lhRunSphCellsQPtrs]; wr_omega
          hpCEFlat := by dsimp only [lhRunSphLevelsTrIn, xLvls, lhRunSphMain_levelsIn, lhRunSphCellsQPtrs]; wr_omega
          hpCEOffs := by dsimp only [lhRunSphLevelsTrIn, xLvls, lhRunSphMain_levelsIn, lhRunSphCellsQPtrs]; wr_omega
          hpFaceAs := by
            dsimp only [lhRunSphLevelsTrIn, xLvls, lhRunSphMain_levelsIn, lhRunSphCellsQPtrs]
            rw [f.hsphFaceAs_len]; wr_omega
          hpIsNode := by
            dsimp only [lhRunSphLevelsTrIn, xLvls, lhRunSphMain_levelsIn]
            rw [lhRunSphMain_nodeMask_len]; wr_omega
          hpEdgeCell := by
            dsimp only [lhRunSphLevelsTrIn, xLvls, lhRunSphMain_levelsIn, lhRunSphCellsQPtrs]
            rw [lhRunSphMain_edgeCellTab_len]; wr_omega
          hpChTab := by
            dsimp only [lhRunSphLevelsTrIn, xLvls, lhRunSphMain_levelsIn, lhRunSphCellsQPtrs]
            rw [hChTabLen]; wr_omega
          hpDV := by
            have h1 : (i + 1) * xLvls.capD ≤ nLv * xLvls.capD := Nat.mul_le_mul_right _ (by wr_omega)
            have h2 : i * xLvls.capD + xLvls.capD = (i + 1) * xLvls.capD := by ring
            have h3 : (lhRunSphLevelsTrIn xLvls i).D.verts.length ≤ xLvls.capD := hDlen
            wr_omega
          hpDE := by
            have h1 : (i + 1) * xLvls.capD ≤ nLv * xLvls.capD := Nat.mul_le_mul_right _ (by wr_omega)
            have h2 : i * xLvls.capD + xLvls.capD = (i + 1) * xLvls.capD := by ring
            have h3 : (lhRunSphLevelsTrIn xLvls i).D.edges.length = (lhRunSphLevelsTrIn xLvls i).D.verts.length := by
              dsimp only [lhRunSphLevelsTrIn]; rw [hD_i_eq]; exact f.hD_edges i hi'
            have h4 : (lhRunSphLevelsTrIn xLvls i).D.verts.length ≤ xLvls.capD := hDlen
            wr_omega
          hpOutGam := by
            have h1 : (i + 1) * xLvls.capD ≤ nLv * xLvls.capD := Nat.mul_le_mul_right _ (by wr_omega)
            have h2 : i * xLvls.capD + xLvls.capD = (i + 1) * xLvls.capD := by ring
            dsimp only [lhRunSphLevelsTrIn]; wr_omega
          hpOutInV := by
            have h1 : (i + 1) * xLvls.N ≤ nLv * xLvls.N := Nat.mul_le_mul_right _ (by wr_omega)
            have h2 : i * xLvls.N + xLvls.N = (i + 1) * xLvls.N := by ring
            dsimp only [lhRunSphLevelsTrIn]; wr_omega
          hpOutInE := by
            have h1 : (i + 1) * xLvls.M ≤ nLv * xLvls.M := Nat.mul_le_mul_right _ (by wr_omega)
            have h2 : i * xLvls.M + xLvls.M = (i + 1) * xLvls.M := by ring
            dsimp only [lhRunSphLevelsTrIn]; wr_omega
          hpOutCoreV := by
            dsimp only [lhRunSphLevelsTrIn]
            split_ifs
            · wr_omega
            · have h1 : (i + 1) * xLvls.N ≤ nLv * xLvls.N := Nat.mul_le_mul_right _ (by wr_omega)
              have h2 : i * xLvls.N + xLvls.N = (i + 1) * xLvls.N := by ring
              wr_omega
          hpOutCoreE := by
            have h1 : (i + 1) * xLvls.M ≤ nLv * xLvls.M := Nat.mul_le_mul_right _ (by wr_omega)
            have h2 : i * xLvls.M + xLvls.M = (i + 1) * xLvls.M := by ring
            dsimp only [lhRunSphLevelsTrIn]; wr_omega
          hpScratch := by
            have hDlen' : (lhRunSphLevelsDAt xLvls i).verts.length ≤ xLvls.capD := hDlen
            have hsc : lhRunSphTraceScratch (lhRunSphLevelsTrIn xLvls i).D.verts.length
                (lhRunSphLevelsTrIn xLvls i).M.F ≤
                lhRunSphTraceScratch xLvls.capD xLvls.A_sph.F := by
              unfold lhRunSphTraceScratch; dsimp only [lhRunSphLevelsTrIn]; wr_omega
            wr_omega
          hw10 := by wr_omega
        }
      exact {
        hi := hi
        hRays := hRaysVal
        hRails := hRailsVal
        hCiLenLe := hCiLenLe
        hOne := hOneVal
        hTr := hTrVal
        hpLvlIn := hpLvlIn
        hpStepScr := hStepScrFit
        hpStepOut := hStepOutFit
      }
    hpLvlIn := hpLvlIn
    hhpFit := by rw [hLvSp]; exact hhpFit
    hpLvlOut := hpLvlOut
    hw8n := h8nFit
  }

private lemma lhRunSphLevelsInV_flatten_len (x : LhRunSphLevelsInput) :
    (lhRunSphLevelsInV x).flatten.length = (3 * x.n + 2) * x.N := by
  rw [List.length_flatten]; unfold lhRunSphLevelsInV; rw [List.map_map]
  have h : ∀ i ∈ List.range (3 * x.n + 2),
      ((List.length ∘ fun j => (lhRunSphLevelsMasksAt x j).1) i) = x.N :=
    fun i _ => bandInsideVertMaskDet_length _ _ _ _ _ _
  rw [List.map_congr_left h]; simp [List.map_const', List.sum_replicate]

private lemma lhRunSphLevelsInE_flatten_len (x : LhRunSphLevelsInput) :
    (lhRunSphLevelsInE x).flatten.length = (3 * x.n + 2) * x.M := by
  rw [List.length_flatten]; unfold lhRunSphLevelsInE; rw [List.map_map]
  have h : ∀ i ∈ List.range (3 * x.n + 2),
      ((List.length ∘ fun j => (lhRunSphLevelsMasksAt x j).2.1) i) = x.M :=
    fun i _ => bandInsideEdgeMaskDet_length _ _ _ _ _
  rw [List.map_congr_left h]; simp [List.map_const', List.sum_replicate]

private lemma lhRunSphLevelsCoreE_flatten_len (x : LhRunSphLevelsInput) :
    (lhRunSphLevelsCoreE x).flatten.length = (3 * x.n + 2) * x.M := by
  rw [List.length_flatten]; unfold lhRunSphLevelsCoreE; rw [List.map_map]
  have h : ∀ i ∈ List.range (3 * x.n + 2),
      ((List.length ∘ fun j => (lhRunSphLevelsMasksAt x j).2.2.2) i) = x.M :=
    fun i _ => bandCoreEdgeMaskDet_length _ _ _ _
  rw [List.map_congr_left h]; simp [List.map_const', List.sum_replicate]

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet in
/-- Output pointer fit bundle for `LhRunSpherePtrs.Fits` constructed from `lhRunSphMain_writeDescIn`
and `lhRunSphLevelsOutPtrs`. -/
theorem lhRunSphMain_ptSp_fits_of (w : ℕ) (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (po : LhRunChordBuildPtrs)
    (hfo : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F)
    (hp hp3 pSphEnc pLifted rem : ℕ) (lvlOut : List ℕ)
    (hpoFits : po.Fits (lhRcD idx st) (lhSpD idx st) w)
    (hp66 : hp + 66 < 2 ^ w)
    (hhpFit : hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n +
      lhRunSphTopCellsSpace idx st + lhRunSphTopLvlSpace idx st < 2 ^ w) :
    ((lhRunSphMain_writeDescIn idx st po pSphEnc pLifted hp3
        (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n) hp lvlOut).toSpherePtrs
      (lhRunSphLevelsOutPtrs
        (lhRunSphMain_levelsIn idx st ⟨_, hfo⟩ pIn pCr pRc0 pRc1 hp3
          (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n) rem)
        (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n +
          lhRunSphTopCellsSpace idx st))).Fits
      idx (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st) w := by
  have f := lhRunSphereFacts_of idx hℓ hpre hst
  obtain ⟨hCapN, hCapP, hCapV, hCapE, -⟩ :=
    lhRunSphMain_cellsCap_bounds idx hℓ hpre hst pCr pRc0 pRc1
  wr_set hp4 := hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n
  wr_set hp5 := hp4 + lhRunSphTopCellsSpace idx st
  have hhp4 : hp4 = hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n := rfl
  have hhp5 : hp5 = hp4 + lhRunSphTopCellsSpace idx st := rfl
  wr_set xLvls := lhRunSphMain_levelsIn idx st ⟨_, hfo⟩ pIn pCr pRc0 pRc1 hp3 hp4 rem
  have hx_n : xLvls.n = idx.n := rfl
  have hx_N : xLvls.N = idx.S.graph.n := rfl
  have hx_M : xLvls.M = idx.S.graph.m := rfl
  have hLvlsEq := lhRunSphMain_levels_eq idx st f hfo pIn pCr pRc0 pRc1 hp3 hp4 rem
  have hLvSp : lhRunSphLevelsSpace xLvls = lhRunSphTopLvlSpace idx st :=
    lhRunSphTopLvlSpace_eq idx st hfo pIn pCr pRc0 pRc1 hp3 hp4 rem
  have hhp5_fit : hp5 + lhRunSphLevelsSpace xLvls < 2 ^ w := by rw [hLvSp]; wr_omega
  have hD_each : ∀ D ∈ (lhSpD idx st).D, D.verts.length ≤ xLvls.capD ∧ D.edges.length ≤ xLvls.capD := by
    intro D hD
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hD
    have hj' : j < 3 * idx.n + 2 := by rw [← f.hD_len]; exact hj
    obtain ⟨_, _, _, hDl⟩ := lhRunSphMain_midEdge_and_capD idx hℓ hpre hst j hj'
    have hEqD := lhRunSphMain_levelsDAt_eq idx st f hfo pIn pCr pRc0 pRc1 hp3 hp4 rem j hj'
    have hE := f.hD_edges j hj'
    rw [List.getD_eq_getElem _ _ hj] at hEqD hE
    have hDl' : (lhRunSphLevelsDAt xLvls j).verts.length ≤ xLvls.capD := hDl
    rw [← hEqD] at hE ⊢
    exact ⟨hDl', by rw [hE]; exact hDl'⟩
  have hDVFlat_le : ((lhSpD idx st).D.map Cycle.verts).flatten.length ≤ (3 * idx.n + 2) * xLvls.capD := by
    rw [List.length_flatten, List.map_map]
    have h1 := lhRunSphMain_take_sum_le (lhSpD idx st).D (fun D => D.verts.length) xLvls.capD
      (fun D hD => (hD_each D hD).1) (3 * idx.n + 2)
    rw [show (lhSpD idx st).D.take (3 * idx.n + 2) = (lhSpD idx st).D from
      List.take_of_length_le (by rw [f.hD_len])] at h1
    simpa [Function.comp_def] using h1
  have hDEFlat_le : ((lhSpD idx st).D.map Cycle.edges).flatten.length ≤ (3 * idx.n + 2) * xLvls.capD := by
    rw [List.length_flatten, List.map_map]
    have h1 := lhRunSphMain_take_sum_le (lhSpD idx st).D (fun D => D.edges.length) xLvls.capD
      (fun D hD => (hD_each D hD).2) (3 * idx.n + 2)
    rw [show (lhSpD idx st).D.take (3 * idx.n + 2) = (lhSpD idx st).D from
      List.take_of_length_le (by rw [f.hD_len])] at h1
    simpa [Function.comp_def] using h1
  have hGamFlat_le : (lhSpD idx st).lv.Γ.flatten.length ≤ (3 * idx.n + 2) * xLvls.capD := by
    rw [List.length_flatten, ← hLvlsEq.2.1]
    have hG_le : ∀ g ∈ lhRunSphLevelsGams xLvls, g.length ≤ xLvls.capD := by
      intro g hg
      unfold lhRunSphLevelsGams at hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range] at hj
      have htr := lhRunSphTraceRaw_len_le (lhRunSphLevelsTrIn xLvls j)
      have hEqD := lhRunSphMain_levelsDAt_eq idx st f hfo pIn pCr pRc0 pRc1 hp3 hp4 rem j hj
      have hDm : (lhSpD idx st).D.getD j ⟨[], []⟩ ∈ (lhSpD idx st).D := by
        rw [List.getD_eq_getElem _ _ (by rw [f.hD_len]; exact hj)]; exact List.getElem_mem _
      have hDl := (hD_each _ hDm).1
      have htrD : (lhRunSphLevelsTrIn xLvls j).D = lhRunSphLevelsDAt xLvls j := rfl
      rw [htrD, hEqD] at htr
      exact htr.trans hDl
    have h1 := lhRunSphMain_take_sum_le (lhRunSphLevelsGams xLvls) List.length xLvls.capD hG_le
      (3 * idx.n + 2)
    rw [show (lhRunSphLevelsGams xLvls).take (3 * idx.n + 2) = lhRunSphLevelsGams xLvls from
      List.take_of_length_le (by simp [lhRunSphLevelsGams, xLvls, lhRunSphMain_levelsIn])] at h1
    exact h1
  have hInVLen : (lhSpD idx st).lv.insideV.flatten.length = (3 * idx.n + 2) * idx.S.graph.n := by
    rw [← hLvlsEq.2.2.1]; exact lhRunSphLevelsInV_flatten_len xLvls
  have hInELen : (lhSpD idx st).lv.insideE.flatten.length = (3 * idx.n + 2) * idx.S.graph.m := by
    rw [← hLvlsEq.2.2.2.1]; exact lhRunSphLevelsInE_flatten_len xLvls
  have hCoreELen : (lhSpD idx st).lv.coreE.flatten.length = (3 * idx.n + 2) * idx.S.graph.m := by
    rw [← hLvlsEq.2.2.2.2.1]; exact lhRunSphLevelsCoreE_flatten_len xLvls
  have hCoreVTopLen : (lhSpD idx st).lv.coreVTop.length = idx.S.graph.n := by
    rw [← hLvlsEq.2.2.2.2.2.1]
    unfold lhRunSphLevelsCoreVTop lhRunSphLevelsMasksAt
    rw [bandCoreVertMaskDet_length]; exact hx_N
  have hCoreETopLen : (lhSpD idx st).lv.coreETop.length = idx.S.graph.m := by
    rw [← hLvlsEq.2.2.2.2.2.2]
    unfold lhRunSphLevelsCoreETop lhRunSphLevelsMasksAt
    rw [bandCoreEdgeMaskDet_length]; exact hx_M
  have hDTopLen : ((lhSpD idx st).D.getD (3 * idx.n + 1) ⟨[], []⟩).verts.length ≤ xLvls.capD := by
    have hDm : (lhSpD idx st).D.getD (3 * idx.n + 1) ⟨[], []⟩ ∈ (lhSpD idx st).D := by
      rw [List.getD_eq_getElem _ _ (by rw [f.hD_len]; wr_omega)]; exact List.getElem_mem _
    exact (hD_each _ hDm).1
  have hGamTopLen : ((lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) []).length ≤ xLvls.capD := by
    rw [← hLvlsEq.2.1]
    unfold lhRunSphLevelsGams
    rw [List.getD_eq_getElem _ _ (by simp [lhRunSphMain_levelsIn]),
      List.getElem_map, List.getElem_range]
    have htr := lhRunSphTraceRaw_len_le (lhRunSphLevelsTrIn xLvls (3 * idx.n + 1))
    have hEqD := lhRunSphMain_levelsDAt_eq idx st f hfo pIn pCr pRc0 pRc1 hp3 hp4 rem (3 * idx.n + 1) (by wr_omega)
    have htrD : (lhRunSphLevelsTrIn xLvls (3 * idx.n + 1)).D = lhRunSphLevelsDAt xLvls (3 * idx.n + 1) := rfl
    rw [htrD, hEqD] at htr
    exact htr.trans hDTopLen
  have hSpEq : letterHandleSphereDet idx (letterHandleCropDet idx) (lhRcD idx st)
      (lhRfA idx) (lhRfR idx st) = lhSpD idx st := rfl
  have hUnpDef : lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n =
      5 * (lhSpD idx st).A_sph.F + idx.S.graph.n := rfl
  have hCellsDef : lhRunSphTopCellsSpace idx st =
      26 + 17 * lhRunSphMain_capN idx st + lhRunSphMain_capP idx st +
      lhRunSphMain_capV idx st + lhRunSphMain_capE idx st + idx.S.graph.m := rfl
  have hLvlDef : lhRunSphLevelsSpace xLvls =
      3 * ((3 * idx.n + 2) * xLvls.capD) + 3 * (3 * idx.n + 2 + 1) +
      (3 * idx.n + 2) * idx.S.graph.n + 2 * ((3 * idx.n + 2) * idx.S.graph.m) +
      idx.S.graph.n + idx.S.graph.m + 2 * xLvls.capD + 16 * idx.n +
      (3 * idx.n + 2) * idx.S.graph.n + 2 +
      (3 * idx.n + 2) * lhRunSphLevelStepScratch xLvls.capRayBuf xLvls.capRailBuf xLvls.capMid
        xLvls.capD xLvls.capCi idx.S.graph.n (lhSpD idx st).A_sph.F := rfl
  dsimp only [LhRunSpherePtrs.Fits, LhRunSphWriteDescInput.toSpherePtrs,
    lhRunSphMain_writeDescIn, lhRunSphCellsQPtrs, lhRunSphLevelsOutPtrs]
  refine ⟨hp66, hpoFits.1, hpoFits.2.1, hpoFits.2.2.1, hpoFits.2.2.2.1,
    hpoFits.2.2.2.2.1, hpoFits.2.2.2.2.2.1, hpoFits.2.2.2.2.2.2.1,
    hpoFits.2.2.2.2.2.2.2.1, hpoFits.2.2.2.2.2.2.2.2.1, hpoFits.2.2.2.2.2.2.2.2.2.1,
    hpoFits.2.2.2.2.2.2.2.2.2.2.1, hpoFits.2.2.2.2.2.2.2.2.2.2.2.1,
    hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.1, hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try simp only [hSpEq, hx_n, hx_N, hx_M]
    first
    | (rw [f.hsphFaceAs_len]; wr_omega)
    | (rw [f.hsphFaceBs_len]; wr_omega)
    | (rw [f.hD_len]; wr_omega)
    | (rw [f.hΓ_len]; wr_omega)
    | (rw [hInVLen]; wr_omega)
    | (rw [hInELen]; wr_omega)
    | (rw [hCoreELen]; wr_omega)
    | (rw [hCoreVTopLen]; wr_omega)
    | (rw [hCoreETopLen]; wr_omega)
    | wr_omega

/-- Assemble the full `LhRunSphereNeeds` bundle required by `lhRunSphereSpec` from the
preconditions of `lhRunMainSphereSpec`. -/
theorem lhRunSphMain_needs_of (w : ℕ) (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (pRf : LhRunRefinePtrs)
    (hInFits : pIn.Fits idx w) (hCrFits : pCr.Fits idx w)
    (hRc0Fits : pRc0.Fits idx.S.graph (lhRcD idx st 0) w)
    (hRc1Fits : pRc1.Fits idx.S.graph (lhRcD idx st 1) w)
    (hRfFits : pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) w) :
    LhRunSphereNeeds w idx st pIn pCr pRc0 pRc1 pRf := by
  have f := lhRunSphereFacts_of idx hℓ hpre hst
  refine {
    space_le := by
      have h0 := lhRunSphMain_space_le idx hℓ hpre hst f.hfOpen_lt pIn pCr pRc0 pRc1
        lhRunSphMain_dummyPoB 0 0 0 0
      dsimp only at h0
      rw [lhRunSphTopSkelSpace_eq, lhRunSphTopLvlSpace_eq] at h0
      exact h0
    cost_le := fun po hfo hp2 hp3 remS remC remL => by
      have h0 := lhRunSphMain_cost_le idx hℓ hpre hst hfo pIn pCr pRc0 pRc1 pRf po
        hp2 hp3 (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n) remS remC remL
      dsimp only [lhRunSphTopCost] at h0 ⊢
      wr_omega
    skel := fun po hp2 pOut rem hpo hw128 hpOut hhp =>
      lhRunSphMain_skelValid_of w idx hℓ hpre hst pIn hInFits po hp2 pOut rem hpo hw128 hpOut hhp
    cells := fun po hp2 hp4 rem pSrcA pSrcR0 pSrcR1 pOut hpo hw128 hL1 hL2 hSA hSR0 hSR1 hpOut hhp =>
      lhRunSphMain_cellsValid_of w idx hℓ hpre hst pCr pRc0 pRc1 pRf hCrFits hRc0Fits hRc1Fits
        hRfFits po hp2 hp4 rem pSrcA pSrcR0 pSrcR1 pOut hpo hw128 hL1 hL2 hSA hSR0 hSR1 hpOut hhp
    levels := fun hfo hp3 pLvlIn pLvlOut rem hw128 hpIn hpOut hhp =>
      lhRunSphMain_levelsValid_of w idx hℓ hpre hst pIn pCr pRc0 pRc1 hInFits hCrFits hRc0Fits
        hRc1Fits hfo hp3 pLvlIn pLvlOut rem hw128 hpIn hpOut hhp
    fits := fun po hfo hp hp3 pSphEnc pLifted rem lvlOut hpo _ hp66 hhp =>
      lhRunSphMain_ptSp_fits_of w idx hℓ hpre hst pIn pCr pRc0 pRc1 po hfo hp hp3 pSphEnc pLifted
        rem lvlOut hpo hp66 hhp
  }

end

end MinorDecomp
