/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropRing1
public import MinorDecomp.Nest.BandAlgoGlueAlign
public import MinorDecomp.Nest.BandAlgoGlueCrop
public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
import all MinorDecomp.Nest.BandAlgoLetterHandleCertRing
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Cycle Part 2: Trace `C_g`, Radial Path Scan, and Orient-Align
(`BandAlgoLetterHandleRunCropRing2`)

Implements and verifies two sub-procedures of Stage (a) (`lhRunCrop`) covering calls 4, 5, and 7:

1. `lhRunCropTraceG1`: traces `C_g` (`"bl.traceCycle"`), runs `"bc.peelMapScan"` for `sideIn_g`,
   and reads `Ω_raw` (`lcFlagLabels`).
2. `lhRunCropTraceG2`: marks `omMask` (`lcSetSlice`), scans the `4r` block radial paths via
   `lhRunCropScanRays` to write `b0` and `pts`, and runs `lcOrientAlign` to write `Γ_gFlags`
   and `Ω_g`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. `lhRunCropTraceG1`: Trace `C_g`, Scan `sideIn_g`, and Read `Ω_raw` -/

@[expose] public section

/-- Input of `lhRunCropTraceG1`, `lhRunCropTraceG2`, and `lhRunCropMasks`. -/
structure LhRunCropTraceGIn where
  idx : Lemma107Idx
  facts : LhRunCropFacts idx

/-- Trace `C_g`, scan `sideIn_g`, and extract `Ω_raw`. Returns `gLen = F_g.length`. -/
wram_def lhRunCropTraceG1 (traceCycle peelScan flagLabels : ℕ)
    (pCgV, pCgE, lenCg, FT, centerFlag,
     pT0, pT1, pT2, pLbt, pIsNode, pEdgeCell, pChordTab,
     pTmpCg, pGamRaw, pOnC1, pTank1, pCycA1, pOmRaw) {
  gLen := traceCycle(pCgV, pCgE, lenCg, pIsNode, pEdgeCell, pChordTab, pTmpCg, pGamRaw)
  r1 := peelScan(pT0, pT1, pT2, FT, pGamRaw, gLen, centerFlag, pOnC1, pTank1, pCycA1)
  r2 := flagLabels(pLbt, pGamRaw, gLen, pOmRaw)
  return gLen
}

/-- Cost of `lhRunCropTraceG1`: linear in `T.map.F` and `lenCg`. -/
def lhRunCropTraceG1Cost (FT lenCg : ℕ) : ℕ :=
  (320 * lenCg + 80) + peelMapScanCost FT lenCg + 2 * FT + lcFlagLabelsCost lenCg + 100

/-- Specification of `lhRunCropTraceG1`. -/
noncomputable def lhRunCropTraceG1Spec (w : ℕ) : Spec LhRunCropTraceGIn where
  pre := fun x args =>
    let idx := x.idx
    let hf := x.facts
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let g := idx.c + Wall.lemma106L idx.p + 1
    let Cg := idx.C ⟨g, hf.hg_lt⟩
    let lenCg := Cg.verts.length
    let FT := idx.T.map.F
    let n := idx.S.graph.n
    let m := idx.S.graph.m
    let cTab := lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
    ⨆ (pCgV : ℕ) (pCgE : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLbt : ℕ)
      (pIsNode : ℕ) (pEdgeCell : ℕ) (pChordTab : ℕ)
      (pTmpCg : ℕ) (pGamRaw : ℕ) (pOnC1 : ℕ) (pTank1 : ℕ) (pCycA1 : ℕ) (pOmRaw : ℕ),
      ⌜args = [pCgV, pCgE, lenCg, FT, idx.T.centerFlag.1,
               pT0, pT1, pT2, pLbt, pIsNode, pEdgeCell, pChordTab,
               pTmpCg, pGamRaw, pOnC1, pTank1, pCycA1, pOmRaw] ∧
        pCgV + lenCg < 2 ^ w ∧ pCgE + lenCg < 2 ^ w ∧
        pT0 + FT < 2 ^ w ∧ pT1 + FT < 2 ^ w ∧ pT2 + FT < 2 ^ w ∧ pLbt + FT < 2 ^ w ∧
        pIsNode + n < 2 ^ w ∧ pEdgeCell + m < 2 ^ w ∧ pChordTab + 10 * idx.R.cells.length < 2 ^ w ∧
        pTmpCg + lenCg < 2 ^ w ∧ pGamRaw + lenCg < 2 ^ w ∧
        pOnC1 + FT < 2 ^ w ∧ pTank1 + FT + FT < 2 ^ w ∧
        pCycA1 + lenCg < 2 ^ w ∧ pOmRaw + lenCg < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCgV Cg.verts * Assn.list pCgE Cg.edges *
      Assn.list pT0 (mapT0Table idx.T.map.toMap) * Assn.list pT1 (mapT1Table idx.T.map.toMap) *
      Assn.list pT2 (mapT2Table idx.T.map.toMap) * Assn.list pLbt (tab FT idx.T.map.labN) *
      Assn.list pIsNode (lcNodeMaskDet idx.T.map n) *
      Assn.list pEdgeCell (lcEdgeCellTabDet idx.R.cells m) *
      Assn.list pChordTab cTab *
      Assn.free pTmpCg lenCg * Assn.free pGamRaw lenCg *
      Assn.free pOnC1 FT * Assn.free pTank1 (FT + FT) *
      Assn.free pCycA1 lenCg * Assn.free pOmRaw lenCg
  post := fun x args ret =>
    let idx := x.idx
    let hf := x.facts
    let rc := (letterHandleCropDet idx).ring
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let g := idx.c + Wall.lemma106L idx.p + 1
    let Cg := idx.C ⟨g, hf.hg_lt⟩
    let lenCg := Cg.verts.length
    let FT := idx.T.map.F
    let n := idx.S.graph.n
    let m := idx.S.graph.m
    let cTab := lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
    let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨g, hf.hg_lt⟩) (idx.hN.avoids_center ⟨g, hf.hg_lt⟩)
    let Ω_raw := F_g.map fun z => idx.T.map.labN z.1 - 1
    ⨆ (pCgV : ℕ) (pCgE : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLbt : ℕ)
      (pIsNode : ℕ) (pEdgeCell : ℕ) (pChordTab : ℕ)
      (pTmpCg : ℕ) (pGamRaw : ℕ) (pOnC1 : ℕ) (pTank1 : ℕ) (pCycA1 : ℕ) (pOmRaw : ℕ),
      ⌜args = [pCgV, pCgE, lenCg, FT, idx.T.centerFlag.1,
               pT0, pT1, pT2, pLbt, pIsNode, pEdgeCell, pChordTab,
               pTmpCg, pGamRaw, pOnC1, pTank1, pCycA1, pOmRaw] ∧
        ret = F_g.length ∧ F_g.length ≤ lenCg⌝ *
      Assn.list pCgV Cg.verts * Assn.list pCgE Cg.edges *
      Assn.list pT0 (mapT0Table idx.T.map.toMap) * Assn.list pT1 (mapT1Table idx.T.map.toMap) *
      Assn.list pT2 (mapT2Table idx.T.map.toMap) * Assn.list pLbt (tab FT idx.T.map.labN) *
      Assn.list pIsNode (lcNodeMaskDet idx.T.map n) *
      Assn.list pEdgeCell (lcEdgeCellTabDet idx.R.cells m) *
      Assn.list pChordTab cTab *
      Assn.block pTmpCg lenCg *
      Assn.list pGamRaw (F_g.map Fin.val) * Assn.free (pGamRaw + F_g.length) (lenCg - F_g.length) *
      Assn.list pOnC1 (cycleMarkArray idx.T.map.toMap F_g) *
      Assn.list pTank1 rc.sideIn_g * Assn.block (pTank1 + FT) FT *
      Assn.block pCycA1 lenCg *
      Assn.list pOmRaw Ω_raw * Assn.free (pOmRaw + F_g.length) (lenCg - F_g.length)

end

private lemma lhRun_list_pad_le_block (p len : ℕ) (xs : List ℕ) (h : xs.length ≤ len) :
    Assn.list p xs * Assn.free (p + xs.length) (len - xs.length) ≤ Assn.block p len := by
  calc Assn.list p xs * Assn.free (p + xs.length) (len - xs.length)
      ≤ Assn.block p xs.length * Assn.block (p + xs.length) (len - xs.length) :=
        mul_le_mul' (Assn.list_le_block rfl) (Assn.free_le_block _ _)
    _ = Assn.block p len := by
        rw [← Assn.block_add, Nat.add_sub_cancel' h]

private lemma lhRun_list_pad_le_block_of (p len k : ℕ) (xs : List ℕ) (hl : xs.length = k)
    (hk : k ≤ len) :
    Assn.list p xs * Assn.free (p + k) (len - k) ≤ Assn.block p len := by
  subst hl; exact lhRun_list_pad_le_block p len xs hk

set_option maxHeartbeats 800000 in
public theorem lhRunCropTraceG1_meets {w : ℕ} {p : Program}
    {fn traceCycle peelScan flagLabels : ℕ}
    (hp : p.procs[fn]? = some (lhRunCropTraceG1 traceCycle peelScan flagLabels))
    (hTC : Meets w p traceCycle ((layerTraceCycleSpec w).withCost fun x _ => 320 * x.D.verts.length + 80))
    (hPS : Meets w p peelScan ((peelMapScanSpec w).withCost fun s _ => peelMapScanCost s.M.F s.C.length))
    (hFL : Meets w p flagLabels ((lcFlagLabelsSpec w).withCost fun x _ => lcFlagLabelsCost x.2.2.length)) :
    Meets w p fn ((lhRunCropTraceG1Spec w).withCost fun x _ =>
      lhRunCropTraceG1Cost x.idx.T.map.F
        (x.idx.C ⟨x.idx.c + Wall.lemma106L x.idx.p + 1, x.facts.hg_lt⟩).verts.length) := by
  sep_enter x with hpCgV hpCgE hp0 hp1 hp2 hpLbt hpIN hpEC hpCh hpTmpCg hpGamRaw hpOnC1
    hpTank1 hpCycA1 hpOmRaw hw10
  rcases x with ⟨idx, hf⟩
  dsimp only at *
  dsimp only [lhRunCropTraceG1Cost]
  have hrc_sideIn := hf.hCrop.2.2.2.2.2.2.2.1
  have hFg_cyc := hf.hCrop.1
  have hM_val := hf.hM_val
  have hM_chi := hf.hM_chi
  generalize hrc_def : (letterHandleCropDet idx).ring = rc at *
  wr_set ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P with hls_def
  let g_fin : Fin idx.s := ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩
  let Cg := idx.C g_fin
  let lenCg := Cg.verts.length
  let FT := idx.T.map.F
  let n := idx.S.graph.n
  let m := idx.S.graph.m
  let cTab := lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
  let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  have hFg_eq : traceCycleDet Cg
      (fun v => decide ((lcNodeMaskDet idx.T.map n).getD v 0 ≠ 0))
      (fun e => (lcEdgeCellTabDet idx.R.cells m).getD e 0)
      (chordLookup10 cTab) = F_g.map Fin.val :=
    lhRun_traceCycle_cyl_eq idx.T idx.hR hf.hCyl idx.arcChoice idx.hN idx.P g_fin
  have hCg_nodes_le : (traceCycleNodeIdxs Cg
      (fun v => decide ((lcNodeMaskDet idx.T.map n).getD v 0 ≠ 0))).length ≤ lenCg := by
    unfold traceCycleNodeIdxs; exact le_trans (List.length_filter_le _ _) (by simp [lenCg])
  have hFg_le : F_g.length ≤ lenCg := by
    have h1 := congrArg List.length hFg_eq
    simp only [traceCycleDet, List.length_map, List.length_range] at h1
    wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  -- Call 1: layerTraceCycle on Cg
  have hIN_len : (lcNodeMaskDet idx.T.map n).length = n := lhRun_nodeMask_length idx.T.map n
  have hEC_len : (lcEdgeCellTabDet idx.R.cells m).length = m := lhRun_edgeCellTab_length idx.R.cells m
  have hCh_len : cTab.length = 10 * idx.R.cells.length := by simp [cTab, lcChordTabDet]
  have hCg_vlt : ∀ v ∈ Cg.verts, v < (lcNodeMaskDet idx.T.map n).length := fun v hv => by
    rw [hIN_len]; exact hf.hCg_verts_lt v hv
  have hCg_elt : ∀ e ∈ Cg.edges, e < (lcEdgeCellTabDet idx.R.cells m).length ∧
      10 * (lcEdgeCellTabDet idx.R.cells m).getD e 0 + 10 ≤ cTab.length := fun e he => by
    rw [hEC_len, hCh_len]
    exact ⟨hf.hCg_edges_lt e he, by have := lhRun_edgeCellTab_lt idx.R.cells m e hf.hR_pos; wr_omega⟩
  have hCg_EL : Cg.edges.length = lenCg := hf.hCg_edges
  have hpCgE' : pCgE + Cg.edges.length < 2 ^ w := by rw [hCg_EL]; exact hpCgE
  have hIN_fit : pIsNode + (lcNodeMaskDet idx.T.map n).length < 2 ^ w := by wr_omega
  have hEC_fit : pEdgeCell + (lcEdgeCellTabDet idx.R.cells m).length < 2 ^ w := by wr_omega
  have hCh_fit : pChordTab + cTab.length < 2 ^ w := by wr_omega
  sep_step from (⟨Cg, lcNodeMaskDet idx.T.map n, lcEdgeCellTabDet idx.R.cells m, cTab⟩ : TraceCycleInput)
  have hgLen_eq : gLen = F_g.length := by
    have h1 := congrArg List.length hFg_eq
    simp only [traceCycleDet, List.length_map, List.length_range] at h1
    wr_omega
  rw [hgLen_eq] at *
  rw [hFg_eq]
  have hspGam : Assn.list pGamRaw (F_g.map Fin.val ++ List.replicate (lenCg - (F_g.map Fin.val).length) 0) =
      Assn.list pGamRaw (F_g.map Fin.val) * Assn.free (pGamRaw + F_g.length) (lenCg - F_g.length) := by
    have h := lhRun_list_pad_split pGamRaw (F_g.map Fin.val) (lenCg - (F_g.map Fin.val).length)
    simpa only [List.length_map] using h
  sep_apply hspGam
  sep_apply (lhRun_free_split pCycA1 F_g.length lenCg hFg_le)
  sep_apply (lhRun_free_split pOmRaw F_g.length lenCg hFg_le)
  -- Call 2: peelMapScan for sideIn
  have hTankFree : Assn.free pTank1 (FT + FT) =
      Assn.tank pTank1 (FT + FT + 0) * $ (-((FT + FT : ℕ) : ℤ)) := by
    simp only [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one]
  have hFg_le' : F_g.length ≤ (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩).verts.length := hFg_le
  have hGamRaw_fit : pGamRaw + F_g.length < 2 ^ w := by wr_omega
  have hCycA1_fit : pCycA1 + F_g.length < 2 ^ w := by wr_omega
  have hOmRaw_fit : pOmRaw + F_g.length < 2 ^ w := by wr_omega
  sep_apply hTankFree
  sep_step from (⟨idx.T.map, F_g, idx.T.centerFlag, 0⟩ : PeelMapInput)
  have hsideIn_eq : side = rc.sideIn_g := by
    rw [hrc_sideIn]; exact lcSideMaskDet_of_scan (by assumption) (by assumption) (by assumption)
  rw [hsideIn_eq]
  -- Call 3: lcFlagLabels for Ω_raw
  have hFTle : FT ≤ FT := le_rfl
  sep_step from (⟨idx.T.map, FT, F_g⟩ : Σ M : NodeMap, ℕ × List (Fin M.F))
  -- Collapse scratch and conclude
  have htmpL : (traceCycleNodeIdxs Cg
      (fun v => decide ((lcNodeMaskDet idx.T.map n).getD v 0 ≠ 0)) ++
      List.replicate (lenCg - (traceCycleNodeIdxs Cg
        (fun v => decide ((lcNodeMaskDet idx.T.map n).getD v 0 ≠ 0))).length) 0).length = lenCg := by
    rw [List.length_append, List.length_replicate, Nat.add_sub_cancel' hCg_nodes_le]
  sep_apply (Assn.list_le_block htmpL)
  sep_apply (lhRun_list_pad_le_block_of pCycA1 lenCg F_g.length
    ((idx.T.map.toMap.alignCycleToSide F_g idx.T.centerFlag).map Fin.val)
    (by simp [Map.alignCycleToSide]) hFg_le)
  have hTank0 : Assn.tank (pTank1 + (FT + FT)) 0 = 1 := by simp [Assn.tank, Assn.free]
  sep_apply hTank0
  have hCg_eq : Cg.verts.length = (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩).verts.length := rfl
  have hFT_eq : FT = idx.T.map.F := rfl
  have hCostPS : peelMapScanCost idx.T.map.F F_g.length ≤
      peelMapScanCost idx.T.map.F (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩).verts.length := by
    dsimp only [peelMapScanCost, markCycleFlagsCost, alignCycleBySideCost]; wr_omega
  have hCostFL : lcFlagLabelsCost F_g.length ≤
      lcFlagLabelsCost (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩).verts.length := by
    dsimp only [lcFlagLabelsCost]; wr_omega
  rw [← hrc_def]
  sep_step

/-! ## 2. `lhRunCropTraceG2`: Mark `omMask`, Scan Radial Paths, and Orient-Align -/

@[expose] public section

/-- Mark `omMask`, scan the `4r` block radial paths into `pB0`/ `pPts`, and orient-align `Γ_g` and
`Ω_g`. -/
wram_def lhRunCropTraceG2 (setSlice scanRays orientAlign : ℕ)
    (pCyl, s, r, n, FT, gLen,
     pT0, pT2, pLbt, pGamRaw, pOmRaw, pSideIn,
     pOmMask, pB0, pPts, pTmp2, pRotBuf, pDirBuf, pGamG, pOmG) {
  r1 := setSlice(pOmRaw, 0, gLen, pOmMask, n, 1)
  r2 := scanRays(pCyl, 9 + 2 * s, 4 * r, pOmMask, n, pB0, pPts, pTmp2)
  pt0 := mem[pPts + 0]
  ptA := mem[pPts + (r - 1)]
  ptB := mem[pPts + r]
  r3 := orientAlign(pT0, pT2, pLbt, pGamRaw, gLen, pOmRaw, gLen, pt0, ptA, ptB,
    pSideIn, pRotBuf, pDirBuf, pGamG, pOmG)
  return 0
}

/-- Cost of `lhRunCropTraceG2`: linear in `cylEnc.length` and `lenCg`. -/
def lhRunCropTraceG2Cost (cylLen lenCg : ℕ) : ℕ :=
  (55 * lenCg + 30) + (260 * cylLen + 120 * cylLen + 60) + lcOrientAlignCost lenCg lenCg + 150

/-- Specification of `lhRunCropTraceG2`. -/
noncomputable def lhRunCropTraceG2Spec (w : ℕ) : Spec LhRunCropTraceGIn where
  pre := fun x args =>
    let idx := x.idx
    let hf := x.facts
    let rc := (letterHandleCropDet idx).ring
    let g := idx.c + Wall.lemma106L idx.p + 1
    let FT := idx.T.map.F
    let n := idx.S.graph.n
    let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨g, hf.hg_lt⟩) (idx.hN.avoids_center ⟨g, hf.hg_lt⟩)
    let Ω_raw := F_g.map fun z => idx.T.map.labN z.1 - 1
    ⨆ (pCyl : ℕ) (pT0 : ℕ) (pT2 : ℕ) (pLbt : ℕ) (pGamRaw : ℕ) (pOmRaw : ℕ) (pSideIn : ℕ)
      (pOmMask : ℕ) (pB0 : ℕ) (pPts : ℕ) (pTmp2 : ℕ)
      (pRotBuf : ℕ) (pDirBuf : ℕ) (pGamG : ℕ) (pOmG : ℕ),
      ⌜args = [pCyl, idx.s, idx.r, n, FT, F_g.length,
               pT0, pT2, pLbt, pGamRaw, pOmRaw, pSideIn,
               pOmMask, pB0, pPts, pTmp2, pRotBuf, pDirBuf, pGamG, pOmG] ∧
        pCyl + idx.cylEnc.length < 2 ^ w ∧
        9 + 2 * idx.s + 4 * idx.r < 2 ^ w ∧
        pT0 + FT < 2 ^ w ∧ pT2 + FT < 2 ^ w ∧ pLbt + FT < 2 ^ w ∧
        pGamRaw + F_g.length < 2 ^ w ∧ pOmRaw + F_g.length < 2 ^ w ∧ pSideIn + FT < 2 ^ w ∧
        pOmMask + n < 2 ^ w ∧ pB0 + 4 * idx.r < 2 ^ w ∧ pPts + 4 * idx.r < 2 ^ w ∧
        pTmp2 + 2 < 2 ^ w ∧
        pRotBuf + F_g.length < 2 ^ w ∧ pDirBuf + F_g.length < 2 ^ w ∧
        pGamG + F_g.length < 2 ^ w ∧ pOmG + F_g.length < 2 ^ w ∧
        2 * F_g.length < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pT0 (mapT0Table idx.T.map.toMap) * Assn.list pT2 (mapT2Table idx.T.map.toMap) *
      Assn.list pLbt (tab FT idx.T.map.labN) *
      Assn.list pGamRaw (F_g.map Fin.val) * Assn.list pOmRaw Ω_raw *
      Assn.list pSideIn rc.sideIn_g *
      Assn.free pOmMask n * Assn.free pB0 (4 * idx.r) * Assn.free pPts (4 * idx.r) *
      Assn.free pTmp2 2 *
      Assn.free pRotBuf F_g.length * Assn.free pDirBuf F_g.length *
      Assn.free pGamG F_g.length * Assn.free pOmG F_g.length
  post := fun x args ret =>
    let idx := x.idx
    let hf := x.facts
    let rc := (letterHandleCropDet idx).ring
    let g := idx.c + Wall.lemma106L idx.p + 1
    let FT := idx.T.map.F
    let n := idx.S.graph.n
    let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨g, hf.hg_lt⟩) (idx.hN.avoids_center ⟨g, hf.hg_lt⟩)
    let Ω_raw := F_g.map fun z => idx.T.map.labN z.1 - 1
    let pts := (List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0
    ⨆ (pCyl : ℕ) (pT0 : ℕ) (pT2 : ℕ) (pLbt : ℕ) (pGamRaw : ℕ) (pOmRaw : ℕ) (pSideIn : ℕ)
      (pOmMask : ℕ) (pB0 : ℕ) (pPts : ℕ) (pTmp2 : ℕ)
      (pRotBuf : ℕ) (pDirBuf : ℕ) (pGamG : ℕ) (pOmG : ℕ),
      ⌜args = [pCyl, idx.s, idx.r, n, FT, F_g.length,
               pT0, pT2, pLbt, pGamRaw, pOmRaw, pSideIn,
               pOmMask, pB0, pPts, pTmp2, pRotBuf, pDirBuf, pGamG, pOmG] ∧
        ret = 0⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pT0 (mapT0Table idx.T.map.toMap) * Assn.list pT2 (mapT2Table idx.T.map.toMap) *
      Assn.list pLbt (tab FT idx.T.map.labN) *
      Assn.list pGamRaw (F_g.map Fin.val) * Assn.list pOmRaw Ω_raw *
      Assn.list pSideIn rc.sideIn_g *
      Assn.list pOmMask rc.omMask *
      Assn.list pB0 rc.b0 * Assn.list pPts pts * Assn.free pTmp2 2 *
      Assn.block pRotBuf F_g.length * Assn.block pDirBuf F_g.length *
      Assn.list pGamG rc.Γ_gFlags * Assn.list pOmG rc.Ω_g

end

set_option maxHeartbeats 800000 in
public theorem lhRunCropTraceG2_meets {w : ℕ} {p : Program}
    {fn setSlice scanRays orientAlign : ℕ}
    (hp : p.procs[fn]? = some (lhRunCropTraceG2 setSlice scanRays orientAlign))
    (hSS : Meets w p setSlice ((lcSetSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30))
    (hSR : Meets w p scanRays ((lhRunCropScanRaysSpec w).withCost fun x _ => lhRunCropScanRaysCost x))
    (hOA : Meets w p orientAlign ((lcOrientAlignSpec w).withCost fun x _ =>
      lcOrientAlignCost x.Ω.length x.C.length)) :
    Meets w p fn ((lhRunCropTraceG2Spec w).withCost fun x _ =>
      lhRunCropTraceG2Cost x.idx.cylEnc.length
        (x.idx.C ⟨x.idx.c + Wall.lemma106L x.idx.p + 1, x.facts.hg_lt⟩).verts.length) := by
  sep_enter x with hpCyl hBaseW hp0 hp2 hpLbt hpGamRaw hpOmRaw hpSideIn hpOmMask
    hpB0 hpPts hpTmp2 hpRot hpDir hpGamG hpOmG h2Fg hw10
  rcases x with ⟨idx, hf⟩
  dsimp only at *
  dsimp only [lhRunCropTraceG2Cost]
  have hrc_Γ := hf.hCrop.2.2.2.2.1
  have hrc_Ω := hf.hCrop.2.2.2.2.2.1
  have hrc_om := hf.hCrop.2.2.2.2.2.2.1
  have hrc_sideIn := hf.hCrop.2.2.2.2.2.2.2.1
  have hrc_b0 := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB0_lt := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  generalize hrc_def : (letterHandleCropDet idx).ring = rc at *
  wr_set ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P with hls_def
  have hlsLen : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length :=
    cylParts_length idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hcyl_eq : idx.cylEnc = encParts ls := rfl
  let g_fin : Fin idx.s := ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩
  let lenCg := (idx.C g_fin).verts.length
  let FT := idx.T.map.F
  let n := idx.S.graph.n
  let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  let Ω_raw := F_g.map fun z => idx.T.map.labN z.1 - 1
  have hFg_le : F_g.length ≤ lenCg := by
    have h1 := congrArg List.length
      (lhRun_traceCycle_cyl_eq idx.T idx.hR hf.hCyl idx.arcChoice idx.hN idx.P g_fin)
    simp only [traceCycleDet, List.length_map, List.length_range] at h1
    change _ = F_g.length at h1
    have h2 : (traceCycleNodeIdxs (idx.C g_fin)
        (fun v => decide ((lcNodeMaskDet idx.T.map idx.S.graph.n).getD v 0 ≠ 0))).length ≤ lenCg := by
      unfold traceCycleNodeIdxs; exact le_trans (List.length_filter_le _ _) (by simp [lenCg])
    wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  -- Call 1: lcSetSlice for omMask
  have hOmRawL : Ω_raw.length = F_g.length := List.length_map ..
  have hOmRawL' : (idx.T.fullTrace idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)).length =
      Ω_raw.length := hOmRawL.symm
  have hpOmRaw' : pOmRaw + Ω_raw.length < 2 ^ w := by rw [hOmRawL]; exact hpOmRaw
  have h0len : 0 + Ω_raw.length ≤ Ω_raw.length := by wr_omega
  sep_apply (show Assn.free pOmMask n = Assn.list pOmMask (List.replicate n 0) from rfl)
  have hrepLen : (List.replicate n 0).length = n := List.length_replicate
  sep_step from ((Ω_raw, 0, Ω_raw.length, List.replicate n 0, 1) : List ℕ × ℕ × ℕ × List ℕ × ℕ)
  have homMask_eq : lcSetFold ((Ω_raw.drop 0).take Ω_raw.length) 1 (List.replicate n 0) =
      rc.omMask := by
    simp only [List.drop_zero, List.take_length]; rw [lcSetFold_markListMask, ← hrc_om]
  rw [homMask_eq]
  -- Call 2: lhRunCropScanRays for 4 * idx.r radial paths
  have hBaseLe : 9 + 2 * idx.s + 4 * idx.r ≤ ls.length := by have := hf.h4r_le_K; wr_omega
  have hRayPart : ∀ k (hk : k < 4 * idx.r),
      ls.getD (9 + 2 * idx.s + k) [] = (idx.P ⟨k, lt_of_lt_of_le hk hf.h4r_le_K⟩).verts := fun k hk =>
    cylParts_getD_rayVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨k, lt_of_lt_of_le hk hf.h4r_le_K⟩
  have hOmMaskL : rc.omMask.length = n := by rw [hrc_om]; exact markListMask_length n Ω_raw
  have hSR_vlt : ∀ k < 4 * idx.r, ∀ v ∈ ls.getD (9 + 2 * idx.s + k) [],
      v < rc.omMask.length := fun k hk v hv => by
    rw [hRayPart k hk] at hv; rw [hOmMaskL]; exact hf.hRays_lt _ v hv
  have hSR_blt : ∀ k < 4 * idx.r,
      lastIdxInMask rc.omMask (ls.getD (9 + 2 * idx.s + k) []) <
        (ls.getD (9 + 2 * idx.s + k) []).length := fun k hk => by
    rw [hRayPart k hk, hrc_om]
    have hb := hB0_lt k hk
    have hget : ((List.range (4 * idx.r)).map fun j =>
        lastIdxInMask (markListMask n Ω_raw) (lhRay idx j).verts).getD k 0 =
        lastIdxInMask (markListMask n Ω_raw) (idx.P ⟨k, lt_of_lt_of_le hk hf.h4r_le_K⟩).verts := by
      rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
      simp [lhRay, lt_of_lt_of_le hk hf.h4r_le_K]
    rwa [hget] at hb
  have hCylFit : pCyl + (encParts ls).length < 2 ^ w := hpCyl
  have hMaskFit : pOmMask + rc.omMask.length < 2 ^ w := by wr_omega
  sep_step from (⟨ls, 9 + 2 * idx.s, 4 * idx.r, rc.omMask⟩ : LhRunScanRaysIn)
  let pts := (List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0
  have hb0_eq : ((List.range (4 * idx.r)).map fun k =>
      lastIdxInMask rc.omMask (ls.getD (9 + 2 * idx.s + k) [])) = rc.b0 := by
    rw [hrc_b0, hrc_om]
    apply List.map_congr_left; intro k hk
    rw [List.mem_range] at hk
    rw [hRayPart k hk]; simp [lhRay, lt_of_lt_of_le hk hf.h4r_le_K]
  have hpts_eq : ((List.range (4 * idx.r)).map fun k =>
      (ls.getD (9 + 2 * idx.s + k) []).getD (rc.b0.getD k 0) 0) = pts := by
    apply List.map_congr_left; intro k hk
    rw [List.mem_range] at hk
    rw [hRayPart k hk]; simp [lhRay, lt_of_lt_of_le hk hf.h4r_le_K]
  rw [hb0_eq, hpts_eq]
  -- Read pt0, ptA, ptB from pPts
  have hptsL : pts.length = 4 * idx.r := by simp [pts]
  have hr2 := hf.hr2
  sep_step
  sep_step; try subst ptA
  sep_step; try subst ptB
  have hpt0_eq : pts[0]'(by wr_omega) = (lhRay idx 0).verts.getD (rc.b0.getD 0 0) 0 := by simp [pts]
  have hptA_eq : pts[idx.r - 1]'(by wr_omega) = (lhRay idx (idx.r - 1)).verts.getD (rc.b0.getD (idx.r - 1) 0) 0 := by
    simp [pts]
  have hptB_eq : pts[idx.r]'(by wr_omega) = (lhRay idx idx.r).verts.getD (rc.b0.getD idx.r 0) 0 := by
    simp [pts]
  rw [hpt0_eq, hptA_eq, hptB_eq]
  -- Call 3: lcOrientAlign
  have hsideInL : rc.sideIn_g.length = FT := by rw [hrc_sideIn]; simp [lcSideMaskDet, FT]
  have hFTle : FT ≤ FT := le_rfl
  sep_step from (⟨idx.T.map, FT, F_g, Ω_raw, rc.sideIn_g,
    (lhRay idx 0).verts.getD (rc.b0.getD 0 0) 0,
    (lhRay idx (idx.r - 1)).verts.getD (rc.b0.getD (idx.r - 1) 0) 0,
    (lhRay idx idx.r).verts.getD (rc.b0.getD idx.r 0) 0⟩ : OrientAlignInput)
  -- Convert scratch lists to Assn.block and match rc.Γ_gFlags, rc.Ω_g
  have hRotL : (Ω_raw.rotate (Ω_raw.idxOf ((lhRay idx 0).verts.getD (rc.b0.getD 0 0) 0))).length =
      F_g.length := by simp [Ω_raw]
  have hDirL : ((lcOrientDir idx.T.map F_g Ω_raw
      ((lhRay idx 0).verts.getD (rc.b0.getD 0 0) 0)
      ((lhRay idx (idx.r - 1)).verts.getD (rc.b0.getD (idx.r - 1) 0) 0)
      ((lhRay idx idx.r).verts.getD (rc.b0.getD idx.r 0) 0)).map Fin.val).length = F_g.length := by
    unfold lcOrientDir; split_ifs <;> simp [Map.reverseCycle]
  sep_apply (Assn.list_le_block hRotL)
  sep_apply (Assn.list_le_block hDirL)
  have hΓ_rc : (alignCycleBySideDet idx.T.map.toMap
      (lcOrientDir idx.T.map F_g Ω_raw
        ((lhRay idx 0).verts.getD (rc.b0.getD 0 0) 0)
        ((lhRay idx (idx.r - 1)).verts.getD (rc.b0.getD (idx.r - 1) 0) 0)
        ((lhRay idx idx.r).verts.getD (rc.b0.getD idx.r 0) 0))
      rc.sideIn_g).map Fin.val = rc.Γ_gFlags := by
    rw [hrc_sideIn, hrc_b0, ← hrc_Γ]
  have hΩ_rc : (alignCycleBySideDet idx.T.map.toMap
      (lcOrientDir idx.T.map F_g Ω_raw
        ((lhRay idx 0).verts.getD (rc.b0.getD 0 0) 0)
        ((lhRay idx (idx.r - 1)).verts.getD (rc.b0.getD (idx.r - 1) 0) 0)
        ((lhRay idx idx.r).verts.getD (rc.b0.getD idx.r 0) 0))
      rc.sideIn_g).map (fun z => idx.T.map.labN z.1 - 1) = rc.Ω_g := by
    rw [hrc_sideIn, hrc_b0, ← hrc_Ω]
  rw [hΩ_rc, hΓ_rc]
  -- Cost monotonicity
  have hSR_sum : lhRunScanRaysLenSum ls (9 + 2 * idx.s) (4 * idx.r) ≤ idx.cylEnc.length := by
    have hsumAll := lhRun_cyl_sum_rays_le idx.T idx.hR idx.arcChoice idx.hN idx.P
    refine le_trans ?_ hsumAll
    unfold lhRunScanRaysLenSum
    have hsub : ((List.range (4 * idx.r)).map fun k => (ls.getD (9 + 2 * idx.s + k) []).length).sum =
        ((List.range (4 * idx.r)).map fun k => if h : k < idx.K then (idx.P ⟨k, h⟩).verts.length else 0).sum := by
      congr 1; apply List.map_congr_left; intro k hk
      rw [List.mem_range] at hk
      have hkK : k < idx.K := lt_of_lt_of_le hk hf.h4r_le_K
      rw [hRayPart k hk, dite_eq_left hkK]
    rw [hsub]
    have htake : List.range (4 * idx.r) = (List.range idx.K).take (4 * idx.r) := by
      apply List.ext_getElem (by simp [hf.h4r_le_K]); intro i hi _; simp
    rw [htake, List.map_take]
    have happ := List.take_append_drop (4 * idx.r)
      ((List.range idx.K).map fun k => if h : k < idx.K then (idx.P ⟨k, h⟩).verts.length else 0)
    have hsum := congrArg List.sum happ
    rw [List.sum_append] at hsum; wr_omega
  have h4r_le_cyl : 4 * idx.r ≤ idx.cylEnc.length := by
    have hK := hf.h4r_le_K
    have hl : ls.length ≤ idx.cylEnc.length := by rw [hcyl_eq, encParts_length]; wr_omega
    wr_omega
  have hFg_le' : F_g.length ≤ (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩).verts.length := hFg_le
  have hCostOA : lcOrientAlignCost Ω_raw.length F_g.length ≤
      lcOrientAlignCost (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩).verts.length
        (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩).verts.length := by
    dsimp only [lcOrientAlignCost]; wr_omega
  have hCostSR : lhRunCropScanRaysCost ⟨ls, 9 + 2 * idx.s, 4 * idx.r, (letterHandleCropDet idx).ring.omMask⟩ ≤
      260 * idx.cylEnc.length + 120 * idx.cylEnc.length + 60 := by
    dsimp only [lhRunCropScanRaysCost]; wr_omega
  have hpts_def : pts = (List.range (4 * idx.r)).map fun k =>
      (lhRay idx k).verts.getD ((letterHandleCropDet idx).ring.b0.getD k 0) 0 := by
    dsimp only [pts]; rw [hrc_def]
  rw [hpts_def, ← hrc_def]
  sep_step

end MinorDecomp
