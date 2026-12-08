/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropRing2
public import MinorDecomp.Nest.BandAlgoLayersMain
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Cycle Part 3: Inner Vertex/Edge Masks and `mCI0Old` (`BandAlgoLetterHandleRunCropRing3`)

Implements and verifies `lhRunCropMasks` (call 6 of Stage (a)):
- writes `vMask_g` via `lcInnerVertMask` (with `Cv = []`),
- writes `eMask_g` via `"bl.markSideCells"`,
- traces `C_{c+1}` (`"bl.traceCycle"`), runs `"bc.peelMapScan"` + `lcFlagLabels` +
  `lcInnerVertMask` to write `mCI0Old`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Build `vMask_g` (`lcInnerVertMask` with `Cv = []`), `eMask_g` (`layerMarkSideCells`),
and `mCI0Old` (trace `C_{c+1}`, scan `sideInR0`, read `Ω_r0`, call `lcInnerVertMask`). -/
wram_def lhRunCropMasks
    (innerVertMask markSideCells traceCycle peelScan flagLabels : ℕ)
    (nc, n, m, FT, centerFlag, gLen, pCr0V, pCr0E, lenCr0,
     pT0, pT1, pT2, pLbt, pIsNode, pEdgeCell, pChordTab,
     pVF, pVO, pEF, pEO, pShrunk, pSideIn, pOnC1, pOmG,
     pVMask, pEMask, pTmpR0, pGamR0, pOnC2, pTank2, pCycA2, pOmR0, pMCI0Old) {
  r1 := innerVertMask(pVF, pVO, nc, pShrunk, pLbt, FT, pSideIn, pOnC1, pOmG, gLen, 0, 0, pVMask, n)
  r2 := markSideCells(pEF, pEO, nc, pSideIn, pShrunk, pEMask, m)
  r0Len := traceCycle(pCr0V, pCr0E, lenCr0, pIsNode, pEdgeCell, pChordTab, pTmpR0, pGamR0)
  r3 := peelScan(pT0, pT1, pT2, FT, pGamR0, r0Len, centerFlag, pOnC2, pTank2, pCycA2)
  r4 := flagLabels(pLbt, pCycA2, r0Len, pOmR0)
  r5 := innerVertMask(pVF, pVO, nc, pShrunk, pLbt, FT, pTank2, pOnC2, pOmR0, r0Len, pCr0V, lenCr0, pMCI0Old, n)
  return 0
}

/-- Cost of `lhRunCropMasks`: linear in `T.map.F`, `R.encode.length`, `R.cells.length`,
`lenCg`, and `lenCr0`. -/
def lhRunCropMasksCost (FT rLen nc lenCg lenCr0 : ℕ) : ℕ :=
  (55 * lenCg + 120 * FT + 70 * rLen + 120 * nc + 200) +
  (70 * rLen + 120 * nc + 50) +
  (320 * lenCr0 + 80) + peelMapScanCost FT lenCr0 + 2 * FT +
  lcFlagLabelsCost lenCr0 +
  (55 * lenCr0 + 55 * lenCr0 + 120 * FT + 70 * rLen + 120 * nc + 200) + 200

/-- Specification of `lhRunCropMasks`. -/
noncomputable def lhRunCropMasksSpec (w : ℕ) : Spec LhRunCropTraceGIn where
  pre := fun x args =>
    let idx := x.idx
    let hf := x.facts
    let rc := (letterHandleCropDet idx).ring
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let g := idx.c + Wall.lemma106L idx.p + 1
    let r0 := idx.c + 1
    let Cr0 := idx.C ⟨r0, hf.hr0_lt⟩
    let lenCr0 := Cr0.verts.length
    let FT := idx.T.map.F
    let nc := idx.R.cells.length
    let n := idx.S.graph.n
    let m := idx.S.graph.m
    let cTab := lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
    let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨g, hf.hg_lt⟩) (idx.hN.avoids_center ⟨g, hf.hg_lt⟩)
    let shrunk := List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1
    let vs := idx.R.cells.map Cell.verts
    let es := idx.R.cells.map Cell.edges
    ⨆ (pCr0V : ℕ) (pCr0E : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLbt : ℕ)
      (pIsNode : ℕ) (pEdgeCell : ℕ) (pChordTab : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pShrunk : ℕ)
      (pSideIn : ℕ) (pOnC1 : ℕ) (pOmG : ℕ)
      (pVMask : ℕ) (pEMask : ℕ) (pTmpR0 : ℕ) (pGamR0 : ℕ)
      (pOnC2 : ℕ) (pTank2 : ℕ) (pCycA2 : ℕ) (pOmR0 : ℕ) (pMCI0Old : ℕ),
      ⌜args = [nc, n, m, FT, idx.T.centerFlag.1, F_g.length, pCr0V, pCr0E, lenCr0,
               pT0, pT1, pT2, pLbt, pIsNode, pEdgeCell, pChordTab,
               pVF, pVO, pEF, pEO, pShrunk, pSideIn, pOnC1, pOmG,
               pVMask, pEMask, pTmpR0, pGamR0, pOnC2, pTank2, pCycA2, pOmR0, pMCI0Old] ∧
        pCr0V + lenCr0 < 2 ^ w ∧ pCr0E + lenCr0 < 2 ^ w ∧
        pT0 + FT < 2 ^ w ∧ pT1 + FT < 2 ^ w ∧ pT2 + FT < 2 ^ w ∧ pLbt + FT < 2 ^ w ∧
        pIsNode + n < 2 ^ w ∧ pEdgeCell + m < 2 ^ w ∧ pChordTab + 10 * nc < 2 ^ w ∧
        pVF + vs.flatten.length < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧
        pEF + es.flatten.length < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        pShrunk + nc < 2 ^ w ∧ pSideIn + FT < 2 ^ w ∧ pOnC1 + FT < 2 ^ w ∧
        pOmG + F_g.length < 2 ^ w ∧
        pVMask + n < 2 ^ w ∧ pEMask + m < 2 ^ w ∧
        pTmpR0 + lenCr0 < 2 ^ w ∧ pGamR0 + lenCr0 < 2 ^ w ∧
        pOnC2 + FT < 2 ^ w ∧ pTank2 + FT + FT < 2 ^ w ∧
        pCycA2 + lenCr0 < 2 ^ w ∧ pOmR0 + lenCr0 < 2 ^ w ∧ pMCI0Old + n < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.list pCr0V Cr0.verts * Assn.list pCr0E Cr0.edges *
      Assn.list pT0 (mapT0Table idx.T.map.toMap) * Assn.list pT1 (mapT1Table idx.T.map.toMap) *
      Assn.list pT2 (mapT2Table idx.T.map.toMap) * Assn.list pLbt (tab FT idx.T.map.labN) *
      Assn.list pIsNode (lcNodeMaskDet idx.T.map n) *
      Assn.list pEdgeCell (lcEdgeCellTabDet idx.R.cells m) *
      Assn.list pChordTab cTab *
      Assn.list pVF vs.flatten * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF es.flatten * Assn.list pEO (csrListOffs es) *
      Assn.list pShrunk shrunk * Assn.list pSideIn rc.sideIn_g *
      Assn.list pOnC1 (cycleMarkArray idx.T.map.toMap F_g) * Assn.list pOmG rc.Ω_g *
      Assn.free pVMask n * Assn.free pEMask m *
      Assn.free pTmpR0 lenCr0 * Assn.free pGamR0 lenCr0 *
      Assn.free pOnC2 FT * Assn.free pTank2 (FT + FT) *
      Assn.free pCycA2 lenCr0 * Assn.free pOmR0 lenCr0 * Assn.free pMCI0Old n
  post := fun x args ret =>
    let idx := x.idx
    let hf := x.facts
    let rc := (letterHandleCropDet idx).ring
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let g := idx.c + Wall.lemma106L idx.p + 1
    let r0 := idx.c + 1
    let Cr0 := idx.C ⟨r0, hf.hr0_lt⟩
    let lenCr0 := Cr0.verts.length
    let FT := idx.T.map.F
    let nc := idx.R.cells.length
    let n := idx.S.graph.n
    let m := idx.S.graph.m
    let cTab := lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
    let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨g, hf.hg_lt⟩) (idx.hN.avoids_center ⟨g, hf.hg_lt⟩)
    let shrunk := List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1
    let vs := idx.R.cells.map Cell.verts
    let es := idx.R.cells.map Cell.edges
    ⨆ (pCr0V : ℕ) (pCr0E : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLbt : ℕ)
      (pIsNode : ℕ) (pEdgeCell : ℕ) (pChordTab : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pShrunk : ℕ)
      (pSideIn : ℕ) (pOnC1 : ℕ) (pOmG : ℕ)
      (pVMask : ℕ) (pEMask : ℕ) (pTmpR0 : ℕ) (pGamR0 : ℕ)
      (pOnC2 : ℕ) (pTank2 : ℕ) (pCycA2 : ℕ) (pOmR0 : ℕ) (pMCI0Old : ℕ),
      ⌜args = [nc, n, m, FT, idx.T.centerFlag.1, F_g.length, pCr0V, pCr0E, lenCr0,
               pT0, pT1, pT2, pLbt, pIsNode, pEdgeCell, pChordTab,
               pVF, pVO, pEF, pEO, pShrunk, pSideIn, pOnC1, pOmG,
               pVMask, pEMask, pTmpR0, pGamR0, pOnC2, pTank2, pCycA2, pOmR0, pMCI0Old] ∧
        ret = 0⌝ *
      Assn.list pCr0V Cr0.verts * Assn.list pCr0E Cr0.edges *
      Assn.list pT0 (mapT0Table idx.T.map.toMap) * Assn.list pT1 (mapT1Table idx.T.map.toMap) *
      Assn.list pT2 (mapT2Table idx.T.map.toMap) * Assn.list pLbt (tab FT idx.T.map.labN) *
      Assn.list pIsNode (lcNodeMaskDet idx.T.map n) *
      Assn.list pEdgeCell (lcEdgeCellTabDet idx.R.cells m) *
      Assn.list pChordTab cTab *
      Assn.list pVF vs.flatten * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF es.flatten * Assn.list pEO (csrListOffs es) *
      Assn.list pShrunk shrunk * Assn.list pSideIn rc.sideIn_g *
      Assn.list pOnC1 (cycleMarkArray idx.T.map.toMap F_g) * Assn.list pOmG rc.Ω_g *
      Assn.list pVMask rc.vMask_g * Assn.list pEMask rc.eMask_g *
      Assn.block pTmpR0 lenCr0 * Assn.block pGamR0 lenCr0 *
      Assn.block pOnC2 FT * Assn.block pTank2 (FT + FT) *
      Assn.block pCycA2 lenCr0 * Assn.block pOmR0 lenCr0 * Assn.list pMCI0Old rc.mCI0Old

end

private lemma list_pad_le_block_of3 (p len k : ℕ) (xs : List ℕ) (hl : xs.length = k)
    (hk : k ≤ len) :
    Assn.list p xs * Assn.free (p + k) (len - k) ≤ Assn.block p len := by
  subst hl
  calc Assn.list p xs * Assn.free (p + xs.length) (len - xs.length)
      ≤ Assn.block p xs.length * Assn.block (p + xs.length) (len - xs.length) :=
        mul_le_mul' (Assn.list_le_block rfl) (Assn.free_le_block _ _)
    _ = Assn.block p len := by
        rw [← Assn.block_add, Nat.add_sub_cancel' hk]

set_option maxHeartbeats 1200000 in
public theorem lhRunCropMasks_meets {w : ℕ} {p : Program}
    {fn innerVertMask markSideCells traceCycle peelScan flagLabels : ℕ}
    (hp : p.procs[fn]? = some (lhRunCropMasks innerVertMask markSideCells traceCycle peelScan flagLabels))
    (hIV : Meets w p innerVertMask ((lcInnerVertMaskSpec w).withCost fun x _ => lcInnerVertMaskCost x))
    (hMS : Meets w p markSideCells ((layerMarkSideCellsSpec w).withCost fun x _ =>
      70 * x.1.flatten.length + 120 * x.1.length + 50))
    (hTC : Meets w p traceCycle ((layerTraceCycleSpec w).withCost fun x _ => 320 * x.D.verts.length + 80))
    (hPS : Meets w p peelScan ((peelMapScanSpec w).withCost fun s _ => peelMapScanCost s.M.F s.C.length))
    (hFL : Meets w p flagLabels ((lcFlagLabelsSpec w).withCost fun x _ => lcFlagLabelsCost x.2.2.length)) :
    Meets w p fn ((lhRunCropMasksSpec w).withCost fun x _ =>
      lhRunCropMasksCost x.idx.T.map.F x.idx.R.encode.length x.idx.R.cells.length
        (x.idx.C ⟨x.idx.c + Wall.lemma106L x.idx.p + 1, x.facts.hg_lt⟩).verts.length
        (x.idx.C ⟨x.idx.c + 1, x.facts.hr0_lt⟩).verts.length) := by
  sep_enter x with hpCr0V hpCr0E hp0 hp1 hp2 hpLbt hpIN hpEC hpCh hpVF hpVO hpEF hpEO hpShr
    hpSideIn hpOnC1 hpOmG hpVM hpEM hpTmpR0 hpGamR0 hpOnC2 hpTank2 hpCycA2 hpOmR0 hpMCI hw10
  rcases x with ⟨idx, hf⟩
  dsimp only at *
  dsimp only [lhRunCropMasksCost]
  have hrc_Ω := hf.hCrop.2.2.2.2.2.1
  have hrc_sideIn := hf.hCrop.2.2.2.2.2.2.2.1
  have hrc_vMask := hf.hCrop.2.2.2.2.2.2.2.2.2.1
  have hrc_eMask := hf.hCrop.2.2.2.2.2.2.2.2.2.2.1
  have hrc_mCI0Old := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.1
  have hM_val := hf.hM_val
  have hM_chi := hf.hM_chi
  generalize hrc_def : (letterHandleCropDet idx).ring = rc at *
  wr_set ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P with hls_def
  let g_fin : Fin idx.s := ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩
  let r0_fin : Fin idx.s := ⟨idx.c + 1, hf.hr0_lt⟩
  let Cr0 := idx.C r0_fin
  let lenCr0 := Cr0.verts.length
  let FT := idx.T.map.F
  let nc := idx.R.cells.length
  let n := idx.S.graph.n
  let m := idx.S.graph.m
  let cTab := lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
  let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  let F_r0 := idx.T.fullTrace idx.hR (idx.hN.grounded r0_fin) (idx.hN.avoids_center r0_fin)
  let shrunk := List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1
  obtain ⟨_, hVfl, hEfl, _, _, _⟩ := lhRun_cells_flat_le_rend idx.R
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hShrL : shrunk.length = nc := by simp [shrunk]
  have hShr_lt : ∀ u ∈ shrunk, u < idx.T.map.F := hf.hShrunk_lt
  have hSideInL : rc.sideIn_g.length = FT := by rw [hrc_sideIn]; simp [lcSideMaskDet, FT]
  have hOnC1L : (cycleMarkArray idx.T.map.toMap F_g).length = FT := by simp [cycleMarkArray, FT]
  have hOmGL : rc.Ω_g.length = F_g.length := by
    rw [hrc_Ω, List.length_map]; unfold alignCycleBySideDet lcOrientDir; split_ifs <;> simp [Map.reverseCycle, F_g]
  have hOmGL' : (idx.T.fullTrace idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)).length =
      rc.Ω_g.length := hOmGL.symm
  have hFg_le : F_g.length ≤ (idx.C g_fin).verts.length := by
    have h1 := congrArg List.length
      (lhRun_traceCycle_cyl_eq idx.T idx.hR hf.hCyl idx.arcChoice idx.hN idx.P g_fin)
    simp only [traceCycleDet, List.length_map, List.length_range] at h1
    change _ = F_g.length at h1
    have h2 : (traceCycleNodeIdxs (idx.C g_fin)
        (fun v => decide ((lcNodeMaskDet idx.T.map idx.S.graph.n).getD v 0 ≠ 0))).length ≤
        (idx.C g_fin).verts.length := by
      unfold traceCycleNodeIdxs; exact le_trans (List.length_filter_le _ _) (by simp)
    wr_omega
  -- Call 1: lcInnerVertMask for vMask_g (with Cv = [])
  have hp0_0 : 0 + 0 < 2 ^ w := by wr_omega
  have hpOmG_rc : pOmG + rc.Ω_g.length < 2 ^ w := by rw [hOmGL]; exact hpOmG
  sep_apply (show Assn.free pVMask n = Assn.free pVMask n * Assn.list 0 [] by simp [Assn.list])
  sep_step from (⟨idx.T.map, idx.R.cells, shrunk, rc.sideIn_g, cycleMarkArray idx.T.map.toMap F_g,
    rc.Ω_g, [], n⟩ : InnerVertMaskInput)
  sep_apply (show Assn.list 0 [] = (1 : Assn) by simp [Assn.list])
  have hvMask_eq : closedInnerVertMask n
      (innerSideVertMask n idx.R.cells shrunk (lcLabCodes idx.T.map) rc.Ω_g rc.sideIn_g) [] =
      rc.vMask_g := by
    rw [closedInnerVertMask_nil, hrc_sideIn, ← hrc_vMask]
  rw [hvMask_eq]
  -- Call 2: layerMarkSideCells for eMask_g
  sep_apply (show Assn.free pEMask m = Assn.list pEMask (List.replicate m 0) from rfl)
  have hShr_lt_side : ∀ u ∈ shrunk, u < rc.sideIn_g.length := fun u hu => by
    rw [hSideInL]; exact hf.hShrunk_lt u hu
  have hRepML : (List.replicate m 0).length = m := List.length_replicate
  have hEsL : (idx.R.cells.map Cell.edges).length = nc := List.length_map ..
  sep_step from ((idx.R.cells.map Cell.edges, rc.sideIn_g, shrunk, List.replicate m 0) :
    List (List ℕ) × List ℕ × List ℕ × List ℕ)
  have heMask_eq : markSideCellsFold (idx.R.cells.map Cell.edges) rc.sideIn_g shrunk
      (idx.R.cells.map Cell.edges).length (List.replicate m 0) = rc.eMask_g := by
    rw [hEsL, markSideCellsFold_innerSideEdgeMask m idx.R.cells shrunk rc.sideIn_g, hrc_sideIn, ← hrc_eMask]
  rw [heMask_eq]
  -- Call 3: layerTraceCycle on Cr0
  have hFr0_eq : traceCycleDet Cr0
      (fun v => decide ((lcNodeMaskDet idx.T.map n).getD v 0 ≠ 0))
      (fun e => (lcEdgeCellTabDet idx.R.cells m).getD e 0)
      (chordLookup10 cTab) = F_r0.map Fin.val :=
    lhRun_traceCycle_cyl_eq idx.T idx.hR hf.hCyl idx.arcChoice idx.hN idx.P r0_fin
  have hFr0_nodes_le : (traceCycleNodeIdxs Cr0
      (fun v => decide ((lcNodeMaskDet idx.T.map n).getD v 0 ≠ 0))).length ≤ lenCr0 := by
    unfold traceCycleNodeIdxs; exact le_trans (List.length_filter_le _ _) (by simp [lenCr0])
  have hFr0_le : F_r0.length ≤ lenCr0 := by
    have h1 := congrArg List.length hFr0_eq
    simp only [traceCycleDet, List.length_map, List.length_range] at h1
    wr_omega
  have hIN_len : (lcNodeMaskDet idx.T.map n).length = n := lhRun_nodeMask_length idx.T.map n
  have hEC_len : (lcEdgeCellTabDet idx.R.cells m).length = m := lhRun_edgeCellTab_length idx.R.cells m
  have hCh_len : cTab.length = 10 * nc := by simp [cTab, lcChordTabDet, nc]
  have hCr0_vlt : ∀ v ∈ Cr0.verts, v < (lcNodeMaskDet idx.T.map n).length := fun v hv => by
    rw [hIN_len]; exact hf.hCr0_verts_lt v hv
  have hCr0_elt : ∀ e ∈ Cr0.edges, e < (lcEdgeCellTabDet idx.R.cells m).length ∧
      10 * (lcEdgeCellTabDet idx.R.cells m).getD e 0 + 10 ≤ cTab.length := fun e he => by
    rw [hEC_len, hCh_len]
    exact ⟨hf.hCr0_edges_lt e he, by have := lhRun_edgeCellTab_lt idx.R.cells m e hf.hR_pos; wr_omega⟩
  have hCr0_EL : Cr0.edges.length = lenCr0 := hf.hCr0_edges
  have hpCr0E' : pCr0E + Cr0.edges.length < 2 ^ w := by rw [hCr0_EL]; exact hpCr0E
  have hIN_fit : pIsNode + (lcNodeMaskDet idx.T.map n).length < 2 ^ w := by wr_omega
  have hEC_fit : pEdgeCell + (lcEdgeCellTabDet idx.R.cells m).length < 2 ^ w := by wr_omega
  have hCh_fit : pChordTab + cTab.length < 2 ^ w := by wr_omega
  sep_step from (⟨Cr0, lcNodeMaskDet idx.T.map n, lcEdgeCellTabDet idx.R.cells m, cTab⟩ : TraceCycleInput)
  have hr0Len_eq : r0Len = F_r0.length := by
    have h1 := congrArg List.length hFr0_eq
    simp only [traceCycleDet, List.length_map, List.length_range] at h1
    wr_omega
  rw [hr0Len_eq] at *
  rw [hFr0_eq]
  -- Split pGamR0, pCycA2, pOmR0 at F_r0.length
  have hspGamR0 : Assn.list pGamR0 (F_r0.map Fin.val ++ List.replicate (lenCr0 - (F_r0.map Fin.val).length) 0) =
      Assn.list pGamR0 (F_r0.map Fin.val) * Assn.free (pGamR0 + F_r0.length) (lenCr0 - F_r0.length) := by
    have h := lhRun_list_pad_split pGamR0 (F_r0.map Fin.val) (lenCr0 - (F_r0.map Fin.val).length)
    simpa only [List.length_map] using h
  sep_apply hspGamR0
  sep_apply (lhRun_free_split pCycA2 F_r0.length lenCr0 hFr0_le)
  sep_apply (lhRun_free_split pOmR0 F_r0.length lenCr0 hFr0_le)
  -- Call 4: peelMapScan on F_r0
  have hCostIV1 : lcInnerVertMaskCost ⟨idx.T.map, idx.R.cells, shrunk, rc.sideIn_g,
      cycleMarkArray idx.T.map.toMap F_g, rc.Ω_g, [], n⟩ ≤
      55 * (idx.C g_fin).verts.length + 120 * FT + 70 * idx.R.encode.length + 120 * nc + 200 := by
    dsimp only [lcInnerVertMaskCost]; wr_omega
  have hTank2Free : Assn.free pTank2 (FT + FT) =
      Assn.tank pTank2 (FT + FT + 0) * $ (-((FT + FT : ℕ) : ℤ)) := by
    simp only [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one]
  have hFr0_le' : F_r0.length ≤ (idx.C ⟨idx.c + 1, hf.hr0_lt⟩).verts.length := hFr0_le
  have hpGamR0_f : pGamR0 + F_r0.length < 2 ^ w := by wr_omega
  have hpCycA2_f : pCycA2 + F_r0.length < 2 ^ w := by wr_omega
  have hpOmR0_f : pOmR0 + F_r0.length < 2 ^ w := by wr_omega
  have hFr0_cyc : idx.T.map.toMap.IsCycle F_r0 :=
    idx.T.fullTrace_isCycle idx.hR (idx.hN.grounded r0_fin) (idx.hN.avoids_center r0_fin)
  sep_apply hTank2Free
  sep_step from (⟨idx.T.map, F_r0, idx.T.centerFlag, 0⟩ : PeelMapInput)
  have hsideR0_eq : side = lcSideMaskDet idx.T.map.toMap F_r0 idx.T.centerFlag :=
    lcSideMaskDet_of_scan (by assumption) (by assumption) (by assumption)
  have hΓr0_eq : idx.T.map.toMap.alignCycleToSide F_r0 idx.T.centerFlag =
      alignCycleBySideDet idx.T.map.toMap F_r0 (lcSideMaskDet idx.T.map.toMap F_r0 idx.T.centerFlag) := by
    rw [← hsideR0_eq, ← alignCycleBySide_eq_det, alignCycleBySide_eq F_r0 idx.T.centerFlag side (by assumption)]
  rw [hsideR0_eq]
  -- Call 5: lcFlagLabels on alignCycleToSide F_r0 centerFlag
  let Γ_r0 := idx.T.map.toMap.alignCycleToSide F_r0 idx.T.centerFlag
  have hΓr0L : Γ_r0.length = F_r0.length := by simp [Γ_r0, Map.alignCycleToSide]
  have hFTle : FT ≤ FT := le_rfl
  sep_step from (⟨idx.T.map, FT, Γ_r0⟩ : Σ M : NodeMap, ℕ × List (Fin M.F))
  -- Call 6: lcInnerVertMask for mCI0Old
  have hSideR0L : (lcSideMaskDet idx.T.map.toMap F_r0 idx.T.centerFlag).length = FT := by
    simp [lcSideMaskDet, FT]
  have hOnC2L : (cycleMarkArray idx.T.map.toMap F_r0).length = FT := by simp [cycleMarkArray, FT]
  have hpTank2_1 : pTank2 + FT < 2 ^ w := by wr_omega
  sep_step from (⟨idx.T.map, idx.R.cells, shrunk,
    lcSideMaskDet idx.T.map.toMap F_r0 idx.T.centerFlag,
    cycleMarkArray idx.T.map.toMap F_r0,
    Γ_r0.map (fun z => idx.T.map.labN z.1 - 1), Cr0.verts, n⟩ : InnerVertMaskInput)
  have hmCI_eq : closedInnerVertMask n
      (innerSideVertMask n idx.R.cells shrunk (lcLabCodes idx.T.map)
        (Γ_r0.map fun z => idx.T.map.labN z.1 - 1)
        (lcSideMaskDet idx.T.map.toMap F_r0 idx.T.centerFlag))
      Cr0.verts = rc.mCI0Old := by
    dsimp only [Γ_r0]; rw [hΓr0_eq, ← hrc_mCI0Old]
  rw [hmCI_eq]
  -- Convert scratch lists into Assn.block
  have htmpR0L : (traceCycleNodeIdxs Cr0
      (fun v => decide ((lcNodeMaskDet idx.T.map n).getD v 0 ≠ 0)) ++
      List.replicate (lenCr0 - (traceCycleNodeIdxs Cr0
        (fun v => decide ((lcNodeMaskDet idx.T.map n).getD v 0 ≠ 0))).length) 0).length = lenCr0 := by
    rw [List.length_append, List.length_replicate, Nat.add_sub_cancel' hFr0_nodes_le]
  sep_apply (Assn.list_le_block htmpR0L)
  sep_apply (list_pad_le_block_of3 pGamR0 lenCr0 F_r0.length (F_r0.map Fin.val) (by simp) hFr0_le)
  sep_apply (Assn.list_le_block hOnC2L)
  have hTank2Blk : Assn.list pTank2 (lcSideMaskDet idx.T.map.toMap F_r0 idx.T.centerFlag) *
      Assn.block (pTank2 + FT) FT ≤ Assn.block pTank2 (FT + FT) := by
    calc _ ≤ Assn.block pTank2 FT * Assn.block (pTank2 + FT) FT :=
          mul_le_mul' (Assn.list_le_block hSideR0L) le_rfl
      _ = Assn.block pTank2 (FT + FT) := (Assn.block_add pTank2 FT FT).symm
  sep_apply hTank2Blk
  sep_apply (list_pad_le_block_of3 pCycA2 lenCr0 F_r0.length (Γ_r0.map Fin.val) (by simp [hΓr0L]) hFr0_le)
  sep_apply (list_pad_le_block_of3 pOmR0 lenCr0 F_r0.length
    (Γ_r0.map fun z => idx.T.map.labN z.1 - 1) (by simp [hΓr0L]) hFr0_le)
  have hTank0 : Assn.tank (pTank2 + (FT + FT)) 0 = 1 := by simp [Assn.tank, Assn.free]
  sep_apply hTank0
  -- Cost monotonicity
  have hCr0_eq : Cr0.verts.length = (idx.C ⟨idx.c + 1, hf.hr0_lt⟩).verts.length := rfl
  have hFT_eq : FT = idx.T.map.F := rfl
  have hCostPS : peelMapScanCost idx.T.map.F F_r0.length ≤
      peelMapScanCost idx.T.map.F (idx.C ⟨idx.c + 1, hf.hr0_lt⟩).verts.length := by
    dsimp only [peelMapScanCost, markCycleFlagsCost, alignCycleBySideCost]; wr_omega
  have hCostFL : lcFlagLabelsCost Γ_r0.length ≤
      lcFlagLabelsCost (idx.C ⟨idx.c + 1, hf.hr0_lt⟩).verts.length := by
    dsimp only [lcFlagLabelsCost]; wr_omega
  have hCostIV2 : lcInnerVertMaskCost ⟨idx.T.map, idx.R.cells, shrunk,
      lcSideMaskDet idx.T.map.toMap F_r0 idx.T.centerFlag,
      cycleMarkArray idx.T.map.toMap F_r0,
      Γ_r0.map (fun z => idx.T.map.labN z.1 - 1), Cr0.verts, n⟩ ≤
      55 * (idx.C ⟨idx.c + 1, hf.hr0_lt⟩).verts.length + 55 * (idx.C ⟨idx.c + 1, hf.hr0_lt⟩).verts.length +
      120 * idx.T.map.F + 70 * idx.R.encode.length + 120 * idx.R.cells.length + 200 := by
    dsimp only [lcInnerVertMaskCost]; simp only [List.length_map, hΓr0L]; wr_omega
  dsimp only [FT, nc, g_fin] at hCostIV1
  rw [← hrc_def] at hCostIV1 ⊢
  sep_step

end MinorDecomp
