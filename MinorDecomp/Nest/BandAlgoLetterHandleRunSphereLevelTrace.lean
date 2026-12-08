/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLayersMain
public import MinorDecomp.Nest.BandAlgoLetterCrossDet
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Part 4f: Trace and Side Masks for One Level Cycle (`lhRunSphTraceAndMask`)

Given a sphere map `M`, its cells, node mask, edge-cell table, 10-word chord table, and one level
cycle `D` at `(pDV, pDE)`, invokes `layerTraceCycle` and `layerSideMasks` to write:
- `Γ` into `pOutGam` (returning `Γ.length` and leaving the remaining capacity of `pOutGam` zeroed),
- `insideV`, `insideE`, `coreV`, and `coreE` into `(pOutInV, pOutInE, pOutCoreV, pOutCoreE)`,
while collapsing all scratch memory `(tmpIdxs, onC, scanTank)` into a single `Assn.block`.
Also proves the pure bridge lemmas equating `IsFaceSideArray` to `lcSideMaskDet` and
`cycleMarkArray` to `lcOnCycleMaskDet`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphTraceAndMask`. -/
structure LhRunSphTraceMaskInput where
  M : NodeMap
  fOpen : Fin M.F
  cells : List Cell
  faceAs : List ℕ
  isNodeTab : List ℕ
  edgeCellTab : List ℕ
  chordTab : List ℕ
  D : Cycle
  n : ℕ
  m : ℕ
  capGam : ℕ

/-- The raw traced flag list produced by `layerTraceCycle`. -/
def lhRunSphTraceRaw (x : LhRunSphTraceMaskInput) : List ℕ :=
  traceCycleDet x.D (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
    (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)

/-- Exact scratch words consumed by `lhRunSphTraceAndMask` at `pScratch`. -/
def lhRunSphTraceScratch (lenD F : ℕ) : ℕ :=
  lenD + 3 * F

/-- Linear cost bound for `lhRunSphTraceAndMask`. -/
def lhRunSphTraceMaskCost (x : LhRunSphTraceMaskInput) : ℕ :=
  560 * x.M.F + 550 * x.D.verts.length +
  150 * (x.cells.map Cell.verts).flatten.length +
  150 * (x.cells.map Cell.edges).flatten.length +
  500 * x.cells.length + 1400

/-- Precondition bundle for `lhRunSphTraceAndMask`. -/
structure LhRunSphTraceMaskValid (w : ℕ) (x : LhRunSphTraceMaskInput)
    (pT0 pT1 pT2 pLb pCVFlat pCVOffs pCEFlat pCEOffs pFaceAs
     pIsNode pEdgeCell pChTab pDV pDE pOutGam
     pOutInV pOutInE pOutCoreV pOutCoreE pScratch : ℕ) : Prop where
  hClosed : x.M.toMap.IsClosed
  hEL : x.D.edges.length = x.D.verts.length
  hFA_len : x.faceAs.length = x.cells.length
  hFA_lt : ∀ u ∈ x.faceAs, u < x.M.F
  hDV_lt : ∀ v ∈ x.D.verts, v < x.isNodeTab.length
  hDE_lt : ∀ e ∈ x.D.edges, e < x.edgeCellTab.length ∧
    10 * x.edgeCellTab.getD e 0 + 10 ≤ x.chordTab.length
  hGam_lt : ∀ z ∈ lhRunSphTraceRaw x, z < x.M.F
  hCapGam : x.D.verts.length ≤ x.capGam
  hpT0 : pT0 + x.M.F < 2 ^ w
  hpT1 : pT1 + x.M.F < 2 ^ w
  hpT2 : pT2 + x.M.F < 2 ^ w
  hpLb : pLb + x.M.F < 2 ^ w
  hpCVFlat : pCVFlat + (x.cells.map Cell.verts).flatten.length < 2 ^ w
  hpCVOffs : pCVOffs + x.cells.length + 1 < 2 ^ w
  hpCEFlat : pCEFlat + (x.cells.map Cell.edges).flatten.length < 2 ^ w
  hpCEOffs : pCEOffs + x.cells.length + 1 < 2 ^ w
  hpFaceAs : pFaceAs + x.faceAs.length < 2 ^ w
  hpIsNode : pIsNode + x.isNodeTab.length < 2 ^ w
  hpEdgeCell : pEdgeCell + x.edgeCellTab.length < 2 ^ w
  hpChTab : pChTab + x.chordTab.length < 2 ^ w
  hpDV : pDV + x.D.verts.length < 2 ^ w
  hpDE : pDE + x.D.edges.length < 2 ^ w
  hpOutGam : pOutGam + x.capGam < 2 ^ w
  hpOutInV : pOutInV + x.n < 2 ^ w
  hpOutInE : pOutInE + x.m < 2 ^ w
  hpOutCoreV : pOutCoreV + x.n < 2 ^ w
  hpOutCoreE : pOutCoreE + x.m < 2 ^ w
  hpScratch : pScratch + lhRunSphTraceScratch x.D.verts.length x.M.F < 2 ^ w
  hw10 : 10 < 2 ^ w

/-- Trace cycle `D` in `M` and compute its 4 side/core masks, returning `Γ.length`. -/
wram_def lhRunSphTraceAndMask (traceCycP sideMasksP : ℕ)
    (pT0, pT1, pT2, pLb, F, fOpen,
     pCVFlat, pCVOffs, pCEFlat, pCEOffs, pFaceAs, nCells,
     pIsNode, pEdgeCell, pChTab,
     pDV, pDE, lenD, n, m,
     pOutGam, pOutInV, pOutInE, pOutCoreV, pOutCoreE, pScratch) {
  pTmpIdxs := pScratch
  pOnC := pScratch + lenD
  pScanTank := pOnC + F
  lenG := traceCycP(pDV, pDE, lenD, pIsNode, pEdgeCell, pChTab, pTmpIdxs, pOutGam)
  d := sideMasksP(pT0, pT1, pT2, pLb, F, pOutGam, lenG, fOpen,
    pCVFlat, pCVOffs, pCEFlat, pCEOffs, pFaceAs, nCells,
    pDV, pDE, lenD, n, m, pOnC, pScanTank,
    pOutInV, pOutInE, pOutCoreV, pOutCoreE)
  return lenG
}

/-- Specification of `lhRunSphTraceAndMask`. -/
def lhRunSphTraceAndMaskSpec (w : ℕ) : Spec LhRunSphTraceMaskInput where
  pre := fun x args =>
    let cvL := x.cells.map Cell.verts
    let ceL := x.cells.map Cell.edges
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ)
      (pCVFlat : ℕ) (pCVOffs : ℕ) (pCEFlat : ℕ) (pCEOffs : ℕ) (pFaceAs : ℕ)
      (pIsNode : ℕ) (pEdgeCell : ℕ) (pChTab : ℕ)
      (pDV : ℕ) (pDE : ℕ) (pOutGam : ℕ)
      (pOutInV : ℕ) (pOutInE : ℕ) (pOutCoreV : ℕ) (pOutCoreE : ℕ) (pScratch : ℕ),
      ⌜args = [pT0, pT1, pT2, pLb, x.M.F, x.fOpen.1,
          pCVFlat, pCVOffs, pCEFlat, pCEOffs, pFaceAs, x.cells.length,
          pIsNode, pEdgeCell, pChTab,
          pDV, pDE, x.D.verts.length, x.n, x.m,
          pOutGam, pOutInV, pOutInE, pOutCoreV, pOutCoreE, pScratch] ∧
        LhRunSphTraceMaskValid w x pT0 pT1 pT2 pLb pCVFlat pCVOffs pCEFlat pCEOffs pFaceAs
          pIsNode pEdgeCell pChTab pDV pDE pOutGam pOutInV pOutInE pOutCoreV pOutCoreE pScratch⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLb (tab x.M.F x.M.labN) *
      Assn.list pCVFlat cvL.flatten * Assn.list pCVOffs (csrListOffs cvL) *
      Assn.list pCEFlat ceL.flatten * Assn.list pCEOffs (csrListOffs ceL) *
      Assn.list pFaceAs x.faceAs *
      Assn.list pIsNode x.isNodeTab * Assn.list pEdgeCell x.edgeCellTab *
      Assn.list pChTab x.chordTab *
      Assn.list pDV x.D.verts * Assn.list pDE x.D.edges *
      Assn.free pOutGam x.capGam *
      Assn.free pOutInV x.n * Assn.free pOutInE x.m *
      Assn.free pOutCoreV x.n * Assn.free pOutCoreE x.m *
      Assn.free pScratch (lhRunSphTraceScratch x.D.verts.length x.M.F)
  post := fun x args ret =>
    let cvL := x.cells.map Cell.verts
    let ceL := x.cells.map Cell.edges
    let gam := lhRunSphTraceRaw x
    let Γfin := lcFlagsFin x.M gam
    let side := lcSideMaskDet x.M.toMap Γfin x.fOpen
    let onC := lcOnCycleMaskDet x.M.toMap Γfin
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ)
      (pCVFlat : ℕ) (pCVOffs : ℕ) (pCEFlat : ℕ) (pCEOffs : ℕ) (pFaceAs : ℕ)
      (pIsNode : ℕ) (pEdgeCell : ℕ) (pChTab : ℕ)
      (pDV : ℕ) (pDE : ℕ) (pOutGam : ℕ)
      (pOutInV : ℕ) (pOutInE : ℕ) (pOutCoreV : ℕ) (pOutCoreE : ℕ) (pScratch : ℕ),
      ⌜args = [pT0, pT1, pT2, pLb, x.M.F, x.fOpen.1,
          pCVFlat, pCVOffs, pCEFlat, pCEOffs, pFaceAs, x.cells.length,
          pIsNode, pEdgeCell, pChTab,
          pDV, pDE, x.D.verts.length, x.n, x.m,
          pOutGam, pOutInV, pOutInE, pOutCoreV, pOutCoreE, pScratch] ∧
        ret = gam.length ∧ gam.length ≤ x.D.verts.length⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLb (tab x.M.F x.M.labN) *
      Assn.list pCVFlat cvL.flatten * Assn.list pCVOffs (csrListOffs cvL) *
      Assn.list pCEFlat ceL.flatten * Assn.list pCEOffs (csrListOffs ceL) *
      Assn.list pFaceAs x.faceAs *
      Assn.list pIsNode x.isNodeTab * Assn.list pEdgeCell x.edgeCellTab *
      Assn.list pChTab x.chordTab *
      Assn.list pDV x.D.verts * Assn.list pDE x.D.edges *
      Assn.list pOutGam gam * Assn.free (pOutGam + gam.length) (x.capGam - gam.length) *
      Assn.list pOutInV (bandInsideVertMaskDet x.n x.M side x.cells x.faceAs x.D) *
      Assn.list pOutInE (bandInsideEdgeMaskDet x.m side x.cells x.faceAs x.D) *
      Assn.list pOutCoreV (bandCoreVertMaskDet x.n x.M side onC x.cells x.faceAs) *
      Assn.list pOutCoreE (bandCoreEdgeMaskDet x.m side x.cells x.faceAs) *
      Assn.block pScratch (lhRunSphTraceScratch x.D.verts.length x.M.F)

end

/-! ## Pure Bridge Lemmas (`IsFaceSideArray` → `lcSideMaskDet`, `cycleMarkArray` → `lcOnCycleMaskDet`) -/

/-- For a closed map `M`, `cycleMarkArray M Γ` equals `lcOnCycleMaskDet M Γ`. -/
public lemma lhRun_cycleMarkArray_eq_lcOnCycleMaskDet {M : Map} (hM : M.IsClosed)
    (Γ : List (Fin M.F)) :
    cycleMarkArray M Γ = lcOnCycleMaskDet M Γ := by
  have hsp := cycleMarkArray_spec hM Γ
  apply List.ext_getElem
  · simp [hsp.1, lcOnCycleMaskDet]
  · intro i h1 h2
    have hi : i < M.F := by rw [hsp.1] at h1; exact h1
    have hspec := hsp.2 ⟨i, hi⟩
    have hget : (cycleMarkArray M Γ)[i]'h1 = (cycleMarkArray M Γ).getD i 0 :=
      (List.getD_eq_getElem _ _ h1).symm
    rw [hget]
    simp only [lcOnCycleMaskDet, List.getElem_ofFn]
    by_cases hon : M.OnCycle Γ ⟨i, hi⟩
    · rw [ite_eq_left hon]
      rcases hspec.2 with h0 | h1'
      · exfalso; exact (hspec.1.mpr hon) h0
      · exact h1'
    · rw [ite_eq_right hon]
      by_contra hne
      exact hon (hspec.1.mp hne)

/-- For a closed map `M`, any `side` satisfying `IsFaceSideArray` against `cycleMarkArray M Γ`
equals `lcSideMaskDet M Γ fOpen`. -/
public lemma lhRun_isFaceSideArray_eq_lcSideMaskDet {M : Map} (hM : M.IsClosed)
    (Γ : List (Fin M.F)) (fOpen : Fin M.F) {side : List ℕ}
    (hSide : IsFaceSideArray M.F (mapT0Table M) (mapT1Table M) (mapT2Table M)
      (cycleMarkArray M Γ) fOpen.1 side) :
    side = lcSideMaskDet M Γ fOpen := by
  have hsp := cycleMarkArray_spec hM Γ
  have hiff := isFaceSideArray_iff_sameFaceSide hM Γ fOpen
    (fun z => by
      rw [mapT0Table, List.getD_eq_getElem _ _ (by simp [z.2]), List.getElem_map,
        List.getElem_finRange]; rfl)
    (fun z => by
      rw [mapT1Table, List.getD_eq_getElem _ _ (by simp [z.2]), List.getElem_map,
        List.getElem_finRange]; rfl)
    (fun z => by
      rw [mapT2Table, List.getD_eq_getElem _ _ (by simp [z.2]), List.getElem_map,
        List.getElem_finRange]; rfl)
    (fun z => (hsp.2 z).1) hSide
  apply List.ext_getElem
  · simp [hSide.1, lcSideMaskDet]
  · intro i h1 h2
    have hi : i < M.F := by rw [hSide.1] at h1; exact h1
    have hget : side[i]'h1 = side.getD i 0 := (List.getD_eq_getElem _ _ h1).symm
    rw [hget]
    simp only [lcSideMaskDet, List.getElem_ofFn]
    by_cases hsf : M.SameFaceSide Γ fOpen ⟨i, hi⟩
    · rw [ite_eq_left hsf]; exact (hiff ⟨i, hi⟩).mpr hsf
    · rw [ite_eq_right hsf]
      rcases hSide.2.1 i hi with h0 | h1'
      · exact h0
      · exfalso; exact hsf ((hiff ⟨i, hi⟩).mp h1')

private lemma lhRun_lcFlagsFin_map_val (M : NodeMap) (gam : List ℕ)
    (hlt : ∀ z ∈ gam, z < M.F) :
    (lcFlagsFin M gam).map Fin.val = gam := by
  induction gam with
  | nil => rfl
  | cons a t ih =>
    have ha : a < M.F := hlt a List.mem_cons_self
    simp only [lcFlagsFin, List.filterMap_cons, dite_eq_left ha, List.map_cons]
    congr 1
    exact ih fun z hz => hlt z (List.mem_cons_of_mem a hz)

private lemma lhRun_traceCycleDet_length (D : Cycle) (isNode : ℕ → Bool)
    (edgeCell : ℕ → ℕ) (chord : ℕ → ℕ → ℕ → ℕ) :
    (traceCycleDet D isNode edgeCell chord).length = (traceCycleNodeIdxs D isNode).length := by
  unfold traceCycleDet
  simp only [List.length_map, List.length_range]

set_option maxHeartbeats 1200000 in
/-- Verification of `lhRunSphTraceAndMask`. -/
public theorem lhRunSphTraceAndMask_meets {w : ℕ} {p : Program} {fn traceCycP sideMasksP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphTraceAndMask traceCycP sideMasksP))
    (hTr : Meets w p traceCycP ((layerTraceCycleSpec w).withCost fun x _ =>
      320 * x.D.verts.length + 80))
    (hSm : Meets w p sideMasksP ((layerSideMasksSpec w).withCost fun x _ =>
      layerSideMasksCost x)) :
    Meets w p fn ((lhRunSphTraceAndMaskSpec w).withCost fun x _ => lhRunSphTraceMaskCost x) := by
  sep_enter x with hVal
  obtain ⟨hClosed, hEL, hFA_len, hFA_lt, hDV_lt, hDE_lt, hGam_lt, hCapGam,
    hpT0, hpT1, hpT2, hpLb, hpCVFlat, hpCVOffs, hpCEFlat, hpCEOffs, hpFaceAs,
    hpIsNode, hpEdgeCell, hpChTab, hpDV, hpDE, hpOutGam,
    hpOutInV, hpOutInE, hpOutCoreV, hpOutCoreE, hpScratch, hw10⟩ := hVal
  dsimp only [lhRunSphTraceMaskCost, lhRunSphTraceScratch] at *
  wr_set L := x.D.verts.length
  wr_set F := x.M.F
  have hScrSp : Assn.free pScratch (L + 3 * F) =
      Assn.free pScratch L * Assn.free (pScratch + L) F * Assn.free (pScratch + L + F) (F + F) := by
    rw [show L + 3 * F = L + (F + (F + F)) by wr_omega,
      lhRunSph_free_peel pScratch L, lhRunSph_free_peel (pScratch + L) F, ← mul_assoc]
  have hGamSp : Assn.free pOutGam x.capGam =
      Assn.free pOutGam L * Assn.free (pOutGam + L) (x.capGam - L) := by
    conv_lhs => rw [show x.capGam = L + (x.capGam - L) by wr_omega]
    exact lhRunSph_free_peel pOutGam L (x.capGam - L)
  sep_apply hScrSp
  sep_apply hGamSp
  iterate 3 sep_step
  subst_vars
  -- Call 1: layerTraceCycle
  let trIn : TraceCycleInput := ⟨x.D, x.isNodeTab, x.edgeCellTab, x.chordTab⟩
  have hpOG_L : pOutGam + trIn.D.verts.length < 2 ^ w := by dsimp only [trIn]; wr_omega
  sep_step from trIn
  wr_set gam := lhRunSphTraceRaw x
  have hGamLen : gam.length = (traceCycleNodeIdxs x.D fun v => decide (x.isNodeTab.getD v 0 ≠ 0)).length :=
    lhRun_traceCycleDet_length x.D _ _ _
  have hIdxLe : (traceCycleNodeIdxs x.D fun v => decide (x.isNodeTab.getD v 0 ≠ 0)).length ≤ L := by
    dsimp only [trIn] at *; assumption
  have hGamLeL : gam.length ≤ L := by wr_omega
  have hOutGamSp : Assn.list pOutGam (gam ++ List.replicate (L - gam.length) 0) *
      Assn.free (pOutGam + L) (x.capGam - L) =
      Assn.list pOutGam gam * Assn.free (pOutGam + gam.length) (x.capGam - gam.length) := by
    rw [Assn.list_append, mul_assoc]
    congr 1
    change Assn.free (pOutGam + gam.length) (L - gam.length) * Assn.free (pOutGam + L) (x.capGam - L) = _
    rw [show pOutGam + L = pOutGam + gam.length + (L - gam.length) by wr_omega,
      ← lhRunSph_free_peel (pOutGam + gam.length) (L - gam.length) (x.capGam - L)]
    congr 1; wr_omega
  sep_apply hOutGamSp
  -- Convert scanTank free block to tank (paying 2*F credits)
  have hToTank : Assn.free (pScratch + L + F) (F + F) =
      Assn.tank (pScratch + L + F) (F + F + 0) * $ (-((F + F : ℕ) : ℤ)) := by
    simp only [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one]
  sep_apply hToTank
  -- Call 2: layerSideMasks
  let Γfin := lcFlagsFin x.M gam
  have hΓfinVal : Γfin.map Fin.val = gam := lhRun_lcFlagsFin_map_val x.M gam hGam_lt
  have hΓfinLen : Γfin.length = gam.length := by
    have := congrArg List.length hΓfinVal; simpa using this
  let smIn : SideMasksInput := ⟨x.M, Γfin, x.fOpen, x.cells, x.faceAs, x.D, x.n, x.m, 0⟩
  have hLenG_gam : lenG = gam.length := by dsimp only [trIn] at *; wr_omega
  have hLenG_sm : lenG = smIn.Γ.length := by dsimp only [smIn]; wr_omega
  have hpOG_sm : pOutGam + smIn.Γ.length < 2 ^ w := by dsimp only [smIn]; wr_omega
  have hpST_sm : pScratch + L + x.M.F + smIn.M.F + smIn.M.F < 2 ^ w := by
    dsimp only [smIn, F] at *; wr_omega
  sep_apply (show Assn.list pOutGam gam = Assn.list pOutGam (Γfin.map Fin.val) by rw [hΓfinVal])
  sep_step from smIn
  -- Bridge side and onC to deterministic lcSideMaskDet and lcOnCycleMaskDet
  have hSideEq : side = lcSideMaskDet x.M.toMap Γfin x.fOpen :=
    lhRun_isFaceSideArray_eq_lcSideMaskDet hClosed Γfin x.fOpen ‹IsFaceSideArray _ _ _ _ _ _ side›
  have hOnCEq : cycleMarkArray x.M.toMap Γfin = lcOnCycleMaskDet x.M.toMap Γfin :=
    lhRun_cycleMarkArray_eq_lcOnCycleMaskDet hClosed Γfin
  have hSideLen : side.length = F := ‹IsFaceSideArray _ _ _ _ _ _ side›.1
  have hOnCLen : (cycleMarkArray x.M.toMap Γfin).length = F := (cycleMarkArray_spec hClosed Γfin).1
  have hTank0 : Assn.tank (pScratch + L + F + (F + F)) 0 = 1 := by simp [Assn.tank, Assn.free]
  sep_apply (show Assn.tank (pScratch + L + F + (F + F)) 0 = Assn.emp from hTank0)
  sep_apply (Assn.list_le_block (by simp only [List.length_append, List.length_replicate]; wr_omega) :
    Assn.list pScratch ((traceCycleNodeIdxs x.D fun v => decide (x.isNodeTab.getD v 0 ≠ 0)) ++
      List.replicate (L - (traceCycleNodeIdxs x.D fun v => decide (x.isNodeTab.getD v 0 ≠ 0)).length) 0) ≤
    Assn.block pScratch L)
  sep_apply (Assn.list_le_block hOnCLen :
    Assn.list (pScratch + L) (cycleMarkArray x.M.toMap Γfin) ≤ Assn.block (pScratch + L) F)
  sep_apply (Assn.list_le_block hSideLen :
    Assn.list (pScratch + L + F) side ≤ Assn.block (pScratch + L + F) F)
  have hGlueScr : Assn.block pScratch L * Assn.block (pScratch + L) F *
      Assn.block (pScratch + L + F) F * Assn.block (pScratch + L + F + F) F =
      Assn.block pScratch (L + 3 * F) := by
    rw [show L + 3 * F = L + (F + (F + F)) by wr_omega, Assn.block_add, Assn.block_add,
      Assn.block_add, mul_assoc]
    simp only [Nat.add_assoc]; ac_rfl
  sep_apply hGlueScr
  sep_apply (show Assn.list pOutGam (Γfin.map Fin.val) = Assn.list pOutGam gam by rw [hΓfinVal])
  sep_apply (show Assn.list pOutInV (bandInsideVertMaskDet x.n x.M side x.cells x.faceAs x.D) =
      Assn.list pOutInV (bandInsideVertMaskDet x.n x.M (lcSideMaskDet x.M.toMap Γfin x.fOpen)
        x.cells x.faceAs x.D) by rw [hSideEq])
  sep_apply (show Assn.list pOutInE (bandInsideEdgeMaskDet x.m side x.cells x.faceAs x.D) =
      Assn.list pOutInE (bandInsideEdgeMaskDet x.m (lcSideMaskDet x.M.toMap Γfin x.fOpen)
        x.cells x.faceAs x.D) by rw [hSideEq])
  sep_apply (show Assn.list pOutCoreV (bandCoreVertMaskDet x.n x.M side
        (cycleMarkArray x.M.toMap Γfin) x.cells x.faceAs) =
      Assn.list pOutCoreV (bandCoreVertMaskDet x.n x.M (lcSideMaskDet x.M.toMap Γfin x.fOpen)
        (lcOnCycleMaskDet x.M.toMap Γfin) x.cells x.faceAs) by rw [hSideEq, hOnCEq])
  sep_apply (show Assn.list pOutCoreE (bandCoreEdgeMaskDet x.m side x.cells x.faceAs) =
      Assn.list pOutCoreE (bandCoreEdgeMaskDet x.m (lcSideMaskDet x.M.toMap Γfin x.fOpen)
        x.cells x.faceAs) by rw [hSideEq])
  sep_step
  dsimp only [layerSideMasksCost, lhRunSphTraceScratch, smIn, trIn] at *
  rw [hΓfinLen]
  sep_entail

end MinorDecomp
