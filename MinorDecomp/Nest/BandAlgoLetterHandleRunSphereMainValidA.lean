/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereMainCost
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereTopSpec

import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts2
import MinorDecomp.Nest.BandAlgoLetterHandleCertFront
import MinorDecomp.Nest.BandAlgoLetterHandleCertSphere
import MinorDecomp.Nest.BandAlgoLetterHandleRunMainAux
import MinorDecomp.Nest.BandAlgoLetterRunSphereCells
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Handle Main Pure Lemmas — Part 4a: Skeleton & Cells Validity and Capacity Bounds

Proves `lhRunSphMain_skelValid_of`, `lhRunSphMain_cellsValid_of`, and the shared cell-capacity
and cycle-length helper lemmas (`lhRunSphMain_cellsCap_bounds`, `lhRunSphMain_traceCycleDet_len_le`,
`lhRunSphMain_D_edge_cell_pos`, `lhRunSphMain_take_sum_le`) used by `MainValid`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

private def lhRunSphMain_dummyChordPtrs : LhRunChordPtrs :=
  { pPhi := 0, pNds := 0 }

private def lhRunSphMain_dummyPo : LhRunChordBuildPtrs :=
  { pChDesc := 0, pXbA := 0, pYbA := 0, pLamA := 0, pXbB := 0, pYbB := 0, pLamB := 0,
    pOmC := 0, pInG1 := 0, pInG2 := 0, pInG3 := 0, pInG4 := 0,
    w1 := lhRunSphMain_dummyChordPtrs, w2 := lhRunSphMain_dummyChordPtrs,
    w3 := lhRunSphMain_dummyChordPtrs, w4 := lhRunSphMain_dummyChordPtrs,
    sA1 := lhRunSphMain_dummyChordPtrs, sA2 := lhRunSphMain_dummyChordPtrs,
    sB1 := lhRunSphMain_dummyChordPtrs, sB2 := lhRunSphMain_dummyChordPtrs,
    pXs := 0, pCorners := 0, pOffs := 0, pFlat := 0,
    pPieces := 0, piecePtrs := [], pSides := 0, sidePtrs := [], pOtns := 0, otnPtrs := [] }

private def lhRunSphMain_dummyRefOne : LhRunRefOnePtrs :=
  { pDesc := 0, pT0 := 0, pT1 := 0, pT2 := 0, pLb := 0,
    pFA := 0, pFB := 0, pCh := 0, pIsNode := 0, pEdgeCell := 0 }

private def lhRunSphMain_dummyRef : LhRunRefinePtrs :=
  { ann := lhRunSphMain_dummyRefOne, recA := lhRunSphMain_dummyRefOne,
    recB := lhRunSphMain_dummyRefOne }

private lemma lhRunSphMain_refineChordTab_slots_lt {M0 : NodeMap} {cells : List Cell}
    (ms : MultiCellStep (letterBM M0) cells)
    (hcs : ∀ c ∈ cells, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M0.F, M0.AppearsAround ⟨c.face, h⟩ c.ports)
    (hF_le : M0.F ≤ ms.M'.toNodeMap.F) (hF_pos : 0 < ms.M'.toNodeMap.F)
    (hM : (letterRefineDet M0 cells).M = ms.M'.toNodeMap)
    (hch : ∀ k : Fin cells.length, ∀ a ∈ cells[k].ports, ∀ b ∈ cells[k].ports, a ≠ b →
      (letterRefineDet M0 cells).chord k.1 a b = ((ms.refs k).chord a b).1) :
    ∀ k < cells.length, ∀ s, 4 ≤ s → s < 10 →
      (lcRefineChordTabDet M0.F (letterRefineDet M0 cells).M cells cells.length).getD
        (10 * k + s) 0 < (letterRefineDet M0 cells).M.F := by
  rw [hM]
  exact (lcRun_refineChordTab_slots_and_lookup hcs ms.refs hF_le hF_pos
    (fun k a ha b hb hab => by
      have h1 := hch k a ha b hb hab
      change lcRefineChordFn M0.F (letterRefineDet M0 cells).M cells cells.length k.1 a b = _ at h1
      rwa [hM] at h1)).1

private lemma lhRunSphMain_srcMeta_bounds (idx : Lemma107Idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) :
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := lhRfA idx
    let rfR := lhRfR idx st
    (∀ k < cr.ring.outerCells.length,
      rfA.faceAs.getD k 0 < rfA.M.F ∧ rfA.faceBs.getD k 0 < rfA.M.F ∧
      ∀ s, 4 ≤ s → s < 10 →
        (lcRefineChordTabDet cr.ring.M_out.F rfA.M cr.ring.outerCells
          cr.ring.outerCells.length).getD (10 * k + s) 0 < rfA.M.F) ∧
    (∀ (φ : Fin 2), ∀ k < (rc φ).rectCells.length,
      (rfR φ).faceAs.getD k 0 < (rfR φ).M.F ∧ (rfR φ).faceBs.getD k 0 < (rfR φ).M.F ∧
      ∀ s, 4 ≤ s → s < 10 →
        (lcRefineChordTabDet (rc φ).M_rect.F (rfR φ).M (rc φ).rectCells
          (rc φ).rectCells.length).getD (10 * k + s) 0 < (rfR φ).M.F) := by
  obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  wr_set su := lhSetup hrun
  constructor
  · have hMout := lhCr_M_out hrun
    have hOC := lhCr_outerCells hrun
    have hsuA := lhRfA_meta hrun
    have hF_le : su.ext.rc.M_out.F ≤ su.msA.M'.toNodeMap.F := su.msA.hF
    have hF_pos : 0 < su.msA.M'.toNodeMap.F :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (letterHole su.ext.rc su.msA).2
    have hchA := lhRunSphMain_refineChordTab_slots_lt su.msA
      (fun c hc => let ⟨hnd, _, _, hf, happ, _, _⟩ := su.ext.rc.houterCells_props c hc
        ⟨hnd, su.ext.rc.houterCells_ord c hc, hf, happ⟩)
      hF_le hF_pos
      (by have h0 := hsuA.1; dsimp only [lhRfA] at h0; rwa [hMout, hOC] at h0)
      (fun k a ha b hb hab => by
        have h0 := (hsuA.2 k).2.2 a ha b hb hab
        dsimp only [lhRfA] at h0; rwa [hMout, hOC] at h0)
    intro k hk
    have hk' : k < su.ext.rc.outerCells.length := by rwa [← hOC]
    have hmeta := hsuA.2 ⟨k, hk'⟩
    refine ⟨?_, ?_, fun s hs4 hs10 => ?_⟩
    · rw [hmeta.1, hsuA.1]; exact (su.msA.refs ⟨k, hk'⟩).faceA.2
    · rw [hmeta.2.1, hsuA.1]; exact (su.msA.refs ⟨k, hk'⟩).faceB.2
    · have h1 := hchA k hk' s hs4 hs10
      dsimp only [lhRfA]; rw [hMout, hOC]; exact h1
  · intro φ
    have hMR := (lhRcD_spec hrun φ).1
    have hRC := (lhRcD_spec hrun φ).2.2.1
    have hmeta := lhRfR_meta hrun φ
    obtain ⟨_, _, _, _, _, _, _, _, _, hcsr_props, _, _⟩ :=
      rectMapLift_props su.ext.rc (su.prep.rect φ)
    have hF_le : (rectMapLift su.ext.rc (su.prep.rect φ)).F ≤ (su.msR φ).M'.toNodeMap.F :=
      (su.msR φ).hF
    have hF_pos : 0 < (su.msR φ).M'.toNodeMap.F :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (su.fr φ).2
    have hchR := lhRunSphMain_refineChordTab_slots_lt (su.msR φ)
      (fun c hc => let ⟨hnd, hle, _, _, hf, happ, _⟩ := hcsr_props c hc; ⟨hnd, hle, hf, happ⟩)
      hF_le hF_pos
      (by have h0 := hmeta.1; dsimp only [lhRfR] at h0; rwa [hMR, hRC] at h0)
      (fun k a ha b hb hab => by
        have h0 := (hmeta.2 k).2.2 a ha b hb hab
        dsimp only [lhRfR] at h0; rwa [hMR, hRC] at h0)
    intro k hk
    have hk' : k < (liftRectCells su.ext.rc (su.prep.rect φ)).length := by rwa [← hRC]
    have hm := hmeta.2 ⟨k, hk'⟩
    refine ⟨?_, ?_, fun s hs4 hs10 => ?_⟩
    · rw [hm.1, hmeta.1]; exact ((su.msR φ).refs ⟨k, hk'⟩).faceA.2
    · rw [hm.2.1, hmeta.1]; exact ((su.msR φ).refs ⟨k, hk'⟩).faceB.2
    · have h1 := hchR k hk' s hs4 hs10
      dsimp only [lhRfR]; rw [hMR, hRC]; exact h1

public section

/-- Length bound for `traceCycleDet`: at most one flag per vertex of `D`. -/
theorem lhRunSphMain_traceCycleDet_len_le (D : Cycle) (isNode : ℕ → Bool)
    (edgeCell : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ) :
    (traceCycleDet D isNode edgeCell ch).length ≤ D.verts.length := by
  unfold traceCycleDet traceCycleNodeIdxs
  dsimp only
  simp only [List.length_map, List.length_range]
  calc ((List.range D.verts.length).filter _).length
      ≤ (List.range D.verts.length).length := List.length_filter_le _ _
    _ = D.verts.length := List.length_range

/-- Any edge on a level cycle `D_i` witnesses `0 < (lhSpD idx st).sphCells.length`. -/
theorem lhRunSphMain_D_edge_cell_pos (idx : Lemma107Idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) (i : ℕ) (hi : i < 3 * idx.n + 2)
    {e : ℕ} (he : e ∈ ((lhSpD idx st).D.getD i ⟨[], []⟩).edges) :
    0 < (lhSpD idx st).sphCells.length := by
  obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  obtain ⟨pc⟩ := lhPasteCert_nonempty hrun
  have hD := lhSph_D_getD pc ⟨i, hi⟩
  have hC := lhSph_sphCells pc
  rw [hD] at he
  obtain ⟨k, _⟩ := (lhSph pc).D_cov ⟨i, hi⟩ e he
  rw [hC]
  exact Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2

/-- Prefix sum bound for a list whose elements each satisfy `f x ≤ B`. -/
theorem lhRunSphMain_take_sum_le {α : Type*} (L : List α) (f : α → ℕ) (B : ℕ)
    (hB : ∀ x ∈ L, f x ≤ B) (i : ℕ) :
    ((L.take i).map f).sum ≤ i * B := by
  induction L generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
      have ha := hB a List.mem_cons_self
      have ht := ih (fun x hx => hB x (List.mem_cons_of_mem a hx)) i
      wr_omega

/-- Shared capacity bounds on `(lhSpD idx st).sphCells` and `lhRunSphChordTab`. -/
theorem lhRunSphMain_cellsCap_bounds (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st)
    (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs) :
    (lhSpD idx st).sphCells.length ≤ lhRunSphMain_capN idx st ∧
    ((lhSpD idx st).sphCells.map Cell.ports).flatten.length ≤ lhRunSphMain_capP idx st ∧
    ((lhSpD idx st).sphCells.map Cell.verts).flatten.length ≤ lhRunSphMain_capV idx st ∧
    ((lhSpD idx st).sphCells.map Cell.edges).flatten.length ≤ lhRunSphMain_capE idx st ∧
    (lhRunSphChordTab (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx)
      (lhRfR idx st) (lhSpD idx st)).length = 10 * (lhSpD idx st).sphCells.length := by
  have f := lhRunSphereFacts_of idx hℓ hpre hst
  have pf := lhRunSphPasteFacts_of idx hℓ hpre hst
  wr_set xC := lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 lhRunSphMain_dummyRef lhRunSphMain_dummyPo 0 0
  have hOeq : lhRunSphCellsRecs xC =
      lhRunSphPieceRecs (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st) (lhSpD idx st) :=
    lhRunSphMain_cellsRecs_eq idx st pCr pRc0 pRc1 lhRunSphMain_dummyRef lhRunSphMain_dummyPo 0 0 pf
  have hCapN : (lhSpD idx st).sphCells.length ≤ lhRunSphMain_capN idx st := by
    rw [← f.hRecs_cells, ← hOeq, List.length_map]
    have h1 := lhRunSphCellsRecsPref_len_le xC 8
    simp only [lhRunSphSrcAt] at h1
    rw [show (List.map (fun i => (if i % 2 = 0 then xC.srcA else if i % 4 = 1 then xC.srcR1 else xC.srcR0).cells.length) (List.range 8)) =
        (List.map (fun i => if i % 2 = 0 then xC.srcA.cells.length else if i % 4 = 1 then xC.srcR1.cells.length else xC.srcR0.cells.length) (List.range 8)) by
      refine List.map_congr_left fun j _ => ?_; split_ifs <;> rfl] at h1
    rw [lhRunSph_sum_range8_srcAt] at h1
    exact h1
  have hCapP : ((lhSpD idx st).sphCells.map Cell.ports).flatten.length ≤ lhRunSphMain_capP idx st := by
    rw [← f.hRecs_cells, ← hOeq, List.map_map]
    have h1 := lhRunSphCellsRecsPref_flat_le xC Cell.ports 8
    simp only [lhRunSphSrcAt] at h1
    rw [show (List.map (fun i => (List.map Cell.ports (if i % 2 = 0 then xC.srcA else if i % 4 = 1 then xC.srcR1 else xC.srcR0).cells).flatten.length) (List.range 8)) =
        (List.map (fun i => if i % 2 = 0 then (List.map Cell.ports xC.srcA.cells).flatten.length else if i % 4 = 1 then (List.map Cell.ports xC.srcR1.cells).flatten.length else (List.map Cell.ports xC.srcR0.cells).flatten.length) (List.range 8)) by
      refine List.map_congr_left fun j _ => ?_; split_ifs <;> rfl] at h1
    rw [lhRunSph_sum_range8_srcAt] at h1
    change (List.map (fun r => r.1.ports) (lhRunSphCellsRecs xC)).flatten.length ≤ lhRunSphMain_capP idx st at h1
    simpa [Function.comp_def] using h1
  have hCapV : ((lhSpD idx st).sphCells.map Cell.verts).flatten.length ≤ lhRunSphMain_capV idx st := by
    rw [← f.hRecs_cells, ← hOeq, List.map_map]
    have h1 := lhRunSphCellsRecsPref_flat_le xC Cell.verts 8
    simp only [lhRunSphSrcAt] at h1
    rw [show (List.map (fun i => (List.map Cell.verts (if i % 2 = 0 then xC.srcA else if i % 4 = 1 then xC.srcR1 else xC.srcR0).cells).flatten.length) (List.range 8)) =
        (List.map (fun i => if i % 2 = 0 then (List.map Cell.verts xC.srcA.cells).flatten.length else if i % 4 = 1 then (List.map Cell.verts xC.srcR1.cells).flatten.length else (List.map Cell.verts xC.srcR0.cells).flatten.length) (List.range 8)) by
      refine List.map_congr_left fun j _ => ?_; split_ifs <;> rfl] at h1
    rw [lhRunSph_sum_range8_srcAt] at h1
    change (List.map (fun r => r.1.verts) (lhRunSphCellsRecs xC)).flatten.length ≤ lhRunSphMain_capV idx st at h1
    simpa [Function.comp_def] using h1
  have hCapE : ((lhSpD idx st).sphCells.map Cell.edges).flatten.length ≤ lhRunSphMain_capE idx st := by
    rw [← f.hRecs_cells, ← hOeq, List.map_map]
    have h1 := lhRunSphCellsRecsPref_flat_le xC Cell.edges 8
    simp only [lhRunSphSrcAt] at h1
    rw [show (List.map (fun i => (List.map Cell.edges (if i % 2 = 0 then xC.srcA else if i % 4 = 1 then xC.srcR1 else xC.srcR0).cells).flatten.length) (List.range 8)) =
        (List.map (fun i => if i % 2 = 0 then (List.map Cell.edges xC.srcA.cells).flatten.length else if i % 4 = 1 then (List.map Cell.edges xC.srcR1.cells).flatten.length else (List.map Cell.edges xC.srcR0.cells).flatten.length) (List.range 8)) by
      refine List.map_congr_left fun j _ => ?_; split_ifs <;> rfl] at h1
    rw [lhRunSph_sum_range8_srcAt] at h1
    change (List.map (fun r => r.1.edges) (lhRunSphCellsRecs xC)).flatten.length ≤ lhRunSphMain_capE idx st at h1
    simpa [Function.comp_def] using h1
  have hChTabLen : (lhRunSphChordTab (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx)
      (lhRfR idx st) (lhSpD idx st)).length = 10 * (lhSpD idx st).sphCells.length := by
    unfold lhRunSphChordTab
    rw [← f.hRecs_cells, ← hOeq, List.length_flatten, List.map_map, List.length_map]
    have h10 : ∀ r ∈ lhRunSphCellsRecs xC, (List.length ∘ fun x : Cell × ℕ × ℕ × List ℕ => x.2.2.2) r = 10 :=
      lhRunSphCellsRecsPref_chords xC 8
    rw [List.map_congr_left h10]
    simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  exact ⟨hCapN, hCapP, hCapV, hCapE, hChTabLen⟩

/-- Validity bundle for `lhRunSphereSkelPaste` on the Stage (d) input `lhRunSphMain_skelIn`. -/
theorem lhRunSphMain_skelValid_of (w : ℕ) (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) (pIn : LhRunInputPtrs)
    (hInFits : pIn.Fits idx w)
    (po : LhRunChordBuildPtrs) (hp2 pOut rem : ℕ)
    (hpoFits : po.Fits (lhRcD idx st) (lhSpD idx st) w)
    (hw128 : 128 < 2 ^ w) (hpOut : pOut + 4 < 2 ^ w)
    (hhpFit : hp2 + lhRunSphTopSkelSpace idx st + rem < 2 ^ w) :
    LhRunSphSkelValid w (lhRunSphMain_skelIn idx st po rem) po.pCorners po.pOffs po.pFlat
      po.pPieces po.pXs po.pOtns hp2 pOut := by
  have pf := lhRunSphPasteFacts_of idx hℓ hpre hst
  obtain ⟨-, hN_cyl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    lhRunMain_crop_bounds (fun _ => 0) idx hℓ hpre
  have hN_lt : idx.S.graph.n < 2 ^ w := by
    have := hInFits.1; wr_omega
  have hSkelEq := lhRunSphMain_skelMap_eq idx st
  have hSpEq := lhRunSphTopSkelSpace_eq idx st po rem
  have hTotFit : 2 * lhRunPasteTotF
      (lhRunSphSkelMap (lhRunSphSkelCorners (lhRcD idx st) (lhSpD idx st))
        (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)))
      (letterHandlePastesDet (lhRcD idx st) (lhSpD idx st).W1 (lhSpD idx st).W2
        (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2) + 2 < 2 ^ w := by
    have hsp : 2 * lhRunPasteTotF
        (lhRunSphSkelMap (lhRunSphSkelCorners (lhRcD idx st) (lhSpD idx st))
          (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)))
        (letterHandlePastesDet (lhRcD idx st) (lhSpD idx st).W1 (lhSpD idx st).W2
          (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2) + 2 ≤
        lhRunSphTopSkelSpace idx st := by
      unfold lhRunSphTopSkelSpace lhRunSphSkelBSpace lhRunPasteRingSpace
      dsimp only
      have hP8 : (letterHandlePastesDet (lhRcD idx st) (lhSpD idx st).W1 (lhSpD idx st).W2
          (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2).length = 8 := rfl
      rw [hP8]
      wr_omega
    wr_omega
  refine {
    hC16 := rfl
    hE24 := rfl
    hCLt := fun c hc => by have := pf.hCorners_lt c hc; wr_omega
    hELt := fun u hu => by have := pf.hEdges_lt u hu; wr_omega
    hpC := hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpO := hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpFl := hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hP8 := rfl
    hS8 := rfl
    hPP8 := hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hOP8 := hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hPcsFst := rfl
    hSlotLens := by
      have h0 := (pf.hPieces_otn_len 0 (by wr_omega)).1
      have h1 := (pf.hPieces_otn_len 1 (by wr_omega)).1
      have h2 := (pf.hPieces_otn_len 2 (by wr_omega)).1
      have h3 := (pf.hPieces_otn_len 3 (by wr_omega)).1
      have h4 := (pf.hPieces_otn_len 4 (by wr_omega)).1
      have h5 := (pf.hPieces_otn_len 5 (by wr_omega)).1
      have h6 := (pf.hPieces_otn_len 6 (by wr_omega)).1
      have h7 := (pf.hPieces_otn_len 7 (by wr_omega)).1
      simp only [letterHandlePieceList, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h0 h1 h2 h3 h4 h5 h6 h7
      change [(lhSpD idx st).W1.otn.length, (lhSpD idx st).S1 1 |>.otn.length,
        (lhSpD idx st).W4.otn.length, (lhSpD idx st).S1 0 |>.otn.length,
        (lhSpD idx st).W3.otn.length, (lhSpD idx st).S2 1 |>.otn.length,
        (lhSpD idx st).W2.otn.length, (lhSpD idx st).S2 0 |>.otn.length] = _
      rw [h0, h1, h2, h3, h4, h5, h6, h7]; rfl
    hPasteVal := by
      dsimp only [lhRunSphMain_skelIn]; rw [hSkelEq]; exact pf.hPastesValid
    hSlotLe := fun i hi z hz => by
      have h0 := (pf.hPieces_otn_len i hi).2.2
      dsimp only [lhRunSphMain_skelIn, lhRunSphPasteSlots] at hz ⊢
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        simp only [letterHandlePastesDet, letterHandlePieceList, List.getElem_map,
          List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some] at h0 hz ⊢
        exact h0 z hz
    hPPFit := fun i hi => by
      have hfit := hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
      dsimp only [lhRunSphMain_skelIn]
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        simp only [letterHandlePastesDet, letterHandlePieceList, List.getElem_map,
          List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some] at hfit ⊢
        exact hfit
    hOFit := fun i hi => by
      have hfit := hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi
      dsimp only [lhRunSphMain_skelIn, lhRunSphPasteSlots]
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        simpa [letterHandlePieceList] using hfit
    hpP := hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpX := hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpOt := hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hhpFit := by rw [hSpEq]; exact hhpFit
    hpOut := hpOut
    hTotFit := hTotFit
    hw128 := hw128
  }

/-- Validity bundle for `lhRunSphereCells` on the Stage (d) input `lhRunSphMain_cellsIn`. -/
theorem lhRunSphMain_cellsValid_of (w : ℕ) (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st)
    (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs) (pRf : LhRunRefinePtrs)
    (hCrFits : pCr.Fits idx w)
    (hRc0Fits : pRc0.Fits idx.S.graph (lhRcD idx st 0) w)
    (hRc1Fits : pRc1.Fits idx.S.graph (lhRcD idx st 1) w)
    (hRfFits : pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) w)
    (po : LhRunChordBuildPtrs) (hp2 hp4 rem pSrcA pSrcR0 pSrcR1 pOut : ℕ)
    (hpoFits : po.Fits (lhRcD idx st) (lhSpD idx st) w)
    (hw128 : 128 < 2 ^ w)
    (hpLiftedFit : hp2 + 1 +
      lhRunSphSkelASpace (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length +
      16 < 2 ^ w)
    (hLiftedSlotFit : ∀ j < 8, (lhRunSphMain_liftedPtrs idx st hp2).getD j 0 +
      ((lhRunSphPasteSlots (lhSpD idx st)).getD j []).length < 2 ^ w)
    (hpSrcA : pSrcA + 11 < 2 ^ w) (hpSrcR0 : pSrcR0 + 11 < 2 ^ w)
    (hpSrcR1 : pSrcR1 + 11 < 2 ^ w) (hpOut : pOut + 4 < 2 ^ w)
    (hhpFit : hp4 + lhRunSphTopCellsSpace idx st + rem < 2 ^ w) :
    LhRunSphCellsValid w (lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 rem)
      pSrcA pSrcR0 pSrcR1 po.pSides
      (hp2 + 1 +
        lhRunSphSkelASpace (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length + 8)
      hp4 pOut := by
  have pf := lhRunSphPasteFacts_of idx hℓ hpre hst
  obtain ⟨hSrcA, hSrcR⟩ := lhRunSphMain_srcMeta_bounds idx hst
  have hLens : ∀ i < 8,
      let x := lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 rem
      let srcF := [(lhRfA idx).M.F, (lhRfR idx st 1).M.F, (lhRfA idx).M.F, (lhRfR idx st 0).M.F,
        (lhRfA idx).M.F, (lhRfR idx st 1).M.F, (lhRfA idx).M.F, (lhRfR idx st 0).M.F]
      (x.sides.getD i []).length = srcF.getD i 0 ∧
      (x.mps.getD i []).length = srcF.getD i 0 := by
    intro i hi
    have ho := (pf.hPieces_otn_len i hi).1
    have hs := (pf.hPieces_otn_len i hi).2.1
    dsimp only [lhRunSphMain_cellsIn, lhRunSphMain_liftedMps, lhRunSphPasteSlots]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simpa [letterHandlePieceList] using And.intro hs ho
  have hRefLen : ∀ (M0 : NodeMap) (cells : List Cell),
      (letterRefineDet M0 cells).faceAs.length = cells.length ∧
      (letterRefineDet M0 cells).faceBs.length = cells.length ∧
      (lcRefineChordTabDet M0.F (letterRefineDet M0 cells).M cells cells.length).length =
        10 * cells.length := by
    intro M0 cells
    refine ⟨?_, ?_, ?_⟩
    · simp [letterRefineDet, lcRefineFaceAs]
    · simp [letterRefineDet, lcRefineFaceBs]
    · unfold lcRefineChordTabDet
      rw [List.length_flatMap]
      have h10 : ∀ i ∈ List.range cells.length,
          (lcRefineChordRow (letterRefineDet M0 cells).M (cells.getD i emptyCell)
            (decide (i = cells.length)) (lcRefineCellBase M0.F cells cells.length i)).length = 10 :=
        fun _ _ => lcRefineChordRow_length _ _ _ _
      rw [List.map_congr_left h10]
      simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  refine {
    hSP8 := hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hMP8 := by simp [lhRunSphMain_cellsIn, lhRunSphMain_liftedPtrs]
    hS8 := rfl
    hM8 := by simp [lhRunSphMain_cellsIn, lhRunSphMain_liftedMps]
    hfA := fun i hi => by
      dsimp only [lhRunSphSrcAt, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsA, lhRunSphMain_srcCellsR]
      split_ifs
      · exact hRefLen _ _
      · exact hRefLen _ _
      · exact hRefLen _ _
    hfB := fun i hi k hk => by
      obtain ⟨hsL, hmL⟩ := hLens i hi
      rw [hsL, hmL]
      match i, hi with
      | 0, _ | 2, _ | 4, _ | 6, _ =>
        have hb := hSrcA k (by simpa [lhRunSphSrcAt, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsA] using hk)
        simpa [lhRunSphSrcAt, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsA] using
          ⟨hb.1, hb.2.1, hb.1, hb.2.1⟩
      | 1, _ | 5, _ =>
        have hb := hSrcR 1 k (by simpa [lhRunSphSrcAt, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsR] using hk)
        simpa [lhRunSphSrcAt, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsR] using
          ⟨hb.1, hb.2.1, hb.1, hb.2.1⟩
      | 3, _ | 7, _ =>
        have hb := hSrcR 0 k (by simpa [lhRunSphSrcAt, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsR] using hk)
        simpa [lhRunSphSrcAt, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsR] using
          ⟨hb.1, hb.2.1, hb.1, hb.2.1⟩
    hchB := fun i hi k hk s hs4 hs10 => by
      obtain ⟨_, hmL⟩ := hLens i hi
      rw [hmL]
      match i, hi with
      | 0, _ | 2, _ | 4, _ | 6, _ =>
        have hb := (hSrcA k (by simpa [lhRunSphSrcAt, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsA] using hk)).2.2 s hs4 hs10
        simpa [lhRunSphSrcAt, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsA] using hb
      | 1, _ | 5, _ =>
        have hb := (hSrcR 1 k (by simpa [lhRunSphSrcAt, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsR] using hk)).2.2 s hs4 hs10
        simpa [lhRunSphSrcAt, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsR] using hb
      | 3, _ | 7, _ =>
        have hb := (hSrcR 0 k (by simpa [lhRunSphSrcAt, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsR] using hk)).2.2 s hs4 hs10
        simpa [lhRunSphSrcAt, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsR] using hb
    hFitsA := by
      dsimp only [LhRunSphSrcPtrs.Fits, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsA]
      exact ⟨hCrFits.2.2.2.2.2.1, hRfFits.1.2.2.2.2.2.1, hRfFits.1.2.2.2.2.2.2.1,
        hRfFits.1.2.2.2.2.2.2.2.1, hCrFits.2.2.2.2.2.2.2.1, hCrFits.2.2.2.2.2.2.2.2.1,
        hCrFits.2.2.2.2.2.2.2.2.2.1, hCrFits.2.2.2.2.2.2.2.2.2.2.1,
        hCrFits.2.2.2.2.2.2.2.2.2.2.2.1, hCrFits.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hFitsR0 := by
      dsimp only [LhRunSphSrcPtrs.Fits, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsR]
      exact ⟨hRc0Fits.2.2.2.2.2.2.2.2.2.1, hRfFits.2.1.2.2.2.2.2.1, hRfFits.2.1.2.2.2.2.2.2.1,
        hRfFits.2.1.2.2.2.2.2.2.2.1, hRc0Fits.2.2.2.2.2.2.2.2.2.2.2.1,
        hRc0Fits.2.2.2.2.2.2.2.2.2.2.2.2.1, hRc0Fits.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hRc0Fits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRc0Fits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hRc0Fits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hFitsR1 := by
      dsimp only [LhRunSphSrcPtrs.Fits, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsR]
      exact ⟨hRc1Fits.2.2.2.2.2.2.2.2.2.1, hRfFits.2.2.2.2.2.2.2.1, hRfFits.2.2.2.2.2.2.2.2.1,
        hRfFits.2.2.2.2.2.2.2.2.2.1, hRc1Fits.2.2.2.2.2.2.2.2.2.2.2.1,
        hRc1Fits.2.2.2.2.2.2.2.2.2.2.2.2.1, hRc1Fits.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hRc1Fits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRc1Fits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hRc1Fits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hpSrcA := hpSrcA
    hpSrcR0 := hpSrcR0
    hpSrcR1 := hpSrcR1
    hpSides := hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpLifted := by wr_omega
    hSideFit := fun i hi => by
      have hfit := hpoFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
      dsimp only [lhRunSphMain_cellsIn]
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        simpa [letterHandlePieceList] using hfit
    hMpFit := fun i hi => by
      have h1 := hLiftedSlotFit i hi
      dsimp only [lhRunSphMain_cellsIn, lhRunSphMain_liftedMps]
      have hlen : ((List.range 8).map fun j =>
          ((lhRunSphPasteSlots (lhSpD idx st)).getD j []).map
            ((letterPasteRingDet (lhSkelD idx st)
              (letterHandlePastesDet (lhRcD idx st) (lhSpD idx st).W1 (lhSpD idx st).W2
                (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2)).2.2.getD j id)).getD i [] =
          ((lhRunSphPasteSlots (lhSpD idx st)).getD i []).map
            ((letterPasteRingDet (lhSkelD idx st)
              (letterHandlePastesDet (lhRcD idx st) (lhSpD idx st).W1 (lhSpD idx st).W2
                (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2)).2.2.getD i id) := by
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
      rw [hlen, List.length_map]
      exact h1
    hhpFit := by
      rw [lhRunSphTopCellsSpace_eq]; exact hhpFit
    hpOut := hpOut
    hw10 := by wr_omega
  }

end

end MinorDecomp
