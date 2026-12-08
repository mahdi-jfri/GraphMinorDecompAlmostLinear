/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossCertRect
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap Refinement Map Facts for Stage (c) (`BandAlgoLetterCrossRunRefineFacts`)

Derives the four pure map-and-cell hypotheses required by `bandRefineMap` (`BandRefineMapFacts`:
`hM`, `hcells`, `hdisj`, `hports`) for both the restricted outer annulus
`(cr.M_out, cr.outerCells)` and the cut rectangle `(rc2.M_rect, rc2.rectCells)`, directly from
`Lemma107Pre`, `LetterCrossCropCert`, and `LetterCrossStripValid`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Bundled pure hypotheses matching every field of `BandRefineMapFacts` on `(G, M, cells)`. -/
structure LcRunRefineMapFacts (G : Graph) (M : NodeMap) (cells : List Cell) : Prop where
  hM : M.IsValid
  hcells : ∀ c ∈ cells, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
    ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports
  hdisj : ∀ i j : Fin cells.length, i ≠ j →
    ∀ (hi : cells[i].face < M.F) (hj : cells[j].face < M.F),
      ¬ M.SameFace ⟨cells[i].face, hi⟩ ⟨cells[j].face, hj⟩
  hports : ∀ c ∈ cells, ∀ a ∈ c.ports, a < G.n

end

public section

/-- Pure refinement facts for the restricted outer annulus `(cr.M_out, cr.outerCells)`. -/
theorem lcRunRefineFacts_annulus (idx : Lemma107Idx)
    (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) :
    LcRunRefineMapFacts idx.S.graph (letterCrossCropDet idx).M_out
      (letterCrossCropDet idx).outerCells := by
  have hports : ∀ c ∈ (letterCrossCropDet idx).outerCells, ∀ a ∈ c.ports, a < idx.S.graph.n := by
    intro c hc a ha
    have hc' : c ∈ cropOuterCellsDet idx.R.cells
        (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1)
        idx.T.map.toMap (letterCrossCropDet idx).sideOut_g := hc
    unfold cropOuterCellsDet at hc'
    obtain ⟨i, hi, hfilt⟩ := List.mem_filterMap.mp hc'
    have hi_lt : i < idx.R.cells.length := List.mem_range.mp hi
    dsimp only at hfilt
    split_ifs at hfilt
    · cases hfilt
      have hci : idx.R.cells.getD i emptyCell = idx.R.cells[i]'hi_lt :=
        List.getD_eq_getElem _ _ hi_lt
      rw [hci] at ha
      have hcell := idx.hR.2.2.2.2.1 (idx.R.cells[i]'hi_lt) (List.getElem_mem hi_lt)
      exact hcell.2.2.1 a (hcell.2.1 a ha)
  rw [cc.hM_out_eq, cc.houterCells_eq]
  refine ⟨cc.rc.hM_out_valid, fun c hc => ?_, cc.rc.houterCells_disj,
    fun c hc a ha => hports c (cc.houterCells_eq ▸ hc) a ha⟩
  obtain ⟨hnd, _, _, hf, happ, _, _⟩ := cc.rc.houterCells_props c hc
  exact ⟨hnd, cc.rc.houterCells_ord c hc, hf, happ⟩

/-- Pure refinement facts for the cut rectangle `(rc2.M_rect, rc2.rectCells)`. -/
theorem lcRunRefineFacts_rect (idx : Lemma107Idx)
    (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc) :
    LcRunRefineMapFacts idx.S.graph
      (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect
      (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells := by
  obtain ⟨hMr_val, _, _, _, _, _, _, _, _, hcsr_props, hcsr_disj, _⟩ :=
    rectMapLift_props sc.ext.rc rc.prep.rect
  rw [rc.hM_rect, rc.hrectCells]
  refine ⟨hMr_val, fun c hc => ?_, hcsr_disj, fun c hc a ha => ?_⟩
  · obtain ⟨hnd, hle, _, _, hf, happ, _⟩ := hcsr_props c hc
    exact ⟨hnd, hle, hf, happ⟩
  · obtain ⟨_, _, hpcv, hcv, _, _, _⟩ := hcsr_props c hc
    obtain ⟨u, hu, rfl⟩ := hcv a (hpcv a ha)
    exact sc.ext.rc.emb.hv_lt u (sc.ext.st.hV_sub (rc.prep.rect.hV_sub_st hu)).1

/-- Both Stage (c) refinement fact bundles directly from `Lemma107Pre`, `LetterCrossCropCert`,
and `LetterCrossStripValid`. -/
theorem lcRunRefineFacts_of_valid (idx : Lemma107Idx) (hℓ : idx.ℓ = .crosscap)
    (hpre : Lemma107Pre wallBandStepD idx)
    (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (hValid : LetterCrossStripValid idx hn hs hc_room hK cc st) :
    LcRunRefineMapFacts idx.S.graph (letterCrossCropDet idx).M_out
      (letterCrossCropDet idx).outerCells ∧
    LcRunRefineMapFacts idx.S.graph
      (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect
      (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells := by
  obtain ⟨sc⟩ := letterCrossStrip_cert idx hn hs hc_room hK cc st hValid
  obtain ⟨rc⟩ := letterCrossRect_cert idx hℓ hpre hn hs hc_room hK cc st hValid sc
  exact ⟨lcRunRefineFacts_annulus idx hn hs hc_room hK cc,
    lcRunRefineFacts_rect idx hn hs hc_room hK cc st sc rc⟩

end

end MinorDecomp
