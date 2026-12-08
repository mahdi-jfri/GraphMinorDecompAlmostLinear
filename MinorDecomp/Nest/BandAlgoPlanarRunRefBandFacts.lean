/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarCertBand
public import MinorDecomp.Nest.BandAlgoPlanarRunTabs
public import MinorDecomp.Nest.BandAlgoRefineMapRun
public import MinorDecomp.Nest.BandAlgoGluePlanarFilt
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts2
public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandSlot
import all MinorDecomp.Nest.BandAlgoPlanarCertBand
import all MinorDecomp.Nest.BandAlgoPlanarCertRect
import all MinorDecomp.Nest.BandAlgoLetterHandleCertAnnulus
import all MinorDecomp.Nest.BandAlgoRectRefineMath
import all MinorDecomp.Nest.PlanarBandMixed
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Mathematical Facts for Planar Stage (c) (`BandAlgoPlanarRunRefBandFacts`)

Derives every pure hypothesis required by Stage (c) (`lpRunRefBand`, computing
`planarRefBandDet cr rc2`) from `I.Pre lemma107PlanarD` and `PlanarStripPost`, plus pure
combinatorial lemmas for:
1. `LpRunRefBandFacts`: bundles `BandRefineMapFacts` for both maps, rotation/gap bounds for
   `shift`, `inG1`, `inG2`, skeleton vertex bounds and flag count `rb.B.F`, closed/simple-face
   equalities for both `lcPasteNDet` pastes (`M_A ⊕ B` and `P₁ ⊕ M_R`), refinement table bounds,
   and 10-word chord lookup correctness.
2. `lpRunRefBand_csrListOffs_append`, `lpRunRefBand_surfCells_proj`, and
   `lpRunRefBand_surfChordOk`: exact alignment of the concatenated cell arrays and remapped
   10-word chord table with `lpRunRefBandTabs` and `LpSurfChordOk`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

@[expose] public section

/-- Bundled pure hypotheses for executing Stage (c) (`lpRunRefBand`) on `(I, st)`. -/
structure LpRunRefBandFactsAt (G : Graph) (cr : PlanarCropDet) (rc2 : PlanarRectDet) : Prop where
  hRefAnn : BandRefineMapFacts ⟨G, cr.M_out, cr.outerCells⟩
  hRefRect : BandRefineMapFacts ⟨G, rc2.M_rect, rc2.rectCells⟩
  hOmPos : 0 < cr.Ω_g.length
  hx1Mem : rc2.x1 ∈ cr.Ω_g
  hyRMem : rc2.yR ∈ cr.Ω_g.rotate (planarRefBandDet cr rc2).shift
  hSlice1 : rc2.inX.length + 2 ≤ (cr.Ω_g.rotate (planarRefBandDet cr rc2).shift).idxOf rc2.yR
  hSlice2 : (cr.Ω_g.rotate (planarRefBandDet cr rc2).shift).idxOf rc2.yR + rc2.inY.length + 2 ≤
    cr.Ω_g.length
  hOmLenEq :
    let rb := planarRefBandDet cr rc2
    4 + rc2.inX.length + rb.inG1.length + rc2.inY.length + rb.inG2.length = cr.Ω_g.length
  hHoleLt : cr.hole_out < (planarRefBandDet cr rc2).M_A.F
  hOuterLt : cr.outer_out < (planarRefBandDet cr rc2).M_A.F
  hCornersLt : ∀ v ∈ [rc2.x1, rc2.xR, rc2.yR, rc2.y1], v < G.n
  hFlatLt :
    let rb := planarRefBandDet cr rc2
    ∀ v ∈ rc2.inX ++ rb.inG1 ++ rc2.inY ++ rb.inG2 ++ rc2.inR ++ rc2.inL, v < G.n
  hMA_cl : (planarRefBandDet cr rc2).M_A.IsClosed
  hB_cl : (planarRefBandDet cr rc2).B.IsClosed
  hB_F :
    let rb := planarRefBandDet cr rc2
    rb.B.F = 24 + 4 * (rc2.inX.length + rb.inG1.length + rc2.inY.length +
      rb.inG2.length + rc2.inR.length + rc2.inL.length)
  hPaste1 :
    let rb := planarRefBandDet cr rc2
    let x1_face := if h : cr.hole_out < rb.M_A.F then (rb.M_A.faceStep^[rb.shift] ⟨cr.hole_out, h⟩).1 else 0
    let p1 := lcPasteNDet rb.M_A rb.B x1_face 0
    ∃ (hx1 : x1_face < rb.M_A.F) (h0B : 0 < rb.B.F)
      (hL1 : rb.M_A.faceLength ⟨x1_face, hx1⟩ = rb.B.faceLength ⟨0, h0B⟩)
      (hS1_B : rb.B.IsSimpleFace ⟨0, h0B⟩),
      rb.M_A.IsSimpleFace ⟨x1_face, hx1⟩ ∧
      rb.M_A.faceLength ⟨x1_face, hx1⟩ = cr.Ω_g.length ∧
      p1 = (NodeMap.pasteN rb.M_A rb.B ⟨x1_face, hx1⟩ ⟨0, h0B⟩ hMA_cl hB_cl hL1 hS1_B,
        NodeMap.pasteInLN rb.M_A ⟨x1_face, hx1⟩,
        NodeMap.pasteInRN rb.M_A rb.B ⟨x1_face, hx1⟩ ⟨0, h0B⟩)
  hPaste2 :
    let rb := planarRefBandDet cr rc2
    let x1_face := if h : cr.hole_out < rb.M_A.F then (rb.M_A.faceStep^[rb.shift] ⟨cr.hole_out, h⟩).1 else 0
    let p1 := lcPasteNDet rb.M_A rb.B x1_face 0
    let p2 := lcPasteNDet p1.1 rb.M_R (p1.2.2 2) rc2.f_rect
    ∃ (hP1_cl : p1.1.IsClosed) (hMR_cl : rb.M_R.IsClosed)
      (hb2 : p1.2.2 2 < p1.1.F) (hfR : rc2.f_rect < rb.M_R.F)
      (hL2 : p1.1.faceLength ⟨p1.2.2 2, hb2⟩ = rb.M_R.faceLength ⟨rc2.f_rect, hfR⟩)
      (hS2_MR : rb.M_R.IsSimpleFace ⟨rc2.f_rect, hfR⟩),
      p1.1.IsSimpleFace ⟨p1.2.2 2, hb2⟩ ∧
      p1.2.2 16 < p1.1.F ∧ p1.2.2 20 < p1.1.F ∧
      p1.1.faceLength ⟨p1.2.2 2, hb2⟩ =
        4 + rc2.inX.length + rc2.inR.length + rc2.inY.length + rc2.inL.length ∧
      p2 = (NodeMap.pasteN p1.1 rb.M_R ⟨p1.2.2 2, hb2⟩ ⟨rc2.f_rect, hfR⟩ hP1_cl hMR_cl hL2 hS2_MR,
        NodeMap.pasteInLN p1.1 ⟨p1.2.2 2, hb2⟩,
        NodeMap.pasteInRN p1.1 rb.M_R ⟨p1.2.2 2, hb2⟩ ⟨rc2.f_rect, hfR⟩)
  hFA_A_lt : ∀ z ∈ (planarRefBandDet cr rc2).faceAs_A, z < (planarRefBandDet cr rc2).M_A.F
  hFB_A_lt : ∀ z ∈ (planarRefBandDet cr rc2).faceBs_A, z < (planarRefBandDet cr rc2).M_A.F
  hFA_R_lt : ∀ z ∈ (planarRefBandDet cr rc2).faceAs_R, z < (planarRefBandDet cr rc2).M_R.F
  hFB_R_lt : ∀ z ∈ (planarRefBandDet cr rc2).faceBs_R, z < (planarRefBandDet cr rc2).M_R.F
  hChA_lt :
    let rb := planarRefBandDet cr rc2
    let chA := lcRefineChordTabDet cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length
    ∀ k < cr.outerCells.length, ∀ s, 4 ≤ s → s < 10 → chA.getD (10 * k + s) 0 < rb.M_A.F
  hChR_lt :
    let rb := planarRefBandDet cr rc2
    let chR := lcRefineChordTabDet rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length
    ∀ k < rc2.rectCells.length, ∀ s, 4 ≤ s → s < 10 → chR.getD (10 * k + s) 0 < rb.M_R.F
  hChA_lk :
    let rb := planarRefBandDet cr rc2
    let chA := lcRefineChordTabDet cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length
    ∀ k < cr.outerCells.length,
      ∀ a ∈ (cr.outerCells.getD k emptyCell).ports,
      ∀ b ∈ (cr.outerCells.getD k emptyCell).ports,
        (a ≠ b → chordLookup10 chA k a b = rb.chordA k a b) ∧
          lpChordLookup10 chA k a b = rb.chordA k a b
  hChR_lk :
    let rb := planarRefBandDet cr rc2
    let chR := lcRefineChordTabDet rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length
    ∀ k < rc2.rectCells.length,
      ∀ a ∈ (rc2.rectCells.getD k emptyCell).ports,
      ∀ b ∈ (rc2.rectCells.getD k emptyCell).ports,
        (a ≠ b → chordLookup10 chR k a b = rb.chordR k a b) ∧
          lpChordLookup10 chR k a b = rb.chordR k a b
  /-- Each chord word of an annulus cell is at most a chord of two distinct terminals of the cell or
  at most its face `faceA`. -/
  hChA_le :
    let rb := planarRefBandDet cr rc2
    let chA := lcRefineChordTabDet cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length
    ∀ k < cr.outerCells.length, ∀ s, 4 ≤ s → s < 10 →
      (∃ a ∈ (cr.outerCells.getD k emptyCell).ports, ∃ b ∈ (cr.outerCells.getD k emptyCell).ports,
        a ≠ b ∧ chA.getD (10 * k + s) 0 ≤ rb.chordA k a b) ∨
      chA.getD (10 * k + s) 0 ≤ rb.faceAs_A.getD k 0
  /-- The same bound for the cells of the rectangle. -/
  hChR_le :
    let rb := planarRefBandDet cr rc2
    let chR := lcRefineChordTabDet rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length
    ∀ k < rc2.rectCells.length, ∀ s, 4 ≤ s → s < 10 →
      (∃ a ∈ (rc2.rectCells.getD k emptyCell).ports, ∃ b ∈ (rc2.rectCells.getD k emptyCell).ports,
        a ≠ b ∧ chR.getD (10 * k + s) 0 ≤ rb.chordR k a b) ∨
      chR.getD (10 * k + s) 0 ≤ rb.faceAs_R.getD k 0
  /-- The chords of the band are flags of the pasted map. -/
  hSurfChLt :
    let rb := planarRefBandDet cr rc2
    ∀ k < rb.surfCells.length, ∀ a ∈ (rb.surfCells.getD k emptyCell).ports,
      ∀ b ∈ (rb.surfCells.getD k emptyCell).ports, a ≠ b → rb.surfChord k a b < rb.M_ref.F
  /-- The faces `faceA` of the band are flags of the pasted map. -/
  hSurfFaLt :
    let rb := planarRefBandDet cr rc2
    ∀ k < rb.surfCells.length, rb.surfFaceAs.getD k 0 < rb.M_ref.F

/-- Stage (c) facts specialized to `planarCropDet I` and `planarRectDet I (planarCropDet I) st`. -/
abbrev LpRunRefBandFacts (I : Lemma107PlanarInput) (st : PlanarStripOut) : Prop :=
  LpRunRefBandFactsAt I.S.graph (planarCropDet I) (planarRectDet I (planarCropDet I) st)

end

/-! ## Private Helpers for Pure Stage 3 Facts -/

private lemma pasteSimpleFace_inR_isSimpleFace {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₁ : M₁.IsSimpleFace x₁) (hS₂ : M₂.IsSimpleFace x₂)
    {f : Fin M₂.F} (hf : ¬ M₂.SameFace x₂ f) (hSf : M₂.IsSimpleFace f) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).IsSimpleFace
      (Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ f hf) := by
  let P := M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂
  let inL := Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂
  let inR := Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂
  obtain ⟨_, hSFR, hSFLR⟩ := pasteFace_sameFace_characterization h1 h2 hL hS₂
  obtain ⟨_, hSVR, _⟩ := pasteFace_sameVertex_characterization h1 h2 hL hS₁ hS₂
  have hL_eq := Map.pasteInL_eq M₁ M₂ x₁ x₂ h1 h2 hL hS₂
  have hR_eq := Map.pasteInR_eq M₁ M₂ x₁ x₂ h1 h2 hL hS₂
  have hstepR : ∀ z hz, P.faceStep (inR z hz) =
      inR (M₂.faceStep z) (fun h => hz (h.trans (M₂.sameFace_faceStep z).symm)) := fun z hz => by
    unfold Map.faceStep; rw [Map.pasteFace_t0_R, Map.pasteFace_t1_R]
  have hiterR : ∀ n, P.faceStep^[n] (inR f hf) =
      inR (M₂.faceStep^[n] f) (fun h => hf (h.trans (M₂.sameFace_faceStep_iterate f n).symm)) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hstepR]
      dsimp only [inR]; rw [hR_eq, hR_eq]
      congr 1; exact congrArg Sum.inr (Subtype.ext (Function.iterate_succ_apply' M₂.faceStep n f).symm)
  have hflR : P.faceLength (inR f hf) = M₂.faceLength f := by
    unfold Map.faceLength; rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n; change P.faceStep^[n] (inR f hf) = inR f hf ↔ M₂.faceStep^[n] f = f
    rw [hiterR n]
    exact ⟨fun hEq => by
        dsimp only [inR] at hEq; rw [hR_eq, hR_eq] at hEq
        exact congrArg Subtype.val (Sum.inr.inj ((Map.pasteEquiv M₁ M₂ x₁ x₂).symm.injective hEq)),
      fun hEq => by
        dsimp only [inR]; rw [hR_eq, hR_eq]
        have hsub : (⟨M₂.faceStep^[n] f, fun h => hf (h.trans (M₂.sameFace_faceStep_iterate f n).symm)⟩ :
            { z : Fin M₂.F // ¬ M₂.SameFace x₂ z }) = ⟨f, hf⟩ := Subtype.ext hEq
        rw [hsub]⟩
  refine ⟨fun z hzf hzt2 => ?_, fun i j hij => ?_⟩
  · rcases he : Map.pasteEquiv M₁ M₂ x₁ x₂ z with p | p
    · have hz : z = inL p.1 p.2 := by
        dsimp only [inL]; rw [hL_eq, ← he, Equiv.symm_apply_apply]
      rw [hz] at hzf; exact hSFLR p.1 p.2 f hf hzf.symm
    · have hz : z = inR p.1 p.2 := by
        dsimp only [inR]; rw [hR_eq, ← he, Equiv.symm_apply_apply]
      rw [hz] at hzf hzt2
      have h1f := (hSFR f hf p.1 p.2).mp hzf
      by_cases h2x : M₂.SameFace x₂ (M₂.t2 p.1)
      · let w := (Map.faceBij h1 h2 x₁ x₂ hL).symm ⟨M₂.t2 p.1, h2x⟩
        rw [Map.pasteFace_t2_R_toL h1 h2 hL hS₂ p.1 p.2 h2x (hS₁.1 w.1 w.2)] at hzt2
        exact hSFLR _ _ f hf hzt2.symm
      · rw [Map.pasteFace_t2_R_out h1 h2 hL hS₂ p.1 p.2 h2x] at hzt2
        exact hSf.1 p.1 h1f ((hSFR f hf _ _).mp hzt2)
  · rw [hiterR i.1, hiterR j.1] at hij
    have := hSf.2 ⟨i.1, hflR ▸ i.2⟩ ⟨j.1, hflR ▸ j.2⟩ ((hSVR _ _ _ _).mp hij)
    exact Fin.ext (Fin.mk.inj this)

private lemma planarBandSkelDet_F (c0 c1 c2 c3 : ℕ) (inX inG1 inY inG2 inR inL : List ℕ) :
    (planarBandSkelDet c0 c1 c2 c3 inX inG1 inY inG2 inR inL).F =
      24 + 4 * (inX.length + inG1.length + inY.length + inG2.length + inR.length + inL.length) := by
  unfold planarBandSkelDet mkBandSkelDet
  rw [subEdgesDet_F]
  have hfl : ((mkEdgeSubList (mkBaseNodeMapDet planarBaseMap planarBaseVCls [c0, c1, c2, c3])
      [inX, inG1, inY, inG2, inR, inL] (by simp)).flatMap Prod.snd).length =
      inX.length + inG1.length + inY.length + inG2.length + inR.length + inL.length := by
    simp [mkEdgeSubList, List.ofFn_succ]
    wr_omega
  rw [hfl]

public theorem lpRunRefBand_det_fields (cr : PlanarCropDet) (rc2 : PlanarRectDet) :
    let rb := planarRefBandDet cr rc2
    let x1_face := if h : cr.hole_out < rb.M_A.F then (rb.M_A.faceStep^[rb.shift] ⟨cr.hole_out, h⟩).1 else 0
    let p1 := lcPasteNDet rb.M_A rb.B x1_face 0
    let p2 := lcPasteNDet p1.1 rb.M_R (p1.2.2 2) rc2.f_rect
    rb.M_A = refineOrdCellsDet cr.M_out cr.outerCells cr.outerCells.length ∧
    rb.faceAs_A = lcRefineFaceAs cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length ∧
    rb.faceBs_A = lcRefineFaceBs cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length ∧
    rb.chordA = lcRefineChordFn cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length ∧
    rb.M_R = refineOrdCellsDet rc2.M_rect rc2.rectCells rc2.rectCells.length ∧
    rb.faceAs_R = lcRefineFaceAs rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length ∧
    rb.faceBs_R = lcRefineFaceBs rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length ∧
    rb.chordR = lcRefineChordFn rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length ∧
    rb.shift = cr.Ω_g.idxOf rc2.x1 ∧
    rb.inG1 = lcSlice (cr.Ω_g.rotate rb.shift) (rc2.inX.length + 2) ((cr.Ω_g.rotate rb.shift).idxOf rc2.yR) ∧
    rb.inG2 = (cr.Ω_g.rotate rb.shift).drop (((cr.Ω_g.rotate rb.shift).idxOf rc2.yR) + rc2.inY.length + 2) ∧
    rb.B = planarBandSkelDet rc2.x1 rc2.xR rc2.yR rc2.y1 rc2.inX rb.inG1 rc2.inY rb.inG2 rc2.inR rc2.inL ∧
    rb.M_ref = p2.1 ∧
    rb.outer_ref = p2.2.1 (p1.2.1 cr.outer_out) ∧
    rb.f_open1 = p2.2.1 (p1.2.2 16) ∧
    rb.f_open2 = p2.2.1 (p1.2.2 20) ∧
    rb.surfCells =
      ((List.range cr.outerCells.length).map fun k =>
        let c := cr.outerCells.getD k emptyCell
        { c with face := p2.2.1 (p1.2.1 (rb.faceAs_A.getD k 0)) }) ++
      ((List.range rc2.rectCells.length).map fun k =>
        let c := rc2.rectCells.getD k emptyCell
        { c with face := p2.2.2 (rb.faceAs_R.getD k 0) }) ∧
    rb.surfFaceAs = rb.faceAs_A.map (fun z => p2.2.1 (p1.2.1 z)) ++ rb.faceAs_R.map p2.2.2 ∧
    rb.surfFaceBs = rb.faceBs_A.map (fun z => p2.2.1 (p1.2.1 z)) ++ rb.faceBs_R.map p2.2.2 ∧
    rb.surfChord = (fun k a b =>
      if k < cr.outerCells.length then p2.2.1 (p1.2.1 (rb.chordA k a b))
      else p2.2.2 (rb.chordR (k - cr.outerCells.length) a b)) := by
  dsimp only
  have hMA : (planarRefBandDet cr rc2).M_A = refineOrdCellsDet cr.M_out cr.outerCells cr.outerCells.length := rfl
  have hFA : (planarRefBandDet cr rc2).faceAs_A = lcRefineFaceAs cr.M_out.F (planarRefBandDet cr rc2).M_A cr.outerCells cr.outerCells.length := by rw [hMA]; rfl
  have hFB : (planarRefBandDet cr rc2).faceBs_A = lcRefineFaceBs cr.M_out.F (planarRefBandDet cr rc2).M_A cr.outerCells cr.outerCells.length := by rw [hMA]; rfl
  have hCA : (planarRefBandDet cr rc2).chordA = lcRefineChordFn cr.M_out.F (planarRefBandDet cr rc2).M_A cr.outerCells cr.outerCells.length := by rw [hMA]; rfl
  have hMR : (planarRefBandDet cr rc2).M_R = refineOrdCellsDet rc2.M_rect rc2.rectCells rc2.rectCells.length := rfl
  have hFR : (planarRefBandDet cr rc2).faceAs_R = lcRefineFaceAs rc2.M_rect.F (planarRefBandDet cr rc2).M_R rc2.rectCells rc2.rectCells.length := by rw [hMR]; rfl
  have hFBR : (planarRefBandDet cr rc2).faceBs_R = lcRefineFaceBs rc2.M_rect.F (planarRefBandDet cr rc2).M_R rc2.rectCells rc2.rectCells.length := by rw [hMR]; rfl
  have hCR : (planarRefBandDet cr rc2).chordR = lcRefineChordFn rc2.M_rect.F (planarRefBandDet cr rc2).M_R rc2.rectCells rc2.rectCells.length := by rw [hMR]; rfl
  have hsh : (planarRefBandDet cr rc2).shift = cr.Ω_g.idxOf rc2.x1 := rfl
  have hG1 : (planarRefBandDet cr rc2).inG1 = lcSlice (cr.Ω_g.rotate (planarRefBandDet cr rc2).shift) (rc2.inX.length + 2) ((cr.Ω_g.rotate (planarRefBandDet cr rc2).shift).idxOf rc2.yR) := by rw [hsh]; rfl
  have hG2 : (planarRefBandDet cr rc2).inG2 = (cr.Ω_g.rotate (planarRefBandDet cr rc2).shift).drop (((cr.Ω_g.rotate (planarRefBandDet cr rc2).shift).idxOf rc2.yR) + rc2.inY.length + 2) := by rw [hsh]; rfl
  have hB : (planarRefBandDet cr rc2).B = planarBandSkelDet rc2.x1 rc2.xR rc2.yR rc2.y1 rc2.inX (planarRefBandDet cr rc2).inG1 rc2.inY (planarRefBandDet cr rc2).inG2 rc2.inR rc2.inL := by rw [hG1, hG2, hsh]; rfl
  refine ⟨hMA, hFA, hFB, hCA, hMR, hFR, hFBR, hCR, hsh, hG1, hG2, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hFA, hFR, hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hFA, hFR, hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hFB, hFBR, hMA, hB, hMR, hG1, hG2, hsh]; rfl
  · rw [hCA, hCR, hMA, hB, hMR, hG1, hG2, hsh]; rfl

set_option maxHeartbeats 800000 in
/-- Core Stage (c) facts proof on opaque `cr` and `rc2`, avoiding `whnf` on `planarCropDet` and
`planarRectDet`. -/
private theorem lpRunRefBandFacts_aux (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (cc : PlanarCropCert I) {st : PlanarStripOut}
    (cr : PlanarCropDet) (rc2 : PlanarRectDet)
    (hM_out_eq : cr.M_out = cc.rc.M_out)
    (houter_out_eq : cr.outer_out = cc.rc.outer_out.1)
    (hhole_out_eq : cr.hole_out = cc.rc.hole_out.1)
    (houterCells_eq : cr.outerCells = cc.rc.outerCells)
    (hΩ_eq : cr.Ω_g = cc.rc.Ω_g)
    (houter_ports_lt : ∀ c ∈ cr.outerCells, ∀ a ∈ c.ports, a < I.S.graph.n)
    (sel : Fin (8 * I.n) → Fin I.r)
    (st_drawn : DrawnIsolatedStrip cc.rc.S_g (stripZ cc.rc.S_g st.M_Z) (8 * I.n) (bandStep_8n_ge2 cc.hn))
    (hZg_card : (stripZ cc.rc.S_g st.M_Z).card ≤ Wall.lemma106A I.p)
    (hZg_props : ∀ z ∈ stripZ cc.rc.S_g st.M_Z, z < cc.rc.S_g.graph.n ∧ z ∉ cc.rc.S_g.sites ∧
      z ∉ (cc.rc.C_sub ⟨I.c + 1 + (I.p + 17), by simp [Wall.lemma106L]; wr_omega⟩).verts ∧
      z ∉ (cc.rc.T_g.outerSubgraph cc.rc.arcChoice_g (cc.rc.T_g.fullTrace cc.rc.hR_g (cc.rc.hN_g.grounded ⟨I.c + 1 + (I.p + 17), by simp [Wall.lemma106L]; wr_omega⟩) (cc.rc.hN_g.avoids_center ⟨I.c + 1 + (I.p + 17), by simp [Wall.lemma106L]; wr_omega⟩))).verts)
    (hsel_mono : StrictMono sel)
    (hst_paths : ∀ k : Fin (8 * I.n), (st_drawn.rails k).IsPathIn cc.rc.S_g.graph {v | v < cc.rc.S_g.graph.n} {e | e < cc.rc.S_g.graph.m})
    (hst_orig : ∀ k : Fin (8 * I.n),
      let q := letterPath I.L I.r 0 (sel k).1
      let bX := cc.bRay (I.blk ⟨(sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
      let bY := cc.bRay (I.blk ⟨2 * I.r - 1 - (sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
      let P_sub_k := pullPath cc.rc.vInv cc.rc.eInv (q.subpath bX (q.verts.length - 1 - bY))
      (st_drawn.rails k).verts = P_sub_k.verts ∧ (st_drawn.rails k).first = P_sub_k.first ∧ (st_drawn.rails k).last = P_sub_k.last)
    (hX'_sub : st_drawn.X'.Sublist ((planarCropBankX (lemma107Planar_r_pos cc.hn cc.hr) I.P I.blk cc.rc.Ω_g cc.bRay).map cc.rc.vInv))
    (hY'_sub : st_drawn.Y'.Sublist ((planarCropBankY (lemma107Planar_r_pos cc.hn cc.hr) I.P I.blk cc.rc.Ω_g cc.bRay).map cc.rc.vInv))
    (hgd_miss : ∀ (j : Fin I.Gd.length) (a b : Fin I.K),
      (I.Gd[j]).first = (I.P a).first → (I.Gd[j]).last = (I.P b).first →
      ∀ u ∈ (pullPath cc.rc.vInv cc.rc.eInv ((I.Gd[j]).subpath (cc.bRay a) ((I.Gd[j]).verts.length - 1 - cc.bRay b))).verts,
        u ∉ st_drawn.V_st)
    (rcert : PlanarRectCert cc (stripZ cc.rc.S_g st.M_Z) st_drawn rc2)
    (hSurfChLt : ∀ k < (planarRefBandDet cr rc2).surfCells.length,
      ∀ a ∈ ((planarRefBandDet cr rc2).surfCells.getD k emptyCell).ports,
      ∀ b ∈ ((planarRefBandDet cr rc2).surfCells.getD k emptyCell).ports, a ≠ b →
        (planarRefBandDet cr rc2).surfChord k a b < (planarRefBandDet cr rc2).M_ref.F)
    (hSurfFaLt : ∀ k < (planarRefBandDet cr rc2).surfCells.length,
      (planarRefBandDet cr rc2).surfFaceAs.getD k 0 < (planarRefBandDet cr rc2).M_ref.F) :
    LpRunRefBandFactsAt I.S.graph cr rc2 := by
  classical
  obtain ⟨-, hn, hS, -, hCyl, hs, hc, hP, hc_room, hr, hblk, hL, hlink, hout, hgap, hin⟩ := hpre
  let rb := planarRefBandDet cr rc2
  let Z_g := stripZ cc.rc.S_g st.M_Z
  obtain ⟨ms_out, hms_out_eq, hkeep_out, hcl_out⟩ := letterRefineAnnulus_det cc.rc
  let ms_out_sfs : MultiCellStepSfs { toNodeMap := cc.rc.M_out, real := fun _ => false } cc.rc.outerCells :=
    ⟨ms_out, hkeep_out.1, hkeep_out.2.1, hkeep_out.2.2⟩
  obtain ⟨ms_r, hms_r_eq, hcl_r⟩ := letterRefineRect_det cc.rc rcert.rect
  obtain ⟨G, inG1, inG2, shift, skel, rb_m, Γ1, Γ2, _, _, _, _, _, _, _, hrot, _, _, _, _, _, _,
    _, _, _, hskel_B, hskel_0, hskel_2, hskel_16, hskel_20, ⟨refExp⟩, _, _, _⟩ :=
    PlanarGiven.ofChoices_detSkel cc.hn hS I.T I.hR hCyl I.arcChoice cc.hs I.hN I.P hP
      ⟨I.c, hc⟩ cc.hc_room I.r cc.hr I.blk hblk I.L I.Gd I.gpairs hL hlink hout I.nG I.gap hgap hin
      cc.rc cc.hM_out_node cc.hrings cc.bRay cc.hbRay Z_g sel st_drawn
      hZg_card hZg_props hsel_mono hst_paths hst_orig hX'_sub hY'_sub hgd_miss
      rcert.rect ms_out_sfs ms_r
  obtain ⟨hMA_f, hFA_f, hFB_f, hCA_f, hMR_f, hFR_f, hFBR_f, hCR_f, hsh_f, hG1_f, hG2_f, hB_f,
    _, _, _, _, _, _, _, _⟩ := lpRunRefBand_det_fields cr rc2
  have hM_A_eq : rb.M_A = ms_out.M'.toNodeMap := by
    rw [hMA_f, refineOrdCellsDet_self, hM_out_eq, houterCells_eq, hms_out_eq]
  have hM_R_eq : rb.M_R = ms_r.M'.toNodeMap := by
    rw [hMR_f, refineOrdCellsDet_self, rcert.hM_rect, rcert.hrectCells, hms_r_eq]
  -- 1. `BandRefineMapFacts` for annulus and rectangle.
  have hRefAnn : BandRefineMapFacts ⟨I.S.graph, cr.M_out, cr.outerCells⟩ := by
    refine ⟨?_, ?_, ?_, houter_ports_lt⟩
    · dsimp only; rw [hM_out_eq]; exact cc.rc.hM_out_valid
    · dsimp only; rw [hM_out_eq, houterCells_eq]
      intro c hc'; obtain ⟨hnd, _, _, hf, happ, _, _⟩ := cc.rc.houterCells_props c hc'
      exact ⟨hnd, cc.rc.houterCells_ord c hc', hf, happ⟩
    · dsimp only; rw [hM_out_eq, houterCells_eq]; exact cc.rc.houterCells_disj
  obtain ⟨hMr_val, _, _, _, _, _, _, _, _, hcsr_props, hcsr_disj, _⟩ :=
    rectMapLift_props cc.rc rcert.rect
  have hRefRect : BandRefineMapFacts ⟨I.S.graph, rc2.M_rect, rc2.rectCells⟩ := by
    have hrect_eq : (⟨I.S.graph, rc2.M_rect, rc2.rectCells⟩ : BandRefineMapInput) =
        ⟨I.S.graph, rectMapLift cc.rc rcert.rect, liftRectCells cc.rc rcert.rect⟩ := by
      congr 1; exact rcert.hM_rect; exact rcert.hrectCells
    rw [hrect_eq]
    refine ⟨hMr_val, fun c hc' => ?_, hcsr_disj, fun c hc' a ha => ?_⟩
    · obtain ⟨hnd, hle, _, _, hf, happ, _⟩ := hcsr_props c hc'
      exact ⟨hnd, hle, hf, happ⟩
    · obtain ⟨_, _, hpcv, hcv, _, _, _⟩ := hcsr_props c hc'
      obtain ⟨u, hu, rfl⟩ := hcv a (hpcv a ha)
      exact cc.rc.emb.hv_lt u (st_drawn.hV_sub (rcert.rect.hV_sub_st hu)).1
  -- 2. Rotation and gap alignment.
  obtain ⟨hshift_mod, hinG1_sp, hinG2_sp⟩ := rotate_nodup_split cc.rc.hΩ_nd hrot
  have hshift_det : rb.shift = cc.rc.Ω_g.idxOf (cc.rc.emb.vEmb rcert.rect.x1) := by
    rw [hsh_f, hΩ_eq, rcert.hx1]
  have hinG1_eq : rb.inG1 = inG1 := by
    rw [hG1_f, hshift_det, hΩ_eq, rcert.hyR, rcert.hinX]; exact hinG1_sp
  have hinG2_eq : rb.inG2 = inG2 := by
    rw [hG2_f, hshift_det, hΩ_eq, rcert.hyR, rcert.hinY]; exact hinG2_sp
  have hB_eq : rb.B = skel.B := by
    rw [hB_f, rcert.hx1, rcert.hxR, rcert.hyR, rcert.hy1, rcert.hinX, hinG1_eq, rcert.hinY,
      hinG2_eq, rcert.hinR, rcert.hinL, hskel_B]
  have hOmLenEq : 4 + rc2.inX.length + rb.inG1.length + rc2.inY.length + rb.inG2.length =
      cr.Ω_g.length := by
    have hlen := congrArg List.length hrot
    simp only [List.length_rotate, List.length_append, List.length_singleton] at hlen
    rw [hΩ_eq, rcert.hinX, rcert.hinY, hinG1_eq, hinG2_eq]; wr_omega
  have hOmPos : 0 < cr.Ω_g.length := by wr_omega
  have hrot_det : cr.Ω_g.rotate rb.shift =
      [rc2.x1] ++ rc2.inX ++ [rc2.xR] ++ rb.inG1 ++ [rc2.yR] ++ rc2.inY ++ [rc2.y1] ++ rb.inG2 := by
    rw [hΩ_eq, hshift_det, ← hshift_mod, List.rotate_mod, hrot,
      rcert.hx1, rcert.hxR, rcert.hyR, rcert.hy1, rcert.hinX, rcert.hinY, hinG1_eq, hinG2_eq]
  have hx1Mem : rc2.x1 ∈ cr.Ω_g := List.mem_rotate.mp (by rw [hrot_det]; simp)
  have hyRMem : rc2.yR ∈ cr.Ω_g.rotate rb.shift := by rw [hrot_det]; simp
  have hiYR_eq : (cr.Ω_g.rotate rb.shift).idxOf rc2.yR = rc2.inX.length + 2 + rb.inG1.length := by
    have hnd : (cr.Ω_g.rotate rb.shift).Nodup := List.nodup_rotate.mpr (hΩ_eq ▸ cc.rc.hΩ_nd)
    have hL2 : cr.Ω_g.rotate rb.shift =
        (([rc2.x1] ++ rc2.inX ++ [rc2.xR]) ++ rb.inG1) ++ (rc2.yR :: (rc2.inY ++ [rc2.y1] ++ rb.inG2)) := by
      rw [hrot_det]; simp [List.append_assoc]
    have hlt : rc2.inX.length + 2 + rb.inG1.length < (cr.Ω_g.rotate rb.shift).length := by
      rw [hL2]; simp; wr_omega
    have hget : (cr.Ω_g.rotate rb.shift)[rc2.inX.length + 2 + rb.inG1.length]'hlt = rc2.yR := by
      have h1 : (([rc2.x1] ++ rc2.inX ++ [rc2.xR]) ++ rb.inG1).length =
          rc2.inX.length + 2 + rb.inG1.length := by simp; wr_omega
      have h2 := List.getElem_append_right (as := ([rc2.x1] ++ rc2.inX ++ [rc2.xR]) ++ rb.inG1)
        (bs := rc2.yR :: (rc2.inY ++ [rc2.y1] ++ rb.inG2))
        (i := rc2.inX.length + 2 + rb.inG1.length) (h₁ := by wr_omega) (h₂ := by rw [hL2] at hlt; exact hlt)
      simp only [h1, Nat.sub_self, List.getElem_cons_zero] at h2
      simpa [hL2] using h2
    exact (List.Nodup.idxOf_getElem hnd (i := rc2.inX.length + 2 + rb.inG1.length) hlt).symm ▸
      congrArg (List.idxOf · (cr.Ω_g.rotate rb.shift)) hget.symm
  have hSlice1 : rc2.inX.length + 2 ≤ (cr.Ω_g.rotate rb.shift).idxOf rc2.yR := by wr_omega
  have hSlice2 : (cr.Ω_g.rotate rb.shift).idxOf rc2.yR + rc2.inY.length + 2 ≤ cr.Ω_g.length := by
    wr_omega
  -- 3. Vertex `< I.S.graph.n` bounds for corners and skeleton edge lists.
  have hΩ_lt : ∀ v ∈ cr.Ω_g, v < I.S.graph.n := fun v hv => by
    rw [hΩ_eq] at hv
    have hv_inner : v ∈ (I.T.innerSubgraph I.arcChoice cc.rc.Γ_g).verts :=
      Or.inl (Or.inl ((cc.rc.hΩ_track v).mp hv))
    obtain ⟨u, hu, rfl⟩ := (cc.rc.emb.hv_img v).mp hv_inner
    exact cc.rc.emb.hv_lt u hu
  have hRectFace_lt : ∀ v ∈ rc2.inR ++ rc2.inL, v < I.S.graph.n := fun v hv => by
    have hmem : v ∈ rc2.inR ∨ v ∈ rc2.inL := List.mem_append.mp hv
    rw [rcert.hinR, rcert.hinL] at hmem
    obtain ⟨u, hu, rfl⟩ : ∃ u, (u ∈ rcert.rect.inR ∨ u ∈ rcert.rect.inL) ∧ cc.rc.emb.vEmb u = v := by
      rcases hmem with h | h
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h; exact ⟨u, Or.inl hu, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h; exact ⟨u, Or.inr hu, rfl⟩
    have hm : some u ∈ rcert.rect.M_rect.faceLabs rcert.rect.f_rect := by
      rw [rcert.rect.hf_labs]; apply List.mem_map_of_mem; rcases hu with h | h <;> simp [h]
    simp only [NodeMap.faceLabs, List.mem_map] at hm
    obtain ⟨z, _, hz⟩ := hm
    have hu_n : u < cc.rc.S_g.graph.n := (st_drawn.hV_sub (rcert.rect.hV_sub_st (rcert.rect.hnodes_sub u ⟨z, hz⟩))).1
    exact cc.rc.emb.hv_lt u hu_n
  have hCornersLt : ∀ v ∈ [rc2.x1, rc2.xR, rc2.yR, rc2.y1], v < I.S.graph.n := fun v hv => by
    apply hΩ_lt; apply List.mem_rotate.mp; rw [hrot_det]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp
  have hFlatLt : ∀ v ∈ rc2.inX ++ rb.inG1 ++ rc2.inY ++ rb.inG2 ++ rc2.inR ++ rc2.inL,
      v < I.S.graph.n := fun v hv => by
    simp only [List.mem_append] at hv
    rcases hv with (((((h | h) | h) | h) | h) | h)
    · exact hΩ_lt v (List.mem_rotate.mp (by rw [hrot_det]; simp [h]))
    · exact hΩ_lt v (List.mem_rotate.mp (by rw [hrot_det]; simp [h]))
    · exact hΩ_lt v (List.mem_rotate.mp (by rw [hrot_det]; simp [h]))
    · exact hΩ_lt v (List.mem_rotate.mp (by rw [hrot_det]; simp [h]))
    · exact hRectFace_lt v (List.mem_append_left _ h)
    · exact hRectFace_lt v (List.mem_append_right _ h)
  -- 4. Paste 1 & Paste 2 facts.
  let M_A := ms_out.M'.toNodeMap
  let holeA : Fin M_A.F := ⟨cc.rc.hole_out.1, Nat.lt_of_lt_of_le cc.rc.hole_out.2 ms_out.hF⟩
  let x1_math : Fin M_A.F := M_A.faceStep^[shift] holeA
  have hHoleLt : cr.hole_out < rb.M_A.F := by rw [hM_A_eq, hhole_out_eq]; exact holeA.2
  have hOuterLt : cr.outer_out < rb.M_A.F := by
    rw [hM_A_eq, houter_out_eq]; exact Nat.lt_of_lt_of_le cc.rc.outer_out.2 ms_out.hF
  have hfl_holeA : M_A.faceLength holeA = cc.rc.Ω_g.length := by
    have hfl_eq : M_A.faceLength x1_math = skel.B.faceLength skel.b₁ := refExp.hL1
    have hfl_x1 : M_A.faceLength x1_math = M_A.faceLength holeA :=
      refExp.h1.faceLength_eq_of_sameFace (M_A.toMap.sameFace_faceStep_iterate holeA shift)
    have hfl_b1 : skel.B.faceLength skel.b₁ = cc.rc.Ω_g.length := by
      have hbl := congrArg List.length skel.hlb1
      have hrl := congrArg List.length hrot
      simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn,
        List.length_rotate, List.length_append, List.length_singleton] at hbl hrl
      wr_omega
    exact hfl_x1.symm.trans (hfl_eq.trans hfl_b1)
  have hx1_iter : M_A.faceStep^[rb.shift] holeA = x1_math := by
    dsimp only [x1_math]
    rw [hshift_det, ← hshift_mod, ← hfl_holeA, M_A.toMap.faceStep_iterate_mod_faceLength]
  have hx1_val : (if h : cr.hole_out < rb.M_A.F then
      (rb.M_A.faceStep^[rb.shift] ⟨cr.hole_out, h⟩).1 else 0) = x1_math.1 := by
    rw [dite_eq_left hHoleLt]
    have hhole_lt' : cr.hole_out < M_A.F := (congrArg (fun M : NodeMap => M.F) hM_A_eq) ▸ hHoleLt
    have hfin : (⟨cr.hole_out, hhole_lt'⟩ : Fin M_A.F) = holeA := Fin.ext hhole_out_eq
    have hstep_eq : (rb.M_A.faceStep^[rb.shift] ⟨cr.hole_out, hHoleLt⟩).1 =
        (M_A.faceStep^[rb.shift] ⟨cr.hole_out, hhole_lt'⟩).1 := by
      revert hHoleLt; rw [hM_A_eq]; intro _; rfl
    rw [hstep_eq, hfin, hx1_iter]
  have hMA_cl : rb.M_A.IsClosed := hM_A_eq ▸ refExp.h1
  have hB_cl : rb.B.IsClosed := hB_eq ▸ refExp.hB
  have hB_F : rb.B.F = 24 + 4 * (rc2.inX.length + rb.inG1.length + rc2.inY.length +
      rb.inG2.length + rc2.inR.length + rc2.inL.length) := by
    rw [hB_f]; exact planarBandSkelDet_F _ _ _ _ _ _ _ _ _ _
  have hhole_unt : ∀ c ∈ cc.rc.outerCells, ∀ hcf : c.face < (letterBM cc.rc.M_out).F,
      ¬ (letterBM cc.rc.M_out).SameFace ⟨c.face, hcf⟩ cc.rc.hole_out :=
    fun c hc hcf => (cc.rc.houterCells_props c hc).2.2.2.choose_spec.2.2
  have hS1_math : M_A.IsSimpleFace x1_math :=
    isSimpleFace_rotate' ms_out.valid.1 (ms_out.untouched_isSimpleFace hhole_unt cc.rc.hM_out_hole_simple) shift
  have hPaste1_core :
      let x1_face := if h : cr.hole_out < rb.M_A.F then (rb.M_A.faceStep^[rb.shift] ⟨cr.hole_out, h⟩).1 else 0
      let p1 := lcPasteNDet rb.M_A rb.B x1_face 0
      ∃ (hx1 : x1_face < rb.M_A.F) (h0B : 0 < rb.B.F)
        (hL1 : rb.M_A.faceLength ⟨x1_face, hx1⟩ = rb.B.faceLength ⟨0, h0B⟩)
        (hS1_B : rb.B.IsSimpleFace ⟨0, h0B⟩),
        rb.M_A.IsSimpleFace ⟨x1_face, hx1⟩ ∧
        rb.M_A.faceLength ⟨x1_face, hx1⟩ = cr.Ω_g.length ∧
        p1 = (NodeMap.pasteN rb.M_A rb.B ⟨x1_face, hx1⟩ ⟨0, h0B⟩ hMA_cl hB_cl hL1 hS1_B,
          NodeMap.pasteInLN rb.M_A ⟨x1_face, hx1⟩,
          NodeMap.pasteInRN rb.M_A rb.B ⟨x1_face, hx1⟩ ⟨0, h0B⟩) := by
    dsimp only
    rw [hx1_val]
    have hx1 : x1_math.1 < rb.M_A.F := hM_A_eq ▸ x1_math.2
    have h0B : 0 < rb.B.F := by rw [hB_F]; wr_omega
    have hMA_fl : rb.M_A.faceLength ⟨x1_math.1, hx1⟩ = M_A.faceLength x1_math := by
      revert hx1; rw [hM_A_eq]; intro _; rfl
    have hB_fl : rb.B.faceLength ⟨0, h0B⟩ = skel.B.faceLength skel.b₁ := by
      revert h0B; rw [hB_eq]; intro h0B
      exact congrArg skel.B.faceLength (Fin.ext hskel_0.symm)
    have hL1 : rb.M_A.faceLength ⟨x1_math.1, hx1⟩ = rb.B.faceLength ⟨0, h0B⟩ := by
      rw [hMA_fl, hB_fl]; exact refExp.hL1
    have hS1_A : rb.M_A.IsSimpleFace ⟨x1_math.1, hx1⟩ := by
      clear hMA_fl hL1; revert hx1; rw [hM_A_eq]; intro hx1
      have hfin : (⟨x1_math.1, hx1⟩ : Fin M_A.F) = x1_math := Fin.ext rfl
      rw [hfin]; exact hS1_math
    have hS1_B : rb.B.IsSimpleFace ⟨0, h0B⟩ := by
      clear hB_fl hL1; revert h0B; rw [hB_eq]; intro h0B
      have h0eq : (⟨0, h0B⟩ : Fin skel.B.F) = skel.b₁ := Fin.ext hskel_0.symm
      rw [h0eq]; exact skel.hSb₁
    have hfl1_eq : rb.M_A.faceLength ⟨x1_math.1, hx1⟩ = cr.Ω_g.length := by
      rw [hMA_fl, hΩ_eq, ← hfl_holeA]
      exact refExp.h1.faceLength_eq_of_sameFace (M_A.toMap.sameFace_faceStep_iterate holeA shift)
    exact ⟨hx1, h0B, hL1, hS1_B, hS1_A, hfl1_eq,
      lcPasteNDet_eq hMA_cl hB_cl hL1 hS1_B⟩
  -- Paste 2 via `P1_math ≃ P1_det = p1.1`.
  let P1_math := M_A.pasteSimpleFace skel.B x1_math skel.b₁ refExp.h1 refExp.hB refExp.hL1 refExp.hSb1
  let b2_math : Fin P1_math.F := Map.pasteInR M_A.toMap skel.B.toMap x1_math skel.b₁
    refExp.h1 refExp.hB refExp.hL1 refExp.hSb1 skel.b₂ skel.hb12
  let op1_math : Fin P1_math.F := Map.pasteInR M_A.toMap skel.B.toMap x1_math skel.b₁
    refExp.h1 refExp.hB refExp.hL1 refExp.hSb1 skel.f_op1 skel.hb1_op1
  let op2_math : Fin P1_math.F := Map.pasteInR M_A.toMap skel.B.toMap x1_math skel.b₁
    refExp.h1 refExp.hB refExp.hL1 refExp.hSb1 skel.f_op2 skel.hb1_op2
  let P1_det := NodeMap.pasteN M_A skel.B x1_math skel.b₁ refExp.h1 refExp.hB refExp.hL1 refExp.hSb1
  let e1 : NodeMapIso P1_math P1_det :=
    pasteN_iso M_A skel.B x1_math skel.b₁ refExp.h1 refExp.hB refExp.hL1 refExp.hSb1
  let b2_det : Fin P1_det.F := e1.e b2_math
  have hb2_det_val : b2_det.1 = NodeMap.pasteInRN M_A skel.B x1_math skel.b₁ 2 := by
    have h := pasteN_iso_inR M_A skel.B x1_math skel.b₁ refExp.h1 refExp.hB refExp.hL1 refExp.hSb1
      skel.b₂ skel.hb12
    rw [hskel_2] at h; exact h
  have hop1_det_val : (e1.e op1_math).1 = NodeMap.pasteInRN M_A skel.B x1_math skel.b₁ 16 := by
    have h := pasteN_iso_inR M_A skel.B x1_math skel.b₁ refExp.h1 refExp.hB refExp.hL1 refExp.hSb1
      skel.f_op1 skel.hb1_op1
    rw [hskel_16] at h; exact h
  have hop2_det_val : (e1.e op2_math).1 = NodeMap.pasteInRN M_A skel.B x1_math skel.b₁ 20 := by
    have h := pasteN_iso_inR M_A skel.B x1_math skel.b₁ refExp.h1 refExp.hB refExp.hL1 refExp.hSb1
      skel.f_op2 skel.hb1_op2
    rw [hskel_20] at h; exact h
  have hP1_det_cl : P1_det.toMap.IsClosed := e1.toMapIso.isClosed_iff.mp refExp.hP1
  have hS2_math : P1_math.IsSimpleFace b2_math :=
    pasteSimpleFace_inR_isSimpleFace refExp.h1 refExp.hB refExp.hL1 hS1_math refExp.hSb1
      skel.hb12 skel.hSb₂
  have hS2_det : P1_det.IsSimpleFace b2_det :=
    (e1.isSimpleFace_iff b2_math).mpr hS2_math
  let M_R := ms_r.M'.toNodeMap
  let fR : Fin M_R.F := ⟨rcert.rect.f_rect.1, Nat.lt_of_lt_of_le rcert.rect.f_rect.2 ms_r.hF⟩
  have hL2_det : P1_det.faceLength b2_det = M_R.faceLength fR := by
    rw [← refExp.hL2]; exact (e1.toMapIso.faceLength_eq b2_math).symm
  have hfl2_math : P1_det.faceLength b2_det =
      4 + rc2.inX.length + rc2.inR.length + rc2.inY.length + rc2.inL.length := by
    have h1 : P1_det.faceLength b2_det = skel.B.faceLength skel.b₂ := by
      rw [← e1.toMapIso.faceLength_eq b2_math]
      -- `P1_math.faceLength b2_math = skel.B.faceLength skel.b₂`
      have hR_eq := Map.pasteInR_eq M_A.toMap skel.B.toMap x1_math skel.b₁ refExp.h1 refExp.hB refExp.hL1 refExp.hSb1
      have hiter : ∀ n, P1_math.faceStep^[n] b2_math =
          Map.pasteInR M_A.toMap skel.B.toMap x1_math skel.b₁ refExp.h1 refExp.hB refExp.hL1 refExp.hSb1
            (skel.B.faceStep^[n] skel.b₂) (fun h => skel.hb12 (h.trans (skel.B.toMap.sameFace_faceStep_iterate skel.b₂ n).symm)) := by
        intro n; induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          unfold Map.faceStep; rw [Map.pasteFace_t0_R, Map.pasteFace_t1_R]
          rw [hR_eq, hR_eq]
          congr 1; exact congrArg Sum.inr (Subtype.ext (Function.iterate_succ_apply' skel.B.faceStep n skel.b₂).symm)
      unfold Map.faceLength; rw [Function.minimalPeriod_eq_minimalPeriod_iff]
      intro n; change P1_math.faceStep^[n] b2_math = b2_math ↔ skel.B.faceStep^[n] skel.b₂ = skel.b₂
      rw [hiter n]
      exact ⟨fun hEq => by
          dsimp only [b2_math] at hEq; rw [hR_eq, hR_eq] at hEq
          exact congrArg Subtype.val (Sum.inr.inj ((Map.pasteEquiv M_A.toMap skel.B.toMap x1_math skel.b₁).symm.injective hEq)),
        fun hEq => by
          dsimp only [b2_math]; rw [hR_eq, hR_eq]
          congr 1; exact congrArg Sum.inr (Subtype.ext hEq)⟩
    have hbl := congrArg List.length skel.hlb2
    simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn,
      List.length_append, List.length_singleton] at hbl
    simp only [h1, rcert.hinX, rcert.hinR, rcert.hinY, rcert.hinL, List.length_map]
    wr_omega
  have hpaste1_det : lcPasteNDet rb.M_A rb.B
      (if h : cr.hole_out < rb.M_A.F then (rb.M_A.faceStep^[rb.shift] ⟨cr.hole_out, h⟩).1 else 0) 0 =
      (P1_det, NodeMap.pasteInLN M_A x1_math, NodeMap.pasteInRN M_A skel.B x1_math skel.b₁) := by
    rw [hx1_val, hM_A_eq, hB_eq, ← hskel_0]
    exact lcPasteNDet_eq refExp.h1 refExp.hB refExp.hL1 refExp.hSb1
  have hPaste2_core :
      let x1_face := if h : cr.hole_out < rb.M_A.F then (rb.M_A.faceStep^[rb.shift] ⟨cr.hole_out, h⟩).1 else 0
      let p1 := lcPasteNDet rb.M_A rb.B x1_face 0
      let p2 := lcPasteNDet p1.1 rb.M_R (p1.2.2 2) rc2.f_rect
      ∃ (hP1_cl : p1.1.IsClosed) (hMR_cl : rb.M_R.IsClosed)
        (hb2 : p1.2.2 2 < p1.1.F) (hfR : rc2.f_rect < rb.M_R.F)
        (hL2 : p1.1.faceLength ⟨p1.2.2 2, hb2⟩ = rb.M_R.faceLength ⟨rc2.f_rect, hfR⟩)
        (hS2_MR : rb.M_R.IsSimpleFace ⟨rc2.f_rect, hfR⟩),
        p1.1.IsSimpleFace ⟨p1.2.2 2, hb2⟩ ∧
        p1.2.2 16 < p1.1.F ∧ p1.2.2 20 < p1.1.F ∧
        p1.1.faceLength ⟨p1.2.2 2, hb2⟩ =
          4 + rc2.inX.length + rc2.inR.length + rc2.inY.length + rc2.inL.length ∧
        p2 = (NodeMap.pasteN p1.1 rb.M_R ⟨p1.2.2 2, hb2⟩ ⟨rc2.f_rect, hfR⟩ hP1_cl hMR_cl hL2 hS2_MR,
          NodeMap.pasteInLN p1.1 ⟨p1.2.2 2, hb2⟩,
          NodeMap.pasteInRN p1.1 rb.M_R ⟨p1.2.2 2, hb2⟩ ⟨rc2.f_rect, hfR⟩) := by
    dsimp only
    rw [hpaste1_det, hM_R_eq, rcert.hf_rect]
    dsimp only
    rw [← hb2_det_val]
    have hMR_cl : M_R.IsClosed := refExp.h2
    have hb2 : b2_det.1 < P1_det.F := b2_det.2
    have hfR : fR.1 < M_R.F := fR.2
    have hop1 : NodeMap.pasteInRN M_A skel.B x1_math skel.b₁ 16 < P1_det.F :=
      hop1_det_val ▸ (e1.e op1_math).2
    have hop2 : NodeMap.pasteInRN M_A skel.B x1_math skel.b₁ 20 < P1_det.F :=
      hop2_det_val ▸ (e1.e op2_math).2
    exact ⟨hP1_det_cl, hMR_cl, hb2, hfR, hL2_det, refExp.hS2, hS2_det, hop1, hop2, hfl2_math,
      lcPasteNDet_eq hP1_det_cl hMR_cl hL2_det refExp.hS2⟩
  -- 5. Refinement table bounds and chord lookup.
  have hcsA : ∀ c ∈ cc.rc.outerCells, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < cc.rc.M_out.F, cc.rc.M_out.AppearsAround ⟨c.face, h⟩ c.ports :=
    fun c hc' => let ⟨hnd, _, _, hf, happ, _, _⟩ := cc.rc.houterCells_props c hc'
      ⟨hnd, cc.rc.houterCells_ord c hc', hf, happ⟩
  have hmeta_A := lcRefineMeta_of_closed cc.rc.hM_out_valid cc.rc.outerCells hcsA
    cc.rc.houterCells_disj ms_out hms_out_eq hcl_out
  have hcsR : ∀ c ∈ liftRectCells cc.rc rcert.rect, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < (rectMapLift cc.rc rcert.rect).F,
        (rectMapLift cc.rc rcert.rect).AppearsAround ⟨c.face, h⟩ c.ports :=
    fun c hc' => let ⟨hnd, hle, _, _, hf, happ, _⟩ := hcsr_props c hc'; ⟨hnd, hle, hf, happ⟩
  have hmeta_R := lcRefineMeta_of_closed hMr_val (liftRectCells cc.rc rcert.rect) hcsR
    hcsr_disj ms_r hms_r_eq hcl_r
  have hMA_F_pos : 0 < M_A.F := Nat.lt_of_le_of_lt (Nat.zero_le _) holeA.2
  have hMR_F_pos : 0 < M_R.F := Nat.lt_of_le_of_lt (Nat.zero_le _) fR.2
  obtain ⟨hChA_sl, hChA_cl⟩ := lcRun_refineChordTab_slots_and_lookup hcsA ms_out.refs ms_out.hF
    hMA_F_pos (fun k a ha b hb hab => (hmeta_A k).2.2 a ha b hb hab)
  obtain ⟨hChR_sl, hChR_cl⟩ := lcRun_refineChordTab_slots_and_lookup hcsR ms_r.refs ms_r.hF
    hMR_F_pos (fun k a ha b hb hab => (hmeta_R k).2.2 a ha b hb hab)
  have hFA_A_lt : ∀ z ∈ rb.faceAs_A, z < rb.M_A.F := fun z hz => by
    rw [hM_A_eq]; rw [hFA_f, hM_out_eq, houterCells_eq, hM_A_eq] at hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hk' : k < cc.rc.outerCells.length := by simpa [lcRefineFaceAs] using hk
    have hgd := List.getD_eq_getElem (lcRefineFaceAs cc.rc.M_out.F M_A cc.rc.outerCells cc.rc.outerCells.length) 0 hk
    rw [← hgd, (hmeta_A ⟨k, hk'⟩).1]; exact (ms_out.refs ⟨k, hk'⟩).faceA.2
  have hFB_A_lt : ∀ z ∈ rb.faceBs_A, z < rb.M_A.F := fun z hz => by
    rw [hM_A_eq]; rw [hFB_f, hM_out_eq, houterCells_eq, hM_A_eq] at hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hk' : k < cc.rc.outerCells.length := by simpa [lcRefineFaceBs] using hk
    have hgd := List.getD_eq_getElem (lcRefineFaceBs cc.rc.M_out.F M_A cc.rc.outerCells cc.rc.outerCells.length) 0 hk
    rw [← hgd, (hmeta_A ⟨k, hk'⟩).2.1]; exact (ms_out.refs ⟨k, hk'⟩).faceB.2
  have hFA_R_lt : ∀ z ∈ rb.faceAs_R, z < rb.M_R.F := fun z hz => by
    rw [hM_R_eq]; rw [hFR_f, rcert.hM_rect, rcert.hrectCells, hM_R_eq] at hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hk' : k < (liftRectCells cc.rc rcert.rect).length := by simpa [lcRefineFaceAs] using hk
    have hgd := List.getD_eq_getElem (lcRefineFaceAs (rectMapLift cc.rc rcert.rect).F M_R
      (liftRectCells cc.rc rcert.rect) (liftRectCells cc.rc rcert.rect).length) 0 hk
    rw [← hgd, (hmeta_R ⟨k, hk'⟩).1]; exact (ms_r.refs ⟨k, hk'⟩).faceA.2
  have hFB_R_lt : ∀ z ∈ rb.faceBs_R, z < rb.M_R.F := fun z hz => by
    rw [hM_R_eq]; rw [hFBR_f, rcert.hM_rect, rcert.hrectCells, hM_R_eq] at hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hk' : k < (liftRectCells cc.rc rcert.rect).length := by simpa [lcRefineFaceBs] using hk
    have hgd := List.getD_eq_getElem (lcRefineFaceBs (rectMapLift cc.rc rcert.rect).F M_R
      (liftRectCells cc.rc rcert.rect) (liftRectCells cc.rc rcert.rect).length) 0 hk
    rw [← hgd, (hmeta_R ⟨k, hk'⟩).2.1]; exact (ms_r.refs ⟨k, hk'⟩).faceB.2
  have hChA_lt : ∀ k < cr.outerCells.length, ∀ s, 4 ≤ s → s < 10 →
      (lcRefineChordTabDet cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length).getD (10 * k + s) 0 <
        rb.M_A.F := fun k hk s hs4 hs10 => by
    rw [houterCells_eq] at hk
    rw [hM_out_eq, houterCells_eq, hM_A_eq]
    exact hChA_sl k hk s hs4 hs10
  have hChR_lt : ∀ k < rc2.rectCells.length, ∀ s, 4 ≤ s → s < 10 →
      (lcRefineChordTabDet rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length).getD (10 * k + s) 0 <
        rb.M_R.F := fun k hk s hs4 hs10 => by
    rw [rcert.hrectCells] at hk
    rw [rcert.hM_rect, rcert.hrectCells, hM_R_eq]
    exact hChR_sl k hk s hs4 hs10
  have hChA_lk : ∀ k < cr.outerCells.length,
      ∀ a ∈ (cr.outerCells.getD k emptyCell).ports,
      ∀ b ∈ (cr.outerCells.getD k emptyCell).ports,
        (a ≠ b → chordLookup10 (lcRefineChordTabDet cr.M_out.F rb.M_A cr.outerCells
          cr.outerCells.length) k a b = rb.chordA k a b) ∧
        lpChordLookup10 (lcRefineChordTabDet cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length) k a b =
          rb.chordA k a b := fun k hk a ha b hb => by
    rw [houterCells_eq] at hk ha hb
    rw [hCA_f, hM_out_eq, houterCells_eq, hM_A_eq]
    rw [List.getD_eq_getElem _ _ hk] at ha hb
    refine ⟨fun hab => hChA_cl ⟨k, hk⟩ a ha b hb hab, ?_⟩
    exact lpChordLookup10_refineChordTab cc.rc.M_out.F M_A cc.rc.outerCells cc.rc.outerCells.length
      hk (ne_of_lt hk) (fun _ => by
        rw [List.getD_eq_getElem _ _ hk]
        exact ⟨ha, (hcsA _ (List.getElem_mem hk)).1⟩)
  have hChR_lk : ∀ k < rc2.rectCells.length,
      ∀ a ∈ (rc2.rectCells.getD k emptyCell).ports,
      ∀ b ∈ (rc2.rectCells.getD k emptyCell).ports,
        (a ≠ b → chordLookup10 (lcRefineChordTabDet rc2.M_rect.F rb.M_R rc2.rectCells
          rc2.rectCells.length) k a b = rb.chordR k a b) ∧
        lpChordLookup10 (lcRefineChordTabDet rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length) k a b =
          rb.chordR k a b := fun k hk a ha b hb => by
    rw [rcert.hrectCells] at hk ha hb
    rw [hCR_f, rcert.hM_rect, rcert.hrectCells, hM_R_eq]
    rw [List.getD_eq_getElem _ _ hk] at ha hb
    refine ⟨fun hab => hChR_cl ⟨k, hk⟩ a ha b hb hab, ?_⟩
    exact lpChordLookup10_refineChordTab (rectMapLift cc.rc rcert.rect).F M_R
      (liftRectCells cc.rc rcert.rect) (liftRectCells cc.rc rcert.rect).length
      hk (ne_of_lt hk) (fun _ => by
        rw [List.getD_eq_getElem _ _ hk]
        exact ⟨ha, (hcsR _ (List.getElem_mem hk)).1⟩)
  have hChA_le : ∀ k < cr.outerCells.length, ∀ s, 4 ≤ s → s < 10 →
      (∃ a ∈ (cr.outerCells.getD k emptyCell).ports, ∃ b ∈ (cr.outerCells.getD k emptyCell).ports,
        a ≠ b ∧ (lcRefineChordTabDet cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length).getD
          (10 * k + s) 0 ≤ rb.chordA k a b) ∨
      (lcRefineChordTabDet cr.M_out.F rb.M_A cr.outerCells cr.outerCells.length).getD
        (10 * k + s) 0 ≤ rb.faceAs_A.getD k 0 := fun k hk s hs4 hs10 => by
    rw [houterCells_eq] at hk
    rw [hCA_f, hFA_f, hM_out_eq, houterCells_eq, hM_A_eq]
    exact lpRefineChordTab_slot_le (fun c hc => (hcsA c hc).1) ms_out.refs
      (fun k a ha b hb hab => (hmeta_A k).2.2 a ha b hb hab) hk hs4 hs10
  have hChR_le : ∀ k < rc2.rectCells.length, ∀ s, 4 ≤ s → s < 10 →
      (∃ a ∈ (rc2.rectCells.getD k emptyCell).ports, ∃ b ∈ (rc2.rectCells.getD k emptyCell).ports,
        a ≠ b ∧ (lcRefineChordTabDet rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length).getD
          (10 * k + s) 0 ≤ rb.chordR k a b) ∨
      (lcRefineChordTabDet rc2.M_rect.F rb.M_R rc2.rectCells rc2.rectCells.length).getD
        (10 * k + s) 0 ≤ rb.faceAs_R.getD k 0 := fun k hk s hs4 hs10 => by
    rw [rcert.hrectCells] at hk
    rw [hCR_f, hFR_f, rcert.hM_rect, rcert.hrectCells, hM_R_eq]
    exact lpRefineChordTab_slot_le (fun c hc => (hcsR c hc).1) ms_r.refs
      (fun k a ha b hb hab => (hmeta_R k).2.2 a ha b hb hab) hk hs4 hs10
  exact ⟨hRefAnn, hRefRect, hOmPos, hx1Mem, hyRMem, hSlice1, hSlice2, hOmLenEq,
    hHoleLt, hOuterLt, hCornersLt, hFlatLt, hMA_cl, hB_cl, hB_F, hPaste1_core, hPaste2_core,
    hFA_A_lt, hFB_A_lt, hFA_R_lt, hFB_R_lt, hChA_lt, hChR_lt, hChA_lk, hChR_lk,
    hChA_le, hChR_le, hSurfChLt, hSurfFaLt⟩

/-- The chords and the faces `faceA` of the band are flags of the pasted map, because the
certificate `bc` writes them as images of flags under the isomorphism `bc.φ_ref`. -/
private theorem lpRunRefBand_surf_lt {I : Lemma107PlanarInput} {st : PlanarStripOut}
    {cc : PlanarCropCert I} {rc2 : PlanarRectDet} {rb_det : PlanarRefBandDet}
    (bc : PlanarBandCertAt I st cc rc2 rb_det) :
    (∀ k < rb_det.surfCells.length, ∀ a ∈ (rb_det.surfCells.getD k emptyCell).ports,
      ∀ b ∈ (rb_det.surfCells.getD k emptyCell).ports, a ≠ b →
        rb_det.surfChord k a b < rb_det.M_ref.F) ∧
    (∀ k < rb_det.surfCells.length, rb_det.surfFaceAs.getD k 0 < rb_det.M_ref.F) := by
  refine ⟨fun k hk a ha b hb hab => ?_, fun k hk => ?_⟩
  · have hk' : k < bc.rb.surfCells.length := bc.hsurfCells_len ▸ hk
    have hports : (rb_det.surfCells.getD k emptyCell).ports =
        (bc.rb.surfCells[(⟨k, hk'⟩ : Fin bc.rb.surfCells.length)]).ports := by
      rw [List.getD_eq_getElem _ _ hk]
      have h := congrArg Cell.ports (bc.hsurfCells_get ⟨k, hk'⟩)
      exact h
    rw [hports] at ha hb
    rw [show rb_det.surfChord k a b = _ from bc.hsurfChord ⟨k, hk'⟩ a ha b hb hab]
    exact (bc.φ_ref.e _).2
  · have hk' : k < bc.rb.surfCells.length := bc.hsurfCells_len ▸ hk
    rw [show rb_det.surfFaceAs.getD k 0 = _ from bc.hsurfFaceAs ⟨k, hk'⟩]
    exact (bc.φ_ref.e _).2

/-! ## Public Theorems -/

public section

/-- Derive all pure Stage (c) facts (`LpRunRefBandFacts I st`) from `I.Pre lemma107PlanarD` and
the Stage 2a strip postcondition `PlanarStripPost`. -/
theorem lpRunRefBandFacts_of_pre {I : Lemma107PlanarInput} {st : PlanarStripOut}
    (hpre : I.Pre lemma107PlanarD)
    (hpost : ∃ (cc : PlanarCropCert I) (rem : ℕ),
      PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) st) :
    LpRunRefBandFacts I st := by
  obtain ⟨cc, rem, hst⟩ := hpost
  obtain ⟨sel, st_drawn, hZg_card, hZg_props, hsel_mono, hst_paths, hst_orig, hX'_sub, hY'_sub,
    hgd_miss, hrails_g, hrails_S, _, _, _, hXeq, hYeq, hVeq, hEeq, _, hproper, hdisj⟩ :=
    planarStrip_of_post cc hst
  obtain ⟨rcert⟩ := planarRectDet_cert cc hst st_drawn hst_paths hproper hdisj
    hXeq hYeq hVeq hEeq hrails_g hrails_S
  have houter_ports_lt : ∀ c ∈ (planarCropDet I).outerCells, ∀ a ∈ c.ports, a < I.S.graph.n := by
    intro c hc a ha
    have hc' : c ∈ cropOuterCellsDet I.R.cells
        (List.ofFn fun i : Fin I.R.cells.length => (I.T.shrunkFace I.arcChoice i).1)
        I.T.map.toMap (planarCropDet I).sideOut_g := hc
    unfold cropOuterCellsDet at hc'
    obtain ⟨i, hi, hfilt⟩ := List.mem_filterMap.mp hc'
    have hi_lt : i < I.R.cells.length := List.mem_range.mp hi
    dsimp only at hfilt
    split_ifs at hfilt
    · cases hfilt
      have hci : I.R.cells.getD i emptyCell = I.R.cells[i]'hi_lt :=
        List.getD_eq_getElem _ _ hi_lt
      rw [hci] at ha
      have hcell := I.hR.2.2.2.2.1 (I.R.cells[i]'hi_lt) (List.getElem_mem hi_lt)
      exact hcell.2.2.1 a (hcell.2.1 a ha)
  obtain ⟨bc⟩ := planarRefBandDet_cert I hpre cc hst
  obtain ⟨hSurfChLt, hSurfFaLt⟩ := lpRunRefBand_surf_lt bc
  exact lpRunRefBandFacts_aux I hpre cc (planarCropDet I) (planarRectDet I (planarCropDet I) st)
    cc.hM_out_eq cc.houter_out_eq cc.hhole_out_eq cc.houterCells_eq cc.hΩ_eq houter_ports_lt
    sel st_drawn hZg_card hZg_props hsel_mono hst_paths hst_orig hX'_sub hY'_sub hgd_miss rcert
    hSurfChLt hSurfFaLt

end

end MinorDecomp
