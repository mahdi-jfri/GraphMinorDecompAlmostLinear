/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertFront
public import MinorDecomp.Nest.BandAlgoLetterCrossCertChords
public import MinorDecomp.Nest.Lemma107LetterHandleRing
import MinorDecomp.Wram.FastArithHook

/-!
# The eight chords of the handle program

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* cuts the closed inside of the extra level cycle of a handle
along eight chords (`LetterHandleSetup.Chords`). Nest shows that such chords exist (`chords_exist`),
but only up to a choice: a chord is any list of flags through the cells of its path. The program
picks one list, by tracing the path through the cells (`tracePathDet`). So we build the chords of
the pieces from the program's traces, with `letterChord_of_tracePathDet`, and then each piece of the
program is the piece `lcBuildChordPiece` of its chord (`lhChords_cert`).

The steps are those of `chords_exist`, with `letterChord_of_tracePathDet` in place of
`letterChord_onCells`: the facts on the eight paths are those of the planar band (`AnnProps`,
`rail_props`), and the chords of the refined maps of the program are those of the pieces
(`lhRfA_meta`, `lhRfR_meta`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-! ## 1. Chords from traces, for any pieces -/

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-- **A chord of the hole from the trace of an annulus path.** The path has the facts `AnnProps`
and its ends lie in `Ωc`. When `chordOf` gives the chords of the cells of the refined annulus,
the trace of the path is a chord of the hole (`letterChord_of_tracePathDet`). -/
theorem annChord_trace {chordOf : ℕ → ℕ → ℕ → ℕ}
    (hchordOf : ∀ k : Fin su.ext.rc.outerCells.length, ∀ a ∈ su.ext.rc.outerCells[k].ports,
      ∀ b ∈ su.ext.rc.outerCells[k].ports, a ≠ b → chordOf k.1 a b = ((su.msA.refs k).chord a b).1)
    {Q P₁ A P₂ : Path} {w₁ w₂ : ℕ} (hQ : su.AnnProps Q w₁ w₂ P₁ A P₂)
    (hw₁ : w₁ ∈ su.Ωc) (hw₂ : w₂ ∈ su.Ωc)
    (hsteps : 2 ≤ letterSteps su.Ωc.length (su.Ωc.idxOf w₁) (su.Ωc.idxOf w₂)) :
    let tr := tracePathDet Q (lcIsNodeFn su.msA.M'.toNodeMap S.graph.n)
      (lcEdgeCellFn su.ext.rc.outerCells S.graph.m) chordOf
    ∃ ch : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc,
      ch.Φ.map Fin.val = tr.1 ∧ ch.nds = tr.2 ∧ ch.i₁ = su.Ωc.idxOf w₁ ∧
      ch.i₂ = su.Ωc.idxOf w₂ ∧ (∀ v, v ∈ ch.nds ↔ v ∈ Q.verts ∧ su.msA.M'.IsNode v) ∧
      ch.nds.Sublist Q.verts ∧ ch.OnCells su.msA.refs := by
  obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := hQ
  have hA := letterAnnulus_props su.ext.rc su.msA
  have hC := letterAnnulus_cells su.ext.rc su.msA
  exact letterChord_of_tracePathDet hA.1 hA.2.1 su.hole_labs su.Ωc_nodup su.msA.refs hC.1 hC.2.1
    hC.2.2.1 hC.2.2.2.1 hchordOf h1 h2 (fun e he => hC.2.2.2.2 e (h6 e he))
    (List.idxOf_lt_length_of_mem hw₁) (List.idxOf_lt_length_of_mem hw₂)
    (by rw [List.getElem_idxOf]; exact h3) (by rw [List.getElem_idxOf]; exact h4)
    (fun v hv hvΩ => h7 v hv (su.mem_Ωc.mp hvΩ)) hsteps

/-- **A chord of the cap of the rectangle of family `φ` from the trace of a path of the
rectangle** (`letterChord_of_tracePathDet`). -/
theorem rectChord_trace (φ : Fin 2) {chordOf : ℕ → ℕ → ℕ → ℕ}
    (hchordOf : ∀ k : Fin (liftRectCells su.ext.rc (su.prep.rect φ)).length,
      ∀ a ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[k].ports,
      ∀ b ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[k].ports, a ≠ b →
        chordOf k.1 a b = (((su.msR φ).refs k).chord a b).1)
    {Q : Path} (hQ : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQ_len : 2 ≤ Q.verts.length)
    (hQ_in : ∀ e ∈ Q.edges, e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < (su.Λ φ).length) (hi₂ : i₂ < (su.Λ φ).length)
    (hfirst : Q.first = (su.Λ φ)[i₁]) (hlast : Q.last = (su.Λ φ)[i₂])
    (hinner : ∀ v ∈ Q.verts, v ∈ su.Λ φ → v = Q.first ∨ v = Q.last)
    (hsteps : 2 ≤ letterSteps (su.Λ φ).length i₁ i₂) :
    let tr := tracePathDet Q (lcIsNodeFn (su.msR φ).M'.toNodeMap S.graph.n)
      (lcEdgeCellFn (liftRectCells su.ext.rc (su.prep.rect φ)) S.graph.m) chordOf
    ∃ ch : LetterChord (su.msR φ).M'.toNodeMap (su.fr φ) (su.Λ φ),
      ch.Φ.map Fin.val = tr.1 ∧ ch.nds = tr.2 ∧ ch.i₁ = i₁ ∧ ch.i₂ = i₂ ∧
      (∀ v, v ∈ ch.nds ↔ v ∈ Q.verts ∧ (su.msR φ).M'.IsNode v) ∧ ch.nds.Sublist Q.verts ∧
      ch.OnCells (su.msR φ).refs := by
  have hP := letterRect_props su.ext.rc (su.prep.rect φ) (su.msR φ)
  have hC := letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)
  exact letterChord_of_tracePathDet hP.1 hP.2.1 (su.cap_labs φ) (su.Λ_nodup φ) (su.msR φ).refs
    hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hchordOf hQ hQ_len (fun e he => hC.2.2.2.2 e (hQ_in e he))
    hi₁ hi₂ hfirst hlast hinner hsteps

/-- **The chord `S1 φ` from the trace of path `a*`**, as in `chordS1_exists`. -/
theorem chordS1_trace (φ : Fin 2) {chordOf : ℕ → ℕ → ℕ → ℕ}
    (hchordOf : ∀ k : Fin (liftRectCells su.ext.rc (su.prep.rect φ)).length,
      ∀ a ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[k].ports,
      ∀ b ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[k].ports, a ≠ b →
        chordOf k.1 a b = (((su.msR φ).refs k).chord a b).1) :
    let tr := tracePathDet (su.pathS1 φ) (lcIsNodeFn (su.msR φ).M'.toNodeMap S.graph.n)
      (lcEdgeCellFn (liftRectCells su.ext.rc (su.prep.rect φ)) S.graph.m) chordOf
    ∃ ch : LetterChord (su.msR φ).M'.toNodeMap (su.fr φ) (su.Λ φ),
      ch.Φ.map Fin.val = tr.1 ∧ ch.nds = tr.2 ∧
      ch.i₁ = (su.Λ φ).idxOf (su.cX φ su.aS) ∧ ch.i₂ = (su.Λ φ).idxOf (su.cY φ su.aS) ∧
      (∀ v, v ∈ ch.nds ↔ v ∈ (su.pathS1 φ).verts ∧ (su.msR φ).M'.IsNode v) ∧
      ch.nds.Sublist (su.pathS1 φ).verts ∧ ch.OnCells (su.msR φ).refs := by
  have ha := su.aS_inner
  have hcXa := su.Xb_pos (su.cX_inX φ ha)
  have hcYa := su.Yb_pos (su.cY_inY φ ha)
  have hLΛ := su.Λ_length φ
  have hS1 := su.rail_props φ su.aS ha.1 ha.2
  have hcX := su.mem_Xb_of_inX (su.cX_inX φ ha)
  have hcY := su.mem_Yb_of_inY (su.cY_inY φ ha)
  have hl₁ : (su.Λ φ).idxOf (su.cX φ su.aS) < (su.Λ φ).length := by rw [su.Λ_idx_X hcX]; wr_omega
  have hl₂ : (su.Λ φ).idxOf (su.cY φ su.aS) < (su.Λ φ).length := by rw [su.Λ_idx_Y hcY]; wr_omega
  exact su.rectChord_trace φ hchordOf hS1.1 hS1.2.1 hS1.2.2.2.2.1 hl₁ hl₂
    (by rw [List.getElem_idxOf]; exact hS1.2.2.1) (by rw [List.getElem_idxOf]; exact hS1.2.2.2.1)
    hS1.2.2.2.2.2
    (by rw [letterSteps_of_gt (by rw [su.Λ_idx_Y hcY, su.Λ_idx_X hcX]; wr_omega) hl₂,
      su.Λ_idx_Y hcY, su.Λ_idx_X hcX]; wr_omega)

/-- **The chord `S2 φ` from the trace of path `b*` backwards**, as in `chordS2_exists`. -/
theorem chordS2_trace (φ : Fin 2) {chordOf : ℕ → ℕ → ℕ → ℕ}
    (hchordOf : ∀ k : Fin (liftRectCells su.ext.rc (su.prep.rect φ)).length,
      ∀ a ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[k].ports,
      ∀ b ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[k].ports, a ≠ b →
        chordOf k.1 a b = (((su.msR φ).refs k).chord a b).1) :
    let tr := tracePathDet (su.pathS2 φ) (lcIsNodeFn (su.msR φ).M'.toNodeMap S.graph.n)
      (lcEdgeCellFn (liftRectCells su.ext.rc (su.prep.rect φ)) S.graph.m) chordOf
    ∃ ch : LetterChord (su.msR φ).M'.toNodeMap (su.fr φ) (su.Λ φ),
      ch.Φ.map Fin.val = tr.1 ∧ ch.nds = tr.2 ∧
      ch.i₁ = (su.Λ φ).idxOf (su.cY φ su.bS) ∧ ch.i₂ = (su.Λ φ).idxOf (su.cX φ su.bS) ∧
      (∀ v, v ∈ ch.nds ↔ v ∈ (su.pathS2 φ).verts ∧ (su.msR φ).M'.IsNode v) ∧
      ch.nds.Sublist (su.pathS2 φ).verts ∧ ch.OnCells (su.msR φ).refs := by
  have hb := su.bS_inner
  have hcXb := su.Xb_pos (su.cX_inX φ hb)
  have hcYb := su.Yb_pos (su.cY_inY φ hb)
  have hLΛ := su.Λ_length φ
  have hS2 := su.rail_props φ su.bS hb.1 hb.2
  have hne : (su.ext.rc.emb.pushPath ((su.ext.st φ).rails su.bS)).verts ≠ [] := hS2.1.1
  have hcX' := su.mem_Xb_of_inX (su.cX_inX φ hb)
  have hcY' := su.mem_Yb_of_inY (su.cY_inY φ hb)
  have hm₁ : (su.Λ φ).idxOf (su.cY φ su.bS) < (su.Λ φ).length := by rw [su.Λ_idx_Y hcY']; wr_omega
  have hm₂ : (su.Λ φ).idxOf (su.cX φ su.bS) < (su.Λ φ).length := by rw [su.Λ_idx_X hcX']; wr_omega
  exact su.rectChord_trace φ hchordOf (Q := su.pathS2 φ)
    (Path.reverse_isPathIn hS2.1) (by simpa [pathS2, Path.reverse] using hS2.2.1)
    (fun e he => hS2.2.2.2.2.1 e (by simpa [pathS2, Path.reverse] using he)) hm₁ hm₂
    (by rw [List.getElem_idxOf, pathS2, Path.reverse_first hne]; exact hS2.2.2.2.1)
    (by rw [List.getElem_idxOf, pathS2, Path.reverse_last hne]; exact hS2.2.2.1)
    (fun v hv hvΛ => by
      rw [pathS2, Path.reverse_first hne, Path.reverse_last hne]
      exact (hS2.2.2.2.2.2 v (by simpa [pathS2, Path.reverse] using hv) hvΛ).symm)
    (by rw [letterSteps_of_lt (by rw [su.Λ_idx_Y hcY', su.Λ_idx_X hcX']; wr_omega) hm₁,
      su.Λ_idx_Y hcY', su.Λ_idx_X hcX']; wr_omega)

/-- The maps of the eight pieces, in the order of the cycle. -/
abbrev Ms8 : Fin 8 → NodeMap :=
  letterHandle8 su.msA.M'.toNodeMap (su.msR 0).M'.toNodeMap (su.msR 1).M'.toNodeMap

/-- The sealing faces of the eight pieces. -/
abbrev fs8 : (i : Fin 8) → Fin (su.Ms8 i).F := letterHandleF su.fa (su.fr 0) (su.fr 1)

/-- The labels of the sealing faces of the eight pieces. -/
abbrev Ωs8 : Fin 8 → List ℕ := letterHandle8 su.Ωc (su.Λ 0) (su.Λ 1)

end LetterHandleSetup

/-! ## 2. The chords of the handle program -/

/-- The eight pieces of a handle sphere program, in the order of the cycle:
`W1, S1 B, W4, S1 A, W3, S2 B, W2, S2 A`. -/
abbrev lhPc8 (sp : LetterHandleSphereDet) : Fin 8 → LetterCrossChordDet :=
  letterFin8 sp.W1 (sp.S1 1) sp.W4 (sp.S1 0) sp.W3 (sp.S2 1) sp.W2 (sp.S2 0)

variable {idx : Lemma107Idx} {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {st : LetterHandleStripOut}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}

private lemma abstract_goal {P : Prop} (h : ∀ G : Prop, G = P → G) : P := h P rfl

/-- **The chords of the handle program**. For the run read from the programs,
there are chords of the pieces `lhSetup` such that each of the eight pieces of the program is
the piece `lcBuildChordPiece` of its chord. Each chord is the trace of its path
(`annChord_trace`, `chordS1_trace`, `chordS2_trace`), which is the trace the program takes
(`lhSpD_W1`, …, `lhSpD_S2`). The ends of each chord are as in `chords_exist`. -/
theorem lhChords_cert (hrun : LetterHandleRunHit cc st run) :
    ∃ ch : (lhSetup hrun).Chords, ∀ i : Fin 8,
      lhPc8 (lhSpD idx st) i = lcBuildChordPiece ((lhSetup hrun).Ms8 i)
        ((lhSetup hrun).fs8 i).1 ((lhSetup hrun).Ωs8 i)
        ((ch.handleCh i).Φ.map Fin.val) (ch.handleCh i).nds := by
  refine abstract_goal fun Goal hGoal => ?_
  wr_set su := lhSetup hrun
  have hchA := fun k => ((lhRfA_meta hrun).2 k).2.2
  have hchR := fun φ k => ((lhRfR_meta hrun φ).2 k).2.2
  have ha := su.aS_inner
  have hb := su.bS_inner
  have hL := su.Ωc_length
  have o1 := su.offX_one
  have o2 := su.offY_zero
  have o3 := su.offY_one
  -- The ends on the boundaries.
  have pX0a := su.Xb_pos (su.wX_inX 0 ha)
  have pX0b := su.Xb_pos (su.wX_inX 0 hb)
  have pX1a := su.Xb_pos (su.wX_inX 1 ha)
  have pX1b := su.Xb_pos (su.wX_inX 1 hb)
  have pY0a := su.Yb_pos (su.wY_inY 0 ha)
  have pY0b := su.Yb_pos (su.wY_inY 0 hb)
  have pY1a := su.Yb_pos (su.wY_inY 1 ha)
  have pY1b := su.Yb_pos (su.wY_inY 1 hb)
  have mX0a := su.mem_Xb_of_inX (su.wX_inX 0 ha)
  have mX0b := su.mem_Xb_of_inX (su.wX_inX 0 hb)
  have mX1a := su.mem_Xb_of_inX (su.wX_inX 1 ha)
  have mX1b := su.mem_Xb_of_inX (su.wX_inX 1 hb)
  have mY0a := su.mem_Yb_of_inY (su.wY_inY 0 ha)
  have mY0b := su.mem_Yb_of_inY (su.wY_inY 0 hb)
  have mY1a := su.mem_Yb_of_inY (su.wY_inY 1 ha)
  have mY1b := su.mem_Yb_of_inY (su.wY_inY 1 hb)
  have iX0a := su.Ωc_idx_X mX0a
  have iX0b := su.Ωc_idx_X mX0b
  have iX1a := su.Ωc_idx_X mX1a
  have iX1b := su.Ωc_idx_X mX1b
  have iY0a := su.Ωc_idx_Y mY0a
  have iY0b := su.Ωc_idx_Y mY0b
  have iY1a := su.Ωc_idx_Y mY1a
  have iY1b := su.Ωc_idx_Y mY1b
  rw [su.offX_zero] at iX0a iX0b
  rw [o1] at iX1a iX1b
  rw [o2] at iY0a iY0b
  rw [o3] at iY1a iY1b
  have hΩ : ∀ {φ : Fin 2} {v : ℕ}, v ∈ su.Xb φ ∨ v ∈ su.Yb φ → v ∈ su.Ωc := fun h =>
    su.mem_Ωc.mpr (h.elim su.Xb_Ω su.Yb_Ω)
  obtain ⟨W1, t1, u1, a1, a2, a3, a4, a5⟩ := su.annChord_trace hchA su.pathW1_props
    (hΩ (Or.inl mX1a)) (hΩ (Or.inl mX0b)) (by rw [letterSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega)
  obtain ⟨W2, t2, u2, b1, b2, b3, b4, b5⟩ := su.annChord_trace hchA su.pathW2_props
    (hΩ (Or.inr mY0b)) (hΩ (Or.inl mX1b)) (by rw [letterSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega)
  obtain ⟨W3, t3, u3, c1, c2, c3, c4, c5⟩ := su.annChord_trace hchA su.pathW3_props
    (hΩ (Or.inr mY1b)) (hΩ (Or.inr mY0a)) (by rw [letterSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega)
  obtain ⟨W4, t4, u4, d1, d2, d3, d4, d5⟩ := su.annChord_trace hchA su.pathW4_props
    (hΩ (Or.inl mX0a)) (hΩ (Or.inr mY1a)) (by rw [letterSteps_of_gt (by wr_omega) (by wr_omega)]; wr_omega)
  choose S1 t5 u5 e1 e2 e3 e4 e5 using fun φ => su.chordS1_trace φ (hchR φ)
  choose S2 t6 u6 f1 f2 f3 f4 f5 using fun φ => su.chordS2_trace φ (hchR φ)
  rw [hGoal]
  refine ⟨⟨W1, W2, W3, W4, S1, S2, a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, f1, f2, a3, b3, c3,
    d3, e3, f3, a4, b4, c4, d4, e4, f4, a5, b5, c5, d5, e5, f5⟩, ?_⟩
  rintro ⟨i, hi⟩
  match i with
  | 0 => exact (lhSpD_W1 hrun).trans (congrArg₂ _ t1.symm u1.symm)
  | 1 => exact (lhSpD_S1 hrun 1).trans (congrArg₂ _ (t5 1).symm (u5 1).symm)
  | 2 => exact (lhSpD_W4 hrun).trans (congrArg₂ _ t4.symm u4.symm)
  | 3 => exact (lhSpD_S1 hrun 0).trans (congrArg₂ _ (t5 0).symm (u5 0).symm)
  | 4 => exact (lhSpD_W3 hrun).trans (congrArg₂ _ t3.symm u3.symm)
  | 5 => exact (lhSpD_S2 hrun 1).trans (congrArg₂ _ (t6 1).symm (u6 1).symm)
  | 6 => exact (lhSpD_W2 hrun).trans (congrArg₂ _ t2.symm u2.symm)
  | 7 => exact (lhSpD_S2 hrun 0).trans (congrArg₂ _ (t6 0).symm (u6 0).symm)
  | k + 8 => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 8 k))

end

end MinorDecomp
