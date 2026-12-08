/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.Lemma107LetterHandleRect
public import MinorDecomp.Nest.Lemma107PlanarTop
import all MinorDecomp.Nest.Lemma107LetterHandleRect
import MinorDecomp.Wram.FastArithHook

/-!
# The two rectangles of a handle, from given rectangles

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time*, in the handle case, cuts a rectangle from the drawn strip of
each family and splits the boundary `Ω_g` of the restriction into eight pieces around the two
rectangles (`LetterHandlePrep`). `letterHandle_prep` proves that such a split exists for some
rectangles. The letter program computes its own rectangles, so its certificate needs the split for
the rectangles it was given.

`planarBand_rectPrep_of` builds the split of one planar family for a given rectangle. Here
we use it for both families of a handle, and put the two together as `letterHandle_prep` does
(`letterHandle_prep_of_rect`).
-/

namespace MinorDecomp

@[expose] public section

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}

set_option maxHeartbeats 1000000 in
/-- **The two rectangles of a handle, for given rectangles**. The hypotheses
are those of `letterHandle_prep`. For given rectangles `rect φ` of the drawn strips of the run,
there is a split of `Ω_g` around them: `planarBand_rectPrep_of` gives the split of each
family for its rectangle, and `letterHandle_prep_of` puts the two together. -/
theorem letterHandle_prep_of_rect (hCyl : R.IsCylindrical)
    (hX_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ φ i))
    (hY_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ φ i))
    (hAll_disj : ∀ a b : Fin (letterHandleAll radX₀ radY₀ radG).length, a ≠ b →
      Disjoint {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[a].verts}
        {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[b].verts})
    {kR : ℕ} (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_in_crop : ∀ φ (i : Fin mP), P_paths φ i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ φ i ∧ R_crop b = radY₀ φ i ∧
        (P_paths φ i).first = (radX₀ φ i).first ∧ (P_paths φ i).last = (radY₀ φ i).first)
    (hP_disj : ∀ φ ψ (i j : Fin mP), (φ ≠ ψ ∨ i ≠ j) →
      Disjoint {v | v ∈ (P_paths φ i).verts} {v | v ∈ (P_paths ψ j).verts})
    (run : LetterHandleRun T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
    (rect : (φ : Fin 2) → RetainedRectData run.rc.S_g run.Z_g (8 * n) (bandStep_8n_ge4 hn)
      (run.st φ)) :
    ∃ prep : LetterHandlePrep T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG
      run.toLetterHandleExtract, ∀ φ, prep.rect φ = rect φ := by
  classical
  -- The radial paths of the restriction of family `φ`: its `X` radial paths, then its `Y` radial
  -- paths.
  have hR_orth : ∀ φ (r : Fin (mP + mP)), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C
        (Fin.append (radX₀ φ) (radY₀ φ) r) := by
    intro φ r
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r
    · rw [Fin.append_left]
      exact hX_orth φ i
    · rw [Fin.append_right]
      exact hY_orth φ i
  have hP_in : ∀ φ (i : Fin mP), P_paths φ i ∈ L_crop ∧
      ∃ a b : Fin (mP + mP), a ≠ b ∧ Fin.append (radX₀ φ) (radY₀ φ) a = radX₀ φ i ∧
        Fin.append (radX₀ φ) (radY₀ φ) b = radY₀ φ i ∧
        (P_paths φ i).first = (radX₀ φ i).first ∧ (P_paths φ i).last = (radY₀ φ i).first := by
    intro φ i
    obtain ⟨hmem, -, -, -, -, -, hf, hl⟩ := hP_in_crop φ i
    refine ⟨hmem, Fin.castAdd mP i, Fin.natAdd mP i, ?_, Fin.append_left _ _ _,
      Fin.append_right _ _ _, hf, hl⟩
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    wr_omega
  have hAll_disjA := letter_disj_of_eq (letterHandle_allA_eq radX₀ radY₀ radG) hAll_disj
  have hAll_disjB := letter_disj_of_eq (letterHandle_allB_eq radX₀ radY₀ radG)
    (letter_disj_rotate hAll_disj mP)
  obtain ⟨pA, hpA⟩ := planarBand_rectPrep_of T hR hCyl arcChoice hn hs hN hc_room (P_paths 0)
    (radX₀ 0) (radY₀ 0) (radX₀ 1) (letterHG2A radY₀ radG) (hX_orth 0) (hY_orth 0) hAll_disjA
    L_crop (Fin.append (radX₀ 0) (radY₀ 0)) hL_path (hR_orth 0) (hP_in 0)
    (fun i j h => hP_disj 0 0 i j (Or.inr h)) [] (fun q hq => by simp at hq)
    (fun q hq => by simp at hq)
    (letterHandleStrip run 0 (radX₀ 1) (letterHG2A radY₀ radG) run.rotA run.loA run.hiA
      run.hhiA run.hcontA run.hordA) (rect 0)
  obtain ⟨pB, hpB⟩ := planarBand_rectPrep_of T hR hCyl arcChoice hn hs hN hc_room (P_paths 1)
    (radX₀ 1) (radY₀ 1) (letterHG1B radY₀) (letterHG2B radX₀ radG) (hX_orth 1) (hY_orth 1)
    hAll_disjB L_crop (Fin.append (radX₀ 1) (radY₀ 1)) hL_path (hR_orth 1) (hP_in 1)
    (fun i j h => hP_disj 1 1 i j (Or.inr h)) [] (fun q hq => by simp at hq)
    (fun q hq => by simp at hq)
    (letterHandleStrip run 1 (letterHG1B radY₀) (letterHG2B radX₀ radG) run.rotB run.loB
      run.hiB run.hhiB run.hcontB run.hordB) (rect 1)
  obtain ⟨prep, h0, h1⟩ := letterHandle_prep_of hCyl hX_orth hY_orth run pA pB
  exact ⟨prep, Fin.forall_fin_two.mpr ⟨h0.trans hpA, h1.trans hpB⟩⟩

end

end MinorDecomp
