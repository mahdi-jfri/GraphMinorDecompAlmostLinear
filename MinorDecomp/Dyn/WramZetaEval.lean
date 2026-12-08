module

public import MinorDecomp.Dyn.WramZetaEval0

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Per-Candidate Transition Evaluators (1-Child, 2-Child, and `zetaEvalMod`)

Completes the per-candidate `zetaDP`/`zetaTraceback` evaluators (`WramZetaEval0.lean`) with:
* `zetaPrepOne` & `zetaEvalOneCand` (1-child prefix node evaluation);
* `zetaPrepTwoSubs`, `zetaPrepTwoW`, `zetaPrepTwoJ`, `zetaPrepTwo`, & `zetaEvalTwoCand` (2-child);
* Composed deterministic module `zetaEvalMod` (`zetaEvalMod_noRand`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical


/-! ## Section 4: `zetaPrepOne` & `zetaEvalOneCand` (1-Child Candidate Evaluation) -/

section ZetaEvalOneCand

/-- Matrix & indicator preparation for `zetaEvalOneCand`. -/
wram_def zetaPrepOne (fillP subIndP addAdjP copySubP : ℕ)
    (W, ell, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pWy, pWOut, pJ, pSubX, pSubY, pSubZ) {
  B := ell + 1
  w1 := W + 1
  _f0 := fillP(pWOut, B * B, 0)
  _f1 := fillP(pJ, kB * kB, 0)
  _sz := fillP(pSubZ, w1, 0)
  _sx := subIndP(W, pBag, kB, pAdhX, kX, pSubX)
  _sy := subIndP(W, pBag, kB, pAdhY, kY, pSubY)
  _aW := addAdjP(pAdhY, kY, pWy, B, pAdhX, kX, pWOut, B, pSubX, 0)
  _aJ1 := copySubP(pEdges, B, kB, pJ, pSubX, 0)
  _aJ2 := addAdjP(pAdhY, kY, pWy, B, pBag, kB, pJ, kB, pSubX, 1)
  return 0
}

structure ZetaPrepOneIn where
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  Wy : Finset (Sym2 ℕ)

noncomputable def zetaPrepOneSpec (ws : ℕ) : Spec ZetaPrepOneIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pWy : ℕ)
      (pWOut : ℕ) (pJ : ℕ) (pSubX : ℕ) (pSubY : ℕ) (pSubZ : ℕ),
      let B := d.ell + 1
      let w1 := d.W + 1
      ⌜args = [d.W, d.ell, pBag, d.HB.verts.card, pEdges, pAdhX, d.X.card, pAdhY, d.Y.card,
          pWy, pWOut, pJ, pSubX, pSubY, pSubZ] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧
        d.Wy ⊆ pairFinset d.Y ∧ d.HB.verts.card ≤ B ∧ B ≤ w1 ∧
        w1 * w1 + 3 * w1 + B * B + 128 < 2 ^ ws⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) *
      Assn.block pWOut (B * B) *
      Assn.block pJ (d.HB.verts.card * d.HB.verts.card) *
      Assn.block pSubX w1 * Assn.block pSubY w1 * Assn.block pSubZ w1
  post := fun d args _ =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pWy : ℕ)
      (pWOut : ℕ) (pJ : ℕ) (pSubX : ℕ) (pSubY : ℕ) (pSubZ : ℕ),
      let B := d.ell + 1
      ⌜args = [d.W, d.ell, pBag, d.HB.verts.card, pEdges, pAdhX, d.X.card, pAdhY, d.Y.card,
          pWy, pWOut, pJ, pSubX, pSubY, pSubZ]⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) *
      Assn.list pWOut (encodeClAdj B ⟨d.X, d.Wy ∩ pairFinset d.X⟩) *
      Assn.list pJ (encodeBndAdj d.HB.verts (d.HB.edges ∪ (d.Wy \ pairFinset d.X))) *
      Assn.list pSubX (subIndicator d.W d.HB.verts d.X) *
      Assn.list pSubY (subIndicator d.W d.HB.verts d.Y) *
      Assn.list pSubZ (subIndicator d.W d.HB.verts ∅)

theorem zetaPrepOne_meets {ws : ℕ} {prog : Program} {f fillP subIndP addAdjP copySubP : ℕ}
    {Kfill Ksub Kadd : ℕ}
    (hf : prog.procs[f]? = some (zetaPrepOne fillP subIndP addAdjP copySubP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun (xs, _) _ => Kfill * (xs.length + 1)))
    (hsub : Meets ws prog subIndP ((zetaSubIndSpec ws).withCost fun (W, B, S) _ =>
      Ksub * (W + B.card * (S.card + 1) + 1)))
    (hadd : Meets ws prog addAdjP ((zetaAddAdjMatSpec ws).withCost fun d _ =>
      Kadd * (d.Vsrc.card * (d.Vsrc.card + 1) * (d.Vdst.card + 1) + 1)))
    (hcpy : Meets ws prog copySubP ((zetaCopySubAdjSpec ws).withCost fun d _ => d.k * (d.k * 120 + 130) + 40)) :
    Meets ws prog f ((zetaPrepOneSpec ws).withCost fun d _ =>
      Kfill * ((d.ell + 1) * (d.ell + 1) + (d.W + 1) * (d.W + 1) + (d.W + 1) + 3) +
      Ksub * (2 * d.W + 2 * (d.W + 1) * (d.W + 2) + 2) +
      Kadd * (2 * (d.W + 1) * (d.W + 2) * (d.W + 2) + 2) +
      (d.W + 1) * ((d.W + 1) * 120 + 130) + 200) := by
  sep_enter d with hcan hXB hYB hWy hBB hBW hws
  wr_set B := d.ell + 1
  wr_set w1 := d.W + 1
  wr_set kB := d.HB.verts.card
  have hkBW : kB ≤ w1 := le_trans hBB hBW
  have hXleB : d.X.card ≤ B := le_trans (Finset.card_le_card hXB) hBB
  have hYleB : d.Y.card ≤ B := le_trans (Finset.card_le_card hYB) hBB
  have hXlekB : d.X.card ≤ kB := Finset.card_le_card hXB
  have hYlekB : d.Y.card ≤ kB := Finset.card_le_card hYB
  have hWyB : d.Wy ⊆ pairFinset d.HB.verts := Finset.Subset.trans hWy (pairFinset_mono hYB)
  sep_apply (show Assn.block pWOut (B * B) = ⨆ initW : List ℕ, ⌜initW.length = B * B⌝ * Assn.list pWOut initW from rfl)
  sep_apply (show Assn.block pJ (kB * kB) = ⨆ initJ : List ℕ, ⌜initJ.length = kB * kB⌝ * Assn.list pJ initJ from rfl)
  sep_apply (show Assn.block pSubZ w1 = ⨆ initZ : List ℕ, ⌜initZ.length = w1⌝ * Assn.list pSubZ initZ from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hBB_ws : (d.ell + 1) * (d.ell + 1) < 2 ^ ws := by dsimp only [B] at hws; wr_omega
  have hBB_le : B * B ≤ w1 * w1 := Nat.mul_le_mul hBW hBW
  have hw1_le_w1w1 : w1 ≤ w1 * w1 := Nat.le_mul_self w1
  have hkB2_le : kB * kB ≤ w1 * w1 := Nat.mul_le_mul hkBW hkBW
  sep_step -- B := ell + 1
  have hB_eq : B_1 = B := hB_1; subst B_1
  sep_step -- w1 := W + 1
  have hw1_eq : w1_1 = w1 := hw1_1; subst w1_1
  sep_step from (initW, 0) -- fillP pWOut
  sep_step from (initJ, 0) -- fillP pJ
  sep_step from (initZ, 0) -- fillP pSubZ
  sep_step from (d.W, d.HB.verts, d.X) -- subIndP X
  sep_step from (d.W, d.HB.verts, d.Y) -- subIndP Y
  sep_apply (show Assn.list pEdges (encodeClAdj B d.HB) =
    Assn.list pEdges (encodeBoolMat B (edgeRel d.HB.verts d.HB.edges)) from
    congrArg (Assn.list pEdges) (encodeClAdj_eq_edgeRel (H := d.HB) hBB))
  sep_apply (show Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) =
    Assn.list pWy (encodeBoolMat B (edgeRel d.Y d.Wy)) from
    congrArg (Assn.list pWy) (encodeClAdj_eq_edgeRel (H := ⟨d.Y, d.Wy⟩) hYleB))
  sep_apply (show Assn.list pWOut (List.replicate initW.length 0) =
    Assn.list pWOut (encodeBoolMat B (edgeRel d.X ∅)) from by
    rw [‹initW.length = B * B›, edgeRel_empty, encodeBoolMat_false])
  sep_apply (show Assn.list pJ (List.replicate initJ.length 0) =
    Assn.list pJ (encodeBoolMat kB (fun _ _ => false)) from by
    rw [‹initJ.length = kB * kB›, encodeBoolMat_false])
  have hpreW : ZetaAddAdjPre ws d.Y d.X ∅ d.Wy B B false
      (subIndicator d.W d.HB.verts d.X) (edgeRel d.Y d.Wy) := by
    refine ⟨hYleB, hXleB, edgeRel_src_ok _ _, (fun h => by cases h), ?_⟩
    rw [subIndicator_length]; wr_omega
  sep_step from (⟨d.Y, d.X, ∅, d.Wy, B, B, false,
    subIndicator d.W d.HB.verts d.X, edgeRel d.Y d.Wy, edgeRel d.X ∅⟩ : ZetaAddAdjMatIn)
  have hws_cpy : B * B + (subIndicator d.W d.HB.verts d.X).length + 64 < 2 ^ ws := by
    rw [subIndicator_length]; wr_omega
  have hforb_false : false = true → kB ≤ (subIndicator d.W d.HB.verts d.X).length ∧
      ∀ i < kB, (subIndicator d.W d.HB.verts d.X).getD i 0 ≤ 1 := fun h => by cases h
  sep_step from (⟨B, kB, false, subIndicator d.W d.HB.verts d.X,
    edgeRel d.HB.verts d.HB.edges, fun _ _ => false⟩ : ZetaCopySubAdjIn)
  have hJ1_eq : encodeBoolMat kB (copySubAdjMatRel (edgeRel d.HB.verts d.HB.edges) (fun _ _ => false)
        (subIndicator d.W d.HB.verts d.X) false kB kB) =
      encodeBoolMat kB (edgeRel d.HB.verts d.HB.edges) := by
    have := copySubAdjMatRel_edgeRel_eq (V := d.HB.verts) (Forb := d.X) (E := d.HB.edges)
      (forbList := subIndicator d.W d.HB.verts d.X) false (fun h => by cases h)
    simpa only [Bool.false_eq_true, ↓reduceIte, encodeBndAdj_eq_edgeRel] using this
  sep_apply (show Assn.list pJ (encodeBoolMat kB (copySubAdjMatRel (edgeRel d.HB.verts d.HB.edges) (fun _ _ => false)
        (subIndicator d.W d.HB.verts d.X) false kB kB)) =
    Assn.list pJ (encodeBoolMat kB (edgeRel d.HB.verts d.HB.edges)) from congrArg _ hJ1_eq)
  have hpreJ2 : ZetaAddAdjPre ws d.Y d.HB.verts d.X d.Wy B kB true
      (subIndicator d.W d.HB.verts d.X) (edgeRel d.Y d.Wy) := by
    refine ⟨hYleB, le_rfl, edgeRel_src_ok _ _, fun _ => subIndicator_forb_ok hkBW, ?_⟩
    rw [subIndicator_length]; wr_omega
  sep_step from (⟨d.Y, d.HB.verts, d.X, d.Wy, B, kB, true,
    subIndicator d.W d.HB.verts d.X, edgeRel d.Y d.Wy, edgeRel d.HB.verts d.HB.edges⟩ : ZetaAddAdjMatIn)
  sep_apply (show Assn.list pEdges (encodeBoolMat B (edgeRel d.HB.verts d.HB.edges)) =
    Assn.list pEdges (encodeClAdj B d.HB) from
    (congrArg (Assn.list pEdges) (encodeClAdj_eq_edgeRel (H := d.HB) hBB)).symm)
  sep_apply (show Assn.list pWy (encodeBoolMat B (edgeRel d.Y d.Wy)) =
    Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) from
    (congrArg (Assn.list pWy) (encodeClAdj_eq_edgeRel (H := ⟨d.Y, d.Wy⟩) hYleB)).symm)
  have hW_eq : encodeBoolMat B (addAdjMatRel d.Y d.X ∅ d.Wy false (edgeRel d.X ∅) d.Y.card) =
      encodeClAdj B ⟨d.X, d.Wy ∩ pairFinset d.X⟩ := by
    rw [addAdjMatRel_edgeRel_eq hWy false B]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.empty_union]
    exact (encodeClAdj_eq_edgeRel (M := B) (H := ⟨d.X, d.Wy ∩ pairFinset d.X⟩) hXleB).symm
  have hJ_eq : encodeBoolMat kB (addAdjMatRel d.Y d.HB.verts d.X d.Wy true (edgeRel d.HB.verts d.HB.edges) d.Y.card) =
      encodeBndAdj d.HB.verts (d.HB.edges ∪ (d.Wy \ pairFinset d.X)) := by
    rw [addAdjMatRel_edgeRel_eq hWy true kB]
    simp only [↓reduceIte, Finset.inter_eq_left.mpr hWyB]
    exact (encodeBndAdj_eq_edgeRel d.HB.verts _).symm
  sep_apply (show Assn.list pWOut (encodeBoolMat B (addAdjMatRel d.Y d.X ∅ d.Wy false (edgeRel d.X ∅) d.Y.card)) =
    Assn.list pWOut (encodeClAdj B ⟨d.X, d.Wy ∩ pairFinset d.X⟩) from congrArg _ hW_eq)
  sep_apply (show Assn.list pJ (encodeBoolMat kB (addAdjMatRel d.Y d.HB.verts d.X d.Wy true (edgeRel d.HB.verts d.HB.edges) d.Y.card)) =
    Assn.list pJ (encodeBndAdj d.HB.verts (d.HB.edges ∪ (d.Wy \ pairFinset d.X))) from congrArg _ hJ_eq)
  sep_apply (show Assn.list pSubZ (List.replicate initZ.length 0) =
    Assn.list pSubZ (subIndicator d.W d.HB.verts ∅) from by rw [‹initZ.length = w1›, subIndicator_empty])
  have hcost_ok :
      Kfill * (initW.length + 1) + Kfill * (initJ.length + 1) + Kfill * (initZ.length + 1) +
      Ksub * (d.W + d.HB.verts.card * (d.X.card + 1) + 1) + Ksub * (d.W + d.HB.verts.card * (d.Y.card + 1) + 1) +
      Kadd * (d.Y.card * (d.Y.card + 1) * (d.X.card + 1) + 1) +
      (kB * (kB * 120 + 130) + 40) +
      Kadd * (d.Y.card * (d.Y.card + 1) * (d.HB.verts.card + 1) + 1) ≤
      Kfill * (B * B + w1 * w1 + w1 + 3) +
      Ksub * (2 * d.W + 2 * w1 * (d.W + 2) + 2) +
      Kadd * (2 * w1 * (d.W + 2) * (d.W + 2) + 2) +
      w1 * (w1 * 120 + 130) + 40 := by
    rw [‹initW.length = B * B›, ‹initJ.length = kB * kB›, ‹initZ.length = w1›]
    change Kfill * (B * B + 1) + Kfill * (kB * kB + 1) + Kfill * (w1 + 1) +
      Ksub * (d.W + kB * (d.X.card + 1) + 1) + Ksub * (d.W + kB * (d.Y.card + 1) + 1) +
      Kadd * (d.Y.card * (d.Y.card + 1) * (d.X.card + 1) + 1) +
      (kB * (kB * 120 + 130) + 40) +
      Kadd * (d.Y.card * (d.Y.card + 1) * (kB + 1) + 1) ≤ _
    have hf1 : Kfill * (B * B + 1) + Kfill * (kB * kB + 1) + Kfill * (w1 + 1) ≤
        Kfill * (B * B + w1 * w1 + w1 + 3) := by
      have : (B * B + 1) + (kB * kB + 1) + (w1 + 1) ≤ B * B + w1 * w1 + w1 + 3 := by wr_omega
      have hmul := Nat.mul_le_mul_left Kfill this
      have hring : Kfill * ((B * B + 1) + (kB * kB + 1) + (w1 + 1)) =
          Kfill * (B * B + 1) + Kfill * (kB * kB + 1) + Kfill * (w1 + 1) := by ring
      wr_omega
    have hs1 : Ksub * (d.W + kB * (d.X.card + 1) + 1) + Ksub * (d.W + kB * (d.Y.card + 1) + 1) ≤
        Ksub * (2 * d.W + 2 * w1 * (d.W + 2) + 2) := by
      have h1 : kB * (d.X.card + 1) ≤ w1 * (d.W + 2) := Nat.mul_le_mul hkBW (by wr_omega)
      have h2 : kB * (d.Y.card + 1) ≤ w1 * (d.W + 2) := Nat.mul_le_mul hkBW (by wr_omega)
      have hsum : (d.W + kB * (d.X.card + 1) + 1) + (d.W + kB * (d.Y.card + 1) + 1) ≤
          2 * d.W + 2 * w1 * (d.W + 2) + 2 := by
        have : 2 * w1 * (d.W + 2) = w1 * (d.W + 2) + w1 * (d.W + 2) := by ring
        wr_omega
      have hmul := Nat.mul_le_mul_left Ksub hsum
      have hring : Ksub * ((d.W + kB * (d.X.card + 1) + 1) + (d.W + kB * (d.Y.card + 1) + 1)) =
          Ksub * (d.W + kB * (d.X.card + 1) + 1) + Ksub * (d.W + kB * (d.Y.card + 1) + 1) := by ring
      wr_omega
    have hkb1 : kB * (kB + 1) ≤ w1 * (d.W + 2) := Nat.mul_le_mul hkBW (by wr_omega)
    have ha_y : d.Y.card * (d.Y.card + 1) ≤ w1 * (d.W + 2) := le_trans (Nat.mul_le_mul hYlekB (by wr_omega)) hkb1
    have ha1 : d.Y.card * (d.Y.card + 1) * (d.X.card + 1) ≤ w1 * (d.W + 2) * (d.W + 2) := Nat.mul_le_mul ha_y (by wr_omega)
    have ha3 : d.Y.card * (d.Y.card + 1) * (kB + 1) ≤ w1 * (d.W + 2) * (d.W + 2) := Nat.mul_le_mul ha_y (by wr_omega)
    have ha_tot : Kadd * (d.Y.card * (d.Y.card + 1) * (d.X.card + 1) + 1) +
        Kadd * (d.Y.card * (d.Y.card + 1) * (kB + 1) + 1) ≤
        Kadd * (2 * w1 * (d.W + 2) * (d.W + 2) + 2) := by
      wr_set U := w1 * (d.W + 2) * (d.W + 2)
      have h2 : 2 * w1 * (d.W + 2) * (d.W + 2) = U + U := by dsimp only [U]; ring
      have hsum : (d.Y.card * (d.Y.card + 1) * (d.X.card + 1) + 1) +
          (d.Y.card * (d.Y.card + 1) * (kB + 1) + 1) ≤
          2 * w1 * (d.W + 2) * (d.W + 2) + 2 := by dsimp only [U] at h2; wr_omega
      have hmul := Nat.mul_le_mul_left Kadd hsum
      have hring : Kadd * ((d.Y.card * (d.Y.card + 1) * (d.X.card + 1) + 1) +
          (d.Y.card * (d.Y.card + 1) * (kB + 1) + 1)) =
          Kadd * (d.Y.card * (d.Y.card + 1) * (d.X.card + 1) + 1) +
          Kadd * (d.Y.card * (d.Y.card + 1) * (kB + 1) + 1) := by ring
      wr_omega
    have hcp : kB * (kB * 120 + 130) ≤ w1 * (w1 * 120 + 130) := Nat.mul_le_mul hkBW (by wr_omega)
    wr_omega
  sep_step -- return 0

/-- Evaluates one child DP entry `(W_y, q_y)` at a 1-child prefix node `(B_u, E_u, X, Y)`. -/
wram_def zetaEvalOneCand (prepP bkEvalP : ℕ)
    (tw, W, ell, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pWy, pQy, pWOut, pQOut, pScr) {
  w1 := W + 1
  pJ := pScr
  pSubX := pJ + w1 * w1
  pSubY := pSubX + w1
  pSubZ := pSubY + w1
  pBkScr := pSubZ + w1
  _p := prepP(W, ell, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pWy, pWOut, pJ, pSubX, pSubY, pSubZ)
  lenQ := bkEvalP(1, tw, W, kB, pJ, pSubX, pSubY, pSubZ, pQy, 1, 0, 0, pQOut, pBkScr)
  return lenQ
}

structure ZetaEvalOneCandIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  Wy : Finset (Sym2 ℕ)
  qy : BKState tw W
  capOut : ℕ

noncomputable def zetaEvalOneCandSpec (ws : ℕ) : Spec ZetaEvalOneCandIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pWy : ℕ) (pQy : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pScr : ℕ),
      let B := d.ell + 1
      ⌜args = [d.tw, d.W, d.ell, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pWy, pQy, pWOut, pQOut, pScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧
        d.Wy ⊆ pairFinset d.Y ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        d.capOut * bkStateWords d.tw d.W + zetaEvalScrWords d.tw d.W + B * B + 128 < 2 ^ ws⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) *
      Assn.list pQy (encodeBKState d.tw d.W d.qy) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * bkStateWords d.tw d.W) *
      Assn.block pScr (zetaEvalScrWords d.tw d.W)
  post := fun d args lenQ =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pWy : ℕ) (pQy : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pScr : ℕ) (qsOut : List (BKState d.tw d.W)),
      let B := d.ell + 1
      ⌜args = [d.tw, d.W, d.ell, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pWy, pQy, pWOut, pQOut, pScr] ∧
        lenQ = qsOut.length ∧
        BKStateSetRep qsOut ((bkAutomatonDet d.tw d.W).trans
          d.HB.verts d.X d.Y ∅ (d.HB.edges ∪ (d.Wy \ pairFinset d.X)) {d.qy} none)⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) *
      Assn.list pQy (encodeBKState d.tw d.W d.qy) *
      Assn.list pWOut (encodeClAdj B ⟨d.X, d.Wy ∩ pairFinset d.X⟩) *
      Assn.list pQOut (encodeBKStateList d.tw d.W qsOut) *
      Assn.block (pQOut + qsOut.length * bkStateWords d.tw d.W)
        ((d.capOut - qsOut.length) * bkStateWords d.tw d.W) *
      Assn.block pScr (zetaEvalScrWords d.tw d.W)

theorem zetaEvalOneCand_meets {ws : ℕ} {prog : Program} {f prepP bkEvalP : ℕ}
    {Tprep : ZetaPrepOneIn → ℕ} {Tbk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaEvalOneCand prepP bkEvalP))
    (hprep : Meets ws prog prepP ((zetaPrepOneSpec ws).withCost fun d _ => Tprep d))
    (hbk : Meets ws prog bkEvalP ((bkEvalSpec ws).withCost fun ⟨tw, W, _, B, _, _, _, _, qs1, _, qs2, _, _⟩ _ =>
      Tbk tw W B.card qs1.length qs2.length))
    (hTbk : ∀ tw W b1 b2 l1 l1' l2 l2', b1 ≤ b2 → l1 ≤ l1' → l2 ≤ l2' →
      Tbk tw W b1 l1 l2 ≤ Tbk tw W b2 l1' l2') :
    Meets ws prog f ((zetaEvalOneCandSpec ws).withCost fun d _ =>
      Tprep ⟨d.W, d.ell, d.HB, d.X, d.Y, d.Wy⟩ + Tbk d.tw d.W (d.W + 1) 1 1 + 80) := by
  sep_enter d with hcan hXB hYB hWy hBB hBW hcap hws
  wr_set w1 := d.W + 1
  wr_set kB := d.HB.verts.card
  have hkBW : kB ≤ w1 := le_trans hBB hBW
  sep_apply (unpack_eval_scr pScr d.tw d.W kB hkBW)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hscr_def : zetaEvalScrWords d.tw d.W = (d.W + 1) * (d.W + 1) + 3 * (d.W + 1) + bkEvalScrWords d.tw d.W := rfl
  have hbk_pos : 0 < bkEvalScrWords d.tw d.W := bkEvalScrWords_pos d.tw d.W
  have hpScr_end : pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1) < 2 ^ ws := by
    have hle : pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1) + initB.length ≤ 2 ^ ws :=
      ‹initB ≠ [] → pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1) + initB.length ≤ 2 ^ ws›
        (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  have hw1_le_w1w1 : d.W + 1 ≤ (d.W + 1) * (d.W + 1) := Nat.le_mul_self (d.W + 1)
  have hws_prep : (d.W + 1) * (d.W + 1) + 3 * (d.W + 1) + (d.ell + 1) * (d.ell + 1) + 128 < 2 ^ ws := by
    wr_omega
  sep_apply (Assn.list_le_block (a := pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1))
    (n := bkEvalScrWords d.tw d.W) ‹initB.length = bkEvalScrWords d.tw d.W›)
  sep_step -- w1 := W + 1
  have hw1_eq : w1_1 = d.W + 1 := hw1_1; subst w1_1
  sep_step -- pJ := pScr
  sep_step -- pSubX := pJ + w1 * w1
  subst pSubX
  sep_step -- pSubY := pSubX + w1
  subst pSubY
  sep_step -- pSubZ := pSubY + w1
  subst pSubZ
  sep_step -- pBkScr := pSubZ + w1
  subst pBkScr
  sep_step from (⟨d.W, d.ell, d.HB, d.X, d.Y, d.Wy⟩ : ZetaPrepOneIn)
  sep_apply (show Assn.list pQy (encodeBKState d.tw d.W d.qy) =
    Assn.list pQy (encodeBKStateList d.tw d.W [d.qy]) *
    Assn.list 0 (encodeBKStateList d.tw d.W []) from by simp only [encodeBKStateList, List.flatMap_nil, List.flatMap_cons, List.append_nil, Assn.list_nil, mul_one])
  have hrep1 : BKStateSetRep [d.qy] ({d.qy} : Finset (BKState d.tw d.W)) := bkStateSetRep_singleton d.qy
  have hrep0 : BKStateSetRep ([] : List (BKState d.tw d.W)) ∅ := bkStateSetRep_empty
  have hempty_sub : (∅ : Finset ℕ) ⊆ d.HB.verts := Finset.empty_subset _
  sep_step from (⟨d.tw, d.W, 1, d.HB.verts, d.X, d.Y, ∅,
    d.HB.edges ∪ (d.Wy \ pairFinset d.X), [d.qy], {d.qy}, [], ∅, d.capOut⟩ :
    Σ tw W : ℕ, ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset (Sym2 ℕ) ×
      List (BKState tw W) × Finset (BKState tw W) ×
      List (BKState tw W) × Finset (BKState tw W) × ℕ)
  sep_apply (show Assn.list pQy (encodeBKStateList d.tw d.W [d.qy]) *
    Assn.list 0 (encodeBKStateList d.tw d.W []) =
    Assn.list pQy (encodeBKState d.tw d.W d.qy) from by simp only [encodeBKStateList, List.flatMap_nil, List.flatMap_cons, List.append_nil, Assn.list_nil, mul_one])
  sep_apply (repack_eval_scr pScr d.tw d.W kB hkBW (encodeBndAdj_length d.HB.verts _)
    (subIndicator_length d.W d.HB.verts d.X) (subIndicator_length d.W d.HB.verts d.Y)
    (subIndicator_length d.W d.HB.verts ∅))
  have hrep_tr : BKStateSetRep qsOut ((bkAutomatonDet d.tw d.W).trans
      d.HB.verts d.X d.Y ∅ (d.HB.edges ∪ (d.Wy \ pairFinset d.X)) {d.qy} none) :=
    bkEval_trans1_rep hXB hYB (Finset.empty_subset _)
      (‹∀ (hX : d.X ⊆ d.HB.verts) (hY : d.Y ⊆ d.HB.verts) (hZ : ∅ ⊆ d.HB.verts), _›
        hXB hYB (Finset.empty_subset _))
  have hbk_le : Tbk d.tw d.W d.HB.verts.card ([d.qy] : List (BKState d.tw d.W)).length ([] : List (BKState d.tw d.W)).length ≤
      Tbk d.tw d.W w1 1 1 :=
    hTbk d.tw d.W kB w1 1 1 0 1 hkBW le_rfl (Nat.zero_le 1)
  sep_step -- return lenQ

end ZetaEvalOneCand

/-! ## Section 5: `zetaPrepTwoSubs`, `zetaPrepTwoMats`, & `zetaEvalTwoCand` -/

section ZetaEvalTwoCand

/-- Step 1 of 2-child candidate prep: zeroes `pWOut`/`pJ` and fills `pSubX/pSubY/pSubZ`. -/
wram_def zetaPrepTwoSubs (fillP subIndP : ℕ)
    (W, ell, pBag, kB, pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pWOut, pJ, pSubX, pSubY, pSubZ) {
  B := ell + 1
  _f0 := fillP(pWOut, B * B, 0)
  _f1 := fillP(pJ, kB * kB, 0)
  _sx := subIndP(W, pBag, kB, pAdhX, kX, pSubX)
  _sy := subIndP(W, pBag, kB, pAdhY, kY, pSubY)
  _sz := subIndP(W, pBag, kB, pAdhZ, kZ, pSubZ)
  return 0
}

structure ZetaPrepTwoSubsIn where
  W : ℕ
  ell : ℕ
  B_v : Finset ℕ
  X : Finset ℕ
  Y : Finset ℕ
  Z : Finset ℕ

def zetaPrepTwoSubsSpec (ws : ℕ) : Spec ZetaPrepTwoSubsIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pWOut : ℕ) (pJ : ℕ) (pSubX : ℕ) (pSubY : ℕ) (pSubZ : ℕ),
      let B := d.ell + 1
      let w1 := d.W + 1
      ⌜args = [d.W, d.ell, pBag, d.B_v.card, pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          pWOut, pJ, pSubX, pSubY, pSubZ] ∧
        d.X ⊆ d.B_v ∧ d.Y ⊆ d.B_v ∧ d.Z ⊆ d.B_v ∧
        d.B_v.card ≤ B ∧ B ≤ w1 ∧
        w1 * w1 + 3 * w1 + B * B + 128 < 2 ^ ws⌝ *
      Assn.list pBag (d.B_v.sort (· ≤ ·)) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pJ (d.B_v.card * d.B_v.card) *
      Assn.block pSubX w1 * Assn.block pSubY w1 * Assn.block pSubZ w1
  post := fun d args _ =>
    ⨆ (pBag : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pWOut : ℕ) (pJ : ℕ) (pSubX : ℕ) (pSubY : ℕ) (pSubZ : ℕ),
      let B := d.ell + 1
      ⌜args = [d.W, d.ell, pBag, d.B_v.card, pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          pWOut, pJ, pSubX, pSubY, pSubZ]⌝ *
      Assn.list pBag (d.B_v.sort (· ≤ ·)) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pWOut (encodeBoolMat B (edgeRel d.X ∅)) *
      Assn.list pJ (encodeBoolMat d.B_v.card (fun _ _ => false)) *
      Assn.list pSubX (subIndicator d.W d.B_v d.X) *
      Assn.list pSubY (subIndicator d.W d.B_v d.Y) *
      Assn.list pSubZ (subIndicator d.W d.B_v d.Z)

theorem zetaPrepTwoSubs_meets {ws : ℕ} {prog : Program} {f fillP subIndP : ℕ}
    {Kfill Ksub : ℕ}
    (hf : prog.procs[f]? = some (zetaPrepTwoSubs fillP subIndP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun (xs, _) _ => Kfill * (xs.length + 1)))
    (hsub : Meets ws prog subIndP ((zetaSubIndSpec ws).withCost fun (W, B, S) _ =>
      Ksub * (W + B.card * (S.card + 1) + 1))) :
    Meets ws prog f ((zetaPrepTwoSubsSpec ws).withCost fun d _ =>
      Kfill * ((d.ell + 1) * (d.ell + 1) + (d.W + 1) * (d.W + 1) + 2) +
      Ksub * (3 * d.W + 3 * (d.W + 1) * (d.W + 2) + 3) + 120) := by
  sep_enter d with hXB hYB hZB hBB hBW hws
  wr_set B := d.ell + 1
  wr_set w1 := d.W + 1
  wr_set kB := d.B_v.card
  have hkBW : kB ≤ w1 := le_trans hBB hBW
  have hXlekB : d.X.card ≤ kB := Finset.card_le_card hXB
  have hYlekB : d.Y.card ≤ kB := Finset.card_le_card hYB
  have hZlekB : d.Z.card ≤ kB := Finset.card_le_card hZB
  sep_apply (show Assn.block pWOut (B * B) = ⨆ initW : List ℕ, ⌜initW.length = B * B⌝ * Assn.list pWOut initW from rfl)
  sep_apply (show Assn.block pJ (kB * kB) = ⨆ initJ : List ℕ, ⌜initJ.length = kB * kB⌝ * Assn.list pJ initJ from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hkB2_le : kB * kB ≤ w1 * w1 := Nat.mul_le_mul hkBW hkBW
  have hBB_ws : (d.ell + 1) * (d.ell + 1) < 2 ^ ws := by dsimp only [B] at hws; wr_omega
  sep_step -- B := ell + 1
  have hB_eq : B_1 = B := hB_1; subst B_1
  sep_step from (initW, 0) -- fillP pWOut
  sep_step from (initJ, 0) -- fillP pJ
  sep_step from (d.W, d.B_v, d.X) -- subIndP X
  sep_step from (d.W, d.B_v, d.Y) -- subIndP Y
  sep_step from (d.W, d.B_v, d.Z) -- subIndP Z
  sep_apply (show Assn.list pWOut (List.replicate initW.length 0) =
    Assn.list pWOut (encodeBoolMat B (edgeRel d.X ∅)) from by
    rw [‹initW.length = B * B›, edgeRel_empty, encodeBoolMat_false])
  sep_apply (show Assn.list pJ (List.replicate initJ.length 0) =
    Assn.list pJ (encodeBoolMat kB (fun _ _ => false)) from by
    rw [‹initJ.length = kB * kB›, encodeBoolMat_false])
  have hcost_ok :
      Kfill * (initW.length + 1) + Kfill * (initJ.length + 1) +
      Ksub * (d.W + d.B_v.card * (d.X.card + 1) + 1) + Ksub * (d.W + d.B_v.card * (d.Y.card + 1) + 1) +
      Ksub * (d.W + d.B_v.card * (d.Z.card + 1) + 1) ≤
      Kfill * (B * B + w1 * w1 + 2) + Ksub * (3 * d.W + 3 * w1 * (d.W + 2) + 3) := by
    rw [‹initW.length = B * B›, ‹initJ.length = kB * kB›]
    change Kfill * (B * B + 1) + Kfill * (kB * kB + 1) +
      Ksub * (d.W + kB * (d.X.card + 1) + 1) + Ksub * (d.W + kB * (d.Y.card + 1) + 1) +
      Ksub * (d.W + kB * (d.Z.card + 1) + 1) ≤ _
    have hf1 : Kfill * (B * B + 1) + Kfill * (kB * kB + 1) ≤ Kfill * (B * B + w1 * w1 + 2) := by
      have : (B * B + 1) + (kB * kB + 1) ≤ B * B + w1 * w1 + 2 := by wr_omega
      have hmul := Nat.mul_le_mul_left Kfill this
      have hring : Kfill * ((B * B + 1) + (kB * kB + 1)) = Kfill * (B * B + 1) + Kfill * (kB * kB + 1) := by ring
      wr_omega
    have hs1 : Ksub * (d.W + kB * (d.X.card + 1) + 1) + Ksub * (d.W + kB * (d.Y.card + 1) + 1) +
        Ksub * (d.W + kB * (d.Z.card + 1) + 1) ≤ Ksub * (3 * d.W + 3 * w1 * (d.W + 2) + 3) := by
      have h1 : kB * (d.X.card + 1) ≤ w1 * (d.W + 2) := Nat.mul_le_mul hkBW (by wr_omega)
      have h2 : kB * (d.Y.card + 1) ≤ w1 * (d.W + 2) := Nat.mul_le_mul hkBW (by wr_omega)
      have h3 : kB * (d.Z.card + 1) ≤ w1 * (d.W + 2) := Nat.mul_le_mul hkBW (by wr_omega)
      have hsum : (d.W + kB * (d.X.card + 1) + 1) + (d.W + kB * (d.Y.card + 1) + 1) +
          (d.W + kB * (d.Z.card + 1) + 1) ≤ 3 * d.W + 3 * w1 * (d.W + 2) + 3 := by
        have : 3 * w1 * (d.W + 2) = w1 * (d.W + 2) + w1 * (d.W + 2) + w1 * (d.W + 2) := by ring
        wr_omega
      have hmul := Nat.mul_le_mul_left Ksub hsum
      have hring : Ksub * ((d.W + kB * (d.X.card + 1) + 1) + (d.W + kB * (d.Y.card + 1) + 1) +
          (d.W + kB * (d.Z.card + 1) + 1)) =
          Ksub * (d.W + kB * (d.X.card + 1) + 1) + Ksub * (d.W + kB * (d.Y.card + 1) + 1) +
          Ksub * (d.W + kB * (d.Z.card + 1) + 1) := by ring
      wr_omega
    wr_omega
  sep_step -- return 0

/-- Step 2a of 2-child candidate prep: fills `pWOut` with `(W_y ∪ W_z) ∩ pairFinset X`. -/
wram_def zetaPrepTwoW (addAdjP : ℕ)
    (ell, pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pWy, pWz, pWOut, pSubX) {
  B := ell + 1
  _aWy := addAdjP(pAdhY, kY, pWy, B, pAdhX, kX, pWOut, B, pSubX, 0)
  _aWz := addAdjP(pAdhZ, kZ, pWz, B, pAdhX, kX, pWOut, B, pSubX, 0)
  return 0
}

structure ZetaPrepTwoWIn where
  W : ℕ
  ell : ℕ
  B_v : Finset ℕ
  X : Finset ℕ
  Y : Finset ℕ
  Z : Finset ℕ
  Wy : Finset (Sym2 ℕ)
  Wz : Finset (Sym2 ℕ)

noncomputable def zetaPrepTwoWSpec (ws : ℕ) : Spec ZetaPrepTwoWIn where
  pre := fun d args =>
    ⨆ (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ) (pWy : ℕ) (pWz : ℕ) (pWOut : ℕ) (pSubX : ℕ),
      let B := d.ell + 1
      let w1 := d.W + 1
      ⌜args = [d.ell, pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card, pWy, pWz, pWOut, pSubX] ∧
        d.X ⊆ d.B_v ∧ d.Y ⊆ d.B_v ∧ d.Z ⊆ d.B_v ∧
        d.Wy ⊆ pairFinset d.Y ∧ d.Wz ⊆ pairFinset d.Z ∧
        d.B_v.card ≤ B ∧ B ≤ w1 ∧
        w1 * w1 + 3 * w1 + B * B + 128 < 2 ^ ws⌝ *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) *
      Assn.list pWz (encodeClAdj B ⟨d.Z, d.Wz⟩) *
      Assn.list pWOut (encodeBoolMat B (edgeRel d.X ∅)) *
      Assn.list pSubX (subIndicator d.W d.B_v d.X)
  post := fun d args _ =>
    ⨆ (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ) (pWy : ℕ) (pWz : ℕ) (pWOut : ℕ) (pSubX : ℕ),
      let B := d.ell + 1
      ⌜args = [d.ell, pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card, pWy, pWz, pWOut, pSubX]⌝ *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) *
      Assn.list pWz (encodeClAdj B ⟨d.Z, d.Wz⟩) *
      Assn.list pWOut (encodeClAdj B ⟨d.X, (d.Wy ∪ d.Wz) ∩ pairFinset d.X⟩) *
      Assn.list pSubX (subIndicator d.W d.B_v d.X)

theorem zetaPrepTwoW_meets {ws : ℕ} {prog : Program} {f addAdjP Kadd : ℕ}
    (hf : prog.procs[f]? = some (zetaPrepTwoW addAdjP))
    (hadd : Meets ws prog addAdjP ((zetaAddAdjMatSpec ws).withCost fun d _ =>
      Kadd * (d.Vsrc.card * (d.Vsrc.card + 1) * (d.Vdst.card + 1) + 1))) :
    Meets ws prog f ((zetaPrepTwoWSpec ws).withCost fun d _ =>
      Kadd * (2 * (d.W + 1) * (d.W + 2) * (d.W + 2) + 2) + 80) := by
  sep_enter d with hXB hYB hZB hWy hWz hBB hBW hws
  wr_set B := d.ell + 1
  wr_set w1 := d.W + 1
  wr_set kB := d.B_v.card
  have hkBW : kB ≤ w1 := le_trans hBB hBW
  have hXleB : d.X.card ≤ B := le_trans (Finset.card_le_card hXB) hBB
  have hYleB : d.Y.card ≤ B := le_trans (Finset.card_le_card hYB) hBB
  have hZleB : d.Z.card ≤ B := le_trans (Finset.card_le_card hZB) hBB
  have hXlekB : d.X.card ≤ kB := Finset.card_le_card hXB
  have hYlekB : d.Y.card ≤ kB := Finset.card_le_card hYB
  have hZlekB : d.Z.card ≤ kB := Finset.card_le_card hZB
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hBB_ws : (d.ell + 1) * (d.ell + 1) < 2 ^ ws := by dsimp only [B] at hws; wr_omega
  have hBB_le : B * B ≤ w1 * w1 := Nat.mul_le_mul hBW hBW
  sep_step -- B := ell + 1
  have hB_eq : B_1 = B := hB_1; subst B_1
  sep_apply (show Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) =
    Assn.list pWy (encodeBoolMat B (edgeRel d.Y d.Wy)) from
    congrArg (Assn.list pWy) (encodeClAdj_eq_edgeRel (H := ⟨d.Y, d.Wy⟩) hYleB))
  sep_apply (show Assn.list pWz (encodeClAdj B ⟨d.Z, d.Wz⟩) =
    Assn.list pWz (encodeBoolMat B (edgeRel d.Z d.Wz)) from
    congrArg (Assn.list pWz) (encodeClAdj_eq_edgeRel (H := ⟨d.Z, d.Wz⟩) hZleB))
  have hpreWy : ZetaAddAdjPre ws d.Y d.X ∅ d.Wy B B false
      (subIndicator d.W d.B_v d.X) (edgeRel d.Y d.Wy) := by
    refine ⟨hYleB, hXleB, edgeRel_src_ok _ _, (fun h => by cases h), ?_⟩
    rw [subIndicator_length]; wr_omega
  sep_step from (⟨d.Y, d.X, ∅, d.Wy, B, B, false,
    subIndicator d.W d.B_v d.X, edgeRel d.Y d.Wy, edgeRel d.X ∅⟩ : ZetaAddAdjMatIn)
  sep_apply (show Assn.list pWOut (encodeBoolMat B (addAdjMatRel d.Y d.X ∅ d.Wy false (edgeRel d.X ∅) d.Y.card)) =
    Assn.list pWOut (encodeBoolMat B (edgeRel d.X (d.Wy ∩ pairFinset d.X))) from by
    rw [addAdjMatRel_edgeRel_eq hWy false B]; simp)
  have hpreWz : ZetaAddAdjPre ws d.Z d.X ∅ d.Wz B B false
      (subIndicator d.W d.B_v d.X) (edgeRel d.Z d.Wz) := by
    refine ⟨hZleB, hXleB, edgeRel_src_ok _ _, (fun h => by cases h), ?_⟩
    rw [subIndicator_length]; wr_omega
  sep_step from (⟨d.Z, d.X, ∅, d.Wz, B, B, false,
    subIndicator d.W d.B_v d.X, edgeRel d.Z d.Wz, edgeRel d.X (d.Wy ∩ pairFinset d.X)⟩ : ZetaAddAdjMatIn)
  sep_apply (show Assn.list pWy (encodeBoolMat B (edgeRel d.Y d.Wy)) =
    Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) from
    (congrArg (Assn.list pWy) (encodeClAdj_eq_edgeRel (H := ⟨d.Y, d.Wy⟩) hYleB)).symm)
  sep_apply (show Assn.list pWz (encodeBoolMat B (edgeRel d.Z d.Wz)) =
    Assn.list pWz (encodeClAdj B ⟨d.Z, d.Wz⟩) from
    (congrArg (Assn.list pWz) (encodeClAdj_eq_edgeRel (H := ⟨d.Z, d.Wz⟩) hZleB)).symm)
  have hW_eq : encodeBoolMat B (addAdjMatRel d.Z d.X ∅ d.Wz false (edgeRel d.X (d.Wy ∩ pairFinset d.X)) d.Z.card) =
      encodeClAdj B ⟨d.X, (d.Wy ∪ d.Wz) ∩ pairFinset d.X⟩ := by
    rw [addAdjMatRel_edgeRel_eq hWz false B]
    simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.union_inter_distrib_right]
    exact (encodeClAdj_eq_edgeRel (M := B) (H := ⟨d.X, (d.Wy ∪ d.Wz) ∩ pairFinset d.X⟩) hXleB).symm
  sep_apply (show Assn.list pWOut (encodeBoolMat B (addAdjMatRel d.Z d.X ∅ d.Wz false (edgeRel d.X (d.Wy ∩ pairFinset d.X)) d.Z.card)) =
    Assn.list pWOut (encodeClAdj B ⟨d.X, (d.Wy ∪ d.Wz) ∩ pairFinset d.X⟩) from congrArg _ hW_eq)
  have hcost_ok :
      Kadd * (d.Y.card * (d.Y.card + 1) * (d.X.card + 1) + 1) +
      Kadd * (d.Z.card * (d.Z.card + 1) * (d.X.card + 1) + 1) ≤
      Kadd * (2 * w1 * (d.W + 2) * (d.W + 2) + 2) := by
    have hkb1 : kB * (kB + 1) ≤ w1 * (d.W + 2) := Nat.mul_le_mul hkBW (by wr_omega)
    have ha_y : d.Y.card * (d.Y.card + 1) ≤ w1 * (d.W + 2) := le_trans (Nat.mul_le_mul hYlekB (by wr_omega)) hkb1
    have ha_z : d.Z.card * (d.Z.card + 1) ≤ w1 * (d.W + 2) := le_trans (Nat.mul_le_mul hZlekB (by wr_omega)) hkb1
    have ha1 : d.Y.card * (d.Y.card + 1) * (d.X.card + 1) ≤ w1 * (d.W + 2) * (d.W + 2) := Nat.mul_le_mul ha_y (by wr_omega)
    have ha2 : d.Z.card * (d.Z.card + 1) * (d.X.card + 1) ≤ w1 * (d.W + 2) * (d.W + 2) := Nat.mul_le_mul ha_z (by wr_omega)
    wr_set U := w1 * (d.W + 2) * (d.W + 2)
    have h2 : 2 * w1 * (d.W + 2) * (d.W + 2) = U + U := by dsimp only [U]; ring
    have hsum : (d.Y.card * (d.Y.card + 1) * (d.X.card + 1) + 1) +
        (d.Z.card * (d.Z.card + 1) * (d.X.card + 1) + 1) ≤ 2 * w1 * (d.W + 2) * (d.W + 2) + 2 := by
      dsimp only [U] at h2; wr_omega
    have hmul := Nat.mul_le_mul_left Kadd hsum
    have hring : Kadd * ((d.Y.card * (d.Y.card + 1) * (d.X.card + 1) + 1) +
        (d.Z.card * (d.Z.card + 1) * (d.X.card + 1) + 1)) =
        Kadd * (d.Y.card * (d.Y.card + 1) * (d.X.card + 1) + 1) +
        Kadd * (d.Z.card * (d.Z.card + 1) * (d.X.card + 1) + 1) := by ring
    wr_omega
  sep_step -- return 0

/-- Step 2b of 2-child candidate prep: fills `pJ` with `E_u ∪ ((W_y ∪ W_z) \ pairFinset X)`. -/
wram_def zetaPrepTwoJ (addAdjP copySubP : ℕ)
    (ell, pBag, kB, pEdges, pAdhY, kY, pAdhZ, kZ, pWy, pWz, pJ, pSubX) {
  B := ell + 1
  _aJ1 := copySubP(pEdges, B, kB, pJ, pSubX, 0)
  _aJ2 := addAdjP(pAdhY, kY, pWy, B, pBag, kB, pJ, kB, pSubX, 1)
  _aJ3 := addAdjP(pAdhZ, kZ, pWz, B, pBag, kB, pJ, kB, pSubX, 1)
  return 0
}

structure ZetaPrepTwoJIn where
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  Z : Finset ℕ
  Wy : Finset (Sym2 ℕ)
  Wz : Finset (Sym2 ℕ)

noncomputable def zetaPrepTwoJSpec (ws : ℕ) : Spec ZetaPrepTwoJIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ) (pWy : ℕ) (pWz : ℕ) (pJ : ℕ) (pSubX : ℕ),
      let B := d.ell + 1
      let w1 := d.W + 1
      ⌜args = [d.ell, pBag, d.HB.verts.card, pEdges, pAdhY, d.Y.card, pAdhZ, d.Z.card, pWy, pWz, pJ, pSubX] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧ d.Z ⊆ d.HB.verts ∧
        d.Wy ⊆ pairFinset d.Y ∧ d.Wz ⊆ pairFinset d.Z ∧
        d.HB.verts.card ≤ B ∧ B ≤ w1 ∧
        w1 * w1 + 3 * w1 + B * B + 128 < 2 ^ ws⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) *
      Assn.list pWz (encodeClAdj B ⟨d.Z, d.Wz⟩) *
      Assn.list pJ (encodeBoolMat d.HB.verts.card (fun _ _ => false)) *
      Assn.list pSubX (subIndicator d.W d.HB.verts d.X)
  post := fun d args _ =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ) (pWy : ℕ) (pWz : ℕ) (pJ : ℕ) (pSubX : ℕ),
      let B := d.ell + 1
      ⌜args = [d.ell, pBag, d.HB.verts.card, pEdges, pAdhY, d.Y.card, pAdhZ, d.Z.card, pWy, pWz, pJ, pSubX]⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) *
      Assn.list pWz (encodeClAdj B ⟨d.Z, d.Wz⟩) *
      Assn.list pJ (encodeBndAdj d.HB.verts (d.HB.edges ∪ ((d.Wy ∪ d.Wz) \ pairFinset d.X))) *
      Assn.list pSubX (subIndicator d.W d.HB.verts d.X)

theorem zetaPrepTwoJ_meets {ws : ℕ} {prog : Program} {f addAdjP copySubP Kadd : ℕ}
    (hf : prog.procs[f]? = some (zetaPrepTwoJ addAdjP copySubP))
    (hadd : Meets ws prog addAdjP ((zetaAddAdjMatSpec ws).withCost fun d _ =>
      Kadd * (d.Vsrc.card * (d.Vsrc.card + 1) * (d.Vdst.card + 1) + 1)))
    (hcpy : Meets ws prog copySubP ((zetaCopySubAdjSpec ws).withCost fun d _ => d.k * (d.k * 120 + 130) + 40)) :
    Meets ws prog f ((zetaPrepTwoJSpec ws).withCost fun d _ =>
      Kadd * (2 * (d.W + 1) * (d.W + 2) * (d.W + 2) + 2) +
      (d.W + 1) * ((d.W + 1) * 120 + 130) + 120) := by
  sep_enter d with hcan hXB hYB hZB hWy hWz hBB hBW hws
  wr_set B := d.ell + 1
  wr_set w1 := d.W + 1
  wr_set kB := d.HB.verts.card
  have hkBW : kB ≤ w1 := le_trans hBB hBW
  have hYleB : d.Y.card ≤ B := le_trans (Finset.card_le_card hYB) hBB
  have hZleB : d.Z.card ≤ B := le_trans (Finset.card_le_card hZB) hBB
  have hYlekB : d.Y.card ≤ kB := Finset.card_le_card hYB
  have hZlekB : d.Z.card ≤ kB := Finset.card_le_card hZB
  have hWyB : d.Wy ⊆ pairFinset d.HB.verts := Finset.Subset.trans hWy (pairFinset_mono hYB)
  have hWzB : d.Wz ⊆ pairFinset d.HB.verts := Finset.Subset.trans hWz (pairFinset_mono hZB)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hBB_ws : (d.ell + 1) * (d.ell + 1) < 2 ^ ws := by dsimp only [B] at hws; wr_omega
  have hBB_le : B * B ≤ w1 * w1 := Nat.mul_le_mul hBW hBW
  have hkB2_le : kB * kB ≤ w1 * w1 := Nat.mul_le_mul hkBW hkBW
  sep_step -- B := ell + 1
  have hB_eq : B_1 = B := hB_1; subst B_1
  sep_apply (show Assn.list pEdges (encodeClAdj B d.HB) =
    Assn.list pEdges (encodeBoolMat B (edgeRel d.HB.verts d.HB.edges)) from
    congrArg (Assn.list pEdges) (encodeClAdj_eq_edgeRel (H := d.HB) hBB))
  sep_apply (show Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) =
    Assn.list pWy (encodeBoolMat B (edgeRel d.Y d.Wy)) from
    congrArg (Assn.list pWy) (encodeClAdj_eq_edgeRel (H := ⟨d.Y, d.Wy⟩) hYleB))
  sep_apply (show Assn.list pWz (encodeClAdj B ⟨d.Z, d.Wz⟩) =
    Assn.list pWz (encodeBoolMat B (edgeRel d.Z d.Wz)) from
    congrArg (Assn.list pWz) (encodeClAdj_eq_edgeRel (H := ⟨d.Z, d.Wz⟩) hZleB))
  have hws_cpy : B * B + (subIndicator d.W d.HB.verts d.X).length + 64 < 2 ^ ws := by
    rw [subIndicator_length]; wr_omega
  have hforb_false : false = true → kB ≤ (subIndicator d.W d.HB.verts d.X).length ∧
      ∀ i < kB, (subIndicator d.W d.HB.verts d.X).getD i 0 ≤ 1 := fun h => by cases h
  sep_step from (⟨B, kB, false, subIndicator d.W d.HB.verts d.X,
    edgeRel d.HB.verts d.HB.edges, fun _ _ => false⟩ : ZetaCopySubAdjIn)
  have hJ1_eq : encodeBoolMat kB (copySubAdjMatRel (edgeRel d.HB.verts d.HB.edges) (fun _ _ => false)
        (subIndicator d.W d.HB.verts d.X) false kB kB) =
      encodeBoolMat kB (edgeRel d.HB.verts d.HB.edges) := by
    have := copySubAdjMatRel_edgeRel_eq (V := d.HB.verts) (Forb := d.X) (E := d.HB.edges)
      (forbList := subIndicator d.W d.HB.verts d.X) false (fun h => by cases h)
    simpa only [Bool.false_eq_true, ↓reduceIte, encodeBndAdj_eq_edgeRel] using this
  sep_apply (show Assn.list pJ (encodeBoolMat kB (copySubAdjMatRel (edgeRel d.HB.verts d.HB.edges) (fun _ _ => false)
        (subIndicator d.W d.HB.verts d.X) false kB kB)) =
    Assn.list pJ (encodeBoolMat kB (edgeRel d.HB.verts d.HB.edges)) from congrArg _ hJ1_eq)
  have hpreJ2 : ZetaAddAdjPre ws d.Y d.HB.verts d.X d.Wy B kB true
      (subIndicator d.W d.HB.verts d.X) (edgeRel d.Y d.Wy) := by
    refine ⟨hYleB, le_rfl, edgeRel_src_ok _ _, fun _ => subIndicator_forb_ok hkBW, ?_⟩
    rw [subIndicator_length]; wr_omega
  sep_step from (⟨d.Y, d.HB.verts, d.X, d.Wy, B, kB, true,
    subIndicator d.W d.HB.verts d.X, edgeRel d.Y d.Wy, edgeRel d.HB.verts d.HB.edges⟩ : ZetaAddAdjMatIn)
  sep_apply (show Assn.list pJ (encodeBoolMat kB (addAdjMatRel d.Y d.HB.verts d.X d.Wy true (edgeRel d.HB.verts d.HB.edges) d.Y.card)) =
    Assn.list pJ (encodeBoolMat kB (edgeRel d.HB.verts (d.HB.edges ∪ (d.Wy \ pairFinset d.X)))) from by
    rw [addAdjMatRel_edgeRel_eq hWy true kB]; simp [Finset.inter_eq_left.mpr hWyB])
  have hpreJ3 : ZetaAddAdjPre ws d.Z d.HB.verts d.X d.Wz B kB true
      (subIndicator d.W d.HB.verts d.X) (edgeRel d.Z d.Wz) := by
    refine ⟨hZleB, le_rfl, edgeRel_src_ok _ _, fun _ => subIndicator_forb_ok hkBW, ?_⟩
    rw [subIndicator_length]; wr_omega
  sep_step from (⟨d.Z, d.HB.verts, d.X, d.Wz, B, kB, true,
    subIndicator d.W d.HB.verts d.X, edgeRel d.Z d.Wz,
    edgeRel d.HB.verts (d.HB.edges ∪ (d.Wy \ pairFinset d.X))⟩ : ZetaAddAdjMatIn)
  sep_apply (show Assn.list pEdges (encodeBoolMat B (edgeRel d.HB.verts d.HB.edges)) =
    Assn.list pEdges (encodeClAdj B d.HB) from
    (congrArg (Assn.list pEdges) (encodeClAdj_eq_edgeRel (H := d.HB) hBB)).symm)
  sep_apply (show Assn.list pWy (encodeBoolMat B (edgeRel d.Y d.Wy)) =
    Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) from
    (congrArg (Assn.list pWy) (encodeClAdj_eq_edgeRel (H := ⟨d.Y, d.Wy⟩) hYleB)).symm)
  sep_apply (show Assn.list pWz (encodeBoolMat B (edgeRel d.Z d.Wz)) =
    Assn.list pWz (encodeClAdj B ⟨d.Z, d.Wz⟩) from
    (congrArg (Assn.list pWz) (encodeClAdj_eq_edgeRel (H := ⟨d.Z, d.Wz⟩) hZleB)).symm)
  have hJ_eq : encodeBoolMat kB (addAdjMatRel d.Z d.HB.verts d.X d.Wz true
        (edgeRel d.HB.verts (d.HB.edges ∪ (d.Wy \ pairFinset d.X))) d.Z.card) =
      encodeBndAdj d.HB.verts (d.HB.edges ∪ ((d.Wy ∪ d.Wz) \ pairFinset d.X)) := by
    rw [addAdjMatRel_edgeRel_eq hWz true kB]
    simp only [↓reduceIte, Finset.inter_eq_left.mpr hWzB, Finset.union_assoc, ← Finset.union_sdiff_distrib]
    exact (encodeBndAdj_eq_edgeRel d.HB.verts _).symm
  sep_apply (show Assn.list pJ (encodeBoolMat kB (addAdjMatRel d.Z d.HB.verts d.X d.Wz true
        (edgeRel d.HB.verts (d.HB.edges ∪ (d.Wy \ pairFinset d.X))) d.Z.card)) =
    Assn.list pJ (encodeBndAdj d.HB.verts (d.HB.edges ∪ ((d.Wy ∪ d.Wz) \ pairFinset d.X))) from congrArg _ hJ_eq)
  have hcost_ok :
      (kB * (kB * 120 + 130) + 40) +
      Kadd * (d.Y.card * (d.Y.card + 1) * (d.HB.verts.card + 1) + 1) +
      Kadd * (d.Z.card * (d.Z.card + 1) * (d.HB.verts.card + 1) + 1) ≤
      Kadd * (2 * w1 * (d.W + 2) * (d.W + 2) + 2) + w1 * (w1 * 120 + 130) + 40 := by
    change (kB * (kB * 120 + 130) + 40) +
      Kadd * (d.Y.card * (d.Y.card + 1) * (kB + 1) + 1) +
      Kadd * (d.Z.card * (d.Z.card + 1) * (kB + 1) + 1) ≤ _
    have hkb1 : kB * (kB + 1) ≤ w1 * (d.W + 2) := Nat.mul_le_mul hkBW (by wr_omega)
    have ha_y : d.Y.card * (d.Y.card + 1) ≤ w1 * (d.W + 2) := le_trans (Nat.mul_le_mul hYlekB (by wr_omega)) hkb1
    have ha_z : d.Z.card * (d.Z.card + 1) ≤ w1 * (d.W + 2) := le_trans (Nat.mul_le_mul hZlekB (by wr_omega)) hkb1
    have ha4 : d.Y.card * (d.Y.card + 1) * (kB + 1) ≤ w1 * (d.W + 2) * (d.W + 2) := Nat.mul_le_mul ha_y (by wr_omega)
    have ha5 : d.Z.card * (d.Z.card + 1) * (kB + 1) ≤ w1 * (d.W + 2) * (d.W + 2) := Nat.mul_le_mul ha_z (by wr_omega)
    wr_set U := w1 * (d.W + 2) * (d.W + 2)
    have h2 : 2 * w1 * (d.W + 2) * (d.W + 2) = U + U := by dsimp only [U]; ring
    have hsum : (d.Y.card * (d.Y.card + 1) * (kB + 1) + 1) +
        (d.Z.card * (d.Z.card + 1) * (kB + 1) + 1) ≤ 2 * w1 * (d.W + 2) * (d.W + 2) + 2 := by
      dsimp only [U] at h2; wr_omega
    have hmul := Nat.mul_le_mul_left Kadd hsum
    have hring : Kadd * ((d.Y.card * (d.Y.card + 1) * (kB + 1) + 1) +
        (d.Z.card * (d.Z.card + 1) * (kB + 1) + 1)) =
        Kadd * (d.Y.card * (d.Y.card + 1) * (kB + 1) + 1) +
        Kadd * (d.Z.card * (d.Z.card + 1) * (kB + 1) + 1) := by ring
    have hcp : kB * (kB * 120 + 130) ≤ w1 * (w1 * 120 + 130) := Nat.mul_le_mul hkBW (by wr_omega)
    wr_linarith [hmul, hring, hcp]
  sep_step -- return 0

/-- Combined 2-child prep calling `zetaPrepTwoSubs`, `zetaPrepTwoW`, and `zetaPrepTwoJ`. -/
wram_def zetaPrepTwo (prepSubsP prepWP prepJP : ℕ)
    (W, ell, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pWy, pWz, pWOut, pJ, pSubX, pSubY, pSubZ) {
  _s := prepSubsP(W, ell, pBag, kB, pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pWOut, pJ, pSubX, pSubY, pSubZ)
  _w := prepWP(ell, pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pWy, pWz, pWOut, pSubX)
  _j := prepJP(ell, pBag, kB, pEdges, pAdhY, kY, pAdhZ, kZ, pWy, pWz, pJ, pSubX)
  return 0
}

noncomputable def zetaPrepTwoSpec (ws : ℕ) : Spec ZetaPrepTwoJIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pWy : ℕ) (pWz : ℕ) (pWOut : ℕ) (pJ : ℕ) (pSubX : ℕ) (pSubY : ℕ) (pSubZ : ℕ),
      let B := d.ell + 1
      let w1 := d.W + 1
      ⌜args = [d.W, d.ell, pBag, d.HB.verts.card, pEdges, pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          pWy, pWz, pWOut, pJ, pSubX, pSubY, pSubZ] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧ d.Z ⊆ d.HB.verts ∧
        d.Wy ⊆ pairFinset d.Y ∧ d.Wz ⊆ pairFinset d.Z ∧
        d.HB.verts.card ≤ B ∧ B ≤ w1 ∧
        w1 * w1 + 3 * w1 + B * B + 128 < 2 ^ ws⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) *
      Assn.list pWz (encodeClAdj B ⟨d.Z, d.Wz⟩) *
      Assn.block pWOut (B * B) *
      Assn.block pJ (d.HB.verts.card * d.HB.verts.card) *
      Assn.block pSubX w1 * Assn.block pSubY w1 * Assn.block pSubZ w1
  post := fun d args _ =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pWy : ℕ) (pWz : ℕ) (pWOut : ℕ) (pJ : ℕ) (pSubX : ℕ) (pSubY : ℕ) (pSubZ : ℕ),
      let B := d.ell + 1
      ⌜args = [d.W, d.ell, pBag, d.HB.verts.card, pEdges, pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          pWy, pWz, pWOut, pJ, pSubX, pSubY, pSubZ]⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) *
      Assn.list pWz (encodeClAdj B ⟨d.Z, d.Wz⟩) *
      Assn.list pWOut (encodeClAdj B ⟨d.X, (d.Wy ∪ d.Wz) ∩ pairFinset d.X⟩) *
      Assn.list pJ (encodeBndAdj d.HB.verts (d.HB.edges ∪ ((d.Wy ∪ d.Wz) \ pairFinset d.X))) *
      Assn.list pSubX (subIndicator d.W d.HB.verts d.X) *
      Assn.list pSubY (subIndicator d.W d.HB.verts d.Y) *
      Assn.list pSubZ (subIndicator d.W d.HB.verts d.Z)

theorem zetaPrepTwo_meets {ws : ℕ} {prog : Program} {f prepSubsP prepWP prepJP : ℕ}
    {Tsubs : ZetaPrepTwoSubsIn → ℕ} {Tw : ZetaPrepTwoWIn → ℕ} {Tj : ZetaPrepTwoJIn → ℕ}
    (hf : prog.procs[f]? = some (zetaPrepTwo prepSubsP prepWP prepJP))
    (hsubs : Meets ws prog prepSubsP ((zetaPrepTwoSubsSpec ws).withCost fun d _ => Tsubs d))
    (hw : Meets ws prog prepWP ((zetaPrepTwoWSpec ws).withCost fun d _ => Tw d))
    (hj : Meets ws prog prepJP ((zetaPrepTwoJSpec ws).withCost fun d _ => Tj d)) :
    Meets ws prog f ((zetaPrepTwoSpec ws).withCost fun d _ =>
      Tsubs ⟨d.W, d.ell, d.HB.verts, d.X, d.Y, d.Z⟩ +
      Tw ⟨d.W, d.ell, d.HB.verts, d.X, d.Y, d.Z, d.Wy, d.Wz⟩ + Tj d + 60) := by
  sep_enter d with hcan hXB hYB hZB hWy hWz hBB hBW hws
  sep_words
  sep_step from (⟨d.W, d.ell, d.HB.verts, d.X, d.Y, d.Z⟩ : ZetaPrepTwoSubsIn)
  sep_step from (⟨d.W, d.ell, d.HB.verts, d.X, d.Y, d.Z, d.Wy, d.Wz⟩ : ZetaPrepTwoWIn)
  sep_step from d
  sep_step -- return 0

/-- Evaluates one child DP pair `(W_y, q_y), (W_z, q_z)` at a 2-child prefix node
`(B_u, E_u, X, Y, Z)`. -/
wram_def zetaEvalTwoCand (prepP bkEvalP : ℕ)
    (tw, W, ell, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
     pWy, pQy, pWz, pQz, pWOut, pQOut, pScr) {
  w1 := W + 1
  pJ := pScr
  pSubX := pJ + w1 * w1
  pSubY := pSubX + w1
  pSubZ := pSubY + w1
  pBkScr := pSubZ + w1
  _p := prepP(W, ell, pBag, kB, pEdges, pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pWy, pWz, pWOut, pJ, pSubX, pSubY, pSubZ)
  lenQ := bkEvalP(2, tw, W, kB, pJ, pSubX, pSubY, pSubZ, pQy, 1, pQz, 1, pQOut, pBkScr)
  return lenQ
}

structure ZetaEvalTwoCandIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y : Finset ℕ
  Z : Finset ℕ
  Wy : Finset (Sym2 ℕ)
  qy : BKState tw W
  Wz : Finset (Sym2 ℕ)
  qz : BKState tw W
  capOut : ℕ

noncomputable def zetaEvalTwoCandSpec (ws : ℕ) : Spec ZetaEvalTwoCandIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pWy : ℕ) (pQy : ℕ) (pWz : ℕ) (pQz : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pScr : ℕ),
      let B := d.ell + 1
      ⌜args = [d.tw, d.W, d.ell, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          pWy, pQy, pWz, pQz, pWOut, pQOut, pScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧ d.Y ⊆ d.HB.verts ∧ d.Z ⊆ d.HB.verts ∧
        d.Wy ⊆ pairFinset d.Y ∧ d.Wz ⊆ pairFinset d.Z ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        d.capOut * bkStateWords d.tw d.W + zetaEvalScrWords d.tw d.W + B * B + 128 < 2 ^ ws⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) *
      Assn.list pQy (encodeBKState d.tw d.W d.qy) *
      Assn.list pWz (encodeClAdj B ⟨d.Z, d.Wz⟩) *
      Assn.list pQz (encodeBKState d.tw d.W d.qz) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * bkStateWords d.tw d.W) *
      Assn.block pScr (zetaEvalScrWords d.tw d.W)
  post := fun d args lenQ =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pWy : ℕ) (pQy : ℕ) (pWz : ℕ) (pQz : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pScr : ℕ) (qsOut : List (BKState d.tw d.W)),
      let B := d.ell + 1
      ⌜args = [d.tw, d.W, d.ell, pBag, d.HB.verts.card, pEdges,
          pAdhX, d.X.card, pAdhY, d.Y.card, pAdhZ, d.Z.card,
          pWy, pQy, pWz, pQz, pWOut, pQOut, pScr] ∧
        lenQ = qsOut.length ∧
        BKStateSetRep qsOut ((bkAutomatonDet d.tw d.W).trans
          d.HB.verts d.X d.Y d.Z (d.HB.edges ∪ ((d.Wy ∪ d.Wz) \ pairFinset d.X))
          {d.qy} (some {d.qz}))⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pWy (encodeClAdj B ⟨d.Y, d.Wy⟩) *
      Assn.list pQy (encodeBKState d.tw d.W d.qy) *
      Assn.list pWz (encodeClAdj B ⟨d.Z, d.Wz⟩) *
      Assn.list pQz (encodeBKState d.tw d.W d.qz) *
      Assn.list pWOut (encodeClAdj B ⟨d.X, (d.Wy ∪ d.Wz) ∩ pairFinset d.X⟩) *
      Assn.list pQOut (encodeBKStateList d.tw d.W qsOut) *
      Assn.block (pQOut + qsOut.length * bkStateWords d.tw d.W)
        ((d.capOut - qsOut.length) * bkStateWords d.tw d.W) *
      Assn.block pScr (zetaEvalScrWords d.tw d.W)

theorem zetaEvalTwoCand_meets {ws : ℕ} {prog : Program} {f prepP bkEvalP : ℕ}
    {Tprep : ZetaPrepTwoJIn → ℕ} {Tbk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaEvalTwoCand prepP bkEvalP))
    (hprep : Meets ws prog prepP ((zetaPrepTwoSpec ws).withCost fun d _ => Tprep d))
    (hbk : Meets ws prog bkEvalP ((bkEvalSpec ws).withCost fun ⟨tw, W, _, B, _, _, _, _, qs1, _, qs2, _, _⟩ _ =>
      Tbk tw W B.card qs1.length qs2.length))
    (hTbk : ∀ tw W b1 b2 l1 l1' l2 l2', b1 ≤ b2 → l1 ≤ l1' → l2 ≤ l2' →
      Tbk tw W b1 l1 l2 ≤ Tbk tw W b2 l1' l2') :
    Meets ws prog f ((zetaEvalTwoCandSpec ws).withCost fun d _ =>
      Tprep ⟨d.W, d.ell, d.HB, d.X, d.Y, d.Z, d.Wy, d.Wz⟩ +
      Tbk d.tw d.W (d.W + 1) 1 1 + 80) := by
  sep_enter d with hcan hXB hYB hZB hWy hWz hBB hBW hcap hws
  wr_set w1 := d.W + 1
  wr_set kB := d.HB.verts.card
  have hkBW : kB ≤ w1 := le_trans hBB hBW
  sep_apply (unpack_eval_scr pScr d.tw d.W kB hkBW)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hscr_def : zetaEvalScrWords d.tw d.W = (d.W + 1) * (d.W + 1) + 3 * (d.W + 1) + bkEvalScrWords d.tw d.W := rfl
  have hbk_pos : 0 < bkEvalScrWords d.tw d.W := bkEvalScrWords_pos d.tw d.W
  have hpScr_end : pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1) < 2 ^ ws := by
    have hle : pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1) + initB.length ≤ 2 ^ ws :=
      ‹initB ≠ [] → pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1) + initB.length ≤ 2 ^ ws›
        (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  have hw1_le_w1w1 : d.W + 1 ≤ (d.W + 1) * (d.W + 1) := Nat.le_mul_self (d.W + 1)
  have hws_prep : (d.W + 1) * (d.W + 1) + 3 * (d.W + 1) + (d.ell + 1) * (d.ell + 1) + 128 < 2 ^ ws := by
    wr_omega
  sep_apply (Assn.list_le_block (a := pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1))
    (n := bkEvalScrWords d.tw d.W) ‹initB.length = bkEvalScrWords d.tw d.W›)
  sep_step -- w1 := W + 1
  have hw1_eq : w1_1 = d.W + 1 := hw1_1; subst w1_1
  sep_step -- pJ := pScr
  sep_step -- pSubX := pJ + w1 * w1
  subst pSubX
  sep_step -- pSubY := pSubX + w1
  subst pSubY
  sep_step -- pSubZ := pSubY + w1
  subst pSubZ
  sep_step -- pBkScr := pSubZ + w1
  subst pBkScr
  sep_step from (⟨d.W, d.ell, d.HB, d.X, d.Y, d.Z, d.Wy, d.Wz⟩ : ZetaPrepTwoJIn)
  sep_apply (show Assn.list pQy (encodeBKState d.tw d.W d.qy) =
    Assn.list pQy (encodeBKStateList d.tw d.W [d.qy]) from by simp only [encodeBKStateList, List.flatMap_nil, List.flatMap_cons, List.append_nil])
  sep_apply (show Assn.list pQz (encodeBKState d.tw d.W d.qz) =
    Assn.list pQz (encodeBKStateList d.tw d.W [d.qz]) from by simp only [encodeBKStateList, List.flatMap_nil, List.flatMap_cons, List.append_nil])
  have hrep1 : BKStateSetRep [d.qy] ({d.qy} : Finset (BKState d.tw d.W)) := bkStateSetRep_singleton d.qy
  have hrep2 : BKStateSetRep [d.qz] ({d.qz} : Finset (BKState d.tw d.W)) := bkStateSetRep_singleton d.qz
  sep_step from (⟨d.tw, d.W, 2, d.HB.verts, d.X, d.Y, d.Z,
    d.HB.edges ∪ ((d.Wy ∪ d.Wz) \ pairFinset d.X), [d.qy], {d.qy}, [d.qz], {d.qz}, d.capOut⟩ :
    Σ tw W : ℕ, ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset (Sym2 ℕ) ×
      List (BKState tw W) × Finset (BKState tw W) ×
      List (BKState tw W) × Finset (BKState tw W) × ℕ)
  sep_apply (show Assn.list pQy (encodeBKStateList d.tw d.W [d.qy]) =
    Assn.list pQy (encodeBKState d.tw d.W d.qy) from by simp only [encodeBKStateList, List.flatMap_nil, List.flatMap_cons, List.append_nil])
  sep_apply (show Assn.list pQz (encodeBKStateList d.tw d.W [d.qz]) =
    Assn.list pQz (encodeBKState d.tw d.W d.qz) from by simp only [encodeBKStateList, List.flatMap_nil, List.flatMap_cons, List.append_nil])
  sep_apply (repack_eval_scr pScr d.tw d.W kB hkBW (encodeBndAdj_length d.HB.verts _)
    (subIndicator_length d.W d.HB.verts d.X) (subIndicator_length d.W d.HB.verts d.Y)
    (subIndicator_length d.W d.HB.verts d.Z))
  have hrep_tr : BKStateSetRep qsOut ((bkAutomatonDet d.tw d.W).trans
      d.HB.verts d.X d.Y d.Z (d.HB.edges ∪ ((d.Wy ∪ d.Wz) \ pairFinset d.X)) {d.qy} (some {d.qz})) :=
    bkEval_trans2_rep hXB hYB hZB
      (‹∀ (hX : d.X ⊆ d.HB.verts) (hY : d.Y ⊆ d.HB.verts) (hZ : d.Z ⊆ d.HB.verts), _› hXB hYB hZB)
  have hbk_le : Tbk d.tw d.W d.HB.verts.card ([d.qy] : List (BKState d.tw d.W)).length ([d.qz] : List (BKState d.tw d.W)).length ≤
      Tbk d.tw d.W w1 1 1 :=
    hTbk d.tw d.W kB w1 1 1 1 1 hkBW le_rfl le_rfl
  sep_step -- return lenQ

end ZetaEvalTwoCand

/-! ## Section 6: Composed Deterministic Module `zetaEvalMod` -/

section ZetaEvalModule

/-- Parameter-free deterministic module for all four `zetaEval*` candidate evaluators. -/
def zetaEvalMod : Module String :=
  ⟨[
    ("zetaCopySubAdjRow", fun i => zetaCopySubAdjRow (i "zetaReadForb")),
    ("zetaCopySubAdj", fun i => zetaCopySubAdj (i "zetaCopySubAdjRow")),
    ("zetaPrepApp", fun i => zetaPrepApp (i "fill") (i "zetaSubInd") (i "zetaAddAdjMat") (i "zetaCopySubAdj")),
    ("zetaEvalAppOne", fun i => zetaEvalAppOne (i "zetaPrepApp") (i "bkEval")),
    ("zetaPrepLeaf", fun i => zetaPrepLeaf (i "fill") (i "zetaSubInd") (i "zetaCopySubAdj")),
    ("zetaEvalLeaf", fun i => zetaEvalLeaf (i "zetaPrepLeaf") (i "bkEval")),
    ("zetaPrepOne", fun i => zetaPrepOne (i "fill") (i "zetaSubInd") (i "zetaAddAdjMat") (i "zetaCopySubAdj")),
    ("zetaEvalOneCand", fun i => zetaEvalOneCand (i "zetaPrepOne") (i "bkEval")),
    ("zetaPrepTwoSubs", fun i => zetaPrepTwoSubs (i "fill") (i "zetaSubInd")),
    ("zetaPrepTwoW", fun i => zetaPrepTwoW (i "zetaAddAdjMat")),
    ("zetaPrepTwoJ", fun i => zetaPrepTwoJ (i "zetaAddAdjMat") (i "zetaCopySubAdj")),
    ("zetaPrepTwo", fun i => zetaPrepTwo (i "zetaPrepTwoSubs") (i "zetaPrepTwoW") (i "zetaPrepTwoJ")),
    ("zetaEvalTwoCand", fun i => zetaEvalTwoCand (i "zetaPrepTwo") (i "bkEval"))
  ]⟩

theorem zetaEvalMod_noRand : zetaEvalMod.NoRand := by
  unfold zetaEvalMod; wram_no_rand

end ZetaEvalModule

end MinorDecomp.Dyn
