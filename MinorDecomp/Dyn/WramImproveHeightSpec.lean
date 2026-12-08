module

public import MinorDecomp.Dyn.WramShrinkDriverSpec
public import MinorDecomp.Dyn.WramRefineDriverSpec
public import MinorDecomp.Dyn.WramDynInitPre

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Specification, Word-Size, and Potential Lemmas for `dynImproveHeight` (`[Dyn2023, §6, Lemma 6.1]`)

Defines the input bundle `DynImproveIn`, the credits-form separation-logic specification
`dynImproveHeightSpec ws C C' K` (matching `refRefineSpec` of `WramRefineDriverSpec.lean`), and
the monotonicity theorem `dynImproveHeightSpec_mono` raising `K`.

Also proves the pure arithmetic lemmas used by `dynImproveHeight`:
* `dynImproveHasTreewidthAtMost_to_tw`: converts `ColoredGraph.HasTreewidthAtMost` to
  `TreewidthAtMost`.
* `dynImprove_shrinkWordBound_le_wsNeed`, `dynImprove_initScr_add_256_le_refWB`,
  `dynImprove_scr_layout`, and `dynImprove_ws_bounds`:
  discharge every scratch-layout and word-size precondition of `dynShrink`, `refRefine`,
  `dynFindSeqLen`, `dynImproveFillSeqs`, `hiGetUnbalLoop`, and `dynImproveReverse` from
  `b + dynWsNeed M k numColors φ s.n < 2 ^ ws` and the scratch bound.
* `dynImprove_shrink_pot_and_cost` and `dynImprove_refine_pot_and_cost`: pure potential-drop
  and amortized credit-accounting lemmas for both branches of `[Dyn2023, §6, Lemma 6.1]`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Specification (`DynImproveIn`, `dynImproveHeightSpec`) -/

section DynImproveSpecSec

/-- Input bundle for `dynImproveHeightSpec`. -/
structure DynImproveIn where
  numColors : ℕ
  m : ℕ
  M : ℕ
  k : ℕ
  φ : MSO2Formula numColors
  s : ColoredGraph numColors
  D : AnnotatedTD (Fin m)
  hdr : DynHdr

/-- Per-potential-unit work factor of `dynImproveHeight`, matching `RefRefineIn.unit`. Marked
irreducible so credit arithmetic never unfolds `witnessDTA`. -/
@[irreducible] def DynImproveIn.unit (d : DynImproveIn) : ℕ :=
  refRefineUnit d.M d.k (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates

lemma DynImproveIn.unit_eq_ref (d : DynImproveIn) (W : List (Fin d.m)) :
    d.unit = (RefRefineIn.mk d.numColors d.φ d.s d.M d.k d.m d.D W d.hdr).unit := by
  rw [DynImproveIn.unit, RefRefineIn.unit]

lemma refRefineUnit_pos (M k Q : ℕ) : 1 ≤ refRefineUnit M k Q := by
  unfold refRefineUnit refRefineSizeFactor refRefineNodeWork
  dsimp only
  have h1 : 1 ≤ (M + 1) * (clMaxVerts (leanSmallClosureC k) (dynEllAut k) + 1) ^ 2 *
      2 ^ (dynBagCap k + 2) * (dynBagCap k + 1) ^ 2 * (9 * (2 * k + 1) + 9) ^ 2 := by
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos M)
      (Nat.one_le_pow 2 _ (by wr_omega))) (Nat.two_pow_pos _))
      (Nat.one_le_pow 2 _ (by wr_omega))) (Nat.one_le_pow 2 _ (by wr_omega))
  have h2 : 1 ≤ zetaNodeStepCost (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
      (leanSmallClosureC k) (dynEllAut k)
      (zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k)) +
      zetaTraceStepCost (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
      (leanSmallClosureC k) (dynEllAut k)
      (zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k)) +
      bkMaxNodes (leanSmallClosureC k + dynEllAut k) +
      zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) +
      refComputeProfCost (leanSmallClosureC k) (dynEllAut k) +
      clEvalCost (leanSmallClosureC k) (dynEllAut k) + witEvalCost (dynEllAut k) Q + 1 := by
    wr_omega
  exact Nat.mul_pos h1 h2

lemma DynImproveIn.one_le_unit (d : DynImproveIn) : 1 ≤ d.unit := by
  rw [DynImproveIn.unit]; exact refRefineUnit_pos _ _ _

/-- Input-only credit budget of `dynImproveHeight` (before the constant factor `K`):
`d.unit * (Φ(D) + 1)`. Every loop iteration pays for itself from the drop `Φ(D) - Φ(D')`,
and the `+ 1` pays the `O(1)` loop entry/exit overhead. -/
noncomputable def DynImproveIn.credits (d : DynImproveIn) : ℕ :=
  d.unit * (tdPotential (leanDynWidth d.k) d.D.toRootedTD + 1)

/-- **Specification of `dynImproveHeight`** (`args = [b, d.hdr.pScr]`, `[Dyn2023, §6, Lemma 6.1]`):
restores both steady-state thresholds `m' < leanShrinkThreshLin M k s.n` and
`D'.tree.height D'.tree.root < leanHeightLimitLin M k s.n` while preserving `DynTDCoreValid`,
`DynHdr.FixedEq`, the zero scratch prefix, and returning `$ (K * (d.unit * Φ(D')))` credits
(with `Φ(D') ≤ Φ(D)`). -/
noncomputable def dynImproveHeightSpec (ws : ℕ) (C : ℕ → ℕ) (C' K : ℕ) : Spec DynImproveIn where
  pre := fun d args =>
    ⨆ (b : ℕ) (a : DynTDArrays) (nid : Fin d.m → ℕ),
      ⌜args = [b, d.hdr.pScr] ∧
        DynTDCoreValid d.M d.k d.φ d.hdr a d.s d.D nid ∧
        d.s.HasTreewidthAtMost d.k ∧
        C (d.k + 2) + C' * (d.k + 1) ≤ d.M ∧
        C (2 * d.k + 3) + C' * (2 * d.k + 2) ≤ d.M ∧
        d.hdr.scrSize = dynInitScrSize d.M d.k d.s.n ∧
        b + dynWsNeed d.M d.k d.numColors d.φ d.s.n < 2 ^ ws ∧
        d.hdr.pScr + dynScrZeroWords d.hdr + refRefineWordBound d.M d.k d.s.n < 2 ^ ws⌝ *
      DynTDCoreHeap b d.hdr a d.s d.φ *
      Assn.list d.hdr.pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
      Assn.block (d.hdr.pScr + dynScrZeroWords d.hdr) (d.hdr.scrSize - dynScrZeroWords d.hdr)
  post := fun d args r =>
    ⨆ (b : ℕ) (h' : DynHdr) (a' : DynTDArrays)
      (m' : ℕ) (D' : AnnotatedTD (Fin m')) (nid' : Fin m' → ℕ),
      ⌜args = [b, d.hdr.pScr] ∧ r = 0 ∧
        h'.FixedEq d.hdr ∧
        DynTDCoreValid d.M d.k d.φ h' a' d.s D' nid' ∧
        m' < leanShrinkThreshLin d.M d.k d.s.n ∧
        D'.tree.height D'.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
        tdPotential (leanDynWidth d.k) D'.toRootedTD ≤
          tdPotential (leanDynWidth d.k) d.D.toRootedTD⌝ *
      DynTDCoreHeap b h' a' d.s d.φ *
      Assn.list h'.pScr (List.replicate (dynScrZeroWords h') 0) *
      Assn.block (h'.pScr + dynScrZeroWords h') (h'.scrSize - dynScrZeroWords h') *
      $ ((K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ)

private lemma impCredits_shift {P : Prop} {H₁ H₂ H₃ : Assn} {a b c : ℤ} (h : P → b ≤ a + c) :
    ⌜P⌝ * H₁ * H₂ * H₃ * $ a * $ c ≤ ⌜P⌝ * H₁ * H₂ * H₃ * $ b * Assn.gc := by
  rw [show ⌜P⌝ * H₁ * H₂ * H₃ * $ a * $ c = ⌜P⌝ * (H₁ * H₂ * H₃ * ($ a * $ c)) by
      simp only [mul_assoc],
    show ⌜P⌝ * H₁ * H₂ * H₃ * $ b * Assn.gc = ⌜P⌝ * (H₁ * H₂ * H₃ * $ b * Assn.gc) by
      simp only [mul_assoc], Assn.pure_mul_le]
  intro hP
  rw [show (⌜P⌝ : Assn) = 1 by simp [hP], one_mul, Assn.credits_mul_credits,
    Assn.credits_sub (a + c) b, ← mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by have := h hP; wr_omega))

/-- **A caller may raise the constant `K`** of `dynImproveHeightSpec`: the extra credits
`(K' - K) * d.credits` in the precondition cover `(K' - K) * (d.unit * Φ(D'))` in the
postcondition because `Φ(D') ≤ Φ(D) ≤ Φ(D) + 1`. -/
theorem dynImproveHeightSpec_mono {ws : ℕ} {prog : Program} {f : ℕ} {C : ℕ → ℕ} {C' K K' : ℕ}
    (h : Meets ws prog f ((dynImproveHeightSpec ws C C' K).withCost fun d _ => K * d.credits))
    (hK : K ≤ K') :
    Meets ws prog f ((dynImproveHeightSpec ws C C' K').withCost fun d _ => K' * d.credits) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun d args => ?_⟩
  have hsplit : ((K' * d.credits : ℕ) : ℤ) =
      ((K * d.credits : ℕ) : ℤ) + (((K' - K) * d.credits : ℕ) : ℤ) := by
    have : K' * d.credits = K * d.credits + (K' - K) * d.credits := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hK]
    rw [this]; push_cast; ring
  refine ((ht d args).frame ($ (((K' - K) * d.credits : ℕ) : ℤ))).conseq (fun ρ => ?_)
    (fun o ρ => ?_)
  · simp only [Spec.withCost, dynImproveHeightSpec]
    rw [hsplit, Assn.credits_add]
    exact le_trans (le_of_eq (by ac_rfl)) (Assn.le_mul_gc _)
  · simp only [Spec.withCost, dynImproveHeightSpec, Assn.iSup_mul]
    refine iSup_mono fun b => iSup_mono fun h' => iSup_mono fun a' => iSup_mono fun m' =>
      iSup_mono fun D' => iSup_mono fun nid' => ?_
    refine impCredits_shift ?_
    rintro ⟨-, -, -, -, -, -, hpot⟩
    have hle : d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD ≤ d.credits := by
      unfold DynImproveIn.credits; exact Nat.mul_le_mul_left _ (by wr_omega)
    have hmul := Nat.mul_le_mul_left (K' - K) hle
    have hK' : K' * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) =
        K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) +
          (K' - K) * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hK]
    have hN : K' * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) ≤
        K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) + (K' - K) * d.credits := by
      wr_omega
    exact_mod_cast hN

end DynImproveSpecSec

/-! ## Section 2: Header Field Getters and Treewidth Bridge -/

section HeaderAndTW

lemma dynHdr_get_9 (h : DynHdr) (hlt : 9 < h.toList.length) : h.toList[9]'hlt = h.shrinkT := rfl
lemma dynHdr_get_10 (h : DynHdr) (hlt : 10 < h.toList.length) : h.toList[10]'hlt = h.heightL := rfl
lemma dynHdr_get_11 (h : DynHdr) (hlt : 11 < h.toList.length) : h.toList[11]'hlt = h.heightC := rfl
lemma dynHdr_get_34 (h : DynHdr) (hlt : 34 < h.toList.length) : h.toList[34]'hlt = h.scrSize := rfl

lemma dynHdr_fixedEq_trans {h₁ h₂ h₃ : DynHdr} (h12 : h₁.FixedEq h₂) (h23 : h₂.FixedEq h₃) :
    h₁.FixedEq h₃ := by
  rcases h12 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33⟩
  rcases h23 with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33⟩
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12,
    b13.trans a13, b14.trans a14, b15.trans a15, b16.trans a16, b17.trans a17, b18.trans a18,
    b19.trans a19, b20.trans a20, b21.trans a21, b22.trans a22, b23.trans a23, b24.trans a24,
    b25.trans a25, b26.trans a26, b27.trans a27, b28.trans a28, b29.trans a29, b30.trans a30,
    b31.trans a31, b32.trans a32, b33.trans a33⟩

/-- Converts `ColoredGraph.HasTreewidthAtMost` to `TreewidthAtMost s.adj (Finset.range s.n) k`
for `refRefineSpec`. -/
lemma dynImproveHasTreewidthAtMost_to_tw {numColors k : ℕ} {s : ColoredGraph numColors}
    (htw : s.HasTreewidthAtMost k) :
    TreewidthAtMost s.adj (Finset.range s.n) k := by
  obtain ⟨G₀, D, hn₀, hadj₀, hD, hw⟩ := htw
  rw [← hn₀, ← hadj₀]
  exact ⟨D.k, treeDecompToRootedTD hD, treeDecompToRootedTD_isRootedTD hD,
    treeDecompToRootedTD_widthAtMost hD hw⟩

end HeaderAndTW

/-! ## Section 3: Scratch Layout and Linear Word-Size Bounds -/

section ScratchAndWordBounds

/-- Scratch words needed by `dynImproveUnbalPrefix`: `2 * (a + 1) + 3 * cap + 3`. -/
def dynImproveUnbalScrWords (heightC shrinkT cap : ℕ) : ℕ :=
  2 * (heightSeqLen heightC shrinkT + 1) + 3 * cap + 3

lemma heightSeqLen_le_N {c N : ℕ} (hc : 2 ≤ c) (hN : 1 ≤ N) :
    heightSeqLen c N ≤ N := by
  obtain ⟨ha1, _, hmin⟩ := heightSeqLen_spec (c := c) (N := N) hc
  by_cases ha : heightSeqLen c N = 1
  · wr_omega
  · have hlt := hmin (heightSeqLen c N - 1) (by wr_omega) (by wr_omega)
    have h1 : heightSeqLen c N - 1 ≤ triNum (heightSeqLen c N - 1) := triNum_ge _
    have h2 : triNum (heightSeqLen c N - 1) < 2 ^ triNum (heightSeqLen c N - 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ triNum (heightSeqLen c N - 1) ≤ c ^ triNum (heightSeqLen c N - 1) :=
      Nat.pow_le_pow_left hc _
    wr_omega

/-- `dynShrinkWordBound M k numColors φ n` fits inside `dynWsNeed M k numColors φ n`. -/
lemma dynImprove_shrinkWordBound_le_wsNeed (M k numColors : ℕ) (φ : MSO2Formula numColors)
    (n : ℕ) :
    dynShrinkWordBound M k numColors φ n ≤ dynWsNeed M k numColors φ n := by
  have h1 : dynShrinkScrWords M k n + 4 * dynCap M k n ≤ dynInitSpace M k numColors φ n := by
    unfold dynInitSpace dynInitArraysWords dynInitScrSize
    dsimp only; wr_omega
  have h2 : dynCap M k n * (dynBagCap k * dynBagCap k) +
      dynCap M k n * dynScl k +
      dynCap M k n * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates +
      treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
        (witnessDTA (dynEllAut k) numColors φ).numStates *
        (witnessDTA (dynEllAut k) numColors φ).numStates +
      2 * leanSmallClosureC k * (dynCap M k n + 1) + n + 512 ≤
      dynInitWsExtra M k numColors φ n 0 := by
    unfold dynInitWsExtra dynOpsWsBound
    dsimp only
    wr_set x1 := dynCap M k n * (dynBagCap k * dynBagCap k)
    wr_set x2 := dynCap M k n * dynScl k
    wr_set x3 := dynCap M k n * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates
    wr_set x4 := treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
      (witnessDTA (dynEllAut k) numColors φ).numStates *
      (witnessDTA (dynEllAut k) numColors φ).numStates
    wr_set x5 := 2 * leanSmallClosureC k * (dynCap M k n + 1)
    have hp1 : 1 ≤ 2 ^ numColors := Nat.one_le_two_pow
    wr_set p2 := 3 ^ dynBagCap k
    clear_value x1 x2 x3 x4 x5 p2
    wr_omega
  have h3 : 3 * n ≤ refRefineWordBound M k n := by
    have hfac : 1 ≤ refRefineScrFactor M k := by
      unfold refRefineScrFactor; dsimp only
      have h1 : 1 ≤ (M + 1) * 2 ^ (dynBagCap k + 4) :=
        Nat.mul_pos (Nat.succ_pos M) (Nat.two_pow_pos _)
      have h2 : 1 ≤ (leanSmallClosureC k + dynEllAut k + dynBagCap k + 8) ^ 6 :=
        Nat.one_le_pow 6 _ (by wr_omega)
      exact Nat.mul_pos h1 (by wr_omega)
    have hmul : dynCap M k n + n + 1 ≤ refRefineScrWords M k n :=
      Nat.le_mul_of_pos_left (dynCap M k n + n + 1) hfac
    unfold refRefineWordBound
    wr_omega
  unfold dynShrinkWordBound dynWsNeed
  dsimp only; wr_omega

/-- `dynShrinkScrWords M k n + 256` fits comfortably inside `refRefineScrWords M k n`. -/
lemma dynImprove_shrinkScr_add_256_le_refScr {M : ℕ} (hM : 1 ≤ M) (k n : ℕ) :
    dynShrinkScrWords M k n + 256 ≤ refRefineScrWords M k n := by
  have hln := dynShrinkLeanNeed_le_cost hM k n
  unfold refRefineScrWords refRefineScrFactor dynShrinkScrWords
  dsimp only
  wr_set ell := dynEllAut k
  wr_set B := dynBagCap k
  wr_set cCl := leanSmallClosureC k
  wr_set cap := dynCap M k n
  wr_set tw := 2 * k + 1
  wr_set W := cCl + ell
  wr_set clScr := clAutWrapScrWords cCl ell
  wr_set witScr := witEvalScrWords ell
  wr_set a0 := zetaMaxEntries tw W ell * zetaEntryWords tw W ell +
    bkMaxStates tw W * bkStateWords tw W +
    zetaEvalScrWords tw W + zetaInsScrWords tw W
  wr_set inner := a0 + clScr + witScr + (W + B + 8) ^ 6
  have hB19 : 19 ≤ B := dynBagCap_ge_19 k
  have hkB : k ≤ B := by unfold B dynBagCap dynEllAut leanDynWidth; wr_omega
  have hpowB : 32 ≤ 2 ^ (B + 4) := by
    calc 32 = 2 ^ 5 := by decide
      _ ≤ 2 ^ (B + 4) := Nat.pow_le_pow_right (by decide) (by wr_omega)
  have hWB_ge : B + 8 ≤ W + B + 8 := by wr_omega
  have hB2_le : 30 * B + 512 ≤ (W + B + 8) ^ 6 := by
    have hsq : 30 * B + 512 ≤ (B + 8) ^ 3 := by
      have : (B + 8) ^ 3 = B ^ 3 + 24 * B ^ 2 + 192 * B + 512 := by ring
      have : B ^ 2 ≥ 19 * B := by wr_nlinarith
      have : B ^ 3 ≥ 19 * B ^ 2 := by wr_nlinarith
      wr_omega
    have h36 : (B + 8) ^ 3 ≤ (W + B + 8) ^ 6 :=
      le_trans (Nat.pow_le_pow_left hWB_ge 3) (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
    wr_omega
  have h1_in : clScr + witScr + (30 * B + 512) ≤ inner := by
    have h1 : clScr + witScr + (30 * B + 512) ≤ clScr + witScr + (W + B + 8) ^ 6 :=
      Nat.add_le_add_left hB2_le _
    have h2 : clScr + witScr + (W + B + 8) ^ 6 ≤ a0 + clScr + witScr + (W + B + 8) ^ 6 := by
      clear_value a0 clScr witScr W B; wr_omega
    exact le_trans h1 h2
  wr_set lnW := dynShrinkLeanNeed M k n
  clear_value inner a0 clScr witScr cap W tw cCl ell B lnW
  have hfac_ge : 32 * (M + 1) * (clScr + witScr + (30 * B + 512)) ≤
      (M + 1) * 2 ^ (B + 4) * inner := by
    have h2 : 32 * (M + 1) ≤ (M + 1) * 2 ^ (B + 4) := by
      rw [Nat.mul_comm 32 (M + 1)]; exact Nat.mul_le_mul_left (M + 1) hpowB
    exact Nat.mul_le_mul h2 h1_in
  have h1 : 2 + 2 * (k * n + 1) + 9 + (n + 1) * (M * (26 * B + 64) + 128) +
      2 * cap + (3 * B + max clScr witScr) + 256 ≤
      (32 * (M + 1) * (clScr + witScr + (30 * B + 512))) * (cap + n + 1) := by
    have hkn : 2 * (k * n) ≤ 2 * B * (n + 1) := by
      calc 2 * (k * n) ≤ 2 * (B * (n + 1)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hkB (by wr_omega))
        _ = 2 * B * (n + 1) := by ring
    have hmax : max clScr witScr ≤ clScr + witScr := by wr_omega
    have hA : (32 * (M + 1) * (clScr + witScr + (30 * B + 512))) * (cap + n + 1) ≥
        (M + 1) * (clScr + witScr + (30 * B + 512)) * (n + 1) + 32 * cap := by
      have hpos : 1 ≤ (M + 1) * (clScr + witScr + (30 * B + 512)) :=
        Nat.mul_pos (Nat.succ_pos M) (by wr_omega)
      have hcap32 : 32 * cap ≤ (32 * ((M + 1) * (clScr + witScr + (30 * B + 512)))) * cap :=
        Nat.mul_le_mul_right cap (Nat.le_mul_of_pos_right 32 hpos)
      have hn32 : (M + 1) * (clScr + witScr + (30 * B + 512)) * (n + 1) ≤
          (32 * ((M + 1) * (clScr + witScr + (30 * B + 512)))) * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (Nat.le_mul_of_pos_left _ (by decide))
      have hsplit : (32 * (M + 1) * (clScr + witScr + (30 * B + 512))) * (cap + n + 1) =
          (32 * ((M + 1) * (clScr + witScr + (30 * B + 512)))) * cap +
          (32 * ((M + 1) * (clScr + witScr + (30 * B + 512)))) * (n + 1) := by ring
      wr_linarith
    have hB_part : 2 + 2 * (k * n + 1) + 9 + (n + 1) * (M * (26 * B + 64) + 128) +
        (3 * B + (clScr + witScr)) + 256 ≤
        (M + 1) * (clScr + witScr + (30 * B + 512)) * (n + 1) := by
      have hM1 : 1 ≤ M + 1 := Nat.succ_pos M
      have hcw : clScr + witScr ≤ (M + 1) * (clScr + witScr) * (n + 1) := by
        have := Nat.le_mul_of_pos_left (clScr + witScr) hM1
        exact le_trans this (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
      have hlin : 2 * B * (n + 1) + (n + 1) * (M * (26 * B + 64) + 128) + 3 * B + 269 ≤
          (M + 1) * (30 * B + 512) * (n + 1) := by
        have h3B : 3 * B + 269 ≤ (3 * B + 269) * (n + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
        have hcoef : 2 * B + (M * (26 * B + 64) + 128) + (3 * B + 269) ≤
            (M + 1) * (30 * B + 512) := by
          have hmul1 : (M + 1) * (30 * B + 512) = M * (30 * B + 512) + 30 * B + 512 := by ring
          have hmul2 : M * (26 * B + 64) ≤ M * (30 * B + 512) := Nat.mul_le_mul_left M (by wr_omega)
          wr_linarith
        calc 2 * B * (n + 1) + (n + 1) * (M * (26 * B + 64) + 128) + 3 * B + 269
            ≤ 2 * B * (n + 1) + (n + 1) * (M * (26 * B + 64) + 128) + (3 * B + 269) * (n + 1) := by
              wr_linarith
          _ = (2 * B + (M * (26 * B + 64) + 128) + (3 * B + 269)) * (n + 1) := by ring
          _ ≤ (M + 1) * (30 * B + 512) * (n + 1) := Nat.mul_le_mul_right (n + 1) hcoef
      have hexp : (M + 1) * (clScr + witScr + (30 * B + 512)) * (n + 1) =
          (M + 1) * (clScr + witScr) * (n + 1) + (M + 1) * (30 * B + 512) * (n + 1) := by ring
      wr_linarith
    wr_linarith
  have h2 := Nat.mul_le_mul_right (cap + n + 1) hfac_ge
  wr_linarith

/-- `dynInitScrSize M k n + 256 ≤ refRefineWordBound M k n`, so
`pScr + dynScrZeroWords h + refRefineWordBound M k n < 2 ^ ws` covers `pScr + h.scrSize + 256`
and `pScr + dynShrinkScrWords M k n + 256` as well. -/
lemma dynImprove_initScr_add_256_le_refWB {M : ℕ} (hM : 1 ≤ M) (k n : ℕ) :
    dynInitScrSize M k n + 256 ≤ refRefineWordBound M k n := by
  have hsh := dynImprove_shrinkScr_add_256_le_refScr hM k n
  unfold dynInitScrSize refRefineWordBound
  wr_omega

/-- Scratch-layout bounds for `dynImproveHeight` when `h.scrSize = dynInitScrSize M k n`. -/
lemma dynImprove_scr_layout {M k n : ℕ} {h : DynHdr} (hM : 1 ≤ M)
    (hn : h.n = n) (hcap : h.cap = dynCap M k n)
    (hscr : h.scrSize = dynInitScrSize M k n) :
    dynScrZeroWords h ≤ h.scrSize ∧
    dynShrinkScrWords M k n ≤ h.scrSize ∧
    dynScrZeroWords h + refRefineScrWords M k n + h.cap ≤ h.scrSize ∧
    dynImproveUnbalScrWords (leanHeightStepCLin M k n) (leanShrinkThreshLin M k n) h.cap ≤
      refRefineScrWords M k n := by
  have hz_le : dynScrZeroWords h ≤ h.scrSize := by
    unfold dynScrZeroWords; rw [hn, hcap, hscr]; exact dynScrZero_le_dynInitScrSize hM k n
  have hsh_le : dynShrinkScrWords M k n ≤ h.scrSize := by
    rw [hscr]; exact dynShrinkScrWords_le_dynInitScrSize M k n
  have hsh_ge : n + 2 * dynCap M k n ≤ dynShrinkScrWords M k n := by
    unfold dynShrinkScrWords dynShrinkLeanNeed
    dsimp only
    have h1 : n + 1 ≤ M * (n + 1) := Nat.le_mul_of_pos_left _ hM
    wr_omega
  have href_cap : dynScrZeroWords h + refRefineScrWords M k n + h.cap ≤ h.scrSize := by
    unfold dynScrZeroWords dynInitScrSize at *
    rw [hn, hcap, hscr]
    wr_omega
  have hunb_le : dynImproveUnbalScrWords (leanHeightStepCLin M k n)
      (leanShrinkThreshLin M k n) h.cap ≤ refRefineScrWords M k n := by
    have hc2 : 2 ≤ leanHeightStepCLin M k n := le_max_left 2 _
    have hN1 : 1 ≤ leanShrinkThreshLin M k n := by
      have := leanShrinkThreshLin_pos M k n; wr_omega
    have ha_le : heightSeqLen (leanHeightStepCLin M k n) (leanShrinkThreshLin M k n) ≤ h.cap :=
      le_trans (heightSeqLen_le_N hc2 hN1) (hcap ▸ dynShrinkThreshLin_le_dynCap M k n)
    have h5cap : 5 * dynCap M k n + 5 ≤ refRefineScrWords M k n := by
      unfold refRefineScrWords refRefineScrFactor
      dsimp only
      have hfac : 10 ≤ (M + 1) * 2 ^ (dynBagCap k + 4) *
          (zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) *
            zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) +
            bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k) *
            bkStateWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) +
            zetaEvalScrWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) +
            zetaInsScrWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) +
            clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) +
            witEvalScrWords (dynEllAut k) +
            (leanSmallClosureC k + dynEllAut k + dynBagCap k + 8) ^ 6) := by
        have hB19 := dynBagCap_ge_19 k
        have hpow : 10 ≤ 2 ^ (dynBagCap k + 4) := by
          calc 10 ≤ 2 ^ 4 := by decide
            _ ≤ 2 ^ (dynBagCap k + 4) := Nat.pow_le_pow_right (by decide) (by wr_omega)
        have hpos1 : 1 ≤ M + 1 := Nat.succ_pos M
        have hpos2 : 1 ≤ (leanSmallClosureC k + dynEllAut k + dynBagCap k + 8) ^ 6 :=
          Nat.one_le_pow 6 _ (by wr_omega)
        have h1 : 10 ≤ (M + 1) * 2 ^ (dynBagCap k + 4) :=
          le_trans hpow (Nat.le_mul_of_pos_left _ hpos1)
        exact le_trans h1 (Nat.le_mul_of_pos_right _ (by wr_omega))
      have hmul := Nat.mul_le_mul_right (dynCap M k n + n + 1) hfac
      wr_omega
    unfold dynImproveUnbalScrWords; rw [hcap] at ha_le ⊢; wr_omega
  exact ⟨hz_le, hsh_le, href_cap, hunb_le⟩

/-- All scalar word-size bounds needed by `dynImproveHeight` and its callees (`dynShrink`,
`refRefine`, `dynFindSeqLen`, `dynImproveFillSeqs`, `hiGetUnbalLoop`, `dynImproveReverse`). -/
lemma dynImprove_ws_bounds {ws M k numColors n b : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} (hM : 1 ≤ M)
    (hn : h.n = n) (hcap : h.cap = dynCap M k n)
    (hscr : h.scrSize = dynInitScrSize M k n)
    (hws : b + dynWsNeed M k numColors φ n < 2 ^ ws)
    (hpScr_ws : h.pScr + dynScrZeroWords h + refRefineWordBound M k n < 2 ^ ws) :
    b + 36 < 2 ^ ws ∧
    h.pScr + dynShrinkScrWords M k n + 256 < 2 ^ ws ∧
    dynShrinkWordBound M k numColors φ n < 2 ^ ws ∧
    h.pScr + h.scrSize + 256 < 2 ^ ws ∧
    leanHeightStepCLin M k n + leanHeightLimitLin M k n + 4 * h.cap + 64 < 2 ^ ws ∧
    h.pScr + dynScrZeroWords h +
      dynImproveUnbalScrWords (leanHeightStepCLin M k n) (leanShrinkThreshLin M k n) h.cap < 2 ^ ws := by
  have hb36 : 36 ≤ dynWsNeed M k numColors φ n := by
    unfold dynWsNeed dynInitSpace; dsimp only; wr_omega
  have hsh_wb := dynImprove_shrinkWordBound_le_wsNeed M k numColors φ n
  have hinit_wb := dynImprove_initScr_add_256_le_refWB hM k n
  have hsh_le := dynShrinkScrWords_le_dynInitScrSize M k n
  have hlay := dynImprove_scr_layout hM hn hcap hscr
  have hscal : leanHeightStepCLin M k n + leanHeightLimitLin M k n + 4 * dynCap M k n + 64 ≤
      dynWsNeed M k numColors φ n := by
    have h1 : 4 * dynCap M k n ≤ dynInitSpace M k numColors φ n := by
      unfold dynInitSpace dynInitArraysWords; dsimp only; wr_omega
    have h2 : leanHeightStepCLin M k n + leanHeightLimitLin M k n + 64 ≤
        dynInitWsExtra M k numColors φ n 0 := by
      unfold dynInitWsExtra; dsimp only; wr_omega
    unfold dynWsNeed; wr_omega
  have href_le_wb : refRefineScrWords M k n ≤ refRefineWordBound M k n := by
    unfold refRefineWordBound; wr_omega
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by rw [hscr]; wr_omega, by rw [hcap]; wr_omega, by wr_omega⟩

end ScratchAndWordBounds

/-! ## Section 4: Pure Potential-Drop and Amortized Credit Lemmas (`[Dyn2023, Lemma 6.1]`) -/

section PotentialAndCredits

/-- Key comparison for the shrink branch: the `O_{M, k, numColors, |φ|}(n + 1)` cost factor of
`dynShrink` is absorbed into `refRefineUnit M k Q * (18 * M * gFun ℓ (ℓ + 1) * (n + 1))` with
coefficient `1`, independent of `(M, k, numColors, φ, n)`. -/
lemma dynImprove_shrinkCost_le_unit_mul {M : ℕ} (hM : 1 ≤ M) (k numColors : ℕ)
    (φ : MSO2Formula numColors) (n : ℕ) :
    let ℓ := leanDynWidth k
    let Q := (witnessDTA (dynEllAut k) numColors φ).numStates
    (n + 1) * dynShrinkCostConst M k numColors φ ≤
      refRefineUnit M k Q * (18 * M * gFun ℓ (ℓ + 1) * (n + 1)) := by
  intro ℓ Q
  suffices hconst : dynShrinkCostConst M k numColors φ ≤
      refRefineUnit M k Q * (18 * M * gFun ℓ (ℓ + 1)) by
    calc (n + 1) * dynShrinkCostConst M k numColors φ
        = dynShrinkCostConst M k numColors φ * (n + 1) := Nat.mul_comm _ _
      _ ≤ (refRefineUnit M k Q * (18 * M * gFun ℓ (ℓ + 1))) * (n + 1) :=
          Nat.mul_le_mul_right (n + 1) hconst
      _ = refRefineUnit M k Q * (18 * M * gFun ℓ (ℓ + 1) * (n + 1)) := by ring
  wr_set ell := dynEllAut k
  wr_set B := dynBagCap k
  wr_set cCl := leanSmallClosureC k
  wr_set g := gFun ℓ (ℓ + 1)
  have hB19 : 19 ≤ B := dynBagCap_ge_19 k
  have hg1 : 1 ≤ g := gFun_pos ℓ (ℓ + 1)
  have hMg1 : 1 ≤ M * g := Nat.mul_pos hM hg1
  have hB_eq : B = ℓ + 2 := by unfold B dynBagCap dynEllAut; wr_omega
  have hcCl_eq : cCl = 8 * B ^ 4 := by unfold cCl leanSmallClosureC; rw [hB_eq]
  have hclMV_ge : 8 * B ^ 4 ≤ clMaxVerts cCl ell + 1 := by
    unfold clMaxVerts; rw [hcCl_eq]; wr_omega
  have hclMV2_ge : 64 * B ^ 8 ≤ (clMaxVerts cCl ell + 1) ^ 2 := by
    calc 64 * B ^ 8 = (8 * B ^ 4) ^ 2 := by ring
      _ ≤ (clMaxVerts cCl ell + 1) ^ 2 := Nat.pow_le_pow_left hclMV_ge 2
  have h9_ge : 81 ≤ (9 * (2 * k + 1) + 9) ^ 2 := by
    have : 9 ≤ 9 * (2 * k + 1) + 9 := by wr_omega
    calc 81 = 9 ^ 2 := by decide
      _ ≤ (9 * (2 * k + 1) + 9) ^ 2 := Nat.pow_le_pow_left this 2
  have hB2_ge : B ^ 2 ≤ (B + 1) ^ 2 := Nat.pow_le_pow_left (by wr_omega) 2
  have hSF_ge : 5184 * (M + 1) * 2 ^ (B + 2) * B ^ 10 ≤ refRefineSizeFactor M k := by
    unfold refRefineSizeFactor
    calc 5184 * (M + 1) * 2 ^ (B + 2) * B ^ 10
        = (M + 1) * (64 * B ^ 8) * 2 ^ (B + 2) * B ^ 2 * 81 := by ring
      _ ≤ (M + 1) * (clMaxVerts cCl ell + 1) ^ 2 * 2 ^ (B + 2) * (B + 1) ^ 2 *
            (9 * (2 * k + 1) + 9) ^ 2 := by
          gcongr
  wr_set nw := refRefineNodeWork k Q
  have hnw_ge : clEvalCost cCl ell + witEvalCost ell Q + 1 ≤ nw := by
    unfold nw refRefineNodeWork; dsimp only [cCl, ell]; wr_omega
  have hwork_le : B * B + clEvalCost cCl ell + witEvalCost ell Q + ell + 16 ≤ 2 * B ^ 2 * nw := by
    have hell_le : ell ≤ B := by unfold ell B dynBagCap; wr_omega
    have hB2 : B * B + ell + 16 ≤ 2 * B ^ 2 := by
      have hsq : B ^ 2 = B * B := by ring
      have h19 : 19 * B ≤ B * B := Nat.mul_le_mul_right B hB19
      wr_omega
    have hprod : B * B + clEvalCost cCl ell + witEvalCost ell Q + ell + 16 ≤
        (B * B + ell + 16) * (clEvalCost cCl ell + witEvalCost ell Q + 1) := by
      have : 1 ≤ B * B + ell + 16 := by wr_omega
      wr_nlinarith
    exact le_trans hprod (Nat.mul_le_mul hB2 hnw_ge)
  have hcapF_le : dynCapFactor M k ≤ 720 * (M + 1) * 2 ^ (B + 2) * B ^ 5 * (M * g) := by
    unfold dynCapFactor
    dsimp only
    change (2 ^ (B + 3) * (4 * M * B ^ 5 + 4) + 16) * (36 * M * g + 4) ≤ _
    have hB5_pos : 1 ≤ B ^ 5 := Nat.one_le_pow 5 B (by wr_omega)
    have h1 : 4 * M * B ^ 5 + 4 ≤ 8 * (M + 1) * B ^ 5 := by wr_nlinarith
    have h16 : 16 ≤ 2 ^ (B + 3) * ((M + 1) * B ^ 5) := by
      have h2p : 16 ≤ 2 ^ (B + 3) := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ (B + 3) := Nat.pow_le_pow_right (by decide) (by wr_omega)
      exact le_trans h2p (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos M) hB5_pos))
    have hpart1 : 2 ^ (B + 3) * (4 * M * B ^ 5 + 4) + 16 ≤ 18 * (M + 1) * 2 ^ (B + 2) * B ^ 5 := by
      have hp : 2 ^ (B + 3) = 2 * 2 ^ (B + 2) := by rw [Nat.pow_succ]; ring
      have hle : 2 ^ (B + 3) * (4 * M * B ^ 5 + 4) + 16 ≤ 2 ^ (B + 3) * (9 * (M + 1) * B ^ 5) := by
        have ha : 2 ^ (B + 3) * (4 * M * B ^ 5 + 4) ≤ 2 ^ (B + 3) * (8 * (M + 1) * B ^ 5) :=
          Nat.mul_le_mul_left _ h1
        have hb : 2 ^ (B + 3) * (9 * (M + 1) * B ^ 5) =
            2 ^ (B + 3) * (8 * (M + 1) * B ^ 5) + 2 ^ (B + 3) * ((M + 1) * B ^ 5) := by ring
        wr_omega
      rw [hp] at hle ⊢
      have hc : 2 * 2 ^ (B + 2) * (9 * (M + 1) * B ^ 5) =
          18 * (M + 1) * 2 ^ (B + 2) * B ^ 5 := by ring
      wr_omega
    have hpart2 : 36 * M * g + 4 ≤ 40 * (M * g) := by
      have : 36 * M * g = 36 * (M * g) := by ring
      wr_omega
    calc (2 ^ (B + 3) * (4 * M * B ^ 5 + 4) + 16) * (36 * M * g + 4)
        ≤ (18 * (M + 1) * 2 ^ (B + 2) * B ^ 5) * (40 * (M * g)) := Nat.mul_le_mul hpart1 hpart2
      _ = 720 * (M + 1) * 2 ^ (B + 2) * B ^ 5 * (M * g) := by ring
  have hterm1 : dynCapFactor M k * (B * B + clEvalCost cCl ell + witEvalCost ell Q + ell + 16) ≤
      refRefineUnit M k Q * (M * g) := by
    have hB7 : B ^ 7 ≤ B ^ 10 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    calc dynCapFactor M k * (B * B + clEvalCost cCl ell + witEvalCost ell Q + ell + 16)
        ≤ (720 * (M + 1) * 2 ^ (B + 2) * B ^ 5 * (M * g)) * (2 * B ^ 2 * nw) :=
          Nat.mul_le_mul hcapF_le hwork_le
      _ = (1440 * (M + 1) * 2 ^ (B + 2) * B ^ 7) * nw * (M * g) := by ring
      _ ≤ (5184 * (M + 1) * 2 ^ (B + 2) * B ^ 10) * nw * (M * g) := by gcongr; wr_omega
      _ ≤ (refRefineSizeFactor M k * nw) * (M * g) := by gcongr
      _ = refRefineUnit M k Q * (M * g) := rfl
  have hterm2 : M * (26 * B + 64) + 128 ≤ refRefineUnit M k Q * (M * g) := by
    have hu : 26 * B + 192 ≤ refRefineUnit M k Q := by
      have h1 : 26 * B + 192 ≤ 5184 * B ^ 10 := by
        have hB2 : B ≤ B ^ 10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
        have h10 : 1 ≤ B ^ 10 := Nat.one_le_pow 10 B (by wr_omega)
        wr_omega
      have h2 : 5184 * B ^ 10 ≤ 5184 * (M + 1) * 2 ^ (B + 2) * B ^ 10 := by
        have hpos : 1 ≤ (M + 1) * 2 ^ (B + 2) := Nat.mul_pos (Nat.succ_pos M) (Nat.two_pow_pos _)
        calc 5184 * B ^ 10 = 5184 * B ^ 10 * 1 := by ring
          _ ≤ 5184 * B ^ 10 * ((M + 1) * 2 ^ (B + 2)) := Nat.mul_le_mul_left _ hpos
          _ = 5184 * (M + 1) * 2 ^ (B + 2) * B ^ 10 := by ring
      have h3 : 5184 * (M + 1) * 2 ^ (B + 2) * B ^ 10 ≤ refRefineUnit M k Q := by
        unfold refRefineUnit
        exact le_trans hSF_ge (Nat.le_mul_of_pos_right _ (by wr_omega))
      wr_omega
    have hM1 : 128 ≤ 128 * M := by wr_omega
    have hle1 : M * (26 * B + 64) + 128 ≤ (26 * B + 192) * M := by wr_nlinarith
    have hle2 : (26 * B + 192) * M ≤ refRefineUnit M k Q * (M * g) :=
      Nat.mul_le_mul hu (Nat.le_mul_of_pos_right M hg1)
    exact le_trans hle1 hle2
  unfold dynShrinkCostConst
  dsimp only
  change dynCapFactor M k * (B * B + clEvalCost cCl ell + witEvalCost ell Q + ell + 16) +
      M * (26 * B + 64) + 128 ≤ refRefineUnit M k Q * (18 * M * g)
  have h18 : refRefineUnit M k Q * (18 * M * g) =
      18 * (refRefineUnit M k Q * (M * g)) := by ring
  wr_omega

/-- **Shrink-branch potential drop and amortized credit accounting (`[Dyn2023, Lemma 6.1]`):**
when `leanShrinkThreshLin M k n ≤ m` and `dynShrink` returns `D'` with
`2 * Φ(D') ≤ leanShrinkThreshLin M k n`, we have `Φ(D') < Φ(D)` and `K * unit * Φ(D)` pays for
`K_sh * ((n + 1) * dynShrinkCostConst M k numColors φ) + overhead` while returning
`K * unit * Φ(D')` intact whenever `K ≥ K_sh + overhead`. -/
lemma dynImprove_shrink_pot_and_cost {m m' M k numColors n K_sh overhead K : ℕ}
    {φ : MSO2Formula numColors}
    (hM : 1 ≤ M)
    (D : RootedTD (Fin m)) (D' : RootedTD (Fin m'))
    (hm : leanShrinkThreshLin M k n ≤ m)
    (h2pot : 2 * tdPotential (leanDynWidth k) D' ≤ leanShrinkThreshLin M k n)
    (hK : K_sh + overhead ≤ K) :
    let u := refRefineUnit M k (witnessDTA (dynEllAut k) numColors φ).numStates
    tdPotential (leanDynWidth k) D' < tdPotential (leanDynWidth k) D ∧
    K * (u * tdPotential (leanDynWidth k) D') +
      K_sh * ((n + 1) * dynShrinkCostConst M k numColors φ) + overhead ≤
      K * (u * tdPotential (leanDynWidth k) D) := by
  intro u
  wr_set ℓ := leanDynWidth k
  wr_set φD := tdPotential ℓ D
  wr_set φD' := tdPotential ℓ D'
  have hm_le_pot : m ≤ φD := by simpa using card_le_tdPotential ℓ D
  have hdrop_ge : 18 * M * gFun ℓ (ℓ + 1) * (n + 1) + 2 ≤ φD - φD' := by
    unfold leanShrinkThreshLin at hm h2pot
    have h36 : 36 * M * gFun ℓ (ℓ + 1) * (n + 1) =
        2 * (18 * M * gFun ℓ (ℓ + 1) * (n + 1)) := by ring
    change 36 * M * gFun ℓ (ℓ + 1) * (n + 1) + 4 ≤ m at hm
    change 2 * φD' ≤ 36 * M * gFun ℓ (ℓ + 1) * (n + 1) + 4 at h2pot
    wr_omega
  have hlt : φD' < φD := by wr_omega
  have hu1 : 1 ≤ u := refRefineUnit_pos _ _ _
  have hsh_le : (n + 1) * dynShrinkCostConst M k numColors φ ≤ u * (φD - φD') := by
    calc (n + 1) * dynShrinkCostConst M k numColors φ
        ≤ u * (18 * M * gFun ℓ (ℓ + 1) * (n + 1)) :=
          dynImprove_shrinkCost_le_unit_mul hM k numColors φ n
      _ ≤ u * (φD - φD') := Nat.mul_le_mul_left u (by wr_omega)
  have h1_le_uΔ : 1 ≤ u * (φD - φD') := Nat.mul_pos hu1 (by wr_omega)
  have hcred : K * (u * φD') + K_sh * ((n + 1) * dynShrinkCostConst M k numColors φ) + overhead ≤
      K * (u * φD) := by
    have hsplit : K * (u * φD) = K * (u * φD') + K * (u * (φD - φD')) := by
      have : φD = φD' + (φD - φD') := by wr_omega
      conv_lhs => rw [this]
      ring
    have hA : K_sh * ((n + 1) * dynShrinkCostConst M k numColors φ) ≤ K_sh * (u * (φD - φD')) :=
      Nat.mul_le_mul_left K_sh hsh_le
    have hB : overhead ≤ overhead * (u * (φD - φD')) := Nat.le_mul_of_pos_right _ h1_le_uΔ
    have hC : (K_sh + overhead) * (u * (φD - φD')) ≤ K * (u * (φD - φD')) :=
      Nat.mul_le_mul_right _ hK
    have hD : (K_sh + overhead) * (u * (φD - φD')) =
        K_sh * (u * (φD - φD')) + overhead * (u * (φD - φD')) := by ring
    wr_omega
  exact ⟨hlt, hcred⟩

/-- **Refine-branch potential drop and amortized credit accounting (`[Dyn2023, Lemma 6.1]`):**
when an unbalanced prefix `W` satisfies Claim 6.4 (`2 * refPotSlack ≤ ∑_{t ∈ W} height(t)`) and
`refRefine` produces `D'` satisfying `RefPotentialDrop`, we have `Φ(D') < Φ(D)` and
`K * unit * Φ(D)` pays for `refRefine`'s input credits `K_ref * (unit * (Φ(D) + refRefineWork))`,
the `O(|W|)` unbalanced-prefix work `K_unb * (|W| + 1) + overhead`, and the framed
`(K - K_ref) * unit * Φ(D')` (so adding `refRefine`'s returned `K_ref * unit * Φ(D')` restores
`K * unit * Φ(D')` intact) whenever `K ≥ 4 * K_ref + 2 * K_unb + overhead`. -/
lemma dynImprove_refine_pot_and_cost {m m' M k Q K_ref K_unb overhead K : ℕ}
    {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD (Fin m)} {hD : D.IsRootedTD G VG} {W : Finset (Fin m)}
    {D' : RootedTD (Fin m')}
    (hW_ne : 1 ≤ W.card)
    (hclaim : 2 * refPotSlack M k D W ≤ ∑ t ∈ W, D.tree.height t)
    (hdrop : RefPotentialDrop M k D hD W D')
    (hK : 4 * K_ref + 2 * K_unb + overhead ≤ K) :
    let u := refRefineUnit M k Q
    let φD := tdPotential (leanDynWidth k) D
    let φD' := tdPotential (leanDynWidth k) D'
    φD' < φD ∧
    K_ref * (u * (φD + refRefineWork M k D W)) +
      (K_unb * (W.card + 1) + overhead) +
      (K - K_ref) * (u * φD') ≤
      K * (u * φD) := by
  intro u φD φD'
  obtain ⟨X, -, hineq⟩ := hdrop
  wr_set S := refPotSlack M k D W
  wr_set Hw := ∑ t ∈ W, D.tree.height t
  have hHw_cast : (∑ t ∈ W, (D.tree.height t : ℤ)) = (Hw : ℤ) := by
    dsimp only [Hw]; push_cast; rfl
  rw [hHw_cast] at hineq
  have hW_le_S : W.card ≤ S := by
    unfold S refPotSlack
    have hC1 : 1 ≤ leanRefinePotConst M k (leanSmallClosureC k) := one_le_leanRefinePotConst _ _ _
    have hL1 : 1 ≤ Nat.log 2 m + 1 := Nat.succ_pos _
    have h1 : W.card ≤ W.card + ∑ a ∈ D.tree.appendices W, D.tree.height a := Nat.le_add_right _ _
    have h2 : W.card ≤ leanRefinePotConst M k (leanSmallClosureC k) *
        (W.card + ∑ a ∈ D.tree.appendices W, D.tree.height a) :=
      le_trans h1 (Nat.le_mul_of_pos_left _ hC1)
    exact le_trans h2 (Nat.le_mul_of_pos_right _ hL1)
  have hF_nn : (0 : ℤ) ≤ ((exploration G VG D W X \ W).card : ℤ) := by positivity
  have hΔ_ge : Hw - S ≤ φD - φD' := by wr_omega
  have hS_le_Δ : S ≤ φD - φD' := by wr_omega
  have hW_le_Δ : W.card ≤ φD - φD' := le_trans hW_le_S hS_le_Δ
  have h1_le_Δ : 1 ≤ φD - φD' := le_trans hW_ne hW_le_Δ
  have hlt : φD' < φD := by wr_omega
  have hwork_le : refRefineWork M k D W ≤ 3 * (φD - φD') := by
    unfold refRefineWork; wr_omega
  have hu1 : 1 ≤ u := refRefineUnit_pos M k Q
  have hK_ge_ref : K_ref ≤ K := by wr_omega
  have hsplit_K : K * (u * φD) =
      K * (u * φD') + K * (u * (φD - φD')) := by
    have : φD = φD' + (φD - φD') := by wr_omega
    conv_lhs => rw [this]
    ring
  have hsplit_ref : K_ref * (u * (φD + refRefineWork M k D W)) + (K - K_ref) * (u * φD') =
      K * (u * φD') + K_ref * (u * (φD - φD')) + K_ref * (u * refRefineWork M k D W) := by
    have hφ : φD = φD' + (φD - φD') := by wr_omega
    have hKm : K = K_ref + (K - K_ref) := by wr_omega
    conv_lhs => rw [hφ]
    conv_rhs => rw [hKm]
    ring
  have hA : K_ref * (u * refRefineWork M k D W) ≤ 3 * K_ref * (u * (φD - φD')) := by
    have h1 := Nat.mul_le_mul_left u hwork_le
    have h2 := Nat.mul_le_mul_left K_ref h1
    calc K_ref * (u * refRefineWork M k D W)
        ≤ K_ref * (u * (3 * (φD - φD'))) := h2
      _ = 3 * K_ref * (u * (φD - φD')) := by ring
  have hB : K_unb * (W.card + 1) ≤ 2 * K_unb * (u * (φD - φD')) := by
    have h1 : W.card + 1 ≤ 2 * (φD - φD') := by wr_omega
    have h2 : 2 * (φD - φD') ≤ 2 * (u * (φD - φD')) :=
      Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hu1)
    calc K_unb * (W.card + 1)
        ≤ K_unb * (2 * (u * (φD - φD'))) := Nat.mul_le_mul_left K_unb (le_trans h1 h2)
      _ = 2 * K_unb * (u * (φD - φD')) := by ring
  have hC : overhead ≤ overhead * (u * (φD - φD')) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hu1 h1_le_Δ)
  have hD : (4 * K_ref + 2 * K_unb + overhead) * (u * (φD - φD')) ≤ K * (u * (φD - φD')) :=
    Nat.mul_le_mul_right _ hK
  have hE : (4 * K_ref + 2 * K_unb + overhead) * (u * (φD - φD')) =
      K_ref * (u * (φD - φD')) + 3 * K_ref * (u * (φD - φD')) +
      2 * K_unb * (u * (φD - φD')) + overhead * (u * (φD - φD')) := by ring
  refine ⟨hlt, ?_⟩
  wr_omega

end PotentialAndCredits

end MinorDecomp.Dyn
