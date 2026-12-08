module

public import MinorDecomp.Dyn.LeanRefineDyn

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-Space Shrinking Threshold for `tdLeanToShallow` (`LeanShrinkLin`)

Because `tdLeanToShallow` (`WramLeanShallow.lean`) produces a shallow binary decomposition `D_out`
satisfying the **linear** potential bound
`tdPotential ℓ D_out ≤ gFun ℓ (9 * k + 9) * (18 * K_orig) ≤ 18 * M * gFun ℓ (ℓ + 1) * (n + 1)`
(via Abel-summation over the Rake-and-Compress cluster rounds), we can set the shrinking threshold
to be **linear in `n`**:
`leanShrinkThreshLin M k n := 36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) * (n + 1) + 4`.

Consequently, the active tree decomposition maintained by the dynamic MSO₂ Word-RAM data structure
always has `m < leanShrinkThreshLin M k n = O_{M, k}(n + 1)`, so all active TD arrays, closure/witness
automata tables, and scratch buffers fit inside fixed **linear-in-`n`** memory `O_{M, k, |φ|}(n + 1)`
allocated once during `dynInit`!
-/

@[expose] public section

namespace MinorDecomp.Dyn

open Classical
open MinorDecomp RootedTD

section LinearShrinkThreshold

/-- Linear-in-`n` shrinking threshold `N_lin = 36 * M * gFun ℓ (ℓ + 1) * (n + 1) + 4` for width
`ℓ = leanDynWidth k = 18 * k + 17` and `[Lean]` linear bag-count factor `M`. -/
def leanShrinkThreshLin (M k n : ℕ) : ℕ :=
  36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) * (n + 1) + 4

lemma leanShrinkThreshLin_pos (M k n : ℕ) : 4 ≤ leanShrinkThreshLin M k n := by
  unfold leanShrinkThreshLin; wr_omega

/-- Linear-threshold height-step parameter `c_lin` in Lemma 6.2 (`[Dyn2023, §6]`). -/
def leanHeightStepCLin (M k n : ℕ) : ℕ :=
  max 2 (20 * leanRefinePotConst M k (leanSmallClosureC k) * (Nat.log 2 (leanShrinkThreshLin M k n) + 1))

/-- Linear-threshold height bound `H_max_lin = max(h_1, c_lin + 1)`. -/
def leanHeightLimitLin (M k n : ℕ) : ℕ :=
  let c := leanHeightStepCLin M k n
  let N := leanShrinkThreshLin M k n
  max (seqH c (heightSeqLen c N) 1) (c + 1)

lemma leanShrinkThreshLin_le_cubic {M : ℕ} (hM : 1 ≤ M) (k n : ℕ) :
    leanShrinkThreshLin M k n ≤ leanShrinkThresh M k n := by
  unfold leanShrinkThreshLin leanShrinkThresh; dsimp only
  wr_set g := gFun (leanDynWidth k) (leanDynWidth k + 1)
  have hg : 1 ≤ g := gFun_pos _ _
  have hM2 : M ≤ M * M := Nat.le_mul_of_pos_right M hM
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hn3 : n + 1 ≤ (n + 1) ^ 3 := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right hn1 (by decide)
  have h1 : 36 * M * g * (n + 1) ≤ 36 * (M * M) * g * (n + 1) ^ 3 := by
    have ha : 36 * M ≤ 36 * (M * M) := Nat.mul_le_mul_left 36 hM2
    have hb : 36 * M * g ≤ 36 * (M * M) * g := Nat.mul_le_mul_right g ha
    exact Nat.mul_le_mul hb hn3
  have h4 : 4 ≤ 356 * (M * M) * g * (n + 1) ^ 3 := by
    have : 1 ≤ (M * M) * g * (n + 1) ^ 3 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM hM) hg) (Nat.pow_pos hn1)
    wr_nlinarith
  have hsum : 392 * (M * M) * g * (n + 1) ^ 3 =
      36 * (M * M) * g * (n + 1) ^ 3 + 356 * (M * M) * g * (n + 1) ^ 3 := by ring
  wr_omega

private lemma leanLog_aux (B C n : ℕ) (hB_pos : 1 ≤ B) (hC_pos : 1 ≤ C) :
    let N := B * (n + 1) ^ 3
    let c := max 2 (20 * C * (Nat.log 2 N + 1))
    let K₁ := Nat.log 2 B + 4
    let K₂ := Nat.log 2 (20 * C * (K₁ + 4)) + 4
    let ℓn : ℝ := dynLog n
    Real.logb 2 (N : ℝ) ≤ (K₁ : ℝ) * ℓn ∧
    ((c + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((K₂ : ℝ) * Real.logb 2 (2 + ℓn)) ∧
    Real.logb 2 (c : ℝ) ≤ (K₂ : ℝ) * Real.logb 2 (2 + ℓn) ∧
    Real.logb 2 (2 + ℓn) ≤ 2 * Real.sqrt (ℓn * Real.logb 2 (2 + ℓn)) := by
  intro N c K₁ K₂ ℓn
  have hc_ge2 : 2 ≤ c := le_max_left 2 _
  have hN_pos_nat : 1 ≤ N := Nat.mul_pos hB_pos (Nat.pow_pos (Nat.succ_pos n))
  have hc_eq_raw : c = 20 * C * (Nat.log 2 N + 1) := by
    have : 2 ≤ 20 * C * (Nat.log 2 N + 1) := by
      calc 2 ≤ 20 * 1 := by decide
        _ ≤ (20 * C) * (Nat.log 2 N + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hC_pos) (by wr_omega)
    exact max_eq_right this
  have hℓn1 : (1 : ℝ) ≤ ℓn := one_le_dynLog n
  have hlog2add_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 + ℓn) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by wr_linarith)
  have h2pow_ℓn : (2 : ℝ) ^ ℓn = 2 * ((n : ℝ) + 1) := by
    rw [show ℓn = dynLog n from rfl, dynLog, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ ((K₁ : ℝ) * ℓn) := by
    have hB_R : (B : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 B + 1 : ℕ) := by
      exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B)
    have hn3_R : (((n + 1) ^ 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 * ℓn) := by
      have h1 : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ℓn := by wr_linarith
      calc (((n + 1) ^ 3 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ (3 : ℕ) := by push_cast; rfl
        _ ≤ ((2 : ℝ) ^ ℓn) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) h1 3
        _ = (2 : ℝ) ^ (3 * ℓn) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    have hmul_pow : (2 : ℝ) ^ (Nat.log 2 B + 1 : ℕ) * (2 : ℝ) ^ (3 * ℓn) =
        (2 : ℝ) ^ (((Nat.log 2 B + 1 : ℕ) : ℝ) + 3 * ℓn) := by
      rw [← Real.rpow_natCast (2 : ℝ) (Nat.log 2 B + 1), ← Real.rpow_add (by norm_num)]
    have hexp : ((Nat.log 2 B + 1 : ℕ) : ℝ) + 3 * ℓn ≤ (K₁ : ℝ) * ℓn := by
      have hK1R : (K₁ : ℝ) = (Nat.log 2 B : ℝ) + 4 := by dsimp only [K₁]; push_cast; rfl
      have hnn : (0 : ℝ) ≤ (Nat.log 2 B : ℝ) := Nat.cast_nonneg _
      push_cast; rw [hK1R]; wr_nlinarith [hℓn1, hnn]
    have hstep1 : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 B + 1 : ℕ) * (2 : ℝ) ^ (3 * ℓn) := by
      dsimp only [N]; push_cast
      exact mul_le_mul hB_R (by simpa using hn3_R) (by positivity) (by positivity)
    exact le_trans hstep1 (hmul_pow ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  have hlogN_le : Real.logb 2 (N : ℝ) ≤ (K₁ : ℝ) * ℓn := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hN_pos hN_le_pow
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hNatLogN_le : (Nat.log 2 N : ℝ) ≤ (K₁ : ℝ) * ℓn := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hN_pos_nat)
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    exact le_trans h2 hlogN_le
  have hc1_le : ((c + 1 : ℕ) : ℝ) ≤ ((20 * C * (K₁ + 4) : ℕ) : ℝ) * (2 + ℓn) := by
    have h1 : ((c + 1 : ℕ) : ℝ) = (20 : ℝ) * (C : ℝ) * ((Nat.log 2 N : ℝ) + 1) + 1 := by
      rw [hc_eq_raw]; push_cast; ring
    rw [h1]
    have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_pos
    have hK1_nn : (0 : ℝ) ≤ (K₁ : ℝ) := Nat.cast_nonneg _
    push_cast; wr_nlinarith
  have hc1_le_pow : ((c + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((K₂ : ℝ) * Real.logb 2 (2 + ℓn)) := by
    wr_set M0 := 20 * C * (K₁ + 4)
    have hM_R : (M0 : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 M0 + 1 : ℕ) := by
      exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M0)
    have h2l_eq : (2 : ℝ) ^ Real.logb 2 (2 + ℓn) = 2 + ℓn :=
      Real.rpow_logb (by norm_num) (by norm_num) (by wr_linarith)
    have hmul_pow : (2 : ℝ) ^ (Nat.log 2 M0 + 1 : ℕ) * (2 : ℝ) ^ Real.logb 2 (2 + ℓn) =
        (2 : ℝ) ^ (((Nat.log 2 M0 + 1 : ℕ) : ℝ) + Real.logb 2 (2 + ℓn)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (Nat.log 2 M0 + 1), ← Real.rpow_add (by norm_num)]
    have hexp : ((Nat.log 2 M0 + 1 : ℕ) : ℝ) + Real.logb 2 (2 + ℓn) ≤ (K₂ : ℝ) * Real.logb 2 (2 + ℓn) := by
      have hK2R : (K₂ : ℝ) = (Nat.log 2 M0 : ℝ) + 4 := by dsimp only [K₂, M0]; push_cast; rfl
      have hnn : (0 : ℝ) ≤ (Nat.log 2 M0 : ℝ) := Nat.cast_nonneg _
      push_cast; rw [hK2R]; wr_nlinarith [hlog2add_ge1, hnn]
    have hstep1 : ((c + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 M0 + 1 : ℕ) * (2 : ℝ) ^ Real.logb 2 (2 + ℓn) := by
      rw [h2l_eq]; exact le_trans hc1_le (mul_le_mul_of_nonneg_right hM_R (by wr_linarith))
    exact le_trans hstep1 (hmul_pow ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  have hlogc_le : Real.logb 2 (c : ℝ) ≤ (K₂ : ℝ) * Real.logb 2 (2 + ℓn) := by
    have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge2
    have hc_le_c1 : (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by push_cast; wr_linarith
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by wr_linarith) (le_trans hc_le_c1 hc1_le_pow)
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
  have hlog_le_sqrt : Real.logb 2 (2 + ℓn) ≤ 2 * Real.sqrt (ℓn * Real.logb 2 (2 + ℓn)) := by
    have hlog_le_2l : Real.logb 2 (2 + ℓn) ≤ 2 * ℓn := by
      have hpow : 2 + ℓn ≤ (2 : ℝ) ^ (2 * ℓn) := by
        have h1 : (2 : ℝ) ^ (2 * ℓn) = Real.exp (2 * ℓn * Real.log 2) := by
          rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
        have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by wr_linarith [Real.log_two_gt_d9]
        have h2 : 2 + ℓn ≤ Real.exp ((4 / 3 : ℝ) * ℓn) := by
          have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (4 / 3 : ℝ) * ℓn by wr_linarith) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
          norm_num at hs; wr_nlinarith
        rw [h1]; exact le_trans h2 (Real.exp_le_exp.mpr (by wr_nlinarith))
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by wr_linarith) hpow
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have hsq : (Real.logb 2 (2 + ℓn)) ^ 2 ≤ (2 * Real.sqrt (ℓn * Real.logb 2 (2 + ℓn))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; wr_nlinarith
    wr_nlinarith [Real.sqrt_nonneg (ℓn * Real.logb 2 (2 + ℓn))]
  exact ⟨hlogN_le, hc1_le_pow, hlogc_le, hlog_le_sqrt⟩

private lemma leanHeightLimitLin_subpoly_aux (B C NL n : ℕ)
    (hB_pos : 1 ≤ B) (hC_pos : 1 ≤ C) (hNL_pos : 1 ≤ NL) (hNL_le : NL ≤ B * (n + 1) ^ 3) :
    let N := B * (n + 1) ^ 3
    let cL := max 2 (20 * C * (Nat.log 2 NL + 1))
    let K₁ := Nat.log 2 B + 4
    let K₂ := Nat.log 2 (20 * C * (K₁ + 4)) + 4
    ((max (seqH cL (heightSeqLen cL NL) 1) (cL + 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((16 * (K₁ + K₂ + 2) : ℕ) : ℝ) * Real.sqrt (dynLog n * Real.logb 2 (2 + dynLog n))) := by
  intro N cL K₁ K₂
  wr_set c := max 2 (20 * C * (Nat.log 2 N + 1))
  wr_set ℓn : ℝ := dynLog n
  have hℓn1 : (1 : ℝ) ≤ ℓn := one_le_dynLog n
  have hlog2add_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 + ℓn) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by wr_linarith)
  have hcL_ge2 : 2 ≤ cL := le_max_left 2 _
  have hcL_le : cL ≤ c := by
    apply max_le_max_left
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hNL_le) 1)
  obtain ⟨hlogN_le, hc1_le_pow, hlogc_le, hlog_le_sqrt⟩ := leanLog_aux B C n hB_pos hC_pos
  have hcL1_final : ((cL + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((16 * (K₁ + K₂ + 2) : ℕ) : ℝ) * Real.sqrt (ℓn * Real.logb 2 (2 + ℓn))) := by
    have hle1 : ((cL + 1 : ℕ) : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast (by wr_omega : cL + 1 ≤ c + 1)
    refine le_trans (le_trans hle1 hc1_le_pow) (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hK1_nn : (0 : ℝ) ≤ (K₁ : ℝ) := Nat.cast_nonneg _
    have hK2_nn : (0 : ℝ) ≤ (K₂ : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hlog_le_sqrt hK2_nn
    have hcoef : ((16 * (K₁ + K₂ + 2) : ℕ) : ℝ) = 16 * ((K₁ : ℝ) + (K₂ : ℝ) + 2) := by push_cast; ring
    have hsq_nn : 0 ≤ Real.sqrt (ℓn * Real.logb 2 (2 + ℓn)) := Real.sqrt_nonneg _
    rw [hcoef]; wr_nlinarith
  have hseq_final : (seqH cL (heightSeqLen cL NL) 1 : ℝ) ≤
      (2 : ℝ) ^ (((16 * (K₁ + K₂ + 2) : ℕ) : ℝ) * Real.sqrt (ℓn * Real.logb 2 (2 + ℓn))) := by
    by_cases hcNL : cL < NL
    · have h62 := (lemma_6_2 hcL_ge2 hcNL).2.2.2.2.2.2
      have hNL_pos' : (0 : ℝ) < (NL : ℝ) := by exact_mod_cast hNL_pos
      have hcL_pos' : (0 : ℝ) < (cL : ℝ) := by positivity
      have hlogNL : Real.logb 2 (NL : ℝ) ≤ (K₁ : ℝ) * ℓn :=
        le_trans (Real.logb_le_logb_of_le (by norm_num) hNL_pos' (by exact_mod_cast hNL_le)) hlogN_le
      have hlogcL : Real.logb 2 (cL : ℝ) ≤ (K₂ : ℝ) * Real.logb 2 (2 + ℓn) :=
        le_trans (Real.logb_le_logb_of_le (by norm_num) hcL_pos' (by exact_mod_cast hcL_le)) hlogc_le
      refine le_trans h62 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hprod : Real.logb 2 (NL : ℝ) * Real.logb 2 (cL : ℝ) ≤
          ((K₁ : ℝ) + (K₂ : ℝ)) ^ 2 * (ℓn * Real.logb 2 (2 + ℓn)) := by
        have h1 := mul_le_mul hlogNL hlogcL
          (Real.logb_nonneg (by norm_num) (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hcL_ge2))) (by positivity)
        have h2 : (K₁ : ℝ) * (K₂ : ℝ) ≤ ((K₁ : ℝ) + (K₂ : ℝ)) ^ 2 := by
          have : (0 : ℝ) ≤ (K₁ : ℝ) := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ (K₂ : ℝ) := Nat.cast_nonneg _
          wr_nlinarith
        wr_nlinarith [mul_nonneg (show 0 ≤ ℓn by wr_linarith) (show 0 ≤ Real.logb 2 (2 + ℓn) by wr_linarith)]
      have hsq : Real.sqrt (Real.logb 2 (NL : ℝ) * Real.logb 2 (cL : ℝ)) ≤
          ((K₁ : ℝ) + (K₂ : ℝ)) * Real.sqrt (ℓn * Real.logb 2 (2 + ℓn)) := by
        have h1 := Real.sqrt_le_sqrt hprod
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h1
        exact h1
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (ℓn * Real.logb 2 (2 + ℓn)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by wr_nlinarith [hℓn1, hlog2add_ge1])
      have hK1_nn : (0 : ℝ) ≤ (K₁ : ℝ) := Nat.cast_nonneg _
      have hK2_nn : (0 : ℝ) ≤ (K₂ : ℝ) := Nat.cast_nonneg _
      have hcoef : ((16 * (K₁ + K₂ + 2) : ℕ) : ℝ) = 16 * ((K₁ : ℝ) + (K₂ : ℝ) + 2) := by
        push_cast; ring
      rw [hcoef]
      wr_nlinarith [hsq, hsq1, hK1_nn, hK2_nn]
    · have ha1 : heightSeqLen cL NL = 1 := by
        obtain ⟨h1, _, hmin⟩ := heightSeqLen_spec (c := cL) (N := NL) hcL_ge2
        by_contra hne
        have hlt := hmin 1 le_rfl (by wr_omega)
        have ht1 : triNum 1 = 1 := rfl
        rw [ht1, Nat.pow_one] at hlt; wr_omega
      have hh_eq : seqH cL (heightSeqLen cL NL) 1 = cL * cL := by
        rw [ha1]; change cL ^ (1 - 1 + 2) = cL * cL; ring
      rw [hh_eq]
      have hsq_le : ((cL * cL : ℕ) : ℝ) ≤ ((c + 1 : ℕ) : ℝ) ^ 2 := by
        have hle : cL * cL ≤ (c + 1) * (c + 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
        have hR : ((cL * cL : ℕ) : ℝ) ≤ (((c + 1) * (c + 1) : ℕ) : ℝ) := by exact_mod_cast hle
        simpa [sq, Nat.cast_mul] using hR
      refine le_trans hsq_le (le_trans (pow_le_pow_left₀ (by positivity) hc1_le_pow 2) ?_)
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hK1_nn : (0 : ℝ) ≤ (K₁ : ℝ) := Nat.cast_nonneg _
      have hK2_nn : (0 : ℝ) ≤ (K₂ : ℝ) := Nat.cast_nonneg _
      have hstepA : (K₂ : ℝ) * Real.logb 2 (2 + ℓn) * (2 : ℕ) ≤
          4 * (K₂ : ℝ) * Real.sqrt (ℓn * Real.logb 2 (2 + ℓn)) := by
        have h := mul_le_mul_of_nonneg_left hlog_le_sqrt hK2_nn
        change (K₂ : ℝ) * Real.logb 2 (2 + ℓn) ≤ (K₂ : ℝ) * (2 * Real.sqrt (ℓn * Real.logb 2 (2 + ℓn))) at h
        push_cast; wr_linarith
      have hstepB : 4 * (K₂ : ℝ) ≤ ((16 * (K₁ + K₂ + 2) : ℕ) : ℝ) := by
        have : 4 * K₂ ≤ 16 * (K₁ + K₂ + 2) := by wr_omega
        exact_mod_cast this
      have hstepC := mul_le_mul_of_nonneg_right hstepB (Real.sqrt_nonneg (ℓn * Real.logb 2 (2 + ℓn)))
      exact le_trans hstepA hstepC
  rw [Nat.cast_max]
  exact max_le hseq_final hcL1_final

/-- Subpolynomial bound for `leanHeightLimitLin M k n` (`M ≥ 1`), with the exact same constant
`leanHeightDynConst M k`! -/
theorem leanHeightLimitLin_le_subpoly (M k n : ℕ) (hM : 1 ≤ M) :
    (leanHeightLimitLin M k n : ℝ) ≤
      (2 : ℝ) ^ ((leanHeightDynConst M k : ℝ) * Real.sqrt (dynLog n * Real.logb 2 (2 + dynLog n))) := by
  have hB_pos : 1 ≤ 392 * (M * M) * gFun (leanDynWidth k) (leanDynWidth k + 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hM hM)) (gFun_pos _ _)
  have hC_pos : 1 ≤ leanRefinePotConst M k (leanSmallClosureC k) :=
    one_le_leanRefinePotConst M k (leanSmallClosureC k)
  exact leanHeightLimitLin_subpoly_aux _ _ (leanShrinkThreshLin M k n) n hB_pos hC_pos
    (by have := leanShrinkThreshLin_pos M k n; wr_omega) (leanShrinkThreshLin_le_cubic hM k n)

private lemma leanStepAmortBoundLin_aux {B C G2 H NL N hd c n : ℕ}
    (hN_pos : 1 ≤ N) (hN_eq : N = B * (n + 1) ^ 3) (hNL_le : NL ≤ N)
    (hH_pos : 1 ≤ H)
    (hH_subpoly : (H : ℝ) ≤ (2 : ℝ) ^ ((hd : ℝ) * Real.sqrt (dynLog n * Real.logb 2 (2 + dynLog n))))
    (hM_le : 4 * G2 + 20 * C * (Nat.log 2 B + 4 + 4) + 10 ≤ c)
    (hexp_le : 2 * hd + 1 ≤ c) :
    2 * H + 15 * C * H ^ 2 * (Nat.log 2 NL + 1) + 4 * G2 * H ^ 2 ≤ dynAmortizedCost c n := by
  suffices hR : ((2 * H + 15 * C * H ^ 2 * (Nat.log 2 NL + 1) + 4 * G2 * H ^ 2 : ℕ) : ℝ) ≤
      dynBoundReal c n by
    unfold dynAmortizedCost
    exact_mod_cast le_trans hR (Nat.le_ceil (dynBoundReal c n))
  wr_set ℓn : ℝ := dynLog n
  have hℓn1 : (1 : ℝ) ≤ ℓn := one_le_dynLog n
  have hℓn_pos : (0 : ℝ) < ℓn := by wr_linarith
  have hlog2add_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 + ℓn) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by wr_linarith)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ℓn := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hℓn1
  have hsqrt_le_mul : Real.sqrt (ℓn * Real.logb 2 (2 + ℓn)) ≤ Real.sqrt ℓn * Real.logb 2 (2 + ℓn) := by
    rw [Real.sqrt_mul hℓn_pos.le]
    have hle : Real.sqrt (Real.logb 2 (2 + ℓn)) ≤ Real.logb 2 (2 + ℓn) := by
      have hsq : (Real.sqrt (Real.logb 2 (2 + ℓn))) ^ 2 ≤ (Real.logb 2 (2 + ℓn)) ^ 2 := by
        rw [Real.sq_sqrt (by wr_linarith)]; wr_nlinarith
      wr_nlinarith [Real.sqrt_nonneg (Real.logb 2 (2 + ℓn))]
    exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
  wr_set K₁ := Nat.log 2 B + 4
  have hNatLog_le : (Nat.log 2 NL + 1 : ℝ) ≤ ((K₁ : ℝ) + 4) * ℓn := by
    have h2pow_ℓn : (2 : ℝ) ^ ℓn = 2 * ((n : ℝ) + 1) := by
      rw [show ℓn = dynLog n from rfl, dynLog, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ ((K₁ : ℝ) * ℓn) := by
      have hB_R : (B : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 B + 1 : ℕ) := by
        exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B)
      have hn3_R : (((n + 1) ^ 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 * ℓn) := by
        have h1 : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ℓn := by wr_linarith
        calc (((n + 1) ^ 3 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ (3 : ℕ) := by push_cast; rfl
          _ ≤ ((2 : ℝ) ^ ℓn) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) h1 3
          _ = (2 : ℝ) ^ (3 * ℓn) := by rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; ring_nf
      have hmul_pow : (2 : ℝ) ^ (Nat.log 2 B + 1 : ℕ) * (2 : ℝ) ^ (3 * ℓn) =
          (2 : ℝ) ^ (((Nat.log 2 B + 1 : ℕ) : ℝ) + 3 * ℓn) := by
        rw [← Real.rpow_natCast (2 : ℝ) (Nat.log 2 B + 1), ← Real.rpow_add (by norm_num)]
      have hexp : ((Nat.log 2 B + 1 : ℕ) : ℝ) + 3 * ℓn ≤ (K₁ : ℝ) * ℓn := by
        have hK1R : (K₁ : ℝ) = (Nat.log 2 B : ℝ) + 4 := by dsimp only [K₁]; push_cast; rfl
        have hnn : (0 : ℝ) ≤ (Nat.log 2 B : ℝ) := Nat.cast_nonneg _
        push_cast; rw [hK1R]; wr_nlinarith [hℓn1, hnn]
      have hstep1 : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 B + 1 : ℕ) * (2 : ℝ) ^ (3 * ℓn) := by
        rw [hN_eq]; push_cast
        exact mul_le_mul hB_R (by simpa using hn3_R) (by positivity) (by positivity)
      exact le_trans hstep1 (hmul_pow ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
    have h1 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hN_pos)
    have h2 : (Nat.log 2 N : ℝ) ≤ (K₁ : ℝ) * ℓn := by
      have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) (le_trans h1 hN_le)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Real.logb_rpow (by norm_num) (by norm_num)] at hlg
      exact hlg
    have hlogNL : (Nat.log 2 NL : ℝ) ≤ (Nat.log 2 N : ℝ) := by
      exact_mod_cast Nat.log_mono_right hNL_le
    wr_linarith
  have hℓn_le_pow : ℓn ≤ (2 : ℝ) ^ (Real.sqrt ℓn * Real.logb 2 (2 + ℓn)) := by
    have h1 : ℓn ≤ 2 + ℓn := by wr_linarith
    have h2 : 2 + ℓn = (2 : ℝ) ^ Real.logb 2 (2 + ℓn) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by wr_linarith)).symm
    have h3 : Real.logb 2 (2 + ℓn) ≤ Real.sqrt ℓn * Real.logb 2 (2 + ℓn) := by wr_nlinarith
    calc ℓn ≤ 2 + ℓn := h1
      _ = (2 : ℝ) ^ Real.logb 2 (2 + ℓn) := h2
      _ ≤ (2 : ℝ) ^ (Real.sqrt ℓn * Real.logb 2 (2 + ℓn)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
  have hH_le : (H : ℝ) ≤ (2 : ℝ) ^ ((hd : ℝ) * (Real.sqrt ℓn * Real.logb 2 (2 + ℓn))) := by
    refine le_trans hH_subpoly (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    exact mul_le_mul_of_nonneg_left hsqrt_le_mul (Nat.cast_nonneg _)
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos
  have hH2_le : (H : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((2 * (hd : ℝ)) * (Real.sqrt ℓn * Real.logb 2 (2 + ℓn))) := by
    have h1 := pow_le_pow_left₀ (by positivity) hH_le 2
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)] at h1
    have h2 : (hd : ℝ) * (Real.sqrt ℓn * Real.logb 2 (2 + ℓn)) * (2 : ℕ) =
        2 * (hd : ℝ) * (Real.sqrt ℓn * Real.logb 2 (2 + ℓn)) := by push_cast; ring
    rwa [h2] at h1
  wr_set M0 := 4 * G2 + 20 * C * (K₁ + 4) + 10
  have hM_le_c : (M0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hM_le
  have hexp_le_c : (2 * (hd : ℝ) + 1) ≤ (c : ℝ) := by exact_mod_cast hexp_le
  have hpow_comb : ℓn * (H : ℝ) ^ 2 ≤
      (2 : ℝ) ^ ((c : ℝ) * Real.sqrt ℓn * Real.logb 2 (2 + ℓn)) := by
    have h1 := mul_le_mul hℓn_le_pow hH2_le (by positivity) (by positivity)
    rw [← Real.rpow_add (by norm_num)] at h1
    refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hnn : 0 ≤ Real.sqrt ℓn * Real.logb 2 (2 + ℓn) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hexp_le_c hnn
    wr_linarith
  have hlhs_le : ((2 * H + 15 * C * H ^ 2 * (Nat.log 2 NL + 1) + 4 * G2 * H ^ 2 : ℕ) : ℝ) ≤
      (M0 : ℝ) * (ℓn * (H : ℝ) ^ 2) := by
    have hH_le_H2 : (H : ℝ) ≤ (H : ℝ) ^ 2 := by wr_nlinarith
    have h1 : (15 : ℝ) * (C : ℝ) * (H : ℝ) ^ 2 * ((Nat.log 2 NL : ℝ) + 1) ≤
        (15 : ℝ) * (C : ℝ) * ((K₁ : ℝ) + 4) * (ℓn * (H : ℝ) ^ 2) := by
      have hC_nn : (0 : ℝ) ≤ 15 * (C : ℝ) * (H : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hNatLog_le hC_nn
      wr_linarith
    have h2 : (4 : ℝ) * (G2 : ℝ) * (H : ℝ) ^ 2 ≤ (4 : ℝ) * (G2 : ℝ) * (ℓn * (H : ℝ) ^ 2) := by
      have : (0 : ℝ) ≤ 4 * (G2 : ℝ) * (H : ℝ) ^ 2 := by positivity
      wr_nlinarith
    have h3 : (2 : ℝ) * (H : ℝ) ≤ (10 : ℝ) * (ℓn * (H : ℝ) ^ 2) := by wr_nlinarith
    have hMR : (M0 : ℝ) = (4 : ℝ) * (G2 : ℝ) + (20 : ℝ) * (C : ℝ) * ((K₁ : ℝ) + 4) + 10 := by
      dsimp only [M0]; push_cast; ring
    push_cast; rw [hMR]
    have : (0 : ℝ) ≤ (C : ℝ) * ((K₁ : ℝ) + 4) * (ℓn * (H : ℝ) ^ 2) := by positivity
    wr_linarith
  unfold dynBoundReal
  exact le_trans hlhs_le (mul_le_mul hM_le_c hpow_comb (by positivity) (by positivity))

/-- Elementary domination for the linear-threshold amortized work bound:
bounded by `dynAmortizedCost (leanDynTDConst M k) n` for all `M ≥ 1`, `k`, `n`. -/
theorem leanStepAmortBoundLin_le_dynAmortizedCost {M : ℕ} (hM : 1 ≤ M) (k n : ℕ) :
    let ℓ := leanDynWidth k
    let C := leanRefinePotConst M k (leanSmallClosureC k)
    let H := leanHeightLimitLin M k n
    2 * H + 15 * C * H ^ 2 * (Nat.log 2 (leanShrinkThreshLin M k n) + 1) + 4 * gFun ℓ (ℓ + 2) * H ^ 2 ≤
      dynAmortizedCost (leanDynTDConst M k) n := by
  intro ℓ C H
  have hH_pos : 1 ≤ H := le_trans (by wr_omega : 1 ≤ leanHeightStepCLin M k n + 1) (le_max_right _ _)
  have hM_le : 4 * gFun ℓ (ℓ + 2) + 20 * C * (Nat.log 2 (392 * (M * M) * gFun ℓ (ℓ + 1)) + 4 + 4) + 10 ≤
      leanDynTDConst M k := by
    unfold leanDynTDConst; dsimp only [ℓ, C]
    exact le_trans (Nat.le_succ _) (le_max_right _ _)
  have hexp_le : 2 * leanHeightDynConst M k + 1 ≤ leanDynTDConst M k := by
    unfold leanDynTDConst; dsimp only
    exact le_trans (by wr_omega) (le_max_left _ _)
  exact leanStepAmortBoundLin_aux (leanShrinkThresh_pos M k n hM) rfl
    (leanShrinkThreshLin_le_cubic hM k n) hH_pos
    (leanHeightLimitLin_le_subpoly M k n hM) hM_le hexp_le

end LinearShrinkThreshold

end MinorDecomp.Dyn
