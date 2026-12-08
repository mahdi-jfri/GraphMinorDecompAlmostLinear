module

public import MinorDecomp.Dyn.WramDynInitCalc
public import MinorDecomp.Dyn.WramShrinkReclaim
public import MinorDecomp.Mso.Fits

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# The factors of `(M, k)` in the constants of the dynamic structure

The sizes of the dynamic structure (`WramDynLayout.lean`, `WramDynInitMath.lean`) are linear in
`n + 1`, with factors that depend on the bound `M` of `[Lean]` and on the width `k`: the node
capacity `dynCap`, the shrinking threshold, the scratch sizes, the height limit. The constant `c`
of `DynMSO2Contract` must bound these factors, through the function `g` of `dynMSO2C g K`
(`DynMSO2Params.lean`), and `g` must be computable.

The factors are long arithmetic expressions. Rather than prove each computable, we bound their sum
`dynMSO2KBound M k` by a tower of fixed height on `M + k + 16` (`towerBounded_dynMSO2KBound`). A
tower of fixed height is computable, so `g = dynMSO2G Mf` works for every computable choice
`Mf k` of `M` (`computable_dynMSO2G`, `dynMSO2KBound_le_G`).

Section 1 sets up the tower bounds (`TowerBounded`), closed under sums, products, powers, maxima
and logarithms, with a tactic `tower_bounded` that applies these rules. Section 2 defines the
factors and their sum. Section 3 proves that each size is at most its factor times `n + 1`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open MinorDecomp.Mso

/-! ## 1. Tower bounds -/

/-- `f` is at most a tower of fixed height on `M + k + 16`. -/
def TowerBounded (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ h, ∀ M k, f M k ≤ tower2 h (M + k + 16)

/-- The height is at most the tower. -/
theorem le_tower2_height (h b : ℕ) : h ≤ tower2 h b := by
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih => exact le_trans (Nat.succ_le_of_lt (lt_of_le_of_lt ih Nat.lt_two_pow_self)) le_rfl

namespace TowerBounded

theorem const (c : ℕ) : TowerBounded fun _ _ => c :=
  ⟨c, fun _ _ => le_tower2_height c _⟩

theorem fst : TowerBounded fun M _ => M :=
  ⟨0, fun M k => by simp only [tower2]; wr_omega⟩

theorem snd : TowerBounded fun _ k => k :=
  ⟨0, fun M k => by simp only [tower2]; wr_omega⟩

theorem mono {f g : ℕ → ℕ → ℕ} (hfg : ∀ M k, f M k ≤ g M k) (hg : TowerBounded g) :
    TowerBounded f := by
  obtain ⟨h, hh⟩ := hg
  exact ⟨h, fun M k => le_trans (hfg M k) (hh M k)⟩

private theorem lift {f g : ℕ → ℕ → ℕ} (hf : TowerBounded f) (hg : TowerBounded g) :
    ∃ h, ∀ M k, f M k ≤ tower2 h (M + k + 16) ∧ g M k ≤ tower2 h (M + k + 16) := by
  obtain ⟨h₁, hh₁⟩ := hf
  obtain ⟨h₂, hh₂⟩ := hg
  exact ⟨max h₁ h₂, fun M k =>
    ⟨le_trans (hh₁ M k) (tower2_mono_left (le_max_left _ _)),
      le_trans (hh₂ M k) (tower2_mono_left (le_max_right _ _))⟩⟩

theorem add {f g : ℕ → ℕ → ℕ} (hf : TowerBounded f) (hg : TowerBounded g) :
    TowerBounded fun M k => f M k + g M k := by
  obtain ⟨h, hh⟩ := lift hf hg
  refine ⟨h + 1, fun M k => ?_⟩
  show f M k + g M k ≤ _
  have h16 : 16 ≤ tower2 h (M + k + 16) := le_trans (by wr_omega) (le_tower2 _ _)
  exact le_trans (by have := hh M k; wr_omega) (two_mul_le_two_pow (by wr_omega))

theorem mul {f g : ℕ → ℕ → ℕ} (hf : TowerBounded f) (hg : TowerBounded g) :
    TowerBounded fun M k => f M k * g M k := by
  obtain ⟨h, hh⟩ := lift hf hg
  refine ⟨h + 1, fun M k => ?_⟩
  have h16 : 16 ≤ tower2 h (M + k + 16) := le_trans (by wr_omega) (le_tower2 _ _)
  exact le_trans (Nat.mul_le_mul (hh M k).1 (hh M k).2) (sq_le_two_pow (by wr_omega))

theorem pow {f g : ℕ → ℕ → ℕ} (hf : TowerBounded f) (hg : TowerBounded g) :
    TowerBounded fun M k => f M k ^ g M k := by
  obtain ⟨h, hh⟩ := lift hf hg
  refine ⟨h + 2, fun M k => ?_⟩
  exact le_trans (Nat.pow_le_pow_left (hh M k).1 _)
    (pow_le_tower2_add_two (by wr_omega) (hh M k).2)

theorem max {f g : ℕ → ℕ → ℕ} (hf : TowerBounded f) (hg : TowerBounded g) :
    TowerBounded fun M k => Max.max (f M k) (g M k) := by
  obtain ⟨h, hh⟩ := lift hf hg
  exact ⟨h, fun M k => max_le (hh M k).1 (hh M k).2⟩

theorem log {f : ℕ → ℕ → ℕ} (b : ℕ) (hf : TowerBounded f) :
    TowerBounded fun M k => Nat.log b (f M k) :=
  mono (fun M k => Nat.log_le_self b (f M k)) hf

end TowerBounded

/-- Applies the rules of `TowerBounded` to an arithmetic expression in `M` and `k`. -/
macro "tower_bounded" : tactic => `(tactic| repeat (first
  | with_reducible exact TowerBounded.const _
  | with_reducible exact TowerBounded.fst
  | with_reducible exact TowerBounded.snd
  | with_reducible apply TowerBounded.add
  | with_reducible apply TowerBounded.mul
  | with_reducible apply TowerBounded.pow
  | with_reducible apply TowerBounded.max
  | with_reducible apply TowerBounded.log))

/-! ## 2. The factors -/

/-- The factor of the shrinking threshold: `leanShrinkThreshLin M k n ≤ factor * (n + 1)`. -/
def dynShrinkThreshFactor (M k : ℕ) : ℕ :=
  36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) + 4

/-- The factor of the scratch of `dynShrink` (`dynShrinkScrWords_le_factor`). -/
def dynShrinkScrFactor (M k : ℕ) : ℕ :=
  2 * k + 13 + (72 + 6 * (3 * k + 3) + M * (60 + 20 * (3 * k + 3))) + 2 * dynCapFactor M k +
    (3 * dynBagCap k + clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) +
      witEvalScrWords (dynEllAut k))

/-- The factor of the whole scratch arena of `dynInit` (`dynInitScrSize_le_factor`). -/
def dynInitScrFactor (M k : ℕ) : ℕ :=
  1 + dynCapFactor M k + dynShrinkScrFactor M k + refRefineScrFactor M k * (dynCapFactor M k + 1)

/-- The factor of the height limit (`leanHeightLimitLin_le_factor`). -/
def dynHeightLimitFactor (M k : ℕ) : ℕ :=
  let P := 20 * leanRefinePotConst M k (leanSmallClosureC k)
  dynShrinkThreshFactor M k + (P * (Nat.log 2 (dynShrinkThreshFactor M k) + 2)) ^ 4 * 256 +
    P * (Nat.log 2 (dynShrinkThreshFactor M k) + 2) + 16

/-- The factor of the height step (`leanHeightStepCLin_le_factor`). -/
def dynHeightStepFactor (M k : ℕ) : ℕ :=
  2 + 20 * leanRefinePotConst M k (leanSmallClosureC k) * (dynShrinkThreshFactor M k + 1)

/-- **The sum of the factors of `(M, k)`** that the constant `c` must bound. -/
def dynMSO2KBound (M k : ℕ) : ℕ :=
  dynInitScrFactor M k + dynHeightLimitFactor M k + dynHeightStepFactor M k +
    dynShrinkThreshFactor M k + 20 * leanRefinePotConst M k (leanSmallClosureC k) +
    leanDynTDConst M k + dynBagCap k * dynBagCap k + dynScl k + localColCount (dynEllAut k) +
    3 ^ dynBagCap k + 2 * leanSmallClosureC k + dynEllAut k

/-- **The factors are at most a tower of fixed height.** -/
theorem towerBounded_dynMSO2KBound : TowerBounded fun M k => dynMSO2KBound M k := by
  simp only [dynMSO2KBound, dynInitScrFactor, dynHeightLimitFactor, dynHeightStepFactor,
    dynShrinkThreshFactor, dynShrinkScrFactor, dynCapFactor, leanDynTDConst, leanHeightDynConst,
    leanRefinePotConst, gFun, dynScl, clStateRowWords, clMaxStates, localColCount,
    refRefineScrFactor, zetaMaxEntries, zetaEntryWords, bkMaxStates, bkStateWords,
    zetaEvalScrWords, zetaInsScrWords, clAutWrapScrWords, witEvalScrWords, bkMaxNodes,
    bkNodeWords, bkEvalScrWords, bkCheckYZScrWords, bkCheckZScrWords, bkWorkScrWords,
    bkProjScratchWords, bkCharScrWords, bkJoinScrWords, bkValidScrWords, clMaxVerts,
    clEvalScrWords, clEntryWords, clTransScrWords, clTransZScrWords, clEnumScrWords, dynEllAut,
    dynBagCap, leanSmallClosureC, leanDynWidth]
  tower_bounded

/-- The height of the tower that bounds the factors. -/
noncomputable def dynMSO2KHeight : ℕ := Classical.choose towerBounded_dynMSO2KBound

/-- **The function `g` of `dynMSO2C g K`** for a choice `Mf k` of the bound `M` at width `k`. -/
noncomputable def dynMSO2G (Mf : ℕ → ℕ) (k : ℕ) : ℕ :=
  tower2 dynMSO2KHeight (Mf k + k + 16)

theorem dynMSO2KBound_le_G (Mf : ℕ → ℕ) (k : ℕ) : dynMSO2KBound (Mf k) k ≤ dynMSO2G Mf k :=
  Classical.choose_spec towerBounded_dynMSO2KBound (Mf k) k

theorem computable_dynMSO2G {Mf : ℕ → ℕ} (hM : Computable Mf) : Computable (dynMSO2G Mf) :=
  primrec_tower2.to_comp.comp (Computable.const _)
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hM Computable.id)
      (Computable.const 16))

/-! ## 3. The sizes are linear in `n + 1` -/

theorem leanShrinkThreshLin_le_factor (M k n : ℕ) :
    leanShrinkThreshLin M k n ≤ dynShrinkThreshFactor M k * (n + 1) := by
  unfold leanShrinkThreshLin dynShrinkThreshFactor
  generalize 36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) = G
  have : (G + 4) * (n + 1) = G * (n + 1) + 4 * (n + 1) := by ring
  wr_omega

theorem dynShrinkScrWords_le_factor (M k n : ℕ) :
    dynShrinkScrWords M k n ≤ dynShrinkScrFactor M k * (n + 1) := by
  have hcap := dynCap_le_factor_mul M k n
  have hlean : dynShrinkLeanNeed M k n ≤
      (72 + 6 * (3 * k + 3) + M * (60 + 20 * (3 * k + 3))) * (n + 1) := by
    unfold dynShrinkLeanNeed
    dsimp only
    calc _ = 72 + 6 * (3 * k + 3) + M * (n + 1) * (53 + 17 * (3 * k + 3)) := by ring
      _ ≤ (72 + 6 * (3 * k + 3)) * (n + 1) + M * (n + 1) * (60 + 20 * (3 * k + 3)) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ (by wr_omega))
            (Nat.mul_le_mul_left _ (by wr_omega))
      _ = _ := by ring
  have hkn : 2 + 2 * (k * n + 1) + 9 ≤ (2 * k + 13) * (n + 1) := by wr_nlinarith
  unfold dynShrinkScrWords dynShrinkScrFactor
  dsimp only
  generalize clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) = a at *
  generalize witEvalScrWords (dynEllAut k) = b at *
  have hmax : max a b ≤ a + b := max_le (by wr_omega) (by wr_omega)
  have hrest : 3 * dynBagCap k + max a b ≤ (3 * dynBagCap k + a + b) * (n + 1) :=
    le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
  have hring : (2 * k + 13 + (72 + 6 * (3 * k + 3) + M * (60 + 20 * (3 * k + 3))) +
      2 * dynCapFactor M k + (3 * dynBagCap k + a + b)) * (n + 1) =
      (2 * k + 13) * (n + 1) + (72 + 6 * (3 * k + 3) + M * (60 + 20 * (3 * k + 3))) * (n + 1) +
        2 * (dynCapFactor M k * (n + 1)) + (3 * dynBagCap k + a + b) * (n + 1) := by ring
  wr_omega

theorem refRefineScrWords_le_factor (M k n : ℕ) :
    refRefineScrWords M k n ≤ refRefineScrFactor M k * (dynCapFactor M k + 1) * (n + 1) := by
  have hcap := dynCap_le_factor_mul M k n
  unfold refRefineScrWords
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have : (dynCapFactor M k + 1) * (n + 1) = dynCapFactor M k * (n + 1) + (n + 1) := by ring
  wr_omega

theorem dynInitScrSize_le_factor (M k n : ℕ) :
    dynInitScrSize M k n ≤ dynInitScrFactor M k * (n + 1) := by
  have h1 := dynCap_le_factor_mul M k n
  have h2 := dynShrinkScrWords_le_factor M k n
  have h3 := refRefineScrWords_le_factor M k n
  unfold dynInitScrSize dynInitScrFactor
  have : (1 + dynCapFactor M k + dynShrinkScrFactor M k +
      refRefineScrFactor M k * (dynCapFactor M k + 1)) * (n + 1) =
      (n + 1) + dynCapFactor M k * (n + 1) + dynShrinkScrFactor M k * (n + 1) +
        refRefineScrFactor M k * (dynCapFactor M k + 1) * (n + 1) := by ring
  wr_omega

theorem leanHeightLimitLin_le_factor (M k n : ℕ) :
    leanHeightLimitLin M k n ≤ dynHeightLimitFactor M k * (n + 1) := by
  have h1 := leanHeightLimitLin_le_linear M k n
  have h2 := leanShrinkThreshLin_le_factor M k n
  dsimp only at h1
  unfold dynHeightLimitFactor
  dsimp only
  rw [show 36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) + 4 = dynShrinkThreshFactor M k
    from rfl] at h1
  generalize 20 * leanRefinePotConst M k (leanSmallClosureC k) *
    (Nat.log 2 (dynShrinkThreshFactor M k) + 2) = X at *
  have : (dynShrinkThreshFactor M k + X ^ 4 * 256 + X + 16) * (n + 1) =
      dynShrinkThreshFactor M k * (n + 1) + X ^ 4 * 256 * (n + 1) + X * (n + 1) +
        16 * (n + 1) := by ring
  wr_omega

theorem leanHeightStepCLin_le_factor (M k n : ℕ) :
    leanHeightStepCLin M k n ≤ dynHeightStepFactor M k * (n + 1) := by
  have h2 := leanShrinkThreshLin_le_factor M k n
  unfold leanHeightStepCLin dynHeightStepFactor
  have hlog : Nat.log 2 (leanShrinkThreshLin M k n) + 1 ≤
      (dynShrinkThreshFactor M k + 1) * (n + 1) := by
    have := Nat.log_le_self 2 (leanShrinkThreshLin M k n)
    have : (dynShrinkThreshFactor M k + 1) * (n + 1) =
        dynShrinkThreshFactor M k * (n + 1) + (n + 1) := by ring
    wr_omega
  have hP := Nat.mul_le_mul_left (20 * leanRefinePotConst M k (leanSmallClosureC k)) hlog
  have : (2 + 20 * leanRefinePotConst M k (leanSmallClosureC k) * (dynShrinkThreshFactor M k + 1)) *
      (n + 1) = 2 * (n + 1) + 20 * leanRefinePotConst M k (leanSmallClosureC k) *
        ((dynShrinkThreshFactor M k + 1) * (n + 1)) := by ring
  exact max_le (by wr_omega) (by wr_omega)

end MinorDecomp.Dyn
