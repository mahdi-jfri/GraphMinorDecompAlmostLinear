module

public import MinorDecomp.Dyn.LeanRefineMath
public import MinorDecomp.Dyn.DynamicTD

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Constants of `[Dyn2023]` at the `[Lean]` width

The dynamic tree decomposition of `[Dyn2023]` runs at width `ℓ := leanDynWidth k = 18 * k + 17`
when Korhonen's `h`-lean tree decompositions (`LeanContract`, `MinorDecomp/Lean/Contract.lean`)
take the place of Bodlaender's algorithm (`[Bod96]`). This file defines the explicit computable
constants of that setting. Here `M` is the linear factor of the number of bags of `[Lean]`.

* `leanRefinePotConst M k c`: the constant of the potential drop of Lemma 5.23.
* `leanShrinkThresh M k n`: the size at which the decomposition is computed again (Lemma 6.1).
* `leanSmallClosureC k`: the constant of the small closures (Lemma 4.2).
* `leanHeightDynConst M k`: the exponent constant of the height bound.
* `leanDynTDConst M k`: the constant of the amortized cost (`[Dyn2023, Lemma 3.9]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open Classical
open MinorDecomp RootedTD

section LeanStep2

end LeanStep2

/-! ## The constant of the potential drop (Lemma 5.23) -/

section LeanRefinementPotential

/-- Explicit computable constant `leanRefinePotConst M k c` in Lemma 5.23 at width
`ℓ = leanDynWidth k = 18 * k + 17` with linear `[Lean]` bag-count factor `M`. -/
def leanRefinePotConst (M k c : ℕ) : ℕ :=
  let ℓ := leanDynWidth k
  let L := 2 ^ (ℓ + 2) + 1
  let M_if := (c + ℓ + 3) ^ (2 * k + 2)
  let C_HX := 48 * (Nat.log 2 (M * (ℓ + 3 + 2 * c)) + 2) + ℓ + 52
  let C_Hlog := 2 * (Nat.log 2 (2 * (ℓ + 3 + 2 * c) + 2) + 4) + 6
  gFun ℓ (ℓ + 1) * (14 * M * L * (ℓ + 3 + 2 * c) * (C_HX + C_Hlog) + M_if * C_HX + 52 * (ℓ + 4))

lemma one_le_leanRefinePotConst (M k c : ℕ) : 1 ≤ leanRefinePotConst M k c := by
  unfold leanRefinePotConst
  have h1 : 1 ≤ gFun (leanDynWidth k) (leanDynWidth k + 1) := gFun_pos _ _
  have h2 : 1 ≤ 52 * (leanDynWidth k + 4) := by wr_omega
  have h3 : 1 ≤ 14 * M * (2 ^ (leanDynWidth k + 2) + 1) * (leanDynWidth k + 3 + 2 * c) *
      ((48 * (Nat.log 2 (M * (leanDynWidth k + 3 + 2 * c)) + 2) + leanDynWidth k + 52) +
       (2 * (Nat.log 2 (2 * (leanDynWidth k + 3 + 2 * c) + 2) + 4) + 6)) +
      (c + leanDynWidth k + 3) ^ (2 * k + 2) *
      (48 * (Nat.log 2 (M * (leanDynWidth k + 3 + 2 * c)) + 2) + leanDynWidth k + 52) +
      52 * (leanDynWidth k + 4) := by wr_omega
  exact Nat.mul_pos h1 h3

end LeanRefinementPotential

/-! ## Shrinking, height, and amortized cost constants at width `leanDynWidth k` -/

section LeanHeightImprovement

/-- Shrinking threshold `N := 392 * M^2 * gFun ℓ (ℓ+1) * (n+1)^3` for width `ℓ = leanDynWidth k`
and `[Lean]` bag-count factor `M`. -/
def leanShrinkThresh (M k n : ℕ) : ℕ :=
  let ℓ := leanDynWidth k
  392 * (M * M) * gFun ℓ (ℓ + 1) * (n + 1) ^ 3

lemma leanShrinkThresh_pos (M k n : ℕ) (hM : 1 ≤ M) : 1 ≤ leanShrinkThresh M k n := by
  unfold leanShrinkThresh
  have hg := gFun_pos (leanDynWidth k) (leanDynWidth k + 1)
  have hM2 : 1 ≤ M * M := Nat.mul_pos hM hM
  have hn : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n)
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hM2) hg) hn

/-- Small-closure constant `8 * (leanDynWidth k + 2)^4` for width `leanDynWidth k + 1`
(matching `lemma_4_2_unconditional`). -/
def leanSmallClosureC (k : ℕ) : ℕ := 8 * (leanDynWidth k + 2) ^ 4

/-- Explicit computable exponent constant of the subpolynomial height bound at width
`leanDynWidth k`. -/
def leanHeightDynConst (M k : ℕ) : ℕ :=
  let B := 392 * (M * M) * gFun (leanDynWidth k) (leanDynWidth k + 1)
  let C := leanRefinePotConst M k (leanSmallClosureC k)
  let K₁ := Nat.log 2 B + 4
  let K₂ := Nat.log 2 (20 * C * (K₁ + 4)) + 4
  16 * (K₁ + K₂ + 2)

/-- Explicit computable amortized cost constant `leanDynTDConst M k` for `LeanContract`-backed
dynamic tree decompositions (`[Dyn2023, Lemma 3.9]`). -/
def leanDynTDConst (M k : ℕ) : ℕ :=
  let ℓ := leanDynWidth k
  let B := 392 * (M * M) * gFun ℓ (ℓ + 1)
  let C := leanRefinePotConst M k (leanSmallClosureC k)
  let K₁ := Nat.log 2 B + 4
  let hd := leanHeightDynConst M k
  max (2 * hd + 1) (4 * gFun ℓ (ℓ + 2) + 20 * C * (K₁ + 4) + 11)

end LeanHeightImprovement

end MinorDecomp.Dyn
