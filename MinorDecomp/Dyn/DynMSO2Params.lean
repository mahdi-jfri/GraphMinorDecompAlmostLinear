module

public import MinorDecomp.Drivers.CappedFitsDyn
public import MinorDecomp.Dyn.LeanShrinkLin
public import MinorDecomp.Mso.Fits
import MinorDecomp.Wram.FastArithHook

/-!
# The constants of the dynamic MSO₂ structure

`DynMSO2Contract` (`Dyn/Contract.lean`) asks for a computable constant `c`, a computable threshold
`θ`, two exponents `e` and `dFits`, and an `AlmostLinear` time `T_f` of the threshold tester.
Once `θ (k, numColors, code) ≤ N`, the constant `c₀ = c (k, numColors, code)` must satisfy
`c₀ * (N + 1) ≤ (N + 2) ^ e` and `dynAmortizedCost c₀ N ≤ (N + 2) ^ e`. This file defines them.

* The constant `dynMSO2C g K` is a tower of 2s. Its height grows with the length of the code of
  the formula. Its base holds a number `K`, a value `g k` that depends only on the treewidth
  bound `k`, the number of colors, and the length and the largest entry of the code. The caller
  puts into `K` and `g` what the operations need and what does not depend on the formula: the
  linear factor of `[Lean]` and the constants of the programs. The tower is there to bound the
  size of the automaton of the formula.
* The threshold starts from `dynMSO2Theta₀ c q = dynAlmostLinearConst (c q) 0 + c q`. Past it,
  both bounds hold with `e = 2` (`dynMSO2_bounds`).
* The threshold tester of `exists_dynFits_of_computable` raises it to a computable threshold
  `θ ≥ θ₀`, and gives `dFits`, `T_f` and the module of the tester (`DynFitsPack`).
  `dynMSO2_params` collects the first part of `DynMSO2Contract`.
* The last section bounds the amortized work of an operation of `[Dyn2023]` by
  `dynAmortizedCost c₀ n` when `c₀` is large enough (`dynStepAmort_le`). The bound for one
  constant is `leanStepAmortBoundLin_le_dynAmortizedCost`, and `mul_dynAmortizedCost_le` moves a
  factor `K` into the constant.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep MinorDecomp.Mso

/-! ## The constant `c` -/

/-- Height of the middle tower (`dynMSO2Mid`), large enough for the runtime MSO₂-to-DTA compiler
on a formula with `numColors` colors and code length `codeLen`. -/
def dynMSO2MidHeight (numColors codeLen : ℕ) : ℕ :=
  8 * (26 + codeLen * (7 * 2 ^ numColors + 2)) + 24

/-- Height of the tower of `dynMSO2C`, from the number of colors and the length of the code of the
formula. -/
def dynMSO2Height (numColors codeLen : ℕ) : ℕ :=
  dynMSO2MidHeight numColors codeLen + 8

/-- Base of the tower of `dynMSO2C`: the number `K`, the value `g k`, the number of colors, and
the length and the largest entry of the code. -/
def dynMSO2Base (g : ℕ → ℕ) (K : ℕ) (q : ℕ × ℕ × List ℕ) : ℕ :=
  64 + K + g q.1 + q.2.1 + q.2.2.length + q.2.2.foldr max 0

/-- The constant `c` of `DynMSO2Contract`, for the input `q = (k, numColors, code)`. -/
def dynMSO2C (g : ℕ → ℕ) (K : ℕ) (q : ℕ × ℕ × List ℕ) : ℕ :=
  tower2 (dynMSO2Height q.2.1 q.2.2.length) (dynMSO2Base g K q)

theorem computable_dynMSO2C {g : ℕ → ℕ} (hg : Computable g) (K : ℕ) :
    Computable (dynMSO2C g K) := by
  have hcode : Primrec (fun q : ℕ × ℕ × List ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  have hlen : Primrec (fun q : ℕ × ℕ × List ℕ => q.2.2.length) :=
    Primrec.list_length.comp hcode
  have hmax : Primrec (fun q : ℕ × ℕ × List ℕ => q.2.2.foldr max 0) :=
    (Primrec.list_foldr hcode (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl
  have hcolP : Primrec (fun q : ℕ × ℕ × List ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hpow2C : Primrec (fun q : ℕ × ℕ × List ℕ => 2 ^ q.2.1) :=
    (primrec_tower2.comp (Primrec.const 1) hcolP).of_eq fun _ => rfl
  have hH : Primrec (fun q : ℕ × ℕ × List ℕ => dynMSO2Height q.2.1 q.2.2.length) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 8)
          (Primrec.nat_add.comp (Primrec.const 26)
            (Primrec.nat_mul.comp hlen
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) hpow2C)
                (Primrec.const 2)))))
        (Primrec.const 24))
      (Primrec.const 8)
  have hgk : Computable (fun q : ℕ × ℕ × List ℕ => g q.1) := hg.comp Computable.fst
  have hcol : Computable (fun q : ℕ × ℕ × List ℕ => q.2.1) := hcolP.to_comp
  have h1 : Computable (fun q : ℕ × ℕ × List ℕ => 64 + K + g q.1) :=
    Primrec.nat_add.to_comp.comp (Computable.const (64 + K)) hgk
  have h2 := Primrec.nat_add.to_comp.comp h1 hcol
  have h3 := Primrec.nat_add.to_comp.comp h2 hlen.to_comp
  have hB : Computable (fun q : ℕ × ℕ × List ℕ => dynMSO2Base g K q) :=
    Primrec.nat_add.to_comp.comp h3 hmax.to_comp
  exact primrec_tower2.to_comp.comp hH.to_comp hB

/-! ## The threshold and the two bounds -/

/-- The threshold before the tester raises it: past it, both bounds of `DynMSO2Contract` hold
with `e = 2`. -/
def dynMSO2Theta₀ (c : ℕ × ℕ × List ℕ → ℕ) (q : ℕ × ℕ × List ℕ) : ℕ :=
  dynAlmostLinearConst (c q) 0 + c q

theorem computable_dynMSO2Theta₀ {c : ℕ × ℕ × List ℕ → ℕ} (hc : Computable c) :
    Computable (dynMSO2Theta₀ c) :=
  Primrec.nat_add.to_comp.comp (dynAlmostLinearConst_computable.comp hc (Computable.const 0)) hc

/-- **The two bounds of `DynMSO2Contract` with `e = 2`.** The first holds since `c₀ ≤ N`. The
second holds since `dynAmortizedCost c₀ N ≤ (dynAlmostLinearConst c₀ 0 + 1) * (N + 2)` by
`dynAmortizedCost_le_rpow` with `r = 0`, and `dynAlmostLinearConst c₀ 0 + 1 ≤ N + 2`. -/
theorem dynMSO2_bounds {c₀ N : ℕ} (h : dynAlmostLinearConst c₀ 0 + c₀ ≤ N) :
    c₀ * (N + 1) ≤ (N + 2) ^ 2 ∧ dynAmortizedCost c₀ N ≤ (N + 2) ^ 2 := by
  refine ⟨by wr_nlinarith, ?_⟩
  have h1 := dynAmortizedCost_le_rpow c₀ 0 N
  simp only [Nat.cast_zero, zero_add, div_one, Real.rpow_one] at h1
  have h2 : (dynAlmostLinearConst c₀ 0 + 1) * (N + 2) ≤ (N + 2) ^ 2 := by wr_nlinarith
  have h3 : ((dynAlmostLinearConst c₀ 0 + 1 : ℕ) : ℝ) * ((N : ℝ) + 2) ≤
      (((N + 2) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast h2
  exact_mod_cast h1.trans h3

/-! ## The threshold tester -/

/-- What the threshold tester of `exists_dynFits_of_computable` gives for the threshold `θ₀`: a
computable threshold `θ ≥ θ₀`, the exponent `dFits`, the time `T_f`, and a module whose entry
`entry` meets `dynFitsSpec w θ dFits T_f`. -/
structure DynFitsPack (θ₀ : ℕ × ℕ × List ℕ → ℕ) where
  θ : ℕ × ℕ × List ℕ → ℕ
  dFits : ℕ
  dT : ℕ
  T_f : ℕ × ℕ × List ℕ → ℕ → ℕ
  m : Module String
  entry : String
  θ_computable : Computable θ
  le_θ : ∀ q, θ₀ q ≤ θ q
  T_f_almostLinear : AlmostLinear T_f
  T_f_poly : ∀ k numColors code N, T_f (k, numColors, code) N ≤ dynFitsSpace dT k numColors code.length N
  noRand : m.NoRand
  names_nodup : m.names.Nodup
  entry_mem : entry ∈ m.names
  meets : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
    Meets w p (idx entry) (dynFitsSpec w θ dFits T_f)

theorem nonempty_dynFitsPack {θ₀ : ℕ × ℕ × List ℕ → ℕ} (h : Computable θ₀) :
    Nonempty (DynFitsPack θ₀) := by
  obtain ⟨θ, dFits, dT, T_f, m, entry, hθ, hle, hT, hTp, hnr, hnd, hmem, hmeets⟩ :=
    MinorDecomp.exists_dynFits_of_computable h
  exact ⟨⟨θ, dFits, dT, T_f, m, entry, hθ, hle, hT, hTp, hnr, hnd, hmem, hmeets⟩⟩

/-- The threshold tester for a computable threshold `θ₀`, chosen once. -/
noncomputable def dynFitsPack {θ₀ : ℕ × ℕ × List ℕ → ℕ} (h : Computable θ₀) : DynFitsPack θ₀ :=
  Classical.choice (nonempty_dynFitsPack h)

/-- The threshold tester of the dynamic MSO₂ structure, for the constant `dynMSO2C g K`. -/
noncomputable def dynMSO2Fits {g : ℕ → ℕ} (hg : Computable g) (K : ℕ) :
    DynFitsPack (dynMSO2Theta₀ (dynMSO2C g K)) :=
  dynFitsPack (computable_dynMSO2Theta₀ (computable_dynMSO2C hg K))

/-- **The first part of `DynMSO2Contract`**, with `c = dynMSO2C g K`, `e = 2`, and `θ`, `dFits`
and `T_f` from `dynMSO2Fits hg K`. The bounds hold by `dynMSO2_bounds`, since the threshold of
the tester is at least `dynMSO2Theta₀`. -/
theorem dynMSO2_params {g : ℕ → ℕ} (hg : Computable g) (K : ℕ) :
    Computable (dynMSO2C g K) ∧ Computable (dynMSO2Fits hg K).θ ∧
      AlmostLinear (dynMSO2Fits hg K).T_f ∧
      (∀ k numColors code N, (dynMSO2Fits hg K).θ (k, numColors, code) ≤ N →
        let c₀ := dynMSO2C g K (k, numColors, code)
        c₀ * (N + 1) ≤ (N + 2) ^ 2 ∧ dynAmortizedCost c₀ N ≤ (N + 2) ^ 2) :=
  ⟨computable_dynMSO2C hg K, (dynMSO2Fits hg K).θ_computable,
    (dynMSO2Fits hg K).T_f_almostLinear,
    fun _ _ _ _ h => dynMSO2_bounds (((dynMSO2Fits hg K).le_θ _).trans h)⟩

/-! ## The amortized cost of an operation -/

/-- The exponent `c * √ℓ * log₂(2 + ℓ)` of `dynBoundReal c n` is `c` times a number that is not
negative. -/
private lemma dynExp_nonneg (n : ℕ) :
    0 ≤ Real.sqrt (dynLog n) * Real.logb 2 (2 + dynLog n) := by
  have h1 := one_le_dynLog n
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.logb_nonneg (by norm_num) (by wr_linarith))

/-- `dynBoundReal c n` grows with `c`, since both the factor `c` and the exponent do. -/
theorem dynBoundReal_mono {c c' : ℕ} (h : c ≤ c') (n : ℕ) :
    dynBoundReal c n ≤ dynBoundReal c' n := by
  unfold dynBoundReal
  dsimp only
  have hX := dynExp_nonneg n
  have hcc : (c : ℝ) ≤ c' := by exact_mod_cast h
  have hexp : (c : ℝ) * Real.sqrt (dynLog n) * Real.logb 2 (2 + dynLog n) ≤
      (c' : ℝ) * Real.sqrt (dynLog n) * Real.logb 2 (2 + dynLog n) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hcc hX
  exact mul_le_mul hcc (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
    (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)

theorem dynAmortizedCost_mono {c c' : ℕ} (h : c ≤ c') (n : ℕ) :
    dynAmortizedCost c n ≤ dynAmortizedCost c' n :=
  Nat.ceil_mono (dynBoundReal_mono h n)

/-- `dynBoundReal c n ≥ c`, since the power of `2` in it is at least `1`. -/
theorem le_dynBoundReal (c n : ℕ) : (c : ℝ) ≤ dynBoundReal c n := by
  unfold dynBoundReal
  dsimp only
  have hX := dynExp_nonneg n
  have hexp : 0 ≤ (c : ℝ) * Real.sqrt (dynLog n) * Real.logb 2 (2 + dynLog n) := by
    rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hX
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * Real.sqrt (dynLog n) * Real.logb 2 (2 + dynLog n)) :=
    Real.one_le_rpow (by norm_num) hexp
  wr_nlinarith [Nat.cast_nonneg (α := ℝ) c]

/-- **A factor moves into the constant.** For `c ≥ 1`,
`K * dynAmortizedCost c n ≤ dynAmortizedCost (2 * K * c) n`. With `x = dynBoundReal c n ≥ 1`,
the left side is below `K * (x + 1) ≤ 2 * K * x`, and `dynBoundReal (2 * K * c) n ≥ 2 * K * x`
since the exponent grows with the constant. -/
theorem mul_dynAmortizedCost_le {K c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    K * dynAmortizedCost c n ≤ dynAmortizedCost (2 * K * c) n := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have hX := dynExp_nonneg n
  wr_set X := Real.sqrt (dynLog n) * Real.logb 2 (2 + dynLog n) with hXdef
  have hx1 : (1 : ℝ) ≤ dynBoundReal c n :=
    le_trans (by exact_mod_cast hc) (le_dynBoundReal c n)
  have hceil : (dynAmortizedCost c n : ℝ) < dynBoundReal c n + 1 :=
    Nat.ceil_lt_add_one (by wr_linarith)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hy : 2 * (K : ℝ) * dynBoundReal c n ≤ dynBoundReal (2 * K * c) n := by
    unfold dynBoundReal
    dsimp only
    rw [show (c : ℝ) * Real.sqrt (dynLog n) * Real.logb 2 (2 + dynLog n) = c * X by
        rw [hXdef, mul_assoc],
      show ((2 * K * c : ℕ) : ℝ) * Real.sqrt (dynLog n) * Real.logb 2 (2 + dynLog n) =
        ((2 * K * c : ℕ) : ℝ) * X by rw [hXdef, mul_assoc]]
    have hcX : 0 ≤ (c : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX
    have hle : (c : ℝ) * X ≤ ((2 * K * c : ℕ) : ℝ) * X := by
      apply mul_le_mul_of_nonneg_right _ hX
      push_cast
      wr_nlinarith [Nat.cast_nonneg (α := ℝ) c]
    have hpow := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hle
    push_cast at hpow ⊢
    have h2Kc : (0 : ℝ) ≤ 2 * K * c := by positivity
    have := mul_le_mul_of_nonneg_left hpow h2Kc
    wr_linarith
  have hgoal : ((K * dynAmortizedCost c n : ℕ) : ℝ) ≤ (dynAmortizedCost (2 * K * c) n : ℝ) := by
    have hup : (dynBoundReal (2 * K * c) n) ≤ (dynAmortizedCost (2 * K * c) n : ℝ) :=
      Nat.le_ceil _
    push_cast
    wr_nlinarith
  exact_mod_cast hgoal

/-- `leanDynTDConst M k ≥ 1`, since it is a maximum with `2 * leanHeightDynConst M k + 1`. -/
theorem one_le_leanDynTDConst (M k : ℕ) : 1 ≤ leanDynTDConst M k := by
  unfold leanDynTDConst
  exact le_trans (by wr_omega) (le_max_left _ _)

/-- **The amortized work of an operation of `[Dyn2023]` fits in `dynAmortizedCost c₀ n`** once
`2 * K * leanDynTDConst M k ≤ c₀`. The work of one step with the constant `1` is at most
`dynAmortizedCost (leanDynTDConst M k) n` by `leanStepAmortBoundLin_le_dynAmortizedCost`. The
factor `K` moves into the constant by `mul_dynAmortizedCost_le`, and the cost grows with the
constant (`dynAmortizedCost_mono`). -/
theorem dynStepAmort_le {M K c₀ : ℕ} (hM : 1 ≤ M) (k n : ℕ)
    (hc : 2 * K * leanDynTDConst M k ≤ c₀) :
    let ℓ := leanDynWidth k
    let C := leanRefinePotConst M k (leanSmallClosureC k)
    let H := leanHeightLimitLin M k n
    K * (2 * H + 15 * C * H ^ 2 * (Nat.log 2 (leanShrinkThreshLin M k n) + 1) +
      4 * gFun ℓ (ℓ + 2) * H ^ 2) ≤ dynAmortizedCost c₀ n := by
  intro ℓ C H
  have h1 := Nat.mul_le_mul_left K (leanStepAmortBoundLin_le_dynAmortizedCost hM k n)
  exact h1.trans ((mul_dynAmortizedCost_le (one_le_leanDynTDConst M k) n).trans
    (dynAmortizedCost_mono hc n))

/-- The height limit fits too: `K * leanHeightLimitLin M k n ≤ dynAmortizedCost c₀ n` once
`2 * K * leanDynTDConst M k ≤ c₀`, since the height limit is one of the terms of
`dynStepAmort_le`. -/
theorem dynHeightLimit_le {M K c₀ : ℕ} (hM : 1 ≤ M) (k n : ℕ)
    (hc : 2 * K * leanDynTDConst M k ≤ c₀) :
    K * leanHeightLimitLin M k n ≤ dynAmortizedCost c₀ n := by
  refine le_trans (Nat.mul_le_mul_left K ?_) (dynStepAmort_le hM k n hc)
  wr_omega

end MinorDecomp.Dyn
