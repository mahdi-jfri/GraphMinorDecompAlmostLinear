module

public import MinorDecomp.Dyn.DynMSO2Params
public import MinorDecomp.Dyn.DynMSO2BoundsQuery
public import MinorDecomp.Dyn.DynMSO2Factors

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Tower bounds for the constants of `dynInit`

`DynMSO2Contract` gives the structure `c₀ * (n + 1)` words and `c₀` credits per query, for the
constant `c₀ = dynMSO2C g K (k, numColors, φ.encode)` (`DynMSO2Params.lean`). This file bounds
the sizes and costs that `dynInit` uses by towers below `c₀`. Two hypotheses are
used: `g k` bounds the factors of `(M, k)`, that is `dynMSO2KBound M k ≤ g k`
(`DynMSO2Factors.lean`), and `K` bounds the constant `A` of the fill and copy loops of the
compiler of the formula.

The bounds come in two layers.

* The sizes that do not grow with `n` are at most `dynMSO2Mid g K q`, a tower of height
  `|φ.encode| + 13` over the base of `dynMSO2C g K` (`dynMSO2Mid_facts`). These are the factors
  of `(M, k)`, the number of states of the automaton of the formula, the alphabet, and the needs
  of the compiler (`DynMSO2BoundsQuery.lean`).
* The sizes that grow with `n` are sums of products of these, times `n + 1`. The fourth power
  of `dynMSO2Mid g K q` bounds each sum of products, and the eighth power is at most `c₀`, since
  the height of `c₀` is `16 * |φ.encode| + 64` (`dynMSO2Mid_pow_le`).

The results are `dynMSO2Mid_facts`, `dynMSO2Mid_pow_le`, and the bounds of the sizes that grow
with `n` (`dynInitArraysWords_le_mid`, `dynOpsWsBound_le_mid`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM MinorDecomp.Mso

/-! ## 1. The parts of the factors of `(M, k)` -/

/-- The parts of `dynMSO2KBound M k` that the bounds below use. -/
theorem dynMSO2KBound_facts (M k : ℕ) :
    let G := dynMSO2KBound M k
    dynCapFactor M k ≤ G ∧ dynShrinkScrFactor M k ≤ G ∧
      refRefineScrFactor M k * (dynCapFactor M k + 1) ≤ G ∧ dynInitScrFactor M k ≤ G ∧
      dynHeightLimitFactor M k ≤ G ∧ dynHeightStepFactor M k ≤ G ∧
      dynShrinkThreshFactor M k ≤ G ∧ 20 * leanRefinePotConst M k (leanSmallClosureC k) ≤ G ∧
      leanDynTDConst M k ≤ G ∧ dynBagCap k ≤ G ∧ dynScl k ≤ G ∧
      localColCount (dynEllAut k) ≤ G ∧ 3 ^ dynBagCap k ≤ G ∧ leanSmallClosureC k ≤ G ∧
      dynEllAut k ≤ G ∧ clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) ≤ G ∧
      witEvalScrWords (dynEllAut k) ≤ G := by
  intro G
  have hG : G = dynMSO2KBound M k := rfl
  have hB : dynBagCap k ≤ dynBagCap k * dynBagCap k := Nat.le_mul_self _
  have hS : clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) +
      witEvalScrWords (dynEllAut k) ≤ dynShrinkScrFactor M k := by
    unfold dynShrinkScrFactor
    generalize M * (60 + 20 * (3 * k + 3)) = a
    wr_omega
  have hI : dynCapFactor M k + dynShrinkScrFactor M k +
      refRefineScrFactor M k * (dynCapFactor M k + 1) ≤ dynInitScrFactor M k := by
    unfold dynInitScrFactor; wr_omega
  unfold dynMSO2KBound at hG
  generalize refRefineScrFactor M k * (dynCapFactor M k + 1) = b at hI ⊢
  generalize dynBagCap k * dynBagCap k = c at hG hB
  generalize 3 ^ dynBagCap k = d at hG ⊢
  wr_omega

/-! ## 2. The middle tower -/

/-- The middle tower of height `dynMSO2MidHeight q.2.1 q.2.2.length` over the base of
`dynMSO2C g K`. The sizes of `dynInit` that do not grow with `n` are at most this tower
(`dynMSO2Mid_facts`). -/
def dynMSO2Mid (g : ℕ → ℕ) (K : ℕ) (q : ℕ × ℕ × List ℕ) : ℕ :=
  tower2 (dynMSO2MidHeight q.2.1 q.2.2.length) (dynMSO2Base g K q)

theorem sixtyFour_le_dynMSO2Base (g : ℕ → ℕ) (K : ℕ) (q : ℕ × ℕ × List ℕ) :
    64 ≤ dynMSO2Base g K q := by
  unfold dynMSO2Base; wr_omega

theorem dynMSO2Base_le_mid (g : ℕ → ℕ) (K : ℕ) (q : ℕ × ℕ × List ℕ) :
    dynMSO2Base g K q ≤ dynMSO2Mid g K q :=
  le_tower2 _ _

/-- **Any power `p ≤ 64` of the middle tower is at most `dynMSO2C g K q`**, since two more levels
of the tower bound it (`pow_le_tower2_add_two`) and `dynMSO2Height = dynMSO2MidHeight + 8`. -/
theorem dynMSO2Mid_pow_le_of_le (g : ℕ → ℕ) (K : ℕ) (q : ℕ × ℕ × List ℕ)
    {p : ℕ} (hp : p ≤ 64) :
    dynMSO2Mid g K q ^ p ≤ dynMSO2C g K q := by
  have hb := sixtyFour_le_dynMSO2Base g K q
  have hT : 64 ≤ dynMSO2Mid g K q := le_trans hb (dynMSO2Base_le_mid g K q)
  have hpT : p ≤ dynMSO2Mid g K q := le_trans hp hT
  calc dynMSO2Mid g K q ^ p
      ≤ tower2 (dynMSO2MidHeight q.2.1 q.2.2.length + 2) (dynMSO2Base g K q) :=
        pow_le_tower2_add_two (by wr_omega) hpT
    _ ≤ dynMSO2C g K q := tower2_mono_left (by unfold dynMSO2Height; wr_omega)

/-- **The eighth power of the middle tower is at most `dynMSO2C g K q`**. -/
theorem dynMSO2Mid_pow_le (g : ℕ → ℕ) (K : ℕ) (q : ℕ × ℕ × List ℕ) :
    dynMSO2Mid g K q ^ 8 ≤ dynMSO2C g K q :=
  dynMSO2Mid_pow_le_of_le g K q (by wr_omega)

variable {g : ℕ → ℕ} {K M k numColors : ℕ}

/-- The base of the query bounds is at most the base of `dynMSO2C g K`, since the width
`dynEllAut k` of the automaton is a part of `dynMSO2KBound M k ≤ g k`. -/
theorem dynFormulaBase_le_dynMSO2Base (hg : dynMSO2KBound M k ≤ g k) {A : ℕ} (hA : A ≤ K)
    (φ : MSO2Formula numColors) :
    dynFormulaBase (dynEllAut k) numColors φ.encode.length A ≤
      dynMSO2Base g K (k, numColors, φ.encode) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hℓ, -, -⟩ := dynMSO2KBound_facts M k
  unfold dynFormulaBase dynMSO2Base
  dsimp only
  wr_omega

/-- **The sizes of `dynInit` that do not grow with `n` are at most `dynMSO2Mid`:** the factors
of `(M, k)`, the number of states of the automaton of the formula, the alphabet, the number of
colorings, and the heap and word needs of the compiler. -/
theorem dynMSO2Mid_facts (hg : dynMSO2KBound M k ≤ g k) (φ : MSO2Formula numColors) :
    let T := dynMSO2Mid g K (k, numColors, φ.encode)
    let ℓ := dynEllAut k
    64 ≤ T ∧ K ≤ T ∧ dynMSO2KBound M k ≤ T ∧ (witnessDTA ℓ numColors φ).numStates ≤ T ∧
      treeAlphabetSize ℓ (2 ^ numColors) 1 ≤ T ∧ 2 ^ numColors ≤ T ∧
      compileWitHeapNeed ℓ numColors φ ≤ T ∧ compileWitWsNeed ℓ numColors φ ≤ T := by
  intro T ℓ
  have hbase : dynMSO2Base g K (k, numColors, φ.encode) ≤ T := dynMSO2Base_le_mid g K _
  have hx : tower2 (dynMSO2MidHeight numColors φ.encode.length)
      (dynFormulaBase ℓ numColors φ.encode.length 0) ≤ T :=
    tower2_mono_right (dynFormulaBase_le_dynMSO2Base hg (Nat.zero_le K) φ)
  have hgk : 64 + K + g k ≤ dynMSO2Base g K (k, numColors, φ.encode) := by
    unfold dynMSO2Base; dsimp only; wr_omega
  have hQ := witnessDTA_numStates_le ℓ numColors 0 φ
  have hσ := treeAlphabetSize_le_formulaBase2 ℓ numColors 0 φ
  have hP := (dynFormulaBase_facts ℓ numColors φ.encode.length 0).2.2.2.2.2.1
  have hH := compileWitHeapNeed_le ℓ numColors 0 φ
  have hW := compileWitWsNeed_le ℓ numColors 0 φ
  generalize dynFormulaBase ℓ numColors φ.encode.length 0 = x at *
  have h1 : 2 ^ x ≤ tower2 2 x := tower2_le_succ 1 x
  have h2 : tower2 2 x ≤ tower2 (dynMSO2MidHeight numColors φ.encode.length) x :=
    tower2_mono_left (by unfold dynMSO2MidHeight; wr_omega)
  generalize (witnessDTA ℓ numColors φ).numStates = Q at *
  generalize 2 ^ numColors = P at *
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-! ## 3. The sizes that grow with `n` -/

/-- The sizes `X ≤ F * (n + 1)` with `F` a part of `dynMSO2KBound M k` are at most
`T * (n + 1)` for the middle tower `T`. -/
theorem le_mid_mul (hg : dynMSO2KBound M k ≤ g k) (φ : MSO2Formula numColors) {X F n : ℕ}
    (hX : X ≤ F * (n + 1)) (hF : F ≤ dynMSO2KBound M k) :
    X ≤ dynMSO2Mid g K (k, numColors, φ.encode) * (n + 1) :=
  le_trans hX (Nat.mul_le_mul_right _ (le_trans hF (dynMSO2Mid_facts hg φ).2.2.1))

/-- The polynomial step: for `T ≥ 64`, the sums of products below are at most `T ^ 4 * (n + 1)`.
Each lower power of `T` is at most `T / 64` times the next one. -/
theorem poly_le_pow_four {T n : ℕ} (hT : 64 ≤ T) :
    16 * (T * T * T * (n + 1)) + 16 * (T * T * (n + 1)) + 16 * (T * (n + 1)) + 300 * (n + 1) ≤
      T ^ 4 * (n + 1) := by
  have h3 : 64 * (T * T * T * (n + 1)) ≤ T * (T * T * T * (n + 1)) :=
    Nat.mul_le_mul_right _ hT
  have h2 : 64 * (T * T * (n + 1)) ≤ T * (T * T * (n + 1)) := Nat.mul_le_mul_right _ hT
  have h1 : 64 * (T * (n + 1)) ≤ T * (T * (n + 1)) := Nat.mul_le_mul_right _ hT
  have h0 : 64 * (n + 1) ≤ T * (n + 1) := Nat.mul_le_mul_right _ hT
  have e : T ^ 4 * (n + 1) = T * (T * T * T * (n + 1)) := by ring
  have e3 : T * (T * T * (n + 1)) = T * T * T * (n + 1) := by ring
  have e2 : T * (T * (n + 1)) = T * T * (n + 1) := by ring
  rw [e]
  wr_omega

/-- **The arrays of `dynInit` take at most `T ^ 4 * (n + 1)` words** for the middle tower `T`. -/
theorem dynInitArraysWords_le_mid (hg : dynMSO2KBound M k ≤ g k) (φ : MSO2Formula numColors)
    (n : ℕ) :
    dynInitArraysWords M k numColors φ n ≤
      dynMSO2Mid g K (k, numColors, φ.encode) ^ 4 * (n + 1) := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, hB, hScl, hlc, -, -, -, -, -⟩ := dynMSO2KBound_facts M k
  obtain ⟨hT, -, hG, hQ, hσ, -, -, -⟩ := dynMSO2Mid_facts (K := K) hg φ
  have hcap := le_mid_mul (K := K) hg φ (dynCap_le_factor_mul M k n) h1
  have hscr := le_mid_mul (K := K) hg φ (dynInitScrSize_le_factor M k n)
    (dynMSO2KBound_facts M k).2.2.2.1
  unfold dynInitArraysWords dynSwit
  dsimp only
  generalize dynMSO2Mid g K (k, numColors, φ.encode) = T at *
  generalize dynMSO2KBound M k = G at *
  generalize dynCap M k n = cap at *
  generalize dynInitScrSize M k n = scr at *
  generalize (witnessDTA (dynEllAut k) numColors φ).numStates = Q at *
  generalize treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 = σ at *
  generalize dynBagCap k = B at *
  generalize dynScl k = S at *
  generalize localColCount (dynEllAut k) = L at *
  have hn : n ≤ T * (n + 1) := le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_left _ (by wr_omega))
  calc _ ≤ T * (n + 1) + T * (n + 1) + T * (n + 1) + T * (n + 1) + T * (n + 1) * T +
        T * (n + 1) * (T * T) + T * (n + 1) + T * (n + 1) + T * (n + 1) + T * (n + 1) +
        T * (n + 1) + T * (n + 1) * T + T * (n + 1) * (T * (1 + T)) + 2 +
        (8 + T * (n + 1) + T * 2 * T * T) + T * (n + 1) + T * (n + 1) := by
          gcongr <;> wr_omega
    _ ≤ 16 * (T * T * T * (n + 1)) + 16 * (T * T * (n + 1)) + 16 * (T * (n + 1)) +
        300 * (n + 1) := by
          have : T * T * T ≤ T * T * T * (n + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
          wr_nlinarith
    _ ≤ T ^ 4 * (n + 1) := poly_le_pow_four hT

/-- **The word bound of the steady-state operations is at most `T ^ 4 * (n + 1)`** for the
middle tower `T`. -/
theorem dynOpsWsBound_le_mid (hg : dynMSO2KBound M k ≤ g k) (φ : MSO2Formula numColors)
    (n : ℕ) :
    dynOpsWsBound M k numColors φ n ≤ dynMSO2Mid g K (k, numColors, φ.encode) ^ 4 * (n + 1) := by
  obtain ⟨h1, -, -, -, h5, -, -, -, -, hB, hScl, hlc, h3B, hcCl, -, hcl, hwit⟩ :=
    dynMSO2KBound_facts M k
  obtain ⟨hT, -, hG, hQ, hσ, hP, -, -⟩ := dynMSO2Mid_facts (K := K) hg φ
  have hcap := le_mid_mul (K := K) hg φ (dynCap_le_factor_mul M k n) h1
  have hL := le_mid_mul (K := K) hg φ (leanHeightLimitLin_le_factor M k n) h5
  unfold dynOpsWsBound dynSwit
  dsimp only
  generalize dynMSO2Mid g K (k, numColors, φ.encode) = T at *
  generalize dynMSO2KBound M k = G at *
  generalize dynCap M k n = cap at *
  generalize leanHeightLimitLin M k n = hl at *
  generalize (witnessDTA (dynEllAut k) numColors φ).numStates = Q at *
  generalize treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 = σ at *
  generalize 2 ^ numColors = P at *
  generalize 3 ^ dynBagCap k = D at *
  generalize dynBagCap k = B at *
  generalize dynScl k = S at *
  generalize localColCount (dynEllAut k) = L at *
  generalize clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) = E at *
  generalize witEvalScrWords (dynEllAut k) = F at *
  generalize leanSmallClosureC k = c at *
  have hn : n ≤ T * (n + 1) := le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_left _ (by wr_omega))
  calc _ ≤ T * (n + 1) + T * (n + 1) * (T * T) + T * (n + 1) * T +
        T * (n + 1) * (T * (1 + T)) + 3 * T + T + T + T * (n + 1) +
        2 * T * (T * (n + 1) + 1) + T * (n + 1) + T + T + T * 2 * T * T + T + 256 := by
          gcongr <;> wr_omega
    _ ≤ 16 * (T * T * T * (n + 1)) + 16 * (T * T * (n + 1)) + 16 * (T * (n + 1)) +
        300 * (n + 1) := by
          have : T * T * T ≤ T * T * T * (n + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
          have : T ≤ T * (n + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
          wr_nlinarith
    _ ≤ T ^ 4 * (n + 1) := poly_le_pow_four hT

/-- For `T ≥ 64`, a size at most `T ^ 4 * (n + 1)` plus a few multiples of `T * (n + 1)` and
of `T` is at most `T ^ 5 * (n + 1)`. -/
theorem pow_four_add_le_pow_five {T n X : ℕ} (hT : 64 ≤ T)
    (hX : X ≤ T ^ 4 * (n + 1) + 8 * (T * (n + 1)) + 8 * T + 300) : X ≤ T ^ 5 * (n + 1) := by
  have h4 : T ≤ T ^ 4 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 4 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hN : T * (n + 1) ≤ T ^ 4 * (n + 1) := Nat.mul_le_mul_right _ h4
  have hT1 : T ≤ T * (n + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have h5 : 64 * (T ^ 4 * (n + 1)) ≤ T ^ 5 * (n + 1) := by
    rw [show T ^ 5 * (n + 1) = T * (T ^ 4 * (n + 1)) by ring]
    exact Nat.mul_le_mul_right _ hT
  generalize T ^ 4 * (n + 1) = W at *
  generalize T ^ 5 * (n + 1) = V at *
  generalize T * (n + 1) = U at *
  wr_omega

end MinorDecomp.Dyn
