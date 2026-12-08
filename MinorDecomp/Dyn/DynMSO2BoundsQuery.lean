module

public import MinorDecomp.Dyn.DynMSO2Params
public import MinorDecomp.Dyn.WramFormulaCompile
public import MinorDecomp.Mso.RuntimeBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Tower bounds on the witness automaton of a formula

Applies the runtime compiler tower bounds of `MinorDecomp/Mso/RuntimeBounds.lean` to the translated
MSO₂ query `φ.toMsoQuery` compiled by `compileWitnessDTA`. With
`x = dynFormulaBase ℓ numColors |φ.encode| A` and
`H = dynMSO2MidHeight numColors |φ.encode|`, we prove:

* `witnessDTA_numStates_le`: `(witnessDTA ℓ numColors φ).numStates ≤ tower2 H x`;
* `compileWitHeapNeed_le`, `compileWitWsNeed_le`, `compileWitTimeNeed_le`: the heap, word, and step
  needs of `compileWitnessDTA` are at most `tower2 H x`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open MinorDecomp.Mso

/-- The base of the towers for the formula: `ℓ`, the number of colors, the length `len` of the
code of the formula, and the constant `A` of filling and copying. -/
def dynFormulaBase (ℓ numColors len A : ℕ) : ℕ := ℓ + numColors + len + A + 64

private lemma pow_four_le_two_pow_dyn {n : ℕ} (hn : 16 ≤ n) : n ^ 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk4 : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
      have h16 : 16 ≤ k := hk
      have hsq : 16 * k ^ 2 ≤ k ^ 3 := by nlinarith
      nlinarith
    rw [Nat.pow_succ 2 k, Nat.mul_comm]
    exact le_trans hk4 (Nat.mul_le_mul_left 2 ih)

/-- The polynomial part of the bounds: the sizes below are at most `1000000 * Y * Y` for
`Y = 2 ^ dynFormulaBase …`, which is at most `tower2 2` of the base. -/
theorem dynFormulaBase_facts (ℓ numColors len A : ℕ) :
    let x := dynFormulaBase ℓ numColors len A
    1000000 ≤ 2 ^ x ∧ ℓ + 1 ≤ 2 ^ x ∧ numColors ≤ 2 ^ x ∧ len ≤ 2 ^ x ∧ A ≤ 2 ^ x ∧
      2 ^ numColors ≤ 2 ^ x ∧ 3 ^ (ℓ + 1) ≤ 2 ^ x * 2 ^ x ∧
      1000000 * (2 ^ x * 2 ^ x) ≤ tower2 2 x := by
  intro x
  have hx : x < 2 ^ x := Nat.lt_two_pow_self
  have hx64 : 64 ≤ x := by simp only [x, dynFormulaBase]; wr_omega
  have hℓ : ℓ + 1 ≤ x := by simp only [x, dynFormulaBase]; wr_omega
  have h3 : 3 ^ (ℓ + 1) ≤ 2 ^ x * 2 ^ x := by
    calc 3 ^ (ℓ + 1) ≤ 4 ^ (ℓ + 1) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (ℓ + 1)) := by rw [Nat.pow_mul]
      _ ≤ 2 ^ (2 * x) := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
      _ = 2 ^ x * 2 ^ x := by rw [two_mul, pow_add]
  have hY : 1000000 ≤ 2 ^ x :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hx64 : 2 ^ 64 ≤ 2 ^ x)
  have h4 : 1000000 * (2 ^ x * 2 ^ x) ≤ (2 ^ x) ^ 4 := by
    rw [show (2 ^ x) ^ 4 = 2 ^ x * 2 ^ x * (2 ^ x * 2 ^ x) by ring]
    exact Nat.mul_le_mul_right _ (le_trans hY (Nat.le_mul_self _))
  have hle : numColors ≤ x ∧ len ≤ x ∧ A ≤ x := by simp only [x, dynFormulaBase]; wr_omega
  refine ⟨hY, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    Nat.pow_le_pow_right (by norm_num) (by simp only [x, dynFormulaBase]; wr_omega), h3,
    le_trans h4 (pow_four_le_two_pow_dyn (by wr_omega))⟩

/-- `treeAlphabetSize ℓ (2 ^ numColors) 1` is at most `tower2 2 (dynFormulaBase …)`. -/
theorem treeAlphabetSize_le_formulaBase2 (ℓ numColors A : ℕ) (φ : MSO2Formula numColors) :
    treeAlphabetSize ℓ (2 ^ numColors) 1 ≤
      tower2 2 (dynFormulaBase ℓ numColors φ.encode.length A) := by
  obtain ⟨hY, hℓ, -, -, -, hP, h3, h1m⟩ :=
    dynFormulaBase_facts ℓ numColors φ.encode.length A
  have hlP : (ℓ + 1) * 2 ^ numColors ≤ 2 ^ dynFormulaBase ℓ numColors φ.encode.length A *
      2 ^ dynFormulaBase ℓ numColors φ.encode.length A := Nat.mul_le_mul hℓ hP
  have hll : (ℓ + 1) * (ℓ + 1) * 1 ≤ 2 ^ dynFormulaBase ℓ numColors φ.encode.length A *
      2 ^ dynFormulaBase ℓ numColors φ.encode.length A := by
    rw [Nat.mul_one]; exact Nat.mul_le_mul hℓ hℓ
  unfold treeAlphabetSize
  generalize 2 ^ dynFormulaBase ℓ numColors φ.encode.length A = Y at *
  have hYY : Y ≤ Y * Y := Nat.le_mul_self Y
  generalize 3 ^ (ℓ + 1) = T' at *
  generalize 2 ^ numColors = P at *
  wr_omega

/-- The `Mso` runtime compiler base `bagQueryBase ℓ φ.toMsoQuery.encode` is at most `tower2 2` of
`dynFormulaBase`. -/
theorem bagQueryBase_toMsoQuery_le (ℓ numColors A : ℕ) (φ : MSO2Formula numColors) :
    bagQueryBase ℓ φ.toMsoQuery.encode ≤
      tower2 2 (dynFormulaBase ℓ numColors φ.encode.length A) := by
  rw [bagQueryBase_formula]
  obtain ⟨hY, hℓ, -, hlen, -, hP, -, h1m⟩ :=
    dynFormulaBase_facts ℓ numColors φ.encode.length A
  have hq := toMsoQuery_encode_length_le φ
  have hq_eq : φ.toMsoQuery.encode.length = 6 + φ.toMsoQuery.encodeBody.length := by
    simp [Mso.Formula.encode]; wr_omega
  have hmul : φ.encode.length * (7 * 2 ^ numColors + 2) ≤
      2 ^ dynFormulaBase ℓ numColors φ.encode.length A *
        (9 * 2 ^ dynFormulaBase ℓ numColors φ.encode.length A) :=
    Nat.mul_le_mul hlen (by wr_omega)
  generalize 2 ^ dynFormulaBase ℓ numColors φ.encode.length A = Y at hY hℓ hlen hP h1m hmul ⊢
  have h9 : Y * (9 * Y) = 9 * (Y * Y) := by ring
  have hYY : Y ≤ Y * Y := Nat.le_mul_self Y
  have hq' : φ.toMsoQuery.encodeBody.length ≤ 26 + φ.encode.length * (7 * 2 ^ numColors + 2) := by wr_omega
  wr_omega

private lemma runtimeQueryH_toMsoQuery_le {numColors : ℕ} (φ : MSO2Formula numColors) :
    runtimeQueryH φ.toMsoQuery + 16 ≤ dynMSO2MidHeight numColors φ.encode.length := by
  have hq := toMsoQuery_encode_length_le φ
  have hq_eq : φ.toMsoQuery.encode.length = 6 + φ.toMsoQuery.encodeBody.length := by
    simp [Mso.Formula.encode]; wr_omega
  unfold runtimeQueryH dynMSO2MidHeight
  wr_omega

private lemma tower2_compose (a b x : ℕ) : tower2 a (tower2 b x) = tower2 (a + b) x := by
  induction a with
  | zero => simp [tower2]
  | succ a ih => simp [tower2, Nat.succ_add, ih]

private lemma tower2_toMsoQuery_le (ℓ numColors A k : ℕ) (φ : MSO2Formula numColors) :
    tower2 (runtimeQueryH φ.toMsoQuery + k) (bagQueryBase ℓ φ.toMsoQuery.encode) ≤
      tower2 (runtimeQueryH φ.toMsoQuery + k + 2)
        (dynFormulaBase ℓ numColors φ.encode.length A) := by
  have h1 := tower2_mono_right (h := runtimeQueryH φ.toMsoQuery + k)
    (bagQueryBase_toMsoQuery_le ℓ numColors A φ)
  rwa [tower2_compose] at h1

/-- **The states of the witness automaton**, bounded by `tower2 (dynMSO2MidHeight …)`. -/
theorem witnessDTA_numStates_le (ℓ numColors A : ℕ) (φ : MSO2Formula numColors) :
    (witnessDTA ℓ numColors φ).numStates ≤
      tower2 (dynMSO2MidHeight numColors φ.encode.length)
        (dynFormulaBase ℓ numColors φ.encode.length A) := by
  have hQ : (witnessDTA ℓ numColors φ).numStates ≤ runtimeMaxQ ℓ φ.toMsoQuery :=
    queryDTA_numStates_le_runtimeMaxQ ℓ φ.toMsoQuery
  have h1 := tower2_toMsoQuery_le ℓ numColors A 0 φ
  have h2 := runtimeQueryH_toMsoQuery_le φ
  exact le_trans hQ (le_trans (by simpa [runtimeMaxQ] using h1) (tower2_mono_left (by wr_omega)))

private lemma dtaTableWords_witness_le (ℓ numColors A : ℕ) (φ : MSO2Formula numColors) :
    dtaTableWords (treeAlphabetSize ℓ (2 ^ numColors) 1) 1 (witnessDTA ℓ numColors φ).numStates ≤
      tower2 (runtimeQueryH φ.toMsoQuery + 4) (dynFormulaBase ℓ numColors φ.encode.length A) := by
  let ψ := φ.toMsoQuery
  let b := bagQueryBase ℓ ψ.encode
  let h := runtimeQueryH ψ
  let M := runtimeMaxQ ℓ ψ
  have hb22 : 22 ≤ b := bagQueryBase_ge_22 ℓ ψ
  have hQ : (witnessDTA ℓ numColors φ).numStates ≤ M := queryDTA_numStates_le_runtimeMaxQ ℓ ψ
  have hσ : treeAlphabetSize ℓ (2 ^ numColors) 1 ≤ M := treeAlphabetSize_le_maxQ ℓ ψ
  have hM10 : 10 ≤ M := le_trans (by wr_omega) (le_tower2 h b)
  have htab : dtaTableWords (treeAlphabetSize ℓ (2 ^ numColors) 1) 1
      (witnessDTA ℓ numColors φ).numStates ≤ M ^ 4 := by
    unfold dtaTableWords
    have hmul : treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 *
        (witnessDTA ℓ numColors φ).numStates * (witnessDTA ℓ numColors φ).numStates ≤
        M * 2 * M * M := by
      have h1 : treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 ≤ M * 2 := Nat.mul_le_mul_right 2 hσ
      have h2 := Nat.mul_le_mul h1 hQ
      exact Nat.mul_le_mul h2 hQ
    have h4 : M + M * 2 * M * M ≤ M ^ 4 := by
      have e1 : M * 2 * M * M = 2 * (M * M * M) := by ring
      have e2 : M ^ 4 = M * (M * M * M) := by ring
      have h3 : M ≤ M * M * M := le_trans (Nat.le_mul_self M) (Nat.le_mul_of_pos_right _ (by wr_omega))
      have h3m : 3 * (M * M * M) ≤ M * (M * M * M) := Nat.mul_le_mul_right _ (by wr_omega)
      wr_omega
    exact le_trans (Nat.add_le_add hQ hmul) h4
  have hM4 : M ^ 4 ≤ tower2 (h + 1) b := tower2_pow4_le_succ (by wr_omega)
  have ht := tower2_toMsoQuery_le ℓ numColors A 1 φ
  exact le_trans (le_trans htab hM4) (le_trans ht (tower2_mono_left (by wr_omega)))

/-- **The heap need of the compiler**, bounded by `tower2 (dynMSO2MidHeight …)`. -/
theorem compileWitHeapNeed_le (ℓ numColors A : ℕ) (φ : MSO2Formula numColors) :
    compileWitHeapNeed ℓ numColors φ ≤
      tower2 (dynMSO2MidHeight numColors φ.encode.length)
        (dynFormulaBase ℓ numColors φ.encode.length A) := by
  obtain ⟨hY, -, -, hlen, -, hP, -, h1m⟩ := dynFormulaBase_facts ℓ numColors φ.encode.length A
  set x := dynFormulaBase ℓ numColors φ.encode.length A
  let h := runtimeQueryH φ.toMsoQuery
  have hx64 : 64 ≤ x := by simp only [x, dynFormulaBase]; wr_omega
  have hcm : runtimeCompileMem ℓ φ.toMsoQuery ≤ tower2 (h + 6) x :=
    le_trans (runtimeCompileMem_le_tower2_h4 ℓ φ.toMsoQuery)
      (tower2_toMsoQuery_le ℓ numColors A 4 φ)
  have htab : dtaTableWords (treeAlphabetSize ℓ (2 ^ numColors) 1) 1
      (witnessDTA ℓ numColors φ).numStates ≤ tower2 (h + 6) x :=
    le_trans (dtaTableWords_witness_le ℓ numColors A φ) (tower2_mono_left (by wr_omega))
  have hemit : compileWitEmitWords numColors φ.encode.length + 1 ≤ tower2 2 x := by
    unfold compileWitEmitWords
    have hm : φ.encode.length * (7 * 2 ^ numColors + 2) ≤ 2 ^ x * (9 * 2 ^ x) :=
      Nat.mul_le_mul hlen (by omega)
    generalize 2 ^ x = Y at hY hlen hP h1m hm ⊢
    have h9 : Y * (9 * Y) = 9 * (Y * Y) := by ring
    have hYY : Y ≤ Y * Y := Nat.le_mul_self Y
    omega
  have hemit6 : compileWitEmitWords numColors φ.encode.length + 1 ≤ tower2 (h + 6) x :=
    le_trans hemit (tower2_mono_left (by wr_omega))
  have hsum : compileWitHeapNeed ℓ numColors φ ≤ 2 * (2 * tower2 (h + 6) x) := by
    unfold compileWitHeapNeed; omega
  have hs1 : 2 * tower2 (h + 6) x ≤ tower2 (h + 7) x := tower2_two_mul_le_succ (by wr_omega)
  have hs2 : 2 * tower2 (h + 7) x ≤ tower2 (h + 8) x := tower2_two_mul_le_succ (by wr_omega)
  have hmh := runtimeQueryH_toMsoQuery_le φ
  exact le_trans hsum (le_trans (Nat.mul_le_mul_left 2 hs1) (le_trans hs2 (tower2_mono_left (by wr_omega))))

/-- **The word need of the compiler**, bounded by `tower2 (dynMSO2MidHeight …)`. -/
theorem compileWitWsNeed_le (ℓ numColors A : ℕ) (φ : MSO2Formula numColors) :
    compileWitWsNeed ℓ numColors φ ≤
      tower2 (dynMSO2MidHeight numColors φ.encode.length)
        (dynFormulaBase ℓ numColors φ.encode.length A) := by
  obtain ⟨hY, hℓ, hnc, hlen, -, hP, h3, h1m⟩ := dynFormulaBase_facts ℓ numColors φ.encode.length A
  set x := dynFormulaBase ℓ numColors φ.encode.length A
  have hlP : (ℓ + 1) * 2 ^ numColors ≤ 2 ^ x * 2 ^ x := Nat.mul_le_mul hℓ hP
  have hll : (ℓ + 1) * (ℓ + 1) * 1 ≤ 2 ^ x * 2 ^ x := by
    rw [Nat.mul_one]; exact Nat.mul_le_mul hℓ hℓ
  have h2 : compileWitWsNeed ℓ numColors φ ≤ tower2 2 x := by
    unfold compileWitWsNeed treeAlphabetSize
    generalize 2 ^ x = Y at hY hℓ hnc hlen hP h3 h1m hlP hll ⊢
    have hYY : Y ≤ Y * Y := Nat.le_mul_self Y
    omega
  exact le_trans h2 (tower2_mono_left (by unfold dynMSO2MidHeight; wr_omega))

/-- **The time need of the compiler**, bounded by `tower2 (dynMSO2MidHeight …)` when copying `x`
words takes at most `A * (x + 1)` steps. -/
theorem compileWitTimeNeed_le {Tfill Tcopy : ℕ → ℕ} {A : ℕ}
    (_hfill : ∀ x, Tfill x ≤ A * (x + 1)) (hcopy : ∀ x, Tcopy x ≤ A * (x + 1))
    (ℓ numColors : ℕ) (φ : MSO2Formula numColors) :
    compileWitTimeNeed Tfill Tcopy ℓ numColors φ ≤
      tower2 (dynMSO2MidHeight numColors φ.encode.length)
        (dynFormulaBase ℓ numColors φ.encode.length A) := by
  obtain ⟨hY, -, hnc, hlen, hA, hP, -, h1m⟩ := dynFormulaBase_facts ℓ numColors φ.encode.length A
  set x := dynFormulaBase ℓ numColors φ.encode.length A
  let h := runtimeQueryH φ.toMsoQuery
  have hx64 : 64 ≤ x := by simp only [x, dynFormulaBase]; wr_omega
  have hcomp : runtimeCompileCost ℓ φ.toMsoQuery ≤ tower2 (h + 8) x :=
    le_trans (runtimeCompileCost_le_tower2_h6 ℓ φ.toMsoQuery)
      (tower2_toMsoQuery_le ℓ numColors A 6 φ)
  have hemit : (40 * numColors + 30) + (emitMsoCost numColors 2 φ + 400) + 300 ≤ tower2 2 x := by
    have he : emitMsoCost numColors 2 φ ≤ 2 ^ x * (1000 * 2 ^ x) :=
      le_trans (emitMsoCost_le numColors φ 2) (Nat.mul_le_mul hlen (by omega))
    refine le_trans ?_ h1m
    generalize 2 ^ x = Y at hY hnc he ⊢
    have h1k : Y * (1000 * Y) = 1000 * (Y * Y) := by ring
    have hYY : Y ≤ Y * Y := Nat.le_mul_self Y
    generalize emitMsoCost numColors 2 φ = E at he ⊢
    linarith [hY, hnc, he, h1k, hYY]
  have hemit8 : (40 * numColors + 30) + (emitMsoCost numColors 2 φ + 400) + 300 ≤ tower2 (h + 8) x :=
    le_trans hemit (tower2_mono_left (by wr_omega))
  have htab4 : dtaTableWords (treeAlphabetSize ℓ (2 ^ numColors) 1) 1
      (witnessDTA ℓ numColors φ).numStates ≤ tower2 (h + 4) x :=
    dtaTableWords_witness_le ℓ numColors A φ
  have hA4 : A ≤ tower2 (h + 4) x := le_trans (by simp only [x, dynFormulaBase]; wr_omega) (le_tower2 (h + 4) x)
  have htab_cp : Tcopy (witnessDTA ℓ numColors φ).numStates +
      Tcopy (treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 *
        (witnessDTA ℓ numColors φ).numStates * (witnessDTA ℓ numColors φ).numStates) ≤
      tower2 (h + 8) x := by
    have hc1 := hcopy (witnessDTA ℓ numColors φ).numStates
    have hc2 := hcopy (treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 *
      (witnessDTA ℓ numColors φ).numStates * (witnessDTA ℓ numColors φ).numStates)
    have hsum_t : (witnessDTA ℓ numColors φ).numStates + 1 +
        (treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 *
          (witnessDTA ℓ numColors φ).numStates * (witnessDTA ℓ numColors φ).numStates + 1) ≤
        2 * tower2 (h + 4) x := by
      unfold dtaTableWords at htab4
      have h10 : 10 ≤ tower2 (h + 4) x := le_trans (by wr_omega) (le_tower2 (h + 4) x)
      generalize (witnessDTA ℓ numColors φ).numStates = Q at htab4 ⊢
      generalize treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 * Q * Q = D at htab4 ⊢
      omega
    have hle_mul : Tcopy (witnessDTA ℓ numColors φ).numStates +
        Tcopy (treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 *
          (witnessDTA ℓ numColors φ).numStates * (witnessDTA ℓ numColors φ).numStates) ≤
        A * (2 * tower2 (h + 4) x) := by
      have e : A * ((witnessDTA ℓ numColors φ).numStates + 1) +
          A * (treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 *
            (witnessDTA ℓ numColors φ).numStates * (witnessDTA ℓ numColors φ).numStates + 1) =
          A * ((witnessDTA ℓ numColors φ).numStates + 1 +
            (treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 *
              (witnessDTA ℓ numColors φ).numStates * (witnessDTA ℓ numColors φ).numStates + 1)) := by ring
      have := Nat.mul_le_mul_left A hsum_t
      omega
    have h2 : 2 * tower2 (h + 4) x ≤ tower2 (h + 5) x := tower2_two_mul_le_succ (by wr_omega)
    have hA5 : A ≤ tower2 (h + 5) x := le_trans hA4 (tower2_le_succ (h + 4) x)
    have hsq : A * (2 * tower2 (h + 4) x) ≤ tower2 (h + 6) x :=
      le_trans (Nat.mul_le_mul hA5 h2) (tower2_sq_le_succ (by wr_omega))
    exact le_trans hle_mul (le_trans hsq (tower2_mono_left (by wr_omega)))
  have hsum : compileWitTimeNeed Tfill Tcopy ℓ numColors φ ≤ 2 * (2 * tower2 (h + 8) x) := by
    unfold compileWitTimeNeed; dsimp only; omega
  have hs1 : 2 * tower2 (h + 8) x ≤ tower2 (h + 9) x := tower2_two_mul_le_succ (by wr_omega)
  have hs2 : 2 * tower2 (h + 9) x ≤ tower2 (h + 10) x := tower2_two_mul_le_succ (by wr_omega)
  have hmh := runtimeQueryH_toMsoQuery_le φ
  exact le_trans hsum (le_trans (Nat.mul_le_mul_left 2 hs1) (le_trans hs2 (tower2_mono_left (by wr_omega))))

end MinorDecomp.Dyn
