module

public import MinorDecomp.Dyn.RefinePotential
public import MinorDecomp.Dyn.SmallClosure
public import MinorDecomp.Dyn.Interface

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MinorDecomp.Wram.FastArithHook

/-!
# Height Improvement (`[Dyn2023, §6]`)

This file formalizes the following parts of **Section 6 (Height improvement)** of
Korhonen–Majewski–Nadara–Pilipczuk–Sokołowski (`[Dyn2023]`, `arXiv:2304.01744v1`):

1. **Lemma 6.2 (`lem:wojtek-wallofmath`):**
   Given integers `2 ≤ c < N`, constructs decreasing positive integer sequences
   `h_1 > … > h_a` and `n_1 > … > n_a` with `h_i = c^(a + 2 - i)` and
   `n_i = c^((a - i + 1)(a - i + 2)/2)` satisfying `n_1 ≥ N`, `h_a > n_a > 1`,
   `n_i = n_{i+1} * h_{i+1} ≥ c * h_{i+1} = h_i` for `1 ≤ i < a`, and the real-valued bound
   `(h_1 : ℝ) ≤ 2 ^ (8 * √(log₂ N * log₂ c))`.
2. **Subtree prefixes:** `IsSubtreePrefix T r W` says that `W` is a
   prefix of the subtree of `r`. At the root such a set is a nonempty prefix of `T`
   (`isPrefix_of_isSubtreePrefix_root`).
3. **Potential and size:** the number of nodes of a decomposition is at most its potential
   (`card_le_tdPotential`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Section 1: Parameter Sequences (`[Dyn2023, Lemma 6.2]`, `lem:wojtek-wallofmath`) -/

section ParameterSequences

/-- Triangular number `m * (m + 1) / 2`. -/
def triNum (m : ℕ) : ℕ := m * (m + 1) / 2

lemma triNum_succ (m : ℕ) : triNum (m + 1) = triNum m + (m + 1) := by
  unfold triNum
  have h : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

lemma two_mul_triNum (m : ℕ) : 2 * triNum m = m * (m + 1) := by
  unfold triNum
  have heven : 2 ∣ m * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r + 1), by ring⟩
    · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
  exact Nat.mul_div_cancel' heven

lemma triNum_ge (m : ℕ) : m ≤ triNum m := by
  have := two_mul_triNum m
  have : 2 * m ≤ m * (m + 1) := by
    cases m with
    | zero => simp
    | succ m' =>
      have : 2 ≤ m' + 2 := by omega
      calc 2 * (m' + 1) = (m' + 1) * 2 := Nat.mul_comm _ _
        _ ≤ (m' + 1) * (m' + 2) := Nat.mul_le_mul_left _ this
  omega

/-- Bounded search for the smallest `a ≥ 1` with `c ^ triNum a ≥ N` (computable). -/
def findMinTriAux (c N a : ℕ) : ℕ → ℕ
  | 0 => a
  | fuel + 1 =>
    if N ≤ c ^ triNum a then a
    else findMinTriAux c N (a + 1) fuel

/-- Smallest positive integer `a ≥ 1` such that `c ^ (a * (a + 1) / 2) ≥ N` (for `c ≥ 2`). -/
def heightSeqLen (c N : ℕ) : ℕ :=
  findMinTriAux c N 1 N

private lemma findMinTriAux_spec (c N a fuel : ℕ)
    (hbelow : ∀ j, 1 ≤ j → j < a → c ^ triNum j < N)
    (hreach : N ≤ c ^ triNum (a + fuel)) :
    let r := findMinTriAux c N a fuel
    a ≤ r ∧ N ≤ c ^ triNum r ∧ (∀ j, 1 ≤ j → j < r → c ^ triNum j < N) := by
  induction fuel generalizing a with
  | zero =>
    dsimp only [findMinTriAux]
    rw [Nat.add_zero] at hreach
    exact ⟨le_rfl, hreach, hbelow⟩
  | succ fuel ih =>
    dsimp only [findMinTriAux]
    split_ifs with hle
    · exact ⟨le_rfl, hle, hbelow⟩
    · have hlt : c ^ triNum a < N := Nat.lt_of_not_ge hle
      have hbelow' : ∀ j, 1 ≤ j → j < a + 1 → c ^ triNum j < N := by
        intro j hj1 hjlt
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjlt) with hlt' | rfl
        · exact hbelow j hj1 hlt'
        · exact hlt
      have hreach' : N ≤ c ^ triNum (a + 1 + fuel) := by
        rw [show a + 1 + fuel = a + (fuel + 1) by omega]; exact hreach
      obtain ⟨h1, h2, h3⟩ := ih (a + 1) hbelow' hreach'
      exact ⟨by omega, h2, h3⟩

lemma heightSeqLen_spec {c N : ℕ} (hc : 2 ≤ c) :
    let a := heightSeqLen c N
    1 ≤ a ∧ N ≤ c ^ triNum a ∧ (∀ j, 1 ≤ j → j < a → c ^ triNum j < N) := by
  have hreach : N ≤ c ^ triNum (1 + N) := by
    have h1 : N ≤ 1 + N := by omega
    have h2 : 1 + N ≤ triNum (1 + N) := triNum_ge (1 + N)
    have h3 : triNum (1 + N) ≤ 2 ^ triNum (1 + N) := le_of_lt (Nat.lt_two_pow_self)
    have h4 : 2 ^ triNum (1 + N) ≤ c ^ triNum (1 + N) := Nat.pow_le_pow_left hc _
    omega
  exact findMinTriAux_spec c N 1 N (fun _ h1 h2 => by omega) hreach

/-- Sequence `h_i := c ^ (a + 2 - i)` for `1 ≤ i ≤ a` (`[Dyn2023, Lemma 6.2]`). -/
def seqH (c a i : ℕ) : ℕ := c ^ (a + 2 - i)

/-- Sequence `n_i := c ^ ((a - i + 1) * (a - i + 2) / 2)` for `1 ≤ i ≤ a` (`[Dyn2023, Lemma 6.2]`). -/
def seqN (c a i : ℕ) : ℕ := c ^ triNum (a - i + 1)

/-- **Lemma 6.2 (`[Dyn2023, §6]`, `lem:wojtek-wallofmath`):**
For integers `2 ≤ c < N`, setting `a := heightSeqLen c N`, `h_i := seqH c a i`, and
`n_i := seqN c a i`, the sequences satisfy all properties of Lemma 6.2 together with the
explicit real bound `(h_1 : ℝ) ≤ 2 ^ (8 * √(log₂ N * log₂ c))`. -/
theorem lemma_6_2 {c N : ℕ} (hc : 2 ≤ c) (hcN : c < N) :
    let a := heightSeqLen c N
    let h := seqH c a
    let n := seqN c a
    2 ≤ a ∧
    (∀ i, 1 ≤ i → i < a → h (i + 1) < h i) ∧
    (∀ i, 1 ≤ i → i < a → n (i + 1) < n i) ∧
    N ≤ n 1 ∧
    (1 < n a ∧ n a < h a) ∧
    (∀ i, 1 ≤ i → i < a → n i = n (i + 1) * h (i + 1) ∧ c * h (i + 1) = h i ∧ h i ≤ n i) ∧
    (h 1 : ℝ) ≤ (2 : ℝ) ^ (8 * Real.sqrt (Real.logb 2 (N : ℝ) * Real.logb 2 (c : ℝ))) := by
  intro a h n
  obtain ⟨ha1, hN_le, hmin⟩ := heightSeqLen_spec (c := c) (N := N) hc
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha_eq : heightSeqLen c N = 1 := by dsimp only [a] at hlt; omega
    rw [ha_eq] at hN_le
    simp only [triNum] at hN_le
    norm_num at hN_le
    omega
  have hn1 : N ≤ n 1 := by
    dsimp only [n, seqN]
    have : a - 1 + 1 = a := by omega
    rw [this]; exact hN_le
  have hrel : ∀ i, 1 ≤ i → i < a → n i = n (i + 1) * h (i + 1) ∧ c * h (i + 1) = h i ∧ h i ≤ n i := by
    intro i hi1 hia
    dsimp only [n, h, seqN, seqH]
    have htri : triNum (a - i + 1) = triNum (a - (i + 1) + 1) + (a + 2 - (i + 1)) := by
      have h1 : a - i + 1 = (a - (i + 1) + 1) + 1 := by omega
      have h2 : a + 2 - (i + 1) = (a - (i + 1) + 1) + 1 := by omega
      rw [h1, h2, triNum_succ]
    have hmul : c ^ triNum (a - i + 1) = c ^ triNum (a - (i + 1) + 1) * c ^ (a + 2 - (i + 1)) := by
      rw [htri, Nat.pow_add]
    have hstep : c * c ^ (a + 2 - (i + 1)) = c ^ (a + 2 - i) := by
      rw [show a + 2 - i = (a + 2 - (i + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hn_ge_c : c ≤ c ^ triNum (a - (i + 1) + 1) := by
      have hpos : 1 ≤ triNum (a - (i + 1) + 1) := le_trans (by omega) (triNum_ge _)
      calc c = c ^ 1 := (Nat.pow_one c).symm
        _ ≤ c ^ triNum (a - (i + 1) + 1) := Nat.pow_le_pow_right (by omega) hpos
    have hle : c ^ (a + 2 - i) ≤ c ^ triNum (a - i + 1) := by
      rw [hmul, ← hstep]
      exact Nat.mul_le_mul_right _ hn_ge_c
    exact ⟨hmul, hstep, hle⟩
  have hh_dec : ∀ i, 1 ≤ i → i < a → h (i + 1) < h i := by
    intro i hi1 hia
    have hstep := (hrel i hi1 hia).2.1
    have hpos : 1 ≤ h (i + 1) := Nat.one_le_pow _ _ (by omega)
    have : 2 * h (i + 1) ≤ c * h (i + 1) := Nat.mul_le_mul_right _ hc
    omega
  have hn_dec : ∀ i, 1 ≤ i → i < a → n (i + 1) < n i := by
    intro i hi1 hia
    have hmul := (hrel i hi1 hia).1
    have hpos : 1 ≤ n (i + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ≤ h (i + 1) := by
      dsimp only [h, seqH]
      have : 1 ≤ a + 2 - (i + 1) := by omega
      calc 2 ≤ c := hc
        _ = c ^ 1 := (Nat.pow_one c).symm
        _ ≤ c ^ (a + 2 - (i + 1)) := Nat.pow_le_pow_right (by omega) this
    have : n (i + 1) * 2 ≤ n (i + 1) * h (i + 1) := Nat.mul_le_mul_left _ h2
    omega
  have hna : 1 < n a ∧ n a < h a := by
    dsimp only [n, h, seqN, seqH]
    have h1 : a - a + 1 = 1 := by omega
    have h2 : a + 2 - a = 2 := by omega
    rw [h1, h2]
    have ht1 : triNum 1 = 1 := rfl
    rw [ht1, Nat.pow_one, Nat.pow_two]
    have : 2 * c ≤ c * c := Nat.mul_le_mul_right c hc
    omega
  -- Real-valued bound `(h 1 : ℝ) ≤ 2 ^ (8 * √(log₂ N * log₂ c))`.
  have hreal : (h 1 : ℝ) ≤ (2 : ℝ) ^ (8 * Real.sqrt (Real.logb 2 (N : ℝ) * Real.logb 2 (c : ℝ))) := by
    have hc_real : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hN_real : (2 : ℝ) < (N : ℝ) := by
      have : (2 : ℕ) < N := by omega
      exact_mod_cast this
    have hlogc_ge1 : (1 : ℝ) ≤ Real.logb 2 (c : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hc_real
    have hlogc_pos : (0 : ℝ) < Real.logb 2 (c : ℝ) := by linarith
    have hlogN_pos : (0 : ℝ) < Real.logb 2 (N : ℝ) := by
      have h1 : (1 : ℝ) < (N : ℝ) := by linarith
      exact Real.logb_pos (by norm_num) h1
    -- `c ^ triNum (a - 1) < N ≤ c ^ triNum a`.
    have hlt_prev : c ^ triNum (a - 1) < N := hmin (a - 1) (by omega) (by omega)
    have hlt_prev_R : ((c : ℝ) ^ triNum (a - 1)) < (N : ℝ) := by exact_mod_cast hlt_prev
    have hle_curr_R : (N : ℝ) ≤ (c : ℝ) ^ triNum a := by exact_mod_cast hN_le
    have hlog_lt : (triNum (a - 1) : ℝ) * Real.logb 2 (c : ℝ) < Real.logb 2 (N : ℝ) := by
      have hpos_pow : (0 : ℝ) < (c : ℝ) ^ triNum (a - 1) := by positivity
      have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos_pow hlt_prev_R
      rwa [Real.logb_pow] at this
    have hlog_le : Real.logb 2 (N : ℝ) ≤ (triNum a : ℝ) * Real.logb 2 (c : ℝ) := by
      have hposN : (0 : ℝ) < (N : ℝ) := by linarith
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hposN hle_curr_R
      rwa [Real.logb_pow] at this
    have ha_sq_le : a * a ≤ 4 * triNum (a - 1) := by
      have h2t := two_mul_triNum (a - 1)
      have : a - 1 + 1 = a := by omega
      rw [this] at h2t
      have hle : a ≤ 2 * (a - 1) := by omega
      have hmul : a * a ≤ (2 * (a - 1)) * a := Nat.mul_le_mul_right a hle
      have h4 : (2 * (a - 1)) * a = 4 * triNum (a - 1) := by
        rw [Nat.mul_assoc, ← h2t]; ring
      omega
    have ha_sq_R : ((a : ℝ) * Real.logb 2 (c : ℝ)) ^ 2 ≤
        (2 * Real.sqrt (Real.logb 2 (N : ℝ) * Real.logb 2 (c : ℝ))) ^ 2 := by
      have h1 : ((a : ℝ) ^ 2) ≤ 4 * (triNum (a - 1) : ℝ) := by
        have : (a * a : ℕ) ≤ 4 * triNum (a - 1) := ha_sq_le
        have hR : ((a * a : ℕ) : ℝ) ≤ ((4 * triNum (a - 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hR; nlinarith
      have hsq : (Real.sqrt (Real.logb 2 (N : ℝ) * Real.logb 2 (c : ℝ))) ^ 2 =
          Real.logb 2 (N : ℝ) * Real.logb 2 (c : ℝ) :=
        Real.sq_sqrt (by positivity)
      have h2 : (4 * (triNum (a - 1) : ℝ)) * (Real.logb 2 (c : ℝ)) ^ 2 ≤
          4 * (Real.logb 2 (N : ℝ) * Real.logb 2 (c : ℝ)) := by nlinarith
      calc ((a : ℝ) * Real.logb 2 (c : ℝ)) ^ 2
          = (a : ℝ) ^ 2 * (Real.logb 2 (c : ℝ)) ^ 2 := by ring
        _ ≤ (4 * (triNum (a - 1) : ℝ)) * (Real.logb 2 (c : ℝ)) ^ 2 := by nlinarith [sq_nonneg (Real.logb 2 (c : ℝ))]
        _ ≤ 4 * (Real.logb 2 (N : ℝ) * Real.logb 2 (c : ℝ)) := h2
        _ = (2 * Real.sqrt (Real.logb 2 (N : ℝ) * Real.logb 2 (c : ℝ))) ^ 2 := by rw [mul_pow, hsq]; ring
    have ha_log_le : (a : ℝ) * Real.logb 2 (c : ℝ) ≤
        2 * Real.sqrt (Real.logb 2 (N : ℝ) * Real.logb 2 (c : ℝ)) := by
      nlinarith [Real.sqrt_nonneg (Real.logb 2 (N : ℝ) * Real.logb 2 (c : ℝ))]
    -- Finally `h 1 = c ^ (a + 1) ≤ c ^ (2 * a) = 2 ^ (2 * a * log₂ c) ≤ 2 ^ (8 * √(log₂ N * log₂ c))`.
    have hh1_le : h 1 ≤ c ^ (2 * a) := by
      dsimp only [h, seqH]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hh1_R : (h 1 : ℝ) ≤ (c : ℝ) ^ (2 * a) := by exact_mod_cast hh1_le
    have hpow_eq : (c : ℝ) ^ (2 * a) = (2 : ℝ) ^ ((2 * (a : ℝ)) * Real.logb 2 (c : ℝ)) := by
      rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 * (a : ℝ)),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    calc (h 1 : ℝ)
        ≤ (c : ℝ) ^ (2 * a) := hh1_R
      _ = (2 : ℝ) ^ ((2 * (a : ℝ)) * Real.logb 2 (c : ℝ)) := hpow_eq
      _ ≤ (2 : ℝ) ^ (8 * Real.sqrt (Real.logb 2 (N : ℝ) * Real.logb 2 (c : ℝ))) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hnn : 0 ≤ Real.sqrt (Real.logb 2 (N : ℝ) * Real.logb 2 (c : ℝ)) := Real.sqrt_nonneg _
          linarith
  exact ⟨ha2, hh_dec, hn_dec, hn1, hna, hrel, hreal⟩

end ParameterSequences

/-! ## Section 2: Subtree prefixes -/

section GetUnbalanced

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Prefix closure of a set `W ⊆ T.subtree r` relative to `r`: every node `v ∈ W \ {r}` has its
parent in `W`. -/
def IsSubtreePrefix (T : RootedTree V) (r : V) (W : Finset V) : Prop :=
  r ∈ W ∧ W ⊆ T.subtree r ∧ ∀ v ∈ W, v ≠ r → ∀ p, T.parent v = some p → p ∈ W

lemma isPrefix_of_isSubtreePrefix_root (T : RootedTree V) {W : Finset V}
    (h : IsSubtreePrefix T T.root W) : T.IsPrefix W ∧ W.Nonempty := by
  refine ⟨fun v hv p hp => ?_, ⟨T.root, h.1⟩⟩
  have hne : v ≠ T.root := fun heq => by rw [heq, T.parent_root] at hp; cases hp
  exact h.2.2 v hv hne p hp

end GetUnbalanced

/-! ## Section 3: The potential bounds the number of nodes -/

section HeightImprovementMain

lemma card_le_tdPotential {V : Type*} [Fintype V] [DecidableEq V]
    (ℓ : ℕ) (D : RootedTD V) : Fintype.card V ≤ tdPotential ℓ D := by
  unfold tdPotential setPotential nodePotential
  calc Fintype.card V = ∑ _t : V, 1 := by simp
    _ ≤ ∑ t : V, gFun ℓ (D.bag t).card * D.tree.height t :=
        Finset.sum_le_sum fun t _ => Nat.mul_pos (gFun_pos ℓ _) (D.tree.one_le_height t)

namespace HeightImproveRun

end HeightImproveRun

end HeightImprovementMain

end MinorDecomp.Dyn
