module

public import MinorDecomp.Drivers.SplitMain
public import MinorDecomp.Drivers.SplitFits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Almost-linear time bound for Lemma 5.1 (`SplitAlmostLinear`)

Proves `almostLinear_splitMainBudget`: `splitMainBudget P` is `AlmostLinear` whenever the imported
module contracts supply computable `σ, Q, C_lean` and almost-linear `T_rm, T_s, T_sb`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## 1. Elementary `AlmostLinear` closure lemmas -/

private theorem natLog_add_one_le_rpow_split (n m : ℕ) (hm : 0 < m) :
    ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) * ((n : ℝ) + 2) ^ (1 / (m : ℝ)) := by
  let q := Nat.log 2 (n + 2) / m
  have hmul_le : m * q ≤ Nat.log 2 (n + 2) := Nat.mul_div_le (Nat.log 2 (n + 2)) m
  have hpow_nat : (2 ^ q) ^ m ≤ n + 2 := by
    rw [← Nat.pow_mul, Nat.mul_comm q m]
    exact (Nat.pow_le_pow_right (by decide) hmul_le).trans (Nat.pow_log_le_self 2 (by wr_omega))
  have hpow_real : ((2 ^ q : ℕ) : ℝ) ^ (m : ℝ) ≤ (n : ℝ) + 2 := by
    rw [Real.rpow_natCast]
    exact_mod_cast hpow_nat
  have h2q_le : ((2 ^ q : ℕ) : ℝ) ≤ ((n : ℝ) + 2) ^ (1 / (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h1 := Real.rpow_le_rpow (by positivity) hpow_real (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h1
    exact h1
  have hlog_lt : Nat.log 2 (n + 2) < m * (q + 1) := by
    have := Nat.lt_mul_div_succ (Nat.log 2 (n + 2)) hm
    rwa [Nat.mul_add, Nat.mul_one] at this
  have hq_le_2q : q + 1 ≤ 2 * (2 ^ q) := by
    have h1 : q < 2 ^ q := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    wr_omega
  have hnat : Nat.log 2 (n + 2) + 1 ≤ 2 * m * 2 ^ q := by
    have : m * (q + 1) ≤ m * (2 * 2 ^ q) := Nat.mul_le_mul_left m hq_le_2q
    have : m * (2 * 2 ^ q) = 2 * m * 2 ^ q := by ring
    wr_omega
  calc ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ)
      ≤ ((2 * m * 2 ^ q : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    _ = 2 * (m : ℝ) * ((2 ^ q : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 2 * (m : ℝ) * ((n : ℝ) + 2) ^ (1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left h2q_le (by positivity)

/-- `Nat.clog 2 N ≤ Nat.log 2 (N + 1) + 1` for every `N`. -/
theorem natClog_le_natLog_add_one (N : ℕ) : Nat.clog 2 N ≤ Nat.log 2 (N + 1) + 1 := by
  by_cases h0 : N = 0
  · subst h0; simp
  · have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self one_lt_two N
    have h1 : Nat.clog 2 N ≤ Nat.log 2 N + 1 :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.le_of_lt hlt)
    have h2 : Nat.log 2 N ≤ Nat.log 2 (N + 1) := Nat.log_mono_right (by wr_omega)
    wr_omega

/-- Multiplying an almost-linear bound by `Nat.log 2 (N + 1) + 1` preserves `AlmostLinear`. -/
theorem almostLinear_mul_log {α : Type*} [Primcodable α] {T : α → ℕ → ℕ}
    (hT : AlmostLinear T) :
    AlmostLinear (fun p N => T p N * (Nat.log 2 (N + 1) + 1)) := by
  obtain ⟨C, hC, hbound⟩ := hT
  have h2k1 : Computable₂ (fun (_ : α) (k : ℕ) => 2 * k + 1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd)
      (Computable.const 1)
  have hC2 : Computable₂ (fun p k => C p (2 * k + 1)) :=
    hC.comp Computable.fst h2k1
  have h4k : Computable₂ (fun (_ : α) (k : ℕ) => 4 * (k + 1)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 4)
      (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1))
  refine ⟨fun p k => C p (2 * k + 1) * (4 * (k + 1)),
    Primrec.nat_mul.to_comp.comp hC2 h4k, fun p N k => ?_⟩
  have h1 := hbound p N (2 * k + 1)
  have hlog_mono : Nat.log 2 (N + 1) + 1 ≤ Nat.log 2 (N + 2) + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right (by wr_omega)) 1
  have hlog_r := natLog_add_one_le_rpow_split N (2 * (k + 1)) (by wr_omega)
  have hden : ((2 * k + 1 : ℕ) : ℝ) + 1 = (2 * (k + 1) : ℕ) := by push_cast; ring
  rw [hden] at h1
  have hexp : (1 + 1 / ((2 * (k + 1) : ℕ) : ℝ)) + 1 / ((2 * (k + 1) : ℕ) : ℝ) =
      1 + 1 / ((k : ℝ) + 1) := by push_cast; field_simp; ring
  have hbase_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  calc ((T p N * (Nat.log 2 (N + 1) + 1) : ℕ) : ℝ)
      = (T p N : ℝ) * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((C p (2 * k + 1) : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((2 * (k + 1) : ℕ) : ℝ))) *
          (2 * ((2 * (k + 1) : ℕ) : ℝ) * ((N : ℝ) + 2) ^ (1 / ((2 * (k + 1) : ℕ) : ℝ))) :=
        mul_le_mul h1 ((Nat.cast_le.mpr hlog_mono).trans hlog_r) (by positivity) (by positivity)
    _ = ((C p (2 * k + 1) * (4 * (k + 1)) : ℕ) : ℝ) *
          (((N : ℝ) + 2) ^ (1 + 1 / ((2 * (k + 1) : ℕ) : ℝ)) *
            ((N : ℝ) + 2) ^ (1 / ((2 * (k + 1) : ℕ) : ℝ))) := by push_cast; ring
    _ = ((C p (2 * k + 1) * (4 * (k + 1)) : ℕ) : ℝ) *
          ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
        rw [← Real.rpow_add hbase_pos, hexp]

/-- Multiplying an almost-linear bound by `Nat.clog 2 N + 1` preserves `AlmostLinear`. -/
theorem almostLinear_mul_clog {α : Type*} [Primcodable α] {T : α → ℕ → ℕ}
    (hT : AlmostLinear T) :
    AlmostLinear (fun p N => T p N * (Nat.clog 2 N + 1)) := by
  have h1 := (almostLinear_mul_log hT).add hT
  refine AlmostLinear.of_le (fun p N => ?_) h1
  have hc := natClog_le_natLog_add_one N
  have h2 : T p N * (Nat.clog 2 N + 1) ≤ T p N * (Nat.log 2 (N + 1) + 1 + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  rw [Nat.mul_add, Nat.mul_one] at h2
  exact h2

/-- Composing an almost-linear bound with a size offset `b p` bounded by a computable `b_cap p`. -/
theorem almostLinear_comp_size_le {α β : Type*} [Primcodable α] [Primcodable β]
    {f : β → α} {b b_cap : β → ℕ} {T : α → ℕ → ℕ}
    (hf : Computable f) (hb_cap : Computable b_cap) (hle : ∀ p, b p ≤ b_cap p)
    (hT : AlmostLinear T) :
    AlmostLinear (fun p N => T (f p) (N + b p)) := by
  obtain ⟨C, hC, hbound⟩ := hT
  let M : β → ℕ := fun p => b_cap p + 2
  have hM : Computable M := Primrec.nat_add.to_comp.comp hb_cap (Computable.const 2)
  refine ⟨fun p k => C (f p) k * (M p * M p),
    Primrec.nat_mul.to_comp.comp (hC.comp (hf.comp Computable.fst) Computable.snd)
      (Primrec.nat_mul.to_comp.comp (hM.comp Computable.fst) (hM.comp Computable.fst)),
    fun p N k => ?_⟩
  have hbase : ((N + b p : ℕ) : ℝ) + 2 ≤ (M p : ℝ) * ((N : ℝ) + 2) := by
    have hbp : (b p : ℝ) ≤ (b_cap p : ℝ) := Nat.cast_le.mpr (hle p)
    simp only [M]; push_cast
    wr_nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) (b_cap p)]
  have hexp_pos : (0 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by positivity
  have hexp_le : (1 : ℝ) + 1 / ((k : ℝ) + 1) ≤ 2 := by
    have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; wr_linarith [Nat.cast_nonneg (α := ℝ) k]
    wr_linarith
  have hM1 : (1 : ℝ) ≤ (M p : ℝ) := by
    simp only [M]; push_cast; wr_linarith [Nat.cast_nonneg (α := ℝ) (b_cap p)]
  have hM_rpow : (M p : ℝ) ^ (1 + 1 / ((k : ℝ) + 1)) ≤ (M p : ℝ) * (M p : ℝ) := by
    calc (M p : ℝ) ^ (1 + 1 / ((k : ℝ) + 1))
        ≤ (M p : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hexp_le
      _ = (M p : ℝ) * (M p : ℝ) := by rw [Real.rpow_two, sq]
  have hpow : (((N + b p : ℕ) : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) ≤
      ((M p : ℝ) * (M p : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    calc (((N + b p : ℕ) : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))
        ≤ ((M p : ℝ) * ((N : ℝ) + 2)) ^ (1 + 1 / ((k : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) hbase hexp_pos
      _ = (M p : ℝ) ^ (1 + 1 / ((k : ℝ) + 1)) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ ((M p : ℝ) * (M p : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hM_rpow (by positivity)
  push_cast
  calc (T (f p) (N + b p) : ℝ)
      ≤ (C (f p) k : ℝ) * (((N + b p : ℕ) : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := hbound (f p) (N + b p) k
    _ ≤ (C (f p) k : ℝ) * (((M p : ℝ) * (M p : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = (C (f p) k : ℝ) * ((M p : ℝ) * (M p : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by ring

/-! ## 2. `AlmostLinear (splitMainBudget P)` -/

private theorem computable_nat_pow {α : Type*} [Primcodable α] {a b : α → ℕ}
    (ha : Computable a) (hb : Computable b) : Computable (fun t => a t ^ b t) := by
  have hpr : Primrec₂ (fun x y : ℕ => x ^ y) := by
    have h1 : Primrec (Nat.unpaired (· ^ ·)) := Primrec.nat_iff.mpr Nat.Primrec.pow
    exact (h1.comp Primrec.encode).of_eq fun ⟨x, y⟩ => by
      simp [Nat.unpaired, Encodable.encode, Encodable.encodeSigma]
  exact hpr.to_comp.comp ha hb

private theorem computable_add_c {α : Type*} [Primcodable α] {a b : α → ℕ}
    (ha : Computable a) (hb : Computable b) : Computable (fun t => a t + b t) :=
  Primrec.nat_add.to_comp.comp ha hb

private theorem computable_mul_c {α : Type*} [Primcodable α] {a b : α → ℕ}
    (ha : Computable a) (hb : Computable b) : Computable (fun t => a t * b t) :=
  Primrec.nat_mul.to_comp.comp ha hb

private theorem computable_splitRmPair {σ Q : List ℕ → ℕ}
    (hσ : Computable σ) (hQ : Computable Q) :
    Computable (fun t => (splitR (σ t) (Q t), splitG (Q t) * splitG (Q t) - splitG (Q t))) := by
  have hg : Computable (fun t => splitG (Q t)) :=
    computable_mul_c (Computable.const 2) hQ
  have hg2 := computable_mul_c hg hg
  exact Computable.pair (computable_splitROf hσ hQ) (Primrec.nat_sub.to_comp.comp hg2 hg)

private theorem computable_topRowAllowedCap {σ Q : List ℕ → ℕ}
    (hσ : Computable σ) (hQ : Computable Q) :
    Computable (fun t => topRowAllowedCap (splitG (Q t)) (splitR (σ t) (Q t))) := by
  unfold topRowAllowedCap
  have hg : Computable (fun t => splitG (Q t)) := computable_mul_c (Computable.const 2) hQ
  have hR := computable_splitROf hσ hQ
  have hg2 := computable_mul_c hg hg
  have hpow := computable_nat_pow (computable_add_c hg2 (Computable.const 1)) hR
  have hfac := computable_add_c
    (computable_add_c (computable_mul_c (computable_mul_c (Computable.const 5) hg) hg) hR)
    (Computable.const 3)
  exact computable_add_c (Computable.const 1) (computable_mul_c hpow hfac)

private theorem almostLinear_splitS1 (P : SplitBudgetParams)
    (hσ : Computable P.σ) (hQ : Computable P.Q)
    (hTrm : AlmostLinear P.T_rm) (hTs : AlmostLinear P.T_s) :
    AlmostLinear (splitS1SpaceMax P) ∧ AlmostLinear (splitS1CostMax P) := by
  have hg : Computable (fun t => splitG (P.Q t)) := computable_mul_c (Computable.const 2) hQ
  have hR := computable_splitROf hσ hQ
  have hq2 := computable_mul_c hQ hQ
  have hg2 := computable_mul_c hg hg
  have hcap := computable_topRowAllowedCap hσ hQ
  have hrm : AlmostLinear (fun t N =>
      P.T_rm (splitR (P.σ t) (P.Q t), splitG (P.Q t) * splitG (P.Q t) - splitG (P.Q t))
        (N + (encodeConcreteRows (topRowGridAllowed (splitG (P.Q t)) (splitR (P.σ t) (P.Q t)))).length)) :=
    almostLinear_comp_size_le (computable_splitRmPair hσ hQ) hcap
      (fun t => encodeConcreteRows_topRowGridAllowed_le _ _) hTrm
  have hsp_const : Computable (fun t =>
      topRowAllowedCap (splitG (P.Q t)) (splitR (P.σ t) (P.Q t)) +
      topRowAllowedSpace (splitG (P.Q t)) (splitR (P.σ t) (P.Q t)) +
      55 * (P.Q t * P.Q t) + 8) := by
    have hspA : Computable (fun t => topRowAllowedSpace (splitG (P.Q t)) (splitR (P.σ t) (P.Q t))) := by
      unfold topRowAllowedSpace
      exact computable_add_c
        (computable_add_c (computable_add_c (Computable.const 2)
          (computable_mul_c (computable_mul_c (Computable.const 4) hg) hg)) hR) hg
    exact computable_add_c (computable_add_c (computable_add_c hcap hspA)
      (computable_mul_c (Computable.const 55) hq2)) (Computable.const 8)
  have hsp : AlmostLinear (splitS1SpaceMax P) := by
    have h1 := ((AlmostLinear.of_computable_const hsp_const).add
      (AlmostLinear.linear_nat 29 0)).add (hrm.add hTs)
    refine AlmostLinear.of_le (fun t N => ?_) h1
    unfold splitS1SpaceMax wallOutCap wallExtractSpace
    dsimp only; wr_nlinarith
  have hc_const : Computable (fun t =>
      (splitG (P.Q t) * splitG (P.Q t) + 1) ^ splitR (P.σ t) (P.Q t) *
        (90 * (splitG (P.Q t) * splitG (P.Q t) * splitR (P.σ t) (P.Q t)) +
          210 * (splitG (P.Q t) * splitG (P.Q t)) + 90 * splitR (P.σ t) (P.Q t) + 300) +
      P.K_we * (P.Q t * P.Q t + 1) + 2000 * (P.Q t * P.Q t) + 250 * splitR (P.σ t) (P.Q t) + 1000) := by
    have hpow := computable_nat_pow (computable_add_c hg2 (Computable.const 1)) hR
    have hinner := computable_add_c
      (computable_add_c
        (computable_add_c (computable_mul_c (Computable.const 90) (computable_mul_c hg2 hR))
          (computable_mul_c (Computable.const 210) hg2))
        (computable_mul_c (Computable.const 90) hR))
      (Computable.const 300)
    exact computable_add_c
      (computable_add_c
        (computable_add_c
          (computable_add_c (computable_mul_c hpow hinner)
            (computable_mul_c (Computable.const P.K_we) (computable_add_c hq2 (Computable.const 1))))
          (computable_mul_c (Computable.const 2000) hq2))
        (computable_mul_c (Computable.const 250) hR))
      (Computable.const 1000)
  have hc : AlmostLinear (splitS1CostMax P) := by
    have h1 := ((AlmostLinear.of_computable_const hc_const).add
      (AlmostLinear.linear_nat P.K_we 0)).add (hrm.add hTs)
    refine AlmostLinear.of_le (fun t N => ?_) h1
    unfold splitS1CostMax
    have hkw : P.K_we * (N + P.Q t * P.Q t + 1) = P.K_we * N + P.K_we * (P.Q t * P.Q t + 1) := by ring
    dsimp only; wr_nlinarith
  exact ⟨hsp, hc⟩

private theorem almostLinear_splitPrefSmall (P : SplitBudgetParams)
    (hσ : Computable P.σ) (hQ : Computable P.Q) (hCl : Computable P.C_lean)
    (hTsb : AlmostLinear P.T_sb) :
    AlmostLinear (splitPrefSpaceMax P) ∧ AlmostLinear (splitPrefCostMax P) ∧
    AlmostLinear (splitSmallSpaceMax P) ∧ AlmostLinear (splitSmallCostMax P) := by
  have hh := computable_splitHOf hσ hQ
  have hR := computable_splitROf hσ hQ
  have ha := computable_splitA.comp hQ
  have hClh : Computable (fun t => P.C_lean (splitH (P.σ t) (P.Q t)) + P.C'_lean) :=
    computable_add_c (hCl.comp hh) (Computable.const P.C'_lean)
  have hlean : AlmostLinear (splitLeanBudMax P) := by
    refine AlmostLinear.of_le (fun t N => ?_) (AlmostLinear.linear hClh hClh)
    unfold splitLeanBudMax; dsimp only; wr_nlinarith
  have hprefSp : AlmostLinear (splitPrefSpaceMax P) := by
    have h1 := (hTsb.add (hlean.const_mul 11)).add (AlmostLinear.linear_nat 3 5)
    refine AlmostLinear.of_le (fun t N => ?_) h1
    unfold splitPrefSpaceMax splitLeanBudMax; dsimp only; wr_omega
  have ha2c : Computable (fun t => 1000 * (splitA (P.Q t) * splitA (P.Q t)) + 220 + (P.K_cent + 601)) :=
    computable_add_c
      (computable_add_c
        (computable_mul_c (Computable.const 1000) (computable_mul_c ha ha))
        (Computable.const 220))
      (Computable.const (P.K_cent + 601))
  have hprefCost : AlmostLinear (splitPrefCostMax P) := by
    have h1 := ((hTsb.add (AlmostLinear.of_computable_const ha2c)).add
      (hlean.const_mul (11 + P.K_cent))).add (AlmostLinear.linear_nat (2 + P.K_cent) 0)
    refine AlmostLinear.of_le (fun t N => ?_) h1
    unfold splitPrefCostMax splitLeanBudMax
    have hkc : P.K_cent * (N + (P.C_lean (splitH (P.σ t) (P.Q t)) * (N + 1) +
        P.C'_lean * (N + 1)) + 1) =
        P.K_cent * N + P.K_cent * (P.C_lean (splitH (P.σ t) (P.Q t)) * (N + 1) +
        P.C'_lean * (N + 1)) + P.K_cent := by ring
    dsimp only; wr_nlinarith
  have hR2 : Computable (fun t => splitR (P.σ t) (P.Q t) * splitR (P.σ t) (P.Q t)) :=
    computable_mul_c hR hR
  have hRlin : Computable (fun t => 14 * splitR (P.σ t) (P.Q t) + 1) :=
    computable_add_c (computable_mul_c (Computable.const 14) hR) (Computable.const 1)
  have hmCapS : AlmostLinear (fun t N => torsoCandCap N (7 * splitR (P.σ t) (P.Q t)) (6 * splitR (P.σ t) (P.Q t))) := by
    have h1 := AlmostLinear.linear hRlin (computable_mul_c (Computable.const 36) hR2)
    refine AlmostLinear.of_le (fun t N => ?_) h1
    unfold torsoCandCap; wr_nlinarith
  have hsmSp : AlmostLinear (splitSmallSpaceMax P) := by
    have h1 := (hmCapS.const_mul 13).add (AlmostLinear.linear_nat 15 13)
    refine AlmostLinear.of_le (fun t N => ?_) h1
    unfold splitSmallSpaceMax splitSmallBagOutCap; dsimp only
    rw [splitSmallBagSpace_simplified]; wr_omega
  have hsmCoeff : Computable (fun t => (P.K_tb + 450) * (7 * splitR (P.σ t) (P.Q t) + 1)) :=
    computable_mul_c (Computable.const (P.K_tb + 450))
      (computable_add_c (computable_mul_c (Computable.const 7) hR) (Computable.const 1))
  have hsmC0 : Computable (fun t =>
      (P.K_tb + 450) * (7 * splitR (P.σ t) (P.Q t) + 1 + 36 * (splitR (P.σ t) (P.Q t) * splitR (P.σ t) (P.Q t))) + 310) :=
    computable_add_c
      (computable_mul_c (Computable.const (P.K_tb + 450))
        (computable_add_c
          (computable_add_c (computable_mul_c (Computable.const 7) hR) (Computable.const 1))
          (computable_mul_c (Computable.const 36) hR2)))
      (Computable.const 310)
  have hsmCost : AlmostLinear (splitSmallCostMax P) := by
    have h1 := ((AlmostLinear.linear hsmCoeff hsmC0).add (hmCapS.const_mul 11)).add
      (AlmostLinear.linear_nat 14 0)
    refine AlmostLinear.of_le (fun t N => ?_) h1
    unfold splitSmallCostMax; dsimp only
    rw [splitSmallBagSpace_simplified]; wr_nlinarith
  exact ⟨hprefSp, hprefCost, hsmSp, hsmCost⟩

private theorem almostLinear_splitLarge (P : SplitBudgetParams)
    (hσ : Computable P.σ) (hQ : Computable P.Q)
    (hs1Sp : AlmostLinear (splitS1SpaceMax P)) (hs1Cost : AlmostLinear (splitS1CostMax P)) :
    AlmostLinear (splitLargeSpaceMax P) ∧ AlmostLinear (splitLargeCostMax P) := by
  have hR := computable_splitROf hσ hQ
  have hR2 : Computable (fun t => splitR (P.σ t) (P.Q t) * splitR (P.σ t) (P.Q t)) :=
    computable_mul_c hR hR
  have h2s1 := computable_add_c (computable_mul_c (Computable.const 2) hσ) (Computable.const 1)
  have he0Coeff : Computable (fun t => 2 * (2 * P.σ t + 1) ^ 2 + 2 * P.σ t + 4) := by
    have hsq : Computable (fun t => (2 * P.σ t + 1) ^ 2) :=
      (computable_mul_c h2s1 h2s1).of_eq fun t => by ring
    exact computable_add_c (computable_add_c (computable_mul_c (Computable.const 2) hsq)
      (computable_mul_c (Computable.const 2) hσ)) (Computable.const 4)
  have he0 : AlmostLinear (fun t N =>
      lemma61E0Cap (P.σ t) N (splitS1SpaceMax P t N) (splitS1SpaceMax P t N)) := by
    have h1 := (hs1Sp.const_mul 70).add (AlmostLinear.linear he0Coeff (Computable.const 3))
    refine AlmostLinear.of_le (fun t N => ?_) h1
    unfold lemma61E0Cap; wr_omega
  have hsp41_lin : AlmostLinear (fun t N => (P.σ t + 2) * N + splitS1SpaceMax P t N) :=
    (AlmostLinear.linear (computable_add_c hσ (Computable.const 2)) (Computable.const 0)).add hs1Sp
  have hsp41 : AlmostLinear (fun t N =>
      lemma61Space (P.σ t) N (splitS1SpaceMax P t N) (splitS1SpaceMax P t N) (splitS1SpaceMax P t N)) := by
    have h1 := ((he0.add (hs1Sp.const_mul 107)).add
      ((almostLinear_mul_clog hsp41_lin).const_mul 40)).add (AlmostLinear.linear_nat 90 13)
    refine AlmostLinear.of_le (fun t N => ?_) h1
    unfold lemma61Space ordCellsMapSpace lemma61VortWorkSpace; wr_nlinarith
  have hdegB : Computable (fun t => 6 * P.σ t + 6 + 6 * splitR (P.σ t) (P.Q t)) :=
    computable_add_c
      (computable_add_c (computable_mul_c (Computable.const 6) hσ) (Computable.const 6))
      (computable_mul_c (Computable.const 6) hR)
  have hmCap2B : AlmostLinear (fun t N =>
      torsoCandCap N (6 * P.σ t + 6 + 6 * splitR (P.σ t) (P.Q t)) (6 * splitR (P.σ t) (P.Q t))) := by
    have h1 := AlmostLinear.linear
      (computable_add_c (computable_mul_c (Computable.const 2) hdegB) (Computable.const 1))
      (computable_mul_c (Computable.const 36) hR2)
    refine AlmostLinear.of_le (fun t N => ?_) h1
    unfold torsoCandCap; wr_nlinarith
  have hl71Sp : AlmostLinear (fun t N =>
      lemma71Space N N (6 * P.σ t + 6 + 6 * splitR (P.σ t) (P.Q t)) (6 * splitR (P.σ t) (P.Q t))
        (lemma61E0Cap (P.σ t) N (splitS1SpaceMax P t N) (splitS1SpaceMax P t N))) := by
    have h1 := ((he0.const_mul 64).add (hmCap2B.const_mul 17)).add (AlmostLinear.linear_nat 30 28)
    refine AlmostLinear.of_le (fun t N => ?_) h1
    unfold lemma71Space mapCompressSpace torsoBuildSpace markQuerySpace; dsimp only; wr_omega
  have hlgSp : AlmostLinear (splitLargeSpaceMax P) := by
    have h1 := ((((hs1Sp.add hsp41).add (he0.const_mul 2)).add (hmCap2B.const_mul 4)).add hl71Sp).add
      (AlmostLinear.linear (Computable.const 23)
        (computable_add_c (computable_mul_c (Computable.const 6) hR) (Computable.const 17)))
    refine AlmostLinear.of_le (fun t N => ?_) h1
    unfold splitLargeSpaceMax splitLargeStage2BSpace splitHeavyCompSpace splitROf; dsimp only; wr_omega
  have hl61Shape : AlmostLinear (fun t N =>
      (P.σ t + 1) * (P.σ t + 1) * (N + splitS1SpaceMax P t N + 1) * (Nat.log 2 (N + 1) + 1)) := by
    have hs1sq : Computable (fun t => (P.σ t + 1) * (P.σ t + 1)) :=
      computable_mul_c (computable_add_c hσ (Computable.const 1))
        (computable_add_c hσ (Computable.const 1))
    have hbase : AlmostLinear (fun t N => N + splitS1SpaceMax P t N + 1) :=
      ((AlmostLinear.linear_nat 1 1).add hs1Sp).of_le (fun _ _ => by wr_omega)
    have hmul := almostLinear_mul_log (hbase.mul_left hs1sq)
    exact AlmostLinear.of_le (fun _ _ => le_rfl) hmul
  have hclog1 : AlmostLinear (fun (_ : List ℕ) N => 25 * (Nat.clog 2 N + 1)) := by
    have h1 := (almostLinear_mul_clog (AlmostLinear.const (α := List ℕ) 1)).const_mul 25
    refine AlmostLinear.of_le (fun _ N => ?_) h1
    simp only [Nat.one_mul]; exact le_rfl
  have hs2bInner : AlmostLinear (fun t N =>
      (6 * P.σ t + 6 + 6 * splitR (P.σ t) (P.Q t) + 1) * (N + 1) +
      6 * splitR (P.σ t) (P.Q t) * (6 * splitR (P.σ t) (P.Q t)) +
      lemma61E0Cap (P.σ t) N (splitS1SpaceMax P t N) (splitS1SpaceMax P t N) +
      splitS1SpaceMax P t N + (6 * splitR (P.σ t) (P.Q t) + 3 * P.σ t + 3) + 1) := by
    have hc1 := computable_add_c hdegB (Computable.const 1)
    have hc0 : Computable (fun t =>
        (6 * P.σ t + 6 + 6 * splitR (P.σ t) (P.Q t) + 1) +
        36 * (splitR (P.σ t) (P.Q t) * splitR (P.σ t) (P.Q t)) +
        (6 * splitR (P.σ t) (P.Q t) + 3 * P.σ t + 3) + 1) :=
      computable_add_c
        (computable_add_c
          (computable_add_c hc1 (computable_mul_c (Computable.const 36) hR2))
          (computable_add_c (computable_add_c (computable_mul_c (Computable.const 6) hR)
            (computable_mul_c (Computable.const 3) hσ)) (Computable.const 3)))
        (Computable.const 1)
    have h1 := ((AlmostLinear.linear hc1 hc0).add he0).add hs1Sp
    refine AlmostLinear.of_le (fun t N => ?_) h1
    wr_nlinarith
  have hlgCost : AlmostLinear (splitLargeCostMax P) := by
    have hhcLin : AlmostLinear (fun t N => P.K_hc * (N + 6 * splitR (P.σ t) (P.Q t) + 1)) := by
      have h1 := AlmostLinear.linear (Computable.const P.K_hc)
        (computable_mul_c (Computable.const P.K_hc)
          (computable_add_c (computable_mul_c (Computable.const 6) hR) (Computable.const 1)))
      refine AlmostLinear.of_le (fun t N => ?_) h1
      unfold splitROf; wr_nlinarith
    have h1 := (((((((hs1Cost.add (hl61Shape.const_mul P.K_41)).add hhcLin).add hsp41).add
      hclog1).add (hs2bInner.const_mul P.K_51)).add hl71Sp).add
      ((hmCap2B.const_mul 34).add (he0.const_mul 17))).add (AlmostLinear.linear_nat 48 1603)
    refine AlmostLinear.of_le (fun t N => ?_) h1
    unfold splitLargeCostMax splitHeavyCompSpace; dsimp only; wr_omega
  exact ⟨hlgSp, hlgCost⟩

/-- **`AlmostLinear (splitMainBudget P)`** for `SplitContract`. -/
theorem almostLinear_splitMainBudget (P : SplitBudgetParams)
    (hσ : Computable P.σ) (hQ : Computable P.Q) (hCl : Computable P.C_lean)
    (hTrm : AlmostLinear P.T_rm) (hTs : AlmostLinear P.T_s) (hTsb : AlmostLinear P.T_sb) :
    AlmostLinear (splitMainBudget P) := by
  have ⟨hs1Sp, hs1Cost⟩ := almostLinear_splitS1 P hσ hQ hTrm hTs
  have ⟨hprefSp, hprefCost, hsmSp, hsmCost⟩ := almostLinear_splitPrefSmall P hσ hQ hCl hTsb
  have ⟨hlgSp, hlgCost⟩ := almostLinear_splitLarge P hσ hQ hs1Sp hs1Cost
  have hβ := AlmostLinear.of_computable_const (computable_splitBetaOf hσ hQ)
  exact ((((((hprefSp.add hprefCost).add hsmSp).add hsmCost).add hlgSp).add hlgCost).add hβ).add
    (AlmostLinear.const 200)

end MinorDecomp
