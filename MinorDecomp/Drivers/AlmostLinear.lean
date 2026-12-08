module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.Partrec
public import Mathlib.Order.Filter.AtTopBot.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Almost-linear time bounds

This file defines the shared notion of deterministic almost-linear time (`AlmostLinear`), matching
Theorems 2.1 and 2.2 (Section 2, `MinorDecomp/Statement/Main.lean`); Theorem 2.2 states:

> Its running time is `O_q((N+2)^{1+o(1)})`. For every fixed positive `ε`, there is a computable
> constant `C(q, ε)` such that the same algorithm and structural bounds give running time
> `O(C(q, ε)(N+2)^{1+ε})`.

Here a cost function `T : α → ℕ → ℕ` (of a parameter `p : α` and input size `N : ℕ`) is almost
linear when there is a computable `C : α → ℕ → ℕ` such that for all `p, N, k`,
`T p N ≤ C p k * (N + 2) ^ (1 + 1 / (k + 1))`.

Main results:
* `AlmostLinear.exists_tendsto`: for each fixed `p`, yields `K : ℕ` and `ε : ℕ → ℝ` with
  `ε → 0` and `T p N ≤ K * (N + 2) ^ (1 + ε N)` for all `N`.
* Closure properties: `AlmostLinear.of_le`, `AlmostLinear.const`, `AlmostLinear.linear`,
  `AlmostLinear.linear_nat`, `AlmostLinear.add`, `AlmostLinear.mul_left`, `AlmostLinear.const_mul`,
  `AlmostLinear.comp_param`, and `AlmostLinear.comp_size_linear`.
-/

@[expose] public section

namespace MinorDecomp

open Filter Topology

/-- A cost function `T p N` of parameter `p : α` and input size `N : ℕ` is **almost linear**
(Section 2, "Module contracts"): there is a computable function `C : α → ℕ → ℕ` giving
the bound `T p N ≤ C p k * (N + 2) ^ (1 + 1 / (k + 1))` at `ε = 1 / (k + 1)` for every `k`. -/
def AlmostLinear {α : Type*} [Primcodable α] (T : α → ℕ → ℕ) : Prop :=
  ∃ C : α → ℕ → ℕ, Computable₂ C ∧
    ∀ (p : α) (N k : ℕ),
      (T p N : ℝ) ≤ (C p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))

/-! ## Elementary monotonicity and closure lemmas -/

namespace AlmostLinear

variable {α β : Type*} [Primcodable α] [Primcodable β]

private lemma rpow_one_le_one_add_inv (N k : ℕ) :
    ((N : ℝ) + 2) ≤ ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hexp : (1 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by
    have hk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith
  calc ((N : ℝ) + 2) = ((N : ℝ) + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := Real.rpow_le_rpow_of_exponent_le h1 hexp

private lemma computable_add {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun x => f x + g x) :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma computable_mul {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun x => f x * g x) :=
  Primrec.nat_mul.to_comp.comp hf hg

/-- Pointwise smaller cost functions are almost linear. -/
theorem of_le {T₁ T₂ : α → ℕ → ℕ} (h : ∀ p N, T₁ p N ≤ T₂ p N) (h₂ : AlmostLinear T₂) :
    AlmostLinear T₁ := by
  obtain ⟨C, hC, hbound⟩ := h₂
  refine ⟨C, hC, fun p N k => ?_⟩
  exact le_trans (Nat.cast_le.mpr (h p N)) (hbound p N k)

/-- A cost function bounded by a computable function of the parameter alone is almost linear. -/
theorem of_computable_const {f : α → ℕ} (hf : Computable f) :
    AlmostLinear (fun p _ => f p) := by
  refine ⟨fun p _ => f p, hf.comp Computable.fst, fun p N k => ?_⟩
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    have := rpow_one_le_one_add_inv N k
    linarith [Nat.cast_nonneg (α := ℝ) N]
  nlinarith [Nat.cast_nonneg (α := ℝ) (f p)]

/-- A constant cost function is almost linear. -/
theorem const (c : ℕ) : AlmostLinear (fun (_ : α) (_ : ℕ) => c) :=
  of_computable_const (Computable.const c)

/-- A linear cost `a p * N + b p` with computable coefficients is almost linear. -/
theorem linear {a b : α → ℕ} (ha : Computable a) (hb : Computable b) :
    AlmostLinear (fun p N => a p * N + b p) := by
  refine ⟨fun p _ => a p + b p,
    computable_add (ha.comp Computable.fst) (hb.comp Computable.fst),
    fun p N k => ?_⟩
  have hrpow := rpow_one_le_one_add_inv N k
  have ha0 : (0 : ℝ) ≤ (a p : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ (b p : ℝ) := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  push_cast
  calc (a p : ℝ) * (N : ℝ) + (b p : ℝ)
      ≤ ((a p : ℝ) + (b p : ℝ)) * ((N : ℝ) + 2) := by nlinarith
    _ ≤ ((a p : ℝ) + (b p : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
        exact mul_le_mul_of_nonneg_left hrpow (by linarith)

/-- A linear cost `a * N + b` with fixed natural coefficients is almost linear. -/
theorem linear_nat (a b : ℕ) : AlmostLinear (fun (_ : α) N => a * N + b) :=
  linear (Computable.const a) (Computable.const b)

/-- The sum of two almost-linear costs is almost linear. -/
theorem add {T₁ T₂ : α → ℕ → ℕ} (h₁ : AlmostLinear T₁) (h₂ : AlmostLinear T₂) :
    AlmostLinear (fun p N => T₁ p N + T₂ p N) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁
  obtain ⟨C₂, hC₂, hb₂⟩ := h₂
  refine ⟨fun p k => C₁ p k + C₂ p k, computable_add hC₁ hC₂, fun p N k => ?_⟩
  push_cast
  have h1 := hb₁ p N k
  have h2 := hb₂ p N k
  linarith

/-- Multiplying an almost-linear cost by a computable function of the parameter is almost linear. -/
theorem mul_left {f : α → ℕ} (hf : Computable f) {T : α → ℕ → ℕ} (hT : AlmostLinear T) :
    AlmostLinear (fun p N => f p * T p N) := by
  obtain ⟨C, hC, hb⟩ := hT
  refine ⟨fun p k => f p * C p k,
    computable_mul (hf.comp Computable.fst) hC, fun p N k => ?_⟩
  push_cast
  calc (f p : ℝ) * (T p N : ℝ)
      ≤ (f p : ℝ) * ((C p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (hb p N k) (Nat.cast_nonneg _)
    _ = ((f p : ℝ) * (C p k : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by ring

/-- Multiplying an almost-linear cost by a constant is almost linear. -/
theorem const_mul (c : ℕ) {T : α → ℕ → ℕ} (hT : AlmostLinear T) :
    AlmostLinear (fun p N => c * T p N) :=
  mul_left (Computable.const c) hT

/-- Precomposing the parameter with a computable function preserves almost-linearity. -/
theorem comp_param {f : β → α} (hf : Computable f) {T : α → ℕ → ℕ} (hT : AlmostLinear T) :
    AlmostLinear (fun p N => T (f p) N) := by
  obtain ⟨C, hC, hb⟩ := hT
  exact ⟨fun p k => C (f p) k, hC.comp (hf.comp Computable.fst) Computable.snd,
    fun p N k => hb (f p) N k⟩

/-- Linearly scaling the input size by computable parameter factors preserves almost-linearity. -/
theorem comp_size_linear {a b : α → ℕ} (ha : Computable a) (hb : Computable b)
    {T : α → ℕ → ℕ} (hT : AlmostLinear T) :
    AlmostLinear (fun p N => T p (a p * N + b p)) := by
  obtain ⟨C, hC, hbound⟩ := hT
  let M : α → ℕ := fun p => a p + b p + 1
  have hM : Computable M :=
    computable_add (computable_add ha hb) (Computable.const 1)
  refine ⟨fun p k => C p k * (M p * M p),
    computable_mul hC
      (computable_mul (hM.comp Computable.fst) (hM.comp Computable.fst)),
    fun p N k => ?_⟩
  have hbase : ((a p * N + b p : ℕ) : ℝ) + 2 ≤ (M p : ℝ) * ((N : ℝ) + 2) := by
    simp only [M]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (a p), Nat.cast_nonneg (α := ℝ) (b p),
      Nat.cast_nonneg (α := ℝ) N]
  have hexp_pos : (0 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by positivity
  have hexp_le : (1 : ℝ) + 1 / ((k : ℝ) + 1) ≤ 2 := by
    have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  have hM1 : (1 : ℝ) ≤ (M p : ℝ) := by
    simp only [M]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (a p), Nat.cast_nonneg (α := ℝ) (b p)]
  have hM_rpow : (M p : ℝ) ^ (1 + 1 / ((k : ℝ) + 1)) ≤ (M p : ℝ) * (M p : ℝ) := by
    calc (M p : ℝ) ^ (1 + 1 / ((k : ℝ) + 1))
        ≤ (M p : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hexp_le
      _ = (M p : ℝ) * (M p : ℝ) := by rw [Real.rpow_two, sq]
  have hstep := hbound p (a p * N + b p) k
  have hpow : (((a p * N + b p : ℕ) : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) ≤
      ((M p : ℝ) * (M p : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    calc (((a p * N + b p : ℕ) : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))
        ≤ ((M p : ℝ) * ((N : ℝ) + 2)) ^ (1 + 1 / ((k : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) hbase hexp_pos
      _ = (M p : ℝ) ^ (1 + 1 / ((k : ℝ) + 1)) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ ((M p : ℝ) * (M p : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hM_rpow (by positivity)
  push_cast
  calc (T p (a p * N + b p) : ℝ)
      ≤ (C p k : ℝ) * (((a p * N + b p : ℕ) : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := hstep
    _ ≤ (C p k : ℝ) * (((M p : ℝ) * (M p : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = (C p k : ℝ) * ((M p : ℝ) * (M p : ℝ)) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by ring

/-! ## Conversion to the `(N + 2) ^ (1 + o(1))` form -/

/-- Strictly increasing thresholds for switching precision index `k`: at `N ≥ thr f (k + 1)` we
have `(f (k + 1)) ^ (k + 2) ≤ N`, so `f (k + 1) ≤ (N + 2) ^ (1 / (k + 2))`. -/
private def thr (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (thr f k + 1) ((f (k + 1)) ^ (k + 2))

private lemma thr_strictMono (f : ℕ → ℕ) : StrictMono (thr f) :=
  strictMono_nat_of_lt_succ fun k => by
    simp only [thr]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma id_le_thr (f : ℕ → ℕ) (k : ℕ) : k ≤ thr f k :=
  (thr_strictMono f).id_le k

private lemma pow_le_thr_succ (f : ℕ → ℕ) (k : ℕ) : (f (k + 1)) ^ (k + 2) ≤ thr f (k + 1) :=
  le_max_right _ _

/-- Largest `k ≤ N` such that `thr f k ≤ N`. -/
private def bestK (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((List.range (N + 1)).filter fun k => decide (thr f k ≤ N)).getLastD 0

private lemma bestK_spec (f : ℕ → ℕ) (N : ℕ) :
    thr f (bestK f N) ≤ N ∧ ∀ m : ℕ, thr f m ≤ N → m ≤ bestK f N := by
  let L := (List.range (N + 1)).filter fun k => decide (thr f k ≤ N)
  have h0 : 0 ∈ L := by
    simp [L, thr]
  have hne : L ≠ [] := List.ne_nil_of_mem h0
  have hlast_eq : bestK f N = L.getLast hne := by
    have haux : ∀ (xs : List ℕ) (d : ℕ) (hne' : xs ≠ []), xs.getLastD d = xs.getLast hne' := by
      intro xs
      induction xs with
      | nil => intro _ hne'; exact absurd rfl hne'
      | cons a tl ih =>
        intro d _
        cases tl with
        | nil => rfl
        | cons b tl' =>
          simp only [List.getLast_cons (List.cons_ne_nil b tl')]
          simpa only [List.getLastD_cons] using ih a (List.cons_ne_nil b tl')
    exact haux L 0 hne
  have hmem : bestK f N ∈ L := by
    rw [hlast_eq]
    exact List.getLast_mem hne
  have hle : thr f (bestK f N) ≤ N := by
    simpa [L] using (List.mem_filter.mp hmem).2
  refine ⟨hle, fun m hm => ?_⟩
  have hm_le : m ≤ N := le_trans (id_le_thr f m) hm
  have hm_mem : m ∈ L := by
    simp [L, hm, Nat.lt_succ_of_le hm_le]
  have hpw : L.Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  rw [hlast_eq]
  have hgetLast : ∀ (xs : List ℕ) (hne' : xs ≠ []), xs.Pairwise (· < ·) →
      ∀ x ∈ xs, x ≤ xs.getLast hne' := by
    intro xs
    induction xs with
    | nil => intro hne'; exact absurd rfl hne'
    | cons a tl ih =>
      intro _ hpw' x hx
      cases tl with
      | nil =>
        simp only [List.mem_singleton] at hx
        simp [hx]
      | cons b tl' =>
        have htl_ne : b :: tl' ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast_cons htl_ne]
        rcases List.mem_cons.mp hx with rfl | hx'
        · have hmem_last : (b :: tl').getLast htl_ne ∈ b :: tl' := List.getLast_mem htl_ne
          exact le_of_lt ((List.pairwise_cons.mp hpw').1 _ hmem_last)
        · exact ih htl_ne (List.pairwise_cons.mp hpw').2 x hx'
  exact hgetLast L hne hpw m hm_mem

/-- Turning an almost-linear bound at `ε = 1 / (k + 1)` into the `O((N + 2) ^ (1 + o(1)))` form
used in `SocietyStatement` and `DecompositionStatement` (`MinorDecomp/Statement/Main.lean`). -/
theorem exists_tendsto {T : α → ℕ → ℕ} (hT : AlmostLinear T) (p : α) :
    ∃ (K : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      ∀ N : ℕ, (T p N : ℝ) ≤ (K : ℝ) * ((N : ℝ) + 2) ^ (1 + ε N) := by
  obtain ⟨C, _, hbound⟩ := hT
  let f : ℕ → ℕ := C p
  let K : ℕ := max 1 (f 0)
  let ε : ℕ → ℝ := fun N => if bestK f N = 0 then 1 else 2 / ((bestK f N : ℝ) + 1)
  refine ⟨K, ε, ?_, ?_⟩
  · -- `Tendsto ε atTop (𝓝 0)`
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ)
    refine ⟨thr f (m + 1), fun N hN => ?_⟩
    have hkm : m + 1 ≤ bestK f N := (bestK_spec f N).2 (m + 1) hN
    have hk0 : bestK f N ≠ 0 := by omega
    have hε_eq : ε N = 2 / ((bestK f N : ℝ) + 1) := by simp [ε, hk0]
    rw [Real.dist_eq, sub_zero, hε_eq, abs_of_nonneg (by positivity)]
    have hden : ((m : ℝ) + 1) ≤ (bestK f N : ℝ) + 1 := by
      have : (m : ℝ) ≤ (bestK f N : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hdiv : (2 : ℝ) / ((bestK f N : ℝ) + 1) ≤ 2 / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have hmul : (2 : ℝ) / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
    linarith
  · -- Pointwise bound for every `N`
    intro N
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_max_left 1 (f 0)
    have hKf0 : (f 0 : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_max_right 1 (f 0)
    by_cases hk0 : bestK f N = 0
    · have hε1 : ε N = 1 := by simp [ε, hk0]
      rw [hε1]
      have hb0 := hbound p N 0
      simp only [Nat.cast_zero, zero_add, div_one] at hb0
      calc (T p N : ℝ)
          ≤ (f 0 : ℝ) * ((N : ℝ) + 2) ^ (1 + (1 : ℝ)) := hb0
        _ ≤ (K : ℝ) * ((N : ℝ) + 2) ^ (1 + (1 : ℝ)) :=
            mul_le_mul_of_nonneg_right hKf0 (by positivity)
    · obtain ⟨k, hk⟩ : ∃ k, bestK f N = k + 1 := ⟨bestK f N - 1, by omega⟩
      have hε_eq : ε N = 2 / (((k : ℝ) + 1) + 1) := by
        simp [ε, hk]
      have hthr : (f (k + 1)) ^ (k + 2) ≤ N := by
        have h1 := (bestK_spec f N).1
        rw [hk] at h1
        exact le_trans (pow_le_thr_succ f k) h1
      have hpow_le : ((f (k + 1) : ℝ)) ^ (k + 2) ≤ (N : ℝ) + 2 := by
        have hnat : ((f (k + 1) : ℝ)) ^ (k + 2) ≤ (N : ℝ) := by exact_mod_cast hthr
        linarith
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hf_le : (f (k + 1) : ℝ) ≤ ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 2)) := by
        have hr1 : ((f (k + 1) : ℝ) ^ (k + 2 : ℕ)) ^ (1 / ((k : ℝ) + 2)) ≤
            ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 2)) :=
          Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
        rw [← Real.rpow_natCast (f (k + 1) : ℝ) (k + 2),
          ← Real.rpow_mul (Nat.cast_nonneg _)] at hr1
        have hexp : ((k + 2 : ℕ) : ℝ) * (1 / ((k : ℝ) + 2)) = 1 := by
          push_cast
          field_simp
        rw [hexp, Real.rpow_one] at hr1
        exact hr1
      have hbk := hbound p N (k + 1)
      have hden_eq : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hden_eq] at hbk
      have hadd_rpow : ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 2)) *
          ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 2)) =
          ((N : ℝ) + 2) ^ (1 + ε N) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1
        rw [hε_eq]
        ring
      calc (T p N : ℝ)
          ≤ (f (k + 1) : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 2)) := hbk
        _ ≤ ((N : ℝ) + 2) ^ (1 / ((k : ℝ) + 2)) *
              ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_right hf_le (by positivity)
        _ = ((N : ℝ) + 2) ^ (1 + ε N) := hadd_rpow
        _ ≤ (K : ℝ) * ((N : ℝ) + 2) ^ (1 + ε N) := by
            have hnn : (0 : ℝ) ≤ ((N : ℝ) + 2) ^ (1 + ε N) := by positivity
            nlinarith

end AlmostLinear

/-- Prefix maximum `max_{n < k} f q n`, computable in `(q, k)` whenever `f` is computable. -/
def maxPrefix {α : Type*} (f : α → ℕ → ℕ) (q : α) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (maxPrefix f q k) (f q k)

theorem le_maxPrefix {α : Type*} {f : α → ℕ → ℕ} {q : α} {n k : ℕ} (h : n < k) :
    f q n ≤ maxPrefix f q k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [maxPrefix]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact le_trans (ih hlt) (le_max_left _ _)
    · exact le_max_right _ _

/-- Taking the maximum of a computable finite prefix is computable. -/
theorem computable₂_maxPrefix {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} (hf : Computable₂ f) :
    Computable₂ (maxPrefix f) := by
  have hnat := Computable.nat_rec
    (f := fun p : α × ℕ => p.2)
    (g := fun _ : α × ℕ => 0)
    (h := fun (p : α × ℕ) (r : ℕ × ℕ) => max r.2 (f p.1 r.1))
    Computable.snd (Computable.const 0)
    (Primrec.nat_max.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
  have heq : (fun p : α × ℕ => maxPrefix f p.1 p.2) =
      fun p : α × ℕ => Nat.rec 0 (fun r acc => max acc (f p.1 r)) p.2 := by
    funext ⟨q, k⟩
    induction k with
    | zero => rfl
    | succ k ih => simp [maxPrefix, ih]
  rw [Computable₂, heq]
  exact hnat

/-- Raising a natural number to a fixed natural power is computable. -/
theorem computable_pow_const (k : ℕ) : Computable (fun n : ℕ => n ^ k) := by
  induction k with
  | zero => simpa using Computable.const 1
  | succ k ih =>
    simpa [pow_succ] using Primrec.nat_mul.to_comp.comp ih Computable.id

end MinorDecomp
