module

public import MinorDecomp.Folio.LiftMath
public import MinorDecomp.Folio.CliqueGroupMath
public import MinorDecomp.Wram.ComponentsOff
public import MinorDecomp.Drivers.AlmostLinear
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematics of Lemma 14.1 recursion: the `AlmostLinear` budget

This file provides the time budget for the recursion of **Lemma 14.1 (`RootedMinor`)** (Section 14)
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026).

**Superadditive `AlmostLinear` envelope and recursive budget (`alSupEnv`, `rmRecBudget`,
`almostLinear_rmRecBudget`, `rmRecBudget_poly_threshold`)**: the depth-`a` recursion combining an
`AlmostLinear` rows-or-clique budget `T_roc` with linear-time per-level work (`LeanContract`,
`compOff`, gluing, the generic-folio algorithm, lifting) remains `AlmostLinear` with computable `C`
and polynomial threshold `θ (a, d)`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Superadditive `AlmostLinear` envelope and depth-`a` recursive budget -/

/-- Superadditivity of `x ↦ x ^ p` on `[0, ∞)` for `p ≥ 1`: `x^p + y^p ≤ (x + y)^p`. -/
theorem rpow_superadd {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    x ^ p + y ^ p ≤ (x + y) ^ p := by
  have hp1 : 0 ≤ p - 1 := by wr_linarith
  have hxy : 0 ≤ x + y := by wr_linarith
  have hxp : x ^ p = x * x ^ (p - 1) := by
    by_cases hx0 : x = 0
    · subst hx0; rw [Real.zero_rpow (by wr_linarith), zero_mul]
    · rw [← Real.rpow_one_add' hx (by wr_linarith)]; congr 1; ring
  have hyp : y ^ p = y * y ^ (p - 1) := by
    by_cases hy0 : y = 0
    · subst hy0; rw [Real.zero_rpow (by wr_linarith), zero_mul]
    · rw [← Real.rpow_one_add' hy (by wr_linarith)]; congr 1; ring
  have hxyp : (x + y) ^ p = (x + y) * (x + y) ^ (p - 1) := by
    by_cases hxy0 : x + y = 0
    · rw [hxy0, Real.zero_rpow (by wr_linarith), zero_mul]
    · rw [← Real.rpow_one_add' hxy (by wr_linarith)]; congr 1; ring
  have h1 : x ^ (p - 1) ≤ (x + y) ^ (p - 1) := Real.rpow_le_rpow hx (by wr_linarith) hp1
  have h2 : y ^ (p - 1) ≤ (x + y) ^ (p - 1) := Real.rpow_le_rpow hy (by wr_linarith) hp1
  rw [hxp, hyp, hxyp]
  wr_nlinarith

/-- Superadditive real envelope of a computable `AlmostLinear` witness `C : α → ℕ → ℕ`:
`alSupEnv C p x := ⨅ k : ℕ, (C p k : ℝ) * x ^ (1 + 1 / (k + 1))`. -/
noncomputable def alSupEnv {α : Type*} (C : α → ℕ → ℕ) (p : α) (x : ℝ) : ℝ :=
  ⨅ k : ℕ, (C p k : ℝ) * x ^ (1 + 1 / ((k : ℝ) + 1))

theorem alSupEnv_nonneg {α : Type*} (C : α → ℕ → ℕ) (p : α) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ alSupEnv C p x := by
  unfold alSupEnv
  apply Real.iInf_nonneg
  intro k
  exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx _)

theorem alSupEnv_le_term {α : Type*} (C : α → ℕ → ℕ) (p : α) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    alSupEnv C p x ≤ (C p k : ℝ) * x ^ (1 + 1 / ((k : ℝ) + 1)) := by
  unfold alSupEnv
  apply ciInf_le
  exact ⟨0, Set.forall_mem_range.mpr fun j => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx _)⟩

theorem alSupEnv_mono {α : Type*} (C : α → ℕ → ℕ) (p : α) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    alSupEnv C p x ≤ alSupEnv C p y := by
  unfold alSupEnv
  apply le_ciInf
  intro k
  refine le_trans (alSupEnv_le_term C p hx k) ?_
  have hexp : 0 ≤ 1 + 1 / ((k : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hexp) (Nat.cast_nonneg _)

/-- **Key property:** `alSupEnv C p` is **superadditive** on `[0, ∞)`! -/
theorem alSupEnv_superadd {α : Type*} (C : α → ℕ → ℕ) (p : α) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    alSupEnv C p x + alSupEnv C p y ≤ alSupEnv C p (x + y) := by
  change alSupEnv C p x + alSupEnv C p y ≤ ⨅ k : ℕ, (C p k : ℝ) * (x + y) ^ (1 + 1 / ((k : ℝ) + 1))
  apply le_ciInf
  intro k
  have h1 := alSupEnv_le_term C p hx k
  have h2 := alSupEnv_le_term C p hy k
  have hp : (1 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by
    have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    wr_linarith
  have hsup := rpow_superadd hx hy hp
  have hC0 : (0 : ℝ) ≤ (C p k : ℝ) := Nat.cast_nonneg _
  have hmul : (C p k : ℝ) * (x ^ (1 + 1 / ((k : ℝ) + 1)) + y ^ (1 + 1 / ((k : ℝ) + 1))) ≤
      (C p k : ℝ) * (x + y) ^ (1 + 1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hsup hC0
  wr_linarith

/-- Iterated superadditivity over a finite list of nonnegative reals. -/
theorem alSupEnv_sum_le {α : Type*} (C : α → ℕ → ℕ) (p : α) (xs : List ℝ)
    (hnn : ∀ x ∈ xs, 0 ≤ x) :
    (xs.map (alSupEnv C p)).sum ≤ alSupEnv C p xs.sum := by
  induction xs with
  | nil => simp [alSupEnv_nonneg C p le_rfl]
  | cons a t ih =>
    have ha : 0 ≤ a := hnn a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, 0 ≤ x := fun x hx => hnn x (List.mem_cons_of_mem _ hx)
    have htsum : 0 ≤ t.sum := List.sum_nonneg ht
    simp only [List.map_cons, List.sum_cons]
    wr_linarith [ih ht, alSupEnv_superadd C p ha htsum]

/-- Integer ceiling envelope `alEnvNat C p N := ⌈alSupEnv C p (N + 1)⌉₊`.
It is monotone, `AlmostLinear` (with witness `C p k + 1`), dominates any `T p N` whose witness is
`C` (up to factor `4`), and satisfies `∑_{s ∈ ss} alEnvNat C p s ≤ alEnvNat C p (∑ (s + 1)) + ss.length`! -/
noncomputable def alEnvNat {α : Type*} (C : α → ℕ → ℕ) (p : α) (N : ℕ) : ℕ :=
  Nat.ceil (alSupEnv C p ((N : ℝ) + 1))

theorem alEnvNat_mono {α : Type*} (C : α → ℕ → ℕ) (p : α) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    alEnvNat C p N₁ ≤ alEnvNat C p N₂ :=
  Nat.ceil_mono (alSupEnv_mono C p (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1))

theorem alEnvNat_almostLinear {α : Type*} [Primcodable α] {C : α → ℕ → ℕ} (hC : Computable₂ C) :
    AlmostLinear (alEnvNat C) := by
  refine ⟨fun p k => C p k + 1, Primrec.nat_add.to_comp.comp hC (Computable.const 1), fun p N k => ?_⟩
  have h1 : alSupEnv C p ((N : ℝ) + 1) ≤ (C p k : ℝ) * ((N : ℝ) + 1) ^ (1 + 1 / ((k : ℝ) + 1)) :=
    alSupEnv_le_term C p (by positivity) k
  have h2 : ((N : ℝ) + 1) ^ (1 + 1 / ((k : ℝ) + 1)) ≤ ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
    Real.rpow_le_rpow (by positivity) (by wr_linarith) (by positivity)
  have h3 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    have hbase : (1 : ℝ) ≤ (N : ℝ) + 2 := by wr_linarith [Nat.cast_nonneg (α := ℝ) N]
    exact Real.one_le_rpow hbase (by positivity)
  have hceil : (alEnvNat C p N : ℝ) ≤ alSupEnv C p ((N : ℝ) + 1) + 1 := by
    unfold alEnvNat
    exact le_of_lt (Nat.ceil_lt_add_one (alSupEnv_nonneg C p (by positivity)))
  push_cast
  have hC0 : (0 : ℝ) ≤ (C p k : ℝ) := Nat.cast_nonneg _
  wr_nlinarith

/-- Any `T p N` bounded by `C p k * (N + 2)^(1 + 1/(k+1))` is bounded by `4 * alEnvNat C p N`. -/
theorem le_four_mul_alEnvNat {α : Type*} {T : α → ℕ → ℕ} {C : α → ℕ → ℕ}
    (hb : ∀ p N k, (T p N : ℝ) ≤ (C p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    (p : α) (N : ℕ) :
    T p N ≤ 4 * alEnvNat C p N := by
  have hreal : (T p N : ℝ) ≤ 4 * alSupEnv C p ((N : ℝ) + 1) := by
    have hinf : (T p N : ℝ) / 4 ≤ alSupEnv C p ((N : ℝ) + 1) := by
      unfold alSupEnv
      apply le_ciInf
      intro k
      have hk := hb p N k
      have h2le : ((N : ℝ) + 2) ≤ 2 * ((N : ℝ) + 1) := by wr_linarith
      have hexp_pos : (0 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by positivity
      have hexp_le2 : 1 + 1 / ((k : ℝ) + 1) ≤ (2 : ℝ) := by
        have : 1 / ((k : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; wr_linarith [Nat.cast_nonneg (α := ℝ) k]
        wr_linarith
      have hpow2 : (2 : ℝ) ^ (1 + 1 / ((k : ℝ) + 1)) ≤ 4 := by
        calc (2 : ℝ) ^ (1 + 1 / ((k : ℝ) + 1)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le2
          _ = 4 := by norm_num
      have hrpow : ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) ≤
          4 * ((N : ℝ) + 1) ^ (1 + 1 / ((k : ℝ) + 1)) := by
        calc ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))
            ≤ (2 * ((N : ℝ) + 1)) ^ (1 + 1 / ((k : ℝ) + 1)) :=
              Real.rpow_le_rpow (by positivity) h2le hexp_pos
          _ = (2 : ℝ) ^ (1 + 1 / ((k : ℝ) + 1)) * ((N : ℝ) + 1) ^ (1 + 1 / ((k : ℝ) + 1)) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 4 * ((N : ℝ) + 1) ^ (1 + 1 / ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg (by positivity) _)
      have hC0 : (0 : ℝ) ≤ (C p k : ℝ) := Nat.cast_nonneg _
      wr_nlinarith
    wr_linarith
  have hceil : alSupEnv C p ((N : ℝ) + 1) ≤ (alEnvNat C p N : ℝ) := Nat.le_ceil _
  exact_mod_cast (show (T p N : ℝ) ≤ ((4 * alEnvNat C p N : ℕ) : ℝ) by push_cast; wr_linarith)

/-- Superadditive sum bound for `alEnvNat`: for any list of sizes `ss`,
`∑_{s ∈ ss} alEnvNat C p s ≤ alEnvNat C p (∑_{s ∈ ss} (s + 1)) + ss.length`. -/
theorem sum_alEnvNat_le {α : Type*} (C : α → ℕ → ℕ) (p : α) (ss : List ℕ) :
    (ss.map (alEnvNat C p)).sum ≤ alEnvNat C p ((ss.map (· + 1)).sum) + ss.length := by
  have hreal : ((ss.map (alEnvNat C p)).sum : ℝ) ≤
      alSupEnv C p (((ss.map (· + 1)).sum : ℕ) : ℝ) + (ss.length : ℝ) := by
    have hstep : ∀ l : List ℕ, ((l.map (alEnvNat C p)).sum : ℝ) ≤
        ((l.map fun s : ℕ => alSupEnv C p ((s : ℝ) + 1)).sum) + (l.length : ℝ) := by
      intro l; induction l with
      | nil => simp
      | cons s t ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons,
          Nat.cast_add, Nat.cast_add, Nat.cast_one]
        have hlt : (alEnvNat C p s : ℝ) ≤ alSupEnv C p ((s : ℝ) + 1) + 1 :=
          le_of_lt (Nat.ceil_lt_add_one (alSupEnv_nonneg C p (by positivity)))
        wr_linarith
    have hsum_eq : (ss.map fun s : ℕ => ((s : ℝ) + 1)).sum = (((ss.map (· + 1)).sum : ℕ) : ℝ) := by
      induction ss with
      | nil => simp
      | cons s t ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_add,
          Nat.cast_one, ih]
    have hsup := alSupEnv_sum_le C p (ss.map fun s : ℕ => ((s : ℝ) + 1)) (fun x hx => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      wr_linarith)
    rw [List.map_map] at hsup
    simp only [Function.comp_def] at hsup
    rw [hsum_eq] at hsup
    wr_linarith [hstep ss]
  have hmono : alSupEnv C p (((ss.map (· + 1)).sum : ℕ) : ℝ) ≤
      alSupEnv C p ((((ss.map (· + 1)).sum : ℕ) : ℝ) + 1) :=
    alSupEnv_mono C p (by positivity) (by wr_linarith)
  have hceil : alSupEnv C p ((((ss.map (· + 1)).sum : ℕ) : ℝ) + 1) ≤
      (alEnvNat C p ((ss.map (· + 1)).sum) : ℝ) := Nat.le_ceil _
  have hcast : ((ss.map (alEnvNat C p)).sum : ℝ) ≤
      ((alEnvNat C p ((ss.map (· + 1)).sum) + ss.length : ℕ) : ℝ) := by
    rw [Nat.cast_add]; wr_linarith
  exact_mod_cast hcast

/- Recursive `AlmostLinear` budget for Lemma 14.1 (depth `≤ a`):
given an `AlmostLinear` base cost `T_base (a, d) N` with computable witness `C_base`, we define
`rmRecBudget C_base (a, d) N` satisfying
`rmRecBudget C_base (a + 1, d) N ≥ T_base (a + 1, d) N + ∑_{i < c} rmRecBudget C_base (a, d) s_i`
whenever `c ≤ N + 1` and `∑_{i < c} (s_i + 1) ≤ (a + 3) * (N + 1)`. -/
/-- Maximum of `C_base (b, p.2) k` over `b ≤ p.1`. -/
def maxWitnessBelow (C_base : ℕ × ℕ → ℕ → ℕ) (p : ℕ × ℕ) (k : ℕ) : ℕ :=
  (List.range (p.1 + 1)).foldl (fun acc b => max acc (C_base (b, p.2) k)) 0

theorem le_maxWitnessBelow (C_base : ℕ × ℕ → ℕ → ℕ) {b a d k : ℕ} (hba : b ≤ a) :
    C_base (b, d) k ≤ maxWitnessBelow C_base (a, d) k := by
  unfold maxWitnessBelow
  have hfold : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl (fun acc x => max acc (C_base (x, d) k)) init ∧
      ∀ x ∈ l, C_base (x, d) k ≤ l.foldl (fun acc y => max acc (C_base (y, d) k)) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
    | cons y t ih =>
      intro init
      simp only [List.foldl_cons]
      have h1 := ih (max init (C_base (y, d) k))
      refine ⟨le_trans (le_max_left _ _) h1.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact le_trans (le_max_right _ _) h1.1
      · exact h1.2 x hxt
  exact (hfold (List.range (a + 1)) 0).2 b (List.mem_range.mpr (by wr_omega))

theorem maxWitnessBelow_mono (C_base : ℕ × ℕ → ℕ → ℕ) {a₁ a₂ d k : ℕ} (h : a₁ ≤ a₂) :
    maxWitnessBelow C_base (a₁, d) k ≤ maxWitnessBelow C_base (a₂, d) k := by
  unfold maxWitnessBelow
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      (∀ x ∈ l, C_base (x, d) k ≤ maxWitnessBelow C_base (a₂, d) k) →
      init ≤ maxWitnessBelow C_base (a₂, d) k →
      l.foldl (fun acc y => max acc (C_base (y, d) k)) init ≤ maxWitnessBelow C_base (a₂, d) k := by
    intro l
    induction l with
    | nil => intro init _ hi; exact hi
    | cons y t ih =>
      intro init hmem hi
      simp only [List.foldl_cons]
      exact ih _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        (max_le hi (hmem y (List.mem_cons_self ..)))
  exact hfold (List.range (a₁ + 1)) 0
    (fun x hx => le_maxWitnessBelow C_base (by have := List.mem_range.mp hx; wr_omega)) (Nat.zero_le _)

theorem computable_maxWitnessBelow {C_base : ℕ × ℕ → ℕ → ℕ} (hC : Computable₂ C_base) :
    Computable₂ (maxWitnessBelow C_base) := by
  -- Use `AlmostLinear.computable₂_maxPrefix` on `(d, k) ↦ b ↦ C_base (b, d) k`!
  have hflip : Computable₂ (fun (dk : ℕ × ℕ) (b : ℕ) => C_base (b, dk.1) dk.2) :=
    hC.comp
      (Computable.pair Computable.snd (Computable.fst.comp Computable.fst))
      (Computable.snd.comp Computable.fst)
  have hmp := computable₂_maxPrefix hflip
  have heq : ∀ (a d k : ℕ), maxWitnessBelow C_base (a, d) k =
      maxPrefix (fun (dk : ℕ × ℕ) (b : ℕ) => C_base (b, dk.1) dk.2) (d, k) (a + 1) := by
    intro a d k
    suffices h : ∀ n, (List.range n).foldl (fun acc b => max acc (C_base (b, d) k)) 0 =
        maxPrefix (fun (dk : ℕ × ℕ) (b : ℕ) => C_base (b, dk.1) dk.2) (d, k) n from h (a + 1)
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, maxPrefix]
      rw [ih]
  have hcomp : Computable (fun q : (ℕ × ℕ) × ℕ =>
      maxPrefix (fun (dk : ℕ × ℕ) (b : ℕ) => C_base (b, dk.1) dk.2) (q.1.2, q.2) (q.1.1 + 1)) :=
    hmp.comp
      (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)
      (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst) (Computable.const 1))
  exact hcomp.of_eq fun q => (heq q.1.1 q.1.2 q.2).symm

/-- Scale factor accumulated over `a` levels of recursion: `rmScale 0 = 1`,
`rmScale (a + 1) = (2 * a + 6) * rmScale a` (computable, independent of `N`). -/
def rmScale : ℕ → ℕ
  | 0 => 1
  | a + 1 => (2 * a + 6) * rmScale a

theorem one_le_rmScale (a : ℕ) : 1 ≤ rmScale a := by
  induction a with
  | zero => exact le_rfl
  | succ a ih => unfold rmScale; wr_nlinarith

theorem computable_rmScale : Computable rmScale := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => (2 * p.1 + 6) * p.2) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.fst.comp Computable.snd))
        (Computable.const 6))
      (Computable.snd.comp Computable.snd)
  have h := Computable.nat_rec Computable.id (Computable.const 1) hstep
  exact h.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [rmScale]; exact congrArg ((2 * n + 6) * ·) ih

/-- Recursive depth-`a` budget built from `alEnvNat (maxWitnessBelow C_base)`:
at level `a` on size `N`, we budget
`rmRecBudget C_base (a, d) N := 4 * (a + 1) * alEnvNat (maxWitnessBelow C_base) (a, d) (rmScale a * (N + 1)) + 8 * rmScale a * (N + 1)`. -/
noncomputable def rmRecBudget (C_base : ℕ × ℕ → ℕ → ℕ) (p : ℕ × ℕ) (N : ℕ) : ℕ :=
  4 * (p.1 + 1) * alEnvNat (maxWitnessBelow C_base) p (rmScale p.1 * (N + 1)) +
    8 * rmScale p.1 * (N + 1)

theorem rmRecBudget_base_le {T_base : ℕ × ℕ → ℕ → ℕ} {C_base : ℕ × ℕ → ℕ → ℕ}
    (hb : ∀ p N k, (T_base p N : ℝ) ≤ (C_base p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    (a d N : ℕ) :
    T_base (a, d) N ≤ 4 * alEnvNat (maxWitnessBelow C_base) (a, d) (rmScale a * (N + 1)) := by
  have h1 : T_base (a, d) N ≤ 4 * alEnvNat (maxWitnessBelow C_base) (a, d) N := by
    refine le_four_mul_alEnvNat (C := maxWitnessBelow C_base) (fun p M k => ?_) (a, d) N
    refine le_trans (hb p M k) ?_
    have hle : (C_base p k : ℝ) ≤ (maxWitnessBelow C_base p k : ℝ) :=
      Nat.cast_le.mpr (le_maxWitnessBelow C_base le_rfl)
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by positivity) _)
  have hsc : N ≤ rmScale a * (N + 1) := by
    have := one_le_rmScale a; wr_nlinarith
  exact le_trans h1 (Nat.mul_le_mul_left 4 (alEnvNat_mono _ _ hsc))

private lemma rmRecBudget_step_arith {a N sc E T_loc S_env S_sum len : ℕ}
    (hsc1 : 1 ≤ sc) (hlen : len ≤ N + 1) (hsum : S_sum ≤ (a + 3) * (N + 1))
    (hloc : T_loc ≤ 4 * E) (hsup : S_env ≤ E + len) :
    T_loc + (4 * (a + 1) * S_env + 8 * sc * S_sum) ≤
      4 * (a + 1 + 1) * E + 8 * ((2 * a + 6) * sc) * (N + 1) := by
  have h1 : 4 * (a + 1) * S_env ≤ 4 * (a + 1) * E + 4 * (a + 1) * len := by
    calc 4 * (a + 1) * S_env ≤ 4 * (a + 1) * (E + len) := Nat.mul_le_mul_left _ hsup
      _ = 4 * (a + 1) * E + 4 * (a + 1) * len := Nat.mul_add ..
  have h2 : 4 * (a + 1) * len ≤ 4 * (a + 1) * sc * (N + 1) := by
    calc 4 * (a + 1) * len ≤ 4 * (a + 1) * (N + 1) := Nat.mul_le_mul_left _ hlen
      _ = 4 * (a + 1) * (1 * (N + 1)) := by ring
      _ ≤ 4 * (a + 1) * (sc * (N + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsc1)
      _ = 4 * (a + 1) * sc * (N + 1) := by ring
  have h3 : 8 * sc * S_sum ≤ 8 * sc * ((a + 3) * (N + 1)) := Nat.mul_le_mul_left _ hsum
  have h4 : 4 * (a + 1) * sc * (N + 1) + 8 * sc * ((a + 3) * (N + 1)) ≤
      8 * ((2 * a + 6) * sc) * (N + 1) := by
    have hc : 4 * (a + 1) + 8 * (a + 3) ≤ 8 * (2 * a + 6) := by wr_omega
    calc 4 * (a + 1) * sc * (N + 1) + 8 * sc * ((a + 3) * (N + 1))
        = (4 * (a + 1) + 8 * (a + 3)) * (sc * (N + 1)) := by ring
      _ ≤ (8 * (2 * a + 6)) * (sc * (N + 1)) := Nat.mul_le_mul_right _ hc
      _ = 8 * ((2 * a + 6) * sc) * (N + 1) := by ring
  have h5 : 4 * E + 4 * (a + 1) * E = 4 * (a + 1 + 1) * E := by ring
  wr_omega

/-- **Key recursive budget inequality for Lemma 14.1:**
at level `a + 1`, the local cost `T_base (a + 1, d) N` plus the sum of `c ≤ N + 1` recursive calls
at level `a` on sizes `ss` with `∑_{s ∈ ss} (s + 1) ≤ (a + 3) * (N + 1)` fits inside
`rmRecBudget C_base (a + 1, d) N`! -/
theorem rmRecBudget_step {T_base : ℕ × ℕ → ℕ → ℕ} {C_base : ℕ × ℕ → ℕ → ℕ}
    (hb : ∀ p N k, (T_base p N : ℝ) ≤ (C_base p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    (a d N : ℕ) (ss : List ℕ)
    (hlen : ss.length ≤ N + 1)
    (hsum : (ss.map (· + 1)).sum ≤ (a + 3) * (N + 1)) :
    T_base (a + 1, d) N + (ss.map (rmRecBudget C_base (a, d))).sum ≤
      rmRecBudget C_base (a + 1, d) N := by
  have hloc := rmRecBudget_base_le hb (a + 1) d N
  have hmono_M : ∀ n, alEnvNat (maxWitnessBelow C_base) (a, d) n ≤
      alEnvNat (maxWitnessBelow C_base) (a + 1, d) n := fun n => by
    refine Nat.ceil_mono ?_
    change _ ≤ ⨅ k : ℕ, (maxWitnessBelow C_base (a + 1, d) k : ℝ) *
      ((n : ℝ) + 1) ^ (1 + 1 / ((k : ℝ) + 1))
    apply le_ciInf
    intro k
    refine le_trans (alSupEnv_le_term (maxWitnessBelow C_base) (a, d) (by positivity) k) ?_
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (maxWitnessBelow_mono C_base (Nat.le_succ a)))
      (Real.rpow_nonneg (by positivity) _)
  have hsum_rec : (ss.map (rmRecBudget C_base (a, d))).sum ≤
      4 * (a + 1) * (ss.map fun s => alEnvNat (maxWitnessBelow C_base) (a + 1, d) (rmScale a * (s + 1))).sum +
      8 * rmScale a * (ss.map (· + 1)).sum := by
    clear hloc hlen hsum
    induction ss with
    | nil => simp
    | cons s t ih =>
      simp only [List.map_cons, List.sum_cons, rmRecBudget]
      have h1 := Nat.mul_le_mul_left (4 * (a + 1)) (hmono_M (rmScale a * (s + 1)))
      have hcomb := Nat.add_le_add (Nat.add_le_add_right h1 (8 * rmScale a * (s + 1))) ih
      refine le_trans hcomb (le_of_eq ?_)
      simp only [Nat.mul_add]
      wr_omega
  have hsup := sum_alEnvNat_le (maxWitnessBelow C_base) (a + 1, d) (ss.map fun s => rmScale a * (s + 1))
  simp only [List.map_map, List.length_map, Function.comp_def] at hsup
  have harg_sum : (ss.map fun s => rmScale a * (s + 1) + 1).sum ≤ rmScale (a + 1) * (N + 1) := by
    have hsplit : ∀ l : List ℕ, (l.map fun s => rmScale a * (s + 1) + 1).sum =
        rmScale a * (l.map (· + 1)).sum + l.length := by
      intro l; induction l with
      | nil => simp
      | cons s t ih => simp [ih]; ring
    rw [hsplit]
    have h1 := one_le_rmScale a
    have hmul : rmScale a * (ss.map (· + 1)).sum ≤ rmScale a * ((a + 3) * (N + 1)) :=
      Nat.mul_le_mul_left _ hsum
    have hlen2 : ss.length ≤ rmScale a * (N + 1) :=
      le_trans hlen (le_trans (le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ h1))
    have hsc : rmScale (a + 1) * (N + 1) = (2 * a + 6) * rmScale a * (N + 1) := rfl
    have hcoef : (a + 3) + 1 ≤ 2 * a + 6 := by wr_omega
    calc rmScale a * (ss.map (· + 1)).sum + ss.length
        ≤ rmScale a * ((a + 3) * (N + 1)) + rmScale a * (N + 1) := Nat.add_le_add hmul hlen2
      _ = ((a + 3) + 1) * (rmScale a * (N + 1)) := by ring
      _ ≤ (2 * a + 6) * (rmScale a * (N + 1)) := Nat.mul_le_mul_right _ hcoef
      _ = rmScale (a + 1) * (N + 1) := by rw [hsc]; ring
  have hsup_bound := le_trans hsup
    (Nat.add_le_add_right (alEnvNat_mono (maxWitnessBelow C_base) (a + 1, d) harg_sum) ss.length)
  have hfinal := rmRecBudget_step_arith (one_le_rmScale a) hlen hsum hloc hsup_bound
  have hgoal_eq : rmRecBudget C_base (a + 1, d) N =
      4 * (a + 1 + 1) * alEnvNat (maxWitnessBelow C_base) (a + 1, d) (rmScale (a + 1) * (N + 1)) +
        8 * ((2 * a + 6) * rmScale a) * (N + 1) := by
    unfold rmRecBudget; rfl
  rw [hgoal_eq]
  exact le_trans (Nat.add_le_add_left hsum_rec _) hfinal

/-- `rmRecBudget C_base` is **`AlmostLinear`** whenever `C_base` is `Computable₂`! -/
theorem almostLinear_rmRecBudget {C_base : ℕ × ℕ → ℕ → ℕ} (hC : Computable₂ C_base) :
    AlmostLinear (rmRecBudget C_base) := by
  have hM : Computable₂ (maxWitnessBelow C_base) := computable_maxWitnessBelow hC
  have hEnv : AlmostLinear (alEnvNat (maxWitnessBelow C_base)) := alEnvNat_almostLinear hM
  have hScale : Computable (fun p : ℕ × ℕ => rmScale p.1) :=
    computable_rmScale.comp Computable.fst
  have hScaled : AlmostLinear (fun (p : ℕ × ℕ) N =>
      alEnvNat (maxWitnessBelow C_base) p (rmScale p.1 * N + rmScale p.1)) :=
    AlmostLinear.comp_size_linear hScale hScale hEnv
  have hMul : AlmostLinear (fun (p : ℕ × ℕ) N =>
      4 * (p.1 + 1) * alEnvNat (maxWitnessBelow C_base) p (rmScale p.1 * N + rmScale p.1)) :=
    AlmostLinear.mul_left
      (Primrec.nat_mul.to_comp.comp (Computable.const 4)
        (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 1)))
      hScaled
  have hLin : AlmostLinear (fun (p : ℕ × ℕ) N => 8 * rmScale p.1 * N + 8 * rmScale p.1) :=
    AlmostLinear.linear
      (Primrec.nat_mul.to_comp.comp (Computable.const 8) hScale)
      (Primrec.nat_mul.to_comp.comp (Computable.const 8) hScale)
  refine AlmostLinear.of_le (fun p N => ?_) (AlmostLinear.add hMul hLin)
  unfold rmRecBudget
  have h1 : rmScale p.1 * (N + 1) = rmScale p.1 * N + rmScale p.1 := by ring
  have h2 : 8 * rmScale p.1 * (N + 1) = 8 * rmScale p.1 * N + 8 * rmScale p.1 := by ring
  rw [h1, h2]

end MinorDecomp
