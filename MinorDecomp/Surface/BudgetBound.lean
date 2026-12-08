module

public import MinorDecomp.Surface.SurfaceProg
public import MinorDecomp.Surface.BoundsAlgo
import MinorDecomp.Wram.FastArithHook

/-!
# The budget of the program of Lemma 10.1 is almost linear

The module contract of Lemma 10.1 (Section 2, "Module contracts", and `lem:r5g-local`) asks for an
algorithm that runs in almost-linear time for each fixed `H`. The program of Lemma 10.1
(`lemma101Spec`, `Surface/SurfaceProg.lean`) runs in time and memory `surfMainBud F T_D c1 H L` on
an input of length `L`. This file shows that this budget, with the costs of the contracts it calls,
is almost linear in `L` (`AlmostLinear`, `Drivers/AlmostLinear.lean`), with constants computable
from the words of `H`.

The budget has two parts.
* Step 1 computes `D`, the mesh order `M`, the sizes `s_j`, `σ` and the output of Lemma 13.1. The
  costs of these steps depend only on `H`, except Lemma 13.1, whose cost is linear in `L`. So
  the main work here is to show that these costs are computable from the words of `H`
  (`surfComputable_surfFixOf`, `surfComputable_meshOrderCostOf`). The tactic `surf_comp` does
  this bookkeeping.
* The stages run `h = C(p, 2)` rounds, where `p = |V(H)|`. A round on words of length `N` costs
  an almost-linear amount `A N` and leaves words of almost-linear length `g N` for the next
  round (`surfStageA`, `stNextN`). The composition of a fixed number of almost-linear maps is
  almost linear (`almostLinear_surfStageRec`). The exponent grows from `1 + δ` to at most
  `(1 + δ)^h ≤ 1 + (2^h - 1) δ`, so we start from `δ = 1 / (2^h (j + 1))` to end with
  `1 + 1 / (j + 1)`.

The letter tests of a round call the restriction test of Lemma 10.4 on rows of width `r`. We bound
their cost by the budget `lemma104Budget` of Lemma 10.4 at order `2r` (`surfCropEnv_le`), which
is almost linear (`almostLinear_lemma104Budget`).

Main results:
* `almostLinear_surfMainBudOf`: `surfMainBudOf F T_D c1` is almost linear, where
  `surfMainBud F T_D c1 H L = surfMainBudOf F T_D c1 H.encode L` (`surfMainBud_eq_of`).
* `surfComputable_boundsCost`: the cost of the bound evaluator (`surfBoundsSpec`) is computable
  from the words of `H`.
* `AlmostLinear.surf_threshold`: an almost-linear bound is at most `(N + 2)^3` at every size up
  to `N`, once `N` is past a computable threshold.
-/

@[expose] public section

namespace MinorDecomp

open Real

/-- A computable function of three numbers, applied to computable functions, is computable. -/
theorem surfComp₃ {α : Type*} [Primcodable α] {f : ℕ → ℕ → ℕ → ℕ} {a b c : α → ℕ}
    (hf : Computable (fun x : ℕ × ℕ × ℕ => f x.1 x.2.1 x.2.2)) (ha : Computable a)
    (hb : Computable b) (hc : Computable c) : Computable (fun y => f (a y) (b y) (c y)) :=
  hf.comp (ha.pair (hb.pair hc))

/-- A computable function of four numbers, applied to computable functions, is computable. -/
theorem surfComp₄ {α : Type*} [Primcodable α] {f : ℕ → ℕ → ℕ → ℕ → ℕ} {a b c d : α → ℕ}
    (hf : Computable (fun x : (ℕ × ℕ × ℕ) × ℕ => f x.1.1 x.1.2.1 x.1.2.2 x.2))
    (ha : Computable a) (hb : Computable b) (hc : Computable c) (hd : Computable d) :
    Computable (fun y => f (a y) (b y) (c y) (d y)) :=
  hf.comp ((ha.pair (hb.pair hc)).pair hd)

/-- The identity is computable, stated as a lambda for `surf_comp`. -/
theorem surfComputable_id {α : Type*} [Primcodable α] : Computable (fun a : α => a) :=
  Computable.id

/-- Proves `Computable f` for `f` built from arithmetic, pairs, projections, constants, sums
`sumUpTo` and the functions of the computable hypotheses in the context. -/
syntax "surf_comp" : tactic
macro_rules
  | `(tactic| surf_comp) => `(tactic|
    first
    | with_reducible exact Computable.const _
    | with_reducible exact surfComputable_id
    | with_reducible exact Computable.fst
    | with_reducible exact Computable.snd
    | with_reducible assumption
    | (with_reducible refine Primrec.nat_add.to_comp.comp ?_ ?_) <;> surf_comp
    | (with_reducible refine Primrec.nat_mul.to_comp.comp ?_ ?_) <;> surf_comp
    | (with_reducible refine Primrec.nat_sub.to_comp.comp ?_ ?_) <;> surf_comp
    | (with_reducible refine Primrec.nat_div.to_comp.comp ?_ ?_) <;> surf_comp
    | (with_reducible refine Primrec.nat_max.to_comp.comp ?_ ?_) <;> surf_comp
    | (with_reducible refine Primrec.nat_min.to_comp.comp ?_ ?_) <;> surf_comp
    | (with_reducible refine (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp ?_ ?_) <;>
        surf_comp
    | (with_reducible refine Computable.fst.comp ?_) <;> surf_comp
    | (with_reducible refine Computable.snd.comp ?_) <;> surf_comp
    | (with_reducible refine Computable.pair ?_ ?_) <;> surf_comp
    | (with_reducible refine computable_sumUpTo ?_ ?_) <;> (try dsimp only [Computable₂]) <;>
        surf_comp
    | (with_reducible refine surfComp₄ (by assumption) ?_ ?_ ?_ ?_) <;> surf_comp
    | (with_reducible refine surfComp₃ (by assumption) ?_ ?_ ?_) <;> surf_comp
    | (with_reducible refine Computable₂.comp (by assumption) ?_ ?_) <;> surf_comp
    | (with_reducible refine Computable.comp (by assumption) ?_) <;> surf_comp)

/-- A sum over `range n` is `sumUpTo`. -/
theorem surf_sum_range_eq (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = sumUpTo f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, sumUpTo]

section StageRec

variable {α : Type*} [Primcodable α]

/-- A budget defined by recursion on the steps left: `S 0 N = c₀`, and
`S (k + 1) N = A k N + S k (g k N)`. -/
def surfStageRec (c₀ : α → ℕ) (A g : α × ℕ → ℕ → ℕ) (a : α) : ℕ → ℕ → ℕ
  | 0, _ => c₀ a
  | k + 1, N => A (a, k) N + surfStageRec c₀ A g a k (g (a, k) N)

/-- `(1 + x)^k ≤ 1 + (2^k - 1) x` for `0 ≤ x ≤ 1`. -/
theorem surf_one_add_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + ((2 : ℝ) ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    calc (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := pow_succ _ _
      _ ≤ (1 + ((2 : ℝ) ^ k - 1) * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right ih (by wr_linarith)
      _ ≤ 1 + ((2 : ℝ) ^ (k + 1) - 1) * x := by
          rw [pow_succ]
          wr_nlinarith [mul_nonneg (sub_nonneg.mpr h2k) (mul_nonneg h0 (sub_nonneg.mpr h1))]

omit [Primcodable α] in
/-- The main estimate behind `almostLinear_surfStageRec`: if `N + 2 ≤ P (M + 2)^E`, then after
`i` rounds the budget is at most a constant times `(M + 2)^(E (1 + δ)^i)`. -/
private theorem surfStageRec_le {c₀ : α → ℕ} {A g : α × ℕ → ℕ → ℕ}
    (a : α) (k j' : ℕ) (cA cg : ℕ)
    (hA : ∀ i < k, ∀ N, (A (a, i) N : ℝ) ≤ cA * ((N : ℝ) + 2) ^ (1 + 1 / ((j' : ℝ) + 1)))
    (hg : ∀ i < k, ∀ N, (g (a, i) N : ℝ) ≤ cg * ((N : ℝ) + 2) ^ (1 + 1 / ((j' : ℝ) + 1)))
    (M : ℕ) :
    ∀ i ≤ k, ∀ (N : ℕ) (P : ℕ) (E : ℝ), 1 ≤ P → 1 ≤ E →
      ((N : ℝ) + 2) ≤ P * ((M : ℝ) + 2) ^ E →
      (surfStageRec c₀ A g a i N : ℝ) ≤
        ((c₀ a : ℝ) + i * cA * (((cg + 2) * P : ℕ) : ℝ) ^ (2 ^ (i + 1))) *
          ((M : ℝ) + 2) ^ (E * (1 + 1 / ((j' : ℝ) + 1)) ^ i) := by
  wr_set δ : ℝ := 1 / ((j' : ℝ) + 1) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]; wr_linarith [Nat.cast_nonneg (α := ℝ) j']
  have hM1 : (1 : ℝ) ≤ (M : ℝ) + 2 := by wr_linarith [Nat.cast_nonneg (α := ℝ) M]
  intro i
  induction i with
  | zero =>
    intro _ N P E _ hE _
    simp only [surfStageRec, pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
    have : (1 : ℝ) ≤ ((M : ℝ) + 2) ^ E := Real.one_le_rpow hM1 (by wr_linarith)
    wr_nlinarith [Nat.cast_nonneg (α := ℝ) (c₀ a)]
  | succ i ih =>
    intro hik N P E hP hE hN
    have hi : i < k := by wr_omega
    wr_set X : ℝ := ((M : ℝ) + 2) ^ E with hX
    have hX1 : (1 : ℝ) ≤ X := Real.one_le_rpow hM1 (by wr_linarith)
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    have hN0 : (0 : ℝ) ≤ (N : ℝ) + 2 := by positivity
    -- `(N + 2)^(1 + δ) ≤ P^2 X^(1 + δ)`
    have hpow : ((N : ℝ) + 2) ^ (1 + δ) ≤ (P : ℝ) ^ 2 * ((M : ℝ) + 2) ^ (E * (1 + δ)) := by
      calc ((N : ℝ) + 2) ^ (1 + δ) ≤ ((P : ℝ) * X) ^ (1 + δ) :=
            Real.rpow_le_rpow hN0 hN (by wr_linarith)
        _ = (P : ℝ) ^ (1 + δ) * X ^ (1 + δ) := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (P : ℝ) ^ (2 : ℝ) * X ^ (1 + δ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le hP1 (by wr_linarith)
        _ = (P : ℝ) ^ 2 * ((M : ℝ) + 2) ^ (E * (1 + δ)) := by
            rw [hX, ← Real.rpow_mul (by positivity), Real.rpow_two]
    -- the exponent after one more step
    have hexp_le : E * (1 + δ) ≤ E * (1 + δ) ^ (i + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by wr_linarith)
      calc 1 + δ = (1 + δ) ^ 1 := (pow_one _).symm
        _ ≤ (1 + δ) ^ (i + 1) := pow_le_pow_right₀ (by wr_linarith) (by wr_omega)
    have hXe : ((M : ℝ) + 2) ^ (E * (1 + δ)) ≤ ((M : ℝ) + 2) ^ (E * (1 + δ) ^ (i + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hM1 hexp_le
    -- the next input
    wr_set P' : ℕ := (cg + 2) * P ^ 2 with hP'
    have hP'1 : 1 ≤ P' := by
      rw [hP']; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hE' : 1 ≤ E * (1 + δ) := by wr_nlinarith
    have hgN : ((g (a, i) N : ℕ) : ℝ) + 2 ≤ P' * ((M : ℝ) + 2) ^ (E * (1 + δ)) := by
      have h1 := hg i hi N
      have hY1 : (1 : ℝ) ≤ ((M : ℝ) + 2) ^ (E * (1 + δ)) := Real.one_le_rpow hM1 (by wr_linarith)
      have hPP : (1 : ℝ) ≤ (P : ℝ) ^ 2 := one_le_pow₀ hP1
      rw [hP']; push_cast
      wr_nlinarith [Nat.cast_nonneg (α := ℝ) cg, mul_le_mul_of_nonneg_left hpow
        (Nat.cast_nonneg (α := ℝ) cg)]
    have hrec := ih (by wr_omega) (g (a, i) N) P' (E * (1 + δ)) hP'1 hE' hgN
    -- the constants
    have hcP1 : (1 : ℝ) ≤ (((cg + 2) * P : ℕ) : ℝ) := by
      push_cast; wr_nlinarith [Nat.cast_nonneg (α := ℝ) cg]
    have hkeyN : ((cg + 2) * P') ^ (2 ^ (i + 1)) = ((cg + 2) * P) ^ (2 ^ (i + 1 + 1)) := by
      rw [show (cg + 2) * P' = ((cg + 2) * P) ^ 2 by rw [hP']; ring, ← pow_mul]
      congr 1
      ring
    have hkey : ((((cg + 2) * P' : ℕ) : ℝ)) ^ (2 ^ (i + 1)) =
        (((cg + 2) * P : ℕ) : ℝ) ^ (2 ^ (i + 1 + 1)) := by
      rw [← Nat.cast_pow, hkeyN, Nat.cast_pow]
    have hP2 : (P : ℝ) ^ 2 ≤ (((cg + 2) * P : ℕ) : ℝ) ^ (2 ^ (i + 1 + 1)) := by
      calc (P : ℝ) ^ 2 ≤ (((cg + 2) * P : ℕ) : ℝ) ^ 2 := by
            apply pow_le_pow_left₀ (by positivity)
            push_cast; wr_nlinarith [Nat.cast_nonneg (α := ℝ) cg]
        _ ≤ (((cg + 2) * P : ℕ) : ℝ) ^ (2 ^ (i + 1 + 1)) := by
            apply pow_le_pow_right₀ hcP1
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (i + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
    have hexp_eq : E * (1 + δ) * (1 + δ) ^ i = E * (1 + δ) ^ (i + 1) := by ring
    rw [hkey, hexp_eq] at hrec
    have hAN := hA i hi N
    simp only [surfStageRec]
    rw [Nat.cast_add]
    wr_set Y : ℝ := ((M : ℝ) + 2) ^ (E * (1 + δ) ^ (i + 1))
    wr_set Q : ℝ := (((cg + 2) * P : ℕ) : ℝ) ^ (2 ^ (i + 1 + 1))
    have hY0 : 0 ≤ Y := by positivity
    have hcA0 : (0 : ℝ) ≤ cA := Nat.cast_nonneg _
    have hAY : (A (a, i) N : ℝ) ≤ cA * Q * Y := by
      calc (A (a, i) N : ℝ) ≤ cA * ((N : ℝ) + 2) ^ (1 + δ) := hAN
        _ ≤ cA * ((P : ℝ) ^ 2 * ((M : ℝ) + 2) ^ (E * (1 + δ))) :=
            mul_le_mul_of_nonneg_left hpow hcA0
        _ ≤ cA * (Q * Y) := by
            apply mul_le_mul_of_nonneg_left _ hcA0
            exact mul_le_mul hP2 hXe (by positivity) (by positivity)
        _ = cA * Q * Y := by ring
    have : ((c₀ a : ℝ) + ((i + 1 : ℕ) : ℝ) * cA * Q) * Y =
        cA * Q * Y + ((c₀ a : ℝ) + (i : ℝ) * cA * Q) * Y := by push_cast; ring
    wr_linarith

/-- The exponent `j'` with `j' + 1 = 2^k (j + 1)`, used for `k` steps and target `j`. -/
def surfStageRecIdx (k j : ℕ) : ℕ := 2 ^ k * (j + 1) - 1

/-- The constant of `almostLinear_surfStageRec`. -/
def surfStageRecConst (c₀ : α → ℕ) (CA Cg : α × ℕ → ℕ → ℕ) (q : α × ℕ) (j : ℕ) : ℕ :=
  c₀ q.1 + q.2 * sumUpTo (fun i => CA (q.1, i) (surfStageRecIdx q.2 j)) q.2 *
    (sumUpTo (fun i => Cg (q.1, i) (surfStageRecIdx q.2 j)) q.2 + 2) ^ (2 ^ (q.2 + 1))

/-- A budget given by `k` rounds, each with an almost-linear cost `A` and an almost-linear new
size `g`, is almost linear in the size, for each fixed number `k` of rounds. -/
theorem almostLinear_surfStageRec {c₀ : α → ℕ} {A g : α × ℕ → ℕ → ℕ} (hc₀ : Computable c₀)
    (hA : AlmostLinear A) (hg : AlmostLinear g) :
    AlmostLinear (fun (q : α × ℕ) N => surfStageRec c₀ A g q.1 q.2 N) := by
  obtain ⟨CA, hCA, hAb⟩ := hA
  obtain ⟨Cg, hCg, hgb⟩ := hg
  refine ⟨surfStageRecConst c₀ CA Cg, ?_, fun q N j => ?_⟩
  · have hidx : Computable (fun x : (α × ℕ) × ℕ => surfStageRecIdx x.1.2 x.2) := by
      unfold surfStageRecIdx
      exact Primrec.nat_sub.to_comp.comp (Primrec.nat_mul.to_comp.comp
        ((Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Computable.const 2)
          (Computable.snd.comp Computable.fst))
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1))) (Computable.const 1)
    have hsA : Computable (fun x : (α × ℕ) × ℕ =>
        sumUpTo (fun i => CA (x.1.1, i) (surfStageRecIdx x.1.2 x.2)) x.1.2) := by
      refine computable_sumUpTo ?_ (Computable.snd.comp Computable.fst)
      exact hCA.comp (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
        Computable.snd) (hidx.comp Computable.fst)
    have hsg : Computable (fun x : (α × ℕ) × ℕ =>
        sumUpTo (fun i => Cg (x.1.1, i) (surfStageRecIdx x.1.2 x.2)) x.1.2) := by
      refine computable_sumUpTo ?_ (Computable.snd.comp Computable.fst)
      exact hCg.comp (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
        Computable.snd) (hidx.comp Computable.fst)
    unfold surfStageRecConst
    exact Primrec.nat_add.to_comp.comp (hc₀.comp (Computable.fst.comp Computable.fst))
      (Primrec.nat_mul.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.fst) hsA)
        ((Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp
          (Primrec.nat_add.to_comp.comp hsg (Computable.const 2))
          ((Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Computable.const 2)
            (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst)
              (Computable.const 1)))))
  · obtain ⟨a, k⟩ := q
    wr_set j' := surfStageRecIdx k j with hj'
    wr_set cA := sumUpTo (fun i => CA (a, i) j') k
    wr_set cg := sumUpTo (fun i => Cg (a, i) j') k
    have hA' : ∀ i < k, ∀ N, (A (a, i) N : ℝ) ≤ cA * ((N : ℝ) + 2) ^ (1 + 1 / ((j' : ℝ) + 1)) :=
      fun i hi N => le_trans (hAb (a, i) N j') (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_sumUpTo (fun i => CA (a, i) j') hi) (by positivity))
    have hg' : ∀ i < k, ∀ N, (g (a, i) N : ℝ) ≤ cg * ((N : ℝ) + 2) ^ (1 + 1 / ((j' : ℝ) + 1)) :=
      fun i hi N => le_trans (hgb (a, i) N j') (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_sumUpTo (fun i => Cg (a, i) j') hi) (by positivity))
    have hmain := surfStageRec_le (c₀ := c₀) a k j' cA cg hA' hg' N k le_rfl N 1 1 le_rfl le_rfl
      (by rw [Real.rpow_one]; push_cast; wr_linarith)
    have hj'1 : ((j' : ℝ) + 1) = (2 : ℝ) ^ k * ((j : ℝ) + 1) := by
      have h1 : 1 ≤ 2 ^ k * (j + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have : j' + 1 = 2 ^ k * (j + 1) := by rw [hj', surfStageRecIdx]; wr_omega
      exact_mod_cast this
    wr_set δ : ℝ := 1 / ((j' : ℝ) + 1) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hδ1 : δ ≤ 1 := by
      rw [hδ, div_le_one (by positivity)]; wr_linarith [Nat.cast_nonneg (α := ℝ) j']
    have hexp : 1 * (1 + δ) ^ k ≤ 1 + 1 / ((j : ℝ) + 1) := by
      rw [one_mul]
      refine le_trans (surf_one_add_pow_le hδ0 hδ1 k) ?_
      have h2k : (0 : ℝ) < 2 ^ k := by positivity
      have hkey : ((2 : ℝ) ^ k - 1) * δ ≤ 1 / ((j : ℝ) + 1) := by
        rw [hδ, hj'1, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        wr_nlinarith [Nat.cast_nonneg (α := ℝ) j]
      wr_linarith
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 2 := by wr_linarith [Nat.cast_nonneg (α := ℝ) N]
    refine le_trans hmain ?_
    have hpow := Real.rpow_le_rpow_of_exponent_le hN1 hexp
    have hc : ((c₀ a : ℝ) + k * cA * (((cg + 2) * 1 : ℕ) : ℝ) ^ (2 ^ (k + 1))) =
        (surfStageRecConst c₀ CA Cg (a, k) j : ℝ) := by
      simp only [surfStageRecConst, mul_one]; push_cast; ring
    rw [hc]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)

end StageRec

/-- The rows that a letter of width `r` writes for the restriction test have at most `18 r + 4`
words. -/
theorem surfRowsLen_le (ℓ : SurfaceLetter) (r : ℕ) : rowsLen ℓ r ≤ 18 * r + 4 := by
  have hP : (surfaceWordPairs [ℓ] r).length ≤ 2 * r := by
    have h := surfaceWordPairs_length [ℓ] r
    have hb : SurfaceWord.blockCount [ℓ] ≤ 4 := by
      cases ℓ
      · rw [SurfaceWord.blockCount_cons_handle]; simp [SurfaceWord.blockCount,
          SurfaceWord.numHandles, SurfaceWord.numCrosscaps]
      · rw [SurfaceWord.blockCount_cons_crosscap]; simp [SurfaceWord.blockCount,
          SurfaceWord.numHandles, SurfaceWord.numCrosscaps]
    wr_nlinarith
  have hU : (matchingUnused (4 * r) (surfaceWordPairs [ℓ] r)).length ≤ 4 * r := by
    unfold matchingUnused
    exact (List.length_filter_le _ _).trans (by simp)
  simp only [rowsLen, List.map_cons, List.map_nil, encodeConcreteRows, ConcreteRow.encode,
    matchingConcreteRow, Graph.encode, encPairs, encLists, List.length_cons, List.length_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_flatMap, List.map_append,
    List.sum_append, List.map_map, List.length_nil]
  simp [Function.comp_def, encList]
  wr_omega

/-- The budget of the restriction test grows with the number of rows, the length of the rows and the
size. -/
theorem surfCropTestBudget_mono {T : ℕ × ℕ → ℕ → ℕ} {a K K' rl rl' s s' : ℕ} (hK : K ≤ K')
    (hrl : rl ≤ rl') (hs : s ≤ s') :
    cropTestBudget T a K rl s ≤ cropTestBudget T a K' rl' s' := by
  have hmb : maxBudget T (a, 0) (s + rl) ≤ maxBudget T (a, 0) (s' + rl') :=
    maxBudget_mono (by wr_omega)
  unfold cropTestBudget pairsBudget buildCropGraphCost trimWorkSpace trimOutSpace
    trimWitnessToPathsCost remapTxEdgesCost encodeMatchingRowsCost
  gcongr

/-- The restriction tests of the two letters of width `r` cost at most twice the budget of Lemma
10.4 at order `2r` and size `2N`. -/
theorem surfCropEnv_le (T : ℕ × ℕ → ℕ → ℕ) (r N : ℕ) :
    cropEnv T r N ≤ 2 * lemma104Budget T (2 * r) (2 * N) := by
  have hf1 : 1 ≤ Nat.factorial (2 * r) := Nat.factorial_pos _
  have hf2 : 2 * r ≤ Nat.factorial (2 * r) := Nat.self_le_factorial _
  have hcap : ∀ ℓ, rowsLen ℓ r ≤ crookedRowsCap (2 * r) := by
    intro ℓ
    refine le_trans (surfRowsLen_le ℓ r) ?_
    unfold crookedRowsCap
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · wr_nlinarith
  have hone : ∀ ℓ sz, sz < 2 * N + 1 →
      cropTestBudget T (4 * r) 1 (rowsLen ℓ r) sz ≤ lemma104Budget T (2 * r) (2 * N) := by
    intro ℓ sz hsz
    unfold lemma104Budget
    rw [show 2 * (2 * r) = 4 * r by ring]
    have := surfCropTestBudget_mono (T := T) (a := 4 * r) hf1 (hcap ℓ) (show sz ≤ 2 * N by wr_omega)
    wr_omega
  unfold cropEnv
  refine Finset.sup_le fun sz hsz => ?_
  have h1 := hone .handle sz (Finset.mem_range.mp hsz)
  have h2 := hone .crosscap sz (Finset.mem_range.mp hsz)
  wr_omega


section Stage

variable (F : SurfFns)

/-- The time of the sizes is a sum over the steps. -/
private theorem surfSizeTime_sum (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) (p D M k : ℕ) :
    surfSizeTime m T_m p D M k =
      50 + sumUpTo (fun i => surfStepTime T_m p D (surfaceSizeFrom m p D M i) + 50) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [surfSizeTime, ih, sumUpTo]; wr_omega

/-- The memory of the sizes is a sum over the steps. -/
private theorem surfSizeSpace_sum (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) (p D M k : ℕ) :
    surfSizeSpace m T_m p D M k =
      1 + sumUpTo (fun i => 1 + surfStepSpace T_m p D (surfaceSizeFrom m p D M i)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [surfSizeSpace, ih, sumUpTo]; wr_omega

variable {F}

/-- The size `n` of the next stage is computable in `(p, M, k)`. -/
theorem surfComputable_stN (hm : Computable₂ F.m) (hD : Computable F.D) :
    Computable (fun x : ℕ × ℕ × ℕ => stN F.m F.D x.1 x.2.1 x.2.2) := by
  have hsz := computable_surfaceSizeFrom hm
  simp only [stN, surfaceD]
  surf_comp

/-- The budget `B` of Lemma 10.5 at a stage is computable in `(p, M, k)`. -/
theorem surfComputable_stB (hm : Computable₂ F.m) (hD : Computable F.D) :
    Computable (fun x : ℕ × ℕ × ℕ => stB F.m F.D x.1 x.2.1 x.2.2) := by
  have hN := surfComputable_stN hm hD
  have hcb := computable_crossingBudget
  simp only [stB, stR, surfaceD]
  surf_comp

/-- The width `r` of the letters at a stage is computable in `(p, M, k)`. -/
theorem surfComputable_stR (hm : Computable₂ F.m) (hD : Computable F.D) :
    Computable (fun x : ℕ × ℕ × ℕ => stR F.m F.D x.1 x.2.1 x.2.2) := by
  have hN := surfComputable_stN hm hD
  simp only [stR, surfaceD]
  surf_comp

example (hD : Computable F.D) : Computable (fun x : ℕ => max (F.D x) 1) := by
  surf_comp

example (hD : Computable F.D) : Computable (fun x : ℕ × ℕ => max (F.D x.1) 1) := by
  surf_comp

set_option maxRecDepth 20000 in
/-- The cost of the values of a stage is computable in `(p, M, k)`. -/
theorem surfComputable_stageFix (hm : Computable₂ F.m) (hD : Computable F.D)
    (hTm : Computable F.T_m) : Computable (fun x : ℕ × ℕ × ℕ => stageFix F x.1 x.2.1 x.2.2) := by
  have hN := surfComputable_stN hm hD
  have hB := surfComputable_stB hm hD
  have hsz := computable_surfaceSizeFrom hm
  have hst := (computable_surfStep_cost hTm).1
  have hss := (computable_surfStep_cost hTm).2
  simp only [stageFix, surfSizeTime_sum, surfSizeSpace_sum, surfExp, surfaceD]
  surf_comp

/-- The time and memory of one stage with `k + 1` steps left whose words have length at most
`N`, without the stages after it. Here `q = ((p, M), k)`. -/
noncomputable def surfStageA (F : SurfFns) (q : (ℕ × ℕ) × ℕ) (N : ℕ) : ℕ :=
  stageFix F q.1.1 q.1.2 q.2 + 2 * letB F.T_RM (stR F.m F.D q.1.1 q.1.2 q.2) N +
    fillBud (monoSize2 F.FB (q.1.1, stB F.m F.D q.1.1 q.1.2 q.2) N) F.cPaste N +
    hitBud F.c107 F.cPaste q.1.1 (stN F.m F.D q.1.1 q.1.2 q.2) (stHitN F q.1.1 q.1.2 q.2 N) + 500

/-- `stageBud` is a budget given by rounds: each stage costs `surfStageA` and passes words of
length `stNextN` to the next stage. -/
theorem stageBud_eq_surfStageRec (F : SurfFns) (p M k N : ℕ) :
    stageBud F p M k N = surfStageRec (fun _ => 20) (surfStageA F)
      (fun q N => stNextN F q.1.1 q.1.2 q.2 N) (p, M) k N := by
  induction k generalizing N with
  | zero => rfl
  | succ k ih => simp only [stageBud, surfStageRec, surfStageA, ih]; wr_omega

/-- The slope of `hitBud` in its last argument. -/
def surfHitA (c107 : ℕ × ℕ → ℕ) (cPaste p n : ℕ) : ℕ :=
  400 + 800 * c107 (p, n) + 800 * cPaste + 800 * cPaste * c107 (p, n)

/-- The constant term of `hitBud`. -/
def surfHitB (c107 : ℕ × ℕ → ℕ) (cPaste p n : ℕ) : ℕ :=
  400 * n + 400 * c107 (p, n) * (n + 1) + 400 * cPaste * (c107 (p, n) * (n + 1) + 1) + 1000

/-- `hitBud` is linear in its last argument. -/
theorem hitBud_eq_surfHit (c107 : ℕ × ℕ → ℕ) (cPaste p n N : ℕ) :
    hitBud c107 cPaste p n N = surfHitA c107 cPaste p n * N + surfHitB c107 cPaste p n := by
  unfold hitBud hitX surfHitA surfHitB
  ring

/-- The test of a letter costs an almost-linear amount, for widths `r` computable in the
parameter. -/
theorem almostLinear_letB {T : ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear (lemma104Budget T))
    {r : (ℕ × ℕ) × ℕ → ℕ} (hr : Computable r) :
    AlmostLinear (fun q N => letB T (r q) N) := by
  have h104 : AlmostLinear (fun q N => lemma104Budget T (2 * r q) (2 * N + 0)) :=
    (hT.comp_param (show Computable (fun q => 2 * r q) by surf_comp)).comp_size_linear
      (Computable.const 2) (Computable.const 0)
  have hlin : AlmostLinear (fun q N => 120 * N + (300 * r q + 500)) :=
    AlmostLinear.linear (Computable.const 120) (by surf_comp)
  refine AlmostLinear.of_le (fun q N => ?_) (hlin.add (h104.const_mul 2))
  have := surfCropEnv_le T (r q) N
  simp only [letB, Nat.add_zero]
  wr_omega

/-- The bound on the words and the linkage at a hit is almost linear. -/
theorem almostLinear_stHitN (hm : Computable₂ F.m) (hD : Computable F.D)
    (h104 : AlmostLinear (lemma104Budget F.T_RM)) :
    AlmostLinear (fun (q : (ℕ × ℕ) × ℕ) N => stHitN F q.1.1 q.1.2 q.2 N) := by
  have hR := surfComputable_stR (F := F) hm hD
  have hL := almostLinear_letB h104 (r := fun q : (ℕ × ℕ) × ℕ => stR F.m F.D q.1.1 q.1.2 q.2)
    (by surf_comp)
  refine AlmostLinear.of_le (fun q N => ?_) ((AlmostLinear.linear_nat 1 0).add hL)
  simp only [stHitN]
  wr_omega

/-- The bound on the words of the next stage is almost linear. -/
theorem almostLinear_stNextN (hm : Computable₂ F.m) (hD : Computable F.D)
    (hc107 : Computable F.c107) (h104 : AlmostLinear (lemma104Budget F.T_RM)) :
    AlmostLinear (fun (q : (ℕ × ℕ) × ℕ) N => stNextN F q.1.1 q.1.2 q.2 N) := by
  have hN := surfComputable_stN (F := F) hm hD
  have hY := almostLinear_stHitN hm hD h104
  have hA : Computable (fun q : (ℕ × ℕ) × ℕ =>
      surfHitA F.c107 F.cPaste q.1.1 (stN F.m F.D q.1.1 q.1.2 q.2)) := by
    simp only [surfHitA]; surf_comp
  have hB : Computable (fun q : (ℕ × ℕ) × ℕ =>
      surfHitB F.c107 F.cPaste q.1.1 (stN F.m F.D q.1.1 q.1.2 q.2)) := by
    simp only [surfHitB]; surf_comp
  refine AlmostLinear.of_le (fun q N => ?_)
    ((AlmostLinear.mul_left hA hY).add (AlmostLinear.of_computable_const hB))
  simp only [stNextN, hitBud_eq_surfHit]
  exact le_rfl

/-- The cost of one stage, without the stages after it, is almost linear. -/
theorem almostLinear_surfStageA (hm : Computable₂ F.m) (hD : Computable F.D)
    (hTm : Computable F.T_m) (hc107 : Computable F.c107) (hFB : AlmostLinear F.FB)
    (h104 : AlmostLinear (lemma104Budget F.T_RM)) : AlmostLinear (surfStageA F) := by
  have hN := surfComputable_stN (F := F) hm hD
  have hR := surfComputable_stR (F := F) hm hD
  have hB := surfComputable_stB (F := F) hm hD
  have hfix := surfComputable_stageFix (F := F) hm hD hTm
  have hfix' : AlmostLinear (fun (q : (ℕ × ℕ) × ℕ) (_ : ℕ) => stageFix F q.1.1 q.1.2 q.2 + 500) :=
    AlmostLinear.of_computable_const (by surf_comp)
  have hL := almostLinear_letB h104 (r := fun q : (ℕ × ℕ) × ℕ => stR F.m F.D q.1.1 q.1.2 q.2)
    (by surf_comp)
  have hX : AlmostLinear (fun (q : (ℕ × ℕ) × ℕ) N =>
      monoSize2 F.FB (q.1.1, stB F.m F.D q.1.1 q.1.2 q.2) N) :=
    (almostLinear_monoSize2 hFB).comp_param (by surf_comp)
  have hfill : AlmostLinear (fun (q : (ℕ × ℕ) × ℕ) N =>
      fillBud (monoSize2 F.FB (q.1.1, stB F.m F.D q.1.1 q.1.2 q.2) N) F.cPaste N) := by
    refine AlmostLinear.of_le (fun q N => ?_)
      ((AlmostLinear.linear_nat (400 + 800 * F.cPaste) (400 * F.cPaste + 1000)).add
        (hX.const_mul (400 + 400 * F.cPaste)))
    simp only [fillBud]
    ring_nf
    exact le_rfl
  have hhit : AlmostLinear (fun (q : (ℕ × ℕ) × ℕ) N =>
      hitBud F.c107 F.cPaste q.1.1 (stN F.m F.D q.1.1 q.1.2 q.2) (stHitN F q.1.1 q.1.2 q.2 N)) :=
    almostLinear_stNextN hm hD hc107 h104
  refine AlmostLinear.of_le (fun q N => ?_)
    (((hfix'.add (hL.const_mul 2)).add hfill).add hhit)
  simp only [surfStageA]
  wr_omega

/-- The budget of the stages is almost linear in the length of the words, for each fixed
`((p, M), k)`. -/
theorem almostLinear_stageBud (hm : Computable₂ F.m) (hD : Computable F.D)
    (hTm : Computable F.T_m) (hc107 : Computable F.c107) (hFB : AlmostLinear F.FB)
    (h104 : AlmostLinear (lemma104Budget F.T_RM)) :
    AlmostLinear (fun (q : (ℕ × ℕ) × ℕ) N => stageBud F q.1.1 q.1.2 q.2 N) := by
  refine AlmostLinear.of_le (fun q N => le_of_eq (stageBud_eq_surfStageRec F _ _ _ N))
    (almostLinear_surfStageRec (Computable.const 20)
      (almostLinear_surfStageA hm hD hTm hc107 hFB h104) (almostLinear_stNextN hm hD hc107 h104))

end Stage

/-! ## The costs of the program of `M` -/

/-- The time of the minor search is computable. -/
theorem surfComputable_hasMinorSearchTime : Computable₂ hasMinorSearchTime := by
  dsimp only [Computable₂]
  simp only [hasMinorSearchTime, scanFirstAnswerCost, scanDepthRoundCost, minorWordBound,
    minorDigitBase, checkMinorCandCost, checkTaggedMinorCost, parseMinorBranchesCost,
    checkMinorConnectivityCost]
  surf_comp

/-- The time of the embedding test is computable. -/
theorem surfComputable_embedTestCost :
    Computable (fun x : ℕ × ℕ × ℕ => embedTestCost x.1 x.2.1 x.2.2) := by
  have hmap : Computable (fun x : ℕ × ℕ × ℕ => embedMapCost x.1 x.2.1 x.2.2) := by
    simp only [embedMapCost]; surf_comp
  have hround : Computable (fun x : ℕ × ℕ × ℕ => embedRoundCost x.1 x.2.1 x.2.2) := by
    simp only [embedRoundCost, embedCandCost]; surf_comp
  simp only [embedTestCost]
  surf_comp

/-- The time of one round of the program of `M` is computable. -/
theorem surfComputable_meshRoundCostOf :
    Computable (fun x : ℕ × ℕ × ℕ => meshRoundCostOf x.1 x.2.1 x.2.2) := by
  have hms := surfComputable_hasMinorSearchTime
  have he := surfComputable_embedTestCost
  have hw : Computable (fun x : (ℕ × ℕ × ℕ) × ℕ => wordTestCostOf x.1.1 x.1.2.1 x.1.2.2 x.2) := by
    simp only [wordTestCostOf, meshCap, meshSizeOf, surf_sum_range_eq]; surf_comp
  simp only [meshRoundCostOf, scanDepthRoundCost, Nat.choose_two_right]
  surf_comp

/-- The time of the program of the mesh order `M` is computable from `|V(H)|`, `|E(H)|` and
`M`. -/
theorem surfComputable_meshOrderCostOf :
    Computable (fun x : ℕ × ℕ × ℕ => meshOrderCostOf x.1 x.2.1 x.2.2) := by
  have hms := surfComputable_hasMinorSearchTime
  have hr := surfComputable_meshRoundCostOf
  simp only [meshOrderCostOf, smallPlanarTestTime, Finset.sum_Ico_eq_sum_range,
    surf_sum_range_eq]
  surf_comp

/-- The memory of the program of the mesh order `M` is computable from `|V(H)|`, `|E(H)|` and
`M`. -/
theorem surfComputable_meshOrderSpaceOf :
    Computable (fun x : ℕ × ℕ × ℕ => meshOrderSpaceOf x.1 x.2.1 x.2.2) := by
  simp only [meshOrderSpaceOf, smallPlanarTestSpace, hasMinorSearchSpace, embedSpace, meshCap,
    Nat.choose_two_right]
  surf_comp

/-! ## The budget of the program of Lemma 10.1 -/

/-- The cost of Lemma 13.1 per word of its input, read from the words `code` of `H`. -/
noncomputable def surfC1Of (F : SurfFns) (c1 : ℕ × ℕ → ℕ) (code : List ℕ) : ℕ :=
  c1 (code.headD 0, surfaceSigma F.m (code.headD 0) (surfaceD F.D (code.headD 0))
    (surfaceMeshBound code))

/-- The part of `surfMainBud` that does not depend on the input, read from the words `code`
of `H`. -/
noncomputable def surfFixOf (F : SurfFns) (T_D : ℕ → ℕ) (code : List ℕ) : ℕ :=
  2 * T_D (code.headD 0) +
    2 * (meshOrderCostOf (code.headD 0) (code.getD 1 0) (surfaceMeshBound code) + 201 +
      meshOrderSpaceOf (code.headD 0) (code.getD 1 0) (surfaceMeshBound code)) +
    surfSigmaTime F.m F.T_m (code.headD 0) (surfaceD F.D (code.headD 0)) (surfaceMeshBound code) +
    surfSigmaSpace F.m F.T_m (code.headD 0) (surfaceD F.D (code.headD 0))
      (surfaceMeshBound code) +
    surfSizeTime F.m F.T_m (code.headD 0) (surfaceD F.D (code.headD 0)) (surfaceMeshBound code)
      ((code.headD 0).choose 2) +
    surfSizeSpace F.m F.T_m (code.headD 0) (surfaceD F.D (code.headD 0)) (surfaceMeshBound code)
      ((code.headD 0).choose 2) + 700

/-- `surfMainBud` read from the words `code` of `H` and the length `L` of the input. -/
noncomputable def surfMainBudOf (F : SurfFns) (T_D : ℕ → ℕ) (c1 : ℕ × ℕ → ℕ) (code : List ℕ)
    (L : ℕ) : ℕ :=
  surfFixOf F T_D code + 2 * (surfC1Of F c1 code * (L + 1)) +
    2 * openBud (surfC1Of F c1 code * (L + 1)) +
    2 * stageBud F (code.headD 0) (surfaceMeshBound code) ((code.headD 0).choose 2)
      (openBud (surfC1Of F c1 code * (L + 1)))

/-- `surfMainBud` depends on `H` only through its words. -/
theorem surfMainBud_eq_of (F : SurfFns) (T_D : ℕ → ℕ) (c1 : ℕ × ℕ → ℕ) (H : Graph) (L : ℕ) :
    surfMainBud F T_D c1 H L = surfMainBudOf F T_D c1 H.encode L := by
  have h0 : H.encode.headD 0 = H.n := rfl
  have h1 : H.encode.getD 1 0 = H.m := rfl
  simp only [surfMainBud, surfMainBudOf, surfFixOf, surfC1Of, startBud, surfC1Cost,
    meshOrderCost_eq, meshOrderSpace_eq, h0, h1]
  wr_omega

/-- The first word of a list is computable. -/
private theorem surfComputable_headD : Computable (fun l : List ℕ => l.headD 0) := by
  have : (fun l : List ℕ => l.headD 0) = fun l => l.headI := by
    funext l; cases l <;> rfl
  rw [this]; exact Primrec.list_headI.to_comp

/-- `headD` with default `0` is `headI` on numbers. -/
private theorem surf_headD_zero (l : List ℕ) : l.headD 0 = l.headI := by cases l <;> rfl

/-- `getD` with default `0` is `getI` on numbers. -/
private theorem surf_getD_zero (l : List ℕ) (n : ℕ) : l.getD n 0 = l.getI n :=
  List.getD_default_eq_getI l

variable {F : SurfFns} {T_D : ℕ → ℕ} {c1 : ℕ × ℕ → ℕ}

/-- The cost of Lemma 13.1 per word is computable from the words of `H`. -/
theorem surfComputable_surfC1Of (hm : Computable₂ F.m) (hD : Computable F.D)
    (hc1 : Computable c1) : Computable (surfC1Of F c1) := by
  have hh := surfComputable_headD
  have hM := computable_surfaceMeshBound
  have hs := computable_surfaceSigma hm
  show Computable (fun code => surfC1Of F c1 code)
  simp only [surfC1Of, surfaceD]
  surf_comp

set_option maxRecDepth 20000 in
/-- The part of the budget that does not depend on the input is computable from the words of
`H`. -/
theorem surfComputable_surfFixOf (hm : Computable₂ F.m) (hD : Computable F.D)
    (hTm : Computable F.T_m) (hTD : Computable T_D) : Computable (surfFixOf F T_D) := by
  have hh := surfComputable_headD
  have hM := computable_surfaceMeshBound
  have hmc := surfComputable_meshOrderCostOf
  have hms := surfComputable_meshOrderSpaceOf
  have hsig := computable_surfSigma_cost (m := F.m) (T_m := F.T_m) hm hTm
  have hsig1 := hsig.1
  have hsig2 := hsig.2
  have hsz := computable_surfaceSizeFrom hm
  have hst := (computable_surfStep_cost hTm).1
  have hss := (computable_surfStep_cost hTm).2
  have hI : Computable (@List.headI ℕ _) := Primrec.list_headI.to_comp
  have hgI : Computable₂ (@List.getI ℕ _) := Primrec.list_getI.to_comp
  show Computable (fun code => surfFixOf F T_D code)
  simp only [surfFixOf, surfSizeTime_sum, surfSizeSpace_sum, surfaceD, Nat.choose_two_right,
    surf_headD_zero, surf_getD_zero]
  surf_comp

/-- **The budget of the program of Lemma 10.1 is almost linear.** For each fixed `H`, the time
and memory `surfMainBud` of the program of Lemma 10.1 (`lemma101Spec`), with the costs of the
contracts it calls, is almost linear in the length `L` of the input. -/
theorem almostLinear_surfMainBudOf (hm : Computable₂ F.m) (hD : Computable F.D)
    (hTm : Computable F.T_m) (hc107 : Computable F.c107) (hFB : AlmostLinear F.FB)
    (h104 : AlmostLinear (lemma104Budget F.T_RM)) (hTD : Computable T_D) (hc1 : Computable c1) :
    AlmostLinear (surfMainBudOf F T_D c1) := by
  have hh := surfComputable_headD
  have hM := computable_surfaceMeshBound
  have hC := surfComputable_surfC1Of hm hD hc1
  have hfix := surfComputable_surfFixOf hm hD hTm hTD
  have hS := (almostLinear_stageBud hm hD hTm hc107 hFB h104).comp_param
    (f := fun code : List ℕ => ((code.headD 0, surfaceMeshBound code), (code.headD 0).choose 2))
    (by
      have hI : Computable (@List.headI ℕ _) := Primrec.list_headI.to_comp
      simp only [Nat.choose_two_right, surf_headD_zero]; surf_comp)
  have hS' := hS.comp_size_linear (a := fun code => 400 * surfC1Of F c1 code)
    (b := fun code => 400 * surfC1Of F c1 code + 1000) (by surf_comp) (by surf_comp)
  have hlin : AlmostLinear (fun code L => 802 * surfC1Of F c1 code * L +
      (802 * surfC1Of F c1 code + 2000)) := AlmostLinear.linear (by surf_comp) (by surf_comp)
  refine AlmostLinear.of_le (fun code L => le_of_eq ?_)
    (((AlmostLinear.of_computable_const hfix).add hlin).add (hS'.const_mul 2))
  have hob : openBud (surfC1Of F c1 code * (L + 1)) =
      400 * surfC1Of F c1 code * L + (400 * surfC1Of F c1 code + 1000) := by
    unfold openBud; ring
  simp only [surfMainBudOf, hob]
  ring

/-! ## The bounds of Lemma 10.1 -/

/-- The time and memory `boundsCost` of the bound evaluator are computable from the words of
`H`, so they are almost linear (they do not depend on the input). -/
theorem surfComputable_boundsCost {m : ℕ → ℕ → ℕ} {T_m : ℕ × ℕ → ℕ} {D T_D : ℕ → ℕ}
    {T_Q : ℕ × ℕ → ℕ} (hm : Computable₂ m) (hTm : Computable T_m) (hD : Computable D)
    (hTD : Computable T_D) (hTQ : Computable T_Q) : Computable (boundsCost m T_m D T_D T_Q) := by
  have hh := surfComputable_headD
  have hM := computable_surfaceMeshBound
  have hmc := surfComputable_meshOrderCostOf
  have hms := surfComputable_meshOrderSpaceOf
  have hsig := computable_surfSigma_cost (m := m) (T_m := T_m) hm hTm
  have hsig1 := hsig.1
  have hsig2 := hsig.2
  have hs := computable_surfaceSigma hm
  have hI : Computable (@List.headI ℕ _) := Primrec.list_headI.to_comp
  have hgI : Computable₂ (@List.getI ℕ _) := Primrec.list_getI.to_comp
  show Computable (fun code => boundsCost m T_m D T_D T_Q code)
  simp only [boundsCost, boundSigma, boundP, surfaceD, surf_headD_zero, surf_getD_zero]
  surf_comp

/-- An almost-linear bound gives a computable threshold above which the bound is at most
`(N + 2)^3` at every size up to `N`. -/
theorem AlmostLinear.surf_threshold {α : Type*} [Primcodable α] {T : α → ℕ → ℕ}
    (hT : AlmostLinear T) :
    ∃ θ : α → ℕ, Computable θ ∧ ∀ p N, θ p ≤ N → ∀ n ≤ N, T p n ≤ (N + 2) ^ 3 := by
  obtain ⟨C, hC, hb⟩ := hT
  refine ⟨fun p => C p 0, hC.comp Computable.id (Computable.const 0), fun p N hN n hn => ?_⟩
  have h0 := hb p n 0
  simp only [Nat.cast_zero, zero_add, div_one] at h0
  have hr : (((n : ℝ) + 2) ^ ((1 : ℝ) + 1)) = (((n + 2) ^ 2 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    push_cast; rfl
  rw [hr] at h0
  have hnat : T p n ≤ C p 0 * (n + 2) ^ 2 := by exact_mod_cast h0
  calc T p n ≤ C p 0 * (n + 2) ^ 2 := hnat
    _ ≤ (N + 2) * (N + 2) ^ 2 :=
        Nat.mul_le_mul (by dsimp only at hN; wr_omega) (Nat.pow_le_pow_left (by wr_omega) 2)
    _ = (N + 2) ^ 3 := by ring

end MinorDecomp
