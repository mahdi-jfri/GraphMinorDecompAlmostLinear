module

public meta import Lean

/-!
# Fast direct-term arithmetic chain prover (`FastArithChain`)

Provides `MinorDecomp.Wram.FastArithChain.prove : MVarId → MetaM Bool`, a fast, fail-fast
prover for common `Nat` (and simple `Int`) arithmetic side goals that emits direct core `Nat.*` /
`Int.*` lemma terms instead of `omega` certificates.

Design goals:
* **Pure core proof terms**: uses only `Nat.*` and `Int.*` core lemmas (no Mathlib ordered-semiring
  typeclass chains, no reflection, no `simp` calls in generated proofs). Kernel checking takes
  roughly 0.03–0.5 ms per goal instead of 8–60 ms for `omega`/`wr_omega`.
* **Zero trace on failure**: restores `Meta.SavedState` completely if it returns `false`.
* **Fail fast**: checks goal shape first, uses structural `Expr` hashing (no `isDefEq` in inner
  loops), and enforces strict depth and node budgets.
* **Census-driven coverage**: handles `Nat` `<`, `≤`, `=`, `≠`, `¬ (a ≤ b)`, `¬ (a < b)`, `And`,
  2-hypothesis `False` contradictions, multiset-normalized linear sums with numeral scaling,
  acyclic `=` substitution chains, truncated `Nat.sub` elimination on both sides and in
  hypotheses, `min`/`max`, simple `div`/`mod`, `Fin.isLt`, `2 ^ w > 0`, conditional `0 < n → …`
  hypotheses, and `Int` linear credit bounds `0 ≤ c - …`.
-/

namespace MinorDecomp.Wram.FastArithChain

/-! ## Section 1: Core `Nat` and `Int` helper lemmas (zero Mathlib dependencies) -/

public section

theorem nat_keep_dep {P : Prop} (_ : Nat) (h : P) : P := h

theorem int_keep_dep {P : Prop} (_ : Int) (h : P) : P := h

theorem nat_le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

theorem nat_lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

theorem nat_two_pow_pos (w : Nat) : 0 < 2 ^ w :=
  Nat.pow_pos (Nat.succ_pos 1)

theorem nat_one_le_two_pow (w : Nat) : 1 ≤ 2 ^ w :=
  nat_two_pow_pos w

theorem nat_add_eq_add {a b c d : Nat} (h1 : a = b) (h2 : c = d) : a + c = b + d :=
  h1 ▸ h2 ▸ rfl

theorem nat_mul_eq_mul_left (k : Nat) {a b : Nat} (h : a = b) : k * a = k * b :=
  h ▸ rfl

theorem nat_mul_eq_mul_right {a b : Nat} (h : a = b) (k : Nat) : a * k = b * k :=
  h ▸ rfl

theorem nat_sub_eq_sub {a b c d : Nat} (h1 : a = b) (h2 : c = d) : a - c = b - d :=
  h1 ▸ h2 ▸ rfl

theorem nat_le_of_eq_left {a b c : Nat} (he : a = b) (h : b ≤ c) : a ≤ c :=
  he ▸ h

theorem nat_le_of_eq_right {a b c : Nat} (h : a ≤ b) (he : b = c) : a ≤ c :=
  he ▸ h

theorem nat_lt_of_eq_left {a b c : Nat} (he : a = b) (h : b < c) : a < c :=
  he ▸ h

theorem nat_lt_of_eq_right {a b c : Nat} (h : a < b) (he : b = c) : a < c :=
  he ▸ h

theorem nat_lt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Nat.lt_of_le_of_lt h1 h2

theorem nat_lt_of_lt_of_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Nat.lt_of_lt_of_le h1 h2

theorem nat_add_le_add_of_le_of_le {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.add_le_add h1 h2

theorem nat_add_lt_add_of_lt_of_le {a b c d : Nat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  Nat.add_lt_add_of_lt_of_le h1 h2

theorem nat_add_lt_add_of_le_of_lt {a b c d : Nat} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  Nat.add_lt_add_of_le_of_lt h1 h2

theorem nat_add_lt_add_succ_of_lt_of_lt {a b c d : Nat} (h1 : a < b) (h2 : c < d) :
    a + c + 1 < b + d :=
  Nat.add_lt_add_of_le_of_lt (Nat.succ_le_of_lt h1) h2 |> fun h => by
    rw [Nat.add_right_comm]; exact h

theorem nat_le_self_mul_left (a : Nat) {k : Nat} (hk : 1 ≤ k) : a ≤ k * a := by
  have h := Nat.mul_le_mul_right a hk
  rw [Nat.one_mul] at h
  exact h

theorem nat_mul_le_mul_coeff {k1 k2 a : Nat} (hk : k1 ≤ k2) : k1 * a ≤ k2 * a :=
  Nat.mul_le_mul_right a hk

theorem nat_mul_add_le_of_lt {k a b : Nat} (h : a < b) : k * a + k ≤ k * b := by
  have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact h1

theorem nat_combine_mul (k1 k2 a : Nat) : k1 * a + k2 * a = (k1 + k2) * a :=
  (Nat.add_mul k1 k2 a).symm

theorem nat_mul_add_distrib (k a b : Nat) : k * (a + b) = k * a + k * b :=
  Nat.mul_add k a b

theorem nat_add_mul_distrib (a b k : Nat) : (a + b) * k = a * k + b * k :=
  Nat.add_mul a b k

theorem nat_mul_assoc_num (k1 k2 a : Nat) : k1 * (k2 * a) = (k1 * k2) * a :=
  (Nat.mul_assoc k1 k2 a).symm

theorem nat_succ_eq_add_one (a : Nat) : Nat.succ a = a + 1 := rfl

-- Truncated `Nat.sub` elimination rules
theorem nat_sub_le_of_le_add {a b c : Nat} (h : a ≤ c + b) : a - b ≤ c :=
  Nat.sub_le_of_le_add h

theorem nat_sub_lt_of_lt_add {a b c : Nat} (hc : 0 < c) (h : a < c + b) : a - b < c := by
  cases Nat.le_total a b with
  | inl hab =>
    rw [Nat.sub_eq_zero_of_le hab]
    exact hc
  | inr hba =>
    exact Nat.sub_lt_left_of_lt_add hba (Nat.add_comm c b ▸ h)

theorem nat_add_sub_le_of_le {x a b y : Nat} (hba : b ≤ a) (h : x + a ≤ y + b) :
    x + (a - b) ≤ y := by
  apply Nat.le_of_add_le_add_right (b := b)
  rw [Nat.add_assoc, Nat.sub_add_cancel hba]
  exact h

theorem nat_add_sub_lt_of_lt {x a b y : Nat} (hba : b ≤ a) (h : x + a < y + b) :
    x + (a - b) < y := by
  have h1 : x + (a - b) + b < y + b := by
    rw [Nat.add_assoc, Nat.sub_add_cancel hba]; exact h
  exact Nat.lt_of_add_lt_add_right h1

theorem nat_le_add_sub_of_le {x y a b : Nat} (hba : b ≤ a) (h : x + b ≤ y + a) :
    x ≤ y + (a - b) := by
  have h1 : x + b ≤ y + (a - b) + b := by
    rw [Nat.add_assoc, Nat.sub_add_cancel hba]; exact h
  exact Nat.le_of_add_le_add_right h1

theorem nat_lt_add_sub_of_lt {x y a b : Nat} (hba : b ≤ a) (h : x + b < y + a) :
    x < y + (a - b) := by
  have h1 : x + b < y + (a - b) + b := by
    rw [Nat.add_assoc, Nat.sub_add_cancel hba]; exact h
  exact Nat.lt_of_add_lt_add_right h1

theorem nat_sub_eq_of_eq_add {a b c : Nat} (h : a = c + b) : a - b = c := by
  rw [h, Nat.add_sub_cancel]

theorem nat_add_sub_eq_of_le {x a b y : Nat} (hba : b ≤ a) (h : x + a = y + b) :
    x + (a - b) = y := by
  apply Nat.add_right_cancel (m := b)
  rw [Nat.add_assoc, Nat.sub_add_cancel hba]
  exact h

theorem nat_add_mul_sub_le {x k a b y : Nat} (hba : b ≤ a) (h : x + k * a ≤ y + k * b) :
    x + k * (a - b) ≤ y := by
  apply Nat.le_of_add_le_add_right (b := k * b)
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hba]
  exact h

theorem nat_add_mul_sub_lt {x k a b y : Nat} (hba : b ≤ a) (h : x + k * a < y + k * b) :
    x + k * (a - b) < y := by
  have h1 : x + k * (a - b) + k * b < y + k * b := by
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hba]
    exact h
  exact Nat.lt_of_add_lt_add_right h1

theorem nat_le_add_mul_sub {x y k a b : Nat} (hba : b ≤ a) (h : x + k * b ≤ y + k * a) :
    x ≤ y + k * (a - b) := by
  apply Nat.le_of_add_le_add_right (b := k * b)
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hba]
  exact h

theorem nat_lt_add_mul_sub {x y k a b : Nat} (hba : b ≤ a) (h : x + k * b < y + k * a) :
    x < y + k * (a - b) := by
  have h1 : x + k * b < y + k * (a - b) + k * b := by
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hba]
    exact h
  exact Nat.lt_of_add_lt_add_right h1

theorem nat_add_mul_sub_eq {x k a b y : Nat} (hba : b ≤ a) (h : x + k * a = y + k * b) :
    x + k * (a - b) = y := by
  apply Nat.add_right_cancel (m := k * b)
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hba]
  exact h

theorem nat_le_mul_of_pos_left {a b : Nat} (ha : 0 < a) : b ≤ a * b :=
  Nat.le_mul_of_pos_left b ha

theorem nat_le_mul_of_pos_right {a b : Nat} (hb : 0 < b) : a ≤ a * b :=
  Nat.le_mul_of_pos_right a hb

theorem nat_false_of_one_le_zero (h : 1 ≤ 0) : False :=
  Nat.not_succ_le_zero 0 h

theorem nat_le_of_le_sub {a x y : Nat} (h : a ≤ x - y) : a ≤ x :=
  Nat.le_trans h (Nat.sub_le x y)

theorem nat_lt_of_lt_sub {a x y : Nat} (h : a < x - y) : a < x :=
  Nat.lt_of_lt_of_le h (Nat.sub_le x y)

theorem nat_add_mul_div_le {x c a k y : Nat} (hk : 0 < k) (h : k * x + c * a ≤ k * y) :
    x + c * (a / k) ≤ y := by
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [Nat.mul_add, Nat.mul_left_comm k c (a / k)]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left c (Nat.mul_div_le a k)) (k * x)) h

theorem nat_add_mul_div_lt {x c a k y : Nat} (h : k * x + c * a < k * y) :
    x + c * (a / k) < y := by
  apply Nat.lt_of_mul_lt_mul_left (a := k)
  rw [Nat.mul_add, Nat.mul_left_comm k c (a / k)]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left c (Nat.mul_div_le a k)) (k * x)) h

theorem prod_nat_ext {a b c d : Nat} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) :=
  h1 ▸ h2 ▸ rfl

theorem nat_mul_div_le (x k : Nat) : k * (x / k) ≤ x :=
  Nat.mul_div_le x k

theorem nat_lt_mul_div_succ (x k : Nat) (hk : 0 < k) : x < k * (x / k) + k :=
  Nat.lt_mul_div_succ x hk

theorem nat_mod_lt_of_pos (x k : Nat) (hk : 0 < k) : x % k < k :=
  Nat.mod_lt x hk

theorem nat_add_lt_of_lt_sub {c a b : Nat} (h : c < a - b) : c + b < a :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right h b) (by
    cases Nat.le_total b a with
    | inl hba => rw [Nat.sub_add_cancel hba]; exact Nat.le_refl a
    | inr hab => rw [Nat.sub_eq_zero_of_le hab] at h; exact absurd h (Nat.not_lt_zero c))

theorem nat_add_le_of_le_sub_of_pos {c a b : Nat} (hc : 0 < c) (h : c ≤ a - b) : c + b ≤ a := by
  cases Nat.le_total b a with
  | inl hba =>
    have h1 := Nat.add_le_add_right h b
    rwa [Nat.sub_add_cancel hba] at h1
  | inr hab =>
    rw [Nat.sub_eq_zero_of_le hab] at h
    exact absurd (Nat.lt_of_lt_of_le hc h) (Nat.lt_irrefl 0)

theorem nat_add_le_of_le_sub {c a b : Nat} (hba : b ≤ a) (h : c ≤ a - b) : c + b ≤ a := by
  have h1 := Nat.add_le_add_right h b
  rwa [Nat.sub_add_cancel hba] at h1

theorem nat_le_add_of_sub_le {a b c : Nat} (h : a - b ≤ c) : a ≤ c + b :=
  Nat.le_add_of_sub_le h

theorem nat_lt_add_of_sub_lt {a b c : Nat} (h : a - b < c) : a < c + b := by
  cases Nat.le_total b a with
  | inl hba =>
    have h1 := Nat.add_lt_add_right h b
    rwa [Nat.sub_add_cancel hba] at h1
  | inr hab =>
    have hc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) h
    exact Nat.lt_of_le_of_lt hab (Nat.lt_add_of_pos_left hc)

theorem nat_sub_add_eq_of_eq_of_le {d a b : Nat} (hba : b ≤ a) (h : d = a - b) : d + b = a := by
  rw [h, Nat.sub_add_cancel hba]

theorem nat_sub_add_eq_of_eq_of_pos {d a b : Nat} (hd : 0 < d) (h : d = a - b) : d + b = a := by
  cases Nat.le_total b a with
  | inl hba => rw [h, Nat.sub_add_cancel hba]
  | inr hab => rw [Nat.sub_eq_zero_of_le hab] at h; rw [h] at hd; exact absurd hd (Nat.lt_irrefl 0)

theorem nat_le_sub_of_add_le {a b c : Nat} (h : a + c ≤ b) : a ≤ b - c :=
  Nat.le_sub_of_add_le h

theorem nat_lt_sub_of_add_lt {a b c : Nat} (h : a + c < b) : a < b - c :=
  Nat.lt_sub_of_add_lt h

theorem nat_sub_le_sub_right {a b c : Nat} (h : a ≤ b) : a - c ≤ b - c :=
  Nat.sub_le_sub_right h c

theorem nat_sub_le_sub_left {a b c : Nat} (h : b ≤ c) : a - c ≤ a - b :=
  Nat.sub_le_sub_left h a

theorem nat_sub_lt_sub_right {a b c : Nat} (hca : c ≤ a) (hab : a < b) : a - c < b - c :=
  Nat.sub_lt_sub_right hca hab

-- `min` / `max` core helpers
theorem nat_min_le_left_trans {a b c : Nat} (h : a ≤ c) : min a b ≤ c :=
  Nat.le_trans (Nat.min_le_left a b) h

theorem nat_min_le_right_trans {a b c : Nat} (h : b ≤ c) : min a b ≤ c :=
  Nat.le_trans (Nat.min_le_right a b) h

theorem nat_min_lt_left_trans {a b c : Nat} (h : a < c) : min a b < c :=
  Nat.lt_of_le_of_lt (Nat.min_le_left a b) h

theorem nat_min_lt_right_trans {a b c : Nat} (h : b < c) : min a b < c :=
  Nat.lt_of_le_of_lt (Nat.min_le_right a b) h

theorem nat_le_max_left_trans {a b c : Nat} (h : a ≤ b) : a ≤ max b c :=
  Nat.le_trans h (Nat.le_max_left b c)

theorem nat_le_max_right_trans {a b c : Nat} (h : a ≤ c) : a ≤ max b c :=
  Nat.le_trans h (Nat.le_max_right b c)

theorem nat_lt_max_left_trans {a b c : Nat} (h : a < b) : a < max b c :=
  Nat.lt_of_lt_of_le h (Nat.le_max_left b c)

theorem nat_lt_max_right_trans {a b c : Nat} (h : a < c) : a < max b c :=
  Nat.lt_of_lt_of_le h (Nat.le_max_right b c)

theorem nat_le_min_intro {a b c : Nat} (h1 : a ≤ b) (h2 : a ≤ c) : a ≤ min b c :=
  Nat.le_min.mpr ⟨h1, h2⟩

theorem nat_lt_min_intro {a b c : Nat} (h1 : a < b) (h2 : a < c) : a < min b c :=
  Nat.lt_min.mpr ⟨h1, h2⟩

theorem nat_max_le_intro {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : max a b ≤ c :=
  Nat.max_le.mpr ⟨h1, h2⟩

theorem nat_max_lt_intro {a b c : Nat} (h1 : a < c) (h2 : b < c) : max a b < c :=
  Nat.max_lt.mpr ⟨h1, h2⟩

theorem nat_add_mul_max_le {x k a b y : Nat} (h1 : x + k * a ≤ y) (h2 : x + k * b ≤ y) :
    x + k * max a b ≤ y := by
  cases Nat.le_total a b with
  | inl hab => rw [Nat.max_eq_right hab]; exact h2
  | inr hba => rw [Nat.max_eq_left hba]; exact h1

theorem nat_add_mul_max_lt {x k a b y : Nat} (h1 : x + k * a < y) (h2 : x + k * b < y) :
    x + k * max a b < y := by
  cases Nat.le_total a b with
  | inl hab => rw [Nat.max_eq_right hab]; exact h2
  | inr hba => rw [Nat.max_eq_left hba]; exact h1

theorem nat_le_add_mul_min {x y k a b : Nat} (h1 : x ≤ y + k * a) (h2 : x ≤ y + k * b) :
    x ≤ y + k * min a b := by
  cases Nat.le_total a b with
  | inl hab => rw [Nat.min_eq_left hab]; exact h1
  | inr hba => rw [Nat.min_eq_right hba]; exact h2

theorem nat_lt_add_mul_min {x y k a b : Nat} (h1 : x < y + k * a) (h2 : x < y + k * b) :
    x < y + k * min a b := by
  cases Nat.le_total a b with
  | inl hab => rw [Nat.min_eq_left hab]; exact h1
  | inr hba => rw [Nat.min_eq_right hba]; exact h2

theorem nat_add_mul_min_le_left {x k a b y : Nat} (h : x + k * a ≤ y) : x + k * min a b ≤ y :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.min_le_left a b)) x) h

theorem nat_add_mul_min_le_right {x k a b y : Nat} (h : x + k * b ≤ y) : x + k * min a b ≤ y :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.min_le_right a b)) x) h

theorem nat_add_mul_min_lt_left {x k a b y : Nat} (h : x + k * a < y) : x + k * min a b < y :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.min_le_left a b)) x) h

theorem nat_add_mul_min_lt_right {x k a b y : Nat} (h : x + k * b < y) : x + k * min a b < y :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.min_le_right a b)) x) h

theorem nat_le_add_mul_max_left {x y k a b : Nat} (h : x ≤ y + k * a) : x ≤ y + k * max a b :=
  Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.le_max_left a b)) y)

theorem nat_le_add_mul_max_right {x y k a b : Nat} (h : x ≤ y + k * b) : x ≤ y + k * max a b :=
  Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.le_max_right a b)) y)

theorem nat_lt_add_mul_max_left {x y k a b : Nat} (h : x < y + k * a) : x < y + k * max a b :=
  Nat.lt_of_lt_of_le h (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.le_max_left a b)) y)

theorem nat_lt_add_mul_max_right {x y k a b : Nat} (h : x < y + k * b) : x < y + k * max a b :=
  Nat.lt_of_lt_of_le h (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.le_max_right a b)) y)

-- Sum-and-cancel helpers (`J_cancel` style)
theorem nat_le_of_add_le_cancel {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b :=
  Nat.le_of_add_le_add_right h

theorem nat_lt_of_add_lt_cancel {a b c : Nat} (h : a + c < b + c) : a < b :=
  Nat.lt_of_add_lt_add_right h

theorem nat_eq_of_add_eq_cancel {a b c : Nat} (h : a + c = b + c) : a = b :=
  Nat.add_right_cancel h

-- Simple `Int` credit-bound helpers (`0 ≤ (p : ℤ) - (n : ℤ)`)
theorem int_ofNat_le_of_nat {a b : Nat} (h : a ≤ b) : (a : Int) ≤ (b : Int) :=
  Int.ofNat_le.mpr h

theorem int_ofNat_lt_of_nat {a b : Nat} (h : a < b) : (a : Int) < (b : Int) :=
  Int.ofNat_lt.mpr h

theorem int_sub_nonneg_of_nat {a b : Nat} (h : b ≤ a) : (0 : Int) ≤ (a : Int) - (b : Int) :=
  Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)

theorem int_le_of_diff {l r : Int} {p1 n1 p2 n2 : Nat}
    (hl : l = (p1 : Int) - (n1 : Int))
    (hr : r = (p2 : Int) - (n2 : Int))
    (h : p1 + n2 ≤ p2 + n1) : l ≤ r := by
  rw [hl, hr]
  have h' : ((p1 + n2 : Nat) : Int) ≤ ((p2 + n1 : Nat) : Int) := Int.ofNat_le.mpr h
  rw [Int.natCast_add, Int.natCast_add] at h'
  have h1 : (p1 : Int) - (n1 : Int) + ((n1 : Int) + (n2 : Int)) ≤
            (p2 : Int) - (n2 : Int) + ((n1 : Int) + (n2 : Int)) := by
    have lhs_eq : (p1 : Int) - (n1 : Int) + ((n1 : Int) + (n2 : Int)) = (p1 : Int) + (n2 : Int) := by
      rw [← Int.add_assoc, Int.sub_add_cancel]
    have rhs_eq : (p2 : Int) - (n2 : Int) + ((n1 : Int) + (n2 : Int)) = (p2 : Int) + (n1 : Int) := by
      rw [Int.add_comm (n1 : Int) (n2 : Int), ← Int.add_assoc, Int.sub_add_cancel]
    rw [lhs_eq, rhs_eq]; exact h'
  exact Int.le_of_add_le_add_right h1

theorem int_le_of_diff_nat {l r p1 n1 p2 n2 : Nat}
    (hl : (l : Int) = (p1 : Int) - (n1 : Int))
    (hr : (r : Int) = (p2 : Int) - (n2 : Int))
    (h : p1 + n2 ≤ p2 + n1) : (l : Int) ≤ (r : Int) :=
  int_le_of_diff hl hr h

theorem int_lt_of_diff {l r : Int} {p1 n1 p2 n2 : Nat}
    (hl : l = (p1 : Int) - (n1 : Int))
    (hr : r = (p2 : Int) - (n2 : Int))
    (h : p1 + n2 < p2 + n1) : l < r := by
  rw [hl, hr]
  have h' : ((p1 + n2 : Nat) : Int) < ((p2 + n1 : Nat) : Int) := Int.ofNat_lt.mpr h
  rw [Int.natCast_add, Int.natCast_add] at h'
  have h1 : (p1 : Int) - (n1 : Int) + ((n1 : Int) + (n2 : Int)) <
            (p2 : Int) - (n2 : Int) + ((n1 : Int) + (n2 : Int)) := by
    have lhs_eq : (p1 : Int) - (n1 : Int) + ((n1 : Int) + (n2 : Int)) = (p1 : Int) + (n2 : Int) := by
      rw [← Int.add_assoc, Int.sub_add_cancel]
    have rhs_eq : (p2 : Int) - (n2 : Int) + ((n1 : Int) + (n2 : Int)) = (p2 : Int) + (n1 : Int) := by
      rw [Int.add_comm (n1 : Int) (n2 : Int), ← Int.add_assoc, Int.sub_add_cancel]
    rw [lhs_eq, rhs_eq]; exact h'
  exact Int.lt_of_add_lt_add_right h1

theorem int_eq_of_diff {l r : Int} {p1 n1 p2 n2 : Nat}
    (hl : l = (p1 : Int) - (n1 : Int))
    (hr : r = (p2 : Int) - (n2 : Int))
    (h : p1 + n2 = p2 + n1) : l = r :=
  Int.le_antisymm (int_le_of_diff hl hr (Nat.le_of_eq h))
    (int_le_of_diff hr hl (Nat.le_of_eq h.symm))

theorem nat_le_of_int_diff {l r : Int} {p1 n1 p2 n2 : Nat}
    (hl : l = (p1 : Int) - (n1 : Int))
    (hr : r = (p2 : Int) - (n2 : Int))
    (h : l ≤ r) : p1 + n2 ≤ p2 + n1 := by
  rw [hl, hr] at h
  have h1 := Int.add_le_add_right h ((n1 : Int) + (n2 : Int))
  have lhs_eq : (p1 : Int) - (n1 : Int) + ((n1 : Int) + (n2 : Int)) = ((p1 + n2 : Nat) : Int) := by
    rw [Int.natCast_add, ← Int.add_assoc, Int.sub_add_cancel]
  have rhs_eq : (p2 : Int) - (n2 : Int) + ((n1 : Int) + (n2 : Int)) = ((p2 + n1 : Nat) : Int) := by
    rw [Int.natCast_add, Int.add_comm (n1 : Int) (n2 : Int), ← Int.add_assoc, Int.sub_add_cancel]
  rw [lhs_eq, rhs_eq] at h1
  exact Int.ofNat_le.mp h1

theorem nat_lt_of_int_diff {l r : Int} {p1 n1 p2 n2 : Nat}
    (hl : l = (p1 : Int) - (n1 : Int))
    (hr : r = (p2 : Int) - (n2 : Int))
    (h : l < r) : p1 + n2 < p2 + n1 := by
  rw [hl, hr] at h
  have h1 := Int.add_lt_add_right h ((n1 : Int) + (n2 : Int))
  have lhs_eq : (p1 : Int) - (n1 : Int) + ((n1 : Int) + (n2 : Int)) = ((p1 + n2 : Nat) : Int) := by
    rw [Int.natCast_add, ← Int.add_assoc, Int.sub_add_cancel]
  have rhs_eq : (p2 : Int) - (n2 : Int) + ((n1 : Int) + (n2 : Int)) = ((p2 + n1 : Nat) : Int) := by
    rw [Int.natCast_add, Int.add_comm (n1 : Int) (n2 : Int), ← Int.add_assoc, Int.sub_add_cancel]
  rw [lhs_eq, rhs_eq] at h1
  exact Int.ofNat_lt.mp h1

theorem nat_eq_of_int_diff {l r : Int} {p1 n1 p2 n2 : Nat}
    (hl : l = (p1 : Int) - (n1 : Int))
    (hr : r = (p2 : Int) - (n2 : Int))
    (h : l = r) : p1 + n2 = p2 + n1 :=
  Nat.le_antisymm (nat_le_of_int_diff hl hr (Int.le_of_eq h))
    (nat_le_of_int_diff hr hl (Int.le_of_eq h.symm))

theorem nat_pos_of_ne_zero_right {a : Nat} (h : 0 ≠ a) : 0 < a :=
  Nat.pos_of_ne_zero h.symm

theorem int_diff_ofNat (a : Nat) : (a : Int) = (a : Int) - ((0 : Nat) : Int) := by
  simp

theorem int_diff_add {x y : Int} {p1 n1 p2 n2 : Nat}
    (hx : x = (p1 : Int) - (n1 : Int)) (hy : y = (p2 : Int) - (n2 : Int)) :
    x + y = ((p1 + p2 : Nat) : Int) - ((n1 + n2 : Nat) : Int) := by
  rw [hx, hy, Int.natCast_add, Int.natCast_add]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
  rw [Int.add_assoc, Int.add_left_comm (-(n1 : Int)), Int.add_assoc]

theorem int_diff_sub {x y : Int} {p1 n1 p2 n2 : Nat}
    (hx : x = (p1 : Int) - (n1 : Int)) (hy : y = (p2 : Int) - (n2 : Int)) :
    x - y = ((p1 + n2 : Nat) : Int) - ((n1 + p2 : Nat) : Int) := by
  rw [hx, hy, Int.natCast_add, Int.natCast_add]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_neg, Int.neg_add]
  rw [Int.add_assoc, Int.add_assoc]
  rw [Int.add_comm (-(p2 : Int)) (n2 : Int), Int.add_left_comm (-(n1 : Int)) (n2 : Int)]

theorem int_diff_neg {x : Int} {p n : Nat} (hx : x = (p : Int) - (n : Int)) :
    -x = (n : Int) - (p : Int) := by
  rw [hx, Int.neg_sub]

theorem int_diff_mul_nat {x : Int} {k p n : Nat} (hx : x = (p : Int) - (n : Int)) :
    (k : Int) * x = ((k * p : Nat) : Int) - ((k * n : Nat) : Int) := by
  rw [hx, Int.mul_sub, Int.natCast_mul, Int.natCast_mul]

theorem int_diff_mul_nat_right {x : Int} {k p n : Nat} (hx : x = (p : Int) - (n : Int)) :
    x * (k : Int) = ((k * p : Nat) : Int) - ((k * n : Nat) : Int) := by
  rw [hx, Int.sub_mul, Int.mul_comm (p : Int), Int.mul_comm (n : Int), Int.natCast_mul, Int.natCast_mul]

theorem int_diff_negSucc (k : Nat) :
    Int.negSucc k = ((0 : Nat) : Int) - ((Nat.add k 1 : Nat) : Int) := by
  simp [Int.negSucc_eq]

theorem int_diff_sub_nat {x : Int} {p n k : Nat} (hx : x = (p : Int) - (n : Int)) :
    x - (k : Int) = (p : Int) - ((Nat.add n k : Nat) : Int) := by
  change x - (k : Int) = (p : Int) - ((n + k : Nat) : Int)
  rw [hx, Int.natCast_add, Int.sub_sub]

theorem int_diff_add_nat {x : Int} {p n k : Nat} (hx : x = (p : Int) - (n : Int)) :
    x + (k : Int) = ((Nat.add p k : Nat) : Int) - (n : Int) := by
  change x + (k : Int) = ((p + k : Nat) : Int) - (n : Int)
  rw [hx, Int.natCast_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_right_comm]

-- Compact raw `Nat.add` / `Nat.mul` merge, scale, and cancellation lemmas (zero `Eq.trans` chains!)
theorem nat_comb_ones (a : Nat) : Nat.add a a = Nat.mul 2 a := (Nat.two_mul a).symm

theorem nat_comb_one_l (k a : Nat) : Nat.add a (Nat.mul k a) = Nat.mul (Nat.add 1 k) a := by
  change a + k * a = (1 + k) * a; rw [Nat.add_mul, Nat.one_mul]

theorem nat_comb_one_r (k a : Nat) : Nat.add (Nat.mul k a) a = Nat.mul (Nat.add k 1) a := by
  change k * a + a = (k + 1) * a; rw [Nat.add_mul, Nat.one_mul]

theorem nat_comb_muls (k1 k2 a : Nat) :
    Nat.add (Nat.mul k1 a) (Nat.mul k2 a) = Nat.mul (Nat.add k1 k2) a :=
  (Nat.add_mul k1 k2 a).symm

theorem nat_merge_lt {h1 r1 e2 r : Nat} (hr : Nat.add r1 e2 = r) :
    Nat.add (Nat.add h1 r1) e2 = Nat.add h1 r := by
  subst hr; exact Nat.add_assoc h1 r1 e2

theorem nat_merge_gt {e1 h2 r2 r : Nat} (hr : Nat.add e1 r2 = r) :
    Nat.add e1 (Nat.add h2 r2) = Nat.add h2 r := by
  subst hr; exact Nat.add_left_comm e1 h2 r2

theorem nat_merge_eq_lr {h1 r1 h2 r2 hc r : Nat}
    (hh : Nat.add h1 h2 = hc) (hr : Nat.add r1 r2 = r) :
    Nat.add (Nat.add h1 r1) (Nat.add h2 r2) = Nat.add hc r := by
  subst hh; subst hr; exact Nat.add_add_add_comm h1 r1 h2 r2

theorem nat_merge_eq_lr_zero {h1 r1 h2 r2 hc : Nat}
    (hh : Nat.add h1 h2 = hc) (hr : Nat.add r1 r2 = 0) :
    Nat.add (Nat.add h1 r1) (Nat.add h2 r2) = hc := by
  subst hh
  change (h1 + r1) + (h2 + r2) = h1 + h2
  rw [Nat.add_add_add_comm]
  change (h1 + h2) + (Nat.add r1 r2) = h1 + h2
  rw [hr, Nat.add_zero]

theorem nat_merge_eq_l {h1 r1 h2 hc : Nat} (hh : Nat.add h1 h2 = hc) :
    Nat.add (Nat.add h1 r1) h2 = Nat.add hc r1 := by
  subst hh; exact Nat.add_right_comm h1 r1 h2

theorem nat_merge_eq_r {h1 h2 r2 hc : Nat} (hh : Nat.add h1 h2 = hc) :
    Nat.add h1 (Nat.add h2 r2) = Nat.add hc r2 := by
  subst hh; exact (Nat.add_assoc h1 h2 r2).symm

theorem nat_scale_step {k h r h' r' : Nat} (hh : Nat.mul k h = h') (hr : Nat.mul k r = r') :
    Nat.mul k (Nat.add h r) = Nat.add h' r' := by
  subst hh; subst hr; exact Nat.mul_add k h r

theorem nat_scale_mul (k c a : Nat) : Nat.mul k (Nat.mul c a) = Nat.mul (Nat.mul k c) a :=
  (Nat.mul_assoc k c a).symm

theorem nat_peel_one {r a m : Nat} (h : Nat.add r a = m) : m = Nat.add r (Nat.mul 1 a) := by
  subst h; change r + a = r + 1 * a; rw [Nat.one_mul]

theorem nat_cancel_le {gL gR hL hR eL eR : Nat}
    (hh : hL ≤ hR) (pL : Nat.add gL hR = eL) (pR : Nat.add gR hL = eR) (hdom : eL ≤ eR) :
    gL ≤ gR := by
  subst pL; subst pR
  exact Nat.le_of_add_le_add_right (Nat.le_trans (Nat.add_le_add_left hh gL) hdom)

theorem nat_cancel_lt_of_lt {gL gR hL hR eL eR : Nat}
    (hh : hL < hR) (pL : Nat.add gL hR = eL) (pR : Nat.add gR hL = eR) (hdom : eL ≤ eR) :
    gL < gR := by
  subst pL; subst pR
  exact Nat.lt_of_add_lt_add_right (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hh gL) hdom)

theorem nat_cancel_lt_of_le {gL gR hL hR eL eR : Nat}
    (hh : hL ≤ hR) (pL : Nat.add gL hR = eL) (pR : Nat.add gR hL = eR) (hdom : eL < eR) :
    gL < gR := by
  subst pL; subst pR
  exact Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt (Nat.add_le_add_left hh gL) hdom)

theorem nat_add_rel_le {l1 r1 l2 r2 lS rS : Nat}
    (h1 : l1 ≤ r1) (h2 : l2 ≤ r2) (pL : Nat.add l1 l2 = lS) (pR : Nat.add r1 r2 = rS) :
    lS ≤ rS := by
  subst pL; subst pR; exact Nat.add_le_add h1 h2

theorem nat_add_rel_lt_l {l1 r1 l2 r2 lS rS : Nat}
    (h1 : l1 < r1) (h2 : l2 ≤ r2) (pL : Nat.add l1 l2 = lS) (pR : Nat.add r1 r2 = rS) :
    lS < rS := by
  subst pL; subst pR; exact Nat.add_lt_add_of_lt_of_le h1 h2

theorem nat_add_rel_lt_r {l1 r1 l2 r2 lS rS : Nat}
    (h1 : l1 ≤ r1) (h2 : l2 < r2) (pL : Nat.add l1 l2 = lS) (pR : Nat.add r1 r2 = rS) :
    lS < rS := by
  subst pL; subst pR; exact Nat.add_lt_add_of_le_of_lt h1 h2

theorem nat_add_rel_lt_both {l1 r1 l2 r2 lS rS : Nat}
    (h1 : l1 < r1) (h2 : l2 < r2) (pL : Nat.add l1 l2 = lS) (pR : Nat.add r1 r2 = rS) :
    lS < rS := by
  subst pL; subst pR; exact Nat.add_lt_add_of_lt_of_le h1 (Nat.le_of_lt h2)

-- Unconditional `min`/`max` hypothesis eliminators
theorem nat_le_left_of_le_min {c a b : Nat} (h : c ≤ min a b) : c ≤ a :=
  Nat.le_trans h (Nat.min_le_left a b)

theorem nat_le_right_of_le_min {c a b : Nat} (h : c ≤ min a b) : c ≤ b :=
  Nat.le_trans h (Nat.min_le_right a b)

theorem nat_lt_left_of_lt_min {c a b : Nat} (h : c < min a b) : c < a :=
  Nat.lt_of_lt_of_le h (Nat.min_le_left a b)

theorem nat_lt_right_of_lt_min {c a b : Nat} (h : c < min a b) : c < b :=
  Nat.lt_of_lt_of_le h (Nat.min_le_right a b)

theorem nat_left_le_of_max_le {a b c : Nat} (h : max a b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_max_left a b) h

theorem nat_right_le_of_max_le {a b c : Nat} (h : max a b ≤ c) : b ≤ c :=
  Nat.le_trans (Nat.le_max_right a b) h

theorem nat_left_lt_of_max_lt {a b c : Nat} (h : max a b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_max_left a b) h

theorem nat_right_lt_of_max_lt {a b c : Nat} (h : max a b < c) : b < c :=
  Nat.lt_of_le_of_lt (Nat.le_max_right a b) h

-- `Int.natAbs ((a : Int) - (b : Int))` elimination (Manhattan grid distances!)
theorem nat_natAbs_sub_self (a : Nat) : Int.natAbs ((a : Int) - (a : Int)) = 0 := by
  rw [Int.sub_self]; rfl

theorem nat_natAbs_sub_of_ge {a b : Nat} (h : b ≤ a) :
    Int.natAbs ((a : Int) - (b : Int)) = a - b := by
  rw [← Int.ofNat_sub h]; rfl

theorem nat_natAbs_sub_of_le {a b : Nat} (h : a ≤ b) :
    Int.natAbs ((a : Int) - (b : Int)) = b - a := by
  rw [← Int.natAbs_neg, Int.neg_sub, ← Int.ofNat_sub h]; rfl

theorem nat_add_mul_congr {x k u v : Nat} (h : u = v) :
    Nat.add x (Nat.mul k u) = Nat.add x (Nat.mul k v) :=
  h ▸ rfl

-- In-sum `Nat.sub` hypothesis unlockers
theorem nat_hyp_lhs_sub_le {x k a b y : Nat} (hba : b ≤ a)
    (h : Nat.add x (Nat.mul k (a - b)) ≤ y) :
    Nat.add x (Nat.mul k a) ≤ Nat.add y (Nat.mul k b) := by
  have h1 := Nat.add_le_add_right h (Nat.mul k b)
  change x + k * (a - b) + k * b ≤ y + k * b at h1
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hba] at h1
  exact h1

theorem nat_hyp_lhs_sub_lt {x k a b y : Nat} (hba : b ≤ a)
    (h : Nat.add x (Nat.mul k (a - b)) < y) :
    Nat.add x (Nat.mul k a) < Nat.add y (Nat.mul k b) := by
  have h1 := Nat.add_lt_add_right h (Nat.mul k b)
  change x + k * (a - b) + k * b < y + k * b at h1
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hba] at h1
  exact h1

theorem nat_hyp_rhs_sub_le {x y k a b : Nat} (hba : b ≤ a)
    (h : x ≤ Nat.add y (Nat.mul k (a - b))) :
    Nat.add x (Nat.mul k b) ≤ Nat.add y (Nat.mul k a) := by
  have h1 := Nat.add_le_add_right h (Nat.mul k b)
  change x + k * b ≤ y + k * (a - b) + k * b at h1
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hba] at h1
  exact h1

theorem nat_hyp_rhs_sub_lt {x y k a b : Nat} (hba : b ≤ a)
    (h : x < Nat.add y (Nat.mul k (a - b))) :
    Nat.add x (Nat.mul k b) < Nat.add y (Nat.mul k a) := by
  have h1 := Nat.add_lt_add_right h (Nat.mul k b)
  change x + k * b < y + k * (a - b) + k * b at h1
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hba] at h1
  exact h1

theorem nat_pos_of_ne_eq_zero {a b : Nat} (hne : a ≠ b) (hb : b = 0) : 0 < a :=
  Nat.pos_of_ne_zero (fun h => hne (h.trans hb.symm))

theorem nat_pos_of_ne_eq_zero_left {a b : Nat} (hne : a ≠ b) (ha : a = 0) : 0 < b :=
  Nat.pos_of_ne_zero (fun h => hne (ha.trans h.symm))

theorem nat_sub_le_sub_cancel {a b c d : Nat} (hba : b ≤ a) (hdc : d ≤ c)
    (h : a - b ≤ c - d) : Nat.add a d ≤ Nat.add c b := by
  have h1 : a - b + b ≤ c - d + b := Nat.add_le_add_right h b
  rw [Nat.sub_add_cancel hba] at h1
  have h2 : a + d ≤ c - d + b + d := Nat.add_le_add_right h1 d
  rw [Nat.add_right_comm, Nat.sub_add_cancel hdc] at h2
  exact h2

theorem nat_sub_lt_sub_cancel {a b c d : Nat} (hba : b ≤ a) (hdc : d ≤ c)
    (h : a - b < c - d) : Nat.add a d < Nat.add c b := by
  have h1 : a - b + b < c - d + b := Nat.add_lt_add_right h b
  rw [Nat.sub_add_cancel hba] at h1
  have h2 : a + d < c - d + b + d := Nat.add_lt_add_right h1 d
  rw [Nat.add_right_comm, Nat.sub_add_cancel hdc] at h2
  exact h2

theorem nat_sub_lt_of_le_of_lt_add {a b c : Nat} (hba : b ≤ a) (h : a < Nat.add c b) :
    a - b < c := by
  have h1 : a - b + b < c + b := by rw [Nat.sub_add_cancel hba]; exact h
  exact Nat.lt_of_add_lt_add_right h1

theorem nat_sub_zero_elim {a b : Nat} {P : Prop} (hle : a ≤ b) (h : a - b = 0 → P) : P :=
  h (Nat.sub_eq_zero_of_le hle)

theorem nat_sub_split {a b : Nat} {P : Prop}
    (hge : b ≤ a → P) (hlt : a < b → a - b = 0 → P) : P :=
  if h : b ≤ a then hge h
  else
    have hlt' : a < b := Nat.lt_of_not_ge h
    hlt hlt' (Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt'))

end

/-! ## Section 2: MetaM Direct-Term Chain Prover -/

public meta section

open Lean Meta

/-! ### 2.1 Expression recognizers (fast, no `isDefEq`) -/

def natTy : Expr := mkConst ``Nat
def intTy : Expr := mkConst ``Int

def mkNatAdd (a b : Expr) : Expr :=
  mkApp2 (mkConst ``Nat.add) a b

def mkNatMul (a b : Expr) : Expr :=
  mkApp2 (mkConst ``Nat.mul) a b

def mkNatSub (a b : Expr) : Expr :=
  mkApp2 (mkConst ``Nat.sub) a b

def mkNatLe (a b : Expr) : Expr :=
  mkApp2 (mkConst ``Nat.le) a b

def mkNatLt (a b : Expr) : Expr :=
  mkApp2 (mkConst ``Nat.lt) a b

def mkNatEq (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [Level.succ Level.zero]) natTy a b

def mkNatNum (n : Nat) : Expr :=
  mkRawNatLit n

partial def stripLets (e : Expr) (fuel : Nat := 32) : Expr :=
  if fuel == 0 then e.consumeMData
  else
    let e := e.consumeMData
    match e with
    | .letE _ _ val body _ => stripLets (body.instantiate1 val) (fuel - 1)
    | _ =>
      if e.isHeadBetaTarget then stripLets e.headBeta (fuel - 1)
      else e

def intNatCastArgEarly? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``Int then
    match (e.getArg! 1).consumeMData with
    | .lit (.natVal k) => some (mkNatNum k)
    | _ => none
  else if e.isAppOfArity ``Int.ofNat 1 then some e.appArg!
  else if e.isAppOfArity ``Nat.cast 3 && (e.getArg! 0).isConstOf ``Int then some (e.getArg! 2)
  else none

/-- Recognize `Int.natAbs ((a : Int) - (b : Int))` returning `some (a, b)`. -/
def isNatAbsDiff? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Int.natAbs 1 then
    let inner := e.appArg!.consumeMData
    if inner.isAppOfArity ``HSub.hSub 6 && (inner.getArg! 0).isConstOf ``Int then
      match intNatCastArgEarly? (inner.getArg! 4), intNatCastArgEarly? (inner.getArg! 5) with
      | some a, some b => some (a, b)
      | _, _ => none
    else none
  else none

partial def getNatNum? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``Nat.succ 1 then
      (getNatNum? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``Nat then
      match (e.getArg! 1).consumeMData with
      | .lit (.natVal n) => some n
      | _ => none
    else none

def isNatAdd? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Nat.add 2 then
    some (e.getArg! 0, e.getArg! 1)
  else none

def isNatMul? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Nat.mul 2 then
    some (e.getArg! 0, e.getArg! 1)
  else none

def isNatSub? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HSub.hSub 6 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Nat.sub 2 then
    some (e.getArg! 0, e.getArg! 1)
  else none

def isNatMin? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Min.min 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``Nat.min 2 then
    some (e.getArg! 0, e.getArg! 1)
  else none

def isNatMax? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Max.max 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``Nat.max 2 then
    some (e.getArg! 0, e.getArg! 1)
  else none

def isNatDiv? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Nat.div 2 then
    some (e.getArg! 0, e.getArg! 1)
  else none

def isNatMod? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HMod.hMod 6 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Nat.mod 2 then
    some (e.getArg! 0, e.getArg! 1)
  else none

def isNatLe? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``LE.le 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GE.ge 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 3, e.getArg! 2)
  else if e.isAppOfArity ``Nat.le 2 then
    some (e.getArg! 0, e.getArg! 1)
  else none

def isNatLt? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``LT.lt 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GT.gt 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 3, e.getArg! 2)
  else if e.isAppOfArity ``Nat.lt 2 then
    some (e.getArg! 0, e.getArg! 1)
  else none

def isProdNatEq? (e : Expr) : Option (Expr × Expr × Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Eq 3 then
    let ty := (e.getArg! 0).consumeMData
    if ty.isAppOfArity ``Prod 2 && (ty.getArg! 0).isConstOf ``Nat && (ty.getArg! 1).isConstOf ``Nat then
      let lhs := (e.getArg! 1).consumeMData
      let rhs := (e.getArg! 2).consumeMData
      if lhs.isAppOfArity ``Prod.mk 4 && rhs.isAppOfArity ``Prod.mk 4 then
        some (lhs.getArg! 2, lhs.getArg! 3, rhs.getArg! 2, rhs.getArg! 3)
      else none
    else none
  else none

def isNatEq? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Eq 3 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 1, e.getArg! 2)
  else none

def isNatNe? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Ne 3 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 1, e.getArg! 2)
  else if e.isAppOfArity ``Not 1 then
    isNatEq? (e.getArg! 0)
  else none

/-- Proof of concrete `a ≤ b` (for `a b : Nat`) via `Nat.le_of_ble_eq_true rfl`. -/
def mkConcreteLe (a b : Nat) : Expr :=
  mkApp3 (mkConst ``nat_le_of_ble) (mkNatNum a) (mkNatNum b)
    (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- Proof of concrete `a < b` (for `a b : Nat`) via `Nat.le_of_ble_eq_true rfl`. -/
def mkConcreteLt (a b : Nat) : Expr :=
  mkApp3 (mkConst ``nat_lt_of_blt) (mkNatNum a) (mkNatNum b)
    (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- Proof of `a ≤ b` when `a, b` are concrete numerals (works with any defeq numeral repr). -/
def mkConcreteLeExpr (aE bE : Expr) : Expr :=
  mkApp3 (mkConst ``nat_le_of_ble) aE bE
    (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true))

def mkConcreteLtExpr (aE bE : Expr) : Expr :=
  mkApp3 (mkConst ``nat_lt_of_blt) aE bE
    (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true))

def mkEqTrans (a b c p1 p2 : Expr) : Expr :=
  if a == b then p2
  else if b == c then p1
  else mkApp6 (mkConst ``Eq.trans [Level.succ Level.zero]) natTy a b c p1 p2

def mkEqSymm (a b p : Expr) : Expr :=
  if a == b then p
  else mkApp4 (mkConst ``Eq.symm [Level.succ Level.zero]) natTy a b p

def mkEqReflNat (a : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) natTy a

/-! ### 2.2 Direct `Nat` Linear Sum Normalizer (zero `simp`, zero `ac_rfl`)

Every linear `Nat` expression `e` normalizes to a canonical sorted sum:
`const + k₁ * a₁ + k₂ * a₂ + ...` (represented as a right-nested sum of `k * a` terms followed by
the constant `c`, with `0` omitted unless empty), along with a direct core proof `pf : e = normE`.
-/

/-- Canonical linear form of a `Nat` expression: `const + ∑ (k_i * atom_i)` with `k_i > 0`
and atoms sorted by `atomId` (assigned incrementally in a table). -/
structure LinForm where
  const : Nat := 0
  terms : Array (Nat × Nat) := #[] -- sorted ascending by atomId: `(atomId, coeff)`
  deriving Inhabited

/-- Render a single `(aid, k)` term compactly: `atom` if `k == 1`, else `Nat.mul k atom`. -/
def LinForm.termExpr (atoms : Array Expr) (aid k : Nat) : Expr :=
  if k == 1 then atoms[aid]! else mkNatMul (mkNatNum k) atoms[aid]!

/-- Render a `LinForm` as a compact canonical `Expr` using raw `Nat.add`/`Nat.mul`/`lit`
and omitting `1 *`: right-nested `t₁ + (t₂ + ... + c)`. -/
def LinForm.toExpr (atoms : Array Expr) (lf : LinForm) : Expr :=
  let rec go (i : Nat) : Expr :=
    if h : i < lf.terms.size then
      let (aid, k) := lf.terms[i]
      let termE := LinForm.termExpr atoms aid k
      if i + 1 < lf.terms.size then
        mkNatAdd termE (go (i + 1))
      else if lf.const == 0 then
        termE
      else
        mkNatAdd termE (mkNatNum lf.const)
    else
      mkNatNum lf.const
  termination_by lf.terms.size - i
  go 0

def mkAddEq (a b c d p1 p2 : Expr) : Expr :=
  mkApp6 (mkConst ``nat_add_eq_add) a b c d p1 p2

/-- Combine `termExpr aid k1 + termExpr aid k2 = Nat.mul (k1 + k2) atom` in 1 step! -/
def mkCombTerm (a : Expr) (k1 k2 : Nat) : Expr :=
  if k1 == 1 && k2 == 1 then mkApp (mkConst ``nat_comb_ones) a
  else if k1 == 1 then mkApp2 (mkConst ``nat_comb_one_l) (mkNatNum k2) a
  else if k2 == 1 then mkApp2 (mkConst ``nat_comb_one_r) (mkNatNum k1) a
  else mkApp3 (mkConst ``nat_comb_muls) (mkNatNum k1) (mkNatNum k2) a

/-- Merge two already-canonical `LinForm`s `l1` and `l2` into `(lOut, eOut, pf)` where
`pf : Nat.add e1 e2 = eOut`, using 1-step `nat_merge_*` lemmas (zero `Eq.trans` chains!). -/
partial def mergeCanon (atoms : Array Expr) (l1 l2 : LinForm) : LinForm × Expr × Expr :=
  let e1 := l1.toExpr atoms
  let e2 := l2.toExpr atoms
  -- Base cases: one side is pure constant 0
  if l1.terms.isEmpty && l1.const == 0 then
    (l2, e2, mkApp (mkConst ``Nat.zero_add) e2)
  else if l2.terms.isEmpty && l2.const == 0 then
    (l1, e1, mkApp (mkConst ``Nat.add_zero) e1)
  -- Both pure constants
  else if l1.terms.isEmpty && l2.terms.isEmpty then
    let lOut : LinForm := { const := l1.const + l2.const }
    let eOut := mkNatNum lOut.const
    (lOut, eOut, mkEqReflNat eOut)
  -- Left is pure constant `c1 > 0`, right has terms `(hd2 + rest2)`
  else if l1.terms.isEmpty then
    let (a2, k2) := l2.terms[0]!
    let hd2 := LinForm.termExpr atoms a2 k2
    let rest2 : LinForm := { const := l2.const, terms := l2.terms.extract 1 l2.terms.size }
    if rest2.terms.isEmpty && rest2.const == 0 then
      let lOut : LinForm := { const := l1.const, terms := l2.terms }
      (lOut, mkNatAdd hd2 e1, mkApp2 (mkConst ``Nat.add_comm) e1 hd2)
    else
      let eR2 := rest2.toExpr atoms
      let (lR, eR, pfR) := mergeCanon atoms l1 rest2
      let lOut : LinForm := { const := lR.const, terms := #[(a2, k2)] ++ lR.terms }
      (lOut, mkNatAdd hd2 eR, mkApp5 (mkConst ``nat_merge_gt) e1 hd2 eR2 eR pfR)
  -- Right is pure constant `c2 > 0`, left has terms
  else if l2.terms.isEmpty then
    let (aid1, k1) := l1.terms[0]!
    let hd1 := LinForm.termExpr atoms aid1 k1
    if l1.terms.size == 1 && l1.const == 0 then
      let lOut : LinForm := { const := l2.const, terms := l1.terms }
      let eOut := mkNatAdd hd1 e2
      (lOut, eOut, mkEqReflNat eOut)
    else
      let rest1 : LinForm := { const := l1.const, terms := l1.terms.extract 1 l1.terms.size }
      let eRest1 := rest1.toExpr atoms
      let (lR, eR, pfR) := mergeCanon atoms rest1 l2
      let lOut : LinForm := { const := lR.const, terms := #[(aid1, k1)] ++ lR.terms }
      (lOut, mkNatAdd hd1 eR, mkApp5 (mkConst ``nat_merge_lt) hd1 eRest1 e2 eR pfR)
  -- Both sides have at least one term
  else
    let (a1, k1) := l1.terms[0]!
    let (a2, k2) := l2.terms[0]!
    let hd1 := LinForm.termExpr atoms a1 k1
    let hd2 := LinForm.termExpr atoms a2 k2
    let rest1 : LinForm := { const := l1.const, terms := l1.terms.extract 1 l1.terms.size }
    let rest2 : LinForm := { const := l2.const, terms := l2.terms.extract 1 l2.terms.size }
    let hasR1 := !(rest1.terms.isEmpty && rest1.const == 0)
    let hasR2 := !(rest2.terms.isEmpty && rest2.const == 0)
    if a1 < a2 then
      if !hasR1 then
        let lOut : LinForm := { const := l2.const, terms := #[(a1, k1)] ++ l2.terms }
        let eOut := mkNatAdd hd1 e2
        (lOut, eOut, mkEqReflNat eOut)
      else
        let eR1 := rest1.toExpr atoms
        let (lR, eR, pfR) := mergeCanon atoms rest1 l2
        let lOut : LinForm := { const := lR.const, terms := #[(a1, k1)] ++ lR.terms }
        (lOut, mkNatAdd hd1 eR, mkApp5 (mkConst ``nat_merge_lt) hd1 eR1 e2 eR pfR)
    else if a2 < a1 then
      if !hasR2 then
        let lOut : LinForm := { const := l1.const, terms := #[(a2, k2)] ++ l1.terms }
        (lOut, mkNatAdd hd2 e1, mkApp2 (mkConst ``Nat.add_comm) e1 hd2)
      else
        let eR2 := rest2.toExpr atoms
        let (lR, eR, pfR) := mergeCanon atoms l1 rest2
        let lOut : LinForm := { const := lR.const, terms := #[(a2, k2)] ++ lR.terms }
        (lOut, mkNatAdd hd2 eR, mkApp5 (mkConst ``nat_merge_gt) e1 hd2 eR2 eR pfR)
    else
      -- Same atom `a1 == a2`: combine in 1 step!
      let kSum := k1 + k2
      let hdComb := mkNatMul (mkNatNum kSum) atoms[a1]!
      let pfComb := mkCombTerm atoms[a1]! k1 k2
      match hasR1, hasR2 with
      | false, false =>
        ({ terms := #[(a1, kSum)] }, hdComb, pfComb)
      | true, false =>
        let eR1 := rest1.toExpr atoms
        let lOut : LinForm := { const := l1.const, terms := #[(a1, kSum)] ++ rest1.terms }
        (lOut, mkNatAdd hdComb eR1, mkApp5 (mkConst ``nat_merge_eq_l) hd1 eR1 hd2 hdComb pfComb)
      | false, true =>
        let eR2 := rest2.toExpr atoms
        let lOut : LinForm := { const := l2.const, terms := #[(a1, kSum)] ++ rest2.terms }
        (lOut, mkNatAdd hdComb eR2, mkApp5 (mkConst ``nat_merge_eq_r) hd1 hd2 eR2 hdComb pfComb)
      | true, true =>
        let eR1 := rest1.toExpr atoms
        let eR2 := rest2.toExpr atoms
        let (lR, eR, pfR) := mergeCanon atoms rest1 rest2
        let lOut : LinForm := { const := lR.const, terms := #[(a1, kSum)] ++ lR.terms }
        if lR.terms.isEmpty && lR.const == 0 then
          (lOut, hdComb, mkApp7 (mkConst ``nat_merge_eq_lr_zero) hd1 eR1 hd2 eR2 hdComb pfComb pfR)
        else
          (lOut, mkNatAdd hdComb eR, mkApp8 (mkConst ``nat_merge_eq_lr) hd1 eR1 hd2 eR2 hdComb eR pfComb pfR)

/-- Scale a canonical `LinForm` by a numeral `k`: returns `(lOut, eOut, pf : Nat.mul k e = eOut)`. -/
partial def scaleCanon (atoms : Array Expr) (k : Nat) (l : LinForm) : LinForm × Expr × Expr :=
  let e := l.toExpr atoms
  let kE := mkNatNum k
  if k == 0 then
    ({}, mkNatNum 0, mkApp (mkConst ``Nat.zero_mul) e)
  else if k == 1 then
    (l, e, mkApp (mkConst ``Nat.one_mul) e)
  else if l.terms.isEmpty then
    let lOut : LinForm := { const := k * l.const }
    let eOut := mkNatNum lOut.const
    (lOut, eOut, mkEqReflNat eOut)
  else
    let (a, c) := l.terms[0]!
    let hd := LinForm.termExpr atoms a c
    let hdNew := mkNatMul (mkNatNum (k * c)) atoms[a]!
    let pfHd :=
      if c == 1 then mkEqReflNat hdNew
      else mkApp3 (mkConst ``nat_scale_mul) kE (mkNatNum c) atoms[a]!
    let rest : LinForm := { const := l.const, terms := l.terms.extract 1 l.terms.size }
    if rest.terms.isEmpty && rest.const == 0 then
      ({ terms := #[(a, k * c)] }, hdNew, pfHd)
    else
      let eR := rest.toExpr atoms
      let (lR, eR', pfR) := scaleCanon atoms k rest
      let lOut : LinForm := { const := lR.const, terms := #[(a, k * c)] ++ lR.terms }
      (lOut, mkNatAdd hdNew eR', mkApp7 (mkConst ``nat_scale_step) kE hd eR hdNew eR' pfHd pfR)

/-- Atom table + equality-substitution map shared during one `prove` call. -/
structure NormEnv where
  atoms : Array Expr := #[]
  atomMap : Std.HashMap Expr Nat := {}
  /-- Acyclic `=` definitions `atom → (rhs, pf : atom = rhs)` for normalizing through `let`/eq hyps. -/
  eqDefs : Std.HashMap Expr (Expr × Expr) := {}
  deriving Inhabited

def NormEnv.intern (env : NormEnv) (e : Expr) : NormEnv × Nat :=
  match env.atomMap.get? e with
  | some id => (env, id)
  | none =>
    let id := env.atoms.size
    ({ env with atoms := env.atoms.push e, atomMap := env.atomMap.insert e id }, id)

/-- Pure-data linear sum normalizer (ZERO `Expr` allocations!), used to index context facts
in nanoseconds and only build proof terms lazily for the facts that actually enter the proof. -/
def LinForm.add (l1 l2 : LinForm) : LinForm :=
  let rec go (i j : Nat) (acc : Array (Nat × Nat)) : Array (Nat × Nat) :=
    if hi : i < l1.terms.size then
      if hj : j < l2.terms.size then
        let (a1, k1) := l1.terms[i]
        let (a2, k2) := l2.terms[j]
        if a1 == a2 then go (i + 1) (j + 1) (acc.push (a1, k1 + k2))
        else if a1 < a2 then go (i + 1) j (acc.push (a1, k1))
        else go i (j + 1) (acc.push (a2, k2))
      else acc ++ l1.terms.extract i l1.terms.size
    else acc ++ l2.terms.extract j l2.terms.size
  { const := l1.const + l2.const, terms := go 0 0 #[] }

def LinForm.scale (k : Nat) (l : LinForm) : LinForm :=
  if k == 0 then {}
  else if k == 1 then l
  else { const := k * l.const, terms := l.terms.map fun (a, c) => (a, k * c) }

def LinForm.scaleRel (k : Nat) (lL lR : LinForm) (strict : Bool) : LinForm × LinForm × Bool :=
  if k == 1 then (lL, lR, strict)
  else if strict then
    let sL := lL.scale k
    ({ sL with const := sL.const + k }, lR.scale k, false)
  else
    (lL.scale k, lR.scale k, false)

partial def normalizeNatPure (env : NormEnv) (e : Expr) (subFuel : Nat := 12) :
    NormEnv × LinForm :=
  let e0 := stripLets e
  -- Unwrap `(Fin.mk v h).val` definitionally
  if e0.isAppOfArity ``Fin.val 2 && (e0.getArg! 1).consumeMData.isAppOfArity ``Fin.mk 3 then
    normalizeNatPure env ((e0.getArg! 1).consumeMData.getArg! 1) subFuel
  else if let some (a, b) := isNatAbsDiff? e0 then
    if a == b then (env, { const := 0 })
    else
      let (env, id) := env.intern e0
      (env, { terms := #[(id, 1)] })
  else if let some (a, b) := isNatSub? e0 then
    if getNatNum? b == some 0 then
      normalizeNatPure env a subFuel
    else if getNatNum? a == some 0 || a.consumeMData == b.consumeMData then
      (env, { const := 0 })
    else if let (some ka, some kb) := (getNatNum? a, getNatNum? b) then
      (env, { const := ka - kb })
    else if subFuel > 0 && env.eqDefs.contains e0 then
      let (rhs, _) := env.eqDefs.get! e0
      normalizeNatPure env rhs (subFuel - 1)
    else
      let (env, id) := env.intern e0
      (env, { terms := #[(id, 1)] })
  else if let some n := getNatNum? e0 then
    (env, { const := n })
  else if let some (a, b) := isNatAdd? e0 then
    let (env, la) := normalizeNatPure env a subFuel
    let (env, lb) := normalizeNatPure env b subFuel
    (env, la.add lb)
  else if e0.isAppOfArity ``Nat.succ 1 then
    let (env, la) := normalizeNatPure env e0.appArg! subFuel
    (env, { la with const := la.const + 1 })
  else if let some (a, b) := isNatMul? e0 then
    if let some k := getNatNum? a then
      let (env, lb) := normalizeNatPure env b subFuel
      (env, lb.scale k)
    else if let some k := getNatNum? b then
      let (env, la) := normalizeNatPure env a subFuel
      (env, la.scale k)
    else if subFuel > 0 && env.eqDefs.contains e0 then
      let (rhs, _) := env.eqDefs.get! e0
      normalizeNatPure env rhs (subFuel - 1)
    else
      let (env, id) := env.intern e0
      (env, { terms := #[(id, 1)] })
  else if subFuel > 0 && env.eqDefs.contains e0 then
    let (rhs, _) := env.eqDefs.get! e0
    normalizeNatPure env rhs (subFuel - 1)
  else
    let (env, id) := env.intern e0
    (env, { terms := #[(id, 1)] })

/-- Normalize any `Nat` expression `e` into `(env', lf, pf : e = lf.toExpr env'.atoms)`.
Expands `+`, `Nat.succ`, numeral `*`, `(Fin.mk v h).val`, and acyclic `eqDefs` substitutions. -/
partial def normalizeNat (env : NormEnv) (e : Expr) (subFuel : Nat := 12) :
    NormEnv × LinForm × Expr :=
  let e0 := stripLets e
  -- 0. `(Fin.mk v h).val` is definitionally `v`
  if e0.isAppOfArity ``Fin.val 2 && (e0.getArg! 1).consumeMData.isAppOfArity ``Fin.mk 3 then
    let v := (e0.getArg! 1).consumeMData.getArg! 1
    let (env, lv, pfv) := normalizeNat env v subFuel
    (env, lv, mkEqTrans e0 v (lv.toExpr env.atoms) (mkEqReflNat e0) pfv)
  -- 0b. `Int.natAbs ((a : Int) - (a : Int)) = 0`
  else if let some (a, b) := isNatAbsDiff? e0 then
    if a == b then
      (env, { const := 0 }, mkApp (mkConst ``nat_natAbs_sub_self) a)
    else
      let (env, id) := env.intern e0
      (env, { terms := #[(id, 1)] }, mkEqReflNat e0)
  -- 0c. Trivial `Nat.sub` identities (`a - 0 = a`, `0 - b = 0`, `a - a = 0`, numeral subtraction)
  else if let some (a, b) := isNatSub? e0 then
    if getNatNum? b == some 0 then
      let (env, la, pfa) := normalizeNat env a subFuel
      (env, la, mkEqTrans e0 a (la.toExpr env.atoms) (mkApp (mkConst ``Nat.sub_zero) a) pfa)
    else if getNatNum? a == some 0 then
      (env, { const := 0 }, mkApp (mkConst ``Nat.zero_sub) b)
    else if a.consumeMData == b.consumeMData then
      (env, { const := 0 }, mkApp (mkConst ``Nat.sub_self) a)
    else if let (some ka, some kb) := (getNatNum? a, getNatNum? b) then
      (env, { const := ka - kb }, mkEqReflNat e0)
    else if subFuel > 0 && env.eqDefs.contains e0 then
      let (rhs, pfEq) := env.eqDefs.get! e0
      let (env, lr, pfr) := normalizeNat env rhs (subFuel - 1)
      (env, lr, mkEqTrans e0 rhs (lr.toExpr env.atoms) pfEq pfr)
    else
      let (env, id) := env.intern e0
      (env, { terms := #[(id, 1)] }, mkEqReflNat e0)
  -- 1. Concrete numeral
  else if let some n := getNatNum? e0 then
    let lf : LinForm := { const := n }
    (env, lf, mkEqReflNat e0)
  -- 2. `a + b`
  else if let some (a, b) := isNatAdd? e0 then
    let (env, la, pfa) := normalizeNat env a subFuel
    let (env, lb, pfb) := normalizeNat env b subFuel
    let ea' := la.toExpr env.atoms
    let eb' := lb.toExpr env.atoms
    let (lm, em, pfm) := mergeCanon env.atoms la lb
    let pf1 := mkAddEq a ea' b eb' pfa pfb
    (env, lm, mkEqTrans e0 (mkNatAdd ea' eb') em pf1 pfm)
  -- 3. `Nat.succ a`
  else if e0.isAppOfArity ``Nat.succ 1 then
    let a := e0.appArg!
    let (env, la, pfa) := normalizeNat env a subFuel
    let ea' := la.toExpr env.atoms
    let l1 : LinForm := { const := 1 }
    let (lm, em, pfm) := mergeCanon env.atoms la l1
    let pf0 := mkApp (mkConst ``nat_succ_eq_add_one) a
    let pf1 := mkAddEq a ea' (mkNatNum 1) (mkNatNum 1) pfa (mkEqReflNat (mkNatNum 1))
    (env, lm, mkEqTrans e0 (mkNatAdd a (mkNatNum 1)) em pf0
      (mkEqTrans (mkNatAdd a (mkNatNum 1)) (mkNatAdd ea' (mkNatNum 1)) em pf1 pfm))
  -- 4. `k * a` or `a * k` where `k` is a numeral
  else if let some (a, b) := isNatMul? e0 then
    if let some k := getNatNum? a then
      let (env, lb, pfb) := normalizeNat env b subFuel
      let eb' := lb.toExpr env.atoms
      let (ls, es, pfs) := scaleCanon env.atoms k lb
      let pf1 := mkApp4 (mkConst ``nat_mul_eq_mul_left) a b eb' pfb
      (env, ls, mkEqTrans e0 (mkNatMul a eb') es pf1 pfs)
    else if let some k := getNatNum? b then
      let (env, la, pfa) := normalizeNat env a subFuel
      let ea' := la.toExpr env.atoms
      let (ls, es, pfs) := scaleCanon env.atoms k la
      let pfComm := mkApp2 (mkConst ``Nat.mul_comm) a b
      let pf1 := mkApp4 (mkConst ``nat_mul_eq_mul_left) b a ea' pfa
      (env, ls, mkEqTrans e0 (mkNatMul b a) es pfComm
        (mkEqTrans (mkNatMul b a) (mkNatMul b ea') es pf1 pfs))
    else if subFuel > 0 && env.eqDefs.contains e0 then
      let (rhs, pfEq) := env.eqDefs.get! e0
      let (env, lr, pfr) := normalizeNat env rhs (subFuel - 1)
      (env, lr, mkEqTrans e0 rhs (lr.toExpr env.atoms) pfEq pfr)
    else
      let (env, id) := env.intern e0
      (env, { terms := #[(id, 1)] }, mkEqReflNat e0)
  -- 5. Acyclic equality substitution if registered
  else if subFuel > 0 && env.eqDefs.contains e0 then
    let (rhs, pfEq) := env.eqDefs.get! e0
    let (env, lr, pfr) := normalizeNat env rhs (subFuel - 1)
    (env, lr, mkEqTrans e0 rhs (lr.toExpr env.atoms) pfEq pfr)
  -- 6. Opaque atom (`x`, `xs.length`, `2 ^ w`, `a - b`, `Fin.val x`, `min a b`, etc.)
  else
    let (env, id) := env.intern e0
    let lf : LinForm := { terms := #[(id, 1)] }
    (env, lf, mkEqReflNat e0)

/-! ### 2.3 Direct componentwise `LinForm` comparison (0 hypotheses!) -/

def LinForm.eq (l1 l2 : LinForm) : Bool :=
  l1.const == l2.const && l1.terms == l2.terms

/-- Check whether `l1 ≤ l2` (if `!strict`) or `l1 < l2` (if `strict`) holds purely by
componentwise coefficient dominance (0 hypotheses!). -/
def LinForm.domCheck (l1 l2 : LinForm) (strict : Bool) : Bool :=
  let okConst := if strict then l1.const < l2.const else l1.const ≤ l2.const
  if !okConst then false
  else
    let rec go (i j : Nat) : Bool :=
      if hi : i < l1.terms.size then
        let (a1, k1) := l1.terms[i]
        if hj : j < l2.terms.size then
          let (a2, k2) := l2.terms[j]
          if a1 == a2 then
            if k1 ≤ k2 then go (i + 1) (j + 1) else false
          else if a2 < a1 then
            go i (j + 1)
          else
            false
        else
          false
      else true
    go 0 0

/-- Pure-data `J_cancel` check (zero `Expr` allocations, ~200 ns): returns `true` iff
`hL ≤/< hR` directly implies `gL ≤/< gR` via adding and cancelling `hL`. -/
def canCancelWith (gL gR : LinForm) (gStrict : Bool) (hL hR : LinForm) (hStrict : Bool) : Bool :=
  let (hL', hStrict') :=
    if !gStrict && hStrict then ({ hL with const := hL.const + 1 }, false)
    else (hL, hStrict)
  let needDomStrict := gStrict && !hStrict'
  LinForm.domCheck (gL.add hR) (gR.add hL') needDomStrict

/-- Build direct core proof of `l1.toExpr ≤ l2.toExpr` (or `<` if `strict`) when `domCheck` holds! -/
partial def proveLinDom (atoms : Array Expr) (l1 l2 : LinForm) (strict : Bool) : Expr :=
  let e1 := l1.toExpr atoms
  let e2 := l2.toExpr atoms
  if l1.terms.isEmpty && l2.terms.isEmpty then
    if strict then mkConcreteLt l1.const l2.const else mkConcreteLe l1.const l2.const
  else if l1.terms.isEmpty then
    -- `c1 ≤ (t2 + rest2)` or `c1 < (t2 + rest2)` via `Nat.le_add_left` / `Nat.lt_of_lt_of_le`
    let (a2, k2) := l2.terms[0]!
    let hd2 := LinForm.termExpr atoms a2 k2
    let rest2 : LinForm := { const := l2.const, terms := l2.terms.extract 1 l2.terms.size }
    if rest2.terms.isEmpty && rest2.const == 0 then
      -- `c1 ≤ hd2` impossible unless `c1 = 0` and `!strict`
      mkApp (mkConst ``Nat.zero_le) hd2
    else
      let eR2 := rest2.toExpr atoms
      let pfR := proveLinDom atoms l1 rest2 strict
      if strict then
        mkApp5 (mkConst ``nat_lt_of_lt_of_le) e1 eR2 e2 pfR
          (mkApp2 (mkConst ``Nat.le_add_left) eR2 hd2)
      else
        mkApp5 (mkConst ``Nat.le_trans) e1 eR2 e2 pfR
          (mkApp2 (mkConst ``Nat.le_add_left) eR2 hd2)
  else
    let (a1, k1) := l1.terms[0]!
    let (a2, k2) := l2.terms[0]!
    let hd1 := LinForm.termExpr atoms a1 k1
    let hd2 := LinForm.termExpr atoms a2 k2
    let rest1 : LinForm := { const := l1.const, terms := l1.terms.extract 1 l1.terms.size }
    let rest2 : LinForm := { const := l2.const, terms := l2.terms.extract 1 l2.terms.size }
    if a2 < a1 then
      -- Drop extra head term `hd2` on RHS (`e1 ≤ eR2 ≤ hd2 + eR2`)
      let eR2 := rest2.toExpr atoms
      let pfR := proveLinDom atoms l1 rest2 strict
      if strict then
        mkApp5 (mkConst ``nat_lt_of_lt_of_le) e1 eR2 e2 pfR
          (mkApp2 (mkConst ``Nat.le_add_left) eR2 hd2)
      else
        mkApp5 (mkConst ``Nat.le_trans) e1 eR2 e2 pfR
          (mkApp2 (mkConst ``Nat.le_add_left) eR2 hd2)
    else
      -- `a1 == a2` and `k1 ≤ k2`
      let pfHd :=
        if k1 == k2 then mkApp (mkConst ``Nat.le_refl) hd1
        else if k1 == 1 then
          mkApp3 (mkConst ``nat_le_self_mul_left) atoms[a1]! (mkNatNum k2) (mkConcreteLe 1 k2)
        else mkApp4 (mkConst ``nat_mul_le_mul_coeff) (mkNatNum k1) (mkNatNum k2) atoms[a1]!
          (mkConcreteLe k1 k2)
      let hasR1 := !(rest1.terms.isEmpty && rest1.const == 0)
      let hasR2 := !(rest2.terms.isEmpty && rest2.const == 0)
      match hasR1, hasR2 with
      | false, false => pfHd
      | false, true =>
        -- `hd1 ≤ hd2 + eR2` (non-strict, since `c1 = 0`) or `hd1 < hd2 + eR2` (if `0 < c2`!)
        let eR2 := rest2.toExpr atoms
        if strict then
          let pf0 := proveLinDom atoms {} rest2 true -- `0 < eR2`
          let p1 := mkApp6 (mkConst ``nat_add_lt_add_of_le_of_lt) hd1 hd2 (mkNatNum 0) eR2 pfHd pf0
          mkApp5 (mkConst ``nat_lt_of_eq_left) hd1 (mkNatAdd hd1 (mkNatNum 0)) e2
            (mkEqSymm (mkNatAdd hd1 (mkNatNum 0)) hd1 (mkApp (mkConst ``Nat.add_zero) hd1)) p1
        else
          mkApp5 (mkConst ``Nat.le_trans) hd1 hd2 e2 pfHd
            (mkApp2 (mkConst ``Nat.le_add_right) hd2 eR2)
      | true, true =>
        let eR1 := rest1.toExpr atoms
        let eR2 := rest2.toExpr atoms
        let pfR := proveLinDom atoms rest1 rest2 strict
        if strict then
          mkApp6 (mkConst ``nat_add_lt_add_of_le_of_lt) hd1 hd2 eR1 eR2 pfHd pfR
        else
          mkApp6 (mkConst ``nat_add_le_add_of_le_of_le) hd1 hd2 eR1 eR2 pfHd pfR
      | true, false =>
        -- Unreachable when `domCheck` succeeded
        pfHd

/-- Subtract common terms from `l1` and `l2`: returns `(common, rem1, rem2)` such that
`l1 = rem1 + common` and `l2 = rem2 + common`! -/
def LinForm.splitCommon (l1 l2 : LinForm) : LinForm × LinForm × LinForm :=
  let cMin := min l1.const l2.const
  let rec go (i j : Nat) (com r1 r2 : Array (Nat × Nat)) :
      Array (Nat × Nat) × Array (Nat × Nat) × Array (Nat × Nat) :=
    if hi : i < l1.terms.size then
      if hj : j < l2.terms.size then
        let (a1, k1) := l1.terms[i]
        let (a2, k2) := l2.terms[j]
        if a1 == a2 then
          let km := min k1 k2
          let com' := com.push (a1, km)
          let r1' := if k1 > km then r1.push (a1, k1 - km) else r1
          let r2' := if k2 > km then r2.push (a2, k2 - km) else r2
          go (i + 1) (j + 1) com' r1' r2'
        else if a1 < a2 then
          go (i + 1) j com (r1.push (a1, k1)) r2
        else
          go i (j + 1) com r1 (r2.push (a2, k2))
      else
        (com, r1 ++ l1.terms.extract i l1.terms.size, r2)
    else
      (com, r1, r2 ++ l2.terms.extract j l2.terms.size)
  let (comT, r1T, r2T) := go 0 0 #[] #[] #[]
  ({ const := cMin, terms := comT },
   { const := l1.const - cMin, terms := r1T },
   { const := l2.const - cMin, terms := r2T })

def LinForm.isZero (l : LinForm) : Bool :=
  l.const == 0 && l.terms.isEmpty

/-- Pure-data componentwise subtraction `a - b`: returns `some (a - b)` iff `b ≤ a` componentwise. -/
def LinForm.sub? (a b : LinForm) : Option LinForm :=
  if a.const < b.const then none
  else
    let rec go (i j : Nat) (acc : Array (Nat × Nat)) : Option (Array (Nat × Nat)) :=
      if hj : j < b.terms.size then
        let (bId, bK) := b.terms[j]
        if hi : i < a.terms.size then
          let (aId, aK) := a.terms[i]
          if aId == bId then
            if aK < bK then none
            else if aK == bK then go (i + 1) (j + 1) acc
            else go (i + 1) (j + 1) (acc.push (aId, aK - bK))
          else if aId < bId then
            go (i + 1) j (acc.push (aId, aK))
          else none
        else none
      else
        some (acc ++ a.terms.extract i a.terms.size)
    match go 0 0 #[] with
    | some ts => some { const := a.const - b.const, terms := ts }
    | none => none

/-- Pure-data clamped subtraction `a - b` in `Nat` (`max(a_i - b_i, 0)`): ALWAYS satisfies
`a ≤ (a.subClamp b) + b` componentwise in `Nat`, so replacing `f.lfL` with `f.lfR` in `curL`
via `(curL.subClamp fL).add fR` is ALWAYS sound even when `fL` has extra atoms not in `curL`! -/
def LinForm.subClamp (a b : LinForm) : LinForm :=
  let rec go (i j : Nat) (acc : Array (Nat × Nat)) : Array (Nat × Nat) :=
    if hi : i < a.terms.size then
      let (aId, aK) := a.terms[i]
      if hj : j < b.terms.size then
        let (bId, bK) := b.terms[j]
        if aId == bId then
          if aK > bK then go (i + 1) (j + 1) (acc.push (aId, aK - bK))
          else go (i + 1) (j + 1) acc
        else if aId < bId then
          go (i + 1) j (acc.push (aId, aK))
        else
          go i (j + 1) acc
      else acc ++ a.terms.extract i a.terms.size
    else acc
  { const := a.const - b.const, terms := go 0 0 #[] }

/-- Look up the coefficient of `aid` in sorted `l.terms` (0 if absent). -/
def LinForm.coeffOf (l : LinForm) (aid : Nat) : Nat :=
  match l.terms.find? (fun p => p.1 == aid) with
  | some (_, k) => k
  | none => 0

/-! ### 2.3b Simple `Int` Difference Normalizer (used for both `Int` goals and `Int` hypotheses) -/

private def intNatCastArg? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``Int then
    match (e.getArg! 1).consumeMData with
    | .lit (.natVal k) => some (mkNatNum k)
    | _ => none
  else if e.isAppOfArity ``Int.ofNat 1 then some e.appArg!
  else if e.isAppOfArity ``Nat.cast 3 && (e.getArg! 0).isConstOf ``Int then some (e.getArg! 2)
  else none

partial def intToDiff? (e : Expr) (depth : Nat := 64) : Option (Expr × Expr × Expr) :=
  if depth == 0 then none
  else
    let e := e.consumeMData
    if let some a := intNatCastArg? e then
      some (a, mkNatNum 0, mkApp (mkConst ``int_diff_ofNat) a)
    else if e.isAppOfArity ``Int.negSucc 1 then
      let k := e.appArg!
      some (mkNatNum 0, mkNatAdd k (mkNatNum 1), mkApp (mkConst ``int_diff_negSucc) k)
    else if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 0).isConstOf ``Int then
      let x := e.getArg! 4; let y := e.getArg! 5
      match intToDiff? x (depth - 1) with
      | some (p1, n1, pf1) =>
        if let some k := intNatCastArg? y then
          some (mkNatAdd p1 k, n1, mkApp5 (mkConst ``int_diff_add_nat) x p1 n1 k pf1)
        else
          match intToDiff? y (depth - 1) with
          | some (p2, n2, pf2) =>
            some (mkNatAdd p1 p2, mkNatAdd n1 n2,
              mkApp8 (mkConst ``int_diff_add) x y p1 n1 p2 n2 pf1 pf2)
          | none => none
      | none => none
    else if e.isAppOfArity ``HSub.hSub 6 && (e.getArg! 0).isConstOf ``Int then
      let x := e.getArg! 4; let y := e.getArg! 5
      match intToDiff? x (depth - 1) with
      | some (p1, n1, pf1) =>
        if let some k := intNatCastArg? y then
          some (p1, mkNatAdd n1 k, mkApp5 (mkConst ``int_diff_sub_nat) x p1 n1 k pf1)
        else
          match intToDiff? y (depth - 1) with
          | some (p2, n2, pf2) =>
            some (mkNatAdd p1 n2, mkNatAdd n1 p2,
              mkApp8 (mkConst ``int_diff_sub) x y p1 n1 p2 n2 pf1 pf2)
          | none => none
      | none => none
    else if e.isAppOfArity ``Neg.neg 3 && (e.getArg! 0).isConstOf ``Int then
      match intToDiff? (e.getArg! 2) (depth - 1) with
      | some (p, n, pf) =>
        some (n, p, mkApp4 (mkConst ``int_diff_neg) (e.getArg! 2) p n pf)
      | none => none
    else if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 0).isConstOf ``Int then
      let a := e.getArg! 4; let b := e.getArg! 5
      -- Match `omega`: only scale by concrete numeral coefficients (never non-numeral `(x : Int) * e`).
      if let some kE := intNatCastArg? a then
        if (getNatNum? kE).isSome then
          match intToDiff? b (depth - 1) with
          | some (p, n, pf) =>
            some (mkNatMul kE p, mkNatMul kE n, mkApp5 (mkConst ``int_diff_mul_nat) b kE p n pf)
          | none => none
        else none
      else if let some kE := intNatCastArg? b then
        if (getNatNum? kE).isSome then
          match intToDiff? a (depth - 1) with
          | some (p, n, pf) =>
            some (mkNatMul kE p, mkNatMul kE n, mkApp5 (mkConst ``int_diff_mul_nat_right) a kE p n pf)
          | none => none
        else none
      else none
    else none

/-! ### 2.4 Context Fact Base (`FactBase`) -/

/-- A single `Nat` order fact `lhs ≤ rhs` (if `!strict`) or `lhs < rhs` (if `strict`),
with both original expressions and pre-normalized `LinForm`s (normalization proofs built lazily). -/
structure NatFact where
  lhs     : Expr
  rhs     : Expr
  strict  : Bool
  pf      : Expr
  lfL     : LinForm
  lfR     : LinForm
  deriving Inhabited

/-- A conditional fact `0 < cond → NatFact`, e.g. from `sep_enter` `hatom`s. -/
structure CondFact where
  condExpr : Expr
  conclusion : Expr
  pfLam : Expr
  deriving Inhabited

structure FactBase where
  env       : NormEnv := {}
  facts     : Array NatFact := #[]
  eqs       : Array (Expr × Expr × Expr) := #[] -- `(a, b, pf : a = b)`
  neqs      : Array (Expr × Expr × Expr) := #[] -- `(a, b, pf : a ≠ b)`
  condFacts : Array CondFact := #[]
  /-- Atom-indexed maps for O(1) lookup in `findLinearChain` (replaces O(N) scans in interpreter!). -/
  byLhsAny  : Std.HashMap Nat (Array Nat) := {}
  byRhsAny  : Std.HashMap Nat (Array Nat) := {}
  byConstL  : Array Nat := #[] -- facts whose non-strict LHS (`lfL + strict?1:0`) has `const > 0` and no atoms
  /-- Fast budget counter to guarantee fail-fast termination. -/
  fuel      : Nat := 48
  /-- `Nat` `let`-bound `FVarId`s registered in `eqDefs` (so `mkAuxTheorem` knows when `zetaDelta := true` is needed). -/
  natLetFVars : Array FVarId := #[]
  /-- Guard so Step 6b (`c ≤ x - y` unlocking) runs at most once per `FactBase` (zero recursion!). -/
  subUnlocked : Bool := false
  deriving Inhabited

def FactBase.addNatFact (fb : FactBase) (lhs rhs : Expr) (strict : Bool) (pf : Expr) : FactBase :=
  let (env1, lfL) := normalizeNatPure fb.env lhs
  let (env2, lfR) := normalizeNatPure env1 rhs
  -- Skip tautological `lfL ≤ lfL` (common when `eqDefs` already equated both sides!),
  -- EXCEPT keep `Nat.sub` facts when `lhs != rhs` so Step 6b can unlock `a - b ≤ c - d`!
  if !strict && lfL.eq lfR && (lhs == rhs || ((isNatSub? lhs).isNone && (isNatSub? rhs).isNone)) then
    { fb with env := env2 }
  else
    let idx := fb.facts.size
    let f : NatFact := { lhs, rhs, strict, pf, lfL, lfR }
    let byL := lfL.terms.foldl (init := fb.byLhsAny) fun m (aid, _) =>
      m.insert aid ((m.getD aid #[]).push idx)
    let byR := lfR.terms.foldl (init := fb.byRhsAny) fun m (aid, _) =>
      m.insert aid ((m.getD aid #[]).push idx)
    let hasConstL := lfL.const > 0 || strict
    let byC := if hasConstL then fb.byConstL.push idx else fb.byConstL
    { fb with env := env2, facts := fb.facts.push f, byLhsAny := byL, byRhsAny := byR, byConstL := byC }

/-- Small syntax size estimate for orienting `eqDefs` (capped at `limit`). -/
partial def exprSizeCapped (e : Expr) (limit : Nat := 32) : Nat :=
  let rec go (e : Expr) (acc : Nat) : Nat :=
    if acc ≥ limit then limit
    else match e with
    | .app f a => go a (go f (acc + 1))
    | .mdata _ b => go b acc
    | .proj _ _ b => go b (acc + 1)
    | _ => acc + 1
  go e 0

/-- True iff `e` is a linear `Nat` combination (`+`, `Nat.succ`, numeral `*`, and opaque leaf atoms
like `fvar`, `ds.length`, `P.m`, `O'.V`, `a - b`), excluding `^` and non-linear `sum * sum`.
Never walks into opaque leaf atoms (so proof terms inside `Fin.mk`/`List.getElem` are O(1)!). -/
partial def isPureLinearNat (e : Expr) (depth : Nat := 10) : Bool :=
  if depth == 0 then false
  else
    let e := e.consumeMData
    if (getNatNum? e).isSome then true
    else if e.isFVar then true
    else if let some (a, b) := isNatAdd? e then
      isPureLinearNat a (depth - 1) && isPureLinearNat b (depth - 1)
    else if e.isAppOfArity ``Nat.succ 1 then
      isPureLinearNat e.appArg! (depth - 1)
    else if let some (a, b) := isNatMul? e then
      if (getNatNum? a).isSome then isPureLinearNat b (depth - 1)
      else if (getNatNum? b).isSome then isPureLinearNat a (depth - 1)
      else true -- opaque product atom (`B * B`, `capOut * qW`, etc.)
    else if e.isAppOfArity ``HPow.hPow 6 then
      false
    else
      true -- opaque `Nat` leaf atom (`P.m`, `ds.length`, `O'.V`, `a - b`, `folioApexBudget ...`)

/-- Add a `Nat` order fact AND recursive unconditional `Nat.sub` derivations from it:
- `x - y ≤ c → x ≤ c + y`, `x - y < c → x < c + y`
- `c < x - y → c + y < x ∧ c < x`
- `c ≤ x - y → c ≤ x` (and `c + y ≤ x` when `c` is concrete `> 0`)
Adds the cleanest `Nat.sub`-free derived facts FIRST so `byLhsAny`/`byConstL` visit them before
raw `Nat.sub` facts! -/
partial def FactBase.addNatFactWithSub (fb : FactBase) (a b : Expr) (strict : Bool) (pf : Expr)
    (subDepth : Nat := 4) : FactBase :=
  if subDepth == 0 then fb.addNatFact a b strict pf
  else if strict then
    let fb :=
      match isNatMax? a with
      | some (x, y) =>
        let fb := fb.addNatFactWithSub x b true (mkApp4 (mkConst ``nat_left_lt_of_max_lt) x y b pf) (subDepth - 1)
        fb.addNatFactWithSub y b true (mkApp4 (mkConst ``nat_right_lt_of_max_lt) x y b pf) (subDepth - 1)
      | none => fb
    let fb :=
      match isNatMin? b with
      | some (x, y) =>
        let fb := fb.addNatFactWithSub a x true (mkApp4 (mkConst ``nat_lt_left_of_lt_min) a x y pf) (subDepth - 1)
        fb.addNatFactWithSub a y true (mkApp4 (mkConst ``nat_lt_right_of_lt_min) a x y pf) (subDepth - 1)
      | none => fb
    let fb :=
      match isNatSub? a with
      | some (x, y) =>
        fb.addNatFactWithSub x (mkNatAdd b y) true
          (mkApp4 (mkConst ``nat_lt_add_of_sub_lt) x y b pf) (subDepth - 1)
      | none => fb
    let fb :=
      match isNatSub? b with
      | some (x, y) =>
        fb.addNatFactWithSub (mkNatAdd a y) x true
          (mkApp4 (mkConst ``nat_add_lt_of_lt_sub) a x y pf) (subDepth - 1)
      | none => fb
    fb.addNatFact a b true pf
  else
    let fb :=
      match isNatMax? a with
      | some (x, y) =>
        let fb := fb.addNatFactWithSub x b false (mkApp4 (mkConst ``nat_left_le_of_max_le) x y b pf) (subDepth - 1)
        fb.addNatFactWithSub y b false (mkApp4 (mkConst ``nat_right_le_of_max_le) x y b pf) (subDepth - 1)
      | none => fb
    let fb :=
      match isNatMin? b with
      | some (x, y) =>
        let fb := fb.addNatFactWithSub a x false (mkApp4 (mkConst ``nat_le_left_of_le_min) a x y pf) (subDepth - 1)
        fb.addNatFactWithSub a y false (mkApp4 (mkConst ``nat_le_right_of_le_min) a x y pf) (subDepth - 1)
      | none => fb
    let fb :=
      match isNatSub? a with
      | some (x, y) =>
        fb.addNatFactWithSub x (mkNatAdd b y) false
          (mkApp4 (mkConst ``nat_le_add_of_sub_le) x y b pf) (subDepth - 1)
      | none => fb
    let fb :=
      match isNatSub? b with
      | some (x, y) =>
        let fb :=
          match getNatNum? a with
          | some ka =>
            if ka > 0 then
              fb.addNatFactWithSub (mkNatAdd a y) x false
                (mkApp5 (mkConst ``nat_add_le_of_le_sub_of_pos) a x y (mkConcreteLt 0 ka) pf) (subDepth - 1)
            else fb
          | none => fb
        fb.addNatFactWithSub a x false
          (mkApp4 (mkConst ``nat_le_of_le_sub) a x y pf) (subDepth - 1)
      | none => fb
    fb.addNatFact a b false pf

/-- Linear-time DAG-safe check: does `haystack` contain `needle` within `budget` linear steps?
Only descends into linear `Nat` operators (`+`, `*`, `succ`, `-`) and `eqDefs` targets, never
into arbitrary proof terms inside `Fin.mk` / `List.getElem` (prevents exponential DAG walks!). -/
partial def wouldCycle (eqDefs : Std.HashMap Expr (Expr × Expr)) (lhs rhs : Expr) : Bool :=
  let rec walk (e : Expr) (subDepth : Nat) (budget : Nat) : Bool × Nat :=
    if budget == 0 then (true, 0) -- conservatively assume cycle if budget exhausted
    else
      let e := e.consumeMData
      if e == lhs then (true, budget - 1)
      else if let some (a, b) := isNatAdd? e then
        let (c1, b1) := walk a subDepth (budget - 1)
        if c1 then (true, b1) else walk b subDepth b1
      else if e.isAppOfArity ``Nat.succ 1 then
        walk e.appArg! subDepth (budget - 1)
      else if let some (a, b) := isNatMul? e then
        if (getNatNum? a).isSome then walk b subDepth (budget - 1)
        else if (getNatNum? b).isSome then walk a subDepth (budget - 1)
        else
          match eqDefs.get? e with
          | some (e', _) => if subDepth == 0 then (true, 0) else walk e' (subDepth - 1) (budget - 1)
          | none => (false, budget - 1)
      else
        match eqDefs.get? e with
        | some (e', _) => if subDepth == 0 then (true, 0) else walk e' (subDepth - 1) (budget - 1)
        | none => (false, budget - 1)
  (walk rhs 10 80).1

/-- DAG-safe bounded collector for `Fin.val x`, `2 ^ w`, `x % k`, and `x / k` (concrete `k > 0`)
atoms to seed `Fin.isLt`, `0 < 2 ^ w`, `x % k < k`, `k * (x / k) ≤ x`, and `x < k * (x / k) + k`. -/
partial def collectAutoFacts (e : Expr) (acc : Array (Expr × Expr × Bool × Expr) := #[])
    (budget : Nat := 64) : Array (Expr × Expr × Bool × Expr) :=
  let rec go (e : Expr) (acc : Array (Expr × Expr × Bool × Expr)) (b : Nat) :
      Array (Expr × Expr × Bool × Expr) × Nat :=
    if b == 0 then (acc, 0)
    else
      let e := e.consumeMData
      if e.isAppOfArity ``Fin.val 2 then
        let n := e.getArg! 0
        let x := e.getArg! 1
        if x.consumeMData.isAppOfArity ``Fin.mk 3 then (acc, b - 1)
        else
          let pf := mkApp2 (mkConst ``Fin.isLt) n x
          let acc := if acc.any (fun p => p.1 == e && p.2.1 == n) then acc else acc.push (e, n, true, pf)
          (acc, b - 1)
      else if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Nat &&
              getNatNum? (e.getArg! 4) == some 2 then
        let w := e.getArg! 5
        let pf := mkApp (mkConst ``nat_two_pow_pos) w
        let acc := if acc.any (fun p => p.1 == mkNatNum 0 && p.2.1 == e) then acc
                   else acc.push (mkNatNum 0, e, true, pf)
        (acc, b - 1)
      else if let some (x, kE) := isNatMod? e then
        let acc :=
          match getNatNum? kE with
          | some k =>
            if k > 0 && !acc.any (fun p => p.1 == e && p.2.1 == kE) then
              acc.push (e, kE, true, mkApp3 (mkConst ``nat_mod_lt_of_pos) x kE (mkConcreteLt 0 k))
            else acc
          | none => acc
        go x acc (b - 1)
      else if let some (x, kE) := isNatDiv? e then
        let acc :=
          match getNatNum? kE with
          | some k =>
            if k > 0 && !acc.any (fun p => p.2.1 == x && p.1 == mkNatMul kE e) then
              let mulE := mkNatMul kE e
              let acc1 := acc.push (mulE, x, false, mkApp2 (mkConst ``nat_mul_div_le) x kE)
              acc1.push (x, mkNatAdd mulE kE, true, mkApp3 (mkConst ``nat_lt_mul_div_succ) x kE (mkConcreteLt 0 k))
            else acc
          | none => acc
        go x acc (b - 1)
      else if let some (x, y) := isNatAdd? e then
        let (acc1, b1) := go x acc (b - 1); go y acc1 b1
      else if let some (x, y) := isNatMul? e then
        let (acc1, b1) := go x acc (b - 1); go y acc1 b1
      else if let some (x, y) := isNatSub? e then
        let (acc1, b1) := go x acc (b - 1); go y acc1 b1
      else if let some (x, y) := isNatLe? e then
        let (acc1, b1) := go x acc (b - 1); go y acc1 b1
      else if let some (x, y) := isNatLt? e then
        let (acc1, b1) := go x acc (b - 1); go y acc1 b1
      else if let some (x, y) := isNatEq? e then
        let (acc1, b1) := go x acc (b - 1); go y acc1 b1
      else if e.isAppOfArity ``And 2 then
        let (acc1, b1) := go (e.getArg! 0) acc (b - 1); go (e.getArg! 1) acc1 b1
      else if e.isAppOfArity ``Not 1 then
        go (e.getArg! 0) acc (b - 1)
      else (acc, b - 1)
  (go e acc budget).1

/-- O(1) pre-filter before calling `instantiateMVars` on a local hypothesis type:
skips non-arithmetic hypotheses (`Sep`, `Meets`, `Valid`, `List.Mem`, etc.) immediately! -/
partial def isArithHead (ty : Expr) (d : Nat := 24) : Bool :=
  if d == 0 then false
  else
    let ty := ty.consumeMData
    match ty with
    | .letE _ _ _ body _ => isArithHead body (d - 1)
    | .forallE _ dom body _ => !body.hasLooseBVar 0 && ((isNatLt? dom).isSome || (isNatEq? dom).isSome)
    | _ =>
      let fn := ty.getAppFn
      match fn with
      | .const n _ =>
        n == ``LE.le || n == ``LT.lt || n == ``GE.ge || n == ``GT.gt ||
        n == ``Nat.le || n == ``Nat.lt ||
        n == ``Eq || n == ``Ne || n == ``Not || n == ``And
      | .mvar _ => true
      | _ => false

/-- Unpack a single hypothesis (including `.letE` wrappers, up to 12 levels of `And`, and trivial
`a = a → P` implications) into raw facts. -/
partial def unpackHyp (ty pf : Expr) (depth : Nat := 12)
    (acc : Array (Expr × Expr) := #[]) : Array (Expr × Expr) :=
  let ty := stripLets ty
  if depth > 0 && ty.isAppOfArity ``And 2 then
    let p := ty.getArg! 0
    let q := ty.getArg! 1
    let acc := unpackHyp p (mkApp3 (mkConst ``And.left) p q pf) (depth - 1) acc
    unpackHyp q (mkApp3 (mkConst ``And.right) p q pf) (depth - 1) acc
  else if depth > 0 && ty.isForall && !ty.bindingBody!.hasLooseBVar 0 then
    match isNatEq? ty.bindingDomain! with
    | some (a, b) =>
      if a.consumeMData == b.consumeMData ||
         (getNatNum? a).isSome && getNatNum? a == getNatNum? b then
        unpackHyp ty.bindingBody! (mkApp pf (mkEqReflNat a)) (depth - 1) acc
      else
        acc.push (ty, pf)
    | none => acc.push (ty, pf)
  else
    acc.push (ty, pf)

/-- Collect `(List.map f as).length = as.length` equalities from `goalTy` (used only inside
`WordRAM`'s `trySide` cascade, where `simp only [sep_len] at * <;> sep_omega` runs next anyway). -/
private partial def collectListMapLenEqs (e : Expr) (acc : Array (Expr × Expr))
    (depth : Nat := 10) : Array (Expr × Expr) :=
  if depth == 0 || acc.size ≥ 4 then acc
  else
    let e := e.consumeMData
    if e.isAppOfArity ``List.length 2 then
      let l := (e.getArg! 1).consumeMData
      if l.isAppOfArity ``List.map 4 then
        let lvls := l.getAppFn.constLevels!
        if lvls.length == 2 then
          let α := l.getArg! 0; let β := l.getArg! 1
          let f := l.getArg! 2; let as := l.getArg! 3
          let lenAs := mkApp2 (mkConst ``List.length [lvls[0]!]) α as
          let eqTy := mkNatEq e lenAs
          if acc.any (fun p => p.1 == eqTy) then acc
          else acc.push (eqTy, mkApp4 (mkConst ``List.length_map lvls) α β as f)
        else acc
      else acc
    else match e with
    | .app f a => collectListMapLenEqs a (collectListMapLenEqs f acc (depth - 1)) (depth - 1)
    | _ => acc

/-- Build the `FactBase` from the local context `lctx` plus auto-seeded facts for `goalTy`.
When `onlyHyps?` is `some allowed`, only non-`let` hypotheses in `allowed` are scanned. -/
def buildFactBase (goalTy : Expr) (onlyHyps? : Option (Std.HashSet FVarId) := none) : MetaM FactBase := do
  let lctx ← getLCtx
  let mut raw : Array (Expr × Expr) := #[]
  if (← getOptions).getBool `wordram.sepCascade false then
    raw := collectListMapLenEqs goalTy raw
  let mut natLets : Array (FVarId × Expr × Expr) := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    if d.isLet && d.type.consumeMData.isConstOf ``Nat then
      let val0 := d.value
      let val ← if val0.hasExprMVar then instantiateMVars val0 else pure val0
      if val.hasExprMVar then continue
      natLets := natLets.push (d.fvarId, d.toExpr, val.consumeMData)
      continue
    if let some allowed := onlyHyps? then
      if !allowed.contains d.fvarId then continue
    if !isArithHead d.type then continue
    let ty ← if d.type.hasExprMVar then instantiateMVars d.type else pure d.type
    if ty.hasExprMVar then continue
    raw := unpackHyp ty d.toExpr 12 raw
  -- Pass 0: translate `Int` hypotheses (`≤`, `<`, `=`) into equivalent `Nat` hypotheses via `intToDiff?`
  let mut extraNat : Array (Expr × Expr) := #[]
  for (ty, pf) in raw do
    let ty := ty.consumeMData
    if ty.isAppOfArity ``LE.le 4 && (ty.getArg! 0).isConstOf ``Int then
      let l := ty.getArg! 2; let r := ty.getArg! 3
      if let (some (p1, n1, pf1), some (p2, n2, pf2)) := (intToDiff? l, intToDiff? r) then
        extraNat := extraNat.push (mkNatLe (mkNatAdd p1 n2) (mkNatAdd p2 n1),
          mkApp9 (mkConst ``nat_le_of_int_diff) l r p1 n1 p2 n2 pf1 pf2 pf)
    else if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 0).isConstOf ``Int then
      let l := ty.getArg! 2; let r := ty.getArg! 3
      if let (some (p1, n1, pf1), some (p2, n2, pf2)) := (intToDiff? l, intToDiff? r) then
        extraNat := extraNat.push (mkNatLt (mkNatAdd p1 n2) (mkNatAdd p2 n1),
          mkApp9 (mkConst ``nat_lt_of_int_diff) l r p1 n1 p2 n2 pf1 pf2 pf)
    else if ty.isAppOfArity ``Eq 3 && (ty.getArg! 0).isConstOf ``Int then
      let l := ty.getArg! 1; let r := ty.getArg! 2
      if let (some (p1, n1, pf1), some (p2, n2, pf2)) := (intToDiff? l, intToDiff? r) then
        extraNat := extraNat.push (mkNatEq (mkNatAdd p1 n2) (mkNatAdd p2 n1),
          mkApp9 (mkConst ``nat_eq_of_int_diff) l r p1 n1 p2 n2 pf1 pf2 pf)
  raw := raw ++ extraNat
  -- Pass 1: register local `Nat` `let` bindings AND acyclic `=` definitions `v = rhs`
  let mut fb : FactBase := {}
  let mut autoSeeds := collectAutoFacts goalTy #[]
  for (fvid, fv, val) in natLets do
    if fv != val && isPureLinearNat val && !fb.env.eqDefs.contains fv && !wouldCycle fb.env.eqDefs fv val then
      fb := { fb with
        env := { fb.env with eqDefs := fb.env.eqDefs.insert fv (val, mkEqReflNat fv) }
        natLetFVars := fb.natLetFVars.push fvid }
      autoSeeds := collectAutoFacts val autoSeeds
  for (ty, pf) in raw do
    if let some (a, b) := isNatEq? ty then
      let a := a.consumeMData
      let b := b.consumeMData
      fb := { fb with eqs := fb.eqs.push (a, b, pf) }
      if a != b then
        let aLin := isPureLinearNat a
        let bLin := isPureLinearNat b
        let aAtom := (isNatAdd? a).isNone && (getNatNum? a).isNone && !a.isAppOfArity ``Nat.succ 1 &&
          (match isNatMul? a with | some (x, y) => (getNatNum? x).isNone && (getNatNum? y).isNone | none => true)
        let bAtom := (isNatAdd? b).isNone && (getNatNum? b).isNone && !b.isAppOfArity ``Nat.succ 1 &&
          (match isNatMul? b with | some (x, y) => (getNatNum? x).isNone && (getNatNum? y).isNone | none => true)
        let aIsSum := (getNatNum? a).isSome || (isNatAdd? a).isSome || (isNatSub? a).isSome || (match isNatMul? a with | some (x, y) => (getNatNum? x).isSome || (getNatNum? y).isSome | none => false)
        let bIsSum := (getNatNum? b).isSome || (isNatAdd? b).isSome || (isNatSub? b).isSome || (match isNatMul? b with | some (x, y) => (getNatNum? x).isSome || (getNatNum? y).isSome | none => false)
        if a.isFVar && bLin && !fb.env.eqDefs.contains a && !wouldCycle fb.env.eqDefs a b then
          fb := { fb with env := { fb.env with eqDefs := fb.env.eqDefs.insert a (b, pf) } }
        else if b.isFVar && aLin && !fb.env.eqDefs.contains b && !wouldCycle fb.env.eqDefs b a then
          fb := { fb with env := { fb.env with eqDefs := fb.env.eqDefs.insert b (a, mkEqSymm a b pf) } }
        else if aAtom && bIsSum && bLin &&
                !fb.env.eqDefs.contains a && !wouldCycle fb.env.eqDefs a b then
          fb := { fb with env := { fb.env with eqDefs := fb.env.eqDefs.insert a (b, pf) } }
        else if bAtom && aIsSum && aLin &&
                !fb.env.eqDefs.contains b && !wouldCycle fb.env.eqDefs b a then
          fb := { fb with env := { fb.env with eqDefs := fb.env.eqDefs.insert b (a, mkEqSymm a b pf) } }
        else if b.isFVar && aAtom && !fb.env.eqDefs.contains a && !wouldCycle fb.env.eqDefs a b then
          fb := { fb with env := { fb.env with eqDefs := fb.env.eqDefs.insert a (b, pf) } }
        else if a.isFVar && bAtom && !fb.env.eqDefs.contains b && !wouldCycle fb.env.eqDefs b a then
          fb := { fb with env := { fb.env with eqDefs := fb.env.eqDefs.insert b (a, mkEqSymm a b pf) } }
        else if aAtom && bAtom && exprSizeCapped b 24 ≤ exprSizeCapped a 24 &&
                !fb.env.eqDefs.contains a && !wouldCycle fb.env.eqDefs a b then
          fb := { fb with env := { fb.env with eqDefs := fb.env.eqDefs.insert a (b, pf) } }
        else if aAtom && bAtom && exprSizeCapped a 24 ≤ exprSizeCapped b 24 &&
                !fb.env.eqDefs.contains b && !wouldCycle fb.env.eqDefs b a then
          fb := { fb with env := { fb.env with eqDefs := fb.env.eqDefs.insert b (a, mkEqSymm a b pf) } }
  -- Pass 2: add all `Nat` order facts, negated order facts, `Nat.sub` derived facts, and `CondFact`s
  for (ty, pf) in raw do
    let ty := ty.consumeMData
    if let some (a, b) := isNatLe? ty then
      fb := fb.addNatFactWithSub a b false pf
      autoSeeds := collectAutoFacts ty autoSeeds
    else if let some (a, b) := isNatLt? ty then
      fb := fb.addNatFactWithSub a b true pf
      autoSeeds := collectAutoFacts ty autoSeeds
    else if let some (a, b) := isNatEq? ty then
      fb := fb.addNatFactWithSub a b false (mkApp3 (mkConst ``Nat.le_of_eq) a b pf)
      fb := fb.addNatFactWithSub b a false (mkApp3 (mkConst ``Nat.le_of_eq) b a (mkEqSymm a b pf))
      autoSeeds := collectAutoFacts ty autoSeeds
    else if let some (a, b) := isNatNe? ty then
      fb := { fb with neqs := fb.neqs.push (a, b, pf) }
      -- `x ≠ 0` or `0 ≠ x` (directly OR via `eqDefs`, e.g. `j ≠ center`, `center = 0`) → `0 < x`!
      if getNatNum? b == some 0 then
        fb := fb.addNatFactWithSub (mkNatNum 0) a true (mkApp2 (mkConst ``Nat.pos_of_ne_zero) a pf)
      else if getNatNum? a == some 0 then
        fb := fb.addNatFactWithSub (mkNatNum 0) b true (mkApp2 (mkConst ``nat_pos_of_ne_zero_right) b pf)
      else
        let (_, lb0) := normalizeNatPure fb.env b
        if lb0.isZero then
          let (env', _, pfB0) := normalizeNat fb.env b
          fb := { fb with env := env' }
          fb := fb.addNatFactWithSub (mkNatNum 0) a true
            (mkApp4 (mkConst ``nat_pos_of_ne_eq_zero) a b pf pfB0)
        else
          let (_, la0) := normalizeNatPure fb.env a
          if la0.isZero then
            let (env', _, pfA0) := normalizeNat fb.env a
            fb := { fb with env := env' }
            fb := fb.addNatFactWithSub (mkNatNum 0) b true
              (mkApp4 (mkConst ``nat_pos_of_ne_eq_zero_left) a b pf pfA0)
    else if ty.isAppOfArity ``Not 1 then
      let inner := (ty.getArg! 0).consumeMData
      if let some (a, b) := isNatLe? inner then
        fb := fb.addNatFactWithSub b a true (mkApp3 (mkConst ``Nat.lt_of_not_le) a b pf)
        autoSeeds := collectAutoFacts inner autoSeeds
      else if let some (a, b) := isNatLt? inner then
        fb := fb.addNatFactWithSub b a false (mkApp3 (mkConst ``Nat.le_of_not_lt) a b pf)
        autoSeeds := collectAutoFacts inner autoSeeds
    else
      -- Conditional `0 < e → (a ≤ b)` or `0 < e → (a < b)` (from `sep_enter` `hatom`s!)
      match ty with
      | .forallE _ dom body _ =>
        if !body.hasLooseBVar 0 then
          if let some (z, e) := isNatLt? dom then
            if getNatNum? z == some 0 && ((isNatLe? body).isSome || (isNatLt? body).isSome) then
              fb := { fb with condFacts := fb.condFacts.push { condExpr := e, conclusion := body, pfLam := pf } }
      | _ => pure ()
  -- Combine `a ≤ b` + `a ≠ b` (or `b ≠ a`) → `a < b` (with `Nat.sub` derivations!)
  if !fb.neqs.isEmpty then
    let mut strictFromNe : Array (Expr × Expr × Expr) := #[]
    for (na, nb, hne) in fb.neqs do
      for f in fb.facts do
        if !f.strict then
          if f.lhs == na && f.rhs == nb then
            strictFromNe := strictFromNe.push (na, nb, mkApp4 (mkConst ``Nat.lt_of_le_of_ne) na nb f.pf hne)
          else if f.lhs == nb && f.rhs == na then
            let hneSymm := mkApp4 (mkConst ``Ne.symm [Level.succ Level.zero]) natTy na nb hne
            strictFromNe := strictFromNe.push (nb, na, mkApp4 (mkConst ``Nat.lt_of_le_of_ne) nb na f.pf hneSymm)
    for (a, b, pf) in strictFromNe do
      fb := fb.addNatFactWithSub a b true pf
  -- Seed `Fin.isLt`, `0 < 2 ^ w`, `x % k < k`, `k * (x / k) ≤ x`, `x < k * (x / k) + k`
  for (l, r, str, pf) in autoSeeds do
    fb := fb.addNatFact l r str pf
  -- Seed atoms from `goalTy` so proof-irrelevant goal/hyp atoms can be unified below!
  let seedGoalExpr (env : NormEnv) (g : Expr) : NormEnv :=
    let g := stripLets g
    if let some (a, b) := isNatLt? g then
      let (env, _) := normalizeNatPure env a; (normalizeNatPure env b).1
    else if let some (a, b) := isNatLe? g then
      let (env, _) := normalizeNatPure env a; (normalizeNatPure env b).1
    else if let some (a, b) := isNatEq? g then
      let (env, _) := normalizeNatPure env a; (normalizeNatPure env b).1
    else if let some (a, b) := isNatNe? g then
      let (env, _) := normalizeNatPure env a; (normalizeNatPure env b).1
    else if g.isAppOfArity ``Not 1 then
      let inner := (g.getArg! 0).consumeMData
      if let some (a, b) := isNatLe? inner then
        let (env, _) := normalizeNatPure env a; (normalizeNatPure env b).1
      else if let some (a, b) := isNatLt? inner then
        let (env, _) := normalizeNatPure env a; (normalizeNatPure env b).1
      else env
    else env
  fb := { fb with env := seedGoalExpr fb.env goalTy }
  -- Unify distinct compound `.app` atoms (including `eqDefs` keys!) that are definitionally equal
  -- (e.g. proof irrelevance on `M.varphi u v h1 h2` vs `M.varphi u v h1' h2'`, `xs[i]'h1` vs `xs[i]'h2`)!
  let ctxHb ← readThe Core.Context
  let curHb ← IO.getNumHeartbeats
  let usedHb := curHb - ctxHb.initHeartbeats
  let remHb := if ctxHb.maxHeartbeats > usedHb then ctxHb.maxHeartbeats - usedHb else 0
  let allowDefEq := ctxHb.maxHeartbeats == 0 || remHb ≥ 6_000_000
  if allowDefEq && fb.env.atoms.size ≥ 1 && fb.env.atoms.size ≤ 64 then
    -- Collect `(expr, isEqDefKey)` grouped by `(getAppFn, getAppNumArgs)`
    let mut allExprs : Array (Expr × Bool) := #[]
    for (k, _) in fb.env.eqDefs.toList do
      if k.isApp && !k.hasExprMVar then
        allExprs := allExprs.push (k, true)
    for a in fb.env.atoms do
      if a.isApp && !a.hasExprMVar then
        allExprs := allExprs.push (a, false)
    let mut buckets : Std.HashMap (Expr × Nat) (Array Nat) := {}
    for i in [:allExprs.size] do
      let a := allExprs[i]!.1
      let key := (a.getAppFn, a.getAppNumArgs)
      buckets := buckets.insert key ((buckets.getD key #[]).push i)
    let mut checks := 0
    let mut eqPairs : Array (Expr × Expr) := #[]
    for (_, idxs) in buckets.toList do
      if idxs.size ≥ 2 then
        let mut reps : Array Nat := #[idxs[0]!]
        for k in [1:idxs.size] do
          if checks ≥ 8 then break
          let j := idxs[k]!
          let (aj, ajIsDef) := allExprs[j]!
          let mut matched := false
          for r in reps do
            if checks ≥ 8 then break
            let (ar, arIsDef) := allExprs[r]!
            if aj == ar then
              matched := true
              break
            if ajIsDef && arIsDef then continue
            checks := checks + 1
            if (← withNewMCtxDepth (withReducibleAndInstances (isDefEq ar aj))) then
              -- Orient so non-eqDef atom maps to eqDef key (or earlier rep)!
              if ajIsDef && !arIsDef then
                eqPairs := eqPairs.push (ar, aj)
              else
                eqPairs := eqPairs.push (aj, ar)
              matched := true
              break
          if !matched && reps.size < 4 then
            reps := reps.push j
    for (aj, ar) in eqPairs do
      let pfRefl := mkEqReflNat aj
      fb := fb.addNatFact aj ar false (mkApp3 (mkConst ``Nat.le_of_eq) aj ar pfRefl)
      fb := fb.addNatFact ar aj false (mkApp3 (mkConst ``Nat.le_of_eq) ar aj (mkEqReflNat ar))
  return fb

/-! ### 2.5 Core Proof Search (`proveNatRel`, `proveNatEq`, `proveGoal`) -/

/-- Lift a proof of `lfL ≤ lfR` (or `<`) to `origL ≤ origR` using `pfNL : origL = lfL` and `pfNR : origR = lfR`,
omitting identity `Eq.refl` wrappers so proof terms stay compact. -/
def wrapNormRel (origL origR normL normR pfNL pfNR pfMid : Expr) (strict : Bool) : Expr :=
  if strict then
    let p1 :=
      if origL == normL then pfMid
      else mkApp5 (mkConst ``nat_lt_of_eq_left) origL normL normR pfNL pfMid
    if normR == origR then p1
    else mkApp5 (mkConst ``nat_lt_of_eq_right) origL normR origR p1 (mkEqSymm origR normR pfNR)
  else
    let p1 :=
      if origL == normL then pfMid
      else mkApp5 (mkConst ``nat_le_of_eq_left) origL normL normR pfNL pfMid
    if normR == origR then p1
    else mkApp5 (mkConst ``nat_le_of_eq_right) origL normR origR p1 (mkEqSymm origR normR pfNR)

/-- Convert a `NatFact` to a proof of `f.lfL.toExpr ≤ f.lfR.toExpr` (or `<` if `f.strict`),
building the normalization proofs lazily on demand! -/
def NatFact.normPf (env : NormEnv) (f : NatFact) : Expr :=
  let (env1, _, pfNormL) := normalizeNat env f.lhs
  let (env2, _, pfNormR) := normalizeNat env1 f.rhs
  let nL := f.lfL.toExpr env2.atoms
  let nR := f.lfR.toExpr env2.atoms
  if f.strict then
    let p1 := mkApp5 (mkConst ``nat_lt_of_eq_left) nL f.lhs f.rhs (mkEqSymm f.lhs nL pfNormL) f.pf
    mkApp5 (mkConst ``nat_lt_of_eq_right) nL f.rhs nR p1 pfNormR
  else
    let p1 := mkApp5 (mkConst ``nat_le_of_eq_left) nL f.lhs f.rhs (mkEqSymm f.lhs nL pfNormL) f.pf
    mkApp5 (mkConst ``nat_le_of_eq_right) nL f.rhs nR p1 pfNormR

/-- Convert a `NatFact` to non-strict `f.lfL.toExpr ≤ f.lfR.toExpr` (applying `Nat.le_of_lt` if strict). -/
def NatFact.normPfLe (env : NormEnv) (f : NatFact) : Expr :=
  let pf := f.normPf env
  if f.strict then
    mkApp3 (mkConst ``Nat.le_of_lt) (f.lfL.toExpr env.atoms) (f.lfR.toExpr env.atoms) pf
  else pf

/-- Given `pf : a ≤ b` (or `a < b`), scale both sides by `k > 0`.
When `strict && k > 1`, uses `k * a + k ≤ k * b` (`nat_mul_add_le_of_lt`), which is strictly
stronger than `k * a < k * b` (handles stride offsets like `4 * i + 3 < 4 * n`). -/
def scaleFactRel (atoms : Array Expr) (k : Nat) (lL lR : LinForm) (strict : Bool) (pf : Expr) :
    LinForm × LinForm × Bool × Expr :=
  if k == 1 then (lL, lR, strict, pf)
  else
    let eL := lL.toExpr atoms
    let eR := lR.toExpr atoms
    let kE := mkNatNum k
    let (sL, esL, pfSL) := scaleCanon atoms k lL
    let (sR, esR, pfSR) := scaleCanon atoms k lR
    if strict then
      -- `pfMul : k * eL + k ≤ k * eR`
      let pfMul := mkApp4 (mkConst ``nat_mul_add_le_of_lt) kE eL eR pf
      let (sLk, esLk, pfSLk) := mergeCanon atoms sL { const := k }
      -- `k * eL + k = esL + k = esLk`
      let pfL1 := mkAddEq (mkNatMul kE eL) esL kE kE pfSL (mkEqReflNat kE)
      let pfLAll := mkEqTrans (mkNatAdd (mkNatMul kE eL) kE) (mkNatAdd esL kE) esLk pfL1 pfSLk
      let p1 := mkApp5 (mkConst ``nat_le_of_eq_left) esLk (mkNatAdd (mkNatMul kE eL) kE) (mkNatMul kE eR)
        (mkEqSymm (mkNatAdd (mkNatMul kE eL) kE) esLk pfLAll) pfMul
      let pfWrapped := mkApp5 (mkConst ``nat_le_of_eq_right) esLk (mkNatMul kE eR) esR p1 pfSR
      (sLk, sR, false, pfWrapped)
    else
      let pfMul := mkApp4 (mkConst ``Nat.mul_le_mul_left) eL eR kE pf
      let p1 := mkApp5 (mkConst ``nat_le_of_eq_left) esL (mkNatMul kE eL) (mkNatMul kE eR)
        (mkEqSymm (mkNatMul kE eL) esL pfSL) pfMul
      let pfWrapped := mkApp5 (mkConst ``nat_le_of_eq_right) esL (mkNatMul kE eR) esR p1 pfSR
      (sL, sR, false, pfWrapped)

/-- Add two canonical inequalities `(l1, r1, strict1, pf1)` and `(l2, r2, strict2, pf2)`
producing `(l1 + l2, r1 + r2, strict1 || strict2, pfSum)` in 1 compact step! -/
def addCanonRels (atoms : Array Expr)
    (l1 r1 : LinForm) (s1 : Bool) (pf1 : Expr)
    (l2 r2 : LinForm) (s2 : Bool) (pf2 : Expr) : LinForm × LinForm × Bool × Expr :=
  let eL1 := l1.toExpr atoms; let eR1 := r1.toExpr atoms
  let eL2 := l2.toExpr atoms; let eR2 := r2.toExpr atoms
  let (lSum, eLS, pfLS) := mergeCanon atoms l1 l2
  let (rSum, eRS, pfRS) := mergeCanon atoms r1 r2
  let sOut := s1 || s2
  let cname :=
    match s1, s2 with
    | false, false => ``nat_add_rel_le
    | true, false  => ``nat_add_rel_lt_l
    | false, true  => ``nat_add_rel_lt_r
    | true, true   => ``nat_add_rel_lt_both
  let pfOut := mkApp10 (mkConst cname) eL1 eR1 eL2 eR2 eLS eRS pf1 pf2 pfLS pfRS
  (lSum, rSum, sOut, pfOut)

def tryCancelWith (atoms : Array Expr) (gL gR : LinForm) (gStrict : Bool)
    (hL hR : LinForm) (hStrict : Bool) (hPf : Expr) : Option Expr :=
  -- Direct identity hit (1-3 nodes!)
  if hL.eq gL && hR.eq gR then
    if gStrict == hStrict then some hPf
    else if !gStrict && hStrict then
      some (mkApp3 (mkConst ``Nat.le_of_lt) (hL.toExpr atoms) (hR.toExpr atoms) hPf)
    else none
  else
  -- Pure-data pre-check (~200 ns, zero Expr allocations!)
  if !canCancelWith gL gR gStrict hL hR hStrict then none
  else
  let (hL', hStrict', hPf') :=
    if !gStrict && hStrict then
      let (l1, e1, pf1) := mergeCanon atoms hL { const := 1 }
      let eHL := hL.toExpr atoms; let eHR := hR.toExpr atoms
      let pfSucc := mkApp5 (mkConst ``nat_le_of_eq_left) e1 (mkNatAdd eHL (mkNatNum 1)) eHR
        (mkEqSymm (mkNatAdd eHL (mkNatNum 1)) e1 pf1) hPf
      (l1, false, pfSucc)
    else
      (hL, hStrict, hPf)
  let (lhsSum, eLHS, pfLHS) := mergeCanon atoms gL hR
  let (rhsSum, eRHS, pfRHS) := mergeCanon atoms gR hL'
  let needDomStrict := gStrict && !hStrict'
  if !LinForm.domCheck lhsSum rhsSum needDomStrict then none
  else
    let egL := gL.toExpr atoms; let egR := gR.toExpr atoms
    let ehL := hL'.toExpr atoms; let ehR := hR.toExpr atoms
    let pfDom := proveLinDom atoms lhsSum rhsSum needDomStrict
    let cname :=
      if !gStrict then ``nat_cancel_le
      else if hStrict' then ``nat_cancel_lt_of_lt
      else ``nat_cancel_lt_of_le
    some (mkApp10 (mkConst cname) egL egR ehL ehR eLHS eRHS hPf' pfLHS pfRHS pfDom)

/-- Find ALL `Nat.sub` atoms `(atomId, coeff, a, b)` inside `lf`. -/
def findSubAtoms (atoms : Array Expr) (lf : LinForm) : Array (Nat × Nat × Expr × Expr) :=
  lf.terms.foldl (init := #[]) fun acc (aid, k) =>
    match isNatSub? atoms[aid]! with
    | some (a, b) => acc.push (aid, k, a, b)
    | none => acc

/-- Split `lf` into `(rest, k, pf)` where `pf : lf = Nat.add rest (Nat.mul k atom)`. -/
def peelAtom (atoms : Array Expr) (lf : LinForm) (aid : Nat) : Option (LinForm × Nat × Expr) :=
  match lf.terms.findIdx? (fun p => p.1 == aid) with
  | none => none
  | some idx =>
    let (_, k) := lf.terms[idx]!
    let restTerms := lf.terms.extract 0 idx ++ lf.terms.extract (idx + 1) lf.terms.size
    let rest : LinForm := { const := lf.const, terms := restTerms }
    let single : LinForm := { terms := #[(aid, k)] }
    let (_, eMerged, pfMerge) := mergeCanon atoms rest single
    let eRest := rest.toExpr atoms
    let pf :=
      if k == 1 then
        mkApp4 (mkConst ``nat_peel_one) eRest atoms[aid]! eMerged pfMerge
      else
        mkEqSymm (mkNatAdd eRest (mkNatMul (mkNatNum k) atoms[aid]!)) eMerged pfMerge
    some (rest, k, pf)

/-- Non-strict `Nat` form of a fact (`a < b` becomes `a + 1 ≤ b`, `a ≤ b` stays `a ≤ b`). -/
def NatFact.lfLLe (f : NatFact) : LinForm :=
  if f.strict then { f.lfL with const := f.lfL.const + 1 } else f.lfL

/-- Non-strict `Nat` proof of `f.lfLLe ≤ f.lfR` (converting `a < b` into `a + 1 ≤ b` without
losing strictness!). -/
def NatFact.normPfSuccLe (env : NormEnv) (f : NatFact) : LinForm × LinForm × Expr :=
  let pf := f.normPf env
  if f.strict then
    let atoms := env.atoms
    let (l1, e1, pf1) := mergeCanon atoms f.lfL { const := 1 }
    let eL := f.lfL.toExpr atoms; let eR := f.lfR.toExpr atoms
    let pfSucc := mkApp5 (mkConst ``nat_le_of_eq_left) e1 (mkNatAdd eL (mkNatNum 1)) eR
      (mkEqSymm (mkNatAdd eL (mkNatNum 1)) e1 pf1) pf
    (l1, f.lfR, pfSucc)
  else
    (f.lfL, f.lfR, pf)

/-- Atom-indexed, MRV-guided pure-data multi-hop linear combination finder (up to 8 hops, ≤ 22
search nodes, ZERO `Expr` allocations, < 0.5 ms even in bytecode interpreter!).
Operates uniformly on non-strict `≤` (`a < b` is `a + 1 ≤ b`), so `0 < r` is `1 ≤ r` and summing
strict facts never loses a `+ 1`! -/
partial def findLinearChain (fb : FactBase) (lfL lfR : LinForm) (strict : Bool) :
    Option (Array (Nat × Nat)) :=
  let facts := fb.facts
  let goalL := if strict then { lfL with const := lfL.const + 1 } else lfL
  let rec dfs (curL curR : LinForm) (steps : Array (Nat × Nat))
      (remHops : Nat) (budget : Nat) : Option (Array (Nat × Nat)) × Nat :=
    if budget == 0 then (none, 0)
    else if LinForm.domCheck curL curR false then
      (some steps, budget - 1)
    else if remHops == 0 then (none, budget - 1)
    else Id.run do
      let mut b := budget - 1
      -- Pick MRV excess atom on `curL` (the excess atom with the FEWEST non-empty `byLhsAny` facts!)
      let mut bestAidL : Option (Nat × Nat × Array Nat) := none
      for (aid, kL) in curL.terms do
        if kL > curR.coeffOf aid then
          let idxs := fb.byLhsAny.getD aid #[]
          if !idxs.isEmpty then
            match bestAidL with
            | none => bestAidL := some (aid, kL, idxs)
            | some (_, _, prev) => if idxs.size < prev.size then bestAidL := some (aid, kL, idxs)
      -- Pick MRV excess atom on `curR` (the excess atom with the FEWEST non-empty `byRhsAny` facts!)
      let mut bestAidR : Option (Nat × Nat × Array Nat) := none
      for (aid, kR) in curR.terms do
        if kR > curL.coeffOf aid then
          let idxs := fb.byRhsAny.getD aid #[]
          if !idxs.isEmpty then
            match bestAidR with
            | none => bestAidR := some (aid, kR, idxs)
            | some (_, _, prev) => if idxs.size < prev.size then bestAidR := some (aid, kR, idxs)

      -- Fast 1-step finish check ONLY on the atom-indexed candidate sets (O(1) facts instead of O(N)!)
      let checkPool (aid? : Option (Nat × Nat)) (idxs : Array Nat) : Option (Nat × Nat) := Id.run do
        for idx in idxs do
          let f := facts[idx]!
          let fL := f.lfLLe
          if LinForm.domCheck (curL.add f.lfR) (curR.add fL) false then
            return some (idx, 1)
          if let some (fa, gk) := aid? then
            let fK := fL.coeffOf fa
            let rK := f.lfR.coeffOf fa
            if fK > rK then
              let netK := fK - rK
              let needK := gk - curR.coeffOf fa
              if needK > netK then
                let m := min (needK / netK) 10000
                if m > 1 then
                  let sL := fL.scale m
                  let sR := f.lfR.scale m
                  if LinForm.domCheck (curL.add sR) (curR.add sL) false then
                    return some (idx, m)
        return none
      if let some (aidL, kL, idxsL) := bestAidL then
        if let some hit := checkPool (some (aidL, kL)) idxsL then return (some (steps.push hit), b)
      if let some (_, _, idxsR) := bestAidR then
        if let some hit := checkPool none idxsR then return (some (steps.push hit), b)
      if bestAidL.isNone && curL.const > curR.const then
        if let some hit := checkPool none fb.byConstL then return (some (steps.push hit), b)

      -- Collect up to 4 forward + 2 backward candidates using ONLY the MRV atom indices!
      -- Every step uses EXACT lossless `splitCommon (curL + sR) (curR + sL)` so extra atoms on `sL`
      -- (or `sR`) move cleanly to the opposite side instead of being dropped!
      let mut cands : Array (Nat × Nat × LinForm × LinForm) := #[]
      match bestAidL with
      | some (aid, kL, idxsL) =>
        -- Pass 1: prefer facts whose RHS introduces no `Nat.sub` atom absent from `curR`
        -- (ensures Step 6b unlocked `Nat.sub`-free facts are ALWAYS tried first!)
        let atoms := fb.env.atoms
        let rhsHasNewSub (f : NatFact) : Bool :=
          f.lfR.terms.any fun (ra, _) =>
            (isNatSub? atoms[ra]!).isSome && curR.coeffOf ra == 0
        let needK := kL - curR.coeffOf aid
        let mut fallbackIdxs : Array Nat := #[]
        for idx in idxsL do
          if cands.size ≥ 4 then break
          let f := facts[idx]!
          let fL := f.lfLLe
          let fK := fL.coeffOf aid
          let rK := f.lfR.coeffOf aid
          if fK ≤ rK then continue
          if rhsHasNewSub f then
            if fallbackIdxs.size < 3 then fallbackIdxs := fallbackIdxs.push idx
            continue
          let netK := fK - rK
          let mult :=
            if needK > netK then min (needK / netK) 10000
            else 1
          let sL := fL.scale mult
          let sR := f.lfR.scale mult
          let (_, nL, nR) := LinForm.splitCommon (curL.add sR) (curR.add sL)
          if !(nL.eq curL && nR.eq curR) then
            cands := cands.push (idx, mult, nL, nR)
        for idx in fallbackIdxs do
          if cands.size ≥ 4 then break
          let f := facts[idx]!
          let fL := f.lfLLe
          let fK := fL.coeffOf aid
          let rK := f.lfR.coeffOf aid
          if fK ≤ rK then continue
          let netK := fK - rK
          let mult :=
            if needK > netK then min (needK / netK) 10000
            else 1
          let sL := fL.scale mult
          let sR := f.lfR.scale mult
          let (_, nL, nR) := LinForm.splitCommon (curL.add sR) (curR.add sL)
          if !(nL.eq curL && nR.eq curR) then
            cands := cands.push (idx, mult, nL, nR)
      | none =>
        if curL.const > curR.const then
          -- For `1 ≤ 0` (`False` root), scan ALL relational strict facts (up to 24) so a contradicting
          -- inequality beyond index 4 is never dropped! For `K ≤ R` (`!curR.terms.isEmpty`), prioritize
          -- pure-const lower bounds with the LARGEST `gain` (e.g. `55 ≤ SZ` for `7 < 2^w`)!
          let isFalseRoot := steps.isEmpty && curL.terms.isEmpty && curR.terms.isEmpty
          let relCap := if isFalseRoot then 24 else 4
          let need := curL.const - curR.const
          let mut relCands : Array (Nat × Nat × Nat × LinForm × LinForm) := #[]
          let mut constOnly : Array (Nat × Nat × Nat × LinForm × LinForm) := #[]
          for idx in fb.byConstL do
            let f := facts[idx]!
            let fL := f.lfLLe
            if fL.const ≤ f.lfR.const then continue
            if !f.lfR.terms.isEmpty && !f.lfR.terms.any (fun (aid, _) => !(fb.byLhsAny.getD aid #[]).isEmpty || curR.coeffOf aid > 0) then
              continue
            let gain := fL.const - f.lfR.const
            if !fL.terms.isEmpty then
              if isFalseRoot then
                if cands.size < relCap then
                  let (_, nL, nR) := LinForm.splitCommon (curL.add f.lfR) (curR.add fL)
                  if !(nL.eq curL && nR.eq curR) then
                    cands := cands.push (idx, 1, nL, nR)
              else
                let (_, nL, nR) := LinForm.splitCommon (curL.add f.lfR) (curR.add fL)
                if !(nL.eq curL && nR.eq curR) then
                  relCands := relCands.push (gain, idx, 1, nL, nR)
            else
              let mult :=
                if need > gain then min ((need + gain - 1) / gain) 10000
                else 1
              let sL := fL.scale mult
              let sR := f.lfR.scale mult
              let (_, nL, nR) := LinForm.splitCommon (curL.add sR) (curR.add sL)
              if !(nL.eq curL && nR.eq curR) then
                constOnly := constOnly.push (gain, idx, mult, nL, nR)
          if !relCands.isEmpty then
            let sortedRel := relCands.qsort (fun a b => a.1 > b.1)
            let takeR := min sortedRel.size relCap
            for k in [:takeR] do
              let (_, idx, mult, nL, nR) := sortedRel[k]!
              cands := cands.push (idx, mult, nL, nR)
          if !constOnly.isEmpty then
            let sortedConst := constOnly.qsort (fun a b => a.1 > b.1)
            let takeN := min sortedConst.size 4
            for k in [:takeN] do
              let (_, idx, mult, nL, nR) := sortedConst[k]!
              cands := cands.push (idx, mult, nL, nR)
      if let some (aid, _, idxsR) := bestAidR then
        let mut bCnt := 0
        for idx in idxsR do
          if bCnt ≥ 2 then break
          let f := facts[idx]!
          let fL := f.lfLLe
          let fK := f.lfR.coeffOf aid
          if fK == 0 || fL.coeffOf aid ≥ fK then continue
          if f.lfL.isZero && !curL.terms.isEmpty then continue
          if let some rem := curR.sub? f.lfR then
            let (_, nL, nR) := LinForm.splitCommon curL (rem.add fL)
            if !(nL.eq curL && nR.eq curR) then
              cands := cands.push (idx, 1, nL, nR)
              bCnt := bCnt + 1

      -- At root only: quick indexed 2-hyp pair check between MRV-L and MRV-R (≤ 16 pairs!)
      if steps.isEmpty then
        if let (some (_, _, idxsL), some (_, _, idxsR)) := (bestAidL, bestAidR) then
          let nL := min idxsL.size 4
          let nR := min idxsR.size 4
          for i in [:nL] do
            let i1 := idxsL[i]!
            let f1 := facts[i1]!
            let l1 := f1.lfLLe
            for j in [:nR] do
              let i2 := idxsR[j]!
              if i1 == i2 then continue
              let f2 := facts[i2]!
              let l2 := f2.lfLLe
              if LinForm.domCheck (curL.add (f1.lfR.add f2.lfR)) (curR.add (l1.add l2)) false then
                return (some #[(i1, 1), (i2, 1)], b)

      let isFalseRootLoop := steps.isEmpty && curL.terms.isEmpty && curR.terms.isEmpty
      for (idx, mult, nL, nR) in cands do
        if b == 0 then break
        let childCap := if isFalseRootLoop then min b 10 else b
        let (res, bRem) := dfs nL nR (steps.push (idx, mult)) (remHops - 1) childCap
        let used := childCap - bRem
        b := b - used
        if res.isSome then return (res, b)
      return (none, b)
  let initBudget := if goalL.terms.isEmpty && lfR.terms.isEmpty then 72 else 36
  (dfs goalL lfR #[] 12 initBudget).1

/-- Build the proof term for a non-empty chain `steps : Array (Nat × Nat)` found by `findLinearChain`
using balanced binary tree summation (`O(k log k)` instead of `O(k²)`!) and closing with ONE
`tryCancelWith`! -/
partial def buildLinearChainProof (fb : FactBase) (lfL lfR : LinForm) (strict : Bool)
    (steps : Array (Nat × Nat)) : Option Expr :=
  if steps.isEmpty then none
  else Id.run do
    let atoms := fb.env.atoms
    let mkStep (idx mult : Nat) : LinForm × LinForm × Expr :=
      let f := fb.facts[idx]!
      if mult == 1 then
        f.normPfSuccLe fb.env
      else
        let (sL, sR, _, sPf) := scaleFactRel atoms mult f.lfL f.lfR f.strict (f.normPf fb.env)
        (sL, sR, sPf)
    let rec sumRange (lo hi : Nat) : LinForm × LinForm × Expr :=
      if lo + 1 ≥ hi then
        let (idx, mult) := steps[lo]!
        mkStep idx mult
      else
        let mid := (lo + hi) / 2
        let (l1, r1, p1) := sumRange lo mid
        let (l2, r2, p2) := sumRange mid hi
        let (lS, rS, _, pS) := addCanonRels atoms l1 r1 false p1 l2 r2 false p2
        (lS, rS, pS)
    let (sL, sR, sPf) := sumRange 0 steps.size
    return tryCancelWith atoms lfL lfR strict sL sR false sPf

mutual

/-- Main bounded-depth backward chain prover for `Nat` `lhs ≤ rhs` (if `!strict`) or `lhs < rhs`
(if `strict`). Updates `FactBase` (`env` / `fuel`) in `StateM`. -/
partial def proveNatRel (lhs rhs : Expr) (strict : Bool) (depth : Nat) :
    StateM FactBase (Option Expr) := do
  let fb ← get
  if fb.fuel == 0 then return none
  set { fb with fuel := fb.fuel - 1 }
  -- Normalize both sides
  let fb ← get
  let (env1, lfL, pfNL) := normalizeNat fb.env lhs
  let (env2, lfR, pfNR) := normalizeNat env1 rhs
  set { fb with env := env2 }
  let atoms := env2.atoms
  let nL := lfL.toExpr atoms
  let nR := lfR.toExpr atoms

  -- 1. Zero-hypothesis componentwise dominance (`a ≤ a`, `3 < 7`, `a + 2*b < a + 3*b + 1`, etc.)
  if LinForm.domCheck lfL lfR strict then
    let pfDom := proveLinDom atoms lfL lfR strict
    return some (wrapNormRel lhs rhs nL nR pfNL pfNR pfDom strict)

  -- 2. Common-term cancellation (`C + L' ≤/< C + R'` → prove `L' ≤/< R'`)
  let (com, remL, remR) := LinForm.splitCommon lfL lfR
  if !com.isZero then
    let eCom := com.toExpr atoms
    let eRL := remL.toExpr atoms
    let eRR := remR.toExpr atoms
    if let some pfRem ← proveNatRel eRL eRR strict depth then
      let (_, eM1, pfM1) := mergeCanon atoms remL com -- `remL + com = lfL`
      let (_, eM2, pfM2) := mergeCanon atoms remR com -- `remR + com = lfR`
      let pfAdd :=
        if strict then mkApp4 (mkConst ``Nat.add_lt_add_right) eRL eRR pfRem eCom
        else mkApp4 (mkConst ``Nat.add_le_add_right) eRL eRR pfRem eCom
      let pfMid :=
        if strict then
          let p1 := mkApp5 (mkConst ``nat_lt_of_eq_left) eM1 (mkNatAdd eRL eCom) (mkNatAdd eRR eCom)
            (mkEqSymm (mkNatAdd eRL eCom) eM1 pfM1) pfAdd
          mkApp5 (mkConst ``nat_lt_of_eq_right) eM1 (mkNatAdd eRR eCom) eM2 p1 pfM2
        else
          let p1 := mkApp5 (mkConst ``nat_le_of_eq_left) eM1 (mkNatAdd eRL eCom) (mkNatAdd eRR eCom)
            (mkEqSymm (mkNatAdd eRL eCom) eM1 pfM1) pfAdd
          mkApp5 (mkConst ``nat_le_of_eq_right) eM1 (mkNatAdd eRR eCom) eM2 p1 pfM2
      return some (wrapNormRel lhs rhs eM1 eM2 pfNL pfNR pfMid strict)

  -- 3. Single-hypothesis check via pure-data `canCancelWith` (only builds proofs on hit!)
  let fb ← get
  let atoms := fb.env.atoms
  for f in fb.facts do
    if canCancelWith lfL lfR strict f.lfL f.lfR f.strict then
      if let some pfMid := tryCancelWith atoms lfL lfR strict f.lfL f.lfR f.strict (f.normPf fb.env) then
        return some (wrapNormRel lhs rhs nL nR pfNL pfNR pfMid strict)
    -- Also try scaling a 1-atom-side hypothesis by small numeral multiplier `k` matching goal coeff!
    if f.lfL.terms.size == 1 && f.lfL.const == 0 then
      let (fa, fk) := f.lfL.terms[0]!
      if let some (_, gk) := lfL.terms.find? (fun p => p.1 == fa) then
        if gk > fk && gk % fk == 0 then
          let mult := gk / fk
          if mult ≤ 10000 then
            let (sL0, sR0, sStr0) := LinForm.scaleRel mult f.lfL f.lfR f.strict
            if canCancelWith lfL lfR strict sL0 sR0 sStr0 then
              let (sL, sR, sStr, sPf) := scaleFactRel atoms mult f.lfL f.lfR f.strict (f.normPf fb.env)
              if let some pfMid := tryCancelWith atoms lfL lfR strict sL sR sStr sPf then
                return some (wrapNormRel lhs rhs nL nR pfNL pfNR pfMid strict)
    if f.lfR.terms.size == 1 && f.lfR.const == 0 then
      let (fa, fk) := f.lfR.terms[0]!
      if let some (_, gk) := lfR.terms.find? (fun p => p.1 == fa) then
        if gk > fk && gk % fk == 0 then
          let mult := gk / fk
          if mult ≤ 10000 then
            let (sL0, sR0, sStr0) := LinForm.scaleRel mult f.lfL f.lfR f.strict
            if canCancelWith lfL lfR strict sL0 sR0 sStr0 then
              let (sL, sR, sStr, sPf) := scaleFactRel atoms mult f.lfL f.lfR f.strict (f.normPf fb.env)
              if let some pfMid := tryCancelWith atoms lfL lfR strict sL sR sStr sPf then
                return some (wrapNormRel lhs rhs nL nR pfNL pfNR pfMid strict)

  -- Activate conditional `0 < e → P` facts if needed (at top depths)
  if depth > 0 && !fb.condFacts.isEmpty then
    let cands := fb.condFacts
    -- Clear condFacts temporarily to prevent recursion loops
    set { fb with condFacts := #[] }
    let mut unlocked := false
    for cf in cands do
      if let some pfPos ← proveNatRel (mkNatNum 0) cf.condExpr true (min (depth - 1) 2) then
        let newPf := mkApp cf.pfLam pfPos
        let fb' ← get
        if let some (a, b) := isNatLe? cf.conclusion then
          set (fb'.addNatFact a b false newPf)
          unlocked := true
        else if let some (a, b) := isNatLt? cf.conclusion then
          set (fb'.addNatFact a b true newPf)
          unlocked := true
    if unlocked then
      -- Re-check single-hypothesis cancel with newly unlocked facts!
      let fb' ← get
      let atoms' := fb'.env.atoms
      for f in fb'.facts do
        if canCancelWith lfL lfR strict f.lfL f.lfR f.strict then
          if let some pfMid := tryCancelWith atoms' lfL lfR strict f.lfL f.lfR f.strict (f.normPf fb'.env) then
            return some (wrapNormRel lhs rhs (lfL.toExpr atoms') (lfR.toExpr atoms') pfNL pfNR pfMid strict)

  -- 3b. Unified atom-indexed MRV multi-hop chain search (< 0.5 ms, non-recursive — also works at depth = 0!)
  let fb ← get
  if let some steps := findLinearChain fb lfL lfR strict then
    if let some pfMid := buildLinearChainProof fb lfL lfR strict steps then
      return some (wrapNormRel lhs rhs nL nR pfNL pfNR pfMid strict)

  if depth == 0 then return none

  -- 4. `min` / `max` structural rules (when lhs or rhs is a single `min`/`max` term)
  let fb ← get
  let atoms := fb.env.atoms
  if lfL.terms.size == 1 && lfL.const == 0 && lfL.terms[0]!.2 == 1 then
    let aAtom := atoms[lfL.terms[0]!.1]!
    if let some (x, y) := isNatMin? aAtom then
      if let some pf ← proveNatRel x rhs strict (depth - 1) then
        let p := if strict then mkApp4 (mkConst ``nat_min_lt_left_trans) x y rhs pf
                 else mkApp4 (mkConst ``nat_min_le_left_trans) x y rhs pf
        return some (wrapNormRel lhs rhs aAtom rhs pfNL (mkEqReflNat rhs) p strict)
      if let some pf ← proveNatRel y rhs strict (depth - 1) then
        let p := if strict then mkApp4 (mkConst ``nat_min_lt_right_trans) x y rhs pf
                 else mkApp4 (mkConst ``nat_min_le_right_trans) x y rhs pf
        return some (wrapNormRel lhs rhs aAtom rhs pfNL (mkEqReflNat rhs) p strict)
    if let some (x, y) := isNatMax? aAtom then
      if let some pf1 ← proveNatRel x rhs strict (depth - 1) then
        if let some pf2 ← proveNatRel y rhs strict (depth - 1) then
          let p := if strict then mkApp5 (mkConst ``nat_max_lt_intro) x y rhs pf1 pf2
                   else mkApp5 (mkConst ``nat_max_le_intro) x y rhs pf1 pf2
          return some (wrapNormRel lhs rhs aAtom rhs pfNL (mkEqReflNat rhs) p strict)
    -- Simple `div`/`mod` on LHS (constant divisor/modulus ONLY, matching `omega` — never close
    -- variable-modulus `x % C.length < C.length` where `get_elem_tactic` relies on `omega` failing
    -- so it falls through to `Fin.val_lt_of_le`!):
    if let some (x, y) := isNatDiv? aAtom then
      if (getNatNum? y).isSome then
        if let some pf ← proveNatRel x rhs strict (depth - 1) then
          let pDiv := mkApp2 (mkConst ``Nat.div_le_self) x y
          let p := if strict then mkApp5 (mkConst ``nat_lt_of_le_of_lt) aAtom x rhs pDiv pf
                   else mkApp5 (mkConst ``Nat.le_trans) aAtom x rhs pDiv pf
          return some (wrapNormRel lhs rhs aAtom rhs pfNL (mkEqReflNat rhs) p strict)
    if let some (x, y) := isNatMod? aAtom then
      if (getNatNum? y).isSome then
        if let some pfPos ← proveNatRel (mkNatNum 0) y true (min (depth - 1) 2) then
          let pMod := mkApp3 (mkConst ``Nat.mod_lt) x y pfPos
          if strict then
            if let some pf ← proveNatRel y rhs false (depth - 1) then
              let p := mkApp5 (mkConst ``nat_lt_of_lt_of_le) aAtom y rhs pMod pf
              return some (wrapNormRel lhs rhs aAtom rhs pfNL (mkEqReflNat rhs) p true)
          else
            if let some pf ← proveNatRel y rhs false (depth - 1) then
              let p := mkApp5 (mkConst ``Nat.le_trans) aAtom y rhs (mkApp3 (mkConst ``Nat.le_of_lt) aAtom y pMod) pf
              return some (wrapNormRel lhs rhs aAtom rhs pfNL (mkEqReflNat rhs) p false)
  if lfR.terms.size == 1 && lfR.const == 0 && lfR.terms[0]!.2 == 1 then
    let bAtom := atoms[lfR.terms[0]!.1]!
    if let some (x, y) := isNatMax? bAtom then
      if let some pf ← proveNatRel lhs x strict (depth - 1) then
        let p := if strict then mkApp4 (mkConst ``nat_lt_max_left_trans) lhs x y pf
                 else mkApp4 (mkConst ``nat_le_max_left_trans) lhs x y pf
        return some (wrapNormRel lhs rhs lhs bAtom (mkEqReflNat lhs) pfNR p strict)
      if let some pf ← proveNatRel lhs y strict (depth - 1) then
        let p := if strict then mkApp4 (mkConst ``nat_lt_max_right_trans) lhs x y pf
                 else mkApp4 (mkConst ``nat_le_max_right_trans) lhs x y pf
        return some (wrapNormRel lhs rhs lhs bAtom (mkEqReflNat lhs) pfNR p strict)
    if let some (x, y) := isNatMin? bAtom then
      if let some pf1 ← proveNatRel lhs x strict (depth - 1) then
        if let some pf2 ← proveNatRel lhs y strict (depth - 1) then
          let p := if strict then mkApp5 (mkConst ``nat_lt_min_intro) lhs x y pf1 pf2
                   else mkApp5 (mkConst ``nat_le_min_intro) lhs x y pf1 pf2
          return some (wrapNormRel lhs rhs lhs bAtom (mkEqReflNat lhs) pfNR p strict)
  -- 4b. `min` / `max` INSIDE a sum on LHS or RHS (`X + k * max x y ≤/< rhs`, `lhs ≤/< Y + k * min x y`, etc.)
  for (aid, k) in lfL.terms do
    let aAtom := atoms[aid]!
    if let some (x, y) := isNatMax? aAtom then
      if let some (restL, _, pfPeel) := peelAtom atoms lfL aid then
        let eRest := restL.toExpr atoms; let kE := mkNatNum k
        if let some pf1 ← proveNatRel (mkNatAdd eRest (mkNatMul kE x)) rhs strict (depth - 1) then
          if let some pf2 ← proveNatRel (mkNatAdd eRest (mkNatMul kE y)) rhs strict (depth - 1) then
            let pfLToAdd := mkEqTrans lhs nL (mkNatAdd eRest (mkNatMul kE aAtom)) pfNL pfPeel
            let p := if strict then mkApp7 (mkConst ``nat_add_mul_max_lt) eRest kE x y rhs pf1 pf2
                     else mkApp7 (mkConst ``nat_add_mul_max_le) eRest kE x y rhs pf1 pf2
            return some (wrapNormRel lhs rhs (mkNatAdd eRest (mkNatMul kE aAtom)) rhs pfLToAdd (mkEqReflNat rhs) p strict)
        return none -- confluent split failed; avoid exponential re-ordering!
    else if let some (x, y) := isNatMin? aAtom then
      if let some (restL, _, pfPeel) := peelAtom atoms lfL aid then
        let eRest := restL.toExpr atoms; let kE := mkNatNum k
        let pfLToAdd := mkEqTrans lhs nL (mkNatAdd eRest (mkNatMul kE aAtom)) pfNL pfPeel
        if let some pf ← proveNatRel (mkNatAdd eRest (mkNatMul kE x)) rhs strict (depth - 1) then
          let p := if strict then mkApp6 (mkConst ``nat_add_mul_min_lt_left) eRest kE x y rhs pf
                   else mkApp6 (mkConst ``nat_add_mul_min_le_left) eRest kE x y rhs pf
          return some (wrapNormRel lhs rhs (mkNatAdd eRest (mkNatMul kE aAtom)) rhs pfLToAdd (mkEqReflNat rhs) p strict)
        if let some pf ← proveNatRel (mkNatAdd eRest (mkNatMul kE y)) rhs strict (depth - 1) then
          let p := if strict then mkApp6 (mkConst ``nat_add_mul_min_lt_right) eRest kE x y rhs pf
                   else mkApp6 (mkConst ``nat_add_mul_min_le_right) eRest kE x y rhs pf
          return some (wrapNormRel lhs rhs (mkNatAdd eRest (mkNatMul kE aAtom)) rhs pfLToAdd (mkEqReflNat rhs) p strict)
  for (aid, k) in lfR.terms do
    let bAtom := atoms[aid]!
    if let some (x, y) := isNatMin? bAtom then
      if let some (restR, _, pfPeel) := peelAtom atoms lfR aid then
        let eRest := restR.toExpr atoms; let kE := mkNatNum k
        if let some pf1 ← proveNatRel lhs (mkNatAdd eRest (mkNatMul kE x)) strict (depth - 1) then
          if let some pf2 ← proveNatRel lhs (mkNatAdd eRest (mkNatMul kE y)) strict (depth - 1) then
            let pfRToAdd := mkEqTrans rhs nR (mkNatAdd eRest (mkNatMul kE bAtom)) pfNR pfPeel
            let p := if strict then mkApp7 (mkConst ``nat_lt_add_mul_min) lhs eRest kE x y pf1 pf2
                     else mkApp7 (mkConst ``nat_le_add_mul_min) lhs eRest kE x y pf1 pf2
            return some (wrapNormRel lhs rhs lhs (mkNatAdd eRest (mkNatMul kE bAtom)) (mkEqReflNat lhs) pfRToAdd p strict)
        return none -- confluent split failed; avoid exponential re-ordering!
    else if let some (x, y) := isNatMax? bAtom then
      if let some (restR, _, pfPeel) := peelAtom atoms lfR aid then
        let eRest := restR.toExpr atoms; let kE := mkNatNum k
        let pfRToAdd := mkEqTrans rhs nR (mkNatAdd eRest (mkNatMul kE bAtom)) pfNR pfPeel
        if let some pf ← proveNatRel lhs (mkNatAdd eRest (mkNatMul kE x)) strict (depth - 1) then
          let p := if strict then mkApp6 (mkConst ``nat_lt_add_mul_max_left) lhs eRest kE x y pf
                   else mkApp6 (mkConst ``nat_le_add_mul_max_left) lhs eRest kE x y pf
          return some (wrapNormRel lhs rhs lhs (mkNatAdd eRest (mkNatMul kE bAtom)) (mkEqReflNat lhs) pfRToAdd p strict)
        if let some pf ← proveNatRel lhs (mkNatAdd eRest (mkNatMul kE y)) strict (depth - 1) then
          let p := if strict then mkApp6 (mkConst ``nat_lt_add_mul_max_right) lhs eRest kE x y pf
                   else mkApp6 (mkConst ``nat_le_add_mul_max_right) lhs eRest kE x y pf
          return some (wrapNormRel lhs rhs lhs (mkNatAdd eRest (mkNatMul kE bAtom)) (mkEqReflNat lhs) pfRToAdd p strict)

  -- 4c. `Nat.div` multiplication elimination on LHS: `X + c * (a / k) ≤/< rhs` from `k * X + c * a ≤/< k * rhs`!
  for (aid, c) in lfL.terms do
    let aAtom := atoms[aid]!
    if let some (a, kE) := isNatDiv? aAtom then
      if let some k := getNatNum? kE then
        if k > 0 then
          if let some (restL, _, pfPeel) := peelAtom atoms lfL aid then
            let eRest := restL.toExpr atoms; let cE := mkNatNum c
            let scaledL := mkNatAdd (mkNatMul kE eRest) (mkNatMul cE a)
            let scaledR := mkNatMul kE rhs
            if let some pf ← proveNatRel scaledL scaledR strict depth then
              let pfLToAdd := mkEqTrans lhs nL (mkNatAdd eRest (mkNatMul cE aAtom)) pfNL pfPeel
              let p :=
                if strict then mkApp6 (mkConst ``nat_add_mul_div_lt) eRest cE a kE rhs pf
                else mkApp7 (mkConst ``nat_add_mul_div_le) eRest cE a kE rhs (mkConcreteLt 0 k) pf
              return some (wrapNormRel lhs rhs (mkNatAdd eRest (mkNatMul cE aAtom)) rhs pfLToAdd (mkEqReflNat rhs) p strict)

  -- 4d. `Int.natAbs ((a : Int) - (b : Int))` elimination on LHS or RHS!
  for (aid, k) in lfL.terms do
    let aAtom := atoms[aid]!
    if let some (a, b) := isNatAbsDiff? aAtom then
      if let some (restL, _, pfPeel) := peelAtom atoms lfL aid then
        let eRest := restL.toExpr atoms; let kE := mkNatNum k
        let pfLToAdd := mkEqTrans lhs nL (mkNatAdd eRest (mkNatMul kE aAtom)) pfNL pfPeel
        if let some hge ← proveNatRel b a false 1 then
          let subE := mkNatSub a b
          let pfAbs := mkApp3 (mkConst ``nat_natAbs_sub_of_ge) a b hge
          let pfRepl := mkEqTrans lhs (mkNatAdd eRest (mkNatMul kE aAtom)) (mkNatAdd eRest (mkNatMul kE subE))
            pfLToAdd (mkApp5 (mkConst ``nat_add_mul_congr) eRest kE aAtom subE pfAbs)
          if let some pf ← proveNatRel (mkNatAdd eRest (mkNatMul kE subE)) rhs strict depth then
            return some (wrapNormRel lhs rhs (mkNatAdd eRest (mkNatMul kE subE)) rhs pfRepl (mkEqReflNat rhs) pf strict)
          return none
        else if let some hle ← proveNatRel a b false 1 then
          let subE := mkNatSub b a
          let pfAbs := mkApp3 (mkConst ``nat_natAbs_sub_of_le) a b hle
          let pfRepl := mkEqTrans lhs (mkNatAdd eRest (mkNatMul kE aAtom)) (mkNatAdd eRest (mkNatMul kE subE))
            pfLToAdd (mkApp5 (mkConst ``nat_add_mul_congr) eRest kE aAtom subE pfAbs)
          if let some pf ← proveNatRel (mkNatAdd eRest (mkNatMul kE subE)) rhs strict depth then
            return some (wrapNormRel lhs rhs (mkNatAdd eRest (mkNatMul kE subE)) rhs pfRepl (mkEqReflNat rhs) pf strict)
          return none
  for (aid, k) in lfR.terms do
    let bAtom := atoms[aid]!
    if let some (a, b) := isNatAbsDiff? bAtom then
      if let some (restR, _, pfPeel) := peelAtom atoms lfR aid then
        let eRest := restR.toExpr atoms; let kE := mkNatNum k
        let pfRToAdd := mkEqTrans rhs nR (mkNatAdd eRest (mkNatMul kE bAtom)) pfNR pfPeel
        if let some hge ← proveNatRel b a false 1 then
          let subE := mkNatSub a b
          let pfAbs := mkApp3 (mkConst ``nat_natAbs_sub_of_ge) a b hge
          let pfRepl := mkEqTrans rhs (mkNatAdd eRest (mkNatMul kE bAtom)) (mkNatAdd eRest (mkNatMul kE subE))
            pfRToAdd (mkApp5 (mkConst ``nat_add_mul_congr) eRest kE bAtom subE pfAbs)
          if let some pf ← proveNatRel lhs (mkNatAdd eRest (mkNatMul kE subE)) strict depth then
            return some (wrapNormRel lhs rhs lhs (mkNatAdd eRest (mkNatMul kE subE)) (mkEqReflNat lhs) pfRepl pf strict)
          return none
        else if let some hle ← proveNatRel a b false 1 then
          let subE := mkNatSub b a
          let pfAbs := mkApp3 (mkConst ``nat_natAbs_sub_of_le) a b hle
          let pfRepl := mkEqTrans rhs (mkNatAdd eRest (mkNatMul kE bAtom)) (mkNatAdd eRest (mkNatMul kE subE))
            pfRToAdd (mkApp5 (mkConst ``nat_add_mul_congr) eRest kE bAtom subE pfAbs)
          if let some pf ← proveNatRel lhs (mkNatAdd eRest (mkNatMul kE subE)) strict depth then
            return some (wrapNormRel lhs rhs lhs (mkNatAdd eRest (mkNatMul kE subE)) (mkEqReflNat lhs) pfRepl pf strict)
          return none

  -- 5. Truncated subtraction (`Nat.sub`) elimination rules!
  -- 5a. `a - b` on RHS (when RHS is a single `a - b` atom): UNCONDITIONAL `lhs + b ≤/< a` (non-branching)!
  if lfR.terms.size == 1 && lfR.const == 0 && lfR.terms[0]!.2 == 1 then
    let bAtom := atoms[lfR.terms[0]!.1]!
    if let some (a, b) := isNatSub? bAtom then
      if let some pf ← proveNatRel (mkNatAdd lhs b) a strict depth then
        let p := if strict then mkApp4 (mkConst ``nat_lt_sub_of_add_lt) lhs a b pf
                 else mkApp4 (mkConst ``nat_le_sub_of_add_le) lhs a b pf
        return some (wrapNormRel lhs rhs lhs bAtom (mkEqReflNat lhs) pfNR p strict)
      if (← get).subUnlocked then return none
  -- 5b. `a - b` on LHS (when LHS is a single `a - b` atom):
  if lfL.terms.size == 1 && lfL.const == 0 && lfL.terms[0]!.2 == 1 then
    let aAtom := atoms[lfL.terms[0]!.1]!
    if let some (a, b) := isNatSub? aAtom then
      -- For strict `a - b < rhs`:
      -- (1) If `b ≤ a` is provable WITHOUT `Nat.pos_of_ne_zero` (e.g. from a positive `dite`
      --     guard `h : 0 < i` in `if h : 0 < i then L[i - 1]'(by omega)`), use `nat_sub_lt_of_le_of_lt_add`
      --     first so `dite` retains its dependency on `h`.
      -- (2) Otherwise defer `hba` and try `Nat.sub_le` + `nat_sub_lt_of_lt_add` (`0 < rhs` + `a < rhs + b`)
      --     first so we never capture negated-equality `dite` guards (`ht : ¬ t.1 = 0`), which would
      --     block `dite_eq_right_iff` (`CutGraph`) or `rw` after `reduceDIte` (`CrosscapFlipMap`).
      -- (3) Fall back to `nat_sub_lt_of_le_of_lt_add` with the deferred `hba` if needed.
      let mut deferredHba : Option Expr := none
      if strict then
        if let some hba ← proveNatRel b a false 1 then
          let usesNeZero := (hba.find? fun sub =>
            sub.isConstOf ``Nat.pos_of_ne_zero || sub.isConstOf ``nat_pos_of_ne_zero_right ||
            sub.isConstOf ``nat_pos_of_ne_eq_zero || sub.isConstOf ``nat_pos_of_ne_eq_zero_left).isSome
          if usesNeZero then
            deferredHba := some hba
          else if let some pf ← proveNatRel a (mkNatAdd rhs b) true depth then
            let p := mkApp5 (mkConst ``nat_sub_lt_of_le_of_lt_add) a b rhs hba pf
            return some (wrapNormRel lhs rhs aAtom rhs pfNL (mkEqReflNat rhs) p true)
      -- Try dropping `- b` completely (`a - b ≤ a ≤/< rhs`)
      if let some pf ← proveNatRel a rhs strict (depth - 1) then
        let pSub := mkApp2 (mkConst ``Nat.sub_le) a b
        let p := if strict then mkApp5 (mkConst ``nat_lt_of_le_of_lt) aAtom a rhs pSub pf
                 else mkApp5 (mkConst ``Nat.le_trans) aAtom a rhs pSub pf
        return some (wrapNormRel lhs rhs aAtom rhs pfNL (mkEqReflNat rhs) p strict)
      -- Second: unconditional `a ≤ rhs + b → a - b ≤ rhs` (or with `0 < rhs` for `<`), non-branching!
      if !strict then
        if let some pf ← proveNatRel a (mkNatAdd rhs b) false depth then
          let p := mkApp4 (mkConst ``nat_sub_le_of_le_add) a b rhs pf
          return some (wrapNormRel lhs rhs aAtom rhs pfNL (mkEqReflNat rhs) p false)
        if (← get).subUnlocked then return none
      else
        if let some pfPos ← proveNatRel (mkNatNum 0) rhs true (min depth 2) then
          if let some pf ← proveNatRel a (mkNatAdd rhs b) true depth then
            let p := mkApp5 (mkConst ``nat_sub_lt_of_lt_add) a b rhs pfPos pf
            return some (wrapNormRel lhs rhs aAtom rhs pfNL (mkEqReflNat rhs) p true)
        if let some hba := deferredHba then
          if let some pf ← proveNatRel a (mkNatAdd rhs b) true depth then
            let p := mkApp5 (mkConst ``nat_sub_lt_of_le_of_lt_add) a b rhs hba pf
            return some (wrapNormRel lhs rhs aAtom rhs pfNL (mkEqReflNat rhs) p true)
        if (← get).subUnlocked then return none
  -- 5c. Any `k * (a - b)` INSIDE a sum on LHS (`X + k * (a - b) ≤/< rhs`):
  --     Once ANY `b ≤ a` succeeds, moving `k * (a - b)` is equivalence-preserving (confluent!),
  --     so `break` out of the loop (avoiding `n!` permutations) while still falling through to 6b!
  for (aid, k, a, b) in findSubAtoms atoms lfL do
    if let some (restL, _, pfPeel) := peelAtom atoms lfL aid then
      let eRest := restL.toExpr atoms
      let aAtom := atoms[aid]!
      let kE := mkNatNum k
      let pfLToAdd := mkEqTrans lhs nL (mkNatAdd eRest (mkNatMul kE aAtom)) pfNL pfPeel
      if let some hba ← proveNatRel b a false 1 then
        if let some pf ← proveNatRel (mkNatAdd eRest (mkNatMul kE a)) (mkNatAdd rhs (mkNatMul kE b)) strict depth then
          let p := if strict then mkApp7 (mkConst ``nat_add_mul_sub_lt) eRest kE a b rhs hba pf
                   else mkApp7 (mkConst ``nat_add_mul_sub_le) eRest kE a b rhs hba pf
          return some (wrapNormRel lhs rhs (mkNatAdd eRest (mkNatMul kE aAtom)) rhs pfLToAdd (mkEqReflNat rhs) p strict)
        break
      else if k == 1 then
        if let some pf ← proveNatRel (mkNatAdd eRest a) rhs strict (depth - 1) then
          let pfL1 := mkEqTrans lhs (mkNatAdd eRest (mkNatMul kE aAtom)) (mkNatAdd eRest aAtom)
            pfLToAdd (mkAddEq eRest eRest (mkNatMul kE aAtom) aAtom (mkEqReflNat eRest)
              (mkApp (mkConst ``Nat.one_mul) aAtom))
          let pStep := mkApp4 (mkConst ``Nat.add_le_add_left) aAtom a (mkApp2 (mkConst ``Nat.sub_le) a b) eRest
          let p := if strict then mkApp5 (mkConst ``nat_lt_of_le_of_lt) (mkNatAdd eRest aAtom) (mkNatAdd eRest a) rhs pStep pf
                   else mkApp5 (mkConst ``Nat.le_trans) (mkNatAdd eRest aAtom) (mkNatAdd eRest a) rhs pStep pf
          return some (wrapNormRel lhs rhs (mkNatAdd eRest aAtom) rhs pfL1 (mkEqReflNat rhs) p strict)
  -- 5d. Any `k * (a - b)` INSIDE a sum on RHS (`lhs ≤/< Y + k * (a - b)`) — confluent!
  for (aid, k, a, b) in findSubAtoms atoms lfR do
    if let some (restR, _, pfPeel) := peelAtom atoms lfR aid then
      let eRest := restR.toExpr atoms
      let bAtom := atoms[aid]!
      let kE := mkNatNum k
      let pfRToAdd := mkEqTrans rhs nR (mkNatAdd eRest (mkNatMul kE bAtom)) pfNR pfPeel
      if let some hba ← proveNatRel b a false 1 then
        if let some pf ← proveNatRel (mkNatAdd lhs (mkNatMul kE b)) (mkNatAdd eRest (mkNatMul kE a)) strict depth then
          let p := if strict then mkApp7 (mkConst ``nat_lt_add_mul_sub) lhs eRest kE a b hba pf
                   else mkApp7 (mkConst ``nat_le_add_mul_sub) lhs eRest kE a b hba pf
          return some (wrapNormRel lhs rhs lhs (mkNatAdd eRest (mkNatMul kE bAtom)) (mkEqReflNat lhs) pfRToAdd p strict)
        break

  -- 6b. Unlock `Nat.sub` in hypotheses (both top-level `c ≤ x - y` AND in-sum `X + k*(a-b) ≤/< Y`,
  --     `X ≤/< Y + k*(a-b)`) when `y ≤ x` / `b ≤ a` is provable, at most once per FactBase!
  let fb6b ← get
  if depth ≥ 1 && !fb6b.subUnlocked then
    set { fb6b with subUnlocked := true }
    let fb ← get
    let mut added := false
    let mut toAdd : Array (Expr × Expr × Bool × Expr) := #[]
    for f in fb.facts do
      if toAdd.size ≥ 12 then break
      -- Both sides top-level `Nat.sub`: `a - b ≤/< c - d` with `b ≤ a ∧ d ≤ c` → `a + d ≤/< c + b`!
      if let (some (a, b), some (c, d)) := (isNatSub? f.lhs, isNatSub? f.rhs) then
        if let some hba ← proveNatRel b a false 1 then
          if let some hdc ← proveNatRel d c false 1 then
            let cname := if f.strict then ``nat_sub_lt_sub_cancel else ``nat_sub_le_sub_cancel
            toAdd := toAdd.push (mkNatAdd a d, mkNatAdd c b, f.strict,
              mkApp7 (mkConst cname) a b c d hba hdc f.pf)
            added := true
            continue
      if !f.strict then
        if let some (x, y) := isNatSub? f.rhs then
          if let some hyx ← proveNatRel y x false 1 then
            toAdd := toAdd.push (mkNatAdd f.lhs y, x, false,
              mkApp5 (mkConst ``nat_add_le_of_le_sub) f.lhs x y hyx f.pf)
            added := true
            continue
      -- Also unlock `k * (a - b)` INSIDE a sum on `f.lfR` or `f.lfL`!
      let atoms6 := (← get).env.atoms
      for (aid, k, a, b) in findSubAtoms atoms6 f.lfR do
        if toAdd.size ≥ 12 then break
        if let some hyx ← proveNatRel b a false 1 then
          let fbNow ← get
          let atomsNow := fbNow.env.atoms
          if let some (restR, _, pfPeel) := peelAtom atomsNow f.lfR aid then
            let eRest := restR.toExpr atomsNow
            let kE := mkNatNum k
            let bAtom := atomsNow[aid]!
            let fL_e := f.lfL.toExpr atomsNow
            let fR_e := f.lfR.toExpr atomsNow
            let pfNorm := f.normPf fbNow.env
            let pfR := if f.strict then
                mkApp5 (mkConst ``nat_lt_of_eq_right) fL_e fR_e (mkNatAdd eRest (mkNatMul kE bAtom)) pfNorm pfPeel
              else
                mkApp5 (mkConst ``nat_le_of_eq_right) fL_e fR_e (mkNatAdd eRest (mkNatMul kE bAtom)) pfNorm pfPeel
            let pUnl := if f.strict then
                mkApp7 (mkConst ``nat_hyp_rhs_sub_lt) fL_e eRest kE a b hyx pfR
              else
                mkApp7 (mkConst ``nat_hyp_rhs_sub_le) fL_e eRest kE a b hyx pfR
            toAdd := toAdd.push (mkNatAdd fL_e (mkNatMul kE b), mkNatAdd eRest (mkNatMul kE a), f.strict, pUnl)
            added := true
      for (aid, k, a, b) in findSubAtoms atoms6 f.lfL do
        if toAdd.size ≥ 12 then break
        if let some hyx ← proveNatRel b a false 1 then
          let fbNow ← get
          let atomsNow := fbNow.env.atoms
          if let some (restL, _, pfPeel) := peelAtom atomsNow f.lfL aid then
            let eRest := restL.toExpr atomsNow
            let kE := mkNatNum k
            let aAtom := atomsNow[aid]!
            let fL_e := f.lfL.toExpr atomsNow
            let fR_e := f.lfR.toExpr atomsNow
            let pfNorm := f.normPf fbNow.env
            let pfL := if f.strict then
                mkApp5 (mkConst ``nat_lt_of_eq_left) (mkNatAdd eRest (mkNatMul kE aAtom)) fL_e fR_e
                  (mkEqSymm fL_e (mkNatAdd eRest (mkNatMul kE aAtom)) pfPeel) pfNorm
              else
                mkApp5 (mkConst ``nat_le_of_eq_left) (mkNatAdd eRest (mkNatMul kE aAtom)) fL_e fR_e
                  (mkEqSymm fL_e (mkNatAdd eRest (mkNatMul kE aAtom)) pfPeel) pfNorm
            let pUnl := if f.strict then
                mkApp7 (mkConst ``nat_hyp_lhs_sub_lt) eRest kE a b fR_e hyx pfL
              else
                mkApp7 (mkConst ``nat_hyp_lhs_sub_le) eRest kE a b fR_e hyx pfL
            toAdd := toAdd.push (mkNatAdd eRest (mkNatMul kE a), mkNatAdd fR_e (mkNatMul kE b), f.strict, pUnl)
            added := true
    if added then
      let mut fb' ← get
      for (a, b, str, pf) in toAdd do
        fb' := fb'.addNatFactWithSub a b str pf
      set fb'
      if let some steps := findLinearChain fb' lfL lfR strict then
        if let some pfMid := buildLinearChainProof fb' lfL lfR strict steps then
          return some (wrapNormRel lhs rhs (lfL.toExpr fb'.env.atoms) (lfR.toExpr fb'.env.atoms) pfNL pfNR pfMid strict)
      for f in fb'.facts do
        if canCancelWith lfL lfR strict f.lfL f.lfR f.strict then
          if let some pfMid := tryCancelWith fb'.env.atoms lfL lfR strict f.lfL f.lfR f.strict (f.normPf fb'.env) then
            return some (wrapNormRel lhs rhs (lfL.toExpr fb'.env.atoms) (lfR.toExpr fb'.env.atoms) pfNL pfNR pfMid strict)
      -- If goal itself still has `Nat.sub` / `min` / `max` that needed the unlocked hyps, retry once!
      if depth ≥ 2 then
        if let some pfRetry ← proveNatRel lhs rhs strict 1 then
          return some pfRetry

  return none

/-- Prove a `Nat` equality `lhs = rhs` using linear normalization, common-term cancellation,
non-branching `Nat.sub` elimination, and antisymmetry (`lhs ≤ rhs ∧ rhs ≤ lhs`). -/
partial def proveNatEq (lhs rhs : Expr) (depth : Nat) : StateM FactBase (Option Expr) := do
  let fb ← get
  if fb.fuel == 0 then return none
  set { fb with fuel := fb.fuel - 1 }
  let fb ← get
  let (env1, lfL, pfNL) := normalizeNat fb.env lhs
  let (env2, lfR, pfNR) := normalizeNat env1 rhs
  set { fb with env := env2 }
  let atoms := env2.atoms
  let nL := lfL.toExpr atoms
  let nR := lfR.toExpr atoms
  -- 1. Direct linear identity (0 hypotheses, or via `eqDefs`!)
  if LinForm.eq lfL lfR then
    return some (mkEqTrans lhs nL rhs pfNL (mkEqSymm rhs nL pfNR))
  -- 1b. Common-term cancellation (`C + L' = C + R'` → `L' = R'`, eliminates shared `Nat.sub`s for free!)
  let (com, remL, remR) := LinForm.splitCommon lfL lfR
  if !com.isZero then
    let eCom := com.toExpr atoms
    let eRL := remL.toExpr atoms
    let eRR := remR.toExpr atoms
    if let some pfRem ← proveNatEq eRL eRR depth then
      let (_, eM1, pfM1) := mergeCanon atoms remL com
      let (_, eM2, pfM2) := mergeCanon atoms remR com
      let pfAdd := mkAddEq eRL eRR eCom eCom pfRem (mkEqReflNat eCom)
      let pfMid := mkEqTrans eM1 (mkNatAdd eRL eCom) eM2
        (mkEqSymm (mkNatAdd eRL eCom) eM1 pfM1)
        (mkEqTrans (mkNatAdd eRL eCom) (mkNatAdd eRR eCom) eM2 pfAdd pfM2)
      return some (mkEqTrans lhs eM1 rhs pfNL (mkEqTrans eM1 eM2 rhs pfMid (mkEqSymm rhs eM2 pfNR)))
  if depth == 0 then return none
  -- 1b2. `Int.natAbs ((a : Int) - (b : Int))` elimination on LHS or RHS!
  for (aid, k) in lfL.terms do
    let aAtom := atoms[aid]!
    if let some (a, b) := isNatAbsDiff? aAtom then
      if let some (restL, _, pfPeel) := peelAtom atoms lfL aid then
        let eRest := restL.toExpr atoms; let kE := mkNatNum k
        let pfLToAdd := mkEqTrans lhs nL (mkNatAdd eRest (mkNatMul kE aAtom)) pfNL pfPeel
        if let some hge ← proveNatRel b a false 1 then
          let subE := mkNatSub a b
          let pfAbs := mkApp3 (mkConst ``nat_natAbs_sub_of_ge) a b hge
          let pfRepl := mkEqTrans lhs (mkNatAdd eRest (mkNatMul kE aAtom)) (mkNatAdd eRest (mkNatMul kE subE))
            pfLToAdd (mkApp5 (mkConst ``nat_add_mul_congr) eRest kE aAtom subE pfAbs)
          if let some pf ← proveNatEq (mkNatAdd eRest (mkNatMul kE subE)) rhs depth then
            return some (mkEqTrans lhs (mkNatAdd eRest (mkNatMul kE subE)) rhs pfRepl pf)
          return none
        else if let some hle ← proveNatRel a b false 1 then
          let subE := mkNatSub b a
          let pfAbs := mkApp3 (mkConst ``nat_natAbs_sub_of_le) a b hle
          let pfRepl := mkEqTrans lhs (mkNatAdd eRest (mkNatMul kE aAtom)) (mkNatAdd eRest (mkNatMul kE subE))
            pfLToAdd (mkApp5 (mkConst ``nat_add_mul_congr) eRest kE aAtom subE pfAbs)
          if let some pf ← proveNatEq (mkNatAdd eRest (mkNatMul kE subE)) rhs depth then
            return some (mkEqTrans lhs (mkNatAdd eRest (mkNatMul kE subE)) rhs pfRepl pf)
          return none
  for (aid, k) in lfR.terms do
    let bAtom := atoms[aid]!
    if let some (a, b) := isNatAbsDiff? bAtom then
      if let some (restR, _, pfPeel) := peelAtom atoms lfR aid then
        let eRest := restR.toExpr atoms; let kE := mkNatNum k
        let pfRToAdd := mkEqTrans rhs nR (mkNatAdd eRest (mkNatMul kE bAtom)) pfNR pfPeel
        if let some hge ← proveNatRel b a false 1 then
          let subE := mkNatSub a b
          let pfAbs := mkApp3 (mkConst ``nat_natAbs_sub_of_ge) a b hge
          let pfRepl := mkEqTrans rhs (mkNatAdd eRest (mkNatMul kE bAtom)) (mkNatAdd eRest (mkNatMul kE subE))
            pfRToAdd (mkApp5 (mkConst ``nat_add_mul_congr) eRest kE bAtom subE pfAbs)
          if let some pf ← proveNatEq lhs (mkNatAdd eRest (mkNatMul kE subE)) depth then
            return some (mkEqTrans lhs (mkNatAdd eRest (mkNatMul kE subE)) rhs pf (mkEqSymm rhs (mkNatAdd eRest (mkNatMul kE subE)) pfRepl))
          return none
        else if let some hle ← proveNatRel a b false 1 then
          let subE := mkNatSub b a
          let pfAbs := mkApp3 (mkConst ``nat_natAbs_sub_of_le) a b hle
          let pfRepl := mkEqTrans rhs (mkNatAdd eRest (mkNatMul kE bAtom)) (mkNatAdd eRest (mkNatMul kE subE))
            pfRToAdd (mkApp5 (mkConst ``nat_add_mul_congr) eRest kE bAtom subE pfAbs)
          if let some pf ← proveNatEq lhs (mkNatAdd eRest (mkNatMul kE subE)) depth then
            return some (mkEqTrans lhs (mkNatAdd eRest (mkNatMul kE subE)) rhs pf (mkEqSymm rhs (mkNatAdd eRest (mkNatMul kE subE)) pfRepl))
          return none
  -- 1c. `Nat.sub` congruence: `a - b = c - d` from `a = c` and `b = d` (avoids nested sub-in-sub!)
  if lfL.terms.size == 1 && lfL.const == 0 && lfL.terms[0]!.2 == 1 &&
     lfR.terms.size == 1 && lfR.const == 0 && lfR.terms[0]!.2 == 1 then
    let aAtom := atoms[lfL.terms[0]!.1]!
    let bAtom := atoms[lfR.terms[0]!.1]!
    if let (some (a, b), some (c, d)) := (isNatSub? aAtom, isNatSub? bAtom) then
      if let some pfa ← proveNatEq a c (depth - 1) then
        if let some pfb ← proveNatEq b d (depth - 1) then
          let pCong := mkApp6 (mkConst ``nat_sub_eq_sub) a c b d pfa pfb
          return some (mkEqTrans lhs aAtom rhs pfNL (mkEqTrans aAtom bAtom rhs pCong (mkEqSymm rhs bAtom pfNR)))
  -- 2. Single `Nat.sub` on LHS: `a - b = rhs` from `a = rhs + b` (UNCONDITIONAL!)
  if lfL.terms.size == 1 && lfL.const == 0 && lfL.terms[0]!.2 == 1 then
    let aAtom := atoms[lfL.terms[0]!.1]!
    if let some (a, b) := isNatSub? aAtom then
      if let some pf ← proveNatEq a (mkNatAdd rhs b) depth then
        let p := mkApp4 (mkConst ``nat_sub_eq_of_eq_add) a b rhs pf
        return some (mkEqTrans lhs aAtom rhs pfNL p)
  -- 3. Single `Nat.sub` on RHS: `lhs = a - b` from `a = lhs + b`
  if lfR.terms.size == 1 && lfR.const == 0 && lfR.terms[0]!.2 == 1 then
    let bAtom := atoms[lfR.terms[0]!.1]!
    if let some (a, b) := isNatSub? bAtom then
      if let some pf ← proveNatEq a (mkNatAdd lhs b) depth then
        let p := mkEqSymm bAtom lhs (mkApp4 (mkConst ``nat_sub_eq_of_eq_add) a b lhs pf)
        return some (mkEqTrans lhs bAtom rhs p (mkEqSymm rhs bAtom pfNR))
  -- 4. Any `k * (a - b)` inside sum on LHS: `X + k * (a - b) = rhs` (confluent!)
  for (aid, k, a, b) in findSubAtoms atoms lfL do
    if let some (restL, _, pfPeel) := peelAtom atoms lfL aid then
      let eRest := restL.toExpr atoms
      let aAtom := atoms[aid]!
      let kE := mkNatNum k
      if let some hba ← proveNatRel b a false 1 then
        if let some pf ← proveNatEq (mkNatAdd eRest (mkNatMul kE a)) (mkNatAdd rhs (mkNatMul kE b)) depth then
          let pfLToAdd := mkEqTrans lhs nL (mkNatAdd eRest (mkNatMul kE aAtom)) pfNL pfPeel
          let p := mkApp7 (mkConst ``nat_add_mul_sub_eq) eRest kE a b rhs hba pf
          return some (mkEqTrans lhs (mkNatAdd eRest (mkNatMul kE aAtom)) rhs pfLToAdd p)
        break
  -- 5. Any `k * (a - b)` inside sum on RHS: `lhs = Y + k * (a - b)` (confluent!)
  for (aid, k, a, b) in findSubAtoms atoms lfR do
    if let some (restR, _, pfPeel) := peelAtom atoms lfR aid then
      let eRest := restR.toExpr atoms
      let bAtom := atoms[aid]!
      let kE := mkNatNum k
      if let some hba ← proveNatRel b a false 1 then
        if let some pf ← proveNatEq (mkNatAdd eRest (mkNatMul kE a)) (mkNatAdd lhs (mkNatMul kE b)) depth then
          let pfRToAdd := mkEqTrans rhs nR (mkNatAdd eRest (mkNatMul kE bAtom)) pfNR pfPeel
          let p := mkApp7 (mkConst ``nat_add_mul_sub_eq) eRest kE a b lhs hba pf
          return some (mkEqTrans lhs (mkNatAdd eRest (mkNatMul kE bAtom)) rhs
            (mkEqSymm (mkNatAdd eRest (mkNatMul kE bAtom)) lhs p)
            (mkEqSymm rhs (mkNatAdd eRest (mkNatMul kE bAtom)) pfRToAdd))
        break
  -- 6. Antisymmetry (`lhs ≤ rhs` and `rhs ≤ lhs`) for `a ≤ b ∧ b ≤ a → a = b`
  if let some p1 ← proveNatRel lhs rhs false (min (depth - 1) 2) then
    if let some p2 ← proveNatRel rhs lhs false (min (depth - 1) 2) then
      return some (mkApp4 (mkConst ``Nat.le_antisymm) lhs rhs p1 p2)
  return none

end

/-! ### 2.7 Top-level Goal Dispatcher -/

partial def proveGoalExpr (ty : Expr) (depth : Nat) : StateM FactBase (Option Expr) := do
  let ty := stripLets ty
  if let some (a, b) := isNatLt? ty then
    proveNatRel a b true depth
  else if let some (a, b) := isNatLe? ty then
    proveNatRel a b false depth
  else if let some (a, b) := isNatEq? ty then
    proveNatEq a b depth
  else if let some (a, b, c, d) := isProdNatEq? ty then
    if let some p1 ← proveNatEq a c depth then
      if let some p2 ← proveNatEq b d depth then
        return some (mkApp6 (mkConst ``prod_nat_ext) a b c d p1 p2)
    return none
  else if let some (a, b) := isNatNe? ty then
    if let some p ← proveNatRel a b true (min depth 3) then
      return some (mkApp3 (mkConst ``Nat.ne_of_lt) a b p)
    if let some p ← proveNatRel b a true (min depth 3) then
      return some (mkApp3 (mkConst ``Nat.ne_of_gt) a b p)
    return none
  else if ty.isAppOfArity ``Not 1 then
    let inner := (ty.getArg! 0).consumeMData
    if let some (a, b) := isNatLe? inner then
      if let some p ← proveNatRel b a true (min depth 3) then
        return some (mkApp3 (mkConst ``Nat.not_le_of_gt) a b p)
      return none
    else if let some (a, b) := isNatLt? inner then
      if let some p ← proveNatRel b a false (min depth 3) then
        return some (mkApp3 (mkConst ``Nat.not_lt_of_ge) b a p)
      return none
    else return none
  else if ty.isAppOfArity ``And 2 then
    let p := ty.getArg! 0
    let q := ty.getArg! 1
    let fb0 ← get
    set { fb0 with fuel := 48 }
    if let some pf1 ← proveGoalExpr p depth then
      let fb1 ← get
      set { fb1 with fuel := 48 }
      if let some pf2 ← proveGoalExpr q depth then
        return some (mkApp4 (mkConst ``And.intro) p q pf1 pf2)
    return none
  else if ty.isAppOfArity ``Or 2 then
    if depth == 0 then return none
    let p := ty.getArg! 0
    let q := ty.getArg! 1
    if let some pf1 ← proveGoalExpr p (depth - 1) then
      return some (mkApp3 (mkConst ``Or.inl) p q pf1)
    if let some pf2 ← proveGoalExpr q (depth - 1) then
      return some (mkApp3 (mkConst ``Or.inr) p q pf2)
    return none
  else if ty.isConstOf ``False then
    -- 1. General linear contradiction via `1 ≤ 0` (strictly subsumes `a < b ∧ b ≤ a` and `a = b ∧ a < b`!)
    if let some h10 ← proveNatRel (mkNatNum 1) (mkNatNum 0) false (min depth 2) then
      return some (mkApp (mkConst ``nat_false_of_one_le_zero) h10)
    -- 2. Direct `a ≠ b` contradiction when `a = b` holds linearly (depth 1, fast!)
    let fb ← get
    for (a, b, hne) in fb.neqs do
      if let some heq ← proveNatEq a b (min depth 1) then
        return some (mkApp hne heq)
    return none
  -- Simple `Int` `≤`, `<`, `=` via difference-of-Nats reduction (e.g. `0 ≤ (c : ℤ) - k₁ - k₂`)
  else if ty.isAppOfArity ``LE.le 4 && (ty.getArg! 0).isConstOf ``Int then
    let l := ty.getArg! 2; let r := ty.getArg! 3
    match intToDiff? l, intToDiff? r with
    | some (p1, n1, pf1), some (p2, n2, pf2) =>
      if let some pfNat ← proveNatRel (mkNatAdd p1 n2) (mkNatAdd p2 n1) false depth then
        return some (mkApp9 (mkConst ``int_le_of_diff) l r p1 n1 p2 n2 pf1 pf2 pfNat)
      return none
    | _, _ => return none
  else if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 0).isConstOf ``Int then
    let l := ty.getArg! 2; let r := ty.getArg! 3
    match intToDiff? l, intToDiff? r with
    | some (p1, n1, pf1), some (p2, n2, pf2) =>
      if let some pfNat ← proveNatRel (mkNatAdd p1 n2) (mkNatAdd p2 n1) true depth then
        return some (mkApp9 (mkConst ``int_lt_of_diff) l r p1 n1 p2 n2 pf1 pf2 pfNat)
      return none
    | _, _ => return none
  else if ty.isAppOfArity ``Eq 3 && (ty.getArg! 0).isConstOf ``Int then
    let l := ty.getArg! 1; let r := ty.getArg! 2
    match intToDiff? l, intToDiff? r with
    | some (p1, n1, pf1), some (p2, n2, pf2) =>
      if let some pfNat ← proveNatEq (mkNatAdd p1 n2) (mkNatAdd p2 n1) depth then
        return some (mkApp9 (mkConst ``int_eq_of_diff) l r p1 n1 p2 n2 pf1 pf2 pfNat)
      return none
    | _, _ => return none
  else
    return none

/-- Quick shape check before scanning the local context (fail-fast < 5 µs on unsupported shapes). -/
partial def supportedGoalShape (ty : Expr) (d : Nat := 3) : Bool :=
  let ty := stripLets ty
  if isNatLt? ty |>.isSome then true
  else if isNatLe? ty |>.isSome then true
  else if isNatEq? ty |>.isSome then true
  else if isProdNatEq? ty |>.isSome then true
  else if isNatNe? ty |>.isSome then true
  else if ty.isConstOf ``False then true
  else if d > 0 && ty.isAppOfArity ``And 2 then
    supportedGoalShape (ty.getArg! 0) (d - 1) && supportedGoalShape (ty.getArg! 1) (d - 1)
  else if d > 0 && ty.isAppOfArity ``Or 2 then
    supportedGoalShape (ty.getArg! 0) (d - 1) || supportedGoalShape (ty.getArg! 1) (d - 1)
  else if d > 0 && ty.isAppOfArity ``Iff 2 then
    supportedGoalShape (ty.getArg! 0) (d - 1) && supportedGoalShape (ty.getArg! 1) (d - 1)
  else if d > 0 && ty.isForall && !ty.bindingBody!.hasLooseBVar 0 && isArithHead ty.bindingDomain! then
    supportedGoalShape ty.bindingBody! (d - 1)
  else if ty.isAppOfArity ``Not 1 then
    let inner := (ty.getArg! 0).consumeMData
    (isNatLe? inner).isSome || (isNatLt? inner).isSome || (isNatEq? inner).isSome
  else if (ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4) && (ty.getArg! 0).isConstOf ``Int then
    true
  else if ty.isAppOfArity ``Eq 3 && (ty.getArg! 0).isConstOf ``Int then
    true
  else false

/-- Ultra-fast O(1) / O(|lctx|) direct close before allocating `FactBase` (~15 µs!):
handles `a ≤ a`, `0 ≤ b`, `0 < 2^w`, `j.val < n` (`Fin.isLt`), concrete numerals, exact hypothesis
match, `a < b ⊢ a ≤ b`, `a ≤ b ⊢ a < b + 1`, `a < b ⊢ a < b + 1`, `a ≤ b ⊢ a ≤ b + 1`.
Emits 1-5 node inline proofs and skips any hypothesis containing a metavariable. -/
def tryQuickClose (ty : Expr) : MetaM (Option Expr) := do
  let ty := ty.consumeMData
  if ty.hasExprMVar then return none
  if let some (a, b) := isNatLe? ty then
    let a := a.consumeMData; let b := b.consumeMData
    if a == b then return some (mkApp (mkConst ``Nat.le_refl) a)
    if getNatNum? a == some 0 then return some (mkApp (mkConst ``Nat.zero_le) b)
    if let (some ka, some kb) := (getNatNum? a, getNatNum? b) then
      if ka ≤ kb then return some (mkConcreteLeExpr a b)
    -- `b = b0 + 1` shortcut
    let bPred? : Option Expr :=
      match isNatAdd? b with
      | some (x, y) => if getNatNum? y == some 1 then some x.consumeMData else none
      | none => none
    for d in ← getLCtx do
      if d.isImplementationDetail || d.type.hasExprMVar then continue
      let dt := d.type.consumeMData
      if dt == ty then return some d.toExpr
      if let some (ha, hb) := isNatLt? dt then
        if ha.consumeMData == a && hb.consumeMData == b then
          return some (mkApp3 (mkConst ``Nat.le_of_lt) a b d.toExpr)
      if let some b0 := bPred? then
        if let some (ha, hb) := isNatLe? dt then
          if ha.consumeMData == a && hb.consumeMData == b0 then
            return some (mkApp3 (mkConst ``Nat.le_step) a b0 d.toExpr)
    return none
  else if let some (a, b) := isNatLt? ty then
    let a := a.consumeMData; let b := b.consumeMData
    if let (some ka, some kb) := (getNatNum? a, getNatNum? b) then
      if ka < kb then return some (mkConcreteLtExpr a b)
    -- `j.val < n` directly via `Fin.isLt j` (preserves `let j : Fin n` without zeta-expanding!)
    if a.isAppOfArity ``Fin.val 2 && (a.getArg! 0).consumeMData == b &&
       !(a.getArg! 1).consumeMData.isAppOfArity ``Fin.mk 3 then
      return some (mkApp2 (mkConst ``Fin.isLt) b (a.getArg! 1))
    if getNatNum? a == some 0 && b.isAppOfArity ``HPow.hPow 6 &&
       (b.getArg! 0).isConstOf ``Nat && getNatNum? (b.getArg! 4) == some 2 then
      return some (mkApp (mkConst ``nat_two_pow_pos) (b.getArg! 5))
    let bPred? : Option Expr :=
      match isNatAdd? b with
      | some (x, y) => if getNatNum? y == some 1 then some x.consumeMData else none
      | none => none
    if let some b0 := bPred? then
      if a == b0 then return some (mkApp (mkConst ``Nat.lt_succ_self) a)
    for d in ← getLCtx do
      if d.isImplementationDetail || d.type.hasExprMVar then continue
      let dt := d.type.consumeMData
      if dt == ty then return some d.toExpr
      if let some b0 := bPred? then
        if let some (ha, hb) := isNatLe? dt then
          if ha.consumeMData == a && hb.consumeMData == b0 then
            return some (mkApp3 (mkConst ``Nat.lt_succ_of_le) a b0 d.toExpr)
        if let some (ha, hb) := isNatLt? dt then
          if ha.consumeMData == a && hb.consumeMData == b0 then
            return some (mkApp3 (mkConst ``Nat.lt_succ_of_lt) a b0 d.toExpr)
    return none
  else if let some (a, b) := isNatEq? ty then
    let a := a.consumeMData; let b := b.consumeMData
    if a == b then return some (mkEqReflNat a)
    if let (some ka, some kb) := (getNatNum? a, getNatNum? b) then
      if ka == kb then return some (mkEqReflNat a)
    for d in ← getLCtx do
      if d.isImplementationDetail || d.type.hasExprMVar then continue
      if d.type.consumeMData == ty then return some d.toExpr
    return none
  else return none

/-- True if `e` is an arithmetic proposition (including nested `And`/`Or`) suitable for 1-level `Or` split. -/
partial def isArithPropSmall (e : Expr) (d : Nat := 3) : Bool :=
  let e := e.consumeMData
  if isArithHead e then true
  else if d > 0 && e.isAppOfArity ``Or 2 then
    isArithPropSmall (e.getArg! 0) (d - 1) && isArithPropSmall (e.getArg! 1) (d - 1)
  else false

/-- Collect candidate `Nat.sub` expressions `(subExpr, a, b)` from `e` (innermost first, capped at 4),
walking only through arithmetic operators so proof subterms are never traversed. -/
private partial def collectGoalSubCands (e : Expr) (acc : Array (Expr × Expr × Expr))
    (depth : Nat := 10) : Array (Expr × Expr × Expr) :=
  if depth == 0 || acc.size ≥ 4 then acc
  else
    let e := stripLets e
    if let some (a, b) := isNatSub? e then
      let acc := collectGoalSubCands a acc (depth - 1)
      let acc := collectGoalSubCands b acc (depth - 1)
      if acc.size ≥ 4 then acc
      else if a.consumeMData == b.consumeMData || getNatNum? b == some 0 ||
              ((getNatNum? a).isSome && (getNatNum? b).isSome) ||
              acc.any (fun p => p.1 == e) then acc
      else acc.push (e, a, b)
    else if let some (a, b) := isNatAdd? e then
      collectGoalSubCands b (collectGoalSubCands a acc (depth - 1)) (depth - 1)
    else if let some (a, b) := isNatMul? e then
      collectGoalSubCands b (collectGoalSubCands a acc (depth - 1)) (depth - 1)
    else if let some (a, b) := isNatLe? e then
      collectGoalSubCands b (collectGoalSubCands a acc (depth - 1)) (depth - 1)
    else if let some (a, b) := isNatLt? e then
      collectGoalSubCands b (collectGoalSubCands a acc (depth - 1)) (depth - 1)
    else if let some (a, b) := isNatEq? e then
      collectGoalSubCands b (collectGoalSubCands a acc (depth - 1)) (depth - 1)
    else if let some (a, b) := isNatNe? e then
      collectGoalSubCands b (collectGoalSubCands a acc (depth - 1)) (depth - 1)
    else if let some (a, b) := isNatMin? e then
      collectGoalSubCands b (collectGoalSubCands a acc (depth - 1)) (depth - 1)
    else if let some (a, b) := isNatMax? e then
      collectGoalSubCands b (collectGoalSubCands a acc (depth - 1)) (depth - 1)
    else if e.isAppOfArity ``And 2 then
      collectGoalSubCands (e.getArg! 1) (collectGoalSubCands (e.getArg! 0) acc (depth - 1)) (depth - 1)
    else if e.isAppOfArity ``Not 1 then
      collectGoalSubCands (e.getArg! 0) acc (depth - 1)
    else if e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4 ||
            e.isAppOfArity ``GE.ge 4 || e.isAppOfArity ``GT.gt 4 then
      collectGoalSubCands (e.getArg! 3) (collectGoalSubCands (e.getArg! 2) acc (depth - 1)) (depth - 1)
    else if e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HMul.hMul 6 then
      collectGoalSubCands (e.getArg! 5) (collectGoalSubCands (e.getArg! 4) acc (depth - 1)) (depth - 1)
    else if e.isAppOfArity ``Int.ofNat 1 then
      collectGoalSubCands e.appArg! acc (depth - 1)
    else if e.isAppOfArity ``Nat.cast 3 then
      collectGoalSubCands (e.getArg! 2) acc (depth - 1)
    else acc

/-- Build a raw proof term for `ty` in the current local context (handles `Iff`, `→`, core goals,
bounded `Nat.sub` truncation splits, and 1-level `Or` hypothesis case splits when direct search fails),
also returning `usedNatLet : Bool` if any `Nat` `let`-bound `fvar` was unfolded via `Eq.refl`. -/
partial def proveMeta (ty : Expr) (metaDepth : Nat := 2) (orBudget : Nat := 1)
    (onlyHyps? : Option (Std.HashSet FVarId) := none) (subSplitBudget : Nat := 1) :
    MetaM (Option (Expr × Bool)) := do
  let ty := ty.consumeMData
  if metaDepth > 0 && ty.isAppOfArity ``Iff 2 then
    let p := ty.getArg! 0
    let q := ty.getArg! 1
    let mp? ← withLocalDeclD `_h p fun hp => do
      let only' := onlyHyps?.map (·.insert hp.fvarId!)
      let some (pf, u1) ← proveMeta q (metaDepth - 1) orBudget only' subSplitBudget | return none
      return some (← mkLambdaFVars #[hp] pf, u1)
    let some (mp, u1) := mp? | return none
    let mpr? ← withLocalDeclD `_h q fun hq => do
      let only' := onlyHyps?.map (·.insert hq.fvarId!)
      let some (pf, u2) ← proveMeta p (metaDepth - 1) orBudget only' subSplitBudget | return none
      return some (← mkLambdaFVars #[hq] pf, u2)
    let some (mpr, u2) := mpr? | return none
    return some (mkApp4 (mkConst ``Iff.intro) p q mp mpr, u1 || u2)
  else if metaDepth > 0 && ty.isForall && !ty.bindingBody!.hasLooseBVar 0 && isArithHead ty.bindingDomain! then
    let dom := ty.bindingDomain!
    let body := ty.bindingBody!
    withLocalDeclD `_h dom fun h => do
      let only' := onlyHyps?.map (·.insert h.fvarId!)
      let some (pf, u) ← proveMeta body (metaDepth - 1) orBudget only' subSplitBudget | return none
      return some (← mkLambdaFVars #[h] pf, u)
  else
    let fb ← buildFactBase ty onlyHyps?
    match (proveGoalExpr ty 2).run fb |>.1 with
    | some pf =>
      let usedLet := fb.natLetFVars.any fun fvid => pf.containsFVar fvid
      return some (pf, usedLet)
    | none =>
      -- Fallback 1: bounded 1-level `Nat.sub` truncation case split (`b ≤ a` vs `a < b ∧ a - b = 0`),
      -- restricted to `Nat.sub` terms in the goal `ty` (or `eqDefs` of goal atoms), skipped whenever
      -- any `%` atom is present in `ty` or `fb.env.atoms`, and fail-fast on Branch 1!
      let hasAnyMod :=
        (ty.find? fun sub => sub.isConstOf ``HMod.hMod || sub.isConstOf ``Nat.mod).isSome ||
        fb.env.atoms.any fun atom => (isNatMod? atom).isSome
      if subSplitBudget > 0 && !hasAnyMod then
        let ctx ← readThe Core.Context
        let cur ← IO.getNumHeartbeats
        let used := cur - ctx.initHeartbeats
        let rem := if ctx.maxHeartbeats > used then ctx.maxHeartbeats - used else 0
        if ctx.maxHeartbeats == 0 || rem ≥ 6_000_000 then
          let mut cands := collectGoalSubCands ty #[]
          -- Also check up to 2 `Nat.sub` terms from `eqDefs` (`h : x = a - b`) whose `x` is in `ty`
          if cands.size < 2 then
            for (lhsE, (rhsE, _)) in fb.env.eqDefs.toList do
              if cands.size ≥ 2 then break
              if let some (a, b) := isNatSub? lhsE then
                if a.consumeMData != b.consumeMData && getNatNum? b != some 0 &&
                   !((getNatNum? a).isSome && (getNatNum? b).isSome) &&
                   !cands.any (fun p => p.1 == lhsE) &&
                   (ty.find? (· == rhsE)).isSome then
                  cands := cands.push (lhsE, a, b)
          let mut tried := 0
          for (subE, a, b) in cands do
            if tried ≥ 2 then break
            -- Skip if `b ≤ a` is already provable at depth 0 (no truncation ambiguity!)
            if ((proveNatRel b a false 0).run fb).1.isSome then continue
            tried := tried + 1
            -- Fast 1-branch elimination when `a ≤ b` is already provable (`a - b = 0` directly!)
            if let some hle := ((proveNatRel a b false 0).run fb).1 then
              let eqZeroTy := mkNatEq subE (mkNatNum 0)
              let res? ← withLocalDeclD `_hsub0 eqZeroTy fun hz => do
                let only' := onlyHyps?.map (·.insert hz.fvarId!)
                let some (pfZ, uZ) ← proveMeta ty (min metaDepth 1) 0 only' (subSplitBudget - 1) | return none
                return some (← mkLambdaFVars #[hz] pfZ, uZ)
              if let some (lamZ, uZ) := res? then
                return some (mkApp5 (mkConst ``nat_sub_zero_elim) a b ty hle lamZ, uZ)
            else
              -- 2-branch split: try Branch 1 (`b ≤ a`) FIRST; abort immediately if Branch 1 misses!
              let geTy := mkNatLe b a
              let br1? ← withLocalDeclD `_hsubGe geTy fun hge => do
                let only' := onlyHyps?.map (·.insert hge.fvarId!)
                let some (pf1, u1) ← proveMeta ty (min metaDepth 1) 0 only' (subSplitBudget - 1) | return none
                return some (← mkLambdaFVars #[hge] pf1, u1)
              if let some (lam1, u1) := br1? then
                let ltTy := mkNatLt a b
                let eqZeroTy := mkNatEq subE (mkNatNum 0)
                let br2? ← withLocalDeclD `_hsubLt ltTy fun hlt =>
                  withLocalDeclD `_hsub0 eqZeroTy fun hz => do
                    let only' := onlyHyps?.map fun s => (s.insert hlt.fvarId!).insert hz.fvarId!
                    let some (pf2, u2) ← proveMeta ty (min metaDepth 1) 0 only' (subSplitBudget - 1) | return none
                    return some (← mkLambdaFVars #[hlt, hz] pf2, u2)
                if let some (lam2, u2) := br2? then
                  return some (mkApp5 (mkConst ``nat_sub_split) a b ty lam1 lam2, u1 || u2)
      -- Fallback 2: try 1-level `Or.elim` on up to 2 arithmetic `Or` hypotheses (prioritizing non-`%` hyps!)
      if orBudget == 0 then return none
      let lctx ← getLCtx
      let mut orCands : Array (Bool × Expr × Expr × Expr) := #[]
      for d in lctx do
        if d.isImplementationDetail || d.isLet || d.type.hasExprMVar then continue
        if let some allowed := onlyHyps? then
          if !allowed.contains d.fvarId then continue
        let dt := d.type.consumeMData
        if dt.isAppOfArity ``Or 2 then
          let p := dt.getArg! 0
          let q := dt.getArg! 1
          if isArithPropSmall p && isArithPropSmall q then
            let hasMod := (dt.find? fun sub => sub.isConstOf ``HMod.hMod || sub.isConstOf ``Nat.mod).isSome
            orCands := orCands.push (!hasMod, d.toExpr, p, q)
      if orCands.isEmpty then return none
      -- Try non-mod `Or` hyps first, at most 2 total (keeping fail-fast latency tiny!)
      let ordered := orCands.filter (·.1) ++ orCands.filter (!·.1)
      let mut tried := 0
      for (_, hOr, p, q) in ordered do
        if tried ≥ 2 then break
        tried := tried + 1
        let left? ← withLocalDeclD `_hl p fun hl => do
          let only' := onlyHyps?.map (·.insert hl.fvarId!)
          let some (pfL, uL) ← proveMeta ty (min metaDepth 1) (orBudget - 1) only' (min subSplitBudget 1) | return none
          return some (← mkLambdaFVars #[hl] pfL, uL)
        if let some (lamL, uL) := left? then
          let right? ← withLocalDeclD `_hr q fun hr => do
            let only' := onlyHyps?.map (·.insert hr.fvarId!)
            let some (pfR, uR) ← proveMeta ty (min metaDepth 1) (orBudget - 1) only' (min subSplitBudget 1) | return none
            return some (← mkLambdaFVars #[hr] pfR, uR)
          if let some (lamR, uR) := right? then
            return some (mkApp6 (mkConst ``Or.elim) p q ty hOr lamL lamR, uL || uR)
      return none

/-- Collect bare `Nat`/`Int` non-let fvars appearing in an expression (up to 16). -/
private partial def collectScalarFVars (lctx : LocalContext) (e : Expr)
    (acc : Array FVarId) : Array FVarId :=
  if acc.size ≥ 16 then acc
  else match e with
  | .fvar fid =>
    if acc.contains fid then acc
    else match lctx.find? fid with
      | some ld =>
        if !ld.isImplementationDetail && !ld.isLet &&
           (ld.type.isConstOf ``Nat || ld.type.isConstOf ``Int) then
          acc.push fid
        else acc
      | none => acc
  | .app f a => collectScalarFVars lctx a (collectScalarFVars lctx f acc)
  | .mdata _ b => collectScalarFVars lctx b acc
  | _ => acc

/-- Match `omega`'s `Omega.Coeffs.ofList` variable-dependency behavior for bare `Nat`/`Int` fvars
appearing in local non-disjunctive `<`/`≤`/`>`/`≥` hypotheses, so `._proof_` aux lemmas keep
bound-variable dependencies under `∃`/`∀` binders (required by `kabstract`/`rw`). Never wraps
variables that appear as bare LHS/RHS of any `Eq` hypothesis (`x = e` / `e = x`), so downstream
`subst` / `obtain rfl` tactics are never blocked by spurious occurrences. -/
private def wrapUnusedScalarDeps (origTy pf : Expr) : MetaM Expr := do
  let lctx ← getLCtx
  let mut substTargets : Std.HashSet FVarId := {}
  for ld in lctx do
    if ld.isImplementationDetail || ld.isLet then continue
    let t := ld.type.consumeMData
    if t.isAppOfArity ``Eq 3 then
      let lhs := (t.getArg! 1).consumeMData
      let rhs := (t.getArg! 2).consumeMData
      if lhs.isFVar then substTargets := substTargets.insert lhs.fvarId!
      if rhs.isFVar then substTargets := substTargets.insert rhs.fvarId!
  let mut cand : Array FVarId := #[]
  for ld in lctx do
    if cand.size ≥ 16 then break
    if ld.isImplementationDetail || ld.isLet then continue
    let t := ld.type.consumeMData
    if t.hasExprMVar then continue
    let isScalarRel :=
      (t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4 ||
       t.isAppOfArity ``GT.gt 4 || t.isAppOfArity ``GE.ge 4) &&
      ((t.getArg! 0).isConstOf ``Nat || (t.getArg! 0).isConstOf ``Int)
    if isScalarRel then
      cand := collectScalarFVars lctx (t.getArg! 2) cand
      cand := collectScalarFVars lctx (t.getArg! 3) cand
  if cand.isEmpty then return pf
  let used := (collectFVars (collectFVars {} origTy) pf).fvarSet
  let mut res := pf
  for fid in cand do
    if !used.contains fid && !substTargets.contains fid then
      if let some ld := lctx.find? fid then
        let fn := if ld.type.isConstOf ``Nat then ``nat_keep_dep else ``int_keep_dep
        res := mkApp3 (mkConst fn) origTy (.fvar fid) res
  return res

/-- Count `Int` subtraction / cast nodes (capped) to detect huge `sep_run` credit goals where
`WordRAM`'s 20k-hb `trySide` intentionally leaves the goal for an explicit `exact *_credit` lemma. -/
private partial def countIntTermsCapped (e : Expr) (limit : Nat := 16) : Nat :=
  let rec go (e : Expr) (acc : Nat) : Nat :=
    if acc ≥ limit then limit
    else match e.consumeMData with
    | .app f a =>
      let inc := if e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``Int.sub 2 then 1 else 0
      go a (go f (acc + inc))
    | _ => acc
  go e 0

/-- Main entry point: attempt to close `g` with a direct core proof term.
All proofs are wrapped via `@id origTy (mkAuxTheorem origTy pf ...)` so:
1. enclosing tactics (`obtain`, `rw`, `split_ifs`, `exact`, `isDefEq`) see opaque `._proof_`
   terms matching `omega`/`wr_omega` and kernel checking stays parallel and tiny;
2. `unfold <def>; rw [...]` unfolds `<def>` in the explicit `origTy` argument of `id`, keeping
   nested proof arguments type-correct at `implicit` transparency;
3. `zetaDelta := usedLet` avoids unnecessarily expanding `let`-bound local variables (required by
   downstream `clear_value`).
Returns `true` iff `g` is completely closed; on `false`, restores `Meta.SavedState`. -/
def prove (g : MVarId) (onlyHyps? : Option (Std.HashSet FVarId) := none)
    (useCache : Bool := false) : MetaM Bool := do
  let s ← saveState
  let run : MetaM Bool := g.withContext do
    let origTy ← instantiateMVars (← g.getType)
    -- Refuse immediately if the goal still has unassigned metavariables!
    if origTy.hasExprMVar then return false
    -- Inside `WordRAM`'s `trySide` (`wordram.sepCascade = true`), defer huge multi-subtraction `Int`
    -- credit goals (≥ 14 subtractions) so `sep_run` does not unexpectedly close goals that `omega`
    -- intentionally leaves open for explicit `exact *_credit` lemmas (e.g. `lcCrossBanks_credit`).
    if useCache && (← getOptions).getBool `wordram.sepCascade false then
      let c := origTy.consumeMData
      let isIntRel :=
        (c.isAppOfArity ``LE.le 4 || c.isAppOfArity ``LT.lt 4 ||
         c.isAppOfArity ``GE.ge 4 || c.isAppOfArity ``GT.gt 4) &&
        (c.getArg! 0).consumeMData.isConstOf ``Int
      if isIntRel && countIntTermsCapped c 16 ≥ 14 then return false
    -- Ultra-fast 0-hyp / 1-hyp shortcut BEFORE `whnfR` (skipped for `onlyHyps?`).
    -- For `wr_omega` (`useCache := true`), an exact local fvar match closes directly like
    -- `WordRAM.evalOmegaPruned`, preserving `clear_value` on `let`-bound indices.
    let finishQuick (qpf : Expr) : MetaM Bool := do
      if qpf.hasExprMVar then return false
      let pfTy ← withReducibleAndInstances (inferType qpf)
      let okTy ← if pfTy == origTy then pure true
                 else withNewMCtxDepth (withReducibleAndInstances (isDefEq pfTy origTy))
      unless okTy do return false
      if useCache && qpf.isFVar && pfTy == origTy then
        g.assign qpf
        return true
      let qpf ← if !useCache && onlyHyps?.isNone then wrapUnusedScalarDeps origTy qpf else pure qpf
      let aux ←
        try
          mkAuxTheorem origTy qpf (zetaDelta := false) (cache := useCache)
        catch _ =>
          pure qpf
      g.assign (mkApp2 (mkConst ``id [Level.zero]) origTy aux)
      return true
    if onlyHyps?.isNone then
      if let some qpf ← tryQuickClose origTy then
        if ← finishQuick qpf then return true
    -- Avoid `whnfR` when `origTy` is already a recognized arithmetic head (prevents `whnfR` from
    -- zeta-expanding local `let`-bindings like `let j : Fin C.length := ...` inside `origTy`!).
    let ty ← if supportedGoalShape origTy then pure origTy else whnfR origTy
    if ty.hasExprMVar then return false
    if !supportedGoalShape ty then return false
    if onlyHyps?.isNone && ty != origTy then
      if let some qpf ← tryQuickClose ty then
        if ← finishQuick qpf then return true
    -- Respect enclosing heartbeat budget: never starve tight side-condition tactics (e.g. `runTac`'s
    -- 3k-heartbeat `(intros; simp (disch := sep_omega) [*])` or post-`simp [sep_len]` budgets), and
    -- give `proveMeta` enough headroom (`min (rem / 2) 12M`) to finish 200-hyp `_meets` contexts!
    let ctx ← readThe Core.Context
    let cur ← IO.getNumHeartbeats
    let used := cur - ctx.initHeartbeats
    let rem := if ctx.maxHeartbeats > used then ctx.maxHeartbeats - used else 0
    if ctx.maxHeartbeats > 0 && rem < 5_000_000 then return false
    let cap := if ctx.maxHeartbeats > 0 then min (rem / 2) 12_000_000 else 12_000_000
    Core.withCurrHeartbeats <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := cap }) do
        let some (pf, usedLet) ← proveMeta ty (onlyHyps? := onlyHyps?) | return false
        if pf.hasExprMVar then return false
        -- Verify type matches goal under reducible+instances transparency without assigning mvars!
        let pfTy ← withReducibleAndInstances (inferType pf)
        let exactTy := pfTy == origTy
        let okTy ← if exactTy then pure true
                   else withNewMCtxDepth (withReducibleAndInstances (isDefEq pfTy origTy))
        unless okTy do return false
        -- Abstract non-trivial proof into an opaque `._proof_` theorem wrapped in `@id origTy`.
        let pf ← if !useCache && onlyHyps?.isNone then wrapUnusedScalarDeps origTy pf else pure pf
        let pf := ShareCommon.shareCommon pf
        let aux ←
          try
            mkAuxTheorem origTy pf (zetaDelta := usedLet) (cache := useCache)
          catch _ =>
            try mkAuxTheorem origTy pf (zetaDelta := true) (cache := useCache) catch _ => pure pf
        g.assign (mkApp2 (mkConst ``id [Level.zero]) origTy aux)
        return true
  let ok ← tryCatchRuntimeEx (try run catch _ => pure false) (fun _ => pure false)
  if ok then
    return true
  else
    s.restore
    return false

end

end MinorDecomp.Wram.FastArithChain
