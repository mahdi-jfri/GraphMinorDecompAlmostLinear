module

public import MinorDecomp.Lean.LocalKWLLoop
import MinorDecomp.Wram.FastArithHook

/-!
# The cost of Korhonen's Lemma 7.4

Lemma 7.4 takes `|A| p s^{O(k + rank(G))} 2^{O(λ(A))}` steps. This
file shows that the cost bound of one guess (`kwGuessCost`) is at most a constant times the
polynomial `kwPoly`, of degree one in `λ(A) + 1`, `|A| + 1`, `p + 1` and `k + 1`
(`kwGuessCost_le`). With the `3^{λ(A)}` guesses, the cost of the whole program is at most a
constant times `kwMainBound = 3^β (β + 1)(|A| + 1)(p + 1)(s + 2)^{k + r + 3}(r + 1)^2 (k + 1)`
with `β = λ(A)` (`kwMainCost_le`). For `s ≥ 2`, `p ≥ 1` and `A ≠ ∅` this is
`|A| p s^{O(k + r)} 2^{O(λ(A))}`, as `(β + 1) 3^β ≤ 6^β`, `s + 2 ≤ s^2`, `(r + 1)^2 ≤ s^{2r}`,
`k + 1 ≤ s^k`, `p + 1 ≤ 2p` and `|A| + 1 ≤ 2|A|`.
-/

public section

namespace MinorDecomp

/-- The polynomial part of the cost of one guess, for `s = s1 + 1`. -/
def kwPoly (a β s1 k r p : ℕ) : ℕ :=
  (β + 1) * (a + 1) * (p + 1) * (s1 + 2) ^ (k + r + 3) * (r + 1) ^ 2 * (k + 1)

private lemma le_of_eq_mul_pos {X M E : ℕ} (h : M = X * E) (hE : 0 < E) : X ≤ M :=
  h ▸ Nat.le_mul_of_pos_right X hE

/-- `c x + d ≤ e y` when `x ≤ y`, `1 ≤ y` and `c + d = e`. -/
private lemma kw_lin {x y : ℕ} (h : x ≤ y) (hy : 1 ≤ y) {c d e : ℕ} (he : c + d = e) :
    c * x + d ≤ e * y := by
  rw [← he, Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left c h) (Nat.le_mul_of_pos_right d hy)

/-- **The cost of one guess** is at most a constant times `kwPoly`. -/
theorem kwGuessCost_le (a β s1 k r p : ℕ) :
    kwGuessCost a β s1 k r p (p * (s1 + 1) ^ r) ≤ 200000 * kwPoly a β s1 k r p := by
  have hSr : (s1 + 1) ^ r ≤ (s1 + 2) ^ r := Nat.pow_le_pow_left (Nat.le_succ _) r
  have hTP : p * (s1 + 1) ^ r + 1 ≤ (p + 1) * (s1 + 2) ^ r := by
    have h1 := Nat.mul_le_mul_left p hSr
    have h2 : 1 ≤ (s1 + 2) ^ r := Nat.one_le_pow _ _ (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul]; wr_omega
  have hPk : (p + 1) * (s1 + 2) ^ (k + r + 2) = (p + 1) * (s1 + 2) ^ r * (s1 + 2) ^ (k + 2) := by
    rw [show k + r + 2 = r + (k + 2) by wr_omega, pow_add (s1 + 2) r (k + 2)]; ac_rfl
  have hpP : p + 1 ≤ (p + 1) * (s1 + 2) ^ r := Nat.le_mul_of_pos_right _ (by positivity)
  have hG1 : (s1 + 2) ^ (k + 1) ≤ (s1 + 2) ^ (k + 3) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hG2 : (s1 + 2) ^ (k + 2) ≤ (s1 + 2) ^ (k + 3) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hG3 : s1 + 2 ≤ (s1 + 2) ^ (k + 3) := Nat.le_self_pow (by wr_omega) _
  have hM : kwPoly a β s1 k r p =
      (β + 1) * (a + 1) * ((p + 1) * (s1 + 2) ^ r) * (s1 + 2) ^ (k + 3) * (r + 1) ^ 2 *
        (k + 1) := by
    rw [kwPoly, show k + r + 3 = r + (k + 3) by wr_omega, pow_add (s1 + 2) r (k + 3)]; ac_rfl
  rw [hM]
  generalize p * (s1 + 1) ^ r = T at hTP ⊢
  generalize (p + 1) * (s1 + 2) ^ r = P at hTP hPk hpP ⊢
  generalize (s1 + 2) ^ (k + 3) = G at hG1 hG2 hG3 ⊢
  generalize hR : (r + 1) ^ 2 = R
  have hR1 : r + 1 ≤ R := by rw [← hR]; exact Nat.le_self_pow (by wr_omega) _
  have hR0 : 0 < R := by wr_omega
  obtain ⟨M, hM⟩ : ∃ M, M = (β + 1) * (a + 1) * P * G * R * (k + 1) := ⟨_, rfl⟩
  rw [← hM]
  have hP1 : 1 ≤ P := by wr_omega
  have hP0 : 0 < P := hP1
  have hG0 : 0 < G := by wr_omega
  have hA1 : a + T + 1 ≤ (a + 1) * P := by
    have := Nat.le_mul_of_pos_right a hP1
    rw [Nat.add_mul, Nat.one_mul]; wr_omega
  -- the products, each at most `M`
  have hN1 : (β + 1) * ((a + 1) * P) ≤ M :=
    le_of_eq_mul_pos (E := G * R * (k + 1)) (by rw [hM]; ac_rfl)
      (Nat.mul_pos (Nat.mul_pos hG0 hR0) (Nat.succ_pos _))
  have hN2 : P * R * (s1 + 2) ≤ M :=
    le_trans (Nat.mul_le_mul_left _ hG3)
      (le_of_eq_mul_pos (E := (β + 1) * (a + 1) * (k + 1)) (by rw [hM]; ac_rfl) (by positivity))
  have hN3 : P * R ≤ M := le_trans (Nat.le_mul_of_pos_right _ (by wr_omega)) hN2
  have hN4 : P * (s1 + 2) ^ (k + 2) * R * ((β + 1) * (k + 1)) ≤ M :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hG2)))
      (le_of_eq_mul_pos (E := a + 1) (by rw [hM]; ac_rfl) (by positivity))
  have hN5 : (s1 + 2) ^ (k + 1) * ((a + 1) * P * R) ≤ M :=
    le_trans (Nat.mul_le_mul_right _ hG1)
      (le_of_eq_mul_pos (E := (β + 1) * (k + 1)) (by rw [hM]; ac_rfl) (by positivity))
  have hAP : (a + 1) * P ≤ M := le_trans (Nat.le_mul_of_pos_left _ (by wr_omega)) hN1
  have hbM : β + 1 ≤ M :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) hP0)) hN1
  have hsM : s1 + 2 ≤ M := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hP0 hR0)) hN2
  have hT1 : T + 1 ≤ M := le_trans (by wr_omega) (hA1.trans hAP)
  have hpM : p + 1 ≤ M := le_trans hpP (le_trans (Nat.le_mul_of_pos_right _ hR0) hN3)
  -- the terms of the cost
  have hF1 : β * (90 * (a + T + 1) + 150) ≤ 240 * M :=
    calc β * (90 * (a + T + 1) + 150) ≤ (β + 1) * (240 * ((a + 1) * P)) :=
          Nat.mul_le_mul (Nat.le_succ β) (kw_lin hA1 (by wr_omega) (by norm_num))
      _ = 240 * ((β + 1) * ((a + 1) * P)) := by ac_rfl
      _ ≤ 240 * M := Nat.mul_le_mul_left _ hN1
  have hF2 : (T + 1) * (r + 1) ≤ M :=
    le_trans (Nat.mul_le_mul (by wr_omega) hR1) hN3
  have hF3 : r * (2 * ((T + 1) * (60 * r + 120)) + 40 * (s1 + 1) + 150) ≤ 430 * M := by
    have h1 : (T + 1) * (60 * r + 120) ≤ P * (120 * (r + 1)) :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    have h2 : 2 * ((T + 1) * (60 * r + 120)) + 40 * (s1 + 1) + 150 ≤
        430 * (P * (r + 1) * (s1 + 2)) := by
      have e : P * (120 * (r + 1)) = 120 * (P * (r + 1)) := by ac_rfl
      have h3 : P * (r + 1) ≤ P * (r + 1) * (s1 + 2) := Nat.le_mul_of_pos_right _ (by wr_omega)
      have h4 : s1 + 2 ≤ P * (r + 1) * (s1 + 2) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos hP0 (Nat.succ_pos _))
      wr_omega
    calc r * (2 * ((T + 1) * (60 * r + 120)) + 40 * (s1 + 1) + 150)
        ≤ (r + 1) * (430 * (P * (r + 1) * (s1 + 2))) := Nat.mul_le_mul (Nat.le_succ r) h2
      _ = 430 * (P * ((r + 1) * (r + 1)) * (s1 + 2)) := by ac_rfl
      _ ≤ 430 * M := by
          refine Nat.mul_le_mul_left _ (le_trans ?_ hN2)
          rw [← hR, pow_two]
  have hF4 : P * (s1 + 2) ^ (k + 2) * R * (β + k) ≤ M := by
    have h1 : β + k ≤ (β + 1) * (k + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; wr_omega
    exact le_trans (Nat.mul_le_mul_left _ h1) hN4
  have hF5 : (s1 + 2) ^ (k + 1) * (500 * ((a + T + 1) * (r + 1)) + 1200) ≤ 1700 * M := by
    have h1 : (a + T + 1) * (r + 1) ≤ (a + 1) * P * R := Nat.mul_le_mul hA1 hR1
    have h2 : 1 ≤ (a + 1) * P * R := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hP0) hR0
    calc (s1 + 2) ^ (k + 1) * (500 * ((a + T + 1) * (r + 1)) + 1200)
        ≤ (s1 + 2) ^ (k + 1) * (1700 * ((a + 1) * P * R)) :=
          Nat.mul_le_mul_left _ (kw_lin h1 h2 (by norm_num))
      _ = 1700 * ((s1 + 2) ^ (k + 1) * ((a + 1) * P * R)) := by ac_rfl
      _ ≤ 1700 * M := Nat.mul_le_mul_left _ hN5
  have hRun : kwRunCost a β s1 k r p T ≤ 63600 * M := by
    unfold kwRunCost kwChipTerm kwScanTerm kwOneBound
    rw [hPk, hR]
    wr_omega
  have hVi : lcViolBound T s1 r p ≤ 2000 * M := by
    unfold lcViolBound
    wr_omega
  have e1 : 22 * (a + 2 * T + 1) ≤ 44 * M := by wr_omega
  have e2 : 80 * β ≤ 80 * M := by wr_omega
  have key := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add hF1 e1) e2) hVi) hRun) (le_refl 300)
  unfold kwGuessCost
  refine key.trans ?_
  wr_omega

/-- The cost of `kwMain` (`LocalKWL.lean`), for `|A| = a` and `β = λ(A)`. The program uses
`s1 = s - 1` and `T = p s^r`, which is `p (s1 + 1)^r` for `s ≥ 1`. -/
@[expose] def kwMainCost (a β s k r p : ℕ) : ℕ :=
  220 * (a * (r + 1) + 1) + 44 * a + 20 * r +
    kwLoopCost a β (s - 1) k r p (p * (s - 1 + 1) ^ r) + 400

/-- The bound of Lemma 7.4: `3^β (β + 1)(|A| + 1)(p + 1)(s + 2)^{k + r + 3}(r + 1)^2 (k + 1)`. -/
@[expose] def kwMainBound (a β s k r p : ℕ) : ℕ :=
  3 ^ β * ((β + 1) * (a + 1) * (p + 1) * (s + 2) ^ (k + r + 3) * (r + 1) ^ 2 * (k + 1))

/-- **The cost of Lemma 7.4** is at most a constant times `kwMainBound`. -/
theorem kwMainCost_le (a β s k r p : ℕ) :
    kwMainCost a β s k r p ≤ 300000 * kwMainBound a β s k r p := by
  obtain ⟨M, hM⟩ : ∃ M,
      M = (β + 1) * (a + 1) * (p + 1) * (s + 2) ^ (k + r + 3) * (r + 1) ^ 2 * (k + 1) :=
    ⟨_, rfl⟩
  have h : kwGuessCost a β (s - 1) k r p (p * (s - 1 + 1) ^ r) ≤ 200000 * M := by
    refine (kwGuessCost_le a β (s - 1) k r p).trans (Nat.mul_le_mul_left _ ?_)
    rw [hM, kwPoly]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
    exact Nat.pow_le_pow_left (by wr_omega) _
  unfold kwMainCost kwMainBound kwLoopCost
  rw [← hM]
  generalize kwGuessCost a β (s - 1) k r p (p * (s - 1 + 1) ^ r) = g at h ⊢
  have h3 : 0 < 3 ^ β := by positivity
  have har : a * (r + 1) + 1 ≤ (a + 1) * (r + 1) ^ 2 :=
    calc a * (r + 1) + 1 ≤ (a + 1) * (r + 1) := by rw [Nat.add_mul, Nat.one_mul]; wr_omega
      _ ≤ (a + 1) * (r + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by wr_omega) _)
  have hA : (a + 1) * (r + 1) ^ 2 ≤ M := le_of_eq_mul_pos
    (E := (β + 1) * (p + 1) * (s + 2) ^ (k + r + 3) * (k + 1)) (by rw [hM]; ac_rfl)
    (by positivity)
  have haM : a + 1 ≤ M := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hA
  have hrM : r + 1 ≤ M :=
    le_trans (Nat.le_self_pow (by wr_omega) _) (le_trans (Nat.le_mul_of_pos_left _ (by wr_omega)) hA)
  have hbM : β + 1 ≤ M := le_of_eq_mul_pos
    (E := (a + 1) * (p + 1) * (s + 2) ^ (k + r + 3) * (r + 1) ^ 2 * (k + 1)) (by rw [hM]; ac_rfl)
    (by positivity)
  have hloop : 3 ^ β * (g + 30 * β + 80) ≤ 200110 * (3 ^ β * M) :=
    calc 3 ^ β * (g + 30 * β + 80) ≤ 3 ^ β * (200110 * M) := Nat.mul_le_mul_left _ (by wr_omega)
      _ = 200110 * (3 ^ β * M) := by ac_rfl
  have h3M : M ≤ 3 ^ β * M := Nat.le_mul_of_pos_left _ h3
  wr_omega

end MinorDecomp
