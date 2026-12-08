module

public import MinorDecomp.Lean.LeanEntry
public import MinorDecomp.Drivers.ForcingBound
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The threshold tester of `LeanContract`

A caller of `LeanContract` runs the entry only when the input size `N` is at least the
threshold `θ(h)`. Then the budget `(C(h) + C') (N + 1)` is at most `(N + 2)²`, so it fits a fixed
polynomial in `N`. The threshold must be tested on the Word RAM without overflow.

The coefficient `C(h) = leanC c h` holds the rate `2^{c (h + 1)³}`, so it is hard to evaluate
in a word. We take a threshold that is a plain power of two, `θ(h) = 2^{F(h)}` with
`F(h) = c (h + 1)³ + 5h + 30`, which is at least `C(h) + C'` (`leanC_add_le_theta`). The tester
`leanFits` computes `F(h)` and runs the capped power `forcingMulPow` on `1 · 2^{F(h)}` with the cap
`N`. The capped power stops as soon as the product would pass `N`, so every value fits in a word.
The test takes `O(F(h))` steps, which depends on `h` only.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp

/-! ## The threshold and its bounds -/

/-- The exponent `F(h) = c (h + 1)³ + 5h + 30` of the threshold. -/
def leanF (cR h : ℕ) : ℕ := cR * ((h + 1) * (h + 1) * (h + 1)) + 5 * h + 30

/-- The threshold `θ(h) = 2^{F(h)}`. -/
def leanTheta (cR h : ℕ) : ℕ := 2 ^ leanF cR h

/-- The exponent of the space of the tester. -/
def leanDFits (cR : ℕ) : ℕ := cR + 10

/-- The number of steps of the tester. -/
def leanFitsCost (cR h : ℕ) : ℕ := 50 * leanF cR h + 200

/-- **The threshold is at least `C(h) + C'`.** Each factor of `C(h)` is at most a power of two:
`h ≤ 2^h`, `128 ≤ 2^7`, `100000 ≤ 2^{17}` and `h + 2^E ≤ 2^{h + E + 1}`, where
`E = c (h + 1)³`. -/
theorem leanC_add_le_theta (cR h : ℕ) : leanC cR h + leanCE ≤ leanTheta cR h := by
  unfold leanC leanCE leanTheta leanF leanRT
  obtain ⟨E, hE⟩ : ∃ E, E = cR * ((h + 1) * (h + 1) * (h + 1)) := ⟨_, rfl⟩
  rw [← hE]
  have hh : h < 2 ^ h := Nat.lt_two_pow_self
  have hEE : E < 2 ^ E := Nat.lt_two_pow_self
  have a1 : h * h * h ≤ 2 ^ h * 2 ^ h * 2 ^ h := Nat.mul_le_mul (Nat.mul_le_mul hh.le hh.le) hh.le
  have a2 : h + 2 ^ E ≤ 2 ^ (h + E + 1) := by
    have b1 : 2 ^ h ≤ 2 ^ (h + E) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    have b2 : 2 ^ E ≤ 2 ^ (h + E) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    rw [pow_succ]
    wr_omega
  have hP : 128 * (h * h * h) * (100000 * h * (h + 2 ^ E)) ≤ 2 ^ (E + 5 * h + 25) := by
    calc 128 * (h * h * h) * (100000 * h * (h + 2 ^ E))
        ≤ 2 ^ 7 * (2 ^ h * 2 ^ h * 2 ^ h) * (2 ^ 17 * 2 ^ h * 2 ^ (h + E + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) a1)
            (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hh.le) a2)
      _ = 2 ^ (E + 5 * h + 25) := by ring
  have q1 : 2 ^ (E + 5 * h + 30) = 2 ^ (E + 5 * h + 25) * 32 := by
    rw [show E + 5 * h + 30 = (E + 5 * h + 25) + 5 by ring, pow_add]
    norm_num
  have q2 : 2 ^ (E + 5) = 2 ^ E * 32 := by rw [pow_add]; norm_num
  have q3 : 2 ^ (E + 5) ≤ 2 ^ (E + 5 * h + 25) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have q4 : 2 ^ h ≤ 2 ^ (E + 5 * h + 25) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have q5 : 2 ^ 13 ≤ 2 ^ (E + 5 * h + 25) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have q6 : (2 : ℕ) ^ 13 = 8192 := by norm_num
  wr_omega

/-- The exponent, the input size and the constant `2` are less than the space of the tester.
With `X = h + N + 2 ≥ 2`, the exponent is at most `X^{c + 3} + 35 X`, which is at most
`X^{c + 11}`. -/
theorem leanF_add_lt_fits (cR h N : ℕ) : leanF cR h + N + 2 ≤ fitsSpace (leanDFits cR) h N := by
  unfold leanF leanDFits fitsSpace
  obtain ⟨X, hX⟩ : ∃ X, X = h + N + 2 := ⟨_, rfl⟩
  rw [← hX]
  have hX2 : 2 ≤ X := by wr_omega
  have hh : h + 1 ≤ X := by wr_omega
  have h3 : (h + 1) * (h + 1) * (h + 1) ≤ X ^ 3 := by
    calc (h + 1) * (h + 1) * (h + 1) ≤ X * X * X := Nat.mul_le_mul (Nat.mul_le_mul hh hh) hh
      _ = X ^ 3 := by ring
  have hc : cR ≤ X ^ cR := le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hX2 _)
  have hA : cR * ((h + 1) * (h + 1) * (h + 1)) ≤ X ^ (cR + 10) := by
    calc cR * ((h + 1) * (h + 1) * (h + 1)) ≤ X ^ cR * X ^ 3 := Nat.mul_le_mul hc h3
      _ = X ^ (cR + 3) := by rw [pow_add]
      _ ≤ X ^ (cR + 10) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have h64 : 64 ≤ X ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ X ^ 6 := Nat.pow_le_pow_left hX2 6
  have hB : 64 * X ≤ X ^ (cR + 10) := by
    calc 64 * X ≤ X ^ 6 * X := Nat.mul_le_mul_right _ h64
      _ = X ^ 7 := by ring
      _ ≤ X ^ (cR + 10) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hC : X ^ (cR + 10 + 1) = X ^ (cR + 10) * X := pow_succ _ _
  have hD : 2 * X ^ (cR + 10) ≤ X ^ (cR + 10) * X := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hX2
  wr_omega

/-- Polynomial upper bound on `leanFitsCost`: for all `h` and `N`,
`leanFitsCost cR h ≤ fitsSpace (leanDFits cR + 8) h N`. -/
theorem leanFitsCost_le_fitsSpace (cR h N : ℕ) :
    leanFitsCost cR h ≤ fitsSpace (leanDFits cR + 8) h N := by
  have hf := leanF_add_lt_fits cR h N
  have hS1 : 1 ≤ fitsSpace (leanDFits cR) h N := one_le_fitsSpace _ h N
  have hcost : leanFitsCost cR h ≤ 256 * fitsSpace (leanDFits cR) h N := by
    unfold leanFitsCost; wr_omega
  have h256 : 256 ≤ (h + N + 2) ^ 8 :=
    (by decide : 256 ≤ 2 ^ 8).trans (Nat.pow_le_pow_left (by wr_omega) 8)
  calc leanFitsCost cR h
      ≤ 256 * fitsSpace (leanDFits cR) h N := hcost
    _ ≤ (h + N + 2) ^ 8 * (h + N + 2) ^ (leanDFits cR + 1) := Nat.mul_le_mul_right _ h256
    _ = (h + N + 2) ^ (leanDFits cR + 8 + 1) := by
        rw [← Nat.pow_add]; congr 1; wr_omega

/-! ## The tester -/

/-- **The threshold tester of `LeanContract`.** It computes `F(h)` and writes `1` at `hp` when
`2^{F(h)} ≤ N`, and `0` otherwise. -/
wram_def leanFits (mulPowP : ℕ) (cR : ℕ) (h, N, hp) {
  h1 := h + 1
  e := h1 * h1
  e := e * h1
  e := cR * e
  t := 5 * h
  e := e + t
  e := e + 30
  if N < 1 {
    mem[hp] := 0
    return hp + 1
  } else {
    v := mulPowP(1, 2, e, N)
    if v {
      mem[hp] := 1
      return hp + 1
    } else {
      mem[hp] := 0
      return hp + 1
    }
  }
}

set_option maxHeartbeats 1000000 in
/-- **The tester meets `thresholdFitsSpec`** with the threshold `leanTheta c`, the exponent
`leanDFits c` and `leanFitsCost c h` steps. -/
theorem leanFits_meets {w : ℕ} {p : Program} {f mulPowP cR : ℕ}
    (hprog : p.procs[f]? = some (leanFits mulPowP cR)) (hc : 1 ≤ cR)
    (hpow : Meets w p mulPowP ((forcingMulPowSpec w).withCost fun x _ => 50 * x.2.2.1 + 25)) :
    Meets w p f (thresholdFitsSpec w (leanTheta cR) (leanDFits cR)
      (fun h _ => leanFitsCost cR h)) := by
  sep_enter ⟨h, N, r⟩ with hspace
  have hfit := leanF_add_lt_fits cR h N
  obtain ⟨S, hS⟩ : ∃ S, S = fitsSpace (leanDFits cR) h N := ⟨_, rfl⟩
  rw [← hS] at hspace hfit ⊢
  obtain ⟨F, hF⟩ : ∃ F, F = leanF cR h := ⟨_, rfl⟩
  rw [← hF] at hfit
  have hF' : F = cR * ((h + 1) * (h + 1) * (h + 1)) + 5 * h + 30 := hF
  have hH1 : h + 1 ≤ (h + 1) * (h + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hH2 : (h + 1) * (h + 1) ≤ (h + 1) * (h + 1) * (h + 1) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hH3 : (h + 1) * (h + 1) * (h + 1) ≤ cR * ((h + 1) * (h + 1) * (h + 1)) :=
    Nat.le_mul_of_pos_left _ hc
  have hcR : cR ≤ cR * ((h + 1) * (h + 1) * (h + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
  have hfree : S + r = 1 + (r + (S - 1)) := by wr_omega
  rw [hfree]
  sep_apply Assn.free_add' hp 1 (r + (S - 1))
  sep_apply Assn.free_add' (hp + 1) r (S - 1)
  sep_apply (show Assn.free hp 1 = (hp ↦ 0) by simp [Assn.free, Assn.list])
  rw [show leanFitsCost cR h = 50 * F + 200 by rw [hF]; rfl]
  iterate 7 sep_step
  sep_step
  · sep_step
    sep_step
    have hθ : ¬ leanTheta cR h ≤ N := by
      have := Nat.two_pow_pos (leanF cR h)
      unfold leanTheta
      wr_omega
    rw [ite_eq_right hθ]
    simp only [Nat.sub_self, Assn.block_zero, mul_one]
    sep_entail
  · subst he_2 he_1 he
    rw [← hF']
    sep_step from ((1, 2, F, N) : ℕ × ℕ × ℕ × ℕ) with hv
    have hpos := Nat.two_pow_pos F
    sep_step
    · have hθ : leanTheta cR h ≤ N := by
        by_contra hθ
        have hn : ¬ 1 * 2 ^ F ≤ N := by rw [one_mul, hF]; exact hθ
        rw [ite_eq_right hn] at hv
        wr_omega
      sep_step
      sep_step
      rw [ite_eq_left hθ]
      simp only [Nat.sub_self, Assn.block_zero, mul_one]
      sep_entail
    · have hθ : ¬ leanTheta cR h ≤ N := by
        intro hθ
        have hy : 1 * 2 ^ F ≤ N := by rw [one_mul, hF]; exact hθ
        rw [ite_eq_left hy] at hv
        wr_omega
      sep_step
      sep_step
      rw [ite_eq_right hθ]
      simp only [Nat.sub_self, Assn.block_zero, mul_one]
      sep_entail
  all_goals (subst_vars; wr_omega)

end MinorDecomp
