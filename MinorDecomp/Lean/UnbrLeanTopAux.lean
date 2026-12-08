module

public import MinorDecomp.Lean.UnbrLeanLeaves
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Two small programs for Main Lemma 4.9

* `mlRootOut` writes the root bag `lpRoot n R` of the star decomposition of Lemma 15.12 from the
  marks of `R`, with its length first. The cost is `O(n)`.
* `mlCap` computes `(2s)^{k+2}`, but stops multiplying once the value reaches `n + 1`. So the test
  `(2s)^{k+2} ≤ n` of the proof of Main Lemma 4.9 needs no word larger than `2s(n + 1)`
  (`mlCapF_lt_iff`).
* `ml_join_block` joins the arrays of a work area back into one block.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The root bag -/

lemma lpRoot_succ (n : ℕ) (R : Finset ℕ) :
    lpRoot (n + 1) R = lpRoot n R ++ if n ∈ R then [n] else [] := by
  unfold lpRoot
  rw [List.range_succ, List.filter_append]
  by_cases h : n ∈ R <;> simp [h]

lemma length_lpRoot_le (n : ℕ) (R : Finset ℕ) : (lpRoot n R).length ≤ n := by
  have := List.length_filter_le (· ∈ R) (List.range n)
  simpa [lpRoot] using this

/-- Write the root bag at `ob`: its length, then its vertices in order. -/
wram_def mlRootOut (xm, n, ob) {
  c := 0
  for j in 0 .. n {
    if mem[xm + j] == 1 {
      mem[ob + 1 + c] := j
      c := c + 1
    }
  }
  mem[ob] := c
  return c
}

/-- The spec of `mlRootOut` on `(n, R, L)`: the output area has `L ≥ n + 1` cells. -/
def mlRootOutSpec (w : ℕ) : Spec (ℕ × Finset ℕ × ℕ) where
  pre := fun (n, R, L) args => ⨆ (xm : ℕ) (ob : ℕ),
    ⌜args = [xm, n, ob] ∧ n + 1 ≤ L ∧ ob + L < 2 ^ w ∧ n + 1 < 2 ^ w⌝ *
      Assn.list xm (wsMarks n R) * Assn.list ob (List.replicate L 0)
  post := fun (n, R, L) args r => ⨆ (xm : ℕ) (ob : ℕ),
    ⌜args = [xm, n, ob] ∧ r = (lpRoot n R).length⌝ *
      Assn.list xm (wsMarks n R) *
      Assn.list ob (encList (lpRoot n R) ++ List.replicate (L - ((lpRoot n R).length + 1)) 0)

theorem mlRootOut_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some mlRootOut) :
    Meets w p f ((mlRootOutSpec w).withCost fun x _ => 40 * x.1 + 40) := by
  sep_enter ⟨n, R, L⟩ with hL hob hn
  sep_step
  sep_apply (show Assn.list ob (List.replicate L 0) =
      Assn.list ob [0] * Assn.list (ob + 1) (lpRoot 0 R ++ List.replicate (L - 1) 0) by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by wr_omega⟩
    rw [List.replicate_succ, show (0 :: List.replicate L' 0) = [0] ++ List.replicate L' 0 from rfl,
      Assn.list_append]
    simp [lpRoot])
  sep_for fun j => ⟨[xm, n, ob, (lpRoot j R).length, j],
    True,
    30 * (n - j) + 10,
    [Assn.list xm (wsMarks n R), Assn.list ob [0],
      Assn.list (ob + 1) (lpRoot j R ++ List.replicate (L - 1 - (lpRoot j R).length) 0)]⟩
  · have hjl := length_lpRoot_le j R
    have hm : (wsMarks n R)[j]'(by rw [length_wsMarks]; wr_omega) = if j ∈ R then 1 else 0 := by
      simp [wsMarks]
    sep_step
    · rw [hm] at hcond
      have hjR : j ∈ R := by by_contra h; rw [ite_eq_right h] at hcond; wr_omega
      have hnext : lpRoot (j + 1) R = lpRoot j R ++ [j] := by
        rw [lpRoot_succ, ite_eq_left_of_eq_true _ _ (eq_true hjR)]
      sep_step
      sep_step
      rw [hnext, List.length_append, List.length_singleton, set_append_zeros _ _ _ (by wr_omega),
        Nat.sub_sub]
    · rw [hm] at hcond
      have hjR : j ∉ R := by intro h; rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hcond; wr_omega
      rw [lpRoot_succ, ite_eq_right hjR, List.append_nil]
      sep_run
  · have hjl := length_lpRoot_le n R
    sep_step
    sep_apply (show Assn.list ob ([0].set 0 (lpRoot n R).length) *
        Assn.list (ob + 1) (lpRoot n R ++ List.replicate (L - 1 - (lpRoot n R).length) 0) =
        Assn.list ob (encList (lpRoot n R) ++
          List.replicate (L - ((lpRoot n R).length + 1)) 0) by
      rw [show L - ((lpRoot n R).length + 1) = L - 1 - (lpRoot n R).length by wr_omega]
      exact (Assn.list_append ob [(lpRoot n R).length] _).symm)
    sep_step

/-! ## Joining a work area -/

/-- A list next to a block makes a longer block. -/
lemma ml_join_block {a b n₁ n₂ : ℕ} {l : List ℕ} (hb : b = a + n₁) (hl : l.length = n₁) :
    Assn.list a l * Assn.block b n₂ ≤ Assn.block a (n₁ + n₂) := by
  rw [Assn.block_add, ← hb]
  exact Assn.mul_le_mul_of_le (Assn.list_le_block hl) le_rfl

/-! ## The capped power -/

/-- `b^e`, but the multiplying stops once the value reaches `c`. -/
def mlCapF (c b : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => if mlCapF c b e < c then mlCapF c b e * b else mlCapF c b e

/-- Either the capped power is the power, or both have reached `c`. -/
lemma mlCapF_cases {c b : ℕ} (hb : 1 ≤ b) (e : ℕ) :
    mlCapF c b e = b ^ e ∨ (c ≤ mlCapF c b e ∧ c ≤ b ^ e) := by
  induction e with
  | zero => left; rfl
  | succ e ih =>
    have hpow : b ^ e ≤ b ^ (e + 1) := Nat.pow_le_pow_right hb (by wr_omega)
    rcases ih with h | ⟨h1, h2⟩
    · by_cases hc : mlCapF c b e < c
      · left; rw [mlCapF, ite_eq_left_of_eq_true _ _ (eq_true hc), h, pow_succ]
      · right; rw [mlCapF, ite_eq_right hc]; wr_omega
    · right
      rw [mlCapF, ite_eq_right (by wr_omega)]
      wr_omega

/-- The test of the capped power is the test of the power. -/
lemma mlCapF_lt_iff {c b : ℕ} (hb : 1 ≤ b) (e : ℕ) : mlCapF c b e < c ↔ b ^ e < c := by
  rcases mlCapF_cases (c := c) hb e with h | ⟨h1, h2⟩
  · rw [h]
  · wr_omega

/-- The capped power stays at most `c · b` (for `c, b ≥ 1`). -/
lemma mlCapF_le {c b : ℕ} (hc : 1 ≤ c) (hb : 1 ≤ b) (e : ℕ) : mlCapF c b e ≤ c * b := by
  induction e with
  | zero => exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by wr_omega) (by wr_omega))
  | succ e ih =>
    rw [mlCapF]
    split_ifs with h
    · exact Nat.mul_le_mul_right _ h.le
    · exact ih

/-- Compute `mlCapF c b e`. -/
wram_def mlCap (c, b, e) {
  q := 1
  for j in 0 .. e {
    if q < c {
      q := q * b
    }
  }
  return q
}

/-- The spec of `mlCap` on `(c, b, e)`. -/
def mlCapSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (c, b, e) args => ⌜args = [c, b, e] ∧ 1 ≤ c ∧ 1 ≤ b ∧ c * b < 2 ^ w⌝
  post := fun (c, b, e) args r => ⌜args = [c, b, e] ∧ r = mlCapF c b e⌝

theorem mlCap_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some mlCap) :
    Meets w p f ((mlCapSpec w).withCost fun x _ => 30 * x.2.2 + 30) := by
  sep_enter ⟨c, b, e⟩ with hc hb hw
  sep_step
  sep_for fun j => ⟨[c, b, e, mlCapF c b j, j], True, 15 * (e - j) + 10, []⟩
  · have hle := mlCapF_le hc hb j
    sep_step
    · have hmul : mlCapF c b j * b ≤ c * b := Nat.mul_le_mul_right _ hcond.le
      rw [show mlCapF c b (j + 1) = mlCapF c b j * b by
        rw [mlCapF, ite_eq_left_of_eq_true _ _ (eq_true hcond)]]
      sep_run
    · rw [show mlCapF c b (j + 1) = mlCapF c b j by rw [mlCapF, ite_eq_right (by wr_omega)]]
      sep_run
  · sep_step

end MinorDecomp
