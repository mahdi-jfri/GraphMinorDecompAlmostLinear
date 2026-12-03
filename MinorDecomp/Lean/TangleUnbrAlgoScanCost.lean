module

public import MinorDecomp.Lean.TangleUnbrAlgoScanEnum

/-!
# The parameter bound for one candidate scan in Lemma 11.4

For `s ≥ 2`, the number of candidates and their maximum size are powers of
`s+2`. Replacing `s+2` by `s²` puts the complete scan cost in the paper's
`s^{O(k+r)}` form, with an explicit exponent and constant.
-/

public section

namespace MinorDecomp

open HGraph

/-- The maximum encoded-input budget for a seed-edge scan has the paper's
parameter shape, with one explicit constant and exponent for `s ≥ 2`. -/
theorem connChipScanBudget_le_power (s k r : ℕ) (hs : 2 ≤ s) (hk : 1 ≤ k) :
    2003000 * s ^ (14 * (k + r)) *
      (chipTreeMaxNodes (s + 1) k * (3 * (s + 1) ^ r + 1) + 1) ≤
      18027000 * s ^ (18 * (k + r)) := by
  let b := s + 2
  have hb : 1 ≤ b := by dsimp [b]; wr_omega
  have hcount : chipTreeMaxNodes (s + 1) k ≤ 2 * b ^ (k + 1) :=
    chipTreeMaxNodes_le_pow _ _
  have hr : 1 ≤ b ^ r := one_le_pow₀ hb
  have ht : (3 * (s + 1) ^ r) + 1 ≤ 4 * b ^ r := by
    have hpow : (s + 1) ^ r ≤ b ^ r := Nat.pow_le_pow_left (by dsimp [b]; wr_omega) _
    wr_omega
  have hprod : chipTreeMaxNodes (s + 1) k * ((3 * (s + 1) ^ r) + 1) ≤
      8 * b ^ (k + r + 1) := by
    calc _ ≤ (2 * b ^ (k + 1)) * (4 * b ^ r) := Nat.mul_le_mul hcount ht
         _ = _ := by rw [show k + r + 1 = (k + 1) + r by wr_omega, pow_add]; ring
  have hunit : 1 ≤ b ^ (k + r + 1) := one_le_pow₀ hb
  have hsum : chipTreeMaxNodes (s + 1) k * ((3 * (s + 1) ^ r) + 1) + 1 ≤
      9 * b ^ (k + r + 1) := by wr_omega
  have hbase : b ≤ s ^ 2 := by dsimp [b]; wr_nlinarith only [hs]
  have hp : b ^ (k + r + 1) ≤ s ^ (2 * (k + r + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hbase _
  calc 2003000 * s ^ (14 * (k + r)) *
          (chipTreeMaxNodes (s + 1) k * (3 * (s + 1) ^ r + 1) + 1) ≤ 2003000 * s ^ (14 * (k + r)) *
          (9 * b ^ (k + r + 1)) :=
        Nat.mul_le_mul_left _ hsum
       _ ≤ 2003000 * s ^ (14 * (k + r)) *
          (9 * s ^ (2 * (k + r + 1))) := by gcongr
       _ = 18027000 * s ^ (14 * (k + r) + 2 * (k + r + 1)) := by
          rw [pow_add]; ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))


end MinorDecomp
