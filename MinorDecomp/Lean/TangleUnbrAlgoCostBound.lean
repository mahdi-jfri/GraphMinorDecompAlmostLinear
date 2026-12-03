module

public import MinorDecomp.Lean.TangleUnbrAlgoCost

/-!
# The parameter dependence in Korhonen's Lemma 11.2

The bound for the two searches is linear in the number of candidate hyperedges.
Its remaining factors are bounded by `(s + 2)^{O(k+r)}`, with `r` a rank bound.
For `s ≥ 2`, replacing `s + 2` by `s²` gives the stated `s^{O(k+r)}` form.
-/

@[expose] public section

namespace MinorDecomp

private lemma succ_le_base_pow (b t : ℕ) (hb : 2 ≤ b) : t + 1 ≤ b ^ t :=
  (Nat.succ_le_of_lt (Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_left hb _)

/-- The local-search part of Lemma 11.2 is bounded by an explicit power of `s+2`
times the candidate size. The coefficient is independent of all parameters. -/
theorem connChipSearchBound_le_power (a s k r : ℕ) (hs : 1 ≤ s) :
    connChipSearchBound a s k r 3 ≤
      1232150 * (a + 1) * (s + 2) ^ (4 * k + 3 * r + 3) := by
  let b := s + 2
  have hb : 3 ≤ b := by dsimp [b]; wr_omega
  have hk := succ_le_base_pow b k (by wr_omega)
  have hr := succ_le_base_pow b r (by wr_omega)
  have h3 : 3 ^ k ≤ b ^ k := Nat.pow_le_pow_left hb _
  have h6 : 6 ^ k ≤ b ^ (k + k) := by
    have hh : 6 ≤ b * b := by wr_nlinarith only [hb]
    calc 6 ^ k ≤ (b * b) ^ k := Nat.pow_le_pow_left hh _
      _ = b ^ (k + k) := by rw [mul_pow, pow_add]
  have hkw : kwMainBound a k s k r 3 ≤
      4 * (a + 1) * b ^ (4 * k + 3 * r + 3) := by
    unfold kwMainBound
    have hm : 3 ^ k * ((k + 1) * (a + 1) * (3 + 1) * (s + 2) ^ (k + r + 3) *
        (r + 1) ^ 2 * (k + 1)) ≤
        b ^ k * (b ^ k * (a + 1) * 4 * b ^ (k + r + 3) * (b ^ r) ^ 2 * b ^ k) := by
      dsimp only [b]
      gcongr
    refine hm.trans_eq ?_
    rw [show 4 * k + 3 * r + 3 = k + k + (k + r + 3) + r + r + k by wr_omega]
    simp only [pow_add, pow_two]
    ring
  have hls : (k + 1) ^ 2 * 6 ^ k * (r + 1) ^ 2 ≤ b ^ (4 * k + 3 * r + 3) := by
    calc (k + 1) ^ 2 * 6 ^ k * (r + 1) ^ 2
        ≤ (b ^ k) ^ 2 * b ^ (k + k) * (b ^ r) ^ 2 := by gcongr
      _ = b ^ (k + k + (k + k) + r + r) := by simp only [pow_add, pow_two]; ring
      _ ≤ b ^ (4 * k + 3 * r + 3) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hunit : 1 ≤ (a + 1) * b ^ (4 * k + 3 * r + 3) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hterm := Nat.mul_le_mul_right (a + 1) (Nat.mul_le_mul_left 32000 hls)
  have hkwterm := Nat.mul_le_mul_left 300000 hkw
  unfold connChipSearchBound
  have heq : 32000 * (k + 1) ^ 2 * 6 ^ k * (r + 1) ^ 2 * (a + 1) =
      32000 * ((k + 1) ^ 2 * 6 ^ k * (r + 1) ^ 2) * (a + 1) := by ring
  rw [heq]
  change _ ≤ 1232150 * (a + 1) * b ^ (4 * k + 3 * r + 3)
  wr_nlinarith only [hunit, hterm, hkwterm]

end MinorDecomp
