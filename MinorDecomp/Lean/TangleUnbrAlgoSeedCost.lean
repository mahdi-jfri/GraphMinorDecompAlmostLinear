module

public import MinorDecomp.Lean.TangleUnbrAlgoSeedDefs
import MinorDecomp.Lean.TangleUnbrAlgoScanCost
import MinorDecomp.Wram.FastArithHook

/-!
# The cost of the seed-edge search in Lemma 11.4

The singleton-seed call of Lemma 7.3 and the complete candidate scan have one
common `s^{O(k+r)}` bound. The constants below are independent of the graph
and the input parameters. The estimate here is for `s ≥ 2`.
-/

public section

namespace MinorDecomp

open HGraph

private theorem seed_enum_bound (s kB r : ℕ) :
    lcChipBound 1 0 s kB r 3 ≤ 6 * (s + 2) ^ (2 * (kB + 1) + 3 * r + 2) := by
  let b := s + 2
  have hb : 2 ≤ b := by dsimp [b]; wr_omega
  have hr : r + 1 ≤ b ^ r :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hb _)
  have hk : kB + 1 ≤ b ^ (kB + 1) :=
    (Nat.le_succ _).trans ((Nat.succ_le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_left hb _))
  have hsmall : 2 * (r + 1) ≤ 2 * b ^ (2 * (kB + 1) + 3 * r + 2) :=
    Nat.mul_le_mul_left _ (hr.trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)))
  have hbig : 4 * b ^ (kB + 1 + r + 2) * (r + 1) ^ 2 * (kB + 1) ≤
      4 * b ^ (2 * (kB + 1) + 3 * r + 2) := by
    calc _ ≤ 4 * b ^ (kB + 1 + r + 2) * (b ^ r) ^ 2 * b ^ (kB + 1) := by gcongr
         _ = _ := by
           rw [show 2 * (kB + 1) + 3 * r + 2 =
             (kB + 1 + r + 2) + (r + r) + (kB + 1) by wr_omega]
           simp only [pow_add, pow_two]
           ring
  unfold lcChipBound
  simp only [Nat.reduceAdd, Nat.sub_zero, Nat.one_add]
  change 2 * (r + 1) + 4 * b ^ (kB + 1 + r + 2) * (r + 1) ^ 2 * (kB + 1) ≤
    6 * b ^ (2 * (kB + 1) + 3 * r + 2)
  wr_omega

/-- Claim 2 of Lemma 11.4: one current seed edge can be tested, including
all enumeration and scan calls, in at most `19000000 s^(18(k+r))` steps for
`s ≥ 2`, where `k = kB+1`. -/
theorem connChipSeedCost_le_power {x : ConnChipSeedIn}
    (hI : x.enum.I = [x.seed]) (hX : x.enum.X = []) (hp : x.enum.p = 3)
    (hs : 2 ≤ x.enum.s) :
    connChipSeedCost x ≤ 19000000 * x.enum.s ^ (18 * (x.enum.kB + 1 + x.enum.r)) := by
  have hbase : x.enum.s + 2 ≤ x.enum.s ^ 2 := by wr_nlinarith only [hs]
  have henum := seed_enum_bound x.enum.s x.enum.kB x.enum.r
  have hexp : (x.enum.s + 2) ^ (2 * (x.enum.kB + 1) + 3 * x.enum.r + 2) ≤
      x.enum.s ^ (18 * (x.enum.kB + 1 + x.enum.r)) := by
    calc _ ≤ (x.enum.s ^ 2) ^ (2 * (x.enum.kB + 1) + 3 * x.enum.r + 2) :=
           Nat.pow_le_pow_left hbase _
         _ = x.enum.s ^ (2 * (2 * (x.enum.kB + 1) + 3 * x.enum.r + 2)) := by rw [pow_mul]
         _ ≤ _ := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have henum' := henum.trans (Nat.mul_le_mul_left 6 hexp)
  have hscan := connChipScanBudget_le_power x.enum.s (x.enum.kB + 1) x.enum.r hs (by wr_omega)
  have hunit : 1 ≤ x.enum.s ^ (18 * (x.enum.kB + 1 + x.enum.r)) := one_le_pow₀ (by wr_omega)
  unfold connChipSeedCost
  rw [hI, hX, hp]
  simp only [List.length_cons, List.length_nil, Nat.zero_add]
  wr_omega

/-- At the only unit-base input needed by Main Lemma 4.5, the torso rank
bound is at most two. The same seed program therefore has a constant cost. -/
theorem connChipSeedCost_le_unit {x : ConnChipSeedIn}
    (hI : x.enum.I = [x.seed]) (hX : x.enum.X = []) (hp : x.enum.p = 3)
    (hs : x.enum.s = 1) (hk : x.enum.kB = 0) (hr : x.enum.r ≤ 2) :
    connChipSeedCost x ≤ 1000000000 := by
  have hr1 : x.enum.r + 1 ≤ 3 := by wr_omega
  have hr2 : 2 ^ x.enum.r ≤ 4 := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ (2 : ℕ) by decide) hr
  have hr3 : 3 ^ (1 + x.enum.r + 2) ≤ 243 := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ (3 : ℕ) by decide)
      (show 1 + x.enum.r + 2 ≤ 5 by wr_omega)
  have he : lcChipBound 1 0 1 0 x.enum.r 3 ≤ 8754 := by
    unfold lcChipBound
    norm_num only [Nat.reduceAdd, Nat.sub_zero, Nat.mul_one]
    calc 2 * (x.enum.r + 1) + 4 * 3 ^ (1 + x.enum.r + 2) * (x.enum.r + 1) ^ 2 ≤
          2 * 3 + 4 * 243 * 3 ^ 2 := by gcongr
         _ = 8754 := by decide
  have hc : chipTreeMaxNodes 2 1 ≤ 18 := by decide
  unfold connChipSeedCost
  rw [hI, hX, hp, hs, hk]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, one_pow, Nat.mul_one]
  calc _ ≤ 30000 * 8754 + 2003000 * (18 * (3 * 4 + 1) + 1) + 1000 := by gcongr
       _ ≤ 1000000000 := by decide

/-- For the torso rank bound `r ≤ 2k` used in Main Lemma 4.5, one seed-edge
search costs at most `1000000000 s^(54k)` for every `s ≥ k ≥ 1`, including
`s=k=1`. The unit-base estimate uses `r ≤ 2`. -/
theorem connChipSeedCost_le_torso {x : ConnChipSeedIn}
    (hI : x.enum.I = [x.seed]) (hX : x.enum.X = []) (hp : x.enum.p = 3)
    (hks : x.enum.kB + 1 ≤ x.enum.s) (hr : x.enum.r ≤ 2 * (x.enum.kB + 1)) :
    connChipSeedCost x ≤ 1000000000 * x.enum.s ^ (54 * (x.enum.kB + 1)) := by
  by_cases hs : x.enum.s = 1
  · have hk : x.enum.kB = 0 := by wr_omega
    have hcost := connChipSeedCost_le_unit hI hX hp hs hk (by wr_omega)
    simpa only [hs, one_pow, Nat.mul_one] using hcost
  · have hs2 : 2 ≤ x.enum.s := by wr_omega
    have hcost := connChipSeedCost_le_power hI hX hp hs2
    have hpow : x.enum.s ^ (18 * (x.enum.kB + 1 + x.enum.r)) ≤
        x.enum.s ^ (54 * (x.enum.kB + 1)) :=
      Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    exact hcost.trans (Nat.mul_le_mul (by decide) hpow)

end MinorDecomp
