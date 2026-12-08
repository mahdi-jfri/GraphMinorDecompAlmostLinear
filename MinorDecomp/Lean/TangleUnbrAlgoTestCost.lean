module

public import MinorDecomp.Lean.TangleUnbrAlgoMainTest
public import MinorDecomp.Lean.TangleUnbrAlgoCost
import MinorDecomp.Wram.FastArithHook

/-!
# The cost of Korhonen's Lemma 11.2

The geometric tests take linear incidence work. The boundary test ensures that
the two searches have exponential factors depending only on `s`, `k`, and the
rank bound `r`. Combining the bounds gives `(s+2)^{O(k+r)} (|C|+1)`, and the
paper's `s^{O(k+r)}` form when `s ≥ 2`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp

/-- An explicit parameter bound for the complete connchip test. -/
theorem connChipTestCost_le {x : ConnChipTestIn}
    (hAE : ∀ e ∈ x.A, e ∈ x.S.toHGraph.edges) (hrk : x.S.toHGraph.rank ≤ x.r)
    (hs : 1 ≤ x.s) (hp : x.p = 3) :
    connChipTestCost x ≤
      2000000 * (x.A.length + 1) * (x.s + 2) ^ (4 * x.k + 3 * x.r + 3) := by
  have hsearch := connChipSearchBound_le_power x.A.length x.s x.k x.r hs
  have hwork := edgeSetWork_le_rank x.S.toHGraph x.A hAE
  have hwork' : edgeSetWork x.S.toHGraph x.A ≤ x.A.length * (x.r + 1) + 1 :=
    hwork.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hrk 1)) 1)
  have hr : x.r + 1 ≤ (x.s + 2) ^ x.r :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by wr_omega) _)
  have hexp : (x.s + 2) ^ x.r ≤ (x.s + 2) ^ (4 * x.k + 3 * x.r + 3) :=
    Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hprod := Nat.mul_le_mul_left x.A.length (hr.trans hexp)
  have hpow : 1 ≤ (x.s + 2) ^ (4 * x.k + 3 * x.r + 3) := Nat.one_le_pow _ _ (by wr_omega)
  have hunit : 1 ≤ (x.A.length + 1) * (x.s + 2) ^ (4 * x.k + 3 * x.r + 3) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold connChipTestCost
  rw [hp]
  wr_nlinarith only [hsearch, hwork', hprod, hpow, hunit]

/-- For `s ≥ 2`, the complete test has the `s^{O(k+r)} (|C|+1)` cost of Lemma 11.2. -/
theorem connChipTestCost_le_paper {x : ConnChipTestIn}
    (hAE : ∀ e ∈ x.A, e ∈ x.S.toHGraph.edges) (hrk : x.S.toHGraph.rank ≤ x.r)
    (hs : 2 ≤ x.s) (hk : 1 ≤ x.k) (hp : x.p = 3) :
    connChipTestCost x ≤ 2000000 * (x.A.length + 1) * x.s ^ (14 * (x.k + x.r)) := by
  apply (connChipTestCost_le hAE hrk (by wr_omega) hp).trans
  apply Nat.mul_le_mul_left
  calc (x.s + 2) ^ (4 * x.k + 3 * x.r + 3)
      ≤ (x.s ^ 2) ^ (4 * x.k + 3 * x.r + 3) :=
        Nat.pow_le_pow_left (by wr_nlinarith only [hs]) _
    _ = x.s ^ (2 * (4 * x.k + 3 * x.r + 3)) := (pow_mul _ _ _).symm
    _ ≤ x.s ^ (14 * (x.k + x.r)) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)

end MinorDecomp
