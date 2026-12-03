module

public import MinorDecomp.Lean.TangleUnbrAlgoPairQueue

/-!
# The queue budget in Korhonen's Lemma 11.4

A chipping step leaves its front pair in the queue and appends at most `T+2`
pairs: at most `T+1` for the new torso and one for the old torso's new edge.
A step without chipping removes a pair. Charging `T+3` for every remaining
possible chip gives a decreasing budget for both kinds of steps. This accounts
for removals as well as chipping steps in the running-time argument.
-/

@[expose] public section

namespace MinorDecomp

/-- Remaining queue entries plus credits for all future insertions and splits. -/
def connChipQueueBudget (queued remaining T : ℕ) : ℕ := queued + (T + 3) * remaining

/-- Discarding a front pair strictly decreases the queue budget. -/
theorem connChipQueueBudget_pop {queued remaining T : ℕ} (hq : 0 < queued) :
    connChipQueueBudget (queued - 1) remaining T < connChipQueueBudget queued remaining T := by
  unfold connChipQueueBudget
  wr_omega

/-- A chip increases the queue length by at most `T+2` but spends one split,
so the queue budget strictly decreases. -/
theorem connChipQueueBudget_split {queued queued' remaining T : ℕ}
    (hr : 0 < remaining) (hq : queued' ≤ queued + T + 2) :
    connChipQueueBudget queued' (remaining - 1) T < connChipQueueBudget queued remaining T := by
  have heq : (T + 3) * remaining = (T + 3) * (remaining - 1) + (T + 3) := by
    calc (T + 3) * remaining = (T + 3) * ((remaining - 1) + 1) := by congr 1; wr_omega
      _ = (T + 3) * (remaining - 1) + (T + 3) := by rw [Nat.mul_add, Nat.mul_one]
  unfold connChipQueueBudget
  wr_omega

/-- The initial budget is linear in the edge count when the number of future
splits is bounded by that count, as in Lemma 11.4. -/
theorem connChipQueueBudget_initial {m remaining T : ℕ} (hr : remaining ≤ m) :
    connChipQueueBudget m remaining T ≤ (T + 4) * m := by
  have h := Nat.mul_le_mul_left (T + 3) hr
  unfold connChipQueueBudget
  have heq : (T + 4) * m = m + (T + 3) * m := by ring
  wr_omega

end MinorDecomp
