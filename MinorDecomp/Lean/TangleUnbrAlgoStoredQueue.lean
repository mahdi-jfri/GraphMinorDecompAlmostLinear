module

public import MinorDecomp.Lean.TangleUnbrAlgoFrontCurrent
public import MinorDecomp.Lean.ConnChip
public import MinorDecomp.Lean.SBDReplaceHelpers
public import MinorDecomp.Lean.TangleUnbrAlgoPairQueue
import MinorDecomp.Wram.FastArithHook

/-!
# Skip-flag, stored-queue, and queue-cost definitions for Lemma 11.4
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp
/-! ## SkipDefs -/

/-- A current queue pair in Claim 2 of Korhonen's Lemma 11.4: its node is
active and internal, and its edge belongs to that node's current torso. -/
def SBDState.IsCurrentPair (S : SBDState) (pair : ℕ × ℕ) : Prop :=
  pair.1 < S.nodeNext ∧ S.nActive.getD pair.1 0 = 1 ∧
    S.nIsLeaf.getD pair.1 0 = 0 ∧ pair.2 ∈ S.torsoEdgeSet pair.1

/-! ## StoredQueue -/

/-- The queue invariant in the proof of Lemma 11.4: each connchip of each
current internal torso contains an edge queued together with that torso. -/
def SBDState.ConnChipQueueCovered (S : SBDState) (s k : ℕ) (Q : List (ℕ × ℕ)) : Prop :=
  ∀ t, t < S.nodeNext → S.nActive.getD t 0 = 1 → S.nIsLeaf.getD t 0 = 0 →
    ∀ C, (S.torsoHGraph t).IsConnChip s k C → ∃ e ∈ C, (t,e) ∈ Q

/-! ## QueueCost -/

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
