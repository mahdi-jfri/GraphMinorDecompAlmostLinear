module

public import MinorDecomp.Lean.TangleUnbrAlgoFrontCurrent

/-!
# Discarding stale front entries in Lemma 11.4

Claim 2 discards pairs whose node or torso edge no longer exists. This loop
keeps doing so until the queue is empty or has a current front pair. Its
specification records the discarded prefix and proves that every pair in that
prefix was stale in the unchanged decomposition.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- A current queue pair in Claim 2 of Korhonen's Lemma 11.4: its node is
active and internal, and its edge belongs to that node's current torso. -/
def SBDState.IsCurrentPair (S : SBDState) (pair : ℕ × ℕ) : Prop :=
  pair.1 < S.nodeNext ∧ S.nActive.getD pair.1 0 = 1 ∧
    S.nIsLeaf.getD pair.1 0 = 0 ∧ pair.2 ∈ S.torsoEdgeSet pair.1

end MinorDecomp
