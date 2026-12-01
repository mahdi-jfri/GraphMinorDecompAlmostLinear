module

public import MinorDecomp.Lean.ConnChip
public import MinorDecomp.Lean.TangleUnbrAlgoSkipDefs
public import MinorDecomp.Lean.SBDReplaceHelpers

/-!
# The stored queue invariant of Korhonen's Lemma 11.4

The paper's queue meets every connchip in every current internal torso. A
stale prefix can be removed because none of its pairs can witness such a
connchip. A tested current pair can be removed when the seed search rejects
all connchips through that edge. An empty covered queue gives the stopping
condition of Lemma 11.1.
-/

@[expose] public section

namespace MinorDecomp

/-- The queue invariant in the proof of Lemma 11.4: each connchip of each
current internal torso contains an edge queued together with that torso. -/
def SBDState.ConnChipQueueCovered (S : SBDState) (s k : ℕ) (Q : List (ℕ × ℕ)) : Prop :=
  ∀ t, t < S.nodeNext → S.nActive.getD t 0 = 1 → S.nIsLeaf.getD t 0 = 0 →
    ∀ C, (S.torsoHGraph t).IsConnChip s k C → ∃ e ∈ C, (t,e) ∈ Q

end MinorDecomp
