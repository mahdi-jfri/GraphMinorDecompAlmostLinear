module

public import MinorDecomp.Lean.TangleUnbrAlgoRunCandidate

/-!
# The cost of testing one candidate in Lemma 11.4

Copying the candidate and setting up its fixed-width work area adds only linear
copy cost and constant call overhead to Lemma 11.2. Thus the candidate call keeps
the paper's parameter dependence, including the case `s=k=1`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The fixed-width candidate call has the cost of Lemma 11.2 up to a constant. -/
theorem connChipRunCandidateCost_le {x : ConnChipCandidateIn}
    (hAE : ∀ e ∈ x.A, e ∈ x.S.toHGraph.edges) (hrk : x.S.toHGraph.rank ≤ x.r)
    (hs : 1 ≤ x.s) (hk : 1 ≤ x.k) :
    connChipRunCandidateCost x ≤
      2002000 * (x.A.length + 1) * x.s ^ (14 * (x.k + x.r)) := by
  have hcost := connChipTestAllCost_le
    (x := connChipWorkIn x.L x.S x.A x.s x.k x.r x.T x.W) hAE hrk hs hk rfl
  change connChipTestAllCost (connChipWorkIn x.L x.S x.A x.s x.k x.r x.T x.W) ≤
    2000100 * (x.A.length + 1) * x.s ^ (14 * (x.k + x.r)) at hcost
  have hunit : x.A.length + 1 ≤ (x.A.length + 1) * x.s ^ (14 * (x.k + x.r)) :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by wr_omega))
  unfold connChipRunCandidateCost
  wr_nlinarith only [hcost, hunit]

end MinorDecomp
