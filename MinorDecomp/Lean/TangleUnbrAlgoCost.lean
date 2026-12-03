module

public import MinorDecomp.Lean.TangleUnbrAlgoLinked

/-!
# Bounding the local-search costs in Korhonen's Lemma 11.2

The boundary test precedes the two linkedness tests. Thus their exponential
boundary factors only occur for boundary order less than `k`. We bound these
factors by functions of `k`, keeping the dependence on the candidate size linear.
-/

@[expose] public section

namespace MinorDecomp

/-- A boundary-independent bound for the two linkedness tests in Lemma 11.2. -/
def connChipSearchBound (a s k r p : ℕ) : ℕ :=
  300000 * kwMainBound a k s k r p +
    32000 * (k + 1) ^ 2 * 6 ^ k * (r + 1) ^ 2 * (a + 1) + 150

private lemma kwMainBound_mono_boundary {a β γ s k r p : ℕ} (h : β ≤ γ) :
    kwMainBound a β s k r p ≤ kwMainBound a γ s k r p := by
  unfold kwMainBound
  gcongr

/-- The cost of Lemma 11.2's linkedness tests is linear in the candidate size
once the preliminary boundary test has passed. -/
theorem connChipLinkedCost_le {x : ConnChipLinkedIn}
    (hboundary : x.S.toHGraph.lam x.A.toFinset ≤ x.k)
    (hr : ∀ e ∈ x.A, (x.S.toHGraph.inc e).card ≤ x.r) :
    connChipLinkedCost x ≤ connChipSearchBound x.A.length x.s x.k x.r x.p := by
  have hkw := (kwMainCost_le x.A.length (x.S.toHGraph.lam x.A.toFinset) x.s x.k x.r x.p).trans
    (Nat.mul_le_mul_left 300000 (kwMainBound_mono_boundary hboundary))
  have hwl := lsWlCost_le x.S.toHGraph x.A x.k
  have hbip := lsBipCost_le x.S.toHGraph x.A hr
  have hpow : 6 ^ x.S.toHGraph.lam x.A.toFinset ≤ 6 ^ x.k :=
    Nat.pow_le_pow_right (by wr_omega) hboundary
  have hproduct :
      4 * (x.S.toHGraph.lam x.A.toFinset + 1) * (x.S.toHGraph.lam x.A.toFinset + 1) *
        lsBipCost x.S.toHGraph x.A ≤
      4 * (x.k + 1) * (x.k + 1) *
        (8000 * 6 ^ x.k * ((x.r + 1) * (x.r + 1) * (x.A.length + 1))) := by
    apply Nat.mul_le_mul
    · gcongr
    · exact hbip.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8000 hpow))
  have hring : 4 * (x.k + 1) * (x.k + 1) *
      (8000 * 6 ^ x.k * ((x.r + 1) * (x.r + 1) * (x.A.length + 1))) =
      32000 * (x.k + 1) ^ 2 * 6 ^ x.k * (x.r + 1) ^ 2 * (x.A.length + 1) := by ring
  rw [hring] at hproduct
  unfold connChipLinkedCost connChipSearchBound
  exact Nat.add_le_add_right (Nat.add_le_add hkw (hwl.trans hproduct)) 150

end MinorDecomp
