module

public import MinorDecomp.Lean.TangleUnbrAlgoRunCandidate
public import MinorDecomp.Lean.ConnChip
public import MinorDecomp.Lean.LocalChip
import MinorDecomp.Wram.FastArithHook

/-!
# Candidate definitions and cost bounds for Lemma 11.4
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp
/-! ## CandidateCost -/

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

/-! ## Candidates -/

/-- A connchip through `e` is one of the sets requested from Lemma 7.3 in Claim 2
of Lemma 11.4. Its sole internal component is the whole connchip. -/
theorem HGraph.IsConnChip.lcCond {G : HGraph ℕ ℕ} {s k : ℕ} {C : Finset ℕ}
    (hC : G.IsConnChip s k C) {e : ℕ} (he : e ∈ C) :
    LcCond G s (k - 1) {e} ∅ C := by
  obtain ⟨hsub, hlam, _, _, hverts, hconnected, _⟩ := hC
  refine ⟨Finset.singleton_subset_iff.mpr he, hsub, hverts, Finset.empty_subset _,
    by wr_omega, ?_⟩
  intro D hD
  have hCD : C = D := hD.2.2 C (Finset.Subset.refl _) hD.1 hconnected
  rw [← hCD]
  exact ⟨e, Finset.mem_inter.mpr ⟨he, Finset.mem_singleton_self e⟩⟩

/-- If every candidate returned by Lemma 7.3 is rejected by Lemma 11.2, there is
no connchip containing the seed edge. This is the safe-removal step of Claim 2. -/
theorem LcOutOk.no_connChip_through {G : HGraph ℕ ℕ} {s k T e : ℕ} {As : List (List ℕ)}
    (hout : LcOutOk G s (k - 1) T [e] [] As)
    (hno : ∀ A ∈ As, ¬ G.IsConnChip s k A.toFinset) :
    ∀ C, e ∈ C → ¬ G.IsConnChip s k C := by
  intro C he hC
  have hcond : LcCond G s (k - 1) [e].toFinset [].toFinset C := by
    simpa using hC.lcCond he
  obtain ⟨A, hA, hAC⟩ := hout.complete C hcond
  apply hno A hA
  rw [hAC]
  exact hC

end MinorDecomp
