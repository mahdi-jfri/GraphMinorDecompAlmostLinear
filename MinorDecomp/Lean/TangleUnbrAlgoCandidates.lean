module

public import MinorDecomp.Lean.ConnChip
public import MinorDecomp.Lean.LocalChip

/-!
# Candidates through a queued edge in Korhonen's Lemma 11.4

Claim 2 of Lemma 11.4 (arXiv:2411.02658v1, Section 11) calls Lemma 7.3 with
a singleton seed and empty boundary seed. Every connchip through that edge is
among the outputs. Thus rejecting every enumerated set permits removal of that
queue entry. The number of output words is bounded by the enumeration count
times the maximum candidate size.
-/

@[expose] public section

namespace MinorDecomp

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
