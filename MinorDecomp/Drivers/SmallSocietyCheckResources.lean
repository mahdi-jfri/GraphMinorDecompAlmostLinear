module

public import MinorDecomp.Drivers.SmallSocietyTaggedRendition
public import MinorDecomp.Drivers.SmallSocietyTaggedTransaction
import Mathlib.Tactic.GCongr

/-!
# Word and credit bounds for the society answer checker

The node, edge and society vertex counts are all bounded by the input graph size.
Use that size and the candidate length to give one checker budget.
-/

@[expose] public section

namespace MinorDecomp

/-- A size bound for each of the three counts used in the checker. -/
def checkerSizeSociety (N : ℕ) : Society :=
  ⟨⟨N, List.replicate N (0, 0)⟩, List.replicate N 0⟩

/-- A valid list has one society vertex per vertex at most. -/
theorem Society.sites_length_le_vertices {S : Society} (hS : S.IsValid) :
    S.sites.length ≤ S.graph.n := by
  rw [← List.toFinset_card_of_nodup hS.2.1, ← Finset.card_range S.graph.n]
  apply Finset.card_le_card
  intro v hv
  exact Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv))

/-- The credit budget of the test when it reads the two input arrays and the candidate. -/
def societyAnswerCheckCost (q : ℕ) (S : Society) (n : ℕ) : ℕ :=
  taggedRenditionCost S n (36 * q - 32) +
    (260 * q + 320 + decodedCrookedBudget n n q S.sites.length n) +
    (14 * (3 * n + 8) + 10) + 500

/-- A budget specified by the order, the graph size, and the candidate length. -/
def smallSocietyCheckTime (q N n : ℕ) : ℕ := societyAnswerCheckCost q (checkerSizeSociety N) n

/-- A uniform bound follows by increasing the graph, edge and society vertex sizes in the budget. -/
theorem societyAnswerCheckCost_le (q : ℕ) (S : Society) (n : ℕ) (hS : S.IsValid) :
    societyAnswerCheckCost q S n ≤ smallSocietyCheckTime q S.size n := by
  have hn : S.graph.n ≤ S.size := Nat.le_add_right _ _
  have hm : S.graph.edges.length ≤ S.size := Nat.le_add_left _ _
  have hs : S.sites.length ≤ S.size := (Society.sites_length_le_vertices hS).trans hn
  unfold smallSocietyCheckTime
  simp only [societyAnswerCheckCost, taggedRenditionCost, renditionArraysBudget, renditionArraysCost,
    mapCheckBudget, mapCheckSpace, renditionMapCheckCost, decodedRenditionCost, outerFaceCost,
    renditionOwnerCost, renditionCellsAndFacesCost, packedCellBudget, packedCellCost, renditionCellCost,
    cellDepthCost, cellDepthLimit, cellCheckSociety, depthTestCost, DepthTestData.limit, scanDepthRoundCost,
    decodedCrookedBudget, pathListRoundCost, segmentPairCost, checkerSizeSociety, Graph.m,
    List.length_replicate]
  gcongr
  wr_omega

/-- The candidate length can be replaced by the largest length under test. -/
theorem smallSocietyCheckTime_mono (q N : ℕ) {l n : ℕ} (h : l ≤ n) :
    smallSocietyCheckTime q N l ≤ smallSocietyCheckTime q N n := by
  have hR := renditionArraysBudget_mono (checkerSizeSociety N) (d := 36 * q - 32) h
  have hT := decodedCrookedBudget_le (k := q) (ns := (checkerSizeSociety N).sites.length) h h h
  unfold smallSocietyCheckTime societyAnswerCheckCost taggedRenditionCost
  wr_omega

/-- Fixed degree in the polynomial memory budget of the checker. -/
def smallSocietyCheckDegree : ℕ := 4

private theorem checker_scaled_bound {x : ℕ} (h : 4 ≤ x) : 100 * x ≤ x ^ 5 := by
  have hh : 4 ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left h _
  rw [show x ^ 5 = x ^ 4 * x from Nat.pow_succ _ _]
  exact Nat.mul_le_mul_right x (by wr_omega)

theorem checkerSpace_scaled {q N n : ℕ} (hq : 4 ≤ q) :
    100 * (q + (N + n) + 2) ≤ smallSocietySpace smallSocietyCheckDegree q (N + n) := by
  exact checker_scaled_bound (by wr_omega)

end MinorDecomp
