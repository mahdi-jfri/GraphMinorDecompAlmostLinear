module

public import MinorDecomp.Wall.FlatTransAlgoEmptyForest
public import MinorDecomp.Wall.FlatTransAlgoSearchMarks
public import MinorDecomp.Wall.FlatTransAlgoGrowForest
public import MinorDecomp.Statement.Graph
import MinorDecomp.Wram.FastArithHook

/-!
# Data and word bounds for the repeated forest search

GSW Lemma 7.1 keeps the forest arrays and leaf-column history
between extension passes. This file gives that data a common index type
for the columns. It stores no correctness or running-time claims as fields.
It also derives the degree reader's word bound from a subcubic forest and
preserves vertex bounds when a path is added.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- Proof data naming the current forest and the arrays owned by its search loop. -/
structure FlatForestState (G : Graph) (cols : ℕ) where
  forest : FinSubgraph G.adj
  parents : List ℕ
  kids : List ℕ
  active : List ℕ
  columns : List ℕ
  barrier : List ℕ
  used : Finset (Fin cols)

/-- Search-mask input for a pass after clearing its two reusable endpoint masks. -/
def FlatForestState.searchData {G : Graph} {cols : ℕ} (s : FlatForestState G cols)
    (labels : List ℕ) : FlatSearchMarksData :=
  ⟨s.parents, s.kids, s.active, labels, s.columns,
    List.replicate G.n 0, List.replicate G.n 0, s.barrier⟩

/-- The state produced by the forest initializer and a cleared barrier workspace. -/
def flatInitialForestState (G : Graph) (cols : ℕ) : FlatForestState G cols :=
  ⟨flatEmptyForest G.adj, List.replicate G.n G.n, List.replicate G.n 0,
    List.replicate G.n 0, List.replicate cols 0, List.replicate G.n 0, ∅⟩

/-- Representation conditions for the owned arrays and recorded leaf columns.
The forest's acyclicity and structural degree conditions are separate hypotheses.
No cut or running-time conclusion is part of this representation. -/
def FlatForestState.Represents {G : Graph} {cols : ℕ} (s : FlatForestState G cols)
    (parts : Fin cols → Finset ℕ) : Prop :=
  s.parents.length = G.n ∧ s.kids.length = G.n ∧ s.active.length = G.n ∧
  s.columns.length = cols ∧ s.barrier.length = G.n ∧
  (∀ v < G.n, flatForestDegree G.n s.parents s.kids v = s.forest.deg v) ∧
  (∀ v < G.n, s.active.getD v 0 ≠ 0 ↔ v ∈ s.forest.verts) ∧
  (∀ v ∈ s.forest.verts, v < G.n) ∧
  (∀ j : Fin cols, s.columns.getD j.1 0 ≠ 0 ↔ ∃ i ∈ s.used, ¬ SeqIndep i j) ∧
  (s.used : Set (Fin cols)).Pairwise SeqIndep ∧
  (∀ v ∈ s.forest.leaves, ∃ i ∈ s.used, v ∈ parts i) ∧
  (∀ i ∈ s.used, ∃ v ∈ s.forest.leaves, v ∈ parts i)

/-- The initialized arrays satisfy every representation condition simultaneously. -/
theorem flatInitialForestState_represents (G : Graph) (cols : ℕ)
    (parts : Fin cols → Finset ℕ) : (flatInitialForestState G cols).Represents parts := by
  refine ⟨List.length_replicate, List.length_replicate, List.length_replicate,
    List.length_replicate, List.length_replicate, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v hv => flatInitForest_degree_agrees G.adj hv
  · exact fun v _ => flatInitForest_active_agrees G.adj G.n v
  · intro v hv
    exact (Finset.notMem_empty v hv).elim
  · exact fun j => flatInitForest_history j
  · intro i hi
    exact (Finset.notMem_empty i hi).elim
  · exact (flatInitForest_leaf_coverage G.adj parts).1
  · exact (flatInitForest_leaf_coverage G.adj parts).2

/-- Replacing only the reusable barrier preserves representation when its
length is unchanged. -/
theorem flatForestState_represents_with_barrier {G : Graph} {cols : ℕ}
    (s : FlatForestState G cols) (parts : Fin cols → Finset ℕ) (hrep : s.Represents parts)
    (barrier : List ℕ) (hlen : barrier.length = G.n) :
    ({s with barrier := barrier} : FlatForestState G cols).Represents parts := by
  rcases hrep with ⟨hp, hk, ha, hc, _, hd, hactive, hb, hh, hi, hcover, hwitness⟩
  exact ⟨hp, hk, ha, hc, hlen, hd, hactive, hb, hh, hi, hcover, hwitness⟩

/-- Agreement with a subcubic forest gives the fixed word bound needed by every
degree-reader call, including vertices outside the active forest. -/
theorem flatForestDegree_fit_of_agrees {G : SimpleGraph ℕ} (F : FinSubgraph G)
    {n w : ℕ} (parents kids : List ℕ)
    (hdegree : ∀ v ∈ F.verts, F.deg v ≤ 3)
    (hagrees : ∀ v < n, flatForestDegree n parents kids v = F.deg v)
    (hw : 3 < 2 ^ w) : ∀ v < n, flatForestDegree n parents kids v < 2 ^ w := by
  intro v hv
  rw [hagrees v hv]
  by_cases hvF : v ∈ F.verts
  · exact lt_of_le_of_lt (hdegree v hvF) hw
  · rw [F.deg_eq_zero_of_not_mem hvF]
    wr_omega

/-- Adding a bounded path to a bounded forest preserves its native vertex bound. -/
theorem flatGrowForestPath_bounded {G : SimpleGraph ℕ} {a b n : ℕ}
    (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts)
    (hF : ∀ v ∈ F.verts, v < n) (hpath : ∀ v ∈ p.support, v < n) :
    ∀ v ∈ (flatGrowForestPath p F ha).verts, v < n := by
  intro v hv
  rw [flatGrowForestPath_verts] at hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact hF v hv
  · exact hpath v (List.mem_toFinset.mp hv)

end

end MinorDecomp.Wall
