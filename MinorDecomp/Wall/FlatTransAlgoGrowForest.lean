module

public import MinorDecomp.Wall.FlatTransAlgoAddLeaf
import MinorDecomp.Wram.FastArithHook

/-!
# Growing a forest along a simple path

The parent-link recording program follows an extension path away from its
attachment in the old forest. This file gives the corresponding graph
construction and proves that a simple path meeting the old forest only at
its first vertex preserves acyclicity. Each step uses the proved operation
of adding one new leaf. This is the path-extension step in GSW
Lemma 7.1.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- Add the edges of a directed walk in order, starting at an existing vertex.
For the forest extension, the walk will be simple and otherwise disjoint
from the old forest. -/
def flatGrowForestPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts) : FinSubgraph G :=
  match p with
  | .nil => F
  | .cons hadj rest => flatGrowForestPath rest
      (flatAddForestLeaf F _ _ ha hadj) (flatAddForestLeaf_child_mem F _ _ ha hadj)

/-- The grown forest contains exactly the old vertices and the walk vertices. -/
theorem flatGrowForestPath_verts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts) :
    (flatGrowForestPath p F ha).verts = F.verts ∪ p.support.toFinset := by
  induction p generalizing F with
  | nil =>
    simp only [flatGrowForestPath, SimpleGraph.Walk.support_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.union_insert, Finset.union_empty]
    exact (Finset.insert_eq_of_mem ha).symm
  | @cons a c b hadj rest ih =>
    rw [flatGrowForestPath, ih]
    ext v
    simp only [flatAddForestLeaf, SimpleGraph.Walk.support_cons, List.toFinset_cons,
      Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((rfl | hv) | hv)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr rest.start_mem_support))
      · exact Or.inl hv
      · exact Or.inr (Or.inr hv)
    · rintro (hv | rfl | hv)
      · exact Or.inl (Or.inr hv)
      · exact Or.inl (Or.inr ha)
      · exact Or.inr hv

/-- After the first edge of a simple extension, its remaining path meets the
new forest only at its new starting vertex. -/
theorem flatGrowForestPath_cons_fresh {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a c b : V} (hadj : G.Adj a c) (rest : G.Walk c b)
    (F : FinSubgraph G) (ha : a ∈ F.verts)
    (hp : (SimpleGraph.Walk.cons hadj rest).IsPath)
    (hmeet : ∀ v ∈ (SimpleGraph.Walk.cons hadj rest).support, v ∈ F.verts → v = a) :
    c ∉ F.verts ∧ (∀ v ∈ rest.support,
      v ∈ (flatAddForestLeaf F a c ha hadj).verts → v = c) := by
  have hnot : a ∉ rest.support := (List.nodup_cons.mp hp.support_nodup).1
  constructor
  · intro hc
    have heq := hmeet c (List.mem_cons_of_mem _ rest.start_mem_support) hc
    exact hnot (heq ▸ rest.start_mem_support)
  · intro v hv hvF
    rcases Finset.mem_insert.mp hvF with heq | hvF
    · exact heq
    · have heq := hmeet v (List.mem_cons_of_mem _ hv) hvF
      exact (hnot (heq ▸ hv)).elim

/-- A simple path meeting the old forest only at its start adds no cycle. -/
theorem flatGrowForestPath_acyclic {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts)
    (hp : p.IsPath) (hmeet : ∀ v ∈ p.support, v ∈ F.verts → v = a)
    (hforest : F.adj.IsAcyclic) : (flatGrowForestPath p F ha).adj.IsAcyclic := by
  induction p generalizing F with
  | nil => exact hforest
  | @cons a c b hadj rest ih =>
    have hnot : a ∉ rest.support := (List.nodup_cons.mp hp.support_nodup).1
    have hc : c ∉ F.verts := by
      intro hc
      have heq := hmeet c (List.mem_cons_of_mem _ rest.start_mem_support) hc
      exact hnot (heq ▸ rest.start_mem_support)
    have hmeet' : ∀ v ∈ rest.support,
        v ∈ (flatAddForestLeaf F a c ha hadj).verts → v = c := by
      intro v hv hvF
      rcases Finset.mem_insert.mp hvF with heq | hvF
      · exact heq
      · have heq := hmeet v (List.mem_cons_of_mem _ hv) hvF
        exact (hnot (heq ▸ hv)).elim
    exact ih _ _ hp.of_cons hmeet' (flatAddForestLeaf_acyclic F ha hc hadj hforest)

/-- Along a nonempty simple extension path, each intermediate new leaf is
replaced by the next one. Only the final vertex remains a new leaf. -/
theorem flatGrowForestPath_leaves {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts)
    (hp : p.IsPath) (hmeet : ∀ v ∈ p.support, v ∈ F.verts → v = a)
    (hdegree : 1 ≤ F.deg a) (hpos : 0 < p.length) :
    (flatGrowForestPath p F ha).leaves = insert b (F.leaves.erase a) := by
  induction p generalizing F with
  | nil => simp only [SimpleGraph.Walk.length_nil] at hpos; omega
  | @cons a c b hadj rest ih =>
    have hnot : a ∉ rest.support := (List.nodup_cons.mp hp.support_nodup).1
    have hc : c ∉ F.verts := by
      intro hc
      have heq := hmeet c (List.mem_cons_of_mem _ rest.start_mem_support) hc
      exact hnot (heq ▸ rest.start_mem_support)
    have hmeet' : ∀ v ∈ rest.support,
        v ∈ (flatAddForestLeaf F a c ha hadj).verts → v = c := by
      intro v hv hvF
      rcases Finset.mem_insert.mp hvF with heq | hvF
      · exact heq
      · have heq := hmeet v (List.mem_cons_of_mem _ hv) hvF
        exact (hnot (heq ▸ hv)).elim
    cases rest with
    | nil => exact flatAddForestLeaf_leaves F ha hc hadj hdegree
    | @cons c d b hnext rest =>
      rw [flatGrowForestPath, ih _ _ hp.of_cons hmeet'
        (by rw [flatAddForestLeaf_child_degree F ha hc hadj]) (by simp)]
      rw [flatAddForestLeaf_leaves F ha hc hadj hdegree]
      have hcL : c ∉ F.leaves.erase a := by
        intro h
        exact hc (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1
      rw [Finset.erase_insert hcL]

/-- The last vertex of a nonempty simple extension path is outside the old forest. -/
theorem flatGrowForestPath_last_not_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (F : FinSubgraph G)
    (hp : p.IsPath) (hmeet : ∀ v ∈ p.support, v ∈ F.verts → v = a)
    (hpos : 0 < p.length) : b ∉ F.verts := by
  intro hb
  have heq := hmeet b p.end_mem_support hb
  cases p with
  | nil => simp only [SimpleGraph.Walk.length_nil] at hpos; omega
  | cons hadj rest =>
    have hnot := (List.nodup_cons.mp hp.support_nodup).1
    exact hnot (heq ▸ rest.end_mem_support)

/-- Attaching a nonempty simple path at a degree-two vertex increases the
number of leaves by exactly one. -/
theorem flatGrowForestPath_leaf_count {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts)
    (hp : p.IsPath) (hmeet : ∀ v ∈ p.support, v ∈ F.verts → v = a)
    (hdegree : F.deg a = 2) (hpos : 0 < p.length) :
    (flatGrowForestPath p F ha).leaves.card = F.leaves.card + 1 := by
  classical
  rw [flatGrowForestPath_leaves p F ha hp hmeet (by omega) hpos]
  have haL : a ∉ F.leaves := by
    intro h
    have := (Finset.mem_filter.mp h).2
    omega
  have hbL : b ∉ F.leaves := by
    intro h
    exact flatGrowForestPath_last_not_mem p F hp hmeet hpos (Finset.mem_filter.mp h).1
  rw [Finset.erase_eq_of_notMem haL, Finset.card_insert_of_notMem hbL]

end

end MinorDecomp.Wall
