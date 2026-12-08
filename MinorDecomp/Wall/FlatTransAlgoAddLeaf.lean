module

public import MinorDecomp.Wall.GallaiJumps
public import Mathlib.Combinatorics.SimpleGraph.Operations
import MinorDecomp.Wram.FastArithHook

/-!
# Adding one new vertex to a forest

Recording an extension path in GSW Lemma 7.1 adds its new vertices
one at a time. Each edge joins an existing parent to a vertex outside the
current forest. This file proves the graph facts for that operation: it
preserves acyclicity, gives the new vertex degree one, and increases only
the parent's degree. These facts do not require terminal conditions at the
intermediate stages of a path.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- Add a new leaf and its parent edge to a finite subgraph. -/
def flatAddForestLeaf {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (F : FinSubgraph G) (parent child : V) (hp : parent ∈ F.verts)
    (hedge : G.Adj parent child) : FinSubgraph G where
  verts := insert child F.verts
  adj := F.adj ⊔ SimpleGraph.edge parent child
  le := by
    intro a b hab
    rcases hab with hab | hab
    · exact F.le hab
    · rcases (SimpleGraph.edge_adj _ _ _ _).mp hab with ⟨hab | hab, _⟩
      · rcases hab with ⟨rfl, rfl⟩; exact hedge
      · rcases hab with ⟨rfl, rfl⟩; exact hedge.symm
  mem_of_adj := by
    intro a b hab
    rcases hab with hab | hab
    · exact Finset.mem_insert_of_mem (F.mem_of_adj hab)
    · rcases (SimpleGraph.edge_adj _ _ _ _).mp hab with ⟨hab | hab, _⟩
      · rcases hab with ⟨rfl, rfl⟩; exact Finset.mem_insert_of_mem hp
      · rcases hab with ⟨rfl, rfl⟩; exact Finset.mem_insert_self _ _

/-- The newly added child belongs to the extended vertex set. -/
theorem flatAddForestLeaf_child_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (F : FinSubgraph G) (parent child : V) (hp : parent ∈ F.verts)
    (hedge : G.Adj parent child) : child ∈ (flatAddForestLeaf F parent child hp hedge).verts :=
  Finset.mem_insert_self _ _

/-- Adding an edge from a forest to a new vertex preserves acyclicity. -/
theorem flatAddForestLeaf_acyclic {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (F : FinSubgraph G) {parent child : V} (hp : parent ∈ F.verts)
    (hc : child ∉ F.verts) (hedge : G.Adj parent child) (hforest : F.adj.IsAcyclic) :
    (flatAddForestLeaf F parent child hp hedge).adj.IsAcyclic := by
  have hstay : ∀ {u v : V}, F.adj.Walk u v → u ∈ F.verts → v ∈ F.verts := by
    intro u v p
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro _; exact ih (F.mem_of_adj hadj.symm)
  apply hforest.sup_edge_of_not_reachable
  rintro ⟨p⟩
  exact hc (hstay p hp)

/-- The new leaf has precisely its parent as a neighbor. -/
theorem flatAddForestLeaf_child_degree {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (F : FinSubgraph G) {parent child : V} (hp : parent ∈ F.verts)
    (hc : child ∉ F.verts) (hedge : G.Adj parent child) :
    (flatAddForestLeaf F parent child hp hedge).deg child = 1 := by
  classical
  have hne : child ≠ parent := fun h => hc (h ▸ hp)
  have heq : (flatAddForestLeaf F parent child hp hedge).verts.filter
      ((flatAddForestLeaf F parent child hp hedge).adj.Adj child) = {parent} := by
    ext v
    rw [Finset.mem_filter, Finset.mem_singleton]
    change (v ∈ insert child F.verts ∧ (F.adj ⊔ SimpleGraph.edge parent child).Adj child v) ↔ v = parent
    simp only [Finset.mem_insert, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro ⟨_, hadj | hadj⟩
      · exact (hc (F.mem_of_adj hadj)).elim
      · rcases hadj.1 with ⟨heq, _⟩ | ⟨_, heq⟩
        · exact (hne heq).elim
        · exact heq
    · intro hv
      subst v
      refine ⟨Or.inr hp, Or.inr ?_⟩
      simp [hne]
  unfold FinSubgraph.deg
  rw [heq, Finset.card_singleton]

/-- Adding the new leaf increases its parent's degree by one. -/
theorem flatAddForestLeaf_parent_degree {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (F : FinSubgraph G) {parent child : V} (hp : parent ∈ F.verts)
    (hc : child ∉ F.verts) (hedge : G.Adj parent child) :
    (flatAddForestLeaf F parent child hp hedge).deg parent = F.deg parent + 1 := by
  classical
  have he : (SimpleGraph.edge parent child).Adj parent child :=
    (SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hedge.ne⟩
  have heq : (flatAddForestLeaf F parent child hp hedge).verts.filter
      ((flatAddForestLeaf F parent child hp hedge).adj.Adj parent) =
      insert child (F.verts.filter (F.adj.Adj parent)) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    change (v ∈ insert child F.verts ∧
      (F.adj.Adj parent v ∨ (SimpleGraph.edge parent child).Adj parent v)) ↔
      v = child ∨ (v ∈ F.verts ∧ F.adj.Adj parent v)
    constructor
    · rintro ⟨_, hadj | hadj⟩
      · exact Or.inr ⟨F.mem_of_adj hadj.symm, hadj⟩
      · rcases (SimpleGraph.edge_adj _ _ _ _).mp hadj with ⟨hab | hab, _⟩
        · exact Or.inl hab.2
        · exact (hedge.ne hab.1).elim
    · rintro (rfl | ⟨hv, hadj⟩)
      · exact ⟨Finset.mem_insert_self _ _, Or.inr he⟩
      · exact ⟨Finset.mem_insert_of_mem hv, Or.inl hadj⟩
  unfold FinSubgraph.deg
  rw [heq, Finset.card_insert_of_notMem (by intro h; exact hc (Finset.mem_filter.mp h).1)]

/-- Degrees away from the new edge's endpoints do not change. -/
theorem flatAddForestLeaf_other_degree {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (F : FinSubgraph G) {parent child x : V} (hp : parent ∈ F.verts)
    (hedge : G.Adj parent child)
    (hxp : x ≠ parent) (hxc : x ≠ child) :
    (flatAddForestLeaf F parent child hp hedge).deg x = F.deg x := by
  classical
  have heq : (flatAddForestLeaf F parent child hp hedge).verts.filter
      ((flatAddForestLeaf F parent child hp hedge).adj.Adj x) =
      F.verts.filter (F.adj.Adj x) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_filter]
    change (v ∈ insert child F.verts ∧
      (F.adj.Adj x v ∨ (SimpleGraph.edge parent child).Adj x v)) ↔
      v ∈ F.verts ∧ F.adj.Adj x v
    constructor
    · rintro ⟨_, hadj | hadj⟩
      · exact ⟨F.mem_of_adj hadj.symm, hadj⟩
      · rcases (SimpleGraph.edge_adj _ _ _ _).mp hadj with ⟨hab | hab, _⟩
        · exact (hxp hab.1).elim
        · exact (hxc hab.1).elim
    · rintro ⟨hv, hadj⟩
      exact ⟨Finset.mem_insert_of_mem hv, Or.inl hadj⟩
  unfold FinSubgraph.deg
  rw [heq]

/-- With a nonisolated parent, the leaf set loses that parent if it was a leaf,
and gains the new child. This identity tracks leaves along an extension path. -/
theorem flatAddForestLeaf_leaves {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (F : FinSubgraph G) {parent child : V} (hp : parent ∈ F.verts)
    (hc : child ∉ F.verts) (hedge : G.Adj parent child) (hdegree : 1 ≤ F.deg parent) :
    (flatAddForestLeaf F parent child hp hedge).leaves = insert child (F.leaves.erase parent) := by
  classical
  have hchild := flatAddForestLeaf_child_degree F hp hc hedge
  have hparent := flatAddForestLeaf_parent_degree F hp hc hedge
  ext x
  simp only [FinSubgraph.leaves, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
  by_cases hxc : x = child
  · subst x
    simp only [hchild, and_true, true_or, iff_true]
    change child ∈ insert child F.verts
    exact Finset.mem_insert_self _ _
  · by_cases hxp : x = parent
    · subst x
      have hpc : parent ≠ child := hedge.ne
      have hnot : (flatAddForestLeaf F parent child hp hedge).deg parent ≠ 1 := by omega
      simp [hnot, hpc]
    · have hother := flatAddForestLeaf_other_degree F hp hedge hxp hxc
      have hmem : x ∈ (flatAddForestLeaf F parent child hp hedge).verts ↔ x ∈ F.verts := by
        change x ∈ insert child F.verts ↔ x ∈ F.verts
        simp only [Finset.mem_insert, hxc, false_or]
      simp only [hmem, hother, ne_eq, hxc, hxp, false_or, not_false_eq_true, true_and]

end

end MinorDecomp.Wall
