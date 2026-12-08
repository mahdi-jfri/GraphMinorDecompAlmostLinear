module

public import MinorDecomp.Wall.GallaiJumps
import MinorDecomp.Wram.FastArithHook

/-!
# Starting a disjoint forest component

The new-tree case of the maximal-forest proof used in GSW
Lemma 7.1 adds a path disjoint from the old forest. To follow its directed
edges, first insert its starting vertex without an edge. This intermediate
vertex is isolated. The first path edge removes that isolation. This file
proves the facts about that initial insertion.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- Insert a root vertex before recording the first edge of a disjoint path. -/
def flatInsertForestRoot {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (F : FinSubgraph G) (root : V) : FinSubgraph G where
  verts := insert root F.verts
  adj := F.adj
  le := F.le
  mem_of_adj := fun h => Finset.mem_insert_of_mem (F.mem_of_adj h)

/-- The inserted root belongs to the intermediate vertex set. -/
theorem flatInsertForestRoot_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (F : FinSubgraph G) (root : V) : root ∈ (flatInsertForestRoot F root).verts :=
  Finset.mem_insert_self _ _

/-- Inserting a vertex alone changes no degree, since old edges already have
both endpoints in the old vertex set. -/
theorem flatInsertForestRoot_degree {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (F : FinSubgraph G) (root x : V) : (flatInsertForestRoot F root).deg x = F.deg x := by
  classical
  unfold FinSubgraph.deg
  congr 1
  ext v
  rw [Finset.mem_filter, Finset.mem_filter]
  change (v ∈ insert root F.verts ∧ F.adj.Adj x v) ↔ v ∈ F.verts ∧ F.adj.Adj x v
  exact ⟨fun h => ⟨F.mem_of_adj h.2.symm, h.2⟩,
    fun h => ⟨Finset.mem_insert_of_mem h.1, h.2⟩⟩

/-- A root outside the old forest is isolated when it is first inserted. -/
theorem flatInsertForestRoot_degree_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (F : FinSubgraph G) {root : V} (hroot : root ∉ F.verts) :
    (flatInsertForestRoot F root).deg root = 0 := by
  classical
  rw [flatInsertForestRoot_degree]
  unfold FinSubgraph.deg
  have hfilter : F.verts.filter (F.adj.Adj root) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hroot (F.mem_of_adj (Finset.mem_filter.mp hv).2)
  rw [hfilter, Finset.card_empty]

end

end MinorDecomp.Wall
