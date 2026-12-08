module

public import MinorDecomp.Wall.FlatTransAlgoForestState
public import MinorDecomp.Wall.FlatTransAlgoLeafState
public import MinorDecomp.Wall.FlatTransAlgoPathDegreeBridge
public import MinorDecomp.Wall.FlatTransAlgoPathActiveBridge
import MinorDecomp.Wram.FastArithHook

/-!
# Preserving the represented state after forest growth

GSW Lemma 7.1 records a graft or a disjoint tree and registers
its new leaf columns. This file names the resulting array state and proves
that degree agreement, active vertices, vertex bounds, exact conflict marks,
and both directions of leaf-column coverage survive those updates.
The forest's structural conditions are proved separately by the growth lemmas.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- The data written when a graft and its new endpoint column are stored. -/
def FlatForestState.graft {G : Graph} {w : ℕ} (s : FlatForestState G w)
    {a b : ℕ} (p : G.adj.Walk a b) (ha : a ∈ s.forest.verts)
    (col : Fin w) (barrier : List ℕ) : FlatForestState G w :=
  ⟨flatGrowForestPath p s.forest ha,
    flatPathParents s.parents p.support p.length,
    flatPathKids s.kids p.support p.length,
    markSlicePrefix p.support s.active 0 p.support.length,
    flatLeafMarks s.columns col.1, barrier, insert col s.used⟩

/-- A simple graft at a degree-two vertex preserves the full represented state
when its new endpoint column is available. -/
theorem flatForestState_graft_represents {G : Graph} {w : ℕ}
    (s : FlatForestState G w) (parts : Fin w → Finset ℕ) (hrep : s.Represents parts)
    {a b : ℕ} (p : G.adj.Walk a b) (ha : a ∈ s.forest.verts)
    (hp : p.IsPath) (hmeet : ∀ v ∈ p.support, v ∈ s.forest.verts → v = a)
    (hattach : s.forest.deg a = 2) (hpos : 0 < p.length)
    (hpath : ∀ v ∈ p.support, v < G.n) (col : Fin w) (hb : b ∈ parts col)
    (hfree : s.columns.getD col.1 0 = 0) (barrier : List ℕ) (hbar : barrier.length = G.n) :
    (s.graft p ha col barrier).Represents parts := by
  classical
  rcases hrep with ⟨hparents, hkids, hactiveLen, hcols, _, hdegrees, hactive, hbound,
    hhistory, hind, hcover, hwitness⟩
  have hleafA : a ∉ s.forest.leaves := by
    intro h
    have := (Finset.mem_filter.mp h).2
    wr_omega
  have hleaves : (flatGrowForestPath p s.forest ha).leaves = insert b s.forest.leaves := by
    rw [flatGrowForestPath_leaves p s.forest ha hp hmeet (by wr_omega) hpos,
      Finset.erase_eq_of_notMem hleafA]
  have hleafState := flatLeafState_insert parts s.used s.forest.leaves s.columns hcols
    hhistory hind hcover hwitness hb hfree
  change (flatPathParents s.parents p.support p.length).length = G.n ∧ _
  refine ⟨(flatPathParents_length _ _ _).trans hparents,
    (flatPathKids_length _ _ _).trans hkids,
    (length_markSlicePrefix _ _ _ _).trans hactiveLen,
    hleafState.1, hbar, ?_, ?_, ?_, hleafState.2.1, hleafState.2.2.1, ?_, ?_⟩
  · exact flatPathDegree_agrees p s.forest ha s.parents s.kids hparents hkids hdegrees hp hmeet hpath
  · exact flatPathMarks_graft p s.forest ha s.active hactiveLen hactive
  · exact flatGrowForestPath_bounded p s.forest ha hbound hpath
  · simpa only [FlatForestState.graft, hleaves] using hleafState.2.2.2.1
  · simpa only [FlatForestState.graft, hleaves] using hleafState.2.2.2.2

/-- The data written when a disjoint tree and both endpoint columns are stored. -/
def FlatForestState.newTree {G : Graph} {w : ℕ} (s : FlatForestState G w)
    {a b : ℕ} (p : G.adj.Walk a b) (first second : Fin w) (barrier : List ℕ) : FlatForestState G w :=
  ⟨flatGrowForestPath p (flatInsertForestRoot s.forest a) (flatInsertForestRoot_mem s.forest a),
    flatPathParents s.parents p.support p.length,
    flatPathKids s.kids p.support p.length,
    markSlicePrefix p.support s.active 0 p.support.length,
    flatLeafMarks (flatLeafMarks s.columns first.1) second.1, barrier,
    insert second (insert first s.used)⟩

end

end MinorDecomp.Wall
