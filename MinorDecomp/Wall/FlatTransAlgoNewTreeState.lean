module

public import MinorDecomp.Wall.FlatTransAlgoGrowState
public import MinorDecomp.Wall.FlatTransAlgoDisjointPath
import MinorDecomp.Wram.FastArithHook

/-!
# Preserving represented state after a disjoint new tree

The disjoint extension in GSW Lemma 7.1 adds a simple path whose
two endpoint columns are available and independent. The first registration
leaves the second endpoint available. Two leaf-state updates and the path
recording formulas therefore preserve the complete representation invariant.
-/

namespace MinorDecomp.Wall

public section

/-- Adding a disjoint simple path and registering its independent available
endpoint columns preserves the full represented state. -/
theorem flatForestState_newTree_represents {G : Graph} {w : ℕ}
    (s : FlatForestState G w) (parts : Fin w → Finset ℕ) (hrep : s.Represents parts)
    {a b : ℕ} (p : G.adj.Walk a b) (hp : p.IsPath)
    (hdisj : ∀ v ∈ p.support, v ∉ s.forest.verts) (hpos : 0 < p.length)
    (hpath : ∀ v ∈ p.support, v < G.n) (first second : Fin w)
    (haPart : a ∈ parts first) (hbPart : b ∈ parts second)
    (haFree : s.columns.getD first.1 0 = 0) (hbFree : s.columns.getD second.1 0 = 0)
    (hindependent : SeqIndep first second) (barrier : List ℕ) (hbar : barrier.length = G.n) :
    (s.newTree p first second barrier).Represents parts := by
  classical
  rcases hrep with ⟨hparents, hkids, hactiveLen, hcols, _, hdegrees, hactive, hbound,
    hhistory, hind, hcover, hwitness⟩
  let F₀ := flatInsertForestRoot s.forest a
  let ha := flatInsertForestRoot_mem s.forest a
  have hmeet : ∀ v ∈ p.support, v ∈ F₀.verts → v = a := by
    intro v hv hvF
    rcases Finset.mem_insert.mp hvF with heq | hvF
    · exact heq
    · exact (hdisj v hv hvF).elim
  have hdegrees0 : ∀ v < G.n, flatForestDegree G.n s.parents s.kids v = F₀.deg v := by
    intro v hv
    rw [flatInsertForestRoot_degree]
    exact hdegrees v hv
  have hbound0 : ∀ v ∈ F₀.verts, v < G.n := by
    intro v hv
    rcases Finset.mem_insert.mp hv with heq | hv
    · rw [heq]
      exact hpath a p.start_mem_support
    · exact hbound v hv
  have hleaf1 := flatLeafState_insert parts s.used s.forest.leaves s.columns hcols
    hhistory hind hcover hwitness haPart haFree
  have hbFree' := flatLeafState_second_available s.columns hcols hbFree hindependent
  have hleaf2 := flatLeafState_insert parts (insert first s.used) (insert a s.forest.leaves)
    (flatLeafMarks s.columns first.1) hleaf1.1 hleaf1.2.1 hleaf1.2.2.1
    hleaf1.2.2.2.1 hleaf1.2.2.2.2 hbPart hbFree'
  have hleaves : (flatGrowForestPath p F₀ ha).leaves = insert b (insert a s.forest.leaves) := by
    rw [flatDisjointForestPath_leaves p s.forest hp hdisj hpos, Finset.insert_comm]
  change (flatPathParents s.parents p.support p.length).length = G.n ∧ _
  refine ⟨(flatPathParents_length _ _ _).trans hparents,
    (flatPathKids_length _ _ _).trans hkids,
    (length_markSlicePrefix _ _ _ _).trans hactiveLen,
    hleaf2.1, hbar, ?_, ?_, ?_, hleaf2.2.1, hleaf2.2.2.1, ?_, ?_⟩
  · exact flatPathDegree_agrees p F₀ ha s.parents s.kids hparents hkids hdegrees0 hp hmeet hpath
  · exact flatPathMarks_disjoint p s.forest s.active hactiveLen hactive
  · exact flatGrowForestPath_bounded p F₀ ha hbound0 hpath
  · change ∀ v ∈ (flatGrowForestPath p F₀ ha).leaves,
      ∃ i ∈ insert second (insert first s.used), v ∈ parts i
    rw [hleaves]
    exact hleaf2.2.2.2.1
  · change ∀ i ∈ insert second (insert first s.used),
      ∃ v ∈ (flatGrowForestPath p F₀ ha).leaves, v ∈ parts i
    rw [hleaves]
    exact hleaf2.2.2.2.2

end

end MinorDecomp.Wall
