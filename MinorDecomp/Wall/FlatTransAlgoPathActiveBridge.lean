module

public import MinorDecomp.Wall.FlatTransAlgoRecordExtension
public import MinorDecomp.Wall.FlatTransAlgoGrowForest
public import MinorDecomp.Wall.FlatTransAlgoForestRoot
import MinorDecomp.Wram.FastArithHook

/-!
# Agreement of extension marks with the forest vertices

The existing path marker sets precisely the vertices in the recorded path.
The graph construction adds those same vertices to the old forest. This
file connects the program's mark-array postcondition to the vertex sets of
both the graft case and the disjoint new-tree case in GSW Lemma 7.1.
-/

namespace MinorDecomp.Wall

public section

/-- Marking a path represents the union of the old vertices and its support. -/
theorem flatPathMarks_support {n : ℕ} (active path : List ℕ) (vertices : Finset ℕ)
    (hlen : active.length = n)
    (hactive : ∀ v < n, active.getD v 0 ≠ 0 ↔ v ∈ vertices) :
    ∀ v < n, (markSlicePrefix path active 0 path.length).getD v 0 ≠ 0 ↔
      v ∈ vertices ∪ path.toFinset := by
  intro v hv
  have hmem : (∃ t < path.length, path.getD (0 + t) 0 = v) ↔ v ∈ path := by
    constructor
    · rintro ⟨t, ht, heq⟩
      rw [Nat.zero_add, List.getD_eq_getElem path 0 ht] at heq
      exact heq ▸ List.getElem_mem ht
    · intro h
      obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp h
      exact ⟨t, ht, by rw [Nat.zero_add, List.getD_eq_getElem path 0 ht]; exact heq⟩
  rw [markSlicePrefix_getD_ne_zero_iff path active 0 path.length v (hlen ▸ hv),
    hactive v hv, hmem]
  simp only [Finset.mem_union, List.mem_toFinset]

/-- In the graft case, the updated marks represent exactly the grown forest. -/
theorem flatPathMarks_graft {G : SimpleGraph ℕ} {a b : ℕ}
    (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts)
    {n : ℕ} (active : List ℕ) (hlen : active.length = n)
    (hactive : ∀ v < n, active.getD v 0 ≠ 0 ↔ v ∈ F.verts) :
    ∀ v < n, (markSlicePrefix p.support active 0 p.support.length).getD v 0 ≠ 0 ↔
      v ∈ (flatGrowForestPath p F ha).verts := by
  intro v hv
  rw [flatGrowForestPath_verts p F ha]
  exact flatPathMarks_support active p.support F.verts hlen hactive v hv

/-- In the new-tree case the inserted root is already in the marked path,
so the same marking call represents the grown forest. -/
theorem flatPathMarks_disjoint {G : SimpleGraph ℕ} {a b : ℕ}
    (p : G.Walk a b) (F : FinSubgraph G)
    {n : ℕ} (active : List ℕ) (hlen : active.length = n)
    (hactive : ∀ v < n, active.getD v 0 ≠ 0 ↔ v ∈ F.verts) :
    ∀ v < n, (markSlicePrefix p.support active 0 p.support.length).getD v 0 ≠ 0 ↔
      v ∈ (flatGrowForestPath p (flatInsertForestRoot F a) (flatInsertForestRoot_mem F a)).verts := by
  intro v hv
  rw [flatGrowForestPath_verts, flatPathMarks_support active p.support F.verts hlen hactive v hv]
  change v ∈ F.verts ∪ p.support.toFinset ↔ v ∈ insert a F.verts ∪ p.support.toFinset
  simp only [Finset.mem_union, Finset.mem_insert]
  constructor
  · rintro (h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro ((rfl | h) | h)
    · exact Or.inr (List.mem_toFinset.mpr p.start_mem_support)
    · exact Or.inl h
    · exact Or.inr h

end

end MinorDecomp.Wall
