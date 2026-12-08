module

public import MinorDecomp.Wall.FlatTransAlgoGrowDegrees
public import MinorDecomp.Wall.FlatTransAlgoForestRoot
import MinorDecomp.Wram.FastArithHook

/-!
# Adding a disjoint path component to a forest

The new-tree extension used in GSW Lemma 7.1 inserts a path
whose vertices are all outside the old forest. Starting with its first
vertex isolated and adding its edges in order gives the same disjoint
component. Its two endpoints have degree one, its internal vertices have
degree two, and all old degrees are unchanged.
-/

namespace MinorDecomp.Wall

public section

/-- A disjoint simple path adds an acyclic component with exactly its two
endpoints as new leaves. Old leaves remain unchanged. -/
theorem flatDisjointForestPath_leaves {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (F : FinSubgraph G)
    (hp : p.IsPath) (hdisj : ∀ v ∈ p.support, v ∉ F.verts) (hpos : 0 < p.length) :
    let F₀ := flatInsertForestRoot F a
    let F' := flatGrowForestPath p F₀ (flatInsertForestRoot_mem F a)
    F'.leaves = insert a (insert b F.leaves) := by
  classical
  let F₀ := flatInsertForestRoot F a
  let ha := flatInsertForestRoot_mem F a
  let F' := flatGrowForestPath p F₀ ha
  have hmeet : ∀ v ∈ p.support, v ∈ F₀.verts → v = a := by
    intro v hv hvF
    rcases Finset.mem_insert.mp hvF with heq | hmem
    · exact heq
    · exact (hdisj v hv hmem).elim
  have hstart : F'.deg a = 1 := by
    rw [flatGrowForestPath_start_degree p F₀ ha hp hmeet hpos,
      flatInsertForestRoot_degree_zero F (hdisj a p.start_mem_support)]
  have hend : F'.deg b = 1 := flatGrowForestPath_end_degree p F₀ ha hp hmeet hpos
  have hold (v : V) (hv : v ∈ F.verts) : F'.deg v = F.deg v := by
    have hva : v ≠ a := fun heq => hdisj a p.start_mem_support (heq ▸ hv)
    rw [flatGrowForestPath_old_degree p F₀ ha hp hmeet
      (Finset.mem_insert_of_mem hv) hva, flatInsertForestRoot_degree]
  have hinner (v : V) (hv : v ∈ p.support) (hva : v ≠ a) (hvb : v ≠ b) : F'.deg v = 2 := by
    have hvF : v ∉ F₀.verts := by
      intro h
      rcases Finset.mem_insert.mp h with heq | hmem
      · exact hva heq
      · exact hdisj v hv hmem
    exact flatGrowForestPath_internal_degree p F₀ ha hp hmeet hv hvF hvb
  have hverts := flatGrowForestPath_verts p F₀ ha
  change F'.leaves = insert a (insert b F.leaves)
  ext v
  simp only [FinSubgraph.leaves, Finset.mem_filter, Finset.mem_insert]
  by_cases hva : v = a
  · subst v
    simp only [hstart, and_true, true_or, iff_true]
    rw [hverts]
    exact Finset.mem_union_left _ ha
  · by_cases hvb : v = b
    · subst v
      simp only [hend, and_true, hva, false_or, true_or, iff_true]
      rw [hverts]
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr p.end_mem_support)
    · by_cases hvF : v ∈ F.verts
      · have hvNew : v ∈ F'.verts := by
          rw [hverts]
          exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hvF)
        simp only [hold v hvF, hva, hvb, hvF, hvNew, false_or, true_and]
      · simp only [hva, hvb, hvF, false_or, false_and, iff_false, not_and]
        intro hvNew
        have hvP : v ∈ p.support := by
          rw [hverts] at hvNew
          rcases Finset.mem_union.mp hvNew with h | h
          · rcases Finset.mem_insert.mp h with heq | hmem
            · exact (hva heq).elim
            · exact (hvF hmem).elim
          · exact List.mem_toFinset.mp h
        rw [hinner v hvP hva hvb]
        omega

end

end MinorDecomp.Wall
