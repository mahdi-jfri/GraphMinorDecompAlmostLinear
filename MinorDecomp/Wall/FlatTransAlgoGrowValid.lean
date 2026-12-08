module

public import MinorDecomp.Wall.FlatTransAlgoGrowDegrees
import MinorDecomp.Wram.FastArithHook

/-!
# Preserving the Gallai forest conditions under a graft

GSW Lemma 7.1 extends a forest along a simple path from a
degree-two attachment to an available terminal. The path has no other old
vertices and no internal terminals. The degree formulas prove that the new
forest is subcubic and that its leaves are exactly its terminals. Availability
of the new terminal preserves the condition of at most one leaf per family.
-/

namespace MinorDecomp.Wall

public section

/-- Grafting a path from a degree-two vertex to an available terminal preserves
the forest conditions of GSW Theorem 6.3 and increases the leaf count by one. -/
theorem flatGrowForestPath_valid {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (𝒜 : Finset (Finset V)) {a b : V} (p : G.Walk a b)
    (F : FinSubgraph G) (ha : a ∈ F.verts)
    (hacyclic : F.adj.IsAcyclic)
    (hdegree : ∀ v ∈ F.verts, 1 ≤ F.deg v ∧ F.deg v ≤ 3)
    (hleaf : ∀ v ∈ F.verts, F.deg v = 1 ↔ v ∈ unionFamily 𝒜)
    (hfamily : ∀ X ∈ 𝒜, (F.leaves ∩ X).card ≤ 1)
    (hp : p.IsPath) (hmeet : ∀ v ∈ p.support, v ∈ F.verts → v = a)
    (hattach : F.deg a = 2) (hpos : 0 < p.length)
    (hend : b ∈ unionFamily 𝒜)
    (hinner : ∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ unionFamily 𝒜)
    (hfree : ∀ X ∈ 𝒜, b ∈ X → F.leaves ∩ X = ∅) :
    let F' := flatGrowForestPath p F ha
    F'.adj.IsAcyclic ∧
      (∀ v ∈ F'.verts, 1 ≤ F'.deg v ∧ F'.deg v ≤ 3) ∧
      (∀ v ∈ F'.verts, F'.deg v = 1 ↔ v ∈ unionFamily 𝒜) ∧
      (∀ X ∈ 𝒜, (F'.leaves ∩ X).card ≤ 1) ∧ F'.leaves.card = F.leaves.card + 1 := by
  classical
  let F' := flatGrowForestPath p F ha
  have hverts : F'.verts = F.verts ∪ p.support.toFinset := flatGrowForestPath_verts p F ha
  have hstart : F'.deg a = 3 := by
    rw [flatGrowForestPath_start_degree p F ha hp hmeet hpos, hattach]
  have hnew (v : V) (hv : v ∈ p.support) (hvF : v ∉ F.verts) :
      F'.deg v = if v = b then 1 else 2 := by
    by_cases hvb : v = b
    · subst v
      simpa only [ite_true] using flatGrowForestPath_end_degree p F ha hp hmeet hpos
    · simpa only [hvb, ↓reduceIte] using
        flatGrowForestPath_internal_degree p F ha hp hmeet hv hvF hvb
  have haL : a ∉ F.leaves := by
    intro h
    have := (Finset.mem_filter.mp h).2
    omega
  have hleaves : F'.leaves = insert b F.leaves := by
    rw [flatGrowForestPath_leaves p F ha hp hmeet (by omega) hpos,
      Finset.erase_eq_of_notMem haL]
  refine ⟨flatGrowForestPath_acyclic p F ha hp hmeet hacyclic, ?_, ?_, ?_,
    flatGrowForestPath_leaf_count p F ha hp hmeet hattach hpos⟩
  · intro v hv
    by_cases hvF : v ∈ F.verts
    · by_cases hva : v = a
      · subst v
        rw [hstart]
        exact ⟨by omega, le_rfl⟩
      · rw [flatGrowForestPath_old_degree p F ha hp hmeet hvF hva]
        exact hdegree v hvF
    · have hvP : v ∈ p.support := by
        rw [hverts] at hv
        rcases Finset.mem_union.mp hv with h | h
        · exact (hvF h).elim
        · exact List.mem_toFinset.mp h
      rw [hnew v hvP hvF]
      split_ifs <;> omega
  · intro v hv
    by_cases hvF : v ∈ F.verts
    · by_cases hva : v = a
      · subst v
        rw [hstart]
        simp only [OfNat.ofNat_ne_one, false_iff]
        intro hvA
        have := (hleaf a ha).mpr hvA
        omega
      · rw [flatGrowForestPath_old_degree p F ha hp hmeet hvF hva]
        exact hleaf v hvF
    · have hvP : v ∈ p.support := by
        rw [hverts] at hv
        rcases Finset.mem_union.mp hv with h | h
        · exact (hvF h).elim
        · exact List.mem_toFinset.mp h
      by_cases hvb : v = b
      · subst v
        rw [flatGrowForestPath_end_degree p F ha hp hmeet hpos]
        exact ⟨fun _ => hend, fun _ => rfl⟩
      · have hva : v ≠ a := fun heq => hvF (heq ▸ ha)
        rw [flatGrowForestPath_internal_degree p F ha hp hmeet hvP hvF hvb]
        simp only [OfNat.ofNat_ne_one, false_iff]
        exact hinner v hvP hva hvb
  · intro X hX
    rw [hleaves]
    by_cases hbX : b ∈ X
    · rw [Finset.insert_inter_of_mem hbX, hfree X hX hbX]
      simp
    · rw [Finset.insert_inter_of_notMem hbX]
      exact hfamily X hX

end

end MinorDecomp.Wall
