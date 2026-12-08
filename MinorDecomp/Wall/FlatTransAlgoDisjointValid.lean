module

public import MinorDecomp.Wall.FlatTransAlgoDisjointPath
import MinorDecomp.Wram.FastArithHook

/-!
# Preserving the forest conditions when starting a new tree

The second forest-extension case in GSW Lemma 7.1 adds a disjoint
simple path between two available terminals in independent families. Its
endpoints become new leaves and its internal vertices have degree two.
The old forest and all its degrees remain unchanged. This proves the forest
conditions needed for the next linear extension pass.
-/

namespace MinorDecomp.Wall

public section

/-- Adding a disjoint path with available independent terminal endpoints
preserves the GSW forest conditions and adds exactly two leaves. -/
theorem flatDisjointForestPath_valid {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (𝒜 : Finset (Finset V)) {a b : V} (p : G.Walk a b) (F : FinSubgraph G)
    (hacyclic : F.adj.IsAcyclic)
    (hdegree : ∀ v ∈ F.verts, 1 ≤ F.deg v ∧ F.deg v ≤ 3)
    (hleaf : ∀ v ∈ F.verts, F.deg v = 1 ↔ v ∈ unionFamily 𝒜)
    (hfamily : ∀ X ∈ 𝒜, (F.leaves ∩ X).card ≤ 1)
    (hp : p.IsPath) (hdisj : ∀ v ∈ p.support, v ∉ F.verts) (hpos : 0 < p.length)
    (haA : a ∈ unionFamily 𝒜) (hbA : b ∈ unionFamily 𝒜)
    (hinnerA : ∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ unionFamily 𝒜)
    (hfree : ∀ X ∈ 𝒜, (a ∈ X ∨ b ∈ X) → F.leaves ∩ X = ∅)
    (hsep : ∀ X ∈ 𝒜, ¬ (a ∈ X ∧ b ∈ X)) :
    let F₀ := flatInsertForestRoot F a
    let F' := flatGrowForestPath p F₀ (flatInsertForestRoot_mem F a)
    F'.adj.IsAcyclic ∧
      (∀ v ∈ F'.verts, 1 ≤ F'.deg v ∧ F'.deg v ≤ 3) ∧
      (∀ v ∈ F'.verts, F'.deg v = 1 ↔ v ∈ unionFamily 𝒜) ∧
      (∀ X ∈ 𝒜, (F'.leaves ∩ X).card ≤ 1) ∧ F'.leaves.card = F.leaves.card + 2 := by
  classical
  let F₀ := flatInsertForestRoot F a
  let ha := flatInsertForestRoot_mem F a
  let F' := flatGrowForestPath p F₀ ha
  change F'.adj.IsAcyclic ∧ _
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
  have hnew (v : V) (hv : v ∈ F'.verts) (hvF : v ∉ F.verts) (hva : v ≠ a) : v ∈ p.support := by
    rw [hverts] at hv
    rcases Finset.mem_union.mp hv with h | h
    · rcases Finset.mem_insert.mp h with heq | hmem
      · exact (hva heq).elim
      · exact (hvF hmem).elim
    · exact List.mem_toFinset.mp h
  have hleaves : F'.leaves = insert a (insert b F.leaves) :=
    flatDisjointForestPath_leaves p F hp hdisj hpos
  refine ⟨flatGrowForestPath_acyclic p F₀ ha hp hmeet hacyclic, ?_, ?_, ?_, ?_⟩
  · intro v hv
    by_cases hva : v = a
    · subst v; rw [hstart]; exact ⟨le_rfl, by omega⟩
    · by_cases hvb : v = b
      · subst v; rw [hend]; exact ⟨le_rfl, by omega⟩
      · by_cases hvF : v ∈ F.verts
        · rw [hold v hvF]; exact hdegree v hvF
        · rw [hinner v (hnew v hv hvF hva) hva hvb]
          exact ⟨by omega, by omega⟩
  · intro v hv
    by_cases hva : v = a
    · subst v; rw [hstart]; exact ⟨fun _ => haA, fun _ => rfl⟩
    · by_cases hvb : v = b
      · subst v; rw [hend]; exact ⟨fun _ => hbA, fun _ => rfl⟩
      · by_cases hvF : v ∈ F.verts
        · rw [hold v hvF]; exact hleaf v hvF
        · have hvP := hnew v hv hvF hva
          rw [hinner v hvP hva hvb]
          simp only [OfNat.ofNat_ne_one, false_iff]
          exact hinnerA v hvP hva hvb
  · intro X hX
    rw [hleaves]
    by_cases haX : a ∈ X
    · have hbX : b ∉ X := fun hbX => hsep X hX ⟨haX, hbX⟩
      rw [Finset.insert_inter_of_mem haX, Finset.insert_inter_of_notMem hbX,
        hfree X hX (Or.inl haX)]
      simp
    · rw [Finset.insert_inter_of_notMem haX]
      by_cases hbX : b ∈ X
      · rw [Finset.insert_inter_of_mem hbX, hfree X hX (Or.inr hbX)]
        simp
      · rw [Finset.insert_inter_of_notMem hbX]
        exact hfamily X hX
  · have haL : a ∉ F.leaves := fun h =>
      hdisj a p.start_mem_support (Finset.mem_filter.mp h).1
    have hbL : b ∉ F.leaves := fun h =>
      hdisj b p.end_mem_support (Finset.mem_filter.mp h).1
    have hlast := flatGrowForestPath_last_not_mem p F₀ hp hmeet hpos
    have hab : a ≠ b := fun heq => hlast (heq ▸ ha)
    have haLB : a ∉ insert b F.leaves := by
      simpa only [Finset.mem_insert, not_or] using And.intro hab haL
    rw [hleaves, Finset.card_insert_of_notMem haLB, Finset.card_insert_of_notMem hbL]

end

end MinorDecomp.Wall
