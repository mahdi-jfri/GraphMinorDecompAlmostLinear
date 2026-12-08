module

public import MinorDecomp.Wall.FlatTransAlgoForestState
import MinorDecomp.Wram.FastArithHook

/-!
# Unblocked columns miss the forest cut

The two-pass proof of GSW Lemma 7.1 removes the first pass's blocked
columns before deleting its cut. A terminal vertex in the forest is a leaf,
and every leaf blocks its column. Thus every unblocked column survives the
cut in full, which supplies the second pass's column-retention condition.
-/

namespace MinorDecomp.Wall

public section

/-- A column with a zero blocked mark is disjoint from the leaf and
branch-vertex cut returned by the forest pass. -/
theorem flatForest_cut_disjoint_unblocked {G : Graph} {cols : ℕ}
    (s : FlatForestState G cols) (parts : Fin cols → Finset ℕ)
    (𝒜 : Finset (Finset ℕ)) (hrep : s.Represents parts)
    (hdisj : ∀ i j : Fin cols, i ≠ j → Disjoint (parts i) (parts j))
    (hparts : ∀ i, parts i ⊆ unionFamily 𝒜)
    (hleaf : ∀ v ∈ s.forest.verts, s.forest.deg v = 1 ↔ v ∈ unionFamily 𝒜)
    (j : Fin cols) (hzero : s.columns.getD j.1 0 = 0) :
    Disjoint (parts j) (s.forest.leaves ∪ s.forest.deg3Verts) := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, hmarks, _, hcover, _⟩ := hrep
  apply Finset.disjoint_left.mpr
  intro v hv hcut
  rcases Finset.mem_union.mp hcut with hleafv | hbranch
  · obtain ⟨i, hi, hvi⟩ := hcover v hleafv
    have heq : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj i j hne) hvi hv
    have hmarked : s.columns.getD j.1 0 ≠ 0 := (hmarks j).mpr ⟨i, hi, by
      subst heq
      intro hind
      rcases hind with h | h <;> wr_omega⟩
    exact hmarked hzero
  · obtain ⟨hvF, hdeg⟩ := Finset.mem_filter.mp hbranch
    have hone := (hleaf v hvF).mpr (hparts j hv)
    wr_omega

end

end MinorDecomp.Wall
