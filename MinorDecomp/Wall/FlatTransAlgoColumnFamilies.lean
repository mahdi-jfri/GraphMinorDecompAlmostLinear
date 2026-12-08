module

public import MinorDecomp.Wall.GallaiJumps
import MinorDecomp.Wram.FastArithHook

/-!
# Consecutive column families in the extension search

The proof of GSW Corollary 6.5 (arXiv:2504.02532v1) applies the generalized
Gallai theorem to unions of consecutive columns. Two independent columns
therefore share no member of that family. This file translates column
independence into the family conditions used to verify forest extensions.
It uses the existing family and sequence notions.
-/

namespace MinorDecomp.Wall

public section

/-- Vertices in independent columns share no union of consecutive columns. -/
theorem flatIndependentColumns_no_common_family {V : Type*} [DecidableEq V]
    {w : ℕ} (parts : Fin w → Finset V) (𝒜 : Finset (Finset V))
    (hdisj : ∀ i j, i ≠ j → Disjoint (parts i) (parts j))
    (hfamily : ∀ X ∈ 𝒜, ∃ k : Fin (w - 1),
      X = parts ⟨k.1, by omega⟩ ∪ parts ⟨k.1 + 1, by omega⟩)
    {i j : Fin w} {u v : V} (hu : u ∈ parts i) (hv : v ∈ parts j)
    (hind : SeqIndep i j) : ∀ X ∈ 𝒜, ¬ (u ∈ X ∧ v ∈ X) := by
  have unique {a b : Fin w} {x : V} (ha : x ∈ parts a) (hb : x ∈ parts b) : a = b := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj a b hne) ha hb
  intro X hX ⟨huX, hvX⟩
  obtain ⟨k, rfl⟩ := hfamily X hX
  have hi : i.1 = k.1 ∨ i.1 = k.1 + 1 := by
    rcases Finset.mem_union.mp huX with h | h
    · exact Or.inl (congrArg Fin.val (unique hu h))
    · exact Or.inr (congrArg Fin.val (unique hu h))
  have hj : j.1 = k.1 ∨ j.1 = k.1 + 1 := by
    rcases Finset.mem_union.mp hvX with h | h
    · exact Or.inl (congrArg Fin.val (unique hv h))
    · exact Or.inr (congrArg Fin.val (unique hv h))
  rcases hind with hind | hind <;> omega

/-- If every old leaf has a column independent of the new endpoint, the new
endpoint's families contain no old leaf. -/
theorem flatIndependentColumns_available {V : Type*} [DecidableEq V]
    {w : ℕ} (parts : Fin w → Finset V) (𝒜 : Finset (Finset V)) (leaves : Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (parts i) (parts j))
    (hfamily : ∀ X ∈ 𝒜, ∃ k : Fin (w - 1),
      X = parts ⟨k.1, by omega⟩ ∪ parts ⟨k.1 + 1, by omega⟩)
    {j : Fin w} {v : V} (hv : v ∈ parts j)
    (hleaves : ∀ u ∈ leaves, ∃ i : Fin w, u ∈ parts i ∧ SeqIndep i j) :
    ∀ X ∈ 𝒜, v ∈ X → leaves ∩ X = ∅ := by
  intro X hX hvX
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨huL, huX⟩ := Finset.mem_inter.mp hu
  obtain ⟨i, hui, hind⟩ := hleaves u huL
  exact flatIndependentColumns_no_common_family parts 𝒜 hdisj hfamily hui hv hind X hX ⟨huX, hvX⟩

end

end MinorDecomp.Wall
