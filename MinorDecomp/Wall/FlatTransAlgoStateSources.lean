module

public import MinorDecomp.Wall.FlatTransAlgoForestState
public import MinorDecomp.Wall.FlatTransAlgoColumnFamilies
public import MinorDecomp.Wall.FlatTransAlgoPairTest
import MinorDecomp.Wram.FastArithHook

/-!
# Available terminals with a fixed column index type

The repeated forest search in GSW Lemma 7.1 replaces its column
mark array while keeping the column index type fixed. This file derives
terminal availability directly from that fixed-index representation. It
avoids changing the types of the recorded leaf columns after an update.
-/

namespace MinorDecomp.Wall

public section

/-- A bounded terminal with a zero column mark is outside the current forest,
and every consecutive-column family containing it contains no old leaf. -/
theorem flatForestState_available_source {G : Graph} {w : ℕ}
    (s : FlatForestState G w) (parts : Fin w → Finset ℕ) (𝒜 : Finset (Finset ℕ))
    (labels : List ℕ) (hrep : s.Represents parts)
    (hcap : ∀ v < G.n, labels.getD v 0 ≤ w)
    (hparts : ∀ v < G.n, ∀ i : Fin w, v ∈ parts i ↔ labels.getD v 0 = i.1 + 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (parts i) (parts j))
    (hfamily : ∀ X ∈ 𝒜, ∃ k : Fin (w - 1),
      X = parts ⟨k.1, by wr_omega⟩ ∪ parts ⟨k.1 + 1, by wr_omega⟩)
    (hterminal : ∀ v < G.n, labels.getD v 0 ≠ 0 ↔ v ∈ unionFamily 𝒜)
    (hleaf : ∀ v ∈ s.forest.verts, s.forest.deg v = 1 ↔ v ∈ unionFamily 𝒜)
    {v : ℕ} (hv : v < G.n) (hlabel : labels.getD v 0 ≠ 0)
    (hzero : s.columns.getD (labels.getD v 0 - 1) 0 = 0) :
    v ∈ unionFamily 𝒜 ∧ v ∉ s.forest.verts ∧
      ∀ X ∈ 𝒜, v ∈ X → s.forest.leaves ∩ X = ∅ := by
  classical
  rcases hrep with ⟨_, _, _, _, _, _, _, _, hhistory, _, hcover, _⟩
  have hlabelBound := hcap v hv
  let i : Fin w := ⟨labels.getD v 0 - 1, by wr_omega⟩
  have hiLabel : labels.getD v 0 = i.1 + 1 := by dsimp [i]; wr_omega
  have hvi : v ∈ parts i := (hparts v hv i).mpr hiLabel
  have hfree : ∀ j ∈ s.used, SeqIndep j i := by
    intro j hj
    by_contra hnot
    exact ((hhistory i).mpr ⟨j, hj, hnot⟩) hzero
  have hvA := (hterminal v hv).mp hlabel
  refine ⟨hvA, ?_, ?_⟩
  · intro hvF
    have hvLeaf : v ∈ s.forest.leaves := Finset.mem_filter.mpr ⟨hvF, (hleaf v hvF).mpr hvA⟩
    obtain ⟨j, hj, hvj⟩ := hcover v hvLeaf
    have hji : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj j i hne) hvj hvi
    have h := hfree j hj
    rw [hji] at h
    rcases h with h | h <;> wr_omega
  · apply flatIndependentColumns_available parts 𝒜 s.forest.leaves hdisj hfamily hvi
    intro u hu
    obtain ⟨j, hj, huj⟩ := hcover u hu
    exact ⟨j, huj, hfree j hj⟩

/-- The endpoint test gives independent available column indices in any fixed
index type whose size bounds both endpoint labels. -/
theorem flatAvailablePair_columns_fixed {w : ℕ} {labels columns : List ℕ} {a b : ℕ}
    (ha : labels.getD a 0 ≤ w) (hb : labels.getD b 0 ≤ w)
    (hpair : FlatAvailablePair labels columns a b) :
    ∃ i j : Fin w, labels.getD a 0 = i.1 + 1 ∧ labels.getD b 0 = j.1 + 1 ∧
      SeqIndep i j ∧ columns.getD i.1 0 = 0 ∧ columns.getD j.1 0 = 0 := by
  refine ⟨⟨labels.getD a 0 - 1, by have := hpair.1; wr_omega⟩,
    ⟨labels.getD b 0 - 1, by have := hpair.2.1; wr_omega⟩, ?_, ?_,
    hpair.2.2.2.2, hpair.2.2.1, hpair.2.2.2.1⟩
  · change labels.getD a 0 = (labels.getD a 0 - 1) + 1
    have := hpair.1
    wr_omega
  · change labels.getD b 0 = (labels.getD b 0 - 1) + 1
    have := hpair.2.1
    wr_omega

end

end MinorDecomp.Wall
