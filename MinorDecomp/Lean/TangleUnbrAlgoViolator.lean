module

public import MinorDecomp.Lean.ConnChip
import MinorDecomp.Wram.FastArithHook

/-!
# Chipping a pair from a multiplicity violator

In Claim 2 of Korhonen's Lemma 11.4 (arXiv:2411.02658v1, Section 11), any
pair inside a multiplicity-3 violator is a chip. The two other equal hyperedges
ensure that both sides have at least two edges. A remaining equal hyperedge
also proves that the pair's boundary is its common incident vertex set and that
both sides are well-linked.
-/

@[expose] public section

namespace MinorDecomp.HGraph

/-- A set of equal hyperedges with one equal hyperedge outside it is doubly
well-linked, as used in Claim 2 of Lemma 11.4. -/
theorem doublyWellLinked_of_equal_inc_with_copy {G : HGraph ℕ ℕ} {C : Finset ℕ}
    (hC : C ⊆ G.edges) {e g : ℕ} (he : e ∈ C) (hg : g ∈ G.compl C)
    (hsame : ∀ f ∈ C, G.inc f = G.inc e) (hginc : G.inc g = G.inc e) :
    G.bd C = G.inc e ∧ G.IsDoublyWellLinked C := by
  have heg := hC he
  obtain ⟨hgg, hgnot⟩ := mem_compl.mp hg
  have hbd : G.bd C = G.inc e := by
    ext v
    constructor
    · intro hv
      obtain ⟨⟨f, hf, _, hvf⟩, _⟩ := mem_bd.mp hv
      exact hsame f hf ▸ hvf
    · intro hv
      exact mem_bd.mpr ⟨⟨e, he, heg, hv⟩, ⟨g, hgg, hgnot, hginc.symm ▸ hv⟩⟩
  have hcross : ∀ (B : Finset ℕ) (a b : ℕ), a ∈ B → a ∈ G.edges → b ∈ G.edges → b ∉ B →
      G.inc a = G.inc e → G.inc b = G.inc e → G.lam C ≤ G.lam B := by
    intro B a b ha haG hbG hbnot hia hib
    have hsub : G.inc e ⊆ G.bd B := fun v hv =>
      mem_bd.mpr ⟨⟨a, ha, haG, hia.symm ▸ hv⟩, ⟨b, hbG, hbnot, hib.symm ▸ hv⟩⟩
    change (G.bd C).card ≤ (G.bd B).card
    rw [hbd]
    exact Finset.card_le_card hsub
  refine ⟨hbd, ?_, ?_⟩
  · intro B₁ B₂ hu hd
    have hsub₁ : B₁ ⊆ C := hu ▸ Finset.subset_union_left
    have hsub₂ : B₂ ⊆ C := hu ▸ Finset.subset_union_right
    rcases Finset.mem_union.mp (hu.symm ▸ he) with he₁ | he₂
    · exact Or.inl (hcross B₁ e g he₁ heg hgg (fun h => hgnot (hsub₁ h)) rfl hginc)
    · exact Or.inr (hcross B₂ e g he₂ heg hgg (fun h => hgnot (hsub₂ h)) rfl hginc)
  · intro B₁ B₂ hu hd
    have hsub₁ : B₁ ⊆ G.compl C := hu ▸ Finset.subset_union_left
    have hsub₂ : B₂ ⊆ G.compl C := hu ▸ Finset.subset_union_right
    have he₁ : e ∉ B₁ := fun h => (mem_compl.mp (hsub₁ h)).2 he
    have he₂ : e ∉ B₂ := fun h => (mem_compl.mp (hsub₂ h)).2 he
    rw [G.lam_compl]
    rcases Finset.mem_union.mp (hu.symm ▸ hg) with hg₁ | hg₂
    · exact Or.inl (hcross B₁ g e hg₁ hgg heg he₁ hginc rfl)
    · exact Or.inr (hcross B₂ g e hg₂ hgg heg he₂ hginc rfl)

/-- Claim 2 of **Korhonen, Lemma 11.4**: any two hyperedges of a
multiplicity-3 violator give a doubly well-linked split with both sides of size
at least two and boundary order at most the rank. -/
theorem multViolator_pair_chip {G : HGraph ℕ ℕ} {X C : Finset ℕ}
    (hX : G.IsMultViolator 3 X) (hCX : C ⊆ X) (hCcard : C.card = 2) :
    C ⊆ G.edges ∧ 2 ≤ C.card ∧ 2 ≤ (G.compl C).card ∧
      G.IsDoublyWellLinked C ∧ G.lam C ≤ G.rank := by
  obtain ⟨hXE, hXcard, hsame⟩ := hX
  have hCE := hCX.trans hXE
  have hdiff : (X \ C).card = 2 := by rw [Finset.card_sdiff_of_subset hCX, hXcard, hCcard]
  obtain ⟨g, hg⟩ := Finset.card_pos.mp (show 0 < (X \ C).card by omega)
  obtain ⟨hgX, hgC⟩ := Finset.mem_sdiff.mp hg
  have hgCo : g ∈ G.compl C := mem_compl.mpr ⟨hXE hgX, hgC⟩
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  obtain ⟨hbd, hdwl⟩ := doublyWellLinked_of_equal_inc_with_copy hCE he hgCo
    (fun f hf => hsame f (hCX hf) e (hCX he)) (hsame g hgX e (hCX he))
  refine ⟨hCE, by omega, ?_, hdwl, ?_⟩
  · have hsub : X \ C ⊆ G.compl C := fun f hf =>
      mem_compl.mpr ⟨hXE (Finset.mem_sdiff.mp hf).1, (Finset.mem_sdiff.mp hf).2⟩
    have := Finset.card_le_card hsub
    omega
  · change (G.bd C).card ≤ G.rank
    rw [hbd]
    exact Finset.le_sup (f := fun f => (G.inc f).card) (hCE he)

end MinorDecomp.HGraph
