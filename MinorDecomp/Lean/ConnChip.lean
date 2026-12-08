module

public import MinorDecomp.Lean.TangleLemmas
public import MinorDecomp.Lean.WellLinked
import MinorDecomp.Wram.FastArithHook

/-!
# Connchips and tangle-unbreakable torsos (Korhonen, Section 11, mathematics)

This file formalizes the mathematical lemmas of Section 11 of Korhonen,
*Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*,
arXiv:2411.02658v1:

* `HGraph.IsConnChip`: an `(s, k)`-connchip of a hypergraph `G`.
* **Lemma 11.1** (`lem:nokchipsimpliesktangunbrk`, `HGraph.isTangleUnbreakable_of_no_connChips`):
  an `(s, k)`-unbreakable hypergraph with no `(s, k)`-connchips is `k`-tangle-unbreakable.
* **Lemma 11.3** (`lem:conchipdwlinduction12`, `HGraph.isConnChip_of_contractSet`):
  for a doubly well-linked separation `(A, Ā)`, any `(s, k)`-connchip of `G ◁ A` not containing
  `e_A` expands to an `(s, k)`-connchip of `G`.
-/

@[expose] public section

namespace MinorDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

namespace HGraph

/-- An *`(s, k)`-connchip* of a hypergraph `G` (Korhonen, Section 11): a set `C ⊆ E(G)` such that
`λ(C) < k`, `|C| ≥ 2`, `|C̄| ≥ 2`, `|V(C)| ≤ s`, `C` is internally connected, and `(C, C̄)` is
doubly well-linked. -/
def IsConnChip (G : HGraph V E) (s k : ℕ) (C : Finset E) : Prop :=
  C ⊆ G.edges ∧ G.lam C < k ∧ 2 ≤ C.card ∧ 2 ≤ (G.compl C).card ∧
  (G.edgeVerts C).card ≤ s ∧ G.IsInternallyConnected C ∧ G.IsDoublyWellLinked C

/-- **Korhonen, Lemma 11.1 (`lem:nokchipsimpliesktangunbrk`):**
> If a hypergraph `G` is `(s, k)`-unbreakable and does not have any `(s, k)`-connchips, then `G`
> is `k`-tangle-unbreakable. -/
theorem isTangleUnbreakable_of_no_connChips {G : HGraph V E} {s k : ℕ}
    (hunbr : G.IsUnbreakable s k)
    (hno : ∀ C : Finset E, ¬ G.IsConnChip s k C) :
    G.IsTangleUnbreakable k := by
  intro A k₁ k₂ 𝒯₁ 𝒯₂ hdist
  by_contra hlt; push Not at hlt
  obtain ⟨C, k₁', k₂', 𝒯₁', 𝒯₂', hCdist, hClam, hCcard, hCdwl, hCic⟩ :=
    exists_nice_distinguisher ⟨A, k₁, k₂, 𝒯₁, 𝒯₂, hdist, hlt⟩
  obtain ⟨hC, h𝒯₁', h𝒯₂', hC1, hCc2⟩ := hCdist
  have hC2 : 2 ≤ C.card := by
    by_contra hlt2; push Not at hlt2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : C.card ≤ 1) with h0 | h1
    · have hemp : C = ∅ := Finset.card_eq_zero.mp h0
      rw [hemp, compl_empty] at hCc2
      exact h𝒯₂'.no_cover hCc2 hCc2 hCc2 (by simp)
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
      exact h𝒯₂'.no_cosingleton (hC (Finset.mem_singleton_self e)) hCc2
  have hCc2_card : 2 ≤ (G.compl C).card := by
    by_contra hlt2; push Not at hlt2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (G.compl C).card ≤ 1) with h0 | h1
    · have hemp : G.compl C = ∅ := Finset.card_eq_zero.mp h0
      have hCeq : C = G.edges := by
        rw [← G.compl_compl hC, hemp, compl_empty]
      rw [hCeq] at hC1
      exact h𝒯₁'.no_cover hC1 hC1 hC1 (by simp)
    · obtain ⟨e, heq⟩ := Finset.card_eq_one.mp h1
      have heG : e ∈ G.edges := G.compl_subset C (heq ▸ Finset.mem_singleton_self e)
      have hCeq : C = G.compl {e} := by rw [← heq, G.compl_compl hC]
      rw [hCeq] at hC1
      exact h𝒯₁'.no_cosingleton heG hC1
  have hVC_le : (G.edgeVerts C).card ≤ s := by
    have h1 : G.edgeVerts C ∩ G.verts = G.edgeVerts C :=
      Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts hC)
    have h2 : G.edgeVerts (G.compl C) ∩ G.verts = G.edgeVerts (G.compl C) :=
      Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts (G.compl_subset C))
    rcases hunbr C hC hClam with ha | hb
    · rw [h1] at ha; omega
    · rw [h2] at hb; omega
  exact hno C ⟨hC, hClam, hC2, hCc2_card, hVC_le, hCic, hCdwl⟩

/-- **Korhonen, Lemma 11.3 (`lem:conchipdwlinduction12`):**
> Let `G` be a hypergraph, `s ≥ k ≥ 1` integers, and `(A, Ā)` a doubly well-linked separation of `G`.
> If `C ⊆ E(G ◁ A)` is an `(s, k)`-connchip of `G ◁ A` and `e_A ∉ C`, then `C ▷ A` is an
> `(s, k)`-connchip of `G`. -/
theorem isConnChip_of_contractSet {G : HGraph V E} {s k : ℕ} {A : Finset E}
    {C : Finset (Option E)} (hA : A ⊆ G.edges) (hAne : A.Nonempty)
    (hAdwl : G.IsDoublyWellLinked A)
    (hCchip : (G.contractSet A).IsConnChip s k C) (hnone : none ∉ C) :
    G.IsConnChip s k (expandSet A C) := by
  classical
  obtain ⟨hCsub, hClam, hC2, hCc2, hCV, hCic, hCwl, hCcwl⟩ := hCchip
  have hexp_sub : expandSet A C ⊆ G.edges := expandSet_subset_edges hA hCsub
  have him : ∀ X ⊆ expandSet A C, X.image some ⊆ C ∧ expandSet A (X.image some) = X := by
    intro X hX
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      rcases mem_expandSet.mp (hX he) with ⟨h, _⟩ | hs
      · exact (hnone h).elim
      · exact hs
    · ext e
      simp only [mem_expandSet, Finset.mem_image]
      constructor
      · rintro (⟨⟨e', _, h⟩, _⟩ | ⟨e', he', h⟩)
        · exact (Option.some_ne_none e' h).elim
        · cases h; exact he'
      · intro he; exact Or.inr ⟨e, he, rfl⟩
  have hC_eq_img : (expandSet A C).image some = C := by
    apply Finset.Subset.antisymm (him _ (Finset.Subset.refl _)).1
    intro y hy
    cases y with
    | none => exact (hnone hy).elim
    | some e => exact Finset.mem_image_of_mem some (mem_expandSet.mpr (Or.inr hy))
  have hcard_exp : (expandSet A C).card = C.card := by
    calc (expandSet A C).card
        = ((expandSet A C).image some).card :=
            (Finset.card_image_of_injective _ (Option.some_injective E)).symm
      _ = C.card := congrArg Finset.card hC_eq_img
  have hcompl_eq : G.compl (expandSet A C) = expandSet A ((G.contractSet A).compl C) := by
    rw [expandSet_compl hA hCsub]
  have hCc_card : 2 ≤ (G.compl (expandSet A C)).card := by
    rw [hcompl_eq]
    have hnone_in : none ∈ (G.contractSet A).compl C :=
      mem_compl.mpr ⟨G.none_mem_contractSet A, hnone⟩
    obtain ⟨e₁, he₁A⟩ := hAne
    have hne_er : (((G.contractSet A).compl C).erase none).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have h1 := Finset.card_erase_add_one hnone_in
      rw [hemp, Finset.card_empty] at h1; omega
    obtain ⟨y, hy⟩ := hne_er
    cases y with
    | none => exact ((Finset.mem_erase.mp hy).1 rfl).elim
    | some e₂ =>
      have he₂Cc := Finset.mem_of_mem_erase hy
      have he₂NotA : e₂ ∉ A := (mem_compl.mp (some_mem_contractSet.mp ((G.contractSet A).compl_subset C he₂Cc))).2
      have hne : e₁ ≠ e₂ := fun h => he₂NotA (h ▸ he₁A)
      exact Finset.one_lt_card.mpr ⟨e₁, mem_expandSet.mpr (Or.inl ⟨hnone_in, he₁A⟩),
        e₂, mem_expandSet.mpr (Or.inr he₂Cc), hne⟩
  have hV_eq : G.edgeVerts (expandSet A C) = (G.contractSet A).edgeVerts C := by
    ext v
    simp only [mem_edgeVerts, mem_expandSet]
    constructor
    · rintro ⟨e, ⟨h, _⟩ | hs, hve⟩
      · exact (hnone h).elim
      · exact ⟨some e, hs, hve⟩
    · rintro ⟨y, hy, hvy⟩
      cases y with
      | none => exact (hnone hy).elim
      | some e => exact ⟨e, Or.inr hy, hvy⟩
  have hic_exp : G.IsInternallyConnected (expandSet A C) := by
    refine ⟨?_, fun B₁ B₂ hu hdisj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
    · obtain ⟨y, hy⟩ := hCic.1
      cases y with
      | none => exact (hnone hy).elim
      | some e => exact ⟨e, mem_expandSet.mpr (Or.inr hy)⟩
    · obtain ⟨h1sub, h1exp⟩ := him B₁ (hu ▸ Finset.subset_union_left)
      obtain ⟨h2sub, h2exp⟩ := him B₂ (hu ▸ Finset.subset_union_right)
      have hCu : B₁.image some ∪ B₂.image some = C := by
        apply Finset.Subset.antisymm (Finset.union_subset h1sub h2sub)
        intro y hy
        cases y with
        | none => exact (hnone hy).elim
        | some e =>
          rcases Finset.mem_union.mp (hu.symm ▸ mem_expandSet.mpr (Or.inr hy)) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem some h)
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem some h)
      have hdisj' : Disjoint (B₁.image some) (B₂.image some) :=
        Finset.disjoint_left.mpr fun _ ha hb => by
          obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨b, hb', h⟩ := Finset.mem_image.mp hb
          cases h; exact Finset.disjoint_left.mp hdisj ha' hb'
      exact hCic.2 (B₁.image some) (B₂.image some) hCu hdisj' (h1.image some) (h2.image some)
        ⟨by rw [bd_contractSet hA (h1sub.trans hCsub), bd_contractSet hA hCsub, h1exp]; exact hb1,
         by rw [bd_contractSet hA (h2sub.trans hCsub), bd_contractSet hA hCsub, h2exp]; exact hb2⟩
  have hCwl_G : G.IsWellLinked (expandSet A C) :=
    isWellLinked_expandSet hA hAdwl.1 hCsub hCwl
  have hCcwl_G : G.IsWellLinked (G.compl (expandSet A C)) := by
    rw [hcompl_eq]
    exact isWellLinked_expandSet hA hAdwl.1 ((G.contractSet A).compl_subset C) hCcwl
  exact ⟨hexp_sub, by rwa [← lam_contractSet hA hCsub], hcard_exp ▸ hC2, hCc_card,
    hV_eq ▸ hCV, hic_exp, hCwl_G, hCcwl_G⟩

end HGraph

end MinorDecomp
