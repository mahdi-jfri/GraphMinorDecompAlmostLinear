module

public import MinorDecomp.Lean.Tangle
import MinorDecomp.Lean.TangleLemmas
import MinorDecomp.Wram.FastArithHook

/-!
# Gluing two tangle-unbreakable sides (Korhonen, Section 12)

Main Lemma 4.6 (`the:highlevel:decreaseadhesion`) contracts the edges of a superbranch
decomposition whose internal separations have order `≥ k`. Contracting one such edge `uv` glues
the torsos of `u` and `v` into one torso along a separation of order `≥ k`. Korhonen proves that
the new torso stays `k`-tangle-unbreakable by Lemma 12.1 (`lem:decomptangleunbrimpliestangunbr`),
applied to the decomposition of the new torso with the two internal nodes `u` and `v`. This file
proves that case of Lemma 12.1 directly, as `isTangleUnbreakable_of_contractSet`:

> Let `X` be a mixed-`k`-well-linked set of edges of `G` with `λ(X) ≥ k`. If `G ◁ X` and `G ◁ X̄`
> are `k`-tangle-unbreakable, then so is `G`.

The proof follows the proof of Lemma 12.1. A separation of order `< k` that distinguishes two
tangles is first uncrossed with `X` by Lemma 6.21. The new separation contains `X` or `X̄`, so it
is a separation of `G ◁ X` or of `G ◁ X̄`, and the two tangles project to tangles of that
contraction (`IsTangle.projectContract`, the claim in the proof of Lemma 12.1).

The file also proves two tools that the contraction step uses:

* `IsTangleUnbreakable.relabel`: tangle-unbreakability does not depend on the names of the
  edges.
* `SuperbranchDecomp.isMixedKWellLinked_torso`: a set of edges of a torso is mixed-`k`-well-linked
  in the torso when its expansion is mixed-`k`-well-linked in `G`.
-/

public section

namespace MinorDecomp

namespace HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-! ## Projecting a tangle to a contraction -/

/-- **The claim in the proof of Korhonen, Lemma 12.1**, for one contracted set. Let `𝒯` be a
tangle of `G` of order `d` and `X ⊆ E(G)` with `λ(X) ≥ d`. Then the sets `B` of edges of `G ◁ X`
whose expansion `B ▷ X` is in `𝒯` form a tangle of `G ◁ X` of order `d`. -/
private lemma IsTangle.projectContract {G : HGraph V E} {X : Finset E} (hX : X ⊆ G.edges) {d : ℕ}
    {𝒯 : Set (Finset E)} (h𝒯 : G.IsTangle d 𝒯) (hd : d ≤ G.lam X) :
    (G.contractSet X).IsTangle d
      {B | B ⊆ (G.contractSet X).edges ∧ expandSet X B ∈ 𝒯} where
  subset_edges _ h := h.1
  order_lt B h := by
    rw [lam_contractSet hX h.1]
    exact h𝒯.order_lt h.2
  orient B hB hlam := by
    rw [lam_contractSet hX hB] at hlam
    rcases h𝒯.orient (expandSet_subset_edges hX hB) hlam with h1 | h2
    · exact Or.inl ⟨hB, h1⟩
    · exact Or.inr ⟨compl_subset _ _, by rw [expandSet_compl hX hB]; exact h2⟩
  no_cover B₁ B₂ B₃ h₁ h₂ h₃ hcov := by
    refine h𝒯.no_cover h₁.2 h₂.2 h₃.2 ?_
    rw [← expandSet_union, ← expandSet_union, hcov, expandSet_edges hX]
  no_cosingleton e he h := by
    have hsub : ({e} : Finset (Option E)) ⊆ (G.contractSet X).edges :=
      Finset.singleton_subset_iff.mpr he
    have hmem := h.2
    rw [expandSet_compl hX hsub] at hmem
    cases e with
    | none =>
      rw [expandSet_singleton_none] at hmem
      have := h𝒯.order_lt hmem
      rw [lam_compl] at this
      omega
    | some e =>
      rw [expandSet_singleton_some] at hmem
      exact h𝒯.no_cosingleton (mem_compl.mp (some_mem_contractSet.mp he)).1 hmem

/-! ## Gluing two sides -/

/-- **Korhonen, Lemma 12.1 (`lem:decomptangleunbrimpliestangunbr`) for two internal nodes.** Let
`X ⊆ E(G)` be mixed-`k`-well-linked with `λ(X) ≥ k`. If `G ◁ X` and `G ◁ X̄` are
`k`-tangle-unbreakable, then `G` is `k`-tangle-unbreakable. -/
theorem isTangleUnbreakable_of_contractSet {G : HGraph V E} {k : ℕ} {X : Finset E}
    (hX : X ⊆ G.edges) (hk : k ≤ G.lam X) (hmix : G.IsMixedKWellLinked k X)
    (h₁ : (G.contractSet X).IsTangleUnbreakable k)
    (h₂ : (G.contractSet (G.compl X)).IsTangleUnbreakable k) :
    G.IsTangleUnbreakable k := by
  intro A k₁ k₂ 𝒯₁ 𝒯₂ hdist
  by_contra hlt
  push Not at hlt
  -- Lemma 6.21 uncrosses `A` with `X`.
  obtain ⟨A', B', -, hB', k₁', k₂', 𝒯₁', 𝒯₂', hd', hle⟩ :=
    hdist.uncross_mixedKWellLinked hlt hX hmix
  obtain ⟨hCsub, ht₁, ht₂, hC₁, hC₂⟩ := hd'
  have hB'sub : B' ⊆ G.edges := hB'.elim (fun h => h ▸ hX) (fun h => h ▸ G.compl_subset X)
  have hB'lam : G.lam B' = G.lam X :=
    hB'.elim (fun h => by rw [h]) (fun h => by rw [h, G.lam_compl])
  have hunb : (G.contractSet B').IsTangleUnbreakable k :=
    hB'.elim (fun h => h ▸ h₁) (fun h => h ▸ h₂)
  -- Truncate both tangles to order `λ(A' ∪ B') + 1 ≤ k`.
  have hd₁ : G.lam (A' ∪ B') + 1 ≤ k₁' := ht₁.order_lt hC₁
  have hd₂ : G.lam (A' ∪ B') + 1 ≤ k₂' := by
    have := ht₂.order_lt hC₂; rwa [G.lam_compl] at this
  have hdk : G.lam (A' ∪ B') + 1 ≤ G.lam B' := by omega
  have hP₁ := (ht₁.truncation_isTangle hd₁).projectContract hB'sub hdk
  have hP₂ := (ht₂.truncation_isTangle hd₂).projectContract hB'sub hdk
  -- The separation `A' ∪ B'` contains `B'`, so it comes from a separation of `G ◁ B'`.
  let Cs : Finset (Option E) := insert none ((G.compl B' ∩ (A' ∪ B')).image some)
  have hCs_sub : Cs ⊆ (G.contractSet B').edges := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact none_mem_contractSet G B'
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact some_mem_contractSet.mpr (Finset.mem_inter.mp he).1
  have hsome : ∀ e, some e ∈ Cs ↔ e ∈ G.compl B' ∩ (A' ∪ B') := fun e =>
    ⟨fun h => by
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp
        ((Finset.mem_insert.mp h).resolve_left (by simp))
      exact Option.some.inj hxe ▸ hx,
     fun h => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)⟩
  have hCs_exp : expandSet B' Cs = A' ∪ B' := by
    ext e
    rw [mem_expandSet, hsome]
    have hnone : none ∈ Cs := Finset.mem_insert_self _ _
    constructor
    · rintro (⟨_, heB⟩ | he)
      · exact Finset.mem_union_right _ heB
      · exact (Finset.mem_inter.mp he).2
    · intro he
      by_cases heB : e ∈ B'
      · exact Or.inl ⟨hnone, heB⟩
      · exact Or.inr (Finset.mem_inter.mpr ⟨mem_compl.mpr ⟨hCsub he, heB⟩, he⟩)
  have hdist' : (G.contractSet B').Distinguishes Cs (G.lam (A' ∪ B') + 1)
      (G.lam (A' ∪ B') + 1)
      {B | B ⊆ (G.contractSet B').edges ∧
        expandSet B' B ∈ G.truncation 𝒯₁' (G.lam (A' ∪ B') + 1)}
      {B | B ⊆ (G.contractSet B').edges ∧
        expandSet B' B ∈ G.truncation 𝒯₂' (G.lam (A' ∪ B') + 1)} := by
    refine ⟨hCs_sub, hP₁, hP₂, ⟨hCs_sub, ?_⟩, ⟨compl_subset _ _, ?_⟩⟩
    · rw [hCs_exp]; exact ⟨hC₁, Nat.lt_succ_self _⟩
    · rw [expandSet_compl hB'sub hCs_sub, hCs_exp]
      exact ⟨hC₂, by rw [G.lam_compl]; exact Nat.lt_succ_self _⟩
  have := hunb _ _ _ _ _ hdist'
  rw [lam_contractSet hB'sub hCs_sub, hCs_exp] at this
  omega

/-! ## Renaming the edges -/

section Relabel

variable {E' : Type*} [DecidableEq E'] {H : HGraph V E} {H' : HGraph V E'} {f : E → E'}

omit [DecidableEq E] in
private lemma relabel_edgeVerts (hinc : ∀ e ∈ H.edges, H'.inc (f e) = H.inc e)
    {B : Finset E} (hB : B ⊆ H.edges) : H'.edgeVerts (B.image f) = H.edgeVerts B := by
  ext x
  simp only [mem_edgeVerts, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
    exact ⟨e, he, by rwa [hinc e (hB he)] at hx⟩
  · rintro ⟨e, he, hx⟩
    exact ⟨f e, ⟨e, he, rfl⟩, by rwa [hinc e (hB he)]⟩

omit [DecidableEq V] in
private lemma relabel_compl (hinj : Set.InjOn f H.edges) (hedges : H'.edges = H.edges.image f)
    {B : Finset E} (hB : B ⊆ H.edges) : H'.compl (B.image f) = (H.compl B).image f := by
  ext y
  simp only [mem_compl, hedges, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hnot⟩
    exact ⟨e, ⟨he, fun heB => hnot ⟨e, heB, rfl⟩⟩, rfl⟩
  · rintro ⟨e, ⟨he, heB⟩, rfl⟩
    refine ⟨⟨e, he, rfl⟩, ?_⟩
    rintro ⟨e', he', heq⟩
    exact heB (hinj (hB he') he heq ▸ he')

private lemma relabel_lam (hinj : Set.InjOn f H.edges) (hedges : H'.edges = H.edges.image f)
    (hinc : ∀ e ∈ H.edges, H'.inc (f e) = H.inc e) {B : Finset E} (hB : B ⊆ H.edges) :
    H'.lam (B.image f) = H.lam B := by
  have hB' : B.image f ⊆ H'.edges := by rw [hedges]; exact Finset.image_subset_image hB
  unfold lam
  rw [H'.bd_eq_inter hB', H.bd_eq_inter hB, relabel_compl hinj hedges hB,
    relabel_edgeVerts hinc hB, relabel_edgeVerts hinc (H.compl_subset B)]

/-- **Tangle-unbreakability does not depend on the names of the edges.** Let `f` map the edges
of `H` one-to-one onto the edges of `H'`, keeping the vertex set of each edge. If `H` is
`k`-tangle-unbreakable, then so is `H'`. -/
theorem IsTangleUnbreakable.relabel {k : ℕ} (hinj : Set.InjOn f H.edges)
    (hedges : H'.edges = H.edges.image f) (hinc : ∀ e ∈ H.edges, H'.inc (f e) = H.inc e)
    (hH : H.IsTangleUnbreakable k) : H'.IsTangleUnbreakable k := by
  classical
  intro A' k₁ k₂ 𝒯₁ 𝒯₂ hdist
  obtain ⟨hA', ht₁, ht₂, hA₁, hA₂⟩ := hdist
  -- Pull the separation and the tangles back along `f`.
  let A : Finset E := H.edges.filter (fun e => f e ∈ A')
  have hAsub : A ⊆ H.edges := Finset.filter_subset _ _
  have hAimg : A.image f = A' := by
    ext y
    simp only [A, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨_, he⟩, rfl⟩; exact he
    · intro hy
      have hy' := hA' hy
      rw [hedges, Finset.mem_image] at hy'
      obtain ⟨e, he, rfl⟩ := hy'
      exact ⟨e, ⟨he, hy⟩, rfl⟩
  have himg_sub : ∀ B ⊆ H.edges, B.image f ⊆ H'.edges := fun B hB => by
    rw [hedges]; exact Finset.image_subset_image hB
  have hpull : ∀ {k' : ℕ} {𝒯' : Set (Finset E')}, H'.IsTangle k' 𝒯' →
      H.IsTangle k' {B | B ⊆ H.edges ∧ B.image f ∈ 𝒯'} := fun {k'} {𝒯'} ht => {
    subset_edges := fun _ h => h.1
    order_lt := fun B h => by
      rw [← relabel_lam hinj hedges hinc h.1]; exact ht.order_lt h.2
    orient := fun B hB hlam => by
      rw [← relabel_lam hinj hedges hinc hB] at hlam
      rcases ht.orient (himg_sub B hB) hlam with h1 | h2
      · exact Or.inl ⟨hB, h1⟩
      · exact Or.inr ⟨H.compl_subset B, by rwa [relabel_compl hinj hedges hB] at h2⟩
    no_cover := fun B₁ B₂ B₃ h₁ h₂ h₃ hcov => by
      refine ht.no_cover h₁.2 h₂.2 h₃.2 ?_
      rw [← Finset.image_union, ← Finset.image_union, hcov, hedges]
    no_cosingleton := fun e he h => by
      have hmem := h.2
      rw [← relabel_compl hinj hedges (Finset.singleton_subset_iff.mpr he),
        Finset.image_singleton] at hmem
      exact ht.no_cosingleton (by rw [hedges]; exact Finset.mem_image_of_mem f he) hmem }
  have hdist' : H.Distinguishes A k₁ k₂ {B | B ⊆ H.edges ∧ B.image f ∈ 𝒯₁}
      {B | B ⊆ H.edges ∧ B.image f ∈ 𝒯₂} :=
    ⟨hAsub, hpull ht₁, hpull ht₂, ⟨hAsub, by rw [hAimg]; exact hA₁⟩,
      ⟨H.compl_subset A, by rw [← relabel_compl hinj hedges hAsub, hAimg]; exact hA₂⟩⟩
  have := hH _ _ _ _ _ hdist'
  rwa [← relabel_lam hinj hedges hinc hAsub, hAimg] at this

end Relabel

end HGraph

/-! ## Well-linkedness in a torso -/

namespace SuperbranchDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : HGraph V E}

omit [DecidableEq V] in
private lemma expandTorso_union (𝒯 : SuperbranchDecomp G) (t : 𝒯.ι) (B₁ B₂ : Finset 𝒯.ι) :
    𝒯.expandTorso t (B₁ ∪ B₂) = 𝒯.expandTorso t B₁ ∪ 𝒯.expandTorso t B₂ := by
  unfold expandTorso
  rw [Finset.union_inter_distrib_right, Finset.union_biUnion]

omit [DecidableEq V] in
private lemma expandTorso_disjoint (𝒯 : SuperbranchDecomp G) (t : 𝒯.ι) {B₁ B₂ : Finset 𝒯.ι}
    (h : Disjoint B₁ B₂) : Disjoint (𝒯.expandTorso t B₁) (𝒯.expandTorso t B₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨s₁, hs₁, he₁⟩ := Finset.mem_biUnion.mp he₁
  obtain ⟨s₂, hs₂, he₂⟩ := Finset.mem_biUnion.mp he₂
  rw [Finset.mem_inter] at hs₁ hs₂
  have hne : s₁ ≠ s₂ := fun heq => Finset.disjoint_left.mp h hs₁.1 (heq ▸ hs₂.1)
  exact Finset.disjoint_left.mp (𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp hs₁.2)
    (𝒯.mem_nbr.mp hs₂.2) hne) he₁ he₂

/-- A set of edges of a torso is well-linked in the torso when its expansion is well-linked in
`G`, because the expansion keeps the order of every set and turns bipartitions into
bipartitions. -/
private lemma isWellLinked_torso (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t)
    {A : Finset 𝒯.ι} (hA : A ⊆ (𝒯.torso t).edges) (h : G.IsWellLinked (𝒯.expandTorso t A)) :
    (𝒯.torso t).IsWellLinked A := by
  intro B₁ B₂ hu hdisj
  have h₁ : B₁ ⊆ (𝒯.torso t).edges := (hu ▸ Finset.subset_union_left).trans hA
  have h₂ : B₂ ⊆ (𝒯.torso t).edges := (hu ▸ Finset.subset_union_right).trans hA
  rw [𝒯.lam_torso ht hA, 𝒯.lam_torso ht h₁, 𝒯.lam_torso ht h₂]
  exact h _ _ (by rw [← 𝒯.expandTorso_union, hu]) (𝒯.expandTorso_disjoint t hdisj)

/-- The version of `isWellLinked_torso` for `k`-well-linked sets. -/
private lemma isKWellLinked_torso (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t)
    {k : ℕ} {A : Finset 𝒯.ι} (hA : A ⊆ (𝒯.torso t).edges)
    (h : G.IsKWellLinked k (𝒯.expandTorso t A)) : (𝒯.torso t).IsKWellLinked k A := by
  intro B₁ B₂ hu hdisj
  have h₁ : B₁ ⊆ (𝒯.torso t).edges := (hu ▸ Finset.subset_union_left).trans hA
  have h₂ : B₂ ⊆ (𝒯.torso t).edges := (hu ▸ Finset.subset_union_right).trans hA
  rw [𝒯.lam_torso ht hA, 𝒯.lam_torso ht h₁, 𝒯.lam_torso ht h₂]
  exact h _ _ (by rw [← 𝒯.expandTorso_union, hu]) (𝒯.expandTorso_disjoint t hdisj)

/-- A set of edges of a torso is mixed-`k`-well-linked in the torso when its expansion is
mixed-`k`-well-linked in `G`. The expansion of the complement in the torso is the complement of
the expansion (`expandTorso_compl`). -/
lemma isMixedKWellLinked_torso (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t)
    {k : ℕ} {A : Finset 𝒯.ι} (hA : A ⊆ (𝒯.torso t).edges)
    (h : G.IsMixedKWellLinked k (𝒯.expandTorso t A)) : (𝒯.torso t).IsMixedKWellLinked k A := by
  have hc := HGraph.compl_subset (𝒯.torso t) A
  have hexp := 𝒯.expandTorso_compl ht hA
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨𝒯.isWellLinked_torso ht hA h₁, 𝒯.isKWellLinked_torso ht hc (hexp ▸ h₂)⟩
  · exact Or.inr ⟨𝒯.isWellLinked_torso ht hc (hexp ▸ h₁), 𝒯.isKWellLinked_torso ht hA h₂⟩

end SuperbranchDecomp

end MinorDecomp
