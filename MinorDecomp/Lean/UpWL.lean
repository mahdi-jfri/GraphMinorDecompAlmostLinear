module

public import MinorDecomp.Lean.WellLinked
public import MinorDecomp.Lean.Linkedness
public import MinorDecomp.Lean.Superbranch
import MinorDecomp.Wram.FastArithHook

/-!
# Mixed-`k`-well-linked decomposition (Korhonen, Section 10, mathematics)

This file formalizes the mathematical lemmas of Section 10 of Korhonen,
*Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*,
arXiv:2411.02658v1:

* **Lemma 10.2** (`lem:colsetslinkedargument`, `SuperbranchDecomp.expandTorso_kWellLinked_and_compl_wellLinked`):
  given an internal node `t` whose incident sides `ℒ(ut⃗)` are `k`-better-linked and one neighbour
  `x` with `ℒ(xt⃗)` well-linked, a partition `(C₁, …, C_h)` of `E(torso(t)) \ {e_x}` into
  `k`-well-linked sets with `C̄_i` linked into `{e_x}` and `λ(C_i) < k` for `i < h` expands to
  `k`-well-linked sets `C_i ▷ 𝒯` with well-linked complements `C̄_i ▷ 𝒯` in `G`.
* **Lemma 10.3** (`lem:multipvioldwl`, `SuperbranchDecomp.expandTorso_isDoublyWellLinked_of_isMultViolator`):
  if all but at most one neighbour `v ∈ N_T(t)` has `ℒ(vt⃗)` well-linked, and `X` is a
  multiplicity-3-violator in `torso(t)`, then any 2-element subset `C ⊆ X` expands to a doubly
  well-linked separation `(C ▷ 𝒯, C̄ ▷ 𝒯)` of `G`.
-/

@[expose] public section

namespace MinorDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

namespace SuperbranchDecomp

/-! ## Helper: simultaneous contraction of a pairwise-disjoint family of edge sets -/

private def contractPieces (G : HGraph V E) {ι : Type*} [DecidableEq ι]
    (P : ι → Finset E) (rem : Finset ι) : HGraph V (E ⊕ ι) :=
  { edges := (G.edges \ rem.biUnion P).image Sum.inl ∪ rem.image Sum.inr
    inc := fun y => match y with
      | Sum.inl e => G.inc e
      | Sum.inr j => G.bd (P j) }

private def expandPieces (G : HGraph V E) {ι : Type*} [DecidableEq ι]
    (P : ι → Finset E) (rem : Finset ι) (X : Finset (E ⊕ ι)) : Finset E :=
  ((G.edges \ rem.biUnion P).filter fun e => Sum.inl e ∈ X) ∪
  (rem.filter fun j => Sum.inr j ∈ X).biUnion P

private lemma contractPieces_bd {G : HGraph V E} {ι : Type*} [DecidableEq ι]
    {P : ι → Finset E} {rem : Finset ι}
    (hdisj : ∀ j₁ ∈ rem, ∀ j₂ ∈ rem, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    {X : Finset (E ⊕ ι)} (_hX : X ⊆ (contractPieces G P rem).edges) :
    (contractPieces G P rem).bd X = G.bd (expandPieces G P rem X) := by
  classical
  ext v; simp only [HGraph.mem_bd]
  have hmem : ∀ e ∈ G.edges, e ∈ expandPieces G P rem X ↔
      (e ∉ rem.biUnion P ∧ Sum.inl e ∈ X) ∨
      (∃ j ∈ rem, Sum.inr j ∈ X ∧ e ∈ P j) := by
    intro e heG
    simp only [expandPieces, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_biUnion, heG, true_and]
    tauto
  constructor
  · rintro ⟨⟨x₁, hx₁X, hx₁H, hv₁⟩, ⟨x₂, hx₂H, hx₂not, hv₂⟩⟩
    have he₁ : ∃ e₁ ∈ expandPieces G P rem X, e₁ ∈ G.edges ∧ v ∈ G.inc e₁ := by
      cases x₁ with
      | inl e =>
        have he : e ∈ G.edges \ rem.biUnion P := by
          rcases Finset.mem_union.mp hx₁H with h | h
          · obtain ⟨e', he', h'⟩ := Finset.mem_image.mp h; cases h'; exact he'
          · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h; cases h'
        exact ⟨e, (hmem e (Finset.mem_sdiff.mp he).1).mpr
          (Or.inl ⟨(Finset.mem_sdiff.mp he).2, hx₁X⟩), (Finset.mem_sdiff.mp he).1, hv₁⟩
      | inr j =>
        have hj : j ∈ rem := by
          rcases Finset.mem_union.mp hx₁H with h | h
          · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h; cases h'
          · obtain ⟨j', hj', h'⟩ := Finset.mem_image.mp h; cases h'; exact hj'
        obtain ⟨⟨e, hej, heG, hve⟩, _⟩ := HGraph.mem_bd.mp hv₁
        exact ⟨e, (hmem e heG).mpr (Or.inr ⟨j, hj, hx₁X, hej⟩), heG, hve⟩
    have he₂ : ∃ e₂ ∈ G.edges, e₂ ∉ expandPieces G P rem X ∧ v ∈ G.inc e₂ := by
      cases x₂ with
      | inl e =>
        have he : e ∈ G.edges \ rem.biUnion P := by
          rcases Finset.mem_union.mp hx₂H with h | h
          · obtain ⟨e', he', h'⟩ := Finset.mem_image.mp h; cases h'; exact he'
          · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h; cases h'
        refine ⟨e, (Finset.mem_sdiff.mp he).1, fun hm => ?_, hv₂⟩
        rcases (hmem e (Finset.mem_sdiff.mp he).1).mp hm with ⟨_, h⟩ | ⟨j, hj, _, hej⟩
        · exact hx₂not h
        · exact (Finset.mem_sdiff.mp he).2 (Finset.mem_biUnion.mpr ⟨j, hj, hej⟩)
      | inr j =>
        have hj : j ∈ rem := by
          rcases Finset.mem_union.mp hx₂H with h | h
          · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h; cases h'
          · obtain ⟨j', hj', h'⟩ := Finset.mem_image.mp h; cases h'; exact hj'
        obtain ⟨⟨e, hej, heG, hve⟩, _⟩ := HGraph.mem_bd.mp hv₂
        refine ⟨e, heG, fun hm => ?_, hve⟩
        rcases (hmem e heG).mp hm with ⟨hnot, _⟩ | ⟨j', hj', hx', hej'⟩
        · exact hnot (Finset.mem_biUnion.mpr ⟨j, hj, hej⟩)
        · have hjeq : j = j' := by
            by_contra hne; exact Finset.disjoint_left.mp (hdisj j hj j' hj' hne) hej hej'
          exact hx₂not (hjeq ▸ hx')
    exact ⟨he₁, he₂⟩
  · rintro ⟨⟨e₁, he₁X, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notX, hv₂⟩⟩
    have hx₁ : ∃ x₁ ∈ X, x₁ ∈ (contractPieces G P rem).edges ∧ v ∈ (contractPieces G P rem).inc x₁ := by
      rcases (hmem e₁ he₁G).mp he₁X with ⟨hnot, hx⟩ | ⟨j, hj, hx, hej⟩
      · exact ⟨Sum.inl e₁, hx, Finset.mem_union_left _
          (Finset.mem_image_of_mem Sum.inl (Finset.mem_sdiff.mpr ⟨he₁G, hnot⟩)), hv₁⟩
      · have hv_bd : v ∈ G.bd (P j) :=
          HGraph.mem_bd.mpr ⟨⟨e₁, hej, he₁G, hv₁⟩,
            ⟨e₂, he₂G, fun h2 => he₂notX ((hmem e₂ he₂G).mpr (Or.inr ⟨j, hj, hx, h2⟩)), hv₂⟩⟩
        exact ⟨Sum.inr j, hx, Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr hj), hv_bd⟩
    have hx₂ : ∃ x₂ ∈ (contractPieces G P rem).edges, x₂ ∉ X ∧ v ∈ (contractPieces G P rem).inc x₂ := by
      by_cases he₂rem : e₂ ∈ rem.biUnion P
      · obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp he₂rem
        have hxnot : Sum.inr j ∉ X := fun h =>
          he₂notX ((hmem e₂ he₂G).mpr (Or.inr ⟨j, hj, h, hej⟩))
        have hv_bd : v ∈ G.bd (P j) := by
          have he₁not : e₁ ∉ P j := by
            intro h1
            rcases (hmem e₁ he₁G).mp he₁X with ⟨hnot, _⟩ | ⟨j', hj', hx', hej'⟩
            · exact hnot (Finset.mem_biUnion.mpr ⟨j, hj, h1⟩)
            · have hjeq : j = j' := by
                by_contra hne; exact Finset.disjoint_left.mp (hdisj j hj j' hj' hne) h1 hej'
              exact hxnot (hjeq ▸ hx')
          exact HGraph.mem_bd.mpr ⟨⟨e₂, hej, he₂G, hv₂⟩, ⟨e₁, he₁G, he₁not, hv₁⟩⟩
        exact ⟨Sum.inr j, Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr hj), hxnot, hv_bd⟩
      · exact ⟨Sum.inl e₂, Finset.mem_union_left _
          (Finset.mem_image_of_mem Sum.inl (Finset.mem_sdiff.mpr ⟨he₂G, he₂rem⟩)),
          fun h => he₂notX ((hmem e₂ he₂G).mpr (Or.inl ⟨he₂rem, h⟩)), hv₂⟩
    exact ⟨hx₁, hx₂⟩

private lemma contractPieces_inl_isWellLinked {G : HGraph V E} {ι : Type*} [DecidableEq ι]
    {P : ι → Finset E} {rem : Finset ι}
    (hdisj : ∀ j₁ ∈ rem, ∀ j₂ ∈ rem, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    {A : Finset E} (hA : A ⊆ G.edges) (hAdisj : Disjoint A (rem.biUnion P))
    (hAwl : G.IsWellLinked A) :
    (contractPieces G P rem).IsWellLinked (A.image Sum.inl) := by
  classical
  have hA_sub : A.image Sum.inl ⊆ (contractPieces G P rem).edges := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl
      (Finset.mem_sdiff.mpr ⟨hA he, Finset.disjoint_left.mp hAdisj he⟩))
  have hexp_sub : ∀ B ⊆ A.image Sum.inl,
      expandPieces G P rem B = A.filter (fun e => Sum.inl e ∈ B) := by
    intro B hB; ext e
    simp only [expandPieces, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_biUnion]
    constructor
    · rintro (⟨_, heB⟩ | ⟨j, ⟨_, hjB⟩, _⟩)
      · obtain ⟨e', he', h'⟩ := Finset.mem_image.mp (hB heB); cases h'; exact ⟨he', heB⟩
      · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp (hB hjB); cases h'
    · rintro ⟨heA, heB⟩
      exact Or.inl ⟨⟨hA heA, by simpa [Finset.mem_biUnion] using Finset.disjoint_left.mp hAdisj heA⟩, heB⟩
  intro B₁ B₂ hu hdisjB
  have h1s : B₁ ⊆ (contractPieces G P rem).edges := (hu ▸ Finset.subset_union_left).trans hA_sub
  have h2s : B₂ ⊆ (contractPieces G P rem).edges := (hu ▸ Finset.subset_union_right).trans hA_sub
  have hu' : expandPieces G P rem B₁ ∪ expandPieces G P rem B₂ = A := by
    rw [hexp_sub B₁ (hu ▸ Finset.subset_union_left), hexp_sub B₂ (hu ▸ Finset.subset_union_right)]
    ext e; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro heA
      have hmem : Sum.inl e ∈ B₁ ∪ B₂ := by rw [hu]; exact Finset.mem_image_of_mem Sum.inl heA
      rcases Finset.mem_union.mp hmem with h | h
      · exact Or.inl ⟨heA, h⟩
      · exact Or.inr ⟨heA, h⟩
  have hdisj' : Disjoint (expandPieces G P rem B₁) (expandPieces G P rem B₂) := by
    rw [hexp_sub B₁ (hu ▸ Finset.subset_union_left), hexp_sub B₂ (hu ▸ Finset.subset_union_right),
      Finset.disjoint_left]
    intro e h1 h2
    exact Finset.disjoint_left.mp hdisjB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hexp_A : expandPieces G P rem (A.image Sum.inl) = A := by
    rw [hexp_sub (A.image Sum.inl) (Finset.Subset.refl _)]
    ext e; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun h => h.1, fun h => ⟨h, e, h, rfl⟩⟩
  simp only [HGraph.lam, contractPieces_bd hdisj h1s, contractPieces_bd hdisj h2s,
    contractPieces_bd hdisj hA_sub, hexp_A]
  exact hAwl _ _ hu' hdisj'

private lemma contractPieces_inl_isKBetterLinked {G : HGraph V E} {ι : Type*} [DecidableEq ι]
    {P : ι → Finset E} {rem : Finset ι}
    (hPsub : ∀ l ∈ rem, P l ⊆ G.edges)
    (hdisj : ∀ j₁ ∈ rem, ∀ j₂ ∈ rem, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    {k : ℕ} {A : Finset E} (hA : A ⊆ G.edges) (hAdisj : Disjoint A (rem.biUnion P))
    (hAbl : G.IsKBetterLinked k A) :
    (contractPieces G P rem).IsKBetterLinked k (A.image Sum.inl) := by
  classical
  have hA_sub : A.image Sum.inl ⊆ (contractPieces G P rem).edges := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl
      (Finset.mem_sdiff.mpr ⟨hA he, Finset.disjoint_left.mp hAdisj he⟩))
  rcases hAbl with hAwl | ⟨hAkwl, hAcwl⟩
  · exact Or.inl (contractPieces_inl_isWellLinked hdisj hA hAdisj hAwl)
  · right
    have hexp_sub : ∀ B ⊆ A.image Sum.inl,
        expandPieces G P rem B = A.filter (fun e => Sum.inl e ∈ B) := by
      intro B hB; ext e
      simp only [expandPieces, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_biUnion]
      constructor
      · rintro (⟨_, heB⟩ | ⟨j, ⟨_, hjB⟩, _⟩)
        · obtain ⟨e', he', h'⟩ := Finset.mem_image.mp (hB heB); cases h'; exact ⟨he', heB⟩
        · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp (hB hjB); cases h'
      · rintro ⟨heA, heB⟩
        exact Or.inl ⟨⟨hA heA, by simpa [Finset.mem_biUnion] using Finset.disjoint_left.mp hAdisj heA⟩, heB⟩
    have hexp_A : expandPieces G P rem (A.image Sum.inl) = A := by
      rw [hexp_sub (A.image Sum.inl) (Finset.Subset.refl _)]
      ext e; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun h => h.1, fun h => ⟨h, e, h, rfl⟩⟩
    refine ⟨?_, ?_⟩
    · intro B₁ B₂ hu hdisjB
      have h1s : B₁ ⊆ (contractPieces G P rem).edges := (hu ▸ Finset.subset_union_left).trans hA_sub
      have h2s : B₂ ⊆ (contractPieces G P rem).edges := (hu ▸ Finset.subset_union_right).trans hA_sub
      have hu' : expandPieces G P rem B₁ ∪ expandPieces G P rem B₂ = A := by
        rw [hexp_sub B₁ (hu ▸ Finset.subset_union_left), hexp_sub B₂ (hu ▸ Finset.subset_union_right)]
        ext e; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro heA
          have hmem : Sum.inl e ∈ B₁ ∪ B₂ := by rw [hu]; exact Finset.mem_image_of_mem Sum.inl heA
          rcases Finset.mem_union.mp hmem with h | h
          · exact Or.inl ⟨heA, h⟩
          · exact Or.inr ⟨heA, h⟩
      have hdisj' : Disjoint (expandPieces G P rem B₁) (expandPieces G P rem B₂) := by
        rw [hexp_sub B₁ (hu ▸ Finset.subset_union_left), hexp_sub B₂ (hu ▸ Finset.subset_union_right),
          Finset.disjoint_left]
        intro e h1 h2
        exact Finset.disjoint_left.mp hdisjB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      simp only [HGraph.lam, contractPieces_bd hdisj h1s, contractPieces_bd hdisj h2s,
        contractPieces_bd hdisj hA_sub, hexp_A]
      exact hAkwl _ _ hu' hdisj'
    · let H := contractPieces G P rem
      have hexp_union : ∀ B₁ B₂ : Finset (E ⊕ ι),
          expandPieces G P rem (B₁ ∪ B₂) = expandPieces G P rem B₁ ∪ expandPieces G P rem B₂ := by
        intro B₁ B₂; ext e
        simp only [expandPieces, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro (⟨h1, h2 | h2⟩ | ⟨j, ⟨hj, h2 | h2⟩, he⟩)
          · exact Or.inl (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inl (Or.inr ⟨j, ⟨hj, h2⟩, he⟩)
          · exact Or.inr (Or.inr ⟨j, ⟨hj, h2⟩, he⟩)
        · rintro ((⟨h1, h2⟩ | ⟨j, ⟨hj, h2⟩, he⟩) | (⟨h1, h2⟩ | ⟨j, ⟨hj, h2⟩, he⟩))
          · exact Or.inl ⟨h1, Or.inl h2⟩
          · exact Or.inr ⟨j, ⟨hj, Or.inl h2⟩, he⟩
          · exact Or.inl ⟨h1, Or.inr h2⟩
          · exact Or.inr ⟨j, ⟨hj, Or.inr h2⟩, he⟩
      have hexp_compl : expandPieces G P rem (H.compl (A.image Sum.inl)) = G.compl A := by
        ext e
        simp only [expandPieces, H, contractPieces, Finset.mem_union, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_biUnion, HGraph.mem_compl, Finset.mem_image]
        constructor
        · rintro (⟨⟨heG, _⟩, ⟨_, hnotA⟩⟩ | ⟨j, ⟨hj, _⟩, hej⟩)
          · exact ⟨heG, fun heA => hnotA ⟨e, heA, rfl⟩⟩
          · exact ⟨hPsub j hj hej, fun heA => Finset.disjoint_left.mp hAdisj heA
              (Finset.mem_biUnion.mpr ⟨j, hj, hej⟩)⟩
        · rintro ⟨heG, heNotA⟩
          by_cases her : e ∈ rem.biUnion P
          · obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp her
            exact Or.inr ⟨j, ⟨hj, ⟨Or.inr ⟨j, hj, rfl⟩, fun ⟨_, _, h'⟩ => by cases h'⟩⟩, hej⟩
          · have her' : ¬∃ a ∈ rem, e ∈ P a := by simpa [Finset.mem_biUnion] using her
            exact Or.inl ⟨⟨heG, her'⟩, ⟨Or.inl ⟨e, ⟨heG, her'⟩, rfl⟩,
              fun ⟨e', he', h'⟩ => heNotA (Sum.inl.inj h' ▸ he')⟩⟩
      intro B₁ B₂ hu hdisjB
      have h1s : B₁ ⊆ H.edges := (hu ▸ Finset.subset_union_left).trans (H.compl_subset _)
      have h2s : B₂ ⊆ H.edges := (hu ▸ Finset.subset_union_right).trans (H.compl_subset _)
      have hu' : expandPieces G P rem B₁ ∪ expandPieces G P rem B₂ = G.compl A := by
        rw [← hexp_union, hu, hexp_compl]
      have hdisj' : Disjoint (expandPieces G P rem B₁) (expandPieces G P rem B₂) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
        · exact Finset.disjoint_left.mp hdisjB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        · obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
            (Finset.mem_biUnion.mpr ⟨j, (Finset.mem_filter.mp hj).1, hej⟩)
        · obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp h1
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
            (Finset.mem_biUnion.mpr ⟨j, (Finset.mem_filter.mp hj).1, hej⟩)
        · obtain ⟨j₁, hj₁, he₁⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨j₂, hj₂, he₂⟩ := Finset.mem_biUnion.mp h2
          have hjeq : j₁ = j₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (hdisj j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1 hne) he₁ he₂
          exact Finset.disjoint_left.mp hdisjB
            (Finset.mem_filter.mp hj₁).2 (hjeq ▸ (Finset.mem_filter.mp hj₂).2)
      have hbd_c : (contractPieces G P rem).bd (H.compl (A.image Sum.inl)) = G.bd (G.compl A) := by
        rw [contractPieces_bd hdisj (H.compl_subset _), hexp_compl]
      simp only [HGraph.lam, contractPieces_bd hdisj h1s, contractPieces_bd hdisj h2s]
      change (H.bd (H.compl (A.image Sum.inl))).card ≤ _ ∨ (H.bd (H.compl (A.image Sum.inl))).card ≤ _
      dsimp only [H]
      rw [hbd_c]
      exact hAcwl _ _ hu' hdisj'

private lemma contractPieces_expand_one_wl {G : HGraph V E} {ι : Type*} [DecidableEq ι]
    {P : ι → Finset E} {rem : Finset ι} {j : ι} (hj : j ∈ rem)
    (hPsub : ∀ l ∈ rem, P l ⊆ G.edges)
    (hdisj : ∀ j₁ ∈ rem, ∀ j₂ ∈ rem, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    {W : Finset E} (hW : W ⊆ G.edges) (hPjW : P j ⊆ W) (hPj_wl : G.IsWellLinked (P j))
    (hwl_old : (contractPieces G P rem).IsWellLinked
      ((W \ rem.biUnion P).image Sum.inl ∪ rem.image Sum.inr)) :
    (contractPieces G P (rem.erase j)).IsWellLinked
      ((W \ (rem.erase j).biUnion P).image Sum.inl ∪ (rem.erase j).image Sum.inr) := by
  classical
  let rem' := rem.erase j
  let Hnew := contractPieces G P rem'
  let Hold := contractPieces G P rem
  let Aj : Finset (E ⊕ ι) := (P j).image Sum.inl
  have hdisj' : ∀ j₁ ∈ rem', ∀ j₂ ∈ rem', j₁ ≠ j₂ → Disjoint (P j₁) (P j₂) :=
    fun j₁ h1 j₂ h2 hne => hdisj j₁ (Finset.mem_of_mem_erase h1) j₂ (Finset.mem_of_mem_erase h2) hne
  have hPj_disj : Disjoint (P j) (rem'.biUnion P) := by
    rw [Finset.disjoint_right]; intro e he
    obtain ⟨l, hl, hel⟩ := Finset.mem_biUnion.mp he
    exact Finset.disjoint_right.mp (hdisj j hj l (Finset.mem_of_mem_erase hl)
      (Finset.ne_of_mem_erase hl).symm) hel
  have hAj_sub : Aj ⊆ Hnew.edges := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl
      (Finset.mem_sdiff.mpr ⟨hPsub j hj he, Finset.disjoint_left.mp hPj_disj he⟩))
  have hAj_wl : Hnew.IsWellLinked Aj :=
    contractPieces_inl_isWellLinked hdisj' (hPsub j hj) hPj_disj hPj_wl
  let φ : E ⊕ ι → Option (E ⊕ ι) := fun y => if y = Sum.inr j then none else some y
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ h; dsimp only [φ] at h
    split_ifs at h with h1 h2 <;> simp_all
  have hφ_edges : Hold.edges.image φ = (Hnew.contractSet Aj).edges := by
    ext y
    simp only [Finset.mem_image, HGraph.mem_contractSet_edges, Hold, Hnew, contractPieces,
      Aj, rem', Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_biUnion]
    cases y with
    | none =>
      constructor
      · intro _; exact Or.inl rfl
      · intro _; exact ⟨Sum.inr j, Or.inr ⟨j, hj, rfl⟩, by simp [φ]⟩
    | some x =>
      constructor
      · rintro ⟨x', hx', hφx⟩
        have hx'ne : x' ≠ Sum.inr j := by rintro rfl; simp [φ] at hφx
        have hxx : x' = x := by simpa [φ, ite_eq_right hx'ne] using hφx
        subst hxx
        refine Or.inr ⟨x', ?_, ?_, rfl⟩
        · rcases hx' with ⟨e, ⟨heG, hnotOld⟩, rfl⟩ | ⟨l, hl, rfl⟩
          · exact Or.inl ⟨e, ⟨heG, fun ⟨l, ⟨_, hl⟩, hel⟩ => hnotOld ⟨l, hl, hel⟩⟩, rfl⟩
          · exact Or.inr ⟨l, ⟨fun h => hx'ne (congrArg Sum.inr h), hl⟩, rfl⟩
        · intro ⟨e, hej, h'⟩; subst h'
          rcases hx' with ⟨e', ⟨_, hnotOld⟩, h''⟩ | ⟨_, _, h''⟩
          · cases h''; exact hnotOld ⟨j, hj, hej⟩
          · cases h''
      · rintro (h | ⟨x', hx', hnotAj, h'⟩)
        · cases h
        · cases h'
          have hxne : x ≠ Sum.inr j := by
            rintro rfl
            rcases hx' with ⟨_, _, h⟩ | ⟨l, ⟨hne, _⟩, h⟩
            · cases h
            · cases h; exact hne rfl
          refine ⟨x, ?_, by simp [φ, ite_eq_right hxne]⟩
          rcases hx' with ⟨e, ⟨heG, hnotNew⟩, rfl⟩ | ⟨l, ⟨_, hl⟩, rfl⟩
          · refine Or.inl ⟨e, ⟨heG, fun ⟨l, hl, hel⟩ => ?_⟩, rfl⟩
            by_cases hlj : l = j
            · subst hlj; exact hnotAj ⟨e, hel, rfl⟩
            · exact hnotNew ⟨l, ⟨hlj, hl⟩, hel⟩
          · exact Or.inr ⟨l, hl, rfl⟩
  have hφ_inc : ∀ x ∈ Hold.edges, (Hnew.contractSet Aj).inc (φ x) = Hold.inc x := by
    intro x _
    by_cases hxj : x = Sum.inr j
    · subst hxj
      simp only [φ, ite_eq_left rfl, HGraph.contractSet, Hold, contractPieces]
      rw [contractPieces_bd hdisj' hAj_sub]
      have hexp_Aj : expandPieces G P rem' Aj = P j := by
        ext e; simp only [expandPieces, Aj, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_image, Finset.mem_biUnion]
        constructor
        · rintro (⟨_, ⟨e', he', h'⟩⟩ | ⟨_, ⟨_, _, _, h'⟩, _⟩)
          · cases h'; exact he'
          · cases h'
        · intro hej
          exact Or.inl ⟨⟨hPsub j hj hej,
            by simpa [Finset.mem_biUnion] using Finset.disjoint_left.mp hPj_disj hej⟩, e, hej, rfl⟩
      rw [hexp_Aj]
    · simp only [φ, ite_eq_right hxj, HGraph.contractSet, Hold, Hnew, contractPieces]
  have hbd_φ : ∀ D ⊆ Hold.edges, (Hnew.contractSet Aj).bd (D.image φ) = Hold.bd D := by
    intro D hD; ext v; simp only [HGraph.mem_bd]
    constructor
    · rintro ⟨⟨y₁, hy₁, _, hv₁⟩, ⟨y₂, hy₂H, hy₂not, hv₂⟩⟩
      obtain ⟨x₁, hx₁D, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨x₂, hx₂H, rfl⟩ := Finset.mem_image.mp (hφ_edges ▸ hy₂H)
      rw [hφ_inc x₁ (hD hx₁D)] at hv₁; rw [hφ_inc x₂ hx₂H] at hv₂
      exact ⟨⟨x₁, hx₁D, hD hx₁D, hv₁⟩,
        ⟨x₂, hx₂H, fun h => hy₂not (Finset.mem_image_of_mem φ h), hv₂⟩⟩
    · rintro ⟨⟨x₁, hx₁D, hx₁H, hv₁⟩, ⟨x₂, hx₂H, hx₂not, hv₂⟩⟩
      refine ⟨⟨φ x₁, Finset.mem_image_of_mem φ hx₁D, hφ_edges ▸ Finset.mem_image_of_mem φ hx₁H,
        by rwa [hφ_inc x₁ hx₁H]⟩,
        ⟨φ x₂, hφ_edges ▸ Finset.mem_image_of_mem φ hx₂H, fun h => ?_, by rwa [hφ_inc x₂ hx₂H]⟩⟩
      obtain ⟨x', hx'D, heq⟩ := Finset.mem_image.mp h; exact hx₂not (hφ_inj heq ▸ hx'D)
  let Wold : Finset (E ⊕ ι) := (W \ rem.biUnion P).image Sum.inl ∪ rem.image Sum.inr
  have hWold_sub : Wold ⊆ Hold.edges := Finset.union_subset
    ((Finset.image_subset_image (Finset.sdiff_subset_sdiff hW (Finset.Subset.refl _))).trans
      Finset.subset_union_left)
    Finset.subset_union_right
  have hB_wl : (Hnew.contractSet Aj).IsWellLinked (Wold.image φ) := by
    intro B₁ B₂ hu hdisjB
    let D₁ := Wold.filter fun x => φ x ∈ B₁
    let D₂ := Wold.filter fun x => φ x ∈ B₂
    have hB1 : B₁ = D₁.image φ := by
      ext y; simp only [D₁, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hy => by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (hu ▸ Finset.mem_union_left _ hy)
        exact ⟨x, ⟨hx, hxy.symm ▸ hy⟩, hxy⟩, fun ⟨x, ⟨_, hy⟩, hxy⟩ => hxy ▸ hy⟩
    have hB2 : B₂ = D₂.image φ := by
      ext y; simp only [D₂, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hy => by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (hu ▸ Finset.mem_union_right _ hy)
        exact ⟨x, ⟨hx, hxy.symm ▸ hy⟩, hxy⟩, fun ⟨x, ⟨_, hy⟩, hxy⟩ => hxy ▸ hy⟩
    have hDu : D₁ ∪ D₂ = Wold := by
      ext x; simp only [D₁, D₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
        fun hx => by
          have hmem : φ x ∈ B₁ ∪ B₂ := by rw [hu]; exact Finset.mem_image_of_mem φ hx
          rcases Finset.mem_union.mp hmem with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩⟩
    have hDdisj : Disjoint D₁ D₂ := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact Finset.disjoint_left.mp hdisjB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hB1, hB2]
    simp only [HGraph.lam, hbd_φ D₁ ((Finset.filter_subset _ _).trans hWold_sub),
      hbd_φ D₂ ((Finset.filter_subset _ _).trans hWold_sub), hbd_φ Wold hWold_sub]
    exact hwl_old D₁ D₂ hDu hDdisj
  have hexp_W : HGraph.expandSet Aj (Wold.image φ) =
      (W \ rem'.biUnion P).image Sum.inl ∪ rem'.image Sum.inr := by
    ext x
    simp only [HGraph.mem_expandSet, Finset.mem_image, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_biUnion, Finset.mem_erase, Aj, Wold, rem']
    constructor
    · rintro (⟨_, ⟨e, hej, rfl⟩⟩ | ⟨y, hy, hφy⟩)
      · exact Or.inl ⟨e, ⟨hPjW hej, fun ⟨l, ⟨hne, hl⟩, hel⟩ =>
          Finset.disjoint_left.mp (hdisj j hj l hl hne.symm) hej hel⟩, rfl⟩
      · have hyne : y ≠ Sum.inr j := by rintro rfl; simp [φ] at hφy
        have hyx : y = x := by simpa [φ, ite_eq_right hyne] using hφy
        subst hyx
        rcases hy with ⟨e, ⟨heW, hnotOld⟩, rfl⟩ | ⟨l, hl, rfl⟩
        · exact Or.inl ⟨e, ⟨heW, fun ⟨l, ⟨_, hl⟩, hel⟩ => hnotOld ⟨l, hl, hel⟩⟩, rfl⟩
        · exact Or.inr ⟨l, ⟨fun h => hyne (congrArg Sum.inr h), hl⟩, rfl⟩
    · rintro (⟨e, ⟨heW, hnotNew⟩, rfl⟩ | ⟨l, ⟨hne, hl⟩, rfl⟩)
      · by_cases hej : e ∈ P j
        · exact Or.inl ⟨⟨Sum.inr j, Or.inr ⟨j, hj, rfl⟩, by simp [φ]⟩, ⟨e, hej, rfl⟩⟩
        · refine Or.inr ⟨Sum.inl e, Or.inl ⟨e, ⟨heW, fun ⟨l, hl, hel⟩ => ?_⟩, rfl⟩, by simp [φ]⟩
          by_cases hlj : l = j
          · subst hlj; exact hej hel
          · exact hnotNew ⟨l, ⟨hlj, hl⟩, hel⟩
      · exact Or.inr ⟨Sum.inr l, Or.inr ⟨l, hl, rfl⟩,
          by simp [φ, ite_eq_right (fun h => hne (Sum.inr.inj h))]⟩
  have hres := HGraph.isWellLinked_expandSet hAj_sub hAj_wl
    (hφ_edges ▸ Finset.image_subset_image hWold_sub) hB_wl
  rwa [hexp_W] at hres

private lemma contractPieces_expand_one_kwl {G : HGraph V E} {ι : Type*} [DecidableEq ι]
    {P : ι → Finset E} {rem : Finset ι} {j : ι} (hj : j ∈ rem)
    (hPsub : ∀ l ∈ rem, P l ⊆ G.edges)
    (hdisj : ∀ j₁ ∈ rem, ∀ j₂ ∈ rem, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    {k : ℕ} {C : Finset ι} (hPj_bl : G.IsKBetterLinked k (P j))
    (hCsub : ∀ l ∈ C, P l ⊆ G.edges)
    (hCdisj : ∀ l₁ ∈ C, ∀ l₂ ∈ rem, l₁ ≠ l₂ → Disjoint (P l₁) (P l₂))
    (hkwl_old : (contractPieces G P rem).IsKWellLinked k
      (((C \ rem).biUnion P).image Sum.inl ∪ (C ∩ rem).image Sum.inr)) :
    (contractPieces G P (rem.erase j)).IsKWellLinked k
      (((C \ rem.erase j).biUnion P).image Sum.inl ∪ (C ∩ rem.erase j).image Sum.inr) := by
  classical
  let rem' := rem.erase j
  let Hnew := contractPieces G P rem'
  let Hold := contractPieces G P rem
  let Aj : Finset (E ⊕ ι) := (P j).image Sum.inl
  have hdisj' : ∀ j₁ ∈ rem', ∀ j₂ ∈ rem', j₁ ≠ j₂ → Disjoint (P j₁) (P j₂) :=
    fun j₁ h1 j₂ h2 hne => hdisj j₁ (Finset.mem_of_mem_erase h1) j₂ (Finset.mem_of_mem_erase h2) hne
  have hPj_disj : Disjoint (P j) (rem'.biUnion P) := by
    rw [Finset.disjoint_right]; intro e he
    obtain ⟨l, hl, hel⟩ := Finset.mem_biUnion.mp he
    exact Finset.disjoint_right.mp (hdisj j hj l (Finset.mem_of_mem_erase hl)
      (Finset.ne_of_mem_erase hl).symm) hel
  have hAj_sub : Aj ⊆ Hnew.edges := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl
      (Finset.mem_sdiff.mpr ⟨hPsub j hj he, Finset.disjoint_left.mp hPj_disj he⟩))
  have hAj_bl : Hnew.IsKBetterLinked k Aj :=
    contractPieces_inl_isKBetterLinked (fun l hl => hPsub l (Finset.mem_of_mem_erase hl))
      hdisj' (hPsub j hj) hPj_disj hPj_bl
  let φ : E ⊕ ι → Option (E ⊕ ι) := fun y => if y = Sum.inr j then none else some y
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ h; dsimp only [φ] at h
    split_ifs at h with h1 h2 <;> simp_all
  have hφ_edges : Hold.edges.image φ = (Hnew.contractSet Aj).edges := by
    ext y
    simp only [Finset.mem_image, HGraph.mem_contractSet_edges, Hold, Hnew, contractPieces,
      Aj, rem', Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_biUnion]
    cases y with
    | none =>
      constructor
      · intro _; exact Or.inl rfl
      · intro _; exact ⟨Sum.inr j, Or.inr ⟨j, hj, rfl⟩, by simp [φ]⟩
    | some x =>
      constructor
      · rintro ⟨x', hx', hφx⟩
        have hx'ne : x' ≠ Sum.inr j := by rintro rfl; simp [φ] at hφx
        have hxx : x' = x := by simpa [φ, ite_eq_right hx'ne] using hφx
        subst hxx
        refine Or.inr ⟨x', ?_, ?_, rfl⟩
        · rcases hx' with ⟨e, ⟨heG, hnotOld⟩, rfl⟩ | ⟨l, hl, rfl⟩
          · exact Or.inl ⟨e, ⟨heG, fun ⟨l, ⟨_, hl⟩, hel⟩ => hnotOld ⟨l, hl, hel⟩⟩, rfl⟩
          · exact Or.inr ⟨l, ⟨fun h => hx'ne (congrArg Sum.inr h), hl⟩, rfl⟩
        · intro ⟨e, hej, h'⟩; subst h'
          rcases hx' with ⟨e', ⟨_, hnotOld⟩, h''⟩ | ⟨_, _, h''⟩
          · cases h''; exact hnotOld ⟨j, hj, hej⟩
          · cases h''
      · rintro (h | ⟨x', hx', hnotAj, h'⟩)
        · cases h
        · cases h'
          have hxne : x ≠ Sum.inr j := by
            rintro rfl
            rcases hx' with ⟨_, _, h⟩ | ⟨l, ⟨hne, _⟩, h⟩
            · cases h
            · cases h; exact hne rfl
          refine ⟨x, ?_, by simp [φ, ite_eq_right hxne]⟩
          rcases hx' with ⟨e, ⟨heG, hnotNew⟩, rfl⟩ | ⟨l, ⟨_, hl⟩, rfl⟩
          · refine Or.inl ⟨e, ⟨heG, fun ⟨l, hl, hel⟩ => ?_⟩, rfl⟩
            by_cases hlj : l = j
            · subst hlj; exact hnotAj ⟨e, hel, rfl⟩
            · exact hnotNew ⟨l, ⟨hlj, hl⟩, hel⟩
          · exact Or.inr ⟨l, hl, rfl⟩
  have hφ_inc : ∀ x ∈ Hold.edges, (Hnew.contractSet Aj).inc (φ x) = Hold.inc x := by
    intro x _
    by_cases hxj : x = Sum.inr j
    · subst hxj
      simp only [φ, ite_eq_left rfl, HGraph.contractSet, Hold, contractPieces]
      rw [contractPieces_bd hdisj' hAj_sub]
      have hexp_Aj : expandPieces G P rem' Aj = P j := by
        ext e; simp only [expandPieces, Aj, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_image, Finset.mem_biUnion]
        constructor
        · rintro (⟨_, ⟨e', he', h'⟩⟩ | ⟨_, ⟨_, _, _, h'⟩, _⟩)
          · cases h'; exact he'
          · cases h'
        · intro hej
          exact Or.inl ⟨⟨hPsub j hj hej,
            by simpa [Finset.mem_biUnion] using Finset.disjoint_left.mp hPj_disj hej⟩, e, hej, rfl⟩
      rw [hexp_Aj]
    · simp only [φ, ite_eq_right hxj, HGraph.contractSet, Hold, Hnew, contractPieces]
  have hbd_φ : ∀ D ⊆ Hold.edges, (Hnew.contractSet Aj).bd (D.image φ) = Hold.bd D := by
    intro D hD; ext v; simp only [HGraph.mem_bd]
    constructor
    · rintro ⟨⟨y₁, hy₁, _, hv₁⟩, ⟨y₂, hy₂H, hy₂not, hv₂⟩⟩
      obtain ⟨x₁, hx₁D, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨x₂, hx₂H, rfl⟩ := Finset.mem_image.mp (hφ_edges ▸ hy₂H)
      rw [hφ_inc x₁ (hD hx₁D)] at hv₁; rw [hφ_inc x₂ hx₂H] at hv₂
      exact ⟨⟨x₁, hx₁D, hD hx₁D, hv₁⟩,
        ⟨x₂, hx₂H, fun h => hy₂not (Finset.mem_image_of_mem φ h), hv₂⟩⟩
    · rintro ⟨⟨x₁, hx₁D, hx₁H, hv₁⟩, ⟨x₂, hx₂H, hx₂not, hv₂⟩⟩
      refine ⟨⟨φ x₁, Finset.mem_image_of_mem φ hx₁D, hφ_edges ▸ Finset.mem_image_of_mem φ hx₁H,
        by rwa [hφ_inc x₁ hx₁H]⟩,
        ⟨φ x₂, hφ_edges ▸ Finset.mem_image_of_mem φ hx₂H, fun h => ?_, by rwa [hφ_inc x₂ hx₂H]⟩⟩
      obtain ⟨x', hx'D, heq⟩ := Finset.mem_image.mp h; exact hx₂not (hφ_inj heq ▸ hx'D)
  let Wold : Finset (E ⊕ ι) := ((C \ rem).biUnion P).image Sum.inl ∪ (C ∩ rem).image Sum.inr
  have hWold_sub : Wold ⊆ Hold.edges := by
    refine Finset.union_subset ?_ ((Finset.image_subset_image Finset.inter_subset_right).trans Finset.subset_union_right)
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨l, hl, hel⟩ := Finset.mem_biUnion.mp he
    have hlC := (Finset.mem_sdiff.mp hl).1
    have hlNot := (Finset.mem_sdiff.mp hl).2
    refine Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl (Finset.mem_sdiff.mpr ⟨hCsub l hlC hel, fun hr => ?_⟩))
    obtain ⟨l', hl', hel'⟩ := Finset.mem_biUnion.mp hr
    exact Finset.disjoint_left.mp (hCdisj l hlC l' hl' (fun h => hlNot (h ▸ hl'))) hel hel'
  have hB_kwl : (Hnew.contractSet Aj).IsKWellLinked k (Wold.image φ) := by
    intro B₁ B₂ hu hdisjB
    let D₁ := Wold.filter fun x => φ x ∈ B₁
    let D₂ := Wold.filter fun x => φ x ∈ B₂
    have hB1 : B₁ = D₁.image φ := by
      ext y; simp only [D₁, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hy => by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (hu ▸ Finset.mem_union_left _ hy)
        exact ⟨x, ⟨hx, hxy.symm ▸ hy⟩, hxy⟩, fun ⟨x, ⟨_, hy⟩, hxy⟩ => hxy ▸ hy⟩
    have hB2 : B₂ = D₂.image φ := by
      ext y; simp only [D₂, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hy => by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (hu ▸ Finset.mem_union_right _ hy)
        exact ⟨x, ⟨hx, hxy.symm ▸ hy⟩, hxy⟩, fun ⟨x, ⟨_, hy⟩, hxy⟩ => hxy ▸ hy⟩
    have hDu : D₁ ∪ D₂ = Wold := by
      ext x; simp only [D₁, D₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
        fun hx => by
          have hmem : φ x ∈ B₁ ∪ B₂ := by rw [hu]; exact Finset.mem_image_of_mem φ hx
          rcases Finset.mem_union.mp hmem with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩⟩
    have hDdisj : Disjoint D₁ D₂ := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact Finset.disjoint_left.mp hdisjB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hB1, hB2]
    simp only [HGraph.lam, hbd_φ D₁ ((Finset.filter_subset _ _).trans hWold_sub),
      hbd_φ D₂ ((Finset.filter_subset _ _).trans hWold_sub), hbd_φ Wold hWold_sub]
    exact hkwl_old D₁ D₂ hDu hDdisj
  have hexp_W : HGraph.expandSet Aj (Wold.image φ) =
      ((C \ rem').biUnion P).image Sum.inl ∪ (C ∩ rem').image Sum.inr := by
    ext x
    simp only [HGraph.mem_expandSet, Finset.mem_image, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_inter, Finset.mem_biUnion, Finset.mem_erase, Aj, Wold, rem']
    constructor
    · rintro (⟨⟨y, hy, hφy⟩, ⟨e, hej, rfl⟩⟩ | ⟨y, hy, hφy⟩)
      · have hyj : y = Sum.inr j := by
          by_contra hne; simp [φ, ite_eq_right hne] at hφy
        subst hyj
        rcases hy with ⟨_, _, h'⟩ | ⟨l, ⟨hlC, _⟩, h'⟩
        · cases h'
        · cases h'
          exact Or.inl ⟨e, ⟨j, ⟨hlC, fun h => h.1 rfl⟩, hej⟩, rfl⟩
      · have hyne : y ≠ Sum.inr j := by rintro rfl; simp [φ] at hφy
        have hyx : y = x := by simpa [φ, ite_eq_right hyne] using hφy
        subst hyx
        rcases hy with ⟨e, ⟨l, ⟨hlC, hlNot⟩, hel⟩, rfl⟩ | ⟨l, ⟨hlC, hlRem⟩, rfl⟩
        · exact Or.inl ⟨e, ⟨l, ⟨hlC, fun h => hlNot h.2⟩, hel⟩, rfl⟩
        · exact Or.inr ⟨l, ⟨hlC, fun h => hyne (congrArg Sum.inr h), hlRem⟩, rfl⟩
    · rintro (⟨e, ⟨l, ⟨hlC, hlNot⟩, hel⟩, rfl⟩ | ⟨l, ⟨hlC, hlj, hlRem⟩, rfl⟩)
      · by_cases hlj : l = j
        · subst hlj
          exact Or.inl ⟨⟨Sum.inr l, Or.inr ⟨l, ⟨hlC, hj⟩, rfl⟩, by simp [φ]⟩, ⟨e, hel, rfl⟩⟩
        · have hlNotRem : l ∉ rem := fun hr => hlNot ⟨hlj, hr⟩
          exact Or.inr ⟨Sum.inl e, Or.inl ⟨e, ⟨l, ⟨hlC, hlNotRem⟩, hel⟩, rfl⟩, by simp [φ]⟩
      · exact Or.inr ⟨Sum.inr l, Or.inr ⟨l, ⟨hlC, hlRem⟩, rfl⟩,
          by simp [φ, ite_eq_right (fun h => hlj (Sum.inr.inj h))]⟩
  have hres := HGraph.isKWellLinked_expandSet hAj_sub hAj_bl
    (hφ_edges ▸ Finset.image_subset_image hWold_sub) hB_kwl
  rwa [hexp_W] at hres

/-! ## Lifting across a family of disjoint contractions (for `torso(t)`) -/

/-- Expanding a `k`-well-linked set `C` in `𝒯.torso t` to `G` when every side `𝒯.edgeSide u t`
(`u ∈ N_T(t)`) is `k`-better-linked in `G` (iterated application of Korhonen Lemma 6.7). -/
theorem expandTorso_isKWellLinked {G : HGraph V E} (𝒯 : SuperbranchDecomp G)
    {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t) {k : ℕ}
    (hbl : ∀ u ∈ 𝒯.tree.neighborFinset t, G.IsKBetterLinked k (𝒯.edgeSide u t))
    {C : Finset 𝒯.ι} (hC : C ⊆ (𝒯.torso t).edges) (hCkwl : (𝒯.torso t).IsKWellLinked k C) :
    G.IsKWellLinked k (𝒯.expandTorso t C) := by
  classical
  let N := 𝒯.tree.neighborFinset t
  let P : 𝒯.ι → Finset E := fun u => 𝒯.edgeSide u t
  have hPsub : ∀ u ∈ N, P u ⊆ G.edges := fun u _ => 𝒯.edgeSide_subset u t
  have hdisj : ∀ u₁ ∈ N, ∀ u₂ ∈ N, u₁ ≠ u₂ → Disjoint (P u₁) (P u₂) := fun u₁ h1 u₂ h2 hne =>
    𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp h1) (𝒯.mem_nbr.mp h2) hne
  have hbase : (contractPieces G P N).IsKWellLinked k
      (((C \ N).biUnion P).image Sum.inl ∪ (C ∩ N).image Sum.inr) := by
    have hCN : C \ N = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hC
    have hCiN : C ∩ N = C := Finset.inter_eq_left.mpr hC
    rw [hCN, hCiN, Finset.biUnion_empty, Finset.image_empty, Finset.empty_union]
    have hedges : (contractPieces G P N).edges = N.image Sum.inr := by
      simp [contractPieces, P, N, 𝒯.biUnion_edgeSide_eq_edges ht]
    have hlam_eq : ∀ D : Finset 𝒯.ι, D ⊆ (𝒯.torso t).edges →
        (contractPieces G P N).lam (D.image Sum.inr) = (𝒯.torso t).lam D := by
      intro D hD; unfold HGraph.lam; apply congrArg Finset.card
      ext v; simp only [HGraph.mem_bd, hedges, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, ⟨u₁, hu₁, rfl⟩, _, hv₁⟩, ⟨_, ⟨u₂, hu₂, rfl⟩, hnot, hv₂⟩⟩
        exact ⟨⟨u₁, hu₁, hD hu₁, hv₁⟩, ⟨u₂, hu₂, fun h => hnot ⟨u₂, h, rfl⟩, hv₂⟩⟩
      · rintro ⟨⟨u₁, hu₁, hu₁N, hv₁⟩, ⟨u₂, hu₂N, hu₂not, hv₂⟩⟩
        exact ⟨⟨Sum.inr u₁, ⟨u₁, hu₁, rfl⟩, ⟨u₁, hu₁N, rfl⟩, hv₁⟩,
          ⟨Sum.inr u₂, ⟨u₂, hu₂N, rfl⟩, fun ⟨u, hu, heq⟩ => hu₂not (Sum.inr.inj heq ▸ hu), hv₂⟩⟩
    intro B₁ B₂ hu hdisjB
    let D₁ := C.filter fun u => Sum.inr u ∈ B₁
    let D₂ := C.filter fun u => Sum.inr u ∈ B₂
    have hB1 : B₁ = D₁.image Sum.inr := by
      ext y; simp only [D₁, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hy => by
        obtain ⟨u, huC, huy⟩ := Finset.mem_image.mp (hu ▸ Finset.mem_union_left _ hy)
        exact ⟨u, ⟨huC, huy.symm ▸ hy⟩, huy⟩, fun ⟨_, ⟨_, hy⟩, huy⟩ => huy ▸ hy⟩
    have hB2 : B₂ = D₂.image Sum.inr := by
      ext y; simp only [D₂, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hy => by
        obtain ⟨u, huC, huy⟩ := Finset.mem_image.mp (hu ▸ Finset.mem_union_right _ hy)
        exact ⟨u, ⟨huC, huy.symm ▸ hy⟩, huy⟩, fun ⟨_, ⟨_, hy⟩, huy⟩ => huy ▸ hy⟩
    have hDu : D₁ ∪ D₂ = C := by
      ext u; simp only [D₁, D₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
        fun huC => by
          have hmem : Sum.inr u ∈ B₁ ∪ B₂ := by rw [hu]; exact Finset.mem_image_of_mem Sum.inr huC
          rcases Finset.mem_union.mp hmem with h | h
          · exact Or.inl ⟨huC, h⟩
          · exact Or.inr ⟨huC, h⟩⟩
    have hDdisj : Disjoint D₁ D₂ := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact Finset.disjoint_left.mp hdisjB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hB1, hB2, hlam_eq D₁ ((Finset.filter_subset _ _).trans hC),
      hlam_eq D₂ ((Finset.filter_subset _ _).trans hC), hlam_eq C hC]
    exact hCkwl D₁ D₂ hDu hDdisj
  have hind : ∀ S : Finset 𝒯.ι, S ⊆ N →
      (contractPieces G P (N \ S)).IsKWellLinked k
        (((C \ (N \ S)).biUnion P).image Sum.inl ∪ (C ∩ (N \ S)).image Sum.inr) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using hbase
    | @insert u S huS ih =>
      intro hSub
      have hSsub : S ⊆ N := (Finset.subset_insert u S).trans hSub
      have huN : u ∈ N := hSub (Finset.mem_insert_self u S)
      have huRem : u ∈ N \ S := Finset.mem_sdiff.mpr ⟨huN, huS⟩
      have hrem_eq : N \ insert u S = (N \ S).erase u := by
        ext l; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [hrem_eq]
      exact contractPieces_expand_one_kwl huRem (fun l hl => hPsub l (Finset.mem_sdiff.mp hl).1)
        (fun j₁ h1 j₂ h2 hne => hdisj j₁ (Finset.mem_sdiff.mp h1).1 j₂ (Finset.mem_sdiff.mp h2).1 hne)
        (hbl u huN) (fun l hl => hPsub l (hC hl))
        (fun l₁ h1 l₂ h2 hne => hdisj l₁ (hC h1) l₂ (Finset.mem_sdiff.mp h2).1 hne) (ih hSsub)
  have hfull := hind N (Finset.Subset.refl _)
  rw [Finset.sdiff_self] at hfull
  simp only [Finset.sdiff_empty, Finset.inter_empty, Finset.image_empty, Finset.union_empty] at hfull
  have hC_eq : C.biUnion P = 𝒯.expandTorso t C := by
    unfold expandTorso
    rw [Finset.inter_eq_left.mpr (show C ⊆ 𝒯.tree.neighborFinset t from hC)]
  rw [hC_eq] at hfull
  have hbd_empty : ∀ D ⊆ G.edges, (contractPieces G P ∅).bd (D.image Sum.inl) = G.bd D := by
    intro D hD
    have hDsub : D.image Sum.inl ⊆ (contractPieces G P ∅).edges := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl (by simp [hD he]))
    rw [contractPieces_bd (fun _ h => (Finset.notMem_empty _ h).elim) hDsub]
    congr 1; ext e; simp [expandPieces, Finset.mem_image]
    exact fun h => hD h
  intro B₁ B₂ hu hdisjB
  have h1s : B₁ ⊆ G.edges := (hu ▸ Finset.subset_union_left).trans (𝒯.expandTorso_subset t C)
  have h2s : B₂ ⊆ G.edges := (hu ▸ Finset.subset_union_right).trans (𝒯.expandTorso_subset t C)
  simp only [HGraph.lam] at hfull ⊢
  rw [← hbd_empty B₁ h1s, ← hbd_empty B₂ h2s, ← hbd_empty _ (𝒯.expandTorso_subset t C)]
  refine hfull (B₁.image Sum.inl) (B₂.image Sum.inl) (by rw [← Finset.image_union, hu]) ?_
  rw [Finset.disjoint_left]; intro y h1 h2
  obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨e₂, he₂, h'⟩ := Finset.mem_image.mp h2
  cases h'; exact Finset.disjoint_left.mp hdisjB he₁ he₂

/-- Expanding a `k`-well-linked set `C` in `𝒯.torso t` to `G` when the side `𝒯.edgeSide u t` of
every `u ∈ C` is `k`-better-linked in `G`. The other sides need nothing: they stay contracted,
and contracting a side disjoint from a set does not change its order. -/
theorem expandTorso_isKWellLinked_of_mem {G : HGraph V E} (𝒯 : SuperbranchDecomp G)
    {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t) {k : ℕ} {C : Finset 𝒯.ι}
    (hC : C ⊆ (𝒯.torso t).edges)
    (hbl : ∀ u ∈ C, G.IsKBetterLinked k (𝒯.edgeSide u t))
    (hCkwl : (𝒯.torso t).IsKWellLinked k C) :
    G.IsKWellLinked k (𝒯.expandTorso t C) := by
  classical
  let N := 𝒯.tree.neighborFinset t
  let P : 𝒯.ι → Finset E := fun u => 𝒯.edgeSide u t
  have hPsub : ∀ u ∈ N, P u ⊆ G.edges := fun u _ => 𝒯.edgeSide_subset u t
  have hdisj : ∀ u₁ ∈ N, ∀ u₂ ∈ N, u₁ ≠ u₂ → Disjoint (P u₁) (P u₂) := fun u₁ h1 u₂ h2 hne =>
    𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp h1) (𝒯.mem_nbr.mp h2) hne
  have hbase : (contractPieces G P N).IsKWellLinked k
      (((C \ N).biUnion P).image Sum.inl ∪ (C ∩ N).image Sum.inr) := by
    have hCN : C \ N = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hC
    have hCiN : C ∩ N = C := Finset.inter_eq_left.mpr hC
    rw [hCN, hCiN, Finset.biUnion_empty, Finset.image_empty, Finset.empty_union]
    have hedges : (contractPieces G P N).edges = N.image Sum.inr := by
      simp [contractPieces, P, N, 𝒯.biUnion_edgeSide_eq_edges ht]
    have hlam_eq : ∀ D : Finset 𝒯.ι, D ⊆ (𝒯.torso t).edges →
        (contractPieces G P N).lam (D.image Sum.inr) = (𝒯.torso t).lam D := by
      intro D hD; unfold HGraph.lam; apply congrArg Finset.card
      ext v; simp only [HGraph.mem_bd, hedges, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, ⟨u₁, hu₁, rfl⟩, _, hv₁⟩, ⟨_, ⟨u₂, hu₂, rfl⟩, hnot, hv₂⟩⟩
        exact ⟨⟨u₁, hu₁, hD hu₁, hv₁⟩, ⟨u₂, hu₂, fun h => hnot ⟨u₂, h, rfl⟩, hv₂⟩⟩
      · rintro ⟨⟨u₁, hu₁, hu₁N, hv₁⟩, ⟨u₂, hu₂N, hu₂not, hv₂⟩⟩
        exact ⟨⟨Sum.inr u₁, ⟨u₁, hu₁, rfl⟩, ⟨u₁, hu₁N, rfl⟩, hv₁⟩,
          ⟨Sum.inr u₂, ⟨u₂, hu₂N, rfl⟩, fun ⟨u, hu, heq⟩ => hu₂not (Sum.inr.inj heq ▸ hu), hv₂⟩⟩
    intro B₁ B₂ hu hdisjB
    let D₁ := C.filter fun u => Sum.inr u ∈ B₁
    let D₂ := C.filter fun u => Sum.inr u ∈ B₂
    have hB1 : B₁ = D₁.image Sum.inr := by
      ext y; simp only [D₁, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hy => by
        obtain ⟨u, huC, huy⟩ := Finset.mem_image.mp (hu ▸ Finset.mem_union_left _ hy)
        exact ⟨u, ⟨huC, huy.symm ▸ hy⟩, huy⟩, fun ⟨_, ⟨_, hy⟩, huy⟩ => huy ▸ hy⟩
    have hB2 : B₂ = D₂.image Sum.inr := by
      ext y; simp only [D₂, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hy => by
        obtain ⟨u, huC, huy⟩ := Finset.mem_image.mp (hu ▸ Finset.mem_union_right _ hy)
        exact ⟨u, ⟨huC, huy.symm ▸ hy⟩, huy⟩, fun ⟨_, ⟨_, hy⟩, huy⟩ => huy ▸ hy⟩
    have hDu : D₁ ∪ D₂ = C := by
      ext u; simp only [D₁, D₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
        fun huC => by
          have hmem : Sum.inr u ∈ B₁ ∪ B₂ := by rw [hu]; exact Finset.mem_image_of_mem Sum.inr huC
          rcases Finset.mem_union.mp hmem with h | h
          · exact Or.inl ⟨huC, h⟩
          · exact Or.inr ⟨huC, h⟩⟩
    have hDdisj : Disjoint D₁ D₂ := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact Finset.disjoint_left.mp hdisjB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hB1, hB2, hlam_eq D₁ ((Finset.filter_subset _ _).trans hC),
      hlam_eq D₂ ((Finset.filter_subset _ _).trans hC), hlam_eq C hC]
    exact hCkwl D₁ D₂ hDu hDdisj
  have hind : ∀ S : Finset 𝒯.ι, S ⊆ C →
      (contractPieces G P (N \ S)).IsKWellLinked k
        (((C \ (N \ S)).biUnion P).image Sum.inl ∪ (C ∩ (N \ S)).image Sum.inr) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using hbase
    | @insert u S huS ih =>
      intro hSub
      have hSsub : S ⊆ C := (Finset.subset_insert u S).trans hSub
      have huC : u ∈ C := hSub (Finset.mem_insert_self u S)
      have huN : u ∈ N := hC huC
      have huRem : u ∈ N \ S := Finset.mem_sdiff.mpr ⟨huN, huS⟩
      have hrem_eq : N \ insert u S = (N \ S).erase u := by
        ext l; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [hrem_eq]
      exact contractPieces_expand_one_kwl huRem (fun l hl => hPsub l (Finset.mem_sdiff.mp hl).1)
        (fun j₁ h1 j₂ h2 hne => hdisj j₁ (Finset.mem_sdiff.mp h1).1 j₂ (Finset.mem_sdiff.mp h2).1 hne)
        (hbl u huC) (fun l hl => hPsub l (hC hl))
        (fun l₁ h1 l₂ h2 hne => hdisj l₁ (hC h1) l₂ (Finset.mem_sdiff.mp h2).1 hne) (ih hSsub)
  have hfull := hind C (Finset.Subset.refl _)
  have hCrem : C \ (N \ C) = C := by
    ext u; simp only [Finset.mem_sdiff]; tauto
  have hCrem' : C ∩ (N \ C) = ∅ := by
    ext u; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]; tauto
  rw [hCrem, hCrem', Finset.image_empty, Finset.union_empty] at hfull
  have hC_eq : C.biUnion P = 𝒯.expandTorso t C := by
    unfold expandTorso
    rw [Finset.inter_eq_left.mpr (show C ⊆ 𝒯.tree.neighborFinset t from hC)]
  rw [hC_eq] at hfull
  have hrdisj : ∀ j₁ ∈ N \ C, ∀ j₂ ∈ N \ C, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂) :=
    fun j₁ h1 j₂ h2 hne => hdisj j₁ (Finset.mem_sdiff.mp h1).1 j₂ (Finset.mem_sdiff.mp h2).1 hne
  have hout : ∀ e ∈ 𝒯.expandTorso t C, e ∉ (N \ C).biUnion P := by
    intro e he hrem
    rw [← hC_eq] at he
    obtain ⟨u, huC, heu⟩ := Finset.mem_biUnion.mp he
    obtain ⟨l, hl, hel⟩ := Finset.mem_biUnion.mp hrem
    have hne : u ≠ l := fun h => (Finset.mem_sdiff.mp hl).2 (h ▸ huC)
    exact Finset.disjoint_left.mp (hdisj u (hC huC) l (Finset.mem_sdiff.mp hl).1 hne) heu hel
  have hbd_rem : ∀ D ⊆ 𝒯.expandTorso t C,
      (contractPieces G P (N \ C)).bd (D.image Sum.inl) = G.bd D := by
    intro D hD
    have hDG : D ⊆ G.edges := hD.trans (𝒯.expandTorso_subset t C)
    have hDsub : D.image Sum.inl ⊆ (contractPieces G P (N \ C)).edges := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl
        (Finset.mem_sdiff.mpr ⟨hDG he, hout e (hD he)⟩))
    rw [contractPieces_bd hrdisj hDsub]
    congr 1; ext e
    simp only [expandPieces, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_biUnion, Finset.mem_image, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
      and_false, exists_false, false_and, or_false]
    constructor
    · rintro ⟨_, he⟩; exact he
    · intro he
      refine ⟨⟨hDG he, fun ⟨l, hl, hel⟩ => hout e (hD he) (Finset.mem_biUnion.mpr
        ⟨l, Finset.mem_sdiff.mpr hl, hel⟩)⟩, he⟩
  intro B₁ B₂ hu hdisjB
  have h1s : B₁ ⊆ 𝒯.expandTorso t C := hu ▸ Finset.subset_union_left
  have h2s : B₂ ⊆ 𝒯.expandTorso t C := hu ▸ Finset.subset_union_right
  simp only [HGraph.lam] at hfull ⊢
  rw [← hbd_rem B₁ h1s, ← hbd_rem B₂ h2s, ← hbd_rem _ le_rfl]
  refine hfull (B₁.image Sum.inl) (B₂.image Sum.inl) (by rw [← Finset.image_union, hu]) ?_
  rw [Finset.disjoint_left]; intro y h1 h2
  obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨e₂, he₂, h'⟩ := Finset.mem_image.mp h2
  cases h'; exact Finset.disjoint_left.mp hdisjB he₁ he₂

/-- **Korhonen, Lemma 6.3, for torsos.** A well-linked set `C` of `𝒯.torso t` expands to a
well-linked set of `G` when the side `𝒯.edgeSide u t` of every `u ∈ C` is well-linked in `G`. -/
theorem expandTorso_isWellLinked_of_mem {G : HGraph V E} (𝒯 : SuperbranchDecomp G)
    {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t) {C : Finset 𝒯.ι}
    (hC : C ⊆ (𝒯.torso t).edges)
    (hwl : ∀ u ∈ C, G.IsWellLinked (𝒯.edgeSide u t))
    (hCwl : (𝒯.torso t).IsWellLinked C) :
    G.IsWellLinked (𝒯.expandTorso t C) := by
  have hk : (𝒯.torso t).IsKWellLinked ((𝒯.torso t).lam C) C := fun B₁ B₂ hu hd =>
    (hCwl B₁ B₂ hu hd).elim Or.inl (fun h => Or.inr (Or.inl h))
  have h := 𝒯.expandTorso_isKWellLinked_of_mem ht hC
    (fun u hu => (hwl u hu).isKBetterLinked _) hk
  exact h.isWellLinked_of_lam_le (by rw [𝒯.lam_torso ht hC])

/-- Expanding linkedness `D ⇝ {x}` in `𝒯.torso t` to `𝒯.expandTorso t D ⇝ 𝒯.edgeSide x t` in `G`
when `λ(D) < k` and every side `𝒯.edgeSide u t` is `k`-better-linked (iterated Korhonen Lemma 6.14). -/
theorem expandTorso_isLinkedInto {G : HGraph V E} (𝒯 : SuperbranchDecomp G)
    {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t) {k : ℕ}
    (hbl : ∀ u ∈ 𝒯.tree.neighborFinset t, G.IsKBetterLinked k (𝒯.edgeSide u t))
    {x : 𝒯.ι} (hx : x ∈ (𝒯.torso t).edges)
    {D : Finset 𝒯.ι} (hD : D ⊆ (𝒯.torso t).edges) (hxD : x ∈ D)
    (hlamD : (𝒯.torso t).lam D < k)
    (hlink : (𝒯.torso t).IsLinkedInto D {x}) :
    G.IsLinkedInto (𝒯.expandTorso t D) (𝒯.edgeSide x t) := by
  classical
  have hD_sub : 𝒯.expandTorso t D ⊆ G.edges := 𝒯.expandTorso_subset t D
  have hxt_sub : 𝒯.edgeSide x t ⊆ 𝒯.expandTorso t D := fun e he =>
    Finset.mem_biUnion.mpr ⟨x, Finset.mem_inter.mpr ⟨hxD, hx⟩, he⟩
  refine ⟨hxt_sub, fun Z hXZ hZD => ?_⟩
  by_contra hlt
  push Not at hlt
  have hZ_sub : Z ⊆ G.edges := hZD.trans hD_sub
  have hZ_lam : G.lam Z < k := lt_trans hlt (by rwa [𝒯.lam_torso ht hD] at hlamD)
  let splits (W : Finset E) : Finset 𝒯.ι := (D.erase x).filter fun u =>
    (𝒯.edgeSide u t ∩ W).Nonempty ∧ (𝒯.edgeSide u t \ W).Nonempty
  let cands : Finset (Finset E) := (𝒯.expandTorso t D).powerset.filter fun W =>
    𝒯.edgeSide x t ⊆ W ∧ G.lam W < G.lam (𝒯.expandTorso t D)
  have hZ_mem : Z ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZD, hXZ, hlt⟩
  obtain ⟨W, hW_mem, hW_min⟩ := cands.exists_min_image (fun W => (splits W).card) ⟨Z, hZ_mem⟩
  have hWD : W ⊆ 𝒯.expandTorso t D := Finset.mem_powerset.mp (Finset.mem_filter.mp hW_mem).1
  have hXW : 𝒯.edgeSide x t ⊆ W := (Finset.mem_filter.mp hW_mem).2.1
  have hW_lt : G.lam W < G.lam (𝒯.expandTorso t D) := (Finset.mem_filter.mp hW_mem).2.2
  have hW_sub : W ⊆ G.edges := hWD.trans hD_sub
  have hW_lam : G.lam W < k := lt_trans hW_lt (by rwa [𝒯.lam_torso ht hD] at hlamD)
  by_cases hsp_ne : (splits W).Nonempty
  · obtain ⟨u, hu_sp⟩ := hsp_ne
    have hu_er : u ∈ D.erase x := (Finset.mem_filter.mp hu_sp).1
    have huD : u ∈ D := Finset.mem_of_mem_erase hu_er
    have hux : u ≠ x := Finset.ne_of_mem_erase hu_er
    have huN : u ∈ 𝒯.tree.neighborFinset t := hD huD
    let A := 𝒯.edgeSide u t
    have hA_sub : A ⊆ G.edges := 𝒯.edgeSide_subset u t
    have hA_in_D : A ⊆ 𝒯.expandTorso t D := fun e he =>
      Finset.mem_biUnion.mpr ⟨u, Finset.mem_inter.mpr ⟨huD, huN⟩, he⟩
    have hA_disj_x : Disjoint A (𝒯.edgeSide x t) :=
      𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp huN) (𝒯.mem_nbr.mp hx) hux
    have hA_disj_other : ∀ v ∈ D.erase x, v ≠ u → Disjoint A (𝒯.edgeSide v t) := fun v hv hvu =>
      𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp huN) (𝒯.mem_nbr.mp (hD (Finset.mem_of_mem_erase hv))) hvu.symm
    have hstep : G.lam (W ∪ A) ≤ G.lam W ∨ G.lam (W \ A) ≤ G.lam W := by
      have hsubmod := G.lam_submodular W A
      have hposimod := G.lam_sdiff_add_sdiff W A
      have hbi : (A ∩ W) ∪ (A \ W) = A := by
        ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hbdj : Disjoint (A ∩ W) (A \ W) := Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
      have hWint : W ∩ A = A ∩ W := Finset.inter_comm W A
      have hA_lam : G.lam (𝒯.edgeSide u t) = G.lam A := rfl
      rcases hbl u huN with hAwl | ⟨hAkwl, hAcwl⟩
      · rcases hAwl (A ∩ W) (A \ W) hbi hbdj with h1 | h2
        · left; rw [hWint] at hsubmod; omega
        · right; omega
      · rcases hAkwl (A ∩ W) (A \ W) hbi hbdj with h1 | h2 | ⟨h1, h2⟩
        · left; rw [hWint] at hsubmod; omega
        · right; omega
        · have hAc_bi : (W \ A) ∪ (G.compl (W ∪ A)) = G.compl A := by
            ext e; simp only [Finset.mem_union, Finset.mem_sdiff, HGraph.mem_compl]
            constructor
            · rintro (⟨heW, heNotA⟩ | ⟨heG, heNot⟩)
              · exact ⟨hW_sub heW, heNotA⟩
              · exact ⟨heG, fun h => heNot (Or.inr h)⟩
            · rintro ⟨heG, heNotA⟩
              by_cases heW : e ∈ W
              · exact Or.inl ⟨heW, heNotA⟩
              · exact Or.inr ⟨heG, fun h => by rcases h with h | h; exact heW h; exact heNotA h⟩
          have hAc_disj : Disjoint (W \ A) (G.compl (W ∪ A)) := by
            rw [Finset.disjoint_left]; intro e h1' h2'
            exact (HGraph.mem_compl.mp h2').2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp h1').1)
          rcases hAcwl (W \ A) (G.compl (W ∪ A)) hAc_bi hAc_disj with hc1 | hc2
          · exfalso; rw [G.lam_compl] at hc1; change G.lam A ≤ _ at hc1; omega
          · exfalso; rw [G.lam_compl, G.lam_compl] at hc2; change G.lam A ≤ _ at hc2
            rw [hWint] at hsubmod; omega
    rcases hstep with hle | hle
    · have hmem' : W ∪ A ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset hWD hA_in_D),
         hXW.trans Finset.subset_union_left, lt_of_le_of_lt hle hW_lt⟩
      have hssub : splits (W ∪ A) ⊂ splits W := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨u, hu_sp, fun h => ?_⟩
          obtain ⟨e, he⟩ := (Finset.mem_filter.mp h).2.2
          exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp he).1)
        · intro v hv
          have hv1 := (Finset.mem_filter.mp hv).1
          have hvne : v ≠ u := by
            rintro rfl
            obtain ⟨e, he⟩ := (Finset.mem_filter.mp hv).2.2
            exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp he).1)
          have hdj := hA_disj_other v hv1 hvne
          have h1 : 𝒯.edgeSide v t ∩ (W ∪ A) = 𝒯.edgeSide v t ∩ W := by
            ext e; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨hev, h⟩ => ⟨hev, h.resolve_right (Finset.disjoint_right.mp hdj hev)⟩,
              fun ⟨hev, hW⟩ => ⟨hev, Or.inl hW⟩⟩
          have h2 : 𝒯.edgeSide v t \ (W ∪ A) = 𝒯.edgeSide v t \ W := by
            ext e; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
            exact ⟨fun ⟨hev, hW, _⟩ => ⟨hev, hW⟩,
              fun ⟨hev, hW⟩ => ⟨hev, hW, Finset.disjoint_right.mp hdj hev⟩⟩
          exact Finset.mem_filter.mpr ⟨hv1, h1 ▸ (Finset.mem_filter.mp hv).2.1, h2 ▸ (Finset.mem_filter.mp hv).2.2⟩
      have := hW_min (W ∪ A) hmem'
      have := Finset.card_lt_card hssub
      omega
    · have hmem' : W \ A ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hWD),
         fun e he => Finset.mem_sdiff.mpr ⟨hXW he, Finset.disjoint_right.mp hA_disj_x he⟩,
         lt_of_le_of_lt hle hW_lt⟩
      have hssub : splits (W \ A) ⊂ splits W := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨u, hu_sp, fun h => ?_⟩
          obtain ⟨e, he⟩ := (Finset.mem_filter.mp h).2.1
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).2 (Finset.mem_inter.mp he).1
        · intro v hv
          have hv1 := (Finset.mem_filter.mp hv).1
          have hvne : v ≠ u := by
            rintro rfl
            obtain ⟨e, he⟩ := (Finset.mem_filter.mp hv).2.1
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).2 (Finset.mem_inter.mp he).1
          have hdj := hA_disj_other v hv1 hvne
          have h1 : 𝒯.edgeSide v t ∩ (W \ A) = 𝒯.edgeSide v t ∩ W := by
            ext e; simp only [Finset.mem_inter, Finset.mem_sdiff]
            exact ⟨fun ⟨hev, hW, _⟩ => ⟨hev, hW⟩,
              fun ⟨hev, hW⟩ => ⟨hev, hW, Finset.disjoint_right.mp hdj hev⟩⟩
          have h2 : 𝒯.edgeSide v t \ (W \ A) = 𝒯.edgeSide v t \ W := by
            ext e; simp only [Finset.mem_sdiff]
            exact ⟨fun ⟨hev, hnot⟩ => ⟨hev, fun hW => hnot ⟨hW, Finset.disjoint_right.mp hdj hev⟩⟩,
              fun ⟨hev, hnotW⟩ => ⟨hev, fun h => hnotW h.1⟩⟩
          exact Finset.mem_filter.mpr ⟨hv1, h1 ▸ (Finset.mem_filter.mp hv).2.1, h2 ▸ (Finset.mem_filter.mp hv).2.2⟩
      have := hW_min (W \ A) hmem'
      have := Finset.card_lt_card hssub
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hsp_ne
    let D' : Finset 𝒯.ι := insert x ((D.erase x).filter fun u => (𝒯.edgeSide u t ∩ W).Nonempty)
    have hD'D : D' ⊆ D := Finset.insert_subset hxD ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
    have hW_eq : W = 𝒯.expandTorso t D' := by
      apply Finset.Subset.antisymm
      · intro e heW
        obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp (hWD heW)
        have huD := (Finset.mem_inter.mp hu).1
        have huN := (Finset.mem_inter.mp hu).2
        refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_inter.mpr ⟨?_, huN⟩, heu⟩
        by_cases hux : u = x
        · subst hux; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hux, huD⟩, ⟨e, Finset.mem_inter.mpr ⟨heu, heW⟩⟩⟩)
      · intro e he
        obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp he
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hu).1 with rfl | huF
        · exact hXW heu
        · have hu_er := (Finset.mem_filter.mp huF).1
          have hne_int := (Finset.mem_filter.mp huF).2
          by_contra heNotW
          exact Finset.notMem_empty u (hsp_ne ▸ Finset.mem_filter.mpr
            ⟨hu_er, hne_int, ⟨e, Finset.mem_sdiff.mpr ⟨heu, heNotW⟩⟩⟩)
    have hlam_W : G.lam W = (𝒯.torso t).lam D' := by
      rw [hW_eq, ← 𝒯.lam_torso ht (hD'D.trans hD)]
    have hlam_D : G.lam (𝒯.expandTorso t D) = (𝒯.torso t).lam D := (𝒯.lam_torso ht hD).symm
    have hge := hlink.2 D' (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) hD'D
    omega

/-! ## Korhonen, Lemma 10.2 (`lem:colsetslinkedargument`) -/

/-- **Korhonen, Lemma 10.2 (`lem:colsetslinkedargument`):**
> Let `𝒯 = (T, ℒ)` be a superbranch decomposition of a hypergraph `G`, `k ≥ 1` an integer, and
> `t ∈ V_int(T)` so that for all `u ∈ N_T(t)` the set `ℒ(ut⃗)` is `k`-better-linked.
> Let also `x ∈ N_T(t)` so that `ℒ(xt⃗)` is well-linked.
> Let `(C₁, …, C_h)` be a partition of `E(torso(t)) \ {e_x}` into non-empty sets so that for all
> `i ∈ [h]`, `C_i` is `k`-well-linked in `torso(t)`, `C̄_i` is linked into `{e_x}` in `torso(t)`,
> and `λ(C_i) < k` for all `i < h`.
> Then for all `i ∈ [h]`, `C_i ▷ 𝒯` is `k`-well-linked in `G` and `C̄_i ▷ 𝒯` is well-linked in `G`. -/
theorem expandTorso_kWellLinked_and_compl_wellLinked {G : HGraph V E} (𝒯 : SuperbranchDecomp G)
    {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t) {k : ℕ}
    (hbl : ∀ u ∈ 𝒯.tree.neighborFinset t, G.IsKBetterLinked k (𝒯.edgeSide u t))
    {x : 𝒯.ι} (hx : x ∈ 𝒯.tree.neighborFinset t) (hxwl : G.IsWellLinked (𝒯.edgeSide x t))
    {h : ℕ} (_hh : 1 ≤ h) (C : Fin h → Finset 𝒯.ι)
    (hC_disj : ∀ i j : Fin h, i ≠ j → Disjoint (C i) (C j))
    (hC_cover : Finset.univ.biUnion C = (𝒯.torso t).edges.erase x)
    (hC_kwl : ∀ i : Fin h, (𝒯.torso t).IsKWellLinked k (C i))
    (hC_link : ∀ i : Fin h, (𝒯.torso t).IsLinkedInto ((𝒯.torso t).compl (C i)) {x})
    (hC_small : ∀ i : Fin h, i.1 + 1 < h → (𝒯.torso t).lam (C i) < k) :
    ∀ i : Fin h,
      G.IsKWellLinked k (𝒯.expandTorso t (C i)) ∧
      G.IsWellLinked (G.compl (𝒯.expandTorso t (C i))) := by
  classical
  have hC_sub : ∀ i : Fin h, C i ⊆ (𝒯.torso t).edges := fun i u hu =>
    Finset.mem_of_mem_erase (hC_cover ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩)
  have hx_notC : ∀ i : Fin h, x ∉ C i := fun i h =>
    Finset.notMem_erase x (𝒯.torso t).edges (hC_cover ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
  have hpart1 : ∀ i : Fin h, G.IsKWellLinked k (𝒯.expandTorso t (C i)) := fun i =>
    𝒯.expandTorso_isKWellLinked ht hbl (hC_sub i) (hC_kwl i)
  have hpart2 : ∀ i : Fin h, i.1 + 1 < h → G.IsWellLinked (G.compl (𝒯.expandTorso t (C i))) := by
    intro i hi
    have hcompl_eq := 𝒯.expandTorso_compl ht (hC_sub i)
    have hlam_c : (𝒯.torso t).lam ((𝒯.torso t).compl (C i)) < k := by
      rw [HGraph.lam_compl]; exact hC_small i hi
    have hx_in_c : x ∈ (𝒯.torso t).compl (C i) := HGraph.mem_compl.mpr ⟨hx, hx_notC i⟩
    have hlinkG := 𝒯.expandTorso_isLinkedInto ht hbl hx ((𝒯.torso t).compl_subset (C i))
      hx_in_c hlam_c (hC_link i)
    rw [← hcompl_eq]
    exact hxwl.of_isLinkedInto hlinkG
  have hpart3 : ∀ i : Fin h, i.1 + 1 = h → G.IsWellLinked (G.compl (𝒯.expandTorso t (C i))) := by
    intro i₀ hi₀
    let P : Fin h → Finset E := fun j => 𝒯.expandTorso t (C j)
    let W₀ : Finset E := G.compl (P i₀)
    let pieces : Finset (Fin h) := Finset.univ.erase i₀
    have hPsub : ∀ j : Fin h, P j ⊆ G.edges := fun j => 𝒯.expandTorso_subset t (C j)
    have hdisj_all : ∀ j₁ j₂ : Fin h, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂) := by
      intro j₁ j₂ hne
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨u₁, hu₁, he₁⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨u₂, hu₂, he₂⟩ := Finset.mem_biUnion.mp h2
      have hueq : u₁ = u₂ := by
        by_contra hune
        exact Finset.disjoint_left.mp
          (𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp (Finset.mem_inter.mp hu₁).2)
            (𝒯.mem_nbr.mp (Finset.mem_inter.mp hu₂).2) hune) he₁ he₂
      exact Finset.disjoint_left.mp (hC_disj j₁ j₂ hne)
        (Finset.mem_inter.mp hu₁).1 (hueq ▸ (Finset.mem_inter.mp hu₂).1)
    have hCj_wl : ∀ j ∈ pieces, G.IsWellLinked (P j) := by
      intro j hj
      have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
      have hjlt : j.1 + 1 < h := by
        have := j.2; have : j.1 ≠ i₀.1 := fun heq => hji (Fin.ext heq); omega
      exact (hpart1 j).isWellLinked_of_lam_le
        (by rw [← 𝒯.lam_torso ht (hC_sub j)]; exact le_of_lt (hC_small j hjlt))
    have hPjW : ∀ j ∈ pieces, P j ⊆ W₀ := fun j hj e he =>
      HGraph.mem_compl.mpr ⟨hPsub j he,
        Finset.disjoint_left.mp (hdisj_all j i₀ (Finset.ne_of_mem_erase hj)) he⟩
    have hdiff_eq_x : W₀ \ pieces.biUnion P = 𝒯.edgeSide x t := by
      ext e
      simp only [W₀, P, Finset.mem_sdiff, HGraph.mem_compl, Finset.mem_biUnion, pieces,
        Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨heG, heNot0⟩, hnotRem⟩
        have hmemU : e ∈ (𝒯.tree.neighborFinset t).biUnion (fun u => 𝒯.edgeSide u t) := by
          rw [𝒯.biUnion_edgeSide_eq_edges ht]; exact heG
        obtain ⟨u, huN, heu⟩ := Finset.mem_biUnion.mp hmemU
        by_cases hux : u = x
        · rwa [← hux]
        · exfalso
          have hu_er : u ∈ (𝒯.torso t).edges.erase x := Finset.mem_erase.mpr ⟨hux, huN⟩
          rw [← hC_cover] at hu_er
          obtain ⟨j, _, huj⟩ := Finset.mem_biUnion.mp hu_er
          have he_j : e ∈ 𝒯.expandTorso t (C j) :=
            Finset.mem_biUnion.mpr ⟨u, Finset.mem_inter.mpr ⟨huj, huN⟩, heu⟩
          by_cases hji : j = i₀
          · subst hji; exact heNot0 he_j
          · exact hnotRem ⟨j, hji, he_j⟩
      · intro hex
        refine ⟨⟨𝒯.edgeSide_subset x t hex, ?_⟩, ?_⟩
        · intro h0
          obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp h0
          have hux : u ≠ x := fun h => hx_notC i₀ (h ▸ (Finset.mem_inter.mp hu).1)
          exact Finset.disjoint_left.mp
            (𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp (Finset.mem_inter.mp hu).2)
              (𝒯.mem_nbr.mp hx) hux) heu hex
        · rintro ⟨j, _, hej⟩
          obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp hej
          have hux : u ≠ x := fun h => hx_notC j (h ▸ (Finset.mem_inter.mp hu).1)
          exact Finset.disjoint_left.mp
            (𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp (Finset.mem_inter.mp hu).2)
              (𝒯.mem_nbr.mp hx) hux) heu hex
    have hbase : (contractPieces G P pieces).IsWellLinked
        ((W₀ \ pieces.biUnion P).image Sum.inl ∪ pieces.image Sum.inr) := by
      let H := contractPieces G P pieces
      let WS := (W₀ \ pieces.biUnion P).image Sum.inl ∪ pieces.image Sum.inr
      let Ax : Finset (E ⊕ Fin h) := (𝒯.edgeSide x t).image Sum.inl
      have hdisj_p : ∀ j₁ ∈ pieces, ∀ j₂ ∈ pieces, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂) :=
        fun j₁ _ j₂ _ hne => hdisj_all j₁ j₂ hne
      have hx_disj : Disjoint (𝒯.edgeSide x t) (pieces.biUnion P) := by
        rw [← hdiff_eq_x]; exact Finset.sdiff_disjoint
      have hAx_wl : H.IsWellLinked Ax :=
        contractPieces_inl_isWellLinked hdisj_p (𝒯.edgeSide_subset x t) hx_disj hxwl
      have hAx_sub : Ax ⊆ WS := by
        dsimp only [Ax, WS]; rw [← hdiff_eq_x]; exact Finset.subset_union_left
      have hWS_sub : WS ⊆ H.edges := Finset.union_subset
        ((Finset.image_subset_image (Finset.sdiff_subset_sdiff (G.compl_subset _) (Finset.Subset.refl _))).trans
          Finset.subset_union_left)
        Finset.subset_union_right
      have hWS_link : H.IsLinkedInto WS Ax := by
        refine ⟨hAx_sub, fun Z hAxZ hZWS => ?_⟩
        let J : Finset (Fin h) := pieces.filter fun j => Sum.inr j ∈ Z
        let D_torso : Finset 𝒯.ι := insert x (J.biUnion C)
        have hD_sub : D_torso ⊆ (𝒯.torso t).compl (C i₀) := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huJ
          · exact HGraph.mem_compl.mpr ⟨hx, hx_notC i₀⟩
          · obtain ⟨j, hjJ, huj⟩ := Finset.mem_biUnion.mp huJ
            have hji : j ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_filter.mp hjJ).1
            exact HGraph.mem_compl.mpr ⟨hC_sub j huj, Finset.disjoint_left.mp (hC_disj j i₀ hji) huj⟩
        have hexpZ : expandPieces G P pieces Z = 𝒯.expandTorso t D_torso := by
          ext e
          simp only [expandPieces, D_torso, J, P, expandTorso, Finset.mem_union, Finset.mem_filter,
            Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro (⟨⟨_, _⟩, heZ⟩ | ⟨j, ⟨hjP, hjZ⟩, ⟨u, ⟨huC, huN⟩, heu⟩⟩)
            · rcases Finset.mem_union.mp (hZWS heZ) with h | h
              · obtain ⟨e', he', h'⟩ := Finset.mem_image.mp h; cases h'
                rw [hdiff_eq_x] at he'
                exact ⟨x, ⟨Or.inl rfl, hx⟩, he'⟩
              · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h; cases h'
            · exact ⟨u, ⟨Or.inr ⟨j, ⟨hjP, hjZ⟩, huC⟩, huN⟩, heu⟩
          · rintro ⟨u, ⟨rfl | ⟨j, ⟨hjP, hjZ⟩, huj⟩, huN⟩, heu⟩
            · have heNotRem : ¬∃ a ∈ pieces, ∃ a_1, (a_1 ∈ C a ∧ a_1 ∈ 𝒯.tree.neighborFinset t) ∧
                  e ∈ 𝒯.edgeSide a_1 t := by
                simpa [P, expandTorso, Finset.mem_biUnion, Finset.mem_inter] using
                  Finset.disjoint_left.mp hx_disj heu
              exact Or.inl ⟨⟨𝒯.edgeSide_subset u t heu, heNotRem⟩,
                hAxZ (Finset.mem_image_of_mem Sum.inl heu)⟩
            · exact Or.inr ⟨j, ⟨hjP, hjZ⟩, ⟨u, ⟨huj, huN⟩, heu⟩⟩
        have hexpWS : expandPieces G P pieces WS = 𝒯.expandTorso t ((𝒯.torso t).compl (C i₀)) := by
          rw [𝒯.expandTorso_compl ht (hC_sub i₀)]
          ext e
          simp only [expandPieces, WS, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
            Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro (⟨_, (⟨e', ⟨heW, _⟩, h'⟩ | ⟨_, _, h'⟩)⟩ | ⟨j, ⟨hjP, _⟩, hej⟩)
            · cases h'; exact heW
            · cases h'
            · exact hPjW j hjP hej
          · intro heW
            by_cases her : e ∈ pieces.biUnion P
            · obtain ⟨j, hjP, hej⟩ := Finset.mem_biUnion.mp her
              exact Or.inr ⟨j, ⟨hjP, Or.inr ⟨j, hjP, rfl⟩⟩, hej⟩
            · have her' : ¬∃ a ∈ pieces, e ∈ P a := by simpa [Finset.mem_biUnion] using her
              exact Or.inl ⟨⟨G.compl_subset _ heW, her'⟩, Or.inl ⟨e, ⟨heW, her'⟩, rfl⟩⟩
        have h1 : H.lam WS = G.lam (𝒯.expandTorso t ((𝒯.torso t).compl (C i₀))) := by
          simp only [HGraph.lam, H, contractPieces_bd hdisj_p hWS_sub, hexpWS]
        have h2 : H.lam Z = G.lam (𝒯.expandTorso t D_torso) := by
          simp only [HGraph.lam, H, contractPieces_bd hdisj_p (hZWS.trans hWS_sub), hexpZ]
        rw [h1, h2, ← 𝒯.lam_torso ht ((𝒯.torso t).compl_subset _),
          ← 𝒯.lam_torso ht (hD_sub.trans ((𝒯.torso t).compl_subset _))]
        exact (hC_link i₀).2 D_torso (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) hD_sub
      exact hAx_wl.of_isLinkedInto hWS_link
    have hind : ∀ S : Finset (Fin h), S ⊆ pieces →
        (contractPieces G P (pieces \ S)).IsWellLinked
          ((W₀ \ (pieces \ S).biUnion P).image Sum.inl ∪ (pieces \ S).image Sum.inr) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simpa using hbase
      | @insert j S hjS ih =>
        intro hSub
        have hSsub : S ⊆ pieces := (Finset.subset_insert j S).trans hSub
        have hjRem : j ∈ pieces \ S := Finset.mem_sdiff.mpr ⟨hSub (Finset.mem_insert_self j S), hjS⟩
        have hrem_eq : pieces \ insert j S = (pieces \ S).erase j := by
          ext l; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hrem_eq]
        exact contractPieces_expand_one_wl hjRem (fun l _ => hPsub l)
          (fun j₁ _ j₂ _ hne => hdisj_all j₁ j₂ hne)
          (G.compl_subset _) (hPjW j (hSub (Finset.mem_insert_self j S)))
          (hCj_wl j (hSub (Finset.mem_insert_self j S))) (ih hSsub)
    have hfull := hind pieces (Finset.Subset.refl _)
    rw [Finset.sdiff_self] at hfull
    simp only [Finset.biUnion_empty, Finset.sdiff_empty, Finset.image_empty, Finset.union_empty] at hfull
    have hbd_empty : ∀ D ⊆ G.edges, (contractPieces G P ∅).bd (D.image Sum.inl) = G.bd D := by
      intro D hD
      have hDsub : D.image Sum.inl ⊆ (contractPieces G P ∅).edges := by
        intro y hy
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl (by simp [hD he]))
      rw [contractPieces_bd (fun _ h => (Finset.notMem_empty _ h).elim) hDsub]
      congr 1; ext e; simp [expandPieces, Finset.mem_image]
      exact fun h => hD h
    intro B₁ B₂ hu hdisjB
    have h1s : B₁ ⊆ G.edges := (hu ▸ Finset.subset_union_left).trans (G.compl_subset _)
    have h2s : B₂ ⊆ G.edges := (hu ▸ Finset.subset_union_right).trans (G.compl_subset _)
    simp only [HGraph.lam] at hfull ⊢
    rw [← hbd_empty B₁ h1s, ← hbd_empty B₂ h2s, ← hbd_empty W₀ (G.compl_subset _)]
    refine hfull (B₁.image Sum.inl) (B₂.image Sum.inl) (by rw [← Finset.image_union, hu]) ?_
    rw [Finset.disjoint_left]; intro y h1 h2
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨e₂, he₂, h'⟩ := Finset.mem_image.mp h2
    cases h'; exact Finset.disjoint_left.mp hdisjB he₁ he₂
  intro i
  refine ⟨hpart1 i, ?_⟩
  by_cases hi : i.1 + 1 < h
  · exact hpart2 i hi
  · exact hpart3 i (by have := i.2; omega)

/-! ## Korhonen, Lemma 10.3 (`lem:multipvioldwl`) -/

/-- **Korhonen, Lemma 10.3 (`lem:multipvioldwl`):**
> Let `𝒯 = (T, ℒ)` be a superbranch decomposition of a hypergraph `G`. Let `t ∈ V_int(T)` so that
> for all `v ∈ N_T(t)`, except at most one, `ℒ(vt⃗)` is well-linked in `G`. Let `X` be a
> multiplicity-`3`-violator in `torso(t)`. If `C ⊆ X` and `|C| = 2`, then `(C ▷ 𝒯, C̄ ▷ 𝒯)` is a
> doubly well-linked separation of `G`. -/
theorem expandTorso_isDoublyWellLinked_of_isMultViolator {G : HGraph V E}
    (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t)
    (hwl_all_but_one : ∀ u ∈ 𝒯.tree.neighborFinset t, ∀ v ∈ 𝒯.tree.neighborFinset t,
      u ≠ v → G.IsWellLinked (𝒯.edgeSide u t) ∨ G.IsWellLinked (𝒯.edgeSide v t))
    {X C : Finset 𝒯.ι} (hX : (𝒯.torso t).IsMultViolator 3 X)
    (hCX : C ⊆ X) (hC2 : C.card = 2) :
    G.IsDoublyWellLinked (𝒯.expandTorso t C) := by
  have hC_sub : C ⊆ (𝒯.torso t).edges := hCX.trans hX.1
  have hbd_C_sub : ∀ w ∈ X, G.bd (𝒯.expandTorso t C) ⊆ G.bd (𝒯.edgeSide w t) := by
    intro w hwX a ha
    rw [← 𝒯.bd_torso ht hC_sub] at ha
    obtain ⟨⟨u, huC, _, hau⟩, _⟩ := HGraph.mem_bd.mp ha
    have ha_w : a ∈ (𝒯.torso t).inc w := (hX.2.2 u (hCX huC) w hwX) ▸ hau
    exact ha_w
  have hside_wl : ∀ D : Finset 𝒯.ι, D ⊆ (𝒯.torso t).edges →
      2 ≤ (D ∩ X).card →
      (∀ w ∈ X, G.bd (𝒯.expandTorso t D) ⊆ G.bd (𝒯.edgeSide w t)) →
      G.IsWellLinked (𝒯.expandTorso t D) := by
    intro D hD hD2 hbd_all
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (D ∩ X).card)
    have hex_wl : ∃ w ∈ D ∩ X, G.IsWellLinked (𝒯.edgeSide w t) := by
      rcases hwl_all_but_one u (hD (Finset.mem_inter.mp hu).1)
          v (hD (Finset.mem_inter.mp hv).1) huv with h | h
      · exact ⟨u, hu, h⟩
      · exact ⟨v, hv, h⟩
    obtain ⟨w, hw, hw_wl⟩ := hex_wl
    have hwD := (Finset.mem_inter.mp hw).1
    have hwX := (Finset.mem_inter.mp hw).2
    have hw_sub : 𝒯.edgeSide w t ⊆ 𝒯.expandTorso t D := fun e he =>
      Finset.mem_biUnion.mpr ⟨w, Finset.mem_inter.mpr ⟨hwD, hD hwD⟩, he⟩
    exact hw_wl.of_isLinkedInto
      (HGraph.isLinkedInto_of_bd_subset hw_sub (𝒯.expandTorso_subset t D) (hbd_all w hwX))
  have hCX_card : (C ∩ X).card = 2 := by rw [Finset.inter_eq_left.mpr hCX, hC2]
  have hCcX_card : 2 ≤ ((𝒯.torso t).compl C ∩ X).card := by
    have heq : (𝒯.torso t).compl C ∩ X = X \ C := by
      ext u; simp only [Finset.mem_inter, HGraph.mem_compl, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨_, hnot⟩, hX'⟩ => ⟨hX', hnot⟩, fun ⟨hX', hnot⟩ => ⟨⟨hX.1 hX', hnot⟩, hX'⟩⟩
    rw [heq]
    have h1 := Finset.card_sdiff_add_card_eq_card hCX
    have h2 := hX.2.1
    omega
  refine ⟨hside_wl C hC_sub (by omega) hbd_C_sub, ?_⟩
  rw [← 𝒯.expandTorso_compl ht hC_sub]
  refine hside_wl ((𝒯.torso t).compl C) ((𝒯.torso t).compl_subset C) hCcX_card (fun w hwX => ?_)
  rw [𝒯.expandTorso_compl ht hC_sub, G.bd_compl]
  exact hbd_C_sub w hwX

end SuperbranchDecomp

end MinorDecomp
