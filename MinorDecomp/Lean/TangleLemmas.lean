module

public import MinorDecomp.Lean.WellLinked
import MinorDecomp.Wram.FastArithHook

/-!
# Tangle lemmas (Korhonen, Section 6.3)

This file formalizes Section 6.3 of Korhonen, *Linear-Time Algorithms for
`k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*, arXiv:2411.02658v1:

* **Lemma 6.17** (`HGraph.Distinguishes.push_bipartition`, `lem:tangledistpushing`): pushing a
  tangle-distinguishing separation into one side of a bipartition of order `≤ λ(A)`.
* **Lemma 6.18** (`HGraph.exists_nice_distinguisher`, `lem:tangdistinguisherprops`): existence of
  a minimal distinguisher `(A, Ā)` with `λ(A) < k`, `|V(A)| ≤ |V(Ā)|`, doubly well-linked, and
  `A` internally connected.
* **Lemma 6.21** (`HGraph.Distinguishes.uncross_mixedKWellLinked`, `lem:tangledisuncross`):
  uncrossing a tangle-distinguishing separation of order `< k` with a mixed-`k`-well-linked
  separation.
* **Lemma 6.22** (`HGraph.exists_tangle_lift`, `lem:tanglelifting`): lifting a tangle of `G ◁ A`
  through a tri-well-linked set `A` when `e_A ∈ C ∈ 𝒯`.
* **Lemma 6.27** (`HGraph.exists_tangle_of_isDoublyTriWellLinked`, `lem:doublytriwltangle`):
  constructing a tangle of order `λ(A)` from a doubly tri-well-linked separation `(A, Ā)`.
* **Lemma 6.31** (`HGraph.branchWidth_contractSet_le_or`, `lem:tangleunbreakablebwsmall`): in a
  `k`-tangle-unbreakable hypergraph, a doubly tri-well-linked separation `(A, Ā)` of order `< k`
  has `bw(G ◁ A) ≤ λ(A)` or `bw(G ◁ Ā) ≤ λ(A)` (using Lemma 3.6).
* **Lemma 6.32** (`HGraph.IsTangleUnbreakable.contractSet`, `lem:tungunbhered`): contracting
  either side of a doubly tri-well-linked separation preserves `k`-tangle-unbreakability.
-/

@[expose] public section

namespace MinorDecomp

namespace HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- **Korhonen, Lemma 6.17 (`lem:tangledistpushing`):**
> Let `G` be a hypergraph and `(A, Ā)` a separation of `G` that distinguishes a tangle `𝒯₁` from
> a tangle `𝒯₂`. If there exists a bipartition `(B₁, B₂)` of `A` so that `λ(Bᵢ) ≤ λ(A)` for both
> `i ∈ {1, 2}`, then either `(B₁, B̄₁)` or `(B₂, B̄₂)` distinguishes `𝒯₁` from `𝒯₂`. -/
theorem Distinguishes.push_bipartition {G : HGraph V E} {A B₁ B₂ : Finset E}
    {k₁ k₂ : ℕ} {𝒯₁ 𝒯₂ : Set (Finset E)}
    (hdist : G.Distinguishes A k₁ k₂ 𝒯₁ 𝒯₂)
    (hu : B₁ ∪ B₂ = A) (_hdisj : Disjoint B₁ B₂)
    (hle1 : G.lam B₁ ≤ G.lam A) (hle2 : G.lam B₂ ≤ G.lam A) :
    G.Distinguishes B₁ k₁ k₂ 𝒯₁ 𝒯₂ ∨ G.Distinguishes B₂ k₁ k₂ 𝒯₁ 𝒯₂ := by
  obtain ⟨hAsub, h𝒯₁, h𝒯₂, hA1, hcA2⟩ := hdist
  have hB₁A : B₁ ⊆ A := hu ▸ Finset.subset_union_left
  have hB₂A : B₂ ⊆ A := hu ▸ Finset.subset_union_right
  have hB₁sub : B₁ ⊆ G.edges := hB₁A.trans hAsub
  have hB₂sub : B₂ ⊆ G.edges := hB₂A.trans hAsub
  have hA_lt1 : G.lam A < k₁ := h𝒯₁.order_lt hA1
  have hA_lt2 : G.lam A < k₂ := by have := h𝒯₂.order_lt hcA2; rwa [G.lam_compl] at this
  have hB₁_1 : B₁ ∈ 𝒯₁ := h𝒯₁.subset_mem hA1 hB₁A (lt_of_le_of_lt hle1 hA_lt1)
  have hB₂_1 : B₂ ∈ 𝒯₁ := h𝒯₁.subset_mem hA1 hB₂A (lt_of_le_of_lt hle2 hA_lt1)
  rcases h𝒯₂.orient hB₁sub (lt_of_le_of_lt hle1 hA_lt2) with hB₁_2 | hcB₁_2
  · rcases h𝒯₂.orient hB₂sub (lt_of_le_of_lt hle2 hA_lt2) with hB₂_2 | hcB₂_2
    · exfalso
      have hcov : B₁ ∪ B₂ ∪ G.compl A = G.edges := by rw [hu, G.union_compl hAsub]
      exact h𝒯₂.no_cover hB₁_2 hB₂_2 hcA2 hcov
    · exact Or.inr ⟨hB₂sub, h𝒯₁, h𝒯₂, hB₂_1, hcB₂_2⟩
  · exact Or.inl ⟨hB₁sub, h𝒯₁, h𝒯₂, hB₁_1, hcB₁_2⟩

/-- **Korhonen, Lemma 6.18 (`lem:tangdistinguisherprops`):**
> Let `G` be a hypergraph. If `G` contains a separation of order `< k` that distinguishes two
> tangles, then `G` contains a separation `(A, Ā)` so that `(A, Ā)` distinguishes two tangles,
> `λ(A) < k`, `|V(A)| ≤ |V(Ā)|`, `(A, Ā)` is doubly well-linked, and `A` is internally
> connected. -/
theorem exists_nice_distinguisher {G : HGraph V E} {k : ℕ}
    (hex : ∃ A k₁ k₂ 𝒯₁ 𝒯₂, G.Distinguishes A k₁ k₂ 𝒯₁ 𝒯₂ ∧ G.lam A < k) :
    ∃ A k₁ k₂ 𝒯₁ 𝒯₂, G.Distinguishes A k₁ k₂ 𝒯₁ 𝒯₂ ∧ G.lam A < k ∧
      (G.edgeVerts A).card ≤ (G.edgeVerts (G.compl A)).card ∧
      G.IsDoublyWellLinked A ∧ G.IsInternallyConnected A := by
  classical
  let P (A : Finset E) : Prop :=
    G.lam A < k ∧ ∃ k₁ k₂ 𝒯₁ 𝒯₂, G.Distinguishes A k₁ k₂ 𝒯₁ 𝒯₂
  let S₀ : Finset (Finset E) := G.edges.powerset.filter P
  have hS₀_ne : S₀.Nonempty := by
    obtain ⟨A₀, k₁, k₂, 𝒯₁, 𝒯₂, hd, hlt⟩ := hex
    exact ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hd.1, hlt, k₁, k₂, 𝒯₁, 𝒯₂, hd⟩⟩
  -- Minimize `λ(A)` on `S₀`.
  obtain ⟨A₁, hA₁S₀, hA₁min⟩ := S₀.exists_min_image G.lam hS₀_ne
  let S₁ : Finset (Finset E) := S₀.filter (fun A => G.lam A = G.lam A₁)
  have hS₁_ne : S₁.Nonempty := ⟨A₁, Finset.mem_filter.mpr ⟨hA₁S₀, rfl⟩⟩
  -- Minimize `|V(A)|` on `S₁`.
  obtain ⟨A₂, hA₂S₁, hA₂min⟩ := S₁.exists_min_image (fun A => (G.edgeVerts A).card) hS₁_ne
  let S₂ : Finset (Finset E) := S₁.filter (fun A => (G.edgeVerts A).card = (G.edgeVerts A₂).card)
  have hS₂_ne : S₂.Nonempty := ⟨A₂, Finset.mem_filter.mpr ⟨hA₂S₁, rfl⟩⟩
  -- Minimize `|A|` on `S₂`.
  obtain ⟨A, hAS₂, hAmin⟩ := S₂.exists_min_image Finset.card hS₂_ne
  have hAS₁ : A ∈ S₁ := (Finset.mem_filter.mp hAS₂).1
  have hAVeq : (G.edgeVerts A).card = (G.edgeVerts A₂).card := (Finset.mem_filter.mp hAS₂).2
  have hAS₀ : A ∈ S₀ := (Finset.mem_filter.mp hAS₁).1
  have hAlameq : G.lam A = G.lam A₁ := (Finset.mem_filter.mp hAS₁).2
  obtain ⟨hA_lt, k₁, k₂, 𝒯₁, 𝒯₂, hdist⟩ := (Finset.mem_filter.mp hAS₀).2
  have hA_min_lam : ∀ B ∈ S₀, G.lam A ≤ G.lam B := fun B hB => hAlameq ▸ hA₁min B hB
  -- `|V(A)| ≤ |V(Ā)|` because `Ā ∈ S₁`.
  have hcA_S₀ : G.compl A ∈ S₀ := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (G.compl_subset A), by rwa [G.lam_compl],
      k₂, k₁, 𝒯₂, 𝒯₁, hdist.symm⟩
  have hcA_S₁ : G.compl A ∈ S₁ := Finset.mem_filter.mpr ⟨hcA_S₀, by rw [G.lam_compl, hAlameq]⟩
  have hVle : (G.edgeVerts A).card ≤ (G.edgeVerts (G.compl A)).card :=
    hAVeq ▸ hA₂min (G.compl A) hcA_S₁
  -- Claim 1: both `A` and `Ā` are well-linked.
  have hwl_side : ∀ X : Finset E, ∀ k₁' k₂' 𝒯₁' 𝒯₂', G.Distinguishes X k₁' k₂' 𝒯₁' 𝒯₂' →
      G.lam X = G.lam A → G.IsWellLinked X := by
    intro X k₁' k₂' 𝒯₁' 𝒯₂' hdX hXlam B₁ B₂ hu hdisj
    by_contra hlt
    rw [not_or, not_le, not_le] at hlt
    rcases hdX.push_bipartition hu hdisj (le_of_lt hlt.1) (le_of_lt hlt.2) with hd1 | hd2
    · have hB₁S₀ : B₁ ∈ S₀ := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hd1.1, by omega, k₁', k₂', 𝒯₁', 𝒯₂', hd1⟩
      have := hA_min_lam B₁ hB₁S₀; omega
    · have hB₂S₀ : B₂ ∈ S₀ := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hd2.1, by omega, k₁', k₂', 𝒯₁', 𝒯₂', hd2⟩
      have := hA_min_lam B₂ hB₂S₀; omega
  have hdwl : G.IsDoublyWellLinked A :=
    ⟨hwl_side A k₁ k₂ 𝒯₁ 𝒯₂ hdist rfl, hwl_side (G.compl A) k₂ k₁ 𝒯₂ 𝒯₁ hdist.symm (G.lam_compl A)⟩
  -- Claim 2: `A` is internally connected.
  have hic : G.IsInternallyConnected A := by
    refine ⟨?_, fun B₁ B₂ hu hdisj h1ne h2ne ⟨hb1, hb2⟩ => ?_⟩
    · rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hce : G.compl A = G.edges := by rw [hemp, G.compl_empty]
      exact hdist.2.2.1.edges_notMem (hce ▸ hdist.2.2.2.2)
    · have hle1 : G.lam B₁ ≤ G.lam A := Finset.card_le_card hb1
      have hle2 : G.lam B₂ ≤ G.lam A := Finset.card_le_card hb2
      have hcontra_sub : ∀ B : Finset E, B ⊂ A → G.lam B ≤ G.lam A →
          G.Distinguishes B k₁ k₂ 𝒯₁ 𝒯₂ → False := by
        intro B hBA hBlam hdB
        have hBS₀ : B ∈ S₀ := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hdB.1, lt_of_le_of_lt hBlam hA_lt, k₁, k₂, 𝒯₁, 𝒯₂, hdB⟩
        have hBlam_ge : G.lam A ≤ G.lam B := hA_min_lam B hBS₀
        have hBS₁ : B ∈ S₁ := Finset.mem_filter.mpr ⟨hBS₀, by omega⟩
        have hBV_le : (G.edgeVerts B).card ≤ (G.edgeVerts A).card :=
          Finset.card_le_card (G.edgeVerts_mono hBA.subset)
        have hBV_ge : (G.edgeVerts A).card ≤ (G.edgeVerts B).card := hAVeq ▸ hA₂min B hBS₁
        have hBS₂ : B ∈ S₂ := Finset.mem_filter.mpr ⟨hBS₁, by omega⟩
        have hBcard_ge : A.card ≤ B.card := hAmin B hBS₂
        have hBcard_lt : B.card < A.card := Finset.card_lt_card hBA
        omega
      have hB₁_ssub : B₁ ⊂ A := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hu ▸ Finset.subset_union_left, fun heq => ?_⟩
        obtain ⟨e, he2⟩ := h2ne
        exact Finset.disjoint_left.mp hdisj (heq.symm ▸ hu ▸ Finset.mem_union_right _ he2) he2
      have hB₂_ssub : B₂ ⊂ A := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hu ▸ Finset.subset_union_right, fun heq => ?_⟩
        obtain ⟨e, he1⟩ := h1ne
        exact Finset.disjoint_right.mp hdisj (heq.symm ▸ hu ▸ Finset.mem_union_left _ he1) he1
      rcases hdist.push_bipartition hu hdisj hle1 hle2 with hd1 | hd2
      · exact hcontra_sub B₁ hB₁_ssub hle1 hd1
      · exact hcontra_sub B₂ hB₂_ssub hle2 hd2
  exact ⟨A, k₁, k₂, 𝒯₁, 𝒯₂, hdist, hA_lt, hVle, hdwl, hic⟩

/-- **Korhonen, Lemma 6.21 (`lem:tangledisuncross`):**
> Let `(A, Ā)` be a separation of a hypergraph `G` of order `< k` that distinguishes two tangles.
> Let also `(B, B̄)` be a mixed-`k`-well-linked separation of `G`. Then there are orientations
> `(A', Ā')` of `(A, Ā)` and `(B', B̄')` of `(B, B̄)` so that `(A' ∪ B', Ā' ∩ B̄')` distinguishes
> two tangles. -/
theorem Distinguishes.uncross_mixedKWellLinked {G : HGraph V E} {A B : Finset E}
    {k k₁ k₂ : ℕ} {𝒯₁ 𝒯₂ : Set (Finset E)}
    (hdist : G.Distinguishes A k₁ k₂ 𝒯₁ 𝒯₂) (hAk : G.lam A < k)
    (hB : B ⊆ G.edges) (hmix : G.IsMixedKWellLinked k B) :
    ∃ A' B' : Finset E, (A' = A ∨ A' = G.compl A) ∧ (B' = B ∨ B' = G.compl B) ∧
      ∃ k₁' k₂' 𝒯₁' 𝒯₂', G.Distinguishes (A' ∪ B') k₁' k₂' 𝒯₁' 𝒯₂' ∧ G.lam (A' ∪ B') ≤ G.lam A := by
  have hA := hdist.1
  -- Core WLOG case: `X` is well-linked and `X̄` is `k`-well-linked.
  have hcore : ∀ X : Finset E, X ⊆ G.edges → G.IsWellLinked X → G.IsKWellLinked k (G.compl X) →
      ∃ A' B' : Finset E, (A' = A ∨ A' = G.compl A) ∧ (B' = X ∨ B' = G.compl X) ∧
        ∃ k₁' k₂' 𝒯₁' 𝒯₂', G.Distinguishes (A' ∪ B') k₁' k₂' 𝒯₁' 𝒯₂' ∧ G.lam (A' ∪ B') ≤ G.lam A := by
    intro X hX hwlX hkwlXc
    have hXpart : (A ∩ X) ∪ (G.compl A ∩ X) = X := by
      ext e; simp only [Finset.mem_union, Finset.mem_inter, mem_compl]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro heX; by_cases heA : e ∈ A <;> simp [heX, heA, hX heX]
    have hXdisj : Disjoint (A ∩ X) (G.compl A ∩ X) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (mem_compl.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
    have hXcpart : (A ∩ G.compl X) ∪ (G.compl A ∩ G.compl X) = G.compl X := by
      ext e; simp only [Finset.mem_union, Finset.mem_inter, mem_compl]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro ⟨heG, heX⟩; by_cases heA : e ∈ A <;> simp [heG, heX, heA]
    have hXcdisj : Disjoint (A ∩ G.compl X) (G.compl A ∩ G.compl X) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (mem_compl.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
    -- Submodularity identities for the four corners of `(A, X)`.
    have hsub_AXc : G.lam (G.compl A ∩ X) + G.lam (A ∩ G.compl X) ≤ G.lam A + G.lam X := by
      have hs := G.lam_submodular A (G.compl X)
      rw [G.lam_compl] at hs
      have hcup : G.lam (A ∪ G.compl X) = G.lam (G.compl A ∩ X) := by
        rw [← G.lam_compl (A ∪ G.compl X), G.compl_union, G.compl_compl hX]
      omega
    have hsub_AX : G.lam (G.compl A ∩ G.compl X) + G.lam (A ∩ X) ≤ G.lam A + G.lam X := by
      have hs := G.lam_submodular A X
      have hcup : G.lam (A ∪ X) = G.lam (G.compl A ∩ G.compl X) := by
        rw [← G.lam_compl (A ∪ X), G.compl_union]
      omega
    -- Pushing `(A, Ā)` or `(Ā, A)` into a corner gives `(A' ∪ B')` as its complement!
    have hfinish_Ac : G.lam (G.compl A ∩ X) ≤ G.lam A → G.lam (G.compl A ∩ G.compl X) ≤ G.lam A →
        ∃ A' B' : Finset E, (A' = A ∨ A' = G.compl A) ∧ (B' = X ∨ B' = G.compl X) ∧
          ∃ k₁' k₂' 𝒯₁' 𝒯₂', G.Distinguishes (A' ∪ B') k₁' k₂' 𝒯₁' 𝒯₂' ∧ G.lam (A' ∪ B') ≤ G.lam A := by
      intro hle1 hle2
      have hAcpart : (G.compl A ∩ X) ∪ (G.compl A ∩ G.compl X) = G.compl A := by
        ext e; simp only [Finset.mem_union, Finset.mem_inter, mem_compl]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro ⟨heG, heA⟩; by_cases heX : e ∈ X <;> simp [heG, heA, heX]
      have hAcdisj : Disjoint (G.compl A ∩ X) (G.compl A ∩ G.compl X) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_compl.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      rcases hdist.symm.push_bipartition hAcpart hAcdisj
          (by rwa [G.lam_compl]) (by rwa [G.lam_compl]) with hd1 | hd2
      · refine ⟨A, G.compl X, Or.inl rfl, Or.inr rfl, k₁, k₂, 𝒯₁, 𝒯₂, ?_, ?_⟩
        · have heq : G.compl (G.compl A ∩ X) = A ∪ G.compl X := by
            rw [G.compl_inter, G.compl_compl hA]
          exact heq ▸ hd1.symm
        · rw [← G.lam_compl (A ∪ G.compl X), G.compl_union, G.compl_compl hX]; exact hle1
      · refine ⟨A, X, Or.inl rfl, Or.inl rfl, k₁, k₂, 𝒯₁, 𝒯₂, ?_, ?_⟩
        · have heq : G.compl (G.compl A ∩ G.compl X) = A ∪ X := by
            rw [G.compl_inter, G.compl_compl hA, G.compl_compl hX]
          exact heq ▸ hd2.symm
        · rw [← G.lam_compl (A ∪ X), G.compl_union]; exact hle2
    by_cases hgt : G.lam A < G.lam (A ∩ G.compl X)
    · have h1 : G.lam (G.compl A ∩ X) < G.lam X := by omega
      have h2 : G.lam X ≤ G.lam (A ∩ X) :=
        (hwlX _ _ hXpart hXdisj).resolve_right (not_le.mpr h1)
      have h3 : G.lam (G.compl A ∩ G.compl X) ≤ G.lam A := by omega
      have hkwl := hkwlXc _ _ hXcpart hXcdisj
      rw [G.lam_compl] at hkwl
      have h5 : G.lam (G.compl A ∩ X) ≤ G.lam A := by
        rcases hkwl with h4 | h4 | ⟨_, h4⟩ <;> omega
      exact hfinish_Ac h5 h3
    · push Not at hgt
      have hApart : (A ∩ X) ∪ (A ∩ G.compl X) = A := by
        ext e; simp only [Finset.mem_union, Finset.mem_inter, mem_compl]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro heA; by_cases heX : e ∈ X <;> simp [heA, heX, hA heA]
      have hAdisj : Disjoint (A ∩ X) (A ∩ G.compl X) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_compl.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      have hfinish_A : G.lam (A ∩ X) ≤ G.lam A →
          ∃ A' B' : Finset E, (A' = A ∨ A' = G.compl A) ∧ (B' = X ∨ B' = G.compl X) ∧
            ∃ k₁' k₂' 𝒯₁' 𝒯₂', G.Distinguishes (A' ∪ B') k₁' k₂' 𝒯₁' 𝒯₂' ∧ G.lam (A' ∪ B') ≤ G.lam A := by
        intro h2
        rcases hdist.push_bipartition hApart hAdisj h2 hgt with hd1 | hd2
        · refine ⟨G.compl A, G.compl X, Or.inr rfl, Or.inr rfl, k₂, k₁, 𝒯₂, 𝒯₁, ?_, ?_⟩
          · have heq : G.compl (A ∩ X) = G.compl A ∪ G.compl X := G.compl_inter A X
            exact heq ▸ hd1.symm
          · rw [← G.lam_compl (G.compl A ∪ G.compl X), G.compl_union, G.compl_compl hA,
              G.compl_compl hX]; exact h2
        · refine ⟨G.compl A, X, Or.inr rfl, Or.inl rfl, k₂, k₁, 𝒯₂, 𝒯₁, ?_, ?_⟩
          · have heq : G.compl (A ∩ G.compl X) = G.compl A ∪ X := by
              rw [G.compl_inter, G.compl_compl hX]
            exact heq ▸ hd2.symm
          · rw [← G.lam_compl (G.compl A ∪ X), G.compl_union, G.compl_compl hA]; exact hgt
      have hkwl := hkwlXc _ _ hXcpart hXcdisj
      rw [G.lam_compl] at hkwl
      rcases hkwl with hXle | hXle | ⟨h1k, _⟩
      · by_cases hAX : G.lam (A ∩ X) ≤ G.lam A
        · exact hfinish_A hAX
        · exact hfinish_Ac (by omega) (by omega)
      · exact hfinish_A (by omega)
      · omega
  rcases hmix with ⟨hwlB, hkwlBc⟩ | ⟨hwlBc, hkwlB⟩
  · exact hcore B hB hwlB hkwlBc
  · obtain ⟨A', B', hA', hB', rest⟩ :=
      hcore (G.compl B) (G.compl_subset B) hwlBc (by rwa [G.compl_compl hB])
    refine ⟨A', B', hA', ?_, rest⟩
    rcases hB' with rfl | rfl
    · exact Or.inr rfl
    · rw [G.compl_compl hB]; exact Or.inl rfl

/-- **Korhonen, Lemma 6.22 (`lem:tanglelifting`):**
> Let `G` be a hypergraph and `A ⊆ E(G)` a tri-well-linked set. Suppose `G ◁ A` contains a tangle
> `𝒯` of order `k`, so that there exists `C ⊆ E(G ◁ A)` with `e_A ∈ C ∈ 𝒯`, where `e_A` is the
> hyperedge of `G ◁ A` corresponding to `A`. Then, `G` contains a tangle `𝒯'` of order `k`, so
> that for all `D ⊆ E(G ◁ A)`, `D ∈ 𝒯` implies `D ▷ A ∈ 𝒯'`. -/
theorem exists_tangle_lift {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges)
    (htwlA : G.IsTriWellLinked A) {k : ℕ} {𝒯 : Set (Finset (Option E))}
    (h𝒯 : (G.contractSet A).IsTangle k 𝒯)
    (hC_ex : ∃ C ∈ 𝒯, none ∈ C) :
    ∃ 𝒯' : Set (Finset E), G.IsTangle k 𝒯' ∧ ∀ D ∈ 𝒯, expandSet A D ∈ 𝒯' := by
  let minus (B : Finset E) : Finset (Option E) := (B \ A).image some
  let plus (B : Finset E) : Finset (Option E) := insert none ((B \ A).image some)
  have hminus_sub : ∀ B ⊆ G.edges, minus B ⊆ (G.contractSet A).edges := by
    intro B hB x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_sdiff] at he
    exact some_mem_contractSet.mpr (mem_compl.mpr ⟨hB he.1, he.2⟩)
  have hplus_sub : ∀ B ⊆ G.edges, plus B ⊆ (G.contractSet A).edges := fun B hB =>
    Finset.insert_subset (G.none_mem_contractSet A) (hminus_sub B hB)
  have hexp_minus : ∀ B, expandSet A (minus B) = B \ A := fun B => by
    ext e; simp [minus, mem_expandSet]
  have hexp_plus : ∀ B, expandSet A (plus B) = A ∪ B := fun B => by
    ext e
    simp only [plus, mem_expandSet, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
      true_or, true_and, Finset.mem_union]
    constructor
    · rintro (heA | h | ⟨e', ⟨he'B, _⟩, heq⟩)
      · exact Or.inl heA
      · exact absurd h (Option.some_ne_none e)
      · rw [← Option.some.inj heq]; exact Or.inr he'B
    · rintro (heA | heB)
      · exact Or.inl heA
      · by_cases heA : e ∈ A
        · exact Or.inl heA
        · exact Or.inr (Or.inr ⟨e, ⟨heB, heA⟩, rfl⟩)
  have hcompl_minus : ∀ B ⊆ G.edges, (G.contractSet A).compl (minus B) = plus (G.compl B) := by
    intro B hB
    ext x
    simp only [minus, plus, mem_compl, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff]
    cases x with
    | none => simp [none_mem_contractSet]
    | some e =>
      simp only [some_mem_contractSet, mem_compl, Option.some.injEq, exists_eq_right,
        Option.some_ne_none, false_or]
      tauto
  have hcompl_plus : ∀ B ⊆ G.edges, (G.contractSet A).compl (plus B) = minus (G.compl B) := by
    intro B hB
    have h1 := hcompl_minus (G.compl B) (G.compl_subset B)
    rw [G.compl_compl hB] at h1
    rw [← h1, (G.contractSet A).compl_compl (hminus_sub (G.compl B) (G.compl_subset B))]
  let 𝒯' : Set (Finset E) := {B | B ⊆ G.edges ∧ G.lam B < k ∧ (minus B ∈ 𝒯 ∨ plus B ∈ 𝒯)}
  refine ⟨𝒯', ⟨fun _ h => h.1, fun _ h => h.2.1, ?_, ?_, ?_⟩, ?_⟩
  · -- Axiom 2.
    intro B hB hlam
    -- Claim 1: `λ(B⁻) ≤ λ(B)` or `λ(B⁺) ≤ λ(B)`.
    have hcl1 : (G.contractSet A).lam (minus B) ≤ G.lam B ∨
        (G.contractSet A).lam (plus B) ≤ G.lam B := by
      rw [lam_contractSet hA (hminus_sub B hB), lam_contractSet hA (hplus_sub B hB),
        hexp_minus, hexp_plus]
      by_contra hgt
      rw [not_or, not_le, not_le] at hgt
      have h1 : G.lam (A ∩ B) < G.lam A := by
        have hs := G.lam_submodular A B; omega
      have h2 : G.lam (A ∩ G.compl B) < G.lam A := by
        have hs := G.lam_submodular B (G.compl A)
        rw [G.lam_compl] at hs
        have hcap : G.lam (B ∩ G.compl A) = G.lam (B \ A) := by
          rw [← G.lam_inter_edges (B \ A)]
          congr 1; ext e; simp only [compl, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hcup : G.lam (B ∪ G.compl A) = G.lam (A ∩ G.compl B) := by
          rw [← G.lam_compl (B ∪ G.compl A), G.compl_union, G.compl_compl hA, Finset.inter_comm]
        omega
      have hApart : (A ∩ B) ∪ (A ∩ G.compl B) = A := by
        ext e; simp only [Finset.mem_union, Finset.mem_inter, mem_compl]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro heA; by_cases heB : e ∈ B <;> simp [heA, heB, hA heA]
      have hAdisj : Disjoint (A ∩ B) (A ∩ G.compl B) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_compl.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      have := htwlA.isWellLinked _ _ hApart hAdisj
      omega
    rcases hcl1 with hm | hp
    · rcases h𝒯.orient (hminus_sub B hB) (lt_of_le_of_lt hm hlam) with h1 | h2
      · exact Or.inl ⟨hB, hlam, Or.inl h1⟩
      · rw [hcompl_minus B hB] at h2
        exact Or.inr ⟨G.compl_subset B, by rwa [G.lam_compl], Or.inr h2⟩
    · rcases h𝒯.orient (hplus_sub B hB) (lt_of_le_of_lt hp hlam) with h1 | h2
      · exact Or.inl ⟨hB, hlam, Or.inr h1⟩
      · rw [hcompl_plus B hB] at h2
        exact Or.inr ⟨G.compl_subset B, by rwa [G.lam_compl], Or.inl h2⟩
  · -- Axiom 3.
    intro B₁ B₂ B₃ h1 h2 h3 hcov
    -- First show `plus Bᵢ ∉ 𝒯` for each `i`, since otherwise `plus Bᵢ ∪ (Bⱼ^±) ∪ (Bₖ^±) = E(G ◁ A)`.
    have hnot_plus : ∀ X Y Z : Finset E, X ∈ 𝒯' → Y ∈ 𝒯' → Z ∈ 𝒯' →
        X ∪ Y ∪ Z = G.edges → plus X ∉ 𝒯 := by
      intro X Y Z hX hY hZ hXYZ hpX
      have hcover_opt : ∀ P Q : Finset (Option E), minus Y ⊆ P → minus Z ⊆ Q →
          plus X ∪ P ∪ Q = (G.contractSet A).edges → P ∈ 𝒯 → Q ∈ 𝒯 → False :=
        fun P Q _ _ hEq hP hQ => h𝒯.no_cover hpX hP hQ hEq
      have hsub_minus : ∀ W, minus W ⊆ plus W := fun W => Finset.subset_insert _ _
      have hcov_base : plus X ∪ minus Y ∪ minus Z = (G.contractSet A).edges := by
        apply Finset.Subset.antisymm
          (Finset.union_subset (Finset.union_subset (hplus_sub X hX.1) (hminus_sub Y hY.1))
            (hminus_sub Z hZ.1))
        intro x hx
        cases x with
        | none => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        | some e =>
          have ⟨heG, henotA⟩ := mem_compl.mp (some_mem_contractSet.mp hx)
          have heU : e ∈ X ∪ Y ∪ Z := hXYZ.symm ▸ heG
          simp only [Finset.mem_union] at heU ⊢
          rcases heU with (h | h) | h
          · exact Or.inl (Or.inl (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨h, henotA⟩, rfl⟩)))
          · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨h, henotA⟩, rfl⟩))
          · exact Or.inr (Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨h, henotA⟩, rfl⟩)
      have hup : ∀ P Q : Finset (Option E), P ⊆ (G.contractSet A).edges → Q ⊆ (G.contractSet A).edges →
          minus Y ⊆ P → minus Z ⊆ Q → plus X ∪ P ∪ Q = (G.contractSet A).edges := by
        intro P Q hP hQ hYP hZQ
        apply Finset.Subset.antisymm
          (Finset.union_subset (Finset.union_subset (hplus_sub X hX.1) hP) hQ)
        rw [← hcov_base]
        exact Finset.union_subset_union (Finset.union_subset_union_right hYP) hZQ
      rcases hY.2.2 with hYm | hYp <;> rcases hZ.2.2 with hZm | hZp
      · exact h𝒯.no_cover hpX hYm hZm hcov_base
      · exact h𝒯.no_cover hpX hYm hZp (hup _ _ (hminus_sub Y hY.1) (hplus_sub Z hZ.1)
          (Finset.Subset.refl _) (hsub_minus Z))
      · exact h𝒯.no_cover hpX hYp hZm (hup _ _ (hplus_sub Y hY.1) (hminus_sub Z hZ.1)
          (hsub_minus Y) (Finset.Subset.refl _))
      · exact h𝒯.no_cover hpX hYp hZp (hup _ _ (hplus_sub Y hY.1) (hplus_sub Z hZ.1)
          (hsub_minus Y) (hsub_minus Z))
    -- Hence for every `X ∈ {B₁, B₂, B₃}`, `minus X ∈ 𝒯` and `plus X ∉ 𝒯`, which forces
    -- `λ(A ∪ X) ≥ k`, hence `λ(A ∩ X) < λ(A)`.
    obtain ⟨C, hC𝒯, hnoneC⟩ := hC_ex
    have hlt_inter : ∀ X : Finset E, X ∈ 𝒯' → plus X ∉ 𝒯 → G.lam (A ∩ X) < G.lam A := by
      intro X hX hpX
      have hmX : minus X ∈ 𝒯 := hX.2.2.resolve_right hpX
      have hlam_ge : k ≤ (G.contractSet A).lam (plus X) := by
        by_contra hlt
        push Not at hlt
        have hcpX : (G.contractSet A).compl (plus X) ∈ 𝒯 :=
          (h𝒯.orient (hplus_sub X hX.1) hlt).resolve_left hpX
        apply h𝒯.no_cover hmX hC𝒯 hcpX
        apply Finset.Subset.antisymm
          (Finset.union_subset (Finset.union_subset (hminus_sub X hX.1) (h𝒯.subset_edges hC𝒯))
            (compl_subset _ _))
        intro x hx
        by_cases hxp : x ∈ plus X
        · rcases Finset.mem_insert.mp hxp with rfl | hx'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hnoneC)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx')
        · exact Finset.mem_union_right _ (mem_compl.mpr ⟨hx, hxp⟩)
      rw [lam_contractSet hA (hplus_sub X hX.1), hexp_plus] at hlam_ge
      have hsub := G.lam_submodular A X
      have hXlt := hX.2.1
      omega
    have hlt1 := hlt_inter B₁ h1 (hnot_plus B₁ B₂ B₃ h1 h2 h3 hcov)
    have hlt2 := hlt_inter B₂ h2 (hnot_plus B₂ B₁ B₃ h2 h1 h3 (by rw [Finset.union_comm B₂ B₁, hcov]))
    have hlt3 := hlt_inter B₃ h3
      (hnot_plus B₃ B₁ B₂ h3 h1 h2 (by ext e; simp only [← hcov, Finset.mem_union]; tauto))
    have hAcov : (A ∩ B₁) ∪ (A ∩ B₂) ∪ (A ∩ B₃) = A := by
      rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, hcov,
        Finset.inter_eq_left.mpr hA]
    have htwl := (G.isTriWellLinked_iff_union A).mp htwlA (A ∩ B₁) (A ∩ B₂) (A ∩ B₃) hAcov
    omega
  · -- Axiom 4.
    intro e he hmem
    obtain ⟨_, hlam, hm | hp⟩ := hmem
    · by_cases heA : e ∈ A
      · have hmeq : minus (G.compl {e}) = (G.contractSet A).compl {none} := by
          ext x
          simp only [minus, mem_compl, Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
          cases x with
          | none => simp
          | some e' =>
            simp only [some_mem_contractSet, mem_compl, Option.some.injEq, exists_eq_right,
              Option.some_ne_none, not_false_eq_true, and_true]
            constructor
            · rintro ⟨⟨he'G, _⟩, he'A⟩; exact ⟨he'G, he'A⟩
            · rintro ⟨he'G, he'A⟩; exact ⟨⟨he'G, fun h => he'A (h ▸ heA)⟩, he'A⟩
        exact h𝒯.no_cosingleton (G.none_mem_contractSet A) (hmeq ▸ hm)
      · obtain ⟨C, hC𝒯, hnoneC⟩ := hC_ex
        have hse : some e ∈ (G.contractSet A).edges :=
          some_mem_contractSet.mpr (mem_compl.mpr ⟨he, heA⟩)
        have hlam_se : (G.contractSet A).lam {some e} < k := by
          rw [lam_contractSet_singleton_some hA (mem_compl.mpr ⟨he, heA⟩)]
          rwa [G.lam_compl] at hlam
        have hsing : {some e} ∈ 𝒯 := h𝒯.singleton_mem hse hlam_se
        apply h𝒯.no_cover hm hsing hC𝒯
        apply Finset.Subset.antisymm
          (Finset.union_subset (Finset.union_subset (h𝒯.subset_edges hm) (h𝒯.subset_edges hsing))
            (h𝒯.subset_edges hC𝒯))
        intro x hx
        cases x with
        | none => exact Finset.mem_union_right _ hnoneC
        | some e' =>
          by_cases heq : e' = e
          · subst heq; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
          · have ⟨he'G, he'A⟩ := mem_compl.mp (some_mem_contractSet.mp hx)
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨e', Finset.mem_sdiff.mpr ⟨mem_compl.mpr ⟨he'G,
                Finset.notMem_singleton.mpr heq⟩, he'A⟩, rfl⟩))
    · by_cases heA : e ∈ A
      · have hpeq : plus (G.compl {e}) = (G.contractSet A).edges := by
          ext x
          simp only [plus, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff, mem_compl,
            Finset.mem_singleton]
          cases x with
          | none => simp [none_mem_contractSet]
          | some e' =>
            simp only [some_mem_contractSet, mem_compl, Option.some.injEq, exists_eq_right,
              Option.some_ne_none, false_or]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (h ▸ heA)⟩, h2⟩⟩
        exact h𝒯.edges_notMem (hpeq ▸ hp)
      · have hpeq : plus (G.compl {e}) = (G.contractSet A).compl {some e} := by
          ext x
          simp only [plus, mem_compl, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
            Finset.mem_singleton]
          cases x with
          | none => simp [none_mem_contractSet]
          | some e' =>
            simp only [some_mem_contractSet, mem_compl, Option.some.injEq, exists_eq_right,
              Option.some_ne_none, false_or]
            tauto
        exact h𝒯.no_cosingleton (some_mem_contractSet.mpr (mem_compl.mpr ⟨he, heA⟩)) (hpeq ▸ hp)
  · -- Preservation: `D ∈ 𝒯 → D ▷ A ∈ 𝒯'`.
    intro D hD
    have hDsub := h𝒯.subset_edges hD
    have hDlam : G.lam (expandSet A D) < k := by
      rw [← lam_contractSet hA hDsub]; exact h𝒯.order_lt hD
    refine ⟨expandSet_subset_edges hA hDsub, hDlam, ?_⟩
    by_cases hnone : none ∈ D
    · right
      have hpeq : plus (expandSet A D) = D := by
        ext x
        simp only [plus, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff, mem_expandSet]
        cases x with
        | none => simp [hnone]
        | some e =>
          simp only [Option.some.injEq, exists_eq_right, Option.some_ne_none, false_or]
          constructor
          · rintro ⟨⟨_, heA⟩ | hsome, henotA⟩
            · exact (henotA heA).elim
            · exact hsome
          · intro hsome
            exact ⟨Or.inr hsome, (mem_compl.mp (some_mem_contractSet.mp (hDsub hsome))).2⟩
      rwa [hpeq]
    · left
      have hmeq : minus (expandSet A D) = D := by
        ext x
        simp only [minus, Finset.mem_image, Finset.mem_sdiff, mem_expandSet]
        cases x with
        | none => simp [hnone]
        | some e =>
          simp only [Option.some.injEq, exists_eq_right]
          constructor
          · rintro ⟨⟨h, _⟩ | hsome, _⟩
            · exact (hnone h).elim
            · exact hsome
          · intro hsome
            exact ⟨Or.inr hsome, (mem_compl.mp (some_mem_contractSet.mp (hDsub hsome))).2⟩
      rwa [hmeq]

/-- **Korhonen, Lemma 6.27 (`lem:doublytriwltangle`):**
> Let `G` be a hypergraph and `(A, Ā)` a doubly tri-well-linked separation of `G`. Then `G`
> contains a tangle `𝒯` of order `λ(A)`, so that for all `B ⊆ A` and `B ⊆ Ā` with `λ(B) < λ(A)`,
> we have that `B ∈ 𝒯`. -/
theorem exists_tangle_of_isDoublyTriWellLinked {G : HGraph V E} {A : Finset E}
    (hA : A ⊆ G.edges) (hdtwl : G.IsDoublyTriWellLinked A) :
    ∃ 𝒯 : Set (Finset E), G.IsTangle (G.lam A) 𝒯 ∧
      ∀ B : Finset E, (B ⊆ A ∨ B ⊆ G.compl A) → G.lam B < G.lam A → B ∈ 𝒯 := by
  let 𝒯 : Set (Finset E) := {B | B ⊆ G.edges ∧ G.lam B < G.lam A ∧ G.lam (B ∩ A) ≤ G.lam B}
  refine ⟨𝒯, ⟨fun _ h => h.1, fun _ h => h.2.1, ?_, ?_, ?_⟩, ?_⟩
  · -- Axiom 2.
    intro B hB hlam
    by_cases hle : G.lam (B ∩ A) ≤ G.lam B
    · exact Or.inl ⟨hB, hlam, hle⟩
    · push Not at hle
      right
      refine ⟨G.compl_subset B, by rwa [G.lam_compl], ?_⟩
      -- `λ(B ∩ A) > λ(B)` ⇒ submodularity gives `λ(B̄ ∩ Ā) < λ(A)` ⇒ well-linkedness of `Ā`
      -- gives `λ(B ∩ Ā) ≥ λ(A)` ⇒ submodularity gives `λ(B̄ ∩ A) ≤ λ(B) = λ(B̄)`.
      have hsub1 := G.lam_submodular B A
      have hcup1 : G.lam (B ∪ A) = G.lam (G.compl B ∩ G.compl A) := by
        rw [← G.lam_compl (B ∪ A), G.compl_union]
      have hlt1 : G.lam (G.compl B ∩ G.compl A) < G.lam A := by omega
      have hAcpart : (B ∩ G.compl A) ∪ (G.compl B ∩ G.compl A) = G.compl A := by
        ext e; simp only [Finset.mem_union, Finset.mem_inter, mem_compl]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro ⟨heG, heA⟩; by_cases heB : e ∈ B <;> simp [heG, heA, heB]
      have hAcdisj : Disjoint (B ∩ G.compl A) (G.compl B ∩ G.compl A) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_compl.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      have hwlAc := hdtwl.2.isWellLinked _ _ hAcpart hAcdisj
      rw [G.lam_compl] at hwlAc
      have hge1 : G.lam A ≤ G.lam (B ∩ G.compl A) := hwlAc.resolve_right (not_le.mpr hlt1)
      have hsub2 := G.lam_submodular B (G.compl A)
      rw [G.lam_compl] at hsub2
      have hcup2 : G.lam (B ∪ G.compl A) = G.lam (G.compl B ∩ A) := by
        rw [← G.lam_compl (B ∪ G.compl A), G.compl_union, G.compl_compl hA]
      rw [G.lam_compl]; omega
  · -- Axiom 3.
    intro B₁ B₂ B₃ h1 h2 h3 hcov
    have hAcov : (B₁ ∩ A) ∪ (B₂ ∩ A) ∪ (B₃ ∩ A) = A := by
      rw [← Finset.union_inter_distrib_right, ← Finset.union_inter_distrib_right, hcov,
        Finset.inter_eq_right.mpr hA]
    have htwl := (G.isTriWellLinked_iff_union A).mp hdtwl.1 (B₁ ∩ A) (B₂ ∩ A) (B₃ ∩ A) hAcov
    have := h1.2.1; have := h1.2.2
    have := h2.2.1; have := h2.2.2
    have := h3.2.1; have := h3.2.2
    omega
  · -- Axiom 4.
    intro e he hmem
    obtain ⟨_, hlam, hle⟩ := hmem
    have hne : G.compl {e} ∩ A ≠ A := fun heq => by rw [heq] at hle; omega
    have heA : e ∈ A := by
      by_contra hnot
      apply hne
      ext x
      simp only [Finset.mem_inter, mem_compl, Finset.mem_singleton]
      exact ⟨And.right, fun hxA => ⟨⟨hA hxA, fun h => hnot (h ▸ hxA)⟩, hxA⟩⟩
    have hApart : ({e} : Finset E) ∪ (G.compl {e} ∩ A) = A := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_inter, mem_compl]
      constructor
      · rintro (rfl | ⟨_, h⟩) <;> assumption
      · intro hxA; by_cases hxe : x = e <;> simp [hxe, hxA, hA hxA]
    have hAdisj : Disjoint ({e} : Finset E) (G.compl {e} ∩ A) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (mem_compl.mp (Finset.mem_inter.mp hx2).1).2 hx1
    have hwl := hdtwl.1.isWellLinked _ _ hApart hAdisj
    rw [G.lam_compl] at hlam hle
    omega
  · -- Membership for `B ⊆ A` and `B ⊆ Ā`.
    intro B hsub hlam
    rcases hsub with hBA | hBAc
    · exact ⟨hBA.trans hA, hlam, by rw [Finset.inter_eq_left.mpr hBA]⟩
    · have hinter : B ∩ A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        exact (mem_compl.mp (hBAc (Finset.mem_inter.mp he).1)).2 (Finset.mem_inter.mp he).2
      exact ⟨hBAc.trans (G.compl_subset A), hlam, by rw [hinter, G.lam_empty]; exact Nat.zero_le _⟩

/-- **Korhonen, Lemma 6.31 (`lem:tangleunbreakablebwsmall`):**
> Let `G` be a hypergraph that is `k`-tangle-unbreakable, and `(A, Ā)` a doubly tri-well-linked
> separation of order `λ(A) < k`. Then, `bw(G ◁ A) ≤ λ(A)` or `bw(G ◁ Ā) ≤ λ(A)`. -/
theorem branchWidth_contractSet_le_or {G : HGraph V E} {k : ℕ} {A : Finset E}
    (htunb : G.IsTangleUnbreakable k) (hA : A ⊆ G.edges)
    (hdtwl : G.IsDoublyTriWellLinked A) (hAk : G.lam A < k) :
    (G.contractSet A).branchWidth ≤ G.lam A ∨
      (G.contractSet (G.compl A)).branchWidth ≤ G.lam A := by
  by_contra hgt
  rw [not_or, not_le, not_le] at hgt
  obtain ⟨𝒯₁, h𝒯₁⟩ := exists_tangle_of_lt_branchWidth hgt.1
  obtain ⟨𝒯₂, h𝒯₂⟩ := exists_tangle_of_lt_branchWidth hgt.2
  have hnone1 : {none} ∈ 𝒯₁ := h𝒯₁.singleton_mem (G.none_mem_contractSet A)
    (by rw [lam_contractSet_singleton_none hA]; omega)
  have hnone2 : {none} ∈ 𝒯₂ := h𝒯₂.singleton_mem (G.none_mem_contractSet (G.compl A))
    (by rw [lam_contractSet_singleton_none (G.compl_subset A), G.lam_compl]; omega)
  obtain ⟨𝒯₁', h𝒯₁', hlift1⟩ := exists_tangle_lift hA hdtwl.1 h𝒯₁
    ⟨{none}, hnone1, Finset.mem_singleton_self none⟩
  obtain ⟨𝒯₂', h𝒯₂', hlift2⟩ := exists_tangle_lift (G.compl_subset A) hdtwl.2 h𝒯₂
    ⟨{none}, hnone2, Finset.mem_singleton_self none⟩
  have hA1 : A ∈ 𝒯₁' := by simpa [expandSet_singleton_none] using hlift1 {none} hnone1
  have hcA2 : G.compl A ∈ 𝒯₂' := by simpa [expandSet_singleton_none] using hlift2 {none} hnone2
  have hge := htunb A (G.lam A + 1) (G.lam A + 1) 𝒯₁' 𝒯₂' ⟨hA, h𝒯₁', h𝒯₂', hA1, hcA2⟩
  omega

/-- **Korhonen, Lemma 6.32 (`lem:tungunbhered`):**
> Let `G` be a hypergraph that is `k`-tangle-unbreakable, and `(A, Ā)` a doubly tri-well-linked
> separation. Then, both `G ◁ A` and `G ◁ Ā` are `k`-tangle-unbreakable. -/
theorem IsTangleUnbreakable.contractSet {G : HGraph V E} {k : ℕ} {A : Finset E}
    (htunb : G.IsTangleUnbreakable k) (hA : A ⊆ G.edges)
    (hdtwl : G.IsDoublyTriWellLinked A) :
    (G.contractSet A).IsTangleUnbreakable k ∧
      (G.contractSet (G.compl A)).IsTangleUnbreakable k := by
  have hside : ∀ X : Finset E, X ⊆ G.edges → G.IsDoublyTriWellLinked X →
      (G.contractSet X).IsTangleUnbreakable k := by
    intro X hX hdtwlX B k₁ k₂ 𝒯₁ 𝒯₂ hdist
    by_contra hlt
    push Not at hlt
    -- Truncate both tangles to order `λ(B) + 1`, and assume WLOG `none ∈ B`.
    have hcore : ∀ B' : Finset (Option E), ∀ k₁' k₂' 𝒯₁' 𝒯₂',
        (G.contractSet X).Distinguishes B' k₁' k₂' 𝒯₁' 𝒯₂' →
        (G.contractSet X).lam B' < k → none ∈ B' → False := by
      intro B' k₁' k₂' 𝒯₁' 𝒯₂' hdist' hBk' hnoneB'
      obtain ⟨hB'sub, h𝒯₁', h𝒯₂', hB'1, hcB'2⟩ := hdist'
      let d := (G.contractSet X).lam B'
      have hd1 : d + 1 ≤ k₁' := h𝒯₁'.order_lt hB'1
      have hd2 : d + 1 ≤ k₂' := by
        have := h𝒯₂'.order_lt hcB'2; rw [lam_compl] at this; exact this
      let 𝒮₁ := (G.contractSet X).truncation 𝒯₁' (d + 1)
      let 𝒮₂ := (G.contractSet X).truncation 𝒯₂' (d + 1)
      have h𝒮₁ : (G.contractSet X).IsTangle (d + 1) 𝒮₁ := h𝒯₁'.truncation_isTangle hd1
      have h𝒮₂ : (G.contractSet X).IsTangle (d + 1) 𝒮₂ := h𝒯₂'.truncation_isTangle hd2
      have hB'S₁ : B' ∈ 𝒮₁ := ⟨hB'1, Nat.lt_succ_self d⟩
      have hcB'S₂ : (G.contractSet X).compl B' ∈ 𝒮₂ := ⟨hcB'2, by rw [lam_compl]; exact Nat.lt_succ_self d⟩
      obtain ⟨𝒯₁G, h𝒯₁G, hlift1⟩ :=
        exists_tangle_lift hX hdtwlX.1 h𝒮₁ ⟨B', hB'S₁, hnoneB'⟩
      have hB'exp_mem : expandSet X B' ∈ 𝒯₁G := hlift1 B' hB'S₁
      have hB'exp_sub : expandSet X B' ⊆ G.edges := expandSet_subset_edges hX hB'sub
      have hB'exp_lam : G.lam (expandSet X B') = d := (lam_contractSet hX hB'sub).symm
      by_cases hXle : G.lam X ≤ d
      · have hnone_S₂ : {none} ∈ 𝒮₂ := h𝒮₂.singleton_mem (G.none_mem_contractSet X)
          (by rw [lam_contractSet_singleton_none hX]; omega)
        obtain ⟨𝒯₂G, h𝒯₂G, hlift2⟩ :=
          exists_tangle_lift hX hdtwlX.1 h𝒮₂ ⟨{none}, hnone_S₂, Finset.mem_singleton_self none⟩
        have hcB'exp_mem : G.compl (expandSet X B') ∈ 𝒯₂G := by
          rw [← expandSet_compl hX hB'sub]
          exact hlift2 _ hcB'S₂
        have hge := htunb (expandSet X B') (d + 1) (d + 1) 𝒯₁G 𝒯₂G
          ⟨hB'exp_sub, h𝒯₁G, h𝒯₂G, hB'exp_mem, hcB'exp_mem⟩
        omega
      · push Not at hXle
        obtain ⟨𝒯star, h𝒯star, hside_star⟩ := exists_tangle_of_isDoublyTriWellLinked hX hdtwlX
        have hcB'_sub_Xc : G.compl (expandSet X B') ⊆ G.compl X := by
          intro e he
          have henot : e ∉ expandSet X B' := (mem_compl.mp he).2
          exact mem_compl.mpr ⟨(mem_compl.mp he).1,
            fun heX => henot (mem_expandSet.mpr (Or.inl ⟨hnoneB', heX⟩))⟩
        have hcB'_mem_star : G.compl (expandSet X B') ∈ 𝒯star :=
          hside_star _ (Or.inr hcB'_sub_Xc) (by rw [G.lam_compl, hB'exp_lam]; exact hXle)
        have hge := htunb (expandSet X B') (d + 1) (G.lam X) 𝒯₁G 𝒯star
          ⟨hB'exp_sub, h𝒯₁G, h𝒯star, hB'exp_mem, hcB'_mem_star⟩
        omega
    by_cases hnoneB : none ∈ B
    · exact hcore B k₁ k₂ 𝒯₁ 𝒯₂ hdist hlt hnoneB
    · exact hcore ((G.contractSet X).compl B) k₂ k₁ 𝒯₂ 𝒯₁ hdist.symm
        (by rwa [lam_compl]) (mem_compl.mpr ⟨G.none_mem_contractSet X, hnoneB⟩)
  exact ⟨hside A hA hdtwl, hside (G.compl A) (G.compl_subset A) (hdtwl.symm hA)⟩

end HGraph

end MinorDecomp
