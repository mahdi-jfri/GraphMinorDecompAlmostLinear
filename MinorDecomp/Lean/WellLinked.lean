module

public import MinorDecomp.Lean.Tangle
import MinorDecomp.Wram.FastArithHook

/-!
# Transitivity of well-linkedness (Korhonen, Section 6.1)

This file formalizes Section 6.1 of Korhonen, *Linear-Time Algorithms for
`k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*, arXiv:2411.02658v1:

* **Lemma 6.1** (`HGraph.lam_sdiff_le_or`, `lem:uncrosswl`): posimodularity consequence
  `λ(B₁ \ B₂) ≤ λ(B₁)` or `λ(B₂ \ B₁) ≤ λ(B₂)`.
* **Lemma 6.3** (`HGraph.isWellLinked_expandSet`, `lem:linkedcliq`): transitivity of
  well-linkedness along `G ◁ A`.
* **Lemma 6.4** (`HGraph.isTriWellLinked_iff_union`, `lem:uncrosswlappltri`): tri-well-linkedness
  via overlapping covers `B₁ ∪ B₂ ∪ B₃ = A`.
* **Lemma 6.7** (`HGraph.isKWellLinked_expandSet`, `lem:kwltransitive`): transitivity of
  `k`-well-linkedness along `k`-better-linked sets.
-/

@[expose] public section

namespace MinorDecomp

namespace HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- **Korhonen, Lemma 6.1 (`lem:uncrosswl`):**
> Let `B₁, B₂ ⊆ E(G)`. Then, either `λ(B₁ \ B₂) ≤ λ(B₁)` or `λ(B₂ \ B₁) ≤ λ(B₂)`. -/
theorem lam_sdiff_le_or (G : HGraph V E) (B₁ B₂ : Finset E) :
    G.lam (B₁ \ B₂) ≤ G.lam B₁ ∨ G.lam (B₂ \ B₁) ≤ G.lam B₂ := by
  have h := G.lam_sdiff_add_sdiff B₁ B₂
  omega

/-- Helper: when `X ⊆ E(G) \ A`, the lifted set `X.image some ⊆ E(G ◁ A)` expands back to `X`. -/
private lemma expandSet_image_some (A X : Finset E) :
    expandSet A (X.image some) = X := by
  ext e
  simp [mem_expandSet]

/-- Helper: when `none ∉ B` and `B ⊆ E(G ◁ A)`, every subset `X ⊆ B ▷ A` lifts to `X.image some ⊆ B`. -/
private lemma image_some_subset_of_not_none {A : Finset E} {B : Finset (Option E)}
    (hnone : none ∉ B) {X : Finset E} (hX : X ⊆ expandSet A B) :
    X.image some ⊆ B := by
  intro x hx
  obtain ⟨e, heX, rfl⟩ := Finset.mem_image.mp hx
  rcases mem_expandSet.mp (hX heX) with ⟨h, _⟩ | h
  · exact (hnone h).elim
  · exact h

/-- Helper: when `none ∈ B`, `B ⊆ E(G ◁ A)`, and `C ⊆ B ▷ A`, the contracted image
`(C \ A).image some ⊆ B` and `insert none ((C \ A).image some) ⊆ B` expand to `C \ A` and
`A ∪ C` respectively. -/
private lemma expandSet_insert_none_sdiff (A C : Finset E) :
    expandSet A (insert none ((C \ A).image some)) = A ∪ C := by
  ext e
  simp only [mem_expandSet, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
    true_or, true_and, Finset.mem_union]
  constructor
  · rintro (heA | hnone | ⟨e', ⟨he'C, _⟩, heq⟩)
    · exact Or.inl heA
    · exact absurd hnone (Option.some_ne_none e)
    · rw [← Option.some.inj heq]; exact Or.inr he'C
  · rintro (heA | heC)
    · exact Or.inl heA
    · by_cases heA : e ∈ A
      · exact Or.inl heA
      · exact Or.inr (Or.inr ⟨e, ⟨heC, heA⟩, rfl⟩)

/-- Helper: given `A ⊆ G.edges`, `none ∈ B ⊆ E(G ◁ A)`, and a bipartition `(X, Y)` of `B ▷ A`
with `λ(A ∩ X) ≥ λ(A)`, the contracted bipartition `(D₁, D₂)` of `B` satisfies `λ(D₁) ≤ λ(X)`
and `λ(D₂) ≤ λ(Y)`. -/
private lemma uncross_bipartition_expandSet {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges)
    {B : Finset (Option E)} (hB : B ⊆ (G.contractSet A).edges) (hnone : none ∈ B)
    {X Y : Finset E} (hXY : X ∪ Y = expandSet A B) (hdXY : Disjoint X Y)
    (hAX : G.lam A ≤ G.lam (A ∩ X)) :
    ∃ D₁ D₂ : Finset (Option E), D₁ ∪ D₂ = B ∧ Disjoint D₁ D₂ ∧
      (G.contractSet A).lam D₁ ≤ G.lam X ∧ (G.contractSet A).lam D₂ ≤ G.lam Y := by
  have hA_sub : A ⊆ expandSet A B := fun e he => mem_expandSet.mpr (Or.inl ⟨hnone, he⟩)
  let D₁ : Finset (Option E) := insert none ((X \ A).image some)
  let D₂ : Finset (Option E) := (Y \ A).image some
  have hD₁_sub : D₁ ⊆ B := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hnone
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx'
      rw [Finset.mem_sdiff] at he
      rcases mem_expandSet.mp (hXY ▸ Finset.mem_union_left _ he.1) with ⟨_, heA⟩ | hsome
      · exact (he.2 heA).elim
      · exact hsome
  have hD₂_sub : D₂ ⊆ B := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_sdiff] at he
    rcases mem_expandSet.mp (hXY ▸ Finset.mem_union_right _ he.1) with ⟨_, heA⟩ | hsome
    · exact (he.2 heA).elim
    · exact hsome
  have hDu : D₁ ∪ D₂ = B := by
    apply Finset.Subset.antisymm (Finset.union_subset hD₁_sub hD₂_sub)
    intro x hxB
    cases x with
    | none => exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    | some e =>
      have henotA : e ∉ A := (mem_compl.mp (some_mem_contractSet.mp (hB hxB))).2
      have heXY : e ∈ X ∪ Y := hXY.symm ▸ mem_expandSet.mpr (Or.inr hxB)
      rcases Finset.mem_union.mp heXY with heX | heY
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heX, henotA⟩, rfl⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heY, henotA⟩, rfl⟩)
  have hDdisj : Disjoint D₁ D₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨e, heY, rfl⟩ := Finset.mem_image.mp hx2
    rcases Finset.mem_insert.mp hx1 with h | hx1'
    · exact Option.some_ne_none e h
    · obtain ⟨e', heX, heq⟩ := Finset.mem_image.mp hx1'
      rw [Option.some.inj heq] at heX
      exact Finset.disjoint_left.mp hdXY (Finset.mem_sdiff.mp heX).1 (Finset.mem_sdiff.mp heY).1
  have hlamD₁ : (G.contractSet A).lam D₁ ≤ G.lam X := by
    rw [lam_contractSet hA (hD₁_sub.trans hB), expandSet_insert_none_sdiff]
    have hsub := G.lam_submodular A X
    omega
  have hlamD₂ : (G.contractSet A).lam D₂ ≤ G.lam Y := by
    rw [lam_contractSet hA (hD₂_sub.trans hB), expandSet_image_some]
    have hsub := G.lam_submodular Y (G.compl A)
    rw [G.lam_compl] at hsub
    have hcap : G.lam (Y ∩ G.compl A) = G.lam (Y \ A) := by
      rw [← G.lam_inter_edges (Y \ A)]
      congr 1; ext e; simp only [compl, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hcup : G.lam (Y ∪ G.compl A) = G.lam (A ∩ X) := by
      rw [← G.lam_compl (Y ∪ G.compl A)]
      congr 1; ext e
      simp only [compl, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨heG, hnot⟩
        have heA : e ∈ A := by by_contra h; exact hnot (Or.inr ⟨heG, h⟩)
        have henotY : e ∉ Y := fun h => hnot (Or.inl h)
        have heXY : e ∈ X ∪ Y := hXY.symm ▸ hA_sub heA
        exact ⟨heA, (Finset.mem_union.mp heXY).resolve_right henotY⟩
      · rintro ⟨heA, heX⟩
        refine ⟨hA heA, ?_⟩
        rintro (heY | ⟨_, hnotA⟩)
        · exact Finset.disjoint_left.mp hdXY heX heY
        · exact hnotA heA
    omega
  exact ⟨D₁, D₂, hDu, hDdisj, hlamD₁, hlamD₂⟩

/-- **Korhonen, Lemma 6.3 (`lem:linkedcliq`):**
> Let `A ⊆ E(G)` be a well-linked set. Let also `B ⊆ E(G ◁ A)` be a well-linked set in `G ◁ A`.
> Then, `B ▷ A` is well-linked in `G`. -/
theorem isWellLinked_expandSet {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges)
    (hwlA : G.IsWellLinked A) {B : Finset (Option E)} (hB : B ⊆ (G.contractSet A).edges)
    (hwlB : (G.contractSet A).IsWellLinked B) :
    G.IsWellLinked (expandSet A B) := by
  by_cases hnone : none ∈ B
  · intro C₁ C₂ hu hdisj
    have hA_sub : A ⊆ expandSet A B := fun e he => mem_expandSet.mpr (Or.inl ⟨hnone, he⟩)
    have hApart : (A ∩ C₁) ∪ (A ∩ C₂) = A := by
      rw [← Finset.inter_union_distrib_left, hu, Finset.inter_eq_left.mpr hA_sub]
    have hAdisj : Disjoint (A ∩ C₁) (A ∩ C₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    rcases hwlA (A ∩ C₁) (A ∩ C₂) hApart hAdisj with h1 | h2
    · obtain ⟨D₁, D₂, hDu, hDdisj, hlam1, hlam2⟩ :=
        uncross_bipartition_expandSet hA hB hnone hu hdisj h1
      have hBwl := hwlB D₁ D₂ hDu hDdisj
      rw [lam_contractSet hA hB] at hBwl
      omega
    · obtain ⟨D₁, D₂, hDu, hDdisj, hlam1, hlam2⟩ :=
        uncross_bipartition_expandSet hA hB hnone (by rw [Finset.union_comm, hu]) hdisj.symm h2
      have hBwl := hwlB D₁ D₂ hDu hDdisj
      rw [lam_contractSet hA hB] at hBwl
      omega
  · intro C₁ C₂ hu hdisj
    have hD₁ : C₁.image some ⊆ B := image_some_subset_of_not_none hnone (hu ▸ Finset.subset_union_left)
    have hD₂ : C₂.image some ⊆ B := image_some_subset_of_not_none hnone (hu ▸ Finset.subset_union_right)
    have hDu : C₁.image some ∪ C₂.image some = B := by
      apply Finset.Subset.antisymm (Finset.union_subset hD₁ hD₂)
      intro x hxB
      cases x with
      | none => exact (hnone hxB).elim
      | some e =>
        have heU : e ∈ C₁ ∪ C₂ := hu.symm ▸ mem_expandSet.mpr (Or.inr hxB)
        rcases Finset.mem_union.mp heU with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem some h1)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem some h2)
    have hDdisj : Disjoint (C₁.image some) (C₂.image some) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp hx2
      rw [Option.some.inj heq] at he₂
      exact Finset.disjoint_left.mp hdisj he₁ he₂
    have h := hwlB (C₁.image some) (C₂.image some) hDu hDdisj
    rw [lam_contractSet hA hB, lam_contractSet hA (hD₁.trans hB), lam_contractSet hA (hD₂.trans hB),
      expandSet_image_some, expandSet_image_some] at h
    exact h

/-- **Korhonen, Lemma 6.4 (`lem:uncrosswlappltri`):**
> A set `A ⊆ E(G)` is tri-well-linked if and only if for all triples `B₁, B₂, B₃ ⊆ A` with
> `B₁ ∪ B₂ ∪ B₃ = A`, for at least one `i ∈ {1, 2, 3}` it holds that `λ(Bᵢ) ≥ λ(A)`. -/
theorem isTriWellLinked_iff_union (G : HGraph V E) (A : Finset E) :
    G.IsTriWellLinked A ↔
      ∀ B₁ B₂ B₃ : Finset E, B₁ ∪ B₂ ∪ B₃ = A →
        G.lam A ≤ G.lam B₁ ∨ G.lam A ≤ G.lam B₂ ∨ G.lam A ≤ G.lam B₃ := by
  constructor
  · intro htwl
    -- Strong induction on `B₁.card + B₂.card + B₃.card`.
    suffices ∀ m : ℕ, ∀ B₁ B₂ B₃ : Finset E,
        B₁.card + B₂.card + B₃.card = m → B₁ ∪ B₂ ∪ B₃ = A →
        G.lam A ≤ G.lam B₁ ∨ G.lam A ≤ G.lam B₂ ∨ G.lam A ≤ G.lam B₃ by
      intro B₁ B₂ B₃ hu; exact this _ B₁ B₂ B₃ rfl hu
    intro m
    have hcard_sdiff : ∀ X Y : Finset E, ∀ x, x ∈ X → x ∈ Y → (X \ Y).card < X.card :=
      fun X Y x hxX hxY => Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,
          fun h => (Finset.mem_sdiff.mp (h ▸ hxX)).2 hxY⟩)
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro B₁ B₂ B₃ hsum hu
      by_cases h12 : Disjoint B₁ B₂
      · by_cases h13 : Disjoint B₁ B₃
        · by_cases h23 : Disjoint B₂ B₃
          · exact htwl B₁ B₂ B₃ hu h12 h13 h23
          · rw [Finset.not_disjoint_iff] at h23
            obtain ⟨x, hx2, hx3⟩ := h23
            rcases G.lam_sdiff_le_or B₂ B₃ with hle | hle
            · have hlt := hcard_sdiff B₂ B₃ x hx2 hx3
              have hrec := ih _ (by omega) B₁ (B₂ \ B₃) B₃ rfl
                (by rw [Finset.union_assoc, Finset.sdiff_union_self_eq_union, ← Finset.union_assoc, hu])
              omega
            · have hlt := hcard_sdiff B₃ B₂ x hx3 hx2
              have hrec := ih _ (by omega) B₁ B₂ (B₃ \ B₂) rfl
                (by rw [Finset.union_assoc, Finset.union_sdiff_self_eq_union, ← Finset.union_assoc, hu])
              omega
        · rw [Finset.not_disjoint_iff] at h13
          obtain ⟨x, hx1, hx3⟩ := h13
          rcases G.lam_sdiff_le_or B₁ B₃ with hle | hle
          · have hlt := hcard_sdiff B₁ B₃ x hx1 hx3
            have hu' : (B₁ \ B₃) ∪ B₂ ∪ B₃ = A := by
              rw [Finset.union_right_comm, Finset.sdiff_union_self_eq_union,
                Finset.union_right_comm, hu]
            have hrec := ih _ (by omega) (B₁ \ B₃) B₂ B₃ rfl hu'
            omega
          · have hlt := hcard_sdiff B₃ B₁ x hx3 hx1
            have hu' : B₁ ∪ B₂ ∪ (B₃ \ B₁) = A := by
              rw [Finset.union_right_comm, Finset.union_sdiff_self_eq_union,
                Finset.union_right_comm, hu]
            have hrec := ih _ (by omega) B₁ B₂ (B₃ \ B₁) rfl hu'
            omega
      · rw [Finset.not_disjoint_iff] at h12
        obtain ⟨x, hx1, hx2⟩ := h12
        rcases G.lam_sdiff_le_or B₁ B₂ with hle | hle
        · have hlt := hcard_sdiff B₁ B₂ x hx1 hx2
          have hrec := ih _ (by omega) (B₁ \ B₂) B₂ B₃ rfl
            (by rw [Finset.sdiff_union_self_eq_union, hu])
          omega
        · have hlt := hcard_sdiff B₂ B₁ x hx2 hx1
          have hrec := ih _ (by omega) B₁ (B₂ \ B₁) B₃ rfl
            (by rw [Finset.union_sdiff_self_eq_union, hu])
          omega
  · intro h B₁ B₂ B₃ hu _ _ _
    exact h B₁ B₂ B₃ hu

/-- **Korhonen, Lemma 6.7 (`lem:kwltransitive`):**
> Let `A ⊆ E(G)` be a `k`-better-linked set. Let also `B ⊆ E(G ◁ A)` be a `k`-well-linked set in
> `G ◁ A`. Then, `B ▷ A` is `k`-well-linked in `G`. -/
theorem isKWellLinked_expandSet {G : HGraph V E} {k : ℕ} {A : Finset E} (hA : A ⊆ G.edges)
    (hblA : G.IsKBetterLinked k A) {B : Finset (Option E)} (hB : B ⊆ (G.contractSet A).edges)
    (hkwlB : (G.contractSet A).IsKWellLinked k B) :
    G.IsKWellLinked k (expandSet A B) := by
  by_cases hnone : none ∈ B
  · intro C₁ C₂ hu hdisj
    by_contra hbad
    rw [not_or, not_or, not_and_or, not_le, not_le, not_le, not_le] at hbad
    obtain ⟨hlt1, hlt2, hltk⟩ := hbad
    have hA_sub : A ⊆ expandSet A B := fun e he => mem_expandSet.mpr (Or.inl ⟨hnone, he⟩)
    have hApart : (A ∩ C₁) ∪ (A ∩ C₂) = A := by
      rw [← Finset.inter_union_distrib_left, hu, Finset.inter_eq_left.mpr hA_sub]
    have hAdisj : Disjoint (A ∩ C₁) (A ∩ C₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    -- Claim: `λ(A ∩ C₁) ≥ λ(A)` or `λ(A ∩ C₂) ≥ λ(A)`.
    have hclaim : G.lam A ≤ G.lam (A ∩ C₁) ∨ G.lam A ≤ G.lam (A ∩ C₂) := by
      rcases hblA with hwlA | ⟨hkwlA, hwlAc⟩
      · exact hwlA _ _ hApart hAdisj
      · rcases hkwlA _ _ hApart hAdisj with h1 | h2 | ⟨hk1, hk2⟩
        · exact Or.inl h1
        · exact Or.inr h2
        · exfalso
          -- Pick `X ∈ {C₁, C₂}` with `λ(X) < k` and `Y` the other part.
          have hcontra_side : ∀ X Y : Finset E, X ∪ Y = expandSet A B → Disjoint X Y →
              G.lam X < k → k ≤ G.lam (A ∩ X) → k ≤ G.lam (A ∩ Y) → False := by
            intro X Y hXY hdXY hXk hAXk hAYk
            have hAcpart : (G.compl A ∩ X) ∪ (G.compl A ∩ G.compl X) = G.compl A := by
              ext e
              simp only [Finset.mem_union, Finset.mem_inter, mem_compl]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro ⟨heG, henotA⟩; by_cases heX : e ∈ X <;> simp [heG, henotA, heX]
            have hAcdisj : Disjoint (G.compl A ∩ X) (G.compl A ∩ G.compl X) := by
              rw [Finset.disjoint_left]
              intro e h1 h2
              exact (mem_compl.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
            rcases hwlAc _ _ hAcpart hAcdisj with hle1 | hle2
            · rw [G.lam_compl] at hle1
              have hsub := G.lam_submodular (G.compl A) X
              rw [G.lam_compl] at hsub
              have hcup : G.lam (G.compl A ∪ X) = G.lam (A ∩ Y) := by
                rw [← G.lam_compl (G.compl A ∪ X)]
                congr 1; ext e
                simp only [compl, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
                constructor
                · rintro ⟨heG, hnot⟩
                  have heA : e ∈ A := by by_contra h; exact hnot (Or.inl ⟨heG, h⟩)
                  have henotX : e ∉ X := fun h => hnot (Or.inr h)
                  have heXY : e ∈ X ∪ Y := hXY.symm ▸ hA_sub heA
                  exact ⟨heA, (Finset.mem_union.mp heXY).resolve_left henotX⟩
                · rintro ⟨heA, heY⟩
                  refine ⟨hA heA, ?_⟩
                  rintro (⟨_, hn⟩ | heX)
                  · exact hn heA
                  · exact Finset.disjoint_left.mp hdXY heX heY
              omega
            · rw [G.lam_compl] at hle2
              have hsub := G.lam_submodular (G.compl A) (G.compl X)
              rw [G.lam_compl, G.lam_compl] at hsub
              have hcup : G.lam (G.compl A ∪ G.compl X) = G.lam (A ∩ X) := by
                rw [← G.lam_compl (G.compl A ∪ G.compl X), ← G.lam_inter_edges (A ∩ X)]
                congr 1; ext e
                simp only [compl, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
                constructor
                · rintro ⟨heG, hnot⟩
                  exact ⟨⟨by by_contra h; exact hnot (Or.inl ⟨heG, h⟩),
                    by by_contra h; exact hnot (Or.inr ⟨heG, h⟩)⟩, heG⟩
                · rintro ⟨⟨heA, heX⟩, heG⟩
                  exact ⟨heG, fun h => h.elim (fun ⟨_, hn⟩ => hn heA) (fun ⟨_, hn⟩ => hn heX)⟩
              omega
          rcases hltk with h1k | h2k
          · exact hcontra_side C₁ C₂ hu hdisj h1k hk1 hk2
          · exact hcontra_side C₂ C₁ (by rw [Finset.union_comm, hu]) hdisj.symm h2k hk2 hk1
    -- Uncross with the side satisfying `λ(A ∩ X) ≥ λ(A)` using `uncross_bipartition_expandSet`.
    rcases hclaim with h1 | h2
    · obtain ⟨D₁, D₂, hDu, hDdisj, hlam1, hlam2⟩ :=
        uncross_bipartition_expandSet hA hB hnone hu hdisj h1
      have hBkwl := hkwlB D₁ D₂ hDu hDdisj
      rw [lam_contractSet hA hB] at hBkwl
      omega
    · obtain ⟨D₁, D₂, hDu, hDdisj, hlam1, hlam2⟩ :=
        uncross_bipartition_expandSet hA hB hnone (by rw [Finset.union_comm, hu]) hdisj.symm h2
      have hBkwl := hkwlB D₁ D₂ hDu hDdisj
      rw [lam_contractSet hA hB] at hBkwl
      omega
  · intro C₁ C₂ hu hdisj
    have hD₁ : C₁.image some ⊆ B := image_some_subset_of_not_none hnone (hu ▸ Finset.subset_union_left)
    have hD₂ : C₂.image some ⊆ B := image_some_subset_of_not_none hnone (hu ▸ Finset.subset_union_right)
    have hDu : C₁.image some ∪ C₂.image some = B := by
      apply Finset.Subset.antisymm (Finset.union_subset hD₁ hD₂)
      intro x hxB
      cases x with
      | none => exact (hnone hxB).elim
      | some e =>
        have heU : e ∈ C₁ ∪ C₂ := hu.symm ▸ mem_expandSet.mpr (Or.inr hxB)
        rcases Finset.mem_union.mp heU with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem some h1)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem some h2)
    have hDdisj : Disjoint (C₁.image some) (C₂.image some) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp hx2
      rw [Option.some.inj heq] at he₂
      exact Finset.disjoint_left.mp hdisj he₁ he₂
    have h := hkwlB (C₁.image some) (C₂.image some) hDu hDdisj
    rw [lam_contractSet hA hB, lam_contractSet hA (hD₁.trans hB), lam_contractSet hA (hD₂.trans hB),
      expandSet_image_some, expandSet_image_some] at h
    exact h

end HGraph

end MinorDecomp
