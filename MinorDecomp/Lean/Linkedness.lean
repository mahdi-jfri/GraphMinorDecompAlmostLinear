module

public import MinorDecomp.Lean.Tangle
import MinorDecomp.Wram.FastArithHook

/-!
# Linkedness (Korhonen, Section 6.2)

This file formalizes Section 6.2 of Korhonen, *Linear-Time Algorithms for
`k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*, arXiv:2411.02658v1:

* Linkedness (`HGraph.IsLinkedInto`): `B` is linked into `A` when `A ⊆ B` and every `A ⊆ X ⊆ B`
  satisfies `λ(X) ≥ λ(B)`.
* **Lemma 6.9** (`HGraph.IsLinkedInto.trans`, `lem:transitivityoflinkedness`): transitivity of
  linkedness.
* **Lemma 6.10** (`HGraph.IsWellLinked.of_isLinkedInto`, `lem:linkedcombwelllinked`): linking
  into a well-linked set yields a well-linked set.
* **Lemma 6.12** (`HGraph.isLinkedInto_of_bd_subset`, `lem:linkednesscornercase`):
  `A ⊆ B ⊆ E(G)` and `bd(B) ⊆ bd(A)` imply `B` is linked into `A`.
* Non-`k`-well-linkedness witnesses (`HGraph.IsNonKWLWitness`, `HGraph.IsMinNonKWLWitness`) and
  **Lemma 6.13** (`HGraph.IsMinNonKWLWitness.compl_isLinkedInto`, `lem:minnonkwlwitnesslinked`):
  for a minimal non-`k`-well-linkedness witness `(B₁, B₂)` of `A`, both `B̄₁` and `B̄₂` are linked
  into `Ā`.
-/

@[expose] public section

namespace MinorDecomp

namespace HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- For `A ⊆ B ⊆ E(G)`, `B` is *linked into* `A` if `λ(X) ≥ λ(B)` for every `X` with
`A ⊆ X ⊆ B` (Korhonen, Section 6.2). -/
def IsLinkedInto (G : HGraph V E) (B A : Finset E) : Prop :=
  A ⊆ B ∧ ∀ X : Finset E, A ⊆ X → X ⊆ B → G.lam B ≤ G.lam X

lemma isLinkedInto_refl (G : HGraph V E) (A : Finset E) : G.IsLinkedInto A A :=
  ⟨Finset.Subset.refl A, fun _ h1 h2 => by rw [Finset.Subset.antisymm h2 h1]⟩

/-- **Korhonen, Lemma 6.9 (`lem:transitivityoflinkedness`):**
> Let `A ⊆ B ⊆ C ⊆ E(G)` so that `B` is linked into `A` and `C` is linked into `B`.
> Then, `C` is linked into `A`. -/
theorem IsLinkedInto.trans {G : HGraph V E} {A B C : Finset E}
    (hBC : G.IsLinkedInto C B) (hAB : G.IsLinkedInto B A) :
    G.IsLinkedInto C A := by
  refine ⟨hAB.1.trans hBC.1, fun X hAX hXC => ?_⟩
  have h1 : G.lam B ≤ G.lam (X ∩ B) :=
    hAB.2 (X ∩ B) (Finset.subset_inter hAX hAB.1) Finset.inter_subset_right
  have h2 : G.lam C ≤ G.lam (X ∪ B) :=
    hBC.2 (X ∪ B) Finset.subset_union_right (Finset.union_subset hXC hBC.1)
  have hsub := G.lam_submodular X B
  omega

/-- **Korhonen, Lemma 6.10 (`lem:linkedcombwelllinked`):**
> Let `A ⊆ B ⊆ E(G)`. If `A` is well-linked and `B` is linked into `A`, then also `B` is
> well-linked. -/
theorem IsWellLinked.of_isLinkedInto {G : HGraph V E} {A B : Finset E}
    (hwlA : G.IsWellLinked A) (hlink : G.IsLinkedInto B A) :
    G.IsWellLinked B := by
  intro C₁ C₂ hu hdisj
  have hApart : (A ∩ C₁) ∪ (A ∩ C₂) = A := by
    rw [← Finset.inter_union_distrib_left, hu, Finset.inter_eq_left.mpr hlink.1]
  have hAdisj : Disjoint (A ∩ C₁) (A ∩ C₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  rcases hwlA (A ∩ C₁) (A ∩ C₂) hApart hAdisj with h1 | h2
  · left
    have hsub := G.lam_submodular A C₁
    have hlink1 : G.lam B ≤ G.lam (A ∪ C₁) :=
      hlink.2 (A ∪ C₁) Finset.subset_union_left
        (Finset.union_subset hlink.1 (hu ▸ Finset.subset_union_left))
    omega
  · right
    have hsub := G.lam_submodular A C₂
    have hlink2 : G.lam B ≤ G.lam (A ∪ C₂) :=
      hlink.2 (A ∪ C₂) Finset.subset_union_left
        (Finset.union_subset hlink.1 (hu ▸ Finset.subset_union_right))
    omega

/-- **Korhonen, Lemma 6.12 (`lem:linkednesscornercase`):**
> Let `G` be a hypergraph and `A ⊆ B ⊆ E(G)` so that `bd(B) ⊆ bd(A)`. Then, `B` is linked into
> `A`. -/
theorem isLinkedInto_of_bd_subset {G : HGraph V E} {A B : Finset E}
    (hAB : A ⊆ B) (_hB : B ⊆ G.edges) (hbd : G.bd B ⊆ G.bd A) :
    G.IsLinkedInto B A := by
  refine ⟨hAB, fun X hAX hXB => ?_⟩
  apply Finset.card_le_card
  intro v hv
  obtain ⟨⟨e₁, he₁A, he₁G, hv₁⟩, _⟩ := mem_bd.mp (hbd hv)
  obtain ⟨_, ⟨e₂, he₂G, he₂notB, hv₂⟩⟩ := mem_bd.mp hv
  exact mem_bd.mpr ⟨⟨e₁, hAX he₁A, he₁G, hv₁⟩, ⟨e₂, he₂G, fun h => he₂notB (hXB h), hv₂⟩⟩

/-- A *non-`k`-well-linkedness witness* for `A` is a bipartition `(B₁, B₂)` of `A` with
`λ(B₁) < min(λ(A), k)` and `λ(B₂) < λ(A)` (Korhonen, Section 6.2). -/
def IsNonKWLWitness (G : HGraph V E) (k : ℕ) (A B₁ B₂ : Finset E) : Prop :=
  B₁ ∪ B₂ = A ∧ Disjoint B₁ B₂ ∧ G.lam B₁ < min (G.lam A) k ∧ G.lam B₂ < G.lam A

/-- A *minimal non-`k`-well-linkedness witness* for `A` minimizes `λ(B₁) + λ(B₂)` among all
non-`k`-well-linkedness witnesses for `A` (Korhonen, Section 6.2). -/
def IsMinNonKWLWitness (G : HGraph V E) (k : ℕ) (A B₁ B₂ : Finset E) : Prop :=
  G.IsNonKWLWitness k A B₁ B₂ ∧
  ∀ C₁ C₂ : Finset E, G.IsNonKWLWitness k A C₁ C₂ → G.lam B₁ + G.lam B₂ ≤ G.lam C₁ + G.lam C₂

/-- **Korhonen, Lemma 6.13 (`lem:minnonkwlwitnesslinked`):**
> Let `A ⊆ E(G)`, `k` an integer, and `(B₁, B₂)` a minimal non-`k`-well-linkedness witness for
> `A`. Then, both `B̄₁` and `B̄₂` are linked into `Ā`. -/
theorem IsMinNonKWLWitness.compl_isLinkedInto {G : HGraph V E} {k : ℕ} {A B₁ B₂ : Finset E}
    (hA : A ⊆ G.edges) (hmin : G.IsMinNonKWLWitness k A B₁ B₂) :
    G.IsLinkedInto (G.compl B₁) (G.compl A) ∧ G.IsLinkedInto (G.compl B₂) (G.compl A) := by
  obtain ⟨⟨hu, hdisj, hlt1, hlt2⟩, hle_min⟩ := hmin
  have hB₁A : B₁ ⊆ A := hu ▸ Finset.subset_union_left
  have hB₂A : B₂ ⊆ A := hu ▸ Finset.subset_union_right
  have hsub_compl : ∀ B ⊆ A, G.compl A ⊆ G.compl B := fun B hBA e he =>
    mem_compl.mpr ⟨(mem_compl.mp he).1, fun h => (mem_compl.mp he).2 (hBA h)⟩
  -- Common submodularity step: for `i ≠ j` in `{1, 2}`, if `Ā ⊆ X ⊆ B̄ᵢ` and `λ(X) < λ(Bᵢ)`,
  -- then `(X̄, X ∩ A)` is a bipartition of `A` with `λ(X̄) < λ(Bᵢ)` and `λ(X ∩ A) < λ(Bⱼ)`.
  have hstep : ∀ Bi Bj X : Finset E, Bi ∪ Bj = A → Disjoint Bi Bj →
      G.compl A ⊆ X → X ⊆ G.compl Bi → G.lam X < G.lam Bi →
      G.compl X ∪ (X ∩ A) = A ∧ Disjoint (G.compl X) (X ∩ A) ∧
      G.lam (G.compl X) < G.lam Bi ∧ G.lam (X ∩ A) < G.lam Bj := by
    intro Bi Bj X hBij hdij hAX hXBi hXlt
    have hXG : X ⊆ G.edges := hXBi.trans (G.compl_subset Bi)
    have hX_part : G.compl X ∪ (X ∩ A) = A := by
      ext e
      simp only [Finset.mem_union, Finset.mem_inter, mem_compl]
      constructor
      · rintro (⟨heG, heX⟩ | ⟨_, heA⟩)
        · by_contra henotA
          exact heX (hAX (mem_compl.mpr ⟨heG, henotA⟩))
        · exact heA
      · intro heA
        by_cases heX : e ∈ X
        · exact Or.inr ⟨heX, heA⟩
        · exact Or.inl ⟨hA heA, heX⟩
    have hX_disj : Disjoint (G.compl X) (X ∩ A) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (mem_compl.mp h1).2 (Finset.mem_inter.mp h2).1
    have hXA_eq : X ∩ A = X ∩ Bj := by
      ext e
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨heX, heA⟩
        have henotBi : e ∉ Bi := (mem_compl.mp (hXBi heX)).2
        exact ⟨heX, (Finset.mem_union.mp (hBij.symm ▸ heA)).resolve_left henotBi⟩
      · rintro ⟨heX, heBj⟩
        exact ⟨heX, hBij ▸ Finset.mem_union_right _ heBj⟩
    have hXcup_eq : X ∪ Bj = G.compl Bi := by
      apply Finset.Subset.antisymm
      · refine Finset.union_subset hXBi fun e heBj =>
          mem_compl.mpr ⟨hA (hBij ▸ Finset.mem_union_right _ heBj),
            Finset.disjoint_right.mp hdij heBj⟩
      · intro e he
        by_cases heA : e ∈ A
        · have heBj : e ∈ Bj :=
            (Finset.mem_union.mp (hBij.symm ▸ heA)).resolve_left (mem_compl.mp he).2
          exact Finset.mem_union_right _ heBj
        · exact Finset.mem_union_left _ (hAX (mem_compl.mpr ⟨(mem_compl.mp he).1, heA⟩))
    have hsub := G.lam_submodular X Bj
    rw [← hXA_eq, hXcup_eq, G.lam_compl] at hsub
    refine ⟨hX_part, hX_disj, by rwa [G.lam_compl], by omega⟩
  constructor
  · refine ⟨hsub_compl B₁ hB₁A, fun X hAX hXB₁ => ?_⟩
    by_contra hlt
    rw [not_le, G.lam_compl] at hlt
    obtain ⟨hp, hd, hl1, hl2⟩ := hstep B₁ B₂ X hu hdisj hAX hXB₁ hlt
    have hw : G.IsNonKWLWitness k A (G.compl X) (X ∩ A) := ⟨hp, hd, by omega, by omega⟩
    have := hle_min _ _ hw
    omega
  · refine ⟨hsub_compl B₂ hB₂A, fun X hAX hXB₂ => ?_⟩
    by_contra hlt
    rw [not_le, G.lam_compl] at hlt
    obtain ⟨hp, hd, hl2, hl1⟩ := hstep B₂ B₁ X (by rw [Finset.union_comm, hu]) hdisj.symm hAX hXB₂ hlt
    have hw : G.IsNonKWLWitness k A (X ∩ A) (G.compl X) :=
      ⟨by rw [Finset.union_comm, hp], hd.symm, by omega, by omega⟩
    have := hle_min _ _ hw
    omega

end HGraph

end MinorDecomp
