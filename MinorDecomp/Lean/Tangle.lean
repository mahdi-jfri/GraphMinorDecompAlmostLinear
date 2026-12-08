module

public import MinorDecomp.Lean.Superbranch
import GraphMinor.GM10.BranchWidth
import MinorDecomp.Wram.FastArithHook

/-!
# Well-linkedness, internal components, tangles, branchwidth, and Lemmas 3.5–3.6

This file formalizes Section 3.4 ("Graph-theoretical concepts") of Korhonen, *Linear-Time
Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*,
arXiv:2411.02658v1:

* Well-linkedness notions on `HGraph V E`: `IsWellLinked`, `IsDoublyWellLinked`, `IsKWellLinked`,
  `IsMixedKWellLinked`, `IsKBetterLinked`, `IsTriWellLinked`, and `IsDoublyTriWellLinked`.
* Internal connectedness (`IsInternallyConnected`), internal components (`IsInternalComponent`),
  and semi-internally connected sets (`IsSemiInternallyConnected`), including
  `IsInternalComponent.bd_subset`.
* Tangles (`IsTangle`) with Korhonen's four axioms, truncations (`IsTangle.truncation`),
  edge tangles (`edgeTangle`), distinguishing separations (`Distinguishes`), and
  `k`-tangle-unbreakability (`IsTangleUnbreakable`).
* **Korhonen, Lemma 3.5** (`vertexCardTangle_isTangle`): a normal `(s, k)`-unbreakable hypergraph
  with `|V(G)| ≥ 3s` and `s ≥ k ≥ 1` has the vertex-cardinality-tangle of order `k`.
* Branchwidth (`SuperbranchDecomp.width`, `HGraph.branchWidth`) and **Korhonen, Lemma 3.6**
  (`HGraph.branchWidth_le_iff_no_tangle`), proved via a
  concise bridge to `GraphMinor.GM10` (`theorem_3_5_proof`,
  `exists_branchDecomposition_of_exactTreeLabelling_of_isEfficient`, and
  `isExactTreeLabelling_of_isBranchDecomposition`).
-/

@[expose] public section

namespace MinorDecomp

namespace HGraph

section WellLinked

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- `A ⊆ E(G)` is *well-linked* if for every bipartition `(B₁, B₂)` of `A`, either
`λ(B₁) ≥ λ(A)` or `λ(B₂) ≥ λ(A)` (Korhonen, Section 3.4). -/
def IsWellLinked (G : HGraph V E) (A : Finset E) : Prop :=
  ∀ B₁ B₂ : Finset E, B₁ ∪ B₂ = A → Disjoint B₁ B₂ → G.lam A ≤ G.lam B₁ ∨ G.lam A ≤ G.lam B₂

/-- `(A, Ā)` is *doubly well-linked* if both `A` and `Ā` are well-linked (Korhonen,
Section 3.4). -/
def IsDoublyWellLinked (G : HGraph V E) (A : Finset E) : Prop :=
  G.IsWellLinked A ∧ G.IsWellLinked (G.compl A)

/-- `A ⊆ E(G)` is *`k`-well-linked* if for every bipartition `(B₁, B₂)` of `A`, either
`λ(B₁) ≥ λ(A)`, `λ(B₂) ≥ λ(A)`, or both `λ(B₁) ≥ k` and `λ(B₂) ≥ k` (Korhonen, Section 3.4). -/
def IsKWellLinked (G : HGraph V E) (k : ℕ) (A : Finset E) : Prop :=
  ∀ B₁ B₂ : Finset E, B₁ ∪ B₂ = A → Disjoint B₁ B₂ →
    G.lam A ≤ G.lam B₁ ∨ G.lam A ≤ G.lam B₂ ∨ (k ≤ G.lam B₁ ∧ k ≤ G.lam B₂)

/-- `(A, Ā)` is *mixed-`k`-well-linked* if one of `A, Ā` is well-linked and the other is
`k`-well-linked (Korhonen, Section 3.4). -/
def IsMixedKWellLinked (G : HGraph V E) (k : ℕ) (A : Finset E) : Prop :=
  (G.IsWellLinked A ∧ G.IsKWellLinked k (G.compl A)) ∨
  (G.IsWellLinked (G.compl A) ∧ G.IsKWellLinked k A)

/-- `A ⊆ E(G)` is *`k`-better-linked* if either `A` is well-linked, or `A` is `k`-well-linked
and `Ā` is well-linked (Korhonen, Section 3.4). -/
def IsKBetterLinked (G : HGraph V E) (k : ℕ) (A : Finset E) : Prop :=
  G.IsWellLinked A ∨ (G.IsKWellLinked k A ∧ G.IsWellLinked (G.compl A))

/-- `A ⊆ E(G)` is *tri-well-linked* if for every tripartition `(B₁, B₂, B₃)` of `A`, at least one
part `Bᵢ` satisfies `λ(Bᵢ) ≥ λ(A)` (Korhonen, Section 3.4). -/
def IsTriWellLinked (G : HGraph V E) (A : Finset E) : Prop :=
  ∀ B₁ B₂ B₃ : Finset E, B₁ ∪ B₂ ∪ B₃ = A →
    Disjoint B₁ B₂ → Disjoint B₁ B₃ → Disjoint B₂ B₃ →
    G.lam A ≤ G.lam B₁ ∨ G.lam A ≤ G.lam B₂ ∨ G.lam A ≤ G.lam B₃

/-- `(A, Ā)` is *doubly tri-well-linked* if both `A` and `Ā` are tri-well-linked (Korhonen,
Section 3.4). -/
def IsDoublyTriWellLinked (G : HGraph V E) (A : Finset E) : Prop :=
  G.IsTriWellLinked A ∧ G.IsTriWellLinked (G.compl A)

lemma IsWellLinked.isKWellLinked {G : HGraph V E} {A : Finset E} (h : G.IsWellLinked A) (k : ℕ) :
    G.IsKWellLinked k A :=
  fun B₁ B₂ hu hd => (h B₁ B₂ hu hd).imp_right Or.inl

lemma IsKWellLinked.isWellLinked_of_lam_le {G : HGraph V E} {k : ℕ} {A : Finset E}
    (h : G.IsKWellLinked k A) (hle : G.lam A ≤ k) : G.IsWellLinked A := by
  intro B₁ B₂ hu hd
  rcases h B₁ B₂ hu hd with h1 | h2 | ⟨h1, _⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · exact Or.inl (hle.trans h1)

lemma IsWellLinked.isKBetterLinked {G : HGraph V E} {A : Finset E} (h : G.IsWellLinked A)
    (k : ℕ) : G.IsKBetterLinked k A :=
  Or.inl h

lemma IsMixedKWellLinked.symm {G : HGraph V E} {k : ℕ} {A : Finset E} (hA : A ⊆ G.edges)
    (h : G.IsMixedKWellLinked k A) : G.IsMixedKWellLinked k (G.compl A) := by
  rw [IsMixedKWellLinked, G.compl_compl hA]
  exact Or.symm h

lemma IsMixedKWellLinked.isKBetterLinked_left {G : HGraph V E} {k : ℕ} {A : Finset E}
    (h : G.IsMixedKWellLinked k A) : G.IsKBetterLinked k A := by
  rcases h with ⟨hw, _⟩ | ⟨hw, hk⟩
  · exact Or.inl hw
  · exact Or.inr ⟨hk, hw⟩

lemma IsTriWellLinked.isWellLinked {G : HGraph V E} {A : Finset E} (h : G.IsTriWellLinked A) :
    G.IsWellLinked A := by
  intro B₁ B₂ hu hd
  have h3 := h B₁ B₂ ∅ (by simpa using hu) hd (Finset.disjoint_empty_right _)
    (Finset.disjoint_empty_right _)
  rcases h3 with h1 | h2 | h0
  · exact Or.inl h1
  · exact Or.inr h2
  · rw [G.lam_empty] at h0; left; omega

lemma IsDoublyTriWellLinked.symm {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges)
    (h : G.IsDoublyTriWellLinked A) : G.IsDoublyTriWellLinked (G.compl A) := by
  rw [IsDoublyTriWellLinked, G.compl_compl hA]
  exact ⟨h.2, h.1⟩

/-! ## Internal connectedness and internal components (Korhonen, Section 3.4) -/

/-- A non-empty set `A ⊆ E(G)` is *internally connected* if it has no bipartition `(B₁, B₂)` into
two non-empty sets with `bd(B₁) ⊆ bd(A)` and `bd(B₂) ⊆ bd(A)` (Korhonen, Section 3.4). -/
def IsInternallyConnected (G : HGraph V E) (A : Finset E) : Prop :=
  A.Nonempty ∧ ∀ B₁ B₂ : Finset E, B₁ ∪ B₂ = A → Disjoint B₁ B₂ →
    B₁.Nonempty → B₂.Nonempty → ¬ (G.bd B₁ ⊆ G.bd A ∧ G.bd B₂ ⊆ G.bd A)

/-- An *internal component* of `A` is an inclusion-wise maximal internally connected subset
`C ⊆ A` (Korhonen, Section 3.4). -/
def IsInternalComponent (G : HGraph V E) (A C : Finset E) : Prop :=
  C ⊆ A ∧ G.IsInternallyConnected C ∧ ∀ C' ⊆ A, C ⊆ C' → G.IsInternallyConnected C' → C' = C

/-- `A ⊆ E(G)` is *semi-internally connected* if every internal component `C` of `A` satisfies
`bd(C) = bd(A)` (Korhonen, Section 3.4). -/
def IsSemiInternallyConnected (G : HGraph V E) (A : Finset E) : Prop :=
  ∀ C : Finset E, G.IsInternalComponent A C → G.bd C = G.bd A

lemma isInternallyConnected_singleton (G : HGraph V E) (e : E) :
    G.IsInternallyConnected {e} := by
  refine ⟨Finset.singleton_nonempty e, fun B₁ B₂ hu hd h1 h2 _ => ?_⟩
  obtain ⟨e₁, he₁⟩ := h1
  obtain ⟨e₂, he₂⟩ := h2
  have h1' : e₁ = e := Finset.mem_singleton.mp (hu ▸ Finset.mem_union_left _ he₁)
  have h2' : e₂ = e := Finset.mem_singleton.mp (hu ▸ Finset.mem_union_right _ he₂)
  exact Finset.disjoint_left.mp hd (h1' ▸ he₁) (h2' ▸ he₂)

/-- If `C` is an internal component of `A ⊆ E(G)`, then `bd(C) ⊆ bd(A)` (Korhonen,
Section 3.4). -/
theorem IsInternalComponent.bd_subset {G : HGraph V E} {A C : Finset E} (hA : A ⊆ G.edges)
    (hC : G.IsInternalComponent A C) : G.bd C ⊆ G.bd A := by
  classical
  -- Consider the relation on `A` joining two hyperedges that share a vertex in `V(A) \ bd(A)`.
  let adjInt : SimpleGraph E :=
    { Adj := fun e₁ e₂ => e₁ ≠ e₂ ∧ e₁ ∈ A ∧ e₂ ∈ A ∧
        ∃ v ∈ G.edgeVerts A \ G.bd A, v ∈ G.inc e₁ ∧ v ∈ G.inc e₂
      symm := ⟨fun _ _ ⟨hne, h1, h2, v, hv, hv1, hv2⟩ => ⟨hne.symm, h2, h1, v, hv, hv2, hv1⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  -- Let `D ⊆ A` be all hyperedges in `A` reachable from `C` via `adjInt`.
  let D : Finset E := A.filter (fun e => ∃ c ∈ C, adjInt.Reachable c e)
  have hCD : C ⊆ D := fun c hc =>
    Finset.mem_filter.mpr ⟨hC.1 hc, c, hc, SimpleGraph.Reachable.refl c⟩
  have hDA : D ⊆ A := Finset.filter_subset _ _
  have hbdD : G.bd D ⊆ G.bd A := by
    intro v hv
    obtain ⟨⟨e₁, he₁D, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notD, hv₂⟩⟩ := mem_bd.mp hv
    have he₁A : e₁ ∈ A := hDA he₁D
    by_contra hvnot
    have hvInt : v ∈ G.edgeVerts A \ G.bd A :=
      Finset.mem_sdiff.mpr ⟨mem_edgeVerts.mpr ⟨e₁, he₁A, hv₁⟩, hvnot⟩
    have he₂A : e₂ ∈ A := by
      by_contra he₂notA
      exact hvnot (mem_bd.mpr ⟨⟨e₁, he₁A, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notA, hv₂⟩⟩)
    have hne : e₁ ≠ e₂ := fun h => he₂notD (h ▸ he₁D)
    obtain ⟨c, hcC, hreach⟩ := (Finset.mem_filter.mp he₁D).2
    have hstep : adjInt.Adj e₁ e₂ := ⟨hne, he₁A, he₂A, v, hvInt, hv₁, hv₂⟩
    exact he₂notD (Finset.mem_filter.mpr ⟨he₂A, c, hcC, hreach.trans hstep.reachable⟩)
  have hD_ic : G.IsInternallyConnected D := by
    refine ⟨hC.2.1.1.mono hCD, fun B₁ B₂ hu hd h1 h2 ⟨hb1, hb2⟩ => ?_⟩
    -- First show `C` cannot meet both `B₁` and `B₂`.
    have hC_one : C ⊆ B₁ ∨ C ⊆ B₂ := by
      by_contra hsplit
      rw [not_or, Finset.not_subset, Finset.not_subset] at hsplit
      obtain ⟨⟨c₁, hc₁C, hc₁not1⟩, ⟨c₂, hc₂C, hc₂not2⟩⟩ := hsplit
      have hCB1_ne : (C ∩ B₁).Nonempty := by
        have hc₂B : c₂ ∈ B₁ ∪ B₂ := hu.symm ▸ hCD hc₂C
        exact ⟨c₂, Finset.mem_inter.mpr ⟨hc₂C, (Finset.mem_union.mp hc₂B).resolve_right hc₂not2⟩⟩
      have hCB2_ne : (C ∩ B₂).Nonempty := by
        have hc₁B : c₁ ∈ B₁ ∪ B₂ := hu.symm ▸ hCD hc₁C
        exact ⟨c₁, Finset.mem_inter.mpr ⟨hc₁C, (Finset.mem_union.mp hc₁B).resolve_left hc₁not1⟩⟩
      have hbd_sub : ∀ B : Finset E, B ⊆ D → G.bd B ⊆ G.bd D → G.bd (C ∩ B) ⊆ G.bd C := by
        intro B hBD hbdB v hv
        obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
        rw [Finset.mem_inter] at he₁
        by_cases he₂C : e₂ ∈ C
        · have he₂notB : e₂ ∉ B := fun h => he₂not (Finset.mem_inter.mpr ⟨he₂C, h⟩)
          have hvB : v ∈ G.bd B := mem_bd.mpr ⟨⟨e₁, he₁.2, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notB, hv₂⟩⟩
          have hvA : v ∈ G.bd A := hbdD (hbdB hvB)
          obtain ⟨_, ⟨e₃, he₃G, he₃notA, hv₃⟩⟩ := mem_bd.mp hvA
          exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩,
            ⟨e₃, he₃G, fun h => he₃notA (hC.1 h), hv₃⟩⟩
        · exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂C, hv₂⟩⟩
      have hB1D : B₁ ⊆ D := hu ▸ Finset.subset_union_left
      have hB2D : B₂ ⊆ D := hu ▸ Finset.subset_union_right
      exact hC.2.1.2 (C ∩ B₁) (C ∩ B₂)
        (by rw [← Finset.inter_union_distrib_left, hu, Finset.inter_eq_left.mpr hCD])
        (hd.mono Finset.inter_subset_right Finset.inter_subset_right)
        hCB1_ne hCB2_ne ⟨hbd_sub B₁ hB1D hb1, hbd_sub B₂ hB2D hb2⟩
    -- WLOG `C ⊆ B₁`, pick `e ∈ B₂` and trace a path from `C` to `e` in `adjInt`.
    have hstep_contra : ∀ X Y : Finset E, X ∪ Y = D → Disjoint X Y →
        C ⊆ X → Y.Nonempty → G.bd X ⊆ G.bd D → False := by
      intro X Y hXY hdXY hCX ⟨e, heY⟩ hbdX
      have heD : e ∈ D := hXY ▸ Finset.mem_union_right _ heY
      obtain ⟨c, hcC, ⟨w⟩⟩ := (Finset.mem_filter.mp heD).2
      have hcross : ∀ {a b : E} (p : adjInt.Walk a b), a ∈ X → b ∈ Y → False := by
        intro a b p
        induction p with
        | nil => intro ha hb; exact Finset.disjoint_left.mp hdXY ha hb
        | @cons a' b' c' hab' q ih =>
          intro ha' hc'
          by_cases hb'X : b' ∈ X
          · exact ih hb'X hc'
          · obtain ⟨_, ha'A, hb'A, v, hvInt, hva', hvb'⟩ := hab'
            have hvX : v ∈ G.bd X :=
              mem_bd.mpr ⟨⟨a', ha', hA ha'A, hva'⟩, ⟨b', hA hb'A, hb'X, hvb'⟩⟩
            exact (Finset.mem_sdiff.mp hvInt).2 (hbdD (hbdX hvX))
      exact hcross w (hCX hcC) heY
    rcases hC_one with hC1 | hC2
    · exact hstep_contra B₁ B₂ hu hd hC1 h2 hb1
    · exact hstep_contra B₂ B₁ (by rw [Finset.union_comm, hu]) hd.symm hC2 h1 hb2
  have hDC : D = C := hC.2.2 D hDA hCD hD_ic
  rwa [← hDC]

/-! ## Tangles (Korhonen, Section 3.4) -/

/-- A *tangle* of order `k` of a hypergraph `G` (Korhonen, Section 3.4): a family `𝒯` of subsets
of `E(G)` satisfying the four tangle axioms:
1. `λ(A) < k` for all `A ∈ 𝒯`;
2. if `A ⊆ E(G)` and `λ(A) < k`, then `A ∈ 𝒯` or `Ā ∈ 𝒯`;
3. if `A, B, C ∈ 𝒯`, then `A ∪ B ∪ C ≠ E(G)`;
4. for all `e ∈ E(G)`, `E(G) \ {e} ∉ 𝒯`. -/
structure IsTangle (G : HGraph V E) (k : ℕ) (𝒯 : Set (Finset E)) : Prop where
  /-- Every member of `𝒯` is a subset of `E(G)`. -/
  subset_edges : ∀ ⦃A : Finset E⦄, A ∈ 𝒯 → A ⊆ G.edges
  /-- Axiom 1: `λ(A) < k` for all `A ∈ 𝒯`. -/
  order_lt : ∀ ⦃A : Finset E⦄, A ∈ 𝒯 → G.lam A < k
  /-- Axiom 2: every separation of order `< k` is oriented by `𝒯`. -/
  orient : ∀ ⦃A : Finset E⦄, A ⊆ G.edges → G.lam A < k → A ∈ 𝒯 ∨ G.compl A ∈ 𝒯
  /-- Axiom 3: no three members of `𝒯` cover `E(G)`. -/
  no_cover : ∀ ⦃A B C : Finset E⦄, A ∈ 𝒯 → B ∈ 𝒯 → C ∈ 𝒯 → A ∪ B ∪ C ≠ G.edges
  /-- Axiom 4: `E(G) \ {e} ∉ 𝒯` for every `e ∈ E(G)`. -/
  no_cosingleton : ∀ ⦃e : E⦄, e ∈ G.edges → G.compl {e} ∉ 𝒯

lemma IsTangle.singleton_mem {G : HGraph V E} {k : ℕ} {𝒯 : Set (Finset E)}
    (h𝒯 : G.IsTangle k 𝒯) {e : E} (he : e ∈ G.edges) (hlam : G.lam {e} < k) :
    {e} ∈ 𝒯 :=
  (h𝒯.orient (Finset.singleton_subset_iff.mpr he) hlam).resolve_right (h𝒯.no_cosingleton he)

lemma IsTangle.edges_notMem {G : HGraph V E} {k : ℕ} {𝒯 : Set (Finset E)}
    (h𝒯 : G.IsTangle k 𝒯) : G.edges ∉ 𝒯 := fun h =>
  h𝒯.no_cover h h h (by simp)

lemma IsTangle.empty_mem {G : HGraph V E} {k : ℕ} {𝒯 : Set (Finset E)}
    (h𝒯 : G.IsTangle k 𝒯) (hk : 1 ≤ k) : ∅ ∈ 𝒯 := by
  have h := h𝒯.orient (Finset.empty_subset G.edges) (by rw [G.lam_empty]; omega)
  rw [G.compl_empty] at h
  exact h.resolve_right h𝒯.edges_notMem

/-- A hypergraph with `|E(G)| ≤ 1` has no tangle of positive order (Korhonen, Section 3.4). -/
lemma IsTangle.two_le_card_edges {G : HGraph V E} {k : ℕ} {𝒯 : Set (Finset E)}
    (h𝒯 : G.IsTangle k 𝒯) (hk : 1 ≤ k) : 2 ≤ G.edges.card := by
  by_contra hlt
  push Not at hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : G.edges.card ≤ 1) with h0 | h1
  · have hemp : G.edges = ∅ := Finset.card_eq_zero.mp h0
    have h0mem : ∅ ∈ 𝒯 := h𝒯.empty_mem hk
    exact h𝒯.no_cover h0mem h0mem h0mem (by simp [hemp])
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    have heG : e ∈ G.edges := by rw [he]; exact Finset.mem_singleton_self e
    have hcomp : G.compl {e} = ∅ := by rw [compl, he, Finset.sdiff_self]
    exact h𝒯.no_cosingleton heG (hcomp ▸ h𝒯.empty_mem hk)

/-- Subsets of tangle members with order `< k` are also in the tangle. -/
lemma IsTangle.subset_mem {G : HGraph V E} {k : ℕ} {𝒯 : Set (Finset E)}
    (h𝒯 : G.IsTangle k 𝒯) {A B : Finset E} (hB : B ∈ 𝒯) (hAB : A ⊆ B)
    (hlam : G.lam A < k) : A ∈ 𝒯 := by
  have hA_sub : A ⊆ G.edges := hAB.trans (h𝒯.subset_edges hB)
  rcases h𝒯.orient hA_sub hlam with hA | hcA
  · exact hA
  · exfalso
    have hcov : B ∪ G.compl A ∪ G.compl A = G.edges := by
      rw [Finset.union_assoc, Finset.union_idempotent]
      apply Finset.Subset.antisymm (Finset.union_subset (h𝒯.subset_edges hB) (G.compl_subset _))
      intro e he
      by_cases heA : e ∈ A
      · exact Finset.mem_union_left _ (hAB heA)
      · exact Finset.mem_union_right _ (mem_compl.mpr ⟨he, heA⟩)
    exact h𝒯.no_cover hB hcA hcA hcov

/-- Truncation of a tangle `𝒯` of order `k` to order `k' ≤ k` (Korhonen, Section 3.4). -/
def truncation (G : HGraph V E) (𝒯 : Set (Finset E)) (k' : ℕ) : Set (Finset E) :=
  {A ∈ 𝒯 | G.lam A < k'}

lemma IsTangle.truncation_isTangle {G : HGraph V E} {k k' : ℕ} {𝒯 : Set (Finset E)}
    (h𝒯 : G.IsTangle k 𝒯) (hk : k' ≤ k) : G.IsTangle k' (G.truncation 𝒯 k') where
  subset_edges _ h := h𝒯.subset_edges h.1
  order_lt _ h := h.2
  orient A hA hlam := by
    rcases h𝒯.orient hA (lt_of_lt_of_le hlam hk) with h1 | h2
    · exact Or.inl ⟨h1, hlam⟩
    · exact Or.inr ⟨h2, by rwa [G.lam_compl]⟩
  no_cover _ _ _ h1 h2 h3 := h𝒯.no_cover h1.1 h2.1 h3.1
  no_cosingleton _ he h := h𝒯.no_cosingleton he h.1

/-- The *`e`-tangle* of `G` of order `λ({e})` (Korhonen, Section 3.4):
`{A ⊆ E(G) : e ∉ A and λ(A) < λ({e})}`. -/
def edgeTangle (G : HGraph V E) (e : E) : Set (Finset E) :=
  {A | A ⊆ G.edges ∧ e ∉ A ∧ G.lam A < G.lam {e}}

lemma edgeTangle_isTangle (G : HGraph V E) {e : E} (he : e ∈ G.edges) :
    G.IsTangle (G.lam {e}) (G.edgeTangle e) where
  subset_edges _ h := h.1
  order_lt _ h := h.2.2
  orient A hA hlam := by
    by_cases heA : e ∈ A
    · right
      exact ⟨G.compl_subset A, fun hc => (mem_compl.mp hc).2 heA, by rwa [G.lam_compl]⟩
    · left
      exact ⟨hA, heA, hlam⟩
  no_cover A B C hA hB hC hcov := by
    have : e ∈ A ∪ B ∪ C := hcov ▸ he
    simp only [Finset.mem_union] at this
    rcases this with (h | h) | h
    · exact hA.2.1 h
    · exact hB.2.1 h
    · exact hC.2.1 h
  no_cosingleton e' he' h := by
    by_cases heq : e' = e
    · subst heq
      have hlam := h.2.2
      rw [G.lam_compl] at hlam
      exact Nat.lt_irrefl _ hlam
    · exact h.2.1 (mem_compl.mpr ⟨he, fun hm => heq (Finset.mem_singleton.mp hm).symm⟩)

/-- A separation `(A, Ā)` *distinguishes* tangle `𝒯₁` (of order `k₁`) from `𝒯₂` (of order `k₂`)
when `A ∈ 𝒯₁` and `Ā ∈ 𝒯₂` (Korhonen, Section 3.4). -/
def Distinguishes (G : HGraph V E) (A : Finset E) (k₁ k₂ : ℕ)
    (𝒯₁ 𝒯₂ : Set (Finset E)) : Prop :=
  A ⊆ G.edges ∧ G.IsTangle k₁ 𝒯₁ ∧ G.IsTangle k₂ 𝒯₂ ∧ A ∈ 𝒯₁ ∧ G.compl A ∈ 𝒯₂

lemma Distinguishes.symm {G : HGraph V E} {A : Finset E} {k₁ k₂ : ℕ}
    {𝒯₁ 𝒯₂ : Set (Finset E)} (h : G.Distinguishes A k₁ k₂ 𝒯₁ 𝒯₂) :
    G.Distinguishes (G.compl A) k₂ k₁ 𝒯₂ 𝒯₁ :=
  ⟨G.compl_subset A, h.2.2.1, h.2.1, h.2.2.2.2, by rw [G.compl_compl h.1]; exact h.2.2.2.1⟩

/-- `G` is *`k`-tangle-unbreakable* if no separation of order `< k` distinguishes two tangles
(Korhonen, Section 3.4). -/
def IsTangleUnbreakable (G : HGraph V E) (k : ℕ) : Prop :=
  ∀ A k₁ k₂ 𝒯₁ 𝒯₂, G.Distinguishes A k₁ k₂ 𝒯₁ 𝒯₂ → k ≤ G.lam A

/-! ## Korhonen, Lemma 3.5: Vertex-cardinality tangle -/

/-- The vertex-cardinality-tangle of order `k` (Korhonen, Lemma 3.5):
`{A ⊆ E(G) : |V(A)| ≤ |V(Ā)| and λ(A) < k}`. -/
def vertexCardTangle (G : HGraph V E) (k : ℕ) : Set (Finset E) :=
  {A | A ⊆ G.edges ∧ (G.edgeVerts A).card ≤ (G.edgeVerts (G.compl A)).card ∧ G.lam A < k}

/-- **Korhonen, Lemma 3.5 (`lem:vertexcardtangle`):**
> Let `G` be a normal hypergraph, and `s ≥ k ≥ 1` integers so that `G` is `(s, k)`-unbreakable
> and has `|V(G)| ≥ 3s`. Then, the family `𝒯 = {A ⊆ E(G) : |V(A)| ≤ |V(Ā)| and λ(A) < k}` is a
> tangle of order `k` of `G`. -/
theorem vertexCardTangle_isTangle {G : HGraph V E} (hnorm : G.IsNormal) {s k : ℕ}
    (_hk : 1 ≤ k) (hks : k ≤ s) (hunbr : G.IsUnbreakable s k) (hV : 3 * s ≤ G.verts.card) :
    G.IsTangle k (G.vertexCardTangle k) where
  subset_edges _ h := h.1
  order_lt _ h := h.2.2
  orient A hA hlam := by
    by_cases hle : (G.edgeVerts A).card ≤ (G.edgeVerts (G.compl A)).card
    · exact Or.inl ⟨hA, hle, hlam⟩
    · right
      refine ⟨G.compl_subset A, ?_, by rwa [G.lam_compl]⟩
      rw [G.compl_compl hA]; omega
  no_cover B₁ B₂ B₃ h1 h2 h3 hcov := by
    have hlt : ∀ B, B ∈ G.vertexCardTangle k → (G.edgeVerts B).card < s := by
      intro B hB
      have h1' : G.edgeVerts B ∩ G.verts = G.edgeVerts B :=
        Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts hB.1)
      have h2' : G.edgeVerts (G.compl B) ∩ G.verts = G.edgeVerts (G.compl B) :=
        Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts (G.compl_subset B))
      rcases hunbr B hB.1 hB.2.2 with hs1 | hs2
      · rwa [h1'] at hs1
      · rw [h2'] at hs2; have := hB.2.1; omega
    have hb1 := hlt B₁ h1
    have hb2 := hlt B₂ h2
    have hb3 := hlt B₃ h3
    have hVeq : G.verts = G.edgeVerts B₁ ∪ G.edgeVerts B₂ ∪ G.edgeVerts B₃ := by
      rw [verts, ← hcov, G.edgeVerts_union, G.edgeVerts_union]
    have hcard : G.verts.card ≤
        (G.edgeVerts B₁).card + (G.edgeVerts B₂).card + (G.edgeVerts B₃).card := by
      rw [hVeq]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  no_cosingleton e he h := by
    have hcomplV : G.edgeVerts (G.compl {e}) = G.verts := hnorm.edgeVerts_compl_singleton e
    have hsingV : G.edgeVerts (G.compl (G.compl {e})) = G.inc e := by
      rw [G.compl_compl (Finset.singleton_subset_iff.mpr he), G.edgeVerts_singleton]
    have hle : G.verts.card ≤ (G.inc e).card := by
      have := h.2.1
      rwa [hcomplV, hsingV] at this
    have hlam : G.lam (G.compl {e}) = (G.inc e).card := by
      rw [G.lam_compl, hnorm.lam_singleton he]
    have hlt := h.2.2
    omega

end WellLinked

end HGraph

/-! ## Branchwidth and Korhonen, Lemma 3.6 (via `GraphMinor.GM10`) -/

/-- The *width* of a superbranch decomposition `𝒯` of `G` (Korhonen, Section 3.4):
`adhsize(𝒯)` when `|E(G)| ≥ 2`, and `0` when `|E(G)| ≤ 1`. -/
noncomputable def SuperbranchDecomp.width {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} (𝒯 : SuperbranchDecomp G) : ℕ :=
  if G.edges.card ≤ 1 then 0 else 𝒯.adhSize

namespace HGraph

section BranchWidth

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- The *branchwidth* `bw(G)` of a hypergraph `G` (Korhonen, Section 3.4): the minimum width of a
cubic superbranch decomposition (branch decomposition) of `G`. -/
noncomputable def branchWidth (G : HGraph V E) : ℕ :=
  sInf {w : ℕ | ∃ 𝒯 : SuperbranchDecomp G, 𝒯.IsCubic ∧ 𝒯.width = w}

/-- Trivial cubic branch decomposition when `|E(G)| = 0`. -/
private def emptyBranchDecomp {G : HGraph V E} (h0 : G.edges = ∅) : SuperbranchDecomp G where
  ι := Empty
  tree := ⊥
  isTree_of_nonempty h := (IsEmpty.false h.some).elim
  supercubic t := t.elim
  lmap :=
    { toFun := fun t => t.1.elim
      invFun := fun ⟨x, hx⟩ => False.elim (Finset.notMem_empty x (h0 ▸ hx))
      left_inv := fun t => t.1.elim
      right_inv := fun ⟨x, hx⟩ => False.elim (Finset.notMem_empty x (h0 ▸ hx)) }

/-- Trivial cubic branch decomposition when `|E(G)| = 1`. -/
private def singletonBranchDecomp {G : HGraph V E} {e : E} (h1 : G.edges = {e}) :
    SuperbranchDecomp G where
  ι := Unit
  tree := ⊥
  isTree_of_nonempty _ := by
    refine ⟨⟨fun a b => by cases a; cases b; exact SimpleGraph.Reachable.refl ()⟩, ?_⟩
    intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons h _ => exact h
  supercubic _ := Or.inl (by simp)
  lmap :=
    { toFun := fun _ => ⟨e, by rw [h1]; exact Finset.mem_singleton_self e⟩
      invFun := fun _ => ⟨(), by simp⟩
      left_inv := fun ⟨u, _⟩ => by cases u; rfl
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        rw [h1, Finset.mem_singleton] at hx
        exact hx.symm }

/-- Convert `G : HGraph V E` to `GraphMinor.Hypergraph V E` for bridging to `GraphMinor.GM10`. -/
private def toGMHypergraph (G : HGraph V E) : GraphMinor.Hypergraph V E where
  vertexSet := (G.verts : Set V)
  edgeSet := (G.edges : Set E)
  Inc e v := e ∈ G.edges ∧ v ∈ G.inc e
  vertex_mem_of_inc e _ h := HGraph.mem_verts.mpr ⟨e, h.1, h.2⟩
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := G.verts.finite_toSet
  edgeSet_finite := G.edges.finite_toSet

private lemma branchEdgeBoundary_toGM (G : HGraph V E) (A : Finset E) :
    GraphMinor.GM10.branchEdgeBoundary G.toGMHypergraph (A : Set E) = (G.bd A : Set V) := by
  ext v
  simp only [GraphMinor.GM10.branchEdgeBoundary, toGMHypergraph,
    Finset.mem_coe, Set.mem_sdiff, mem_bd]
  constructor
  · rintro ⟨_, ⟨e₁, he₁A, he₁G, hv₁⟩, ⟨e₂, ⟨he₂G, he₂notA⟩, _, hv₂⟩⟩
    exact ⟨⟨e₁, he₁A, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notA, hv₂⟩⟩
  · rintro ⟨⟨e₁, he₁A, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notA, hv₂⟩⟩
    exact ⟨mem_verts.mpr ⟨e₁, he₁G, hv₁⟩,
      ⟨e₁, he₁A, he₁G, hv₁⟩, ⟨e₂, ⟨he₂G, he₂notA⟩, he₂G, hv₂⟩⟩

private lemma edgeConnFunc_toGM (G : HGraph V E) (k : ℕ) (A : Finset E) :
    GraphMinor.GM10.edgeConnFunc G.toGMHypergraph k (A : Set E) = (G.lam A : ℤ) - k := by
  simp only [GraphMinor.GM10.edgeConnFunc, GraphMinor.GM10.kappa0, branchEdgeBoundary_toGM,
    Set.ncard_coe_finset, lam]

/-- In a tree `T` with edge `u ~ w`, the `u`-component of `T \ s(u, w)` (`GM10.treeComponent`)
equals `treeBranch T w u`. -/
private lemma treeComponent_eq_treeBranch {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree)
    {u w : ι} (hadj : T.Adj u w) (x : ι) :
    x ∈ GraphMinor.GM10.treeComponent T u s(u, w) ↔ x ∈ treeBranch T w u := by
  classical
  change (T.deleteEdges {s(u, w)}).Reachable u x ↔ x ∈ treeBranch T w u
  constructor
  · rintro ⟨p⟩
    have step : ∀ {x y : ι}, (T.deleteEdges {s(u, w)}).Adj x y →
        x ∈ treeBranch T w u → y ∈ treeBranch T w u := by
      intro x y hxy hx
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
      by_contra hy
      have ⟨hxu, hyw⟩ := treeBranch_adj_eq hT hadj.symm hx hy hxy.1
      subst hxu; subst hyw
      exact hxy.2 rfl
    have hwalk : ∀ {a' b' : ι} (r : (T.deleteEdges {s(u, w)}).Walk a' b'),
        a' ∈ treeBranch T w u → b' ∈ treeBranch T w u := by
      intro a' b' r
      induction r with
      | nil => exact id
      | @cons x y z hxy' r' ihr => intro hx; exact ihr (step hxy' hx)
    exact hwalk p (adj_mem_treeBranch hT hadj.symm)
  · intro hx
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path u x
    have hw_not : w ∉ p.support := by
      intro hw
      have hx_uw : x ∈ treeBranch T u w :=
        (mem_treeBranch_iff_mem_path_support hT hadj hp).mpr hw
      exact notMem_treeBranch_symm hx_uw hx
    have hwalk : ∀ {a b : ι} (q : T.Walk a b), w ∉ q.support →
        (T.deleteEdges {s(u, w)}).Reachable a b := by
      intro a b q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a' b' c' hab' r ih =>
        intro hnot
        have hstep : (T.deleteEdges {s(u, w)}).Adj a' b' := by
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          refine ⟨hab', fun heq => ?_⟩
          have hw_mem : w ∈ s(a', b') := by rw [heq]; simp
          rcases Sym2.mem_iff.mp hw_mem with rfl | rfl
          · exact hnot (by simp)
          · exact hnot (by simp)
        exact hstep.reachable.trans (ih fun h => hnot (List.mem_cons_of_mem a' h))
    exact hwalk p hw_not

/-- **Core duality step (for `|E(G)| ≥ 2`):** `G` has a cubic branch decomposition of width `≤ k`
iff `G` has no tangle of order `k + 1`. -/
private theorem exists_cubic_width_le_iff_not_exists_tangle {G : HGraph V E}
    (hcard : 2 ≤ G.edges.card) (k : ℕ) :
    (∃ 𝒯 : SuperbranchDecomp G, 𝒯.IsCubic ∧ 𝒯.width ≤ k) ↔
      ¬ ∃ 𝒯 : Set (Finset E), G.IsTangle (k + 1) 𝒯 := by
  classical
  -- Case 1: some hyperedge has `λ({e}) > k`.
  by_cases hbig : ∃ e ∈ G.edges, k < G.lam {e}
  · obtain ⟨e, he, hlam⟩ := hbig
    constructor
    · rintro ⟨𝒯, _, hwidth⟩
      have hnot1 : ¬ G.edges.card ≤ 1 := by omega
      rw [SuperbranchDecomp.width, ite_eq_right hnot1] at hwidth
      let ℓ := 𝒯.lmap.symm ⟨e, he⟩
      have hT := 𝒯.isTree_of_nonempty ⟨ℓ.1⟩
      -- Since `|E(G)| ≥ 2`, `𝒯.ι` has another leaf `ℓ' ≠ ℓ`, so `ℓ` has a neighbour `w`.
      obtain ⟨e', he', hne⟩ : ∃ e' ∈ G.edges, e' ≠ e := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < G.edges.card)
        by_cases hae : a = e
        · exact ⟨b, hb, hae ▸ hab.symm⟩
        · exact ⟨a, ha, hae⟩
      let ℓ' := 𝒯.lmap.symm ⟨e', he'⟩
      have hℓne : ℓ.1 ≠ ℓ'.1 := by
        intro h
        have hsub : ℓ = ℓ' := Subtype.ext h
        have := congrArg (fun x => (𝒯.lmap x).1) hsub
        simp [ℓ, ℓ'] at this
        exact hne this.symm
      obtain ⟨p, _, _⟩ := hT.existsUnique_path ℓ.1 ℓ'.1
      have hex_adj : ∃ w, 𝒯.tree.Adj ℓ.1 w := by
        have hstep : ∀ {a b : 𝒯.ι}, a ≠ b → 𝒯.tree.Walk a b → ∃ w, 𝒯.tree.Adj a w := by
          intro a b hab q
          cases q with
          | nil => exact (hab rfl).elim
          | @cons _ w _ haw _ => exact ⟨w, haw⟩
        exact hstep hℓne p
      obtain ⟨w, hℓw⟩ := hex_adj
      have hadh_eq : 𝒯.adh ℓ.1 w = G.bd {e} := by
        rw [SuperbranchDecomp.adh, 𝒯.edgeSide_leaf ℓ.2 hℓw]
        have heq : 𝒯.leafVal ℓ.1 ℓ.2 = e := by
          change (𝒯.lmap (𝒯.lmap.symm ⟨e, he⟩)).1 = e; simp
        rw [heq]
      have hle := 𝒯.card_adh_le_adhSize hℓw
      rw [hadh_eq] at hle
      rw [lam] at hlam
      omega
    · intro hnot
      exfalso
      exact hnot ⟨G.truncation (G.edgeTangle e) (k + 1),
        (G.edgeTangle_isTangle he).truncation_isTangle (by omega)⟩
  -- Case 2: every hyperedge has `λ({e}) ≤ k`. Bridge directly to `GraphMinor.GM10`.
  push Not at hbig
  let GM := G.toGMHypergraph
  have h𝒜 : ∀ A ∈ GraphMinor.GM10.singletonEdges GM,
      GraphMinor.GM10.IsEfficient GM.edgeSet (GraphMinor.GM10.edgeConnFunc GM k) A := by
    rintro _ ⟨e, he, rfl⟩
    have heG : e ∈ G.edges := he
    refine ⟨Set.singleton_subset_iff.mpr he, ?_⟩
    have h1 := G.edgeConnFunc_toGM k {e}
    rw [Finset.coe_singleton] at h1
    rw [h1]
    have := hbig e heG
    omega
  -- Equivalence 1: Korhonen tangles of order `k + 1` ↔ GM10 biases extending `singletonEdges GM`.
  have hbias_iff : (∃ 𝒯 : Set (Finset E), G.IsTangle (k + 1) 𝒯) ↔
      ∃ ℬ : Set (Set E), GraphMinor.GM10.BiasExtends GM.edgeSet
        (GraphMinor.GM10.edgeConnFunc GM k) (GraphMinor.GM10.singletonEdges GM) ℬ := by
    constructor
    · rintro ⟨𝒯, h𝒯⟩
      refine ⟨{X : Set E | ∃ A : Finset E, A ∈ 𝒯 ∧ (A : Set E) = X}, ⟨?_, ?_, ?_⟩, ?_⟩
      · rintro X ⟨A, hA, rfl⟩
        refine ⟨Finset.coe_subset.mpr (h𝒯.subset_edges hA), ?_⟩
        rw [G.edgeConnFunc_toGM]
        have := h𝒯.order_lt hA; omega
      · intro X ⟨hXsub, hXle⟩
        have hXfin : X.Finite := G.edges.finite_toSet.subset hXsub
        let A : Finset E := hXfin.toFinset
        have hAcoe : (A : Set E) = X := Set.Finite.coe_toFinset hXfin
        have hAsub : A ⊆ G.edges := Finset.coe_subset.mp (hAcoe.symm ▸ hXsub)
        have hlam : G.lam A < k + 1 := by
          rw [← hAcoe, G.edgeConnFunc_toGM] at hXle; omega
        rcases h𝒯.orient hAsub hlam with h1 | h2
        · exact Or.inl ⟨A, h1, hAcoe⟩
        · refine Or.inr ⟨G.compl A, h2, ?_⟩
          rw [compl, Finset.coe_sdiff, hAcoe]; rfl
      · rintro X Y Z ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩ ⟨C, hC, rfl⟩ hcov
        apply h𝒯.no_cover hA hB hC
        apply Finset.coe_injective
        simpa [GM, toGMHypergraph, Finset.coe_union, Set.union_assoc] using hcov
      · rintro _ ⟨e, he, rfl⟩
        have heG : e ∈ G.edges := he
        refine ⟨{e}, h𝒯.singleton_mem heG (by have := hbig e heG; omega), Finset.coe_singleton e⟩
    · rintro ⟨ℬ, hℬ, hsub⟩
      let 𝒯 : Set (Finset E) := {A | A ⊆ G.edges ∧ (A : Set E) ∈ ℬ}
      refine ⟨𝒯, ⟨fun _ h => h.1, ?_, ?_, ?_, ?_⟩⟩
      · intro A hA
        have heff := (hℬ.isEfficient hA.2).2
        rw [G.edgeConnFunc_toGM] at heff; omega
      · intro A hA hlam
        have heff : GraphMinor.GM10.IsEfficient GM.edgeSet
            (GraphMinor.GM10.edgeConnFunc GM k) (A : Set E) := by
          refine ⟨Finset.coe_subset.mpr hA, ?_⟩
          rw [G.edgeConnFunc_toGM]; omega
        rcases hℬ.mem_or_compl_mem heff with h1 | h2
        · exact Or.inl ⟨hA, h1⟩
        · refine Or.inr ⟨G.compl_subset A, ?_⟩
          rwa [compl, Finset.coe_sdiff]
      · intro A B C hA hB hC hcov
        apply hℬ.union_ne hA.2 hB.2 hC.2
        have := congrArg (fun S : Finset E => (S : Set E)) hcov
        simpa [GM, toGMHypergraph, Finset.coe_union, Set.union_assoc] using this
      · intro e he hc
        have hsing : ({e} : Set E) ∈ ℬ := hsub ⟨e, he, rfl⟩
        apply hℬ.union_ne hsing hc.2 hc.2
        ext x
        simp only [Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, mem_compl,
          Finset.mem_singleton]
        change (x = e ∨ (x ∈ G.edges ∧ x ≠ e)) ∨ (x ∈ G.edges ∧ x ≠ e) ↔ x ∈ G.edges
        have heG : e ∈ G.edges := he
        constructor
        · rintro ((rfl | ⟨hx, _⟩) | ⟨hx, _⟩) <;> assumption
        · intro hx; by_cases hxe : x = e <;> simp [hxe, hx]
  -- Equivalence 2: Cubic `SuperbranchDecomp G` of width `≤ k` ↔ GM10 branch decomposition of width `≤ k`.
  have hbd_iff : (∃ 𝒯 : SuperbranchDecomp G, 𝒯.IsCubic ∧ 𝒯.width ≤ k) ↔
      ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (τ : ι → E),
        GraphMinor.GM10.IsBranchDecomposition GM T τ ∧
        GraphMinor.GM10.branchDecompWidth GM T τ ≤ k := by
    constructor
    · rintro ⟨𝒯, hcubic, hwidth⟩
      have hnot1 : ¬ G.edges.card ≤ 1 := by omega
      rw [SuperbranchDecomp.width, ite_eq_right hnot1] at hwidth
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < G.edges.card)
      let ℓ₀ := 𝒯.lmap.symm ⟨e₀, he₀⟩
      have hT := 𝒯.isTree_of_nonempty ⟨ℓ₀.1⟩
      -- Every node of `T` has degree ≥ 1 because `T` is connected and has ≥ 2 leaves.
      have hdeg_pos : ∀ v : 𝒯.ι, 1 ≤ 𝒯.tree.degree v := by
        intro v
        obtain ⟨e₁, he₁, hne⟩ : ∃ e₁ ∈ G.edges, e₁ ≠ e₀ := by
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < G.edges.card)
          by_cases hae : a = e₀
          · exact ⟨b, hb, hae ▸ hab.symm⟩
          · exact ⟨a, ha, hae⟩
        let ℓ₁ := 𝒯.lmap.symm ⟨e₁, he₁⟩
        have hne_nodes : ℓ₀.1 ≠ ℓ₁.1 := by
          intro h
          have := congrArg (fun x => (𝒯.lmap x).1) (Subtype.ext h : ℓ₀ = ℓ₁)
          simp [ℓ₀, ℓ₁] at this; exact hne this.symm
        have hex_ne : ∃ u : 𝒯.ι, u ≠ v := by
          by_cases hv : v = ℓ₀.1
          · exact ⟨ℓ₁.1, hv ▸ hne_nodes.symm⟩
          · exact ⟨ℓ₀.1, Ne.symm hv⟩
        obtain ⟨u, huv⟩ := hex_ne
        obtain ⟨p, _, _⟩ := hT.existsUnique_path v u
        cases p with
        | nil => exact (huv rfl).elim
        | @cons _ w _ hvw _ =>
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, 𝒯.mem_nbr.mpr hvw⟩
      have hdeg_cl : ∀ (v : 𝒯.ι) (inst₁ inst₂ : Fintype (𝒯.tree.neighborSet v)),
          @SimpleGraph.degree _ 𝒯.tree v inst₁ = @SimpleGraph.degree _ 𝒯.tree v inst₂ :=
        fun v inst₁ inst₂ => by rw [Subsingleton.elim inst₁ inst₂]
      have hleaf_iff : ∀ v : 𝒯.ι, v ∈ GraphMinor.GM10.leafSet 𝒯.tree ↔ 𝒯.tree.degree v ≤ 1 := by
        intro v
        simp only [GraphMinor.GM10.leafSet, GraphMinor.GM10.IsLeaf, Set.mem_ofPred_eq]
        rw [hdeg_cl v _ _]
      have htern : GraphMinor.GM10.IsTernaryTree 𝒯.tree := by
        refine ⟨hT, fun v => ?_⟩
        rw [hdeg_cl v _ _]
        have hpos := hdeg_pos v
        rcases hcubic v with h1 | h3
        · left; omega
        · exact Or.inr h3
      let τ : 𝒯.ι → E := fun v => if hv : 𝒯.tree.degree v ≤ 1 then 𝒯.leafVal v hv else e₀
      have hbij : Set.BijOn τ (GraphMinor.GM10.leafSet 𝒯.tree) GM.edgeSet := by
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          have hv' : 𝒯.tree.degree v ≤ 1 := (hleaf_iff v).mp hv
          simp only [τ, dite_eq_left hv']
          exact 𝒯.leafVal_mem v hv'
        · intro v₁ hv₁ v₂ hv₂ heq
          have hv₁' : 𝒯.tree.degree v₁ ≤ 1 := (hleaf_iff v₁).mp hv₁
          have hv₂' : 𝒯.tree.degree v₂ ≤ 1 := (hleaf_iff v₂).mp hv₂
          simp only [τ, dite_eq_left hv₁', dite_eq_left hv₂'] at heq
          have hsub : 𝒯.lmap ⟨v₁, hv₁'⟩ = 𝒯.lmap ⟨v₂, hv₂'⟩ := Subtype.ext heq
          exact congrArg Subtype.val (𝒯.lmap.injective hsub)
        · intro e he
          have heG : e ∈ G.edges := he
          let ℓ := 𝒯.lmap.symm ⟨e, heG⟩
          refine ⟨ℓ.1, (hleaf_iff ℓ.1).mpr ℓ.2, ?_⟩
          simp only [τ, dite_eq_left ℓ.2]
          change (𝒯.lmap (𝒯.lmap.symm ⟨e, heG⟩)).1 = e; simp
      refine ⟨𝒯.ι, inferInstance, 𝒯.tree, τ, ⟨htern, hbij⟩, ?_⟩
      rw [GraphMinor.GM10.branchDecompWidth_le_iff]
      intro e he
      induction e using Sym2.ind with
      | _ u w =>
        have hadj : 𝒯.tree.Adj u w := 𝒯.tree.mem_edgeSet.mp he
        have hsub : {v ∈ GM.vertexSet | ∃ t₁ ∈ GraphMinor.GM10.leafSet 𝒯.tree,
            ∃ t₂ ∈ GraphMinor.GM10.leafSet 𝒯.tree,
            ¬ (𝒯.tree.deleteEdges {s(u, w)}).Reachable t₁ t₂ ∧
              GM.Inc (τ t₁) v ∧ GM.Inc (τ t₂) v} ⊆ (𝒯.adh u w : Set V) := by
          rintro v ⟨_, t₁, ht₁, t₂, ht₂, hnot, hinc₁, hinc₂⟩
          have ht₁' : 𝒯.tree.degree t₁ ≤ 1 := (hleaf_iff t₁).mp ht₁
          have ht₂' : 𝒯.tree.degree t₂ ≤ 1 := (hleaf_iff t₂).mp ht₂
          have hτ₁ : τ t₁ = 𝒯.leafVal t₁ ht₁' := by simp [τ, dite_eq_left ht₁']
          have hτ₂ : τ t₂ = 𝒯.leafVal t₂ ht₂' := by simp [τ, dite_eq_left ht₂']
          rw [GraphMinor.GM10.not_reachable_deleteEdges_iff_treeComponent hT hadj] at hnot
          have hmem : ∀ {a : 𝒯.ι} (ha : 𝒯.tree.degree a ≤ 1),
              a ∈ GraphMinor.GM10.treeComponent 𝒯.tree u s(u, w) →
              τ a ∈ 𝒯.edgeSide u w := by
            intro a ha hcomp
            have ha_br : a ∈ treeBranch 𝒯.tree w u :=
              (treeComponent_eq_treeBranch hT hadj a).mp hcomp
            have hτa : τ a = 𝒯.leafVal a ha := by simp [τ, dite_eq_left ha]
            rw [hτa]
            refine (𝒯.mem_edgeSide).mpr ⟨𝒯.leafVal_mem a ha, ?_⟩
            have hback : (𝒯.lmap.symm ⟨𝒯.leafVal a ha, 𝒯.leafVal_mem a ha⟩).1 = a := by
              change (𝒯.lmap.symm (𝒯.lmap ⟨a, ha⟩)).1 = a; simp
            rwa [hback]
          have hmem_w : ∀ {a : 𝒯.ι} (ha : 𝒯.tree.degree a ≤ 1),
              a ∈ GraphMinor.GM10.treeComponent 𝒯.tree w s(w, u) →
              τ a ∈ 𝒯.edgeSide w u := by
            intro a ha hcomp
            have ha_br : a ∈ treeBranch 𝒯.tree u w :=
              (treeComponent_eq_treeBranch hT hadj.symm a).mp hcomp
            have hτa : τ a = 𝒯.leafVal a ha := by simp [τ, dite_eq_left ha]
            rw [hτa]
            refine (𝒯.mem_edgeSide).mpr ⟨𝒯.leafVal_mem a ha, ?_⟩
            have hback : (𝒯.lmap.symm ⟨𝒯.leafVal a ha, 𝒯.leafVal_mem a ha⟩).1 = a := by
              change (𝒯.lmap.symm (𝒯.lmap ⟨a, ha⟩)).1 = a; simp
            rwa [hback]
          rw [Finset.mem_coe, SuperbranchDecomp.adh, G.bd_eq_inter (𝒯.edgeSide_subset u w),
            ← 𝒯.edgeSide_symm hadj, Finset.mem_inter]
          rcases hnot with ⟨h1c, h2c⟩ | ⟨h1c, h2c⟩
          · exact ⟨mem_edgeVerts.mpr ⟨τ t₁, hmem ht₁' h1c, hinc₁.2⟩,
              mem_edgeVerts.mpr ⟨τ t₂, hmem_w ht₂' h2c, hinc₂.2⟩⟩
          · exact ⟨mem_edgeVerts.mpr ⟨τ t₂, hmem ht₂' h2c, hinc₂.2⟩,
              mem_edgeVerts.mpr ⟨τ t₁, hmem_w ht₁' h1c, hinc₁.2⟩⟩
        have hle := Set.ncard_le_ncard hsub (𝒯.adh u w).finite_toSet
        rw [Set.ncard_coe_finset] at hle
        exact hle.trans ((𝒯.card_adh_le_adhSize hadj).trans hwidth)
    · rintro ⟨ι, hfin, T, τ, hbd, hwidth⟩
      let lmap : {t : ι // T.degree t ≤ 1} ≃ {e : E // e ∈ G.edges} :=
        (hbd.bijOn.equiv (fun t => τ t))
      let 𝒯 : SuperbranchDecomp G :=
        { ι := ι
          fintype := hfin
          decEq := Classical.decEq ι
          tree := T
          decRel := Classical.decRel T.Adj
          isTree_of_nonempty := fun _ => hbd.isTernaryTree.isTree
          supercubic := fun t => (hbd.isTernaryTree.degree_eq_one_or_three t).imp
            (fun h => le_of_eq h) (fun h => le_of_eq h.symm)
          lmap := lmap }
      refine ⟨𝒯, fun t => (hbd.isTernaryTree.degree_eq_one_or_three t).imp le_of_eq id, ?_⟩
      have hnot1 : ¬ G.edges.card ≤ 1 := by omega
      rw [SuperbranchDecomp.width, ite_eq_right hnot1]
      refine Finset.sup_le fun ⟨u, w⟩ _ => ?_
      split_ifs with hadj
      · have hT := hbd.isTernaryTree.isTree
        have hsub : (𝒯.adh u w : Set V) ⊆
            {v ∈ GM.vertexSet | ∃ t₁ ∈ GraphMinor.GM10.leafSet T,
              ∃ t₂ ∈ GraphMinor.GM10.leafSet T,
              ¬ (T.deleteEdges {s(u, w)}).Reachable t₁ t₂ ∧
                GM.Inc (τ t₁) v ∧ GM.Inc (τ t₂) v} := by
          intro v hv
          rw [Finset.mem_coe, SuperbranchDecomp.adh, G.bd_eq_inter (𝒯.edgeSide_subset u w),
            ← 𝒯.edgeSide_symm hadj, Finset.mem_inter] at hv
          obtain ⟨e₁, he₁, hv₁⟩ := mem_edgeVerts.mp hv.1
          obtain ⟨e₂, he₂, hv₂⟩ := mem_edgeVerts.mp hv.2
          obtain ⟨he₁G, ht₁_br⟩ := (𝒯.mem_edgeSide).mp he₁
          obtain ⟨he₂G, ht₂_br⟩ := (𝒯.mem_edgeSide).mp he₂
          let t₁ := 𝒯.lmap.symm ⟨e₁, he₁G⟩
          let t₂ := 𝒯.lmap.symm ⟨e₂, he₂G⟩
          have hτ₁ : τ t₁.1 = e₁ := by
            have := congrArg Subtype.val (𝒯.lmap.apply_symm_apply ⟨e₁, he₁G⟩)
            exact this
          have hτ₂ : τ t₂.1 = e₂ := by
            have := congrArg Subtype.val (𝒯.lmap.apply_symm_apply ⟨e₂, he₂G⟩)
            exact this
          refine ⟨G.inc_subset_verts he₁G hv₁, t₁.1, t₁.2, t₂.1, t₂.2, ?_,
            ⟨hτ₁.symm ▸ he₁G, hτ₁.symm ▸ hv₁⟩, ⟨hτ₂.symm ▸ he₂G, hτ₂.symm ▸ hv₂⟩⟩
          rw [GraphMinor.GM10.not_reachable_deleteEdges_iff_treeComponent hT hadj]
          left
          exact ⟨(treeComponent_eq_treeBranch hT hadj t₁.1).mpr ht₁_br,
            (treeComponent_eq_treeBranch hT hadj.symm t₂.1).mpr ht₂_br⟩
        have hord := (GraphMinor.GM10.branchDecompWidth_le_iff.mp hwidth) s(u, w)
          (T.mem_edgeSet.mpr hadj)
        have hfin_rhs : {v ∈ GM.vertexSet | ∃ t₁ ∈ GraphMinor.GM10.leafSet T,
            ∃ t₂ ∈ GraphMinor.GM10.leafSet T,
            ¬ (T.deleteEdges {s(u, w)}).Reachable t₁ t₂ ∧
              GM.Inc (τ t₁) v ∧ GM.Inc (τ t₂) v}.Finite :=
          GM.vertexSet_finite.subset fun _ h => h.1
        have hle := Set.ncard_le_ncard hsub hfin_rhs
        rw [Set.ncard_coe_finset] at hle
        exact hle.trans hord
      · exact Nat.zero_le k
  -- Combine via `GM10.theorem_3_5_proof`, `exists_branchDecomposition_of_exactTreeLabelling_of_isEfficient`,
  -- and `isExactTreeLabelling_of_isBranchDecomposition`.
  have h35 := GraphMinor.GM10.theorem_3_5_proof GM.edgeSet_finite
    (GraphMinor.GM10.isConnectivityFunction_edgeConnFunc GM k) h𝒜
  have hcard_GM : 2 ≤ GM.edgeSet.ncard := by
    simpa [GM, toGMHypergraph, Set.ncard_coe_finset] using hcard
  rw [hbd_iff, hbias_iff]
  constructor
  · rintro ⟨ι, hfin, T, τ, hbd, hwidth⟩
    have hexact := GraphMinor.GM10.isExactTreeLabelling_of_isBranchDecomposition hbd hwidth
    exact h35.1.mpr (h35.2.mpr ⟨ι, hfin, T, _, hexact⟩)
  · intro hnobias
    obtain ⟨ι, hfin, T, α, hexact⟩ := h35.2.mp (h35.1.mp hnobias)
    exact GraphMinor.GM10.exists_branchDecomposition_of_exactTreeLabelling_of_isEfficient
      h𝒜 hcard_GM hexact

/-- Every tangle of `G` has order `≤ |V(G)|`. -/
lemma IsTangle.order_le_card_verts {G : HGraph V E} {k : ℕ} {𝒯 : Set (Finset E)}
    (h𝒯 : G.IsTangle k 𝒯) : k ≤ G.verts.card := by
  by_cases hk : k = 0
  · omega
  have hcard : 2 ≤ G.edges.card := h𝒯.two_le_card_edges (by omega)
  by_contra hgt
  push Not at hgt
  have h𝒯' := h𝒯.truncation_isTangle (by omega : G.verts.card + 1 ≤ k)
  have hall : ∀ A ⊆ G.edges, G.lam A < G.verts.card + 1 := fun A _ =>
    Nat.lt_succ_of_le (Finset.card_le_card (G.bd_subset_verts A))
  -- Take `A ∈ 𝒯'` of maximum cardinality!
  classical
  let S : Finset (Finset E) := G.edges.powerset.filter (fun A => A ∈ G.truncation 𝒯 (G.verts.card + 1))
  have hS_ne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    h𝒯'.empty_mem (by omega)⟩⟩
  obtain ⟨A, hAS, hAmax⟩ := S.exists_max_image Finset.card hS_ne
  have hA_sub : A ⊆ G.edges := Finset.mem_powerset.mp (Finset.mem_filter.mp hAS).1
  have hA_mem : A ∈ G.truncation 𝒯 (G.verts.card + 1) := (Finset.mem_filter.mp hAS).2
  have hneE : A ≠ G.edges := fun h => h𝒯'.edges_notMem (h ▸ hA_mem)
  have hcomp_ne : (G.compl A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hneE
    apply Finset.Subset.antisymm hA_sub
    intro e he
    by_contra heA
    have : e ∈ G.compl A := mem_compl.mpr ⟨he, heA⟩
    rw [h] at this; exact Finset.notMem_empty e this
  obtain ⟨e, he⟩ := hcomp_ne
  have heG : e ∈ G.edges := (mem_compl.mp he).1
  have heA : e ∉ A := (mem_compl.mp he).2
  let A' := insert e A
  have hA'_sub : A' ⊆ G.edges := Finset.insert_subset heG hA_sub
  have hA'_not : A' ∉ G.truncation 𝒯 (G.verts.card + 1) := by
    intro hmem
    have hle := hAmax A' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA'_sub, hmem⟩)
    rw [Finset.card_insert_of_notMem heA] at hle
    omega
  have hcA' : G.compl A' ∈ G.truncation 𝒯 (G.verts.card + 1) :=
    (h𝒯'.orient hA'_sub (hall A' hA'_sub)).resolve_left hA'_not
  have he_mem : {e} ∈ G.truncation 𝒯 (G.verts.card + 1) :=
    h𝒯'.singleton_mem heG (hall {e} (Finset.singleton_subset_iff.mpr heG))
  apply h𝒯'.no_cover hA_mem he_mem hcA'
  apply Finset.Subset.antisymm
    (Finset.union_subset (Finset.union_subset hA_sub (Finset.singleton_subset_iff.mpr heG))
      (G.compl_subset _))
  intro x hx
  by_cases hxA' : x ∈ A'
  · rcases Finset.mem_insert.mp hxA' with rfl | hxA
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self x))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxA)
  · exact Finset.mem_union_right _ (mem_compl.mpr ⟨hx, hxA'⟩)

/-- **Korhonen, Lemma 3.6 (`lem:tanglebwduality`, inequality form):**
`bw(G) ≤ k` if and only if `G` has no tangle of order `k + 1`. -/
theorem branchWidth_le_iff_no_tangle (G : HGraph V E) (k : ℕ) :
    G.branchWidth ≤ k ↔ ¬ ∃ 𝒯 : Set (Finset E), G.IsTangle (k + 1) 𝒯 := by
  by_cases hle1 : G.edges.card ≤ 1
  · -- When `|E(G)| ≤ 1`, `bw(G) = 0 ≤ k` and `G` has no tangle of order `k + 1 ≥ 1`.
    have hex0 : ∃ 𝒯 : SuperbranchDecomp G, 𝒯.IsCubic ∧ 𝒯.width = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · refine ⟨emptyBranchDecomp (Finset.card_eq_zero.mp h0), fun t => t.elim, ?_⟩
        simp [SuperbranchDecomp.width, hle1]
      · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
        refine ⟨singletonBranchDecomp he, fun _ => Or.inl (by change (⊥ : SimpleGraph Unit).degree () ≤ 1; simp), ?_⟩
        simp [SuperbranchDecomp.width, hle1]
    have hbw0 : G.branchWidth = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le hex0)
    rw [hbw0]
    refine ⟨fun _ ⟨𝒯, h𝒯⟩ => ?_, fun _ => Nat.zero_le k⟩
    have := h𝒯.two_le_card_edges (by omega)
    omega
  · have hcard : 2 ≤ G.edges.card := by omega
    rw [← exists_cubic_width_le_iff_not_exists_tangle hcard k]
    -- Show `{w | ∃ cubic 𝒯, 𝒯.width = w}` is nonempty (bounded by `G.verts.card`).
    have hno_big : ¬ ∃ 𝒯 : Set (Finset E), G.IsTangle (G.verts.card + 1) 𝒯 := by
      rintro ⟨𝒯, h𝒯⟩
      have := h𝒯.order_le_card_verts
      omega
    obtain ⟨𝒯₀, h𝒯₀c, _⟩ := (exists_cubic_width_le_iff_not_exists_tangle hcard G.verts.card).mpr hno_big
    have hne : {w : ℕ | ∃ 𝒯 : SuperbranchDecomp G, 𝒯.IsCubic ∧ 𝒯.width = w}.Nonempty :=
      ⟨𝒯₀.width, 𝒯₀, h𝒯₀c, rfl⟩
    constructor
    · intro hle
      obtain ⟨𝒯, h𝒯c, h𝒯w⟩ := Nat.sInf_mem hne
      exact ⟨𝒯, h𝒯c, h𝒯w.symm ▸ hle⟩
    · rintro ⟨𝒯, h𝒯c, h𝒯w⟩
      have hmem : 𝒯.width ∈ {w : ℕ | ∃ 𝒯 : SuperbranchDecomp G, 𝒯.IsCubic ∧ 𝒯.width = w} :=
        ⟨𝒯, h𝒯c, rfl⟩
      exact (Nat.sInf_le hmem).trans h𝒯w

/-- Corollary of Lemma 3.6: if `bw(G) ≤ k`, then `G` admits a cubic branch decomposition
of width at most `k`. -/
lemma exists_cubic_width_le_of_branchWidth_le {G : HGraph V E} {k : ℕ}
    (h : G.branchWidth ≤ k) :
    ∃ 𝒯 : SuperbranchDecomp G, 𝒯.IsCubic ∧ 𝒯.width ≤ k := by
  by_cases hle1 : G.edges.card ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · refine ⟨emptyBranchDecomp (Finset.card_eq_zero.mp h0), fun t => t.elim, ?_⟩
      simp [SuperbranchDecomp.width, hle1]
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
      refine ⟨singletonBranchDecomp he,
        fun _ => Or.inl (by change (⊥ : SimpleGraph Unit).degree () ≤ 1; simp), ?_⟩
      simp [SuperbranchDecomp.width, hle1]
  · have hcard : 2 ≤ G.edges.card := by omega
    exact (exists_cubic_width_le_iff_not_exists_tangle hcard k).mpr
      ((G.branchWidth_le_iff_no_tangle k).mp h)

/-- Corollary of Lemma 3.6: if `bw(G) > d`, then `G` has a tangle of order `d + 1`. -/
lemma exists_tangle_of_lt_branchWidth {G : HGraph V E} {d : ℕ} (h : d < G.branchWidth) :
    ∃ 𝒯 : Set (Finset E), G.IsTangle (d + 1) 𝒯 := by
  by_contra hno
  have := (G.branchWidth_le_iff_no_tangle d).mpr hno
  omega

end BranchWidth

end HGraph

end MinorDecomp
