module

public import MinorDecomp.Lean.TangleLemmas
import MinorDecomp.Wram.FastArithHook

/-!
# Uncrossing vertex cuts with a superbranch decomposition (Korhonen, Section 14.1)

This file formalizes **Korhonen, Lemma 14.1** (`lem:insideleanuncross`) of Korhonen,
*Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*,
arXiv:2411.02658v1:

> Let `G` be a hypergraph and `𝒯 = (T, L)` a superbranch decomposition of `G` whose all internal
> adhesions are doubly well-linked. Let `t₁, t₂ ∈ V_int(T)`, `X₁ ⊆ V(t₁)`, and `X₂ ⊆ V(t₂)`.
> For every vertex cut `(A, B)` of `P(G)` with `X₁ ⊆ A` and `X₂ ⊆ B`, there is a vertex cut
> `(C, D)` of `P(G)` that:
> * is parallel with every vertex cut `(V(L(xy⃗)), V(L(yx⃗)))` for every edge `xy` of `T`,
> * has `X₁ ⊆ C`, `X₂ ⊆ D`, and
> * has `|C ∩ D| ≤ |A ∩ B|`.
-/

@[expose] public section

namespace MinorDecomp

namespace SuperbranchDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : HGraph V E}

/-- Two vertex cuts `(C, D)` and `(X, Y)` on `V` are *parallel* if some orientations satisfy
`C' ⊆ X'` and `Y' ⊆ D'` (Korhonen, Section 3.1). -/
def IsParallelVertexCut (C D X Y : Finset V) : Prop :=
  (C ⊆ X ∧ Y ⊆ D) ∨ (C ⊆ Y ∧ X ⊆ D) ∨ (D ⊆ X ∧ Y ⊆ C) ∨ (D ⊆ Y ∧ X ⊆ C)

/-- **Korhonen, Lemma 14.1 (`lem:insideleanuncross`):**
> Let `G` be a hypergraph and `𝒯 = (T, L)` a superbranch decomposition of `G` whose all internal
> adhesions are doubly well-linked. Let `t₁, t₂ ∈ V_int(T)`, `X₁ ⊆ V(t₁)`, and `X₂ ⊆ V(t₂)`.
> For every vertex cut `(A, B)` of `P(G)` with `X₁ ⊆ A` and `X₂ ⊆ B`, there is a vertex cut
> `(C, D)` of `P(G)` that is parallel with `(V(L(xy⃗)), V(L(yx⃗)))` for every edge `xy` of `T`,
> satisfies `X₁ ⊆ C` and `X₂ ⊆ D`, and has `|C ∩ D| ≤ |A ∩ B|`. -/
theorem exists_parallel_primal_cut (𝒯 : SuperbranchDecomp G)
    (hint_dwl : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → 2 ≤ 𝒯.tree.degree x → 2 ≤ 𝒯.tree.degree y →
      G.IsDoublyWellLinked (𝒯.edgeSide x y))
    {t₁ t₂ : 𝒯.ι} (ht₁ : 2 ≤ 𝒯.tree.degree t₁) (ht₂ : 2 ≤ 𝒯.tree.degree t₂)
    {X₁ X₂ : Finset V} (hX₁ : X₁ ⊆ (𝒯.torso t₁).verts) (hX₂ : X₂ ⊆ (𝒯.torso t₂).verts)
    {A B : Finset V} (hcover : A ∪ B = G.verts)
    (hcut : ∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.primalSimple.Adj u v)
    (hX₁A : X₁ ⊆ A) (hX₂B : X₂ ⊆ B) :
    ∃ C D : Finset V,
      C ∪ D = G.verts ∧
      (∀ u ∈ C \ D, ∀ v ∈ D \ C, ¬ G.primalSimple.Adj u v) ∧
      X₁ ⊆ C ∧ X₂ ⊆ D ∧ (C ∩ D).card ≤ (A ∩ B).card ∧
      ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y →
        IsParallelVertexCut C D (G.edgeVerts (𝒯.edgeSide x y)) (G.edgeVerts (𝒯.edgeSide y x)) := by
  classical
  have hT := 𝒯.isTree_of_nonempty ⟨t₁⟩
  -- Augment `G` with rank-1 hyperedges `Sum.inr (Sum.inl v)` for `v ∈ X₁` and
  -- `Sum.inr (Sum.inr v)` for `v ∈ X₂`.
  let X₁e : Finset (E ⊕ (V ⊕ V)) := X₁.image (fun v => Sum.inr (Sum.inl v))
  let X₂e : Finset (E ⊕ (V ⊕ V)) := X₂.image (fun v => Sum.inr (Sum.inr v))
  let G' : HGraph V (E ⊕ (V ⊕ V)) :=
    { edges := G.edges.image Sum.inl ∪ X₁e ∪ X₂e
      inc := fun
        | Sum.inl e => G.inc e
        | Sum.inr (Sum.inl v) => {v}
        | Sum.inr (Sum.inr v) => {v} }
  have hX₁_verts : X₁ ⊆ G.verts := fun v hv => by
    obtain ⟨s, _, hvs⟩ := HGraph.mem_verts.mp (hX₁ hv)
    exact G.bd_subset_verts _ hvs
  have hX₂_verts : X₂ ⊆ G.verts := fun v hv => by
    obtain ⟨s, _, hvs⟩ := HGraph.mem_verts.mp (hX₂ hv)
    exact G.bd_subset_verts _ hvs
  have hG'_verts : G'.verts = G.verts := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨e, he, hve⟩ := HGraph.mem_verts.mp hv
      cases e with
      | inl e₀ =>
        have he₀ : e₀ ∈ G.edges := by
          simp only [G', X₁e, X₂e, Finset.mem_union, Finset.mem_image] at he
          rcases he with (⟨e', he', heq⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩
          · exact Sum.inl.inj heq ▸ he'
          · exact (Sum.inr_ne_inl h).elim
          · exact (Sum.inr_ne_inl h).elim
        exact G.inc_subset_verts he₀ hve
      | inr x =>
        cases x with
        | inl u =>
          have hu : u ∈ X₁ := by
            simp only [G', X₁e, X₂e, Finset.mem_union, Finset.mem_image] at he
            rcases he with (⟨_, _, h⟩ | ⟨w, hw, heq⟩) | ⟨_, _, h⟩
            · exact (Sum.inl_ne_inr h).elim
            · exact (Sum.inl.inj (Sum.inr.inj heq)) ▸ hw
            · exact (Sum.inr_ne_inl (Sum.inr.inj h)).elim
          exact hX₁_verts (Finset.mem_singleton.mp hve ▸ hu)
        | inr u =>
          have hu : u ∈ X₂ := by
            simp only [G', X₁e, X₂e, Finset.mem_union, Finset.mem_image] at he
            rcases he with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨w, hw, heq⟩
            · exact (Sum.inl_ne_inr h).elim
            · exact (Sum.inl_ne_inr (Sum.inr.inj h)).elim
            · exact (Sum.inr.inj (Sum.inr.inj heq)) ▸ hw
          exact hX₂_verts (Finset.mem_singleton.mp hve ▸ hu)
    · intro v hv
      obtain ⟨e, he, hve⟩ := HGraph.mem_verts.mp hv
      exact HGraph.mem_verts.mpr ⟨Sum.inl e,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)), hve⟩
  have hG'_primal : G'.primalSimple = G.primalSimple := by
    ext u v
    simp only [HGraph.primalSimple]
    refine and_congr_right fun huv => ⟨?_, ?_⟩
    · rintro ⟨e, he, hue, hve⟩
      cases e with
      | inl e₀ =>
        have he₀ : e₀ ∈ G.edges := by
          simp only [G', X₁e, X₂e, Finset.mem_union, Finset.mem_image] at he
          rcases he with (⟨e', he', heq⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩
          · exact Sum.inl.inj heq ▸ he'
          · exact (Sum.inr_ne_inl h).elim
          · exact (Sum.inr_ne_inl h).elim
        exact ⟨e₀, he₀, hue, hve⟩
      | inr x =>
        cases x with
        | inl w =>
          exact (huv ((Finset.mem_singleton.mp hue).trans (Finset.mem_singleton.mp hve).symm)).elim
        | inr w =>
          exact (huv ((Finset.mem_singleton.mp hue).trans (Finset.mem_singleton.mp hve).symm)).elim
    · rintro ⟨e, he, hue, hve⟩
      exact ⟨Sum.inl e,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)), hue, hve⟩
  -- Augmented edge sides `edgeSide' x y` for every oriented edge `x ~ y` of `T`.
  let edgeSide' (x y : 𝒯.ι) : Finset (E ⊕ (V ⊕ V)) :=
    (𝒯.edgeSide x y).image Sum.inl ∪
    (if t₁ ∈ treeBranch 𝒯.tree y x then X₁e else ∅) ∪
    (if t₂ ∈ treeBranch 𝒯.tree y x then X₂e else ∅)
  have hside'_sub : ∀ x y : 𝒯.ι, edgeSide' x y ⊆ G'.edges := by
    intro x y
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact (Finset.image_subset_image (𝒯.edgeSide_subset x y)).trans
        (Finset.subset_union_left.trans Finset.subset_union_left)
    · split_ifs
      · exact Finset.subset_union_right.trans Finset.subset_union_left
      · exact Finset.empty_subset _
    · split_ifs
      · exact Finset.subset_union_right
      · exact Finset.empty_subset _
  have hside'_symm : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → edgeSide' y x = G'.compl (edgeSide' x y) := by
    intro x y hxy
    have h1 : t₁ ∈ treeBranch 𝒯.tree x y ↔ t₁ ∉ treeBranch 𝒯.tree y x :=
      mem_treeBranch_symm_iff_notMem hT hxy.symm t₁
    have h2 : t₂ ∈ treeBranch 𝒯.tree x y ↔ t₂ ∉ treeBranch 𝒯.tree y x :=
      mem_treeBranch_symm_iff_notMem hT hxy.symm t₂
    ext e
    rw [HGraph.mem_compl]
    cases e with
    | inl e₀ =>
      simp only [edgeSide', G', X₁e, X₂e, Finset.mem_union, Finset.mem_image,
        Sum.inl.injEq, exists_eq_right, 𝒯.edgeSide_symm hxy, HGraph.mem_compl]
      have hn1 : (Sum.inl e₀ : E ⊕ (V ⊕ V)) ∉ (if t₁ ∈ treeBranch 𝒯.tree x y then X₁.image (fun v => Sum.inr (Sum.inl v)) else ∅) := by
        split_ifs <;> simp
      have hn2 : (Sum.inl e₀ : E ⊕ (V ⊕ V)) ∉ (if t₂ ∈ treeBranch 𝒯.tree x y then X₂.image (fun v => Sum.inr (Sum.inr v)) else ∅) := by
        split_ifs <;> simp
      have hn3 : (Sum.inl e₀ : E ⊕ (V ⊕ V)) ∉ (if t₁ ∈ treeBranch 𝒯.tree y x then X₁.image (fun v => Sum.inr (Sum.inl v)) else ∅) := by
        split_ifs <;> simp
      have hn4 : (Sum.inl e₀ : E ⊕ (V ⊕ V)) ∉ (if t₂ ∈ treeBranch 𝒯.tree y x then X₂.image (fun v => Sum.inr (Sum.inr v)) else ∅) := by
        split_ifs <;> simp
      simp [hn1, hn2, hn3, hn4]
    | inr z =>
      cases z with
      | inl v =>
        simp only [edgeSide', G', X₁e, X₂e, Finset.mem_union, Finset.mem_image]
        have hl1 : ∀ S : Finset E, ¬ ∃ a ∈ S, Sum.inl a = (Sum.inr (Sum.inl v) : E ⊕ (V ⊕ V)) :=
          fun _ ⟨_, _, h⟩ => Sum.inl_ne_inr h
        have hr2 : ∀ (p : Prop) [Decidable p],
            (Sum.inr (Sum.inl v) : E ⊕ (V ⊕ V)) ∉
              (if p then X₂.image (fun w => Sum.inr (Sum.inr w)) else ∅) := by
          intro p _; split_ifs <;> simp
        simp only [hl1, false_or, hr2, or_false]
        by_cases ht1m : t₁ ∈ treeBranch 𝒯.tree y x
        · have ht1n : t₁ ∉ treeBranch 𝒯.tree x y := fun h => h1.mp h ht1m
          simp [ht1m, ht1n]
        · have ht1y : t₁ ∈ treeBranch 𝒯.tree x y := h1.mpr ht1m
          simp [ht1m, ht1y]
      | inr v =>
        simp only [edgeSide', G', X₁e, X₂e, Finset.mem_union, Finset.mem_image]
        have hl1 : ∀ S : Finset E, ¬ ∃ a ∈ S, Sum.inl a = (Sum.inr (Sum.inr v) : E ⊕ (V ⊕ V)) :=
          fun _ ⟨_, _, h⟩ => Sum.inl_ne_inr h
        have hr1 : ∀ (p : Prop) [Decidable p],
            (Sum.inr (Sum.inr v) : E ⊕ (V ⊕ V)) ∉
              (if p then X₁.image (fun w => Sum.inr (Sum.inl w)) else ∅) := by
          intro p _; split_ifs <;> simp
        simp only [hl1, false_or, hr1, or_false]
        by_cases ht2m : t₂ ∈ treeBranch 𝒯.tree y x
        · have ht2n : t₂ ∉ treeBranch 𝒯.tree x y := fun h => h2.mp h ht2m
          simp [ht2m, ht2n]
        · have ht2y : t₂ ∈ treeBranch 𝒯.tree x y := h2.mpr ht2m
          simp [ht2m, ht2y]
  -- `V_{G'}(edgeSide' x y) = V_G(𝒯.edgeSide x y)` for every edge `x ~ y` of `T`.
  have hside'_verts : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y →
      G'.edgeVerts (edgeSide' x y) = G.edgeVerts (𝒯.edgeSide x y) := by
    intro x y hxy
    have hbag1 : (𝒯.torso t₁).verts = 𝒯.bag t₁ := by
      unfold bag; rw [dite_eq_right (by omega : ¬ 𝒯.tree.degree t₁ ≤ 1)]
    have hbag2 : (𝒯.torso t₂).verts = 𝒯.bag t₂ := by
      unfold bag; rw [dite_eq_right (by omega : ¬ 𝒯.tree.degree t₂ ≤ 1)]
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp hv
      simp only [edgeSide', Finset.mem_union] at he
      rcases he with (he | he) | he
      · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
        exact HGraph.mem_edgeVerts.mpr ⟨e₀, he₀, hve⟩
      · split_ifs at he with ht1m
        · obtain ⟨u, huX₁, rfl⟩ := Finset.mem_image.mp he
          rw [Finset.mem_singleton.mp hve]
          exact 𝒯.bag_subset_edgeVerts_of_treeBranch hxy ht1m (hbag1 ▸ hX₁ huX₁)
        · exact (Finset.notMem_empty _ he).elim
      · split_ifs at he with ht2m
        · obtain ⟨u, huX₂, rfl⟩ := Finset.mem_image.mp he
          rw [Finset.mem_singleton.mp hve]
          exact 𝒯.bag_subset_edgeVerts_of_treeBranch hxy ht2m (hbag2 ▸ hX₂ huX₂)
        · exact (Finset.notMem_empty _ he).elim
    · intro v hv
      obtain ⟨e₀, he₀, hve⟩ := HGraph.mem_edgeVerts.mp hv
      exact HGraph.mem_edgeVerts.mpr ⟨Sum.inl e₀,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₀)), hve⟩
  have hside'_bd : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → G'.bd (edgeSide' x y) = G.bd (𝒯.edgeSide x y) := by
    intro x y hxy
    rw [G'.bd_eq_inter (hside'_sub x y), ← hside'_symm x y hxy,
      hside'_verts x y hxy, hside'_verts y x hxy.symm, 𝒯.edgeSide_symm hxy,
      ← G.bd_eq_inter (𝒯.edgeSide_subset x y)]
  -- For any `S ⊆ G'.edges`, projecting onto `G.edges` does not increase `λ`.
  let projG (S : Finset (E ⊕ (V ⊕ V))) : Finset E := G.edges.filter (fun e => Sum.inl e ∈ S)
  have hlam_proj_le : ∀ S : Finset (E ⊕ (V ⊕ V)), S ⊆ G'.edges → G.lam (projG S) ≤ G'.lam S := by
    intro S _
    apply Finset.card_le_card
    intro v hv
    obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := HGraph.mem_bd.mp hv
    have he₁S : Sum.inl e₁ ∈ S := (Finset.mem_filter.mp he₁).2
    have he₂notS : Sum.inl e₂ ∉ S := fun h => he₂not (Finset.mem_filter.mpr ⟨he₂G, h⟩)
    refine HGraph.mem_bd.mpr ⟨⟨Sum.inl e₁, he₁S,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₁G)), hv₁⟩,
      ⟨Sum.inl e₂,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₂G)), he₂notS, hv₂⟩⟩
  -- Every internal separation `edgeSide' x y` is doubly well-linked in `G'`.
  have hside'_wl : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → 2 ≤ 𝒯.tree.degree x → 2 ≤ 𝒯.tree.degree y →
      G'.IsWellLinked (edgeSide' x y) := by
    intro x y hxy hx hy B₁ B₂ hu hdisj
    have hproj_eq : projG (edgeSide' x y) = 𝒯.edgeSide x y := by
      ext e
      simp only [projG, edgeSide', X₁e, X₂e, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      have hn1 : (Sum.inl e : E ⊕ (V ⊕ V)) ∉ (if t₁ ∈ treeBranch 𝒯.tree y x then X₁.image (fun v => Sum.inr (Sum.inl v)) else ∅) := by
        split_ifs <;> simp
      have hn2 : (Sum.inl e : E ⊕ (V ⊕ V)) ∉ (if t₂ ∈ treeBranch 𝒯.tree y x then X₂.image (fun v => Sum.inr (Sum.inr v)) else ∅) := by
        split_ifs <;> simp
      simp only [hn1, hn2, or_false, Sum.inl.injEq, exists_eq_right]
      exact ⟨And.right, fun h => ⟨𝒯.edgeSide_subset x y h, h⟩⟩
    have hpu : projG B₁ ∪ projG B₂ = 𝒯.edgeSide x y := by
      rw [← hproj_eq, ← hu]
      ext e; simp [projG]; tauto
    have hpdisj : Disjoint (projG B₁) (projG B₂) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hwl := (hint_dwl x y hxy hx hy).1 _ _ hpu hpdisj
    have hB₁_sub : B₁ ⊆ G'.edges := (hu ▸ Finset.subset_union_left).trans (hside'_sub x y)
    have hB₂_sub : B₂ ⊆ G'.edges := (hu ▸ Finset.subset_union_right).trans (hside'_sub x y)
    have h1 := hlam_proj_le B₁ hB₁_sub
    have h2 := hlam_proj_le B₂ hB₂_sub
    have heq_lam : G'.lam (edgeSide' x y) = G.lam (𝒯.edgeSide x y) := by
      simp only [HGraph.lam, hside'_bd x y hxy]
    omega
  -- Candidate separations `Q ⊆ G'.edges`: `X₁e ⊆ Q`, `X₂e ⊆ Q̄`, `λ_{G'}(Q) ≤ |A ∩ B|`.
  let Valid (Q : Finset (E ⊕ (V ⊕ V))) : Prop :=
    Q ⊆ G'.edges ∧ X₁e ⊆ Q ∧ X₂e ⊆ G'.compl Q ∧ G'.lam Q ≤ (A ∩ B).card
  -- Existence of an initial valid separation `Q₀` from `(A, B)`.
  have hex_valid : ∃ Q, Valid Q := by
    obtain ⟨C₀, hC₀, hC₀A, hC₀B⟩ := G.exists_sep_of_primal_cut hcover hcut
    let Q₀ : Finset (E ⊕ (V ⊕ V)) := C₀.image Sum.inl ∪ X₁e
    have hQ₀_sub : Q₀ ⊆ G'.edges := Finset.union_subset
      ((Finset.image_subset_image hC₀).trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (Finset.subset_union_right.trans Finset.subset_union_left)
    have hQ₀_X₁ : X₁e ⊆ Q₀ := Finset.subset_union_right
    have hQ₀_X₂ : X₂e ⊆ G'.compl Q₀ := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      refine HGraph.mem_compl.mpr ⟨Finset.mem_union_right _ hx, ?_⟩
      simp only [Q₀, X₁e, Finset.mem_union, Finset.mem_image]
      rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
      · exact Sum.inl_ne_inr h
      · exact Sum.inl_ne_inr (Sum.inr.inj h)
    have hQ₀_bd : G'.bd Q₀ ⊆ A ∩ B := by
      intro v hv
      rw [G'.bd_eq_inter hQ₀_sub, Finset.mem_inter] at hv
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · obtain ⟨x, hxQ, hvx⟩ := HGraph.mem_edgeVerts.mp hv.1
        rcases Finset.mem_union.mp hxQ with hxC | hxX₁
        · obtain ⟨e, heC, rfl⟩ := Finset.mem_image.mp hxC
          exact hC₀A (HGraph.mem_edgeVerts.mpr ⟨e, heC, hvx⟩)
        · obtain ⟨u, huX₁, rfl⟩ := Finset.mem_image.mp hxX₁
          exact hX₁A (Finset.mem_singleton.mp hvx ▸ huX₁)
      · obtain ⟨x, hxQc, hvx⟩ := HGraph.mem_edgeVerts.mp hv.2
        have ⟨hxG', hxnotQ⟩ := HGraph.mem_compl.mp hxQc
        cases x with
        | inl e =>
          have heG : e ∈ G.edges := by
            simp only [G', X₁e, X₂e, Finset.mem_union, Finset.mem_image] at hxG'
            rcases hxG' with (⟨e', he', heq⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩
            · exact Sum.inl.inj heq ▸ he'
            · exact (Sum.inr_ne_inl h).elim
            · exact (Sum.inr_ne_inl h).elim
          have henotC : e ∉ C₀ := fun h =>
            hxnotQ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
          exact hC₀B (HGraph.mem_edgeVerts.mpr ⟨e, HGraph.mem_compl.mpr ⟨heG, henotC⟩, hvx⟩)
        | inr z =>
          cases z with
          | inl u =>
            exfalso
            have huX₁ : u ∈ X₁ := by
              simp only [G', X₁e, X₂e, Finset.mem_union, Finset.mem_image] at hxG'
              rcases hxG' with (⟨_, _, h⟩ | ⟨w, hw, heq⟩) | ⟨_, _, h⟩
              · exact (Sum.inl_ne_inr h).elim
              · exact Sum.inl.inj (Sum.inr.inj heq) ▸ hw
              · exact (Sum.inr_ne_inl (Sum.inr.inj h)).elim
            exact hxnotQ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ huX₁))
          | inr u =>
            have huX₂ : u ∈ X₂ := by
              simp only [G', X₁e, X₂e, Finset.mem_union, Finset.mem_image] at hxG'
              rcases hxG' with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨w, hw, heq⟩
              · exact (Sum.inl_ne_inr h).elim
              · exact (Sum.inl_ne_inr (Sum.inr.inj h)).elim
              · exact Sum.inr.inj (Sum.inr.inj heq) ▸ hw
            exact hX₂B (Finset.mem_singleton.mp hvx ▸ huX₂)
    exact ⟨Q₀, hQ₀_sub, hQ₀_X₁, hQ₀_X₂, Finset.card_le_card hQ₀_bd⟩
  -- Minimize the number of tree edges crossed by `Q`.
  let crossEdges (Q : Finset (E ⊕ (V ⊕ V))) : Finset (𝒯.ι × 𝒯.ι) :=
    Finset.univ.filter fun p => 𝒯.tree.Adj p.1 p.2 ∧ ¬ G'.IsParallel Q (edgeSide' p.1 p.2)
  let S : Finset (Finset (E ⊕ (V ⊕ V))) := G'.edges.powerset.filter Valid
  have hS_ne : S.Nonempty := by
    obtain ⟨Q₀, hQ₀⟩ := hex_valid
    exact ⟨Q₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ₀.1, hQ₀⟩⟩
  obtain ⟨Q, hQS, hQmin⟩ := S.exists_min_image (fun Q => (crossEdges Q).card) hS_ne
  obtain ⟨hQ_sub, hQX₁, hQX₂, hQlam⟩ := (Finset.mem_filter.mp hQS).2
  -- Helper: any two `edgeSide'` of tree edges are parallel!
  have hside'_par : ∀ {u v x y : 𝒯.ι}, 𝒯.tree.Adj u v → 𝒯.tree.Adj x y →
      edgeSide' x y ⊆ edgeSide' u v ∨ edgeSide' y x ⊆ edgeSide' u v ∨
      edgeSide' x y ⊆ edgeSide' v u ∨ edgeSide' y x ⊆ edgeSide' v u := by
    intro u v x y huv hxy
    -- Follows directly from `treeBranch` parallelism!
    have hbr_imp : ∀ {a b c d : 𝒯.ι}, 𝒯.tree.Adj a b → 𝒯.tree.Adj c d →
        treeBranch 𝒯.tree b a ⊆ treeBranch 𝒯.tree d c → edgeSide' a b ⊆ edgeSide' c d := by
      intro a b c d hab hcd hsub e he
      have hes : 𝒯.edgeSide a b ⊆ 𝒯.edgeSide c d := fun e₀ he₀ => by
        obtain ⟨heG, hm⟩ := (𝒯.mem_edgeSide).mp he₀
        exact (𝒯.mem_edgeSide).mpr ⟨heG, hsub hm⟩
      simp only [edgeSide', Finset.mem_union] at he ⊢
      rcases he with (he | he) | he
      · exact Or.inl (Or.inl (Finset.image_subset_image hes he))
      · split_ifs at he with ht1m
        · left; right; rw [ite_eq_left (hsub ht1m)]; exact he
        · exact (Finset.notMem_empty _ he).elim
      · split_ifs at he with ht2m
        · right; rw [ite_eq_left (hsub ht2m)]; exact he
        · exact (Finset.notMem_empty _ he).elim
    -- Prove the 4-way `treeBranch` parallelism inline: `treeBranch y x ⊆ treeBranch v u` or one
    -- of the 3 other orientations.
    have hbr_par : treeBranch 𝒯.tree y x ⊆ treeBranch 𝒯.tree v u ∨
        treeBranch 𝒯.tree x y ⊆ treeBranch 𝒯.tree v u ∨
        treeBranch 𝒯.tree y x ⊆ treeBranch 𝒯.tree u v ∨
        treeBranch 𝒯.tree x y ⊆ treeBranch 𝒯.tree u v := by
      have hcore : ∀ {a b c d : 𝒯.ι}, 𝒯.tree.Adj a b → 𝒯.tree.Adj c d →
          a ∈ treeBranch 𝒯.tree d c → b ∈ treeBranch 𝒯.tree d c →
          treeBranch 𝒯.tree b a ⊆ treeBranch 𝒯.tree d c ∨
          treeBranch 𝒯.tree a b ⊆ treeBranch 𝒯.tree d c := by
        intro a b c d hab hcd ha hb
        have hside_sub : ∀ {a' b' : 𝒯.ι}, 𝒯.tree.Adj a' b' →
            a' ∈ treeBranch 𝒯.tree d c → b' ∈ treeBranch 𝒯.tree d c →
            b' ∈ (hT.existsUnique_path c a').choose.support →
            treeBranch 𝒯.tree b' a' ⊆ treeBranch 𝒯.tree d c := by
          intro a' b' hab' ha' hb' hb'_on z hz
          by_contra hznot
          let pc_a := (hT.existsUnique_path c a').choose
          have hpc_a : pc_a.IsPath := (hT.existsUnique_path c a').choose_spec.1
          obtain ⟨q, hq, _⟩ := hT.existsUnique_path a' z
          have hb'_not_q : b' ∉ q.support := fun h =>
            notMem_treeBranch_symm ((mem_treeBranch_iff_mem_path_support hT hab' hq).mpr h) hz
          have hc_q : c ∈ q.support := by
            have hcross : ∀ {x₁ x₂ : 𝒯.ι} (r : 𝒯.tree.Walk x₁ x₂),
                x₁ ∈ treeBranch 𝒯.tree d c → x₂ ∉ treeBranch 𝒯.tree d c → c ∈ r.support := by
              intro x₁ x₂ r
              induction r with
              | nil => intro h1 h2; exact (h2 h1).elim
              | @cons x₁' y' x₂' hxy' r' ih =>
                intro h1 h2
                by_cases hy' : y' ∈ treeBranch 𝒯.tree d c
                · exact List.mem_cons_of_mem x₁' (ih hy' h2)
                · have ⟨hx₁c, _⟩ := treeBranch_adj_eq hT hcd.symm h1 hy' hxy'
                  subst hx₁c; exact List.mem_cons_self
            exact hcross q ha' hznot
          let q_c := q.takeUntil c hc_q
          have heq : q_c = pc_a.reverse :=
            congrArg Subtype.val ((hT.isAcyclic.subsingleton_path a' c).elim
              ⟨q_c, hq.takeUntil hc_q⟩ ⟨pc_a.reverse, hpc_a.reverse⟩)
          have hb'_in_qc : b' ∈ q_c.support := by rw [heq]; simpa using hb'_on
          exact hb'_not_q (SimpleGraph.Walk.support_takeUntil_subset_support q hc_q hb'_in_qc)
        by_cases hba : b ∈ (hT.existsUnique_path c a).choose.support
        · exact Or.inl (hside_sub hab ha hb hba)
        · have hp1 := (hT.existsUnique_path c a).choose_spec.1
          have hp2 := (hT.existsUnique_path c b).choose_spec.1
          exact Or.inr (hside_sub hab.symm hb ha
            (hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp2 hp1 hab.symm hba))
      by_cases hxu : x ∈ treeBranch 𝒯.tree v u
      · by_cases hyu : y ∈ treeBranch 𝒯.tree v u
        · rcases hcore hxy huv hxu hyu with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · have ⟨h1, h2⟩ := treeBranch_adj_eq hT huv.symm hxu hyu hxy
          subst h1; subst h2; exact Or.inl (Set.Subset.refl _)
      · by_cases hyu : y ∈ treeBranch 𝒯.tree v u
        · have ⟨h1, h2⟩ := treeBranch_adj_eq hT huv.symm hyu hxu hxy.symm
          subst h1; subst h2; exact Or.inr (Or.inl (Set.Subset.refl _))
        · have hxv : x ∈ treeBranch 𝒯.tree u v := (mem_treeBranch_symm_iff_notMem hT huv.symm x).mpr hxu
          have hyv : y ∈ treeBranch 𝒯.tree u v := (mem_treeBranch_symm_iff_notMem hT huv.symm y).mpr hyu
          rcases hcore hxy huv.symm hxv hyv with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
    rcases hbr_par with h | h | h | h
    · exact Or.inl (hbr_imp hxy huv h)
    · exact Or.inr (Or.inl (hbr_imp hxy.symm huv h))
    · exact Or.inr (Or.inr (Or.inl (hbr_imp hxy huv.symm h)))
    · exact Or.inr (Or.inr (Or.inr (hbr_imp hxy.symm huv.symm h)))
  -- Helper: uncrossing `Q` with a crossed edge `u ~ v` (replacing `Q` by `Q ∪ edgeSide' u v` or
  -- `Q ∩ edgeSide' v u` or `edgeSide' u v`) strictly decreases `crossEdges`.
  have hdec_union : ∀ u v : 𝒯.ι, 𝒯.tree.Adj u v → ¬ G'.IsParallel Q (edgeSide' u v) →
      ∀ Q' : Finset (E ⊕ (V ⊕ V)),
        (Q' = Q ∪ edgeSide' u v ∨ Q' = Q ∩ edgeSide' u v ∨ Q' = edgeSide' u v) →
        (crossEdges Q').card < (crossEdges Q).card := by
    intro u v huv hnotpar Q' hQ'def
    have hssub : crossEdges Q' ⊂ crossEdges Q := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hnotpar⟩, ?_⟩
        intro hm
        apply (Finset.mem_filter.mp hm).2.2
        rcases hQ'def with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr fun e he =>
            HGraph.mem_compl.mpr ⟨(HGraph.mem_compl.mp he).1,
              fun h => (HGraph.mem_compl.mp he).2 (Finset.mem_union_right _ h)⟩))
        · exact Or.inl Finset.inter_subset_right
        · exact Or.inl (Finset.Subset.refl _)
      · intro ⟨x, y⟩ hxy_mem
        obtain ⟨_, hxy, hQ'not⟩ := Finset.mem_filter.mp hxy_mem
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, fun hQpar => hQ'not ?_⟩
        rcases hQ'def with rfl | rfl | rfl
        · -- `Q' = Q ∪ edgeSide' u v`: identical to `SmallAdhesion`.
          have hpar_flip : ∀ Y, Y ⊆ G'.edges → G'.IsParallel (Q ∪ edgeSide' u v) Y →
              G'.IsParallel (Q ∪ edgeSide' u v) (G'.compl Y) := by
            intro Y hY h
            rcases h with h | h | h | h
            · exact Or.inr (Or.inl (by rwa [G'.compl_compl hY]))
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (by rwa [G'.compl_compl hY])))
            · exact Or.inr (Or.inr (Or.inl h))
          have hBpar : ∀ Y : Finset (E ⊕ (V ⊕ V)), Y ⊆ G'.edges →
              G'.IsParallel Q Y → (Y ⊆ edgeSide' u v ∨ edgeSide' u v ⊆ Y) →
              G'.IsParallel (Q ∪ edgeSide' u v) Y := by
            intro Y hY hQY hrel
            rcases hrel with hYX | hXY
            · exact Or.inr (Or.inr (Or.inr fun e he =>
                HGraph.mem_compl.mpr ⟨(HGraph.mem_compl.mp he).1,
                  fun h => (HGraph.mem_compl.mp he).2 (Finset.mem_union_right _ (hYX h))⟩))
            · rcases hQY with h | h | h | h
              · exact Or.inl (Finset.union_subset h hXY)
              · exfalso; apply hnotpar
                exact Or.inr (Or.inl (h.trans fun e he =>
                  HGraph.mem_compl.mpr ⟨(HGraph.mem_compl.mp he).1,
                    fun h' => (HGraph.mem_compl.mp he).2 (hXY h')⟩))
              · exact Or.inr (Or.inr (Or.inl fun e he =>
                  h (HGraph.mem_compl.mpr ⟨(HGraph.mem_compl.mp he).1,
                    fun h' => (HGraph.mem_compl.mp he).2 (Finset.mem_union_left _ h')⟩)))
              · exfalso; apply hnotpar
                exact Or.inr (Or.inr (Or.inr (h.trans fun e he =>
                  HGraph.mem_compl.mpr ⟨(HGraph.mem_compl.mp he).1,
                    fun h' => (HGraph.mem_compl.mp he).2 (hXY h')⟩)))
          have hsub_c : ∀ P R : Finset (E ⊕ (V ⊕ V)), P ⊆ G'.edges → R ⊆ G'.edges →
              P ⊆ G'.compl R → R ⊆ G'.compl P := fun P R _ hR h e he =>
            HGraph.mem_compl.mpr ⟨hR he, fun h' => (HGraph.mem_compl.mp (h h')).2 he⟩
          have hQpar_c : G'.IsParallel Q (G'.compl (edgeSide' x y)) := by
            rcases hQpar with h | h | h | h
            · exact Or.inr (Or.inl (by rwa [G'.compl_compl (hside'_sub x y)]))
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (by rwa [G'.compl_compl (hside'_sub x y)])))
            · exact Or.inr (Or.inr (Or.inl h))
          have hp := hside'_par huv hxy
          rw [hside'_symm u v huv, hside'_symm x y hxy] at hp
          rcases hp with h | h | h | h
          · exact hBpar _ (hside'_sub x y) hQpar (Or.inl h)
          · have := hpar_flip _ (G'.compl_subset _) (hBpar _ (G'.compl_subset _) hQpar_c (Or.inl h))
            rwa [G'.compl_compl (hside'_sub x y)] at this
          · have h' := hsub_c _ _ (hside'_sub x y) (hside'_sub u v) h
            have := hpar_flip _ (G'.compl_subset _) (hBpar _ (G'.compl_subset _) hQpar_c (Or.inr h'))
            rwa [G'.compl_compl (hside'_sub x y)] at this
          · have h' := hsub_c _ _ (G'.compl_subset _) (hside'_sub u v) h
            rw [G'.compl_compl (hside'_sub x y)] at h'
            exact hBpar _ (hside'_sub x y) hQpar (Or.inr h')
        · -- `Q' = Q ∩ edgeSide' u v`: dual (apply to `G'.compl Q' = G'.compl Q ∪ edgeSide' v u`).
          have hpar_flip : ∀ Y, Y ⊆ G'.edges → G'.IsParallel (Q ∩ edgeSide' u v) Y →
              G'.IsParallel (Q ∩ edgeSide' u v) (G'.compl Y) := by
            intro Y hY h
            rcases h with h | h | h | h
            · exact Or.inr (Or.inl (by rwa [G'.compl_compl hY]))
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (by rwa [G'.compl_compl hY])))
            · exact Or.inr (Or.inr (Or.inl h))
          have hBpar : ∀ Y : Finset (E ⊕ (V ⊕ V)), Y ⊆ G'.edges →
              G'.IsParallel Q Y → (edgeSide' u v ⊆ Y ∨ Y ⊆ edgeSide' u v) →
              G'.IsParallel (Q ∩ edgeSide' u v) Y := by
            intro Y hY hQY hrel
            rcases hrel with hXY | hYX
            · exact Or.inl (Finset.inter_subset_right.trans hXY)
            · rcases hQY with h | h | h | h
              · exact Or.inl (Finset.inter_subset_left.trans h)
              · exact Or.inr (Or.inl (Finset.inter_subset_left.trans h))
              · exfalso; apply hnotpar
                exact Or.inr (Or.inr (Or.inl (h.trans hYX)))
              · exact Or.inr (Or.inr (Or.inr fun e he => by
                  rw [G'.compl_inter] at he
                  rcases Finset.mem_union.mp he with heQ | heX
                  · exact h heQ
                  · exact HGraph.mem_compl.mpr ⟨(HGraph.mem_compl.mp heX).1,
                      fun hy => (HGraph.mem_compl.mp heX).2 (hYX hy)⟩))
          have hsub_c : ∀ P R : Finset (E ⊕ (V ⊕ V)), P ⊆ G'.edges → R ⊆ G'.edges →
              P ⊆ G'.compl R → R ⊆ G'.compl P := fun P R _ hR h e he =>
            HGraph.mem_compl.mpr ⟨hR he, fun h' => (HGraph.mem_compl.mp (h h')).2 he⟩
          have hQpar_c : G'.IsParallel Q (G'.compl (edgeSide' x y)) := by
            rcases hQpar with h | h | h | h
            · exact Or.inr (Or.inl (by rwa [G'.compl_compl (hside'_sub x y)]))
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (by rwa [G'.compl_compl (hside'_sub x y)])))
            · exact Or.inr (Or.inr (Or.inl h))
          have hp := hside'_par huv hxy
          rw [hside'_symm u v huv, hside'_symm x y hxy] at hp
          rcases hp with h | h | h | h
          · exact hBpar _ (hside'_sub x y) hQpar (Or.inr h)
          · have := hpar_flip _ (G'.compl_subset _) (hBpar _ (G'.compl_subset _) hQpar_c (Or.inr h))
            rwa [G'.compl_compl (hside'_sub x y)] at this
          · have h' := hsub_c _ _ (hside'_sub x y) (hside'_sub u v) h
            have := hpar_flip _ (G'.compl_subset _) (hBpar _ (G'.compl_subset _) hQpar_c (Or.inl h'))
            rwa [G'.compl_compl (hside'_sub x y)] at this
          · have h' := hsub_c _ _ (G'.compl_subset _) (hside'_sub u v) h
            rw [G'.compl_compl (hside'_sub x y)] at h'
            exact hBpar _ (hside'_sub x y) hQpar (Or.inl h')
        · -- `Q' = edgeSide' u v`: parallel to every `edgeSide' x y`!
          have hp := hside'_par huv hxy
          rw [hside'_symm u v huv, hside'_symm x y hxy] at hp
          have hsub_c : ∀ P R : Finset (E ⊕ (V ⊕ V)), P ⊆ G'.edges → R ⊆ G'.edges →
              P ⊆ R → G'.compl R ⊆ G'.compl P := fun P R _ _ h e he =>
            HGraph.mem_compl.mpr ⟨(HGraph.mem_compl.mp he).1, fun h' => (HGraph.mem_compl.mp he).2 (h h')⟩
          rcases hp with h | h | h | h
          · exact Or.inr (Or.inr (Or.inr (hsub_c _ _ (hside'_sub x y) (hside'_sub u v) h)))
          · exact Or.inr (Or.inr (Or.inl (by
              have := hsub_c _ _ (G'.compl_subset _) (hside'_sub u v) h
              rwa [G'.compl_compl (hside'_sub x y)] at this)))
          · exact Or.inr (Or.inl (by
              have := hsub_c _ _ (hside'_sub x y) (G'.compl_subset _) h
              rwa [G'.compl_compl (hside'_sub u v)] at this))
          · exact Or.inl (by
              have := hsub_c _ _ (G'.compl_subset _) (G'.compl_subset _) h
              rwa [G'.compl_compl (hside'_sub u v), G'.compl_compl (hside'_sub x y)] at this)
    exact Finset.card_lt_card hssub
  -- Claim 1: `Q` crosses no edge of `T`.
  have hno_cross : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → G'.IsParallel Q (edgeSide' x y) := by
    by_contra hcr
    push Not at hcr
    obtain ⟨x, y, hxy, hnotpar⟩ := hcr
    -- Leaf edges cannot be crossed because `t₁, t₂` are internal, so leaf `edgeSide'` is a singleton!
    have hnot_leaf : ∀ a b : 𝒯.ι, 𝒯.tree.Adj a b → 𝒯.tree.degree a ≤ 1 →
        G'.IsParallel Q (edgeSide' a b) := by
      intro a b hab ha
      have ht1not : t₁ ∉ treeBranch 𝒯.tree b a := by
        rw [𝒯.treeBranch_of_leaf ha hab]; intro h; subst h; omega
      have ht2not : t₂ ∉ treeBranch 𝒯.tree b a := by
        rw [𝒯.treeBranch_of_leaf ha hab]; intro h; subst h; omega
      have hsing : edgeSide' a b = {Sum.inl (𝒯.leafVal a ha)} := by
        simp [edgeSide', ht1not, ht2not, 𝒯.edgeSide_leaf ha hab]
      rw [hsing]
      by_cases hm : Sum.inl (𝒯.leafVal a ha) ∈ Q
      · exact Or.inr (Or.inr (Or.inr fun e he => HGraph.mem_compl.mpr
          ⟨(HGraph.mem_compl.mp he).1, fun h => (HGraph.mem_compl.mp he).2 (Finset.mem_singleton.mp h ▸ hm)⟩))
      · exact Or.inr (Or.inl fun e he => HGraph.mem_compl.mpr
          ⟨hQ_sub he, fun h => hm (Finset.mem_singleton.mp h ▸ he)⟩)
    have hx_int : 2 ≤ 𝒯.tree.degree x := by
      by_contra hlt; exact hnotpar (hnot_leaf x y hxy (by omega))
    have hy_int : 2 ≤ 𝒯.tree.degree y := by
      by_contra hlt
      have hp := hnot_leaf y x hxy.symm (by omega)
      rw [hside'_symm x y hxy] at hp
      apply hnotpar
      rcases hp with h | h | h | h
      · exact Or.inr (Or.inl h)
      · rw [G'.compl_compl (hside'_sub x y)] at h; exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · rw [G'.compl_compl (hside'_sub x y)] at h; exact Or.inr (Or.inr (Or.inl h))
    -- Helper to contradict minimality of `Q` with a valid `Q'`.
    have hcontra_Q' : ∀ Q' : Finset (E ⊕ (V ⊕ V)), Valid Q' →
        (crossEdges Q').card < (crossEdges Q).card → False := fun Q' hV hlt => by
      have hle := hQmin Q' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hV.1, hV⟩)
      omega
    -- Case A: `t₁` and `t₂` lie on the same side of `x ~ y`.
    have hcase_same : ∀ a b : 𝒯.ι, 𝒯.tree.Adj a b → 2 ≤ 𝒯.tree.degree a → 2 ≤ 𝒯.tree.degree b →
        ¬ G'.IsParallel Q (edgeSide' a b) →
        t₁ ∈ treeBranch 𝒯.tree a b → t₂ ∈ treeBranch 𝒯.tree a b → False := by
      intro a b hab ha hb hnp ht1b ht2b
      have hX₁_in : X₁e ⊆ edgeSide' b a := fun e he =>
        Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [ite_eq_left ht1b]; exact he))
      have hX₂_in : X₂e ⊆ edgeSide' b a := fun e he =>
        Finset.mem_union_right _ (by rw [ite_eq_left ht2b]; exact he)
      have hpart : (Q ∩ edgeSide' a b) ∪ (G'.compl Q ∩ edgeSide' a b) = edgeSide' a b := by
        ext e; simp only [Finset.mem_union, Finset.mem_inter, HGraph.mem_compl]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro he; by_cases hQ : e ∈ Q <;> simp [he, hQ, hside'_sub a b he]
      have hdisj : Disjoint (Q ∩ edgeSide' a b) (G'.compl Q ∩ edgeSide' a b) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (HGraph.mem_compl.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      rcases hside'_wl a b hab ha hb _ _ hpart hdisj with hge | hge
      · -- (a) `Q ∪ edgeSide' a b` is valid and crosses fewer edges.
        have hsub := G'.lam_submodular Q (edgeSide' a b)
        have hV : Valid (Q ∪ edgeSide' a b) := by
          refine ⟨Finset.union_subset hQ_sub (hside'_sub a b),
            hQX₁.trans Finset.subset_union_left, ?_, by omega⟩
          intro e heX₂
          have hba := hX₂_in heX₂
          rw [hside'_symm a b hab] at hba
          exact HGraph.mem_compl.mpr ⟨(HGraph.mem_compl.mp hba).1,
            fun hu => (Finset.mem_union.mp hu).elim (HGraph.mem_compl.mp (hQX₂ heX₂)).2
              (HGraph.mem_compl.mp hba).2⟩
        exact hcontra_Q' _ hV (hdec_union a b hab hnp _ (Or.inl rfl))
      · -- (b) `Q ∩ edgeSide' b a` is valid and crosses fewer edges.
        have hsub := G'.lam_submodular (G'.compl Q) (edgeSide' a b)
        rw [G'.lam_compl] at hsub
        have hcup : G'.lam (G'.compl Q ∪ edgeSide' a b) = G'.lam (Q ∩ edgeSide' b a) := by
          rw [← G'.lam_compl (G'.compl Q ∪ edgeSide' a b), G'.compl_union, G'.compl_compl hQ_sub,
            ← hside'_symm a b hab]
        have hnp_ba : ¬ G'.IsParallel Q (edgeSide' b a) := by
          rw [hside'_symm a b hab]
          intro hp; apply hnp
          rcases hp with h | h | h | h
          · exact Or.inr (Or.inl h)
          · rw [G'.compl_compl (hside'_sub a b)] at h; exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · rw [G'.compl_compl (hside'_sub a b)] at h; exact Or.inr (Or.inr (Or.inl h))
        have hV : Valid (Q ∩ edgeSide' b a) := by
          refine ⟨Finset.inter_subset_left.trans hQ_sub, Finset.subset_inter hQX₁ hX₁_in, ?_, by omega⟩
          intro e heX₂
          exact HGraph.mem_compl.mpr ⟨(HGraph.mem_compl.mp (hQX₂ heX₂)).1,
            fun hi => (HGraph.mem_compl.mp (hQX₂ heX₂)).2 (Finset.mem_inter.mp hi).1⟩
        exact hcontra_Q' _ hV (hdec_union b a hab.symm hnp_ba _ (Or.inr (Or.inl rfl)))
    -- Case B: `t₁` and `t₂` lie on opposite sides of `x ~ y`.
    have hcase_opp : ∀ a b : 𝒯.ι, 𝒯.tree.Adj a b → 2 ≤ 𝒯.tree.degree a → 2 ≤ 𝒯.tree.degree b →
        ¬ G'.IsParallel Q (edgeSide' a b) →
        t₁ ∈ treeBranch 𝒯.tree b a → t₂ ∈ treeBranch 𝒯.tree a b → False := by
      intro a b hab ha hb hnp ht1a ht2b
      have hX₁_in : X₁e ⊆ edgeSide' a b := fun e he =>
        Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [ite_eq_left ht1a]; exact he))
      have hX₂_in : X₂e ⊆ edgeSide' b a := fun e he =>
        Finset.mem_union_right _ (by rw [ite_eq_left ht2b]; exact he)
      have hX₂_c : X₂e ⊆ G'.compl (edgeSide' a b) := by rwa [← hside'_symm a b hab]
      by_cases hle_ab : G'.lam (edgeSide' a b) ≤ G'.lam Q
      · exact hcontra_Q' (edgeSide' a b)
          ⟨hside'_sub a b, hX₁_in, hX₂_c, hle_ab.trans hQlam⟩
          (hdec_union a b hab hnp _ (Or.inr (Or.inr rfl)))
      · push Not at hle_ab
        by_cases hle_cup : G'.lam (Q ∪ edgeSide' a b) ≤ G'.lam Q
        · have hV : Valid (Q ∪ edgeSide' a b) := by
            refine ⟨Finset.union_subset hQ_sub (hside'_sub a b),
              hQX₁.trans Finset.subset_union_left, ?_, hle_cup.trans hQlam⟩
            intro e heX₂
            exact HGraph.mem_compl.mpr ⟨(HGraph.mem_compl.mp (hQX₂ heX₂)).1,
              fun hu => (Finset.mem_union.mp hu).elim (HGraph.mem_compl.mp (hQX₂ heX₂)).2
                (HGraph.mem_compl.mp (hX₂_c heX₂)).2⟩
          exact hcontra_Q' _ hV (hdec_union a b hab hnp _ (Or.inl rfl))
        · push Not at hle_cup
          -- Follow Korhonen's chain of inequalities:
          -- `λ(Q ∩ L(ab)) < λ(L(ab))` ⇒ `λ(Q̄ ∩ L(ab)) ≥ λ(L(ab)) > λ(Q)`
          -- ⇒ `λ(Q ∩ L(ba)) = λ(Q̄ ∪ L(ab)) < λ(L(ba))` ⇒ `λ(Q̄ ∩ L(ba)) ≥ λ(L(ba))`
          -- ⇒ `λ(Q ∩ L(ab)) = λ(Q̄ ∪ L(ba)) ≤ λ(Q)`!
          have hsub1 := G'.lam_submodular Q (edgeSide' a b)
          have h1 : G'.lam (Q ∩ edgeSide' a b) < G'.lam (edgeSide' a b) := by omega
          have hpart_ab : (Q ∩ edgeSide' a b) ∪ (G'.compl Q ∩ edgeSide' a b) = edgeSide' a b := by
            ext e; simp only [Finset.mem_union, Finset.mem_inter, HGraph.mem_compl]
            constructor
            · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
            · intro he; by_cases hQ : e ∈ Q <;> simp [he, hQ, hside'_sub a b he]
          have hdisj_ab : Disjoint (Q ∩ edgeSide' a b) (G'.compl Q ∩ edgeSide' a b) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            exact (HGraph.mem_compl.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
          have h2 : G'.lam (edgeSide' a b) ≤ G'.lam (G'.compl Q ∩ edgeSide' a b) :=
            (hside'_wl a b hab ha hb _ _ hpart_ab hdisj_ab).resolve_left (not_le.mpr h1)
          have hsub2 := G'.lam_submodular (G'.compl Q) (edgeSide' a b)
          rw [G'.lam_compl] at hsub2
          have hcup2 : G'.lam (G'.compl Q ∪ edgeSide' a b) = G'.lam (Q ∩ edgeSide' b a) := by
            rw [← G'.lam_compl (G'.compl Q ∪ edgeSide' a b), G'.compl_union, G'.compl_compl hQ_sub,
              ← hside'_symm a b hab]
          have hlam_ba : G'.lam (edgeSide' b a) = G'.lam (edgeSide' a b) := by
            rw [hside'_symm a b hab, G'.lam_compl]
          have h3 : G'.lam (Q ∩ edgeSide' b a) < G'.lam (edgeSide' b a) := by omega
          have hpart_ba : (Q ∩ edgeSide' b a) ∪ (G'.compl Q ∩ edgeSide' b a) = edgeSide' b a := by
            ext e; simp only [Finset.mem_union, Finset.mem_inter, HGraph.mem_compl]
            constructor
            · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
            · intro he; by_cases hQ : e ∈ Q <;> simp [he, hQ, hside'_sub b a he]
          have hdisj_ba : Disjoint (Q ∩ edgeSide' b a) (G'.compl Q ∩ edgeSide' b a) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            exact (HGraph.mem_compl.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
          have h4 : G'.lam (edgeSide' b a) ≤ G'.lam (G'.compl Q ∩ edgeSide' b a) :=
            (hside'_wl b a hab.symm hb ha _ _ hpart_ba hdisj_ba).resolve_left (not_le.mpr h3)
          have hsub3 := G'.lam_submodular (G'.compl Q) (edgeSide' b a)
          rw [G'.lam_compl] at hsub3
          have hcup3 : G'.lam (G'.compl Q ∪ edgeSide' b a) = G'.lam (Q ∩ edgeSide' a b) := by
            rw [← G'.lam_compl (G'.compl Q ∪ edgeSide' b a), G'.compl_union, G'.compl_compl hQ_sub,
              hside'_symm a b hab, G'.compl_compl (hside'_sub a b)]
          have h5 : G'.lam (Q ∩ edgeSide' a b) ≤ G'.lam Q := by omega
          have hV : Valid (Q ∩ edgeSide' a b) := by
            refine ⟨Finset.inter_subset_left.trans hQ_sub, Finset.subset_inter hQX₁ hX₁_in, ?_,
              h5.trans hQlam⟩
            intro e heX₂
            exact HGraph.mem_compl.mpr ⟨(HGraph.mem_compl.mp (hQX₂ heX₂)).1,
              fun hi => (HGraph.mem_compl.mp (hQX₂ heX₂)).2 (Finset.mem_inter.mp hi).1⟩
          exact hcontra_Q' _ hV (hdec_union a b hab hnp _ (Or.inr (Or.inl rfl)))
    have hnp_yx : ¬ G'.IsParallel Q (edgeSide' y x) := by
      rw [hside'_symm x y hxy]
      intro hp; apply hnotpar
      rcases hp with h | h | h | h
      · exact Or.inr (Or.inl h)
      · rw [G'.compl_compl (hside'_sub x y)] at h; exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · rw [G'.compl_compl (hside'_sub x y)] at h; exact Or.inr (Or.inr (Or.inl h))
    rcases mem_treeBranch_or_symm hT hxy t₁ with ht1y | ht1x <;>
      rcases mem_treeBranch_or_symm hT hxy t₂ with ht2y | ht2x
    · exact hcase_same x y hxy hx_int hy_int hnotpar ht1y ht2y
    · exact hcase_opp y x hxy.symm hy_int hx_int hnp_yx ht1y ht2x
    · exact hcase_opp x y hxy hx_int hy_int hnotpar ht1x ht2y
    · exact hcase_same y x hxy.symm hy_int hx_int hnp_yx ht1x ht2x
  -- Read off `(C, D) = (V_{G'}(Q), V_{G'}(Q̄))`.
  let C := G'.edgeVerts Q
  let D := G'.edgeVerts (G'.compl Q)
  obtain ⟨hCD_cov, hCD_cut⟩ := G'.primal_cut_of_sep hQ_sub
  rw [hG'_verts] at hCD_cov
  rw [hG'_primal] at hCD_cut
  refine ⟨C, D, hCD_cov, hCD_cut, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact HGraph.mem_edgeVerts.mpr ⟨Sum.inr (Sum.inl v),
      hQX₁ (Finset.mem_image_of_mem _ hv), Finset.mem_singleton_self v⟩
  · intro v hv
    exact HGraph.mem_edgeVerts.mpr ⟨Sum.inr (Sum.inr v),
      hQX₂ (Finset.mem_image_of_mem _ hv), Finset.mem_singleton_self v⟩
  · rw [← G'.bd_eq_inter hQ_sub]
    exact hQlam
  · intro x y hxy
    have hsub_c : ∀ P R : Finset (E ⊕ (V ⊕ V)), P ⊆ G'.edges → R ⊆ G'.edges →
        P ⊆ R → G'.compl R ⊆ G'.compl P := fun P R _ _ h e he =>
      HGraph.mem_compl.mpr ⟨(HGraph.mem_compl.mp he).1, fun h' => (HGraph.mem_compl.mp he).2 (h h')⟩
    have hp := hno_cross x y hxy
    rw [← hside'_verts x y hxy, ← hside'_verts y x hxy.symm, hside'_symm x y hxy]
    rcases hp with h | h | h | h
    · exact Or.inl ⟨G'.edgeVerts_mono h, G'.edgeVerts_mono (hsub_c _ _ hQ_sub (hside'_sub x y) h)⟩
    · exact Or.inr (Or.inl ⟨G'.edgeVerts_mono h,
        by have := hsub_c _ _ hQ_sub (G'.compl_subset _) h
           rw [G'.compl_compl (hside'_sub x y)] at this
           exact G'.edgeVerts_mono this⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G'.edgeVerts_mono h,
        by have := hsub_c _ _ (G'.compl_subset Q) (hside'_sub x y) h
           rw [G'.compl_compl hQ_sub] at this
           exact G'.edgeVerts_mono this⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨G'.edgeVerts_mono h,
        by have := hsub_c _ _ (G'.compl_subset Q) (G'.compl_subset _) h
           rw [G'.compl_compl hQ_sub, G'.compl_compl (hside'_sub x y)] at this
           exact G'.edgeVerts_mono this⟩))

end SuperbranchDecomp

end MinorDecomp
