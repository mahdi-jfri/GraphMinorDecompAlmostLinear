module

public import MinorDecomp.Lean.SBDSplitFamily
public import MinorDecomp.Lean.TDToSBDMath
import MinorDecomp.Wram.FastArithHook

/-!
# The conditions of `IsDerivedFromTD`, kept through splits (Main Lemma 4.2)

The program of Main Lemma 4.2 (Korhonen, arXiv:2411.02658v1) starts from a
star whose center holds every leaf and then splits the center, once for each branching node of
`T'` other than the center (Lemma 8.2). This file holds the facts about superbranch decompositions
that the program needs.

* `isSplitOf_edgeSide_eq` and `isSplitOf_edgeSide_new`: how the leaf sets on the two sides of an
  edge change across a split.
* `EdgeSepOK` and `NodeSepOK`: the two conditions of `IsDerivedFromTD`, stated with leaf sets.
  `edgeSepOK_split` and `nodeSepOK_split` move them across a split.
* `isDerivedFromTD_of_sepOK`: the two conditions on every edge and every internal node give
  `IsDerivedFromTD`, which `td_to_sbd_unbreakable` turns into the conclusion of the lemma.
-/

public section

namespace MinorDecomp

open Finset

namespace SuperbranchDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : HGraph V E}

/-- Across a contraction, the leaf of a hyperedge maps to its leaf. -/
private lemma IsContractedOf.lmap_symm_eq {𝒯 𝒯' : SuperbranchDecomp G} {tC tR : 𝒯'.ι} {t : 𝒯.ι}
    {π : 𝒯'.ι → 𝒯.ι} (hc : IsContractedOf 𝒯 𝒯' tC tR t π) {e : E} (he : e ∈ G.edges) :
    (𝒯.lmap.symm ⟨e, he⟩).1 = π (𝒯'.lmap.symm ⟨e, he⟩).1 := by
  let ℓ' := 𝒯'.lmap.symm ⟨e, he⟩
  have hℓ'neC : ℓ'.1 ≠ tC := fun h => by have := hc.deg_u; have := ℓ'.2; rw [h] at this; wr_omega
  have hℓ'neR : ℓ'.1 ≠ tR := fun h => by have := hc.deg_v; have := ℓ'.2; rw [h] at this; wr_omega
  have hdeg_pi : 𝒯.tree.degree (π ℓ'.1) ≤ 1 := by
    rw [isContractedOf_deg_eq hc hℓ'neC hℓ'neR]; exact ℓ'.2
  have hval_pi : 𝒯.leafVal (π ℓ'.1) hdeg_pi = e := by
    rw [hc.leaf_eq ℓ'.1 ℓ'.2 hdeg_pi]
    change (𝒯'.lmap (𝒯'.lmap.symm ⟨e, he⟩)).1 = e
    simp
  have : 𝒯.lmap ⟨π ℓ'.1, hdeg_pi⟩ = ⟨e, he⟩ := Subtype.ext hval_pi
  exact congrArg Subtype.val ((𝒯.lmap.symm_apply_eq).mpr this.symm)

/-- Across a split, an edge other than the new one keeps the leaf sets of its sides. -/
lemma isSplitOf_edgeSide_eq {𝒯' 𝒯 : SuperbranchDecomp G} {t : 𝒯.ι} {C : Finset 𝒯.ι}
    {tC tR : 𝒯'.ι} {π : 𝒯'.ι → 𝒯.ι} (hSp : IsSplitOf 𝒯' 𝒯 t C tC tR π) {x y : 𝒯'.ι}
    (hxy : 𝒯'.tree.Adj x y) (hne : π x ≠ π y) : 𝒯'.edgeSide x y = 𝒯.edgeSide (π x) (π y) := by
  have hc := hSp.contracted
  have hcg : IsContractedGraph 𝒯'.tree 𝒯.tree tC tR t π :=
    ⟨hc.adj_uv, hc.map_u, hc.map_v, hc.map_surj, hc.map_inj_outside, hc.adj_iff⟩
  ext e
  rw [𝒯'.mem_edgeSide, 𝒯.mem_edgeSide]
  constructor
  · rintro ⟨he, hbr⟩
    refine ⟨he, ?_⟩
    rw [hc.lmap_symm_eq he]
    exact (hcg.mem_treeBranch_iff (𝒯'.isTree_of_nonempty ⟨x⟩) hxy.symm (Ne.symm hne) _).mpr hbr
  · rintro ⟨he, hbr⟩
    refine ⟨he, ?_⟩
    rw [hc.lmap_symm_eq he] at hbr
    exact (hcg.mem_treeBranch_iff (𝒯'.isTree_of_nonempty ⟨x⟩) hxy.symm (Ne.symm hne) _).mp hbr

/-- Across a split, the leaves on the side of the new node `tC` are the leaves of the branches in
`C`. -/
lemma isSplitOf_edgeSide_new {𝒯' 𝒯 : SuperbranchDecomp G} {t : 𝒯.ι} {C : Finset 𝒯.ι}
    {tC tR : 𝒯'.ι} {π : 𝒯'.ι → 𝒯.ι} (hSp : IsSplitOf 𝒯' 𝒯 t C tC tR π) :
    𝒯'.edgeSide tC tR = C.biUnion (fun s => 𝒯.edgeSide s t) := by
  have hc := hSp.contracted
  have hcg : IsContractedGraph 𝒯'.tree 𝒯.tree tC tR t π :=
    ⟨hc.adj_uv, hc.map_u, hc.map_v, hc.map_surj, hc.map_inj_outside, hc.adj_iff⟩
  have hSG : IsSplitGraph 𝒯.tree 𝒯'.tree t (C : Set 𝒯.ι) tC tR π :=
    ⟨hcg, fun s hs hne => hSp.nbrs_tC s hs hne,
      fun s hs hne h => (Finset.mem_sdiff.mp (hSp.nbrs_tR s hs hne)).2 h⟩
  have hT : 𝒯.tree.IsTree := 𝒯.isTree_of_nonempty ⟨t⟩
  ext e
  rw [𝒯'.mem_edgeSide, mem_biUnion]
  constructor
  · rintro ⟨he, hbr⟩
    let ℓ' := 𝒯'.lmap.symm ⟨e, he⟩
    have hℓ'neC : ℓ'.1 ≠ tC := fun h => by have := hc.deg_u; have := ℓ'.2; rw [h] at this; wr_omega
    have hℓ'neR : ℓ'.1 ≠ tR := fun h => by have := hc.deg_v; have := ℓ'.2; rw [h] at this; wr_omega
    obtain ⟨s, -, hsC, hπ⟩ := (hSG.mem_treeBranch_new_edge hT ℓ'.1 hℓ'neC hℓ'neR).mp hbr
    refine ⟨s, hsC, 𝒯.mem_edgeSide.mpr ⟨he, ?_⟩⟩
    rw [hc.lmap_symm_eq he]
    exact hπ
  · rintro ⟨s, hsC, hes⟩
    obtain ⟨he, hbr⟩ := 𝒯.mem_edgeSide.mp hes
    refine ⟨he, ?_⟩
    let ℓ' := 𝒯'.lmap.symm ⟨e, he⟩
    have hℓ'neC : ℓ'.1 ≠ tC := fun h => by have := hc.deg_u; have := ℓ'.2; rw [h] at this; wr_omega
    have hℓ'neR : ℓ'.1 ≠ tR := fun h => by have := hc.deg_v; have := ℓ'.2; rw [h] at this; wr_omega
    have hts : 𝒯.tree.Adj t s := (𝒯.mem_nbr).mp (hSp.C_sub hsC)
    rw [hc.lmap_symm_eq he] at hbr
    exact (hSG.mem_treeBranch_new_edge hT ℓ'.1 hℓ'neC hℓ'neR).mpr ⟨s, hts, hsC, hbr⟩

omit [DecidableEq V] in
/-- A leaf lies on a side of an edge exactly when its hyperedge is in the leaf set of that side. -/
private lemma leaf_mem_treeBranch_iff (𝒯 : SuperbranchDecomp G) {ℓ : 𝒯.ι} (hℓ : 𝒯.tree.degree ℓ ≤ 1)
    (c u : 𝒯.ι) : ℓ ∈ treeBranch 𝒯.tree c u ↔ 𝒯.leafVal ℓ hℓ ∈ 𝒯.edgeSide u c := by
  rw [𝒯.mem_edgeSide]
  have hsymm : (𝒯.lmap.symm ⟨𝒯.leafVal ℓ hℓ, 𝒯.leafVal_mem ℓ hℓ⟩).1 = ℓ := by
    change (𝒯.lmap.symm (𝒯.lmap ⟨ℓ, hℓ⟩)).1 = ℓ
    simp
  constructor
  · intro h
    exact ⟨𝒯.leafVal_mem ℓ hℓ, by rw [hsymm]; exact h⟩
  · rintro ⟨_, h⟩
    rwa [hsymm] at h

end SuperbranchDecomp

/-! ## The two conditions of `IsDerivedFromTD`, with leaf sets -/

section Sep

variable {G : Graph} {D : TreeDecomp} (att : ℕ → Fin D.k)

/-- The edge condition of `IsDerivedFromTD` at the edge `x ~ y`. -/
@[expose] def EdgeSepOK (𝒯 : SuperbranchDecomp (HGraph.ofGraphNat G)) (x y : 𝒯.ι) : Prop :=
  𝒯.tree.degree x ≤ 1 ∨ 𝒯.tree.degree y ≤ 1 ∨
    ∃ a b : Fin D.k, D.tree.Adj a b ∧ (∀ e ∈ 𝒯.edgeSide x y, att e ∈ treeBranch D.tree b a) ∧
      (∀ e ∈ 𝒯.edgeSide y x, att e ∈ treeBranch D.tree a b)

/-- The node condition of `IsDerivedFromTD` at the node `t` with label `l`: every walk of `T`
between leaves on different sides of `t` passes through `l`. -/
@[expose] def NodeSepOK (𝒯 : SuperbranchDecomp (HGraph.ofGraphNat G)) (t : 𝒯.ι) (l : Fin D.k) : Prop :=
  ∀ s₁ s₂, 𝒯.tree.Adj t s₁ → 𝒯.tree.Adj t s₂ → s₁ ≠ s₂ →
    ∀ e₁ ∈ 𝒯.edgeSide s₁ t, ∀ e₂ ∈ 𝒯.edgeSide s₂ t, ∀ p : D.tree.Walk (att e₁) (att e₂),
      l ∈ p.support

variable {att}

lemma EdgeSepOK.symm {𝒯 : SuperbranchDecomp (HGraph.ofGraphNat G)} {x y : 𝒯.ι}
    (h : EdgeSepOK att 𝒯 x y) : EdgeSepOK att 𝒯 y x := by
  rcases h with h | h | ⟨a, b, hab, h1, h2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨b, a, hab.symm, h2, h1⟩)

variable {𝒯' 𝒯 : SuperbranchDecomp (HGraph.ofGraphNat G)} {t : 𝒯.ι} {C : Finset 𝒯.ι}
  {tC tR : 𝒯'.ι} {π : 𝒯'.ι → 𝒯.ι}

/-- An old edge keeps the edge condition across a split. -/
lemma edgeSepOK_split (hSp : SuperbranchDecomp.IsSplitOf 𝒯' 𝒯 t C tC tR π) {x y : 𝒯'.ι}
    (hxy : 𝒯'.tree.Adj x y) (hne : π x ≠ π y) (h : EdgeSepOK att 𝒯 (π x) (π y)) :
    EdgeSepOK att 𝒯' x y := by
  have hc := hSp.contracted
  have hdeg : ∀ z : 𝒯'.ι, 𝒯.tree.degree (π z) ≤ 1 → 𝒯'.tree.degree z ≤ 1 := by
    intro z hz
    by_cases hzC : z = tC
    · rw [hzC, hc.map_u] at hz; have := hSp.deg_t; wr_omega
    by_cases hzR : z = tR
    · rw [hzR, hc.map_v] at hz; have := hSp.deg_t; wr_omega
    rwa [← isContractedOf_deg_eq hc hzC hzR]
  rcases h with h | h | ⟨a, b, hab, h1, h2⟩
  · exact Or.inl (hdeg x h)
  · exact Or.inr (Or.inl (hdeg y h))
  · refine Or.inr (Or.inr ⟨a, b, hab, ?_, ?_⟩)
    · rw [SuperbranchDecomp.isSplitOf_edgeSide_eq hSp hxy hne]; exact h1
    · rw [SuperbranchDecomp.isSplitOf_edgeSide_eq hSp hxy.symm (Ne.symm hne)]; exact h2

/-- A node other than the two ends of the new edge keeps the node condition across a split. -/
lemma nodeSepOK_split (hSp : SuperbranchDecomp.IsSplitOf 𝒯' 𝒯 t C tC tR π) {x : 𝒯'.ι}
    (hxC : x ≠ tC) (hxR : x ≠ tR) {l : Fin D.k} (h : NodeSepOK att 𝒯 (π x) l) :
    NodeSepOK att 𝒯' x l := by
  have hc := hSp.contracted
  have hpi_ne : ∀ s : 𝒯'.ι, 𝒯'.tree.Adj x s → π s ≠ π x := by
    intro s hs heq
    rcases hc.map_inj_outside s x heq with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact hs.ne h.symm
    · exact hxR h
    · exact hxC h
  have hadj : ∀ s : 𝒯'.ι, 𝒯'.tree.Adj x s → 𝒯.tree.Adj (π x) (π s) := by
    intro s hs
    have hne := hpi_ne s hs
    exact (hc.adj_iff x s).mpr (Or.inl ⟨hs, fun h => by
      rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hxC h1
      · exact hxR h1⟩)
  intro s₁ s₂ h₁ h₂ hne e₁ he₁ e₂ he₂ p
  have hes : ∀ s, 𝒯'.tree.Adj x s → 𝒯'.edgeSide s x = 𝒯.edgeSide (π s) (π x) := fun s hs =>
    SuperbranchDecomp.isSplitOf_edgeSide_eq hSp hs.symm (hpi_ne s hs)
  by_cases hπ : π s₁ = π s₂
  · exfalso
    have hd := 𝒯'.edgeSide_disjoint_of_ne h₁ h₂ hne
    rw [hes s₁ h₁] at he₁ hd
    rw [hes s₂ h₂, ← hπ] at hd
    exact Finset.disjoint_left.mp hd he₁ he₁
  · rw [hes s₁ h₁] at he₁
    rw [hes s₂ h₂] at he₂
    exact h (π s₁) (π s₂) (hadj s₁ h₁) (hadj s₂ h₂) hπ e₁ he₁ e₂ he₂ p

/-- The two conditions on every edge and at every internal node give `IsDerivedFromTD`, with each
leaf labeled by its attachment node and each internal node by `lab`. -/
theorem isDerivedFromTD_of_sepOK {𝒯 : SuperbranchDecomp (HGraph.ofGraphNat G)}
    (lab : 𝒯.ι → Fin D.k)
    (hatt : ∀ e ∈ (HGraph.ofGraphNat G).edges, (HGraph.ofGraphNat G).inc e ⊆ D.bag (att e))
    (hE : ∀ x y, 𝒯.tree.Adj x y → EdgeSepOK att 𝒯 x y)
    (hN : ∀ t, 2 ≤ 𝒯.tree.degree t → NodeSepOK att 𝒯 t (lab t)) :
    SuperbranchDecomp.IsDerivedFromTD G D 𝒯
      (fun t => if h : 𝒯.tree.degree t ≤ 1 then att (𝒯.leafVal t h) else lab t) := by
  refine ⟨fun ℓ hℓ => ?_, fun x y hxy => ?_, fun t s₁ s₂ ht h₁ h₂ hne ℓ₁ ℓ₂ hℓ₁ hℓ₂ hb₁ hb₂ p hp => ?_⟩
  · simp only [hℓ, ↓reduceDIte]
    exact hatt _ (𝒯.leafVal_mem ℓ hℓ)
  · rcases hE x y hxy with h | h | ⟨a, b, hab, h1, h2⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · refine Or.inr ⟨a, b, hab, fun ℓ hℓ hbr => ?_, fun ℓ hℓ hbr => ?_⟩
      · simp only [hℓ, ↓reduceDIte]
        exact h1 _ ((𝒯.leaf_mem_treeBranch_iff hℓ y x).mp hbr)
      · simp only [hℓ, ↓reduceDIte]
        exact h2 _ ((𝒯.leaf_mem_treeBranch_iff hℓ x y).mp hbr)
  · have ht' : ¬ 𝒯.tree.degree t ≤ 1 := by wr_omega
    have hl : (if h : 𝒯.tree.degree t ≤ 1 then att (𝒯.leafVal t h) else lab t) = lab t := by
      simp only [ht', ↓reduceDIte]
    have key : ∀ (a b : Fin D.k), a = att (𝒯.leafVal ℓ₁ hℓ₁) → b = att (𝒯.leafVal ℓ₂ hℓ₂) →
        ∀ q : D.tree.Walk a b, lab t ∈ q.support := by
      rintro a b rfl rfl q
      exact hN t ht s₁ s₂ h₁ h₂ hne _ ((𝒯.leaf_mem_treeBranch_iff hℓ₁ t s₁).mp hb₁)
        _ ((𝒯.leaf_mem_treeBranch_iff hℓ₂ t s₂).mp hb₂) q
    rw [hl]
    exact key _ _ (by simp only [hℓ₁, ↓reduceDIte]) (by simp only [hℓ₂, ↓reduceDIte]) p

end Sep

end MinorDecomp
