module

public import MinorDecomp.Lean.Tangle
public import MinorDecomp.Lean.SBDMath
import MinorDecomp.Lean.SmallAdhesionTwo
public import MinorDecomp.Lean.SBDTreeMath
import MinorDecomp.Wram.FastArithHook

/-!
# One contraction of Main Lemma 4.6 (Korhonen, Section 12)

The program of Main Lemma 4.6 (`the:highlevel:decreaseadhesion`) contracts, one at a time, the
internal edges of a superbranch decomposition `𝒯` whose adhesions have at least `k` vertices.
This file proves that one such contraction keeps the two properties that the proof of Main
Lemma 4.6 needs (`IsContractedOf.preserves`):

* every internal separation is mixed-`k`-well-linked, and
* every torso is `k`-tangle-unbreakable.

Korhonen proves the second property once at the end, by applying Lemma 12.1 to the part of `𝒯`
that was contracted into one node. We prove it for each contraction instead, which needs
Lemma 12.1 only for two internal nodes (`HGraph.isTangleUnbreakable_of_contractSet`). Let `𝒯'`
be `𝒯` with the edge `uv` contracted into the node `w`, and let `X` be the edges of `torso(w)`
that come from `u`. Then `torso(w) ◁ X` is `torso(v)` with new names for its edges, and
`torso(w) ◁ X̄` is `torso(u)` (`isTangleUnbreakable_contract_side`). The torso of any other node
is the torso of the same node of `𝒯` with new names (`isTangleUnbreakable_torso_other`).
-/

public section

namespace MinorDecomp

namespace SuperbranchDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : HGraph V E}

namespace IsContractedOf

variable {𝒯' 𝒯 : SuperbranchDecomp G} {u v : 𝒯.ι} {w : 𝒯'.ι} {π : 𝒯.ι → 𝒯'.ι}

lemma toGraph (h : IsContractedOf 𝒯' 𝒯 u v w π) : IsContractedGraph 𝒯.tree 𝒯'.tree u v w π :=
  ⟨h.adj_uv, h.map_u, h.map_v, h.map_surj, h.map_inj_outside, h.adj_iff⟩

/-- The contraction of `uv` is also the contraction of `vu`. -/
lemma symm (h : IsContractedOf 𝒯' 𝒯 u v w π) : IsContractedOf 𝒯' 𝒯 v u w π where
  adj_uv := h.adj_uv.symm
  deg_u := h.deg_v
  deg_v := h.deg_u
  deg_w := h.deg_w
  map_u := h.map_v
  map_v := h.map_u
  map_surj := h.map_surj
  map_inj_outside x y hxy := by
    rcases h.map_inj_outside x y hxy with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl h')
  adj_iff x y := by
    rw [h.adj_iff x y, or_comm (a := x = u ∧ y = v), or_comm (a := 𝒯.tree.Adj u y),
      or_comm (a := 𝒯.tree.Adj u x)]
  leaf_eq := h.leaf_eq
  adh_eq := h.adh_eq

lemma ne_w (h : IsContractedOf 𝒯' 𝒯 u v w π) {x : 𝒯.ι} (hu : x ≠ u) (hv : x ≠ v) :
    π x ≠ w := fun hx => ((h.toGraph.map_eq_w_iff x).mp hx).elim hu hv

/-- A node other than `u` and `v` keeps its neighbors, renamed by `π`. -/
lemma nbr_other (h : IsContractedOf 𝒯' 𝒯 u v w π) {x : 𝒯.ι} (hu : x ≠ u) (hv : x ≠ v) :
    𝒯'.tree.neighborFinset (π x) = (𝒯.tree.neighborFinset x).image π := by
  ext y'
  obtain ⟨y, rfl⟩ := h.map_surj y'
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
  constructor
  · intro hadj
    rcases (h.adj_iff x y).mp hadj with ⟨hxy, _⟩ | ⟨hxw, _, _⟩ | ⟨hyw, hux | hvx, _⟩
    · exact ⟨y, 𝒯.mem_nbr.mpr hxy, rfl⟩
    · exact absurd hxw (h.ne_w hu hv)
    · exact ⟨u, 𝒯.mem_nbr.mpr hux.symm, by rw [h.map_u, hyw]⟩
    · exact ⟨v, 𝒯.mem_nbr.mpr hvx.symm, by rw [h.map_v, hyw]⟩
  · rintro ⟨y₀, hy₀, hπ⟩
    rw [← hπ]
    refine (h.adj_iff x y₀).mpr (Or.inl ⟨𝒯.mem_nbr.mp hy₀, ?_⟩)
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact hu rfl
    · exact hv rfl

/-- On the neighbors of a node other than `u` and `v`, the map `π` is one-to-one, because no
node is adjacent to both `u` and `v` in a tree. -/
lemma injOn_nbr (h : IsContractedOf 𝒯' 𝒯 u v w π) {x : 𝒯.ι} :
    Set.InjOn π (𝒯.tree.neighborFinset x) := by
  intro a ha b hb hab
  have hT := 𝒯.isTree_of_adj h.adj_uv
  rw [Finset.mem_coe, 𝒯.mem_nbr] at ha hb
  rcases h.map_inj_outside a b hab with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h'
  · exact (IsContractedGraph.no_common_nbr hT h.adj_uv ha.symm hb.symm).elim
  · exact (IsContractedGraph.no_common_nbr hT h.adj_uv hb.symm ha.symm).elim

lemma degree_other (h : IsContractedOf 𝒯' 𝒯 u v w π) {x : 𝒯.ι} (hu : x ≠ u) (hv : x ≠ v) :
    𝒯'.tree.degree (π x) = 𝒯.tree.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    h.nbr_other hu hv, Finset.card_image_of_injOn h.injOn_nbr]

/-- A node of `𝒯` is internal when its image is internal. -/
lemma two_le_degree (h : IsContractedOf 𝒯' 𝒯 u v w π) {x : 𝒯.ι}
    (hx : 2 ≤ 𝒯'.tree.degree (π x)) : 2 ≤ 𝒯.tree.degree x := by
  by_cases hu : x = u
  · exact hu ▸ h.deg_u
  by_cases hv : x = v
  · exact hv ▸ h.deg_v
  rwa [h.degree_other hu hv] at hx

/-- The neighbors of the new node `w` are the neighbors of `u` and `v` other than `u` and `v`. -/
lemma nbr_w (h : IsContractedOf 𝒯' 𝒯 u v w π) :
    𝒯'.tree.neighborFinset w = ((𝒯.tree.neighborFinset u).erase v).image π ∪
      ((𝒯.tree.neighborFinset v).erase u).image π := by
  ext y'
  obtain ⟨y, rfl⟩ := h.map_surj y'
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · intro hadj
    rw [← h.map_u] at hadj
    rcases (h.adj_iff u y).mp hadj with ⟨huy, hnot⟩ | ⟨_, huy | hvy, hyw⟩ | ⟨_, _, huw⟩
    · refine Or.inl ⟨y, Finset.mem_erase.mpr ⟨fun hyv => hnot (Or.inl ⟨rfl, hyv⟩), ?_⟩, rfl⟩
      exact 𝒯.mem_nbr.mpr huy
    · refine Or.inl ⟨y, Finset.mem_erase.mpr ⟨fun hyv => hyw ?_, 𝒯.mem_nbr.mpr huy⟩, rfl⟩
      rw [hyv, h.map_v]
    · refine Or.inr ⟨y, Finset.mem_erase.mpr ⟨fun hyu => hyw ?_, 𝒯.mem_nbr.mpr hvy⟩, rfl⟩
      rw [hyu, h.map_u]
    · exact absurd h.map_u huw
  · have hT := 𝒯.isTree_of_adj h.adj_uv
    rintro (⟨s, hs, hπ⟩ | ⟨s, hs, hπ⟩) <;> rw [← hπ] <;>
      obtain ⟨hsne, hs⟩ := Finset.mem_erase.mp hs <;> rw [𝒯.mem_nbr] at hs
    · rw [← h.map_u]
      exact h.toGraph.adj_of_ne hs (by rw [h.map_u]; exact (h.ne_w hs.ne.symm hsne).symm)
    · rw [← h.map_v]
      exact h.toGraph.adj_of_ne hs (by rw [h.map_v]; exact (h.ne_w hsne hs.ne.symm).symm)

lemma disjoint_sides (h : IsContractedOf 𝒯' 𝒯 u v w π) :
    Disjoint (((𝒯.tree.neighborFinset u).erase v).image π)
      (((𝒯.tree.neighborFinset v).erase u).image π) := by
  rw [Finset.disjoint_left]
  intro y hya hyb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hya
  obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hyb
  obtain ⟨hav, ha⟩ := Finset.mem_erase.mp ha
  obtain ⟨hbu, hb⟩ := Finset.mem_erase.mp hb
  rw [𝒯.mem_nbr] at ha hb
  have hT := 𝒯.isTree_of_adj h.adj_uv
  rcases h.map_inj_outside b a hab with rfl | ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact IsContractedGraph.no_common_nbr hT h.adj_uv ha hb
  · exact hbu rfl
  · exact ha.ne rfl

private lemma sdiff_side (h : IsContractedOf 𝒯' 𝒯 u v w π) :
    𝒯'.tree.neighborFinset w \ ((𝒯.tree.neighborFinset u).erase v).image π =
      ((𝒯.tree.neighborFinset v).erase u).image π := by
  rw [h.nbr_w, Finset.union_sdiff_cancel_left h.disjoint_sides]

/-- Contraction keeps the side of every edge that is not contracted. -/
lemma edgeSide_eq (h : IsContractedOf 𝒯' 𝒯 u v w π) {x y : 𝒯.ι} (hxy : 𝒯.tree.Adj x y)
    (hne : π x ≠ π y) : 𝒯'.edgeSide (π x) (π y) = 𝒯.edgeSide x y := by
  have hT := 𝒯.isTree_of_adj hxy
  ext e
  rw [mem_edgeSide, mem_edgeSide]
  refine exists_congr fun he => ?_
  wr_set ℓ := 𝒯.lmap.symm ⟨e, he⟩
  have hℓu : ℓ.1 ≠ u := fun h' => by have := ℓ.2; rw [h'] at this; have := h.deg_u; wr_omega
  have hℓv : ℓ.1 ≠ v := fun h' => by have := ℓ.2; rw [h'] at this; have := h.deg_v; wr_omega
  have hℓ' : 𝒯'.tree.degree (π ℓ.1) ≤ 1 := by rw [h.degree_other hℓu hℓv]; exact ℓ.2
  have hsymm : (𝒯'.lmap.symm ⟨e, he⟩).1 = π ℓ.1 := by
    have hval : 𝒯'.lmap ⟨π ℓ.1, hℓ'⟩ = ⟨e, he⟩ := by
      refine Subtype.ext ?_
      change 𝒯'.leafVal (π ℓ.1) hℓ' = e
      rw [h.leaf_eq ℓ.1 ℓ.2 hℓ']
      change (𝒯.lmap ℓ).1 = e
      rw [Equiv.apply_symm_apply]
    exact congrArg Subtype.val ((𝒯'.lmap.symm_apply_eq).mpr hval.symm)
  rw [hsymm]
  exact h.toGraph.mem_treeBranch_iff hT hxy.symm hne.symm ℓ.1

/-- The edges of `torso(w)` that come from `u` expand to the side of `u` at the edge `uv`. -/
private lemma expandTorso_side (h : IsContractedOf 𝒯' 𝒯 u v w π) :
    𝒯'.expandTorso w (((𝒯.tree.neighborFinset u).erase v).image π) = 𝒯.edgeSide u v := by
  have hsub : ((𝒯.tree.neighborFinset u).erase v).image π ⊆ 𝒯'.tree.neighborFinset w := by
    rw [h.nbr_w]; exact Finset.subset_union_left
  have hu : 2 ≤ 𝒯.tree.degree u := h.deg_u
  have hside : 𝒯.edgeSide u v = 𝒯.expandTorso u ((𝒯.tree.neighborFinset u).erase v) := by
    have hc := 𝒯.expandTorso_compl hu
      (A := {v}) (Finset.singleton_subset_iff.mpr (𝒯.mem_nbr.mpr h.adj_uv))
    have hcompl : (𝒯.torso u).compl {v} = (𝒯.tree.neighborFinset u).erase v :=
      Finset.sdiff_singleton_eq_erase _ _
    have hsingle : 𝒯.expandTorso u {v} = 𝒯.edgeSide v u := by
      unfold expandTorso
      rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (𝒯.mem_nbr.mpr h.adj_uv)),
        Finset.singleton_biUnion]
    rw [hcompl, hsingle] at hc
    rw [hc, 𝒯.edgeSide_symm h.adj_uv.symm]
  rw [hside]
  unfold expandTorso
  rw [Finset.inter_eq_left.mpr hsub, Finset.image_biUnion,
    Finset.inter_eq_left.mpr (Finset.erase_subset _ _)]
  refine Finset.biUnion_congr rfl fun s hs => ?_
  obtain ⟨hsv, hs⟩ := Finset.mem_erase.mp hs
  rw [𝒯.mem_nbr] at hs
  have hne : π s ≠ π u := by rw [h.map_u]; exact h.ne_w hs.ne.symm hsv
  rw [← h.edgeSide_eq hs.symm hne, h.map_u]

private lemma bd_side (h : IsContractedOf 𝒯' 𝒯 u v w π) :
    (𝒯'.torso w).bd (((𝒯.tree.neighborFinset u).erase v).image π) = 𝒯.adh u v := by
  have hsub : ((𝒯.tree.neighborFinset u).erase v).image π ⊆ (𝒯'.torso w).edges := by
    change _ ⊆ 𝒯'.tree.neighborFinset w
    rw [h.nbr_w]; exact Finset.subset_union_left
  rw [𝒯'.bd_torso h.deg_w hsub, h.expandTorso_side]
  rfl

/-- **The two sides of the new torso.** Contracting the edges of `torso(w)` that come from `u`
gives `torso(v)` with new names for its edges: `e_u` becomes the new edge, and `e_s` becomes
`e_{π(s)}`. So it is `k`-tangle-unbreakable when `torso(v)` is. -/
private lemma isTangleUnbreakable_contract_side (h : IsContractedOf 𝒯' 𝒯 u v w π) {k : ℕ}
    (hv : (𝒯.torso v).IsTangleUnbreakable k) :
    ((𝒯'.torso w).contractSet (((𝒯.tree.neighborFinset u).erase v).image π)).IsTangleUnbreakable
      k := by
  classical
  wr_set X := ((𝒯.tree.neighborFinset u).erase v).image π
  have huv : u ∈ 𝒯.tree.neighborFinset v := 𝒯.mem_nbr.mpr h.adj_uv.symm
  refine HGraph.IsTangleUnbreakable.relabel (f := fun s => if s = u then none else some (π s))
    ?_ ?_ ?_ hv
  · intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    change a ∈ 𝒯.tree.neighborFinset v at ha
    change b ∈ 𝒯.tree.neighborFinset v at hb
    rw [𝒯.mem_nbr] at ha hb
    by_cases hau : a = u <;> by_cases hbu : b = u <;> simp only [hau, hbu, ↓reduceIte,
      reduceCtorEq, Option.some.injEq] at hab
    · exact hau.trans hbu.symm
    · rcases h.map_inj_outside a b hab with h' | ⟨h', _⟩ | ⟨rfl, _⟩
      · exact h'
      · exact absurd h' hau
      · exact absurd rfl ha.ne
  · change insert none ((𝒯'.tree.neighborFinset w \ X).image some) =
      (𝒯.tree.neighborFinset v).image _
    rw [h.sdiff_side, Finset.image_image]
    ext y
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Function.comp]
    constructor
    · rintro (rfl | ⟨s, ⟨hsu, hs⟩, rfl⟩)
      · exact ⟨u, huv, by simp⟩
      · exact ⟨s, hs, by simp [hsu]⟩
    · rintro ⟨s, hs, rfl⟩
      by_cases hsu : s = u
      · left; simp [hsu]
      · right; exact ⟨s, ⟨hsu, hs⟩, by simp [hsu]⟩
  · intro s hs
    change s ∈ 𝒯.tree.neighborFinset v at hs
    rw [𝒯.mem_nbr] at hs
    by_cases hsu : s = u
    · subst hsu
      simp only [↓reduceIte]
      change (𝒯'.torso w).bd X = 𝒯.adh s v
      exact h.bd_side
    · simp only [hsu, ↓reduceIte]
      change 𝒯'.adh (π s) w = 𝒯.adh s v
      have hne : π s ≠ π v := by rw [h.map_v]; exact h.ne_w hsu hs.ne.symm
      rw [← h.map_v, h.adh_eq s v hs.symm hne]

/-- The torso of a node other than `w` is the torso of the same node of `𝒯`, with new names for
its edges. -/
private lemma isTangleUnbreakable_torso_other (h : IsContractedOf 𝒯' 𝒯 u v w π) {k : ℕ} {x : 𝒯.ι}
    (hu : x ≠ u) (hv : x ≠ v) (hx : (𝒯.torso x).IsTangleUnbreakable k) :
    (𝒯'.torso (π x)).IsTangleUnbreakable k := by
  refine HGraph.IsTangleUnbreakable.relabel (H := 𝒯.torso x) (f := π) h.injOn_nbr
    (h.nbr_other hu hv) ?_ hx
  intro s hs
  change s ∈ 𝒯.tree.neighborFinset x at hs
  rw [𝒯.mem_nbr] at hs
  change 𝒯'.adh (π s) (π x) = 𝒯.adh s x
  have hne : π s ≠ π x := fun heq => by
    rcases h.map_inj_outside s x heq with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hs.ne rfl
    · exact hv rfl
    · exact hu rfl
  exact h.adh_eq s x hs.symm hne

/-- **One contraction of Main Lemma 4.6.** Let `𝒯'` be `𝒯` with the internal edge `uv`
contracted, where `|adh(uv)| ≥ k`. If the internal separations of `𝒯` are mixed-`k`-well-linked
and its torsos are `k`-tangle-unbreakable, then the same holds for `𝒯'`. -/
theorem preserves (h : IsContractedOf 𝒯' 𝒯 u v w π) {k : ℕ}
    (hmix : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → 2 ≤ 𝒯.tree.degree x → 2 ≤ 𝒯.tree.degree y →
      G.IsMixedKWellLinked k (𝒯.edgeSide x y))
    (hunb : ∀ t : 𝒯.ι, 2 ≤ 𝒯.tree.degree t → (𝒯.torso t).IsTangleUnbreakable k)
    (hk : k ≤ (𝒯.adh u v).card) :
    (∀ x y : 𝒯'.ι, 𝒯'.tree.Adj x y → 2 ≤ 𝒯'.tree.degree x → 2 ≤ 𝒯'.tree.degree y →
      G.IsMixedKWellLinked k (𝒯'.edgeSide x y)) ∧
    (∀ t : 𝒯'.ι, 2 ≤ 𝒯'.tree.degree t → (𝒯'.torso t).IsTangleUnbreakable k) := by
  refine ⟨fun x' y' hadj hx hy => ?_, fun t' ht => ?_⟩
  · -- Every edge of `𝒯'` is an edge of `𝒯` that was not contracted.
    obtain ⟨a, b, rfl, rfl, hab, hne⟩ := h.toGraph.exists_lift_adj hadj
    rw [h.edgeSide_eq hab hne]
    exact hmix a b hab (h.two_le_degree hx) (h.two_le_degree hy)
  · obtain ⟨t, rfl⟩ := h.map_surj t'
    by_cases htuv : t = u ∨ t = v
    · -- The new node: glue `torso(u)` and `torso(v)` along the separation of `uv`.
      rw [(h.toGraph.map_eq_w_iff t).mpr htuv]
      wr_set X := ((𝒯.tree.neighborFinset u).erase v).image π
      have hX : X ⊆ (𝒯'.torso w).edges := by
        change _ ⊆ 𝒯'.tree.neighborFinset w
        rw [h.nbr_w]; exact Finset.subset_union_left
      have hcompl : (𝒯'.torso w).compl X = ((𝒯.tree.neighborFinset v).erase u).image π :=
        h.sdiff_side
      refine HGraph.isTangleUnbreakable_of_contractSet hX ?_ ?_
        (h.isTangleUnbreakable_contract_side (hunb v h.deg_v)) ?_
      · change k ≤ ((𝒯'.torso w).bd X).card
        rw [h.bd_side]; exact hk
      · refine 𝒯'.isMixedKWellLinked_torso h.deg_w hX ?_
        rw [h.expandTorso_side]
        exact hmix u v h.adj_uv h.deg_u h.deg_v
      · rw [hcompl]
        exact h.symm.isTangleUnbreakable_contract_side (hunb u h.deg_u)
    · push Not at htuv
      exact h.isTangleUnbreakable_torso_other htuv.1 htuv.2
        (hunb t (h.two_le_degree ht))

end IsContractedOf

end SuperbranchDecomp

end MinorDecomp
