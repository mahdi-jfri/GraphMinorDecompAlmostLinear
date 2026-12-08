module

public import MinorDecomp.Lean.SmallAdhesionStep
import MinorDecomp.Wram.FastArithHook

/-!
# The torsos of the other nodes across a contraction or a split

The invariant of Lemma 9.9 (`lem:downwlalgfinallem`) asks, of each node that the loop has not
reached yet, that its torso have multiplicity at most `3` and that its vertex set be
`(2k, k)`-unbreakable. It asks, of every internal node, that its vertex set be
`(2^{O(k)}, k)`-unbreakable. A contraction (Lemma 8.1) or a split (Lemma 8.2) changes only the
torsos of the nodes it works on. This file proves this for the vertex set and the multiplicity of
a torso:

* across a contraction of `uv` into `w`, a node `x ∉ {u, v}` keeps the vertices and the
  multiplicity of its torso (`IsContractedOf.torso_verts_other`,
  `IsContractedOf.torso_mult_other`), and the torso of `w` has the vertices of the torsos of `u`
  and `v` (`IsContractedOf.torso_verts_w`);
* a split of `t` is a contraction read backwards, so the torsos of the two new nodes have
  vertices in the torso of `t` (`IsSplitOf.torso_verts_tC_subset`,
  `IsSplitOf.torso_verts_tR_subset`), and the other nodes keep their torsos.

The torso of a node `x` has the neighbours of `x` as hyperedges, with `V(e_s) = adh(sx)`. A
contraction renames the neighbours of `x` one-to-one and keeps the adhesions, so the torso of `x`
is the same hypergraph with renamed hyperedges (`HGraph.verts_relabel`,
`HGraph.multiplicity_relabel`). For `w`, the adhesion `adh(uv)` is the boundary of the other
hyperedges of `torso(v)` (`bd_torso`), so its vertices are in the torso of `w`.
-/

public section

namespace MinorDecomp

namespace HGraph

variable {V E E' : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq E']
  {H : HGraph V E} {H' : HGraph V E'} {f : E → E'}

omit [DecidableEq E] in
/-- Renaming the hyperedges keeps the vertex set. -/
lemma verts_relabel (hedges : H'.edges = H.edges.image f)
    (hinc : ∀ e ∈ H.edges, H'.inc (f e) = H.inc e) : H'.verts = H.verts := by
  unfold verts edgeVerts
  rw [hedges, Finset.image_biUnion]
  exact Finset.biUnion_congr rfl fun e he => hinc e he

omit [DecidableEq E] in
/-- Renaming the hyperedges one-to-one keeps the multiplicity. -/
lemma multiplicity_relabel (hinj : Set.InjOn f H.edges) (hedges : H'.edges = H.edges.image f)
    (hinc : ∀ e ∈ H.edges, H'.inc (f e) = H.inc e) : H'.multiplicity = H.multiplicity := by
  unfold multiplicity
  rw [hedges, Finset.sup_image]
  refine Finset.sup_congr rfl fun e he => ?_
  simp only [Function.comp_apply, edgeMult]
  rw [hedges, Finset.filter_image, Finset.card_image_of_injOn
    (fun a ha b hb hab => hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)]
  congr 1
  refine Finset.filter_congr fun e' he' => ?_
  simp only [hinc e' he', hinc e he]

end HGraph

namespace SuperbranchDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : HGraph V E}

/-- The vertices of the torso of `t` are the vertices of the adhesions at `t`. -/
lemma mem_torso_verts (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι} {a : V} :
    a ∈ (𝒯.torso t).verts ↔ ∃ s, 𝒯.tree.Adj t s ∧ a ∈ 𝒯.adh s t := by
  unfold HGraph.verts HGraph.edgeVerts
  simp only [Finset.mem_biUnion, torso, SimpleGraph.mem_neighborFinset]

/-- At an internal node `v`, the adhesion of an edge `uv` lies in the adhesions of the other
edges at `v`: it is the boundary of the other hyperedges of `torso(v)` (`bd_torso`). -/
lemma adh_subset_other (𝒯 : SuperbranchDecomp G) {u v : 𝒯.ι} (hv : 2 ≤ 𝒯.tree.degree v)
    (huv : 𝒯.tree.Adj u v) {a : V} (ha : a ∈ 𝒯.adh u v) :
    ∃ s, 𝒯.tree.Adj v s ∧ s ≠ u ∧ a ∈ 𝒯.adh s v := by
  classical
  have hsub : (𝒯.torso v).compl {u} ⊆ (𝒯.torso v).edges := Finset.sdiff_subset
  have hu : ({u} : Finset 𝒯.ι) ⊆ (𝒯.torso v).edges :=
    Finset.singleton_subset_iff.mpr (𝒯.mem_nbr.mpr huv.symm)
  have hside : 𝒯.expandTorso v {u} = 𝒯.edgeSide u v := by
    unfold expandTorso
    rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (𝒯.mem_nbr.mpr huv.symm)),
      Finset.singleton_biUnion]
  have h1 : a ∈ G.bd (𝒯.expandTorso v {u}) := by rw [hside]; exact ha
  rw [← 𝒯.bd_torso hv hu, ← HGraph.bd_compl, 𝒯.bd_torso hv hsub] at h1
  rw [← 𝒯.bd_torso hv hsub] at h1
  obtain ⟨⟨s, hs, -, has⟩, -⟩ := HGraph.mem_bd.mp h1
  obtain ⟨hsN, hsu⟩ := Finset.mem_sdiff.mp hs
  exact ⟨s, 𝒯.mem_nbr.mp hsN, fun e => hsu (Finset.mem_singleton.mpr e), has⟩

namespace IsContractedOf

variable {𝒯' 𝒯 : SuperbranchDecomp G} {u v : 𝒯.ι} {w : 𝒯'.ι} {π : 𝒯.ι → 𝒯'.ι}

/-- The torso of a node other than `u` and `v` is its old torso with the hyperedges renamed by
`π`. -/
private lemma torso_other_edges (h : IsContractedOf 𝒯' 𝒯 u v w π) {x : 𝒯.ι} (hu : x ≠ u)
    (hv : x ≠ v) : (𝒯'.torso (π x)).edges = (𝒯.torso x).edges.image π :=
  h.nbr_other hu hv

private lemma torso_other_inc (h : IsContractedOf 𝒯' 𝒯 u v w π) {x : 𝒯.ι} (hu : x ≠ u)
    (hv : x ≠ v) : ∀ s ∈ (𝒯.torso x).edges, (𝒯'.torso (π x)).inc (π s) = (𝒯.torso x).inc s := by
  intro s hs
  have hsx : 𝒯.tree.Adj s x := (𝒯.mem_nbr.mp hs).symm
  have hne : π s ≠ π x := by
    intro e
    rcases h.map_inj_outside s x e with e' | ⟨_, e'⟩ | ⟨_, e'⟩
    · exact hsx.ne e'
    · exact hv e'
    · exact hu e'
  exact h.adh_eq s x hsx hne

/-- **A contraction keeps the vertices of the other torsos.** -/
theorem torso_verts_other (h : IsContractedOf 𝒯' 𝒯 u v w π) {x : 𝒯.ι} (hu : x ≠ u)
    (hv : x ≠ v) : (𝒯'.torso (π x)).verts = (𝒯.torso x).verts :=
  HGraph.verts_relabel (h.torso_other_edges hu hv) (h.torso_other_inc hu hv)

/-- **A contraction keeps the multiplicity of the other torsos.** -/
theorem torso_mult_other (h : IsContractedOf 𝒯' 𝒯 u v w π) {x : 𝒯.ι} (hu : x ≠ u)
    (hv : x ≠ v) : (𝒯'.torso (π x)).multiplicity = (𝒯.torso x).multiplicity :=
  HGraph.multiplicity_relabel h.injOn_nbr (h.torso_other_edges hu hv) (h.torso_other_inc hu hv)

/-- The adhesion at `w` towards the image of a neighbour `s ≠ v` of `u` is `adh(su)`. -/
private lemma adh_w_of_u (h : IsContractedOf 𝒯' 𝒯 u v w π) {s : 𝒯.ι} (hs : 𝒯.tree.Adj u s)
    (hsv : s ≠ v) : 𝒯'.adh (π s) w = 𝒯.adh s u := by
  have hne : π s ≠ π u := by rw [h.map_u]; exact (h.ne_w hs.ne.symm hsv)
  rw [← h.map_u]
  exact h.adh_eq s u hs.symm hne

/-- **The torso of the new node has the vertices of both torsos.** -/
theorem torso_verts_w (h : IsContractedOf 𝒯' 𝒯 u v w π) :
    (𝒯'.torso w).verts = (𝒯.torso u).verts ∪ (𝒯.torso v).verts := by
  classical
  have hv' := h.symm
  -- The vertices of `torso(w)` from `u` and from `v`.
  have hU : ∀ a, (∃ s, 𝒯.tree.Adj u s ∧ s ≠ v ∧ a ∈ 𝒯.adh s u) → a ∈ (𝒯'.torso w).verts := by
    rintro a ⟨s, hs, hsv, ha⟩
    refine (𝒯'.mem_torso_verts).mpr ⟨π s, ?_, by rw [h.adh_w_of_u hs hsv]; exact ha⟩
    rw [← h.map_u]
    exact h.toGraph.adj_of_ne hs (by rw [h.map_u]; exact (h.ne_w hs.ne.symm hsv).symm)
  have hV : ∀ a, (∃ s, 𝒯.tree.Adj v s ∧ s ≠ u ∧ a ∈ 𝒯.adh s v) → a ∈ (𝒯'.torso w).verts := by
    rintro a ⟨s, hs, hsu, ha⟩
    refine (𝒯'.mem_torso_verts).mpr ⟨π s, ?_, by rw [hv'.adh_w_of_u hs hsu]; exact ha⟩
    rw [← h.map_v]
    exact h.toGraph.adj_of_ne hs (by rw [h.map_v]; exact (h.ne_w hsu hs.ne.symm).symm)
  ext a
  rw [Finset.mem_union, 𝒯'.mem_torso_verts, 𝒯.mem_torso_verts, 𝒯.mem_torso_verts]
  constructor
  · rintro ⟨s', hs', ha⟩
    have hmem : s' ∈ 𝒯'.tree.neighborFinset w := 𝒯'.mem_nbr.mpr hs'
    rw [h.nbr_w] at hmem
    rcases Finset.mem_union.mp hmem with hm | hm
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hsv, hsN⟩ := Finset.mem_erase.mp hs
      have hus := 𝒯.mem_nbr.mp hsN
      exact Or.inl ⟨s, hus, by rw [← h.adh_w_of_u hus hsv]; exact ha⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hsu, hsN⟩ := Finset.mem_erase.mp hs
      have hvs := 𝒯.mem_nbr.mp hsN
      exact Or.inr ⟨s, hvs, by rw [← hv'.adh_w_of_u hvs hsu]; exact ha⟩
  · rintro (⟨s, hs, ha⟩ | ⟨s, hs, ha⟩)
    · by_cases hsv : s = v
      · subst hsv
        exact (𝒯'.mem_torso_verts).mp (hV a (𝒯.adh_subset_other h.deg_v h.adj_uv
          (by rw [← 𝒯.adh_symm hs]; exact ha)))
      · exact (𝒯'.mem_torso_verts).mp (hU a ⟨s, hs, hsv, ha⟩)
    · by_cases hsu : s = u
      · subst hsu
        exact (𝒯'.mem_torso_verts).mp (hU a (𝒯.adh_subset_other h.deg_u h.adj_uv.symm
          (by rw [← 𝒯.adh_symm hs]; exact ha)))
      · exact (𝒯'.mem_torso_verts).mp (hV a ⟨s, hs, hsu, ha⟩)

end IsContractedOf

namespace IsSplitOf

variable {𝒯' 𝒯 : SuperbranchDecomp G} {t : 𝒯.ι} {C : Finset 𝒯.ι} {tC tR : 𝒯'.ι}
  {π : 𝒯'.ι → 𝒯.ι}

/-- **The new torsos lie in the old one.** After a split of `t`, the torso of the node `t_C` has
its vertices in the torso of `t`. -/
theorem torso_verts_tC_subset (h : IsSplitOf 𝒯' 𝒯 t C tC tR π) :
    (𝒯'.torso tC).verts ⊆ (𝒯.torso t).verts := by
  rw [h.contracted.torso_verts_w]; exact Finset.subset_union_left

/-- After a split of `t`, the torso of the node that keeps the name of `t` has its vertices in
the torso of `t`. -/
theorem torso_verts_tR_subset (h : IsSplitOf 𝒯' 𝒯 t C tC tR π) :
    (𝒯'.torso tR).verts ⊆ (𝒯.torso t).verts := by
  rw [h.contracted.torso_verts_w]; exact Finset.subset_union_right

/-- A split keeps the vertices of the other torsos. -/
theorem torso_verts_other (h : IsSplitOf 𝒯' 𝒯 t C tC tR π) {x : 𝒯'.ι} (hC : x ≠ tC)
    (hR : x ≠ tR) : (𝒯.torso (π x)).verts = (𝒯'.torso x).verts :=
  h.contracted.torso_verts_other hC hR

/-- A split keeps the multiplicity of the other torsos. -/
theorem torso_mult_other (h : IsSplitOf 𝒯' 𝒯 t C tC tR π) {x : 𝒯'.ι} (hC : x ≠ tC)
    (hR : x ≠ tR) : (𝒯.torso (π x)).multiplicity = (𝒯'.torso x).multiplicity :=
  h.contracted.torso_mult_other hC hR

end IsSplitOf

end SuperbranchDecomp

end MinorDecomp
