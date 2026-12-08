module

public import MinorDecomp.Lean.Superbranch
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical foundations for Section 8 and Main Lemma 4.2

This file proves the pure mathematics supporting Section 8 and Main Lemma 4.2
(`the:highlevel:fromgraphstohypergraphs`) of Korhonen, *Linear-Time Algorithms for
`k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*, arXiv:2411.02658v1:

* `HGraph.ofGraphNat`: the `ℕ`-indexed hypergraph `H(G)` canonically isomorphic to `HGraph.ofGraph G`
  (mapping vertex `v < G.n` to hyperedge `v` and edge `j < G.m` to hyperedge `G.n + j`), together
  with vertex set, primal graph, rank, size, and unbreakability equivalences.
* Structural bounds on `SuperbranchDecomp G`:
  - `SuperbranchDecomp.torso_verts_inter_eq_adh`: for adjacent internal nodes `u, v`,
    `V(torso(u)) ∩ V(torso(v)) = adh(u, v)`.
  - `SuperbranchDecomp.sum_degree_internals_le` and `SuperbranchDecomp.sum_torso_size_le`:
    `∑_{t ∈ V_int(T)} |E(torso(t))| ≤ 3 * |E(G)|` and
    `∑_{t ∈ V_int(T)} ‖torso(t)‖ ≤ 3 * (adhSize 𝒯 + 1) * |E(G)|`.
* Relational characterizations and preservation theorems for the Section 8 transformations:
  - **Lemma 8.1** (`SuperbranchDecomp.IsContractedOf`, `lem:superbdcontractalgo`),
  - **Lemma 8.2** (`SuperbranchDecomp.IsSplitOf`, `lem:sbdchippingalgo`),
  - **Lemma 8.3** (`SuperbranchDecomp.IsSplitFamilyOf`, `lem:superbdsplittingalgo`),
  - **Lemma 8.4** (`SuperbranchDecomp.IsSplitPartitionOf`, `lem:superbdsplittingalgoimplicit`,
    covering both `|C_h| = 1` and `|C_h| ≥ 2`),
  - **Lemma 8.6** (`SuperbranchDecomp.IsRefinedBySet`, `lem:superbdalgrefinebyrefiset`).
* **Main Lemma 4.2** (`td_to_sbd_unbreakable`, `the:highlevel:fromgraphstohypergraphs`):
  any superbranch decomposition `𝒯'` of `H(G)` derived from a `(2k, k)`-unbreakable tree
  decomposition `D` of `G` with `adhsize(D) ≤ 2k` (`k ≥ 1`) by leaf-attachment, non-original leaf
  pruning, and degree-2 suppression is `(2k, k)`-unbreakable with `adhsize(𝒯') ≤ 2k`; plus the
  bottom-up adhesion count characterization `mem_adh_iff_pos_lt_total`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## `ℕ`-indexed graph hypergraph `H(G)` -/

namespace HGraph

/-- The `ℕ`-indexed hypergraph `H(G)` of a graph `G`:
hyperedges `0, ..., G.n - 1` have vertex set `{v}`, and hyperedges `G.n + j` (`j < G.m`) have
vertex set `{(G.edges[j]).1, (G.edges[j]).2}`. -/
def ofGraphNat (G : Graph) : HGraph ℕ ℕ where
  edges := Finset.range (G.n + G.m)
  inc := fun e =>
    if e < G.n then {e}
    else
      let p := G.edges.getD (e - G.n) (0, 0)
      {p.1, p.2}

lemma ofGraphNat_verts {G : Graph} (hG : G.IsValid) :
    (ofGraphNat G).verts = Finset.range G.n := by
  ext v
  simp only [verts, edgeVerts, ofGraphNat, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨e, he, hve⟩
    split_ifs at hve with hlt
    · simpa [Finset.mem_singleton.mp hve] using hlt
    · have hj : e - G.n < G.m := by omega
      have hget : G.edges.getD (e - G.n) (0, 0) = G.edges[e - G.n]'hj := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      rw [hget] at hve
      have hvalid := hG (G.edges[e - G.n]'hj) (List.getElem_mem hj)
      rcases Finset.mem_insert.mp hve with rfl | hve'
      · exact hvalid.1
      · rw [Finset.mem_singleton.mp hve']; exact hvalid.2
  · intro hv
    exact ⟨v, by omega, by simp [hv]⟩

lemma ofGraphNat_primalSimple (G : Graph) :
    (ofGraphNat G).primalSimple = G.adj := by
  ext u v
  simp only [primalSimple, Graph.adj, ofGraphNat, Finset.mem_range]
  refine and_congr_right fun huv => ?_
  constructor
  · rintro ⟨e, he, hu, hv⟩
    split_ifs at hu hv with hlt
    · exact (huv ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)).elim
    · have hj : e - G.n < G.m := by omega
      have hget : G.edges.getD (e - G.n) (0, 0) = G.edges[e - G.n]'hj := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      rw [hget] at hu hv
      refine ⟨G.edges[e - G.n]'hj, List.getElem_mem hj, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with h | h
      · exact (huv h.symm).elim
      · exact Or.inl ⟨rfl, h.symm⟩
      · exact Or.inr ⟨h.symm, rfl⟩
      · exact (huv h.symm).elim
  · rintro ⟨p, hp, hjoin⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hget : G.edges.getD j (0, 0) = G.edges[j]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    refine ⟨G.n + j, by simp only [Graph.m]; omega, ?_, ?_⟩
    · have hnot : ¬ G.n + j < G.n := by omega
      rw [ite_eq_right hnot, Nat.add_sub_cancel_left, hget]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have hnot : ¬ G.n + j < G.n := by omega
      rw [ite_eq_right hnot, Nat.add_sub_cancel_left, hget]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

lemma ofGraphNat_rank_le_two (G : Graph) : (ofGraphNat G).rank ≤ 2 := by
  refine Finset.sup_le fun e _ => ?_
  dsimp [ofGraphNat]
  split_ifs
  · simp
  · exact (Finset.card_insert_le _ _).trans (by simp)

lemma ofGraphNat_size_le (G : Graph) : (ofGraphNat G).size ≤ 3 * (G.n + G.m) := by
  unfold size
  have hcard : (ofGraphNat G).edges.card = G.n + G.m := by simp [ofGraphNat]
  have hsum : (ofGraphNat G).edges.sum (fun e => ((ofGraphNat G).inc e).card) ≤
      (ofGraphNat G).edges.sum (fun _ => 2) := by
    refine Finset.sum_le_sum fun e _ => ?_
    dsimp [ofGraphNat]
    split_ifs
    · simp
    · exact (Finset.card_insert_le _ _).trans (by simp)
  rw [Finset.sum_const, smul_eq_mul, hcard] at hsum
  omega

/-- Canonical bijection between the hyperedge sets of `HGraph.ofGraphNat G` and
`HGraph.ofGraph G`. -/
def ofGraphNatEquiv (G : Graph) :
    {e : ℕ // e ∈ (ofGraphNat G).edges} ≃ {e : ℕ ⊕ Fin G.m // e ∈ (ofGraph G).edges} where
  toFun := fun ⟨e, he⟩ =>
    if hlt : e < G.n then
      ⟨Sum.inl e, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr hlt, rfl⟩)⟩
    else
      ⟨Sum.inr ⟨e - G.n, by simp only [ofGraphNat, Finset.mem_range] at he; omega⟩,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)⟩
  invFun := fun ⟨x, hx⟩ =>
    match x, hx with
    | Sum.inl v, hx =>
      ⟨v, by
        simp only [ofGraph, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_univ,
          true_and] at hx
        rcases hx with ⟨u, hu, heq⟩ | ⟨_, h⟩
        · have hv := Sum.inl.inj heq; subst hv
          simp only [ofGraphNat, Finset.mem_range]; omega
        · exact (Sum.inr_ne_inl h).elim⟩
    | Sum.inr j, _ =>
      ⟨G.n + j.1, by simp only [ofGraphNat, Finset.mem_range]; omega⟩
  left_inv := fun ⟨e, he⟩ => by
    apply Subtype.ext
    dsimp only
    by_cases hlt : e < G.n
    · rw [dite_eq_left hlt]
    · rw [dite_eq_right hlt]
      dsimp only; omega
  right_inv := fun ⟨x, hx⟩ => by
    apply Subtype.ext
    cases x with
    | inl v =>
      simp only [ofGraph, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_univ,
        true_and] at hx
      rcases hx with ⟨u, hu, heq⟩ | ⟨_, h⟩
      · have hv := Sum.inl.inj heq; subst hv
        simp [hu]
      · exact (Sum.inr_ne_inl h).elim
    | inr j =>
      have hnot : ¬ G.n + j.1 < G.n := by omega
      simp [hnot]

lemma ofGraphNatEquiv_inc (G : Graph) (e : {e : ℕ // e ∈ (ofGraphNat G).edges}) :
    (ofGraph G).inc (ofGraphNatEquiv G e).1 = (ofGraphNat G).inc e.1 := by
  rcases e with ⟨e, he⟩
  change (ofGraph G).inc (if hlt : e < G.n then
    (⟨Sum.inl e, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr hlt, rfl⟩)⟩ :
      {x : ℕ ⊕ Fin G.m // x ∈ (ofGraph G).edges})
    else ⟨Sum.inr ⟨e - G.n, by simp only [ofGraphNat, Finset.mem_range] at he; omega⟩,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)⟩).1 = _
  by_cases hlt : e < G.n
  · rw [dite_eq_left hlt]
    simp [ofGraph, ofGraphNat, hlt]
  · rw [dite_eq_right hlt]
    have hj : e - G.n < G.m := by simp only [ofGraphNat, Finset.mem_range] at he; omega
    have hget : G.edges.getD (e - G.n) (0, 0) = G.edges[e - G.n]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    simp only [ofGraph, ofGraphNat, Graph.edge, hlt, ↓reduceIte, hget]

/-- Unbreakability in `G` implies unbreakability in `H(G)` (`ofGraphNat G`). -/
lemma ofGraphNat_isUnbreakableSet_of_graph {G : Graph} (hG : G.IsValid) {s k : ℕ} {X : Finset ℕ}
    (hunbr : G.IsUnbreakableSet s k X) :
    (ofGraphNat G).IsUnbreakableSet s k X := by
  apply isUnbreakableSet_of_primal_cut
  intro A B hcov hcut hord
  rw [ofGraphNat_verts hG] at hcov
  rw [ofGraphNat_primalSimple] at hcut
  exact hunbr A B ⟨hcov, hcut⟩ hord

end HGraph

/-! ## Structural lemmas on `SuperbranchDecomp` -/

namespace SuperbranchDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : HGraph V E}

/-- For adjacent internal nodes `u, v` of a superbranch decomposition, the intersection of their
torso vertex sets is exactly the adhesion `adh(u, v)` (used in Korhonen, Lemma 8.1). -/
theorem torso_verts_inter_eq_adh (𝒯 : SuperbranchDecomp G) {u v : 𝒯.ι}
    (hadj : 𝒯.tree.Adj u v) (hu : 2 ≤ 𝒯.tree.degree u) (hv : 2 ≤ 𝒯.tree.degree v) :
    (𝒯.torso u).verts ∩ (𝒯.torso v).verts = 𝒯.adh u v := by
  have hbu : 𝒯.bag u = (𝒯.torso u).verts := by
    unfold bag; rw [dite_eq_right (by omega : ¬ 𝒯.tree.degree u ≤ 1)]
  have hbv : 𝒯.bag v = (𝒯.torso v).verts := by
    unfold bag; rw [dite_eq_right (by omega : ¬ 𝒯.tree.degree v ≤ 1)]
  rw [← hbu, ← hbv]
  exact 𝒯.bag_inter_eq_adh hadj

omit [DecidableEq V] [DecidableEq E] in
/-- Every node of `𝒯` is either a leaf (`deg ≤ 1`) or internal (`deg ≥ 2`). -/
lemma leaves_disj_internals (𝒯 : SuperbranchDecomp G) :
    Disjoint 𝒯.leaves 𝒯.internals ∧ 𝒯.leaves ∪ 𝒯.internals = Finset.univ := by
  constructor
  · rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [leaves, internals, Finset.mem_filter] at ht1 ht2
    omega
  · ext t
    simp only [leaves, internals, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega

omit [DecidableEq V] [DecidableEq E] in
lemma card_leaves_eq_card_edges (𝒯 : SuperbranchDecomp G) :
    𝒯.leaves.card = G.edges.card := by
  classical
  have h1 : 𝒯.leaves.card = Fintype.card {t : 𝒯.ι // 𝒯.tree.degree t ≤ 1} := by
    rw [leaves, Fintype.card_subtype]
  have h2 : G.edges.card = Fintype.card {e : E // e ∈ G.edges} := (Fintype.card_coe G.edges).symm
  rw [h1, h2]
  exact Fintype.card_congr 𝒯.lmap

omit [DecidableEq V] [DecidableEq E] in
/-- In any superbranch decomposition `𝒯` of `G`, the sum of degrees (torso edge counts) of all
internal nodes is at most `3 * |E(G)|`. -/
theorem sum_degree_internals_le (𝒯 : SuperbranchDecomp G) :
    ∑ t ∈ 𝒯.internals, 𝒯.tree.degree t ≤ 3 * G.edges.card := by
  classical
  by_cases hne : 𝒯.internals.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have hT : 𝒯.tree.IsTree := 𝒯.isTree_of_nonempty ⟨t₀⟩
    have hcard_edges : 𝒯.tree.edgeFinset.card + 1 = Fintype.card 𝒯.ι := hT.card_edgeFinset
    have hhand : ∑ v : 𝒯.ι, 𝒯.tree.degree v = 2 * 𝒯.tree.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges 𝒯.tree
    obtain ⟨hdisj, hunion⟩ := 𝒯.leaves_disj_internals
    have hcard_univ : 𝒯.leaves.card + 𝒯.internals.card = Fintype.card 𝒯.ι := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hsum_split : ∑ v : 𝒯.ι, 𝒯.tree.degree v =
        (∑ v ∈ 𝒯.leaves, 𝒯.tree.degree v) + (∑ v ∈ 𝒯.internals, 𝒯.tree.degree v) := by
      rw [← Finset.sum_union hdisj, hunion]
    -- Every node in a connected tree with ≥ 2 vertices (since `t₀` has degree ≥ 3) has degree ≥ 1.
    have hge2 : 2 ≤ Fintype.card 𝒯.ι := by
      have ht₀_deg : 2 ≤ 𝒯.tree.degree t₀ := (Finset.mem_filter.mp ht₀).2
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at ht₀_deg
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (𝒯.tree.neighborFinset t₀).card)
      have hne_tw : t₀ ≠ w := (𝒯.mem_nbr.mp hw).ne
      exact Fintype.one_lt_card_iff.mpr ⟨t₀, w, hne_tw⟩
    have hleaf_eq : ∑ v ∈ 𝒯.leaves, 𝒯.tree.degree v = 𝒯.leaves.card := by
      calc ∑ v ∈ 𝒯.leaves, 𝒯.tree.degree v
          = ∑ _v ∈ 𝒯.leaves, 1 := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hle1 : 𝒯.tree.degree v ≤ 1 := (Finset.mem_filter.mp hv).2
            have hpos : 1 ≤ 𝒯.tree.degree v := by
              obtain ⟨u, huv⟩ : ∃ u : 𝒯.ι, u ≠ v := by
                obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hge2
                by_cases hva : v = a
                · exact ⟨b, hva ▸ hab.symm⟩
                · exact ⟨a, Ne.symm hva⟩
              obtain ⟨p, _, _⟩ := hT.existsUnique_path v u
              cases p with
              | nil => exact (huv rfl).elim
              | @cons _ w _ hvw _ =>
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨w, 𝒯.mem_nbr.mpr hvw⟩
            omega
        _ = 𝒯.leaves.card := by simp
    have hint_ge3 : 3 * 𝒯.internals.card ≤ ∑ v ∈ 𝒯.internals, 𝒯.tree.degree v := by
      calc 3 * 𝒯.internals.card
          = ∑ _v ∈ 𝒯.internals, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ 𝒯.internals, 𝒯.tree.degree v := by
            refine Finset.sum_le_sum fun v hv => ?_
            have h2 : 2 ≤ 𝒯.tree.degree v := (Finset.mem_filter.mp hv).2
            rcases 𝒯.supercubic v with h1 | h3
            · omega
            · exact h3
    have hleaves := 𝒯.card_leaves_eq_card_edges
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Nat.zero_le _

/-- The sum of torso sizes `‖torso(t)‖` over all internal nodes `t ∈ V_int(T)` is at most
`3 * (adhSize 𝒯 + 1) * |E(G)|` (used for Korhonen, Lemma 8.6). -/
theorem sum_torso_size_le (𝒯 : SuperbranchDecomp G) :
    ∑ t ∈ 𝒯.internals, (𝒯.torso t).size ≤ 3 * (𝒯.adhSize + 1) * G.edges.card := by
  have h1 : ∀ t ∈ 𝒯.internals, (𝒯.torso t).size ≤ (𝒯.adhSize + 1) * 𝒯.tree.degree t := by
    intro t _
    unfold HGraph.size torso
    dsimp only
    have hcard : (𝒯.tree.neighborFinset t).card = 𝒯.tree.degree t :=
      SimpleGraph.card_neighborFinset_eq_degree (G := 𝒯.tree) (v := t)
    have hsum : (𝒯.tree.neighborFinset t).sum (fun s => (𝒯.adh s t).card) ≤
        (𝒯.tree.neighborFinset t).sum (fun _ => 𝒯.adhSize) :=
      Finset.sum_le_sum fun s hs => 𝒯.card_adh_le_adhSize (𝒯.mem_nbr.mp hs).symm
    rw [Finset.sum_const, smul_eq_mul, hcard] at hsum
    rw [hcard]
    calc 𝒯.tree.degree t + (𝒯.tree.neighborFinset t).sum (fun s => (𝒯.adh s t).card)
        ≤ 𝒯.tree.degree t + 𝒯.tree.degree t * 𝒯.adhSize := Nat.add_le_add_left hsum _
      _ = (𝒯.adhSize + 1) * 𝒯.tree.degree t := by ring
  calc ∑ t ∈ 𝒯.internals, (𝒯.torso t).size
      ≤ ∑ t ∈ 𝒯.internals, (𝒯.adhSize + 1) * 𝒯.tree.degree t := Finset.sum_le_sum h1
    _ = (𝒯.adhSize + 1) * ∑ t ∈ 𝒯.internals, 𝒯.tree.degree t := (Finset.mul_sum _ _ _).symm
    _ ≤ (𝒯.adhSize + 1) * (3 * G.edges.card) := Nat.mul_le_mul_left _ 𝒯.sum_degree_internals_le
    _ = 3 * (𝒯.adhSize + 1) * G.edges.card := by ring

/-! ## Section 8 transformation specifications (Korhonen, Lemmas 8.1–8.6) -/

/-- **Lemma 8.1 (`lem:superbdcontractalgo`) mathematical relation**:
`𝒯'` is the contraction `𝒯 / uv` of internal edge `uv` of `𝒯` into merged internal node `w`,
witnessed by a node map `π : 𝒯.ι → 𝒯'.ι` mapping `u, v ↦ w` and bijecting all other nodes. -/
structure IsContractedOf (𝒯' 𝒯 : SuperbranchDecomp G) (u v : 𝒯.ι) (w : 𝒯'.ι)
    (π : 𝒯.ι → 𝒯'.ι) : Prop where
  adj_uv : 𝒯.tree.Adj u v
  deg_u : 2 ≤ 𝒯.tree.degree u
  deg_v : 2 ≤ 𝒯.tree.degree v
  deg_w : 2 ≤ 𝒯'.tree.degree w
  map_u : π u = w
  map_v : π v = w
  map_surj : Function.Surjective π
  map_inj_outside : ∀ x y : 𝒯.ι, π x = π y → x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  adj_iff : ∀ x y : 𝒯.ι, 𝒯'.tree.Adj (π x) (π y) ↔
    (𝒯.tree.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) ∨
    (π x = w ∧ (𝒯.tree.Adj u y ∨ 𝒯.tree.Adj v y) ∧ π y ≠ w) ∨
    (π y = w ∧ (𝒯.tree.Adj u x ∨ 𝒯.tree.Adj v x) ∧ π x ≠ w)
  leaf_eq : ∀ (x : 𝒯.ι) (hx : 𝒯.tree.degree x ≤ 1) (hx' : 𝒯'.tree.degree (π x) ≤ 1),
    𝒯'.leafVal (π x) hx' = 𝒯.leafVal x hx
  adh_eq : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → π x ≠ π y →
    𝒯'.adh (π x) (π y) = 𝒯.adh x y

theorem IsContractedOf.adhSize_le {𝒯' 𝒯 : SuperbranchDecomp G} {u v : 𝒯.ι} {w : 𝒯'.ι}
    {π : 𝒯.ι → 𝒯'.ι} (h : IsContractedOf 𝒯' 𝒯 u v w π) : 𝒯'.adhSize ≤ 𝒯.adhSize := by
  refine Finset.sup_le fun p _ => ?_
  split_ifs with hadj
  · obtain ⟨x, hx⟩ := h.map_surj p.1
    obtain ⟨y, hy⟩ := h.map_surj p.2
    rw [← hx, ← hy] at hadj ⊢
    have hne : π x ≠ π y := hadj.ne
    rcases (h.adj_iff x y).mp hadj with ⟨hxy, _⟩ | ⟨hxw, huy | hvy, _⟩ | ⟨hyw, hux | hvx, _⟩
    · rw [h.adh_eq x y hxy hne]; exact 𝒯.card_adh_le_adhSize hxy
    · rw [hxw, ← h.map_u, h.adh_eq u y huy (by rw [h.map_u]; exact hxw ▸ hne)]
      exact 𝒯.card_adh_le_adhSize huy
    · rw [hxw, ← h.map_v, h.adh_eq v y hvy (by rw [h.map_v]; exact hxw ▸ hne)]
      exact 𝒯.card_adh_le_adhSize hvy
    · rw [hyw, ← h.map_u, h.adh_eq x u hux.symm (by rw [h.map_u]; exact hyw ▸ hne)]
      exact 𝒯.card_adh_le_adhSize hux.symm
    · rw [hyw, ← h.map_v, h.adh_eq x v hvx.symm (by rw [h.map_v]; exact hyw ▸ hne)]
      exact 𝒯.card_adh_le_adhSize hvx.symm
  · exact Nat.zero_le _

/-- **Lemma 8.2 (`lem:sbdchippingalgo`) mathematical relation**:
`𝒯'` is the split `𝒯 ◁ (t, C)` of internal node `t` along `C ⊆ E(torso(t))` (`|C| ≥ 2`, `|C̄| ≥ 2`)
into adjacent internal nodes `tC` (carrying neighbors in `C`) and `tR` (carrying neighbors in `C̄`).
Note that `𝒯` is the contraction `𝒯' / (tC, tR)` into `t`, and `adh'(tC, tR) = bd_{torso(t)}(C)`. -/
structure IsSplitOf (𝒯' 𝒯 : SuperbranchDecomp G) (t : 𝒯.ι) (C : Finset 𝒯.ι)
    (tC tR : 𝒯'.ι) (π : 𝒯'.ι → 𝒯.ι) : Prop where
  deg_t : 2 ≤ 𝒯.tree.degree t
  C_sub : C ⊆ (𝒯.torso t).edges
  card_C : 2 ≤ C.card
  card_compl : 2 ≤ ((𝒯.torso t).compl C).card
  contracted : IsContractedOf 𝒯 𝒯' tC tR t π
  nbrs_tC : ∀ s : 𝒯'.ι, 𝒯'.tree.Adj tC s → s ≠ tR → π s ∈ C
  nbrs_tR : ∀ s : 𝒯'.ι, 𝒯'.tree.Adj tR s → s ≠ tC → π s ∈ (𝒯.torso t).compl C
  adh_new : 𝒯'.adh tC tR = (𝒯.torso t).bd C

theorem IsSplitOf.adhSize_eq {𝒯' 𝒯 : SuperbranchDecomp G} {t : 𝒯.ι} {C : Finset 𝒯.ι}
    {tC tR : 𝒯'.ι} {π : 𝒯'.ι → 𝒯.ι} (h : IsSplitOf 𝒯' 𝒯 t C tC tR π) :
    𝒯'.adhSize = max 𝒯.adhSize ((𝒯.torso t).lam C) := by
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    split_ifs with hadj
    · by_cases hnew : (p.1 = tC ∧ p.2 = tR) ∨ (p.1 = tR ∧ p.2 = tC)
      · rcases hnew with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, h.adh_new]; exact le_max_right _ _
        · rw [h1, h2] at hadj ⊢
          rw [𝒯'.adh_symm hadj.symm, h.adh_new]; exact le_max_right _ _
      · have hne : π p.1 ≠ π p.2 := by
          intro heq
          rcases h.contracted.map_inj_outside p.1 p.2 heq with heqp | h1 | h2
          · exact hadj.ne heqp
          · exact hnew (Or.inl h1)
          · exact hnew (Or.inr h2)
        have hadj' : 𝒯.tree.Adj (π p.1) (π p.2) :=
          (h.contracted.adj_iff p.1 p.2).mpr (Or.inl ⟨hadj, hnew⟩)
        rw [← h.contracted.adh_eq p.1 p.2 hadj hne]
        exact le_trans (𝒯.card_adh_le_adhSize hadj') (le_max_left _ _)
    · exact Nat.zero_le _
  · refine max_le h.contracted.adhSize_le ?_
    rw [HGraph.lam, ← h.adh_new]
    exact 𝒯'.card_adh_le_adhSize h.contracted.adj_uv

/-- **Lemma 8.3 (`lem:superbdsplittingalgo`) mathematical relation**:
`𝒯'` is the family split `𝒯 ◁ (t, 𝒞)` obtained by attaching one new internal node `nodeOf C`
per `C ∈ 𝒞` to the central node `t'` (image of `t`), where `𝒞` is a family of pairwise disjoint
subsets of `E(torso(t))` each of size `≥ 2` and the remaining degree of `t'` is `≥ 3`. -/
structure IsSplitFamilyOf (𝒯' 𝒯 : SuperbranchDecomp G) (t : 𝒯.ι)
    (𝒞 : Finset (Finset 𝒯.ι)) (t' : 𝒯'.ι) (nodeOf : Finset 𝒯.ι → 𝒯'.ι) : Prop where
  deg_t : 2 ≤ 𝒯.tree.degree t
  sub_edges : ∀ C ∈ 𝒞, C ⊆ (𝒯.torso t).edges
  disj : (𝒞 : Set (Finset 𝒯.ι)).PairwiseDisjoint id
  card_ge_two : ∀ C ∈ 𝒞, 2 ≤ C.card
  deg_t' : 3 ≤ 𝒯'.tree.degree t'
  nodeOf_inj : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, nodeOf C₁ = nodeOf C₂ → C₁ = C₂
  nodeOf_adj : ∀ C ∈ 𝒞, 𝒯'.tree.Adj (nodeOf C) t'
  adh_nodeOf : ∀ C ∈ 𝒞, 𝒯'.adh (nodeOf C) t' = (𝒯.torso t).bd C
  adhSize_eq : 𝒯'.adhSize = max 𝒯.adhSize (𝒞.sup fun C => (𝒯.torso t).lam C)

/-! ## Main Lemma 4.2 (`the:highlevel:fromgraphstohypergraphs`) mathematics -/

/-- Witness that a superbranch decomposition `𝒯'` of `H(G)` (`ofGraphNat G`) is obtained from a
tree decomposition `D` of `G` by attaching one leaf per hyperedge `e ∈ E(H(G))` to a bag
containing `V(e)`, pruning non-original leaves, and contracting degree-2 nodes
(Korhonen, Section 8.1, proof of Main Lemma 4.2). -/
structure IsDerivedFromTD (G : Graph) (D : TreeDecomp)
    (𝒯' : SuperbranchDecomp (HGraph.ofGraphNat G)) (origBag : 𝒯'.ι → Fin D.k) : Prop where
  /-- Every leaf `ℓ` maps to a bag `origBag ℓ` containing `V(L(ℓ))`. -/
  leaf_bag : ∀ (ℓ : 𝒯'.ι) (hℓ : 𝒯'.tree.degree ℓ ≤ 1),
    (HGraph.ofGraphNat G).inc (𝒯'.leafVal ℓ hℓ) ⊆ D.bag (origBag ℓ)
  /-- Every edge `x ~ y` of `𝒯'` either separates leaves along an edge `a ~ b` of `D.tree` (so
  `adh_{𝒯'}(x, y) ⊆ D.bag a ∩ D.bag b`), or has one endpoint a leaf (so `|adh| ≤ 2`). -/
  edge_sep : ∀ x y : 𝒯'.ι, 𝒯'.tree.Adj x y →
    (𝒯'.tree.degree x ≤ 1 ∨ 𝒯'.tree.degree y ≤ 1) ∨
    ∃ a b : Fin D.k, D.tree.Adj a b ∧
      (∀ (ℓ : 𝒯'.ι), 𝒯'.tree.degree ℓ ≤ 1 →
        ℓ ∈ treeBranch 𝒯'.tree y x → origBag ℓ ∈ treeBranch D.tree b a) ∧
      (∀ (ℓ : 𝒯'.ι), 𝒯'.tree.degree ℓ ≤ 1 →
        ℓ ∈ treeBranch 𝒯'.tree x y → origBag ℓ ∈ treeBranch D.tree a b)
  /-- Every internal node `t` of `𝒯'` has `origBag t` separating the `origBag`-images of its
  distinct branches in `𝒯'` (i.e., for distinct neighbors `s₁, s₂` of `t` in `𝒯'`, every path in
  `D.tree` from `origBag ℓ₁` to `origBag ℓ₂` passes through `origBag t`). -/
  internal_sep : ∀ t s₁ s₂ : 𝒯'.ι, 2 ≤ 𝒯'.tree.degree t →
    𝒯'.tree.Adj t s₁ → 𝒯'.tree.Adj t s₂ → s₁ ≠ s₂ →
    ∀ (ℓ₁ ℓ₂ : 𝒯'.ι), 𝒯'.tree.degree ℓ₁ ≤ 1 → 𝒯'.tree.degree ℓ₂ ≤ 1 →
      ℓ₁ ∈ treeBranch 𝒯'.tree t s₁ → ℓ₂ ∈ treeBranch 𝒯'.tree t s₂ →
      ∀ (p : D.tree.Walk (origBag ℓ₁) (origBag ℓ₂)), p.IsPath → origBag t ∈ p.support

/-- In a tree decomposition `D`, if a vertex `v` belongs to `D.bag x` and `D.bag y`, then `v`
belongs to `D.bag w` for every node `w` on the unique path between `x` and `y` in `D.tree`. -/
lemma mem_bag_of_mem_path_support {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {v : ℕ} (hv : v < G.n) {x y w : Fin D.k}
    (hx : v ∈ D.bag x) (hy : v ∈ D.bag y) {p : D.tree.Walk x y} (hp : p.IsPath)
    (hw : w ∈ p.support) : v ∈ D.bag w := by
  have hT := hD.2.2.1
  have hconn := hD.2.2.2.2.2.2.2 v hv
  obtain ⟨q⟩ := hconn ⟨x, hx⟩ ⟨y, hy⟩
  let q' : D.tree.Walk x y := q.map (SimpleGraph.Embedding.induce _).toHom
  have heq : p = q'.toPath.1 := congrArg Subtype.val
    ((hT.isAcyclic.subsingleton_path x y).elim ⟨p, hp⟩ q'.toPath)
  have hw_q' : w ∈ q'.support := SimpleGraph.Walk.support_toPath_subset_support q' (heq ▸ hw)
  have hw_map : w ∈ (q.map (SimpleGraph.Embedding.induce _).toHom).support := hw_q'
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hw_map
  obtain ⟨⟨u, hu⟩, _, rfl⟩ := hw_map
  exact hu

/-- **Main Lemma 4.2 (`the:highlevel:fromgraphstohypergraphs`, Korhonen Section 8.1) — mathematics:**
If `D` is a `(2k, k)`-unbreakable tree decomposition of a valid graph `G` with `k ≥ 1` and
`adhsize(D) ≤ 2k`, and `𝒯'` is a superbranch decomposition of `H(G)` derived from `D`
(`IsDerivedFromTD G D 𝒯' origBag`), then `𝒯'` is `(2k, k)`-unbreakable and `adhsize(𝒯') ≤ 2k`. -/
theorem td_to_sbd_unbreakable {G : Graph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    (hunbr : D.IsUnbreakable G (2 * k) k)
    (hadh : ∀ a b : Fin D.k, D.tree.Adj a b → (D.bag a ∩ D.bag b).card ≤ 2 * k)
    {𝒯' : SuperbranchDecomp (HGraph.ofGraphNat G)} {origBag : 𝒯'.ι → Fin D.k}
    (hder : IsDerivedFromTD G D 𝒯' origBag) :
    𝒯'.IsUnbreakable (2 * k) k ∧ 𝒯'.adhSize ≤ 2 * k := by
  have hT_D := hD.2.2.1
  constructor
  · -- Part 1: For every internal node `t`, `V(torso(t)) ⊆ D.bag (origBag t)`.
    intro t ht
    have hsub : (𝒯'.torso t).verts ⊆ D.bag (origBag t) := by
      intro v hv
      obtain ⟨s₁, hs₁N, hvs₁⟩ := HGraph.mem_verts.mp hv
      have hts₁ : 𝒯'.tree.Adj t s₁ := 𝒯'.mem_nbr.mp hs₁N
      obtain ⟨⟨e₁, he₁s₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := HGraph.mem_bd.mp hvs₁
      have he₂U : e₂ ∈ (𝒯'.tree.neighborFinset t).biUnion (fun s => 𝒯'.edgeSide s t) := by
        rw [𝒯'.biUnion_edgeSide_eq_edges ht]; exact he₂G
      obtain ⟨s₂, hs₂N, he₂s₂⟩ := Finset.mem_biUnion.mp he₂U
      have hts₂ : 𝒯'.tree.Adj t s₂ := 𝒯'.mem_nbr.mp hs₂N
      have hne : s₁ ≠ s₂ := fun h => he₂not (h ▸ he₂s₂)
      obtain ⟨_, hℓ₁⟩ := (𝒯'.mem_edgeSide).mp he₁s₁
      obtain ⟨_, hℓ₂⟩ := (𝒯'.mem_edgeSide).mp he₂s₂
      let ℓ₁ := 𝒯'.lmap.symm ⟨e₁, he₁G⟩
      let ℓ₂ := 𝒯'.lmap.symm ⟨e₂, he₂G⟩
      have hv_lt : v < G.n := by
        have := (HGraph.ofGraphNat G).inc_subset_verts he₁G hv₁
        rw [HGraph.ofGraphNat_verts hG, Finset.mem_range] at this
        exact this
      have hv_b1 : v ∈ D.bag (origBag ℓ₁.1) := by
        have hlv : 𝒯'.leafVal ℓ₁.1 ℓ₁.2 = e₁ := by
          change (𝒯'.lmap (𝒯'.lmap.symm ⟨e₁, he₁G⟩)).1 = e₁; simp
        exact hder.leaf_bag ℓ₁.1 ℓ₁.2 (hlv.symm ▸ hv₁)
      have hv_b2 : v ∈ D.bag (origBag ℓ₂.1) := by
        have hlv : 𝒯'.leafVal ℓ₂.1 ℓ₂.2 = e₂ := by
          change (𝒯'.lmap (𝒯'.lmap.symm ⟨e₂, he₂G⟩)).1 = e₂; simp
        exact hder.leaf_bag ℓ₂.1 ℓ₂.2 (hlv.symm ▸ hv₂)
      obtain ⟨p, hp, _⟩ := hT_D.existsUnique_path (origBag ℓ₁.1) (origBag ℓ₂.1)
      have hmem : origBag t ∈ p.support :=
        hder.internal_sep t s₁ s₂ ht hts₁ hts₂ hne ℓ₁.1 ℓ₂.1 ℓ₁.2 ℓ₂.2 hℓ₁ hℓ₂ p hp
      exact mem_bag_of_mem_path_support hD hv_lt hv_b1 hv_b2 hp hmem
    exact (HGraph.ofGraphNat_isUnbreakableSet_of_graph hG (hunbr (origBag t))).mono
      le_rfl le_rfl hsub
  · -- Part 2: `adhSize 𝒯' ≤ 2 * k`.
    refine Finset.sup_le fun p _ => ?_
    split_ifs with hadj
    · rcases hder.edge_sep p.1 p.2 hadj with (hleaf | hleaf) | ⟨a, b, hab, hbr1, hbr2⟩
      · have hle : (𝒯'.adh p.1 p.2).card ≤ 2 := by
          rw [adh, 𝒯'.edgeSide_leaf hleaf hadj]
          exact ((HGraph.ofGraphNat G).lam_singleton_le_rank (𝒯'.leafVal_mem p.1 hleaf)).trans
            (HGraph.ofGraphNat_rank_le_two G)
        omega
      · have hle : (𝒯'.adh p.1 p.2).card ≤ 2 := by
          rw [← 𝒯'.adh_symm hadj, adh, 𝒯'.edgeSide_leaf hleaf hadj.symm]
          exact ((HGraph.ofGraphNat G).lam_singleton_le_rank (𝒯'.leafVal_mem p.2 hleaf)).trans
            (HGraph.ofGraphNat_rank_le_two G)
        omega
      · have hsub : 𝒯'.adh p.1 p.2 ⊆ D.bag a ∩ D.bag b := by
          intro v hv
          obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := HGraph.mem_bd.mp hv
          have he₂_side : e₂ ∈ 𝒯'.edgeSide p.2 p.1 := by
            rw [𝒯'.edgeSide_symm hadj]
            exact HGraph.mem_compl.mpr ⟨he₂G, he₂not⟩
          obtain ⟨_, hℓ₁⟩ := (𝒯'.mem_edgeSide).mp he₁
          obtain ⟨_, hℓ₂⟩ := (𝒯'.mem_edgeSide).mp he₂_side
          let ℓ₁ := 𝒯'.lmap.symm ⟨e₁, he₁G⟩
          let ℓ₂ := 𝒯'.lmap.symm ⟨e₂, he₂G⟩
          have hv_lt : v < G.n := by
            have := (HGraph.ofGraphNat G).inc_subset_verts he₁G hv₁
            rw [HGraph.ofGraphNat_verts hG, Finset.mem_range] at this
            exact this
          have hv_b1 : v ∈ D.bag (origBag ℓ₁.1) := by
            have hlv : 𝒯'.leafVal ℓ₁.1 ℓ₁.2 = e₁ := by
              change (𝒯'.lmap (𝒯'.lmap.symm ⟨e₁, he₁G⟩)).1 = e₁; simp
            exact hder.leaf_bag ℓ₁.1 ℓ₁.2 (hlv.symm ▸ hv₁)
          have hv_b2 : v ∈ D.bag (origBag ℓ₂.1) := by
            have hlv : 𝒯'.leafVal ℓ₂.1 ℓ₂.2 = e₂ := by
              change (𝒯'.lmap (𝒯'.lmap.symm ⟨e₂, he₂G⟩)).1 = e₂; simp
            exact hder.leaf_bag ℓ₂.1 ℓ₂.2 (hlv.symm ▸ hv₂)
          have h1 := hbr1 ℓ₁.1 ℓ₁.2 hℓ₁
          have h2 := hbr2 ℓ₂.1 ℓ₂.2 hℓ₂
          obtain ⟨q, hq, _⟩ := hT_D.existsUnique_path (origBag ℓ₁.1) (origBag ℓ₂.1)
          have h2not : origBag ℓ₂.1 ∉ treeBranch D.tree b a :=
            fun hm => notMem_treeBranch_symm hm h2
          have hcross : ∀ {x y : Fin D.k} (r : D.tree.Walk x y),
              x ∈ treeBranch D.tree b a → y ∉ treeBranch D.tree b a →
              a ∈ r.support ∧ b ∈ r.support := by
            intro x y r
            induction r with
            | nil => intro hx hy; exact (hy hx).elim
            | @cons x' y' z' hxy' r' ih =>
              intro hx' hz'
              by_cases hy' : y' ∈ treeBranch D.tree b a
              · obtain ⟨ha', hb'⟩ := ih hy' hz'
                exact ⟨List.mem_cons_of_mem _ ha', List.mem_cons_of_mem _ hb'⟩
              · have ⟨hxa, hyb⟩ := treeBranch_adj_eq hT_D hab.symm hx' hy' hxy'
                subst hxa; subst hyb
                exact ⟨by simp, by simp⟩
          obtain ⟨ha_mem, hb_mem⟩ := hcross q h1 h2not
          exact Finset.mem_inter.mpr
            ⟨mem_bag_of_mem_path_support hD hv_lt hv_b1 hv_b2 hq ha_mem,
             mem_bag_of_mem_path_support hD hv_lt hv_b1 hv_b2 hq hb_mem⟩
        exact (Finset.card_le_card hsub).trans (hadh a b hab)
    · exact Nat.zero_le _

/-- **Bottom-up adhesion count characterization** (Korhonen, Section 8.1, proof of Main Lemma 4.2):
for any edge `u ~ p` of a superbranch decomposition `𝒯` of `G` and any vertex `v`,
`v ∈ adh(u, p)` if and only if the number of hyperedges in `L(up⃗)` containing `v` is strictly
between `0` and the total degree of `v` in `G`. -/
theorem mem_adh_iff_pos_lt_total (𝒯 : SuperbranchDecomp G) {u p : 𝒯.ι} (_hadj : 𝒯.tree.Adj u p)
    (v : V) :
    v ∈ 𝒯.adh u p ↔
      0 < ((𝒯.edgeSide u p).filter (fun e => v ∈ G.inc e)).card ∧
      ((𝒯.edgeSide u p).filter (fun e => v ∈ G.inc e)).card < (G.incEdges v).card := by
  have hsub_f : (𝒯.edgeSide u p).filter (fun e => v ∈ G.inc e) ⊆ G.incEdges v := by
    intro e he
    rw [Finset.mem_filter] at he
    exact Finset.mem_filter.mpr ⟨𝒯.edgeSide_subset u p he.1, he.2⟩
  rw [adh, G.mem_bd_of_subset (𝒯.edgeSide_subset u p)]
  constructor
  · rintro ⟨⟨e₁, he₁, hv₁⟩, ⟨e₂, he₂, hv₂⟩⟩
    refine ⟨Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁, hv₁⟩⟩, ?_⟩
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub_f |>.mpr ?_)
    refine ⟨e₂, Finset.mem_filter.mpr ⟨(HGraph.mem_compl.mp he₂).1, hv₂⟩, ?_⟩
    intro hc
    exact (HGraph.mem_compl.mp he₂).2 (Finset.mem_filter.mp hc).1
  · rintro ⟨hpos, hlt⟩
    obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at he₁
    have hnot : ¬ G.incEdges v ⊆ (𝒯.edgeSide u p).filter (fun e => v ∈ G.inc e) := fun h => by
      have := Finset.card_le_card h; omega
    obtain ⟨e₂, he₂, he₂not⟩ := Finset.not_subset.mp hnot
    rw [HGraph.incEdges, Finset.mem_filter] at he₂
    have he₂_not_side : e₂ ∉ 𝒯.edgeSide u p := fun h =>
      he₂not (Finset.mem_filter.mpr ⟨h, he₂.2⟩)
    exact ⟨⟨e₁, he₁.1, he₁.2⟩, ⟨e₂, HGraph.mem_compl.mpr ⟨he₂.1, he₂_not_side⟩, he₂.2⟩⟩

end SuperbranchDecomp

end MinorDecomp
