module

public import MinorDecomp.Lean.Hypergraph
public import MinorDecomp.Lean.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import MinorDecomp.Wram.FastArithHook

/-!
# Superbranch decompositions, unbreakability, and non-lean witnesses

This file formalizes Sections 3.2 and 3.3 of Korhonen, *Linear-Time Algorithms for
`k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*, arXiv:2411.02658v1:

* Superbranch decompositions (`SuperbranchDecomp`) with supercubic trees, leaf bijections,
  oriented-edge separations `edgeSide`, adhesions `adh`, torsos `torso`, and torso expansion
  `expandTorso`.
* Unbreakability for graphs (`Graph.IsUnbreakableSet`, `Graph.IsUnbreakable`), hypergraphs
  (`HGraph.IsUnbreakableSet`, `HGraph.IsUnbreakable`), tree decompositions
  (`TreeDecomp.IsUnbreakable`), and superbranch decompositions (`SuperbranchDecomp.IsUnbreakable`,
  `SuperbranchDecomp.HasUnbreakableTorsos`).
* **Korhonen, Observation 3.3** (`TreeDecomp.IsLean.isUnbreakable`): every `k`-lean tree
  decomposition is `(i, i)`-unbreakable for all `i ≤ k`.
* Non-`k`-lean witnesses (`TreeDecomp.IsNonLeanWitness`) and **Korhonen, Observation 3.4**
  (`TreeDecomp.isLean_iff_no_nonLeanWitness`).
-/

@[expose] public section

namespace MinorDecomp

/-! ## Superbranch decompositions (Korhonen, Section 3.2) -/

/-- A *superbranch decomposition* `(T, L)` of a hypergraph `G` (Korhonen, Section 3.2):
`T` is a finite supercubic tree (empty when `E(G) = ∅`, a single node when `|E(G)| = 1`, and a
tree whose internal nodes all have degree `≥ 3` otherwise) together with a bijection `lmap` from
the leaves of `T` to `E(G)`. -/
structure SuperbranchDecomp {V E : Type*} (G : HGraph V E) where
  /-- Node type of the underlying tree `T`. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  /-- The underlying tree `T`. -/
  tree : SimpleGraph ι
  [decRel : DecidableRel tree.Adj]
  /-- Whenever `ι` is nonempty, `tree` is a tree. -/
  isTree_of_nonempty : Nonempty ι → tree.IsTree
  /-- `T` is supercubic: every node has degree `≤ 1` (leaf) or `≥ 3` (internal). -/
  supercubic : ∀ t : ι, tree.degree t ≤ 1 ∨ 3 ≤ tree.degree t
  /-- Bijection `L : leaves(T) ≃ E(G)`. -/
  lmap : {t : ι // tree.degree t ≤ 1} ≃ {e : E // e ∈ G.edges}

attribute [instance] SuperbranchDecomp.fintype SuperbranchDecomp.decEq SuperbranchDecomp.decRel

namespace SuperbranchDecomp

section Basic

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : HGraph V E}

/-- A superbranch decomposition is *cubic* (i.e., a *branch decomposition*, Korhonen Section 3.4)
when every internal node has degree `3`. -/
def IsCubic (𝒯 : SuperbranchDecomp G) : Prop :=
  ∀ t : 𝒯.ι, 𝒯.tree.degree t ≤ 1 ∨ 𝒯.tree.degree t = 3

/-- The set `leaves(T)` of leaves (nodes of degree `≤ 1`) of `𝒯`. -/
def leaves (𝒯 : SuperbranchDecomp G) : Finset 𝒯.ι :=
  Finset.univ.filter (fun t => 𝒯.tree.degree t ≤ 1)

/-- The set `V_int(T)` of internal nodes (nodes of degree `≥ 2`, hence `≥ 3`) of `𝒯`. -/
def internals (𝒯 : SuperbranchDecomp G) : Finset 𝒯.ι :=
  Finset.univ.filter (fun t => 2 ≤ 𝒯.tree.degree t)

/-- The hyperedge `L(ℓ) ∈ E(G)` associated to a leaf `ℓ` of `𝒯`. -/
def leafVal (𝒯 : SuperbranchDecomp G) (t : 𝒯.ι) (ht : 𝒯.tree.degree t ≤ 1) : E :=
  (𝒯.lmap ⟨t, ht⟩).1

omit [DecidableEq V] [DecidableEq E] in
lemma leafVal_mem (𝒯 : SuperbranchDecomp G) (t : 𝒯.ι) (ht : 𝒯.tree.degree t ≤ 1) :
    𝒯.leafVal t ht ∈ G.edges :=
  (𝒯.lmap ⟨t, ht⟩).2

/-- The set `L(st⃗) ⊆ E(G)` of hyperedges mapped to leaves strictly closer to `s` than to `t`
in `T` (Korhonen, Section 3.2). -/
noncomputable def edgeSide (𝒯 : SuperbranchDecomp G) (s t : 𝒯.ι) : Finset E := by
  classical
  exact G.edges.filter (fun e => ∃ h : e ∈ G.edges, (𝒯.lmap.symm ⟨e, h⟩).1 ∈ treeBranch 𝒯.tree t s)

/-- The adhesion `adh(st) = bd_G(L(st⃗))` at an edge `st` of `T` (Korhonen, Section 3.2). -/
noncomputable def adh (𝒯 : SuperbranchDecomp G) (s t : 𝒯.ι) : Finset V :=
  G.bd (𝒯.edgeSide s t)

/-- The adhesion size `adhsize(𝒯)` of `𝒯` (maximum adhesion cardinality over edges of `T`, or `0`
if `T` has no edges). -/
noncomputable def adhSize (𝒯 : SuperbranchDecomp G) : ℕ :=
  Finset.univ.sup (fun p : 𝒯.ι × 𝒯.ι => if 𝒯.tree.Adj p.1 p.2 then (𝒯.adh p.1 p.2).card else 0)

/-- The torso `torso(t)` of a node `t` of `𝒯` (Korhonen, Section 3.2): hyperedges are the
neighbours `s ∈ N_T(t)` with vertex sets `V(e_s) = adh(st)`. -/
noncomputable def torso (𝒯 : SuperbranchDecomp G) (t : 𝒯.ι) : HGraph V 𝒯.ι where
  edges := 𝒯.tree.neighborFinset t
  inc := fun s => 𝒯.adh s t

/-- Expansion `A ▷ 𝒯` of a hyperedge subset `A ⊆ E(torso(t))` back to `E(G)` (Korhonen,
Section 3.2). -/
noncomputable def expandTorso (𝒯 : SuperbranchDecomp G) (t : 𝒯.ι) (A : Finset 𝒯.ι) : Finset E :=
  (A ∩ 𝒯.tree.neighborFinset t).biUnion (fun s => 𝒯.edgeSide s t)

/-- The induced bag `bag(t)` for Observation 3.2: `V(L(t))` if `t` is a leaf, and `V(torso(t))`
if `t` is internal. -/
noncomputable def bag (𝒯 : SuperbranchDecomp G) (t : 𝒯.ι) : Finset V :=
  if ht : 𝒯.tree.degree t ≤ 1 then G.inc (𝒯.leafVal t ht) else (𝒯.torso t).verts

/-! ### Basic properties of `edgeSide`, `adh`, and `torso` -/

omit [DecidableEq V] in
lemma edgeSide_subset (𝒯 : SuperbranchDecomp G) (s t : 𝒯.ι) :
    𝒯.edgeSide s t ⊆ G.edges := by
  classical
  exact Finset.filter_subset _ _

omit [DecidableEq V] in
lemma mem_edgeSide (𝒯 : SuperbranchDecomp G) {s t : 𝒯.ι} {e : E} :
    e ∈ 𝒯.edgeSide s t ↔ ∃ h : e ∈ G.edges, (𝒯.lmap.symm ⟨e, h⟩).1 ∈ treeBranch 𝒯.tree t s := by
  classical
  simp only [edgeSide, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ => h, fun ⟨h, hm⟩ => ⟨h, h, hm⟩⟩

omit [DecidableEq V] [DecidableEq E] in
lemma isTree_of_adj (𝒯 : SuperbranchDecomp G) {s t : 𝒯.ι} (_hadj : 𝒯.tree.Adj s t) :
    𝒯.tree.IsTree :=
  𝒯.isTree_of_nonempty ⟨s⟩

omit [DecidableEq V] in
lemma edgeSide_symm (𝒯 : SuperbranchDecomp G) {s t : 𝒯.ι} (hadj : 𝒯.tree.Adj s t) :
    𝒯.edgeSide t s = G.compl (𝒯.edgeSide s t) := by
  have hT := 𝒯.isTree_of_adj hadj
  ext e
  rw [mem_edgeSide, HGraph.mem_compl, mem_edgeSide]
  constructor
  · rintro ⟨he, hm⟩
    refine ⟨he, ?_⟩
    rintro ⟨_, hm'⟩
    exact notMem_treeBranch_symm hm hm'
  · rintro ⟨he, hnot⟩
    refine ⟨he, (mem_treeBranch_symm_iff_notMem hT hadj.symm _).mpr ?_⟩
    intro hm
    exact hnot ⟨he, hm⟩

lemma adh_symm (𝒯 : SuperbranchDecomp G) {s t : 𝒯.ι} (hadj : 𝒯.tree.Adj s t) :
    𝒯.adh t s = 𝒯.adh s t := by
  simp only [adh, 𝒯.edgeSide_symm hadj, HGraph.bd_compl]

omit [DecidableEq V] [DecidableEq E] in
lemma mem_nbr (𝒯 : SuperbranchDecomp G) {s t : 𝒯.ι} :
    t ∈ 𝒯.tree.neighborFinset s ↔ 𝒯.tree.Adj s t :=
  SimpleGraph.mem_neighborFinset 𝒯.tree s t

lemma card_adh_le_adhSize (𝒯 : SuperbranchDecomp G) {s t : 𝒯.ι} (hadj : 𝒯.tree.Adj s t) :
    (𝒯.adh s t).card ≤ 𝒯.adhSize := by
  have h := Finset.le_sup
    (f := fun p : 𝒯.ι × 𝒯.ι => if 𝒯.tree.Adj p.1 p.2 then (𝒯.adh p.1 p.2).card else 0)
    (Finset.mem_univ (s, t))
  simpa [adhSize, hadj] using h

omit [DecidableEq V] [DecidableEq E] in
/-- For a leaf `s` adjacent to `t`, `treeBranch T t s = {s}`. -/
lemma treeBranch_of_leaf (𝒯 : SuperbranchDecomp G) {s t : 𝒯.ι}
    (hs : 𝒯.tree.degree s ≤ 1) (hadj : 𝒯.tree.Adj s t) {x : 𝒯.ι} :
    x ∈ treeBranch 𝒯.tree t s ↔ x = s := by
  have hT := 𝒯.isTree_of_adj hadj
  constructor
  · intro hx
    by_contra hxs
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path s x
    cases p with
    | nil => exact hxs rfl
    | @cons _ w _ hsw q =>
      have hw_eq : w = t := by
        have hcard : (𝒯.tree.neighborFinset s).card ≤ 1 := by
          simpa [SimpleGraph.card_neighborFinset_eq_degree] using hs
        exact Finset.card_le_one.mp hcard w (𝒯.mem_nbr.mpr hsw) t (𝒯.mem_nbr.mpr hadj)
      subst w
      have ht_mem : t ∈ (SimpleGraph.Walk.cons hsw q).support := by simp
      have hx_ts : x ∈ treeBranch 𝒯.tree s t :=
        (mem_treeBranch_iff_mem_path_support hT hadj hp).mpr ht_mem
      exact notMem_treeBranch_symm hx_ts hx
  · rintro rfl
    exact adj_mem_treeBranch hT hadj.symm

lemma edgeSide_leaf (𝒯 : SuperbranchDecomp G) {s t : 𝒯.ι}
    (hs : 𝒯.tree.degree s ≤ 1) (hadj : 𝒯.tree.Adj s t) :
    𝒯.edgeSide s t = {𝒯.leafVal s hs} := by
  ext e
  rw [mem_edgeSide, Finset.mem_singleton]
  constructor
  · rintro ⟨he, hm⟩
    have hEq : (𝒯.lmap.symm ⟨e, he⟩).1 = s := (𝒯.treeBranch_of_leaf hs hadj).mp hm
    have hSub : 𝒯.lmap.symm ⟨e, he⟩ = ⟨s, hs⟩ := Subtype.ext hEq
    have := congrArg (fun x => (𝒯.lmap x).1) hSub
    simpa [leafVal] using this
  · rintro rfl
    refine ⟨𝒯.leafVal_mem s hs, ?_⟩
    rw [𝒯.treeBranch_of_leaf hs hadj]
    change (𝒯.lmap.symm (𝒯.lmap ⟨s, hs⟩)).1 = s
    simp

omit [DecidableEq V] [DecidableEq E] in
/-- For any internal node `t`, every leaf `ℓ` lies in `treeBranch T t s` for a unique
neighbour `s` of `t`. -/
lemma existsUnique_neighbor_treeBranch (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι}
    (ht : 2 ≤ 𝒯.tree.degree t) {ℓ : 𝒯.ι} (hℓ : 𝒯.tree.degree ℓ ≤ 1) :
    ∃! s : 𝒯.ι, 𝒯.tree.Adj t s ∧ ℓ ∈ treeBranch 𝒯.tree t s := by
  have hT := 𝒯.isTree_of_nonempty ⟨t⟩
  have hne : t ≠ ℓ := fun h => by subst h; omega
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path t ℓ
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ s _ hts q =>
    refine ⟨s, ⟨hts, (mem_treeBranch_iff_mem_path_support hT hts hp).mpr (by simp)⟩, ?_⟩
    intro s' ⟨hts', hℓ'⟩
    by_contra hsne
    exact treeBranch_disjoint_of_ne hT hts' hts hsne hℓ'
      ((mem_treeBranch_iff_mem_path_support hT hts hp).mpr (by simp))

omit [DecidableEq V] in
/-- At an internal node `t`, the sets `L(st⃗)` over `s ∈ N_T(t)` are pairwise disjoint. -/
lemma edgeSide_disjoint_of_ne (𝒯 : SuperbranchDecomp G) {t s₁ s₂ : 𝒯.ι}
    (h1 : 𝒯.tree.Adj t s₁) (h2 : 𝒯.tree.Adj t s₂) (hne : s₁ ≠ s₂) :
    Disjoint (𝒯.edgeSide s₁ t) (𝒯.edgeSide s₂ t) := by
  have hT := 𝒯.isTree_of_adj h1
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨heG, hm₁⟩ := (𝒯.mem_edgeSide).mp he₁
  obtain ⟨_, hm₂⟩ := (𝒯.mem_edgeSide).mp he₂
  exact treeBranch_disjoint_of_ne hT h1 h2 hne hm₁ hm₂

omit [DecidableEq V] in
/-- At an internal node `t`, the sets `L(st⃗)` over `s ∈ N_T(t)` cover `E(G)`. -/
lemma biUnion_edgeSide_eq_edges (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι}
    (ht : 2 ≤ 𝒯.tree.degree t) :
    (𝒯.tree.neighborFinset t).biUnion (fun s => 𝒯.edgeSide s t) = G.edges := by
  apply Finset.Subset.antisymm
  · refine Finset.biUnion_subset.mpr fun s _ => 𝒯.edgeSide_subset s t
  · intro e he
    let ℓ := 𝒯.lmap.symm ⟨e, he⟩
    obtain ⟨s, ⟨hts, hℓs⟩, _⟩ := 𝒯.existsUnique_neighbor_treeBranch ht ℓ.2
    exact Finset.mem_biUnion.mpr ⟨s, 𝒯.mem_nbr.mpr hts,
      (𝒯.mem_edgeSide).mpr ⟨he, hℓs⟩⟩

omit [DecidableEq V] in
/-- If `s ~ t` and `s' ~ s` with `s' ≠ t`, then `L(s's⃗) ⊆ L(st⃗)`. -/
lemma edgeSide_subset_of_adj_ne (𝒯 : SuperbranchDecomp G) {t s s' : 𝒯.ι}
    (hts : 𝒯.tree.Adj t s) (hss' : 𝒯.tree.Adj s s') (hne : s' ≠ t) :
    𝒯.edgeSide s' s ⊆ 𝒯.edgeSide s t := by
  have hT := 𝒯.isTree_of_adj hts
  intro e he
  obtain ⟨heG, hm⟩ := (𝒯.mem_edgeSide).mp he
  exact (𝒯.mem_edgeSide).mpr ⟨heG, treeBranch_subset_of_adj_ne hT hts hss' hne hm⟩

/-- The torso `torso(t)` of every internal node `t` is normal (Korhonen, Section 3.2). -/
lemma torso_isNormal (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t) :
    (𝒯.torso t).IsNormal := by
  intro v hv
  obtain ⟨s₁, hs₁N, hvs₁⟩ := HGraph.mem_verts.mp hv
  have hts₁ : 𝒯.tree.Adj t s₁ := 𝒯.mem_nbr.mp hs₁N
  obtain ⟨_, ⟨e₂, he₂G, he₂not, hve₂⟩⟩ := HGraph.mem_bd.mp hvs₁
  have hmemU : e₂ ∈ (𝒯.tree.neighborFinset t).biUnion (fun s => 𝒯.edgeSide s t) := by
    rw [𝒯.biUnion_edgeSide_eq_edges ht]; exact he₂G
  obtain ⟨s₂, hs₂N, he₂s₂⟩ := Finset.mem_biUnion.mp hmemU
  have hts₂ : 𝒯.tree.Adj t s₂ := 𝒯.mem_nbr.mp hs₂N
  have hne : s₁ ≠ s₂ := fun h => he₂not (h ▸ he₂s₂)
  obtain ⟨⟨e₁, he₁s₁, he₁G, hve₁⟩, _⟩ := HGraph.mem_bd.mp hvs₁
  have he₁not : e₁ ∉ 𝒯.edgeSide s₂ t :=
    Finset.disjoint_left.mp (𝒯.edgeSide_disjoint_of_ne hts₁ hts₂ hne) he₁s₁
  have hvs₂ : v ∈ 𝒯.adh s₂ t :=
    HGraph.mem_bd.mpr ⟨⟨e₂, he₂s₂, he₂G, hve₂⟩, ⟨e₁, he₁G, he₁not, hve₁⟩⟩
  refine Finset.one_lt_card.mpr ⟨s₁, ?_, s₂, ?_, hne⟩
  · exact Finset.mem_filter.mpr ⟨hs₁N, hvs₁⟩
  · exact Finset.mem_filter.mpr ⟨hs₂N, hvs₂⟩

omit [DecidableEq V] in
lemma expandTorso_subset (𝒯 : SuperbranchDecomp G) (t : 𝒯.ι) (A : Finset 𝒯.ι) :
    𝒯.expandTorso t A ⊆ G.edges :=
  Finset.biUnion_subset.mpr fun s _ => 𝒯.edgeSide_subset s t

lemma expandTorso_compl (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t)
    {A : Finset 𝒯.ι} (_hA : A ⊆ (𝒯.torso t).edges) :
    𝒯.expandTorso t ((𝒯.torso t).compl A) = G.compl (𝒯.expandTorso t A) := by
  ext e
  rw [HGraph.mem_compl]
  simp only [expandTorso, torso, HGraph.compl, Finset.mem_biUnion, Finset.mem_inter,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨s, ⟨⟨hsN, hsA⟩, _⟩, hes⟩
    refine ⟨𝒯.edgeSide_subset s t hes, ?_⟩
    rintro ⟨s', ⟨hs'A, hs'N⟩, hes'⟩
    have hne : s ≠ s' := fun h => hsA (h ▸ hs'A)
    exact Finset.disjoint_left.mp
      (𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp hsN)
        (𝒯.mem_nbr.mp hs'N) hne) hes hes'
  · rintro ⟨heG, hnot⟩
    have hmemU : e ∈ (𝒯.tree.neighborFinset t).biUnion (fun s => 𝒯.edgeSide s t) := by
      rw [𝒯.biUnion_edgeSide_eq_edges ht]; exact heG
    obtain ⟨s, hsN, hes⟩ := Finset.mem_biUnion.mp hmemU
    refine ⟨s, ⟨⟨hsN, fun hsA => hnot ⟨s, ⟨hsA, hsN⟩, hes⟩⟩, hsN⟩, hes⟩

/-- Boundary preservation for torsos of an internal node `t`:
`bd_{torso(t)}(A) = bd_G(A ▷ 𝒯)` for every `A ⊆ E(torso(t))` (Korhonen, Section 3.2). -/
theorem bd_torso (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t)
    {A : Finset 𝒯.ι} (hA : A ⊆ (𝒯.torso t).edges) :
    (𝒯.torso t).bd A = G.bd (𝒯.expandTorso t A) := by
  have hsub : ∀ D ⊆ (𝒯.torso t).edges,
      (𝒯.torso t).edgeVerts D ⊆ G.edgeVerts (𝒯.expandTorso t D) := by
    intro D hD v hv
    obtain ⟨s, hsD, hvs⟩ := HGraph.mem_edgeVerts.mp hv
    obtain ⟨⟨e, hes, _, hve⟩, _⟩ := HGraph.mem_bd.mp hvs
    exact HGraph.mem_edgeVerts.mpr ⟨e,
      Finset.mem_biUnion.mpr ⟨s, Finset.mem_inter.mpr ⟨hsD, hD hsD⟩, hes⟩, hve⟩
  have hA' := 𝒯.expandTorso_subset t A
  rw [(𝒯.torso t).bd_eq_inter hA, G.bd_eq_inter hA']
  apply Finset.Subset.antisymm
  · rw [← 𝒯.expandTorso_compl ht hA]
    exact Finset.inter_subset_inter (hsub A hA) (hsub _ (HGraph.compl_subset _ _))
  · intro v hv
    rw [Finset.mem_inter] at hv ⊢
    obtain ⟨e₁, he₁, hv₁⟩ := HGraph.mem_edgeVerts.mp hv.1
    obtain ⟨e₂, he₂, hv₂⟩ := HGraph.mem_edgeVerts.mp hv.2
    have he₁G : e₁ ∈ G.edges := hA' he₁
    have he₂G : e₂ ∈ G.edges := (HGraph.mem_compl.mp he₂).1
    have he₂not : e₂ ∉ 𝒯.expandTorso t A := (HGraph.mem_compl.mp he₂).2
    rw [← 𝒯.expandTorso_compl ht hA] at he₂
    obtain ⟨s₁, hs₁, he₁s₁⟩ := Finset.mem_biUnion.mp he₁
    obtain ⟨s₂, hs₂, he₂s₂⟩ := Finset.mem_biUnion.mp he₂
    have hs₁A : s₁ ∈ A := (Finset.mem_inter.mp hs₁).1
    have hs₁N : s₁ ∈ 𝒯.tree.neighborFinset t := (Finset.mem_inter.mp hs₁).2
    have hs₂C : s₂ ∈ (𝒯.torso t).compl A := (Finset.mem_inter.mp hs₂).1
    have hs₂N : s₂ ∈ 𝒯.tree.neighborFinset t := (Finset.mem_inter.mp hs₂).2
    have hne : s₁ ≠ s₂ := fun h => (HGraph.mem_compl.mp hs₂C).2 (h ▸ hs₁A)
    have hdisj := 𝒯.edgeSide_disjoint_of_ne (𝒯.mem_nbr.mp hs₁N)
      (𝒯.mem_nbr.mp hs₂N) hne
    constructor
    · refine HGraph.mem_edgeVerts.mpr ⟨s₁, hs₁A, ?_⟩
      exact HGraph.mem_bd.mpr ⟨⟨e₁, he₁s₁, he₁G, hv₁⟩,
        ⟨e₂, he₂G, Finset.disjoint_right.mp hdisj he₂s₂, hv₂⟩⟩
    · refine HGraph.mem_edgeVerts.mpr ⟨s₂, hs₂C, ?_⟩
      exact HGraph.mem_bd.mpr ⟨⟨e₂, he₂s₂, he₂G, hv₂⟩,
        ⟨e₁, he₁G, Finset.disjoint_left.mp hdisj he₁s₁, hv₁⟩⟩

theorem lam_torso (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t)
    {A : Finset 𝒯.ι} (hA : A ⊆ (𝒯.torso t).edges) :
    (𝒯.torso t).lam A = G.lam (𝒯.expandTorso t A) := by
  simp only [HGraph.lam, 𝒯.bd_torso ht hA]

/-! ### Observation 3.2: Induced tree decomposition of `P(G)` -/

lemma adh_subset_bag_left (𝒯 : SuperbranchDecomp G) {s t : 𝒯.ι} (hadj : 𝒯.tree.Adj s t) :
    𝒯.adh s t ⊆ 𝒯.bag s := by
  unfold bag
  split_ifs with hs
  · rw [adh, 𝒯.edgeSide_leaf hs hadj]
    exact G.bd_singleton_subset _
  · intro v hv
    exact HGraph.mem_verts.mpr ⟨t, 𝒯.mem_nbr.mpr hadj, by
      change v ∈ 𝒯.adh t s; rwa [𝒯.adh_symm hadj]⟩

lemma bag_subset_edgeVerts_edgeSide (𝒯 : SuperbranchDecomp G) {s t : 𝒯.ι}
    (hadj : 𝒯.tree.Adj s t) :
    𝒯.bag s ⊆ G.edgeVerts (𝒯.edgeSide s t) := by
  unfold bag
  split_ifs with hs
  · rw [𝒯.edgeSide_leaf hs hadj, HGraph.edgeVerts_singleton]
  · intro v hv
    obtain ⟨w, hwN, hvw⟩ := HGraph.mem_verts.mp hv
    have hsw : 𝒯.tree.Adj s w := 𝒯.mem_nbr.mp hwN
    change v ∈ 𝒯.adh w s at hvw
    by_cases hwt : w = t
    · subst w
      have hvw' : v ∈ 𝒯.adh s t := by rwa [𝒯.adh_symm hadj] at hvw
      exact G.bd_subset_edgeVerts (𝒯.edgeSide_subset s t) hvw'
    · have hsub := 𝒯.edgeSide_subset_of_adj_ne hadj.symm hsw hwt
      exact G.edgeVerts_mono hsub (G.bd_subset_edgeVerts (𝒯.edgeSide_subset w s) hvw)

/-- Every vertex in `bag(x)` for a node `x` on the `s`-side of `st` lies in `V(L(st⃗))`. -/
lemma bag_subset_edgeVerts_of_treeBranch (𝒯 : SuperbranchDecomp G) {s t x : 𝒯.ι}
    (hadj : 𝒯.tree.Adj s t) (hx : x ∈ treeBranch 𝒯.tree t s) :
    𝒯.bag x ⊆ G.edgeVerts (𝒯.edgeSide s t) := by
  by_cases hxs : x = s
  · subst hxs; exact 𝒯.bag_subset_edgeVerts_edgeSide hadj
  · have hT := 𝒯.isTree_of_adj hadj
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path x t
    cases p with
    | nil => exact (notMem_treeBranch_symm (adj_mem_treeBranch hT hadj) hx).elim
    | @cons _ w _ hxw q =>
      have hsub : 𝒯.edgeSide x w ⊆ 𝒯.edgeSide s t := by
        intro e he
        obtain ⟨heG, hℓ⟩ := (𝒯.mem_edgeSide).mp he
        refine (𝒯.mem_edgeSide).mpr ⟨heG, ?_⟩
        -- `x` lies in `treeBranch t s`, and `w` is on the path from `x` to `t`, so the
        -- `x`-side of `xw` is contained in `treeBranch t s`.
        have hq : q.IsPath := hp.of_cons
        by_contra hnot
        have hℓ_ts : (𝒯.lmap.symm ⟨e, heG⟩).1 ∈ treeBranch 𝒯.tree s t :=
          (mem_treeBranch_symm_iff_notMem hT hadj.symm _).mpr hnot
        obtain ⟨pxℓ, hpxℓ, _⟩ := hT.existsUnique_path x (𝒯.lmap.symm ⟨e, heG⟩).1
        have hw_not : w ∉ pxℓ.support := by
          intro hw
          have hℓ_xw : (𝒯.lmap.symm ⟨e, heG⟩).1 ∈ treeBranch 𝒯.tree x w :=
            (mem_treeBranch_iff_mem_path_support hT hxw hpxℓ).mpr hw
          exact notMem_treeBranch_symm hℓ_xw hℓ
        -- Since `x ∈ treeBranch t s` and `ℓ ∈ treeBranch s t`, `pxℓ` must cross edge `st`,
        -- hence visits `t`, hence its prefix to `t` equals `cons hxw q`, which visits `w`!
        have hcross : ∃ u v, s(u, v) ∈ pxℓ.edges ∧
            u ∈ treeBranch 𝒯.tree t s ∧ v ∉ treeBranch 𝒯.tree t s := by
          have hwalk : ∀ {a b : 𝒯.ι} (r : 𝒯.tree.Walk a b),
              a ∈ treeBranch 𝒯.tree t s → b ∉ treeBranch 𝒯.tree t s →
              ∃ u v, s(u, v) ∈ r.edges ∧
                u ∈ treeBranch 𝒯.tree t s ∧ v ∉ treeBranch 𝒯.tree t s := by
            intro a b r
            induction r with
            | nil => intro ha hb; exact (hb ha).elim
            | @cons a' b' c' hab' r' ih =>
              intro ha' hc'
              by_cases hb' : b' ∈ treeBranch 𝒯.tree t s
              · obtain ⟨u, v, huv, hu, hv⟩ := ih hb' hc'
                exact ⟨u, v, List.mem_cons_of_mem _ huv, hu, hv⟩
              · exact ⟨a', b', List.mem_cons_self, ha', hb'⟩
          exact hwalk pxℓ hx hnot
        obtain ⟨u, v, huv, hu, hv⟩ := hcross
        have huv_adj : 𝒯.tree.Adj u v := pxℓ.adj_of_mem_edges huv
        have ⟨hus, hvt⟩ := treeBranch_adj_eq hT hadj.symm hu hv huv_adj
        subst u; subst v
        have ht_mem : t ∈ pxℓ.support :=
          SimpleGraph.Walk.snd_mem_support_of_mem_edges pxℓ huv
        let pxt := pxℓ.takeUntil t ht_mem
        have hpxt_path : pxt.IsPath := hpxℓ.takeUntil ht_mem
        have hpxt_eq : pxt = SimpleGraph.Walk.cons hxw q :=
          congrArg Subtype.val
            ((hT.isAcyclic.subsingleton_path x t).elim ⟨pxt, hpxt_path⟩ ⟨_, hp⟩)
        have hw_pxt : w ∈ pxt.support := by rw [hpxt_eq]; simp
        exact hw_not (SimpleGraph.Walk.support_takeUntil_subset_support pxℓ ht_mem hw_pxt)
      exact (𝒯.bag_subset_edgeVerts_edgeSide hxw).trans (G.edgeVerts_mono hsub)

/-- Adhesions of the induced tree decomposition equal adhesions of `𝒯` (Korhonen,
Observation 3.2). -/
theorem bag_inter_eq_adh (𝒯 : SuperbranchDecomp G) {s t : 𝒯.ι} (hadj : 𝒯.tree.Adj s t) :
    𝒯.bag s ∩ 𝒯.bag t = 𝒯.adh s t := by
  apply Finset.Subset.antisymm
  · have h1 := 𝒯.bag_subset_edgeVerts_edgeSide hadj
    have h2 := 𝒯.bag_subset_edgeVerts_edgeSide hadj.symm
    rw [𝒯.edgeSide_symm hadj] at h2
    calc 𝒯.bag s ∩ 𝒯.bag t
        ⊆ G.edgeVerts (𝒯.edgeSide s t) ∩ G.edgeVerts (G.compl (𝒯.edgeSide s t)) :=
          Finset.inter_subset_inter h1 h2
      _ = 𝒯.adh s t := (G.bd_eq_inter (𝒯.edgeSide_subset s t)).symm
  · exact Finset.subset_inter (𝒯.adh_subset_bag_left hadj)
      (by rw [← 𝒯.adh_symm hadj]; exact 𝒯.adh_subset_bag_left hadj.symm)

end Basic

end SuperbranchDecomp

/-! ## Unbreakability (Korhonen, Section 3.3) -/

namespace Graph

/-- A vertex set `X ⊆ V(G)` is *(s, k)-unbreakable* in `G` if there is no vertex cut `(A, B)` of
order `< k` with `|A ∩ X| ≥ s` and `|B ∩ X| ≥ s` (Korhonen, Section 3.3). -/
def IsUnbreakableSet (G : Graph) (s k : ℕ) (X : Finset ℕ) : Prop :=
  ∀ A B : Finset ℕ, G.IsSeparation A B → (A ∩ B).card < k →
    (A ∩ X).card < s ∨ (B ∩ X).card < s

/-- A graph `G` is *(s, k)-unbreakable* if `V(G)` is `(s, k)`-unbreakable (Korhonen,
Section 3.3). -/
def IsUnbreakable (G : Graph) (s k : ℕ) : Prop :=
  G.IsUnbreakableSet s k (Finset.range G.n)

lemma IsUnbreakableSet.mono {G : Graph} {s s' k k' : ℕ} {X X' : Finset ℕ}
    (h : G.IsUnbreakableSet s k X) (hs : s ≤ s') (hk : k' ≤ k) (hX : X' ⊆ X) :
    G.IsUnbreakableSet s' k' X' := by
  intro A B hsep hord
  rcases h A B hsep (lt_of_lt_of_le hord hk) with hA | hB
  · left; exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_left hX)) (lt_of_lt_of_le hA hs)
  · right; exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_left hX)) (lt_of_lt_of_le hB hs)

end Graph

namespace HGraph

section Unbreakable

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- A vertex set `X ⊆ V(G)` is *(s, k)-unbreakable* in a hypergraph `G` if there is no separation
`(A, Ā)` of order `< k` with `|V(A) ∩ X| ≥ s` and `|V(Ā) ∩ X| ≥ s` (Korhonen, Section 3.3). -/
def IsUnbreakableSet (G : HGraph V E) (s k : ℕ) (X : Finset V) : Prop :=
  ∀ A ⊆ G.edges, G.lam A < k →
    (G.edgeVerts A ∩ X).card < s ∨ (G.edgeVerts (G.compl A) ∩ X).card < s

/-- A hypergraph `G` is *(s, k)-unbreakable* if `V(G)` is `(s, k)`-unbreakable (Korhonen,
Section 3.3). -/
def IsUnbreakable (G : HGraph V E) (s k : ℕ) : Prop :=
  G.IsUnbreakableSet s k G.verts

lemma IsUnbreakableSet.mono {G : HGraph V E} {s s' k k' : ℕ} {X X' : Finset V}
    (h : G.IsUnbreakableSet s k X) (hs : s ≤ s') (hk : k' ≤ k) (hX : X' ⊆ X) :
    G.IsUnbreakableSet s' k' X' := by
  intro A hA hord
  rcases h A hA (lt_of_lt_of_le hord hk) with h1 | h2
  · left; exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_left hX)) (lt_of_lt_of_le h1 hs)
  · right; exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_left hX)) (lt_of_lt_of_le h2 hs)

/-- If `X` is `(s, k)`-unbreakable in `G`, then `X` is `(s + k, k)`-unbreakable for vertex cuts
of `P(G)` (Korhonen, Section 3.3). -/
lemma IsUnbreakableSet.primal_cut {G : HGraph V E} {s k : ℕ} {X : Finset V}
    (h : G.IsUnbreakableSet s k X) {A B : Finset V}
    (hcover : A ∪ B = G.verts)
    (hcut : ∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.primalSimple.Adj u v)
    (hord : (A ∩ B).card < k) :
    (A ∩ X).card < s + k ∨ (B ∩ X).card < s + k := by
  obtain ⟨C, hC, hCA, hCB⟩ := G.exists_sep_of_primal_cut hcover hcut
  have hbd_sub : G.bd C ⊆ A ∩ B := by
    rw [G.bd_eq_inter hC]
    exact Finset.inter_subset_inter hCA hCB
  have hlam : G.lam C < k := lt_of_le_of_lt (Finset.card_le_card hbd_sub) hord
  have hA_sub : (A \ B) ∩ X ⊆ G.edgeVerts C ∩ X := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_sdiff] at hv
    refine Finset.mem_inter.mpr ⟨?_, hv.2⟩
    have hvG : v ∈ G.verts := by rw [← hcover]; exact Finset.mem_union_left _ hv.1.1
    have hvU : v ∈ G.edgeVerts C ∪ G.edgeVerts (G.compl C) := by
      rw [← G.edgeVerts_union, G.union_compl hC]; exact hvG
    exact (Finset.mem_union.mp hvU).resolve_right (fun h => hv.1.2 (hCB h))
  have hB_sub : (B \ A) ∩ X ⊆ G.edgeVerts (G.compl C) ∩ X := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_sdiff] at hv
    refine Finset.mem_inter.mpr ⟨?_, hv.2⟩
    have hvG : v ∈ G.verts := by rw [← hcover]; exact Finset.mem_union_right _ hv.1.1
    have hvU : v ∈ G.edgeVerts C ∪ G.edgeVerts (G.compl C) := by
      rw [← G.edgeVerts_union, G.union_compl hC]; exact hvG
    exact (Finset.mem_union.mp hvU).resolve_left (fun h => hv.1.2 (hCA h))
  have hAX : (A ∩ X).card ≤ ((A \ B) ∩ X).card + (A ∩ B).card := by
    have hsub : A ∩ X ⊆ ((A \ B) ∩ X) ∪ (A ∩ B) := by
      intro v hv
      rw [Finset.mem_inter] at hv
      by_cases hvB : v ∈ B
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv.1, hvB⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hv.1, hvB⟩, hv.2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hBX : (B ∩ X).card ≤ ((B \ A) ∩ X).card + (A ∩ B).card := by
    have hsub : B ∩ X ⊆ ((B \ A) ∩ X) ∪ (A ∩ B) := by
      intro v hv
      rw [Finset.mem_inter] at hv
      by_cases hvA : v ∈ A
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvA, hv.1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hv.1, hvA⟩, hv.2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rcases h C hC hlam with h1 | h2
  · left; have := Finset.card_le_card hA_sub; omega
  · right; have := Finset.card_le_card hB_sub; omega

/-- If `X` is `(s, k)`-unbreakable for vertex cuts of `P(G)`, then `X` is `(s, k)`-unbreakable in
`G` (Korhonen, Section 3.3). -/
lemma isUnbreakableSet_of_primal_cut {G : HGraph V E} {s k : ℕ} {X : Finset V}
    (h : ∀ A B : Finset V, A ∪ B = G.verts →
      (∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.primalSimple.Adj u v) →
      (A ∩ B).card < k → (A ∩ X).card < s ∨ (B ∩ X).card < s) :
    G.IsUnbreakableSet s k X := by
  intro A hA hlam
  obtain ⟨hcov, hcut⟩ := G.primal_cut_of_sep hA
  have hord : (G.edgeVerts A ∩ G.edgeVerts (G.compl A)).card < k := by
    rwa [← G.bd_eq_inter hA]
  exact h _ _ hcov hcut hord

end Unbreakable

end HGraph

/-! ## Unbreakable decompositions and Observations 3.3 & 3.4 -/

/-- A superbranch decomposition `𝒯` of `G` is *(s, k)-unbreakable* if `V(torso(t))` is
`(s, k)`-unbreakable in `G` for every internal node `t` (Korhonen, Section 3.3). -/
def SuperbranchDecomp.IsUnbreakable {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} (𝒯 : SuperbranchDecomp G) (s k : ℕ) : Prop :=
  ∀ t : 𝒯.ι, 2 ≤ 𝒯.tree.degree t → G.IsUnbreakableSet s k (𝒯.torso t).verts

/-- Every torso `torso(t)` of `𝒯` is `(s, k)`-unbreakable as a hypergraph (Korhonen,
Section 3.3). -/
def SuperbranchDecomp.HasUnbreakableTorsos {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} (𝒯 : SuperbranchDecomp G) (s k : ℕ) : Prop :=
  ∀ t : 𝒯.ι, 2 ≤ 𝒯.tree.degree t → (𝒯.torso t).IsUnbreakable s k

/-- An `(s, k)`-unbreakable superbranch decomposition has `(s, k)`-unbreakable torsos (Korhonen,
Section 3.3). -/
lemma SuperbranchDecomp.IsUnbreakable.hasUnbreakableTorsos {V E : Type*}
    [DecidableEq V] [DecidableEq E] {G : HGraph V E} {𝒯 : SuperbranchDecomp G} {s k : ℕ}
    (h : 𝒯.IsUnbreakable s k) : 𝒯.HasUnbreakableTorsos s k := by
  intro t ht A hA hlam
  have hlamG : G.lam (𝒯.expandTorso t A) < k := by rwa [← 𝒯.lam_torso ht hA]
  have hsub₁ : (𝒯.torso t).edgeVerts A ⊆ G.edgeVerts (𝒯.expandTorso t A) := by
    intro v hv
    obtain ⟨w, hwA, hvw⟩ := HGraph.mem_edgeVerts.mp hv
    obtain ⟨⟨e, hew, _, hve⟩, _⟩ := HGraph.mem_bd.mp hvw
    exact HGraph.mem_edgeVerts.mpr ⟨e,
      Finset.mem_biUnion.mpr ⟨w, Finset.mem_inter.mpr ⟨hwA, hA hwA⟩, hew⟩, hve⟩
  have hsub₂ : (𝒯.torso t).edgeVerts ((𝒯.torso t).compl A) ⊆
      G.edgeVerts (G.compl (𝒯.expandTorso t A)) := by
    rw [← 𝒯.expandTorso_compl ht hA]
    intro v hv
    obtain ⟨w, hwC, hvw⟩ := HGraph.mem_edgeVerts.mp hv
    obtain ⟨⟨e, hew, _, hve⟩, _⟩ := HGraph.mem_bd.mp hvw
    exact HGraph.mem_edgeVerts.mpr ⟨e,
      Finset.mem_biUnion.mpr ⟨w, Finset.mem_inter.mpr ⟨hwC, HGraph.compl_subset _ _ hwC⟩, hew⟩, hve⟩
  rcases h t ht (𝒯.expandTorso t A) (𝒯.expandTorso_subset t A) hlamG with h1 | h2
  · left
    exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_right hsub₁)) h1
  · right
    exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_right hsub₂)) h2

namespace TreeDecomp

/-- A tree decomposition `D` of `G` is *(s, k)-unbreakable* if every bag `D.bag t` is
`(s, k)`-unbreakable in `G` (Korhonen, Section 3.3). -/
def IsUnbreakable (G : Graph) (s k : ℕ) (D : TreeDecomp) : Prop :=
  ∀ t : Fin D.k, G.IsUnbreakableSet s k (D.bag t)

/-- **Korhonen, Observation 3.3:**
> A `k`-lean tree decomposition is `(i, i)`-unbreakable for all `i ≤ k`. -/
theorem IsLean.isUnbreakable {G : Graph} {k : ℕ} {D : TreeDecomp} (hlean : D.IsLean G k)
    {i : ℕ} (hi : i ≤ k) : D.IsUnbreakable G i i := by
  intro t A B hsep hord
  have hmin := lean_side hlean t hsep (lt_of_lt_of_le hord hi)
  have hA : (A ∩ D.bag t).card = (D.bag t ∩ A).card := by rw [Finset.inter_comm]
  have hB : (B ∩ D.bag t).card = (D.bag t ∩ B).card := by rw [Finset.inter_comm]
  omega

/-- A *non-`k`-lean-witness* for a tree decomposition `D` of `G` (Korhonen, Section 3.3):
a quadruple `(A, B, t₁, t₂)` such that `(A, B)` is a vertex cut of order `< k`,
`|bag(t₁) ∩ A| > |A ∩ B|`, `|bag(t₂) ∩ B| > |A ∩ B|`, and every `(t₁, t₂)`-adhesion has size
`> |A ∩ B|`. -/
def IsNonLeanWitness (G : Graph) (k : ℕ) (D : TreeDecomp)
    (A B : Finset ℕ) (t₁ t₂ : Fin D.k) : Prop :=
  G.IsSeparation A B ∧
  (A ∩ B).card < k ∧
  (A ∩ B).card < (D.bag t₁ ∩ A).card ∧
  (A ∩ B).card < (D.bag t₂ ∩ B).card ∧
  ∀ S, D.IsPathAdhesion t₁ t₂ S → (A ∩ B).card < S.card

/-- **Korhonen, Observation 3.4:**
> A tree decomposition `𝒯` is `k`-lean if and only if `adhsize(𝒯) < k` and there are no
> non-`k`-lean-witnesses for `𝒯`. -/
theorem isLean_iff_no_nonLeanWitness {G : Graph} {k : ℕ} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) :
    D.IsLean G k ↔
      (∀ s t : Fin D.k, D.tree.Adj s t → (D.bag s ∩ D.bag t).card < k) ∧
      ¬ ∃ A B t₁ t₂, D.IsNonLeanWitness G k A B t₁ t₂ := by
  classical
  constructor
  · intro hlean
    refine ⟨hlean.2.1, ?_⟩
    rintro ⟨A, B, t₁, t₂, hsep, hord, h1, h2, hadh⟩
    have hS : G.IsSeparator (D.bag t₁ ∩ A) (D.bag t₂ ∩ B) (A ∩ B) :=
      hsep.isSeparator hD.graph_isValid Finset.inter_subset_right Finset.inter_subset_right
    have hlt : (A ∩ B).card < min k (min (D.bag t₁ ∩ A).card (D.bag t₂ ∩ B).card) := by omega
    obtain ⟨S, hS_adh, hS_card⟩ :=
      hlean.2.2 t₁ t₂ (D.bag t₁ ∩ A) (D.bag t₂ ∩ B)
        Finset.inter_subset_left Finset.inter_subset_left (A ∩ B) hS hlt
    have := hadh S hS_adh
    omega
  · rintro ⟨hadh_lt, hnowit⟩
    refine ⟨hD, hadh_lt, fun t₁ t₂ X₁ X₂ hX₁ hX₂ S hS hlt => ?_⟩
    by_contra hno
    push Not at hno
    -- Construct the vertex cut `(A, B)` with `A ∩ B = S`, `X₁ ⊆ A`, `X₂ ⊆ B` using
    -- reachability in `G - S` from `X₁ \ S`.
    let R : Finset ℕ := (Finset.range G.n).filter fun v =>
      ∃ (hv : v ∉ S) (u : ℕ) (hu : u ∈ X₁ \ S),
        (G.adj.induce {w : ℕ | w ∉ S}).Reachable ⟨u, (Finset.mem_sdiff.mp hu).2⟩ ⟨v, hv⟩
    let A : Finset ℕ := R ∪ S
    let B : Finset ℕ := (Finset.range G.n \ R) ∪ S
    have hR_sub : R ⊆ Finset.range G.n := Finset.filter_subset _ _
    have hR_disj : Disjoint R S := by
      rw [Finset.disjoint_left]
      intro v hv
      obtain ⟨hvnot, _⟩ := (Finset.mem_filter.mp hv).2
      exact hvnot
    have hAB_inter : A ∩ B = S := by
      ext v
      simp only [A, B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hvR | hvS, ⟨_, hvnotR⟩ | hvS'⟩
        · exact (hvnotR hvR).elim
        · exact hvS'
        · exact hvS
        · exact hvS
      · intro hvS; exact ⟨Or.inr hvS, Or.inr hvS⟩
    have hsep : G.IsSeparation A B := by
      refine ⟨?_, ?_⟩
      · ext v
        simp only [A, B, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ((hvR | hvS) | (⟨hv, _⟩ | hvS))
          · exact hR_sub hvR
          · exact hS.1 hvS
          · exact hv
          · exact hS.1 hvS
        · intro hv
          by_cases hvR : v ∈ R
          · exact Or.inl (Or.inl hvR)
          · exact Or.inr (Or.inl ⟨hv, hvR⟩)
      · intro u hu v hv hadj
        have huR : u ∈ R := by
          rw [Finset.mem_sdiff] at hu
          rcases Finset.mem_union.mp hu.1 with h | h
          · exact h
          · exact (hu.2 (Finset.mem_union_right _ h)).elim
        have hvnotS : v ∉ S := fun hvS =>
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hvS)
        have hvnotR : v ∉ R := fun hvR =>
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hvR)
        obtain ⟨hu_notS, x, hx, hreach⟩ := (Finset.mem_filter.mp huR).2
        have hv_lt : v < G.n := (hD.graph_isValid.adj_lt hadj).2
        have hstep : (G.adj.induce {w : ℕ | w ∉ S}).Adj ⟨u, hu_notS⟩ ⟨v, hvnotS⟩ := hadj
        exact hvnotR (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt,
          hvnotS, x, hx, hreach.trans hstep.reachable⟩)
    have hX₁A : X₁ ⊆ A := by
      intro u hu
      by_cases huS : u ∈ S
      · exact Finset.mem_union_right _ huS
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ?_)
        have hu_lt : u < G.n := hD.2.2.2.2.1 t₁ u (hX₁ hu)
        exact ⟨Finset.mem_range.mpr hu_lt, huS, u, Finset.mem_sdiff.mpr ⟨hu, huS⟩,
          SimpleGraph.Reachable.refl _⟩
    have hX₂B : X₂ ⊆ B := by
      intro v hv
      by_cases hvS : v ∈ S
      · exact Finset.mem_union_right _ hvS
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ?_)
        have hv_lt : v < G.n := hD.2.2.2.2.1 t₂ v (hX₂ hv)
        refine ⟨Finset.mem_range.mpr hv_lt, fun hvR => ?_⟩
        obtain ⟨_, u, hu, hreach⟩ := (Finset.mem_filter.mp hvR).2
        obtain ⟨w⟩ := hreach
        have hS' := (Graph.isSeparator_iff_walk.mp hS).2 u (Finset.mem_sdiff.mp hu).1 v hv
          (w.map (SimpleGraph.Embedding.induce {x : ℕ | x ∉ S}).toHom)
        obtain ⟨z, hz_supp, hzS⟩ := hS'
        have hz_not : z ∉ S := by
          have hmem : ∀ {a b : {x : ℕ | x ∉ S}} (p : (G.adj.induce {x : ℕ | x ∉ S}).Walk a b),
              ∀ y ∈ (p.map (SimpleGraph.Embedding.induce {x : ℕ | x ∉ S}).toHom).support, y ∉ S := by
            intro a b p
            induction p with
            | @nil a' =>
              intro y hy
              simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil,
                List.mem_singleton] at hy
              exact hy ▸ a'.2
            | @cons a' b' c' hab' q ih =>
              intro y hy
              simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons,
                List.mem_cons] at hy
              rcases hy with rfl | hy'
              · exact a'.2
              · exact ih y hy'
          exact hmem w z hz_supp
        exact hz_not hzS
    have h1 : (A ∩ B).card < (D.bag t₁ ∩ A).card := by
      rw [hAB_inter]
      have hle : X₁.card ≤ (D.bag t₁ ∩ A).card :=
        Finset.card_le_card (Finset.subset_inter hX₁ hX₁A)
      omega
    have h2 : (A ∩ B).card < (D.bag t₂ ∩ B).card := by
      rw [hAB_inter]
      have hle : X₂.card ≤ (D.bag t₂ ∩ B).card :=
        Finset.card_le_card (Finset.subset_inter hX₂ hX₂B)
      omega
    exact hnowit ⟨A, B, t₁, t₂, hsep, by rw [hAB_inter]; omega, h1, h2,
      fun T hT => by rw [hAB_inter]; exact hno T hT⟩

end TreeDecomp

end MinorDecomp
