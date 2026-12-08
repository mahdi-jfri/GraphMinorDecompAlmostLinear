module

public import MinorDecomp.Lean.Defs
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import MinorDecomp.Wram.FastArithHook

/-!
# Hypergraphs, separations, contractions and submodularity

This file formalizes Section 3.1 ("Basic definitions") of Korhonen, *Linear-Time Algorithms for
`k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*, arXiv:2411.02658v1:

* Finite hypergraphs `HGraph V E` with `V(G) = ⋃_{e ∈ E(G)} V(e)`, rank, normality,
  multiplicity, multiplicity-`p`-violators, primal graph `primalSimple`, and graph hypergraph
  `HGraph.ofGraph` (`H(G)`).
* Hypergraph separations, boundaries `bd`, connectivity `lam` (`λ`), and symmetric submodularity
  of `lam` (plus its posimodular form `lam (A \ B) + lam (B \ A) ≤ lam A + lam B`).
* Hypergraph contractions `G ◁ A` (`contractSet`), with the expansion map `B ▷ A` (`expandSet`),
  boundary preservation, and normality preservation.
-/

@[expose] public section

namespace MinorDecomp

namespace Graph

end Graph

/-! ## Finite hypergraphs -/

/-- A finite hypergraph `G` with vertex type `V` and hyperedge type `E` (Korhonen, Section 3.1):
consists of a finite set of hyperedges `edges` and an incidence map `inc : E → Finset V`. Its
vertex set is defined as `V(G) = ⋃_{e ∈ E(G)} V(e)`, so isolated vertices are excluded by
construction. -/
structure HGraph (V E : Type*) where
  /-- The set `E(G)` of hyperedges. -/
  edges : Finset E
  /-- For each hyperedge `e`, the set `V(e)` of vertices incident to `e`. -/
  inc : E → Finset V

namespace HGraph

section Basic

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- For `A ⊆ E(G)`, the set `V(A) = ⋃_{e ∈ A} V(e)` of vertices incident to `A`. -/
def edgeVerts (G : HGraph V E) (A : Finset E) : Finset V :=
  A.biUnion G.inc

/-- The vertex set `V(G) = ⋃_{e ∈ E(G)} V(e)` of `G`. -/
def verts (G : HGraph V E) : Finset V :=
  G.edgeVerts G.edges

/-- The complement `Ā = E(G) \ A` of a hyperedge subset `A`. -/
def compl (G : HGraph V E) (A : Finset E) : Finset E :=
  G.edges \ A

/-- The boundary `bd_G(A) = V(A ∩ E(G)) ∩ V(E(G) \ A)` of `A`.
Intersecting with `G.edges` ensures that symmetry and submodularity hold unconditionally. -/
def bd (G : HGraph V E) (A : Finset E) : Finset V :=
  G.edgeVerts (A ∩ G.edges) ∩ G.edgeVerts (G.edges \ A)

/-- The connectivity function `λ_G(A) = |bd_G(A)|`. -/
def lam (G : HGraph V E) (A : Finset E) : ℕ :=
  (G.bd A).card

/-- The size `‖G‖ = |E(G)| + ∑_{e ∈ E(G)} |V(e)|` of `G`. -/
def size (G : HGraph V E) : ℕ :=
  G.edges.card + G.edges.sum (fun e => (G.inc e).card)

/-- The rank `rank(G) = max_{e ∈ E(G)} |V(e)|` of `G` (or `0` if `E(G) = ∅`). -/
def rank (G : HGraph V E) : ℕ :=
  G.edges.sup (fun e => (G.inc e).card)

/-- The set `inc_G(v) = {e ∈ E(G) : v ∈ V(e)}` of hyperedges incident to `v`. -/
def incEdges (G : HGraph V E) (v : V) : Finset E :=
  G.edges.filter (fun e => v ∈ G.inc e)

/-- A hypergraph `G` is *normal* if every vertex `v ∈ V(G)` occurs in at least two distinct
hyperedges of `G` (Korhonen, Section 3.1). -/
def IsNormal (G : HGraph V E) : Prop :=
  ∀ v ∈ G.verts, 2 ≤ (G.incEdges v).card

/-- The multiplicity of a hyperedge `e` in `G`: the number of hyperedges `e' ∈ E(G)` with
`V(e') = V(e)` (Korhonen, Section 3.1). -/
def edgeMult (G : HGraph V E) (e : E) : ℕ :=
  (G.edges.filter (fun e' => G.inc e' = G.inc e)).card

/-- The multiplicity of `G`: the maximum multiplicity of its hyperedges (or `0` if `E(G) = ∅`). -/
def multiplicity (G : HGraph V E) : ℕ :=
  G.edges.sup G.edgeMult

/-- A *multiplicity-`p`-violator* in `G` is a set `A ⊆ E(G)` of size `p + 1` whose hyperedges all
have the same vertex set (Korhonen, Section 3.1). -/
def IsMultViolator (G : HGraph V E) (p : ℕ) (A : Finset E) : Prop :=
  A ⊆ G.edges ∧ A.card = p + 1 ∧ ∀ e₁ ∈ A, ∀ e₂ ∈ A, G.inc e₁ = G.inc e₂

/-- The primal graph `P(G)` of a hypergraph `G` as a `SimpleGraph V`: distinct vertices `u, v`
are adjacent when some hyperedge `e ∈ E(G)` contains both `u` and `v`. -/
def primalSimple (G : HGraph V E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ G.edges, u ∈ G.inc e ∧ v ∈ G.inc e
  symm := ⟨fun _ _ ⟨h, e, he, hu, hv⟩ => ⟨h.symm, e, he, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Two hypergraph separations `(A, Ā)` and `(B, B̄)` are *parallel* if some orientation of one
is a subset of some orientation of the other (Korhonen, Section 3.1). -/
def IsParallel (G : HGraph V E) (A B : Finset E) : Prop :=
  A ⊆ B ∨ A ⊆ G.compl B ∨ G.compl A ⊆ B ∨ G.compl A ⊆ G.compl B

/-! ### Basic lemmas on `edgeVerts`, `compl`, `bd`, and `lam` -/

omit [DecidableEq E] in
lemma mem_edgeVerts {G : HGraph V E} {A : Finset E} {v : V} :
    v ∈ G.edgeVerts A ↔ ∃ e ∈ A, v ∈ G.inc e :=
  Finset.mem_biUnion

omit [DecidableEq E] in
lemma mem_verts {G : HGraph V E} {v : V} :
    v ∈ G.verts ↔ ∃ e ∈ G.edges, v ∈ G.inc e :=
  Finset.mem_biUnion

omit [DecidableEq E] in
@[simp] lemma edgeVerts_empty (G : HGraph V E) : G.edgeVerts ∅ = ∅ :=
  Finset.biUnion_empty

omit [DecidableEq E] in
@[simp] lemma edgeVerts_singleton (G : HGraph V E) (e : E) : G.edgeVerts {e} = G.inc e :=
  Finset.singleton_biUnion

lemma edgeVerts_union (G : HGraph V E) (A B : Finset E) :
    G.edgeVerts (A ∪ B) = G.edgeVerts A ∪ G.edgeVerts B :=
  Finset.union_biUnion

omit [DecidableEq E] in
lemma edgeVerts_mono (G : HGraph V E) {A B : Finset E} (h : A ⊆ B) :
    G.edgeVerts A ⊆ G.edgeVerts B :=
  Finset.biUnion_subset_biUnion_of_subset_left G.inc h

omit [DecidableEq E] in
lemma edgeVerts_subset_verts (G : HGraph V E) {A : Finset E} (h : A ⊆ G.edges) :
    G.edgeVerts A ⊆ G.verts :=
  G.edgeVerts_mono h

omit [DecidableEq E] in
lemma inc_subset_verts (G : HGraph V E) {e : E} (he : e ∈ G.edges) :
    G.inc e ⊆ G.verts := by
  rw [← G.edgeVerts_singleton]
  exact G.edgeVerts_subset_verts (Finset.singleton_subset_iff.mpr he)

omit [DecidableEq V] in
lemma compl_subset (G : HGraph V E) (A : Finset E) : G.compl A ⊆ G.edges :=
  Finset.sdiff_subset

omit [DecidableEq V] in
lemma compl_compl (G : HGraph V E) {A : Finset E} (hA : A ⊆ G.edges) :
    G.compl (G.compl A) = A := by
  simp only [compl, Finset.sdiff_sdiff_eq_self hA]

omit [DecidableEq V] in
lemma compl_empty (G : HGraph V E) : G.compl ∅ = G.edges :=
  Finset.sdiff_empty

omit [DecidableEq V] in
lemma union_compl (G : HGraph V E) {A : Finset E} (hA : A ⊆ G.edges) :
    A ∪ G.compl A = G.edges :=
  Finset.union_sdiff_of_subset hA

omit [DecidableEq V] in
lemma mem_compl {G : HGraph V E} {A : Finset E} {e : E} :
    e ∈ G.compl A ↔ e ∈ G.edges ∧ e ∉ A :=
  Finset.mem_sdiff

omit [DecidableEq V] in
lemma compl_union (G : HGraph V E) (A B : Finset E) :
    G.compl (A ∪ B) = G.compl A ∩ G.compl B := by
  ext e; simp only [compl, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto

omit [DecidableEq V] in
lemma compl_inter (G : HGraph V E) (A B : Finset E) :
    G.compl (A ∩ B) = G.compl A ∪ G.compl B := by
  ext e; simp only [compl, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto

lemma bd_eq_inter (G : HGraph V E) {A : Finset E} (hA : A ⊆ G.edges) :
    G.bd A = G.edgeVerts A ∩ G.edgeVerts (G.compl A) := by
  simp only [bd, compl, Finset.inter_eq_left.mpr hA]

lemma mem_bd {G : HGraph V E} {A : Finset E} {v : V} :
    v ∈ G.bd A ↔ (∃ e ∈ A, e ∈ G.edges ∧ v ∈ G.inc e) ∧ (∃ e ∈ G.edges, e ∉ A ∧ v ∈ G.inc e) := by
  simp only [bd, Finset.mem_inter, mem_edgeVerts, Finset.mem_sdiff]
  exact and_congr
    ⟨fun ⟨e, ⟨h1, h2⟩, h3⟩ => ⟨e, h1, h2, h3⟩, fun ⟨e, h1, h2, h3⟩ => ⟨e, ⟨h1, h2⟩, h3⟩⟩
    ⟨fun ⟨e, ⟨h1, h2⟩, h3⟩ => ⟨e, h1, h2, h3⟩, fun ⟨e, h1, h2, h3⟩ => ⟨e, ⟨h1, h2⟩, h3⟩⟩

lemma mem_bd_of_subset {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges) {v : V} :
    v ∈ G.bd A ↔ (∃ e ∈ A, v ∈ G.inc e) ∧ (∃ e ∈ G.compl A, v ∈ G.inc e) := by
  rw [G.bd_eq_inter hA, Finset.mem_inter, mem_edgeVerts, mem_edgeVerts]

lemma bd_subset_verts (G : HGraph V E) (A : Finset E) : G.bd A ⊆ G.verts := by
  intro v hv
  obtain ⟨⟨e, _, heG, hve⟩, _⟩ := mem_bd.mp hv
  exact mem_verts.mpr ⟨e, heG, hve⟩

lemma bd_subset_edgeVerts (G : HGraph V E) {A : Finset E} (hA : A ⊆ G.edges) :
    G.bd A ⊆ G.edgeVerts A := by
  rw [G.bd_eq_inter hA]; exact Finset.inter_subset_left

lemma bd_subset_edgeVerts_compl (G : HGraph V E) (A : Finset E) :
    G.bd A ⊆ G.edgeVerts (G.compl A) :=
  Finset.inter_subset_right

@[simp] lemma bd_compl (G : HGraph V E) (A : Finset E) : G.bd (G.compl A) = G.bd A := by
  ext v
  simp only [mem_bd, mem_compl]
  constructor
  · rintro ⟨⟨e₁, ⟨he₁G, he₁A⟩, _, hv₁⟩, ⟨e₂, he₂G, hnot, hv₂⟩⟩
    have he₂A : e₂ ∈ A := by tauto
    exact ⟨⟨e₂, he₂A, he₂G, hv₂⟩, ⟨e₁, he₁G, he₁A, hv₁⟩⟩
  · rintro ⟨⟨e₁, he₁A, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂A, hv₂⟩⟩
    exact ⟨⟨e₂, ⟨he₂G, he₂A⟩, he₂G, hv₂⟩, ⟨e₁, he₁G, fun ⟨_, h⟩ => h he₁A, hv₁⟩⟩

@[simp] lemma lam_compl (G : HGraph V E) (A : Finset E) : G.lam (G.compl A) = G.lam A := by
  simp only [lam, bd_compl]

@[simp] lemma bd_empty (G : HGraph V E) : G.bd ∅ = ∅ := by
  ext v; simp [mem_bd]

@[simp] lemma lam_empty (G : HGraph V E) : G.lam ∅ = 0 := by
  simp [lam]

@[simp] lemma bd_edges (G : HGraph V E) : G.bd G.edges = ∅ := by
  rw [← G.compl_empty, bd_compl, bd_empty]

@[simp] lemma lam_edges (G : HGraph V E) : G.lam G.edges = 0 := by
  simp [lam]

lemma bd_inter_edges (G : HGraph V E) (A : Finset E) : G.bd (A ∩ G.edges) = G.bd A := by
  ext v
  simp only [mem_bd, Finset.mem_inter]
  constructor
  · rintro ⟨⟨e₁, ⟨h1, _⟩, h2, h3⟩, ⟨e₂, h4, h5, h6⟩⟩
    exact ⟨⟨e₁, h1, h2, h3⟩, ⟨e₂, h4, fun h => h5 ⟨h, h4⟩, h6⟩⟩
  · rintro ⟨⟨e₁, h1, h2, h3⟩, ⟨e₂, h4, h5, h6⟩⟩
    exact ⟨⟨e₁, ⟨h1, h2⟩, h2, h3⟩, ⟨e₂, h4, fun ⟨h, _⟩ => h5 h, h6⟩⟩

lemma lam_inter_edges (G : HGraph V E) (A : Finset E) : G.lam (A ∩ G.edges) = G.lam A := by
  simp only [lam, bd_inter_edges]

lemma bd_singleton_subset (G : HGraph V E) (e : E) : G.bd {e} ⊆ G.inc e := by
  intro v hv
  obtain ⟨⟨e', he', _, hv'⟩, _⟩ := mem_bd.mp hv
  rw [Finset.mem_singleton.mp he'] at hv'
  exact hv'

lemma lam_singleton_le_rank (G : HGraph V E) {e : E} (he : e ∈ G.edges) :
    G.lam {e} ≤ G.rank := by
  calc G.lam {e} ≤ (G.inc e).card := Finset.card_le_card (G.bd_singleton_subset e)
    _ ≤ G.rank := Finset.le_sup (f := fun e => (G.inc e).card) he

/-- Symmetric submodularity of `λ_G` (Korhonen, Section 3.1). -/
theorem lam_submodular (G : HGraph V E) (A B : Finset E) :
    G.lam (A ∪ B) + G.lam (A ∩ B) ≤ G.lam A + G.lam B := by
  have hsub_union : G.bd (A ∪ B) ⊆ G.bd A ∪ G.bd B := by
    intro v hv
    obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂AB, hv₂⟩⟩ := mem_bd.mp hv
    rw [Finset.mem_union] at he₁ ⊢
    rcases he₁ with he₁A | he₁B
    · exact Or.inl (mem_bd.mpr ⟨⟨e₁, he₁A, he₁G, hv₁⟩,
        ⟨e₂, he₂G, fun h => he₂AB (Finset.mem_union_left _ h), hv₂⟩⟩)
    · exact Or.inr (mem_bd.mpr ⟨⟨e₁, he₁B, he₁G, hv₁⟩,
        ⟨e₂, he₂G, fun h => he₂AB (Finset.mem_union_right _ h), hv₂⟩⟩)
  have hsub_inter : G.bd (A ∩ B) ⊆ G.bd A ∪ G.bd B := by
    intro v hv
    obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂AB, hv₂⟩⟩ := mem_bd.mp hv
    rw [Finset.mem_inter] at he₁
    rw [Finset.mem_union]
    by_cases he₂A : e₂ ∈ A
    · have he₂B : e₂ ∉ B := fun h => he₂AB (Finset.mem_inter.mpr ⟨he₂A, h⟩)
      exact Or.inr (mem_bd.mpr ⟨⟨e₁, he₁.2, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂B, hv₂⟩⟩)
    · exact Or.inl (mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂A, hv₂⟩⟩)
  have hsub_both : G.bd (A ∪ B) ∩ G.bd (A ∩ B) ⊆ G.bd A ∩ G.bd B := by
    intro v hv
    rw [Finset.mem_inter] at hv ⊢
    obtain ⟨_, ⟨e₂, he₂G, he₂AB, hv₂⟩⟩ := mem_bd.mp hv.1
    obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, _⟩ := mem_bd.mp hv.2
    rw [Finset.mem_inter] at he₁
    exact ⟨mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩,
        ⟨e₂, he₂G, fun h => he₂AB (Finset.mem_union_left _ h), hv₂⟩⟩,
      mem_bd.mpr ⟨⟨e₁, he₁.2, he₁G, hv₁⟩,
        ⟨e₂, he₂G, fun h => he₂AB (Finset.mem_union_right _ h), hv₂⟩⟩⟩
  have h1 : (G.bd (A ∪ B) ∪ G.bd (A ∩ B)).card ≤ (G.bd A ∪ G.bd B).card :=
    Finset.card_le_card (Finset.union_subset hsub_union hsub_inter)
  have h2 : (G.bd (A ∪ B) ∩ G.bd (A ∩ B)).card ≤ (G.bd A ∩ G.bd B).card :=
    Finset.card_le_card hsub_both
  have heq₁ := Finset.card_union_add_card_inter (G.bd (A ∪ B)) (G.bd (A ∩ B))
  have heq₂ := Finset.card_union_add_card_inter (G.bd A) (G.bd B)
  simp only [lam]
  omega

/-- Posimodularity of `λ_G`: `λ(A \ B) + λ(B \ A) ≤ λ(A) + λ(B)`. -/
theorem lam_sdiff_add_sdiff (G : HGraph V E) (A B : Finset E) :
    G.lam (A \ B) + G.lam (B \ A) ≤ G.lam A + G.lam B := by
  have hsub := G.lam_submodular A (G.compl B)
  rw [G.lam_compl] at hsub
  have h1 : G.lam (A ∩ G.compl B) = G.lam (A \ B) := by
    rw [← G.lam_inter_edges (A \ B)]
    congr 1; ext e; simp only [compl, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have h2 : G.lam (A ∪ G.compl B) = G.lam (B \ A) := by
    rw [← G.lam_compl (A ∪ G.compl B), ← G.lam_inter_edges (B \ A)]
    congr 1; ext e; simp only [compl, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
  omega

/-! ### Normality lemmas -/

lemma IsNormal.exists_other_edge {G : HGraph V E} (hnorm : G.IsNormal) {v : V} (hv : v ∈ G.verts)
    (e : E) : ∃ e' ∈ G.edges, e' ≠ e ∧ v ∈ G.inc e' := by
  have hcard : 2 ≤ (G.incEdges v).card := hnorm v hv
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.incEdges v).card)
  simp only [incEdges, Finset.mem_filter] at he₁ he₂
  by_cases h1 : e₁ = e
  · exact ⟨e₂, he₂.1, h1 ▸ hne.symm, he₂.2⟩
  · exact ⟨e₁, he₁.1, h1, he₁.2⟩

lemma IsNormal.edgeVerts_compl_singleton {G : HGraph V E} (hnorm : G.IsNormal) (e : E) :
    G.edgeVerts (G.compl {e}) = G.verts := by
  apply Finset.Subset.antisymm (G.edgeVerts_subset_verts (G.compl_subset _))
  intro v hv
  obtain ⟨e', he'G, hne, hv'⟩ := hnorm.exists_other_edge hv e
  exact mem_edgeVerts.mpr ⟨e', mem_compl.mpr ⟨he'G, Finset.notMem_singleton.mpr hne⟩, hv'⟩

lemma IsNormal.bd_singleton {G : HGraph V E} (hnorm : G.IsNormal) {e : E} (he : e ∈ G.edges) :
    G.bd {e} = G.inc e := by
  rw [G.bd_eq_inter (Finset.singleton_subset_iff.mpr he), G.edgeVerts_singleton,
    hnorm.edgeVerts_compl_singleton e, Finset.inter_eq_left.mpr (G.inc_subset_verts he)]

lemma IsNormal.lam_singleton {G : HGraph V E} (hnorm : G.IsNormal) {e : E} (he : e ∈ G.edges) :
    G.lam {e} = (G.inc e).card := by
  simp only [lam, hnorm.bd_singleton he]

/-! ### Separations and primal vertex cuts -/

/-- A separation `(A, Ā)` of `G` induces a vertex cut `(V(A), V(Ā))` of `P(G)` with
`V(A) ∩ V(Ā) = bd(A)` (Korhonen, Section 3.1). -/
lemma primal_cut_of_sep (G : HGraph V E) {A : Finset E} (hA : A ⊆ G.edges) :
    G.edgeVerts A ∪ G.edgeVerts (G.compl A) = G.verts ∧
    ∀ u ∈ G.edgeVerts A \ G.edgeVerts (G.compl A),
      ∀ v ∈ G.edgeVerts (G.compl A) \ G.edgeVerts A, ¬ G.primalSimple.Adj u v := by
  refine ⟨by rw [← G.edgeVerts_union, G.union_compl hA]; rfl, ?_⟩
  intro u hu v hv ⟨_, e, heG, hue, hve⟩
  by_cases heA : e ∈ A
  · exact (Finset.mem_sdiff.mp hv).2 (mem_edgeVerts.mpr ⟨e, heA, hve⟩)
  · exact (Finset.mem_sdiff.mp hu).2 (mem_edgeVerts.mpr ⟨e, mem_compl.mpr ⟨heG, heA⟩, hue⟩)

/-- Every vertex cut `(X, Y)` of `P(G)` lifts to a hypergraph separation `(C, C̄)` with
`V(C) ⊆ X` and `V(C̄) ⊆ Y` (Korhonen, Section 3.1). -/
lemma exists_sep_of_primal_cut (G : HGraph V E) {X Y : Finset V}
    (hcover : X ∪ Y = G.verts)
    (hcut : ∀ u ∈ X \ Y, ∀ v ∈ Y \ X, ¬ G.primalSimple.Adj u v) :
    ∃ C ⊆ G.edges, G.edgeVerts C ⊆ X ∧ G.edgeVerts (G.compl C) ⊆ Y := by
  refine ⟨G.edges.filter (fun e => G.inc e ⊆ X), Finset.filter_subset _ _, ?_, ?_⟩
  · intro v hv
    obtain ⟨e, he, hve⟩ := mem_edgeVerts.mp hv
    exact (Finset.mem_filter.mp he).2 hve
  · intro v hv
    obtain ⟨e, he, hve⟩ := mem_edgeVerts.mp hv
    rw [mem_compl, Finset.mem_filter] at he
    have hnot : ¬ G.inc e ⊆ X := fun h => he.2 ⟨he.1, h⟩
    rw [Finset.not_subset] at hnot
    obtain ⟨u, hue, huX⟩ := hnot
    have huY : u ∈ Y := by
      have : u ∈ X ∪ Y := by rw [hcover]; exact G.inc_subset_verts he.1 hue
      exact (Finset.mem_union.mp this).resolve_left huX
    by_contra hvY
    have hvX : v ∈ X := by
      have : v ∈ X ∪ Y := by rw [hcover]; exact G.inc_subset_verts he.1 hve
      exact (Finset.mem_union.mp this).resolve_right hvY
    have huv : v ≠ u := fun h => huX (h ▸ hvX)
    exact hcut v (Finset.mem_sdiff.mpr ⟨hvX, hvY⟩) u (Finset.mem_sdiff.mpr ⟨huY, huX⟩)
      ⟨huv, e, he.1, hve, hue⟩

/-! ### Hypergraph contractions `G ◁ A` -/

/-- The contracted hypergraph `G ◁ A` (Korhonen, Section 3.1): replaces the hyperedges in `A`
with a single hyperedge `none` (`e_A`) whose vertex set is `bd_G(A)`. Remaining hyperedges
`e ∈ E(G) \ A` are represented as `some e`. -/
def contractSet (G : HGraph V E) (A : Finset E) : HGraph V (Option E) where
  edges := insert none ((G.edges \ A).image some)
  inc := fun
    | none => G.bd A
    | some e => G.inc e

/-- The expansion `B ▷ A` of a hyperedge set `B ⊆ E(G ◁ A)` back to `E(G)` (Korhonen,
Section 3.1): replaces `none` (`e_A`) by `A` and `some e` by `{e}`. -/
def expandSet (A : Finset E) (B : Finset (Option E)) : Finset E :=
  B.biUnion fun
    | none => A
    | some e => {e}

lemma mem_contractSet_edges {G : HGraph V E} {A : Finset E} {x : Option E} :
    x ∈ (G.contractSet A).edges ↔
      x = none ∨ ∃ e ∈ G.edges, e ∉ A ∧ x = some e := by
  simp only [contractSet, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro (rfl | ⟨e, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, h1, h2, rfl⟩
  · rintro (rfl | ⟨e, h1, h2, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, ⟨h1, h2⟩, rfl⟩

lemma none_mem_contractSet (G : HGraph V E) (A : Finset E) :
    none ∈ (G.contractSet A).edges :=
  Finset.mem_insert_self _ _

lemma some_mem_contractSet {G : HGraph V E} {A : Finset E} {e : E} :
    some e ∈ (G.contractSet A).edges ↔ e ∈ G.compl A := by
  simp [contractSet, compl]

@[simp] lemma expandSet_singleton_none (A : Finset E) : expandSet A {none} = A :=
  Finset.singleton_biUnion

@[simp] lemma expandSet_singleton_some (A : Finset E) (e : E) : expandSet A {some e} = {e} :=
  Finset.singleton_biUnion

lemma expandSet_union (A : Finset E) (B₁ B₂ : Finset (Option E)) :
    expandSet A (B₁ ∪ B₂) = expandSet A B₁ ∪ expandSet A B₂ :=
  Finset.union_biUnion

lemma expandSet_mono (A : Finset E) {B₁ B₂ : Finset (Option E)} (h : B₁ ⊆ B₂) :
    expandSet A B₁ ⊆ expandSet A B₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

lemma mem_expandSet {A : Finset E} {B : Finset (Option E)} {e : E} :
    e ∈ expandSet A B ↔ (none ∈ B ∧ e ∈ A) ∨ some e ∈ B := by
  simp only [expandSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hxB, hx⟩
    cases x with
    | none => exact Or.inl ⟨hxB, hx⟩
    | some e' =>
      rw [Finset.mem_singleton.mp hx]
      exact Or.inr hxB
  · rintro (⟨hnone, heA⟩ | hsome)
    · exact ⟨none, hnone, heA⟩
    · exact ⟨some e, hsome, Finset.mem_singleton_self e⟩

lemma expandSet_subset_edges {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges)
    {B : Finset (Option E)} (hB : B ⊆ (G.contractSet A).edges) :
    expandSet A B ⊆ G.edges := by
  intro e he
  rcases mem_expandSet.mp he with ⟨_, heA⟩ | hsome
  · exact hA heA
  · exact (mem_compl.mp (some_mem_contractSet.mp (hB hsome))).1

lemma expandSet_edges {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges) :
    expandSet A (G.contractSet A).edges = G.edges := by
  ext e
  rw [mem_expandSet]
  simp only [none_mem_contractSet, true_and, some_mem_contractSet, mem_compl]
  exact ⟨fun h => h.elim (fun h => hA h) And.left,
    fun he => by by_cases h : e ∈ A <;> simp [h, he]⟩

lemma expandSet_compl {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges)
    {B : Finset (Option E)} (hB : B ⊆ (G.contractSet A).edges) :
    expandSet A ((G.contractSet A).compl B) = G.compl (expandSet A B) := by
  ext e
  conv_lhs => rw [mem_expandSet]
  conv_rhs => rw [mem_compl, mem_expandSet]
  simp only [mem_compl, none_mem_contractSet, true_and, some_mem_contractSet]
  constructor
  · rintro (⟨hnone, heA⟩ | ⟨⟨heG, heA⟩, hsome⟩)
    · refine ⟨hA heA, ?_⟩
      rintro (⟨hnone', _⟩ | hsome')
      · exact hnone hnone'
      · exact (mem_compl.mp (some_mem_contractSet.mp (hB hsome'))).2 heA
    · refine ⟨heG, ?_⟩
      rintro (⟨_, heA'⟩ | hsome')
      · exact heA heA'
      · exact hsome hsome'
  · rintro ⟨heG, hnot⟩
    by_cases heA : e ∈ A
    · exact Or.inl ⟨fun h => hnot (Or.inl ⟨h, heA⟩), heA⟩
    · exact Or.inr ⟨⟨heG, heA⟩, fun h => hnot (Or.inr h)⟩

lemma expandSet_disjoint {G : HGraph V E} {A : Finset E}
    {B₁ B₂ : Finset (Option E)}
    (hB₁ : B₁ ⊆ (G.contractSet A).edges) (hB₂ : B₂ ⊆ (G.contractSet A).edges)
    (hdisj : Disjoint B₁ B₂) :
    Disjoint (expandSet A B₁) (expandSet A B₂) := by
  rw [Finset.disjoint_left] at hdisj ⊢
  intro e he₁ he₂
  rcases mem_expandSet.mp he₁ with ⟨h1, heA⟩ | h1
  · rcases mem_expandSet.mp he₂ with ⟨h2, _⟩ | h2
    · exact hdisj h1 h2
    · exact (mem_compl.mp (some_mem_contractSet.mp (hB₂ h2))).2 heA
  · rcases mem_expandSet.mp he₂ with ⟨_, heA⟩ | h2
    · exact (mem_compl.mp (some_mem_contractSet.mp (hB₁ h1))).2 heA
    · exact hdisj h1 h2

lemma verts_contractSet (G : HGraph V E) (A : Finset E) :
    (G.contractSet A).verts = G.edgeVerts (G.compl A) := by
  ext v
  simp only [verts, edgeVerts, contractSet, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_image, Finset.mem_sdiff, compl]
  constructor
  · rintro ⟨x, rfl | ⟨e, ⟨heG, heA⟩, rfl⟩, hv⟩
    · obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp (G.bd_subset_edgeVerts_compl A hv)
      exact ⟨e, mem_compl.mp he, hve⟩
    · exact ⟨e, ⟨heG, heA⟩, hv⟩
  · rintro ⟨e, ⟨heG, heA⟩, hv⟩
    exact ⟨some e, Or.inr ⟨e, ⟨heG, heA⟩, rfl⟩, hv⟩

/-- Boundary preservation for `G ◁ A`: `bd_{G ◁ A}(B) = bd_G(B ▷ A)` for all
`A ⊆ E(G)` and `B ⊆ E(G ◁ A)` (Korhonen, Section 3.1). -/
theorem bd_contractSet {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges)
    {B : Finset (Option E)} (hB : B ⊆ (G.contractSet A).edges) :
    (G.contractSet A).bd B = G.bd (expandSet A B) := by
  have hsub : ∀ C ⊆ (G.contractSet A).edges,
      (G.contractSet A).edgeVerts C ⊆ G.edgeVerts (expandSet A C) := by
    intro C hC v hv
    obtain ⟨x, hxC, hvx⟩ := mem_edgeVerts.mp hv
    cases x with
    | none =>
      obtain ⟨⟨e, heA, _, hve⟩, _⟩ := mem_bd.mp hvx
      exact mem_edgeVerts.mpr ⟨e, mem_expandSet.mpr (Or.inl ⟨hxC, heA⟩), hve⟩
    | some e =>
      exact mem_edgeVerts.mpr ⟨e, mem_expandSet.mpr (Or.inr hxC), hvx⟩
  have hB' := expandSet_subset_edges hA hB
  rw [(G.contractSet A).bd_eq_inter hB, G.bd_eq_inter hB']
  apply Finset.Subset.antisymm
  · rw [← expandSet_compl hA hB]
    exact Finset.inter_subset_inter (hsub B hB) (hsub _ (compl_subset _ _))
  · intro v hv
    rw [Finset.mem_inter] at hv ⊢
    obtain ⟨e₁, he₁, hv₁⟩ := mem_edgeVerts.mp hv.1
    obtain ⟨e₂, he₂, hv₂⟩ := mem_edgeVerts.mp hv.2
    rw [← expandSet_compl hA hB] at he₂
    constructor
    · rcases mem_expandSet.mp he₁ with ⟨hnone, he₁A⟩ | hsome
      · refine mem_edgeVerts.mpr ⟨none, hnone, ?_⟩
        refine mem_bd.mpr ⟨⟨e₁, he₁A, hA he₁A, hv₁⟩, ?_⟩
        rcases mem_expandSet.mp he₂ with ⟨hnone₂, _⟩ | hsome₂
        · exact ((mem_compl.mp hnone₂).2 hnone).elim
        · have h2 := mem_compl.mp (some_mem_contractSet.mp (compl_subset _ _ hsome₂))
          exact ⟨e₂, h2.1, h2.2, hv₂⟩
      · exact mem_edgeVerts.mpr ⟨some e₁, hsome, hv₁⟩
    · rcases mem_expandSet.mp he₂ with ⟨hnone, he₂A⟩ | hsome
      · refine mem_edgeVerts.mpr ⟨none, hnone, ?_⟩
        refine mem_bd.mpr ⟨⟨e₂, he₂A, hA he₂A, hv₂⟩, ?_⟩
        rcases mem_expandSet.mp he₁ with ⟨hnone₁, _⟩ | hsome₁
        · exact ((mem_compl.mp hnone).2 hnone₁).elim
        · have h1 := mem_compl.mp (some_mem_contractSet.mp (hB hsome₁))
          exact ⟨e₁, h1.1, h1.2, hv₁⟩
      · exact mem_edgeVerts.mpr ⟨some e₂, hsome, hv₂⟩

/-- Connectivity preservation for `G ◁ A`: `λ_{G ◁ A}(B) = λ_G(B ▷ A)`. -/
theorem lam_contractSet {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges)
    {B : Finset (Option E)} (hB : B ⊆ (G.contractSet A).edges) :
    (G.contractSet A).lam B = G.lam (expandSet A B) := by
  simp only [lam, bd_contractSet hA hB]

lemma lam_contractSet_singleton_none {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges) :
    (G.contractSet A).lam {none} = G.lam A := by
  rw [lam_contractSet hA (Finset.singleton_subset_iff.mpr (G.none_mem_contractSet A)),
    expandSet_singleton_none]

lemma lam_contractSet_singleton_some {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges)
    {e : E} (he : e ∈ G.compl A) :
    (G.contractSet A).lam {some e} = G.lam {e} := by
  rw [lam_contractSet hA (Finset.singleton_subset_iff.mpr (some_mem_contractSet.mpr he)),
    expandSet_singleton_some]

/-- Contraction `G ◁ A` preserves normality. -/
lemma IsNormal.contractSet {G : HGraph V E} (hnorm : G.IsNormal) (A : Finset E) :
    (G.contractSet A).IsNormal := by
  intro v hv
  rw [G.verts_contractSet A] at hv
  obtain ⟨e₁, he₁, hv₁⟩ := mem_edgeVerts.mp hv
  obtain ⟨e₂, he₂G, hne, hv₂⟩ := hnorm.exists_other_edge (G.inc_subset_verts (compl_subset _ _ he₁) hv₁) e₁
  refine Finset.one_lt_card.mpr ?_
  by_cases he₂A : e₂ ∈ A
  · refine ⟨some e₁, ?_, none, ?_, Option.some_ne_none _⟩
    · exact Finset.mem_filter.mpr ⟨some_mem_contractSet.mpr he₁, hv₁⟩
    · refine Finset.mem_filter.mpr ⟨G.none_mem_contractSet A, ?_⟩
      exact mem_bd.mpr ⟨⟨e₂, he₂A, he₂G, hv₂⟩, ⟨e₁, (mem_compl.mp he₁).1, (mem_compl.mp he₁).2, hv₁⟩⟩
  · refine ⟨some e₁, ?_, some e₂, ?_, fun h => hne (Option.some.inj h).symm⟩
    · exact Finset.mem_filter.mpr ⟨some_mem_contractSet.mpr he₁, hv₁⟩
    · exact Finset.mem_filter.mpr ⟨some_mem_contractSet.mpr (mem_compl.mpr ⟨he₂G, he₂A⟩), hv₂⟩

end Basic

/-! ### The hypergraph `H(G)` of a graph `G` -/

/-- The hypergraph `H(G)` of a graph `G` (Korhonen, Section 3.1):
`E(H(G)) = V(G) ∪ E(G)` (tagged by `Sum.inl v` for `v < G.n` and `Sum.inr j` for `j : Fin G.m`),
with `V(v) = {v}` and `V(uv) = {u, v}`. -/
def ofGraph (G : Graph) : HGraph ℕ (ℕ ⊕ Fin G.m) where
  edges := (Finset.range G.n).image Sum.inl ∪ Finset.univ.image Sum.inr
  inc := fun
    | Sum.inl v => {v}
    | Sum.inr j => {(G.edge j).1, (G.edge j).2}

lemma ofGraph_multiplicity_le_one {G : Graph} (hG : G.IsSimple) :
    (ofGraph G).multiplicity ≤ 1 := by
  refine Finset.sup_le fun x hx => ?_
  refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
  simp only [Finset.mem_filter] at hy₁ hy₂
  have heq : (ofGraph G).inc y₁ = (ofGraph G).inc y₂ := hy₁.2.trans hy₂.2.symm
  cases y₁ with
  | inl v₁ =>
    cases y₂ with
    | inl v₂ =>
      have : v₁ = v₂ := Finset.singleton_injective heq
      rw [this]
    | inr j₂ =>
      exfalso
      have hne : (G.edge j₂).1 ≠ (G.edge j₂).2 := hG.2.1 _ (List.getElem_mem j₂.2)
      have hcard : ({(G.edge j₂).1, (G.edge j₂).2} : Finset ℕ).card = 2 := Finset.card_pair hne
      have hcard1 : ({v₁} : Finset ℕ).card = 1 := Finset.card_singleton v₁
      dsimp [ofGraph] at heq
      have hce := congrArg Finset.card heq
      omega
  | inr j₁ =>
    cases y₂ with
    | inl v₂ =>
      exfalso
      have hne : (G.edge j₁).1 ≠ (G.edge j₁).2 := hG.2.1 _ (List.getElem_mem j₁.2)
      have hcard : ({(G.edge j₁).1, (G.edge j₁).2} : Finset ℕ).card = 2 := Finset.card_pair hne
      have hcard1 : ({v₂} : Finset ℕ).card = 1 := Finset.card_singleton v₂
      dsimp [ofGraph] at heq
      have hce := congrArg Finset.card heq
      omega
    | inr j₂ =>
      congr 1
      have hsym : s((G.edge j₁).1, (G.edge j₁).2) = s((G.edge j₂).1, (G.edge j₂).2) := by
        dsimp [ofGraph] at heq
        have h1 : (G.edge j₁).1 ∈ ({(G.edge j₂).1, (G.edge j₂).2} : Finset ℕ) :=
          heq ▸ Finset.mem_insert_self _ _
        have h2 : (G.edge j₁).2 ∈ ({(G.edge j₂).1, (G.edge j₂).2} : Finset ℕ) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hne1 : (G.edge j₁).1 ≠ (G.edge j₁).2 := hG.2.1 _ (List.getElem_mem j₁.2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (hne1 (h1.trans h2.symm)).elim
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
        · exact (hne1 (h1.trans h2.symm)).elim
      have hnd := hG.2.2
      rw [List.nodup_iff_injective_getElem] at hnd
      have hidx := @hnd ⟨j₁.1, by simp [Graph.m]; exact j₁.2⟩ ⟨j₂.1, by simp [Graph.m]; exact j₂.2⟩
        (by simp only [List.getElem_map]; exact hsym)
      exact Fin.ext (Fin.mk.inj hidx)

end HGraph

end MinorDecomp
