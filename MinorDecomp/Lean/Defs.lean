module

public import MinorDecomp.Statement.Graph
public import Mathlib.Combinatorics.SimpleGraph.Metric
import MinorDecomp.Wram.FastArithHook

/-!
# Lean tree decompositions, separators, centroids and treewidth bounds

This file defines the basic objects for Section 5 ("A linkage condition on the bags") of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026), and Korhonen, *Linear-Time Algorithms for `k`-Edge-Connected
Components, `k`-Lean Tree Decompositions, and More*, arXiv:2411.02658v1:

* Vertex separations (`Graph.IsSeparation`), `(X₁, X₂)`-separators (`Graph.IsSeparator`),
  minimum-size separators (`Graph.IsMinSeparator`), and families of vertex-disjoint
  `(X₁, X₂)`-paths (`Graph.XYPath`, `Graph.HasDisjointPaths`).
* Path adhesions (`TreeDecomp.IsPathAdhesion`) and `h`-lean tree decompositions
  (`TreeDecomp.IsLean`), following Korhonen, arXiv:2411.02658v1, Section 2.3 and Section 1.
* Tree decompositions of induced subgraphs (`TreeDecomp.IsInducedTreeDecomp`), omitted-component
  neighbourhood containment (`OmittedComponentsInBag`), tree branches (`treeBranch`), and weighted
  centroids (`TreeDecomp.IsCentroidOn`, `TreeDecomp.IsCentroid`).
* The width threshold `B₀(w) = 3(w + 1)` (`widthTestBound`), bag-order width bounds
  (`TreeDecomp.WidthAtMost`), and the treewidth lower bound `tw(G) > w` (`Graph.TreewidthGt`).
-/

@[expose] public section

namespace MinorDecomp

/-! ## Separations, separators and disjoint paths -/

namespace Graph

/-- A separation `(X, Y)` of `G` (Section 4, "Graphs and their identifiers"): `X` and `Y` cover
`V(G) = {0, …, G.n - 1}` and there is no edge of `G` between `X \ Y` and `Y \ X`. Its order is
`(X ∩ Y).card`. In Korhonen (arXiv:2411.02658v1, Section 2.1) this is called a vertex cut. -/
def IsSeparation (G : Graph) (X Y : Finset ℕ) : Prop :=
  X ∪ Y = Finset.range G.n ∧ ∀ u ∈ X \ Y, ∀ v ∈ Y \ X, ¬ G.adj.Adj u v

lemma IsSeparation.symm {G : Graph} {X Y : Finset ℕ} (h : G.IsSeparation X Y) :
    G.IsSeparation Y X := by
  refine ⟨by rw [Finset.union_comm, h.1], fun u hu v hv hadj => ?_⟩
  exact h.2 v hv u hu (G.adj.adj_symm hadj)

lemma IsSeparation.subset_range_left {G : Graph} {X Y : Finset ℕ} (h : G.IsSeparation X Y) :
    X ⊆ Finset.range G.n := by
  rw [← h.1]; exact Finset.subset_union_left

lemma IsSeparation.subset_range_right {G : Graph} {X Y : Finset ℕ} (h : G.IsSeparation X Y) :
    Y ⊆ Finset.range G.n := by
  rw [← h.1]; exact Finset.subset_union_right

lemma IsSeparation.inter_subset_range {G : Graph} {X Y : Finset ℕ} (h : G.IsSeparation X Y) :
    X ∩ Y ⊆ Finset.range G.n :=
  Finset.inter_subset_left.trans h.subset_range_left

/-- `S` is an `(X₁, X₂)`-separator in `G` (Korhonen, arXiv:2411.02658v1, Section 1 footnote and
Section 2.1, "Vertex cuts and separators"):
> An `(X₁, X₂)`-separator is a set `S ⊆ V(G)` that intersects every `(X₁, X₂)`-path (including the
> one-vertex paths in `X₁ ∩ X₂`). -/
def IsSeparator (G : Graph) (X₁ X₂ S : Finset ℕ) : Prop :=
  S ⊆ Finset.range G.n ∧
  ∀ u ∈ X₁, ∀ v ∈ X₂, ∀ p : G.adj.Walk u v, p.IsPath → ∃ w ∈ p.support, w ∈ S

/-- `S` is a minimum-size `(X₁, X₂)`-separator in `G`. -/
def IsMinSeparator (G : Graph) (X₁ X₂ S : Finset ℕ) : Prop :=
  G.IsSeparator X₁ X₂ S ∧ ∀ S', G.IsSeparator X₁ X₂ S' → S.card ≤ S'.card

/-- Every walk contains a path on a subset of its vertices, so `IsSeparator` holds iff `S` meets
every walk from `X₁` to `X₂`. -/
lemma isSeparator_iff_walk {G : Graph} {X₁ X₂ S : Finset ℕ} :
    G.IsSeparator X₁ X₂ S ↔
      S ⊆ Finset.range G.n ∧
      ∀ u ∈ X₁, ∀ v ∈ X₂, ∀ p : G.adj.Walk u v, ∃ w ∈ p.support, w ∈ S := by
  classical
  constructor
  · rintro ⟨hS, hsep⟩
    refine ⟨hS, fun u hu v hv p => ?_⟩
    obtain ⟨w, hw, hwS⟩ := hsep u hu v hv p.toPath.1 p.toPath.2
    exact ⟨w, p.support_toPath_subset_support hw, hwS⟩
  · rintro ⟨hS, hsep⟩
    exact ⟨hS, fun u hu v hv p _ => hsep u hu v hv p⟩

lemma IsValid.adj_lt {G : Graph} (hG : G.IsValid) {u v : ℕ} (h : G.adj.Adj u v) :
    u < G.n ∧ v < G.n := by
  rcases h with ⟨_, e, he, hju | hjv⟩
  · have := hG e he; omega
  · have := hG e he; omega

/-- If `(X, Y)` is a separation of a valid graph `G` with `X₁ ⊆ X` and `X₂ ⊆ Y`, then `X ∩ Y` is
an `(X₁, X₂)`-separator. -/
lemma IsSeparation.isSeparator {G : Graph} (hG : G.IsValid) {X Y X₁ X₂ : Finset ℕ}
    (hsep : G.IsSeparation X Y) (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ Y) :
    G.IsSeparator X₁ X₂ (X ∩ Y) := by
  rw [isSeparator_iff_walk]
  refine ⟨hsep.inter_subset_range, fun u hu v hv p => ?_⟩
  have huX : u ∈ X := h₁ hu
  have hvY : v ∈ Y := h₂ hv
  clear hu hv h₁ h₂
  induction p with
  | nil =>
    exact ⟨_, by simp, Finset.mem_inter.mpr ⟨huX, hvY⟩⟩
  | @cons a b c hab p ih =>
    by_cases haY : a ∈ Y
    · exact ⟨a, by simp, Finset.mem_inter.mpr ⟨huX, haY⟩⟩
    · have haXY : a ∈ X \ Y := Finset.mem_sdiff.mpr ⟨huX, haY⟩
      have hb_lt : b < G.n := (hG.adj_lt hab).2
      have hb_union : b ∈ X ∪ Y := by rw [hsep.1]; exact Finset.mem_range.mpr hb_lt
      have hbX : b ∈ X := by
        rcases Finset.mem_union.mp hb_union with hbX | hbY
        · exact hbX
        · by_contra hbX
          exact hsep.2 a haXY b (Finset.mem_sdiff.mpr ⟨hbY, hbX⟩) hab
      obtain ⟨w, hw, hwS⟩ := ih hbX hvY
      exact ⟨w, List.mem_cons_of_mem a hw, hwS⟩

/-- A path in `G` starting in `X₁` and ending in `X₂` (possibly of length zero when
`start = finish ∈ X₁ ∩ X₂`). -/
structure XYPath (G : Graph) (X₁ X₂ : Finset ℕ) where
  /-- The starting vertex, in `X₁`. -/
  start : ℕ
  /-- The ending vertex, in `X₂`. -/
  finish : ℕ
  start_mem : start ∈ X₁
  finish_mem : finish ∈ X₂
  /-- The underlying walk in `G.adj`. -/
  walk : G.adj.Walk start finish
  isPath : walk.IsPath

/-- `G` has `k` pairwise vertex-disjoint `(X₁, X₂)`-paths (a linkage of size `k`). -/
def HasDisjointPaths (G : Graph) (X₁ X₂ : Finset ℕ) (k : ℕ) : Prop :=
  ∃ P : Fin k → G.XYPath X₁ X₂,
    ∀ i j : Fin k, i ≠ j → ∀ v, v ∈ (P i).walk.support → v ∉ (P j).walk.support

/-- Weak duality (pigeonhole): `k` pairwise vertex-disjoint `(X₁, X₂)`-paths require every
`(X₁, X₂)`-separator `S` to have size at least `k`. -/
lemma card_le_of_disjointPaths_and_separator {G : Graph} {X₁ X₂ S : Finset ℕ} {k : ℕ}
    (hP : G.HasDisjointPaths X₁ X₂ k) (hS : G.IsSeparator X₁ X₂ S) : k ≤ S.card := by
  classical
  rcases hP with ⟨P, hdisj⟩
  have hhit : ∀ i : Fin k, ∃ w ∈ (P i).walk.support, w ∈ S := fun i =>
    hS.2 (P i).start (P i).start_mem (P i).finish (P i).finish_mem (P i).walk (P i).isPath
  choose f hf_supp hf_mem using hhit
  have hinj : Function.Injective (fun i : Fin k => (⟨f i, hf_mem i⟩ : S)) := by
    intro i j hij
    by_contra hne
    have hfeq : f i = f j := congrArg Subtype.val hij
    exact hdisj i j hne (f i) (hf_supp i) (hfeq ▸ hf_supp j)
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa using hcard

end Graph

/-! ## Lean tree decompositions -/

namespace TreeDecomp

/-- Every graph admitting a tree decomposition is valid. -/
lemma IsTreeDecomposition.graph_isValid {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) : G.IsValid := by
  intro e he
  obtain ⟨t, h1, h2⟩ := hD.2.2.2.2.2.2.1 e he
  exact ⟨hD.2.2.2.2.1 t e.1 h1, hD.2.2.2.2.1 t e.2 h2⟩

/-- `A` is a `(t₁, t₂)`-adhesion of `D` (Korhonen, arXiv:2411.02658v1, Section 2.2,
"Tree decompositions of graphs"):
> The *adhesion* at the edge `st ∈ E(T)` is the set `adh(st) = bag(s) ∩ bag(t)`.
> For two nodes `x, y ∈ V(T)`, a set `A ⊆ V(G)` is an *(x, y)-adhesion* if `A = adh(st)` for some
> edge `st` on the unique `(x, y)`-path in `T`. -/
def IsPathAdhesion (D : TreeDecomp) (t₁ t₂ : Fin D.k) (A : Finset ℕ) : Prop :=
  ∃ (p : D.tree.Walk t₁ t₂), p.IsPath ∧
    ∃ u v : Fin D.k, s(u, v) ∈ p.edges ∧ A = D.bag u ∩ D.bag v

/-- There is no `(t, t)`-adhesion, because the only path from `t` to `t` has no edges. -/
lemma not_isPathAdhesion_self (D : TreeDecomp) (t : Fin D.k) (A : Finset ℕ) :
    ¬ D.IsPathAdhesion t t A := by
  rintro ⟨p, hp, u, v, he, _⟩
  have hnil : p = SimpleGraph.Walk.nil := by
    cases p with
    | nil => rfl
    | cons hadj q =>
      exfalso
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 q.end_mem_support
  subst hnil
  simp at he

/-- `D` is an `h`-lean tree decomposition of `G` (Korhonen, arXiv:2411.02658v1, Section 2.3,
"Unbreakability and leannes", paragraph "Lean tree decompositions"; equivalent to Section 1,
"Lean and unbreakable tree decompositions", immediately before Theorem 1.2):
> Following the definition of [CDHH14], we define that a tree decomposition `T = (T, bag)` is
> *`k`-lean* if
> 1. `adhsize(T) < k`, and
> 2. for all `t₁, t₂ ∈ V(T)`, `X₁ ⊆ bag(t₁)`, and `X₂ ⊆ bag(t₂)`, if there exists an
>    `(X₁, X₂)`-separator of size `k' < min(|X₁|, |X₂|, k)`, then there exists a
>    `(t₁, t₂)`-adhesion of size `≤ k'`.

In Section 1 (before Theorem 1.2), Korhonen gives the equivalent condition that "there exists
`e ∈ E(T)` on the `(t₁, t₂)`-path in `T` so that `adh(e)` is a minimum-size `(X₁, X₂)`-separator".
-/
def IsLean (G : Graph) (h : ℕ) (D : TreeDecomp) : Prop :=
  D.IsTreeDecomposition G ∧
  (∀ s t : Fin D.k, D.tree.Adj s t → (D.bag s ∩ D.bag t).card < h) ∧
  ∀ (t₁ t₂ : Fin D.k) (X₁ X₂ : Finset ℕ),
    X₁ ⊆ D.bag t₁ → X₂ ⊆ D.bag t₂ →
    ∀ S : Finset ℕ, G.IsSeparator X₁ X₂ S →
    S.card < min h (min X₁.card X₂.card) →
    ∃ A, D.IsPathAdhesion t₁ t₂ A ∧ A.card ≤ S.card

/-! ## Tree decompositions of induced subgraphs -/

/-- `D` is a tree decomposition of the induced subgraph `G[U]` on vertex set `U ⊆ V(G)`, keeping
the original vertex labels of `G`. -/
def IsInducedTreeDecomp (G : Graph) (U : Finset ℕ) (D : TreeDecomp) : Prop :=
  (∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2) ∧
  (D.treeEdges.map fun e => s(e.1, e.2)).Nodup ∧ D.tree.IsTree ∧ (U = ∅ → D.k = 1) ∧
  (∀ t : Fin D.k, D.bag t ⊆ U) ∧
  (∀ v ∈ U, ∃ t : Fin D.k, v ∈ D.bag t) ∧
  (∀ u ∈ U, ∀ v ∈ U, G.adj.Adj u v → ∃ t : Fin D.k, u ∈ D.bag t ∧ v ∈ D.bag t) ∧
  ∀ v ∈ U, (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Connected

/-- A tree decomposition of `G` is a tree decomposition of the induced subgraph on `V(G)`. -/
lemma IsTreeDecomposition.toInduced {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) : D.IsInducedTreeDecomp G (Finset.range G.n) := by
  refine ⟨hD.1, hD.2.1, hD.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hD.2.2.2.1
    by_contra hne
    have hmem : 0 ∈ Finset.range G.n := Finset.mem_range.mpr (Nat.pos_of_ne_zero hne)
    rw [h0] at hmem
    exact Finset.notMem_empty 0 hmem
  · intro t v hv
    exact Finset.mem_range.mpr (hD.2.2.2.2.1 t v hv)
  · intro v hv
    exact hD.2.2.2.2.2.1 v (Finset.mem_range.mp hv)
  · intro u _ v _ hadj
    rcases hadj with ⟨_, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hD.2.2.2.2.2.2.1 e he
    · obtain ⟨t, h1, h2⟩ := hD.2.2.2.2.2.2.1 e he
      exact ⟨t, h2, h1⟩
  · intro v hv
    exact hD.2.2.2.2.2.2.2 v (Finset.mem_range.mp hv)

end TreeDecomp

/-- Every omitted component (connected component of `J - U`) has all its neighbours in `U`
contained in a single bag of `D` (Section 3, "Balancing marked vertices"). -/
def OmittedComponentsInBag (J : Graph) (U : Finset ℕ) (D : TreeDecomp) : Prop :=
  ∀ w : ℕ, ∀ hw : w < J.n ∧ w ∉ U, ∃ t : Fin D.k,
    ∀ u ∈ U,
      (∃ w' : ℕ, ∃ hw' : w' < J.n ∧ w' ∉ U,
        (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ U}).Reachable ⟨w, hw⟩ ⟨w', hw'⟩ ∧
        J.adj.Adj w' u) →
      u ∈ D.bag t

/-! ## Tree branches and weighted centroids -/

/-- The branch of tree `T` at node `c` in the direction of `u`: all nodes strictly closer to `u`
than to `c`. When `T` is a tree and `T.Adj c u`, this is the connected component of `T - c`
containing `u`. -/
def treeBranch {V : Type*} (T : SimpleGraph V) (c u : V) : Set V :=
  {x | T.dist x u < T.dist x c}

namespace TreeDecomp

/-- `owner` assigns each vertex of `U` to one bag of `D` containing it (Section 3,
"A linkage condition on the bags": "Assign each vertex's weight to one bag containing it"). -/
def IsWeightOwnerOn (U : Finset ℕ) (D : TreeDecomp) (owner : ℕ → Fin D.k) : Prop :=
  ∀ v ∈ U, v ∈ D.bag (owner v)

/-- `owner` assigns each vertex of `G` to one bag of `D` containing it. -/
def IsWeightOwner (G : Graph) (D : TreeDecomp) (owner : ℕ → Fin D.k) : Prop :=
  D.IsWeightOwnerOn (Finset.range G.n) owner

/-- Total weight of vertices in `U` assigned to the branch of `D.tree` at `c` toward `u`. -/
noncomputable def branchWeightOn (U : Finset ℕ) (D : TreeDecomp)
    (owner : ℕ → Fin D.k) (wt : ℕ → ℕ) (c u : Fin D.k) : ℕ :=
  letI := Classical.decPred (fun v => owner v ∈ treeBranch D.tree c u)
  ∑ v ∈ U.filter (fun v => owner v ∈ treeBranch D.tree c u), wt v

/-- Total weight of vertices of `G` assigned to the branch of `D.tree` at `c` toward `u`. -/
noncomputable def branchWeight (G : Graph) (D : TreeDecomp)
    (owner : ℕ → Fin D.k) (wt : ℕ → ℕ) (c u : Fin D.k) : ℕ :=
  D.branchWeightOn (Finset.range G.n) owner wt c u

/-- `c` is a weighted centroid of `D` on `U` for `owner` and `wt`: every tree branch at `c`
carries at most half the total weight. -/
def IsCentroidOn (U : Finset ℕ) (D : TreeDecomp)
    (owner : ℕ → Fin D.k) (wt : ℕ → ℕ) (c : Fin D.k) : Prop :=
  ∀ u : Fin D.k, D.tree.Adj c u → 2 * D.branchWeightOn U owner wt c u ≤ ∑ v ∈ U, wt v

/-- `c` is a weighted centroid of `D` on `G` for `owner` and `wt`. -/
def IsCentroid (G : Graph) (D : TreeDecomp)
    (owner : ℕ → Fin D.k) (wt : ℕ → ℕ) (c : Fin D.k) : Prop :=
  D.IsCentroidOn (Finset.range G.n) owner wt c

/-! ## Width test and treewidth bounds -/

/-- `D` has width at most `w`: every bag has order at most `w + 1` (Section 2:
"The width is `max_t |B_t| - 1`"). -/
def WidthAtMost (D : TreeDecomp) (w : ℕ) : Prop :=
  ∀ t : Fin D.k, (D.bag t).card ≤ w + 1

end TreeDecomp

/-- The bag-order threshold `B₀(w) = 3(w + 1)` of Lemma 5.3 (Width test). -/
def widthTestBound (w : ℕ) : ℕ :=
  3 * (w + 1)

/-- `tw(G) > w` in the statement's sense (Section 2: "The width is `max_t |B_t| - 1`, and the
minimum possible width is `tw(G)`"): every tree decomposition of `G` has a bag of order at least
`w + 2`. -/
def Graph.TreewidthGt (G : Graph) (w : ℕ) : Prop :=
  ∀ D : TreeDecomp, D.IsTreeDecomposition G → ∃ t : Fin D.k, w + 2 ≤ (D.bag t).card

/-- `tw(G) > w` holds iff no tree decomposition of `G` has width at most `w`. -/
lemma Graph.treewidthGt_iff_not_exists_widthAtMost {G : Graph} {w : ℕ} :
    G.TreewidthGt w ↔ ¬ ∃ D : TreeDecomp, D.IsTreeDecomposition G ∧ D.WidthAtMost w := by
  constructor
  · rintro hgt ⟨D, hD, hw⟩
    obtain ⟨t, ht⟩ := hgt D hD
    have := hw t
    omega
  · intro hno D hD
    by_contra hall
    push Not at hall
    exact hno ⟨D, hD, fun t => by have := hall t; omega⟩

end MinorDecomp
