module

public import MinorDecomp.Folio.Basic
public import MinorDecomp.Planar.Statement
public import MinorDecomp.Lean.Hypergraph
public import MinorDecomp.Bridge.Menger

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import MinorDecomp.Wram.FastArithHook

/-!
# Generic folios from well-linked clique minors ([KPS, Lemma 8.1])

This file formalizes the mathematical part of **Lemma 8.1** (pp. 71–72, Claims 8.2 and 8.3) of
T. Korhonen, M. Pilipczuk, and G. Stamoulis, *Minor Containment and Disjoint Paths in Almost-Linear
Time*, `arXiv:2404.03958v1`, as used in **Lemma 14.1 (`RootedMinor`)** of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

> Let `δ ∈ ℕ`, `G` be a graph, `X ⊆ V(G)`, and `η` a minor model of `K_h` in `G`, where
> `h ≥ 3|X| + δ`. Suppose further that for every `v ∈ V(K_h)`, there is no separation `(A, B)` of
> order `< |X|` such that `X ⊆ A` and `η(v) ∩ A = ∅`. Then:
> (i) the `(X, δ)`-folio of `G` is generic; and
> (ii) there exists a subset `W` of `|X| + δ` branches of `η` disjoint from `X` such that
> contracting each branch in `W` yields `|X|` pairwise vertex-disjoint paths from `X` to the
> contracted vertices of `W`, producing a singly named clique of order `|X| + δ` and hence an
> explicit `RowTreeModel` (with original spanning branch trees and joining edges) for every row
> on `X` of detail at most `δ`.

## Proof outline (following `[KPS]`, pp. 71–72, Claims 8.2–8.3)

1. Discard at most `|X|` branches of `η` meeting `X`, leaving `h' = 2|X| + δ` branches disjoint
   from `X`.
2. Contract edges inside branches of `η` maximally while preserving the property `(P)` that no
   separation `(A, B)` of order `< |X|` has `X ⊆ A` and `η'(v) ∩ A = ∅` for any branch `v`.
3. Choose a separation `(A₁, B₁)` of order `|X|` with `X ⊆ A₁` missing some branch, maximizing
   `|A₁|` (if none exists, every branch is already a singleton). Since at most `|X|` branches meet
   `A₁ ∩ B₁`, at least `|X| + δ` branches miss `A₁`.
4. **Uncrossing (Claims 8.2–8.3):** Any non-singleton branch `i` missing `A₁` has an internal edge
   `xy`; by minimality, contracting `xy` creates a separation `(A₂, B₂)` of order `|X|` with
   `X ⊆ A₂`, missing some branch, and containing `{x, y} ⊆ A₂ ∩ B₂`. At most `|X| - 1` branches
   meet `A₂`, so at most `2|X| - 1 < h'` branches meet `A₁ ∪ A₂`; by maximality of `|A₁|` and
   submodularity, `(A₁ ∩ A₂, B₁ ∪ B₂)` has order `< |X|`, contradicting `(P)`. Hence every branch
   missing `A₁` is a singleton.
5. **Menger's theorem (`MinorDecomp/Bridge/Menger.lean`):** Any `(X, W')`-separator of size `< |X|`
   misses some singleton in `W'` (since `|W'| = |X| + δ ≥ |X|`), contradicting `(P)`. Lifting the
   resulting `|X|` vertex-disjoint paths back across the single-edge contractions outside `W` gives
   `|X|` vertex-disjoint paths from `X` to the contracted branches `W` in `contractOnBranches G M W`.
6. Extending the `|X|` matched branches of `W` along these disjoint paths yields a
   `SinglyNamedClique G X δ`, from which every row `R` of detail `≤ δ` receives an explicit
   `RowTreeModel G R` (merging branch trees via clique joining edges).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Branch trees, explicit tree models, generic folios, and singly named cliques -/

/-- The simple adjacency relation on `ℕ` formed by a list `es` of edge numbers of `G`. -/
def edgeListAdj (G : Graph) (es : List ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ∃ j ∈ es, ∃ hj : j < G.m, Joins (G.edge ⟨j, hj⟩) u v
  symm := ⟨fun _ _ ⟨hne, j, hje, hj, hjoin⟩ => ⟨hne.symm, j, hje, hj, hjoin.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- `(V, es)` is a spanning branch tree in `G`: `V ⊆ {0, …, G.n - 1}` is nonempty, `es` is a
duplicate-free list of `|V| - 1` valid non-loop edge numbers of `G` with both ends in `V`, and
the subgraph `(V, es)` is connected (hence a tree). -/
def IsBranchTree (G : Graph) (V : Finset ℕ) (es : List ℕ) : Prop :=
  V.Nonempty ∧
  (∀ v ∈ V, v < G.n) ∧
  es.Nodup ∧
  es.length + 1 = V.card ∧
  (∀ j ∈ es, ∃ hj : j < G.m,
    (G.edge ⟨j, hj⟩).1 ∈ V ∧ (G.edge ⟨j, hj⟩).2 ∈ V ∧ (G.edge ⟨j, hj⟩).1 ≠ (G.edge ⟨j, hj⟩).2) ∧
  ((edgeListAdj G es).induce (V : Set ℕ)).Connected

/-- An explicit row model with original spanning branch trees and joining edges (Section 14: "with
original branch trees and joining edges at every positive row"). -/
structure RowTreeModel (G : Graph) {X : Finset ℕ} (R : Row X) where
  /-- Vertex set of each branch. -/
  branch : Fin R.n → Finset ℕ
  /-- Original edge numbers forming a spanning tree of each branch. -/
  treeEdges : Fin R.n → List ℕ
  /-- Each `(branch u, treeEdges u)` is a spanning tree in `G`. -/
  branch_tree : ∀ u, IsBranchTree G (branch u) (treeEdges u)
  /-- Distinct branches are pairwise disjoint. -/
  branch_disjoint : ∀ u v, u ≠ v → Disjoint (branch u) (branch v)
  /-- Each branch intersects `X` in precisely its label `R.label u`. -/
  branch_inter_names : ∀ u, branch u ∩ X = R.label u
  /-- Chosen original joining edge for each adjacency of `R`. -/
  joinEdge : ∀ u v : Fin R.n, R.graph.Adj u v → Fin G.m
  /-- Each chosen joining edge joins `branch u` and `branch v`. -/
  joinEdge_spec : ∀ u v (h : R.graph.Adj u v),
    ∃ a ∈ branch u, ∃ b ∈ branch v, Joins (G.edge (joinEdge u v h)) a b

/-- The `(X, δ)`-folio of `G` is *generic* (`[KPS, Section 8]`): every row on `X` of detail at
most `δ` has a model in `G`. -/
def IsGenericFolio (G : Graph) (X : Finset ℕ) (δ : ℕ) : Prop :=
  ∀ R : Row X, R.detail ≤ δ → R.HasModel G

/-- A singly named clique of order `|X| + δ` in `G` (Section 14): `|X| + δ` pairwise
disjoint branch trees (`|X|` named branches, each meeting `X` in a single distinct vertex, and `δ`
unnamed branches disjoint from `X`), together with an original joining edge between every pair of
distinct branches. -/
structure SinglyNamedClique (G : Graph) (X : Finset ℕ) (δ : ℕ) where
  /-- Ordered list of the `|X|` distinct names in `X`. -/
  names : Fin X.card → ℕ
  /-- `names` enumerates `X` bijectively. -/
  names_bij : ∀ i, names i ∈ X
  names_inj : Function.Injective names
  /-- The `|X| + δ` branches: indices `0, …, |X| - 1` are named, indices `|X|, …, |X| + δ - 1`
  are unnamed. -/
  branch : Fin (X.card + δ) → Finset ℕ
  /-- Spanning tree edge numbers for each branch. -/
  treeEdges : Fin (X.card + δ) → List ℕ
  /-- Every branch has a spanning tree in `G`. -/
  branch_tree : ∀ i, IsBranchTree G (branch i) (treeEdges i)
  /-- Branches are pairwise disjoint. -/
  branch_disjoint : ∀ i j, i ≠ j → Disjoint (branch i) (branch j)
  /-- Named branch `i < |X|` intersects `X` in `{names i}`. -/
  named_inter : ∀ i : Fin X.card,
    branch ⟨i.1, by omega⟩ ∩ X = {names i}
  /-- Unnamed branch `|X| + j` is disjoint from `X`. -/
  unnamed_inter : ∀ j : Fin δ,
    branch ⟨X.card + j.1, by omega⟩ ∩ X = ∅
  /-- Original joining edge between any two distinct branches. -/
  joinEdge : ∀ i j : Fin (X.card + δ), i ≠ j → Fin G.m
  /-- Each joining edge joins `branch i` and `branch j`. -/
  joinEdge_spec : ∀ i j (h : i ≠ j),
    ∃ a ∈ branch i, ∃ b ∈ branch j, Joins (G.edge (joinEdge i j h)) a b

/-- Graph obtained from `G` by redirecting every vertex via `φ : ℕ → ℕ`, keeping the same vertex
count `G.n` and edge indices `0, …, G.m - 1`. -/
def redirectGraph (G : Graph) (φ : ℕ → ℕ) : Graph where
  n := G.n
  edges := G.edges.map fun e => (φ e.1, φ e.2)

/-- Contraction map for a family of branches `W` of a minor model `M`: vertices in branch `i ∈ W`
are mapped to the representative `(M.branch.getD i []).headD 0`, and all other vertices are fixed. -/
def branchContractMap (M : MinorModel) (W : List ℕ) (v : ℕ) : ℕ :=
  match W.find? fun i => decide (v ∈ M.branch.getD i []) with
  | some i => (M.branch.getD i []).headD 0
  | none => v

/-- The graph obtained from `G` by contracting each branch `i ∈ W` of `M` onto its representative
`(M.branch.getD i []).headD 0`. -/
def contractOnBranches (G : Graph) (M : MinorModel) (W : List ℕ) : Graph :=
  redirectGraph G (branchContractMap M W)

/-- The set of representatives `{(M.branch.getD i []).headD 0 | i ∈ W}` of the branches in `W`. -/
def branchRepSet (M : MinorModel) (W : List ℕ) : Finset ℕ :=
  (W.map fun i => (M.branch.getD i []).headD 0).toFinset

/-- Well-linkedness hypothesis of `[KPS, Lemma 8.1]` (and): for every branch
`i < h`, there is no separation `(A, B)` of `G` of order `< |X|` with `X ⊆ A` and
`M.branchSet i ∩ A = ∅`. -/
def IsWellLinkedClique (G : Graph) (X : Finset ℕ) (h : ℕ) (M : MinorModel) : Prop :=
  M.IsModel (completeGraph h) G ∧
  ∀ i < h, ∀ A B : Finset ℕ,
    G.IsSeparation A B → (A ∩ B).card < X.card → X ⊆ A →
    ¬ Disjoint (M.branchSet i) (A : Set ℕ)

end

/-! ## Section 1: Branch trees and `SinglyNamedClique → RowTreeModel` -/

private lemma edgeListAdj_le_adj (G : Graph) (es : List ℕ) : edgeListAdj G es ≤ G.adj := by
  intro u v ⟨hne, j, _, hj, hjoin⟩
  exact ⟨hne, G.edge ⟨j, hj⟩, List.getElem_mem hj, hjoin⟩

private lemma reachable_mono_graph {G₁ G₂ : SimpleGraph ℕ} (hle : G₁ ≤ G₂) {S T : Set ℕ}
    (hST : S ⊆ T) {u v : S} (hr : (G₁.induce S).Reachable u v) :
    (G₂.induce T).Reachable ⟨u.1, hST u.2⟩ ⟨v.1, hST v.2⟩ := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    have h1 : (G₂.induce T).Adj ⟨a.1, hST a.2⟩ ⟨b.1, hST b.2⟩ := hle hab
    exact h1.reachable.trans ih

public section

/-- Every branch tree is a connected set in `G`. -/
theorem IsBranchTree.isConnectedSet {G : Graph} {V : Finset ℕ} {es : List ℕ}
    (h : IsBranchTree G V es) : G.IsConnectedSet (V : Set ℕ) := by
  rcases h with ⟨hne, _, _, _, _, hconn⟩
  rcases hne with ⟨v₀, hv₀⟩
  refine { preconnected := fun u v => ?_, nonempty := ⟨⟨v₀, hv₀⟩⟩ }
  exact reachable_mono_graph (edgeListAdj_le_adj G es) Set.Subset.rfl (hconn.preconnected u v)

/-- Convert a `RowTreeModel` to a `RowModel`. -/
def RowTreeModel.toRowModel {G : Graph} {X : Finset ℕ} {R : Row X}
    (M : RowTreeModel G R) : RowModel G R where
  branch := M.branch
  branch_subset u v hv := (M.branch_tree u).2.1 v hv
  branch_connected u := (M.branch_tree u).isConnectedSet
  branch_disjoint := M.branch_disjoint
  branch_inter_names := M.branch_inter_names
  has_join u v huv := ⟨M.joinEdge u v huv, M.joinEdge_spec u v huv⟩

/-- Every connected finite vertex set `V ⊆ {0, …, G.n - 1}` admits a spanning branch tree. -/
theorem exists_isBranchTree {G : Graph} {V : Finset ℕ}
    (hsub : ∀ v ∈ V, v < G.n) (hconn : G.IsConnectedSet (V : Set ℕ)) :
    ∃ es : List ℕ, IsBranchTree G V es := by
  classical
  obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
  have hTcard_eq : Nat.card T.edgeSet + 1 = Nat.card ↥(V : Set ℕ) :=
    (SimpleGraph.isTree_iff_connected_and_card.mp hTtree).2
  have hfin_e : Fintype T.edgeSet := Fintype.ofFinite _
  have hcard_e : T.edgeFinset.card + 1 = V.card := by
    have h1 : T.edgeFinset.card = Nat.card T.edgeSet := by
      rw [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]
    have h2 : Nat.card ↥(V : Set ℕ) = V.card := by simp
    omega
  -- For each edge `e ∈ T.edgeFinset`, choose an edge index `j < G.m` in `G` joining its endpoints.
  have hpick : ∀ e : T.edgeFinset, ∃ j : Fin G.m,
      ∃ u v : ↥(V : Set ℕ), s(u, v) = e.1 ∧ u.1 ≠ v.1 ∧ Joins (G.edge j) u.1 v.1 := by
    intro ⟨e, he⟩
    have he' : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have hadjT : T.Adj u v := he'
      have hadjG : G.adj.Adj u.1 v.1 := hTle hadjT
      rcases hadjG with ⟨hne, ed, hed, hjoin⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hed
      exact ⟨⟨j, hj⟩, u, v, rfl, hne, hjoin⟩
  choose f hf_u hf_v hf_eq hf_ne hf_join using hpick
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ hfeq
    apply Subtype.ext
    rw [← hf_eq e₁, ← hf_eq e₂]
    have h1 := hf_join e₁
    have h2 := hf_join e₂
    rw [hfeq] at h1
    rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · have hu : hf_u e₁ = hf_u e₂ := Subtype.ext (ha1.symm.trans ha2)
      have hv : hf_v e₁ = hf_v e₂ := Subtype.ext (hb1.symm.trans hb2)
      rw [hu, hv]
    · have hu : hf_u e₁ = hf_v e₂ := Subtype.ext (ha1.symm.trans ha2)
      have hv : hf_v e₁ = hf_u e₂ := Subtype.ext (hb1.symm.trans hb2)
      rw [hu, hv, Sym2.eq_swap]
    · have hu : hf_v e₁ = hf_u e₂ := Subtype.ext (ha1.symm.trans ha2)
      have hv : hf_u e₁ = hf_v e₂ := Subtype.ext (hb1.symm.trans hb2)
      rw [hu, hv, Sym2.eq_swap]
    · have hu : hf_v e₁ = hf_v e₂ := Subtype.ext (ha1.symm.trans ha2)
      have hv : hf_u e₁ = hf_u e₂ := Subtype.ext (hb1.symm.trans hb2)
      rw [hu, hv]
  let es : List ℕ := T.edgeFinset.attach.toList.map fun e => (f e).1
  have hnd_es : es.Nodup := by
    refine List.Nodup.map (fun e₁ e₂ h => hf_inj (Fin.ext h)) ?_
    exact Finset.nodup_toList _
  have hlen_es : es.length + 1 = V.card := by
    simp only [es, List.length_map, Finset.length_toList, Finset.card_attach]
    exact hcard_e
  have hneV : V.Nonempty := by
    rcases hconn.nonempty with ⟨⟨v, hv⟩⟩; exact ⟨v, hv⟩
  refine ⟨es, hneV, hsub, hnd_es, hlen_es, ?_, ?_⟩
  · intro j hj
    simp only [es, List.mem_map] at hj
    rcases hj with ⟨e, _, rfl⟩
    refine ⟨(f e).2, ?_, ?_, ?_⟩
    · have hfe : G.edge ⟨(f e).1, (f e).2⟩ = G.edge (f e) := rfl
      rw [hfe]
      rcases hf_join e with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1.symm ▸ (hf_u e).2
      · exact h1.symm ▸ (hf_v e).2
    · have hfe : G.edge ⟨(f e).1, (f e).2⟩ = G.edge (f e) := rfl
      rw [hfe]
      rcases hf_join e with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2.symm ▸ (hf_v e).2
      · exact h2.symm ▸ (hf_u e).2
    · have hfe : G.edge ⟨(f e).1, (f e).2⟩ = G.edge (f e) := rfl
      rw [hfe]
      rcases hf_join e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hf_ne e
      · rw [h1, h2]; exact (hf_ne e).symm
  · have hTle_es : T ≤ (edgeListAdj G es).induce (V : Set ℕ) := by
      intro u v huv
      have he : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      let e : T.edgeFinset := ⟨s(u, v), he⟩
      have hje : (f e).1 ∈ es := by
        simp only [es, List.mem_map]
        exact ⟨e, Finset.mem_toList.mpr (Finset.mem_attach _ e), rfl⟩
      have hne_uv : u.1 ≠ v.1 := fun h => huv.ne (Subtype.ext h)
      refine ⟨hne_uv, (f e).1, hje, (f e).2, ?_⟩
      have heq : s(hf_u e, hf_v e) = s(u, v) := hf_eq e
      rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [← hu, ← hv]; exact hf_join e
      · rw [← hu, ← hv]; exact (hf_join e).symm
    refine { preconnected := fun u v => ?_, nonempty := hconn.nonempty }
    rcases (SimpleGraph.isTree_iff_connected_and_card.mp hTtree).1.preconnected u v with ⟨w⟩
    exact ⟨w.mapLe hTle_es⟩

/-- Merging two disjoint branch trees via a single joining edge produces a branch tree. -/
theorem IsBranchTree.union_of_edge {G : Graph} {V₁ V₂ : Finset ℕ} {es₁ es₂ : List ℕ}
    (h₁ : IsBranchTree G V₁ es₁) (h₂ : IsBranchTree G V₂ es₂) (hdisj : Disjoint V₁ V₂)
    {j : Fin G.m} {a b : ℕ} (ha : a ∈ V₁) (hb : b ∈ V₂) (hjoin : Joins (G.edge j) a b) :
    IsBranchTree G (V₁ ∪ V₂) (j.1 :: (es₁ ++ es₂)) := by
  have hj_not1 : j.1 ∉ es₁ := by
    intro hmem
    obtain ⟨hj', h1, h2, _⟩ := h₁.2.2.2.2.1 j.1 hmem
    have heq : G.edge ⟨j.1, hj'⟩ = G.edge j := rfl
    rw [heq] at h1 h2
    rcases hjoin with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
    · exact Finset.disjoint_left.mp hdisj (hb' ▸ h2) hb
    · exact Finset.disjoint_left.mp hdisj (hb' ▸ h1) hb
  have hj_not2 : j.1 ∉ es₂ := by
    intro hmem
    obtain ⟨hj', h1, h2, _⟩ := h₂.2.2.2.2.1 j.1 hmem
    have heq : G.edge ⟨j.1, hj'⟩ = G.edge j := rfl
    rw [heq] at h1 h2
    rcases hjoin with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
    · exact Finset.disjoint_left.mp hdisj ha (ha' ▸ h1)
    · exact Finset.disjoint_left.mp hdisj ha (ha' ▸ h2)
  have hes_disj : List.Disjoint es₁ es₂ := by
    intro e he₁ he₂
    obtain ⟨hj1, h1, _, _⟩ := h₁.2.2.2.2.1 e he₁
    obtain ⟨hj2, h2, _, _⟩ := h₂.2.2.2.2.1 e he₂
    exact Finset.disjoint_left.mp hdisj h1 h2
  have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  refine ⟨h₁.1.mono Finset.subset_union_left, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact h₁.2.1 v hv
    · exact h₂.2.1 v hv
  · rw [List.nodup_cons, List.nodup_append]
    exact ⟨fun hm => by rcases List.mem_append.mp hm with hm | hm; exacts [hj_not1 hm, hj_not2 hm],
      h₁.2.2.1, h₂.2.2.1, fun a ha b hb h => hes_disj ha (h ▸ hb)⟩
  · simp only [List.length_cons, List.length_append, Finset.card_union_of_disjoint hdisj]
    have := h₁.2.2.2.1; have := h₂.2.2.2.1; omega
  · intro e he
    simp only [List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | he
    · refine ⟨j.2, ?_, ?_, ?_⟩
      · rcases hjoin with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Finset.mem_union_left _ (h1 ▸ ha)
        · exact Finset.mem_union_right _ (h1 ▸ hb)
      · rcases hjoin with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Finset.mem_union_right _ (h2 ▸ hb)
        · exact Finset.mem_union_left _ (h2 ▸ ha)
      · rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hab_ne
        · rw [h1, h2]; exact hab_ne.symm
    · obtain ⟨hj', h1', h2', hne'⟩ := h₁.2.2.2.2.1 e he
      exact ⟨hj', Finset.mem_union_left _ h1', Finset.mem_union_left _ h2', hne'⟩
    · obtain ⟨hj', h1', h2', hne'⟩ := h₂.2.2.2.2.1 e he
      exact ⟨hj', Finset.mem_union_right _ h1', Finset.mem_union_right _ h2', hne'⟩
  · have hle1 : edgeListAdj G es₁ ≤ edgeListAdj G (j.1 :: (es₁ ++ es₂)) := by
      intro u v ⟨hne, e, he, hj', hj''⟩
      exact ⟨hne, e, List.mem_cons_of_mem _ (List.mem_append_left _ he), hj', hj''⟩
    have hle2 : edgeListAdj G es₂ ≤ edgeListAdj G (j.1 :: (es₁ ++ es₂)) := by
      intro u v ⟨hne, e, he, hj', hj''⟩
      exact ⟨hne, e, List.mem_cons_of_mem _ (List.mem_append_right _ he), hj', hj''⟩
    have hbridge : ((edgeListAdj G (j.1 :: (es₁ ++ es₂))).induce ((V₁ ∪ V₂ : Finset ℕ) : Set ℕ)).Adj
        ⟨a, Finset.mem_union_left _ ha⟩ ⟨b, Finset.mem_union_right _ hb⟩ :=
      ⟨hab_ne, j.1, List.mem_cons_self .., j.2, hjoin⟩
    refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_,
             nonempty := ⟨⟨a, Finset.mem_union_left _ ha⟩⟩ }
    have h1a : ∀ (x : ℕ) (hx : x ∈ V₁),
        ((edgeListAdj G (j.1 :: (es₁ ++ es₂))).induce ((V₁ ∪ V₂ : Finset ℕ) : Set ℕ)).Reachable
          ⟨x, Finset.mem_union_left _ hx⟩ ⟨a, Finset.mem_union_left _ ha⟩ := fun x hx =>
      reachable_mono_graph hle1 (by exact_mod_cast Finset.subset_union_left)
        (h₁.2.2.2.2.2.preconnected ⟨x, hx⟩ ⟨a, ha⟩)
    have h2b : ∀ (x : ℕ) (hx : x ∈ V₂),
        ((edgeListAdj G (j.1 :: (es₁ ++ es₂))).induce ((V₁ ∪ V₂ : Finset ℕ) : Set ℕ)).Reachable
          ⟨x, Finset.mem_union_right _ hx⟩ ⟨b, Finset.mem_union_right _ hb⟩ := fun x hx =>
      reachable_mono_graph hle2 (by exact_mod_cast Finset.subset_union_right)
        (h₂.2.2.2.2.2.preconnected ⟨x, hx⟩ ⟨b, hb⟩)
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · exact (h1a u hu).trans (h1a v hv).symm
    · exact (h1a u hu).trans (hbridge.reachable.trans (h2b v hv).symm)
    · exact (h2b u hu).trans (hbridge.symm.reachable.trans (h1a v hv).symm)
    · exact (h2b u hu).trans (h2b v hv).symm

/-- Given a `SinglyNamedClique G X δ` and a nonempty duplicate-free list of constituent branch
indices `idx`, merging their branch trees by adding joining edges from the first constituent to
each remaining constituent produces a spanning branch tree on their union. -/
def SinglyNamedClique.mergeTree {G : Graph} {X : Finset ℕ} {δ : ℕ}
    (C : SinglyNamedClique G X δ) :
    (idx : List (Fin (X.card + δ))) → idx ≠ [] → idx.Nodup →
      Σ' (V : Finset ℕ) (es : List ℕ),
        V = idx.foldr (fun i acc => C.branch i ∪ acc) ∅ ∧
        IsBranchTree G V es
  | [], hne, _ => absurd rfl hne
  | [i], _, _ =>
    ⟨C.branch i, C.treeEdges i, by simp, C.branch_tree i⟩
  | i :: j :: rest, _, hnd =>
    let hne' : j :: rest ≠ [] := List.cons_ne_nil _ _
    let hnd' : (j :: rest).Nodup := (List.nodup_cons.mp hnd).2
    let ⟨V', es', hV', hT'⟩ := C.mergeTree (j :: rest) hne' hnd'
    have hij : i ≠ j := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
    have hdisj : Disjoint (C.branch i) V' := by
      rw [hV', Finset.disjoint_right]
      intro v hv hi
      have hmem : ∀ (l : List (Fin (X.card + δ))),
          v ∈ l.foldr (fun k acc => C.branch k ∪ acc) ∅ → ∃ k ∈ l, v ∈ C.branch k := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons a t ih =>
          simp only [List.foldr_cons, Finset.mem_union] at hl
          rcases hl with hl | hl
          · exact ⟨a, List.mem_cons_self .., hl⟩
          · obtain ⟨k, hk, hvk⟩ := ih hl; exact ⟨k, List.mem_cons_of_mem _ hk, hvk⟩
      obtain ⟨k, hk, hvk⟩ := hmem (j :: rest) hv
      have hik : i ≠ k := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hk)
      exact Finset.disjoint_left.mp (C.branch_disjoint i k hik) hi hvk
    have hj_in_V' : C.branch j ⊆ V' := by
      rw [hV']; simp only [List.foldr_cons]; exact Finset.subset_union_left
    have hjoin : ∃ a ∈ C.branch i, ∃ b ∈ V', Joins (G.edge (C.joinEdge i j hij)) a b := by
      obtain ⟨a, ha, b, hb, hj⟩ := C.joinEdge_spec i j hij
      exact ⟨a, ha, b, hj_in_V' hb, hj⟩
    ⟨C.branch i ∪ V', (C.joinEdge i j hij).1 :: (C.treeEdges i ++ es'),
      by simp [hV'],
      (C.branch_tree i).union_of_edge hT' hdisj hjoin.choose_spec.1
        hjoin.choose_spec.2.choose_spec.1 hjoin.choose_spec.2.choose_spec.2⟩

/-- From a `SinglyNamedClique G X δ`, construct an explicit `RowTreeModel G R` (with original
spanning branch trees and joining edges) for EVERY row `R` on `X` of detail at most `δ`. -/
noncomputable def SinglyNamedClique.rowTreeModel {G : Graph} {X : Finset ℕ} {δ : ℕ}
    (C : SinglyNamedClique G X δ) (R : Row X) (hdet : R.detail ≤ δ) :
    RowTreeModel G R := by
  classical
  -- Bijection `X ≃ Fin X.card` from `C.names`.
  have hsurj : ∀ x ∈ X, ∃ i : Fin X.card, C.names i = x := by
    have hcard : (Finset.univ.image C.names).card = X.card := by
      rw [Finset.card_image_of_injective _ C.names_inj, Finset.card_fin]
    have heq : Finset.univ.image C.names = X :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact C.names_bij i)
        (by omega)
    intro x hx
    rw [← heq, Finset.mem_image] at hx
    rcases hx with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  -- Enumerate empty-label vertices of `R` into `Fin δ`.
  let emptySet : Finset (Fin R.n) := Finset.univ.filter fun u : Fin R.n => R.label u = ∅
  have hempty_card : emptySet.card ≤ δ := hdet
  let emptyEmb : emptySet ≃ Fin emptySet.card := emptySet.equivFin
  -- Assign to each vertex `u : Fin R.n` a nonempty duplicate-free list of constituent indices.
  let idxOf : Fin R.n → List (Fin (X.card + δ)) := fun u =>
    if hu : R.label u = ∅ then
      let j : Fin emptySet.card := emptyEmb ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
      [⟨X.card + j.1, by omega⟩]
    else
      ((Finset.univ.filter fun i : Fin X.card => C.names i ∈ R.label u).toList).map
        fun i => ⟨i.1, by omega⟩
  have hidx_ne : ∀ u, idxOf u ≠ [] := by
    intro u
    dsimp only [idxOf]
    split_ifs with hu
    · exact List.cons_ne_nil _ _
    · intro hnil
      rw [List.map_eq_nil_iff, Finset.toList_eq_nil] at hnil
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hu
      obtain ⟨i, hi⟩ := hsurj x (R.label_subset u hx)
      have hmem : i ∈ Finset.univ.filter fun i : Fin X.card => C.names i ∈ R.label u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi ▸ hx⟩
      rw [hnil] at hmem
      exact Finset.notMem_empty _ hmem
  have hidx_nd : ∀ u, (idxOf u).Nodup := by
    intro u
    dsimp only [idxOf]
    split_ifs with hu
    · exact List.nodup_singleton _
    · refine List.Nodup.map (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)) (Finset.nodup_toList _)
  have hidx_disj : ∀ u v : Fin R.n, u ≠ v → List.Disjoint (idxOf u) (idxOf v) := by
    intro u v huv k hku hkv
    dsimp only [idxOf] at hku hkv
    split_ifs at hku hkv with hu hv
    · simp only [List.mem_singleton] at hku hkv
      have hval := congrArg Fin.val (hku.symm.trans hkv)
      dsimp only at hval
      have heq_j : emptyEmb ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩ =
          emptyEmb ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩ := Fin.ext (by omega)
      exact huv (congrArg Subtype.val (emptyEmb.injective heq_j))
    · simp only [List.mem_singleton] at hku
      simp only [List.mem_map] at hkv
      rcases hkv with ⟨i, _, hik⟩
      have hval := congrArg Fin.val (hku.symm.trans hik.symm); dsimp only at hval; omega
    · simp only [List.mem_map] at hku
      simp only [List.mem_singleton] at hkv
      rcases hku with ⟨i, _, hik⟩
      have hval := congrArg Fin.val (hkv.symm.trans hik.symm); dsimp only at hval; omega
    · simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hku hkv
      rcases hku with ⟨iu, hiu, rfl⟩
      rcases hkv with ⟨iv, hiv, heq⟩
      have hfin : iv = iu := Fin.ext (by simpa using congrArg Fin.val heq)
      subst hfin
      exact Finset.disjoint_left.mp (R.label_disjoint u v huv) hiu hiv
  have hmem_fold : ∀ (l : List (Fin (X.card + δ))) (v : ℕ),
      v ∈ l.foldr (fun k acc => C.branch k ∪ acc) ∅ ↔ ∃ k ∈ l, v ∈ C.branch k := by
    intro l v
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨k, hk, hvk⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨k, Or.inr hk, hvk⟩
      · rintro ⟨k, rfl | hk, hvk⟩
        · exact Or.inl hvk
        · exact Or.inr ⟨k, hk, hvk⟩
  let mt : ∀ u : Fin R.n, _ := fun u => C.mergeTree (idxOf u) (hidx_ne u) (hidx_nd u)
  refine
    { branch := fun u => (mt u).1
      treeEdges := fun u => (mt u).2.1
      branch_tree := fun u => (mt u).2.2.2
      branch_disjoint := fun u v huv => ?_
      branch_inter_names := fun u => ?_
      joinEdge := fun u v huv =>
        let iu := (idxOf u).head (hidx_ne u)
        let iv := (idxOf v).head (hidx_ne v)
        C.joinEdge iu iv fun h =>
          hidx_disj u v huv.ne (List.head_mem (hidx_ne u))
            (by dsimp only [iu, iv] at h; rw [h]; exact List.head_mem (hidx_ne v))
      joinEdge_spec := fun u v huv => ?_ }
  · rw [Finset.disjoint_left]
    intro x hxu hxv
    rw [(mt u).2.2.1, hmem_fold] at hxu
    rw [(mt v).2.2.1, hmem_fold] at hxv
    rcases hxu with ⟨ku, hku, hxu⟩
    rcases hxv with ⟨kv, hkv, hxv⟩
    have hne_k : ku ≠ kv := fun h => hidx_disj u v huv hku (h ▸ hkv)
    exact Finset.disjoint_left.mp (C.branch_disjoint ku kv hne_k) hxu hxv
  · ext x
    rw [Finset.mem_inter, (mt u).2.2.1, hmem_fold]
    dsimp only [idxOf]
    split_ifs with hu
    · conv_rhs => rw [hu]
      simp only [List.mem_singleton, exists_eq_left, Finset.notMem_empty, iff_false, not_and]
      intro hmem hxX
      have hinter := C.unnamed_inter ⟨(emptyEmb ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩).1,
        by omega⟩
      have : x ∈ (∅ : Finset ℕ) := hinter ▸ Finset.mem_inter.mpr ⟨hmem, hxX⟩
      exact Finset.notMem_empty _ this
    · constructor
      · rintro ⟨⟨k, hk, hxk⟩, hxX⟩
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hk with ⟨i, hi, rfl⟩
        have hinter := C.named_inter i
        have : x ∈ ({C.names i} : Finset ℕ) := hinter ▸ Finset.mem_inter.mpr ⟨hxk, hxX⟩
        rw [Finset.mem_singleton] at this
        exact this ▸ hi
      · intro hx
        obtain ⟨i, hi⟩ := hsurj x (R.label_subset u hx)
        have hinter := C.named_inter i
        have hmem_inter : C.names i ∈ C.branch ⟨i.1, by omega⟩ ∩ X :=
          hinter.symm ▸ Finset.mem_singleton_self _
        refine ⟨⟨⟨i.1, by omega⟩, ?_, hi ▸ (Finset.mem_inter.mp hmem_inter).1⟩, R.label_subset u hx⟩
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hi ▸ hx, rfl⟩
  · let iu := (idxOf u).head (hidx_ne u)
    let iv := (idxOf v).head (hidx_ne v)
    have hne_i : iu ≠ iv := fun h =>
      hidx_disj u v huv.ne (List.head_mem (hidx_ne u))
        (by dsimp only [iu, iv] at h; rw [h]; exact List.head_mem (hidx_ne v))
    obtain ⟨a, ha, b, hb, hjoin⟩ := C.joinEdge_spec iu iv hne_i
    refine ⟨a, ?_, b, ?_, hjoin⟩
    · rw [(mt u).2.2.1, hmem_fold]; exact ⟨iu, List.head_mem (hidx_ne u), ha⟩
    · rw [(mt v).2.2.1, hmem_fold]; exact ⟨iv, List.head_mem (hidx_ne v), hb⟩

/-- A singly named clique of order `|X| + δ` certifies that the `(X, δ)`-folio of `G` is generic. -/
theorem SinglyNamedClique.isGenericFolio {G : Graph} {X : Finset ℕ} {δ : ℕ}
    (C : SinglyNamedClique G X δ) : IsGenericFolio G X δ :=
  fun R hdet => ⟨(C.rowTreeModel R hdet).toRowModel⟩

end

/-! ## Section 2: Contraction-minimality proof of `[KPS, Lemma 8.1]` (Claims 8.2 & 8.3) -/

/-- Abstract active-vertex-set state used for the edge-contraction minimality induction of
`[KPS, Lemma 8.1]` (Claims 8.2–8.3). -/
private structure CliqueState (X : Finset ℕ) (h' : ℕ) where
  V : Finset ℕ
  E : SimpleGraph ℕ
  X_sub : X ⊆ V
  E_sub : ∀ u v, E.Adj u v → u ∈ V ∧ v ∈ V
  B : Fin h' → Finset ℕ
  B_sub : ∀ i, B i ⊆ V
  B_conn : ∀ i, (E.induce (B i : Set ℕ)).Connected
  B_disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  B_disj_X : ∀ i, Disjoint (B i) X
  clique_adj : ∀ i j, i ≠ j → ∃ a ∈ B i, ∃ b ∈ B j, E.Adj a b

/-- A separation `(A, B)` of a `CliqueState`. -/
private def CliqueState.IsSep {X : Finset ℕ} {h' : ℕ} (S : CliqueState X h')
    (A B : Finset ℕ) : Prop :=
  A ∪ B = S.V ∧ ∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ S.E.Adj u v

/-- Property `(P)`: no separation of order `< |X|` puts `X ⊆ A` and misses some branch `S.B i`. -/
private def CliqueState.Good {X : Finset ℕ} {h' : ℕ} (S : CliqueState X h') : Prop :=
  ∀ i : Fin h', ∀ A B : Finset ℕ, S.IsSep A B → (A ∩ B).card < X.card → X ⊆ A →
    ¬ Disjoint (S.B i) A

private lemma CliqueState.IsSep.symm {X : Finset ℕ} {h' : ℕ} {S : CliqueState X h'}
    {A B : Finset ℕ} (h : S.IsSep A B) : S.IsSep B A :=
  ⟨by rw [Finset.union_comm, h.1], fun u hu v hv hadj => h.2 v hv u hu (S.E.adj_symm hadj)⟩

private lemma CliqueState.IsSep.inter_union {X : Finset ℕ} {h' : ℕ} {S : CliqueState X h'}
    {A₁ B₁ A₂ B₂ : Finset ℕ} (h₁ : S.IsSep A₁ B₁) (h₂ : S.IsSep A₂ B₂) :
    S.IsSep (A₁ ∩ A₂) (B₁ ∪ B₂) := by
  refine ⟨?_, ?_⟩
  · ext v
    have hv₁ := Finset.ext_iff.mp h₁.1 v
    have hv₂ := Finset.ext_iff.mp h₂.1 v
    simp only [Finset.mem_union, Finset.mem_inter] at hv₁ hv₂ ⊢
    tauto
  · intro u hu v hv hadj
    rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hu
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hv
    rcases hv.1 with hvB₁ | hvB₂
    · by_cases hvA₁ : v ∈ A₁
      · have hvA₂ : v ∉ A₂ := fun h => hv.2 ⟨hvA₁, h⟩
        have hvB₂ : v ∈ B₂ := by
          have : v ∈ A₂ ∪ B₂ := by rw [h₂.1, ← h₁.1]; exact Finset.mem_union_left _ hvA₁
          exact (Finset.mem_union.mp this).resolve_left hvA₂
        exact h₂.2 u (Finset.mem_sdiff.mpr ⟨hu.1.2, fun h => hu.2 (Or.inr h)⟩)
          v (Finset.mem_sdiff.mpr ⟨hvB₂, hvA₂⟩) hadj
      · exact h₁.2 u (Finset.mem_sdiff.mpr ⟨hu.1.1, fun h => hu.2 (Or.inl h)⟩)
          v (Finset.mem_sdiff.mpr ⟨hvB₁, hvA₁⟩) hadj
    · by_cases hvA₂ : v ∈ A₂
      · have hvA₁ : v ∉ A₁ := fun h => hv.2 ⟨h, hvA₂⟩
        have hvB₁ : v ∈ B₁ := by
          have : v ∈ A₁ ∪ B₁ := by rw [h₁.1, ← h₂.1]; exact Finset.mem_union_left _ hvA₂
          exact (Finset.mem_union.mp this).resolve_left hvA₁
        exact h₁.2 u (Finset.mem_sdiff.mpr ⟨hu.1.1, fun h => hu.2 (Or.inl h)⟩)
          v (Finset.mem_sdiff.mpr ⟨hvB₁, hvA₁⟩) hadj
      · exact h₂.2 u (Finset.mem_sdiff.mpr ⟨hu.1.2, fun h => hu.2 (Or.inr h)⟩)
          v (Finset.mem_sdiff.mpr ⟨hvB₂, hvA₂⟩) hadj

private lemma CliqueState.IsSep.union_inter {X : Finset ℕ} {h' : ℕ} {S : CliqueState X h'}
    {A₁ B₁ A₂ B₂ : Finset ℕ} (h₁ : S.IsSep A₁ B₁) (h₂ : S.IsSep A₂ B₂) :
    S.IsSep (A₁ ∪ A₂) (B₁ ∩ B₂) :=
  (h₁.symm.inter_union h₂.symm).symm

private lemma finset_sep_submodular (A₁ B₁ A₂ B₂ : Finset ℕ) :
    ((A₁ ∩ A₂) ∩ (B₁ ∪ B₂)).card + ((A₁ ∪ A₂) ∩ (B₁ ∩ B₂)).card ≤
      (A₁ ∩ B₁).card + (A₂ ∩ B₂).card := by
  let S₁ := A₁ ∩ B₁
  let S₂ := A₂ ∩ B₂
  let Sh := (A₁ ∩ A₂) ∩ (B₁ ∪ B₂)
  let Sc := (A₁ ∪ A₂) ∩ (B₁ ∩ B₂)
  have hSh_sub : Sh ⊆ S₁ ∪ S₂ := fun v hv => by
    simp only [Sh, S₁, S₂, Finset.mem_inter, Finset.mem_union] at hv ⊢
    rcases hv.2 with hB₁ | hB₂
    · exact Or.inl ⟨hv.1.1, hB₁⟩
    · exact Or.inr ⟨hv.1.2, hB₂⟩
  have hSc_sub : Sc ⊆ S₁ ∪ S₂ := fun v hv => by
    simp only [Sc, S₁, S₂, Finset.mem_inter, Finset.mem_union] at hv ⊢
    rcases hv.1 with hA₁ | hA₂
    · exact Or.inl ⟨hA₁, hv.2.1⟩
    · exact Or.inr ⟨hA₂, hv.2.2⟩
  have hcap_sub : Sh ∩ Sc ⊆ S₁ ∩ S₂ := fun v hv => by
    simp only [Sh, Sc, S₁, S₂, Finset.mem_inter, Finset.mem_union] at hv ⊢
    exact ⟨⟨hv.1.1.1, hv.2.2.1⟩, ⟨hv.1.1.2, hv.2.2.2⟩⟩
  have h1 := Finset.card_le_card (Finset.union_subset hSh_sub hSc_sub)
  have h2 := Finset.card_le_card hcap_sub
  have heq₁ := Finset.card_union_add_card_inter Sh Sc
  have heq₂ := Finset.card_union_add_card_inter S₁ S₂
  change Sh.card + Sc.card ≤ S₁.card + S₂.card
  omega

/-- Contract an edge `x ~ y` inside branch `i₀` (merging `x` into `y`, deleting `x` from `V`). -/
private def CliqueState.contractEdge {X : Finset ℕ} {h' : ℕ} (S : CliqueState X h')
    (i₀ : Fin h') {x y : ℕ} (hx : x ∈ S.B i₀) (hy : y ∈ S.B i₀) (hxy : S.E.Adj x y) :
    CliqueState X h' where
  V := S.V.erase x
  E :=
    { Adj := fun u v =>
        u ≠ v ∧ u ∈ S.V.erase x ∧ v ∈ S.V.erase x ∧
          (S.E.Adj u v ∨ (u = y ∧ S.E.Adj x v) ∨ (v = y ∧ S.E.Adj u x))
      symm := ⟨fun _ _ ⟨hne, hu, hv, h⟩ => ⟨hne.symm, hv, hu, by
        rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact Or.inl (S.E.adj_symm h)
        · exact Or.inr (Or.inr ⟨rfl, S.E.adj_symm h⟩)
        · exact Or.inr (Or.inl ⟨rfl, S.E.adj_symm h⟩)⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  X_sub := fun z hz => Finset.mem_erase.mpr
    ⟨fun hzx => Finset.disjoint_left.mp (S.B_disj_X i₀) hx (hzx ▸ hz), S.X_sub hz⟩
  E_sub := fun _ _ ⟨_, hu, hv, _⟩ => ⟨hu, hv⟩
  B i := (S.B i).erase x
  B_sub i := Finset.erase_subset_erase x (S.B_sub i)
  B_conn i := by
    have hxy_ne : x ≠ y := hxy.ne
    have hne_i : ((S.B i).erase x).Nonempty := by
      by_cases hi : i = i₀
      · subst i; exact ⟨y, Finset.mem_erase.mpr ⟨hxy_ne.symm, hy⟩⟩
      · rcases (S.B_conn i).nonempty with ⟨⟨z, hz⟩⟩
        exact ⟨z, Finset.mem_erase.mpr ⟨fun hzx =>
          Finset.disjoint_left.mp (S.B_disj i i₀ hi) hz (hzx ▸ hx), hz⟩⟩
    rcases hne_i with ⟨z₀, hz₀⟩
    refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_, nonempty := ⟨⟨z₀, hz₀⟩⟩ }
    let φ : ℕ → ℕ := fun w => if w = x then y else w
    have hφ_mem : ∀ w ∈ S.B i, φ w ∈ (S.B i).erase x := by
      intro w hw
      dsimp only [φ]
      split_ifs with hwx
      · subst w
        have hi : i = i₀ := by
          by_contra hne
          exact Finset.disjoint_left.mp (S.B_disj i i₀ hne) hw hx
        subst i
        exact Finset.mem_erase.mpr ⟨hxy_ne.symm, hy⟩
      · exact Finset.mem_erase.mpr ⟨hwx, hw⟩
    obtain ⟨p⟩ := (S.B_conn i).preconnected ⟨u, Finset.mem_of_mem_erase hu⟩
      ⟨v, Finset.mem_of_mem_erase hv⟩
    let Ec : SimpleGraph ℕ :=
      { Adj := fun u v => u ≠ v ∧ u ∈ S.V.erase x ∧ v ∈ S.V.erase x ∧
          (S.E.Adj u v ∨ (u = y ∧ S.E.Adj x v) ∨ (v = y ∧ S.E.Adj u x))
        symm := ⟨fun _ _ ⟨hne, hu, hv, h⟩ => ⟨hne.symm, hv, hu, by
          rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact Or.inl (S.E.adj_symm h)
          · exact Or.inr (Or.inr ⟨rfl, S.E.adj_symm h⟩)
          · exact Or.inr (Or.inl ⟨rfl, S.E.adj_symm h⟩)⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
    have hwalk : ∀ {a b : ↥(S.B i : Set ℕ)} (w : (S.E.induce (S.B i : Set ℕ)).Walk a b),
        (Ec.induce ((S.B i).erase x : Set ℕ)).Reachable
          ⟨φ a.1, hφ_mem a.1 a.2⟩ ⟨φ b.1, hφ_mem b.1 b.2⟩ := by
      intro a b w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ _ hadj _ ih =>
        by_cases heq : φ a₁.1 = φ a₂.1
        · have hsub : (⟨φ a₁.1, hφ_mem a₁.1 a₁.2⟩ : ↥((S.B i).erase x : Set ℕ)) =
              ⟨φ a₂.1, hφ_mem a₂.1 a₂.2⟩ := Subtype.ext heq
          rw [hsub]; exact ih
        · have hadj_c : (Ec.induce ((S.B i).erase x : Set ℕ)).Adj
              ⟨φ a₁.1, hφ_mem a₁.1 a₁.2⟩ ⟨φ a₂.1, hφ_mem a₂.1 a₂.2⟩ := by
            refine ⟨heq, Finset.erase_subset_erase x (S.B_sub i) (hφ_mem a₁.1 a₁.2),
              Finset.erase_subset_erase x (S.B_sub i) (hφ_mem a₂.1 a₂.2), ?_⟩
            have hadjE : S.E.Adj a₁.1 a₂.1 := hadj
            dsimp only [φ] at heq ⊢
            by_cases h1 : a₁.1 = x <;> by_cases h2 : a₂.1 = x <;>
              simp only [h1, h2, ↓reduceIte] at heq ⊢
            · exact absurd trivial heq
            · rw [h1] at hadjE; exact Or.inr (Or.inl ⟨rfl, hadjE⟩)
            · rw [h2] at hadjE; exact Or.inr (Or.inr ⟨rfl, hadjE⟩)
            · exact Or.inl hadjE
          exact hadj_c.reachable.trans ih
    have hreach := hwalk p
    have hu_eq : (⟨φ u, hφ_mem u (Finset.mem_of_mem_erase hu)⟩ : ↥((S.B i).erase x : Set ℕ)) =
        ⟨u, hu⟩ := Subtype.ext (by simp [φ, (Finset.mem_erase.mp hu).1])
    have hv_eq : (⟨φ v, hφ_mem v (Finset.mem_of_mem_erase hv)⟩ : ↥((S.B i).erase x : Set ℕ)) =
        ⟨v, hv⟩ := Subtype.ext (by simp [φ, (Finset.mem_erase.mp hv).1])
    rwa [hu_eq, hv_eq] at hreach
  B_disj i j hij := (S.B_disj i j hij).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  B_disj_X i := (S.B_disj_X i).mono_left (Finset.erase_subset _ _)
  clique_adj i j hij := by
    obtain ⟨a, ha, b, hb, hadj⟩ := S.clique_adj i j hij
    have hxy_ne : x ≠ y := hxy.ne
    by_cases hax : a = x
    · subst a
      have hi : i = i₀ := by
        by_contra hne; exact Finset.disjoint_left.mp (S.B_disj i i₀ hne) ha hx
      subst i
      have hbx : b ≠ x := fun h => Finset.disjoint_left.mp (S.B_disj i₀ j hij) hx (h ▸ hb)
      have hby : b ≠ y := fun h => Finset.disjoint_left.mp (S.B_disj i₀ j hij) hy (h ▸ hb)
      refine ⟨y, Finset.mem_erase.mpr ⟨hxy_ne.symm, hy⟩, b, Finset.mem_erase.mpr ⟨hbx, hb⟩,
        hby.symm, Finset.mem_erase.mpr ⟨hxy_ne.symm, S.B_sub i₀ hy⟩,
        Finset.mem_erase.mpr ⟨hbx, S.B_sub j hb⟩, Or.inr (Or.inl ⟨rfl, hadj⟩)⟩
    · by_cases hbx : b = x
      · subst b
        have hj : j = i₀ := by
          by_contra hne; exact Finset.disjoint_left.mp (S.B_disj j i₀ hne) hb hx
        subst j
        have hay : a ≠ y := fun h => Finset.disjoint_left.mp (S.B_disj i i₀ hij) (h ▸ ha) hy
        refine ⟨a, Finset.mem_erase.mpr ⟨hax, ha⟩, y, Finset.mem_erase.mpr ⟨hxy_ne.symm, hy⟩,
          hay, Finset.mem_erase.mpr ⟨hax, S.B_sub i ha⟩,
          Finset.mem_erase.mpr ⟨hxy_ne.symm, S.B_sub i₀ hy⟩, Or.inr (Or.inr ⟨rfl, hadj⟩)⟩
      · refine ⟨a, Finset.mem_erase.mpr ⟨hax, ha⟩, b, Finset.mem_erase.mpr ⟨hbx, hb⟩,
          hadj.ne, Finset.mem_erase.mpr ⟨hax, S.B_sub i ha⟩,
          Finset.mem_erase.mpr ⟨hbx, S.B_sub j hb⟩, Or.inl hadj⟩

/-- Uncontract a separation across `contractEdge`: if contracting `x ~ y` breaks `Good`, then in
`S` there is a separation `(A, B)` of order `|X|` with `X ⊆ A`, missing some branch `j`, and
containing BOTH `x` and `y` in `A ∩ B`. -/
private lemma uncontract_bad_sep {X : Finset ℕ} {h' : ℕ} {S : CliqueState X h'}
    (hgood : S.Good) (i₀ : Fin h') {x y : ℕ} (hx : x ∈ S.B i₀) (hy : y ∈ S.B i₀)
    (hxy : S.E.Adj x y) (hnot : ¬ (S.contractEdge i₀ hx hy hxy).Good) :
    ∃ A B : Finset ℕ, S.IsSep A B ∧ (A ∩ B).card = X.card ∧ X ⊆ A ∧
      x ∈ A ∩ B ∧ y ∈ A ∩ B ∧ ∃ j : Fin h', Disjoint (S.B j) A := by
  classical
  unfold CliqueState.Good at hnot
  push Not at hnot
  rcases hnot with ⟨j, A', B', hsep', hord', hXA', hdisj'⟩
  let A : Finset ℕ := if y ∈ A' then insert x A' else A'
  let B : Finset ℕ := if y ∈ B' then insert x B' else B'
  have hxV : x ∈ S.V := S.B_sub i₀ hx
  have hyV' : y ∈ S.V.erase x := Finset.mem_erase.mpr ⟨hxy.ne.symm, S.B_sub i₀ hy⟩
  have hy_union : y ∈ A' ∪ B' := hsep'.1.symm ▸ hyV'
  have hx_notA' : x ∉ A' := fun hm => by
    have : x ∈ A' ∪ B' := Finset.mem_union_left _ hm
    rw [hsep'.1] at this; exact (Finset.mem_erase.mp this).1 rfl
  have hx_notB' : x ∉ B' := fun hm => by
    have : x ∈ A' ∪ B' := Finset.mem_union_right _ hm
    rw [hsep'.1] at this; exact (Finset.mem_erase.mp this).1 rfl
  have hsep : S.IsSep A B := by
    refine ⟨?_, ?_⟩
    · ext v
      have hv' := Finset.ext_iff.mp hsep'.1 v
      by_cases hvx : v = x
      · subst hvx
        simp only [Finset.mem_union, A, B, hxV, iff_true]
        rcases Finset.mem_union.mp hy_union with hyA | hyB
        · left; simp [hyA]
        · right; simp [hyB]
      · have hmem_erase : v ∈ S.V.erase x ↔ v ∈ S.V := by
          simp [Finset.mem_erase, hvx]
        change v ∈ A' ∪ B' ↔ v ∈ S.V.erase x at hv'
        rw [← hmem_erase, ← hv']
        simp only [Finset.mem_union, A, B]
        split_ifs <;> simp [hvx]
    · intro u hu v hv hadj
      rw [Finset.mem_sdiff] at hu hv
      have huV : u ∈ S.V := (S.E_sub u v hadj).1
      have hvV : v ∈ S.V := (S.E_sub u v hadj).2
      by_cases hux : u = x
      · subst u
        have hyA' : y ∈ A' := by
          by_contra hyA'
          simp only [A, hyA', ↓reduceIte] at hu
          exact hx_notA' hu.1
        have hyB' : y ∉ B' := by
          intro hyB'
          simp only [B, hyB', ↓reduceIte] at hu
          exact hu.2 (Finset.mem_insert_self x B')
        have hvx : v ≠ x := hadj.ne.symm
        have hvB' : v ∈ B' := by
          simp only [B, hyB', ↓reduceIte] at hv; exact hv.1
        have hvA' : v ∉ A' := by
          simp only [A, hyA', ↓reduceIte, Finset.mem_insert, not_or] at hv; exact hv.2.2
        have hvy : v ≠ y := fun h => hyB' (h ▸ hvB')
        exact hsep'.2 y (Finset.mem_sdiff.mpr ⟨hyA', hyB'⟩) v (Finset.mem_sdiff.mpr ⟨hvB', hvA'⟩)
          ⟨hvy.symm, hyV', Finset.mem_erase.mpr ⟨hvx, hvV⟩, Or.inr (Or.inl ⟨rfl, hadj⟩)⟩
      · by_cases hvx : v = x
        · subst v
          have hyB' : y ∈ B' := by
            by_contra hyB'
            simp only [B, hyB', ↓reduceIte] at hv
            exact hx_notB' hv.1
          have hyA' : y ∉ A' := by
            intro hyA'
            simp only [A, hyA', ↓reduceIte] at hv
            exact hv.2 (Finset.mem_insert_self x A')
          have huA' : u ∈ A' := by
            simp only [A, hyA', ↓reduceIte] at hu; exact hu.1
          have huB' : u ∉ B' := by
            simp only [B, hyB', ↓reduceIte, Finset.mem_insert, not_or] at hu; exact hu.2.2
          have huy : u ≠ y := fun h => hyA' (h ▸ huA')
          exact hsep'.2 u (Finset.mem_sdiff.mpr ⟨huA', huB'⟩) y (Finset.mem_sdiff.mpr ⟨hyB', hyA'⟩)
            ⟨huy, Finset.mem_erase.mpr ⟨hux, huV⟩, hyV', Or.inr (Or.inr ⟨rfl, hadj⟩)⟩
        · have huA' : u ∈ A' := by
            simp only [A] at hu; split_ifs at hu with hyA
            · exact (Finset.mem_insert.mp hu.1).resolve_left hux
            · exact hu.1
          have huB' : u ∉ B' := by
            simp only [B] at hu; split_ifs at hu with hyB
            · exact fun h => hu.2 (Finset.mem_insert_of_mem h)
            · exact hu.2
          have hvB' : v ∈ B' := by
            simp only [B] at hv; split_ifs at hv with hyB
            · exact (Finset.mem_insert.mp hv.1).resolve_left hvx
            · exact hv.1
          have hvA' : v ∉ A' := by
            simp only [A] at hv; split_ifs at hv with hyA
            · exact fun h => hv.2 (Finset.mem_insert_of_mem h)
            · exact hv.2
          exact hsep'.2 u (Finset.mem_sdiff.mpr ⟨huA', huB'⟩) v (Finset.mem_sdiff.mpr ⟨hvB', hvA'⟩)
            ⟨hadj.ne, Finset.mem_erase.mpr ⟨hux, huV⟩, Finset.mem_erase.mpr ⟨hvx, hvV⟩, Or.inl hadj⟩
  have hXA : X ⊆ A := by
    intro z hz; simp only [A]; split_ifs
    · exact Finset.mem_insert_of_mem (hXA' hz)
    · exact hXA' hz
  have hdisj : Disjoint (S.B j) A := by
    rw [Finset.disjoint_left]
    intro z hzB hzA
    by_cases hzx : z = x
    · subst z
      have hji : j = i₀ := by
        by_contra hne; exact Finset.disjoint_left.mp (S.B_disj j i₀ hne) hzB hx
      subst j
      have hyA' : y ∈ A' := by
        by_contra hny; simp only [A, hny, ↓reduceIte] at hzA; exact hx_notA' hzA
      exact Finset.disjoint_left.mp hdisj' (Finset.mem_erase.mpr ⟨hxy.ne.symm, hy⟩) hyA'
    · have hzA' : z ∈ A' := by
        simp only [A] at hzA; split_ifs at hzA
        · exact (Finset.mem_insert.mp hzA).resolve_left hzx
        · exact hzA
      exact Finset.disjoint_left.mp hdisj' (Finset.mem_erase.mpr ⟨hzx, hzB⟩) hzA'
  have hord_ge : X.card ≤ (A ∩ B).card := by
    by_contra hlt; push Not at hlt
    exact hgood j A B hsep hlt hXA hdisj
  have hinter_eq : A ∩ B = if y ∈ A' ∩ B' then insert x (A' ∩ B') else A' ∩ B' := by
    ext v
    by_cases hvx : v = x
    · subst v
      simp only [Finset.mem_inter, A, B]
      by_cases hyA : y ∈ A' <;> by_cases hyB : y ∈ B' <;> simp [hyA, hyB, hx_notA', hx_notB']
    · simp only [Finset.mem_inter, A, B]
      by_cases hyA : y ∈ A' <;> by_cases hyB : y ∈ B' <;> simp [hyA, hyB, hvx]
  have hy_in : y ∈ A' ∩ B' := by
    by_contra hy_not
    simp only [hinter_eq, hy_not, ↓reduceIte] at hord_ge
    omega
  simp only [hinter_eq, hy_in, ↓reduceIte] at hord_ge
  have hcard_ins : (insert x (A' ∩ B')).card = (A' ∩ B').card + 1 :=
    Finset.card_insert_of_notMem fun h => hx_notA' (Finset.mem_inter.mp h).1
  refine ⟨A, B, hsep, by simp only [hinter_eq, hy_in, ↓reduceIte, hcard_ins]; omega, hXA, ?_, ?_, j, hdisj⟩
  · simp only [hinter_eq, hy_in, ↓reduceIte]; exact Finset.mem_insert_self x _
  · simp only [hinter_eq, hy_in, ↓reduceIte]; exact Finset.mem_insert_of_mem hy_in

/-- Any branch meeting `A` in a separation `(A, B)` that misses some branch `j₀` must meet `A ∩ B`. -/
private lemma branch_meets_sep_of_meets_left {X : Finset ℕ} {h' : ℕ} {S : CliqueState X h'}
    {A B : Finset ℕ} (hsep : S.IsSep A B) {j₀ : Fin h'} (hj₀ : Disjoint (S.B j₀) A)
    (i : Fin h') (hmeet : ¬ Disjoint (S.B i) A) : (S.B i ∩ (A ∩ B)).Nonempty := by
  have hi_ne : i ≠ j₀ := fun h => hmeet (h ▸ hj₀)
  obtain ⟨a, ha, haA⟩ := Finset.not_disjoint_iff.mp hmeet
  obtain ⟨b, hb, c, hc, hadj⟩ := S.clique_adj i j₀ hi_ne
  have hcB_only : c ∈ B \ A := by
    have hcA : c ∉ A := Finset.disjoint_left.mp hj₀ hc
    have hcV : c ∈ A ∪ B := hsep.1.symm ▸ S.B_sub j₀ hc
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hcV).resolve_left hcA, hcA⟩
  have hbB : b ∈ B := by
    by_contra hbB
    have hbA : b ∈ A :=
      (Finset.mem_union.mp (hsep.1.symm ▸ S.B_sub i hb)).resolve_right hbB
    exact hsep.2 b (Finset.mem_sdiff.mpr ⟨hbA, hbB⟩) c hcB_only hadj
  obtain ⟨w⟩ := (S.B_conn i).preconnected ⟨a, ha⟩ ⟨b, hb⟩
  -- Walk inside `S.B i` from `a ∈ A` to `b ∈ B` must hit `A ∩ B`.
  have hwalk : ∀ {u v : ↥(S.B i : Set ℕ)} (p : (S.E.induce (S.B i : Set ℕ)).Walk u v),
      u.1 ∈ A → v.1 ∈ B → ∃ z ∈ S.B i, z ∈ A ∩ B := by
    intro u v p
    induction p with
    | @nil u => intro huA huB; exact ⟨u.1, u.2, Finset.mem_inter.mpr ⟨huA, huB⟩⟩
    | @cons u₁ u₂ _ hadj' _ ih =>
      intro hu₁A hvB
      by_cases hu₁B : u₁.1 ∈ B
      · exact ⟨u₁.1, u₁.2, Finset.mem_inter.mpr ⟨hu₁A, hu₁B⟩⟩
      · have hu₂A : u₂.1 ∈ A := by
          by_contra hu₂A
          have hu₂B : u₂.1 ∈ B :=
            (Finset.mem_union.mp (hsep.1.symm ▸ S.B_sub i u₂.2)).resolve_left hu₂A
          exact hsep.2 u₁.1 (Finset.mem_sdiff.mpr ⟨hu₁A, hu₁B⟩)
            u₂.1 (Finset.mem_sdiff.mpr ⟨hu₂B, hu₂A⟩) hadj'
        exact ih hu₂A hvB
  obtain ⟨z, hzB, hzAB⟩ := hwalk w haA hbB
  exact ⟨z, Finset.mem_inter.mpr ⟨hzB, hzAB⟩⟩

/-- Counting lemma: if `(A, B)` misses some branch `j₀`, at most `|A ∩ B|` branches meet `A`. -/
private lemma card_branches_meeting_left_le {X : Finset ℕ} {h' : ℕ} {S : CliqueState X h'}
    {A B : Finset ℕ} (hsep : S.IsSep A B) {j₀ : Fin h'} (hj₀ : Disjoint (S.B j₀) A) :
    (Finset.univ.filter fun i : Fin h' => ¬ Disjoint (S.B i) A).card ≤ (A ∩ B).card := by
  classical
  let hit := Finset.univ.filter fun i : Fin h' => ¬ Disjoint (S.B i) A
  have hchoose : ∀ i : hit, ∃ z ∈ A ∩ B, z ∈ S.B i.1 := by
    intro ⟨i, hi⟩
    obtain ⟨z, hz⟩ := branch_meets_sep_of_meets_left hsep hj₀ i (Finset.mem_filter.mp hi).2
    exact ⟨z, (Finset.mem_inter.mp hz).2, (Finset.mem_inter.mp hz).1⟩
  choose f hfAB hfB using hchoose
  have hinj : Function.Injective fun i : hit => (⟨f i, hfAB i⟩ : ↥(A ∩ B)) := by
    intro i₁ i₂ h
    by_contra hne
    have hval : f i₁ = f i₂ := congrArg Subtype.val h
    exact Finset.disjoint_left.mp (S.B_disj i₁.1 i₂.1 fun heq => hne (Subtype.ext heq))
      (hfB i₁) (hval ▸ hfB i₂)
  have hle := Fintype.card_le_of_injective _ hinj
  simpa using hle

/-- Sharper counting lemma when `{x, y} ⊆ (A ∩ B) ∩ S.B i₀` with `x ≠ y`: at most `|A ∩ B| - 1`
branches meet `A` (since branch `i₀` consumes two vertices of `A ∩ B`). -/
private lemma card_branches_meeting_left_lt {X : Finset ℕ} {h' : ℕ} {S : CliqueState X h'}
    {A B : Finset ℕ} (hsep : S.IsSep A B) {j₀ : Fin h'} (hj₀ : Disjoint (S.B j₀) A)
    {i₀ : Fin h'} {x y : ℕ} (hx : x ∈ S.B i₀) (hy : y ∈ S.B i₀) (hne : x ≠ y)
    (hxAB : x ∈ A ∩ B) (hyAB : y ∈ A ∩ B) :
    (Finset.univ.filter fun i : Fin h' => ¬ Disjoint (S.B i) A).card < (A ∩ B).card := by
  classical
  let hit := Finset.univ.filter fun i : Fin h' => ¬ Disjoint (S.B i) A
  have hchoose : ∀ i : hit, ∃ z ∈ (A ∩ B).erase y, z ∈ S.B i.1 := by
    intro ⟨i, hi⟩
    by_cases hii : i = i₀
    · subst hii
      exact ⟨x, Finset.mem_erase.mpr ⟨hne, hxAB⟩, hx⟩
    · obtain ⟨z, hz⟩ := branch_meets_sep_of_meets_left hsep hj₀ i (Finset.mem_filter.mp hi).2
      have hzy : z ≠ y := fun h =>
        Finset.disjoint_left.mp (S.B_disj i i₀ hii) (Finset.mem_inter.mp hz).1 (h ▸ hy)
      exact ⟨z, Finset.mem_erase.mpr ⟨hzy, (Finset.mem_inter.mp hz).2⟩, (Finset.mem_inter.mp hz).1⟩
  choose f hfAB hfB using hchoose
  have hinj : Function.Injective fun i : hit => (⟨f i, hfAB i⟩ : ↥((A ∩ B).erase y)) := by
    intro i₁ i₂ h
    by_contra hne'
    have hval : f i₁ = f i₂ := congrArg Subtype.val h
    exact Finset.disjoint_left.mp (S.B_disj i₁.1 i₂.1 fun heq => hne' (Subtype.ext heq))
      (hfB i₁) (hval ▸ hfB i₂)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_coe, Finset.card_erase_of_mem hyAB] at hle
  have hpos : 0 < (A ∩ B).card := Finset.card_pos.mpr ⟨y, hyAB⟩
  change hit.card < (A ∩ B).card
  omega

/-- **Core of `[KPS, Lemma 8.1]` (Claims 8.2–8.3):** in a contraction-minimal `Good` state with
`h' ≥ 2|X| + δ`, there exists a subset `W : Finset (Fin h')` of size `|X| + δ` such that every
branch `i ∈ W` is a singleton (`(S.B i).card = 1`). -/
private lemma minimal_good_exists_singleton_clique {X : Finset ℕ} {h' δ : ℕ}
    (hh' : 2 * X.card + δ ≤ h') {S : CliqueState X h'}
    (hgood : S.Good)
    (hmin : ∀ (i₀ : Fin h') {x y : ℕ} (hx : x ∈ S.B i₀) (hy : y ∈ S.B i₀) (hxy : S.E.Adj x y),
      ¬ (S.contractEdge i₀ hx hy hxy).Good) :
    ∃ W : Finset (Fin h'), W.card = X.card + δ ∧ ∀ i ∈ W, (S.B i).card = 1 := by
  classical
  -- Helper: any non-singleton connected branch contains an internal edge.
  have hex_edge : ∀ i : Fin h', 1 < (S.B i).card →
      ∃ x ∈ S.B i, ∃ y ∈ S.B i, S.E.Adj x y := by
    intro i hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨w⟩ := (S.B_conn i).preconnected ⟨a, ha⟩ ⟨b, hb⟩
    cases w with
    | nil => exact absurd rfl hab
    | @cons _ c _ hac _ => exact ⟨a, ha, c.1, c.2, hac⟩
  -- Check whether any separation of order `|X|` puts `X ⊆ A` and misses some branch.
  by_cases hexSep : ∃ A B : Finset ℕ, S.IsSep A B ∧ (A ∩ B).card = X.card ∧ X ⊆ A ∧
      ∃ j : Fin h', Disjoint (S.B j) A
  · -- Choose `(A₁, B₁)` maximizing `A₁.card`.
    let goodSeps : Finset (Finset ℕ × Finset ℕ) :=
      (S.V.powerset ×ˢ S.V.powerset).filter fun p =>
        S.IsSep p.1 p.2 ∧ (p.1 ∩ p.2).card = X.card ∧ X ⊆ p.1 ∧ ∃ j : Fin h', Disjoint (S.B j) p.1
    have hne_seps : goodSeps.Nonempty := by
      rcases hexSep with ⟨A, B, hsep, hord, hXA, hj⟩
      refine ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hsep, hord, hXA, hj⟩⟩
      · exact Finset.mem_powerset.mpr (hsep.1 ▸ Finset.subset_union_left)
      · exact Finset.mem_powerset.mpr (hsep.1 ▸ Finset.subset_union_right)
    obtain ⟨⟨A₁, B₁⟩, hmem₁, hmax₁⟩ := goodSeps.exists_max_image (fun p => p.1.card) hne_seps
    rcases (Finset.mem_filter.mp hmem₁).2 with ⟨hsep₁, hord₁, hXA₁, j₀, hj₀⟩
    let W₀ : Finset (Fin h') := Finset.univ.filter fun i : Fin h' => Disjoint (S.B i) A₁
    have hhit₁ : (Finset.univ.filter fun i : Fin h' => ¬ Disjoint (S.B i) A₁).card ≤ X.card := by
      have h1 := card_branches_meeting_left_le hsep₁ hj₀; rw [hord₁] at h1; exact h1
    have hW₀_card : X.card + δ ≤ W₀.card := by
      let H₁ := Finset.univ.filter fun i : Fin h' => ¬ Disjoint (S.B i) A₁
      have hdisj_WH : Disjoint W₀ H₁ := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion_WH : W₀ ∪ H₁ = Finset.univ := by
        ext i; simp only [W₀, H₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact em _
      have hsum : W₀.card + H₁.card = h' := by
        rw [← Finset.card_union_of_disjoint hdisj_WH, hunion_WH, Finset.card_univ, Fintype.card_fin]
      change X.card + δ ≤ W₀.card
      have : H₁.card ≤ X.card := hhit₁
      omega
    -- Claim 8.2/8.3: every branch `i ∈ W₀` has size 1.
    have hsing : ∀ i ∈ W₀, (S.B i).card = 1 := by
      intro i hi
      have hne_i : (S.B i).Nonempty := by rcases (S.B_conn i).nonempty with ⟨⟨v, hv⟩⟩; exact ⟨v, hv⟩
      have hge1 : 1 ≤ (S.B i).card := Finset.card_pos.mpr hne_i
      by_contra hne1
      have hgt1 : 1 < (S.B i).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := hex_edge i hgt1
      obtain ⟨A₂, B₂, hsep₂, hord₂, hXA₂, hxAB₂, hyAB₂, j₂, hj₂⟩ :=
        uncontract_bad_sep hgood i hx hy hxy (hmin i hx hy hxy)
      -- Uncross `(A₁, B₁)` and `(A₂, B₂)`.
      have hsep_u : S.IsSep (A₁ ∪ A₂) (B₁ ∩ B₂) := hsep₁.union_inter hsep₂
      have hsep_i : S.IsSep (A₁ ∩ A₂) (B₁ ∪ B₂) := hsep₁.inter_union hsep₂
      have hhit₂ : (Finset.univ.filter fun r : Fin h' => ¬ Disjoint (S.B r) A₂).card < X.card := by
        have h2 := card_branches_meeting_left_lt hsep₂ hj₂ hx hy hxy.ne hxAB₂ hyAB₂; omega
      -- Some branch `r` misses `A₁ ∪ A₂`.
      have hr_ex : ∃ r : Fin h', Disjoint (S.B r) (A₁ ∪ A₂) := by
        let H₁ := Finset.univ.filter fun r : Fin h' => ¬ Disjoint (S.B r) A₁
        let H₂ := Finset.univ.filter fun r : Fin h' => ¬ Disjoint (S.B r) A₂
        have h1le : H₁.card ≤ X.card := hhit₁
        have h2lt : H₂.card < X.card := hhit₂
        have hlt_u : (H₁ ∪ H₂).card < h' := by
          have := Finset.card_union_le H₁ H₂; omega
        have hne_c : (Finset.univ \ (H₁ ∪ H₂)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hem
          have hsub : (Finset.univ : Finset (Fin h')) ⊆ H₁ ∪ H₂ := Finset.sdiff_eq_empty_iff_subset.mp hem
          have := Finset.card_le_card hsub; simp at this; omega
        obtain ⟨r, hr⟩ := hne_c
        rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hr
        have h1 : Disjoint (S.B r) A₁ := by
          by_contra h; exact hr.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
        have h2 : Disjoint (S.B r) A₂ := by
          by_contra h; exact hr.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
        exact ⟨r, Finset.disjoint_union_right.mpr ⟨h1, h2⟩⟩
      obtain ⟨r, hr⟩ := hr_ex
      have hXA_u : X ⊆ A₁ ∪ A₂ := hXA₁.trans Finset.subset_union_left
      have hord_u_ge : X.card ≤ ((A₁ ∪ A₂) ∩ (B₁ ∩ B₂)).card := by
        by_contra hlt; push Not at hlt
        exact hgood r (A₁ ∪ A₂) (B₁ ∩ B₂) hsep_u hlt hXA_u hr
      have hA_gt : A₁.card < (A₁ ∪ A₂).card := by
        have hx_notA₁ : x ∉ A₁ :=
          Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2 hx
        have hx_inA₂ : x ∈ A₂ := (Finset.mem_inter.mp hxAB₂).1
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_union_left, fun heq => hx_notA₁ (heq ▸ Finset.mem_union_right _ hx_inA₂)⟩)
      have hord_u_gt : X.card < ((A₁ ∪ A₂) ∩ (B₁ ∩ B₂)).card := by
        by_contra hle; push Not at hle
        have heq_ord : ((A₁ ∪ A₂) ∩ (B₁ ∩ B₂)).card = X.card := le_antisymm hle hord_u_ge
        have hmem_u : (A₁ ∪ A₂, B₁ ∩ B₂) ∈ goodSeps := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hsep_u, heq_ord, hXA_u, r, hr⟩
          · exact Finset.mem_powerset.mpr (hsep_u.1 ▸ Finset.subset_union_left)
          · exact Finset.mem_powerset.mpr (hsep_u.1 ▸ Finset.subset_union_right)
        have hle_max := hmax₁ (A₁ ∪ A₂, B₁ ∩ B₂) hmem_u
        dsimp only at hle_max
        omega
      -- Submodularity forces `(A₁ ∩ A₂, B₁ ∪ B₂)` to have order `< |X|`, contradicting `Good`.
      have hsubm := finset_sep_submodular A₁ B₁ A₂ B₂
      rw [hord₁, hord₂] at hsubm
      have hord_i_lt : ((A₁ ∩ A₂) ∩ (B₁ ∪ B₂)).card < X.card := by omega
      have hXA_i : X ⊆ A₁ ∩ A₂ := Finset.subset_inter hXA₁ hXA₂
      have hj₀_i : Disjoint (S.B j₀) (A₁ ∩ A₂) := hj₀.mono_right Finset.inter_subset_left
      exact hgood j₀ (A₁ ∩ A₂) (B₁ ∪ B₂) hsep_i hord_i_lt hXA_i hj₀_i
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hW₀_card
    exact ⟨W, hWcard, fun i hi => hsing i (hWsub hi)⟩
  · -- No order-`|X|` separation misses any branch → every branch is already a singleton!
    have hsing : ∀ i : Fin h', (S.B i).card = 1 := by
      intro i
      have hne_i : (S.B i).Nonempty := by rcases (S.B_conn i).nonempty with ⟨⟨v, hv⟩⟩; exact ⟨v, hv⟩
      have hge1 : 1 ≤ (S.B i).card := Finset.card_pos.mpr hne_i
      by_contra hne1
      obtain ⟨x, hx, y, hy, hxy⟩ := hex_edge i (by omega)
      obtain ⟨A₂, B₂, hsep₂, hord₂, hXA₂, _, _, j₂, hj₂⟩ :=
        uncontract_bad_sep hgood i hx hy hxy (hmin i hx hy hxy)
      exact hexSep ⟨A₂, B₂, hsep₂, hord₂, hXA₂, j₂, hj₂⟩
    have hle : X.card + δ ≤ (Finset.univ : Finset (Fin h')).card := by simp; omega
    obtain ⟨W, _, hWcard⟩ := Finset.exists_subset_card_eq hle
    exact ⟨W, hWcard, fun i _ => hsing i⟩

/-- Convert a `CliqueState` into a `MinorDecomp.Graph` on `range (maxV + 1)` with exact same
adjacencies on `S.V` (to invoke `Graph.exists_disjointPathsIn_of_separatorIn`). -/
private noncomputable def CliqueState.toGraph {X : Finset ℕ} {h' : ℕ} (S : CliqueState X h') :
    Graph := by
  classical
  let N := S.V.sup id + 1
  let es := (S.V ×ˢ S.V).toList.filterMap fun p => if S.E.Adj p.1 p.2 then some p else none
  exact ⟨N, es⟩

private lemma CliqueState.toGraph_adj_iff {X : Finset ℕ} {h' : ℕ} (S : CliqueState X h')
    {u v : ℕ} : S.toGraph.adj.Adj u v ↔ S.E.Adj u v := by
  classical
  simp only [CliqueState.toGraph, Graph.adj, List.mem_filterMap, Finset.mem_toList,
    Finset.mem_product, Option.ite_none_right_eq_some, Option.some.injEq, Joins]
  constructor
  · rintro ⟨_, e, ⟨⟨a, b⟩, ⟨_, _⟩, hab, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hab
    · exact S.E.adj_symm hab
  · intro huv
    have ⟨huV, hvV⟩ := S.E_sub u v huv
    exact ⟨huv.ne, (u, v), ⟨⟨u, v⟩, ⟨huV, hvV⟩, huv, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- By Menger's theorem, in a `Good` state `S` where every `i ∈ W` (`|W| = |X| + δ`) is a
singleton, there exist `|X|` pairwise vertex-disjoint paths in `S.E` (within `S.V`) from `X` to
`⋃_{i ∈ W} S.B i`. -/
private lemma good_singleton_disjoint_paths {X : Finset ℕ} {h' δ : ℕ} {S : CliqueState X h'}
    (hgood : S.Good) {W : Finset (Fin h')} (hWcard : W.card = X.card + δ)
    (hsing : ∀ i ∈ W, (S.B i).card = 1) :
    let Z : Finset ℕ := W.biUnion S.B
    ∃ P : Fin X.card → S.toGraph.XYPath X Z,
      (∀ r, ∀ w ∈ (P r).walk.support, w ∈ S.V) ∧
      ∀ r₁ r₂, r₁ ≠ r₂ → ∀ v, v ∈ (P r₁).walk.support → v ∉ (P r₂).walk.support := by
  classical
  intro Z
  have hZcard : Z.card = X.card + δ := by
    rw [Finset.card_biUnion (fun i _ j _ hij => S.B_disj i j hij)]
    have hsum : ∑ i ∈ W, (S.B i).card = ∑ _i ∈ W, 1 := Finset.sum_congr rfl fun i hi => hsing i hi
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, hWcard]
  have hsep_ge : ∀ T : Finset ℕ, S.toGraph.IsSeparatorIn S.V X Z T → X.card ≤ T.card := by
    intro T hT
    by_contra hlt; push Not at hlt
    -- Build separation `(A, B)` of `S` with `A ∩ B = T`, `X ⊆ A`, `Z \ T ⊆ B \ A`.
    let G0 := S.E.induce ((S.V \ T : Finset ℕ) : Set ℕ)
    let A_rem : Finset ℕ := (S.V \ T).filter fun v =>
      ∃ hv : v ∈ S.V \ T, ∃ x ∈ X \ T, ∃ hx : x ∈ S.V \ T, G0.Reachable ⟨x, hx⟩ ⟨v, hv⟩
    let A : Finset ℕ := T ∪ A_rem
    let B : Finset ℕ := (S.V \ A) ∪ T
    have hTV : T ⊆ S.V := hT.1
    have hAV : A ⊆ S.V := Finset.union_subset hTV (Finset.filter_subset _ _ |>.trans Finset.sdiff_subset)
    have hsep : S.IsSep A B := by
      refine ⟨?_, ?_⟩
      · ext v; simp only [B, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hvA | ⟨hvV, _⟩ | hvT); exacts [hAV hvA, hvV, hTV hvT]
        · intro hvV; by_cases hvA : v ∈ A; exacts [Or.inl hvA, Or.inr (Or.inl ⟨hvV, hvA⟩)]
      · intro u hu v hv hadj
        have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
        have huNotT : u ∉ T := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ h)
        have huRem : u ∈ A_rem := (Finset.mem_union.mp huA).resolve_left huNotT
        obtain ⟨huST, x, hxXT, hxST, hreach⟩ := (Finset.mem_filter.mp huRem).2
        have hvNotA : v ∉ A := (Finset.mem_sdiff.mp hv).2
        have hvNotT : v ∉ T := fun h => hvNotA (Finset.mem_union_left _ h)
        have hvV : v ∈ S.V := (S.E_sub u v hadj).2
        have hvST : v ∈ S.V \ T := Finset.mem_sdiff.mpr ⟨hvV, hvNotT⟩
        have hadj0 : G0.Adj ⟨u, huST⟩ ⟨v, hvST⟩ := hadj
        have hvRem : v ∈ A_rem := Finset.mem_filter.mpr ⟨hvST, hvST, x, hxXT, hxST, hreach.trans hadj0.reachable⟩
        exact hvNotA (Finset.mem_union_right _ hvRem)
    have hAB_eq : A ∩ B = T := by
      ext v; simp only [B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hvA, ⟨_, hnotA⟩ | hvT⟩; exacts [absurd hvA hnotA, hvT]
      · intro hvT; exact ⟨Finset.mem_union_left _ hvT, Or.inr hvT⟩
    have hXA : X ⊆ A := by
      intro x hx
      by_cases hxT : x ∈ T
      · exact Finset.mem_union_left _ hxT
      · have hxST : x ∈ S.V \ T := Finset.mem_sdiff.mpr ⟨S.X_sub hx, hxT⟩
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hxST, hxST, x, Finset.mem_sdiff.mpr ⟨hx, hxT⟩, hxST, SimpleGraph.Reachable.refl _⟩)
    -- Every vertex of `Z \ T` lies outside `A` (else a path from `X` to `Z` avoids `T`).
    have hZ_miss : ∀ z ∈ Z, z ∉ T → z ∉ A := by
      intro z hzZ hzT hzA
      have hzRem : z ∈ A_rem := (Finset.mem_union.mp hzA).resolve_left hzT
      obtain ⟨hzST, x, hxXT, hxST, ⟨w⟩⟩ := (Finset.mem_filter.mp hzRem).2
      let hom : G0 →g S.toGraph.adj := ⟨Subtype.val, fun hadj => S.toGraph_adj_iff.mpr hadj⟩
      let w' : S.toGraph.adj.Walk x z := w.map hom
      have hwV : ∀ u ∈ w'.support, u ∈ S.V := by
        intro u hu
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hu
        rcases hu with ⟨a, _, rfl⟩
        exact (Finset.mem_sdiff.mp a.2).1
      have hwNotT : ∀ u ∈ w'.support, u ∉ T := by
        intro u hu
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hu
        rcases hu with ⟨a, _, rfl⟩
        exact (Finset.mem_sdiff.mp a.2).2
      have hsepW := (Graph.isSeparatorIn_iff_walk.mp hT).2 x (Finset.mem_sdiff.mp hxXT).1 z hzZ w' hwV
      rcases hsepW with ⟨u, huSupp, huT⟩
      exact hwNotT u huSupp huT
    -- Since `|T| < |X| ≤ |W|`, some branch `i ∈ W` misses `T`, hence misses `A`.
    have hex_i : ∃ i ∈ W, Disjoint (S.B i) T := by
      by_contra hall; push Not at hall
      have hchoose : ∀ i : W, ∃ z ∈ T, z ∈ S.B i.1 := fun ⟨i, hi⟩ => by
        obtain ⟨z, hzB, hzT⟩ := Finset.not_disjoint_iff.mp (hall i hi)
        exact ⟨z, hzT, hzB⟩
      choose g hgT hgB using hchoose
      have hinj : Function.Injective fun i : W => (⟨g i, hgT i⟩ : ↥T) := by
        intro i₁ i₂ h
        by_contra hne
        have hval : g i₁ = g i₂ := congrArg Subtype.val h
        exact Finset.disjoint_left.mp (S.B_disj i₁.1 i₂.1 fun heq => hne (Subtype.ext heq))
          (hgB i₁) (hval ▸ hgB i₂)
      have := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe] at this; omega
    obtain ⟨i, hiW, hdisjT⟩ := hex_i
    have hdisjA : Disjoint (S.B i) A := by
      rw [Finset.disjoint_left]
      intro z hzB
      exact hZ_miss z (Finset.mem_biUnion.mpr ⟨i, hiW, hzB⟩) (Finset.disjoint_left.mp hdisjT hzB)
    exact hgood i A B hsep (by rw [hAB_eq]; exact hlt) hXA hdisjA
  exact Graph.exists_disjointPathsIn_of_separatorIn hsep_ge

/-- Lift a family of `k` vertex-disjoint simple paths across a single edge contraction `x → y`
(inside a branch `i₀` disjoint from `X` and `Z`). -/
private lemma lift_disjoint_paths_contractEdge {X : Finset ℕ} {h' : ℕ} (S : CliqueState X h')
    (i₀ : Fin h') {x y : ℕ} (hx : x ∈ S.B i₀) (hy : y ∈ S.B i₀) (hxy : S.E.Adj x y)
    {Z : Finset ℕ} (hxZ : x ∉ Z) (hyZ : y ∉ Z) {k : ℕ}
    (P : Fin k → (S.contractEdge i₀ hx hy hxy).toGraph.XYPath X Z)
    (hPV : ∀ r, ∀ w ∈ (P r).walk.support, w ∈ (S.contractEdge i₀ hx hy hxy).V)
    (hPdisj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ v, v ∈ (P r₁).walk.support → v ∉ (P r₂).walk.support) :
    ∃ Q : Fin k → S.toGraph.XYPath X Z,
      (∀ r, (Q r).finish = (P r).finish) ∧
      (∀ r, ∀ z ∈ (Q r).walk.support, z ∈ (P r).walk.support ∨ z = x) ∧
      (∀ r, ∀ w ∈ (Q r).walk.support, w ∈ S.V) ∧
      ∀ r₁ r₂, r₁ ≠ r₂ → ∀ v, v ∈ (Q r₁).walk.support → v ∉ (Q r₂).walk.support := by
  classical
  let S' := S.contractEdge i₀ hx hy hxy
  have hxX : x ∉ X := fun h => Finset.disjoint_left.mp (S.B_disj_X i₀) hx h
  have hyX : y ∉ X := fun h => Finset.disjoint_left.mp (S.B_disj_X i₀) hy h
  -- Lift a single simple path in `S'` whose endpoints are `≠ x, y` into a simple path in `S`
  -- using only vertices from `w.support ∪ {x}`.
  have hlift_one : ∀ {u v : ℕ} (w : S'.toGraph.adj.Walk u v),
      w.IsPath → u ≠ y → v ≠ y → (∀ z ∈ w.support, z ∈ S'.V) →
      ∃ w' : S.toGraph.adj.Walk u v, w'.IsPath ∧
        (∀ z ∈ w'.support, z ∈ w.support ∨ z = x) ∧
        (x ∈ w'.support → y ∈ w.support) := by
    intro u v w hp huy hvy hwV
    -- First lift to any walk in `S.toGraph` whose support is contained in `w.support ∪ {x}` and
    -- only uses `x` if `y ∈ w.support`, then take `.toPath`.
    have hwalk : ∀ {a b : ℕ} (p : S'.toGraph.adj.Walk a b),
        (∀ z ∈ p.support, z ∈ S'.V) →
        ∃ q : S.toGraph.adj.Walk a b,
          (∀ z ∈ q.support, z ∈ p.support ∨ z = x) ∧
          (x ∈ q.support → y ∈ p.support) := by
      intro a b p
      induction p with
      | nil =>
        intro _; exact ⟨.nil, fun z hz => Or.inl hz, fun h => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h
          subst h; exfalso; exact (Finset.mem_erase.mp (‹∀ z ∈ _, _› x (by simp))).1 rfl⟩
      | @cons a₁ a₂ b₁ hadj rest ih =>
        intro hpV
        have hrestV : ∀ z ∈ rest.support, z ∈ S'.V := fun z hz => hpV z (List.mem_cons_of_mem _ hz)
        obtain ⟨q', hq'sub, hq'x⟩ := ih hrestV
        have hadj' := S'.toGraph_adj_iff.mp hadj
        rcases hadj'.2.2.2 with hdir | ⟨rfl, hxa₂⟩ | ⟨rfl, ha₁x⟩
        · refine ⟨SimpleGraph.Walk.cons (S.toGraph_adj_iff.mpr hdir) q', ?_, ?_⟩
          · intro z hz
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact Or.inl (SimpleGraph.Walk.start_mem_support _)
            · rcases hq'sub z hz with hz' | rfl
              · exact Or.inl (List.mem_cons_of_mem _ hz')
              · exact Or.inr rfl
          · intro hx_in
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx_in
            rcases hx_in with rfl | hx_in
            · exact absurd rfl (Finset.mem_erase.mp (hpV x (SimpleGraph.Walk.start_mem_support _))).1
            · exact List.mem_cons_of_mem _ (hq'x hx_in)
        · -- Step `y → a₂` via `y → x → a₂`.
          refine ⟨SimpleGraph.Walk.cons (S.toGraph_adj_iff.mpr (S.E.adj_symm hxy))
              (SimpleGraph.Walk.cons (S.toGraph_adj_iff.mpr hxa₂) q'), ?_, ?_⟩
          · intro z hz
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | rfl | hz
            · exact Or.inl (SimpleGraph.Walk.start_mem_support _)
            · exact Or.inr rfl
            · rcases hq'sub z hz with hz' | rfl
              · exact Or.inl (List.mem_cons_of_mem _ hz')
              · exact Or.inr rfl
          · intro _; exact SimpleGraph.Walk.start_mem_support _
        · -- Step `a₁ → y` via `a₁ → x → y`.
          refine ⟨SimpleGraph.Walk.cons (S.toGraph_adj_iff.mpr ha₁x)
              (SimpleGraph.Walk.cons (S.toGraph_adj_iff.mpr hxy) q'), ?_, ?_⟩
          · intro z hz
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | rfl | hz
            · exact Or.inl (SimpleGraph.Walk.start_mem_support _)
            · exact Or.inr rfl
            · rcases hq'sub z hz with hz' | rfl
              · exact Or.inl (List.mem_cons_of_mem _ hz')
              · exact Or.inr rfl
          · intro _; exact List.mem_cons_of_mem _ rest.start_mem_support
    obtain ⟨q, hqsub, hqx⟩ := hwalk w hwV
    exact ⟨q.toPath.1, q.toPath.2,
      fun z hz => hqsub z (q.support_toPath_subset_support hz),
      fun hx_in => hqx (q.support_toPath_subset_support hx_in)⟩
  have hbuild : ∀ r : Fin k, ∃ q : S.toGraph.XYPath X Z,
      q.finish = (P r).finish ∧
      (∀ z ∈ q.walk.support, z ∈ (P r).walk.support ∨ z = x) ∧
      (x ∈ q.walk.support → y ∈ (P r).walk.support) := by
    intro r
    have hsu : (P r).start ≠ y := fun h => hyX (h ▸ (P r).start_mem)
    have hfv : (P r).finish ≠ y := fun h => hyZ (h ▸ (P r).finish_mem)
    obtain ⟨w', hw'p, hw'sub, hw'x⟩ := hlift_one (P r).walk (P r).isPath hsu hfv (hPV r)
    exact ⟨⟨(P r).start, (P r).finish, (P r).start_mem, (P r).finish_mem, w', hw'p⟩, rfl, hw'sub, hw'x⟩
  choose Q hQfin hQsub hQx using hbuild
  refine ⟨Q, hQfin, hQsub, ?_, ?_⟩
  · intro r z hz
    rcases hQsub r z hz with hz' | rfl
    · exact Finset.mem_of_mem_erase (hPV r z hz')
    · exact S.B_sub i₀ hx
  · intro r₁ r₂ hne z hz₁ hz₂
    rcases hQsub r₁ z hz₁ with h1 | hzx
    · rcases hQsub r₂ z hz₂ with h2 | hzx
      · exact hPdisj r₁ r₂ hne z h1 h2
      · subst z; exact (Finset.mem_erase.mp (hPV r₁ x h1)).1 rfl
    · subst z
      rcases hQsub r₂ x hz₂ with h2 | _
      · exact (Finset.mem_erase.mp (hPV r₂ x h2)).1 rfl
      · exact hPdisj r₁ r₂ hne y (hQx r₁ hz₁) (hQx r₂ hz₂)

/-- Induction on `S.V.card`: any `Good` state with `h' ≥ 2|X| + δ` admits a subset `W` of size
`|X| + δ` such that in `S` there exist `|X|` pairwise vertex-disjoint paths from `X` to
`⋃_{i ∈ W} S.B i` whose endpoints lie in distinct branches `i ∈ W` (equivalently, each branch
`i ∈ W` is hit by at most one path, and only at its final vertex). -/
private lemma good_state_exists_witnessing_clique {X : Finset ℕ} {h' δ : ℕ}
    (hh' : 2 * X.card + δ ≤ h') :
    ∀ (n : ℕ) (S : CliqueState X h'), S.V.card ≤ n → S.Good →
      ∃ (W : Finset (Fin h')), W.card = X.card + δ ∧
        ∃ (P : Fin X.card → S.toGraph.XYPath X (W.biUnion S.B)),
          (∀ r, ∀ w ∈ (P r).walk.support, w ∈ S.V) ∧
          (∀ r₁ r₂, r₁ ≠ r₂ → ∀ v, v ∈ (P r₁).walk.support → v ∉ (P r₂).walk.support) ∧
          (∀ r₁ r₂, r₁ ≠ r₂ → ∀ i ∈ W, (P r₁).finish ∈ S.B i → (P r₂).finish ∉ S.B i) ∧
          (∀ r, ∀ w ∈ (P r).walk.support, w ≠ (P r).finish → w ∉ W.biUnion S.B) := by
  intro n
  induction n with
  | zero =>
    intro S hcard hgood
    have hV0 : S.V = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hX_eq : X = ∅ := Finset.subset_empty.mp (hV0 ▸ S.X_sub)
    have hX0 : X.card = 0 := by rw [hX_eq]; rfl
    have hδ0 : δ = 0 := by
      by_contra hpos
      have hh0 : 0 < h' := by omega
      rcases (S.B_conn ⟨0, hh0⟩).nonempty with ⟨⟨v, hv⟩⟩
      have : v ∈ (∅ : Finset ℕ) := hV0 ▸ S.B_sub ⟨0, hh0⟩ hv
      exact Finset.notMem_empty _ this
    refine ⟨∅, by simp [hX0, hδ0], fun r => Fin.elim0 (hX0 ▸ r),
      fun r => Fin.elim0 (hX0 ▸ r), fun r => Fin.elim0 (hX0 ▸ r),
      fun r => Fin.elim0 (hX0 ▸ r), fun r => Fin.elim0 (hX0 ▸ r)⟩
  | succ n ih =>
    intro S hcard hgood
    classical
    by_cases hcan : ∃ (i₀ : Fin h') (x y : ℕ) (hx : x ∈ S.B i₀) (hy : y ∈ S.B i₀)
        (hxy : S.E.Adj x y), (S.contractEdge i₀ hx hy hxy).Good
    · rcases hcan with ⟨i₀, x, y, hx, hy, hxy, hgood'⟩
      let S' := S.contractEdge i₀ hx hy hxy
      have hcard' : S'.V.card ≤ n := by
        have h1 : S'.V.card = S.V.card - 1 := Finset.card_erase_of_mem (S.B_sub i₀ hx)
        have hpos : 0 < S.V.card := Finset.card_pos.mpr ⟨x, S.B_sub i₀ hx⟩
        omega
      obtain ⟨W, hWcard, P', hP'V, hP'disj, hP'dist, hP'int⟩ := ih S' hcard' hgood'
      -- Case split on whether `i₀ ∈ W`.
      by_cases hi₀ : i₀ ∈ W
      · -- `i₀ ∈ W`: `x, y ∈ S.B i₀`. Every path in `S'` meets `W.biUnion S'.B` ONLY at its
        -- finish, and at most one path ends in `S'.B i₀`. In particular, only paths ending at `y`
        -- (at most one!) can touch `y`, and if `y` is reached via `x`, stop at `x ∈ S.B i₀`!
        have hlift_W : ∀ r : Fin X.card, ∃ q : S.toGraph.XYPath X (W.biUnion S.B),
            q.start = (P' r).start ∧
            (∀ i ∈ W, (P' r).finish ∈ S'.B i → q.finish ∈ S.B i) ∧
            (∀ z ∈ q.walk.support, z ∈ (P' r).walk.support ∨ z = x) ∧
            (x ∈ q.walk.support → y ∈ (P' r).walk.support) ∧
            (∀ z ∈ q.walk.support, z ≠ q.finish → z ∉ W.biUnion S.B) := by
          intro r
          -- Every non-final vertex of `P' r` is outside `W.biUnion S'.B`, hence `≠ y` and `≠ x`.
          -- Walk step by step: all edges BEFORE the final step are already edges of `S.E`,
          -- and the final step into `y` either uses `S.E.Adj a y` or `S.E.Adj a x`!
          have hlift_walk : ∀ {a b : ℕ} (w : S'.toGraph.adj.Walk a b),
              w.IsPath → b ∈ W.biUnion S'.B →
              (∀ z ∈ w.support, z ∈ S'.V) →
              (∀ z ∈ w.support, z ≠ b → z ∉ W.biUnion S'.B) →
              ∃ (b' : ℕ) (w' : S.toGraph.adj.Walk a b'),
                w'.IsPath ∧
                (b' = b ∨ (b = y ∧ b' = x)) ∧
                (∀ z ∈ w'.support, z ∈ w.support ∨ z = x) ∧
                (x ∈ w'.support → b = y) ∧
                (∀ z ∈ w'.support, z ≠ b' → z ∉ W.biUnion S.B) := by
            intro a b w
            induction w with
            | @nil a =>
              intro _ hb _ _
              refine ⟨a, .nil, .nil, Or.inl rfl, fun z hz => Or.inl hz, ?_, ?_⟩
              · intro hx_in
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx_in
                subst hx_in
                exact absurd rfl (Finset.mem_erase.mp (‹∀ z ∈ _, _› x (by simp))).1
              · intro z hz hne
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                exact absurd hz hne
            | @cons a₁ a₂ b₁ hadj rest ihw =>
              intro hp hb hwV hint
              have ha₁_ne_b : a₁ ≠ b₁ := fun h => by
                have hnd := hp.support_nodup
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 (h ▸ rest.end_mem_support)
              have ha₁_notZ' : a₁ ∉ W.biUnion S'.B :=
                hint a₁ (SimpleGraph.Walk.start_mem_support _) ha₁_ne_b
              have ha₁_ney : a₁ ≠ y := fun h => ha₁_notZ'
                (by rw [h]; exact Finset.mem_biUnion.mpr ⟨i₀, hi₀, Finset.mem_erase.mpr ⟨hxy.ne.symm, hy⟩⟩)
              have ha₁_nex : a₁ ≠ x :=
                (Finset.mem_erase.mp (hwV a₁ (SimpleGraph.Walk.start_mem_support _))).1
              have ha₁_notZ : a₁ ∉ W.biUnion S.B := by
                intro hmem
                rcases Finset.mem_biUnion.mp hmem with ⟨i, hiW, ha₁B⟩
                exact ha₁_notZ' (Finset.mem_biUnion.mpr ⟨i, hiW, Finset.mem_erase.mpr ⟨ha₁_nex, ha₁B⟩⟩)
              have hadj' := S'.toGraph_adj_iff.mp hadj
              cases rest with
              | nil =>
                -- Single final step `a₁ → a₂ = b₁`.
                rcases hadj'.2.2.2 with hdir | ⟨h1, _⟩ | ⟨rfl, ha₁x⟩
                · refine ⟨a₂, SimpleGraph.Walk.cons (S.toGraph_adj_iff.mpr hdir) .nil,
                    SimpleGraph.Walk.IsPath.cons .nil (by simp [hadj.ne]), Or.inl rfl,
                    fun z hz => Or.inl hz, ?_, ?_⟩
                  · intro hx_in
                    simp at hx_in
                    rcases hx_in with hx1 | hx2
                    · exact absurd hx1.symm ha₁_nex
                    · exact absurd rfl (Finset.mem_erase.mp (hwV x (by rw [hx2]; simp))).1
                  · intro z hz hne
                    simp at hz
                    rcases hz with hz1 | hz2
                    · rw [hz1]; exact ha₁_notZ
                    · exact absurd hz2 hne
                · exact absurd h1 ha₁_ney
                · refine ⟨x, SimpleGraph.Walk.cons (S.toGraph_adj_iff.mpr ha₁x) .nil,
                    SimpleGraph.Walk.IsPath.cons .nil (by simp [ha₁_nex]), Or.inr ⟨rfl, rfl⟩,
                    ?_, fun _ => rfl, ?_⟩
                  · intro z hz
                    simp at hz
                    rcases hz with hz1 | hz2
                    · rw [hz1]; exact Or.inl (SimpleGraph.Walk.start_mem_support _)
                    · exact Or.inr hz2
                  · intro z hz hne
                    simp at hz
                    rcases hz with hz1 | hz2
                    · rw [hz1]; exact ha₁_notZ
                    · exact absurd hz2 hne
              | @cons _ a₃ _ hadj2 rest2 =>
                -- Non-final step `a₁ → a₂`, so `a₂ ≠ b₁`, hence `a₂ ∉ W.biUnion S'.B`, so `a₂ ≠ y`!
                have hnd := hp.support_nodup
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                have hnd2 := (List.nodup_cons.mp hnd.2)
                have ha₂_ne_b : a₂ ≠ b₁ := fun h => hnd2.1 (h ▸ rest2.end_mem_support)
                have ha₂_notZ' : a₂ ∉ W.biUnion S'.B :=
                  hint a₂ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)) ha₂_ne_b
                have ha₂_ney : a₂ ≠ y := fun h => ha₂_notZ'
                  (by rw [h]; exact Finset.mem_biUnion.mpr ⟨i₀, hi₀, Finset.mem_erase.mpr ⟨hxy.ne.symm, hy⟩⟩)
                have hdir : S.E.Adj a₁ a₂ := by
                  rcases hadj'.2.2.2 with hdir | ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact hdir
                  · exact absurd h1 ha₁_ney
                  · exact absurd h2 ha₂_ney
                obtain ⟨b', w', hw'p, hb'eq, hw'sub, hw'x, hw'int⟩ :=
                  ihw hp.of_cons hb (fun z hz => hwV z (List.mem_cons_of_mem _ hz))
                    (fun z hz hne => hint z (List.mem_cons_of_mem _ hz) hne)
                have ha₁_notw' : a₁ ∉ w'.support := by
                  intro hmem
                  rcases hw'sub a₁ hmem with h1 | h2
                  · exact hnd.1 h1
                  · exact ha₁_nex h2
                refine ⟨b', SimpleGraph.Walk.cons (S.toGraph_adj_iff.mpr hdir) w',
                  SimpleGraph.Walk.IsPath.cons hw'p ha₁_notw', hb'eq, ?_, ?_, ?_⟩
                · intro z hz
                  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                  rcases hz with hza | hz
                  · rw [hza]; exact Or.inl (SimpleGraph.Walk.start_mem_support _)
                  · rcases hw'sub z hz with h1 | h2
                    · exact Or.inl (List.mem_cons_of_mem _ h1)
                    · exact Or.inr h2
                · intro hx_in
                  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx_in
                  rcases hx_in with hxa | hx_in
                  · exact absurd hxa.symm ha₁_nex
                  · exact hw'x hx_in
                · intro z hz hne
                  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                  rcases hz with hza | hz
                  · rw [hza]; exact ha₁_notZ
                  · exact hw'int z hz hne
          obtain ⟨b', w', hw'p, hb'eq, hw'sub, hw'x, hw'int⟩ :=
            hlift_walk (P' r).walk (P' r).isPath (P' r).finish_mem (hP'V r) (hP'int r)
          have hb'Z : b' ∈ W.biUnion S.B := by
            rcases hb'eq with rfl | ⟨_, rfl⟩
            · rcases Finset.mem_biUnion.mp (P' r).finish_mem with ⟨i, hiW, hbi⟩
              exact Finset.mem_biUnion.mpr ⟨i, hiW, Finset.mem_of_mem_erase hbi⟩
            · exact Finset.mem_biUnion.mpr ⟨i₀, hi₀, hx⟩
          refine ⟨⟨(P' r).start, b', (P' r).start_mem, hb'Z, w', hw'p⟩, rfl, ?_, hw'sub, ?_, hw'int⟩
          · intro i hiW hfi
            rcases hb'eq with rfl | ⟨hby, rfl⟩
            · exact Finset.mem_of_mem_erase hfi
            · have hii : i = i₀ := by
                by_contra hne
                exact Finset.disjoint_left.mp (S.B_disj i i₀ hne)
                  (Finset.mem_of_mem_erase (hby ▸ hfi)) hy
              exact hii ▸ hx
          · intro hx_in
            have hby := hw'x hx_in
            exact hby ▸ (P' r).walk.end_mem_support
        choose Q hQstart hQfin hQsub hQx hQint using hlift_W
        refine ⟨W, hWcard, Q, ?_, ?_, ?_, hQint⟩
        · intro r z hz
          rcases hQsub r z hz with hz' | rfl
          · exact Finset.mem_of_mem_erase (hP'V r z hz')
          · exact S.B_sub i₀ hx
        · intro r₁ r₂ hne z hz₁ hz₂
          rcases hQsub r₁ z hz₁ with h1 | hzx
          · rcases hQsub r₂ z hz₂ with h2 | hzx
            · exact hP'disj r₁ r₂ hne z h1 h2
            · subst z; exact (Finset.mem_erase.mp (hP'V r₁ x h1)).1 rfl
          · subst z
            rcases hQsub r₂ x hz₂ with h2 | _
            · exact (Finset.mem_erase.mp (hP'V r₂ x h2)).1 rfl
            · exact hP'disj r₁ r₂ hne y (hQx r₁ hz₁) (hQx r₂ hz₂)
        · intro r₁ r₂ hne i hiW h1 h2
          rcases Finset.mem_biUnion.mp (P' r₁).finish_mem with ⟨i₁, hi₁W, hfi₁⟩
          rcases Finset.mem_biUnion.mp (P' r₂).finish_mem with ⟨i₂, hi₂W, hfi₂⟩
          have hq1 := hQfin r₁ i₁ hi₁W hfi₁
          have hq2 := hQfin r₂ i₂ hi₂W hfi₂
          have heq1 : i₁ = i := by
            by_contra h; exact Finset.disjoint_left.mp (S.B_disj i₁ i h) hq1 h1
          have heq2 : i₂ = i := by
            by_contra h; exact Finset.disjoint_left.mp (S.B_disj i₂ i h) hq2 h2
          subst i₁; subst i₂
          exact hP'dist r₁ r₂ hne i hiW hfi₁ hfi₂
      · -- `i₀ ∉ W`: `x, y ∉ W.biUnion S.B`. Lift via `lift_disjoint_paths_contractEdge`!
        have hxZ' : x ∉ W.biUnion S'.B := fun h => by
          rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩
          exact (Finset.mem_erase.mp hi).1 rfl
        have hyZ' : y ∉ W.biUnion S'.B := fun h => by
          rcases Finset.mem_biUnion.mp h with ⟨i, hiW, hi⟩
          exact Finset.disjoint_left.mp (S.B_disj i i₀ fun heq => hi₀ (heq ▸ hiW))
            (Finset.mem_of_mem_erase hi) hy
        have hZeq : W.biUnion S'.B = W.biUnion S.B := by
          ext v; simp only [Finset.mem_biUnion]
          refine exists_congr fun i => and_congr_right fun hiW => ?_
          have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hiW)
          have hxv : x ∉ S.B i := fun hm => Finset.disjoint_left.mp (S.B_disj i i₀ hne) hm hx
          simp [S', CliqueState.contractEdge, Finset.erase_eq_of_notMem hxv]
        obtain ⟨Q₀, hQ₀fin, hQ₀sub, hQ₀V, hQ₀disj⟩ :=
          lift_disjoint_paths_contractEdge S i₀ hx hy hxy hxZ' hyZ' P' hP'V hP'disj
        let Q : Fin X.card → S.toGraph.XYPath X (W.biUnion S.B) := fun r =>
          { start := (Q₀ r).start
            finish := (Q₀ r).finish
            start_mem := (Q₀ r).start_mem
            finish_mem := hZeq ▸ (Q₀ r).finish_mem
            walk := (Q₀ r).walk
            isPath := (Q₀ r).isPath }
        refine ⟨W, hWcard, Q, hQ₀V, hQ₀disj, ?_, ?_⟩
        · intro r₁ r₂ hne i hiW h1 h2
          have hi_ne : i ≠ i₀ := fun h => hi₀ (h ▸ hiW)
          have h1' : (P' r₁).finish ∈ S'.B i := by
            rw [← hQ₀fin r₁]
            exact Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp (S.B_disj i i₀ hi_ne) h1 (h ▸ hx), h1⟩
          have h2' : (P' r₂).finish ∈ S'.B i := by
            rw [← hQ₀fin r₂]
            exact Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp (S.B_disj i i₀ hi_ne) h2 (h ▸ hx), h2⟩
          exact hP'dist r₁ r₂ hne i hiW h1' h2'
        · intro r w hw hnef
          rw [← hZeq]
          rcases hQ₀sub r w hw with hw' | rfl
          · exact hP'int r w hw' (hQ₀fin r ▸ hnef)
          · exact hxZ'
    · -- Contraction-minimal `S`: apply Claims 8.2–8.3 + Menger!
      push Not at hcan
      obtain ⟨W, hWcard, hsing⟩ := minimal_good_exists_singleton_clique hh' hgood hcan
      obtain ⟨P, hPV, hPdisj⟩ := good_singleton_disjoint_paths hgood hWcard hsing
      -- Shorten each path `P r` to its first vertex in `W.biUnion S.B` so internal vertices avoid it.
      have hshort : ∀ r : Fin X.card, ∃ q : S.toGraph.XYPath X (W.biUnion S.B),
          (∀ w ∈ q.walk.support, w ∈ (P r).walk.support) ∧
          (∀ w ∈ q.walk.support, w ≠ q.finish → w ∉ W.biUnion S.B) := by
        intro r
        have hgo : ∀ {u v : ℕ} (w : S.toGraph.adj.Walk u v), w.IsPath → v ∈ W.biUnion S.B →
            ∃ (v' : ℕ) (w' : S.toGraph.adj.Walk u v'), w'.IsPath ∧ v' ∈ W.biUnion S.B ∧
              (∀ z ∈ w'.support, z ∈ w.support) ∧
              (∀ z ∈ w'.support, z ≠ v' → z ∉ W.biUnion S.B) := by
          intro u v w
          induction w with
          | @nil a =>
            intro _ ha
            exact ⟨a, .nil, .nil, ha, fun _ h => h, fun z hz hne => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact absurd hz hne⟩
          | @cons a b c hab rest ihw =>
            intro hp hc
            by_cases ha : a ∈ W.biUnion S.B
            · exact ⟨a, .nil, .nil, ha, fun z hz => by
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                rw [hz]; exact SimpleGraph.Walk.start_mem_support _,
                fun z hz hne => by
                  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                  exact absurd hz hne⟩
            · obtain ⟨v', w', hw'p, hv', hsub, hint⟩ := ihw hp.of_cons hc
              have ha_not : a ∉ w'.support := fun hm =>
                (List.nodup_cons.mp (SimpleGraph.Walk.support_cons _ _ ▸ hp.support_nodup)).1 (hsub a hm)
              refine ⟨v', SimpleGraph.Walk.cons hab w', SimpleGraph.Walk.IsPath.cons hw'p ha_not, hv',
                fun z hz => by
                  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                  rcases hz with hza | hz
                  · rw [hza]; exact SimpleGraph.Walk.start_mem_support _
                  · exact List.mem_cons_of_mem _ (hsub z hz),
                fun z hz hne => by
                  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                  rcases hz with hza | hz
                  · rw [hza]; exact ha
                  · exact hint z hz hne⟩
        obtain ⟨v', w', hw'p, hv', hsub, hint⟩ := hgo (P r).walk (P r).isPath (P r).finish_mem
        exact ⟨⟨(P r).start, v', (P r).start_mem, hv', w', hw'p⟩, hsub, hint⟩
      choose Q hQsub hQint using hshort
      refine ⟨W, hWcard, Q, fun r w hw => hPV r w (hQsub r w hw),
        fun r₁ r₂ hne v h1 h2 => hPdisj r₁ r₂ hne v (hQsub r₁ v h1) (hQsub r₂ v h2), ?_, hQint⟩
      intro r₁ r₂ hne i hiW h1 h2
      have hcard1 := hsing i hiW
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
      rw [hz, Finset.mem_singleton] at h1 h2
      exact hPdisj r₁ r₂ hne z (hQsub r₁ _ (h1 ▸ (Q r₁).walk.end_mem_support))
        (hQsub r₂ _ (h2 ▸ (Q r₂).walk.end_mem_support))

/-! ## Section 3: Main theorems of `[KPS, Lemma 8.1]` -/

public section

/-- **Witnessing clique theorem (`[KPS, Lemma 8.1]`, algorithmic correctness foundation):**
Given a valid graph `G`, `X ⊆ V(G)`, `h ≥ 3|X| + δ`, and a well-linked `K_h`-model `M` in `G`
(`IsWellLinkedClique G X h M`), there exists a subset `W` of `|X| + δ` branch indices of `M`
(all `< h` and disjoint from `X`, in fact contained in the first `2|X| + δ` branches of `M`
disjoint from `X`) such that `contractOnBranches G M W` contains `|X|` pairwise vertex-disjoint
paths from `X` to `branchRepSet M W`. -/
theorem kps_lemma_8_1_witnessingClique {G : Graph} (hG : G.IsValid)
    {X : Finset ℕ} (hX : X ⊆ Finset.range G.n) {δ h : ℕ}
    (hh : 3 * X.card + δ ≤ h) {M : MinorModel} (hM : IsWellLinkedClique G X h M) :
    let avail : List ℕ :=
      (List.range h).filter fun i => decide (Disjoint (M.branch.getD i []).toFinset X)
    ∃ W : List ℕ, W.Nodup ∧ W.length = X.card + δ ∧
      (∀ i ∈ W, i ∈ avail.take (2 * X.card + δ)) ∧
      (contractOnBranches G M W).HasDisjointPaths X (branchRepSet M W) X.card := by
  classical
  intro avail
  have hMod := hM.1
  -- Show `avail.length ≥ 2 * X.card + δ` since at most `|X|` pairwise-disjoint branches meet `X`.
  have havail_len : 2 * X.card + δ ≤ avail.length := by
    let hit : Finset (Fin h) :=
      Finset.univ.filter fun i : Fin h => ¬ Disjoint (M.branch.getD i.1 []).toFinset X
    have hhit_le : hit.card ≤ X.card := by
      have hch : ∀ i : hit, ∃ x ∈ X, x ∈ (M.branch.getD i.1.1 []).toFinset := fun ⟨i, hi⟩ => by
        obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
        exact ⟨x, hx2, hx1⟩
      choose f hfX hfB using hch
      have hinj : Function.Injective fun i : hit => (⟨f i, hfX i⟩ : ↥X) := by
        intro i₁ i₂ heq
        by_contra hne
        have hfeq : f i₁ = f i₂ := congrArg Subtype.val heq
        have hd := hMod.2.2.2.2.1 i₁.1.1 i₁.1.2 i₂.1.1 i₂.1.2 (fun he => hne (Subtype.ext (Fin.ext he)))
        exact Set.disjoint_left.mp hd (List.mem_toFinset.mp (hfB i₁))
          (hfeq ▸ List.mem_toFinset.mp (hfB i₂))
      have := Fintype.card_le_of_injective _ hinj
      simpa using this
    let miss : Finset (Fin h) :=
      Finset.univ.filter fun i : Fin h => Disjoint (M.branch.getD i.1 []).toFinset X
    have hmiss_ge : 2 * X.card + δ ≤ miss.card := by
      have hdisj_mh : Disjoint miss hit := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion_mh : miss ∪ hit = Finset.univ := by
        ext i; simp only [miss, hit, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact em _
      have hsum : miss.card + hit.card = h := by
        rw [← Finset.card_union_of_disjoint hdisj_mh, hunion_mh, Finset.card_univ, Fintype.card_fin]
      omega
    have hcard_eq : avail.length = miss.card := by
      have hnd : avail.Nodup := List.Nodup.filter _ List.nodup_range
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_bij (fun i hi => ⟨i, by
        have := List.mem_toFinset.mp hi
        exact List.mem_range.mp (List.mem_filter.mp this).1⟩) ?_ ?_ ?_
      · intro i hi
        have h := List.mem_filter.mp (List.mem_toFinset.mp hi)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true h.2⟩
      · intro i₁ _ i₂ _ heq; exact congrArg Fin.val heq
      · intro ⟨i, hi⟩ hmem
        refine ⟨i, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_range.mpr hi, decide_eq_true (Finset.mem_filter.mp hmem).2⟩), rfl⟩
    omega
  set h' := 2 * X.card + δ
  let sel : List ℕ := avail.take h'
  have hsel_len : sel.length = h' := List.length_take_of_le havail_len
  have hsel_nd : sel.Nodup := (List.Nodup.filter _ List.nodup_range).take
  have hsel_mem : ∀ r : Fin h', sel[r.1]'(by omega) < h ∧
      Disjoint (M.branch.getD (sel[r.1]'(by omega)) []).toFinset X := by
    intro r
    have hmem : sel[r.1]'(by omega) ∈ avail := List.mem_of_mem_take (List.getElem_mem _)
    have hf := List.mem_filter.mp hmem
    exact ⟨List.mem_range.mp hf.1, of_decide_eq_true hf.2⟩
  -- Build initial `CliqueState X h'`.
  let S₀ : CliqueState X h' :=
    { V := Finset.range G.n
      E := G.adj
      X_sub := hX
      E_sub := fun _ _ hadj => ⟨Finset.mem_range.mpr (hG.adj_lt hadj).1,
        Finset.mem_range.mpr (hG.adj_lt hadj).2⟩
      B := fun r => (M.branch.getD (sel[r.1]'(by omega)) []).toFinset
      B_sub := fun r v hv => Finset.mem_range.mpr
        (hMod.2.2.1 _ (hsel_mem r).1 v (List.mem_toFinset.mp hv))
      B_conn := fun r => by
        have hset : ((M.branch.getD (sel[r.1]'(by omega)) []).toFinset : Set ℕ) =
            M.branchSet (sel[r.1]'(by omega)) := by ext v; simp [MinorModel.branchSet]
        rw [hset]; exact hMod.2.2.2.1 _ (hsel_mem r).1
      B_disj := fun r₁ r₂ hne => by
        have hsel_ne : sel[r₁.1]'(by omega) ≠ sel[r₂.1]'(by omega) := fun heq =>
          hne (Fin.ext ((List.Nodup.getElem_inj_iff hsel_nd).mp heq))
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact Set.disjoint_left.mp
          (hMod.2.2.2.2.1 _ (hsel_mem r₁).1 _ (hsel_mem r₂).1 hsel_ne)
          (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
      B_disj_X := fun r => (hsel_mem r).2
      clique_adj := fun r₁ r₂ hne => by
        have hsel_ne : sel[r₁.1]'(by omega) ≠ sel[r₂.1]'(by omega) := fun heq =>
          hne (Fin.ext ((List.Nodup.getElem_inj_iff hsel_nd).mp heq))
        have hlt1 := (hsel_mem r₁).1
        have hlt2 := (hsel_mem r₂).1
        have hedge : (min (sel[r₁.1]'(by omega)) (sel[r₂.1]'(by omega)),
            max (sel[r₁.1]'(by omega)) (sel[r₂.1]'(by omega))) ∈ (completeGraph h).edges :=
          mem_completeGraph_edges_iff.mpr ⟨by omega, by omega⟩
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hedge
        obtain ⟨heG, a, ha, b, hb, hjoin⟩ := hMod.2.2.2.2.2 ⟨j, hj⟩
        have hje' : (completeGraph h).edge ⟨j, hj⟩ = _ := hje
        rw [hje'] at ha hb
        have hab_ne : a ≠ b := fun hab_eq => by
          have hmn_ne : min (sel[r₁.1]'(by omega)) (sel[r₂.1]'(by omega)) ≠
              max (sel[r₁.1]'(by omega)) (sel[r₂.1]'(by omega)) := by omega
          have hmn_lt1 : min (sel[r₁.1]'(by omega)) (sel[r₂.1]'(by omega)) < h := by omega
          have hmn_lt2 : max (sel[r₁.1]'(by omega)) (sel[r₂.1]'(by omega)) < h := by omega
          have hd := hMod.2.2.2.2.1 _ hmn_lt1 _ hmn_lt2 hmn_ne
          exact Set.disjoint_left.mp hd ha (hab_eq ▸ hb)
        have hadjG : G.adj.Adj a b := ⟨hab_ne, G.edge ⟨_, heG⟩, List.getElem_mem heG, hjoin⟩
        by_cases hcmp : sel[r₁.1]'(by omega) ≤ sel[r₂.1]'(by omega)
        · rw [min_eq_left hcmp, max_eq_right hcmp] at ha hb
          exact ⟨a, List.mem_toFinset.mpr ha, b, List.mem_toFinset.mpr hb, hadjG⟩
        · rw [min_eq_right (by omega), max_eq_left (by omega)] at ha hb
          exact ⟨b, List.mem_toFinset.mpr hb, a, List.mem_toFinset.mpr ha, hadjG.symm⟩ }
  have hS₀_good : S₀.Good := by
    intro r A B hsep hord hXA hdisj
    have hdisjS : Disjoint (M.branchSet (sel[r.1]'(by omega))) (A : Set ℕ) := by
      rw [Set.disjoint_left]
      intro v hv1 hv2
      exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hv1) hv2
    exact hM.2 _ (hsel_mem r).1 A B hsep hord hXA hdisjS
  -- Apply contraction-minimality induction!
  obtain ⟨W_fin, hWcard, P, hPV, hPdisj, hPdist, hPint⟩ :=
    good_state_exists_witnessing_clique (le_refl h') S₀.V.card S₀ (le_refl _) hS₀_good
  let W : List ℕ := W_fin.toList.map fun r => sel[r.1]'(by omega)
  have hW_nd : W.Nodup := by
    refine List.Nodup.map (fun r₁ r₂ heq => ?_) (Finset.nodup_toList _)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hsel_nd).mp heq)
  have hW_len : W.length = X.card + δ := by simp [W, hWcard]
  have hW_sub : ∀ i ∈ W, i ∈ sel := by
    intro i hi
    rcases List.mem_map.mp hi with ⟨r, _, rfl⟩
    exact List.getElem_mem _
  -- Project each path `P r` into `contractOnBranches G M W`!
  -- Because `P r` avoids `W_fin.biUnion S₀.B` at every vertex except its finish (which lies in a
  -- unique branch `i_r ∈ W`), `branchContractMap M W` fixes every non-final vertex of `P r` and
  -- maps `(P r).finish` to the representative of branch `i_r`!
  let φ := branchContractMap M W
  have hφ_out : ∀ v, v ∉ W_fin.biUnion S₀.B → φ v = v := by
    intro v hv
    dsimp only [φ, branchContractMap]
    cases hfind : W.find? (fun i => decide (v ∈ M.branch.getD i [])) with
    | none => rfl
    | some i =>
      have hiW := List.mem_of_find?_eq_some hfind
      have hvi : v ∈ M.branch.getD i [] := of_decide_eq_true (by simpa using List.find?_some hfind)
      rcases List.mem_map.mp hiW with ⟨r, hr, rfl⟩
      exact absurd (Finset.mem_biUnion.mpr ⟨r, Finset.mem_toList.mp hr, List.mem_toFinset.mpr hvi⟩) hv
  have hφ_in : ∀ r ∈ W_fin, ∀ v ∈ S₀.B r,
      φ v = (M.branch.getD (sel[r.1]'(by omega)) []).headD 0 := by
    intro r hr v hv
    dsimp only [φ, branchContractMap]
    cases hfind : W.find? (fun i => decide (v ∈ M.branch.getD i [])) with
    | none =>
      have hmem : sel[r.1]'(by omega) ∈ W :=
        List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hr, rfl⟩
      have hfalse := List.find?_eq_none.mp hfind _ hmem
      exact absurd (decide_eq_true (List.mem_toFinset.mp hv)) hfalse
    | some i =>
      have hiW := List.mem_of_find?_eq_some hfind
      have hvi : v ∈ M.branch.getD i [] := of_decide_eq_true (by simpa using List.find?_some hfind)
      rcases List.mem_map.mp hiW with ⟨r', hr', rfl⟩
      have heq : r' = r := by
        by_contra hne
        exact Finset.disjoint_left.mp (S₀.B_disj r' r hne) (List.mem_toFinset.mpr hvi) hv
      subst heq; rfl
  have hrep_in : ∀ r ∈ W_fin,
      (M.branch.getD (sel[r.1]'(by omega)) []).headD 0 ∈ S₀.B r := by
    intro r _
    have hne : M.branch.getD (sel[r.1]'(by omega)) [] ≠ [] := by
      intro hnil
      rcases (S₀.B_conn r).nonempty with ⟨⟨v, hv⟩⟩
      change v ∈ (M.branch.getD (sel[r.1]'(by omega)) []).toFinset at hv
      rw [hnil] at hv
      simp at hv
    cases hl : M.branch.getD (sel[r.1]'(by omega)) [] with
    | nil => exact absurd hl hne
    | cons a t => dsimp only [S₀]; rw [hl]; simp
  have hrep_inj : ∀ r₁ ∈ W_fin, ∀ r₂ ∈ W_fin,
      (M.branch.getD (sel[r₁.1]'(by omega)) []).headD 0 =
        (M.branch.getD (sel[r₂.1]'(by omega)) []).headD 0 → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    exact Finset.disjoint_left.mp (S₀.B_disj r₁ r₂ hne) (hrep_in r₁ hr₁) (heq ▸ hrep_in r₂ hr₂)
  have hmap_adj : ∀ {a b : ℕ}, G.adj.Adj a b → φ a ≠ φ b →
      (contractOnBranches G M W).adj.Adj (φ a) (φ b) := by
    intro a b ⟨_, e, he, hjoin⟩ hne
    refine ⟨hne, (φ e.1, φ e.2), List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
    rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  -- Build each contracted path `Q k`.
  have hQbuild : ∀ k : Fin X.card, ∃ q : (contractOnBranches G M W).XYPath X (branchRepSet M W),
      ∃ r_k ∈ W_fin, (P k).finish ∈ S₀.B r_k ∧
      q.finish = (M.branch.getD (sel[r_k.1]'(by omega)) []).headD 0 ∧
      ∀ z ∈ q.walk.support, (z ≠ q.finish ∧ z ∈ (P k).walk.support ∧ z ∉ W_fin.biUnion S₀.B) ∨
        z = q.finish := by
    intro k
    obtain ⟨r_k, hr_k, hfin_k⟩ := Finset.mem_biUnion.mp (P k).finish_mem
    let rep_k := (M.branch.getD (sel[r_k.1]'(by omega)) []).headD 0
    have hrep_mem : rep_k ∈ branchRepSet M W :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨sel[r_k.1]'(by omega),
        List.mem_map.mpr ⟨r_k, Finset.mem_toList.mpr hr_k, rfl⟩, rfl⟩)
    -- Map `(P k).walk` vertex-by-vertex via `φ`: every non-final vertex is fixed, and the final
    -- vertex maps to `rep_k`.
    have hwalk_map : ∀ {u v : ℕ} (w : S₀.toGraph.adj.Walk u v), v = (P k).finish →
        w.IsPath → (∀ z ∈ w.support, z ≠ (P k).finish → z ∉ W_fin.biUnion S₀.B) →
        ∃ q : (contractOnBranches G M W).adj.Walk (φ u) rep_k, q.IsPath ∧
          ∀ z ∈ q.support, (z ≠ rep_k ∧ z ∈ w.support ∧ z ∉ W_fin.biUnion S₀.B) ∨ z = rep_k := by
      intro u v w
      induction w with
      | @nil u =>
        intro hv _ _
        subst u
        have hφf : φ (P k).finish = rep_k := hφ_in r_k hr_k _ hfin_k
        rw [hφf]
        exact ⟨.nil, .nil, fun z hz => Or.inr (by simpa using hz)⟩
      | @cons a b c hab rest ihw =>
        intro hc hp hint
        subst c
        have hnd := List.nodup_cons.mp (SimpleGraph.Walk.support_cons _ _ ▸ hp.support_nodup)
        have ha_nef : a ≠ (P k).finish := fun h => hnd.1 (h ▸ rest.end_mem_support)
        have ha_notZ : a ∉ W_fin.biUnion S₀.B := hint a (SimpleGraph.Walk.start_mem_support _) ha_nef
        have hφa : φ a = a := hφ_out a ha_notZ
        have hrep_inZ : rep_k ∈ W_fin.biUnion S₀.B :=
          Finset.mem_biUnion.mpr ⟨r_k, hr_k, hrep_in r_k hr_k⟩
        have ha_nerep : a ≠ rep_k := fun h => ha_notZ (h ▸ hrep_inZ)
        obtain ⟨q', hq'p, hq'sub⟩ :=
          ihw rfl hp.of_cons fun z hz hne => hint z (List.mem_cons_of_mem _ hz) hne
        have hφab_ne : φ a ≠ φ b := by
          rw [hφa]
          by_cases hbf : b = (P k).finish
          · rw [hbf, hφ_in r_k hr_k _ hfin_k]; exact ha_nerep
          · rw [hφ_out b (hint b (List.mem_cons_of_mem _ rest.start_mem_support) hbf)]
            exact hab.ne
        have hadjC := hmap_adj (S₀.toGraph_adj_iff.mp hab) hφab_ne
        have ha_notq' : φ a ∉ q'.support := by
          rw [hφa]
          intro hm
          rcases hq'sub a hm with ⟨_, h1, _⟩ | h2
          · exact hnd.1 h1
          · exact ha_nerep h2
        refine ⟨SimpleGraph.Walk.cons hadjC q', SimpleGraph.Walk.IsPath.cons hq'p ha_notq', ?_⟩
        intro z hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with hza | hz
        · rw [hza, hφa]
          exact Or.inl ⟨ha_nerep, SimpleGraph.Walk.start_mem_support _, ha_notZ⟩
        · rcases hq'sub z hz with ⟨h1, h2, h3⟩ | h4
          · exact Or.inl ⟨h1, List.mem_cons_of_mem _ h2, h3⟩
          · exact Or.inr h4
    have hstart_notZ : (P k).start ∉ W_fin.biUnion S₀.B := fun hm => by
      rcases Finset.mem_biUnion.mp hm with ⟨r', _, hmem⟩
      exact Finset.disjoint_left.mp (S₀.B_disj_X r') hmem (P k).start_mem
    obtain ⟨q, hqp, hqsub⟩ := hwalk_map (P k).walk rfl (P k).isPath (hPint k)
    have hφs : φ (P k).start = (P k).start := hφ_out (P k).start hstart_notZ
    generalize hu0 : φ (P k).start = u₀ at q hqp hqsub
    have hu0_eq : u₀ = (P k).start := hu0.symm.trans hφs
    clear hu0
    subst u₀
    exact ⟨⟨(P k).start, rep_k, (P k).start_mem, hrep_mem, q, hqp⟩, r_k, hr_k, hfin_k, rfl, hqsub⟩
  choose Q rOf hrOf hfinOf hQfin hQsub using hQbuild
  refine ⟨W, hW_nd, hW_len, hW_sub, Q, ?_⟩
  intro k₁ k₂ hne v hv₁ hv₂
  rcases hQsub k₁ v hv₁ with ⟨_, h1supp, h1notZ⟩ | h1eq
  · rcases hQsub k₂ v hv₂ with ⟨_, h2supp, _⟩ | h2eq
    · exact hPdisj k₁ k₂ hne v h1supp h2supp
    · rw [h2eq, hQfin k₂] at h1notZ
      exact h1notZ (Finset.mem_biUnion.mpr ⟨rOf k₂, hrOf k₂, hrep_in _ (hrOf k₂)⟩)
  · rcases hQsub k₂ v hv₂ with ⟨_, _, h2notZ⟩ | h2eq
    · rw [h1eq, hQfin k₁] at h2notZ
      exact h2notZ (Finset.mem_biUnion.mpr ⟨rOf k₁, hrOf k₁, hrep_in _ (hrOf k₁)⟩)
    · have hreq := h1eq.symm.trans h2eq
      rw [hQfin k₁, hQfin k₂] at hreq
      have hre := hrep_inj _ (hrOf k₁) _ (hrOf k₂) hreq
      exact hPdist k₁ k₂ hne (rOf k₁) (hrOf k₁) (hfinOf k₁) (hre ▸ hfinOf k₂)

/-- From any subset `W` of `|X| + δ` branches of `M` disjoint from `X` and `|X|` pairwise
vertex-disjoint paths in `contractOnBranches G M W` from `X` to `branchRepSet M W`, construct a
`SinglyNamedClique G X δ` with explicit spanning branch trees and original joining edges. -/
theorem singlyNamedClique_of_witnessingPaths {G : Graph} (hG : G.IsValid)
    {X : Finset ℕ} (hX : X ⊆ Finset.range G.n) {δ h : ℕ}
    {M : MinorModel} (hMod : M.IsModel (completeGraph h) G)
    {W : List ℕ} (hW_nd : W.Nodup) (hW_len : W.length = X.card + δ)
    (hW_lt : ∀ i ∈ W, i < h)
    (hW_disjX : ∀ i ∈ W, Disjoint (M.branch.getD i []).toFinset X)
    (hPaths : (contractOnBranches G M W).HasDisjointPaths X (branchRepSet M W) X.card) :
    Nonempty (SinglyNamedClique G X δ) := by
  classical
  rcases hPaths with ⟨P, hPdisj⟩
  -- Shorten each path `P k` to its first hit in `branchRepSet M W`, and note `P k` starts at
  -- distinct vertices of `X` (hence covers all of `X`, and no internal vertex is in `X` or `Z`).
  let Z := branchRepSet M W
  have hshort : ∀ k : Fin X.card, ∃ q : (contractOnBranches G M W).XYPath X Z,
      q.start = (P k).start ∧
      (∀ z ∈ q.walk.support, z ∈ (P k).walk.support) ∧
      (∀ z ∈ q.walk.support, z ≠ q.finish → z ∉ Z) := by
    intro k
    have hgo : ∀ {u v : ℕ} (w : (contractOnBranches G M W).adj.Walk u v), w.IsPath → v ∈ Z →
        ∃ (v' : ℕ) (w' : (contractOnBranches G M W).adj.Walk u v'), w'.IsPath ∧ v' ∈ Z ∧
          (∀ z ∈ w'.support, z ∈ w.support) ∧ (∀ z ∈ w'.support, z ≠ v' → z ∉ Z) := by
      intro u v w
      induction w with
      | @nil a =>
        intro _ ha
        exact ⟨a, .nil, .nil, ha, fun _ h => h, fun z hz hne => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact absurd hz hne⟩
      | @cons a b c hab rest ihw =>
        intro hp hc
        by_cases ha : a ∈ Z
        · exact ⟨a, .nil, .nil, ha, fun z hz => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            rw [hz]; exact SimpleGraph.Walk.start_mem_support _,
            fun z hz hne => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
              exact absurd hz hne⟩
        · obtain ⟨v', w', hw'p, hv', hsub, hint⟩ := ihw hp.of_cons hc
          have ha_not : a ∉ w'.support := fun hm =>
            (List.nodup_cons.mp (SimpleGraph.Walk.support_cons _ _ ▸ hp.support_nodup)).1 (hsub a hm)
          refine ⟨v', SimpleGraph.Walk.cons hab w', SimpleGraph.Walk.IsPath.cons hw'p ha_not, hv',
            fun z hz => by
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with hza | hz
              · rw [hza]; exact SimpleGraph.Walk.start_mem_support _
              · exact List.mem_cons_of_mem _ (hsub z hz),
            fun z hz hne => by
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with hza | hz
              · rw [hza]; exact ha
              · exact hint z hz hne⟩
    obtain ⟨v', w', hw'p, hv', hsub, hint⟩ := hgo (P k).walk (P k).isPath (P k).finish_mem
    exact ⟨⟨(P k).start, v', (P k).start_mem, hv', w', hw'p⟩, rfl, hsub, hint⟩
  choose Q hQstart hQsub hQint using hshort
  have hQdisj : ∀ k₁ k₂ : Fin X.card, k₁ ≠ k₂ → ∀ v, v ∈ (Q k₁).walk.support → v ∉ (Q k₂).walk.support :=
    fun k₁ k₂ hne v h1 h2 => hPdisj k₁ k₂ hne v (hQsub k₁ v h1) (hQsub k₂ v h2)
  have hstart_inj : Function.Injective fun k : Fin X.card => (Q k).start := fun k₁ k₂ heq => by
    dsimp only at heq
    by_contra hne
    have hm2 : (Q k₁).start ∈ (Q k₂).walk.support := by rw [heq]; exact (Q k₂).walk.start_mem_support
    exact hQdisj k₁ k₂ hne (Q k₁).start (Q k₁).walk.start_mem_support hm2
  have hstart_surj : ∀ x ∈ X, ∃ k : Fin X.card, (Q k).start = x := by
    have hcard : (Finset.univ.image fun k : Fin X.card => (Q k).start).card = X.card := by
      rw [Finset.card_image_of_injective _ hstart_inj, Finset.card_fin]
    have heq : (Finset.univ.image fun k : Fin X.card => (Q k).start) = X :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact (Q k).start_mem)
        (by omega)
    intro x hx
    rw [← heq, Finset.mem_image] at hx
    rcases hx with ⟨k, _, hk⟩; exact ⟨k, hk⟩
  -- Every branch `i ∈ W` has a representative in `M.branchSet i`, and distinct `i ∈ W` have
  -- distinct representatives.
  have hrep_mem_B : ∀ i ∈ W, (M.branch.getD i []).headD 0 ∈ (M.branch.getD i []).toFinset := by
    intro i hiW
    have hne : M.branch.getD i [] ≠ [] := by
      intro hnil
      rcases (hMod.2.2.2.1 i (hW_lt i hiW)).nonempty with ⟨⟨v, hv⟩⟩
      change v ∈ M.branch.getD i [] at hv
      rw [hnil] at hv
      exact List.not_mem_nil hv
    cases hl : M.branch.getD i [] with
    | nil => exact absurd hl hne
    | cons a t => simp
  have hrep_inj : ∀ i₁ ∈ W, ∀ i₂ ∈ W,
      (M.branch.getD i₁ []).headD 0 = (M.branch.getD i₂ []).headD 0 → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hMod.2.2.2.2.1 i₁ (hW_lt i₁ hi₁) i₂ (hW_lt i₂ hi₂) hne)
      (List.mem_toFinset.mp (hrep_mem_B i₁ hi₁)) (heq ▸ List.mem_toFinset.mp (hrep_mem_B i₂ hi₂))
  -- Map each `k : Fin X.card` to its unique target branch `targ k ∈ W`.
  have htarg_ex : ∀ k : Fin X.card, ∃ i ∈ W, (M.branch.getD i []).headD 0 = (Q k).finish := by
    intro k
    have hm := List.mem_toFinset.mp (Q k).finish_mem
    rcases List.mem_map.mp hm with ⟨i, hiW, hi⟩
    exact ⟨i, hiW, hi⟩
  choose targ htargW htargEq using htarg_ex
  have htarg_inj : Function.Injective targ := fun k₁ k₂ heq => by
    by_contra hne
    have hfeq : (Q k₁).finish = (Q k₂).finish := by rw [← htargEq k₁, ← htargEq k₂, heq]
    have hm2 : (Q k₁).finish ∈ (Q k₂).walk.support := by rw [hfeq]; exact (Q k₂).walk.end_mem_support
    exact hQdisj k₁ k₂ hne (Q k₁).finish (Q k₁).walk.end_mem_support hm2
  -- No vertex of `Q k` other than `(Q k).finish` belongs to any branch `i ∈ W`, and no vertex of
  -- `Q k` other than `(Q k).start` belongs to `X`.
  have hQ_notB : ∀ k : Fin X.card, ∀ z ∈ (Q k).walk.support, z ≠ (Q k).finish →
      ∀ i ∈ W, z ∉ (M.branch.getD i []).toFinset := by
    intro k z hz hnef i hiW hzB
    have hnotZ := hQint k z hz hnef
    have hz_nerep : z ≠ (M.branch.getD i []).headD 0 := fun h =>
      hnotZ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, hiW, h.symm⟩))
    have hz_notX : z ∉ X := fun hx => Finset.disjoint_left.mp (hW_disjX i hiW) hzB hx
    have hz_nestart : z ≠ (Q k).start := fun h => hz_notX (h ▸ (Q k).start_mem)
    -- Any non-start vertex on a walk has an incident edge in `contractOnBranches G M W`.
    have hex_adj : ∃ w, (contractOnBranches G M W).adj.Adj w z := by
      have hgo : ∀ {a b : ℕ} (p : (contractOnBranches G M W).adj.Walk a b),
          z ∈ p.support → z ≠ a → ∃ w, (contractOnBranches G M W).adj.Adj w z := by
        intro a b p
        induction p with
        | nil => intro hz' hne; simp at hz'; exact absurd hz' hne
        | @cons a₁ a₂ _ hadj rest ihp =>
          intro hz' hne
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz'
          rcases hz' with rfl | hz'
          · exact absurd rfl hne
          · by_cases hza₂ : z = a₂
            · exact ⟨a₁, hza₂ ▸ hadj⟩
            · exact ihp hz' hza₂
      exact hgo (Q k).walk hz hz_nestart
    obtain ⟨w, _, e, he, hjoin⟩ := hex_adj
    rcases List.mem_map.mp he with ⟨e₀, _, rfl⟩
    have hφ_ne : ∀ u, branchContractMap M W u ≠ z := by
      intro u heq
      dsimp only [branchContractMap] at heq
      cases hfind : W.find? (fun j => decide (u ∈ M.branch.getD j [])) with
      | none =>
        rw [hfind] at heq; subst heq
        exact absurd (decide_eq_true (List.mem_toFinset.mp hzB)) (List.find?_eq_none.mp hfind i hiW)
      | some j =>
        rw [hfind] at heq
        have hjW := List.mem_of_find?_eq_some hfind
        exact hnotZ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, hjW, heq⟩))
    rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hφ_ne e₀.2 h2
    · exact hφ_ne e₀.1 h1
  -- Enumerate the `δ` unmatched branches of `W`.
  let matched : Finset ℕ := Finset.univ.image targ
  let unmatched : Finset ℕ := W.toFinset \ matched
  have hmatched_sub : matched ⊆ W.toFinset := by
    intro i hi; rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    exact List.mem_toFinset.mpr (htargW k)
  have hunmatched_card : unmatched.card = δ := by
    rw [Finset.card_sdiff_of_subset hmatched_sub, List.toFinset_card_of_nodup hW_nd, hW_len,
      Finset.card_image_of_injective _ htarg_inj, Finset.card_fin]
    omega
  let unmEmb : Fin δ ≃ unmatched := (unmatched.equivFin.trans (finCongr hunmatched_card)).symm
  -- Index map `origIdx : Fin (X.card + δ) → ℕ` into `W`.
  let origIdx : Fin (X.card + δ) → ℕ := fun idx =>
    if hlt : idx.1 < X.card then targ ⟨idx.1, hlt⟩
    else (unmEmb ⟨idx.1 - X.card, by omega⟩).1
  have horigW : ∀ idx, origIdx idx ∈ W := by
    intro idx; dsimp only [origIdx]; split_ifs with hlt
    · exact htargW _
    · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp (unmEmb _).2).1
  have horig_inj : Function.Injective origIdx := by
    intro a b hab
    dsimp only [origIdx] at hab
    by_cases ha : a.1 < X.card <;> by_cases hb : b.1 < X.card <;>
      simp only [ha, hb, ↓reduceDIte] at hab
    · exact Fin.ext (by simpa using congrArg Fin.val (htarg_inj hab))
    · exfalso
      have hnot := (Finset.mem_sdiff.mp (unmEmb ⟨b.1 - X.card, by omega⟩).2).2
      exact hnot (hab ▸ Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, rfl⟩)
    · exfalso
      have hnot := (Finset.mem_sdiff.mp (unmEmb ⟨a.1 - X.card, by omega⟩).2).2
      exact hnot (hab.symm ▸ Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_univ _, rfl⟩)
    · have heq := unmEmb.injective (Subtype.ext hab)
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
  -- Define the `|X| + δ` branch sets: named branch `k` = `(Q k prefix) ∪ M.branch (targ k)`,
  -- unnamed branch `|X| + j` = `M.branch (unmEmb j)`.
  let prefixVerts : Fin X.card → Finset ℕ := fun k =>
    ((Q k).walk.support.toFinset).erase (Q k).finish
  let br : Fin (X.card + δ) → Finset ℕ := fun idx =>
    if hlt : idx.1 < X.card then
      prefixVerts ⟨idx.1, hlt⟩ ∪ (M.branch.getD (targ ⟨idx.1, hlt⟩) []).toFinset
    else
      (M.branch.getD (unmEmb ⟨idx.1 - X.card, by omega⟩).1 []).toFinset
  have hbr_sub : ∀ idx, ∀ v ∈ br idx, v < G.n := by
    intro idx v hv
    dsimp only [br] at hv
    split_ifs at hv with hlt
    · rcases Finset.mem_union.mp hv with hv | hv
      · have hsupp := List.mem_toFinset.mp (Finset.mem_of_mem_erase hv)
        have hnef := (Finset.mem_erase.mp hv).1
        -- `v` lies on `(Q k).walk` in `contractOnBranches G M W` (which has `.n = G.n` and is valid!).
        have hCvalid : (contractOnBranches G M W).IsValid := by
          intro e he
          rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
          have hφlt : ∀ u < G.n, branchContractMap M W u < G.n := by
            intro u hu; dsimp only [branchContractMap]
            cases hf : W.find? (fun j => decide (u ∈ M.branch.getD j [])) with
            | none => exact hu
            | some j =>
              have hjW := List.mem_of_find?_eq_some hf
              exact hMod.2.2.1 j (hW_lt j hjW) _ (List.mem_toFinset.mp (hrep_mem_B j hjW))
          exact ⟨hφlt _ (hG e₀ he₀).1, hφlt _ (hG e₀ he₀).2⟩
        have hstart_lt : (Q ⟨idx.1, hlt⟩).start < (contractOnBranches G M W).n :=
          Finset.mem_range.mp (hX (Q ⟨idx.1, hlt⟩).start_mem)
        have hgo : ∀ {a b : ℕ} (p : (contractOnBranches G M W).adj.Walk a b),
            a < G.n → ∀ z ∈ p.support, z < G.n := by
          intro a b p ha; induction p with
          | nil => intro z hz; simp at hz; exact hz ▸ ha
          | @cons a₁ a₂ _ hadj _ ihp =>
            intro z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact ha
            · exact ihp (hCvalid.adj_lt hadj).2 z hz
        exact hgo (Q ⟨idx.1, hlt⟩).walk hstart_lt v hsupp
      · exact hMod.2.2.1 _ (hW_lt _ (htargW _)) v (List.mem_toFinset.mp hv)
    · exact hMod.2.2.1 _ (hW_lt _ (horigW idx |> fun h => by simpa [origIdx, hlt] using h))
        v (List.mem_toFinset.mp hv)
  -- Helper: every step `(a, b)` of `Q k` with `a, b ∉ Z` is an original edge of `G`, and the last
  -- step `(a, (Q k).finish)` joins `a` to some vertex of `M.branch (targ k)` in `G`.
  have hedge_orig : ∀ k : Fin X.card, ∀ a b : ℕ,
      (contractOnBranches G M W).adj.Adj a b →
      a ∈ (Q k).walk.support → a ≠ (Q k).finish →
      (b ≠ (Q k).finish → b ∈ (Q k).walk.support → G.adj.Adj a b) ∧
      (b = (Q k).finish → ∃ w ∈ (M.branch.getD (targ k) []).toFinset, G.adj.Adj a w) := by
    intro k a b ⟨hab_ne, e, he, hjoin⟩ haSupp haNef
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    have hφ_eq_of_notB : ∀ u z, branchContractMap M W u = z →
        (∀ i ∈ W, z ∉ (M.branch.getD i []).toFinset) → u = z := by
      intro u z heq hnotB
      dsimp only [branchContractMap] at heq
      cases hf : W.find? (fun i => decide (u ∈ M.branch.getD i [])) with
      | none => rw [hf] at heq; exact heq
      | some i =>
        rw [hf] at heq
        have hiW := List.mem_of_find?_eq_some hf
        exact absurd (heq ▸ hrep_mem_B i hiW) (hnotB i hiW)
    have hφ_in_targ : ∀ u, branchContractMap M W u = (Q k).finish →
        u ∈ (M.branch.getD (targ k) []).toFinset := by
      intro u heq
      dsimp only [branchContractMap] at heq
      cases hf : W.find? (fun i => decide (u ∈ M.branch.getD i [])) with
      | none =>
        rw [hf] at heq; subst heq
        have hrepB := hrep_mem_B (targ k) (htargW k)
        rw [htargEq k] at hrepB
        exact absurd (decide_eq_true (List.mem_toFinset.mp hrepB))
          (List.find?_eq_none.mp hf (targ k) (htargW k))
      | some i =>
        rw [hf] at heq
        have hiW := List.mem_of_find?_eq_some hf
        have hiu : u ∈ M.branch.getD i [] := of_decide_eq_true (by simpa using List.find?_some hf)
        have hit : i = targ k := hrep_inj i hiW (targ k) (htargW k) (heq.trans (htargEq k).symm)
        exact hit ▸ List.mem_toFinset.mpr hiu
    constructor
    · intro hbNef hbSupp
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have he1 : e₀.1 = a := hφ_eq_of_notB e₀.1 a h1 (hQ_notB k a haSupp haNef)
        have he2 : e₀.2 = b := hφ_eq_of_notB e₀.2 b h2 (hQ_notB k b hbSupp hbNef)
        exact ⟨hab_ne, e₀, he₀, Or.inl ⟨he1, he2⟩⟩
      · have he1 : e₀.1 = b := hφ_eq_of_notB e₀.1 b h1 (hQ_notB k b hbSupp hbNef)
        have he2 : e₀.2 = a := hφ_eq_of_notB e₀.2 a h2 (hQ_notB k a haSupp haNef)
        exact ⟨hab_ne, e₀, he₀, Or.inr ⟨he1, he2⟩⟩
    · intro hbf
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have he1 : e₀.1 = a := hφ_eq_of_notB e₀.1 a h1 (hQ_notB k a haSupp haNef)
        have he2 : e₀.2 ∈ (M.branch.getD (targ k) []).toFinset := hφ_in_targ e₀.2 (hbf ▸ h2)
        have hne_aw : a ≠ e₀.2 := fun h => hQ_notB k a haSupp haNef (targ k) (htargW k) (h ▸ he2)
        exact ⟨e₀.2, he2, hne_aw, e₀, he₀, Or.inl ⟨he1, rfl⟩⟩
      · have he1 : e₀.1 ∈ (M.branch.getD (targ k) []).toFinset := hφ_in_targ e₀.1 (hbf ▸ h1)
        have he2 : e₀.2 = a := hφ_eq_of_notB e₀.2 a h2 (hQ_notB k a haSupp haNef)
        have hne_aw : a ≠ e₀.1 := fun h => hQ_notB k a haSupp haNef (targ k) (htargW k) (h ▸ he1)
        exact ⟨e₀.1, he1, hne_aw, e₀, he₀, Or.inr ⟨rfl, he2⟩⟩
  -- Prove each branch `br idx` is connected in `G`.
  have hbr_conn : ∀ idx, G.IsConnectedSet (br idx : Set ℕ) := by
    intro idx
    dsimp only [br]
    split_ifs with hlt
    · let k : Fin X.card := ⟨idx.1, hlt⟩
      have hBconn : G.IsConnectedSet ((M.branch.getD (targ k) []).toFinset : Set ℕ) := by
        have hset : ((M.branch.getD (targ k) []).toFinset : Set ℕ) = M.branchSet (targ k) := by
          ext v; simp [MinorModel.branchSet]
        rw [hset]; exact hMod.2.2.2.1 _ (hW_lt _ (htargW k))
      -- Every vertex in `prefixVerts k` can reach some vertex of `M.branch (targ k)` inside `br idx`.
      let U : Set ℕ := (prefixVerts k ∪ (M.branch.getD (targ k) []).toFinset : Finset ℕ)
      have hreachB : ∀ {a b : ℕ} (w : (contractOnBranches G M W).adj.Walk a b),
          b = (Q k).finish → w.IsPath → (hwsub : ∀ z ∈ w.support, z ∈ (Q k).walk.support) →
          ∀ (z : ℕ) (hz : z ∈ w.support) (hzf : z ≠ (Q k).finish),
            ∃ t, ∃ htB : t ∈ (M.branch.getD (targ k) []).toFinset,
              (G.adj.induce U).Reachable
                ⟨z, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzf, List.mem_toFinset.mpr (hwsub z hz)⟩)⟩
                ⟨t, Finset.mem_union_right _ htB⟩ := by
        intro a b w
        induction w with
        | nil =>
          intro hb _ _ z hz hne
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          exact absurd (hz.trans hb) hne
        | @cons a₁ a₂ c hab rest ihw =>
          intro hc hp hwsub z hz hne
          subst c
          have hnd := List.nodup_cons.mp (SimpleGraph.Walk.support_cons _ _ ▸ hp.support_nodup)
          have ha₁_nef : a₁ ≠ (Q k).finish := fun h => hnd.1 (h ▸ rest.end_mem_support)
          have ha₁_supp : a₁ ∈ (Q k).walk.support := hwsub a₁ (SimpleGraph.Walk.start_mem_support _)
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with hza | hz
          · subst z
            by_cases ha₂f : a₂ = (Q k).finish
            · obtain ⟨t, htB, hadjG⟩ := (hedge_orig k a₁ a₂ hab ha₁_supp ha₁_nef).2 ha₂f
              have hadjU : (G.adj.induce U).Adj
                  ⟨a₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr ha₁_supp⟩)⟩
                  ⟨t, Finset.mem_union_right _ htB⟩ := hadjG
              exact ⟨t, htB, hadjU.reachable⟩
            · have ha₂_supp : a₂ ∈ (Q k).walk.support :=
                hwsub a₂ (List.mem_cons_of_mem _ rest.start_mem_support)
              have hadjG := (hedge_orig k a₁ a₂ hab ha₁_supp ha₁_nef).1 ha₂f ha₂_supp
              obtain ⟨t, htB, hrt⟩ := ihw rfl hp.of_cons (fun y hy => hwsub y (List.mem_cons_of_mem _ hy))
                a₂ rest.start_mem_support ha₂f
              have hadjU : (G.adj.induce U).Adj
                  ⟨a₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr ha₁_supp⟩)⟩
                  ⟨a₂, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ha₂f, List.mem_toFinset.mpr ha₂_supp⟩)⟩ := hadjG
              exact ⟨t, htB, hadjU.reachable.trans hrt⟩
          · exact ihw rfl hp.of_cons (fun y hy => hwsub y (List.mem_cons_of_mem _ hy)) z hz hne
      rcases hBconn.nonempty with ⟨⟨t₀, ht₀⟩⟩
      refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_,
               nonempty := ⟨⟨t₀, Finset.mem_union_right _ ht₀⟩⟩ }
      have hto_t0 : ∀ (x : ℕ) (hx : x ∈ (prefixVerts k ∪ (M.branch.getD (targ k) []).toFinset)),
          (G.adj.induce U).Reachable ⟨x, hx⟩ ⟨t₀, Finset.mem_union_right _ ht₀⟩ := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxp | hxB
        · obtain ⟨t, htB, hxt⟩ := hreachB (Q k).walk rfl (Q k).isPath (fun _ h => h) x
            (List.mem_toFinset.mp (Finset.mem_of_mem_erase hxp)) (Finset.mem_erase.mp hxp).1
          exact hxt.trans (reachable_mono_graph le_rfl (fun _ hv => Finset.mem_union_right _ hv)
            (hBconn.preconnected ⟨t, htB⟩ ⟨t₀, ht₀⟩))
        · exact reachable_mono_graph le_rfl (fun _ hv => Finset.mem_union_right _ hv)
            (hBconn.preconnected ⟨x, hxB⟩ ⟨t₀, ht₀⟩)
      exact (hto_t0 u hu).trans (hto_t0 v hv).symm
    · have hset : ((M.branch.getD (unmEmb ⟨idx.1 - X.card, by omega⟩).1 []).toFinset : Set ℕ) =
          M.branchSet (unmEmb ⟨idx.1 - X.card, by omega⟩).1 := by
        ext v; simp [MinorModel.branchSet]
      rw [hset]
      exact hMod.2.2.2.1 _ (hW_lt _ (List.mem_toFinset.mp (Finset.mem_sdiff.mp (unmEmb _).2).1))
  -- Pick spanning trees for all `|X| + δ` branches via `exists_isBranchTree`.
  have htrees : ∀ idx, ∃ es : List ℕ, IsBranchTree G (br idx) es :=
    fun idx => exists_isBranchTree (hbr_sub idx) (hbr_conn idx)
  choose tEdges htEdges using htrees
  -- Disjointness of all `|X| + δ` branches.
  have hbr_disj : ∀ a b : Fin (X.card + δ), a ≠ b → Disjoint (br a) (br b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    have horig_ne : origIdx a ≠ origIdx b := fun h => hab (horig_inj h)
    have hBdisj : Disjoint (M.branch.getD (origIdx a) []).toFinset
        (M.branch.getD (origIdx b) []).toFinset := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact Set.disjoint_left.mp
        (hMod.2.2.2.2.1 _ (hW_lt _ (horigW a)) _ (hW_lt _ (horigW b)) horig_ne)
        (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
    dsimp only [br] at hva hvb
    by_cases ha : a.1 < X.card <;> by_cases hb : b.1 < X.card <;>
      simp only [ha, hb, ↓reduceDIte] at hva hvb
    · rcases Finset.mem_union.mp hva with hva | hva <;> rcases Finset.mem_union.mp hvb with hvb | hvb
      · exact hQdisj ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))) v
          (List.mem_toFinset.mp (Finset.mem_of_mem_erase hva))
          (List.mem_toFinset.mp (Finset.mem_of_mem_erase hvb))
      · exact hQ_notB ⟨a.1, ha⟩ v (List.mem_toFinset.mp (Finset.mem_of_mem_erase hva))
          (Finset.mem_erase.mp hva).1 (targ ⟨b.1, hb⟩) (htargW _) hvb
      · exact hQ_notB ⟨b.1, hb⟩ v (List.mem_toFinset.mp (Finset.mem_of_mem_erase hvb))
          (Finset.mem_erase.mp hvb).1 (targ ⟨a.1, ha⟩) (htargW _) hva
      · exact Finset.disjoint_left.mp hBdisj (by simpa [origIdx, ha] using hva)
          (by simpa [origIdx, hb] using hvb)
    · rcases Finset.mem_union.mp hva with hva | hva
      · exact hQ_notB ⟨a.1, ha⟩ v (List.mem_toFinset.mp (Finset.mem_of_mem_erase hva))
          (Finset.mem_erase.mp hva).1 _ (List.mem_toFinset.mp (Finset.mem_sdiff.mp (unmEmb _).2).1) hvb
      · exact Finset.disjoint_left.mp hBdisj (by simpa [origIdx, ha] using hva)
          (by simpa [origIdx, hb] using hvb)
    · rcases Finset.mem_union.mp hvb with hvb | hvb
      · exact hQ_notB ⟨b.1, hb⟩ v (List.mem_toFinset.mp (Finset.mem_of_mem_erase hvb))
          (Finset.mem_erase.mp hvb).1 _ (List.mem_toFinset.mp (Finset.mem_sdiff.mp (unmEmb _).2).1) hva
      · exact Finset.disjoint_left.mp hBdisj (by simpa [origIdx, ha] using hva)
          (by simpa [origIdx, hb] using hvb)
    · exact Finset.disjoint_left.mp hBdisj (by simpa [origIdx, ha] using hva)
        (by simpa [origIdx, hb] using hvb)
  -- Joining edges from `M`'s clique edges between `origIdx a` and `origIdx b`.
  have hjoin_ex : ∀ a b : Fin (X.card + δ), a ≠ b →
      ∃ j : Fin G.m, ∃ u ∈ br a, ∃ v ∈ br b, Joins (G.edge j) u v := by
    intro a b hab
    have horig_ne : origIdx a ≠ origIdx b := fun h => hab (horig_inj h)
    have hlt1 := hW_lt _ (horigW a)
    have hlt2 := hW_lt _ (horigW b)
    have hedge : (min (origIdx a) (origIdx b), max (origIdx a) (origIdx b)) ∈ (completeGraph h).edges :=
      mem_completeGraph_edges_iff.mpr ⟨by omega, by omega⟩
    obtain ⟨idxE, hidxE, hje⟩ := List.getElem_of_mem hedge
    obtain ⟨heG, u, hu, v, hv, hjoin⟩ := hMod.2.2.2.2.2 ⟨idxE, hidxE⟩
    have hje' : (completeGraph h).edge ⟨idxE, hidxE⟩ = _ := hje
    rw [hje'] at hu hv
    have hsub_br : ∀ c : Fin (X.card + δ), (M.branch.getD (origIdx c) []).toFinset ⊆ br c := by
      intro c; dsimp only [br, origIdx]; split_ifs with hc
      · exact Finset.subset_union_right
      · exact Finset.Subset.rfl
    by_cases hcmp : origIdx a ≤ origIdx b
    · rw [min_eq_left hcmp, max_eq_right hcmp] at hu hv
      exact ⟨⟨_, heG⟩, u, hsub_br a (List.mem_toFinset.mpr hu),
        v, hsub_br b (List.mem_toFinset.mpr hv), hjoin⟩
    · rw [min_eq_right (by omega), max_eq_left (by omega)] at hu hv
      exact ⟨⟨_, heG⟩, v, hsub_br a (List.mem_toFinset.mpr hv),
        u, hsub_br b (List.mem_toFinset.mpr hu), hjoin.symm⟩
  choose jEdge hjEdge using hjoin_ex
  -- Assemble `SinglyNamedClique G X δ`!
  refine ⟨⟨fun k => (Q k).start, fun k => (Q k).start_mem, hstart_inj,
    br, tEdges, htEdges, hbr_disj, ?_, ?_, jEdge, hjEdge⟩⟩
  · intro k
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, br, k.2, ↓reduceDIte, Finset.mem_union]
    constructor
    · rintro ⟨hx1 | hx2, hxX⟩
      · obtain ⟨k', hk'⟩ := hstart_surj x hxX
        by_contra hne
        have hk_ne : k ≠ k' := fun h => hne (h ▸ hk'.symm)
        exact hQdisj k k' hk_ne x (List.mem_toFinset.mp (Finset.mem_of_mem_erase hx1))
          (hk' ▸ (Q k').walk.start_mem_support)
      · exact absurd hxX (Finset.disjoint_left.mp (hW_disjX _ (htargW k)) hx2)
    · rintro rfl
      refine ⟨Or.inl ?_, (Q k).start_mem⟩
      refine Finset.mem_erase.mpr ⟨?_, List.mem_toFinset.mpr (Q k).walk.start_mem_support⟩
      intro heq
      have hrepB := hrep_mem_B (targ k) (htargW k)
      rw [htargEq k, ← heq] at hrepB
      exact Finset.disjoint_left.mp (hW_disjX _ (htargW k)) hrepB (Q k).start_mem
  · intro j
    ext x
    have hnot : ¬ X.card + j.1 < X.card := by omega
    simp only [Finset.mem_inter, br, hnot, ↓reduceDIte, Finset.notMem_empty, iff_false, not_and]
    intro hxB hxX
    have hiW := List.mem_toFinset.mp (Finset.mem_sdiff.mp (unmEmb ⟨X.card + j.1 - X.card, by omega⟩).2).1
    exact Finset.disjoint_left.mp (hW_disjX _ hiW) hxB hxX

/-- **`[KPS, Lemma 8.1]` (mathematical statement):**
Let `G` be a valid graph, `X ⊆ V(G)`, `δ : ℕ`, `h ≥ 3|X| + δ`, and `M` a `K_h`-minor model in `G`
such that no separation `(A, B)` of `G` of order `< |X|` has `X ⊆ A` and `M.branchSet i ∩ A = ∅`
for any `i < h`. Then:
1. `G` admits a `SinglyNamedClique G X δ` (with spanning branch trees and original joining edges);
2. the `(X, δ)`-folio of `G` is generic (`IsGenericFolio G X δ`); and
3. every row `R : Row X` of detail at most `δ` admits an explicit `RowTreeModel G R`. -/
theorem kps_lemma_8_1 {G : Graph} (hG : G.IsValid)
    {X : Finset ℕ} (hX : X ⊆ Finset.range G.n) {δ h : ℕ}
    (hh : 3 * X.card + δ ≤ h) {M : MinorModel} (hM : IsWellLinkedClique G X h M) :
    Nonempty (SinglyNamedClique G X δ) ∧
    IsGenericFolio G X δ ∧
    ∀ R : Row X, R.detail ≤ δ → Nonempty (RowTreeModel G R) := by
  obtain ⟨W, hW_nd, hW_len, hW_sub, hPaths⟩ := kps_lemma_8_1_witnessingClique hG hX hh hM
  have hW_lt : ∀ i ∈ W, i < h := fun i hi =>
    List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take (hW_sub i hi))).1
  have hW_disjX : ∀ i ∈ W, Disjoint (M.branch.getD i []).toFinset X := fun i hi =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take (hW_sub i hi))).2
  obtain ⟨C⟩ := singlyNamedClique_of_witnessingPaths hG hX hM.1 hW_nd hW_len hW_lt hW_disjX hPaths
  exact ⟨⟨C⟩, C.isGenericFolio, fun R hdet => ⟨C.rowTreeModel R hdet⟩⟩

end

end MinorDecomp
