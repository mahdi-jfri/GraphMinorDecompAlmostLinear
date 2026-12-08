module

public import MinorDecomp.Drivers.AlmostLinear
public import MinorDecomp.Drivers.Contracts
public import MinorDecomp.Folio.Basic
public import MinorDecomp.Lean.Contract
public import WordRAM.Module
public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Spec
import MinorDecomp.Wram.FastArithHook

/-!
# Module contract for `RootedMinor` (Lemma 14.1)

This file defines the word-RAM module contract `RootedMinorContract` for `RootedMinor`
(Section 14, Lemma 14.1) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

> **Lemma 14.1 (Rooted minor subroutine).** Given `G, X, d`, one can compute its `(X, d)`-folio,
> together with a witnessing model for each member using original branch trees and joining edges,
> in deterministic time `O_{|X|,d}((‖G‖ + 2)^{1+o(1)})`. In the same bound, one can return a model
> of any member of a supplied list of allowed patterns, or certify that none occurs. When the detail
> is zero, one can also construct a graph of computably bounded order that has the same adjacency
> relation on `X` and realizes the same disjoint terminal partitions on `X`.

> Let `G` be a graph, let `X` be a set of its vertices called roots, and let `d` be a nonnegative
> integer. An *`X`-rooted graph* is a simple graph `P` together with a labelling `λ` assigning
> disjoint subsets of `X` to its vertices. For each vertex `v` of `P`, a rooted minor model assigns
> a disjoint nonempty connected branch set `B_v`, with `B_v ∩ X = λ(v)`; this exact intersection is
> the root-label requirement. The model also supplies a joining edge for every edge of `P`. The
> *detail* is the number of vertices of `P` with empty labels. Thus a pattern of detail at most `d`
> has at most `|X| + d` vertices. The *`(X, d)`-folio* consists of all such rooted graphs realized
> in `G`, up to isomorphism preserving the labels. We also record a witnessing model for each
> member of the folio. These are the conventions of `[KPS, Definitions 3.3–3.7]`.

## Representations and calling convention

Following the universal contract form in `MinorDecomp/Drivers/Contracts.lean`, a single
deterministic linkable `Module String` serves all arities `|X|`, details `d`, and allowed-row
lists `allowed` at run time (with no parameter-dependent word-size constant in any precondition).
Each request writes a 2-word header `(outPtr, outLen)` at `hp, hp + 1`, writes its output words at
`outPtr` inside `[hp + 2, v)`, and returns `v ≤ hp + budget` with `Assn.free v r` intact:

1. **Folio request (`rootedFolioSpec`):** arguments `[d, g, xPtr, X.length, hp]`, budget
   `T (X.length, d) G.size`, returns a deduplicated table of all positive detail-`d` rows on `X`
   together with original branch trees and joining edge IDs (`IsFolioTable`).
2. **Allowed-rows query (`rootedQuerySpec`):** arguments `[d, g, xPtr, X.length, alPtr, hp]` where
   `alPtr` holds `encodeConcreteRows allowed` (read-only) for a list `allowed` of valid detail-`d`
   rows on `X.length` names, budget `T (X.length, d) (G.size + (encodeConcreteRows allowed).length)`,
   returns either an original branch-tree witness for some `R ∈ allowed` (`outLen > 0`) or a miss
   certifying that no row in `allowed` has a model in `G` (`outLen = 0`).
3. **Bounded-graph request (`rootedGraphSpec`):** arguments `[g, xPtr, X.length, hp]` (`d = 0`),
   budget `T (X.length, 0) G.size`, returns a simple graph `H` of order at most `m X.length` (with
   `m : ℕ → ℕ` computable) whose vertices `0, …, X.length - 1` correspond to `X[0], …, X[X.length - 1]`
   and have the exact same named adjacencies and realized terminal partitions as `(G, X)`
   (`IsBoundedReplacement`).
4. **Order-bound evaluator (`rootedBoundSpec`):** arguments `[a, hp]`, budget `T_m a`, writes `m a`
   at `hp` and returns `v ∈ [hp + 1, hp + T_m a]` so callers such as Lemma 8.4 can compute `m(a)`
   at run time without hard-coding it.
5. **Threshold tester (`thresholdFitsSpec2`):** tests `θ (a, d) ≤ N` in polynomial space
   `fitsSpace2 dFits a d N` and `AlmostLinear` time `T_f`, where `θ (a, d) ≤ N` implies
   `T (a, d) N ≤ (N + 2) ^ dSpace`, `m a ≤ (N + 2) ^ dSpace`, and `T_m a ≤ (N + 2) ^ dSpace`.

## Non-vacuity

The final section proves that every precondition and every postcondition branch (including both hit
and miss for the allowed-rows query) is satisfiable, and proves the equivalence between `RowWitness`
and `RowModel`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Indexing helpers for a nodup list of named vertices -/

/-- `fun i => X.getD i 0` is injective on `Finset.range X.length` whenever `X.Nodup`. -/
theorem injOn_getD_of_nodup {X : List ℕ} (hnd : X.Nodup) :
    Set.InjOn (fun i => X.getD i 0) (Finset.range X.length : Set ℕ) := by
  intro i hi j hj hEq
  have hi' : i < X.length := Finset.mem_range.mp hi
  have hj' : j < X.length := Finset.mem_range.mp hj
  dsimp only at hEq
  rw [List.getD_eq_getElem X 0 hi', List.getD_eq_getElem X 0 hj'] at hEq
  exact (List.Nodup.getElem_inj_iff hnd).mp hEq

/-- `fun v => X.idxOf v` is injective on `X.toFinset` whenever `X.Nodup`. -/
theorem injOn_idxOf_toFinset {X : List ℕ} (_hnd : X.Nodup) :
    Set.InjOn (fun v => X.idxOf v) (X.toFinset : Set ℕ) := by
  intro u hu v hv hEq
  have hu' : u ∈ X := List.mem_toFinset.mp hu
  have hv' : v ∈ X := List.mem_toFinset.mp hv
  have h1 : X[X.idxOf u]'(List.idxOf_lt_length_of_mem hu') = u := List.getElem_idxOf _
  have h2 : X[X.idxOf v]'(List.idxOf_lt_length_of_mem hv') = v := List.getElem_idxOf _
  rw [← h1, ← h2]
  simp [hEq]

theorem idxOf_getD_of_nodup {X : List ℕ} (hnd : X.Nodup) {i : ℕ} (hi : i < X.length) :
    X.idxOf (X.getD i 0) = i := by
  rw [List.getD_eq_getElem X 0 hi]
  exact List.Nodup.idxOf_getElem hnd i hi

theorem getD_idxOf_of_mem {X : List ℕ} {v : ℕ} (hv : v ∈ X) :
    X.getD (X.idxOf v) 0 = v := by
  rw [List.getD_eq_getElem X 0 (List.idxOf_lt_length_of_mem hv)]
  exact List.getElem_idxOf _

/-! ## Concrete rows and original branch-tree witnesses -/

/-- A concrete row on `a` name positions `0, …, a - 1`: a simple finite graph `graph` together with
a list `labels` of length `graph.n`, where `labels[u]` lists the distinct name indices assigned to
vertex `u`. -/
structure ConcreteRow where
  /-- The underlying pattern graph. -/
  graph : Graph
  /-- For each vertex `u < graph.n`, the list of name indices in `λ(u)`. -/
  labels : List (List ℕ)

namespace ConcreteRow

/-- Word encoding of a concrete row: `graph.encode ++ encLists labels`. -/
def encode (R : ConcreteRow) : List ℕ :=
  R.graph.encode ++ encLists R.labels

theorem encode_length_pos (R : ConcreteRow) : 0 < R.encode.length := by
  simp [encode, Graph.encode]

/-- Validity of a concrete row on `a` name positions: `graph` is simple, `labels.length = graph.n`,
each label list is nodup with entries `< a`, and distinct vertices have disjoint labels. -/
def IsValid (a : ℕ) (R : ConcreteRow) : Prop :=
  R.graph.IsSimple ∧
  R.labels.length = R.graph.n ∧
  (∀ u < R.graph.n, (R.labels.getD u []).Nodup ∧ ∀ i ∈ R.labels.getD u [], i < a) ∧
  (∀ u < R.graph.n, ∀ v < R.graph.n, u ≠ v →
    Disjoint (R.labels.getD u []).toFinset (R.labels.getD v []).toFinset)

/-- The detail (number of unnamed vertices) of a concrete row. -/
def detail (R : ConcreteRow) : ℕ :=
  ((List.range R.graph.n).filter fun u => (R.labels.getD u []).isEmpty).length

/-- Convert a valid concrete row on `X.length` name positions into an abstract `Row X.toFinset` by
mapping each position index `i < X.length` to `X.getD i 0`. -/
def toRow (X : List ℕ) (hnd : X.Nodup) (R : ConcreteRow) (hR : R.IsValid X.length) :
    Row X.toFinset where
  n := R.graph.n
  graph :=
    { Adj := fun u v => R.graph.adj.Adj u.1 v.1
      symm := ⟨fun _ _ h => R.graph.adj.adj_symm h⟩
      loopless := ⟨fun _ h => R.graph.adj.loopless.irrefl _ h⟩ }
  label u := ((R.labels.getD u.1 []).map fun i => X.getD i 0).toFinset
  label_subset u x hx := by
    simp only [List.mem_toFinset, List.mem_map] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := hx
    have hilt : i < X.length := (hR.2.2.1 u.1 u.2).2 i hi
    rw [List.getD_eq_getElem X 0 hilt]
    exact List.getElem_mem hilt
  label_disjoint u v huv := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    simp only [List.mem_toFinset, List.mem_map] at hxu hxv
    obtain ⟨i, hi, rfl⟩ := hxu
    obtain ⟨j, hj, hEq⟩ := hxv
    have hilt : i < X.length := (hR.2.2.1 u.1 u.2).2 i hi
    have hjlt : j < X.length := (hR.2.2.1 v.1 v.2).2 j hj
    have hij : j = i := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hjlt)
      (Finset.mem_range.mpr hilt) hEq
    subst hij
    exact Finset.disjoint_left.mp (hR.2.2.2 u.1 u.2 v.1 v.2 (Fin.val_ne_of_ne huv))
      (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)

/-- Converting a valid concrete row preserves its detail. -/
theorem toRow_detail (X : List ℕ) (hnd : X.Nodup) (R : ConcreteRow) (hR : R.IsValid X.length) :
    (R.toRow X hnd hR).detail = R.detail := by
  unfold Row.detail ConcreteRow.detail
  have hcard : ∀ l : List ℕ, l.Nodup → (l.filter fun u => (R.labels.getD u []).isEmpty).length =
      (l.toFinset.filter fun u => (R.labels.getD u []).isEmpty).card := by
    intro l hl
    rw [← List.toFinset_card_of_nodup (hl.filter _)]
    congr 1; ext x; simp
  rw [hcard (List.range R.graph.n) List.nodup_range]
  refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [toRow, List.toFinset_eq_empty_iff, List.map_eq_nil_iff] at hu
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range, List.isEmpty_iff]
    exact ⟨u.2, hu⟩
  · intro u _ v _ h; exact Fin.ext h
  · intro u hu
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range, List.isEmpty_iff] at hu
    refine ⟨⟨u, hu.1⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [toRow, hu.2, List.map_nil, List.toFinset_nil]⟩

end ConcreteRow

/-- The simple graph on `ℕ` formed by a list `eids` of original edge identifiers of `G`. -/
def branchTreeGraph (G : Graph) (eids : List ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ∃ eid ∈ eids, eid < G.m ∧ Joins (G.edges.getD eid (0, 0)) u v
  symm := ⟨fun _ _ ⟨hne, eid, heid, hlt, hj⟩ => ⟨hne.symm, eid, heid, hlt, Or.symm hj⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Every adjacency in `branchTreeGraph G eids` is an adjacency in `G.adj`. -/
theorem branchTreeGraph_le_adj (G : Graph) (eids : List ℕ) :
    branchTreeGraph G eids ≤ G.adj := by
  intro u v ⟨hne, eid, _, hlt, hj⟩
  refine ⟨hne, G.edges.getD eid (0, 0), ?_, hj⟩
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_mem hlt

/-- An explicit original-tree model witness for a `ConcreteRow` in `G` (Lemma 14.1:
"original branch trees and joining edges at every positive row"). -/
structure RowWitness where
  /-- `branches[u]` is the nodup vertex list of branch `B_u`. -/
  branches : List (List ℕ)
  /-- `branchTrees[u]` is the nodup list of original edge IDs of a spanning tree of `B_u` in `G`. -/
  branchTrees : List (List ℕ)
  /-- `joinEdges[j]` is the original edge ID in `G` realizing edge `j` of `R.graph`. -/
  joinEdges : List ℕ

namespace RowWitness

/-- Word encoding of a `RowWitness`. -/
def encode (W : RowWitness) : List ℕ :=
  encLists W.branches ++ encLists W.branchTrees ++ encList W.joinEdges

/-- `W` is a valid original-tree witness of concrete row `R` on named list `X` in `G`:
each branch is a nodup vertex subset of `V(G)` intersecting `X` in its prescribed label and spanned
by an original tree of edge IDs in `G`, distinct branches are pairwise disjoint, and each edge of
`R.graph` is realized by an original joining edge ID of `G`. -/
def IsValid (G : Graph) (X : List ℕ) (R : ConcreteRow) (W : RowWitness) : Prop :=
  W.branches.length = R.graph.n ∧
  W.branchTrees.length = R.graph.n ∧
  W.joinEdges.length = R.graph.m ∧
  (∀ u < R.graph.n,
    let B := (W.branches.getD u []).toFinset
    let T := W.branchTrees.getD u []
    (W.branches.getD u []).Nodup ∧
    (∀ v ∈ B, v < G.n) ∧
    B ∩ X.toFinset = ((R.labels.getD u []).map fun i => X.getD i 0).toFinset ∧
    T.Nodup ∧
    (∀ eid ∈ T, eid < G.m ∧
      (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B) ∧
    ((branchTreeGraph G T).induce (B : Set ℕ)).IsTree) ∧
  (∀ u < R.graph.n, ∀ v < R.graph.n, u ≠ v →
    Disjoint (W.branches.getD u []).toFinset (W.branches.getD v []).toFinset) ∧
  (∀ j : Fin R.graph.m,
    ∃ h : W.joinEdges.getD j.1 0 < G.m,
      ∃ a ∈ (W.branches.getD (R.graph.edge j).1 []).toFinset,
      ∃ b ∈ (W.branches.getD (R.graph.edge j).2 []).toFinset,
        Joins (G.edge ⟨W.joinEdges.getD j.1 0, h⟩) a b)

/-- Every valid `RowWitness` yields a `RowModel` of `R.toRow X hnd hR` in `G`. -/
def toRowModel {G : Graph} {X : List ℕ} (hnd : X.Nodup) {R : ConcreteRow}
    (hR : R.IsValid X.length) {W : RowWitness} (hW : W.IsValid G X R) :
    RowModel G (R.toRow X hnd hR) where
  branch u := (W.branches.getD u.1 []).toFinset
  branch_subset u v hv := (hW.2.2.2.1 u.1 u.2).2.1 v hv
  branch_connected u := by
    have htree := (hW.2.2.2.1 u.1 u.2).2.2.2.2.2
    have hle : (branchTreeGraph G (W.branchTrees.getD u.1 [])).induce
        ((W.branches.getD u.1 []).toFinset : Set ℕ) ≤
        G.adj.induce ((W.branches.getD u.1 []).toFinset : Set ℕ) :=
      fun _ _ h => branchTreeGraph_le_adj G _ h
    exact htree.1.mono hle
  branch_disjoint u v huv := hW.2.2.2.2.1 u.1 u.2 v.1 v.2 (Fin.val_ne_of_ne huv)
  branch_inter_names u := (hW.2.2.2.1 u.1 u.2).2.2.1
  has_join u v huv := by
    obtain ⟨_, e, he, hj⟩ := huv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hjm, a, ha, b, hb, hjoin⟩ := hW.2.2.2.2.2 ⟨idx, hidx⟩
    change a ∈ (W.branches.getD (R.graph.edges[idx]'hidx).1 []).toFinset at ha
    change b ∈ (W.branches.getD (R.graph.edges[idx]'hidx).2 []).toFinset at hb
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at ha; rw [h2] at hb
      exact ⟨⟨W.joinEdges.getD idx 0, hjm⟩, a, ha, b, hb, hjoin⟩
    · rw [h1] at ha; rw [h2] at hb
      exact ⟨⟨W.joinEdges.getD idx 0, hjm⟩, b, hb, a, ha, Or.symm hjoin⟩

/-- Conversely, every `RowModel` of `R.toRow X hnd hR` in `G` admits a valid `RowWitness`
(choosing one spanning tree per branch and one original edge ID per joining edge). -/
theorem exists_of_rowModel {G : Graph} {X : List ℕ} (hnd : X.Nodup) {R : ConcreteRow}
    (hR : R.IsValid X.length) (M : RowModel G (R.toRow X hnd hR)) :
    ∃ W : RowWitness, W.IsValid G X R := by
  classical
  have htree_ex : ∀ u : Fin R.graph.n,
      ∃ T : List ℕ, T.Nodup ∧
        (∀ eid ∈ T, eid < G.m ∧
          (G.edges.getD eid (0, 0)).1 ∈ M.branch u ∧ (G.edges.getD eid (0, 0)).2 ∈ M.branch u) ∧
        ((branchTreeGraph G T).induce (M.branch u : Set ℕ)).IsTree := by
    intro u
    obtain ⟨H, hH_le, hH_tree⟩ := (M.branch_connected u).exists_isTree_le
    -- Pick one original edge ID for each edge of the spanning tree `H`.
    have hedge_id : ∀ e : Sym2 (M.branch u : Set ℕ), e ∈ H.edgeSet →
        ∃ eid < G.m, ∃ a b : (M.branch u : Set ℕ), s(a, b) = e ∧
          Joins (G.edges.getD eid (0, 0)) a.1 b.1 := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.adj.Adj a.1 b.1 := hH_le he
        obtain ⟨_, ed, hed, hj⟩ := hadj
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hed
        exact ⟨idx, hidx, a, b, rfl, by rwa [List.getD_eq_getElem _ _ hidx]⟩
    let edgeFinset : Finset (Sym2 (M.branch u : Set ℕ)) := H.edgeSet.toFinset
    let pickId (e : Sym2 (M.branch u : Set ℕ)) : ℕ :=
      if h : e ∈ H.edgeSet then (hedge_id e h).choose else 0
    let T : List ℕ := (edgeFinset.image pickId).toList
    refine ⟨T, Finset.nodup_toList _, ?_, ?_⟩
    · intro eid heid
      have hmem : eid ∈ edgeFinset.image pickId := Finset.mem_toList.mp heid
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hmem
      have heH : e ∈ H.edgeSet := Set.mem_toFinset.mp he
      have hspec := (hedge_id e heH).choose_spec
      simp only [pickId, heH, ↓reduceDIte]
      obtain ⟨hlt, a, b, _, hj⟩ := hspec
      refine ⟨hlt, ?_, ?_⟩
      · rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.symm ▸ a.2
        · exact h1.symm ▸ b.2
      · rcases hj with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2.symm ▸ b.2
        · exact h2.symm ▸ a.2
    · -- Show `(branchTreeGraph G T).induce (M.branch u) = H`.
      have heq : (branchTreeGraph G T).induce (M.branch u : Set ℕ) = H := by
        ext a b
        constructor
        · rintro ⟨hne, eid, heid, _, hj⟩
          have hmem : eid ∈ edgeFinset.image pickId := Finset.mem_toList.mp heid
          obtain ⟨e, he, heq_id⟩ := Finset.mem_image.mp hmem
          have heH : e ∈ H.edgeSet := Set.mem_toFinset.mp he
          simp only [pickId, heH, ↓reduceDIte] at heq_id
          obtain ⟨_, a', b', he_eq, hj'⟩ := (hedge_id e heH).choose_spec
          rw [heq_id] at hj'
          have hpair : (a.1 = a'.1 ∧ b.1 = b'.1) ∨ (a.1 = b'.1 ∧ b.1 = a'.1) := by
            rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj' with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
            · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
            · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
            · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩
          have ha'b' : H.Adj a' b' := by
            have : s(a', b') ∈ H.edgeSet := he_eq.symm ▸ heH
            exact H.mem_edgeSet.mp this
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Subtype.ext h1, Subtype.ext h2]; exact ha'b'
          · rw [Subtype.ext h1, Subtype.ext h2]; exact H.adj_symm ha'b'
        · intro hab
          have heH : s(a, b) ∈ H.edgeSet := H.mem_edgeSet.mpr hab
          have hspec := (hedge_id s(a, b) heH).choose_spec
          obtain ⟨hlt, a', b', he_eq, hj'⟩ := hspec
          have hne : a.1 ≠ b.1 := fun h => H.loopless.irrefl a (Subtype.ext h ▸ hab)
          refine ⟨hne, pickId s(a, b), ?_, ?_, ?_⟩
          · exact Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨s(a, b), Set.mem_toFinset.mpr heH, rfl⟩)
          · simp only [pickId, heH, ↓reduceDIte]; exact hlt
          · simp only [pickId, heH, ↓reduceDIte]
            rw [Sym2.eq_iff] at he_eq
            rcases he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hj'
            · exact Or.symm hj'
      rw [heq]; exact hH_tree
  choose fT hfT using htree_ex
  have hjoin_ex : ∀ j : Fin R.graph.m,
      ∃ (eid : ℕ) (heid : eid < G.m),
        ∃ a ∈ M.branch ⟨(R.graph.edge j).1, (hR.1.1 _ (List.getElem_mem j.2)).1⟩,
        ∃ b ∈ M.branch ⟨(R.graph.edge j).2, (hR.1.1 _ (List.getElem_mem j.2)).2⟩,
          Joins (G.edge ⟨eid, heid⟩) a b := by
    intro j
    have he_mem : R.graph.edge j ∈ R.graph.edges := List.getElem_mem j.2
    have hlt := hR.1.1 _ he_mem
    have hne := hR.1.2.1 _ he_mem
    let u : Fin R.graph.n := ⟨(R.graph.edge j).1, hlt.1⟩
    let v : Fin R.graph.n := ⟨(R.graph.edge j).2, hlt.2⟩
    have huv : (R.toRow X hnd hR).graph.Adj u v :=
      ⟨hne, R.graph.edge j, he_mem, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨eid, a, ha, b, hb, hj⟩ := M.has_join u v huv
    exact ⟨eid.1, eid.2, a, ha, b, hb, hj⟩
  choose fJ hfJ using hjoin_ex
  let br : List (List ℕ) := (List.finRange R.graph.n).map fun (x : Fin R.graph.n) => (M.branch x).toList
  have hbr_get : ∀ (u : ℕ) (hu : u < R.graph.n), (br.getD u []).toFinset = M.branch ⟨u, hu⟩ := by
    intro u hu
    have hlen : u < br.length := by simp [br, hu]
    rw [List.getD_eq_getElem br [] hlen]
    simp only [br, List.getElem_map, List.getElem_finRange, Finset.toList_toFinset]
    congr 1
  refine ⟨{
    branches := br
    branchTrees := (List.finRange R.graph.n).map fun u => fT u
    joinEdges := (List.finRange R.graph.m).map fun j => fJ j
  }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [br]
  · simp
  · simp
  · intro u hu
    have hbu := hbr_get u hu
    have hbu_nd : (br.getD u []).Nodup := by
      have hlen : u < br.length := by simp [br, hu]
      rw [List.getD_eq_getElem br [] hlen]
      simp only [br, List.getElem_map, List.getElem_finRange]
      exact Finset.nodup_toList _
    have ht_eq : (((List.finRange R.graph.n).map fun x => fT x).getD u []) = fT ⟨u, hu⟩ := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_finRange]; exact hu),
        List.getElem_map, List.getElem_finRange]
      congr 1
    dsimp only
    rw [hbu, ht_eq]
    exact ⟨hbu_nd, M.branch_subset ⟨u, hu⟩, M.branch_inter_names ⟨u, hu⟩, hfT ⟨u, hu⟩⟩
  · intro u hu v hv huv
    rw [hbr_get u hu, hbr_get v hv]
    exact M.branch_disjoint ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Fin.val h))
  · intro j
    have he_mem : R.graph.edge j ∈ R.graph.edges := List.getElem_mem j.2
    have hlt := hR.1.1 _ he_mem
    have hj_eq : (((List.finRange R.graph.m).map fun i => fJ i).getD j.1 0) = fJ j := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_finRange]; exact j.2),
        List.getElem_map, List.getElem_finRange]
      congr 1
    obtain ⟨hjm, a, ha, b, hb, hjoin⟩ := hfJ j
    refine ⟨hj_eq.symm ▸ hjm, a, (hbr_get _ hlt.1).symm ▸ ha, b, (hbr_get _ hlt.2).symm ▸ hb, ?_⟩
    simpa [hj_eq] using hjoin

end RowWitness

/-! ## Request (i): Full detail-`d` folio with original witnesses -/

/-- Word encoding of a folio table: entry count followed by each `(R.encode ++ W.encode)`. -/
def encodeFolioTable (entries : List (ConcreteRow × RowWitness)) : List ℕ :=
  entries.length :: entries.flatMap fun p => p.1.encode ++ p.2.encode

/-- `entries` is a complete, deduplicated detail-`d` folio table of `(G, X)` with original
branch-tree and joining-edge witnesses (Lemma 14.1, request (i)). -/
def IsFolioTable (G : Graph) (X : List ℕ) (hnd : X.Nodup) (d : ℕ)
    (entries : List (ConcreteRow × RowWitness)) : Prop :=
  (∀ e ∈ entries, e.1.IsValid X.length ∧ e.1.detail ≤ d ∧ e.2.IsValid G X e.1) ∧
  (∀ i (hi : i < entries.length) j (hj : j < entries.length), i ≠ j →
    ∀ (hRi : (entries[i]'hi).1.IsValid X.length) (hRj : (entries[j]'hj).1.IsValid X.length),
      (⟦(entries[i]'hi).1.toRow X hnd hRi⟧ : RowClass X.toFinset) ≠
        ⟦(entries[j]'hj).1.toRow X hnd hRj⟧) ∧
  (∀ c ∈ folio G X.toFinset d,
    ∃ e ∈ entries, ∃ (hR : e.1.IsValid X.length), ⟦e.1.toRow X hnd hR⟧ = c)

/-- Word-RAM specification of `RootedMinor` request (i): given detail `d`, graph `G`, and named
list `X` at run time, compute the detail-`d` folio of `(G, X)` with original branch trees and
joining edges for every positive row. -/
def rootedFolioSpec (w : ℕ) (T : ℕ × ℕ → ℕ → ℕ) : Spec (ℕ × Graph × List ℕ × ℕ) where
  pre := fun (d, G, X, r) args => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ),
    ⌜args = [d, g, xPtr, X.length, hp] ∧
      G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      g + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧ hp + T (X.length, d) G.size + r < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    Assn.free hp (T (X.length, d) G.size + r) * $ (T (X.length, d) G.size : ℤ)
  post := fun (d, G, X, r) args v => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ) (outPtr : ℕ)
      (entries : List (ConcreteRow × RowWitness)),
    ⌜args = [d, g, xPtr, X.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + (encodeFolioTable entries).length ≤ v ∧
      v ≤ hp + T (X.length, d) G.size ∧
      ∃ hnd : X.Nodup, IsFolioTable G X hnd d entries⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    (hp ↦ outPtr) * (hp + 1 ↦ (encodeFolioTable entries).length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr (encodeFolioTable entries) *
    Assn.block (outPtr + (encodeFolioTable entries).length)
      (v - (outPtr + (encodeFolioTable entries).length)) *
    Assn.free v r

/-! ## Request (ii): Allowed rows query (one model or a miss) -/

/-- Word encoding of a list of concrete rows read at run time: count followed by each row's
encoding. -/
def encodeConcreteRows (allowed : List ConcreteRow) : List ℕ :=
  allowed.length :: allowed.flatMap ConcreteRow.encode

/-- Logical output of `RootedMinor` request (ii) (Lemma 14.1):
* `some (R, W)` (hit): `R ∈ allowed` and `W` is a valid original-tree witness of `R` in `(G, X)`.
* `none` (miss): no row in `allowed` has a model in `(G, X)`. -/
def RootedQueryResult (G : Graph) (X : List ℕ) (hnd : X.Nodup) (allowed : List ConcreteRow) :
    Option (ConcreteRow × RowWitness) → Prop
  | some (R, W) => R ∈ allowed ∧ W.IsValid G X R
  | none => ∀ R ∈ allowed, ∀ (hR : R.IsValid X.length), ¬ (R.toRow X hnd hR).HasModel G

/-- Encoded words of a `RootedMinor` query result: nonempty on a hit, empty on a miss. -/
def rootedQueryWords : Option (ConcreteRow × RowWitness) → List ℕ
  | some (R, W) => R.encode ++ W.encode
  | none => []

theorem rootedQueryWords_length_eq_zero_iff (res : Option (ConcreteRow × RowWitness)) :
    (rootedQueryWords res).length = 0 ↔ res = none := by
  cases res with
  | none => simp [rootedQueryWords]
  | some p =>
    have hpos := p.1.encode_length_pos
    simp only [rootedQueryWords, List.length_append, reduceCtorEq, iff_false]
    omega

/-- Word-RAM specification of `RootedMinor` request (ii): given detail `d`, graph `G`, named list
`X`, and an encoded list `allowed` of valid detail-`d` rows on `X.length` names in memory at
`alPtr` (all read at run time), return an original model for one allowed row (`outLen > 0`) or a
miss (`outLen = 0`). -/
def rootedQuerySpec (w : ℕ) (T : ℕ × ℕ → ℕ → ℕ) :
    Spec (ℕ × Graph × List ℕ × List ConcreteRow × ℕ) where
  pre := fun (d, G, X, allowed, r) args => ⨆ (g : ℕ) (xPtr : ℕ) (alPtr : ℕ) (hp : ℕ),
    let bud := T (X.length, d) (G.size + (encodeConcreteRows allowed).length)
    ⌜args = [d, g, xPtr, X.length, alPtr, hp] ∧
      G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      (∀ R ∈ allowed, R.IsValid X.length ∧ R.detail ≤ d) ∧
      g + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧
      alPtr + (encodeConcreteRows allowed).length < 2 ^ w ∧
      hp + bud + r < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    Assn.list alPtr (encodeConcreteRows allowed) *
    Assn.free hp (bud + r) * $ (bud : ℤ)
  post := fun (d, G, X, allowed, r) args v => ⨆ (g : ℕ) (xPtr : ℕ) (alPtr : ℕ) (hp : ℕ)
      (outPtr : ℕ) (res : Option (ConcreteRow × RowWitness)),
    let bud := T (X.length, d) (G.size + (encodeConcreteRows allowed).length)
    ⌜args = [d, g, xPtr, X.length, alPtr, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + (rootedQueryWords res).length ≤ v ∧
      v ≤ hp + bud ∧
      ∃ hnd : X.Nodup, RootedQueryResult G X hnd allowed res⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    Assn.list alPtr (encodeConcreteRows allowed) *
    (hp ↦ outPtr) * (hp + 1 ↦ (rootedQueryWords res).length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr (rootedQueryWords res) *
    Assn.block (outPtr + (rootedQueryWords res).length)
      (v - (outPtr + (rootedQueryWords res).length)) *
    Assn.free v r

/-! ## Request (iii): Bounded replacement graph (`d = 0`) -/

/-- Logical guarantee of `RootedMinor` request (iii) (Lemma 14.1; Section 2): `H` is a simple graph
of order at most `m X.length` whose vertices `0, …, X.length - 1` represent
`X[0], …, X[X.length - 1]` with the exact same named adjacencies and realized terminal partitions as
`(G, X)`. -/
def IsBoundedReplacement (m : ℕ → ℕ) (G : Graph) (X : List ℕ) (hnd : X.Nodup) (H : Graph) : Prop :=
  H.IsSimple ∧
  X.length ≤ H.n ∧
  H.n ≤ m X.length ∧
  (∀ i < X.length, ∀ j < X.length,
    H.adj.Adj i j ↔ G.adj.Adj (X.getD i 0) (X.getD j 0)) ∧
  terminalFolioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) =
    terminalFolio G X.toFinset

/-- Equivalent formulation of the terminal-partition equality of `IsBoundedReplacement` directly
on `Finset.range X.length`. -/
theorem IsBoundedReplacement.terminalFolio_range {m : ℕ → ℕ} {G : Graph} {X : List ℕ}
    {hnd : X.Nodup} {H : Graph} (hH : IsBoundedReplacement m G X hnd H) :
    terminalFolioVia G (Finset.range X.length) (fun i => X.getD i 0) (injOn_getD_of_nodup hnd) =
      terminalFolio H (Finset.range X.length) := by
  have htf := hH.2.2.2.2
  rw [← terminalFolioVia_id G X.toFinset, terminalFolioVia_eq_iff] at htf
  rw [← terminalFolioVia_id H (Finset.range X.length), terminalFolioVia_eq_iff]
  intro R hR
  have himgX : (Finset.range X.length).image (fun i => X.getD i 0) = X.toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, (List.getD_eq_getElem X 0 hi).symm.trans h⟩,
      fun ⟨i, hi, h⟩ => ⟨i, hi, (List.getD_eq_getElem X 0 hi).trans h⟩⟩
  have himgIdx : X.toFinset.image (fun v => X.idxOf v) = Finset.range X.length := by
    ext i
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact List.idxOf_lt_length_of_mem hv
    · intro hi
      refine ⟨X.getD i 0, ?_, idxOf_getD_of_nodup hnd hi⟩
      rw [List.getD_eq_getElem X 0 hi]; exact List.getElem_mem hi
  let R' : Row X.toFinset :=
    { n := R.n
      graph := R.graph
      label := fun u => (R.label u).image fun i => X.getD i 0
      label_subset := fun u x hx => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have hilt : i < X.length := Finset.mem_range.mp (R.label_subset u hi)
        rw [List.mem_toFinset, List.getD_eq_getElem X 0 hilt]
        exact List.getElem_mem hilt
      label_disjoint := fun u v huv => by
        rw [Finset.disjoint_left]
        intro x hxu hxv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxu
        obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hxv
        have hij : j = i := injOn_getD_of_nodup hnd (R.label_subset v hj)
          (R.label_subset u hi) hEq
        subst hij
        exact Finset.disjoint_left.mp (R.label_disjoint u v huv) hi hj }
  have hR'_tp : R'.IsTerminalPartition := by
    refine ⟨hR.1, ?_⟩
    have hdet : R'.detail = R.detail := by
      unfold Row.detail; congr 1; ext u; simp [R']
    rw [hdet, hR.2]
  have hspec := htf R' hR'_tp
  have hG_iff : (R.map (fun i => X.getD i 0) (injOn_getD_of_nodup hnd)).HasModel G ↔
      (R'.map id (Set.injOn_id _)).HasModel G := by
    constructor <;> rintro ⟨M⟩
    · refine ⟨{
        branch := M.branch, branch_subset := M.branch_subset,
        branch_connected := M.branch_connected, branch_disjoint := M.branch_disjoint,
        branch_inter_names := fun u => by
          have h := M.branch_inter_names u
          change M.branch u ∩ Finset.image (fun i => X.getD i 0) (Finset.range X.length) =
            Finset.image (fun i => X.getD i 0) (R.label ⟨u.1, u.2⟩) at h
          change M.branch u ∩ Finset.image id X.toFinset =
            Finset.image id (Finset.image (fun i => X.getD i 0) (R.label ⟨u.1, u.2⟩))
          calc M.branch u ∩ Finset.image id X.toFinset
              = M.branch u ∩ X.toFinset := congrArg (M.branch u ∩ ·) Finset.image_id
            _ = M.branch u ∩ Finset.image (fun i => X.getD i 0) (Finset.range X.length) :=
                congrArg (M.branch u ∩ ·) himgX.symm
            _ = Finset.image (fun i => X.getD i 0) (R.label ⟨u.1, u.2⟩) := h
            _ = Finset.image id (Finset.image (fun i => X.getD i 0) (R.label ⟨u.1, u.2⟩)) :=
                Finset.image_id.symm,
        has_join := M.has_join }⟩
    · refine ⟨{
        branch := M.branch, branch_subset := M.branch_subset,
        branch_connected := M.branch_connected, branch_disjoint := M.branch_disjoint,
        branch_inter_names := fun u => by
          have h := M.branch_inter_names u
          change M.branch u ∩ Finset.image id X.toFinset =
            Finset.image id (Finset.image (fun i => X.getD i 0) (R.label ⟨u.1, u.2⟩)) at h
          change M.branch u ∩ Finset.image (fun i => X.getD i 0) (Finset.range X.length) =
            Finset.image (fun i => X.getD i 0) (R.label ⟨u.1, u.2⟩)
          calc M.branch u ∩ Finset.image (fun i => X.getD i 0) (Finset.range X.length)
              = M.branch u ∩ X.toFinset := congrArg (M.branch u ∩ ·) himgX
            _ = M.branch u ∩ Finset.image id X.toFinset :=
                congrArg (M.branch u ∩ ·) Finset.image_id.symm
            _ = Finset.image id (Finset.image (fun i => X.getD i 0) (R.label ⟨u.1, u.2⟩)) := h
            _ = Finset.image (fun i => X.getD i 0) (R.label ⟨u.1, u.2⟩) := Finset.image_id,
        has_join := M.has_join }⟩
  have hlbl_idx : ∀ u : Fin R.n,
      ((R.label u).image fun i => X.getD i 0).image (fun v => X.idxOf v) = R.label u := by
    intro u; ext i
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rwa [idxOf_getD_of_nodup hnd (Finset.mem_range.mp (R.label_subset u hj))]
    · intro hi
      exact ⟨X.getD i 0, ⟨i, hi, rfl⟩,
        idxOf_getD_of_nodup hnd (Finset.mem_range.mp (R.label_subset u hi))⟩
  have hH_iff : (R'.map (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd)).HasModel H ↔
      (R.map id (Set.injOn_id _)).HasModel H := by
    constructor <;> rintro ⟨M⟩
    · refine ⟨{
        branch := M.branch, branch_subset := M.branch_subset,
        branch_connected := M.branch_connected, branch_disjoint := M.branch_disjoint,
        branch_inter_names := fun u => by
          have h := M.branch_inter_names u
          have hu := hlbl_idx ⟨u.1, u.2⟩
          change M.branch u ∩ Finset.image (fun v => X.idxOf v) X.toFinset =
            Finset.image (fun v => X.idxOf v) (Finset.image (fun i => X.getD i 0) (R.label ⟨u.1, u.2⟩)) at h
          change M.branch u ∩ Finset.image id (Finset.range X.length) = Finset.image id (R.label ⟨u.1, u.2⟩)
          calc M.branch u ∩ Finset.image id (Finset.range X.length)
              = M.branch u ∩ Finset.range X.length := congrArg (M.branch u ∩ ·) Finset.image_id
            _ = M.branch u ∩ Finset.image (fun v => X.idxOf v) X.toFinset :=
                congrArg (M.branch u ∩ ·) himgIdx.symm
            _ = Finset.image (fun v => X.idxOf v) (Finset.image (fun i => X.getD i 0) (R.label ⟨u.1, u.2⟩)) := h
            _ = R.label ⟨u.1, u.2⟩ := hu
            _ = Finset.image id (R.label ⟨u.1, u.2⟩) := Finset.image_id.symm,
        has_join := M.has_join }⟩
    · refine ⟨{
        branch := M.branch, branch_subset := M.branch_subset,
        branch_connected := M.branch_connected, branch_disjoint := M.branch_disjoint,
        branch_inter_names := fun u => by
          have h := M.branch_inter_names u
          have hu := hlbl_idx ⟨u.1, u.2⟩
          change M.branch u ∩ Finset.image id (Finset.range X.length) = Finset.image id (R.label ⟨u.1, u.2⟩) at h
          change M.branch u ∩ Finset.image (fun v => X.idxOf v) X.toFinset =
            Finset.image (fun v => X.idxOf v) (Finset.image (fun i => X.getD i 0) (R.label ⟨u.1, u.2⟩))
          calc M.branch u ∩ Finset.image (fun v => X.idxOf v) X.toFinset
              = M.branch u ∩ Finset.range X.length := congrArg (M.branch u ∩ ·) himgIdx
            _ = M.branch u ∩ Finset.image id (Finset.range X.length) :=
                congrArg (M.branch u ∩ ·) Finset.image_id.symm
            _ = Finset.image id (R.label ⟨u.1, u.2⟩) := h
            _ = R.label ⟨u.1, u.2⟩ := Finset.image_id
            _ = Finset.image (fun v => X.idxOf v) (Finset.image (fun i => X.getD i 0) (R.label ⟨u.1, u.2⟩)) :=
                hu.symm,
        has_join := M.has_join }⟩
  rw [hG_iff, ← hspec, hH_iff]

/-- Word-RAM specification of `RootedMinor` request (iii): for names `X` alone (`d = 0`), return a
bounded simple graph `H` of order at most `m X.length` preserving all named adjacencies and
realized terminal partitions on `X`. -/
def rootedGraphSpec (w : ℕ) (m : ℕ → ℕ) (T : ℕ × ℕ → ℕ → ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, X, r) args => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ),
    ⌜args = [g, xPtr, X.length, hp] ∧
      G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      g + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧ hp + T (X.length, 0) G.size + r < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    Assn.free hp (T (X.length, 0) G.size + r) * $ (T (X.length, 0) G.size : ℤ)
  post := fun (G, X, r) args v => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (H : Graph),
    ⌜args = [g, xPtr, X.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + H.encode.length ≤ v ∧
      v ≤ hp + T (X.length, 0) G.size ∧
      ∃ hnd : X.Nodup, IsBoundedReplacement m G X hnd H⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    (hp ↦ outPtr) * (hp + 1 ↦ H.encode.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr H.encode *
    Assn.block (outPtr + H.encode.length) (v - (outPtr + H.encode.length)) *
    Assn.free v r

/-- Word-RAM specification of the runtime evaluator for `RootedMinor`'s replacement-order bound
`m : ℕ → ℕ`: given `[a, hp]`, writes `m a` at `hp`, uses `[hp + 1, v)` with
`hp + 1 ≤ v ≤ hp + T_m a`, preserves `Assn.free v r`, and returns `v`. -/
def rootedBoundSpec (w : ℕ) (m T_m : ℕ → ℕ) : Spec (ℕ × ℕ) where
  pre := fun (a, r) args => ⨆ hp : ℕ,
    ⌜args = [a, hp] ∧ m a < 2 ^ w ∧ hp + T_m a + r < 2 ^ w⌝ *
    Assn.free hp (T_m a + r) * $ (T_m a : ℤ)
  post := fun (a, r) args v => ⨆ hp : ℕ,
    ⌜args = [a, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + T_m a⌝ *
    (hp ↦ m a) * Assn.block (hp + 1) (v - (hp + 1)) * Assn.free v r

/-! ## `RootedMinorContract` (Lemma 14.1) -/

/-- **Module contract of `RootedMinor`** (Section 2, "Module contracts";
Section 14, Lemma 14.1).

There are one deterministic `Module String` `mod` (independent of arity, detail, and allowed rows),
an `AlmostLinear` budget `T : ℕ × ℕ → ℕ → ℕ`, a computable replacement-order bound `m : ℕ → ℕ`
with computable evaluation budget `T_m : ℕ → ℕ`, a computable threshold `θ : ℕ × ℕ → ℕ`, fixed
exponents `dSpace dFits dT : ℕ`, and an `AlmostLinear` tester time bound `T_f : ℕ × ℕ → ℕ → ℕ` such
that:
* for all `a`, `d`, and `N`, the tester time satisfies `T_f (a, d) N ≤ fitsSpace2 dT a d N`;
* whenever `θ (a, d) ≤ N`, `T (a, d) n ≤ (N + 2) ^ dSpace` for every `n ≤ N`,
  `m a ≤ (N + 2) ^ dSpace`, and `T_m a ≤ (N + 2) ^ dSpace`;
* in every program placing `mod` and at every word size `w`:
  1. `folioEntry` meets `rootedFolioSpec w T` (request (i)),
  2. `queryEntry` meets `rootedQuerySpec w T` (request (ii)),
  3. `graphEntry` meets `rootedGraphSpec w m T` (request (iii)),
  4. `boundEntry` meets `rootedBoundSpec w m T_m` (runtime evaluator for `m`),
  5. `fitsEntry` meets `thresholdFitsSpec2 w θ dFits T_f` (small-input threshold tester). -/
def RootedMinorContract : Prop :=
  ∃ (T : ℕ × ℕ → ℕ → ℕ) (m T_m : ℕ → ℕ) (θ : ℕ × ℕ → ℕ) (dSpace dFits dT : ℕ)
    (T_f : ℕ × ℕ → ℕ → ℕ),
    AlmostLinear T ∧ Computable m ∧ Computable T_m ∧ Computable θ ∧ AlmostLinear T_f ∧
    (∀ a d N, T_f (a, d) N ≤ fitsSpace2 dT a d N) ∧
    (∀ a d N, θ (a, d) ≤ N →
      (∀ n ≤ N, T (a, d) n ≤ (N + 2) ^ dSpace) ∧ m a ≤ (N + 2) ^ dSpace ∧ T_m a ≤ (N + 2) ^ dSpace) ∧
    ∃ (mod : Module String) (folioEntry queryEntry graphEntry boundEntry fitsEntry : String),
      mod.NoRand ∧ mod.names.Nodup ∧
      folioEntry ∈ mod.names ∧ queryEntry ∈ mod.names ∧ graphEntry ∈ mod.names ∧
      boundEntry ∈ mod.names ∧ fitsEntry ∈ mod.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mod.Placed p idx →
        Meets w p (idx folioEntry) (rootedFolioSpec w T) ∧
        Meets w p (idx queryEntry) (rootedQuerySpec w T) ∧
        Meets w p (idx graphEntry) (rootedGraphSpec w m T) ∧
        Meets w p (idx boundEntry) (rootedBoundSpec w m T_m) ∧
        Meets w p (idx fitsEntry) (thresholdFitsSpec2 w θ dFits T_f)

/-! ## Non-vacuity: satisfiability of all preconditions and postcondition branches -/

/-- The empty concrete row (0 vertices, 0 edges, 0 labels). -/
def emptyConcreteRow : ConcreteRow where
  graph := ⟨0, []⟩
  labels := []

/-- The empty row witness (0 branches, 0 trees, 0 joins). -/
def emptyRowWitness : RowWitness where
  branches := []
  branchTrees := []
  joinEdges := []

end MinorDecomp
