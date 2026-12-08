module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Generalized Gallai's theorem and bounded-degree one-dimensional jumps (`[GSW, §§6.1–6.2]`)

This file formalizes the mathematical core of Sections 6.1 and 6.2 of Gorsky, Seweryn, and
Wiederrecht, *Polynomial bounds for the Graph Minor Structure Theorem* (`arXiv:2504.02532v1`):

* **Proposition 6.4 (`leaf_to_leaf_paths`, `[BHJ18]`):** Every finite subcubic tree with `p ≥ 2`
  leaves contains at least `⌊p / 2⌋` (hence `2 * |ℛ| ≥ p - 1`) pairwise vertex-disjoint
  leaf-to-leaf paths.
* **Theorem 6.3 (`gallai_generalization`, `GallaiGeneralization`):** For any finite graph `G`,
  family `𝒜` of vertex subsets of `G`, and `q : ℕ`, either there is an `𝒜`-linkage of size `q`, or
  there is `Z ⊆ V(G)` with `|Z| < 4q` such that every `𝒜`-path in `G - Z` has an endpoint in some
  `X ∈ 𝒜` with `X ∩ Z ≠ ∅`.
  The proof treats an `𝒜`-path `R` in `G - Z` that meets the maximal forest `F` and one that is
  disjoint from `F` but shares a set `X ∈ 𝒜` with a leaf of `F`.
* **Corollary 6.5 (`corollary_gg`, `CorollaryGG`):** For `q ≥ 1` and a sequence `𝒢 = (G_1, …, G_w)`
  of pairwise disjoint connected subgraphs of `G`, either there are `q` pairwise vertex-disjoint
  `𝒢`-jumps with endpoints in `2q` pairwise `𝒢`-independent graphs, or there exist `|Z| < 4q` and
  `|𝒴| < 12q` (`Z ∩ V(𝒢) ⊆ V(⋃ 𝒴)`) such that every `𝒢`-jump in `G - Z` has an endpoint in `⋃ 𝒴`.
* **Lemma 8.6 (`pp_jumps`, `PPjumps`):** When every `G_i` in `𝒢` has maximum degree at most `d ≥ 1`,
  either there is a subsequence `𝒢'` of `𝒢` with `q` pairwise vertex-disjoint `𝒢'`-jumps between
  `2q` pairwise `𝒢'`-independent graphs of `𝒢'`, or there exist `|Z| < 8q` and
  `|𝒴| < 16(d + 2)q` (`Z ∩ V(𝒢) ⊆ V(⋃ 𝒴)`) such that every `𝒢`-jump in `G - Z` has **both**
  endpoints in `⋃ 𝒴`.
-/

namespace MinorDecomp

namespace Wall

/-! ## Basic definitions: simple paths, finite subgraphs, `𝒜`-paths, and `𝒢`-jumps -/

@[expose] public section

variable {V : Type*}

/-- A simple path in a `SimpleGraph V`, represented as a nonempty duplicate-free list of vertices
where consecutive vertices are adjacent in `G`. -/
def IsSimplePath (G : SimpleGraph V) (P : List V) : Prop :=
  P ≠ [] ∧ P.Nodup ∧ ∀ (i : ℕ) (hi : i + 1 < P.length), G.Adj P[i] P[i + 1]

/-- The internal vertices of a path `P`: all vertices except the first and last. -/
def pathInner (P : List V) : List V :=
  P.tail.dropLast

/-- The set of endpoints (first and last vertex) of a path `P`. -/
def pathEnds (P : List V) : Set V :=
  {x | P.head? = some x ∨ P.getLast? = some x}

/-- A family of paths is pairwise vertex-disjoint. -/
def PairwiseDisjointPaths (ℛ : Finset (List V)) : Prop :=
  ∀ P ∈ ℛ, ∀ Q ∈ ℛ, P ≠ Q → ∀ x ∈ P, x ∉ Q

/-- A finite subgraph of `G : SimpleGraph V`, bundling its vertex finset and its edge relation
`adj ≤ G` supported on `verts`. -/
structure FinSubgraph (G : SimpleGraph V) where
  /-- The vertex set of the subgraph. -/
  verts : Finset V
  /-- The adjacency relation of the subgraph. -/
  adj : SimpleGraph V
  /-- Every edge of the subgraph is an edge of `G`. -/
  le : adj ≤ G
  /-- Every endpoint of an edge lies in `verts`. -/
  mem_of_adj : ∀ {u v : V}, adj.Adj u v → u ∈ verts

/-- A finite subgraph is connected if `adj` induces a connected graph on `verts` (in particular
`verts` is nonempty). -/
def FinSubgraph.IsConnected {G : SimpleGraph V} (H : FinSubgraph G) : Prop :=
  (H.adj.induce (H.verts : Set V)).Connected

/-- The degree of vertex `v` inside a finite subgraph `H`. -/
noncomputable def FinSubgraph.deg {G : SimpleGraph V} (H : FinSubgraph G) (v : V) : ℕ :=
  letI := Classical.decPred (H.adj.Adj v)
  (H.verts.filter (H.adj.Adj v)).card

/-- The set of degree-1 vertices (leaves) of a finite subgraph `H`. -/
noncomputable def FinSubgraph.leaves {G : SimpleGraph V} (H : FinSubgraph G) : Finset V :=
  H.verts.filter (fun v => H.deg v = 1)

/-- The set of degree-3 vertices of a finite subgraph `H`. -/
noncomputable def FinSubgraph.deg3Verts {G : SimpleGraph V} (H : FinSubgraph G) : Finset V :=
  H.verts.filter (fun v => H.deg v = 3)

/-- Every vertex of `H` has degree at most `d` in `H`. -/
def FinSubgraph.MaxDegAtMost {G : SimpleGraph V} (H : FinSubgraph G) (d : ℕ) : Prop :=
  ∀ v ∈ H.verts, H.deg v ≤ d

/-- The union `⋃ 𝒜` of a finite family `𝒜` of vertex finsets. -/
def unionFamily [DecidableEq V] (𝒜 : Finset (Finset V)) : Finset V :=
  𝒜.biUnion id

/-- An `𝒜`-path in `G` (`[GSW, §6.1]`): a simple path of length at least `1` (`≥ 2` vertices)
whose endpoints lie in `⋃ 𝒜`, whose internal vertices lie outside `⋃ 𝒜`, and whose two endpoints
do not both lie in any single set `X ∈ 𝒜`. -/
def IsFamilyPath [DecidableEq V] (G : SimpleGraph V) (𝒜 : Finset (Finset V)) (P : List V) : Prop :=
  IsSimplePath G P ∧ 2 ≤ P.length ∧
  ∃ u v : V, P.head? = some u ∧ P.getLast? = some v ∧
    u ∈ unionFamily 𝒜 ∧ v ∈ unionFamily 𝒜 ∧
    (∀ x ∈ pathInner P, x ∉ unionFamily 𝒜) ∧
    (∀ X ∈ 𝒜, ¬(u ∈ X ∧ v ∈ X))

/-- An `𝒜`-linkage in `G` (`[GSW, §6.1]`): a set of pairwise vertex-disjoint `𝒜`-paths such that
no `X ∈ 𝒜` contains endpoints of two distinct paths in `ℛ`. -/
def IsFamilyLinkage [DecidableEq V] (G : SimpleGraph V) (𝒜 : Finset (Finset V))
    (ℛ : Finset (List V)) : Prop :=
  (∀ P ∈ ℛ, IsFamilyPath G 𝒜 P) ∧
  PairwiseDisjointPaths ℛ ∧
  ∀ X ∈ 𝒜, ∀ P ∈ ℛ, ∀ Q ∈ ℛ, P ≠ Q → ∀ u ∈ pathEnds P, ∀ v ∈ pathEnds Q, ¬(u ∈ X ∧ v ∈ X)

/-- Two indices `i, j : Fin w` are `𝒢`-independent when `|i - j| > 1` (`[GSW, §6.2]`). -/
def SeqIndep {w : ℕ} (i j : Fin w) : Prop :=
  i.1 + 1 < j.1 ∨ j.1 + 1 < i.1

/-- The union of vertex sets `V(𝒢) = ⋃_i V(G_i)` of a sequence `𝒢`. -/
def seqVerts [DecidableEq V] {G : SimpleGraph V} {w : ℕ} (𝒢 : Fin w → FinSubgraph G) : Finset V :=
  Finset.univ.biUnion fun i => (𝒢 i).verts

/-- A `𝒢`-jump in `G` (`[GSW, §6.2]`): a `V(𝒢)`-path of length `≥ 1` between two `𝒢`-independent
graphs `G_i` and `G_j`. -/
def IsSeqJump [DecidableEq V] (G : SimpleGraph V) {w : ℕ} (𝒢 : Fin w → FinSubgraph G)
    (P : List V) : Prop :=
  IsSimplePath G P ∧ 2 ≤ P.length ∧
  (∀ x ∈ pathInner P, x ∉ seqVerts 𝒢) ∧
  ∃ i j : Fin w, SeqIndep i j ∧
    (∃ u ∈ (𝒢 i).verts, P.head? = some u) ∧
    (∃ v ∈ (𝒢 j).verts, P.getLast? = some v)

/-- The `2|ℛ|` endpoints of the paths in `ℛ` lie in pairwise `𝒢`-independent graphs of `𝒢`. -/
def HasIndepEndpoints {G : SimpleGraph V} {w : ℕ} (𝒢 : Fin w → FinSubgraph G)
    (ℛ : Finset (List V)) : Prop :=
  ∀ P ∈ ℛ, ∀ Q ∈ ℛ, ∀ u ∈ pathEnds P, ∀ v ∈ pathEnds Q,
    (P ≠ Q ∨ u ≠ v) → ∀ i j : Fin w, u ∈ (𝒢 i).verts → v ∈ (𝒢 j).verts → SeqIndep i j

end

/-! ## Helper lemmas on simple paths and finite subgraphs -/

private lemma mem_of_head? {V : Type*} {P : List V} {u : V} (h : P.head? = some u) : u ∈ P := by
  cases P with
  | nil => simp at h
  | cons a t => simp at h; subst h; simp

private lemma mem_of_getLast? {V : Type*} {P : List V} {v : V} (h : P.getLast? = some v) :
    v ∈ P := by
  rw [List.getLast?_eq_some_iff] at h
  rcases h with ⟨l, rfl⟩
  simp

private lemma head?_ne_getLast?_of_nodup {V : Type*} {P : List V} {u v : V}
    (hnd : P.Nodup) (hlen : 2 ≤ P.length) (hu : P.head? = some u) (hv : P.getLast? = some v) :
    u ≠ v := by
  cases P with
  | nil => simp at hlen
  | cons a t =>
    simp at hu; subst hu
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      rw [List.nodup_cons] at hnd
      have hv_in : v ∈ b :: t' := by
        have : (a :: b :: t').getLast? = (b :: t').getLast? := by simp
        rw [this] at hv
        exact mem_of_getLast? hv
      intro h; subst h; exact hnd.1 hv_in

private lemma mem_pathInner_iff {V : Type*} {P : List V} {u v x : V}
    (hnd : P.Nodup) (hu : P.head? = some u) (hv : P.getLast? = some v) :
    x ∈ pathInner P ↔ x ∈ P ∧ x ≠ u ∧ x ≠ v := by
  unfold pathInner
  cases P with
  | nil => simp at hu
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rw [List.nodup_cons] at hnd
    simp only [List.tail_cons, List.mem_cons]
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hv
      subst hv
      simp
    | cons b t' =>
      have hlast : (a :: b :: t').getLast? = (b :: t').getLast? := rfl
      rw [hlast] at hv
      have hne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hdrop : (b :: t').dropLast ++ [v] = b :: t' := by
        have := List.dropLast_append_getLast hne
        have hgl : (b :: t').getLast hne = v := by
          rw [List.getLast?_eq_getLast_of_ne_nil hne] at hv
          exact Option.some.inj hv
        rwa [hgl] at this
      have hnd_t : (b :: t').Nodup := hnd.2
      rw [← hdrop, List.nodup_append] at hnd_t
      constructor
      · intro hx
        have hxt : x ∈ b :: t' := by rw [← hdrop]; exact List.mem_append_left _ hx
        refine ⟨Or.inr hxt, ?_, ?_⟩
        · intro h; subst h; exact hnd.1 hxt
        · intro h; rw [h] at hx; exact hnd_t.2.2 v hx v (List.mem_singleton_self v) rfl
      · rintro ⟨rfl | hxt, hxu, hxv⟩
        · exact absurd rfl hxu
        · rw [← hdrop, List.mem_append, List.mem_singleton] at hxt
          rcases hxt with h | rfl
          · exact h
          · exact absurd rfl hxv

private lemma isSimplePath_reverse {V : Type*} {G : SimpleGraph V} {P : List V}
    (hP : IsSimplePath G P) : IsSimplePath G P.reverse := by
  rcases hP with ⟨hne, hnd, hadj⟩
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 : P.length - 1 - i = P.length - 1 - (i + 1) + 1 := by omega
  have h2 : P.length - 1 - (i + 1) + 1 < P.length := by omega
  have h := (hadj (P.length - 1 - (i + 1)) h2).symm
  simpa only [h1] using h

private lemma isSimplePath_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {P : List V} (hP : IsSimplePath G₁ P) : IsSimplePath G₂ P :=
  ⟨hP.1, hP.2.1, fun i hi => hle (hP.2.2 i hi)⟩

private lemma nodup_getElem_inj {V : Type*} {P : List V} (hnd : P.Nodup)
    {i j : ℕ} (hi : i < P.length) (hj : j < P.length) (h : P[i]'hi = P[j]'hj) : i = j := by
  have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
  exact congrArg Fin.val this

private lemma walk_adj_getElem_succ {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (i : ℕ) (hi : i + 1 < w.support.length) :
    G.Adj (w.support[i]'(by omega)) (w.support[i + 1]'hi) := by
  induction w generalizing i with
  | nil => simp at hi
  | @cons a b c hab rest ih =>
    cases i with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have hlen : 0 < rest.support.length := List.length_pos_of_ne_nil (SimpleGraph.Walk.support_ne_nil rest)
      have h0 : rest.support[0]'hlen = b := by
        rw [← List.head_eq_getElem_zero (SimpleGraph.Walk.support_ne_nil rest),
          SimpleGraph.Walk.head_support]
      rwa [h0]
    | succ k =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih k (by simpa using hi)

private lemma isSimplePath_of_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    {w : G.Walk u v} (hw : w.IsPath) :
    IsSimplePath G w.support ∧ w.support.head? = some u ∧ w.support.getLast? = some v := by
  refine ⟨⟨w.support_ne_nil, hw.support_nodup, fun i hi => walk_adj_getElem_succ w i hi⟩, ?_, ?_⟩
  · rw [List.head?_eq_some_head w.support_ne_nil, SimpleGraph.Walk.head_support]
  · rw [List.getLast?_eq_getLast_of_ne_nil w.support_ne_nil, SimpleGraph.Walk.getLast_support]

private lemma walk_of_isSimplePath {V : Type*} {G : SimpleGraph V} {P : List V} {u v : V}
    (hP : IsSimplePath G P) (hu : P.head? = some u) (hv : P.getLast? = some v) :
    ∃ w : G.Walk u v, w.IsPath ∧ w.support = P := by
  induction P generalizing u with
  | nil => simp at hu
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hv
      subst hv
      exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
    | cons b t' =>
      have hlast : (b :: t').getLast? = some v := by simpa using hv
      have hab : G.Adj a b := hP.2.2 0 (by simp)
      have ht_path : IsSimplePath G (b :: t') := by
        refine ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hP.2.1).2, fun i hi => ?_⟩
        exact hP.2.2 (i + 1) (by simpa using hi)
      obtain ⟨w, hw_path, hw_supp⟩ := ih ht_path rfl hlast
      refine ⟨SimpleGraph.Walk.cons hab w, ?_, by simp [hw_supp]⟩
      rw [SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨hw_path, ?_⟩
      rw [hw_supp]
      exact (List.nodup_cons.mp hP.2.1).1

private lemma exists_isSimplePath_of_reachable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) :
    ∃ P : List V, IsSimplePath G P ∧ P.head? = some u ∧ P.getLast? = some v := by
  obtain ⟨w⟩ := h
  obtain ⟨h1, h2, h3⟩ := isSimplePath_of_walk w.toPath.2
  exact ⟨w.toPath.1.support, h1, h2, h3⟩

private lemma isSimplePath_append_tail {V : Type*} {G : SimpleGraph V} {P Q : List V} {x : V}
    (hP : IsSimplePath G P) (hQ : IsSimplePath G Q)
    (hPlast : P.getLast? = some x) (hQhead : Q.head? = some x)
    (hdisj : ∀ y ∈ P, y ∈ Q → y = x) :
    IsSimplePath G (P ++ Q.tail) := by
  cases Q with
  | nil => simp at hQhead
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hQhead
    subst hQhead
    simp only [List.tail_cons]
    refine ⟨by simp [hP.1], ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hP.2.1, (List.nodup_cons.mp hQ.2.1).2, ?_⟩
      intro y hyP z hz hEq
      subst hEq
      have hyx : y = a := hdisj y hyP (List.mem_cons_of_mem _ hz)
      subst hyx
      exact (List.nodup_cons.mp hQ.2.1).1 hz
    · intro i hi
      simp only [List.length_append] at hi
      by_cases h1 : i + 1 < P.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact hP.2.2 i h1
      · by_cases h2 : i + 1 = P.length
        · have hiP : i < P.length := by omega
          rw [List.getElem_append_left hiP, List.getElem_append_right (by omega)]
          have hPi : P[i]'hiP = a := by
            have hgl : P.getLast hP.1 = a := by
              rw [List.getLast?_eq_getLast_of_ne_nil hP.1] at hPlast
              exact Option.some.inj hPlast
            rw [← hgl, List.getLast_eq_getElem]
            congr 1; omega
          have h0 : i + 1 - P.length = 0 := by omega
          simp only [hPi, h0]
          exact hQ.2.2 0 (by simp; omega)
        · have hi_ge : P.length ≤ i := by omega
          rw [List.getElem_append_right hi_ge, List.getElem_append_right (by omega)]
          have hstep : i + 1 - P.length = (i - P.length) + 1 := by omega
          have hadj := hQ.2.2 (i - P.length + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at hadj
          simpa [hstep] using hadj

private lemma deg_eq_card_neighborFinset_induce {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (H : FinSubgraph G) (v : V) (hv : v ∈ H.verts)
    [DecidableRel (H.adj.induce (H.verts : Set V)).Adj] :
    H.deg v = (H.adj.induce (H.verts : Set V)).degree ⟨v, hv⟩ := by
  classical
  unfold FinSubgraph.deg
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [SimpleGraph.mem_neighborFinset]
    exact hu.2
  · intro u₁ _ u₂ _ h
    exact congrArg Subtype.val h
  · rintro ⟨u, hu⟩ hmem
    rw [SimpleGraph.mem_neighborFinset] at hmem
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hmem⟩, rfl⟩

/-! ## Handshaking for subcubic trees and Proposition 6.4 (`LeafToLeafPaths`) -/

/-- In a finite subcubic tree with `p` leaves, `n_3 + 2 = p` (where `n_3` is the number of
degree-3 vertices) and if `|V| ≥ 2` then `p ≥ 2`. -/
private lemma subcubic_tree_leaves_and_deg3 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (H : FinSubgraph G) (htree : (H.adj.induce (H.verts : Set V)).IsTree)
    (hsub : H.MaxDegAtMost 3) (hcard : 2 ≤ H.verts.card) :
    H.deg3Verts.card + 2 = H.leaves.card ∧ 2 ≤ H.leaves.card := by
  classical
  let T := H.adj.induce (H.verts : Set V)
  have hdeg_pos : ∀ v : H.verts, 1 ≤ T.degree v := by
    intro v
    have hne : ∃ w : H.verts, w ≠ v := by
      have : 1 < Fintype.card H.verts := by rw [Fintype.card_coe]; omega
      obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card this v
      exact ⟨w, hw⟩
    obtain ⟨w, hw⟩ := hne
    obtain ⟨p⟩ := htree.connected v w
    cases p with
    | nil => exact absurd rfl hw
    | cons hadj _ =>
      have : (T.neighborFinset v).Nonempty := ⟨_, (SimpleGraph.mem_neighborFinset T v _).mpr hadj⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr this
  have hdeg_eq : ∀ v : H.verts, T.degree v = H.deg v.1 := fun ⟨v, hv⟩ =>
    (deg_eq_card_neighborFinset_induce H v hv).symm
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hcard_edges : T.edgeFinset.card + 1 = Fintype.card H.verts := by
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact h
  let V1 := H.leaves
  let V2 := H.verts.filter (fun v => H.deg v = 2)
  let V3 := H.deg3Verts
  have hsum_V : ∑ v ∈ H.verts, H.deg v = 2 * T.edgeFinset.card := by
    rw [← hsum, ← Finset.sum_coe_sort H.verts (fun v => H.deg v)]
    exact Finset.sum_congr rfl fun v _ => (hdeg_eq v).symm
  have hpart : ∀ v ∈ H.verts, H.deg v = 1 ∨ H.deg v = 2 ∨ H.deg v = 3 := by
    intro v hv
    have h1 : 1 ≤ H.deg v := by rw [← hdeg_eq ⟨v, hv⟩]; exact hdeg_pos ⟨v, hv⟩
    have h3 : H.deg v ≤ 3 := hsub v hv
    omega
  have h12 : Disjoint V1 V2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have h13 : Disjoint V1 V3 := Finset.disjoint_filter.mpr fun _ _ h1 h3 => by omega
  have h23 : Disjoint V2 V3 := Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega
  have hunion : V1 ∪ V2 ∪ V3 = H.verts := by
    ext v; simp only [V1, V2, V3, FinSubgraph.leaves, FinSubgraph.deg3Verts,
      Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    · intro hv; rcases hpart v hv with h | h | h
      · exact Or.inl (Or.inl ⟨hv, h⟩)
      · exact Or.inl (Or.inr ⟨hv, h⟩)
      · exact Or.inr ⟨hv, h⟩
  have hcount : H.verts.card = V1.card + V2.card + V3.card := by
    rw [← hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.card_union_of_disjoint h12]
  have hsum_split : ∑ v ∈ H.verts, H.deg v = V1.card + 2 * V2.card + 3 * V3.card := by
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.sum_union h12]
    have s1 : ∑ v ∈ V1, H.deg v = V1.card := by
      calc ∑ v ∈ V1, H.deg v = ∑ _v ∈ V1, 1 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = V1.card := by simp
    have s2 : ∑ v ∈ V2, H.deg v = 2 * V2.card := by
      calc ∑ v ∈ V2, H.deg v = ∑ _v ∈ V2, 2 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = 2 * V2.card := by simp [mul_comm]
    have s3 : ∑ v ∈ V3, H.deg v = 3 * V3.card := by
      calc ∑ v ∈ V3, H.deg v = ∑ _v ∈ V3, 3 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = 3 * V3.card := by simp [mul_comm]
    rw [s1, s2, s3]
  have hfc : Fintype.card H.verts = H.verts.card := Fintype.card_coe H.verts
  dsimp only [V1, V3] at hcount hsum_split
  omega

/-- Lifting a simple path in `H.adj.induce H.verts` to a simple path in `H.adj`. -/
private lemma lift_path_from_induce {V : Type*} {G : SimpleGraph V} {H : FinSubgraph G}
    {P : List H.verts} (hP : IsSimplePath (H.adj.induce (H.verts : Set V)) P) :
    IsSimplePath H.adj (P.map Subtype.val) ∧ ∀ x ∈ P.map Subtype.val, x ∈ H.verts := by
  refine ⟨⟨fun h => hP.1 (List.map_eq_nil_iff.mp h), hP.2.1.map Subtype.val_injective, ?_⟩, ?_⟩
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact hP.2.2 i hi
  · intro x hx
    rcases List.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
    exact hy

/-- Unique simple path in a tree `T` between `u` and `v`. -/
private noncomputable def treePath {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (u v : W) :
    T.Path u v :=
  ⟨(hT.existsUnique_path u v).choose, (hT.existsUnique_path u v).choose_spec.1⟩

private lemma treePath_unique {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) {u v : W}
    (p : T.Path u v) : p = treePath hT u v :=
  Subtype.ext ((hT.existsUnique_path u v).choose_spec.2 p.1 p.2)

private lemma treePath_self {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r : W) :
    (treePath hT r r).1 = .nil :=
  (congrArg Subtype.val (treePath_unique hT ⟨.nil, .nil⟩)).symm

private lemma treePath_adj_step {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {r x y : W} (hxy : T.Adj x y) (hy : y ∉ (treePath hT r x).1.support) :
    (treePath hT r y).1.support = (treePath hT r x).1.support ++ [y] := by
  let p := treePath hT r x
  let w : T.Walk r y := p.1.concat hxy
  have hw_path : w.IsPath := by
    rw [SimpleGraph.Walk.isPath_concat]
    exact ⟨p.2, hy⟩
  have heq : (⟨w, hw_path⟩ : T.Path r y) = treePath hT r y := treePath_unique hT ⟨w, hw_path⟩
  rw [← heq]
  simp only [w, p, SimpleGraph.Walk.support_concat]

private lemma treePath_length_of_adj_step {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {r x y : W} (hxy : T.Adj x y) (hy : y ∉ (treePath hT r x).1.support) :
    (treePath hT r y).1.length = (treePath hT r x).1.length + 1 := by
  have hs := congrArg List.length (treePath_adj_step hT hxy hy)
  rw [SimpleGraph.Walk.length_support, List.length_append, SimpleGraph.Walk.length_support,
    List.length_singleton] at hs
  omega

private lemma treePath_takeUntil {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {r x y : W} (hx : x ∈ (treePath hT r y).1.support) :
    (treePath hT r x).1.support = ((treePath hT r y).1.takeUntil x hx).support := by
  let q := (treePath hT r y).1.takeUntil x hx
  have hq_path : q.IsPath := (treePath hT r y).2.takeUntil hx
  have heq : (⟨q, hq_path⟩ : T.Path r x) = treePath hT r x := treePath_unique hT ⟨q, hq_path⟩
  rw [← heq]

private lemma treePath_mem_trans {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {r a b c : W} (hab : a ∈ (treePath hT r b).1.support)
    (hbc : b ∈ (treePath hT r c).1.support) :
    a ∈ (treePath hT r c).1.support := by
  have hsp := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec (treePath hT r c).1 hbc)
  rw [← hsp, SimpleGraph.Walk.support_append]
  rw [treePath_takeUntil hT hbc] at hab
  exact List.mem_append_left _ hab

/-- In a tree rooted at `r`, `x` lies on `treePath r y` with `x ≠ y` implies
`length(r, x) < length(r, y)`. -/
private lemma treePath_length_lt_of_mem_ne {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {r x y : W} (hx : x ∈ (treePath hT r y).1.support) (hne : x ≠ y) :
    (treePath hT r x).1.length < (treePath hT r y).1.length := by
  have htake := treePath_takeUntil hT hx
  have hspec := SimpleGraph.Walk.take_spec (treePath hT r y).1 hx
  have hdrop_pos : 0 < ((treePath hT r y).1.dropUntil x hx).length := by
    cases h : (treePath hT r y).1.dropUntil x hx with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hsum : ((treePath hT r y).1.takeUntil x hx).length +
      ((treePath hT r y).1.dropUntil x hx).length = (treePath hT r y).1.length := by
    rw [← SimpleGraph.Walk.length_append, hspec]
  have ht_len : ((treePath hT r y).1.takeUntil x hx).length = (treePath hT r x).1.length := by
    have := congrArg List.length htake
    rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at this
    omega
  omega

/-- Any two vertices `a, b` lying on the same `treePath r c` are comparable in the ancestor order. -/
private lemma treePath_mem_total {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {r a b c : W} (ha : a ∈ (treePath hT r c).1.support) (hb : b ∈ (treePath hT r c).1.support) :
    a ∈ (treePath hT r b).1.support ∨ b ∈ (treePath hT r a).1.support := by
  by_cases hab : a ∈ (treePath hT r b).1.support
  · exact Or.inl hab
  by_cases hba : b ∈ (treePath hT r a).1.support
  · exact Or.inr hba
  exfalso
  have hsp_a := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec (treePath hT r c).1 ha)
  have hsp_b := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec (treePath hT r c).1 hb)
  rw [SimpleGraph.Walk.support_append] at hsp_a hsp_b
  have hnd := (treePath hT r c).2.support_nodup
  have hb_tail : b ∈ ((treePath hT r c).1.dropUntil a ha).support.tail := by
    have hb' := hb
    rw [← hsp_a] at hb'
    rcases List.mem_append.mp hb' with h1 | h2
    · rw [← treePath_takeUntil hT ha] at h1; exact absurd h1 hba
    · exact h2
  have ha_tail : a ∈ ((treePath hT r c).1.dropUntil b hb).support.tail := by
    have ha' := ha
    rw [← hsp_b] at ha'
    rcases List.mem_append.mp ha' with h1 | h2
    · rw [← treePath_takeUntil hT hb] at h1; exact absurd h1 hab
    · exact h2
  have hidx_lt : ∀ (L₁ L₂ : List W) (u v : W),
      (L₁ ++ L₂).Nodup → L₁.getLast? = some u → v ∈ L₂ →
      (L₁ ++ L₂).idxOf u < (L₁ ++ L₂).idxOf v := by
    intro L₁ L₂ u v hnd' hlast' hv'
    have hu' : u ∈ L₁ := mem_of_getLast? hlast'
    rw [List.idxOf_append_of_mem hu']
    have hv_not : v ∉ L₁ := fun hv1 => (List.nodup_append.mp hnd').2.2 v hv1 v hv' rfl
    rw [List.idxOf_append_of_notMem hv_not]
    have hlt_u : L₁.idxOf u < L₁.length := List.idxOf_lt_length_of_mem hu'
    omega
  have h1 := hidx_lt _ _ a b (hsp_a.symm ▸ hnd)
    (by rw [List.getLast?_eq_getLast_of_ne_nil (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.getLast_support]) hb_tail
  have h2 := hidx_lt _ _ b a (hsp_b.symm ▸ hnd)
    (by rw [List.getLast?_eq_getLast_of_ne_nil (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.getLast_support]) ha_tail
  rw [hsp_a] at h1; rw [hsp_b] at h2; omega

/-- Every vertex `x ≠ r` in a tree rooted at `r` has a unique neighbor `p` on `treePath r x`
(its parent), and for every other neighbor `c` of `x`, `x ∈ treePath r c`. -/
private lemma tree_parent_children {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {r x : W} (hx : x ≠ r) :
    ∃ p : W, T.Adj x p ∧ p ∈ (treePath hT r x).1.support ∧
      ∀ y : W, T.Adj x y → y ≠ p →
        y ∉ (treePath hT r x).1.support ∧
        (treePath hT r y).1.support = (treePath hT r x).1.support ++ [y] := by
  let hpath := treePath hT r x
  have hpen_mem : hpath.1.penultimate ∈ hpath.1.support :=
    SimpleGraph.Walk.getVert_mem_support _ _
  have hne_nil : ¬ hpath.1.Nil := by
    intro hnil
    exact hx (SimpleGraph.Walk.Nil.eq hnil).symm
  have hadj_pen : T.Adj x hpath.1.penultimate :=
    (SimpleGraph.Walk.adj_penultimate hne_nil).symm
  refine ⟨hpath.1.penultimate, hadj_pen, hpen_mem, ?_⟩
  intro y hxy hyp
  have hy_not : y ∉ hpath.1.support := by
    intro hy
    let q := hpath.1.dropUntil y hy
    have hq_path : q.IsPath := hpath.2.dropUntil hy
    have hq_eq : (⟨q, hq_path⟩ : T.Path y x) = ⟨SimpleGraph.Walk.cons hxy.symm .nil,
        SimpleGraph.Walk.IsPath.cons .nil (by simp [hxy.ne.symm])⟩ :=
      (treePath_unique hT _).trans (treePath_unique hT _).symm
    have hspec := SimpleGraph.Walk.take_spec hpath.1 hy
    have hsupp := congrArg SimpleGraph.Walk.support hspec
    rw [SimpleGraph.Walk.support_append] at hsupp
    have hq_supp : (hpath.1.dropUntil y hy).support = [y, x] := by
      have := congrArg (fun p : T.Path y x => p.1.support) hq_eq
      simpa [q] using this
    have hpen_eq : hpath.1.penultimate = y := by
      have hlen_p : 1 ≤ hpath.1.length := by
        cases h : hpath.1 with
        | nil => exact absurd (by simp [h]) hne_nil
        | cons _ _ => simp
      rw [SimpleGraph.Walk.penultimate, SimpleGraph.Walk.getVert_eq_support_getElem hpath.1 (by omega)]
      have htake_last : (hpath.1.takeUntil y hy).support.getLast
          (SimpleGraph.Walk.support_ne_nil _) = y := SimpleGraph.Walk.getLast_support _
      have hlen_take : (hpath.1.takeUntil y hy).support.length = hpath.1.length := by
        have hls := congrArg List.length hsupp
        rw [List.length_append, hq_supp] at hls
        have hlen1 := SimpleGraph.Walk.length_support hpath.1
        simp only [List.tail_cons, List.length_singleton] at hls
        omega
      have hge : hpath.1.support[hpath.1.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          (hpath.1.takeUntil y hy).support[hpath.1.length - 1]'(by omega) := by
        have h1 := List.getElem_append_left (as := (hpath.1.takeUntil y hy).support)
          (bs := (hpath.1.dropUntil y hy).support.tail) (i := hpath.1.length - 1)
          (h := by omega) (h' := by rw [hsupp, SimpleGraph.Walk.length_support]; omega)
        simp only [← h1]
        congr 1
        exact hsupp.symm
      rw [hge]
      calc (hpath.1.takeUntil y hy).support[hpath.1.length - 1]'(by omega)
          = (hpath.1.takeUntil y hy).support[(hpath.1.takeUntil y hy).support.length - 1]'(by omega) := by
              congr 1; omega
        _ = (hpath.1.takeUntil y hy).support.getLast (SimpleGraph.Walk.support_ne_nil _) :=
              (List.getLast_eq_getElem _).symm
        _ = y := htake_last
    exact hyp hpen_eq.symm
  exact ⟨hy_not, treePath_adj_step hT hxy hy_not⟩

/-- The lowest common ancestor `z` of two incomparable vertices `x, y` in a rooted tree `T`
(above a common ancestor `c`, where either `c ≠ r` or `T.degree r = 1`) satisfies `z ≠ x`, `z ≠ y`,
`z ≠ r`, `c ∈ treePath r z`, and `3 ≤ T.degree z`. -/
private lemma treePath_lca_deg3 {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) {r x y c : W}
    (hx_not : x ∉ (treePath hT r y).1.support)
    (hy_not : y ∉ (treePath hT r x).1.support)
    (hc_x : c ∈ (treePath hT r x).1.support)
    (hc_y : c ∈ (treePath hT r y).1.support)
    (hcr : c ≠ r ∨ T.degree r = 1) :
    ∃ z : W, z ∈ (treePath hT r x).1.support ∧ z ∈ (treePath hT r y).1.support ∧
      c ∈ (treePath hT r z).1.support ∧ z ≠ x ∧ z ≠ y ∧ z ≠ r ∧ 3 ≤ T.degree z := by
  let depth : W → ℕ := fun v => (treePath hT r v).1.length
  let S_com : Finset W := Finset.univ.filter fun z =>
    z ∈ (treePath hT r x).1.support ∧ z ∈ (treePath hT r y).1.support
  have hc_com : c ∈ S_com := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_x, hc_y⟩
  obtain ⟨z, hz_com, hz_max⟩ := S_com.exists_max_image depth ⟨c, hc_com⟩
  have hzx_mem : z ∈ (treePath hT r x).1.support := (Finset.mem_filter.mp hz_com).2.1
  have hzy_mem : z ∈ (treePath hT r y).1.support := (Finset.mem_filter.mp hz_com).2.2
  have hc_z : c ∈ (treePath hT r z).1.support := by
    rcases treePath_mem_total hT hc_x hzx_mem with h | h
    · exact h
    · by_cases hcz : z = c
      · subst hcz; exact SimpleGraph.Walk.end_mem_support _
      · have hlt := treePath_length_lt_of_mem_ne hT h hcz
        have hle := hz_max c hc_com
        dsimp [depth] at hle; omega
  have hzx : z ≠ x := fun h => hx_not (h ▸ hzy_mem)
  have hzy : z ≠ y := fun h => hy_not (h ▸ hzx_mem)
  cases hdx : (treePath hT r x).1.dropUntil z hzx_mem with
  | nil => exact absurd rfl hzx
  | @cons _ a₁ _ hza₁ _ =>
    cases hdy : (treePath hT r y).1.dropUntil z hzy_mem with
    | nil => exact absurd rfl hzy
    | @cons _ a₂ _ hza₂ _ =>
      have ha₁_x : a₁ ∈ (treePath hT r x).1.support := by
        have hsp := SimpleGraph.Walk.take_spec (treePath hT r x).1 hzx_mem
        rw [← hsp, SimpleGraph.Walk.support_append]
        exact List.mem_append_right _ (by rw [hdx]; simp)
      have ha₂_y : a₂ ∈ (treePath hT r y).1.support := by
        have hsp := SimpleGraph.Walk.take_spec (treePath hT r y).1 hzy_mem
        rw [← hsp, SimpleGraph.Walk.support_append]
        exact List.mem_append_right _ (by rw [hdy]; simp)
      have ha₁_not_z : a₁ ∉ (treePath hT r z).1.support := by
        rw [treePath_takeUntil hT hzx_mem]
        intro h
        have hnd := (treePath hT r x).2.support_nodup
        have hsp := SimpleGraph.Walk.take_spec (treePath hT r x).1 hzx_mem
        rw [← hsp, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
        exact hnd.2.2 a₁ h a₁ (by rw [hdx]; simp) rfl
      have ha₂_not_z : a₂ ∉ (treePath hT r z).1.support := by
        rw [treePath_takeUntil hT hzy_mem]
        intro h
        have hnd := (treePath hT r y).2.support_nodup
        have hsp := SimpleGraph.Walk.take_spec (treePath hT r y).1 hzy_mem
        rw [← hsp, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
        exact hnd.2.2 a₂ h a₂ (by rw [hdy]; simp) rfl
      have ha_ne : a₁ ≠ a₂ := by
        intro h; subst h
        have ha_com : a₁ ∈ S_com := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₁_x, ha₂_y⟩
        have hda : depth a₁ = depth z + 1 := treePath_length_of_adj_step hT hza₁ ha₁_not_z
        have := hz_max a₁ ha_com
        omega
      have hz_ne_r : z ≠ r := by
        intro h; subst z
        rcases hcr with hcr_ne | hr1
        · rw [treePath_self hT r] at hc_z; simp at hc_z; exact hcr_ne hc_z
        · have h2_le : 2 ≤ T.degree r := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hsub2 : ({a₁, a₂} : Finset W) ⊆ T.neighborFinset r := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl <;> assumption
            have hc2 : ({a₁, a₂} : Finset W).card = 2 := by
              rw [Finset.card_insert_of_notMem (by simp [ha_ne]), Finset.card_singleton]
            exact hc2 ▸ Finset.card_le_card hsub2
          omega
      obtain ⟨pz, hzpz, hpz_mem, _⟩ := tree_parent_children hT hz_ne_r
      have ha₁_ne_p : a₁ ≠ pz := fun h => ha₁_not_z (h ▸ hpz_mem)
      have ha₂_ne_p : a₂ ≠ pz := fun h => ha₂_not_z (h ▸ hpz_mem)
      have h3_le : 3 ≤ T.degree z := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub3 : ({pz, a₁, a₂} : Finset W) ⊆ T.neighborFinset z := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl <;> assumption
        have hc3 : ({pz, a₁, a₂} : Finset W).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [ha_ne]
          · simp [ha₁_ne_p.symm, ha₂_ne_p.symm]
        exact hc3 ▸ Finset.card_le_card hsub3
      exact ⟨z, hzx_mem, hzy_mem, hc_z, hzx, hzy, hz_ne_r, h3_le⟩

/-- **Proposition 6.4 (`[GSW]`, `[BHJ18]`, `LeafToLeafPaths`):**
Every finite subcubic tree with `p ≥ 2` leaves contains a set `ℛ` of at least `⌊p / 2⌋`
(equivalently `2 * |ℛ| ≥ p - 1`) pairwise vertex-disjoint leaf-to-leaf paths. -/
public theorem leaf_to_leaf_paths {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (H : FinSubgraph G)
    (htree : (H.adj.induce (H.verts : Set V)).IsTree)
    (hsub : H.MaxDegAtMost 3) (hcard : 2 ≤ H.verts.card) :
    ∃ ℛ : Finset (List V),
      (∀ P ∈ ℛ, IsSimplePath H.adj P ∧ 2 ≤ P.length ∧
        (∀ x ∈ P, x ∈ H.verts) ∧
        (∃ u ∈ H.leaves, P.head? = some u) ∧ (∃ v ∈ H.leaves, P.getLast? = some v)) ∧
      PairwiseDisjointPaths ℛ ∧
      H.leaves.card / 2 ≤ ℛ.card := by
  classical
  suffices key : ∀ n : ℕ, ∀ (H : FinSubgraph G), H.verts.card = n →
      (H.adj.induce (H.verts : Set V)).IsTree → H.MaxDegAtMost 3 → 2 ≤ H.verts.card →
      ∃ ℛ : Finset (List V),
        (∀ P ∈ ℛ, IsSimplePath H.adj P ∧ 2 ≤ P.length ∧
          (∀ x ∈ P, x ∈ H.verts) ∧
          (∃ u ∈ H.leaves, P.head? = some u) ∧
          (∃ v ∈ H.leaves, P.getLast? = some v)) ∧
        PairwiseDisjointPaths ℛ ∧
        H.leaves.card / 2 ≤ ℛ.card by
    exact key H.verts.card H rfl htree hsub hcard
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H hn htree hsub hcard
    let T := H.adj.induce (H.verts : Set V)
    let L := H.leaves
    let B := H.deg3Verts
    have ⟨hB_eq, hL_ge2⟩ := subcubic_tree_leaves_and_deg3 H htree hsub hcard
    have hB_eq' : B.card + 2 = L.card := hB_eq
    have hL_ge2' : 2 ≤ L.card := hL_ge2
    have hTdeg : ∀ x : H.verts, T.degree x = H.deg x.1 := fun x =>
      (deg_eq_card_neighborFinset_induce H x.1 x.2).symm
    by_cases hL3 : L.card ≤ 3
    · -- Base case: `2 ≤ |L| ≤ 3`, so `|L| / 2 = 1`; pick a path between any two distinct leaves.
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      have huV : u ∈ H.verts := (Finset.mem_filter.mp hu).1
      have hvV : v ∈ H.verts := (Finset.mem_filter.mp hv).1
      obtain ⟨P₀, hP₀, hP₀h, hP₀l⟩ := exists_isSimplePath_of_reachable
        (htree.connected ⟨u, huV⟩ ⟨v, hvV⟩)
      have ⟨hP, hPmem⟩ := lift_path_from_induce hP₀
      refine ⟨{P₀.map Subtype.val}, ?_, ?_, ?_⟩
      · intro P hPm
        rw [Finset.mem_singleton] at hPm; subst hPm
        have hh : (P₀.map Subtype.val).head? = some u := by rw [List.head?_map, hP₀h]; rfl
        have hl : (P₀.map Subtype.val).getLast? = some v := by rw [List.getLast?_map, hP₀l]; rfl
        have hlen : 2 ≤ (P₀.map Subtype.val).length := by
          cases hm : P₀.map Subtype.val with
          | nil => simp [hm] at hh
          | cons a t =>
            cases t with
            | nil => simp [hm] at hh hl; exact absurd (hh.symm.trans hl) huv
            | cons _ _ => simp
        exact ⟨hP, hlen, hPmem, ⟨u, hu, hh⟩, ⟨v, hv, hl⟩⟩
      · intro P hP Q hQ hne
        rw [Finset.mem_singleton] at hP hQ; subst hP; subst hQ; exact absurd rfl hne
      · change L.card / 2 ≤ ({P₀.map Subtype.val} : Finset (List V)).card
        rw [Finset.card_singleton]; omega
    · -- Inductive step: `|L| ≥ 4`, so `|B| = |L| - 2 ≥ 2`.
      have hL4 : 4 ≤ L.card := by omega
      have hB2 : 2 ≤ B.card := by omega
      obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
      have hrV : r₀ ∈ H.verts := (Finset.mem_filter.mp hr₀).1
      have hrDeg : H.deg r₀ = 1 := (Finset.mem_filter.mp hr₀).2
      let r : H.verts := ⟨r₀, hrV⟩
      have hr_Tdeg : T.degree r = 1 := by rw [hTdeg r]; exact hrDeg
      let depth : H.verts → ℕ := fun x => (treePath htree r x).1.length
      have hdepth_r : depth r = 0 := by simp [depth, treePath_self htree r]
      -- Pick a branching vertex `u ∈ B` of maximum depth.
      let B_coe : Finset H.verts := Finset.univ.filter (fun x : H.verts => x.1 ∈ B)
      have hB_coe_ne : B_coe.Nonempty := by
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        exact ⟨⟨b, (Finset.mem_filter.mp hb).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
      obtain ⟨u, huB_coe, hu_max⟩ := B_coe.exists_max_image depth hB_coe_ne
      have huB : u.1 ∈ B := (Finset.mem_filter.mp huB_coe).2
      have huDeg : H.deg u.1 = 3 := (Finset.mem_filter.mp huB).2
      have hu_ne_r : u ≠ r := by
        intro h; have := congrArg Subtype.val h; dsimp [r] at this; rw [this] at huDeg; omega
      obtain ⟨pu, hupu, hpu_mem, hu_children⟩ := tree_parent_children htree hu_ne_r
      have hu_Tdeg : T.degree u = 3 := by rw [hTdeg u]; exact huDeg
      let cu_set := (T.neighborFinset u).erase pu
      have hcu_card : cu_set.card = 2 := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset T u pu).mpr hupu),
          SimpleGraph.card_neighborFinset_eq_degree, hu_Tdeg]
      obtain ⟨c₁, hc₁, c₂, hc₂, hc_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < cu_set.card)
      have hc₁_adj : T.Adj u c₁ := (SimpleGraph.mem_neighborFinset T u c₁).mp (Finset.mem_of_mem_erase hc₁)
      have hc₂_adj : T.Adj u c₂ := (SimpleGraph.mem_neighborFinset T u c₂).mp (Finset.mem_of_mem_erase hc₂)
      have hc₁_ne_p : c₁ ≠ pu := Finset.ne_of_mem_erase hc₁
      have hc₂_ne_p : c₂ ≠ pu := Finset.ne_of_mem_erase hc₂
      let below : H.verts → Finset H.verts :=
        fun v => Finset.univ.filter (fun x => v ∈ (treePath htree r x).1.support)
      have hbelow_depth : ∀ v x : H.verts, x ∈ below v → depth v ≤ depth x := by
        intro v x hx
        by_cases hvx : v = x
        · subst hvx; exact le_rfl
        · exact Nat.le_of_lt (treePath_length_lt_of_mem_ne htree (Finset.mem_filter.mp hx).2 hvx)
      have hc_depth : ∀ c : H.verts, T.Adj u c → c ≠ pu → depth c = depth u + 1 :=
        fun c hc hcp => treePath_length_of_adj_step htree hc (hu_children c hc hcp).1
      have hnoB_below_child : ∀ c : H.verts, T.Adj u c → c ≠ pu → ∀ x ∈ below c, x.1 ∉ B := by
        intro c hc hcp x hx hxB
        have hdx : depth u + 1 ≤ depth x := by rw [← hc_depth c hc hcp]; exact hbelow_depth c x hx
        have hle := hu_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩)
        omega
      -- Helper: each child subtree `below c` is a chain ending at a unique leaf `ℓ ∈ L`.
      have hchain_below : ∀ c : H.verts, T.Adj u c → c ≠ pu →
          ∃ ℓ ∈ below c, ℓ.1 ∈ L ∧
            (∀ x ∈ below c, x.1 ∈ L → x = ℓ) ∧
            ∃ Q : List H.verts, IsSimplePath T Q ∧ Q.head? = some c ∧ Q.getLast? = some ℓ ∧
              (∀ x ∈ Q, x ∈ below c) := by
        intro c hc hcp
        have hc_in : c ∈ below c :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Walk.end_mem_support _⟩
        obtain ⟨ℓ, hℓ_in, hℓ_max⟩ := (below c).exists_max_image depth ⟨c, hc_in⟩
        have hℓ_ne_r : ℓ ≠ r := by
          intro h; subst h
          have h1 : depth u + 1 ≤ depth r := by rw [← hc_depth c hc hcp]; exact hbelow_depth c r hℓ_in
          omega
        obtain ⟨pℓ, hℓp, _, hℓ_ch⟩ := tree_parent_children htree hℓ_ne_r
        have hℓ_deg1 : H.deg ℓ.1 = 1 := by
          rw [← hTdeg ℓ, ← SimpleGraph.card_neighborFinset_eq_degree]
          have hsub_nbr : T.neighborFinset ℓ = {pℓ} := by
            ext y; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hℓy
              by_contra hyp
              have hsupp := (hℓ_ch y hℓy hyp).2
              have hy_in : y ∈ below c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [hsupp]; exact List.mem_append_left _ (Finset.mem_filter.mp hℓ_in).2⟩
              have hdy : depth y = depth ℓ + 1 :=
                treePath_length_of_adj_step htree hℓy (hℓ_ch y hℓy hyp).1
              have := hℓ_max y hy_in; omega
            · rintro rfl; exact hℓp
          rw [hsub_nbr]; simp
        have hℓL : ℓ.1 ∈ L := Finset.mem_filter.mpr ⟨ℓ.2, hℓ_deg1⟩
        have hall_on_path : ∀ x ∈ below c, x ∈ (treePath htree r ℓ).1.support := by
          intro x hx
          by_contra hx_not
          have hℓ_not : ℓ ∉ (treePath htree r x).1.support := by
            intro hℓx
            have hne : ℓ ≠ x := fun h => hx_not (h ▸ SimpleGraph.Walk.end_mem_support _)
            have hlt := treePath_length_lt_of_mem_ne htree hℓx hne
            have := hℓ_max x hx; dsimp [depth] at this; omega
          obtain ⟨z, _, _, hcz, _, _, _, h3⟩ := treePath_lca_deg3 htree hx_not hℓ_not
            (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hℓ_in).2 (Or.inr hr_Tdeg)
          have hz_deg3 : H.deg z.1 = 3 := by
            have := hsub z.1 z.2
            have h3' : 3 ≤ T.degree z := h3
            rw [← hTdeg z] at this ⊢; omega
          exact hnoB_below_child c hc hcp z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcz⟩)
            (Finset.mem_filter.mpr ⟨z.2, hz_deg3⟩)
        refine ⟨ℓ, hℓ_in, hℓL, ?_, ?_⟩
        · intro x hx hxL
          by_contra hx_ne
          have hx_on := hall_on_path x hx
          have hx_ne_r : x ≠ r := by
            intro h; subst h
            have h1 : depth u + 1 ≤ depth r := by rw [← hc_depth c hc hcp]; exact hbelow_depth c r hx
            omega
          obtain ⟨px, hxpx, hpx_mem, _⟩ := tree_parent_children htree hx_ne_r
          cases hdx : (treePath htree r ℓ).1.dropUntil x hx_on with
          | nil => exact absurd rfl hx_ne
          | @cons _ nx _ hxnx _ =>
            have hnx_ne_px : nx ≠ px := by
              intro h; subst nx
              have hnd := (treePath htree r ℓ).2.support_nodup
              have hsp := SimpleGraph.Walk.take_spec (treePath htree r ℓ).1 hx_on
              rw [← hsp, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
              have hpx_take : px ∈ ((treePath htree r ℓ).1.takeUntil x hx_on).support := by
                rw [← treePath_takeUntil htree hx_on]; exact hpx_mem
              exact hnd.2.2 px hpx_take px (by rw [hdx]; simp) rfl
            have h2_le : 2 ≤ T.degree x := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              have hsub2 : ({px, nx} : Finset H.verts) ⊆ T.neighborFinset x := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl <;> assumption
              have hc2 : ({px, nx} : Finset H.verts).card = 2 := by
                rw [Finset.card_insert_of_notMem (by simp [hnx_ne_px.symm]), Finset.card_singleton]
              exact hc2 ▸ Finset.card_le_card hsub2
            have hxdeg : H.deg x.1 = 1 := (Finset.mem_filter.mp hxL).2
            rw [← hTdeg x] at hxdeg; omega
        · have hc_on : c ∈ (treePath htree r ℓ).1.support := (Finset.mem_filter.mp hℓ_in).2
          let q := (treePath htree r ℓ).1.dropUntil c hc_on
          obtain ⟨hqP, hqh, hql⟩ := isSimplePath_of_walk ((treePath htree r ℓ).2.dropUntil hc_on)
          refine ⟨q.support, hqP, hqh, hql, ?_⟩
          intro x hx
          have hx_on_ℓ : x ∈ (treePath htree r ℓ).1.support :=
            SimpleGraph.Walk.support_dropUntil_subset_support _ _ hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases treePath_mem_total htree hc_on hx_on_ℓ with h | h
          · exact h
          · by_cases hxc : x = c
            · subst hxc; exact SimpleGraph.Walk.end_mem_support _
            · -- `x` is strictly before `c` on `treePath r ℓ`, contradicting `x ∈ (dropUntil c).support`!
              exfalso
              have hnd := (treePath htree r ℓ).2.support_nodup
              have hsp := SimpleGraph.Walk.take_spec (treePath htree r ℓ).1 hc_on
              rw [← hsp, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
              rw [treePath_takeUntil htree hc_on] at h
              have hx_tail : x ∈ q.support.tail := by
                cases hq_eq : q.support with
                | nil => exact absurd hq_eq (SimpleGraph.Walk.support_ne_nil _)
                | cons a₀ t =>
                  have ha₀ : a₀ = c := by
                    have := SimpleGraph.Walk.head_support q; simp [hq_eq] at this; exact this
                  subst ha₀; rw [hq_eq] at hx
                  rcases List.mem_cons.mp hx with rfl | ht
                  · exact absurd rfl hxc
                  · simpa using ht
              exact hnd.2.2 x h x hx_tail rfl
      -- Apply `hchain_below` to `c₁` and `c₂`.
      obtain ⟨ℓ₁, hℓ₁_in, hℓ₁L, hℓ₁_uniq, Q₁, hQ₁, hQ₁h, hQ₁l, hQ₁sub⟩ :=
        hchain_below c₁ hc₁_adj hc₁_ne_p
      obtain ⟨ℓ₂, hℓ₂_in, hℓ₂L, hℓ₂_uniq, Q₂, hQ₂, hQ₂h, hQ₂l, hQ₂sub⟩ :=
        hchain_below c₂ hc₂_adj hc₂_ne_p
      have hbelow_c_disj : Disjoint (below c₁) (below c₂) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        have hc₁_on : c₁ ∈ (treePath htree r x).1.support := (Finset.mem_filter.mp hx₁).2
        have hc₂_on : c₂ ∈ (treePath htree r x).1.support := (Finset.mem_filter.mp hx₂).2
        have hdc1 := hc_depth c₁ hc₁_adj hc₁_ne_p
        have hdc2 := hc_depth c₂ hc₂_adj hc₂_ne_p
        rcases treePath_mem_total htree hc₁_on hc₂_on with h | h
        · have := treePath_length_lt_of_mem_ne htree h hc_ne; dsimp [depth] at hdc1 hdc2; omega
        · have := treePath_length_lt_of_mem_ne htree h hc_ne.symm; dsimp [depth] at hdc1 hdc2; omega
      have hu_not_c₁ : u ∉ below c₁ := by
        intro h; have := hbelow_depth c₁ u h; have := hc_depth c₁ hc₁_adj hc₁_ne_p; omega
      have hu_not_c₂ : u ∉ below c₂ := by
        intro h; have := hbelow_depth c₂ u h; have := hc_depth c₂ hc₂_adj hc₂_ne_p; omega
      -- Build the leaf-to-leaf path `P_coe = Q₁.reverse ++ u :: Q₂`.
      let P_coe : List H.verts := Q₁.reverse ++ u :: Q₂
      have hP_coe : IsSimplePath T P_coe := by
        have hQ₁r : IsSimplePath T Q₁.reverse := isSimplePath_reverse hQ₁
        have huQ₂ : IsSimplePath T (u :: Q₂) := by
          refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨fun h => hu_not_c₂ (hQ₂sub u h), hQ₂.2.1⟩, ?_⟩
          intro i hi
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have h0 : Q₂[0]'(by simp at hi; omega) = c₂ := by
              rw [← List.head_eq_getElem_zero]
              have := List.head?_eq_some_head hQ₂.1
              rw [hQ₂h] at this; exact (Option.some.inj this).symm
            rw [h0]; exact hc₂_adj
          | succ k => exact hQ₂.2.2 k (by simpa using hi)
        have hQ₁r_u : IsSimplePath T (Q₁.reverse ++ [u]) := by
          refine ⟨by simp, List.nodup_append.mpr ⟨hQ₁r.2.1, List.nodup_singleton _, fun x hx y hy h => ?_⟩, ?_⟩
          · rw [List.mem_singleton] at hy; subst y; subst x
            exact hu_not_c₁ (hQ₁sub u (List.mem_reverse.mp hx))
          · intro i hi
            simp only [List.length_append, List.length_reverse, List.length_singleton] at hi
            by_cases h1 : i + 1 < Q₁.reverse.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
              exact hQ₁r.2.2 i h1
            · have hi_eq : i = Q₁.reverse.length - 1 := by simp only [List.length_reverse] at h1 ⊢; omega
              have hi_lt : i < Q₁.reverse.length := by simp only [List.length_reverse] at h1 ⊢; omega
              rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
              have hgl : Q₁.reverse[i]'hi_lt = c₁ := by
                have hgl' : Q₁.reverse.getLast hQ₁r.1 = c₁ := by
                  rw [List.getLast_reverse]
                  have := List.head?_eq_some_head hQ₁.1
                  rw [hQ₁h] at this; exact (Option.some.inj this).symm
                rw [← hgl', List.getLast_eq_getElem]; congr 1
              have h0 : i + 1 - Q₁.reverse.length = 0 := by omega
              simp only [hgl, h0, List.getElem_singleton]
              exact hc₁_adj.symm
        have heq_cat : (Q₁.reverse ++ [u]) ++ (u :: Q₂).tail = P_coe := by simp [P_coe]
        rw [← heq_cat]
        refine isSimplePath_append_tail hQ₁r_u huQ₂ (by simp) rfl ?_
        intro y hy1 hy2
        simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hy1
        simp only [List.mem_cons] at hy2
        rcases hy1 with hy1 | hy1
        · rcases hy2 with rfl | hy2
          · exact absurd (hQ₁sub y hy1) hu_not_c₁
          · exact absurd (hQ₂sub y hy2) (Finset.disjoint_left.mp hbelow_c_disj (hQ₁sub y hy1))
        · exact hy1
      -- Find the deepest proper ancestor `w` of `u` in `B`.
      let AncB : Finset H.verts := Finset.univ.filter fun w : H.verts =>
        w.1 ∈ B ∧ w ∈ (treePath htree r u).1.support ∧ w ≠ u
      have hAncB_ne : AncB.Nonempty := by
        obtain ⟨v₀, hv₀B, hv₀_ne⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) u.1
        have hvV : v₀ ∈ H.verts := (Finset.mem_filter.mp hv₀B).1
        obtain ⟨v, hvB, hv_ne_u⟩ : ∃ v : H.verts, v.1 ∈ B ∧ v ≠ u :=
          ⟨⟨v₀, hvV⟩, hv₀B, fun h => hv₀_ne (congrArg Subtype.val h)⟩
        by_cases hvu : v ∈ (treePath htree r u).1.support
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB, hvu, hv_ne_u⟩⟩
        · have huv_not : u ∉ (treePath htree r v).1.support := by
            intro huv
            cases hdv : (treePath htree r v).1.dropUntil u huv with
            | nil => exact absurd rfl hv_ne_u.symm
            | @cons _ c _ huc _ =>
              have hc_not_u : c ∉ (treePath htree r u).1.support := by
                rw [treePath_takeUntil htree huv]
                intro h
                have hnd := (treePath htree r v).2.support_nodup
                have hsp := SimpleGraph.Walk.take_spec (treePath htree r v).1 huv
                rw [← hsp, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
                exact hnd.2.2 c h c (by rw [hdv]; simp) rfl
              have hv_below : v ∈ below c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hsp := SimpleGraph.Walk.take_spec (treePath htree r v).1 huv
                rw [← hsp, SimpleGraph.Walk.support_append]
                exact List.mem_append_right _ (by rw [hdv]; simp)⟩
              exact hnoB_below_child c huc (fun h => hc_not_u (h ▸ hpu_mem)) v hv_below hvB
          obtain ⟨w, hwu, _, _, hw_ne_u, _, _, h3⟩ := treePath_lca_deg3 htree huv_not hvu
            (SimpleGraph.Walk.start_mem_support _) (SimpleGraph.Walk.start_mem_support _) (Or.inr hr_Tdeg)
          have hw_deg3 : H.deg w.1 = 3 := by
            have := hsub w.1 w.2; rw [hTdeg w] at h3; omega
          exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨w.2, hw_deg3⟩, hwu, hw_ne_u⟩⟩
      obtain ⟨w, hwAnc, hw_max⟩ := AncB.exists_max_image depth hAncB_ne
      have hwB : w.1 ∈ B := (Finset.mem_filter.mp hwAnc).2.1
      have hwu : w ∈ (treePath htree r u).1.support := (Finset.mem_filter.mp hwAnc).2.2.1
      have hw_ne_u : w ≠ u := (Finset.mem_filter.mp hwAnc).2.2.2
      cases hdw : (treePath htree r u).1.dropUntil w hwu with
      | nil => exact absurd rfl hw_ne_u
      | @cons _ a _ hwa _ =>
        have ha_u : a ∈ (treePath htree r u).1.support := by
          have hsp := SimpleGraph.Walk.take_spec (treePath htree r u).1 hwu
          rw [← hsp, SimpleGraph.Walk.support_append]
          exact List.mem_append_right _ (by rw [hdw]; simp)
        have ha_not_w : a ∉ (treePath htree r w).1.support := by
          rw [treePath_takeUntil htree hwu]
          intro h
          have hnd := (treePath htree r u).2.support_nodup
          have hsp := SimpleGraph.Walk.take_spec (treePath htree r u).1 hwu
          rw [← hsp, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
          exact hnd.2.2 a h a (by rw [hdw]; simp) rfl
        have ha_supp : (treePath htree r a).1.support = (treePath htree r w).1.support ++ [a] :=
          treePath_adj_step htree hwa ha_not_w
        have hda : depth a = depth w + 1 := treePath_length_of_adj_step htree hwa ha_not_w
        have hbelow_a_leaves : ∀ x ∈ below a, x.1 ∈ L → x = ℓ₁ ∨ x = ℓ₂ := by
          intro x hx hxL
          by_cases hux : u ∈ (treePath htree r x).1.support
          · have hx_ne_u : x ≠ u := by
              intro h; subst h; have := (Finset.mem_filter.mp hxL).2; omega
            cases hdux : (treePath htree r x).1.dropUntil u hux with
            | nil => exact absurd rfl hx_ne_u
            | @cons _ c _ huc _ =>
              have hc_not_u : c ∉ (treePath htree r u).1.support := by
                rw [treePath_takeUntil htree hux]
                intro h
                have hnd := (treePath htree r x).2.support_nodup
                have hsp := SimpleGraph.Walk.take_spec (treePath htree r x).1 hux
                rw [← hsp, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
                exact hnd.2.2 c h c (by rw [hdux]; simp) rfl
              have hc_in_cu : c ∈ cu_set :=
                Finset.mem_erase.mpr ⟨fun h => hc_not_u (h ▸ hpu_mem),
                  (SimpleGraph.mem_neighborFinset T u c).mpr huc⟩
              have hpair : ({c₁, c₂} : Finset H.verts) = cu_set :=
                Finset.eq_of_subset_of_card_le
                  (fun z hz => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> assumption)
                  (by rw [Finset.card_insert_of_notMem (by simp [hc_ne]), Finset.card_singleton, hcu_card])
              have hc_eq : c = c₁ ∨ c = c₂ := by
                rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hc_in_cu; exact hc_in_cu
              have hx_below_c : x ∈ below c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hsp := SimpleGraph.Walk.take_spec (treePath htree r x).1 hux
                rw [← hsp, SimpleGraph.Walk.support_append]
                exact List.mem_append_right _ (by rw [hdux]; simp)⟩
              rcases hc_eq with rfl | rfl
              · exact Or.inl (hℓ₁_uniq x hx_below_c hxL)
              · exact Or.inr (hℓ₂_uniq x hx_below_c hxL)
          · exfalso
            by_cases hxu : x ∈ (treePath htree r u).1.support
            · -- `x` is internal on `treePath r u` (`x ≠ r`, `x ≠ u`), so `T.degree x ≥ 2`, contradicting `x ∈ L`.
              have hx_ne_r : x ≠ r := by
                intro h; subst h; have := hbelow_depth a r hx; omega
              have hx_ne_u : x ≠ u := fun h => hux (h ▸ SimpleGraph.Walk.end_mem_support _)
              obtain ⟨px, hxpx, hpx_mem, _⟩ := tree_parent_children htree hx_ne_r
              cases hdx : (treePath htree r u).1.dropUntil x hxu with
              | nil => exact absurd rfl hx_ne_u
              | @cons _ nx _ hxnx _ =>
                have hnx_ne_px : nx ≠ px := by
                  intro h; subst nx
                  have hnd := (treePath htree r u).2.support_nodup
                  have hsp := SimpleGraph.Walk.take_spec (treePath htree r u).1 hxu
                  rw [← hsp, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
                  have hpx_take : px ∈ ((treePath htree r u).1.takeUntil x hxu).support := by
                    rw [← treePath_takeUntil htree hxu]; exact hpx_mem
                  exact hnd.2.2 px hpx_take px (by rw [hdx]; simp) rfl
                have h2_le : 2 ≤ T.degree x := by
                  rw [← SimpleGraph.card_neighborFinset_eq_degree]
                  have hsub2 : ({px, nx} : Finset H.verts) ⊆ T.neighborFinset x := by
                    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                    rw [SimpleGraph.mem_neighborFinset]; rcases hy with rfl | rfl <;> assumption
                  have hc2 : ({px, nx} : Finset H.verts).card = 2 := by
                    rw [Finset.card_insert_of_notMem (by simp [hnx_ne_px.symm]), Finset.card_singleton]
                  exact hc2 ▸ Finset.card_le_card hsub2
                have hxL_deg : H.deg x.1 = 1 := (Finset.mem_filter.mp hxL).2
                rw [hTdeg x] at h2_le; omega
            · obtain ⟨z, _, hzu, haz, _, hz_ne_u, _, h3⟩ := treePath_lca_deg3 htree hxu hux
                (Finset.mem_filter.mp hx).2 ha_u (Or.inr hr_Tdeg)
              have hz_deg3 : H.deg z.1 = 3 := by
                have := hsub z.1 z.2; rw [hTdeg z] at h3; omega
              have hzAnc : z ∈ AncB := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨z.2, hz_deg3⟩, hzu, hz_ne_u⟩
              have hdz_ge : depth a ≤ depth z :=
                hbelow_depth a z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haz⟩)
              have := hw_max z hzAnc
              omega
        have hP_coe_in_a : ∀ x ∈ P_coe, x ∈ below a := by
          intro x hx
          simp only [P_coe, List.mem_append, List.mem_reverse, List.mem_cons] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hx with hx1 | rfl | hx2
          · have h1 := (Finset.mem_filter.mp (hQ₁sub x hx1)).2
            have hu_c₁ : u ∈ (treePath htree r c₁).1.support := by
              rw [(hu_children c₁ hc₁_adj hc₁_ne_p).2]
              exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
            exact treePath_mem_trans htree ha_u (treePath_mem_trans htree hu_c₁ h1)
          · exact ha_u
          · have h2 := (Finset.mem_filter.mp (hQ₂sub x hx2)).2
            have hu_c₂ : u ∈ (treePath htree r c₂).1.support := by
              rw [(hu_children c₂ hc₂_adj hc₂_ne_p).2]
              exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
            exact treePath_mem_trans htree ha_u (treePath_mem_trans htree hu_c₂ h2)
        -- Form the strictly smaller subtree `H'` on `S' = H.verts \ delV`.
        let delV : Finset V := (below a).image Subtype.val
        let S' : Finset V := H.verts \ delV
        let H' : FinSubgraph G := {
          verts := S'
          adj := {
            Adj := fun x y => x ∈ S' ∧ y ∈ S' ∧ H.adj.Adj x y
            symm := ⟨fun _ _ ⟨hx, hy, hadj⟩ => ⟨hy, hx, hadj.symm⟩⟩
            loopless := ⟨fun _ ⟨_, _, hadj⟩ => hadj.ne rfl⟩
          }
          le := fun _ _ ⟨_, _, hadj⟩ => H.le hadj
          mem_of_adj := fun ⟨hx, _, _⟩ => hx
        }
        have hdelV_sub : delV ⊆ H.verts := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
        have hmem_delV : ∀ x : H.verts, x.1 ∈ delV ↔ x ∈ below a := by
          intro x; simp only [delV, Finset.mem_image]
          exact ⟨fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
        have hw_not_a : w ∉ below a := fun hw_a => ha_not_w (Finset.mem_filter.mp hw_a).2
        have hr_not_a : r ∉ below a := fun hr_a => by have := hbelow_depth a r hr_a; omega
        have hw_in_S' : w.1 ∈ S' := Finset.mem_sdiff.mpr ⟨w.2, by rwa [hmem_delV]⟩
        have hr_in_S' : r.1 ∈ S' := Finset.mem_sdiff.mpr ⟨r.2, by rwa [hmem_delV]⟩
        -- The ONLY edge between `S'` and `delV` in `T` is `{w, a}`.
        have hcut_edge : ∀ x y : H.verts, x ∉ below a → y ∈ below a → T.Adj x y → x = w ∧ y = a := by
          intro x y hx hy hxy
          have hy_ne_r : y ≠ r := fun h => hr_not_a (h ▸ hy)
          obtain ⟨py, hypy, hpy_mem, hy_ch⟩ := tree_parent_children htree hy_ne_r
          by_cases hxp : x = py
          · have hya : y = a := by
              by_contra hne
              have ha_mem : a ∈ (treePath htree r y).1.support := (Finset.mem_filter.mp hy).2
              have hpy_not_y : y ∉ (treePath htree r py).1.support := by
                intro hy_in
                have hlt1 := treePath_length_lt_of_mem_ne htree hy_in hypy.ne
                have hlt2 := treePath_length_lt_of_mem_ne htree hpy_mem hypy.ne.symm
                omega
              have hpy_supp : (treePath htree r y).1.support = (treePath htree r py).1.support ++ [y] :=
                treePath_adj_step htree hypy.symm hpy_not_y
              rw [hpy_supp, List.mem_append, List.mem_singleton] at ha_mem
              rcases ha_mem with ha_in | ha_eq
              · exact hx (hxp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_in⟩)
              · exact hne ha_eq.symm
            subst y
            have hpw : py = w := by
              rw [ha_supp, List.mem_append, List.mem_singleton] at hpy_mem
              rcases hpy_mem with hp_w | hp_a
              · by_contra hne_pw
                have hp1 : (⟨((treePath htree r w).1.dropUntil py hp_w).concat hwa, by
                    rw [SimpleGraph.Walk.isPath_concat]
                    refine ⟨(treePath htree r w).2.dropUntil hp_w, fun ha_in =>
                      ha_not_w (SimpleGraph.Walk.support_dropUntil_subset_support _ _ ha_in)⟩⟩ : T.Path py a) =
                    ⟨SimpleGraph.Walk.cons hypy.symm .nil,
                      SimpleGraph.Walk.IsPath.cons .nil (by simp [hypy.ne.symm])⟩ :=
                  (treePath_unique htree _).trans (treePath_unique htree _).symm
                have hlen := congrArg (fun p : T.Path py a => p.1.length) hp1
                simp only [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons,
                  SimpleGraph.Walk.length_nil] at hlen
                have hdrop0 : ((treePath htree r w).1.dropUntil py hp_w).length = 0 := by omega
                cases h : (treePath htree r w).1.dropUntil py hp_w with
                | nil => exact hne_pw rfl
                | cons _ _ => simp [h] at hdrop0
              · exact absurd hp_a hypy.ne.symm
            exact ⟨hxp.trans hpw, rfl⟩
          · exfalso
            have hs := (hy_ch x hxy.symm hxp).2
            exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hs]; exact List.mem_append_left _ (Finset.mem_filter.mp hy).2⟩)
        have hH'_tree : (H'.adj.induce (H'.verts : Set V)).IsTree := by
          refine ⟨?_, ?_⟩
          · refine { preconnected := ?_, nonempty := ⟨⟨r.1, hr_in_S'⟩⟩ }
            have hreach_r : ∀ x : H'.verts,
                (H'.adj.induce (H'.verts : Set V)).Reachable ⟨r.1, hr_in_S'⟩ x := by
              intro ⟨x, hxS'⟩
              have hxH : x ∈ H.verts := (Finset.mem_sdiff.mp hxS').1
              have hx_not_a : (⟨x, hxH⟩ : H.verts) ∉ below a :=
                (hmem_delV ⟨x, hxH⟩).not.mp (Finset.mem_sdiff.mp hxS').2
              have hall_in_S' : ∀ z ∈ (treePath htree r ⟨x, hxH⟩).1.support, z.1 ∈ S' := by
                intro z hz
                refine Finset.mem_sdiff.mpr ⟨z.2, (hmem_delV z).not.mpr fun hz_a => ?_⟩
                exact hx_not_a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  treePath_mem_trans htree (Finset.mem_filter.mp hz_a).2 hz⟩)
              have hlift : ∀ {y₁ y₂ : H.verts} (p : T.Walk y₁ y₂)
                  (hsupp : ∀ z ∈ p.support, z.1 ∈ S'),
                  (H'.adj.induce (H'.verts : Set V)).Reachable
                    ⟨y₁.1, hsupp y₁ (SimpleGraph.Walk.start_mem_support p)⟩
                    ⟨y₂.1, hsupp y₂ (SimpleGraph.Walk.end_mem_support p)⟩ := by
                intro y₁ y₂ p
                induction p with
                | nil => intro _; exact SimpleGraph.Reachable.refl _
                | @cons u₁ u₂ u₃ hadj rest ihp =>
                  intro hsupp
                  have hu₁ : u₁.1 ∈ S' := hsupp u₁ (by simp)
                  have hu₂ : u₂.1 ∈ S' := hsupp u₂ (by simp)
                  have hstep : (H'.adj.induce (H'.verts : Set V)).Adj ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩ :=
                    ⟨hu₁, hu₂, hadj⟩
                  exact hstep.reachable.trans (ihp fun z hz => hsupp z (by simp [hz]))
              exact hlift (treePath htree r ⟨x, hxH⟩).1 hall_in_S'
            intro x y; exact (hreach_r x).symm.trans (hreach_r y)
          · intro v c hc
            let emb : (H'.adj.induce (H'.verts : Set V)) →g T := {
              toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
              map_rel' := fun ⟨_, _, hadj⟩ => hadj
            }
            have hemb_inj : Function.Injective emb := fun x y h =>
              Subtype.ext (congrArg (fun z : H.verts => z.1) h)
            exact htree.isAcyclic (c.map emb) (hc.map hemb_inj)
        have hdeg_H' : ∀ x ∈ S', (x = w.1 → H'.deg x = 2) ∧ (x ≠ w.1 → H'.deg x = H.deg x) := by
          intro x hxS'
          have hxH : x ∈ H.verts := (Finset.mem_sdiff.mp hxS').1
          have hx_not_a : (⟨x, hxH⟩ : H.verts) ∉ below a :=
            (hmem_delV ⟨x, hxH⟩).not.mp (Finset.mem_sdiff.mp hxS').2
          have hnbr_eq : S'.filter (H'.adj.Adj x) = (H.verts.filter (H.adj.Adj x)) \ delV := by
            ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, H', S']
            exact ⟨fun ⟨⟨hyH, hy_not⟩, _, _, hxy⟩ => ⟨⟨hyH, hxy⟩, hy_not⟩,
                   fun ⟨⟨hyH, hxy⟩, hy_not⟩ => ⟨⟨hyH, hy_not⟩, Finset.mem_sdiff.mp hxS', ⟨hyH, hy_not⟩, hxy⟩⟩
          constructor
          · rintro rfl
            have hinter : (H.verts.filter (H.adj.Adj w.1)) ∩ delV = {a.1} := by
              ext y; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨hyH, hwy⟩, hy_del⟩
                exact congrArg Subtype.val
                  (hcut_edge w ⟨y, hyH⟩ hw_not_a ((hmem_delV ⟨y, hyH⟩).mp hy_del) hwy).2
              · rintro rfl
                exact ⟨⟨a.2, hwa⟩, (hmem_delV a).mpr
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Walk.end_mem_support _⟩)⟩
            have hdegw : H.deg w.1 = 3 := (Finset.mem_filter.mp hwB).2
            have hdegw' : (H.verts.filter (H.adj.Adj w.1)).card = 3 := by
              unfold FinSubgraph.deg at hdegw; convert hdegw
            have hdeg_H'_w : H'.deg w.1 = (S'.filter (H'.adj.Adj w.1)).card := by
              unfold FinSubgraph.deg; convert rfl
            rw [hdeg_H'_w, hnbr_eq]
            have hcard_sdiff := Finset.card_sdiff_add_card_inter (H.verts.filter (H.adj.Adj w.1)) delV
            rw [hinter, Finset.card_singleton] at hcard_sdiff
            omega
          · intro hxw
            have hdisj_x : Disjoint (H.verts.filter (H.adj.Adj x)) delV := by
              rw [Finset.disjoint_left]
              intro y hy hy_del
              rcases Finset.mem_filter.mp hy with ⟨hyH, hxy⟩
              exact hxw (congrArg Subtype.val
                (hcut_edge ⟨x, hxH⟩ ⟨y, hyH⟩ hx_not_a ((hmem_delV ⟨y, hyH⟩).mp hy_del) hxy).1)
            have h1 : H'.deg x = (S'.filter (H'.adj.Adj x)).card := by unfold FinSubgraph.deg; convert rfl
            have h2 : H.deg x = (H.verts.filter (H.adj.Adj x)).card := by unfold FinSubgraph.deg; convert rfl
            rw [h1, h2, hnbr_eq, Finset.sdiff_eq_self_of_disjoint hdisj_x]
        have hH'_sub : H'.MaxDegAtMost 3 := fun x hxS' => by
          by_cases hxw : x = w.1
          · rw [(hdeg_H' x hxS').1 hxw]; omega
          · rw [(hdeg_H' x hxS').2 hxw]; exact hsub x (Finset.mem_sdiff.mp hxS').1
        let L' := H'.leaves
        have hL'_eq : L' = L \ {ℓ₁.1, ℓ₂.1} := by
          ext x
          simp only [L', L, FinSubgraph.leaves, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hxS', hxdeg1⟩
            have hxw : x ≠ w.1 := fun h => by rw [(hdeg_H' x hxS').1 h] at hxdeg1; omega
            have hxH : x ∈ H.verts := (Finset.mem_sdiff.mp hxS').1
            have hx_not_del : x ∉ delV := (Finset.mem_sdiff.mp hxS').2
            rw [(hdeg_H' x hxS').2 hxw] at hxdeg1
            refine ⟨⟨hxH, hxdeg1⟩, ?_⟩
            rintro (rfl | rfl)
            · exact hx_not_del ((hmem_delV ℓ₁).mpr (hP_coe_in_a ℓ₁ (by
                simp only [P_coe, List.mem_append, List.mem_reverse]
                exact Or.inl (mem_of_getLast? hQ₁l))))
            · exact hx_not_del ((hmem_delV ℓ₂).mpr (hP_coe_in_a ℓ₂ (by
                simp only [P_coe, List.mem_append, List.mem_cons]
                exact Or.inr (Or.inr (mem_of_getLast? hQ₂l)))))
          · rintro ⟨⟨hxH, hxdeg1⟩, hx_not_pair⟩
            have hx_not_a : (⟨x, hxH⟩ : H.verts) ∉ below a := fun hx_a => by
              rcases hbelow_a_leaves ⟨x, hxH⟩ hx_a (Finset.mem_filter.mpr ⟨hxH, hxdeg1⟩) with h | h
              · exact hx_not_pair (Or.inl (congrArg Subtype.val h))
              · exact hx_not_pair (Or.inr (congrArg Subtype.val h))
            have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxH, (hmem_delV ⟨x, hxH⟩).not.mpr hx_not_a⟩
            have hxw : x ≠ w.1 := fun h => by have := (Finset.mem_filter.mp hwB).2; rw [h] at hxdeg1; omega
            exact ⟨hxS', by rw [(hdeg_H' x hxS').2 hxw]; exact hxdeg1⟩
        have hℓ₁_ne_ℓ₂ : ℓ₁.1 ≠ ℓ₂.1 := fun h =>
          Finset.disjoint_left.mp hbelow_c_disj hℓ₁_in (Subtype.ext h ▸ hℓ₂_in)
        have hL'_card : L'.card = L.card - 2 := by
          rw [hL'_eq, Finset.card_sdiff]
          have hsub_pair : ({ℓ₁.1, ℓ₂.1} : Finset V) ⊆ L := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          rw [Finset.inter_eq_left.mpr hsub_pair, Finset.card_insert_of_notMem (by simp [hℓ₁_ne_ℓ₂]),
            Finset.card_singleton]
        have hS'_card_ge2 : 2 ≤ S'.card := by
          have hsub_L' : L' ⊆ S' := Finset.filter_subset _ S'
          have := Finset.card_le_card hsub_L'; omega
        have hS'_lt : S'.card < n := by
          have ha_del : a.1 ∈ delV := (hmem_delV a).mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Walk.end_mem_support _⟩)
          have hcard_s : S'.card + delV.card = H.verts.card := Finset.card_sdiff_add_card_eq_card hdelV_sub
          have hdel_pos : 0 < delV.card := Finset.card_pos.mpr ⟨a.1, ha_del⟩
          omega
        obtain ⟨ℛ', hℛ'_prop, hℛ'_disj, hℛ'_card⟩ :=
          ih S'.card hS'_lt H' rfl hH'_tree hH'_sub hS'_card_ge2
        let P_new : List V := P_coe.map Subtype.val
        have ⟨hP_new, hP_new_H⟩ := lift_path_from_induce hP_coe
        have hP_new_del : ∀ x ∈ P_new, x ∈ delV := fun x hx => by
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          exact (hmem_delV y).mpr (hP_coe_in_a y hy)
        have hP_new_h : P_new.head? = some ℓ₁.1 := by
          simp only [P_new, P_coe, List.head?_map,
            List.head?_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hQ₁.1)]
          rw [List.head?_reverse, hQ₁l]; rfl
        have hP_new_l : P_new.getLast? = some ℓ₂.1 := by
          simp only [P_new, P_coe, List.getLast?_map]
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_cons_of_ne_nil hQ₂.1, hQ₂l]; rfl
        have hP_new_len : 2 ≤ P_new.length := by
          cases hm : P_new with
          | nil => simp [hm] at hP_new_h
          | cons a₀ t =>
            cases t with
            | nil => simp [hm] at hP_new_h hP_new_l; exact absurd (hP_new_h.symm.trans hP_new_l) hℓ₁_ne_ℓ₂
            | cons _ _ => simp
        have hP_not_mem : P_new ∉ ℛ' := fun hmem =>
          (Finset.mem_sdiff.mp ((hℛ'_prop P_new hmem).2.2.1 ℓ₁.1 (mem_of_head? hP_new_h))).2
            (hP_new_del ℓ₁.1 (mem_of_head? hP_new_h))
        refine ⟨insert P_new ℛ', ?_, ?_, ?_⟩
        · intro P hP
          rw [Finset.mem_insert] at hP
          rcases hP with rfl | hP'
          · exact ⟨hP_new, hP_new_len, hP_new_H, ⟨ℓ₁.1, hℓ₁L, hP_new_h⟩, ⟨ℓ₂.1, hℓ₂L, hP_new_l⟩⟩
          · obtain ⟨hPs, hPlen, hPv, ⟨u', hu', huh⟩, ⟨v', hv', hvl⟩⟩ := hℛ'_prop P hP'
            have hL'_sub : L' ⊆ L := by rw [hL'_eq]; exact Finset.sdiff_subset
            exact ⟨isSimplePath_mono (G₁ := H'.adj) (G₂ := H.adj) (fun _ _ ⟨_, _, hadj⟩ => hadj) hPs, hPlen,
              fun x hx => (Finset.mem_sdiff.mp (hPv x hx)).1,
              ⟨u', hL'_sub hu', huh⟩, ⟨v', hL'_sub hv', hvl⟩⟩
        · intro P hP Q hQ hne x hxP hxQ
          rw [Finset.mem_insert] at hP hQ
          rcases hP with rfl | hP' <;> rcases hQ with rfl | hQ'
          · exact hne rfl
          · exact (Finset.mem_sdiff.mp ((hℛ'_prop Q hQ').2.2.1 x hxQ)).2 (hP_new_del x hxP)
          · exact (Finset.mem_sdiff.mp ((hℛ'_prop P hP').2.2.1 x hxP)).2 (hP_new_del x hxQ)
          · exact hℛ'_disj P hP' Q hQ' hne x hxP hxQ
        · change L.card / 2 ≤ (insert P_new ℛ').card
          rw [Finset.card_insert_of_notMem hP_not_mem]
          change L'.card / 2 ≤ ℛ'.card at hℛ'_card
          rw [hL'_card] at hℛ'_card
          omega

/-! ## Theorem 6.3 (`GallaiGeneralization`) -/

/-- A valid subcubic forest in `G` with respect to `𝒜` (`[GSW, Proof of Theorem 6.3]`):
acyclic, no isolated vertices, maximum degree at most `3`, leaves equal to `V(F) ∩ ⋃ 𝒜`, and
at most one leaf in each `X ∈ 𝒜`. -/
private def IsValidGallaiForest {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (𝒜 : Finset (Finset V)) (F : FinSubgraph G) : Prop :=
  F.adj.IsAcyclic ∧
  (∀ v ∈ F.verts, 1 ≤ F.deg v ∧ F.deg v ≤ 3) ∧
  (∀ v ∈ F.verts, F.deg v = 1 ↔ v ∈ unionFamily 𝒜) ∧
  ∀ X ∈ 𝒜, (F.leaves ∩ X).card ≤ 1

/-- The empty subgraph is a valid Gallai forest. -/
private def emptyFinSubgraph {V : Type*} (G : SimpleGraph V) : FinSubgraph G where
  verts := ∅
  adj := ⊥
  le := bot_le
  mem_of_adj := fun h => False.elim h

private lemma emptyFinSubgraph_valid {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (𝒜 : Finset (Finset V)) : IsValidGallaiForest G 𝒜 (emptyFinSubgraph G) := by
  refine ⟨?_, by simp [emptyFinSubgraph], by simp [emptyFinSubgraph], ?_⟩
  · intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons hadj _ => exact False.elim hadj
  · intro X _
    have h0 : (emptyFinSubgraph G).leaves = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
        Finset.notMem_empty x (Finset.mem_filter.mp hx).1
    rw [h0]; simp

/-- The edge relation of a simple path `P : List V`. -/
private def pathAdj {V : Type*} (P : List V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ (i : ℕ) (hi : i + 1 < P.length),
    (P[i] = u ∧ P[i + 1] = v) ∨ (P[i] = v ∧ P[i + 1] = u)
  symm := ⟨fun _ _ ⟨hne, i, hi, h⟩ => ⟨hne.symm, i, hi, h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private lemma pathAdj_le {V : Type*} {G : SimpleGraph V} {P : List V} (hP : IsSimplePath G P) :
    pathAdj P ≤ G := by
  rintro u v ⟨_, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hP.2.2 i hi
  · exact (hP.2.2 i hi).symm

/-- Degrees of vertices along a simple path `P` of length `≥ 2`. -/
private lemma pathAdj_neighbors {V : Type*} [DecidableEq V] {P : List V} (hnd : P.Nodup)
    {i : ℕ} (hi : i < P.length) :
    letI := Classical.decPred ((pathAdj P).Adj (P[i]'hi))
    (P.toFinset.filter ((pathAdj P).Adj (P[i]'hi))) =
      (if h0 : 0 < i then {P[i - 1]'(by omega)} else ∅) ∪
      (if h1 : i + 1 < P.length then {P[i + 1]'h1} else ∅) := by
  classical
  ext y
  simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_union]
  constructor
  · rintro ⟨_, _, j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hji : j = i := nodup_getElem_inj hnd (by omega) hi h1
      subst hji; subst h2
      exact Or.inr (by simp [hj])
    · have hji : j + 1 = i := nodup_getElem_inj hnd hj hi h2
      have hi0 : 0 < i := by omega
      have hjm : j = i - 1 := by omega
      subst hjm; subst h1
      exact Or.inl (by simp [hi0])
  · intro hy
    rcases hy with hL | hR
    · split_ifs at hL with h0
      · rw [Finset.mem_singleton] at hL; subst hL
        have hne : P[i]'hi ≠ P[i - 1]'(by omega) := fun heq => by
          have := nodup_getElem_inj hnd hi (by omega) heq; omega
        refine ⟨List.getElem_mem _, hne, i - 1, by omega, Or.inr ⟨rfl, ?_⟩⟩
        congr 1; omega
      · simp at hL
    · split_ifs at hR with h1
      · rw [Finset.mem_singleton] at hR; subst hR
        have hne : P[i]'hi ≠ P[i + 1]'h1 := fun heq => by
          have := nodup_getElem_inj hnd hi h1 heq; omega
        exact ⟨List.getElem_mem _, hne, i, h1, Or.inl ⟨rfl, rfl⟩⟩
      · simp at hR

private lemma pathAdj_deg {V : Type*} [DecidableEq V] {P : List V} (hnd : P.Nodup)
    (hlen : 2 ≤ P.length) {i : ℕ} (hi : i < P.length) :
    letI := Classical.decPred ((pathAdj P).Adj (P[i]'hi))
    (P.toFinset.filter ((pathAdj P).Adj (P[i]'hi))).card =
      if i = 0 ∨ i + 1 = P.length then 1 else 2 := by
  classical
  rw [pathAdj_neighbors hnd hi]
  by_cases h0 : i = 0
  · subst h0
    have h1 : 0 + 1 < P.length := by omega
    simp [h1]
  · by_cases h1 : i + 1 = P.length
    · have hi0 : 0 < i := by omega
      simp [hi0, h1]
    · have hi0 : 0 < i := by omega
      have hi1 : i + 1 < P.length := by omega
      have hne : P[i - 1]'(by omega) ≠ P[i + 1]'hi1 := fun heq => by
        have := nodup_getElem_inj hnd (by omega) hi1 heq; omega
      simp [hi0, hi1, h0, h1, hne]

/-- Acyclicity of a single simple path `pathAdj P`. -/
private lemma pathAdj_isAcyclic {V : Type*} {P : List V} (hnd : P.Nodup) :
    (pathAdj P).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  rcases huv with ⟨hne, k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    intro p
    by_contra hnot
    have hinv : ∀ {a b : V} (w : (pathAdj P).Walk a b),
        s(u, v) ∉ w.edges →
        (∃ (i : ℕ) (hi : i < P.length), i ≤ k ∧ P[i]'hi = a) →
        (∃ (j : ℕ) (hj : j < P.length), j ≤ k ∧ P[j]'hj = b) := by
      intro a b w
      induction w with
      | nil => intro _ ha; exact ha
      | @cons a c d hac rest ih =>
        intro hne_e ⟨i, hi, hik, hia⟩
        have hnot_head : s(a, c) ≠ s(u, v) := fun heq => hne_e (by simp [heq])
        have hnot_rest : s(u, v) ∉ rest.edges := fun hm => hne_e (by simp [hm])
        rcases hac with ⟨_, j, hj, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩
        · have hji : j = i := nodup_getElem_inj hnd (by omega) hi (hj1.trans hia.symm)
          subst hji
          have hjk : j < k := by
            by_contra hge
            have hjeq : j = k := by omega
            subst hjeq
            have hau : a = u := hia.symm.trans h1
            have hcv : c = v := hj2.symm.trans h2
            exact hnot_head (by rw [hau, hcv])
          exact ih hnot_rest ⟨j + 1, hj, by omega, hj2⟩
        · have hji : j + 1 = i := nodup_getElem_inj hnd hj hi (hj2.trans hia.symm)
          exact ih hnot_rest ⟨j, by omega, by omega, hj1⟩
    obtain ⟨j, hj, hjk, hjv⟩ := hinv p hnot ⟨k, by omega, le_rfl, h1⟩
    have := nodup_getElem_inj hnd hj hk (hjv.trans h2.symm)
    omega
  · rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    intro p
    by_contra hnot
    have hinv : ∀ {a b : V} (w : (pathAdj P).Walk a b),
        s(u, v) ∉ w.edges →
        (∃ (i : ℕ) (hi : i < P.length), k + 1 ≤ i ∧ P[i]'hi = a) →
        (∃ (j : ℕ) (hj : j < P.length), k + 1 ≤ j ∧ P[j]'hj = b) := by
      intro a b w
      induction w with
      | nil => intro _ ha; exact ha
      | @cons a c d hac rest ih =>
        intro hne_e ⟨i, hi, hik, hia⟩
        have hnot_head : s(a, c) ≠ s(u, v) := fun heq => hne_e (by simp [heq])
        have hnot_rest : s(u, v) ∉ rest.edges := fun hm => hne_e (by simp [hm])
        rcases hac with ⟨_, j, hj, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩
        · have hji : j = i := nodup_getElem_inj hnd (by omega) hi (hj1.trans hia.symm)
          exact ih hnot_rest ⟨j + 1, hj, by omega, hj2⟩
        · have hji : j + 1 = i := nodup_getElem_inj hnd hj hi (hj2.trans hia.symm)
          have hjk : k < j := by
            by_contra hle
            have hjeq : j = k := by omega
            subst hjeq
            have hau : a = u := hia.symm.trans (by simpa [hji] using h2)
            have hcv : c = v := hj1.symm.trans h1
            exact hnot_head (by rw [hau, hcv])
          exact ih hnot_rest ⟨j, by omega, by omega, hj1⟩
    obtain ⟨j, hj, hjk, hjv⟩ := hinv p hnot ⟨k + 1, hk, le_rfl, h2⟩
    have := nodup_getElem_inj hnd hj (by omega) (hjv.trans h1.symm)
    omega

/-- Adding a vertex-disjoint simple graph `G₂` to an acyclic graph `G₁` preserves acyclicity. -/
private lemma sup_isAcyclic_of_disjoint {V : Type*} {G₁ G₂ : SimpleGraph V} {S₁ S₂ : Finset V}
    (h1 : G₁.IsAcyclic) (h2 : G₂.IsAcyclic)
    (hm1 : ∀ {u v}, G₁.Adj u v → u ∈ S₁) (hm2 : ∀ {u v}, G₂.Adj u v → u ∈ S₂)
    (hdisj : Disjoint S₁ S₂) : (G₁ ⊔ G₂).IsAcyclic := by
  intro v c hc
  -- Every edge of `c` lies in `G₁` (if `v ∈ S₁`) or `G₂` (if `v ∈ S₂`).
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ u _ hvu rest =>
    rcases hvu with hvu1 | hvu2
    · have hv1 : v ∈ S₁ := hm1 hvu1
      have hall1 : ∀ {a b : V} (w : (G₁ ⊔ G₂).Walk a b), a ∈ S₁ →
          ∃ w' : G₁.Walk a b, w'.support = w.support ∧ w'.edges = w.edges := by
        intro a b w
        induction w with
        | nil => intro _; exact ⟨.nil, rfl, rfl⟩
        | @cons x y z hxy r ih =>
          intro hx1
          rcases hxy with hxy1 | hxy2
          · obtain ⟨r', hrs, hre⟩ := ih (hm1 hxy1.symm)
            exact ⟨.cons hxy1 r', by simp [hrs], by simp [hre]⟩
          · exact absurd (hm2 hxy2) (Finset.disjoint_left.mp hdisj hx1)
      obtain ⟨c', hcs, hce⟩ := hall1 (.cons (Or.inl hvu1) rest) hv1
      refine h1 c' ?_
      rw [SimpleGraph.Walk.isCycle_def] at hc ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isTrail_def, hce]; exact hc.1.edges_nodup
      · intro hnil; rw [hnil] at hce; cases rest <;> simp at hce
      · rw [hcs]; exact hc.2.2
    · have hv2 : v ∈ S₂ := hm2 hvu2
      have hall2 : ∀ {a b : V} (w : (G₁ ⊔ G₂).Walk a b), a ∈ S₂ →
          ∃ w' : G₂.Walk a b, w'.support = w.support ∧ w'.edges = w.edges := by
        intro a b w
        induction w with
        | nil => intro _; exact ⟨.nil, rfl, rfl⟩
        | @cons x y z hxy r ih =>
          intro hx2
          rcases hxy with hxy1 | hxy2
          · exact absurd (hm1 hxy1) (Finset.disjoint_right.mp hdisj hx2)
          · obtain ⟨r', hrs, hre⟩ := ih (hm2 hxy2.symm)
            exact ⟨.cons hxy2 r', by simp [hrs], by simp [hre]⟩
      obtain ⟨c', hcs, hce⟩ := hall2 (.cons (Or.inr hvu2) rest) hv2
      refine h2 c' ?_
      rw [SimpleGraph.Walk.isCycle_def] at hc ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isTrail_def, hce]; exact hc.1.edges_nodup
      · intro hnil; rw [hnil] at hce; cases rest <;> simp at hce
      · rw [hcs]; exact hc.2.2

/-- Attaching an acyclic graph `G₂` to an acyclic graph `G₁` at a single cut-vertex `w` preserves
acyclicity. -/
private lemma sup_isAcyclic_of_single_meet {V : Type*} {G₁ G₂ : SimpleGraph V} {S₁ S₂ : Finset V}
    {w : V} (h1 : G₁.IsAcyclic) (h2 : G₂.IsAcyclic)
    (hm1 : ∀ {u v}, G₁.Adj u v → u ∈ S₁) (hm2 : ∀ {u v}, G₂.Adj u v → u ∈ S₂)
    (hmeet : ∀ x, x ∈ S₁ → x ∈ S₂ → x = w) : (G₁ ⊔ G₂).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  -- Show any edge in `G₁` (or `G₂`) is a bridge in `G₁ ⊔ G₂`: any walk avoiding `s(u, v)` can
  -- only switch between `G₁` and `G₂` at `w`, so deleting any `G₂`-excursion from `w` to `w`
  -- leaves a walk purely in `G₁` (or `G₂`) avoiding `s(u, v)`.
  have hbridge_side : ∀ {H₁ H₂ : SimpleGraph V} {A₁ A₂ : Finset V},
      H₁.IsAcyclic → (∀ {a b}, H₁.Adj a b → a ∈ A₁) → (∀ {a b}, H₂.Adj a b → a ∈ A₂) →
      (∀ x, x ∈ A₁ → x ∈ A₂ → x = w) →
      ∀ {a b : V}, H₁.Adj a b → (H₁ ⊔ H₂).IsBridge s(a, b) := by
    intro H₁ H₂ A₁ A₂ hH₁ hmA₁ hmA₂ hmt a b hab
    rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    intro p
    by_contra hnot
    -- Induct on `p.length` to build an `H₁`-walk avoiding `s(a, b)` between endpoints in `A₁`!
    have hproj : ∀ n : ℕ, ∀ {x y : V} (q : (H₁ ⊔ H₂).Walk x y), q.length = n →
        x ∈ A₁ → y ∈ A₁ → s(a, b) ∉ q.edges →
        ∃ q' : H₁.Walk x y, s(a, b) ∉ q'.edges := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x y q hqn hx hy hq_not
        cases q with
        | nil => exact ⟨.nil, by simp⟩
        | @cons _ z _ hxz rest =>
          rcases hxz with hxz1 | hxz2
          · have hz : z ∈ A₁ := hmA₁ hxz1.symm
            have hne : s(x, z) ≠ s(a, b) := fun h => hq_not (by simp [h])
            obtain ⟨r', hr'⟩ := ih rest.length (by simp at hqn; omega) rest rfl hz hy
              (fun hm => hq_not (by simp [hm]))
            exact ⟨.cons hxz1 r', by simp [hne.symm, hr']⟩
          · -- `x ∈ A₁ ∩ A₂`, so `x = w`! Find the FIRST vertex of `rest` that lies in `A₁` (must be `w`!).
            have hxw : x = w := hmt x hx (hmA₂ hxz2)
            -- `y ∈ A₁` lies in `rest.support`, so `rest` contains a vertex of `A₁`.
            -- Walk along `rest` until the first vertex `u' ∈ A₁`: before `u'`, every edge is in `H₂`,
            -- so `u' ∈ A₂`, hence `u' = w = x`! Drop the prefix to get a strictly shorter walk from `x` to `y`!
            have hfind : ∀ {z₀ y₀ : V} (r : (H₁ ⊔ H₂).Walk z₀ y₀), y₀ ∈ A₁ → z₀ ∈ A₂ →
                ∃ (r_suf : (H₁ ⊔ H₂).Walk w y₀), r_suf.length ≤ r.length ∧
                  (∀ e ∈ r_suf.edges, e ∈ r.edges) := by
              intro z₀ y₀ r
              induction r with
              | @nil z₀ =>
                intro hz₀1 hz₀2
                have hz₀w : z₀ = w := hmt z₀ hz₀1 hz₀2
                subst hz₀w
                exact ⟨.nil, le_rfl, fun _ h => h⟩
              | @cons z₁ z₂ z₃ hz₁₂ r' ihr =>
                intro hz₃1 hz₁2
                by_cases hz₁1 : z₁ ∈ A₁
                · have hz₁w : z₁ = w := hmt z₁ hz₁1 hz₁2
                  subst hz₁w
                  exact ⟨.cons hz₁₂ r', le_rfl, fun _ h => h⟩
                · rcases hz₁₂ with h1' | h2'
                  · exact absurd (hmA₁ h1') hz₁1
                  · obtain ⟨rs, hrslen, hrsed⟩ := ihr hz₃1 (hmA₂ h2'.symm)
                    exact ⟨rs, by simp; omega, fun e he => List.mem_cons_of_mem _ (hrsed e he)⟩
            obtain ⟨rs, hrslen, hrsed⟩ := hfind rest hy (hmA₂ hxz2.symm)
            subst hxw
            exact ih rs.length (by simp at hqn; omega) rs rfl hx hy
              (fun hm => hq_not (List.mem_cons_of_mem _ (hrsed _ hm)))
    obtain ⟨p', hp'⟩ := hproj p.length p rfl (hmA₁ hab) (hmA₁ hab.symm) hnot
    have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hH₁ hab
    exact hp' (SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp hbr p')
  rcases huv with h1' | h2'
  · exact hbridge_side h1 hm1 hm2 hmeet h1'
  · rw [sup_comm]
    exact hbridge_side h2 hm2 hm1 (fun x h2x h1x => hmeet x h1x h2x) h2'

/-- **Theorem 6.3 (`[GSW]`, `GallaiGeneralization`):**
For any finite graph `G`, family `𝒜` of vertex subsets of `G`, and `q : ℕ`:
1. either there exists an `𝒜`-linkage `ℛ` of size `q`, or
2. there exists `Z ⊆ V(G)` with `|Z| < 4q` such that every `𝒜`-path in `G - Z` has an endpoint in
   some set `X ∈ 𝒜` with `X ∩ Z ≠ ∅`. -/
public theorem gallai_generalization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (𝒜 : Finset (Finset V)) (q : ℕ) :
    (∃ ℛ : Finset (List V), IsFamilyLinkage G 𝒜 ℛ ∧ ℛ.card = q) ∨
    (∃ Z : Finset V, Z.card < 4 * q ∧
      ∀ P : List V, IsFamilyPath G 𝒜 P → (∀ v ∈ P, v ∉ Z) →
        ∃ X ∈ 𝒜, (∃ u ∈ pathEnds P, u ∈ X) ∧ (X ∩ Z).Nonempty) := by
  classical
  -- Trivial case `q = 0`: empty linkage satisfies (1).
  by_cases hq0 : q = 0
  · subst hq0
    left
    exact ⟨∅, ⟨by simp, by simp [PairwiseDisjointPaths], by simp⟩, rfl⟩
  have hq_pos : 1 ≤ q := by omega
  -- Pick a vertex-cardinality-maximal valid Gallai forest `F`.
  let P_sz : ℕ → Prop := fun k => ∃ F : FinSubgraph G, IsValidGallaiForest G 𝒜 F ∧ F.verts.card = k
  let k_max := Nat.findGreatest P_sz (Fintype.card V)
  have hP0 : P_sz 0 := ⟨emptyFinSubgraph G, emptyFinSubgraph_valid G 𝒜, rfl⟩
  have hk_spec : P_sz k_max := Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨F, hF_valid, hF_card⟩ := hk_spec
  have hF_max : ∀ F' : FinSubgraph G, IsValidGallaiForest G 𝒜 F' → F'.verts.card ≤ F.verts.card := by
    intro F' hF'
    rw [hF_card]
    exact Nat.le_findGreatest (Finset.card_le_univ F'.verts) ⟨F', hF', rfl⟩
  -- Leaf set `Z₁` and degree-3 set `Z₃` of `F`.
  let Z₁ : Finset V := F.leaves
  let Z₃ : Finset V := F.deg3Verts
  let Z : Finset V := Z₁ ∪ Z₃
  -- Decompose `F` into its connected components on `F.verts`, apply `leaf_to_leaf_paths` to each,
  -- and count `|Z₁|`, `|Z₃|`, and total leaf-to-leaf paths `|ℛ|`.
  let TF := F.adj.induce (F.verts : Set V)
  let _ : Fintype TF.ConnectedComponent := Fintype.ofFinite _
  -- For each connected component `c` of `TF`, build its `FinSubgraph G` `compSub c`.
  let compVerts : TF.ConnectedComponent → Finset V :=
    fun c => F.verts.filter (fun v => ∃ hv : v ∈ F.verts, TF.connectedComponentMk ⟨v, hv⟩ = c)
  let compSub : TF.ConnectedComponent → FinSubgraph G := fun c => {
    verts := compVerts c
    adj := {
      Adj := fun x y => x ∈ compVerts c ∧ y ∈ compVerts c ∧ F.adj.Adj x y
      symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => h.ne rfl⟩
    }
    le := fun _ _ ⟨_, _, h⟩ => F.le h
    mem_of_adj := fun ⟨hx, _, _⟩ => hx
  }
  -- Component properties: same degrees as `F`, each is a subcubic tree with `≥ 2` vertices.
  have hcomp_deg : ∀ c (v : V), v ∈ compVerts c → (compSub c).deg v = F.deg v := by
    intro c v hv
    obtain ⟨hvF, hv_eq⟩ := (Finset.mem_filter.mp hv).2
    unfold FinSubgraph.deg
    congr 1
    ext u
    simp only [Finset.mem_filter, compSub, compVerts]
    constructor
    · rintro ⟨⟨huF, _⟩, _, _, hvu⟩; exact ⟨huF, hvu⟩
    · rintro ⟨huF, hvu⟩
      have hreach : TF.Reachable ⟨v, hvF⟩ ⟨u, huF⟩ := SimpleGraph.Adj.reachable hvu
      have hceq : TF.connectedComponentMk ⟨u, huF⟩ = c := by
        rw [← hv_eq]; exact SimpleGraph.ConnectedComponent.eq.mpr hreach.symm
      exact ⟨⟨huF, huF, hceq⟩, ⟨hvF, hvF, hv_eq⟩, ⟨huF, huF, hceq⟩, hvu⟩
  have hcomp_tree : ∀ c : TF.ConnectedComponent,
      ((compSub c).adj.induce ((compSub c).verts : Set V)).IsTree := by
    intro c
    obtain ⟨⟨v₀, hv₀F⟩, hv₀c⟩ := c.exists_rep
    have hv₀_in : v₀ ∈ compVerts c := Finset.mem_filter.mpr ⟨hv₀F, hv₀F, hv₀c⟩
    refine ⟨{ preconnected := ?_, nonempty := ⟨⟨v₀, hv₀_in⟩⟩ }, ?_⟩
    · intro ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨hxF, hxc⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hyF, hyc⟩ := (Finset.mem_filter.mp hy).2
      have hreach : TF.Reachable ⟨x, hxF⟩ ⟨y, hyF⟩ :=
        SimpleGraph.ConnectedComponent.exact (hxc.trans hyc.symm)
      obtain ⟨w⟩ := hreach
      have hlift : ∀ {a b : F.verts} (p : TF.Walk a b) (hac : TF.connectedComponentMk a = c),
          ((compSub c).adj.induce ((compSub c).verts : Set V)).Reachable
            ⟨a.1, Finset.mem_filter.mpr ⟨a.2, a.2, hac⟩⟩
            ⟨b.1, Finset.mem_filter.mpr ⟨b.2, b.2, by
              rw [← hac]
              exact SimpleGraph.ConnectedComponent.eq.mpr p.reachable.symm⟩⟩ := by
        intro a b p
        induction p with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ a₃ hadj rest ih =>
          intro ha₁c
          have ha₂c : TF.connectedComponentMk a₂ = c := by
            rw [← ha₁c]; exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm
          have hstep : ((compSub c).adj.induce ((compSub c).verts : Set V)).Adj
              ⟨a₁.1, Finset.mem_filter.mpr ⟨a₁.2, a₁.2, ha₁c⟩⟩
              ⟨a₂.1, Finset.mem_filter.mpr ⟨a₂.2, a₂.2, ha₂c⟩⟩ :=
            ⟨Finset.mem_filter.mpr ⟨a₁.2, a₁.2, ha₁c⟩,
             Finset.mem_filter.mpr ⟨a₂.2, a₂.2, ha₂c⟩, hadj⟩
          exact hstep.reachable.trans (ih ha₂c)
      exact hlift w hxc
    · intro v p hp
      let emb : ((compSub c).adj.induce ((compSub c).verts : Set V)) →g F.adj := {
        toFun := Subtype.val
        map_rel' := fun ⟨_, _, h⟩ => h
      }
      exact hF_valid.1 (p.map emb) (hp.map Subtype.val_injective)
  have hcomp_card2 : ∀ c : TF.ConnectedComponent, 2 ≤ (compVerts c).card := by
    intro c
    obtain ⟨⟨v, hvF⟩, hvc⟩ := c.exists_rep
    have hv_in : v ∈ compVerts c := Finset.mem_filter.mpr ⟨hvF, hvF, hvc⟩
    have hdeg1 : 1 ≤ (compSub c).deg v := by rw [hcomp_deg c v hv_in]; exact (hF_valid.2.1 v hvF).1
    have hpos : 0 < ((compSub c).verts.filter ((compSub c).adj.Adj v)).card := by
      unfold FinSubgraph.deg at hdeg1; convert Nat.lt_of_lt_of_le Nat.zero_lt_one hdeg1
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_filter.mp hu with ⟨hu_in, hvu⟩
    have hne : u ≠ v := hvu.ne.symm
    have hsub2 : ({u, v} : Finset V) ⊆ compVerts c := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc2 : ({u, v} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    exact hc2 ▸ Finset.card_le_card hsub2
  have hcomp_sub : ∀ c : TF.ConnectedComponent, (compSub c).MaxDegAtMost 3 := fun c v hv => by
    rw [hcomp_deg c v hv]; exact (hF_valid.2.1 v (Finset.mem_filter.mp hv).1).2
  -- Extract `ℛ_c` for every component `c` via Proposition 6.4 (`leaf_to_leaf_paths`).
  have hex_comp : ∀ c : TF.ConnectedComponent,
      ∃ ℛc : Finset (List V),
        (∀ P ∈ ℛc, IsSimplePath (compSub c).adj P ∧ 2 ≤ P.length ∧
          (∀ x ∈ P, x ∈ compVerts c) ∧
          (∃ u ∈ Z₁, P.head? = some u) ∧ (∃ v ∈ Z₁, P.getLast? = some v)) ∧
        PairwiseDisjointPaths ℛc ∧
        (compVerts c ∩ Z₁).card / 2 ≤ ℛc.card := by
    intro c
    obtain ⟨ℛc, hP, hD, hC⟩ := leaf_to_leaf_paths (compSub c) (hcomp_tree c) (hcomp_sub c) (hcomp_card2 c)
    have hL_eq : (compSub c).leaves = compVerts c ∩ Z₁ := by
      ext v; simp only [FinSubgraph.leaves, Finset.mem_filter, Finset.mem_inter, Z₁, compSub]
      constructor
      · rintro ⟨hv, hd⟩
        rw [hcomp_deg c v hv] at hd
        exact ⟨hv, (Finset.mem_filter.mp hv).1, hd⟩
      · rintro ⟨hv, _, hd⟩
        exact ⟨hv, by rw [hcomp_deg c v hv]; exact hd⟩
    refine ⟨ℛc, ?_, hD, by rwa [← hL_eq]⟩
    intro P hPm
    obtain ⟨hs, hlen, hmem, ⟨u, hu, huh⟩, ⟨v, hv, hvl⟩⟩ := hP P hPm
    rw [hL_eq] at hu hv
    exact ⟨hs, hlen, hmem, ⟨u, (Finset.mem_inter.mp hu).2, huh⟩, ⟨v, (Finset.mem_inter.mp hv).2, hvl⟩⟩
  choose ℛc hℛc_prop hℛc_disj hℛc_card using hex_comp
  let ℛ : Finset (List V) := Finset.univ.biUnion ℛc
  -- Pairwise disjointness of components.
  have hcomp_disj : ∀ c₁ c₂ : TF.ConnectedComponent, c₁ ≠ c₂ →
      Disjoint (compVerts c₁) (compVerts c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨hvF, h1⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hv₂).2
    exact hne (h1.symm.trans h2)
  have hℛc_disj_sets : Set.PairwiseDisjoint (Finset.univ : Finset TF.ConnectedComponent) ℛc := by
    intro c₁ _ c₂ _ hne
    change Disjoint (ℛc c₁) (ℛc c₂)
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    obtain ⟨hPs, _, hmem1, _⟩ := hℛc_prop c₁ P hP1
    obtain ⟨_, _, hmem2, _⟩ := hℛc_prop c₂ P hP2
    cases P with
    | nil => exact hPs.1 rfl
    | cons x _ =>
      exact Finset.disjoint_left.mp (hcomp_disj c₁ c₂ hne)
        (hmem1 x List.mem_cons_self) (hmem2 x List.mem_cons_self)
  -- Check that `ℛ` is an `𝒜`-linkage in `G`!
  have hℛ_link : IsFamilyLinkage G 𝒜 ℛ := by
    refine ⟨?_, ?_, ?_⟩
    · intro P hPm
      rcases Finset.mem_biUnion.mp hPm with ⟨c, _, hPc⟩
      obtain ⟨hPs, hlen, hmem, ⟨u, huZ₁, huh⟩, ⟨v, hvZ₁, hvl⟩⟩ := hℛc_prop c P hPc
      have hPsG : IsSimplePath G P := isSimplePath_mono (compSub c).le hPs
      have huF : u ∈ F.verts := (Finset.mem_filter.mp huZ₁).1
      have hvF : v ∈ F.verts := (Finset.mem_filter.mp hvZ₁).1
      have huA : u ∈ unionFamily 𝒜 := (hF_valid.2.2.1 u huF).mp (Finset.mem_filter.mp huZ₁).2
      have hvA : v ∈ unionFamily 𝒜 := (hF_valid.2.2.1 v hvF).mp (Finset.mem_filter.mp hvZ₁).2
      have huv : u ≠ v := head?_ne_getLast?_of_nodup hPs.2.1 hlen huh hvl
      refine ⟨hPsG, hlen, u, v, huh, hvl, huA, hvA, ?_, ?_⟩
      · -- Every internal vertex of `P` has degree `≥ 2` in `F`, hence `∉ unionFamily 𝒜`.
        intro x hx hxA
        rw [mem_pathInner_iff hPs.2.1 huh hvl] at hx
        rcases hx with ⟨hxP, hxu, hxv⟩
        have hxF : x ∈ F.verts := (Finset.mem_filter.mp (hmem x hxP)).1
        have hx_deg1 : F.deg x = 1 := (hF_valid.2.2.1 x hxF).mpr hxA
        -- But `x` is internal on `P`, so it has two distinct neighbors in `P` (adjacent in `F.adj`)!
        rcases List.mem_iff_getElem.mp hxP with ⟨i, hi, rfl⟩
        have hi0 : 0 < i := by
          by_contra h0
          have hi0' : i = 0 := by omega
          subst hi0'
          have : P.head? = some (P[0]'hi) := by rw [List.head?_eq_getElem?]; simp [hi]
          exact hxu (Option.some.inj (this.symm.trans huh))
        have hi1 : i + 1 < P.length := by
          by_contra h1
          have hi1' : i = P.length - 1 := by omega
          have : P.getLast? = some (P[i]'hi) := by
            rw [List.getLast?_eq_getLast_of_ne_nil hPs.1, List.getLast_eq_getElem]
            congr 2
            exact hi1'.symm
          exact hxv (Option.some.inj (this.symm.trans hvl))
        have hadj1 : F.adj.Adj P[i] (P[i - 1]'(by omega)) :=
          ((hPs.2.2 (i - 1) (by omega)).2.2).symm |> fun h => by
            have heq : i - 1 + 1 = i := by omega
            simpa [heq] using h
        have hadj2 : F.adj.Adj P[i] (P[i + 1]'hi1) := (hPs.2.2 i hi1).2.2
        have hne_nb : P[i - 1]'(by omega) ≠ P[i + 1]'hi1 := fun heq => by
          have := nodup_getElem_inj hPs.2.1 (by omega) hi1 heq
          omega
        have h2_le : 2 ≤ F.deg (P[i]'hi) := by
          unfold FinSubgraph.deg
          have hsub2 : ({P[i - 1]'(by omega), P[i + 1]'hi1} : Finset V) ⊆
              F.verts.filter (F.adj.Adj (P[i]'hi)) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hmem _ (List.getElem_mem _))).1, hadj1⟩
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hmem _ (List.getElem_mem _))).1, hadj2⟩
          have hc2 : ({P[i - 1]'(by omega), P[i + 1]'hi1} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hne_nb]), Finset.card_singleton]
          exact hc2 ▸ Finset.card_le_card hsub2
        omega
      · intro X hX ⟨huX, hvX⟩
        have hsub2 : ({u, v} : Finset V) ⊆ Z₁ ∩ X := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨huZ₁, huX⟩
          · exact Finset.mem_inter.mpr ⟨hvZ₁, hvX⟩
        have hc2 : ({u, v} : Finset V).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
        have hle1 : (Z₁ ∩ X).card ≤ 1 := hF_valid.2.2.2 X hX
        have := Finset.card_le_card hsub2
        omega
    · intro P hP Q hQ hne x hxP hxQ
      rcases Finset.mem_biUnion.mp hP with ⟨c₁, _, hP1⟩
      rcases Finset.mem_biUnion.mp hQ with ⟨c₂, _, hQ2⟩
      by_cases hc : c₁ = c₂
      · subst hc; exact hℛc_disj c₁ P hP1 Q hQ2 hne x hxP hxQ
      · exact Finset.disjoint_left.mp (hcomp_disj c₁ c₂ hc)
          ((hℛc_prop c₁ P hP1).2.2.1 x hxP) ((hℛc_prop c₂ Q hQ2).2.2.1 x hxQ)
    · intro X hX P hP Q hQ hne u hu v hv ⟨huX, hvX⟩
      rcases Finset.mem_biUnion.mp hP with ⟨c₁, _, hP1⟩
      rcases Finset.mem_biUnion.mp hQ with ⟨c₂, _, hQ2⟩
      have huZ₁ : u ∈ Z₁ := by
        obtain ⟨_, _, _, ⟨u₁, hu₁, hh⟩, ⟨v₁, hv₁, hl⟩⟩ := hℛc_prop c₁ P hP1
        rcases hu with h | h
        · rw [hh] at h; exact (Option.some.inj h) ▸ hu₁
        · rw [hl] at h; exact (Option.some.inj h) ▸ hv₁
      have hvZ₁ : v ∈ Z₁ := by
        obtain ⟨_, _, _, ⟨u₂, hu₂, hh⟩, ⟨v₂, hv₂, hl⟩⟩ := hℛc_prop c₂ Q hQ2
        rcases hv with h | h
        · rw [hh] at h; exact (Option.some.inj h) ▸ hu₂
        · rw [hl] at h; exact (Option.some.inj h) ▸ hv₂
      have huP : u ∈ P := by rcases hu with h | h; exact mem_of_head? h; exact mem_of_getLast? h
      have hvQ : v ∈ Q := by rcases hv with h | h; exact mem_of_head? h; exact mem_of_getLast? h
      have huv : u ≠ v := by
        intro h; subst h
        by_cases hc : c₁ = c₂
        · subst hc; exact hℛc_disj c₁ P hP1 Q hQ2 hne u huP hvQ
        · exact Finset.disjoint_left.mp (hcomp_disj c₁ c₂ hc)
            ((hℛc_prop c₁ P hP1).2.2.1 u huP) ((hℛc_prop c₂ Q hQ2).2.2.1 u hvQ)
      have hsub2 : ({u, v} : Finset V) ⊆ Z₁ ∩ X := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      have hc2 : ({u, v} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
      have hle1 : (Z₁ ∩ X).card ≤ 1 := hF_valid.2.2.2 X hX
      have := Finset.card_le_card hsub2
      omega
  -- If `q ≤ ℛ.card`, take a `q`-element subset of `ℛ` → Branch (1)!
  by_cases hq_le : q ≤ ℛ.card
  · left
    obtain ⟨ℛ', hℛ'_sub, hℛ'_card⟩ := Finset.exists_subset_card_eq hq_le
    refine ⟨ℛ', ⟨fun P hP => hℛ_link.1 P (hℛ'_sub hP),
      fun P hP Q hQ => hℛ_link.2.1 P (hℛ'_sub hP) Q (hℛ'_sub hQ),
      fun X hX P hP Q hQ => hℛ_link.2.2 X hX P (hℛ'_sub hP) Q (hℛ'_sub hQ)⟩, hℛ'_card⟩
  -- Otherwise `ℛ.card < q` → Branch (2) with `Z = Z₁ ∪ Z₃`!
  right
  refine ⟨Z, ?_, ?_⟩
  · -- Bound `|Z| < 4 * q`:
    -- Sum `|Z₁ ∩ C| + |Z₃ ∩ C| = 2(|Z₁ ∩ C| - 1) ≤ 4 * |ℛc c|` over all components `c`!
    have hZ_part : ∀ v ∈ Z, ∃ c : TF.ConnectedComponent, v ∈ compVerts c := by
      intro v hv
      have hvF : v ∈ F.verts := by
        rcases Finset.mem_union.mp hv with h | h <;> exact (Finset.mem_filter.mp h).1
      exact ⟨TF.connectedComponentMk ⟨v, hvF⟩, Finset.mem_filter.mpr ⟨hvF, hvF, rfl⟩⟩
    have hZ_eq : Z = Finset.univ.biUnion (fun c => compVerts c ∩ Z) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · intro hv; obtain ⟨c, hc⟩ := hZ_part v hv; exact ⟨c, hc, hv⟩
      · rintro ⟨_, _, hv⟩; exact hv
    have hZ_disj : Set.PairwiseDisjoint (Finset.univ : Finset TF.ConnectedComponent)
        (fun c => compVerts c ∩ Z) := fun c₁ _ c₂ _ hne =>
      (hcomp_disj c₁ c₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hZ_card : Z.card = ∑ c : TF.ConnectedComponent, (compVerts c ∩ Z).card := by
      conv_lhs => rw [hZ_eq]
      exact Finset.card_biUnion hZ_disj
    have hcomp_Z_le : ∀ c : TF.ConnectedComponent, (compVerts c ∩ Z).card ≤ 4 * (ℛc c).card := by
      intro c
      have ⟨h3_eq, h1_ge2⟩ := subcubic_tree_leaves_and_deg3 (compSub c) (hcomp_tree c)
        (hcomp_sub c) (hcomp_card2 c)
      have hL1 : (compSub c).leaves = compVerts c ∩ Z₁ := by
        ext v; simp only [FinSubgraph.leaves, Finset.mem_filter, Finset.mem_inter, Z₁, compSub]
        constructor
        · rintro ⟨hv, hd⟩; rw [hcomp_deg c v hv] at hd; exact ⟨hv, (Finset.mem_filter.mp hv).1, hd⟩
        · rintro ⟨hv, _, hd⟩; exact ⟨hv, by rw [hcomp_deg c v hv]; exact hd⟩
      have hL3 : (compSub c).deg3Verts = compVerts c ∩ Z₃ := by
        ext v; simp only [FinSubgraph.deg3Verts, Finset.mem_filter, Finset.mem_inter, Z₃, compSub]
        constructor
        · rintro ⟨hv, hd⟩; rw [hcomp_deg c v hv] at hd; exact ⟨hv, (Finset.mem_filter.mp hv).1, hd⟩
        · rintro ⟨hv, _, hd⟩; exact ⟨hv, by rw [hcomp_deg c v hv]; exact hd⟩
      rw [hL1] at h3_eq h1_ge2
      rw [hL3] at h3_eq
      have hdisj13 : Disjoint (compVerts c ∩ Z₁) (compVerts c ∩ Z₃) := by
        rw [Finset.disjoint_left]
        intro v h1 h3
        have d1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        have d3 := (Finset.mem_filter.mp (Finset.mem_inter.mp h3).2).2
        omega
      have hunion13 : compVerts c ∩ Z = (compVerts c ∩ Z₁) ∪ (compVerts c ∩ Z₃) := by
        ext v; simp [Z, Finset.mem_inter, Finset.mem_union, and_or_left]
      rw [hunion13, Finset.card_union_of_disjoint hdisj13]
      have hrc := hℛc_card c
      omega
    have hℛ_card : ℛ.card = ∑ c : TF.ConnectedComponent, (ℛc c).card :=
      Finset.card_biUnion hℛc_disj_sets
    have hsum_le : Z.card ≤ 4 * ℛ.card := by
      rw [hZ_card, hℛ_card, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => hcomp_Z_le c
    omega
  · -- Every `𝒜`-path `P` in `G - Z` has an endpoint in some `X ∈ 𝒜` with `X ∩ Z ≠ ∅`.
    intro P hP hPZ
    rcases hP with ⟨hPs, hPlen, u, v, huh, hvl, huA, hvA, hPinner, hPnoX⟩
    -- Check whether `P` intersects `F.verts` (handling both disjoint and intersecting cases!).
    by_cases hdisj_F : ∀ x ∈ P, x ∉ F.verts
    · -- Case 1: `P` is completely disjoint from `F.verts` (`[GSW]` missed this case!).
      -- Forming `F' = F ∪ P` preserves all conditions of `IsValidGallaiForest` EXCEPT possibly
      -- having two leaves in some `X ∈ 𝒜`. By maximality of `F`, `F'` MUST violate that condition!
      let F' : FinSubgraph G := {
        verts := F.verts ∪ P.toFinset
        adj := F.adj ⊔ pathAdj P
        le := sup_le F.le (pathAdj_le hPs)
        mem_of_adj := by
          rintro a b (h1 | h2)
          · exact Finset.mem_union_left _ (F.mem_of_adj h1)
          · rcases h2 with ⟨_, i, hi, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
            · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _))
            · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _))
      }
      have hdisj_FP : Disjoint F.verts P.toFinset := Finset.disjoint_left.mpr fun x hxF hxP =>
        hdisj_F x (List.mem_toFinset.mp hxP) hxF
      have hF'_deg : ∀ x ∈ F'.verts,
          (x ∈ F.verts → F'.deg x = F.deg x) ∧
          (x ∈ P.toFinset → F'.deg x = (P.toFinset.filter ((pathAdj P).Adj x)).card) := by
        intro x _
        constructor
        · intro hxF
          unfold FinSubgraph.deg
          congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_union, F']
          constructor
          · rintro ⟨hy, h1 | h2⟩
            · exact ⟨F.mem_of_adj h1.symm, h1⟩
            · rcases h2 with ⟨_, i, hi, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
              · exact absurd (List.getElem_mem _) (fun hm => hdisj_F _ hm hxF)
              · exact absurd (List.getElem_mem _) (fun hm => hdisj_F _ hm hxF)
          · rintro ⟨hyF, h1⟩; exact ⟨Or.inl hyF, Or.inl h1⟩
        · intro hxP
          unfold FinSubgraph.deg
          congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_union, F']
          constructor
          · rintro ⟨hy, h1 | h2⟩
            · exact absurd (F.mem_of_adj h1) (hdisj_F x (List.mem_toFinset.mp hxP))
            · rcases h2 with ⟨hne, i, hi, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩
              · exact ⟨List.mem_toFinset.mpr (h2' ▸ List.getElem_mem _), hne, i, hi, Or.inl ⟨h1', h2'⟩⟩
              · exact ⟨List.mem_toFinset.mpr (h1' ▸ List.getElem_mem _), hne, i, hi, Or.inr ⟨h1', h2'⟩⟩
          · rintro ⟨hyP, h2⟩; exact ⟨Or.inr hyP, Or.inr h2⟩
      -- If no `X ∈ 𝒜` contained both an endpoint of `P` and a leaf of `F`, then `F'` would be valid
      -- with strictly more vertices than `F`, contradicting `hF_max`!
      by_contra hno
      push Not at hno
      have hF'_valid : IsValidGallaiForest G 𝒜 F' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact sup_isAcyclic_of_disjoint hF_valid.1 (pathAdj_isAcyclic hPs.2.1)
            (fun h => F.mem_of_adj h)
            (fun ⟨_, i, hi, h⟩ => by
              rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
            hdisj_FP
        · intro x hx
          rcases Finset.mem_union.mp hx with hxF | hxP
          · rw [(hF'_deg x hx).1 hxF]; exact hF_valid.2.1 x hxF
          · rw [(hF'_deg x hx).2 hxP]
            rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hxP) with ⟨i, hi, rfl⟩
            rw [pathAdj_deg hPs.2.1 hPlen hi]
            split_ifs <;> omega
        · intro x hx
          rcases Finset.mem_union.mp hx with hxF | hxP
          · rw [(hF'_deg x hx).1 hxF]; exact hF_valid.2.2.1 x hxF
          · rw [(hF'_deg x hx).2 hxP]
            rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hxP) with ⟨i, hi, rfl⟩
            rw [pathAdj_deg hPs.2.1 hPlen hi]
            by_cases hend : i = 0 ∨ i + 1 = P.length
            · simp only [hend, ↓reduceIte, true_iff]
              rcases hend with rfl | hlast
              · have : P[0]'hi = u := by
                  have h' : P.head? = some (P[0]'hi) := by rw [List.head?_eq_getElem?]; simp [hi]
                  exact Option.some.inj (h'.symm.trans huh)
                rwa [this]
              · have : P[i]'hi = v := by
                  have h' : P.getLast? = some (P[i]'hi) := by
                    rw [List.getLast?_eq_getLast_of_ne_nil hPs.1, List.getLast_eq_getElem]; congr 2; omega
                  exact Option.some.inj (h'.symm.trans hvl)
                rwa [this]
            · simp only [hend, ↓reduceIte, OfNat.ofNat_ne_one, false_iff]
              have hne_u : P[i]'hi ≠ u := fun h => by
                have h0 : P[0]'(by omega) = u := by
                  have h' : P.head? = some (P[0]'(by omega)) := by rw [List.head?_eq_getElem?]; simp
                  exact Option.some.inj (h'.symm.trans huh)
                have := nodup_getElem_inj hPs.2.1 hi (by omega) (h.trans h0.symm)
                exact hend (Or.inl this)
              have hne_v : P[i]'hi ≠ v := fun h => by
                have hl : P[P.length - 1]'(by omega) = v := by
                  have h' : P.getLast? = some (P[P.length - 1]'(by omega)) := by
                    rw [List.getLast?_eq_getLast_of_ne_nil hPs.1, List.getLast_eq_getElem]
                  exact Option.some.inj (h'.symm.trans hvl)
                have := nodup_getElem_inj hPs.2.1 hi (by omega) (h.trans hl.symm)
                exact hend (Or.inr (by omega))
              exact hPinner _ ((mem_pathInner_iff hPs.2.1 huh hvl).mpr
                ⟨List.getElem_mem hi, hne_u, hne_v⟩)
        · intro X hX
          -- Leaves of `F'` are `Z₁ ∪ {u, v}`. By `hno`, if `u ∈ X` or `v ∈ X` then `X ∩ Z₁ = ∅`;
          -- and by `hPnoX`, `¬(u ∈ X ∧ v ∈ X)`!
          have hL'_sub : F'.verts.filter (fun x => F'.deg x = 1) ⊆ Z₁ ∪ {u, v} := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hx', hdx1⟩
            rcases Finset.mem_union.mp hx' with hxF | hxP
            · rw [(hF'_deg x hx').1 hxF] at hdx1
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxF, hdx1⟩)
            · rw [(hF'_deg x hx').2 hxP] at hdx1
              rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hxP) with ⟨i, hi, rfl⟩
              rw [pathAdj_deg hPs.2.1 hPlen hi] at hdx1
              split_ifs at hdx1 with hend
              · apply Finset.mem_union_right
                rcases hend with rfl | hlast
                · have : P[0]'hi = u := by
                    have h' : P.head? = some (P[0]'hi) := by rw [List.head?_eq_getElem?]; simp [hi]
                    exact Option.some.inj (h'.symm.trans huh)
                  simp [this]
                · have : P[i]'hi = v := by
                    have h' : P.getLast? = some (P[i]'hi) := by
                      rw [List.getLast?_eq_getLast_of_ne_nil hPs.1, List.getLast_eq_getElem]; congr 2; omega
                    exact Option.some.inj (h'.symm.trans hvl)
                  simp [this]
              · omega
          by_cases huX : u ∈ X
          · have hXZ : (X ∩ Z).Nonempty → False := fun h =>
              Finset.not_nonempty_empty (hno X hX ⟨u, Or.inl huh, huX⟩ ▸ h)
            have hvX : v ∉ X := fun hvX => hPnoX X hX ⟨huX, hvX⟩
            have hsub1 : F'.verts.filter (fun x => F'.deg x = 1) ∩ X ⊆ {u} := by
              intro x hx
              rcases Finset.mem_inter.mp hx with ⟨hxL, hxX⟩
              rcases Finset.mem_union.mp (hL'_sub hxL) with hxZ₁ | hxuv
              · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hxX, Finset.mem_union_left _ hxZ₁⟩⟩ hXZ
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv ⊢
                rcases hxuv with rfl | rfl
                · rfl
                · exact absurd hxX hvX
            exact (Finset.card_le_card hsub1).trans (by simp)
          · by_cases hvX : v ∈ X
            · have hXZ : (X ∩ Z).Nonempty → False := fun h =>
                Finset.not_nonempty_empty (hno X hX ⟨v, Or.inr hvl, hvX⟩ ▸ h)
              have hsub1 : F'.verts.filter (fun x => F'.deg x = 1) ∩ X ⊆ {v} := by
                intro x hx
                rcases Finset.mem_inter.mp hx with ⟨hxL, hxX⟩
                rcases Finset.mem_union.mp (hL'_sub hxL) with hxZ₁ | hxuv
                · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hxX, Finset.mem_union_left _ hxZ₁⟩⟩ hXZ
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv ⊢
                  rcases hxuv with rfl | rfl
                  · exact absurd hxX huX
                  · rfl
              exact (Finset.card_le_card hsub1).trans (by simp)
            · have hsubZ₁ : F'.verts.filter (fun x => F'.deg x = 1) ∩ X ⊆ Z₁ ∩ X := by
                intro x hx
                rcases Finset.mem_inter.mp hx with ⟨hxL, hxX⟩
                rcases Finset.mem_union.mp (hL'_sub hxL) with hxZ₁ | hxuv
                · exact Finset.mem_inter.mpr ⟨hxZ₁, hxX⟩
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv
                  rcases hxuv with rfl | rfl
                  · exact absurd hxX huX
                  · exact absurd hxX hvX
              exact (Finset.card_le_card hsubZ₁).trans (hF_valid.2.2.2 X hX)
      have hcard_gt : F.verts.card < F'.verts.card := by
        dsimp [F']
        rw [Finset.card_union_of_disjoint hdisj_FP]
        have : 0 < P.toFinset.card := Finset.card_pos.mpr ⟨u, List.mem_toFinset.mpr (mem_of_head? huh)⟩
        omega
      have := hF_max F' hF'_valid
      omega
    · -- Case 2: `P` meets `F.verts`! Take the shortest initial segment `R'` of `P` from `u` to `F.verts`.
      push Not at hdisj_F
      obtain ⟨w₀, hw₀P, hw₀F⟩ := hdisj_F
      have hex_idx : ∃ i : ℕ, ∃ hi : i < P.length, P[i]'hi ∈ F.verts := by
        rcases List.mem_iff_getElem.mp hw₀P with ⟨i, hi, rfl⟩
        exact ⟨i, hi, hw₀F⟩
      let m := Nat.find hex_idx
      obtain ⟨hm_lt, hm_F⟩ := Nat.find_spec hex_idx
      have hm_min : ∀ j < m, ∀ hj : j < P.length, P[j]'hj ∉ F.verts := fun j hjm hj hmem =>
        Nat.find_min hex_idx hjm ⟨hj, hmem⟩
      let w := P[m]'hm_lt
      -- `u ∉ F.verts` (since `u ∈ UA`, so `u ∈ F.verts → u ∈ Z₁ ⊆ Z`, contradicting `hPZ`), hence `m ≥ 1`.
      have hu_not_F : u ∉ F.verts := by
        intro huF
        have huZ₁ : u ∈ Z₁ := Finset.mem_filter.mpr ⟨huF, (hF_valid.2.2.1 u huF).mpr huA⟩
        exact hPZ u (mem_of_head? huh) (Finset.mem_union_left _ huZ₁)
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        have hP0_eq : P[m]'hm_lt = u := by
          have h' : P.head? = some (P[0]'(by omega)) := by rw [List.head?_eq_getElem?]; simp
          have h1 : P[m]'hm_lt = P[0]'(by omega) := by congr 1
          exact h1.trans (Option.some.inj (h'.symm.trans huh))
        exact hu_not_F (hP0_eq ▸ hm_F)
      -- Also `w ≠ v` (similarly `v ∉ F.verts`), so `w` is an internal vertex of `P`, and `F.deg w = 2`!
      have hv_not_F : v ∉ F.verts := by
        intro hvF
        have hvZ₁ : v ∈ Z₁ := Finset.mem_filter.mpr ⟨hvF, (hF_valid.2.2.1 v hvF).mpr hvA⟩
        exact hPZ v (mem_of_getLast? hvl) (Finset.mem_union_left _ hvZ₁)
      have hw_not_Z : w ∉ Z := hPZ w (List.getElem_mem hm_lt)
      have hw_deg2 : F.deg w = 2 := by
        have h13 := hF_valid.2.1 w hm_F
        have hne1 : F.deg w ≠ 1 := fun h => hw_not_Z (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm_F, h⟩))
        have hne3 : F.deg w ≠ 3 := fun h => hw_not_Z (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm_F, h⟩))
        omega
      -- Let `R' = P.take (m + 1)`.
      let R' : List V := P.take (m + 1)
      have hR'_len : R'.length = m + 1 := by simp [R', Nat.min_eq_left (by omega : m + 1 ≤ P.length)]
      have hR'_ge2 : 2 ≤ R'.length := by omega
      have hR'_path : IsSimplePath G R' := by
        refine ⟨by intro h; have := congrArg List.length h; simp [hR'_len] at this,
          hPs.2.1.sublist (List.take_sublist _ _), ?_⟩
        intro i hi
        simp only [R', List.getElem_take]
        exact hPs.2.2 i (by omega)
      have hR'_head : R'.head? = some u := by
        rw [List.head?_eq_getElem?]; simp [R', hR'_len]
        have h' : P.head? = some (P[0]'(by omega)) := by rw [List.head?_eq_getElem?]; simp
        exact Option.some.inj (h'.symm.trans huh)
      have hR'_last : R'.getLast? = some w := by
        rw [List.getLast?_eq_getLast_of_ne_nil hR'_path.1, List.getLast_eq_getElem]
        simp [R', hR'_len, w]
      have hR'_meet : ∀ x, x ∈ F.verts → x ∈ R'.toFinset → x = w := by
        intro x hxF hxR
        rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hxR) with ⟨j, hj, rfl⟩
        simp only [R', List.getElem_take] at hxF ⊢
        by_cases hjm : j < m
        · exact absurd hxF (hm_min j hjm (by omega))
        · have hj_eq : j = m := by omega
          subst hj_eq; rfl
      -- Form `F' = F ∪ R'`: acyclic (attaches at single vertex `w`), `deg(w) = 3`, `deg(u) = 1`,
      -- internal vertices of `R'` have `deg = 2` and `∉ UA`, so by maximality of `F`,
      -- `u` must share a set `X ∈ 𝒜` with some leaf `ℓ ∈ Z₁ ⊆ Z`!
      let F' : FinSubgraph G := {
        verts := F.verts ∪ R'.toFinset
        adj := F.adj ⊔ pathAdj R'
        le := sup_le F.le (pathAdj_le hR'_path)
        mem_of_adj := by
          rintro a b (h1 | h2)
          · exact Finset.mem_union_left _ (F.mem_of_adj h1)
          · rcases h2 with ⟨_, i, hi, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
            · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _))
            · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _))
      }
      have hF'_deg_F : ∀ x ∈ F.verts, x ≠ w → F'.deg x = F.deg x := by
        intro x hxF hxw
        unfold FinSubgraph.deg
        congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_union, F']
        constructor
        · rintro ⟨_, h1 | h2⟩
          · exact ⟨F.mem_of_adj h1.symm, h1⟩
          · rcases h2 with ⟨_, i, hi, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
            · exact absurd (hR'_meet _ hxF (List.mem_toFinset.mpr (List.getElem_mem _))) hxw
            · exact absurd (hR'_meet _ hxF (List.mem_toFinset.mpr (List.getElem_mem _))) hxw
        · rintro ⟨hyF, h1⟩; exact ⟨Or.inl hyF, Or.inl h1⟩
      have hF'_deg_R : ∀ x ∈ R'.toFinset, x ≠ w →
          F'.deg x = (R'.toFinset.filter ((pathAdj R').Adj x)).card := by
        intro x hxR hxw
        have hx_not_F : x ∉ F.verts := fun hxF => hxw (hR'_meet x hxF hxR)
        unfold FinSubgraph.deg
        congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_union, F']
        constructor
        · rintro ⟨_, h1 | h2⟩
          · exact absurd (F.mem_of_adj h1) hx_not_F
          · rcases h2 with ⟨hne, i, hi, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩
            · exact ⟨List.mem_toFinset.mpr (h2' ▸ List.getElem_mem _), hne, i, hi, Or.inl ⟨h1', h2'⟩⟩
            · exact ⟨List.mem_toFinset.mpr (h1' ▸ List.getElem_mem _), hne, i, hi, Or.inr ⟨h1', h2'⟩⟩
        · rintro ⟨hyR, h2⟩; exact ⟨Or.inr hyR, Or.inr h2⟩
      have hF'_deg_w : F'.deg w = 3 := by
        -- Neighbors of `w` in `F'` are the disjoint union of its `2` neighbors in `F` and its `1` neighbor in `R'`.
        have hsplit : F'.verts.filter (F'.adj.Adj w) =
            (F.verts.filter (F.adj.Adj w)) ∪ (R'.toFinset.filter ((pathAdj R').Adj w)) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_union, F']
          constructor
          · rintro ⟨_, h1 | h2⟩
            · exact Or.inl ⟨F.mem_of_adj h1.symm, h1⟩
            · rcases h2 with ⟨hne, i, hi, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩
              · exact Or.inr ⟨List.mem_toFinset.mpr (h2' ▸ List.getElem_mem _), hne, i, hi, Or.inl ⟨h1', h2'⟩⟩
              · exact Or.inr ⟨List.mem_toFinset.mpr (h1' ▸ List.getElem_mem _), hne, i, hi, Or.inr ⟨h1', h2'⟩⟩
          · rintro (⟨hyF, h1⟩ | ⟨hyR, h2⟩)
            · exact ⟨Or.inl hyF, Or.inl h1⟩
            · exact ⟨Or.inr hyR, Or.inr h2⟩
        have hdisj_w : Disjoint (F.verts.filter (F.adj.Adj w)) (R'.toFinset.filter ((pathAdj R').Adj w)) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          have hyw : y = w := hR'_meet y (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy2).1
          exact (Finset.mem_filter.mp hy1).2.ne (hyw.symm)
        have hR'_deg_w : (R'.toFinset.filter ((pathAdj R').Adj w)).card = 1 := by
          have hw_eq : R'[m]'(by omega) = w := by simp [R', w]
          rw [← hw_eq, pathAdj_deg hR'_path.2.1 hR'_ge2 (by omega)]
          simp [hR'_len]
        have hF'_deg_eq : F'.deg w = (F'.verts.filter (F'.adj.Adj w)).card := by
          unfold FinSubgraph.deg; convert rfl
        have hF_deg_eq : F.deg w = (F.verts.filter (F.adj.Adj w)).card := by
          unfold FinSubgraph.deg; convert rfl
        rw [hF'_deg_eq, hsplit, Finset.card_union_of_disjoint hdisj_w, ← hF_deg_eq, hw_deg2, hR'_deg_w]
      by_contra hno
      push Not at hno
      have hF'_valid : IsValidGallaiForest G 𝒜 F' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact sup_isAcyclic_of_single_meet hF_valid.1 (pathAdj_isAcyclic hR'_path.2.1)
            (fun h => F.mem_of_adj h)
            (fun ⟨_, i, hi, h⟩ => by
              rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
            hR'_meet
        · intro x hx
          by_cases hxw : x = w
          · subst hxw; rw [hF'_deg_w]; omega
          · rcases Finset.mem_union.mp hx with hxF | hxR
            · rw [hF'_deg_F x hxF hxw]; exact hF_valid.2.1 x hxF
            · rw [hF'_deg_R x hxR hxw]
              rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hxR) with ⟨i, hi, rfl⟩
              rw [pathAdj_deg hR'_path.2.1 hR'_ge2 hi]
              split_ifs <;> omega
        · intro x hx
          by_cases hxw : x = w
          · subst hxw
            rw [hF'_deg_w]
            simp only [OfNat.ofNat_ne_one, false_iff]
            intro hwA
            have := (hF_valid.2.2.1 w hm_F).mpr hwA
            omega
          · rcases Finset.mem_union.mp hx with hxF | hxR
            · rw [hF'_deg_F x hxF hxw]; exact hF_valid.2.2.1 x hxF
            · rw [hF'_deg_R x hxR hxw]
              rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hxR) with ⟨i, hi, rfl⟩
              rw [pathAdj_deg hR'_path.2.1 hR'_ge2 hi]
              have him : i < m := by
                by_contra hge
                have hi_eq : i = m := by omega
                subst hi_eq
                exact hxw (by simp [R', w])
              by_cases hi0 : i = 0
              · subst hi0
                simp only [true_or, ↓reduceIte, true_iff]
                have : R'[0]'hi = u := by
                  have h' : R'.head? = some (R'[0]'hi) := by rw [List.head?_eq_getElem?]; simp [hi]
                  exact Option.some.inj (h'.symm.trans hR'_head)
                rwa [this]
              · have hne_end : ¬(i = 0 ∨ i + 1 = R'.length) := by omega
                simp only [hne_end, ↓reduceIte, OfNat.ofNat_ne_one, false_iff]
                have hPi : R'[i]'hi = P[i]'(by omega) := by simp [R']
                rw [hPi]
                have hne_u : P[i]'(by omega) ≠ u := fun h => by
                  have h0 : P[0]'(by omega) = u := by
                    have h' : P.head? = some (P[0]'(by omega)) := by rw [List.head?_eq_getElem?]; simp
                    exact Option.some.inj (h'.symm.trans huh)
                  have := nodup_getElem_inj hPs.2.1 (by omega) (by omega) (h.trans h0.symm)
                  exact hi0 this
                have hne_v : P[i]'(by omega) ≠ v := fun h => by
                  have hl : P[P.length - 1]'(by omega) = v := by
                    have h' : P.getLast? = some (P[P.length - 1]'(by omega)) := by
                      rw [List.getLast?_eq_getLast_of_ne_nil hPs.1, List.getLast_eq_getElem]
                    exact Option.some.inj (h'.symm.trans hvl)
                  have := nodup_getElem_inj hPs.2.1 (by omega) (by omega) (h.trans hl.symm)
                  omega
                exact hPinner _ ((mem_pathInner_iff hPs.2.1 huh hvl).mpr
                  ⟨List.getElem_mem _, hne_u, hne_v⟩)
        · intro X hX
          have hL'_sub : F'.verts.filter (fun x => F'.deg x = 1) ⊆ insert u Z₁ := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hx', hdx1⟩
            by_cases hxw : x = w
            · subst hxw; rw [hF'_deg_w] at hdx1; omega
            · rcases Finset.mem_union.mp hx' with hxF | hxR
              · rw [hF'_deg_F x hxF hxw] at hdx1
                exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxF, hdx1⟩)
              · rw [hF'_deg_R x hxR hxw] at hdx1
                rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hxR) with ⟨i, hi, rfl⟩
                rw [pathAdj_deg hR'_path.2.1 hR'_ge2 hi] at hdx1
                have him : i < m := by
                  by_contra hge
                  have hi_eq : i = m := by omega
                  have hRw : R'[i]'hi = w := by simp [R', w, hi_eq]
                  exact hxw hRw
                split_ifs at hdx1 with hend
                · have hi0 : i = 0 := by omega
                  subst hi0
                  have : R'[0]'hi = u := by
                    have h' : R'.head? = some (R'[0]'hi) := by rw [List.head?_eq_getElem?]; simp [hi]
                    exact Option.some.inj (h'.symm.trans hR'_head)
                  simp [this]
                · omega
          by_cases huX : u ∈ X
          · have hXZ : (X ∩ Z).Nonempty → False := fun h =>
              Finset.not_nonempty_empty (hno X hX ⟨u, Or.inl huh, huX⟩ ▸ h)
            have hsub1 : F'.verts.filter (fun x => F'.deg x = 1) ∩ X ⊆ {u} := by
              intro x hx
              rcases Finset.mem_inter.mp hx with ⟨hxL, hxX⟩
              rcases Finset.mem_insert.mp (hL'_sub hxL) with rfl | hxZ₁
              · simp
              · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hxX, Finset.mem_union_left _ hxZ₁⟩⟩ hXZ
            exact (Finset.card_le_card hsub1).trans (by simp)
          · have hsubZ₁ : F'.verts.filter (fun x => F'.deg x = 1) ∩ X ⊆ Z₁ ∩ X := by
              intro x hx
              rcases Finset.mem_inter.mp hx with ⟨hxL, hxX⟩
              rcases Finset.mem_insert.mp (hL'_sub hxL) with rfl | hxZ₁
              · exact absurd hxX huX
              · exact Finset.mem_inter.mpr ⟨hxZ₁, hxX⟩
            exact (Finset.card_le_card hsubZ₁).trans (hF_valid.2.2.2 X hX)
      have hcard_gt : F.verts.card < F'.verts.card := by
        have hsub : insert u F.verts ⊆ F'.verts := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxF
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (mem_of_head? hR'_head))
          · exact Finset.mem_union_left _ hxF
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hu_not_F] at this
        omega
      have := hF_max F' hF'_valid
      omega

/-! ## Corollary 6.5 (`CorollaryGG`) -/

/-- **Corollary 6.5 (`[GSW]`, `CorollaryGG`):**
Let `q ≥ 1`, `G` a finite graph, and `𝒢 = (G_0, …, G_{w-1})` a sequence of pairwise disjoint
connected subgraphs of `G`. Then either:
1. there exist `q` pairwise vertex-disjoint `𝒢`-jumps with endpoints in `2q` pairwise
   `𝒢`-independent graphs from `𝒢`, or
2. there exist `Z ⊆ V(G)` with `|Z| < 4q` and `𝒴 ⊆ Fin w` with `|𝒴| < 12q` and
   `Z ∩ V(𝒢) ⊆ V(⋃ 𝒴)` such that every `𝒢`-jump in `G - Z` has an endpoint in `⋃ 𝒴`. -/
public theorem corollary_gg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w q : ℕ} (hq : 1 ≤ q)
    (𝒢 : Fin w → FinSubgraph G)
    (hdisj : ∀ i j : Fin w, i ≠ j → Disjoint (𝒢 i).verts (𝒢 j).verts)
    (_hconn : ∀ i : Fin w, (𝒢 i).IsConnected) :
    (∃ ℛ : Finset (List V), ℛ.card = q ∧
      (∀ P ∈ ℛ, IsSeqJump G 𝒢 P) ∧ PairwiseDisjointPaths ℛ ∧ HasIndepEndpoints 𝒢 ℛ) ∨
    (∃ (Z : Finset V) (𝒴 : Finset (Fin w)),
      Z.card < 4 * q ∧ 𝒴.card < 12 * q ∧
      Z ∩ seqVerts 𝒢 ⊆ 𝒴.biUnion (fun i => (𝒢 i).verts) ∧
      ∀ P : List V, IsSeqJump G 𝒢 P → (∀ v ∈ P, v ∉ Z) →
        ∃ i ∈ 𝒴, ∃ u ∈ pathEnds P, u ∈ (𝒢 i).verts) := by
  classical
  -- Degenerate case `w ≤ 2`: no two indices are `𝒢`-independent, so `Z = ∅, 𝒴 = ∅` works!
  by_cases hw : w ≤ 2
  · right
    refine ⟨∅, ∅, by simp; omega, by simp; omega, by simp, ?_⟩
    intro P ⟨_, _, _, i, j, hij, _⟩ _
    rcases hij with h | h <;> omega
  have hw3 : 3 ≤ w := by omega
  -- Define `𝒜 = {X_0, …, X_{w-2}}` where `X_k = V(G_k) ∪ V(G_{k+1})`.
  let X_of : Fin (w - 1) → Finset V := fun k =>
    (𝒢 ⟨k.1, by omega⟩).verts ∪ (𝒢 ⟨k.1 + 1, by omega⟩).verts
  let 𝒜 : Finset (Finset V) := Finset.univ.image X_of
  have hUA : unionFamily 𝒜 = seqVerts 𝒢 := by
    ext v
    simp only [unionFamily, 𝒜, seqVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, id_eq]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hv⟩
      rcases Finset.mem_union.mp hv with h | h
      · exact ⟨⟨k.1, by omega⟩, h⟩
      · exact ⟨⟨k.1 + 1, by omega⟩, h⟩
    · rintro ⟨i, hi⟩
      by_cases hlast : i.1 + 1 < w
      · exact ⟨X_of ⟨i.1, by omega⟩, ⟨⟨i.1, by omega⟩, rfl⟩, Finset.mem_union_left _ hi⟩
      · have hi_pos : 1 ≤ i.1 := by omega
        refine ⟨X_of ⟨i.1 - 1, by omega⟩, ⟨⟨i.1 - 1, by omega⟩, rfl⟩, Finset.mem_union_right _ ?_⟩
        have heq_i : (⟨i.1 - 1 + 1, by omega⟩ : Fin w) = i := Fin.ext (by dsimp; omega)
        rwa [heq_i]
  -- Helper: two vertices `u ∈ V(G_i)` and `v ∈ V(G_j)` lie in no common `X ∈ 𝒜` iff `SeqIndep i j`.
  have hnoX_iff : ∀ {i j : Fin w} {u v : V},
      u ∈ (𝒢 i).verts → v ∈ (𝒢 j).verts →
      ((∀ X ∈ 𝒜, ¬(u ∈ X ∧ v ∈ X)) ↔ SeqIndep i j) := by
    intro i j u v hu hv
    constructor
    · intro hno
      by_contra hnot
      unfold SeqIndep at hnot
      have hdiff : i.1 = j.1 ∨ j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 := by omega
      rcases hdiff with heq | hji | hij
      · have heq' : i = j := Fin.ext heq
        subst heq'
        by_cases hlast : i.1 + 1 < w
        · exact hno (X_of ⟨i.1, by omega⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            ⟨Finset.mem_union_left _ hu, Finset.mem_union_left _ hv⟩
        · have heq_i : (⟨i.1 - 1 + 1, by omega⟩ : Fin w) = i := Fin.ext (by dsimp; omega)
          exact hno (X_of ⟨i.1 - 1, by omega⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            ⟨Finset.mem_union_right _ (by rwa [heq_i]), Finset.mem_union_right _ (by rwa [heq_i])⟩
      · have heq_j : (⟨i.1 + 1, by omega⟩ : Fin w) = j := Fin.ext hji.symm
        exact hno (X_of ⟨i.1, by omega⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ (by rwa [heq_j])⟩
      · have heq_i : (⟨j.1 + 1, by omega⟩ : Fin w) = i := Fin.ext hij.symm
        exact hno (X_of ⟨j.1, by omega⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          ⟨Finset.mem_union_right _ (by rwa [heq_i]), Finset.mem_union_left _ hv⟩
    · intro hind X hX ⟨huX, hvX⟩
      rcases Finset.mem_image.mp hX with ⟨k, _, rfl⟩
      have hi_k : i.1 = k.1 ∨ i.1 = k.1 + 1 := by
        rcases Finset.mem_union.mp huX with h | h
        · left; by_contra hne
          exact Finset.disjoint_left.mp (hdisj i ⟨k.1, by omega⟩ (fun he => hne (congrArg Fin.val he))) hu h
        · right; by_contra hne
          exact Finset.disjoint_left.mp (hdisj i ⟨k.1 + 1, by omega⟩ (fun he => hne (congrArg Fin.val he))) hu h
      have hj_k : j.1 = k.1 ∨ j.1 = k.1 + 1 := by
        rcases Finset.mem_union.mp hvX with h | h
        · left; by_contra hne
          exact Finset.disjoint_left.mp (hdisj j ⟨k.1, by omega⟩ (fun he => hne (congrArg Fin.val he))) hv h
        · right; by_contra hne
          exact Finset.disjoint_left.mp (hdisj j ⟨k.1 + 1, by omega⟩ (fun he => hne (congrArg Fin.val he))) hv h
      rcases hind with h | h <;> rcases hi_k with h1 | h1 <;> rcases hj_k with h2 | h2 <;> omega
  -- Equivalence between `IsFamilyPath G 𝒜 P` and `IsSeqJump G 𝒢 P`.
  have hpath_iff : ∀ P : List V, IsFamilyPath G 𝒜 P ↔ IsSeqJump G 𝒢 P := by
    intro P
    constructor
    · rintro ⟨hPs, hlen, u, v, huh, hvl, huA, hvA, hinner, hnoX⟩
      rw [hUA] at huA hvA
      rcases Finset.mem_biUnion.mp huA with ⟨i, _, hui⟩
      rcases Finset.mem_biUnion.mp hvA with ⟨j, _, hvj⟩
      refine ⟨hPs, hlen, fun x hx => by rw [← hUA]; exact hinner x hx,
        i, j, (hnoX_iff hui hvj).mp hnoX, ⟨u, hui, huh⟩, ⟨v, hvj, hvl⟩⟩
    · rintro ⟨hPs, hlen, hinner, i, j, hij, ⟨u, hui, huh⟩, ⟨v, hvj, hvl⟩⟩
      refine ⟨hPs, hlen, u, v, huh, hvl, ?_, ?_, fun x hx => by rw [hUA]; exact hinner x hx,
        (hnoX_iff hui hvj).mpr hij⟩
      · rw [hUA]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hui⟩
      · rw [hUA]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hvj⟩
  -- Apply Theorem 6.3 (`gallai_generalization`)!
  rcases gallai_generalization G 𝒜 q with ⟨ℛ, hℛ, hcard⟩ | ⟨Z, hZcard, hZhit⟩
  · left
    refine ⟨ℛ, hcard, fun P hP => (hpath_iff P).mp (hℛ.1 P hP), hℛ.2.1, ?_⟩
    intro P hP Q hQ u hu v hv hdiff i j hui hvj
    rw [← hnoX_iff hui hvj]
    by_cases hPQ : P = Q
    · subst hPQ
      rcases hdiff with hne | huv
      · exact absurd rfl hne
      · obtain ⟨_, _, u₀, v₀, huh, hvl, _, _, _, hnoX⟩ := hℛ.1 P hP
        rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
        · exact absurd ((Option.some.inj (hu1.symm.trans hv1))) huv
        · rw [huh] at hu1; rw [hvl] at hv2
          rw [← Option.some.inj hu1, ← Option.some.inj hv2]; exact hnoX
        · rw [hvl] at hu2; rw [huh] at hv1
          intro X hX ⟨ha, hb⟩
          exact hnoX X hX ⟨Option.some.inj hv1 ▸ hb, Option.some.inj hu2 ▸ ha⟩
        · exact absurd ((Option.some.inj (hu2.symm.trans hv2))) huv
    · exact fun X hX => hℛ.2.2 X hX P hP Q hQ hPQ u hu v hv
  · right
    -- Let `𝒴` be all indices `i : Fin w` within distance `≤ 1` of some index `j` whose `G_j` meets `Z`.
    let hitJ : Finset (Fin w) := Finset.univ.filter (fun j => ((𝒢 j).verts ∩ Z).Nonempty)
    let nbrs : Fin w → Finset (Fin w) :=
      fun j => Finset.univ.filter (fun i : Fin w => i.1 = j.1 ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    let 𝒴 : Finset (Fin w) := hitJ.biUnion nbrs
    have hhitJ_le : hitJ.card ≤ Z.card := by
      -- Pick one vertex `f j ∈ (𝒢 j).verts ∩ Z` for each `j ∈ hitJ`; injective by `hdisj`!
      have hch : ∀ j : Fin w, j ∈ hitJ → ∃ z ∈ Z, z ∈ (𝒢 j).verts := fun j hj => by
        obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨z, (Finset.mem_inter.mp hz).2, (Finset.mem_inter.mp hz).1⟩
      choose f hfZ hfG using fun j : {j // j ∈ hitJ} => hch j.1 j.2
      have hinj : Function.Injective f := by
        intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
        by_contra hne
        have hne' : j₁ ≠ j₂ := fun h => hne (Subtype.ext h)
        exact Finset.disjoint_left.mp (hdisj j₁ j₂ hne') (hfG ⟨j₁, hj₁⟩) (heq ▸ hfG ⟨j₂, hj₂⟩)
      have hcard_eq : hitJ.card = Fintype.card {j // j ∈ hitJ} := (Fintype.card_coe hitJ).symm
      rw [hcard_eq]
      have hsub : (Finset.univ.image f) ⊆ Z := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩; exact hfZ j
      calc Fintype.card {j // j ∈ hitJ}
          = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ Z.card := Finset.card_le_card hsub
    have hnbrs_le3 : ∀ j : Fin w, (nbrs j).card ≤ 3 := by
      intro j
      -- Embed `nbrs j` into `Fin 3` via `i ↦ (i.1 + 1 - j.1)`.
      let g : Fin w → Fin 3 := fun i =>
        if i.1 + 1 = j.1 then 0 else if i.1 = j.1 then 1 else 2
      have hinj : Set.InjOn g (nbrs j : Set (Fin w)) := by
        intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        dsimp [g] at heq
        apply Fin.ext
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          (split_ifs at heq <;> first | exact absurd heq (by decide) | omega)
      calc (nbrs j).card = ((nbrs j).image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 3 := by simp
    have h𝒴_card : 𝒴.card < 12 * q := by
      calc 𝒴.card ≤ ∑ j ∈ hitJ, (nbrs j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ hitJ, 3 := Finset.sum_le_sum fun j _ => hnbrs_le3 j
        _ = hitJ.card * 3 := by simp
        _ ≤ Z.card * 3 := Nat.mul_le_mul_right 3 hhitJ_le
        _ < 12 * q := by omega
    refine ⟨Z, 𝒴, hZcard, h𝒴_card, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzZ, hzG⟩
      rcases Finset.mem_biUnion.mp hzG with ⟨j, _, hzj⟩
      have hj_hit : j ∈ hitJ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, Finset.mem_inter.mpr ⟨hzj, hzZ⟩⟩⟩
      have hj_𝒴 : j ∈ 𝒴 := Finset.mem_biUnion.mpr ⟨j, hj_hit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
      exact Finset.mem_biUnion.mpr ⟨j, hj_𝒴, hzj⟩
    · intro P hP hPZ
      obtain ⟨X, hX, ⟨u, hu, huX⟩, ⟨z, hz⟩⟩ := hZhit P ((hpath_iff P).mpr hP) hPZ
      rcases Finset.mem_image.mp hX with ⟨k, _, rfl⟩
      rcases Finset.mem_inter.mp hz with ⟨hzX, hzZ⟩
      have hzj : ∃ j : Fin w, (j.1 = k.1 ∨ j.1 = k.1 + 1) ∧ z ∈ (𝒢 j).verts := by
        rcases Finset.mem_union.mp hzX with h | h
        · exact ⟨⟨k.1, by omega⟩, Or.inl rfl, h⟩
        · exact ⟨⟨k.1 + 1, by omega⟩, Or.inr rfl, h⟩
      obtain ⟨j, hjk, hzjG⟩ := hzj
      have hj_hit : j ∈ hitJ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, Finset.mem_inter.mpr ⟨hzjG, hzZ⟩⟩⟩
      have hui : ∃ i : Fin w, (i.1 = k.1 ∨ i.1 = k.1 + 1) ∧ u ∈ (𝒢 i).verts := by
        rcases Finset.mem_union.mp huX with h | h
        · exact ⟨⟨k.1, by omega⟩, Or.inl rfl, h⟩
        · exact ⟨⟨k.1 + 1, by omega⟩, Or.inr rfl, h⟩
      obtain ⟨i, hik, huiG⟩ := hui
      have hi_nbr : i ∈ nbrs j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      exact ⟨i, Finset.mem_biUnion.mpr ⟨j, hj_hit, hi_nbr⟩, u, hu, huiG⟩

/-! ## Lemma 8.6 (`PPjumps`) -/

/-- Deleting a set `S` of vertices from a finite connected graph `H` of maximum degree at most
`d ≥ 1` leaves at most `1 + (S ∩ H.verts).card * (d - 1)` connected components. -/
private lemma card_components_sdiff_le {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (H : FinSubgraph G) (d : ℕ) (hd : 1 ≤ d)
    (hconn : H.IsConnected) (hdeg : H.MaxDegAtMost d) (S : Finset V) :
    let R := H.verts \ S
    let GR := H.adj.induce (R : Set V)
    let _ : Fintype GR.ConnectedComponent := Fintype.ofFinite _
    Fintype.card GR.ConnectedComponent ≤ 1 + (S ∩ H.verts).card * (d - 1) := by
  classical
  have hEq : H.verts \ S = H.verts \ (S ∩ H.verts) := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  suffices hgen : ∀ T : Finset V, T ⊆ H.verts →
      let R := H.verts \ T
      let GR := H.adj.induce (R : Set V)
      let _ : Fintype GR.ConnectedComponent := Fintype.ofFinite _
      Fintype.card GR.ConnectedComponent ≤ 1 + T.card * (d - 1) by
    have h := hgen (S ∩ H.verts) Finset.inter_subset_right
    have heqv : (H.adj.induce ((H.verts \ S : Finset V) : Set V)).ConnectedComponent ≃
        (H.adj.induce ((H.verts \ (S ∩ H.verts) : Finset V) : Set V)).ConnectedComponent :=
      Equiv.cast (by rw [hEq])
    let _ : Fintype (H.adj.induce ((H.verts \ S : Finset V) : Set V)).ConnectedComponent := Fintype.ofFinite _
    let _ : Fintype (H.adj.induce ((H.verts \ (S ∩ H.verts) : Finset V) : Set V)).ConnectedComponent :=
      Fintype.ofFinite _
    dsimp only
    rw [Fintype.card_congr heqv]
    exact h
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.card_empty, zero_mul, add_zero]
    let _ : Fintype (H.adj.induce ((H.verts \ ∅ : Finset V) : Set V)).ConnectedComponent := Fintype.ofFinite _
    have hsub : Subsingleton (H.adj.induce ((H.verts \ ∅ : Finset V) : Set V)).ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      obtain ⟨⟨u, hu⟩, rfl⟩ := c₁.exists_rep
      obtain ⟨⟨v, hv⟩, rfl⟩ := c₂.exists_rep
      apply SimpleGraph.ConnectedComponent.eq.mpr
      obtain ⟨w⟩ := hconn.preconnected ⟨u, (Finset.mem_sdiff.mp hu).1⟩ ⟨v, (Finset.mem_sdiff.mp hv).1⟩
      let emb : (H.adj.induce (H.verts : Set V)) →g (H.adj.induce ((H.verts \ ∅ : Finset V) : Set V)) := {
        toFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by simp⟩⟩
        map_rel' := fun h => h
      }
      exact (w.map emb).reachable
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  | @insert x T hxT ih =>
    intro hsub
    have hxH : x ∈ H.verts := hsub (Finset.mem_insert_self x T)
    have hTsub : T ⊆ H.verts := fun y hy => hsub (Finset.mem_insert_of_mem hy)
    have hih := ih hTsub
    let R := H.verts \ T
    let R' := H.verts \ insert x T
    let GR := H.adj.induce (R : Set V)
    let GR' := H.adj.induce (R' : Set V)
    let _ : Fintype GR.ConnectedComponent := Fintype.ofFinite _
    let _ : Fintype GR'.ConnectedComponent := Fintype.ofFinite _
    have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxH, hxT⟩
    have hR'_sub : R' ⊆ R := by
      intro y hy; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
        fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem h)⟩
    let emb : GR' →g GR := {
      toFun := fun y => ⟨y.1, hR'_sub y.2⟩
      map_rel' := fun h => h
    }
    let φ : GR'.ConnectedComponent → GR.ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map emb
    let cx : GR.ConnectedComponent := GR.connectedComponentMk ⟨x, hxR⟩
    let C_same := Finset.univ.filter (fun c' : GR'.ConnectedComponent => φ c' = cx)
    let C_diff := Finset.univ.filter (fun c' : GR'.ConnectedComponent => φ c' ≠ cx)
    have hcard_split : Fintype.card GR'.ConnectedComponent = C_same.card + C_diff.card := by
      rw [← Finset.card_univ]
      have hdisj : Disjoint C_same C_diff := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : C_same ∪ C_diff = Finset.univ := by
        ext c'; simp [C_same, C_diff, em]
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hlift_avoid : ∀ {a b : R} (p : GR.Walk a b) (hnx : ∀ z ∈ p.support, z.1 ≠ x),
        GR'.Reachable
          ⟨a.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp a.2).1, by
            rw [Finset.mem_insert]; push Not
            exact ⟨hnx a (SimpleGraph.Walk.start_mem_support p), (Finset.mem_sdiff.mp a.2).2⟩⟩⟩
          ⟨b.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp b.2).1, by
            rw [Finset.mem_insert]; push Not
            exact ⟨hnx b (SimpleGraph.Walk.end_mem_support p), (Finset.mem_sdiff.mp b.2).2⟩⟩⟩ := by
      intro a b p
      induction p with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ a₃ hadj rest ihp =>
        intro hnx
        have hstep : GR'.Adj
            ⟨a₁.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp a₁.2).1, by
              rw [Finset.mem_insert]; push Not
              exact ⟨hnx a₁ (by simp), (Finset.mem_sdiff.mp a₁.2).2⟩⟩⟩
            ⟨a₂.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp a₂.2).1, by
              rw [Finset.mem_insert]; push Not
              exact ⟨hnx a₂ (by simp), (Finset.mem_sdiff.mp a₂.2).2⟩⟩⟩ := hadj
        exact hstep.reachable.trans (ihp fun z hz => hnx z (by simp [hz]))
    have hdiff_le : C_diff.card + 1 ≤ Fintype.card GR.ConnectedComponent := by
      have hinj : Set.InjOn φ (C_diff : Set GR'.ConnectedComponent) := by
        intro c₁ hc₁ c₂ hc₂ heq
        have hc₁_ne : φ c₁ ≠ cx := (Finset.mem_filter.mp hc₁).2
        obtain ⟨u₁, rfl⟩ := c₁.exists_rep
        obtain ⟨u₂, rfl⟩ := c₂.exists_rep
        have hreach : GR.Reachable (emb u₁) (emb u₂) := SimpleGraph.ConnectedComponent.exact heq
        obtain ⟨w⟩ := hreach
        have hnotx : ∀ z ∈ w.support, z.1 ≠ x := by
          intro z hz hzx
          have hz_eq : z = ⟨x, hxR⟩ := Subtype.ext hzx
          subst hz_eq
          exact hc₁_ne (SimpleGraph.ConnectedComponent.eq.mpr (w.takeUntil _ hz).reachable)
        exact SimpleGraph.ConnectedComponent.eq.mpr (hlift_avoid w hnotx)
      have hnot_cx : cx ∉ C_diff.image φ := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨c', hc', heq⟩
        exact (Finset.mem_filter.mp hc').2 heq
      calc C_diff.card + 1 = (insert cx (C_diff.image φ)).card := by
            rw [Finset.card_insert_of_notMem hnot_cx, Finset.card_image_of_injOn hinj]
        _ ≤ (Finset.univ : Finset GR.ConnectedComponent).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card GR.ConnectedComponent := Finset.card_univ
    have hsame_le : C_same.card ≤ d := by
      let N_x : Finset V := R'.filter (H.adj.Adj x)
      have hN_le : N_x.card ≤ d := by
        have hsubN : N_x ⊆ H.verts.filter (H.adj.Adj x) :=
          Finset.filter_subset_filter _ (fun y hy => (Finset.mem_sdiff.mp hy).1)
        exact (Finset.card_le_card hsubN).trans (hdeg x hxH)
      have hsurj : ∀ c' ∈ C_same, ∃ y : V, ∃ hy : y ∈ N_x,
          GR'.connectedComponentMk ⟨y, (Finset.mem_filter.mp hy).1⟩ = c' := by
        intro c' hc'
        have hφ : φ c' = cx := (Finset.mem_filter.mp hc').2
        obtain ⟨u, rfl⟩ := c'.exists_rep
        have hreach : GR.Reachable (emb u) ⟨x, hxR⟩ := SimpleGraph.ConnectedComponent.exact hφ
        obtain ⟨w⟩ := hreach
        let p := w.toPath
        have hne_nil : ¬ p.1.Nil := by
          intro hnil
          have heq : (emb u).1 = x := congrArg Subtype.val (SimpleGraph.Walk.Nil.eq hnil)
          exact (Finset.mem_sdiff.mp u.2).2 (Finset.mem_insert.mpr (Or.inl heq))
        let y := p.1.penultimate
        have hy_adj : GR.Adj y ⟨x, hxR⟩ := SimpleGraph.Walk.adj_penultimate hne_nil
        have hy_mem : y ∈ p.1.support := SimpleGraph.Walk.getVert_mem_support _ _
        have htake_notx : ∀ z ∈ (p.1.takeUntil y hy_mem).support, z.1 ≠ x := by
          intro z hz hzx
          have hz_eq : z = ⟨x, hxR⟩ := Subtype.ext hzx
          subst hz_eq
          have hnd := p.2.support_nodup
          have hsp := SimpleGraph.Walk.take_spec p.1 hy_mem
          rw [← hsp, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
          have hx_tail : ⟨x, hxR⟩ ∈ (p.1.dropUntil y hy_mem).support.tail := by
            have hmem_tail : ∀ {a b : R} (q : GR.Walk a b), a ≠ b → b ∈ q.support.tail := by
              intro a b q hne
              cases q with
              | nil => exact absurd rfl hne
              | cons _ rest =>
                simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
                exact SimpleGraph.Walk.end_mem_support rest
            exact hmem_tail (p.1.dropUntil y hy_mem) hy_adj.ne
          exact hnd.2.2 ⟨x, hxR⟩ hz ⟨x, hxR⟩ hx_tail rfl
        have hy_ne_x : y.1 ≠ x := htake_notx y (SimpleGraph.Walk.end_mem_support _)
        have hyR' : y.1 ∈ R' := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp y.2).1, by
          rw [Finset.mem_insert]; push Not; exact ⟨hy_ne_x, (Finset.mem_sdiff.mp y.2).2⟩⟩
        have hyN : y.1 ∈ N_x := Finset.mem_filter.mpr ⟨hyR', hy_adj.symm⟩
        exact ⟨y.1, hyN, SimpleGraph.ConnectedComponent.eq.mpr
          (hlift_avoid (p.1.takeUntil y hy_mem) htake_notx).symm⟩
      have hsub_img : C_same ⊆ N_x.attach.image
          (fun y => GR'.connectedComponentMk ⟨y.1, (Finset.mem_filter.mp y.2).1⟩) := by
        intro c' hc'
        obtain ⟨y, hyN, heq⟩ := hsurj c' hc'
        exact Finset.mem_image.mpr ⟨⟨y, hyN⟩, Finset.mem_attach _ _, heq⟩
      calc C_same.card
          ≤ (N_x.attach.image (fun y => GR'.connectedComponentMk ⟨y.1, (Finset.mem_filter.mp y.2).1⟩)).card :=
            Finset.card_le_card hsub_img
        _ ≤ N_x.attach.card := Finset.card_image_le
        _ = N_x.card := Finset.card_attach
        _ ≤ d := hN_le
    rw [Finset.card_insert_of_notMem hxT]
    have hmul : (T.card + 1) * (d - 1) = T.card * (d - 1) + (d - 1) := by
      rw [Nat.add_mul, one_mul]
    have hih' : Fintype.card GR.ConnectedComponent ≤ 1 + T.card * (d - 1) := hih
    change Fintype.card GR'.ConnectedComponent ≤ _
    omega

/-- **Lemma 6.6 (`[GSW]`, `PPjumps`):**
Let `d, q ≥ 1`, `G` a finite graph, and `𝒢 = (G_0, …, G_{w-1})` a sequence of pairwise disjoint
connected subgraphs of `G`, each of maximum degree at most `d`. Then either:
1. there exist a subsequence `𝒢' = 𝒢 ∘ f` (`f : Fin w' → Fin w`, `StrictMono f`) and `q` pairwise
   vertex-disjoint `𝒢'`-jumps in `G` with endpoints in `2q` pairwise `𝒢'`-independent graphs of
   `𝒢'`, or
2. there exist `Z ⊆ V(G)` with `|Z| < 8q` and `𝒴 ⊆ Fin w` with `|𝒴| < 16(d + 2)q` and
   `Z ∩ V(𝒢) ⊆ V(⋃ 𝒴)` such that every `𝒢`-jump in `G - Z` has **both** endpoints in `⋃ 𝒴`. -/
public theorem pp_jumps {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (𝒢 : Fin w → FinSubgraph G)
    (hdisj : ∀ i j : Fin w, i ≠ j → Disjoint (𝒢 i).verts (𝒢 j).verts)
    (hconn : ∀ i : Fin w, (𝒢 i).IsConnected)
    (hdeg : ∀ i : Fin w, (𝒢 i).MaxDegAtMost d) :
    (∃ (w' : ℕ) (f : Fin w' → Fin w) (ℛ : Finset (List V)),
      StrictMono f ∧ ℛ.card = q ∧
      (∀ P ∈ ℛ, IsSeqJump G (𝒢 ∘ f) P) ∧
      PairwiseDisjointPaths ℛ ∧
      HasIndepEndpoints (𝒢 ∘ f) ℛ) ∨
    (∃ (Z : Finset V) (𝒴 : Finset (Fin w)),
      Z.card < 8 * q ∧ 𝒴.card < 16 * (d + 2) * q ∧
      Z ∩ seqVerts 𝒢 ⊆ 𝒴.biUnion (fun i => (𝒢 i).verts) ∧
      ∀ P : List V, IsSeqJump G 𝒢 P → (∀ v ∈ P, v ∉ Z) →
        ∀ u ∈ pathEnds P, u ∈ 𝒴.biUnion (fun i => (𝒢 i).verts)) := by
  classical
  -- Step 1: Apply Corollary 6.5 to `(q, G, 𝒢)`.
  rcases corollary_gg hq 𝒢 hdisj hconn with ⟨ℛ, hcard, hjumps, hpd, hind⟩ | ⟨Z₁, 𝒴₁, hZ₁, h𝒴₁, hZ₁sub, hZ₁hit⟩
  · left
    exact ⟨w, id, ℛ, strictMono_id, hcard, hjumps, hpd, hind⟩
  -- Step 2: Form the subsequence `𝒢₁` by deleting `𝒴₁`, and apply Corollary 6.5 on `G - Z₁`.
  let rem₁ : Finset (Fin w) := Finset.univ \ 𝒴₁
  let f₁ : Fin rem₁.card → Fin w := fun k => (rem₁.orderEmbOfFin rfl) k
  have hf₁_mono : StrictMono f₁ := (rem₁.orderEmbOfFin rfl).strictMono
  have hf₁_mem : ∀ k, f₁ k ∈ rem₁ := fun k => Finset.orderEmbOfFin_mem rem₁ rfl k
  have hf₁_not_𝒴₁ : ∀ k, f₁ k ∉ 𝒴₁ := fun k => (Finset.mem_sdiff.mp (hf₁_mem k)).2
  have hf₁_disj_Z₁ : ∀ k, Disjoint (𝒢 (f₁ k)).verts Z₁ := by
    intro k
    rw [Finset.disjoint_left]
    intro v hv hvZ₁
    have hv_in : v ∈ Z₁ ∩ seqVerts 𝒢 := Finset.mem_inter.mpr
      ⟨hvZ₁, Finset.mem_biUnion.mpr ⟨f₁ k, Finset.mem_univ _, hv⟩⟩
    rcases Finset.mem_biUnion.mp (hZ₁sub hv_in) with ⟨j, hj𝒴₁, hvj⟩
    have hne : f₁ k ≠ j := fun h => hf₁_not_𝒴₁ k (h ▸ hj𝒴₁)
    exact Finset.disjoint_left.mp (hdisj (f₁ k) j hne) hv hvj
  -- Define `G₁ = G - Z₁` on `V₁ = {v : V // v ∉ Z₁}`.
  let V₁ := {v : V // v ∉ Z₁}
  let G₁ : SimpleGraph V₁ := G.induce {v : V | v ∉ Z₁}
  let 𝒢₁ : Fin rem₁.card → FinSubgraph G₁ := fun k => {
    verts := Finset.univ.filter (fun v : V₁ => v.1 ∈ (𝒢 (f₁ k)).verts)
    adj := (𝒢 (f₁ k)).adj.induce {v : V | v ∉ Z₁}
    le := fun _ _ h => (𝒢 (f₁ k)).le h
    mem_of_adj := fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (𝒢 (f₁ k)).mem_of_adj h⟩
  }
  have h𝒢₁_disj : ∀ k₁ k₂ : Fin rem₁.card, k₁ ≠ k₂ → Disjoint (𝒢₁ k₁).verts (𝒢₁ k₂).verts := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact Finset.disjoint_left.mp (hdisj (f₁ k₁) (f₁ k₂) (fun h => hne (hf₁_mono.injective h)))
      (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
  have h𝒢₁_conn : ∀ k : Fin rem₁.card, (𝒢₁ k).IsConnected := by
    intro k
    have hc := hconn (f₁ k)
    -- Every vertex of `(𝒢 (f₁ k)).verts` avoids `Z₁`, so `𝒢₁ k` is isomorphic to `𝒢 (f₁ k)`.
    let iso : ((𝒢 (f₁ k)).adj.induce ((𝒢 (f₁ k)).verts : Set V)) →g
        ((𝒢₁ k).adj.induce ((𝒢₁ k).verts : Set V₁)) := {
      toFun := fun x => ⟨⟨x.1, Finset.disjoint_left.mp (hf₁_disj_Z₁ k) x.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      map_rel' := fun h => h
    }
    obtain ⟨x₀⟩ := hc.nonempty
    refine { preconnected := ?_, nonempty := ⟨iso x₀⟩ }
    intro ⟨⟨u, huZ⟩, hu⟩ ⟨⟨v, hvZ⟩, hv⟩
    have hu' : u ∈ (𝒢 (f₁ k)).verts := (Finset.mem_filter.mp hu).2
    have hv' : v ∈ (𝒢 (f₁ k)).verts := (Finset.mem_filter.mp hv).2
    obtain ⟨w⟩ := hc.preconnected ⟨u, hu'⟩ ⟨v, hv'⟩
    exact ⟨w.map iso⟩
  -- Apply Corollary 6.5 to `(q, G₁, 𝒢₁)`!
  rcases corollary_gg hq 𝒢₁ h𝒢₁_disj h𝒢₁_conn with
      ⟨ℛ₁, hℛ₁_card, hℛ₁_jumps, hℛ₁_pd, hℛ₁_ind⟩ | ⟨Z₂_sub, 𝒴₂_sub, hZ₂, h𝒴₂, hZ₂sub, hZ₂hit⟩
  · -- Lift the `q` `𝒢₁`-jumps in `G₁` back to `G`!
    left
    let liftP : List V₁ → List V := List.map Subtype.val
    have hlift_inj : Function.Injective liftP := List.map_injective_iff.mpr Subtype.val_injective
    refine ⟨rem₁.card, f₁, ℛ₁.image liftP, hf₁_mono,
      by rw [Finset.card_image_of_injective _ hlift_inj, hℛ₁_card], ?_, ?_, ?_⟩
    · intro P hPm
      rcases Finset.mem_image.mp hPm with ⟨P₁, hP₁, rfl⟩
      obtain ⟨hPs, hlen, hinner, k₁, k₂, hkind, ⟨u, hu, huh⟩, ⟨v, hv, hvl⟩⟩ := hℛ₁_jumps P₁ hP₁
      refine ⟨⟨by simpa [liftP] using hPs.1, hPs.2.1.map Subtype.val_injective, fun i hi => ?_⟩,
        by simpa [liftP] using hlen, ?_, k₁, k₂, hkind,
        ⟨u.1, (Finset.mem_filter.mp hu).2, by rw [List.head?_map, huh]; rfl⟩,
        ⟨v.1, (Finset.mem_filter.mp hv).2, by rw [List.getLast?_map, hvl]; rfl⟩⟩
      · simp only [liftP, List.length_map] at hi
        simp only [liftP, List.getElem_map]
        exact hPs.2.2 i hi
      · intro x hx hxseq
        have hlift_h : (liftP P₁).head? = some u.1 := by rw [List.head?_map, huh]; rfl
        have hlift_l : (liftP P₁).getLast? = some v.1 := by rw [List.getLast?_map, hvl]; rfl
        rw [mem_pathInner_iff (hPs.2.1.map Subtype.val_injective) hlift_h hlift_l] at hx
        rcases List.mem_map.mp hx.1 with ⟨y, hyP₁, rfl⟩
        have hy_inner : y ∈ pathInner P₁ := (mem_pathInner_iff hPs.2.1 huh hvl).mpr
          ⟨hyP₁, fun h => hx.2.1 (congrArg Subtype.val h), fun h => hx.2.2 (congrArg Subtype.val h)⟩
        rcases Finset.mem_biUnion.mp hxseq with ⟨k, _, hyk⟩
        exact hinner y hy_inner (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyk⟩⟩)
    · intro P hP Q hQ hne x hxP hxQ
      rcases Finset.mem_image.mp hP with ⟨P₁, hP₁, rfl⟩
      rcases Finset.mem_image.mp hQ with ⟨Q₁, hQ₁, rfl⟩
      rcases List.mem_map.mp hxP with ⟨y₁, hy₁, rfl⟩
      rcases List.mem_map.mp hxQ with ⟨y₂, hy₂, heq⟩
      have hy_eq : y₁ = y₂ := Subtype.ext heq.symm
      subst hy_eq
      exact hℛ₁_pd P₁ hP₁ Q₁ hQ₁ (fun h => hne (congrArg liftP h)) y₁ hy₁ hy₂
    · intro P hP Q hQ u hu v hv hdiff k₁ k₂ huk₁ hvk₂
      rcases Finset.mem_image.mp hP with ⟨P₁, hP₁, rfl⟩
      rcases Finset.mem_image.mp hQ with ⟨Q₁, hQ₁, rfl⟩
      have hu' : ∃ u₁ : V₁, u₁.1 = u ∧ u₁ ∈ pathEnds P₁ := by
        rcases hu with h | h
        · rw [List.head?_map] at h
          cases hh : P₁.head? with
          | none => simp [hh] at h
          | some u₁ => simp [hh] at h; exact ⟨u₁, h, Or.inl hh⟩
        · rw [List.getLast?_map] at h
          cases hl : P₁.getLast? with
          | none => simp [hl] at h
          | some u₁ => simp [hl] at h; exact ⟨u₁, h, Or.inr hl⟩
      have hv' : ∃ v₁ : V₁, v₁.1 = v ∧ v₁ ∈ pathEnds Q₁ := by
        rcases hv with h | h
        · rw [List.head?_map] at h
          cases hh : Q₁.head? with
          | none => simp [hh] at h
          | some v₁ => simp [hh] at h; exact ⟨v₁, h, Or.inl hh⟩
        · rw [List.getLast?_map] at h
          cases hl : Q₁.getLast? with
          | none => simp [hl] at h
          | some v₁ => simp [hl] at h; exact ⟨v₁, h, Or.inr hl⟩
      obtain ⟨u₁, rfl, hu₁⟩ := hu'
      obtain ⟨v₁, rfl, hv₁⟩ := hv'
      have hdiff₁ : P₁ ≠ Q₁ ∨ u₁ ≠ v₁ := by
        rcases hdiff with h | h
        · exact Or.inl (fun heq => h (congrArg liftP heq))
        · exact Or.inr (fun heq => h (congrArg Subtype.val heq))
      exact hℛ₁_ind P₁ hP₁ Q₁ hQ₁ u₁ hu₁ v₁ hv₁ hdiff₁ k₁ k₂
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk₁⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvk₂⟩)
  -- Step 3: Both applications returned small hitting sets `(Z₁, 𝒴₁)` and `(Z₂, 𝒴₂)`.
  -- Lift `Z₂`, `𝒴₂` back to `V` and `Fin w`, and define `𝒴₃` via the "sees" relation!
  right
  let Z₂ : Finset V := Z₂_sub.image Subtype.val
  let Z : Finset V := Z₁ ∪ Z₂
  let 𝒴₂ : Finset (Fin w) := 𝒴₂_sub.image f₁
  have hZ₂_card : Z₂.card = Z₂_sub.card := Finset.card_image_of_injective _ Subtype.val_injective
  have h𝒴₂_card : 𝒴₂.card = 𝒴₂_sub.card := Finset.card_image_of_injective _ hf₁_mono.injective
  have hZ_card : Z.card < 8 * q := by
    have := Finset.card_union_le Z₁ Z₂
    dsimp only [Z]; omega
  have hZ_disj₁₂ : Disjoint Z₁ Z₂ := by
    rw [Finset.disjoint_right]
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨y, hy⟩, _, rfl⟩
    exact hy
  -- Remaining indices `rem₂ = Fin rem₁.card \ 𝒴₂_sub` (corresponding to `𝒢₂`).
  -- For each `i ∈ 𝒴₁`, let `C_i` be the connected components of `(𝒢 i) - Z`.
  -- Define `Sees i c k`: component `c` of `(𝒢 i) - Z` sees `k ∈ Fin rem₁.card \ 𝒴₂_sub`
  -- if there exists a simple path in `G - Z` from `c` to `(𝒢 (f₁ k)).verts` with internal
  -- vertices outside `seqVerts (𝒢 ∘ f₁)`.
  let _ : ∀ i : {i : Fin w // i ∈ 𝒴₁},
      Fintype ((𝒢 i.1).adj.induce (((𝒢 i.1).verts \ Z : Finset V) : Set V)).ConnectedComponent :=
    fun _ => Fintype.ofFinite _
  let compType := Σ i : {i : Fin w // i ∈ 𝒴₁},
    ((𝒢 i.1).adj.induce (((𝒢 i.1).verts \ Z : Finset V) : Set V)).ConnectedComponent
  let _ : Fintype compType := Sigma.instFintype
  let Sees (α : compType) (k : Fin rem₁.card) : Prop :=
    k ∉ 𝒴₂_sub ∧
    ∃ P : List V, IsSimplePath G P ∧ (∀ v ∈ P, v ∉ Z) ∧
      (∀ x ∈ pathInner P, x ∉ seqVerts (𝒢 ∘ f₁)) ∧
      (∃ u : ((𝒢 α.1.1).verts \ Z : Finset V),
        ((𝒢 α.1.1).adj.induce (((𝒢 α.1.1).verts \ Z : Finset V) : Set V)).connectedComponentMk u = α.2 ∧
        P.head? = some u.1) ∧
      (∃ v ∈ (𝒢 (f₁ k)).verts, P.getLast? = some v)
  -- Key lemma: each component `α` sees at most `2` indices `k : Fin rem₁.card`!
  have hsees_non_indep : ∀ α : compType, ∀ k₁ k₂ : Fin rem₁.card,
      Sees α k₁ → Sees α k₂ → ¬ SeqIndep k₁ k₂ := by
    intro α k₁ k₂ ⟨hk₁_not, P₁, hP₁, hP₁Z, hP₁in, ⟨u₁, hu₁c, hP₁h⟩, ⟨v₁, hv₁, hP₁l⟩⟩
      ⟨hk₂_not, P₂, hP₂, hP₂Z, hP₂in, ⟨u₂, hu₂c, hP₂h⟩, ⟨v₂, hv₂, hP₂l⟩⟩ hind
    -- Connect `v₁ ∈ G_{f₁ k₁}` to `v₂ ∈ G_{f₁ k₂}` via `P₁.reverse ++ Q ++ P₂` (where `Q` is a path
    -- inside component `α` from `u₁` to `u₂`, completely contained in `(𝒢 α.1.1) - Z`, hence disjoint
    -- from `seqVerts (𝒢 ∘ f₁)`!), take a walk in `G₁ - Z₂_sub`, and trim to a `𝒢₁`-jump avoiding `Z₂_sub`!
    have hreach_α : ((𝒢 α.1.1).adj.induce (((𝒢 α.1.1).verts \ Z : Finset V) : Set V)).Reachable u₁ u₂ :=
      SimpleGraph.ConnectedComponent.exact (hu₁c.trans hu₂c.symm)
    obtain ⟨w_α⟩ := hreach_α
    have hw_all : ∀ x ∈ w_α.support, x.1 ∈ (𝒢 α.1.1).verts ∧ x.1 ∉ Z := fun x _ =>
      Finset.mem_sdiff.mp x.2
    -- Build a walk in `G - Z` from `v₁` to `v₂` whose internal vertices are ALL outside `seqVerts (𝒢 ∘ f₁)`.
    let GZ := G.induce {x : V | x ∉ Z}
    have hlift_GZ : ∀ {a b : V} (p : G.Walk a b) (hnz : ∀ z ∈ p.support, z ∉ Z),
        ∃ p' : GZ.Walk ⟨a, hnz a (SimpleGraph.Walk.start_mem_support p)⟩
          ⟨b, hnz b (SimpleGraph.Walk.end_mem_support p)⟩,
          p'.support.map Subtype.val = p.support := by
      intro a b p
      induction p with
      | nil => intro _; exact ⟨.nil, rfl⟩
      | @cons a₁ a₂ a₃ hadj rest ihp =>
        intro hnz
        obtain ⟨r', hr'⟩ := ihp fun z hz => hnz z (by simp [hz])
        have hadj' : GZ.Adj ⟨a₁, hnz a₁ (by simp)⟩ ⟨a₂, hnz a₂ (by simp)⟩ := hadj
        exact ⟨.cons hadj' r', by simp only [SimpleGraph.Walk.support_cons, List.map_cons, hr']⟩
    have hP₁_walk : ∃ w₁ : GZ.Walk ⟨v₁, hP₁Z v₁ (mem_of_getLast? hP₁l)⟩ ⟨u₁.1, (Finset.mem_sdiff.mp u₁.2).2⟩,
        ∀ z ∈ w₁.support, z.1 ∈ P₁ := by
      obtain ⟨w₁, _, hw₁s⟩ := walk_of_isSimplePath (isSimplePath_reverse hP₁)
        (by rw [List.head?_reverse, hP₁l]) (by rw [List.getLast?_reverse, hP₁h])
      obtain ⟨w₁', hw₁'s⟩ := hlift_GZ w₁ (fun z hz => by rw [hw₁s, List.mem_reverse] at hz; exact hP₁Z z hz)
      refine ⟨w₁', fun z hz => ?_⟩
      have : z.1 ∈ w₁.support := by rw [← hw₁'s]; exact List.mem_map_of_mem hz
      rwa [hw₁s, List.mem_reverse] at this
    have hP₂_walk : ∃ w₂ : GZ.Walk ⟨u₂.1, (Finset.mem_sdiff.mp u₂.2).2⟩ ⟨v₂, hP₂Z v₂ (mem_of_getLast? hP₂l)⟩,
        ∀ z ∈ w₂.support, z.1 ∈ P₂ := by
      obtain ⟨w₂, _, hw₂s⟩ := walk_of_isSimplePath hP₂ hP₂h hP₂l
      obtain ⟨w₂', hw₂'s⟩ := hlift_GZ w₂ (fun z hz => by rw [hw₂s] at hz; exact hP₂Z z hz)
      refine ⟨w₂', fun z hz => ?_⟩
      have : z.1 ∈ w₂.support := by rw [← hw₂'s]; exact List.mem_map_of_mem hz
      rwa [hw₂s] at this
    let emb_α : ((𝒢 α.1.1).adj.induce (((𝒢 α.1.1).verts \ Z : Finset V) : Set V)) →g GZ := {
      toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
      map_rel' := fun h => (𝒢 α.1.1).le h
    }
    obtain ⟨w₁, hw₁⟩ := hP₁_walk
    obtain ⟨w₂, hw₂⟩ := hP₂_walk
    let w_full : GZ.Walk ⟨v₁, hP₁Z v₁ (mem_of_getLast? hP₁l)⟩ ⟨v₂, hP₂Z v₂ (mem_of_getLast? hP₂l)⟩ :=
      (w₁.append (w_α.map emb_α)).append w₂
    let p_full := w_full.toPath
    -- Every vertex of `p_full` other than `v₁, v₂` is outside `seqVerts (𝒢 ∘ f₁)`!
    have hp_inner_out : ∀ z ∈ p_full.1.support, z.1 ≠ v₁ → z.1 ≠ v₂ → z.1 ∉ seqVerts (𝒢 ∘ f₁) := by
      intro z hz hzv₁ hzv₂ hzseq
      have hz_full := SimpleGraph.Walk.support_toPath_subset_support w_full hz
      have hdisj_α : ∀ x ∈ (𝒢 α.1.1).verts, x ∉ seqVerts (𝒢 ∘ f₁) := by
        intro x hx hxseq
        rcases Finset.mem_biUnion.mp hxseq with ⟨k, _, hxk⟩
        have hne : α.1.1 ≠ f₁ k := fun h => hf₁_not_𝒴₁ k (h ▸ α.1.2)
        exact Finset.disjoint_left.mp (hdisj α.1.1 (f₁ k) hne) hx hxk
      -- `z` belongs to `w₁.support`, `(w_α.map emb_α).support`, or `w₂.support`.
      have hmem_or : z ∈ w₁.support ∨ z ∈ (w_α.map emb_α).support ∨ z ∈ w₂.support := by
        dsimp [w_full] at hz_full
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hz_full
        rcases hz_full with h12 | h3
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at h12
          rcases h12 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl (List.mem_of_mem_tail h2))
        · exact Or.inr (Or.inr (List.mem_of_mem_tail h3))
      rcases hmem_or with hz1 | hzα | hz2
      · have hzP₁ : z.1 ∈ P₁ := hw₁ z hz1
        by_cases hzu₁ : z.1 = u₁.1
        · exact hdisj_α z.1 (hzu₁ ▸ (Finset.mem_sdiff.mp u₁.2).1) hzseq
        · exact hP₁in z.1 ((mem_pathInner_iff hP₁.2.1 hP₁h hP₁l).mpr ⟨hzP₁, hzu₁, hzv₁⟩) hzseq
      · rw [SimpleGraph.Walk.support_map] at hzα
        rcases List.mem_map.mp hzα with ⟨x, _, hxz⟩
        have hx_eq : x.1 = z.1 := congrArg Subtype.val hxz
        exact hdisj_α z.1 (hx_eq ▸ (Finset.mem_sdiff.mp x.2).1) hzseq
      · have hzP₂ : z.1 ∈ P₂ := hw₂ z hz2
        by_cases hzu₂ : z.1 = u₂.1
        · exact hdisj_α z.1 (hzu₂ ▸ (Finset.mem_sdiff.mp u₂.2).1) hzseq
        · exact hP₂in z.1 ((mem_pathInner_iff hP₂.2.1 hP₂h hP₂l).mpr ⟨hzP₂, hzu₂, hzv₂⟩) hzseq
    -- Lift `p_full` to a `𝒢₁`-jump in `G₁` avoiding `Z₂_sub`!
    let toV₁ : {x : V // x ∉ Z} → V₁ := fun x => ⟨x.1, fun h => x.2 (Finset.mem_union_left _ h)⟩
    have htoV₁_inj : Function.Injective toV₁ := fun a b h =>
      Subtype.ext (congrArg (fun z : V₁ => z.1) h)
    let Q₁ : List V₁ := p_full.1.support.map toV₁
    have hv₁_ne_v₂ : v₁ ≠ v₂ := by
      intro h; subst h
      have hne : f₁ k₁ ≠ f₁ k₂ := fun heq => by
        have := hf₁_mono.injective heq
        rcases hind with h1 | h1 <;> omega
      exact Finset.disjoint_left.mp (hdisj (f₁ k₁) (f₁ k₂) hne) hv₁ hv₂
    have hQ₁_path : IsSimplePath G₁ Q₁ := by
      obtain ⟨hsp, _, _⟩ := isSimplePath_of_walk p_full.2
      refine ⟨by simp [Q₁, hsp.1], hsp.2.1.map htoV₁_inj, fun i hi => ?_⟩
      simp only [Q₁, List.length_map] at hi
      simp only [Q₁, List.getElem_map]
      exact hsp.2.2 i hi
    have hQ₁_head : Q₁.head? = some (toV₁ ⟨v₁, hP₁Z v₁ (mem_of_getLast? hP₁l)⟩) := by
      obtain ⟨_, hh, _⟩ := isSimplePath_of_walk p_full.2
      rw [List.head?_map, hh]; rfl
    have hQ₁_last : Q₁.getLast? = some (toV₁ ⟨v₂, hP₂Z v₂ (mem_of_getLast? hP₂l)⟩) := by
      obtain ⟨_, _, hl⟩ := isSimplePath_of_walk p_full.2
      rw [List.getLast?_map, hl]; rfl
    have hQ₁_len : 2 ≤ Q₁.length := by
      cases hm : Q₁ with
      | nil => simp [hm] at hQ₁_head
      | cons a t =>
        cases t with
        | nil =>
          simp [hm] at hQ₁_head hQ₁_last
          exact absurd (congrArg Subtype.val (hQ₁_head.symm.trans hQ₁_last)) hv₁_ne_v₂
        | cons _ _ => simp
    have hQ₁_jump : IsSeqJump G₁ 𝒢₁ Q₁ := by
      refine ⟨hQ₁_path, hQ₁_len, ?_, k₁, k₂, hind,
        ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩, hQ₁_head⟩,
        ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩, hQ₁_last⟩⟩
      intro x hx hxseq
      rw [mem_pathInner_iff hQ₁_path.2.1 hQ₁_head hQ₁_last] at hx
      rcases List.mem_map.mp hx.1 with ⟨z, hz, rfl⟩
      rcases Finset.mem_biUnion.mp hxseq with ⟨k, _, hzk⟩
      exact hp_inner_out z hz (fun h => hx.2.1 (Subtype.ext h)) (fun h => hx.2.2 (Subtype.ext h))
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, (Finset.mem_filter.mp hzk).2⟩)
    have hQ₁_notZ₂ : ∀ x ∈ Q₁, x ∉ Z₂_sub := by
      intro x hx hxZ₂
      rcases List.mem_map.mp hx with ⟨z, _, rfl⟩
      exact z.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨toV₁ z, hxZ₂, rfl⟩))
    -- Contradict `hZ₂hit`!
    obtain ⟨k, hk𝒴₂, w_end, hw_end, hw_in⟩ := hZ₂hit Q₁ hQ₁_jump hQ₁_notZ₂
    rcases hw_end with h | h
    · rw [hQ₁_head] at h
      have hw_eq := Option.some.inj h
      have hv₁_k : v₁ ∈ (𝒢 (f₁ k)).verts := by
        have := (Finset.mem_filter.mp hw_in).2
        rwa [← hw_eq] at this
      have hkeq : k = k₁ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj (f₁ k) (f₁ k₁) (fun heq => hne (hf₁_mono.injective heq)))
          hv₁_k hv₁
      exact hk₁_not (hkeq ▸ hk𝒴₂)
    · rw [hQ₁_last] at h
      have hw_eq := Option.some.inj h
      have hv₂_k : v₂ ∈ (𝒢 (f₁ k)).verts := by
        have := (Finset.mem_filter.mp hw_in).2
        rwa [← hw_eq] at this
      have hkeq : k = k₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj (f₁ k) (f₁ k₂) (fun heq => hne (hf₁_mono.injective heq)))
          hv₂_k hv₂
      exact hk₂_not (hkeq ▸ hk𝒴₂)
  -- Hence each component `α : compType` sees at most `2` indices `k : Fin rem₁.card`!
  let seenBy (α : compType) : Finset (Fin rem₁.card) := Finset.univ.filter (Sees α)
  have hseenBy_le2 : ∀ α : compType, (seenBy α).card ≤ 2 := by
    intro α
    by_contra hgt
    have h3 : 3 ≤ (seenBy α).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (seenBy α).card)
    have h2 : 0 < ((seenBy α).erase a |>.erase b).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha]; omega
    obtain ⟨c, hc'⟩ := Finset.card_pos.mp h2
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc'
    have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc')
    have hc : c ∈ seenBy α := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc')
    have h1 := hsees_non_indep α a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have h2' := hsees_non_indep α a c (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2
    have h3' := hsees_non_indep α b c (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
    unfold SeqIndep at h1 h2' h3'
    have hne1 : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    have hne2 : a.1 ≠ c.1 := fun h => hca (Fin.ext h.symm)
    have hne3 : b.1 ≠ c.1 := fun h => hcb (Fin.ext h.symm)
    omega
  -- Count total components `Fintype.card compType < (8d + 4) * q`!
  have hcomp_card_le : Fintype.card compType ≤ 𝒴₁.card + Z.card * (d - 1) := by
    dsimp only [compType]
    rw [Fintype.card_sigma]
    have hsum_comp : ∑ i : {i : Fin w // i ∈ 𝒴₁},
        Fintype.card ((𝒢 i.1).adj.induce (((𝒢 i.1).verts \ Z : Finset V) : Set V)).ConnectedComponent ≤
        ∑ i : {i : Fin w // i ∈ 𝒴₁}, (1 + (Z ∩ (𝒢 i.1).verts).card * (d - 1)) :=
      Finset.sum_le_sum fun (i : {i : Fin w // i ∈ 𝒴₁}) _ =>
        card_components_sdiff_le (𝒢 i.1) d hd (hconn i.1) (hdeg i.1) Z
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      mul_one, ← Finset.sum_mul] at hsum_comp
    have hsum_Z : (∑ i : {i : Fin w // i ∈ 𝒴₁}, (Z ∩ (𝒢 i.1).verts).card) ≤ Z.card := by
      have hdisj_Z : Set.PairwiseDisjoint (Finset.univ : Finset {i : Fin w // i ∈ 𝒴₁})
          (fun (i : {i : Fin w // i ∈ 𝒴₁}) => Z ∩ (𝒢 i.1).verts) := fun i₁ _ i₂ _ hne =>
        (hdisj i₁.1 i₂.1 (fun h => hne (Subtype.ext h))).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_biUnion hdisj_Z]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left)
    exact hsum_comp.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (d - 1) hsum_Z) _)
  let 𝒴₃_sub : Finset (Fin rem₁.card) := Finset.univ.biUnion seenBy
  let 𝒴₃ : Finset (Fin w) := 𝒴₃_sub.image f₁
  let 𝒴 : Finset (Fin w) := 𝒴₁ ∪ 𝒴₂ ∪ 𝒴₃
  have h𝒴₃_le : 𝒴₃.card ≤ 2 * (𝒴₁.card + Z.card * (d - 1)) := by
    calc 𝒴₃.card = 𝒴₃_sub.card := Finset.card_image_of_injective _ hf₁_mono.injective
      _ ≤ ∑ α : compType, (seenBy α).card := Finset.card_biUnion_le
      _ ≤ ∑ _α : compType, 2 := Finset.sum_le_sum fun α _ => hseenBy_le2 α
      _ = Fintype.card compType * 2 := by simp
      _ = 2 * Fintype.card compType := Nat.mul_comm _ _
      _ ≤ 2 * (𝒴₁.card + Z.card * (d - 1)) := Nat.mul_le_mul_left 2 hcomp_card_le
  have h𝒴_card : 𝒴.card < 16 * (d + 2) * q := by
    have h1 := Finset.card_union_le (𝒴₁ ∪ 𝒴₂) 𝒴₃
    have h2 := Finset.card_union_le 𝒴₁ 𝒴₂
    have hZ_tight : Z.card ≤ 8 * q - 2 := by
      have := Finset.card_union_le Z₁ Z₂; dsimp only [Z]; omega
    have hmul_le : Z.card * (d - 1) ≤ (8 * q - 2) * (d - 1) :=
      Nat.mul_le_mul_right (d - 1) hZ_tight
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
    have hd_sub : 1 + d' - 1 = d' := by omega
    rw [hd_sub] at hmul_le h𝒴₃_le
    have hstep : 𝒴.card ≤ 3 * 𝒴₁.card + 𝒴₂.card + 2 * ((8 * q - 2) * d') := by
      dsimp only [𝒴]; omega
    have hstep2 : 3 * 𝒴₁.card + 𝒴₂.card ≤ 48 * q - 4 := by omega
    have hmul_eq : (8 * q - 2) * d' + 2 * d' = 8 * q * d' := by
      have : (8 * q - 2 + 2) * d' = (8 * q - 2) * d' + 2 * d' := Nat.add_mul _ _ _
      rw [Nat.sub_add_cancel (by omega : 2 ≤ 8 * q)] at this
      exact this.symm
    have h16 : 16 * (1 + d' + 2) * q = 16 * q * d' + 48 * q := by
      calc 16 * (1 + d' + 2) * q = 16 * (d' + 3) * q := by congr 2; omega
        _ = (16 * d' + 48) * q := by rw [Nat.mul_add]
        _ = 16 * d' * q + 48 * q := by rw [Nat.add_mul]
        _ = 16 * q * d' + 48 * q := by rw [Nat.mul_right_comm]
    have h2_8 : 2 * (8 * q * d') = 16 * q * d' := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have h2_mul : 2 * ((8 * q - 2) * d') + 2 * (2 * d') = 2 * (8 * q * d') := by
      rw [← Nat.mul_add, hmul_eq]
    omega
  refine ⟨Z, 𝒴, hZ_card, h𝒴_card, ?_, ?_⟩
  · -- `Z ∩ seqVerts 𝒢 ⊆ 𝒴.biUnion (fun i => (𝒢 i).verts)`.
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzZ, hzG⟩
    rcases Finset.mem_union.mp hzZ with hzZ₁ | hzZ₂
    · have h1 := hZ₁sub (Finset.mem_inter.mpr ⟨hzZ₁, hzG⟩)
      rcases Finset.mem_biUnion.mp h1 with ⟨i, hi, hzi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_union_left _ (Finset.mem_union_left _ hi), hzi⟩
    · rcases Finset.mem_image.mp hzZ₂ with ⟨z₁, hz₁Z₂, rfl⟩
      rcases Finset.mem_biUnion.mp hzG with ⟨i, _, hzi⟩
      by_cases hi₁ : i ∈ 𝒴₁
      · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_union_left _ (Finset.mem_union_left _ hi₁), hzi⟩
      · have hi_rem : i ∈ rem₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₁⟩
        have hex_k : ∃ k : Fin rem₁.card, f₁ k = i := by
          let emb := rem₁.orderEmbOfFin rfl
          have hsurj : Set.range emb = (rem₁ : Set (Fin w)) := Finset.range_orderEmbOfFin rem₁ rfl
          have : i ∈ Set.range emb := by rw [hsurj]; exact hi_rem
          exact this
        obtain ⟨k, rfl⟩ := hex_k
        have hmem_seq : z₁ ∈ seqVerts 𝒢₁ := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi⟩⟩
        have h2 := hZ₂sub (Finset.mem_inter.mpr ⟨hz₁Z₂, hmem_seq⟩)
        rcases Finset.mem_biUnion.mp h2 with ⟨k', hk'𝒴₂, hzk'⟩
        exact Finset.mem_biUnion.mpr ⟨f₁ k', Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem f₁ hk'𝒴₂)), (Finset.mem_filter.mp hzk').2⟩
  · -- Every `𝒢`-jump `P` in `G - Z` has BOTH endpoints in `⋃ 𝒴`!
    intro P hP hPZ x hx
    by_contra hx_not
    -- `P` is a `𝒢`-jump in `G - Z ⊆ G - Z₁`, so by `hZ₁hit` some endpoint `y` of `P` lies in `⋃ 𝒴₁`!
    have hPZ₁ : ∀ v ∈ P, v ∉ Z₁ := fun v hv hv₁ => hPZ v hv (Finset.mem_union_left _ hv₁)
    obtain ⟨i_y, hi_y𝒴₁, y, hy_end, hy_in⟩ := hZ₁hit P hP hPZ₁
    -- Since `x ∉ ⋃ 𝒴` and `i_y ∈ 𝒴₁ ⊆ 𝒴`, we have `x ≠ y` and `x` lies in some `𝒢 (f₁ k)` with `k ∉ 𝒴₂_sub`!
    have hx_in_seq : x ∈ seqVerts 𝒢 := by
      rcases hP with ⟨_, _, _, i₁, i₂, _, ⟨u₁, hu₁, hh⟩, ⟨u₂, hu₂, hl⟩⟩
      rcases hx with h | h
      · rw [hh] at h; exact Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _, Option.some.inj h ▸ hu₁⟩
      · rw [hl] at h; exact Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, Option.some.inj h ▸ hu₂⟩
    rcases Finset.mem_biUnion.mp hx_in_seq with ⟨i_x, _, hxi_x⟩
    have hi_x_not_𝒴 : i_x ∉ 𝒴 := fun hi => hx_not (Finset.mem_biUnion.mpr ⟨i_x, hi, hxi_x⟩)
    have hi_x_not_𝒴₁ : i_x ∉ 𝒴₁ := fun h => hi_x_not_𝒴 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hi_x_not_𝒴₂ : i_x ∉ 𝒴₂ := fun h => hi_x_not_𝒴 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hi_x_not_𝒴₃ : i_x ∉ 𝒴₃ := fun h => hi_x_not_𝒴 (Finset.mem_union_right _ h)
    have hex_k : ∃ k : Fin rem₁.card, f₁ k = i_x := by
      have hsurj : Set.range (rem₁.orderEmbOfFin rfl) = (rem₁ : Set (Fin w)) :=
        Finset.range_orderEmbOfFin rem₁ rfl
      have : i_x ∈ Set.range (rem₁.orderEmbOfFin rfl) := by
        rw [hsurj]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi_x_not_𝒴₁⟩
      exact this
    obtain ⟨k, rfl⟩ := hex_k
    have hk_not_𝒴₂ : k ∉ 𝒴₂_sub := fun h => hi_x_not_𝒴₂ (Finset.mem_image_of_mem f₁ h)
    -- Orient `P` from `y` to `x`!
    have hxy : x ≠ y := by
      intro h; subst h
      exact hi_x_not_𝒴₁ (by
        by_contra hne
        have : f₁ k ≠ i_y := fun heq => hne (heq ▸ hi_y𝒴₁)
        exact Finset.disjoint_left.mp (hdisj (f₁ k) i_y this) hxi_x hy_in)
    -- Build `Q` (`P` or `P.reverse`) with `Q.head? = some y` and `Q.getLast? = some x`.
    obtain ⟨Q, hQs, hQZ, hQin, hQh, hQl⟩ : ∃ Q : List V,
        IsSimplePath G Q ∧ (∀ v ∈ Q, v ∉ Z) ∧ (∀ z ∈ pathInner Q, z ∉ seqVerts (𝒢 ∘ f₁)) ∧
        Q.head? = some y ∧ Q.getLast? = some x := by
      have hsub_seq : ∀ z, z ∈ seqVerts (𝒢 ∘ f₁) → z ∈ seqVerts 𝒢 := by
        intro z hz; rcases Finset.mem_biUnion.mp hz with ⟨k', _, hzk'⟩
        exact Finset.mem_biUnion.mpr ⟨f₁ k', Finset.mem_univ _, hzk'⟩
      rcases hy_end with hyh | hyl <;> rcases hx with hxh | hxl
      · exact absurd (Option.some.inj (hxh.symm.trans hyh)) hxy
      · exact ⟨P, hP.1, hPZ, fun z hz h => hP.2.2.1 z hz (hsub_seq z h), hyh, hxl⟩
      · refine ⟨P.reverse, isSimplePath_reverse hP.1,
          fun v hv => hPZ v (List.mem_reverse.mp hv), ?_,
          by rw [List.head?_reverse, hyl], by rw [List.getLast?_reverse, hxh]⟩
        intro z hz hzseq
        rw [mem_pathInner_iff (List.nodup_reverse.mpr hP.1.2.1)
          (by rw [List.head?_reverse, hyl]) (by rw [List.getLast?_reverse, hxh])] at hz
        have hz_inP : z ∈ pathInner P := (mem_pathInner_iff hP.1.2.1 hxh hyl).mpr
          ⟨List.mem_reverse.mp hz.1, hz.2.2, hz.2.1⟩
        exact hP.2.2.1 z hz_inP (hsub_seq z hzseq)
      · exact absurd (Option.some.inj (hxl.symm.trans hyl)) hxy
    -- Then the component `α` of `y` in `(𝒢 i_y) - Z` sees `k`!
    have hy_in_sdiff : y ∈ (𝒢 i_y).verts \ Z :=
      Finset.mem_sdiff.mpr ⟨hy_in, hQZ y (mem_of_head? hQh)⟩
    let α : compType := ⟨⟨i_y, hi_y𝒴₁⟩,
      ((𝒢 i_y).adj.induce (((𝒢 i_y).verts \ Z : Finset V) : Set V)).connectedComponentMk
        ⟨y, hy_in_sdiff⟩⟩
    have hsees : Sees α k := ⟨hk_not_𝒴₂, Q, hQs, hQZ, hQin,
      ⟨⟨y, hy_in_sdiff⟩, rfl, hQh⟩, ⟨x, hxi_x, hQl⟩⟩
    have hk_in : k ∈ 𝒴₃_sub := Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsees⟩⟩
    exact hi_x_not_𝒴₃ (Finset.mem_image_of_mem f₁ hk_in)

end Wall

end MinorDecomp
