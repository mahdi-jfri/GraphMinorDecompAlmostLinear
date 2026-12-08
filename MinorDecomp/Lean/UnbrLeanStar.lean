module

public import MinorDecomp.Lean.UnbrLeanEnumMath
import MinorDecomp.Wram.FastArithHook

/-!
# Star decompositions and their refinement (Korhonen, Lemmas 15.19 and 15.20)

The algorithm of Lemma 15.12 (`lem:leanalglarge`) of Korhonen,
arXiv:2411.02658v1, keeps a star decomposition of `G` and refines it with non-`k`-lean-witnesses
`(A, B, t, t)` at the root `t`. This file gives the star decompositions a concrete form and proves
the two lemmas on one refinement.

* `starTD r ls` is the tree decomposition with the root bag `r` at node `0` and the leaf bag
  `ls[i]` at node `i + 1`, each leaf joined to the root. `starTD.isTreeDecomposition` reduces
  the conditions of a tree decomposition to four conditions on the bags: every vertex is in a
  bag, every edge is in a bag, the bags hold vertices of `G`, and a vertex in two leaves is in
  the root.
* `starTD.refine_isTreeDecomposition` is **Lemma 15.19** (`lem:refinresultingdecomp2`): the
  refinement with a separation `(A, B)` is again a star decomposition. The refinement has the
  root bag `(bag(t) \ A) ∪ (A ∩ B)`, the leaf bags `bag(x) ∩ B`, and the new leaf bag `A`.
* `IsALinked` is the property of Korhonen that `flow(A ∩ B, A ∩ bag(t)) = |A ∩ B|`, stated
  with separations: every separation `(X, Y)` with `A ∩ bag(t) ⊆ X` and `A ∩ B ⊆ Y` has order
  at least `|A ∩ B|`. This form needs no flows.
* `starTD.refine_card_lt` and `starTD.refine_adh_lt` are **Lemma 15.20**
  (`lem:refinresultingdecomp`): the root bag gets smaller, and an `A`-linked witness keeps all
  adhesions below `k`.
-/

@[expose] public section

namespace MinorDecomp

/-- The star decomposition with the root bag `r` at node `0` and the leaf bag `ls[i]` at node
`i + 1`. -/
def starTD (r : List ℕ) (ls : List (List ℕ)) : TreeDecomp :=
  ⟨r :: ls, (List.range ls.length).map fun i => (0, i + 1)⟩

namespace starTD

variable {r : List ℕ} {ls : List (List ℕ)}

lemma k_eq : (starTD r ls).k = ls.length + 1 := by
  simp [starTD, TreeDecomp.k]

lemma bag_zero : (starTD r ls).bag 0 = r.toFinset := by
  simp [starTD, TreeDecomp.bag]

lemma bag_succ (i : ℕ) : (starTD r ls).bag (i + 1) = (ls.getD i []).toFinset := by
  simp [starTD, TreeDecomp.bag]

lemma adj_iff {a b : Fin (starTD r ls).k} :
    (starTD r ls).tree.Adj a b ↔ (a.1 = 0 ∧ b.1 ≠ 0) ∨ (b.1 = 0 ∧ a.1 ≠ 0) := by
  have ha : a.1 < ls.length + 1 := lt_of_lt_of_eq a.2 k_eq
  have hb : b.1 < ls.length + 1 := lt_of_lt_of_eq b.2 k_eq
  simp only [TreeDecomp.tree, starTD, List.mem_map, List.mem_range, Joins, ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨hne, e, ⟨i, hi, rfl⟩, h⟩
    omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by omega, (0, b.1 - 1 + 1), ⟨b.1 - 1, by omega, rfl⟩, Or.inl ⟨h1.symm, by omega⟩⟩
    · exact ⟨by omega, (0, a.1 - 1 + 1), ⟨a.1 - 1, by omega, rfl⟩, Or.inr ⟨h1.symm, by omega⟩⟩

lemma zero_lt : 0 < (starTD r ls).k := by
  rw [k_eq]; omega

/-- The root node. -/
def root (r : List ℕ) (ls : List (List ℕ)) : Fin (starTD r ls).k := ⟨0, zero_lt⟩

lemma tree_connected : (starTD r ls).tree.Connected := by
  have hr : ∀ a : Fin (starTD r ls).k, (starTD r ls).tree.Reachable a (root r ls) := by
    intro a
    by_cases ha : a.1 = 0
    · rw [show a = root r ls from Fin.ext ha]
    · exact (adj_iff.mpr (Or.inr ⟨rfl, ha⟩)).reachable
  have : Nonempty (Fin (starTD r ls).k) := ⟨root r ls⟩
  exact ⟨fun a b => (hr a).trans (hr b).symm⟩

lemma tree_isTree : (starTD r ls).tree.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨tree_connected, ?_⟩
  have hk := (k_eq (r := r) (ls := ls))
  let f : Fin ls.length → (starTD r ls).tree.edgeSet := fun i =>
    ⟨s(root r ls, ⟨i.1 + 1, by rw [hk]; omega⟩), by
      rw [SimpleGraph.mem_edgeSet, adj_iff]; left; exact ⟨rfl, by simp⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have h := congrArg Subtype.val hij
      simp only [f, Sym2.eq_iff, Fin.ext_iff, root] at h
      exact Fin.ext (by omega)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeSet, adj_iff] at he
        have ha : a.1 < ls.length + 1 := lt_of_lt_of_eq a.2 hk
        have hb : b.1 < ls.length + 1 := lt_of_lt_of_eq b.2 hk
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨⟨b.1 - 1, by omega⟩, Subtype.ext ?_⟩
          simp only [f, Sym2.eq_iff, Fin.ext_iff, root]
          omega
        · refine ⟨⟨a.1 - 1, by omega⟩, Subtype.ext ?_⟩
          simp only [f, Sym2.eq_iff, Fin.ext_iff, root]
          omega
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_fin, hk]

/-- The induced subtree on a set of nodes that contains the root is connected. -/
lemma induce_connected_of_root {S : Set (Fin (starTD r ls).k)} (h0 : root r ls ∈ S) :
    ((starTD r ls).tree.induce S).Connected := by
  have hr : ∀ a : S, ((starTD r ls).tree.induce S).Reachable a ⟨root r ls, h0⟩ := by
    rintro ⟨a, haS⟩
    by_cases ha : a.1 = 0
    · rw [show (⟨a, haS⟩ : S) = ⟨root r ls, h0⟩ from Subtype.ext (Fin.ext ha)]
    · refine SimpleGraph.Adj.reachable ?_
      simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
      exact adj_iff.mpr (Or.inr ⟨rfl, ha⟩)
  have : Nonempty S := ⟨⟨root r ls, h0⟩⟩
  exact ⟨fun a b => (hr a).trans (hr b).symm⟩

/-- The induced subtree on one node is connected. -/
lemma induce_connected_of_subsingleton {S : Set (Fin (starTD r ls).k)} {a : Fin (starTD r ls).k}
    (ha : a ∈ S) (h : ∀ b ∈ S, b = a) : ((starTD r ls).tree.induce S).Connected := by
  have : Nonempty S := ⟨⟨a, ha⟩⟩
  refine ⟨fun x y => ?_⟩
  rw [show x = y from Subtype.ext ((h x.1 x.2).trans (h y.1 y.2).symm)]

/-- A node of `starTD r ls` is the root or a leaf. -/
lemma node_cases (t : Fin (starTD r ls).k) :
    t.1 = 0 ∨ ∃ i < ls.length, t.1 = i + 1 := by
  have ht : t.1 < ls.length + 1 := lt_of_lt_of_eq t.2 k_eq
  by_cases h : t.1 = 0
  · exact Or.inl h
  · exact Or.inr ⟨t.1 - 1, by omega, by omega⟩

/-- **The conditions of a star decomposition.** `starTD r ls` is a tree decomposition of a
graph with at least one vertex when its bags hold vertices of `G`, every vertex and every edge
is in a bag, and a vertex in two leaves is in the root. -/
theorem isTreeDecomposition {G : Graph} (hn : 0 < G.n)
    (hsub : ∀ v ∈ r, v < G.n) (hsubl : ∀ i < ls.length, ∀ v ∈ ls.getD i [], v < G.n)
    (hcov : ∀ v < G.n, v ∈ r ∨ ∃ i < ls.length, v ∈ ls.getD i [])
    (hedge : ∀ e ∈ G.edges,
      (e.1 ∈ r ∧ e.2 ∈ r) ∨ ∃ i < ls.length, e.1 ∈ ls.getD i [] ∧ e.2 ∈ ls.getD i [])
    (hconn : ∀ v, ∀ i < ls.length, ∀ j < ls.length, i ≠ j → v ∈ ls.getD i [] →
      v ∈ ls.getD j [] → v ∈ r) :
    (starTD r ls).IsTreeDecomposition G := by
  have hk := (k_eq (r := r) (ls := ls))
  have hbag : ∀ t : Fin (starTD r ls).k, ∀ v, v ∈ (starTD r ls).bag t ↔
      (t.1 = 0 ∧ v ∈ r) ∨ ∃ i < ls.length, t.1 = i + 1 ∧ v ∈ ls.getD i [] := by
    intro t v
    rcases node_cases t with h | ⟨i, hi, h⟩
    · rw [h, bag_zero, List.mem_toFinset]
      constructor
      · exact fun hv => Or.inl ⟨rfl, hv⟩
      · rintro (⟨_, hv⟩ | ⟨j, _, hj, _⟩)
        · exact hv
        · omega
    · rw [h, bag_succ, List.mem_toFinset]
      constructor
      · exact fun hv => Or.inr ⟨i, hi, rfl, hv⟩
      · rintro (⟨h0, _⟩ | ⟨j, _, hj, hv⟩)
        · omega
        · obtain rfl : i = j := by omega
          exact hv
  refine ⟨?_, ?_, tree_isTree, fun h => absurd h (by omega), ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [starTD, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    simp only [TreeDecomp.k, starTD, List.length_cons]
    omega
  · simp only [starTD, List.map_map]
    refine List.Nodup.map (fun i j h => ?_) List.nodup_range
    simp only [Function.comp, Sym2.eq_iff] at h
    omega
  · intro t v hv
    rcases (hbag t v).mp hv with ⟨_, hv⟩ | ⟨i, hi, _, hv⟩
    · exact hsub v hv
    · exact hsubl i hi v hv
  · intro v hv
    rcases hcov v hv with h | ⟨i, hi, h⟩
    · exact ⟨root r ls, (hbag _ v).mpr (Or.inl ⟨rfl, h⟩)⟩
    · exact ⟨⟨i + 1, by rw [hk]; omega⟩, (hbag _ v).mpr (Or.inr ⟨i, hi, rfl, h⟩)⟩
  · intro e he
    rcases hedge e he with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩
    · exact ⟨root r ls, (hbag _ _).mpr (Or.inl ⟨rfl, h1⟩), (hbag _ _).mpr (Or.inl ⟨rfl, h2⟩)⟩
    · exact ⟨⟨i + 1, by rw [hk]; omega⟩, (hbag _ _).mpr (Or.inr ⟨i, hi, rfl, h1⟩),
        (hbag _ _).mpr (Or.inr ⟨i, hi, rfl, h2⟩)⟩
  · intro v hv
    by_cases hvr : v ∈ r
    · exact induce_connected_of_root ((hbag _ v).mpr (Or.inl ⟨rfl, hvr⟩))
    · rcases hcov v hv with h | ⟨i, hi, h⟩
      · exact absurd h hvr
      · refine induce_connected_of_subsingleton (a := ⟨i + 1, by rw [hk]; omega⟩)
          ((hbag _ v).mpr (Or.inr ⟨i, hi, rfl, h⟩)) fun b hb => ?_
        rcases (hbag b v).mp hb with ⟨_, h'⟩ | ⟨j, hj, hbj, h'⟩
        · exact absurd h' hvr
        · refine Fin.ext ?_
          simp only [hbj]
          by_contra hne
          exact hvr (hconn v j hj i hi (by omega) h' h)

/-- In a star decomposition, a vertex in two leaves is in the root. -/
lemma mem_root_of_two_leaves {G : Graph} (hD : (starTD r ls).IsTreeDecomposition G) {v : ℕ}
    (hv : v < G.n) {i j : ℕ} (hi : i < ls.length) (hj : j < ls.length) (hij : i ≠ j)
    (hvi : v ∈ ls.getD i []) (hvj : v ∈ ls.getD j []) : v ∈ r := by
  have hk := (k_eq (r := r) (ls := ls))
  have hconn := hD.2.2.2.2.2.2.2 v hv
  let a : Fin (starTD r ls).k := ⟨i + 1, by rw [hk]; omega⟩
  let b : Fin (starTD r ls).k := ⟨j + 1, by rw [hk]; omega⟩
  have ha : v ∈ (starTD r ls).bag a := by
    simp only [a, bag_succ, List.mem_toFinset]; exact hvi
  have hb : v ∈ (starTD r ls).bag b := by
    simp only [b, bag_succ, List.mem_toFinset]; exact hvj
  obtain ⟨p⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  have hne : (⟨a, ha⟩ : {t : Fin (starTD r ls).k | v ∈ (starTD r ls).bag t}) ≠ ⟨b, hb⟩ := by
    intro h
    have h2 := congrArg (fun x => x.1.1) h
    simp only [a, b] at h2
    omega
  have hadj := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)
  set c := p.snd
  simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at hadj
  rcases adj_iff.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
  · simp only [a] at h1; omega
  · have hc := c.2
    simp only [Set.mem_ofPred_eq] at hc
    rw [show c.1 = root r ls from Fin.ext h1] at hc
    simpa [root, bag_zero] using hc

lemma mem_bag_iff (t : Fin (starTD r ls).k) (v : ℕ) : v ∈ (starTD r ls).bag t ↔
    (t.1 = 0 ∧ v ∈ r) ∨ ∃ i < ls.length, t.1 = i + 1 ∧ v ∈ ls.getD i [] := by
  rcases node_cases t with h | ⟨i, hi, h⟩
  · rw [h, bag_zero, List.mem_toFinset]
    constructor
    · exact fun hv => Or.inl ⟨rfl, hv⟩
    · rintro (⟨_, hv⟩ | ⟨j, _, hj, _⟩)
      · exact hv
      · omega
  · rw [h, bag_succ, List.mem_toFinset]
    constructor
    · exact fun hv => Or.inr ⟨i, hi, rfl, hv⟩
    · rintro (⟨h0, _⟩ | ⟨j, _, hj, hv⟩)
      · omega
      · obtain rfl : i = j := by omega
        exact hv

/-- The leaf node `i + 1`. -/
def leaf (r : List ℕ) (ls : List (List ℕ)) (i : ℕ) (hi : i < ls.length) : Fin (starTD r ls).k :=
  ⟨i + 1, by rw [k_eq]; omega⟩

lemma sub_root {G : Graph} (hD : (starTD r ls).IsTreeDecomposition G) {v : ℕ} (hv : v ∈ r) :
    v < G.n :=
  hD.2.2.2.2.1 (root r ls) v ((mem_bag_iff _ v).mpr (Or.inl ⟨rfl, hv⟩))

lemma sub_leaf {G : Graph} (hD : (starTD r ls).IsTreeDecomposition G) {i : ℕ}
    (hi : i < ls.length) {v : ℕ} (hv : v ∈ ls.getD i []) : v < G.n :=
  hD.2.2.2.2.1 (leaf r ls i hi) v ((mem_bag_iff _ v).mpr (Or.inr ⟨i, hi, rfl, hv⟩))

lemma cov {G : Graph} (hD : (starTD r ls).IsTreeDecomposition G) {v : ℕ} (hv : v < G.n) :
    v ∈ r ∨ ∃ i < ls.length, v ∈ ls.getD i [] := by
  obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 v hv
  rcases (mem_bag_iff t v).mp ht with ⟨_, h⟩ | ⟨i, hi, _, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, hi, h⟩

lemma edge {G : Graph} (hD : (starTD r ls).IsTreeDecomposition G) {e : ℕ × ℕ}
    (he : e ∈ G.edges) :
    (e.1 ∈ r ∧ e.2 ∈ r) ∨ ∃ i < ls.length, e.1 ∈ ls.getD i [] ∧ e.2 ∈ ls.getD i [] := by
  obtain ⟨t, h1, h2⟩ := hD.2.2.2.2.2.2.1 e he
  rcases (mem_bag_iff t _).mp h1 with ⟨ht, h1⟩ | ⟨i, hi, ht, h1⟩
  · rcases (mem_bag_iff t _).mp h2 with ⟨_, h2⟩ | ⟨j, _, hj, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · omega
  · rcases (mem_bag_iff t _).mp h2 with ⟨h0, _⟩ | ⟨j, _, hj, h2⟩
    · omega
    · obtain rfl : i = j := by omega
      exact Or.inr ⟨i, hi, h1, h2⟩

/-- A leaf and the rest of the graph form a separation: `(V(G) \ (bag(x) \ bag(t)), bag(x))`. -/
lemma leaf_separation {G : Graph} (hD : (starTD r ls).IsTreeDecomposition G) {i : ℕ}
    (hi : i < ls.length) :
    G.IsSeparation (Finset.range G.n \ ((ls.getD i []).toFinset \ r.toFinset))
      (ls.getD i []).toFinset := by
  refine ⟨?_, fun a ha b hb hab => ?_⟩
  · ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact sub_leaf hD hi hx
    · intro hx; tauto
  · simp only [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset, not_and, not_not] at ha hb
    obtain ⟨⟨han, _⟩, haB⟩ := ha
    obtain ⟨hbB, hbA⟩ := hb
    have hbr : b ∉ r := fun h => by
      have := hbA (sub_leaf hD hi hbB); tauto
    obtain ⟨_, e, he, hj⟩ := hab
    rcases edge hD he with ⟨h1, h2⟩ | ⟨j, hj', h1, h2⟩
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbr h2
      · exact hbr h1
    · have hab' : a ∈ ls.getD j [] ∧ b ∈ ls.getD j [] := by
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1, h2⟩
        · exact ⟨h2, h1⟩
      by_cases hij : i = j
      · subst hij; exact haB hab'.1
      · exact hbr (mem_root_of_two_leaves hD (sub_leaf hD hi hbB) hi hj' hij hbB hab'.2)

end starTD

/-! ## The refinement (Lemma 15.19) -/

/-- `(r', ls')` is the refinement of the star decomposition `(r, ls)` with `(A, B)`: the root
bag `(bag(t) \ A) ∪ (A ∩ B)`, the leaf bags `bag(x) ∩ B`, and the new leaf bag `A` (Korhonen,
the definition before Lemma 15.19). -/
def IsStarRefinement (r : List ℕ) (ls : List (List ℕ)) (A B : Finset ℕ) (r' : List ℕ)
    (ls' : List (List ℕ)) : Prop :=
  r'.toFinset = (r.toFinset \ A) ∪ (A ∩ B) ∧ ls'.length = ls.length + 1 ∧
    (∀ i < ls.length, (ls'.getD i []).toFinset = (ls.getD i []).toFinset ∩ B) ∧
    (ls'.getD ls.length []).toFinset = A

lemma Graph.IsSeparation.mem_both_of_edge {G : Graph} {A B : Finset ℕ} (hAB : G.IsSeparation A B)
    {e : ℕ × ℕ} (he : e ∈ G.edges) (hG : G.IsValid) :
    (e.1 ∈ A ∧ e.2 ∈ A) ∨ (e.1 ∈ B ∧ e.2 ∈ B) := by
  have hmem : ∀ x < G.n, x ∈ A ∨ x ∈ B := fun x hx => by
    rw [← Finset.mem_union, hAB.1]; exact Finset.mem_range.mpr hx
  obtain ⟨h1, h2⟩ := hG e he
  by_cases heq : e.1 = e.2
  · rw [← heq]
    rcases hmem _ h1 with h | h
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨h, h⟩
  have hadj : G.adj.Adj e.1 e.2 := ⟨heq, e, he, Or.inl ⟨rfl, rfl⟩⟩
  by_contra hno
  rcases hmem _ h1 with ha | ha <;> rcases hmem _ h2 with hb | hb
  · exact hno (Or.inl ⟨ha, hb⟩)
  · by_cases haB : e.1 ∈ B
    · exact hno (Or.inr ⟨haB, hb⟩)
    · by_cases hbA : e.2 ∈ A
      · exact hno (Or.inl ⟨ha, hbA⟩)
      · exact hAB.2 _ (Finset.mem_sdiff.mpr ⟨ha, haB⟩) _ (Finset.mem_sdiff.mpr ⟨hb, hbA⟩) hadj
  · by_cases hbB : e.2 ∈ B
    · exact hno (Or.inr ⟨ha, hbB⟩)
    · by_cases haA : e.1 ∈ A
      · exact hno (Or.inl ⟨haA, hb⟩)
      · exact hAB.2 _ (Finset.mem_sdiff.mpr ⟨hb, hbB⟩) _ (Finset.mem_sdiff.mpr ⟨ha, haA⟩)
          (G.adj.adj_symm hadj)
  · exact hno (Or.inr ⟨ha, hb⟩)

/-- **Korhonen, Lemma 15.19 (`lem:refinresultingdecomp2`).** The refinement of a star
decomposition with a separation `(A, B)` is a star decomposition. -/
theorem starTD.refine_isTreeDecomposition {G : Graph} (hG : G.IsValid) (hn : 0 < G.n)
    {r : List ℕ} {ls : List (List ℕ)} (hD : (starTD r ls).IsTreeDecomposition G)
    {A B : Finset ℕ} (hAB : G.IsSeparation A B) {r' : List ℕ} {ls' : List (List ℕ)}
    (hR : IsStarRefinement r ls A B r' ls') : (starTD r' ls').IsTreeDecomposition G := by
  obtain ⟨hr', hl', hls', hla⟩ := hR
  have hAn : ∀ x ∈ A, x < G.n := fun x hx => Finset.mem_range.mp
    (hAB.1 ▸ Finset.mem_union_left B hx)
  have hmem : ∀ x < G.n, x ∈ A ∨ x ∈ B := fun x hx => by
    rw [← Finset.mem_union, hAB.1]; exact Finset.mem_range.mpr hx
  have hr'm : ∀ x, x ∈ r' ↔ (x ∈ r ∧ x ∉ A) ∨ (x ∈ A ∧ x ∈ B) := fun x => by
    rw [← List.mem_toFinset, hr']; simp
  have hlm : ∀ i < ls.length, ∀ x, x ∈ ls'.getD i [] ↔ x ∈ ls.getD i [] ∧ x ∈ B := fun i hi x => by
    rw [← List.mem_toFinset, hls' i hi]; simp
  have hlam : ∀ x, x ∈ ls'.getD ls.length [] ↔ x ∈ A := fun x => by
    rw [← List.mem_toFinset, hla]
  have hinr' : ∀ x ∈ r, x ∈ B → x ∈ r' := fun x hx hxB => by
    rw [hr'm]; by_cases hxA : x ∈ A
    · exact Or.inr ⟨hxA, hxB⟩
    · exact Or.inl ⟨hx, hxA⟩
  refine starTD.isTreeDecomposition hn ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rcases (hr'm v).mp hv with ⟨h, _⟩ | ⟨h, _⟩
    · exact starTD.sub_root hD h
    · exact hAn v h
  · intro i hi v hv
    rw [hl'] at hi
    by_cases hiL : i < ls.length
    · exact starTD.sub_leaf hD hiL ((hlm i hiL v).mp hv).1
    · obtain rfl : i = ls.length := by omega
      exact hAn v ((hlam v).mp hv)
  · intro v hv
    by_cases hvA : v ∈ A
    · exact Or.inr ⟨ls.length, by omega, (hlam v).mpr hvA⟩
    · have hvB : v ∈ B := (hmem v hv).resolve_left hvA
      rcases starTD.cov hD hv with h | ⟨i, hi, h⟩
      · exact Or.inl (hinr' v h hvB)
      · exact Or.inr ⟨i, by omega, (hlm i hi v).mpr ⟨h, hvB⟩⟩
  · intro e he
    rcases hAB.mem_both_of_edge he hG with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨ls.length, by omega, (hlam _).mpr h1, (hlam _).mpr h2⟩
    · rcases starTD.edge hD he with ⟨g1, g2⟩ | ⟨i, hi, g1, g2⟩
      · exact Or.inl ⟨hinr' _ g1 h1, hinr' _ g2 h2⟩
      · exact Or.inr ⟨i, by omega, (hlm i hi _).mpr ⟨g1, h1⟩, (hlm i hi _).mpr ⟨g2, h2⟩⟩
  · intro v i hi j hj hij hvi hvj
    rw [hl'] at hi hj
    by_cases hiL : i < ls.length
    · by_cases hjL : j < ls.length
      · obtain ⟨hvi', hvB⟩ := (hlm i hiL v).mp hvi
        have hvj' := ((hlm j hjL v).mp hvj).1
        exact hinr' v (starTD.mem_root_of_two_leaves hD (starTD.sub_leaf hD hiL hvi') hiL hjL
          hij hvi' hvj') hvB
      · obtain rfl : j = ls.length := by omega
        exact (hr'm v).mpr (Or.inr ⟨(hlam v).mp hvj, ((hlm i hiL v).mp hvi).2⟩)
    · obtain rfl : i = ls.length := by omega
      have hjL : j < ls.length := by omega
      exact (hr'm v).mpr (Or.inr ⟨(hlam v).mp hvi, ((hlm j hjL v).mp hvj).2⟩)

/-! ## `A`-linked witnesses and Lemma 15.20 -/

/-- A witness `(A, B, t, t)` is *`A`-linked* when `flow(A ∩ B, A ∩ bag(t)) = |A ∩ B|`
(Korhonen, before Lemma 15.18). Here `X = bag(t)`, and the flow is stated by separations: every
separation `(X', Y')` with `A ∩ bag(t) ⊆ X'` and `A ∩ B ⊆ Y'` has order at least `|A ∩ B|`. -/
def IsALinked (G : Graph) (X A B : Finset ℕ) : Prop :=
  ∀ X' Y', G.IsSeparation X' Y' → A ∩ X ⊆ X' → A ∩ B ⊆ Y' → (A ∩ B).card ≤ (X' ∩ Y').card

/-- **Korhonen, Lemma 15.20 (`lem:refinresultingdecomp`), first part.** The refinement with a
witness makes the root bag smaller. -/
theorem starTD.refine_card_lt {r : List ℕ} {ls : List (List ℕ)} {A B : Finset ℕ} {r' : List ℕ}
    {ls' : List (List ℕ)} (hR : IsStarRefinement r ls A B r' ls')
    (hw : (A ∩ B).card < (r.toFinset ∩ A).card) : r'.toFinset.card < r.toFinset.card := by
  rw [hR.1]
  have h1 := Finset.card_union_le (r.toFinset \ A) (A ∩ B)
  have h2 := Finset.card_sdiff_add_card_inter r.toFinset A
  omega

/-- **Korhonen, Lemma 15.20 (`lem:refinresultingdecomp`), second part.** The refinement of a
star decomposition of adhesion `< k` with an `A`-linked witness of order `< k` has adhesion
`< k`. -/
theorem starTD.refine_adh_lt {G : Graph} {k : ℕ} {r : List ℕ} {ls : List (List ℕ)}
    (hD : (starTD r ls).IsTreeDecomposition G) {A B : Finset ℕ} (hAB : G.IsSeparation A B)
    (hlink : IsALinked G r.toFinset A B) (hk : (A ∩ B).card < k)
    (hadh : ∀ i < ls.length, (r.toFinset ∩ (ls.getD i []).toFinset).card < k)
    {r' : List ℕ} {ls' : List (List ℕ)} (hR : IsStarRefinement r ls A B r' ls') :
    ∀ i < ls'.length, (r'.toFinset ∩ (ls'.getD i []).toFinset).card < k := by
  obtain ⟨hr', hl', hls', hla⟩ := hR
  have hAn : ∀ x ∈ A, x < G.n := fun x hx => Finset.mem_range.mp
    (hAB.1 ▸ Finset.mem_union_left B hx)
  intro i hi
  rw [hl'] at hi
  by_cases hiL : i < ls.length
  · set R := r.toFinset
    set Bx := (ls.getD i []).toFinset
    set Ax := Finset.range G.n \ (Bx \ R)
    have hx : G.IsSeparation Ax Bx := starTD.leaf_separation hD hiL
    obtain ⟨hsep1, _, hsub⟩ := hAB.submod hx
    have hlin := hlink _ _ hsep1 (fun x hx' => by
      obtain ⟨hxA, hxR⟩ := Finset.mem_inter.mp hx'
      refine Finset.mem_inter.mpr ⟨hxA, ?_⟩
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_sdiff, not_and, not_not]
      exact ⟨hAn x hxA, fun _ => hxR⟩) (fun x hx' =>
        Finset.mem_union_left _ (Finset.mem_inter.mp hx').2)
    have hAxBx : Ax ∩ Bx = R ∩ Bx := by
      ext x
      simp only [Ax, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_range, not_and, not_not]
      constructor
      · rintro ⟨⟨_, h⟩, hb⟩; exact ⟨h hb, hb⟩
      · rintro ⟨hr, hb⟩
        exact ⟨⟨starTD.sub_leaf hD hiL (List.mem_toFinset.mp hb), fun _ => hr⟩, hb⟩
    have hsubset : r'.toFinset ∩ (ls'.getD i []).toFinset ⊆ (A ∪ Ax) ∩ (B ∩ Bx) := by
      rw [hr', hls' i hiL]
      intro x hx'
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hx'
      obtain ⟨hx1, hxBx, hxB⟩ := hx'
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_inter.mpr ⟨hxB, hxBx⟩⟩
      rcases hx1 with ⟨hxR, hxA⟩ | ⟨hxA, _⟩
      · refine Finset.mem_union_right _ ?_
        simp only [Ax, Finset.mem_sdiff, Finset.mem_range, not_and, not_not]
        exact ⟨starTD.sub_leaf hD hiL (List.mem_toFinset.mp hxBx), fun _ => hxR⟩
      · exact Finset.mem_union_left _ hxA
    have h1 := Finset.card_le_card hsubset
    have h2 : (R ∩ Bx).card < k := hadh i hiL
    rw [hAxBx] at hsub
    omega
  · obtain rfl : i = ls.length := by omega
    rw [hla, hr']
    have : ((r.toFinset \ A) ∪ (A ∩ B)) ∩ A = A ∩ B := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [this]
    exact hk

end MinorDecomp
