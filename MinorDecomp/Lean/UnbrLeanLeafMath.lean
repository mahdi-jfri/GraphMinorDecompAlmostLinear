module

public import MinorDecomp.Lean.UnbrLeanMergeTD
public import MinorDecomp.Lean.UnbrLeanEnumMath
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The graph of a leaf (Main Lemma 4.9)

In the proof of Main Lemma 4.9, Korhonen builds for each leaf `xᵢ` of the
big-star-`k`-lean decomposition the graph `Gᵢ = G ◁ (bag(xᵢ), (V(G) \ bag(xᵢ)) ∪ adh(xᵢ t))`:
the graph `G[bag(xᵢ)]` with a clique on the adhesion `bag(xᵢ) ∩ bag(t)`. We build it on the
positions `0, …, c - 1` of the list `Y` of the leaf. The pair of positions `a < b` is an edge
when both ends are in the root bag `R`, or when they are adjacent in `G`. Adjacency is read from
the adjacency list of an end that is not in `R` (`mlTest`). Such an end lies in no other bag, so
all its neighbours are in the leaf, and its list has at most `c` entries (`ml_nbr_length_le`).
This keeps the work per leaf at `O(c³)` with `c < s`.

The graph is simple (`mlLeafGraph_isSimple`), it is the clique-cut graph that Lemma 15.8 needs
(`mlLeafGraph_isCliqueCut`), and it is `(s, k)`-unbreakable since it has fewer than `s` vertices
(`isUnbreakable_of_lt`).
-/

@[expose] public section

namespace MinorDecomp

open Finset

/-- The test of the pair of positions `(a, b)` of the leaf list `Y`: both ends are in `R`, or the
other end is in the adjacency list of an end that is not in `R`. -/
def mlTest (N : ℕ → List ℕ) (Y : List ℕ) (R : Finset ℕ) (a b : ℕ) : Bool :=
  if Y.getD a 0 ∈ R then
    (if Y.getD b 0 ∈ R then true else decide (Y.getD a 0 ∈ N (Y.getD b 0)))
  else decide (Y.getD b 0 ∈ N (Y.getD a 0))

/-- The edges `(a, b)` with `a < b < i` of row `a`. -/
def mlRowE (N : ℕ → List ℕ) (Y : List ℕ) (R : Finset ℕ) (a i : ℕ) : List (ℕ × ℕ) :=
  ((List.range i).filter fun b => decide (a < b) && mlTest N Y R a b).map fun b => (a, b)

/-- The edges of the rows `a' < a`, each up to `c`. -/
def mlEdgesTo (N : ℕ → List ℕ) (Y : List ℕ) (R : Finset ℕ) (c a : ℕ) : List (ℕ × ℕ) :=
  (List.range a).flatMap fun a' => mlRowE N Y R a' c

/-- The graph of the leaf list `Y`, on the positions of `Y`. -/
def mlLeafGraph (N : ℕ → List ℕ) (Y : List ℕ) (R : Finset ℕ) : Graph :=
  ⟨Y.length, mlEdgesTo N Y R Y.length Y.length⟩

variable {N : ℕ → List ℕ} {Y : List ℕ} {R : Finset ℕ}

lemma mlRowE_succ (N : ℕ → List ℕ) (Y : List ℕ) (R : Finset ℕ) (a i : ℕ) :
    mlRowE N Y R a (i + 1) =
      mlRowE N Y R a i ++ if a < i ∧ mlTest N Y R a i = true then [(a, i)] else [] := by
  unfold mlRowE
  rw [List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : a < i ∧ mlTest N Y R a i = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; simp [h.1, h.2]
  · rw [ite_eq_right h]
    simp only [List.filter_cons, List.filter_nil, Bool.and_eq_true, decide_eq_true_eq]
    rw [ite_eq_right h]; rfl

lemma mlEdgesTo_succ (N : ℕ → List ℕ) (Y : List ℕ) (R : Finset ℕ) (c a : ℕ) :
    mlEdgesTo N Y R c (a + 1) = mlEdgesTo N Y R c a ++ mlRowE N Y R a c := by
  simp [mlEdgesTo, List.range_succ, List.flatMap_append]

lemma length_mlRowE_le (N : ℕ → List ℕ) (Y : List ℕ) (R : Finset ℕ) (a i : ℕ) :
    (mlRowE N Y R a i).length ≤ i := by
  unfold mlRowE
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma length_mlEdgesTo_le (N : ℕ → List ℕ) (Y : List ℕ) (R : Finset ℕ) (c a : ℕ) :
    (mlEdgesTo N Y R c a).length ≤ a * c := by
  induction a with
  | zero => simp [mlEdgesTo]
  | succ a ih =>
    rw [mlEdgesTo_succ, List.length_append, Nat.succ_mul]
    have := length_mlRowE_le N Y R a c
    omega

lemma mem_mlRowE {a i : ℕ} {e : ℕ × ℕ} :
    e ∈ mlRowE N Y R a i ↔ e.1 = a ∧ a < e.2 ∧ e.2 < i ∧ mlTest N Y R a e.2 = true := by
  unfold mlRowE
  simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b, ⟨hb, hab, ht⟩, rfl⟩
    exact ⟨rfl, hab, hb, ht⟩
  · rintro ⟨h1, hab, hb, ht⟩
    exact ⟨e.2, ⟨hb, hab, ht⟩, by rw [← h1]⟩

lemma mem_mlEdgesTo {c a : ℕ} {e : ℕ × ℕ} :
    e ∈ mlEdgesTo N Y R c a ↔ e.1 < a ∧ e.1 < e.2 ∧ e.2 < c ∧ mlTest N Y R e.1 e.2 = true := by
  unfold mlEdgesTo
  simp only [List.mem_flatMap, List.mem_range, mem_mlRowE]
  constructor
  · rintro ⟨a', ha', h1, hab, hb, ht⟩
    subst h1
    exact ⟨ha', hab, hb, ht⟩
  · rintro ⟨h1, hab, hb, ht⟩
    exact ⟨e.1, h1, rfl, hab, hb, ht⟩

/-- The graph of a leaf is simple: its edges are pairs `a < b` of positions, each once. -/
theorem mlLeafGraph_isSimple : (mlLeafGraph N Y R).IsSimple := by
  refine ⟨fun e he => ?_, fun e he => ?_, ?_⟩
  · have := mem_mlEdgesTo.mp he
    exact ⟨by simp only [mlLeafGraph]; omega, this.2.2.1⟩
  · have := mem_mlEdgesTo.mp he
    omega
  · have hinj : ∀ e₁ ∈ (mlLeafGraph N Y R).edges, ∀ e₂ ∈ (mlLeafGraph N Y R).edges,
        s(e₁.1, e₁.2) = s(e₂.1, e₂.2) → e₁ = e₂ := by
      intro e₁ h₁ e₂ h₂ h
      have h₁' := mem_mlEdgesTo.mp h₁
      have h₂' := mem_mlEdgesTo.mp h₂
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · omega
    refine List.Nodup.map_on hinj ?_
    simp only [mlLeafGraph, mlEdgesTo]
    refine List.nodup_flatMap.mpr ⟨fun a _ => ?_, ?_⟩
    · exact ((List.nodup_range).filter _).map (fun b₁ b₂ h => by simpa using h)
    · refine (List.nodup_range).pairwise_of_forall_ne fun a₁ _ a₂ _ hne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro e h₁ h₂
      exact hne ((mem_mlRowE.mp h₁).1.symm.trans (mem_mlRowE.mp h₂).1)

/-- Two positions are adjacent in the graph of the leaf when they differ and the smaller passes
the test with the larger. -/
lemma mlLeafGraph_adj {u v : ℕ} :
    (mlLeafGraph N Y R).adj.Adj u v ↔ u ≠ v ∧ u < Y.length ∧ v < Y.length ∧
      (if u < v then mlTest N Y R u v = true else mlTest N Y R v u = true) := by
  show (u ≠ v ∧ ∃ e ∈ mlEdgesTo N Y R Y.length Y.length, Joins e u v) ↔ _
  constructor
  · rintro ⟨hne, e, he, hj⟩
    have he' := mem_mlEdgesTo.mp he
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      exact ⟨hne, by omega, he'.2.2.1, by
        rw [ite_eq_left_of_eq_true _ _ (eq_true he'.2.1)]; exact he'.2.2.2⟩
    · subst h1 h2
      exact ⟨hne, he'.2.2.1, by omega, by
        rw [ite_eq_right (show ¬ e.2 < e.1 by omega)]; exact he'.2.2.2⟩
  · rintro ⟨hne, hu, hv, ht⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at ht
      exact ⟨(u, v), mem_mlEdgesTo.mpr ⟨hu, hlt, hv, ht⟩, Or.inl ⟨rfl, rfl⟩⟩
    · rw [ite_eq_right (show ¬ u < v by omega)] at ht
      exact ⟨(v, u), mem_mlEdgesTo.mpr ⟨hv, hgt, hu, ht⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- The test reads adjacency in `G`, or both ends in `R`. -/
lemma mlTest_iff {G : Graph} (hN : G.IsAdjList N) {a b : ℕ} (ha : Y.getD a 0 < G.n)
    (hb : Y.getD b 0 < G.n) :
    mlTest N Y R a b = true ↔ (Y.getD a 0 ∈ R ∧ Y.getD b 0 ∈ R) ∨ G.adj.Adj (Y.getD a 0)
      (Y.getD b 0) := by
  unfold mlTest
  by_cases hA : Y.getD a 0 ∈ R
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hA)]
    by_cases hB : Y.getD b 0 ∈ R
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hB)]
      exact ⟨fun _ => Or.inl ⟨hA, hB⟩, fun _ => rfl⟩
    · rw [ite_eq_right hB, decide_eq_true_iff, (hN _ hb).2]
      exact ⟨fun h => Or.inr h.symm, fun h => h.elim (fun h' => absurd h'.2 hB) fun h' => h'.symm⟩
  · rw [ite_eq_right hA, decide_eq_true_iff, (hN _ ha).2]
    exact ⟨Or.inr, fun h => h.elim (fun h' => absurd h'.1 hA) id⟩

/-- **The graph of the leaf is the clique-cut graph** `G ◁ (Y, (V(G) \ Y) ∪ (Y ∩ R))` of Lemma
15.8, with the vertex map `u ↦ Y[u]`. -/
theorem mlLeafGraph_isCliqueCut {G : Graph} (hN : G.IsAdjList N) (hY : Y.Nodup)
    (hYn : ∀ v ∈ Y, v < G.n) :
    G.IsCliqueCutGraph Y.toFinset ((Finset.range G.n \ Y.toFinset) ∪ (Y.toFinset ∩ R))
      (mlLeafGraph N Y R) (fun u => Y.getD u 0) := by
  have hget : ∀ u < Y.length, Y.getD u 0 ∈ Y := fun u hu => by
    rw [List.getD_eq_getElem _ _ hu]; exact List.getElem_mem hu
  have hAB : ∀ u < Y.length, (Y.getD u 0 ∈ Y.toFinset ∩
      ((Finset.range G.n \ Y.toFinset) ∪ (Y.toFinset ∩ R)) ↔ Y.getD u 0 ∈ R) := by
    intro u hu
    have h1 := List.mem_toFinset.mpr (hget u hu)
    constructor
    · intro h
      rcases Finset.mem_union.mp (Finset.mem_inter.mp h).2 with h2 | h2
      · exact absurd h1 (Finset.mem_sdiff.mp h2).2
      · exact (Finset.mem_inter.mp h2).2
    · intro h
      exact Finset.mem_inter.mpr ⟨h1, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1, h⟩)⟩
  refine ⟨mlLeafGraph_isSimple.1, fun u hu => List.mem_toFinset.mpr (hget u hu), ?_, ?_, ?_⟩
  · intro u hu v hv h
    simp only [mlLeafGraph] at hu hv
    simp only at h
    rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv] at h
    exact (hY.getElem_inj_iff).mp h
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
    exact ⟨u, hu, by simp only; rw [List.getD_eq_getElem _ _ hu]⟩
  · intro u hu v hv
    simp only [mlLeafGraph] at hu hv
    rw [mlLeafGraph_adj, hAB u hu, hAB v hv]
    have hun := hYn _ (hget u hu)
    have hvn := hYn _ (hget v hv)
    constructor
    · rintro ⟨hne, -, -, ht⟩
      refine ⟨hne, ?_⟩
      split_ifs at ht with h
      · rcases (mlTest_iff hN hun hvn).mp ht with h1 | h1
        · exact Or.inr h1
        · exact Or.inl h1
      · rcases (mlTest_iff hN hvn hun).mp ht with h1 | h1
        · exact Or.inr ⟨h1.2, h1.1⟩
        · exact Or.inl h1.symm
    · rintro ⟨hne, h⟩
      refine ⟨hne, hu, hv, ?_⟩
      split_ifs with hlt
      · rw [mlTest_iff hN hun hvn]
        rcases h with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rw [mlTest_iff hN hvn hun]
        rcases h with h | h
        · exact Or.inr h.symm
        · exact Or.inl ⟨h.2, h.1⟩

/-- A graph with fewer than `s` vertices is `(s, k)`-unbreakable. -/
lemma isUnbreakable_of_lt {H : Graph} {s k : ℕ} (h : H.n < s) : H.IsUnbreakable s k := by
  intro A B _ _
  left
  calc (A ∩ Finset.range H.n).card ≤ (Finset.range H.n).card :=
        Finset.card_le_card Finset.inter_subset_right
    _ = H.n := Finset.card_range _
    _ < s := h

/-- **A vertex of a leaf that is not in the root has all its neighbours in the leaf**, so its
adjacency list is at most as long as the leaf. -/
lemma ml_nbr_length_le {G : Graph} {r : List ℕ} {ls : List (List ℕ)}
    (hD : (starTD r ls).IsTreeDecomposition G) (hN : G.IsAdjList N) {i : ℕ} (hi : i < ls.length)
    {v : ℕ} (hv : v ∈ ls.getD i []) (hvr : v ∉ r) : (N v).length ≤ (ls.getD i []).length := by
  have hvn := starTD.sub_leaf hD hi hv
  have hsub : N v ⊆ ls.getD i [] := by
    intro u hu
    obtain ⟨hne, e, he, hj⟩ := ((hN v hvn).2 u).mp hu
    rcases starTD.edge hD he with ⟨h1, h2⟩ | ⟨j, hj', h1, h2⟩
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd h1 hvr
      · exact absurd h2 hvr
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hij : i = j
        · subst hij; exact h2
        · exact absurd (starTD.mem_root_of_two_leaves hD hvn hi hj' hij hv h1) hvr
      · by_cases hij : i = j
        · subst hij; exact h1
        · exact absurd (starTD.mem_root_of_two_leaves hD hvn hi hj' hij hv h2) hvr
  exact ((hN v hvn).1.subperm hsub).length_le

end MinorDecomp
