module

public import MinorDecomp.Lean.SmallAdhesionLoopInv
public import MinorDecomp.Lean.SmallAdhesionBfs
import MinorDecomp.Lean.SBDReplaceMath
import MinorDecomp.Wram.FastArithHook

/-!
# The cost bounds of Main Lemma 4.6

The program of Main Lemma 4.6 costs `O(∑ (deg(t) + 1))` for the search from the root and
`O(‖torso(t)‖ + 1)` for the turn of each node `t`. This file bounds these sums by the size of
`G`:

* `Valid.bfsWork_le`: `∑ (deg(t) + 1) ≤ 6 |E(G)|`, because there are `|E(G)|` leaves and at
  most `|E(G)|` internal nodes, whose degrees sum to at most `3 |E(G)|`
  (`SuperbranchDecomp.sum_degree_internals_le`);
* `Valid.card_active_le`: there are at most `2 |E(G)|` nodes;
* `ValidAdh.sum_saF_le`: the torso sizes of the internal nodes sum to at most
  `3 (adhsize + 1) |E(G)|` (`SuperbranchDecomp.sum_torso_size_le`);
* `IsTopOrder.sum_eq`: a sum over the places of a top-down order is a sum over the nodes.
-/

public section

open Finset

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- The active nodes of `S`, as a set of numbers. -/
def activeSet (S : SBDState) : Finset ℕ :=
  (range S.capN).filter (fun t => S.nActive.getD t 0 = 1)

lemma mem_activeSet {t : ℕ} : t ∈ S.activeSet ↔ t < S.capN ∧ S.nActive.getD t 0 = 1 := by
  simp [activeSet]

/-- A sum over the active nodes is a sum over the nodes of the decomposition. -/
lemma Valid.sum_active (hV : S.Valid G) (g : ℕ → ℕ) :
    ∑ t ∈ S.activeSet, g t = ∑ x : hV.toSBD.ι, g x.1 :=
  Finset.sum_subtype (p := fun t => t < S.capN ∧ S.nActive.getD t 0 = 1) _
    (fun _ => mem_activeSet) g

private lemma Valid.degree_eq (hV : S.Valid G) (x : hV.toSBD.ι) :
    S.nDeg.getD x.1 0 = hV.toSBD.tree.degree x :=
  (hV.nDeg_eq_degree x).trans (congrArg (@SimpleGraph.degree _ S.activeTree x)
    (Subsingleton.elim _ _))

private lemma Valid.card_internals_le (hV : S.Valid G) :
    hV.toSBD.internals.card ≤ G.edges.card := by
  have h3 : 3 * hV.toSBD.internals.card ≤ ∑ x ∈ hV.toSBD.internals, hV.toSBD.tree.degree x := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have h2 : 2 ≤ hV.toSBD.tree.degree x := (mem_filter.mp hx).2
    rcases hV.toSBD.supercubic x with h | h
    · wr_omega
    · exact h
  have := hV.toSBD.sum_degree_internals_le
  wr_omega

/-- There are at most `2 |E(G)|` nodes. -/
lemma Valid.card_active_le (hV : S.Valid G) : S.activeSet.card ≤ 2 * G.edges.card := by
  have hc : S.activeSet.card = ∑ x : hV.toSBD.ι, 1 := by
    rw [card_eq_sum_ones]; exact hV.sum_active (fun _ => 1)
  obtain ⟨hdisj, hunion⟩ := hV.toSBD.leaves_disj_internals
  rw [hc, ← hunion, sum_union hdisj]
  simp only [sum_const, smul_eq_mul, mul_one]
  have := hV.toSBD.card_leaves_eq_card_edges
  have := hV.card_internals_le
  wr_omega

/-- The work of the search from the root is at most `6 |E(G)|`. -/
lemma Valid.bfsWork_le (hV : S.Valid G) : S.bfsWork [] ≤ 6 * G.edges.card := by
  have h1 : S.bfsWork [] = ∑ t ∈ S.activeSet, (S.nDeg.getD t 0 + 1) := by
    unfold bfsWork activeSet
    congr 1
    ext t
    simp
  rw [h1, hV.sum_active]
  simp only [hV.degree_eq]
  obtain ⟨hdisj, hunion⟩ := hV.toSBD.leaves_disj_internals
  rw [← hunion, sum_union hdisj, sum_add_distrib, sum_add_distrib]
  have hl : ∑ x ∈ hV.toSBD.leaves, hV.toSBD.tree.degree x ≤ ∑ _x ∈ hV.toSBD.leaves, 1 :=
    sum_le_sum fun x hx => (mem_filter.mp hx).2
  simp only [sum_const, smul_eq_mul, mul_one] at hl ⊢
  have := hV.toSBD.card_leaves_eq_card_edges
  have := hV.card_internals_le
  have := hV.toSBD.sum_degree_internals_le
  wr_omega

private lemma ValidAdh.saF_eq (hVA : S.ValidAdh G) (x : S.ActiveNode) :
    saF S x.1 = if 2 ≤ S.activeTree.degree x then (hVA.1.toSBD.torso x).size else 0 := by
  unfold saF
  rcases (hVA.1.leaf_flag x).2 with h0 | h1
  · have h2 : 2 ≤ S.activeTree.degree x := by
      by_contra hlt
      have := (hVA.1.leaf_flag x).1.mpr (by wr_omega)
      wr_omega
    simp only [h0, h2, ↓reduceIte]
    exact hVA.nSize_eq_torso_size h2
  · have h2 := (hVA.1.leaf_flag x).1.mp h1
    have h3 : ¬ 2 ≤ S.activeTree.degree x := by wr_omega
    rw [h1]
    simp [h3]

/-- The torso sizes of the internal nodes sum to at most `3 (adhsize + 1) |E(G)|`. -/
lemma ValidAdh.sum_saF_le (hVA : S.ValidAdh G) :
    ∑ t ∈ S.activeSet, saF S t ≤ 3 * (hVA.1.toSBD.adhSize + 1) * G.edges.card := by
  rw [hVA.1.sum_active]
  have h : ∀ x : hVA.1.toSBD.ι,
      saF S x.1 = if 2 ≤ hVA.1.toSBD.tree.degree x then (hVA.1.toSBD.torso x).size else 0 :=
    fun x => hVA.saF_eq x
  simp only [h]
  rw [← sum_filter]
  exact hVA.1.toSBD.sum_torso_size_le

/-- A sum over the places of a top-down order is a sum over the active nodes. -/
lemma IsTopOrder.sum_eq {q : List ℕ} {n : ℕ} (hT : S.IsTopOrder (q.take n)) (hn : n ≤ q.length)
    (g : ℕ → ℕ) : ∑ j ∈ range n, g (q.getD j 0) = ∑ t ∈ S.activeSet, g t := by
  have himg : S.activeSet = (range n).image (fun j => q.getD j 0) := by
    ext t
    rw [mem_activeSet, mem_image, ← hT.mem_iff]
    constructor
    · intro ht
      obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem ht
      have hm' : m < n := by rw [List.length_take] at hm; wr_omega
      refine ⟨m, mem_range.mpr hm', ?_⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega), ← hmeq]; simp
    · rintro ⟨j, hj, rfl⟩
      exact getD_mem_take (mem_range.mp hj) hn
  rw [himg, sum_image]
  intro a ha b hb hab
  exact eq_of_getD_eq hT.nodup (mem_range.mp ha) (mem_range.mp hb) hn hab

/-- The length of a top-down order is the number of nodes. -/
lemma IsTopOrder.n_eq {q : List ℕ} {n : ℕ} (hT : S.IsTopOrder (q.take n)) (hn : n ≤ q.length) :
    n = S.activeSet.card := by
  have := hT.sum_eq hn (fun _ => 1)
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at this
  rw [this, card_eq_sum_ones]

/-- The cost of the turns is at most the sum of the torso sizes of the internal nodes. -/
lemma IsTopOrder.saW_le {q : List ℕ} {n : ℕ} (hT : S.IsTopOrder (q.take n)) (hn : n ≤ q.length) :
    saW S q n ≤ ∑ t ∈ S.activeSet, saF S t := by
  rw [← hT.sum_eq hn]
  unfold saW
  exact sum_le_sum_of_subset (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)

end SBDState

end MinorDecomp
