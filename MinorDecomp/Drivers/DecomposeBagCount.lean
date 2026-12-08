module

public import MinorDecomp.TreeDecomp.BagOwnershipCorrect
import MinorDecomp.Drivers.Contracts
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Counting bag entries

The proof of Theorem 2.1 counts vertices and edges in each occurrence
subtree. Root the decomposition tree. Each vertex contributes one highest
bag, and each other occurrence contributes one parent adhesion.
-/

public section

namespace MinorDecomp

open scoped BigOperators

/-- The bag-entry identity in the proof of Theorem 2.1 (Section 5). Each
vertex has one highest occurrence. The remaining occurrences are counted
at the edges of its occurrence subtree. -/
theorem decompose_bag_card_sum {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) (r : Fin D.k) :
    (∑ t : Fin D.k, (D.bag t).card) =
      G.n + (D.treeEdges.map fun e => (D.bag e.1 ∩ D.bag e.2).card).sum := by
  classical
  let dist : List ℕ := (List.range D.k).map fun t =>
    if ht : t < D.k then D.tree.dist r ⟨t, ht⟩ else 0
  have hdist (t : Fin D.k) : dist.getD t.val 0 = D.tree.dist r t := by
    rw [List.getD_eq_getElem _ _ (by simp [dist])]
    simp [dist, t.isLt]
  let par := computeParents D.treeEdges dist (List.replicate D.k r.val)
  have hpar : IsParentArray D r par :=
    computeParents_isParent hD.1 hD.2.2.1 r hdist (List.length_replicate (n := D.k) (a := r.val))
  let owner (v : ℕ) := if hv : v < G.n then highestBag hD r v hv else r
  let owned (t : Fin D.k) := (Finset.range G.n).filter fun v => owner v = t
  let incoming (t : Fin D.k) := if t = r then ∅ else D.bag t ∩ D.bag (par.getD t.val 0)
  have howner (v : ℕ) (hv : v < G.n) : owner v = highestBag hD r v hv := by simp [owner, hv]
  have hr (v : ℕ) (hv : v < G.n) (hm : v ∈ D.bag r) : owner v = r := by
    rw [howner v hv, eq_comm, highestBag_eq_iff hD r hv]
    exact ⟨hm, fun _ _ => by simp⟩
  have hmem (t : Fin D.k) (v : ℕ) :
      v ∈ incoming t ↔ v ∈ D.bag t ∧ owner v ≠ t := by
    by_cases ht : t = r
    · subst t
      simp only [incoming, ↓reduceIte, Finset.notMem_empty, false_iff, not_and]
      intro hv
      exact not_not_intro (hr v (hD.2.2.2.2.1 r v hv) hv)
    · obtain ⟨hp, ha, hd⟩ := hpar.2 t ht
      simp only [incoming, ht, ↓reduceIte]
      rw [mem_parent_adhesion_iff hD r ha hd]
      exact ⟨fun ⟨hv, hm, hn⟩ => ⟨hm, by rwa [howner v hv]⟩,
        fun ⟨hm, hn⟩ => ⟨hD.2.2.2.2.1 t v hm, hm, by rwa [← howner]⟩⟩
  have hpart (t : Fin D.k) : owned t ∪ incoming t = D.bag t := by
    ext v
    rw [Finset.mem_union, hmem, Finset.mem_filter]
    constructor
    · rintro (⟨hv, ho⟩ | h)
      · have hv' := Finset.mem_range.mp hv
        rw [howner v hv'] at ho
        exact ho ▸ highestBag_mem hD r hv'
      · exact h.1
    · intro hm
      by_cases ho : owner v = t
      · exact Or.inl ⟨Finset.mem_range.mpr (hD.2.2.2.2.1 t v hm), ho⟩
      · exact Or.inr ⟨hm, ho⟩
  have hdisjoint (t : Fin D.k) : Disjoint (owned t) (incoming t) := by
    rw [Finset.disjoint_left]
    intro v ho hi
    exact ((hmem t v).mp hi).2 (Finset.mem_filter.mp ho).2
  have howned : (∑ t : Fin D.k, (owned t).card) = G.n := by
    have hpair : ((Finset.univ : Finset (Fin D.k)) : Set (Fin D.k)).PairwiseDisjoint owned := by
      intro a _ b _ hn
      change Disjoint (owned a) (owned b)
      rw [Finset.disjoint_left]
      intro v ha hb
      exact hn ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    have hu : Finset.univ.biUnion owned = Finset.range G.n := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, owned, Finset.mem_filter]
      exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨owner v, hv, rfl⟩⟩
    rw [← Finset.card_biUnion hpair, hu, Finset.card_range]
  have hincoming : (∑ t : Fin D.k, (incoming t).card) =
      (D.treeEdges.map fun e => (D.bag e.1 ∩ D.bag e.2).card).sum := by
    rw [← treeEdges_bijection hD.1 hD.2.1 hD.2.2.1 r hpar
      (fun a b => (D.bag a ∩ D.bag b).card) (fun a b => by rw [Finset.inter_comm])]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = r <;> simp [incoming, ht]
  calc
    _ = ∑ t : Fin D.k, ((owned t).card + (incoming t).card) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.card_union_of_disjoint (hdisjoint t), hpart t]
    _ = _ := by rw [Finset.sum_add_distrib, howned, hincoming]

/-- With bounded adhesion, the count in Theorem 2.1 is linear in the
number of vertices and bags. -/
theorem decompose_bag_card_le {G : Graph} {D : TreeDecomp} {a : ℕ}
    (hD : D.IsTreeDecomposition G) (r : Fin D.k) (ha : D.AdhesionAtMost a) :
    (∑ t : Fin D.k, (D.bag t).card) ≤ G.n + a * D.treeEdges.length := by
  have he e (hm : e ∈ D.treeEdges) : (D.bag e.1 ∩ D.bag e.2).card ≤ a := by
    obtain ⟨h1, h2, hn⟩ := hD.1 e hm
    have hadj : D.tree.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ :=
      ⟨fun h => hn (congrArg Fin.val h), e, hm, Or.inl ⟨rfl, rfl⟩⟩
    exact ha _ _ hadj
  rw [decompose_bag_card_sum hD r]
  apply Nat.add_le_add_left
  have hs (es : List (ℕ × ℕ)) (h : ∀ e ∈ es, (D.bag e.1 ∩ D.bag e.2).card ≤ a) :
      (es.map fun e => (D.bag e.1 ∩ D.bag e.2).card).sum ≤ a * es.length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      have h1 := h e List.mem_cons_self
      have h2 := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      wr_omega
  exact hs _ he

end MinorDecomp
