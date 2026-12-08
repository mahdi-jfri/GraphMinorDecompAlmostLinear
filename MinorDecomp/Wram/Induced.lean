module

public import MinorDecomp.Wram.Incidence
public import Mathlib.Combinatorics.SimpleGraph.Maps
import MinorDecomp.Wram.FastArithHook

/-!
# Induced subgraphs and the Grow subgraph

This file implements and verifies two linear-time subgraph extraction procedures on the word RAM,
reading `G.encode` directly:

1. **`inducedSubgraph`**: given a valid graph `G` and a vertex mark array `MU` defining a subset
   `U = {v < G.n | MU[v] ≠ 0}`, builds the induced subgraph `G[U]` renumbered on `0, …, |U| - 1`
   in increasing order of original vertex, together with the back-maps `origV` (new vertex to
   original vertex) and `origE` (new edge to original edge). We prove the graph isomorphism
   `inducedGraph_iso` between `(inducedGraph G MU).adj` on `0, …, |U| - 1` and
   `G.adj.induce {v | v < G.n ∧ MU.getD v 0 ≠ 0}`.
2. **`growSubgraph`**: the variant used by `Grow(U, X)` (Section 2): given mark arrays `MU` and
   `MX` for `U` and `X`, builds the subgraph on `U ∪ X` renumbered on `0, …, |U ∪ X| - 1` with all
   original edges inside `U ∪ X` that have at least one end in `U` (which is all original edges
   incident with `U` whenever `N_G(U) ⊆ X`), together with `origV` and `origE`.

Both procedures allocate `2 + 2 * G.n + 3 * G.m` cells from the tank at `h`, write the output
graph as `G'.encode` at `h`, `origV` at `h + 2 + 2 * G.m`, and `origE` at `h + 2 + 2 * G.m + G.n`,
and run in `O(G.n + G.m + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Wram

/-! ### Generic vertex renumbering and subgraph definitions -/

/-- The original vertices `< n` satisfying `P`, in strictly increasing order. -/
def subOrigV (n : ℕ) (P : ℕ → Bool) : List ℕ :=
  (List.range n).filter P

/-- The new vertex number of `v`: the count of vertices `< v` satisfying `P`. -/
def subNewId (P : ℕ → Bool) (v : ℕ) : ℕ :=
  ((List.range v).filter P).length

/-- The original edge numbers `< G.m` whose edge satisfies `Q`, in input order. -/
def subOrigE (G : Graph) (Q : ℕ × ℕ → Bool) : List ℕ :=
  (List.range G.m).filter fun j => Q (G.edges.getD j (0, 0))

/-- The renumbered edges of the subgraph selected by vertex predicate `P` and edge predicate `Q`. -/
def subEdges (G : Graph) (P : ℕ → Bool) (Q : ℕ × ℕ → Bool) : List (ℕ × ℕ) :=
  (subOrigE G Q).map fun j =>
    let e := G.edges.getD j (0, 0)
    (subNewId P e.1, subNewId P e.2)

/-- The subgraph on `subOrigV G.n P` with renumbered edges `subEdges G P Q`. -/
def subGraph (G : Graph) (P : ℕ → Bool) (Q : ℕ × ℕ → Bool) : Graph where
  n := (subOrigV G.n P).length
  edges := subEdges G P Q

theorem subOrigV_pairwise_lt (n : ℕ) (P : ℕ → Bool) :
    (subOrigV n P).Pairwise (· < ·) :=
  List.pairwise_lt_range.sublist List.filter_sublist

theorem subOrigV_nodup (n : ℕ) (P : ℕ → Bool) : (subOrigV n P).Nodup :=
  (subOrigV_pairwise_lt n P).imp ne_of_lt

theorem subOrigV_length_le (n : ℕ) (P : ℕ → Bool) : (subOrigV n P).length ≤ n := by
  simpa [subOrigV] using List.length_filter_le P (List.range n)

theorem mem_subOrigV_iff {n v : ℕ} {P : ℕ → Bool} :
    v ∈ subOrigV n P ↔ v < n ∧ P v = true := by
  simp [subOrigV]

theorem subOrigE_nodup (G : Graph) (Q : ℕ × ℕ → Bool) : (subOrigE G Q).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem subOrigE_length_le (G : Graph) (Q : ℕ × ℕ → Bool) : (subOrigE G Q).length ≤ G.m := by
  simpa [subOrigE] using List.length_filter_le (fun j => Q (G.edges.getD j (0, 0))) (List.range G.m)

theorem mem_subOrigE_iff {G : Graph} {Q : ℕ × ℕ → Bool} {j : ℕ} :
    j ∈ subOrigE G Q ↔ j < G.m ∧ Q (G.edges.getD j (0, 0)) = true := by
  simp [subOrigE]

theorem subGraph_m (G : Graph) (P : ℕ → Bool) (Q : ℕ × ℕ → Bool) :
    (subGraph G P Q).m = (subOrigE G Q).length := by
  simp [subGraph, Graph.m, subEdges]

theorem subNewId_lt {n v : ℕ} {P : ℕ → Bool} (hv : v < n) (hP : P v = true) :
    subNewId P v < (subOrigV n P).length := by
  have hsplit : List.range n = List.range v ++ v :: (List.range n).drop (v + 1) := by
    have htake : (List.range n).take v = List.range v := by
      rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hv)]
    have hdrop : (List.range n).drop v = v :: (List.range n).drop (v + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hv]), List.getElem_range]
    rw [← htake, ← hdrop, List.take_append_drop]
  rw [subOrigV, subNewId, hsplit, List.filter_append, List.filter_cons, hP]
  simp only [↓reduceIte, List.length_append, List.length_cons]
  wr_omega

theorem subOrigV_getD_subNewId {n v : ℕ} {P : ℕ → Bool} (hv : v < n) (hP : P v = true) :
    (subOrigV n P).getD (subNewId P v) 0 = v := by
  have hsplit : List.range n = List.range v ++ v :: (List.range n).drop (v + 1) := by
    have htake : (List.range n).take v = List.range v := by
      rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hv)]
    have hdrop : (List.range n).drop v = v :: (List.range n).drop (v + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hv]), List.getElem_range]
    rw [← htake, ← hdrop, List.take_append_drop]
  rw [subOrigV, subNewId, hsplit, List.filter_append, List.filter_cons, hP]
  simp only [↓reduceIte]
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]

theorem subOrigV_getD_lt_and_pred {n i : ℕ} {P : ℕ → Bool} (hi : i < (subOrigV n P).length) :
    (subOrigV n P).getD i 0 < n ∧ P ((subOrigV n P).getD i 0) = true := by
  have hmem : (subOrigV n P).getD i 0 ∈ subOrigV n P := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  exact mem_subOrigV_iff.1 hmem

theorem subNewId_subOrigV_getD {n i : ℕ} {P : ℕ → Bool} (hi : i < (subOrigV n P).length) :
    subNewId P ((subOrigV n P).getD i 0) = i := by
  obtain ⟨hv, hP⟩ := subOrigV_getD_lt_and_pred hi
  have hlt := subNewId_lt hv hP
  have heq := subOrigV_getD_subNewId hv hP
  have h1 := List.getD_eq_getElem (subOrigV n P) 0 hlt
  have h2 := List.getD_eq_getElem (subOrigV n P) 0 hi
  exact (List.Nodup.getElem_inj_iff (subOrigV_nodup n P)).1 (h1.symm.trans (heq.trans h2))

theorem subGraph_isValid {G : Graph} {P : ℕ → Bool} {Q : ℕ × ℕ → Bool} (hG : G.IsValid)
    (hQP : ∀ e, Q e = true → P e.1 = true ∧ P e.2 = true) :
    (subGraph G P Q).IsValid := by
  intro e he
  simp only [subGraph, subEdges, List.mem_map, mem_subOrigE_iff] at he
  obtain ⟨j, ⟨hj, hQ⟩, rfl⟩ := he
  have hmem : G.edges.getD j (0, 0) ∈ G.edges := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  obtain ⟨h1, h2⟩ := hG _ hmem
  obtain ⟨hp1, hp2⟩ := hQP _ hQ
  exact ⟨subNewId_lt h1 hp1, subNewId_lt h2 hp2⟩

theorem subGraph_edge_back {G : Graph} {P : ℕ → Bool} {Q : ℕ × ℕ → Bool} (hG : G.IsValid)
    (hQP : ∀ e, Q e = true → P e.1 = true ∧ P e.2 = true)
    {k : ℕ} (hk : k < (subGraph G P Q).m) :
    (subOrigE G Q).getD k 0 < G.m ∧
    ((subOrigV G.n P).getD ((subGraph G P Q).edges.getD k (0, 0)).1 0,
     (subOrigV G.n P).getD ((subGraph G P Q).edges.getD k (0, 0)).2 0) =
      G.edges.getD ((subOrigE G Q).getD k 0) (0, 0) := by
  rw [subGraph_m] at hk
  have hjmem : (subOrigE G Q).getD k 0 ∈ subOrigE G Q := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  obtain ⟨hj, hQ⟩ := mem_subOrigE_iff.1 hjmem
  have hmem : G.edges.getD ((subOrigE G Q).getD k 0) (0, 0) ∈ G.edges := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  obtain ⟨h1, h2⟩ := hG _ hmem
  obtain ⟨hp1, hp2⟩ := hQP _ hQ
  have hedge : (subGraph G P Q).edges.getD k (0, 0) =
      (subNewId P (G.edges.getD ((subOrigE G Q).getD k 0) (0, 0)).1,
       subNewId P (G.edges.getD ((subOrigE G Q).getD k 0) (0, 0)).2) := by
    simp only [subGraph, subEdges]
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map,
      ← List.getD_eq_getElem _ 0 hk]
  rw [hedge, subOrigV_getD_subNewId h1 hp1, subOrigV_getD_subNewId h2 hp2]
  exact ⟨hj, Prod.eta _⟩

theorem subGraph_adj_iff {G : Graph} {P : ℕ → Bool} {Q : ℕ × ℕ → Bool} (hG : G.IsValid)
    (hQP : ∀ e, Q e = true → P e.1 = true ∧ P e.2 = true)
    (_hQsymm : ∀ a b, Q (a, b) = true → Q (b, a) = true)
    {i j : ℕ} (hi : i < (subGraph G P Q).n) (hj : j < (subGraph G P Q).n) :
    (subGraph G P Q).adj.Adj i j ↔
      (subOrigV G.n P).getD i 0 ≠ (subOrigV G.n P).getD j 0 ∧
      ∃ e ∈ G.edges, Q e = true ∧ Joins e ((subOrigV G.n P).getD i 0) ((subOrigV G.n P).getD j 0) := by
  have hi' : i < (subOrigV G.n P).length := hi
  have hj' : j < (subOrigV G.n P).length := hj
  have hne_iff : i ≠ j ↔ (subOrigV G.n P).getD i 0 ≠ (subOrigV G.n P).getD j 0 := by
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
    exact not_congr (List.Nodup.getElem_inj_iff (subOrigV_nodup G.n P)).symm
  constructor
  · rintro ⟨hne, e', he', hjoin⟩
    refine ⟨hne_iff.1 hne, ?_⟩
    simp only [subGraph, subEdges, List.mem_map, mem_subOrigE_iff] at he'
    obtain ⟨k, ⟨hk, hQ⟩, rfl⟩ := he'
    have hmem : G.edges.getD k (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    obtain ⟨h1, h2⟩ := hG _ hmem
    obtain ⟨hp1, hp2⟩ := hQP _ hQ
    refine ⟨G.edges.getD k (0, 0), hmem, hQ, ?_⟩
    rcases hjoin with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · left
      rw [← h1', ← h2', subOrigV_getD_subNewId h1 hp1, subOrigV_getD_subNewId h2 hp2]
      exact ⟨rfl, rfl⟩
    · right
      rw [← h1', ← h2', subOrigV_getD_subNewId h1 hp1, subOrigV_getD_subNewId h2 hp2]
      exact ⟨rfl, rfl⟩
  · rintro ⟨hne, e, he, hQ, hjoin⟩
    refine ⟨hne_iff.2 hne, ?_⟩
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he
    have hk' : k < G.m := hk
    have heq : G.edges.getD k (0, 0) = e := by rw [List.getD_eq_getElem _ _ hk, hke]
    refine ⟨(subNewId P e.1, subNewId P e.2), ?_, ?_⟩
    · simp only [subGraph, subEdges, List.mem_map, mem_subOrigE_iff]
      exact ⟨k, ⟨hk', by rwa [heq]⟩, by rw [heq]⟩
    · rcases hjoin with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · left; rw [h1', h2', subNewId_subOrigV_getD hi', subNewId_subOrigV_getD hj']; exact ⟨rfl, rfl⟩
      · right; rw [h1', h2', subNewId_subOrigV_getD hi', subNewId_subOrigV_getD hj']; exact ⟨rfl, rfl⟩

/-! ### Induced subgraph `G[U]` and Grow subgraph `G[U ∪ X]` -/

/-- The vertex predicate for a mark list `M`. -/
def markPred (M : List ℕ) (v : ℕ) : Bool :=
  decide (M.getD v 0 ≠ 0)

/-- The edge predicate for the induced subgraph `G[U]`. -/
def inducedEdgePred (MU : List ℕ) (e : ℕ × ℕ) : Bool :=
  markPred MU e.1 && markPred MU e.2

/-- The induced subgraph `G[U]` renumbered on `0, …, |U| - 1`. -/
def inducedGraph (G : Graph) (MU : List ℕ) : Graph :=
  subGraph G (markPred MU) (inducedEdgePred MU)

/-- Original vertex numbers for `inducedGraph G MU`. -/
def inducedOrigV (G : Graph) (MU : List ℕ) : List ℕ :=
  subOrigV G.n (markPred MU)

/-- Original edge numbers for `inducedGraph G MU`. -/
def inducedOrigE (G : Graph) (MU : List ℕ) : List ℕ :=
  subOrigE G (inducedEdgePred MU)

theorem inducedGraph_isValid {G : Graph} (hG : G.IsValid) (MU : List ℕ) :
    (inducedGraph G MU).IsValid :=
  subGraph_isValid hG fun _ h => by simpa [inducedEdgePred] using h

theorem inducedGraph_adj_iff {G : Graph} (hG : G.IsValid) (MU : List ℕ)
    {i j : ℕ} (hi : i < (inducedGraph G MU).n) (hj : j < (inducedGraph G MU).n) :
    (inducedGraph G MU).adj.Adj i j ↔
      G.adj.Adj ((inducedOrigV G MU).getD i 0) ((inducedOrigV G MU).getD j 0) := by
  unfold inducedGraph inducedOrigV
  have h := subGraph_adj_iff hG
    (fun _ h => by simpa [inducedEdgePred] using h)
    (fun a b h => by simp only [inducedEdgePred, Bool.and_eq_true] at h ⊢; exact ⟨h.2, h.1⟩)
    hi hj
  rw [h]
  have hpi : markPred MU ((subOrigV G.n (markPred MU)).getD i 0) = true :=
    (subOrigV_getD_lt_and_pred hi).2
  have hpj : markPred MU ((subOrigV G.n (markPred MU)).getD j 0) = true :=
    (subOrigV_getD_lt_and_pred hj).2
  constructor
  · rintro ⟨hne, e, he, -, hjoin⟩
    exact ⟨hne, e, he, hjoin⟩
  · rintro ⟨hne, e, he, hjoin⟩
    refine ⟨hne, e, he, ?_, hjoin⟩
    simp only [inducedEdgePred, Bool.and_eq_true]
    rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨hpi, hpj⟩
    · rw [h1, h2]; exact ⟨hpj, hpi⟩

/-- `inducedGraph G MU` on `{i | i < n'}` is isomorphic to `G.adj.induce {v | v < G.n ∧ MU[v] ≠ 0}`. -/
def inducedGraph_iso {G : Graph} (hG : G.IsValid) (MU : List ℕ) :
    ((inducedGraph G MU).adj.induce {i : ℕ | i < (inducedGraph G MU).n}) ≃g
      (G.adj.induce {v : ℕ | v < G.n ∧ MU.getD v 0 ≠ 0}) where
  toFun x := ⟨(inducedOrigV G MU).getD x.1 0, by
    obtain ⟨h1, h2⟩ := subOrigV_getD_lt_and_pred (P := markPred MU) x.2
    exact ⟨h1, by simpa [markPred, inducedOrigV] using h2⟩⟩
  invFun y := ⟨subNewId (markPred MU) y.1,
    subNewId_lt y.2.1 (by simpa [markPred] using y.2.2)⟩
  left_inv x := Subtype.ext (subNewId_subOrigV_getD x.2)
  right_inv y := Subtype.ext (subOrigV_getD_subNewId y.2.1 (by simpa [markPred] using y.2.2))
  map_rel_iff' := by
    intro a b
    exact (inducedGraph_adj_iff hG MU a.2 b.2).symm

/-! ### Buffer and list-building helpers -/

/-- A list `xs` stored in the prefix of a buffer of capacity `cap`, padded with zeros. -/
def padList (cap : ℕ) (xs : List ℕ) : List ℕ :=
  xs ++ List.replicate (cap - xs.length) 0

theorem length_padList {cap : ℕ} {xs : List ℕ} (h : xs.length ≤ cap) :
    (padList cap xs).length = cap := by
  simp [padList]; wr_omega

theorem padList_nil (cap : ℕ) : padList cap [] = List.replicate cap 0 := by
  simp [padList]

theorem padList_set_append {cap : ℕ} {xs : List ℕ} (h : xs.length < cap) (v : ℕ) :
    (padList cap xs).set xs.length v = padList cap (xs ++ [v]) := by
  simp only [padList]
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self]
  obtain ⟨k, hk⟩ : ∃ k, cap - xs.length = k + 1 := ⟨cap - xs.length - 1, by wr_omega⟩
  rw [hk, List.replicate_succ, List.set_cons_zero, List.append_assoc, List.singleton_append]
  have hk' : cap - (xs ++ [v]).length = k := by simp; wr_omega
  rw [hk']

theorem list_padList_le (a cap : ℕ) {xs : List ℕ} (_h : xs.length ≤ cap) :
    Assn.list a (padList cap xs) ≤ Assn.list a xs * Assn.block (a + xs.length) (cap - xs.length) := by
  rw [padList, Assn.list_append]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (List.length_replicate))

/-- Partial `newId` array after scanning vertices `0, …, i - 1`. -/
def newIdList (n : ℕ) (P : ℕ → Bool) (i : ℕ) : List ℕ :=
  (List.range n).map fun v => if v < i ∧ P v = true then subNewId P v else 0

theorem length_newIdList (n : ℕ) (P : ℕ → Bool) (i : ℕ) : (newIdList n P i).length = n := by
  simp [newIdList]

theorem newIdList_zero (n : ℕ) (P : ℕ → Bool) :
    newIdList n P 0 = List.replicate n 0 := by
  refine List.ext_getElem (by simp [newIdList]) fun j _ _ => ?_
  simp [newIdList]

theorem newIdList_succ_true {n i : ℕ} {P : ℕ → Bool} (hP : P i = true) :
    (newIdList n P i).set i (subNewId P i) = newIdList n P (i + 1) := by
  refine List.ext_getElem (by simp [newIdList]) fun j hj _ => ?_
  simp only [List.length_set, length_newIdList] at hj
  simp only [newIdList, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : i = j
  · subst h; simp [hP]
  · rw [ite_neg' h]
    by_cases hlt : j < i
    · have : j < i + 1 := by wr_omega
      simp [hlt, this]
    · have : ¬ j < i + 1 := by wr_omega
      simp [hlt, this]

theorem newIdList_succ_false {n i : ℕ} {P : ℕ → Bool} (hP : P i = false) :
    newIdList n P i = newIdList n P (i + 1) := by
  refine List.ext_getElem (by simp [newIdList]) fun j hj _ => ?_
  simp only [length_newIdList] at hj
  simp only [newIdList, List.getElem_map, List.getElem_range]
  by_cases h : j = i
  · subst h; simp [hP]
  · by_cases hlt : j < i
    · have : j < i + 1 := by wr_omega
      simp [hlt, this]
    · have : ¬ j < i + 1 := by wr_omega
      simp [hlt, this]

theorem newIdList_getElem {n v : ℕ} {P : ℕ → Bool} (hv : v < n) (hP : P v = true) :
    (newIdList n P n)[v]'(by rw [length_newIdList]; exact hv) = subNewId P v := by
  simp [newIdList, hv, hP]

theorem subOrigV_succ_true (i : ℕ) {P : ℕ → Bool} (hP : P i = true) :
    subOrigV (i + 1) P = subOrigV i P ++ [i] := by
  simp [subOrigV, List.range_succ, List.filter_append, hP]

theorem subOrigV_succ_false (i : ℕ) {P : ℕ → Bool} (hP : P i = false) :
    subOrigV (i + 1) P = subOrigV i P := by
  simp [subOrigV, List.range_succ, List.filter_append, hP]

/-- Prefix of the renumbered edge list from the first `i` edges. -/
def subOrigEPrefix (G : Graph) (Q : ℕ × ℕ → Bool) (i : ℕ) : List ℕ :=
  (List.range i).filter fun j => Q (G.edges.getD j (0, 0))

theorem subOrigEPrefix_succ_true (G : Graph) (Q : ℕ × ℕ → Bool) (i : ℕ)
    (hQ : Q (G.edges.getD i (0, 0)) = true) :
    subOrigEPrefix G Q (i + 1) = subOrigEPrefix G Q i ++ [i] := by
  simp only [subOrigEPrefix, List.range_succ, List.filter_append, List.filter_cons,
    List.filter_nil, hQ, ↓reduceIte]

theorem subOrigEPrefix_succ_false (G : Graph) (Q : ℕ × ℕ → Bool) (i : ℕ)
    (hQ : Q (G.edges.getD i (0, 0)) = false) :
    subOrigEPrefix G Q (i + 1) = subOrigEPrefix G Q i := by
  simp only [subOrigEPrefix, List.range_succ, List.filter_append, List.filter_cons,
    List.filter_nil, hQ, Bool.false_eq_true, ↓reduceIte, List.append_nil]

/-- Prefix of the renumbered edges from the first `i` edges. -/
def subEdgesPrefix (G : Graph) (P : ℕ → Bool) (Q : ℕ × ℕ → Bool) (i : ℕ) : List (ℕ × ℕ) :=
  (subOrigEPrefix G Q i).map fun j =>
    let e := G.edges.getD j (0, 0)
    (subNewId P e.1, subNewId P e.2)

theorem subOrigEPrefix_length_le (G : Graph) (Q : ℕ × ℕ → Bool) (i : ℕ) :
    (subOrigEPrefix G Q i).length ≤ i := by
  simpa [subOrigEPrefix] using List.length_filter_le _ (List.range i)

theorem subEdgesPrefix_length (G : Graph) (P : ℕ → Bool) (Q : ℕ × ℕ → Bool) (i : ℕ) :
    (subEdgesPrefix G P Q i).length = (subOrigEPrefix G Q i).length := by
  simp [subEdgesPrefix]

theorem edgeCells_append_one (es : List (ℕ × ℕ)) (a b : ℕ) :
    edgeCells (es ++ [(a, b)]) = edgeCells es ++ [a, b] := by
  simp [edgeCells, List.flatMap_append]

theorem padList_set_two {cap : ℕ} {es : List (ℕ × ℕ)} (h : es.length < cap) (a b : ℕ) :
    ((padList (cap + cap) (edgeCells es)).set (es.length + es.length) a).set
        (es.length + es.length + 1) b =
      padList (cap + cap) (edgeCells (es ++ [(a, b)])) := by
  have hlen : (edgeCells es).length = es.length + es.length := length_edgeCells es
  have h1 : (padList (cap + cap) (edgeCells es)).set (es.length + es.length) a =
      padList (cap + cap) (edgeCells es ++ [a]) := by
    rw [← hlen]; exact padList_set_append (by wr_omega) a
  have h2 : (padList (cap + cap) (edgeCells es ++ [a])).set (es.length + es.length + 1) b =
      padList (cap + cap) ((edgeCells es ++ [a]) ++ [b]) := by
    have hlen' : (edgeCells es ++ [a]).length = es.length + es.length + 1 := by simp [hlen]
    rw [← hlen']; exact padList_set_append (by wr_omega) b
  rw [h1, h2, edgeCells_append_one, List.append_assoc]
  rfl

/-! ### Output assertion for subgraph extraction -/

/-- Memory layout of an extracted subgraph `(G', origV, origE)` stored at `h` within buffers sized
for the parent graph `(n, m)`:
* `G'.encode` at `h` (in `2 + 2 * m` cells);
* `origV` at `h + 2 + 2 * m` (in `n` cells);
* `origE` at `h + 2 + 2 * m + n` (in `m` cells);
* `n` scratch cells after that. -/
def subGraphAssn (h n m : ℕ) (G' : Graph) (origV origE : List ℕ) : Assn :=
  Assn.list h G'.encode *
  Assn.block (h + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m)) *
  Assn.list (h + 1 + 1 + (m + m)) origV *
  Assn.block (h + 1 + 1 + (m + m) + origV.length) (n - origV.length) *
  Assn.list (h + 1 + 1 + (m + m) + n) origE *
  Assn.block (h + 1 + 1 + (m + m) + n + origE.length) (m - origE.length) *
  Assn.block (h + 1 + 1 + (m + m) + n + m) n

theorem subGraphAssn_intro {h n m : ℕ} {G' : Graph} {origV origE newId : List ℕ}
    (hn : origV.length ≤ n) (hm : G'.m ≤ m) (he : origE.length ≤ m) (hnew : newId.length = n) :
    (h ↦ G'.n) * (h + 1 ↦ G'.m) *
      Assn.list (h + 1 + 1) (padList (m + m) (edgeCells G'.edges)) *
      Assn.list (h + 1 + 1 + (m + m)) (padList n origV) *
      Assn.list (h + 1 + 1 + (m + m) + n) (padList m origE) *
      Assn.list (h + 1 + 1 + (m + m) + n + m) newId ≤
    subGraphAssn h n m G' origV origE := by
  have h1 := list_padList_le (h + 1 + 1) (m + m) (xs := edgeCells G'.edges)
    (by rw [length_edgeCells]; exact Nat.add_le_add hm hm)
  rw [length_edgeCells] at h1
  have h2 := list_padList_le (h + 1 + 1 + (m + m)) n hn
  have h3 := list_padList_le (h + 1 + 1 + (m + m) + n) m he
  have h4 := Assn.list_le_block (a := h + 1 + 1 + (m + m) + n + m) hnew
  unfold subGraphAssn
  rw [list_encode_eq h G']
  have hle : (h ↦ G'.n) * (h + 1 ↦ G'.m) *
      Assn.list (h + 1 + 1) (padList (m + m) (edgeCells G'.edges)) *
      Assn.list (h + 1 + 1 + (m + m)) (padList n origV) *
      Assn.list (h + 1 + 1 + (m + m) + n) (padList m origE) *
      Assn.list (h + 1 + 1 + (m + m) + n + m) newId ≤
      (h ↦ G'.n) * (h + 1 ↦ G'.m) *
      (Assn.list (h + 1 + 1) (edgeCells G'.edges) *
        Assn.block (h + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m))) *
      (Assn.list (h + 1 + 1 + (m + m)) origV *
        Assn.block (h + 1 + 1 + (m + m) + origV.length) (n - origV.length)) *
      (Assn.list (h + 1 + 1 + (m + m) + n) origE *
        Assn.block (h + 1 + 1 + (m + m) + n + origE.length) (m - origE.length)) *
      Assn.block (h + 1 + 1 + (m + m) + n + m) n := by
    apply Assn.mul_le_mul_of_le
    · apply Assn.mul_le_mul_of_le
      · apply Assn.mul_le_mul_of_le
        · apply Assn.mul_le_mul_of_le le_rfl h1
        · exact h2
      · exact h3
    · exact h4
  refine le_trans hle (le_of_eq (by ac_rfl))

/-! ### Procedure 1: Induced subgraph `G[U]` -/

/-- Build the induced subgraph `G[U]` (from `G.encode` at `g` and vertex mark array `MU` at `mu`),
allocating `2 + 2 * n + 3 * m` cells from `h`, and return the new heap pointer. -/
wram_def inducedSubgraph (g, mu, h) {
  n := mem[g]
  m := mem[g + 1]
  e := g + 1 + 1
  m2 := m + m
  ov := h + 1 + 1 + m2
  oe := ov + n
  nid := oe + m
  k := 0
  for v in 0 .. n {
    if mem[mu + v] {
      mem[nid + v] := k
      mem[ov + k] := v
      k := k + 1
    }
  }
  mem[h] := k
  me := 0
  for j in 0 .. m {
    u := mem[e + j + j]
    v := mem[e + j + j + 1]
    if mem[mu + u] {
      if mem[mu + v] {
        nu := mem[nid + u]
        nv := mem[nid + v]
        mem[h + 1 + 1 + me + me] := nu
        mem[h + 1 + 1 + me + me + 1] := nv
        mem[oe + me] := j
        me := me + 1
      }
    }
  }
  mem[h + 1] := me
  return nid + n
}

/-- Specification of `inducedSubgraph`: builds `inducedGraph G MU`, `inducedOrigV G MU`, and
`inducedOrigE G MU` in `2 + 2 * G.n + 3 * G.m` cells from the tank at `h`. -/
def inducedSubgraphSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, MU, r) args => ⨆ (g : ℕ) (mu : ℕ) (h : ℕ),
    ⌜args = [g, mu, h] ∧ G.IsValid ∧ MU.length = G.n ∧ g + 1 + 1 < 2 ^ w ∧
      h + 1 + 1 + (G.m + G.m) + G.n + G.m + G.n < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.list mu MU *
      Assn.tank h (1 + 1 + (G.m + G.m) + G.n + G.m + G.n + r)
  post := fun (G, MU, r) args ret => ⨆ (g : ℕ) (mu : ℕ) (h : ℕ),
    ⌜args = [g, mu, h] ∧ ret = h + 1 + 1 + (G.m + G.m) + G.n + G.m + G.n⌝ *
      Assn.list g G.encode * Assn.list mu MU *
      subGraphAssn h G.n G.m (inducedGraph G MU) (inducedOrigV G MU) (inducedOrigE G MU) *
      Assn.tank (h + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)) r

/-- Explicit step bound of `inducedSubgraph`. -/
def inducedSubgraphCost (n m : ℕ) : ℕ := 50 * n + 110 * m + 115

theorem inducedSubgraph_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some inducedSubgraph) :
    Meets w p f ((inducedSubgraphSpec w).withCost fun x _ => inducedSubgraphCost x.1.n x.1.m) := by
  sep_enter ⟨G, MU, r⟩ with hvalid hMUlen hgfit hfit
  wr_set P := markPred MU
  wr_set Q := inducedEdgePred MU
  sep_apply list_encode_eq g G
  sep_apply Assn.tank_take h (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) r
  sep_apply list_replicate_split h (1 + 1 + (G.m + G.m) + G.n + G.m) G.n
  sep_apply list_replicate_split h (1 + 1 + (G.m + G.m) + G.n) G.m
  sep_apply list_replicate_split h (1 + 1 + (G.m + G.m)) G.n
  sep_apply list_replicate_split h (1 + 1) (G.m + G.m)
  sep_apply list_replicate_split h 1 1
  have hrep1 : ∀ a, Assn.list a (List.replicate 1 0) = (a ↦ 0) := fun a => by simp
  sep_apply hrep1 h
  sep_apply hrep1 (h + 1)
  sep_apply (congrArg (Assn.list (h + 1 + 1)) (padList_nil (G.m + G.m))).symm
  sep_apply (congrArg (Assn.list (h + 1 + 1 + (G.m + G.m))) (padList_nil G.n)).symm
  sep_apply (congrArg (Assn.list (h + 1 + 1 + (G.m + G.m) + G.n)) (padList_nil G.m)).symm
  sep_apply (congrArg (Assn.list (h + 1 + 1 + (G.m + G.m) + G.n + G.m)) (newIdList_zero G.n P)).symm
  sep_run -- up to first for loop
  -- Loop 1: renumber vertices
  sep_for fun v =>
    ⟨[g, mu, h, G.n, G.m, g + 1 + 1, G.m + G.m, h + 1 + 1 + (G.m + G.m),
      h + 1 + 1 + (G.m + G.m) + G.n, h + 1 + 1 + (G.m + G.m) + G.n + G.m,
      (subOrigV v P).length, v, 0, 0, 0, 0, 0],
      v ≤ G.n,
      36 * (G.n - v) + 105 * G.m + 45,
      [g ↦ G.n, g + 1 ↦ G.m, Assn.list (g + 1 + 1) (edgeCells G.edges), Assn.list mu MU,
       h ↦ 0, h + 1 ↦ 0,
       Assn.list (h + 1 + 1) (padList (G.m + G.m) (edgeCells (subEdgesPrefix G P Q 0))),
       Assn.list (h + 1 + 1 + (G.m + G.m)) (padList G.n (subOrigV v P)),
       Assn.list (h + 1 + 1 + (G.m + G.m) + G.n) (padList G.m (subOrigEPrefix G Q 0)),
       Assn.list (h + 1 + 1 + (G.m + G.m) + G.n + G.m) (newIdList G.n P v),
       Assn.tank (h + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)) r]⟩
  · have hplen : (subOrigV v P).length ≤ v := subOrigV_length_le v P
    have hnid : (newIdList G.n P v).length = G.n := length_newIdList G.n P v
    have hov : (padList G.n (subOrigV v P)).length = G.n := length_padList (by wr_omega)
    have hget : MU[v]'(by wr_omega) = MU.getD v 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[mu + v]
    · have hP : P v = true := by simp only [P, markPred, decide_eq_true_eq]; wr_omega
      have hsub : (subOrigV v P).length = subNewId P v := rfl
      sep_step -- mem[nid + v] := k
      rw [hsub, newIdList_succ_true hP]
      sep_step -- mem[ov + k] := v
      rw [← hsub, padList_set_append (by wr_omega) v, ← subOrigV_succ_true v hP]
      sep_run
      rw [subOrigV_succ_true v hP]; simp
    · have hP : P v = false := by simp only [P, markPred, decide_eq_false_iff_not]; wr_omega
      rw [newIdList_succ_false hP, subOrigV_succ_false v hP]
      sep_run
  · sep_step -- mem[h] := k
    sep_step -- me := 0
    -- Loop 2: filter and renumber edges
    sep_for (fun j (t : ℕ × ℕ × ℕ × ℕ) =>
      ⟨[g, mu, h, G.n, G.m, g + 1 + 1, G.m + G.m, h + 1 + 1 + (G.m + G.m),
        h + 1 + 1 + (G.m + G.m) + G.n, h + 1 + 1 + (G.m + G.m) + G.n + G.m,
        (subOrigV G.n P).length, t.1, (subOrigEPrefix G Q j).length, j, t.2.1, t.2.2.1, t.2.2.2],
        j ≤ G.m,
        96 * (G.m - j) + 25,
        [g ↦ G.n, g + 1 ↦ G.m, Assn.list (g + 1 + 1) (edgeCells G.edges), Assn.list mu MU,
         h ↦ (subOrigV G.n P).length, h + 1 ↦ 0,
         Assn.list (h + 1 + 1) (padList (G.m + G.m) (edgeCells (subEdgesPrefix G P Q j))),
         Assn.list (h + 1 + 1 + (G.m + G.m)) (padList G.n (subOrigV G.n P)),
         Assn.list (h + 1 + 1 + (G.m + G.m) + G.n) (padList G.m (subOrigEPrefix G Q j)),
         Assn.list (h + 1 + 1 + (G.m + G.m) + G.n + G.m) (newIdList G.n P G.n),
         Assn.tank (h + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)) r]⟩)
      with ⟨v_t, u_t, nu_t, nv_t⟩
    · have hl : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
      have hmem : G.edges.getD j (0, 0) ∈ G.edges := by
        rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
      have hu : (G.edges.getD j (0, 0)).1 < G.n := (hvalid _ hmem).1
      have hv : (G.edges.getD j (0, 0)).2 < G.n := (hvalid _ hmem).2
      have hU : (edgeCells G.edges)[j + j]'(by wr_omega) =
          (G.edges.getD j (0, 0)).1 := edgeCells_getElem_fst hhi _
      have hV : (edgeCells G.edges)[j + j + 1]'(by wr_omega) =
          (G.edges.getD j (0, 0)).2 := edgeCells_getElem_snd hhi _
      have hme_le : (subOrigEPrefix G Q j).length ≤ j := subOrigEPrefix_length_le G Q j
      have hes_len : (subEdgesPrefix G P Q j).length = (subOrigEPrefix G Q j).length :=
        subEdgesPrefix_length G P Q j
      have hpadE : (padList (G.m + G.m) (edgeCells (subEdgesPrefix G P Q j))).length = G.m + G.m :=
        length_padList (by rw [length_edgeCells, hes_len]; wr_omega)
      have hpadOE : (padList G.m (subOrigEPrefix G Q j)).length = G.m := length_padList (by wr_omega)
      have hnid : (newIdList G.n P G.n).length = G.n := length_newIdList G.n P G.n
      sep_step -- u := mem[e + j + j]
      rw [hU] at hu_1; subst hu_1
      sep_step -- v := mem[e + j + j + 1]
      rw [hV] at hv_1; subst hv_1
      have hgetU : MU[(G.edges.getD j (0, 0)).1]'(by wr_omega) =
          MU.getD (G.edges.getD j (0, 0)).1 0 := (List.getD_eq_getElem _ _ _).symm
      have hgetV : MU[(G.edges.getD j (0, 0)).2]'(by wr_omega) =
          MU.getD (G.edges.getD j (0, 0)).2 0 := (List.getD_eq_getElem _ _ _).symm
      sep_step -- if mem[mu + u]
      · sep_step -- if mem[mu + v]
        · have hPu : P (G.edges.getD j (0, 0)).1 = true := by
            simp only [P, markPred, decide_eq_true_eq]; wr_omega
          have hPv : P (G.edges.getD j (0, 0)).2 = true := by
            simp only [P, markPred, decide_eq_true_eq]; wr_omega
          have hQ : Q (G.edges.getD j (0, 0)) = true := by
            simp only [Q, inducedEdgePred, Bool.and_eq_true]; exact ⟨hPu, hPv⟩
          have hsuccOE : subOrigEPrefix G Q (j + 1) = subOrigEPrefix G Q j ++ [j] :=
            subOrigEPrefix_succ_true G Q j hQ
          have hsuccES : subEdgesPrefix G P Q (j + 1) =
              subEdgesPrefix G P Q j ++
                [(subNewId P (G.edges.getD j (0, 0)).1, subNewId P (G.edges.getD j (0, 0)).2)] := by
            simp [subEdgesPrefix, hsuccOE]
          sep_step -- nu := mem[nid + u]
          rw [newIdList_getElem hu hPu] at hnu; subst hnu
          sep_step -- nv := mem[nid + v]
          rw [newIdList_getElem hv hPv] at hnv; subst hnv
          sep_step -- mem[h + 2 + me + me] := nu
          sep_step -- mem[h + 2 + me + me + 1] := nv
          have hset2 := padList_set_two (cap := G.m) (es := subEdgesPrefix G P Q j)
            (by rw [hes_len]; wr_omega)
            (subNewId P (G.edges.getD j (0, 0)).1) (subNewId P (G.edges.getD j (0, 0)).2)
          rw [hes_len] at hset2
          rw [hset2, ← hsuccES]
          sep_step -- mem[oe + me] := j
          rw [padList_set_append (by wr_omega) j, ← hsuccOE]
          sep_run
        · have hPv : P (G.edges.getD j (0, 0)).2 = false := by
            simp only [P, markPred, decide_eq_false_iff_not]; wr_omega
          have hQ : Q (G.edges.getD j (0, 0)) = false := by
            simp only [Q, inducedEdgePred, show markPred MU (G.edges.getD j (0, 0)).2 = false from hPv,
              Bool.and_false]
          have hsuccOE : subOrigEPrefix G Q (j + 1) = subOrigEPrefix G Q j :=
            subOrigEPrefix_succ_false G Q j hQ
          have hsuccES : subEdgesPrefix G P Q (j + 1) = subEdgesPrefix G P Q j := by
            simp [subEdgesPrefix, hsuccOE]
          rw [hsuccOE, hsuccES]
          sep_run
      · have hPu : P (G.edges.getD j (0, 0)).1 = false := by
          simp only [P, markPred, decide_eq_false_iff_not]; wr_omega
        have hQ : Q (G.edges.getD j (0, 0)) = false := by
          simp only [Q, inducedEdgePred, show markPred MU (G.edges.getD j (0, 0)).1 = false from hPu,
            Bool.false_and]
        have hsuccOE : subOrigEPrefix G Q (j + 1) = subOrigEPrefix G Q j :=
          subOrigEPrefix_succ_false G Q j hQ
        have hsuccES : subEdgesPrefix G P Q (j + 1) = subEdgesPrefix G P Q j := by
          simp [subEdgesPrefix, hsuccOE]
        rw [hsuccOE, hsuccES]
        sep_run
    · sep_step -- mem[h + 1] := me
      have hG'n : (inducedGraph G MU).n = (subOrigV G.n P).length := rfl
      have hG'm : (inducedGraph G MU).m = (subOrigEPrefix G Q G.m).length := by
        simp [inducedGraph, subGraph_m, subOrigEPrefix, subOrigE, Q]
      have hG'e : (inducedGraph G MU).edges = subEdgesPrefix G P Q G.m := rfl
      have hOV : inducedOrigV G MU = subOrigV G.n P := rfl
      have hOE : inducedOrigE G MU = subOrigEPrefix G Q G.m := rfl
      sep_run
      rw [list_encode_eq g G]
      rw [← hG'n, ← hG'm, ← hG'e, ← hOV, ← hOE]
      sep_apply subGraphAssn_intro (h := h) (n := G.n) (m := G.m)
        (G' := inducedGraph G MU) (origV := inducedOrigV G MU) (origE := inducedOrigE G MU)
        (newId := newIdList G.n P G.n)
        (subOrigV_length_le G.n P)
        (by rw [inducedGraph, subGraph_m]; exact subOrigE_length_le G Q)
        (subOrigE_length_le G Q)
        (length_newIdList G.n P G.n)
      sep_entail
  · simp only [inducedSubgraphCost]; push_cast; wr_omega

/-! ### Procedure 2: Grow subgraph on `U ∪ X` with edges incident with `U` -/

/-- Test whether an edge `(u, v)` belongs to the `Grow(U, X)` subgraph (both ends in `U ∪ X` and
at least one end in `U`). Returns `1` if so and `0` otherwise. -/
wram_def growEdgeKeep (mu, mx, u, v) {
  if mem[mu + u] {
    if mem[mu + v] {
      return 1
    } else {
      if mem[mx + v] {
        return 1
      }
    }
  } else {
    if mem[mu + v] {
      if mem[mx + u] {
        return 1
      }
    }
  }
  return 0
}

/-- Build the `Grow(U, X)` subgraph on `U ∪ X` with all original edges inside `U ∪ X` having at
least one end in `U`, allocating `2 + 2 * n + 3 * m` cells from `h`, and return the new heap
pointer. -/
wram_def growSubgraph (keepP : ℕ) (g, mu, mx, h) {
  n := mem[g]
  m := mem[g + 1]
  e := g + 1 + 1
  m2 := m + m
  ov := h + 1 + 1 + m2
  oe := ov + n
  nid := oe + m
  k := 0
  for v in 0 .. n {
    keep := 0
    if mem[mu + v] {
      keep := 1
    } else {
      if mem[mx + v] {
        keep := 1
      }
    }
    if keep {
      mem[nid + v] := k
      mem[ov + k] := v
      k := k + 1
    }
  }
  mem[h] := k
  me := 0
  for j in 0 .. m {
    u := mem[e + j + j]
    v := mem[e + j + j + 1]
    keep := keepP(mu, mx, u, v)
    if keep {
      nu := mem[nid + u]
      nv := mem[nid + v]
      mem[h + 1 + 1 + me + me] := nu
      mem[h + 1 + 1 + me + me + 1] := nv
      mem[oe + me] := j
      me := me + 1
    }
  }
  mem[h + 1] := me
  return nid + n
}

/-! ### The module -/

/-- The induced-subgraph module: `inducedSubgraph`, `growEdgeKeep`, and `growSubgraph`. -/
def inducedMod : Module String :=
  ⟨[("inducedSubgraph", fun _ => inducedSubgraph),
    ("growEdgeKeep", fun _ => growEdgeKeep),
    ("growSubgraph", fun idx => growSubgraph (idx "growEdgeKeep"))]⟩

theorem inducedMod_noRand : inducedMod.NoRand := by
  unfold inducedMod; wram_no_rand

end MinorDecomp.Wram
