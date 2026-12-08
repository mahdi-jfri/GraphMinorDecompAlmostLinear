module

public import MinorDecomp.Torso.WallExtract
public import MinorDecomp.Wram.Incidence
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical and BFS-tree lemmas for Word-RAM wall extraction (`SplitWallExtractMath`)

Supplies the pure combinatorial lemmas used by the Word-RAM wall extractor
(`MinorDecomp/Drivers/SplitWallExtractAlgo.lean`):

1. **Direct grid edge indexing** (`weGridHorizIdx`, `weGridVertIdx`, `grid_edges_getD_horiz`,
   `grid_edges_getD_vert`) mapping every edge of `elemWallEdgePairs Q` in `O(1)` time to its
   exact index in `(grid (2 * Q) (2 * Q)).edges`.
2. **Branch and spanning-tree size bounds** (`rowWitness_branch_tree_lt`,
   `rowWitness_sum_branches_le`, `rowWitness_sum_trees_le`) showing that each branch tree has
   strictly fewer edges than vertices and that the sum of branch sizes and tree sizes across
   `u < 2 * Q * Q` is at most `J.n`.
3. **BFS-tree median and three-arm extraction** (`IsBranchBfsTree`, `bfsWalkUp`,
   `bfsWalkUp_spec`, `bfs_deg3_arms_ok`, `bfs_tree_complete`), showing that a single BFS from
   contact `c_0` inside a branch spanning tree `T_u` yields valid internally-disjoint arms from
   the spanning-tree median `med` to up to 3 contacts.
4. **Wall encoding size bound** (`wallOutCap`, `wallOfBranchArms_encode_length_le`).
-/

@[expose] public section

namespace MinorDecomp

open SimpleGraph

/-! ## 1. Direct indexing into `(grid g g).edges` -/

/-- Index of horizontal edge `((i, j), (i, j + 1))` in `(grid g g).edges`. -/
def weGridHorizIdx (g i j : ℕ) : ℕ :=
  i * (g - 1) + j

/-- Index of vertical edge `((i, j), (i + 1, j))` in `(grid g g).edges`. -/
def weGridVertIdx (g i j : ℕ) : ℕ :=
  g * (g - 1) + i * g + j

private lemma flatMap_range_const_length {α : Type*} (r k : ℕ) (f : ℕ → List α)
    (hf : ∀ i < r, (f i).length = k) :
    ((List.range r).flatMap f).length = r * k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append,
      ih (fun i hi => hf i (by wr_omega)), List.flatMap_singleton, hf r (Nat.lt_succ_self r)]
    ring

private lemma flatMap_range_const_getD {α : Type*} (d : α) (r k : ℕ) (f : ℕ → List α)
    (hf : ∀ i < r, (f i).length = k) {i j : ℕ} (hi : i < r) (hj : j < k) :
    ((List.range r).flatMap f).getD (i * k + j) d = (f i).getD j d := by
  induction r with
  | zero => wr_omega
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range r).flatMap f).length = r * k :=
      flatMap_range_const_length r k f (fun x hx => hf x (by wr_omega))
    have hlt_tot : i * k + j < ((List.range r).flatMap f ++ f r).length := by
      rw [List.length_append, hlen, hf r (Nat.lt_succ_self r)]
      have h1 : (i + 1) * k ≤ (r + 1) * k := Nat.mul_le_mul_right k hi
      have h2 : (r + 1) * k = r * k + k := by ring
      rw [Nat.add_mul, one_mul, h2] at h1; wr_omega
    rw [List.getD_eq_getElem _ _ hlt_tot]
    by_cases hir : i < r
    · have hlt_l : i * k + j < ((List.range r).flatMap f).length := by
        rw [hlen]
        have h1 : (i + 1) * k ≤ r * k := Nat.mul_le_mul_right k hir
        rw [Nat.add_mul, one_mul] at h1; wr_omega
      rw [List.getElem_append_left hlt_l, ← List.getD_eq_getElem _ _ hlt_l]
      exact ih (fun x hx => hf x (by wr_omega)) hir
    · have hir_eq : i = r := by wr_omega
      subst i
      rw [List.getElem_append_right (by rw [hlen]; wr_omega)]
      have hsub : r * k + j - ((List.range r).flatMap f).length = j := by rw [hlen]; wr_omega
      simp only [hsub]
      exact (List.getD_eq_getElem _ _ (by rw [hf r (Nat.lt_succ_self r)]; exact hj)).symm

/-- Number of edges of `grid g g`. -/
theorem weGrid_m_eq (g : ℕ) : (grid g g).m = 2 * g * (g - 1) := by
  simp only [Graph.m, grid, List.length_append]
  have h1 := flatMap_range_const_length g (g - 1)
    (fun i => (List.range (g - 1)).map fun j => (gridVertex g i j, gridVertex g i (j + 1)))
    (fun _ _ => by simp)
  have h2 := flatMap_range_const_length (g - 1) g
    (fun i => (List.range g).map fun j => (gridVertex g i j, gridVertex g (i + 1) j))
    (fun _ _ => by simp)
  rw [h1, h2]; ring

theorem weGridHorizIdx_lt {g i j : ℕ} (hi : i < g) (hj : j + 1 < g) :
    weGridHorizIdx g i j < (grid g g).m := by
  rw [weGrid_m_eq]
  unfold weGridHorizIdx
  have h1 : (i + 1) * (g - 1) ≤ g * (g - 1) := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, one_mul] at h1
  have h2 : g * (g - 1) ≤ 2 * g * (g - 1) := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
  wr_omega

theorem weGridVertIdx_lt {g i j : ℕ} (hi : i + 1 < g) (hj : j < g) :
    weGridVertIdx g i j < (grid g g).m := by
  rw [weGrid_m_eq]
  unfold weGridVertIdx
  have h1 : (i + 1) * g ≤ (g - 1) * g := Nat.mul_le_mul_right g (by wr_omega)
  rw [Nat.add_mul, one_mul] at h1
  have hcomm : (g - 1) * g = g * (g - 1) := Nat.mul_comm _ _
  have h2 : 2 * g * (g - 1) = g * (g - 1) + g * (g - 1) := by ring
  wr_omega

theorem grid_edges_getD_horiz {g i j : ℕ} (hi : i < g) (hj : j + 1 < g) :
    (grid g g).edges.getD (weGridHorizIdx g i j) (0, 0) =
      (gridVertex g i j, gridVertex g i (j + 1)) := by
  have hlen1 : ((List.range g).flatMap fun i =>
      (List.range (g - 1)).map fun j => (gridVertex g i j, gridVertex g i (j + 1))).length =
      g * (g - 1) :=
    flatMap_range_const_length g (g - 1) _ (fun _ _ => by simp)
  have hlt1 : weGridHorizIdx g i j < g * (g - 1) := by
    unfold weGridHorizIdx
    have h1 : (i + 1) * (g - 1) ≤ g * (g - 1) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at h1; wr_omega
  have hlt_tot : weGridHorizIdx g i j < (grid g g).edges.length := weGridHorizIdx_lt hi hj
  dsimp only [grid] at hlt_tot ⊢
  rw [List.getD_eq_getElem _ _ hlt_tot, List.getElem_append_left (by rw [hlen1]; exact hlt1),
    ← List.getD_eq_getElem _ (0, 0) (by rw [hlen1]; exact hlt1)]
  unfold weGridHorizIdx
  rw [flatMap_range_const_getD (0, 0) g (g - 1) _ (fun _ _ => by simp) hi (by wr_omega)]
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega)]
  simp

theorem grid_edges_getD_vert {g i j : ℕ} (hi : i + 1 < g) (hj : j < g) :
    (grid g g).edges.getD (weGridVertIdx g i j) (0, 0) =
      (gridVertex g i j, gridVertex g (i + 1) j) := by
  have hlen1 : ((List.range g).flatMap fun i =>
      (List.range (g - 1)).map fun j => (gridVertex g i j, gridVertex g i (j + 1))).length =
      g * (g - 1) :=
    flatMap_range_const_length g (g - 1) _ (fun _ _ => by simp)
  have hlt_tot : weGridVertIdx g i j < (grid g g).edges.length := weGridVertIdx_lt hi hj
  dsimp only [grid] at hlt_tot ⊢
  rw [List.getD_eq_getElem _ _ hlt_tot, List.getElem_append_right (by rw [hlen1]; unfold weGridVertIdx; wr_omega)]
  have hsub : weGridVertIdx g i j -
      ((List.range g).flatMap fun i =>
        (List.range (g - 1)).map fun j => (gridVertex g i j, gridVertex g i (j + 1))).length =
      i * g + j := by rw [hlen1]; unfold weGridVertIdx; wr_omega
  have hlt2 : i * g + j < ((List.range (g - 1)).flatMap fun i =>
      (List.range g).map fun j => (gridVertex g i j, gridVertex g (i + 1) j)).length := by
    rw [flatMap_range_const_length (g - 1) g _ (fun _ _ => by simp)]
    have h1 : (i + 1) * g ≤ (g - 1) * g := Nat.mul_le_mul_right g (by wr_omega)
    rw [Nat.add_mul, one_mul] at h1; wr_omega
  simp only [hsub]
  rw [← List.getD_eq_getElem _ (0, 0) hlt2,
    flatMap_range_const_getD (0, 0) (g - 1) g _ (fun _ _ => by simp) (by wr_omega) hj]
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega)]
  simp

/-! ## 2. Elementary wall edge count and structure -/

/-- Horizontal edge list of `elemWallEdgePairs Q`. -/
def elemWallHorizEdges (Q : ℕ) : List (ℕ × ℕ) :=
  (List.range Q).flatMap fun i =>
    (List.range (2 * Q - 1)).filterMap fun j =>
      if !isElemWallCorner Q Q i j && !isElemWallCorner Q Q i (j + 1) then
        some (gridVertex (2 * Q) i j, gridVertex (2 * Q) i (j + 1))
      else none

/-- Vertical edge list of `elemWallEdgePairs Q`. -/
def elemWallVertEdges (Q : ℕ) : List (ℕ × ℕ) :=
  (List.range (Q - 1)).flatMap fun i =>
    (List.range (2 * Q)).filterMap fun j =>
      if i % 2 == j % 2 && !isElemWallCorner Q Q i j && !isElemWallCorner Q Q (i + 1) j then
        some (gridVertex (2 * Q) i j, gridVertex (2 * Q) (i + 1) j)
      else none

theorem elemWallEdgePairs_eq_append (Q : ℕ) :
    elemWallEdgePairs Q = elemWallHorizEdges Q ++ elemWallVertEdges Q := rfl

private lemma filterMap_length_le {α β : Type*} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filterMap_cons, List.length_cons]
    cases f a <;> simp <;> wr_omega

private lemma flatMap_range_length_le {α : Type*} (r k : ℕ) (f : ℕ → List α)
    (hf : ∀ i < r, (f i).length ≤ k) :
    ((List.range r).flatMap f).length ≤ r * k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
    have h1 := ih (fun i hi => hf i (by wr_omega))
    have h2 := hf r (Nat.lt_succ_self r)
    rw [Nat.add_mul, one_mul]; wr_omega

/-- Tight upper bound `≤ 3 * Q * Q` on the number of edges in `elemWallEdgePairs Q`. -/
theorem elemWallEdgePairs_length_le_3QQ (Q : ℕ) :
    (elemWallEdgePairs Q).length ≤ 3 * Q * Q := by
  rw [elemWallEdgePairs_eq_append, List.length_append]
  have hH : (elemWallHorizEdges Q).length ≤ Q * (2 * Q - 1) :=
    flatMap_range_length_le Q (2 * Q - 1) _ fun _ _ =>
      (filterMap_length_le _ _).trans (by simp)
  have hV : (elemWallVertEdges Q).length ≤ (Q - 1) * Q := by
    refine flatMap_range_length_le (Q - 1) Q _ fun i _ => ?_
    -- At most `Q` values of `j < 2 * Q` satisfy `i % 2 == j % 2`.
    have hsub : ((List.range (2 * Q)).filterMap fun j =>
        if i % 2 == j % 2 && !isElemWallCorner Q Q i j && !isElemWallCorner Q Q (i + 1) j then
          some (gridVertex (2 * Q) i j, gridVertex (2 * Q) (i + 1) j)
        else none).length ≤
        ((List.range (2 * Q)).filter fun j => j % 2 == i % 2).length := by
      clear hH
      suffices ∀ l : List ℕ,
          (l.filterMap fun j =>
            if i % 2 == j % 2 && !isElemWallCorner Q Q i j && !isElemWallCorner Q Q (i + 1) j then
              some (gridVertex (2 * Q) i j, gridVertex (2 * Q) (i + 1) j)
            else none).length ≤ (l.filter fun j => j % 2 == i % 2).length from this _
      intro l
      induction l with
      | nil => simp
      | cons j xs ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases hpar : i % 2 = j % 2
        · have h1 : (i % 2 == j % 2) = true := beq_iff_eq.mpr hpar
          have h2 : (j % 2 == i % 2) = true := beq_iff_eq.mpr hpar.symm
          simp only [h1, h2, Bool.true_and, ↓reduceIte]
          split_ifs <;> simp only [List.length_cons] <;> wr_omega
        · have h1 : (i % 2 == j % 2) = false := beq_eq_false_iff_ne.mpr hpar
          have h2 : (j % 2 == i % 2) = false := beq_eq_false_iff_ne.mpr (Ne.symm hpar)
          simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ih
    refine hsub.trans ?_
    have hcnt : ∀ n p : ℕ, p < 2 →
        ((List.range (2 * n)).filter fun j => j % 2 == p).length = n := by
      intro n p hp
      induction n with
      | zero => simp
      | succ n ih =>
        have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by wr_omega
        rw [h2, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
          List.length_append, List.length_append, ih]
        simp only [List.filter_cons, List.filter_nil]
        have hm0 : (2 * n) % 2 = 0 := by wr_omega
        have hm1 : (2 * n + 1) % 2 = 1 := by wr_omega
        rcases (show p = 0 ∨ p = 1 by wr_omega) with rfl | rfl <;> simp [hm0, hm1]
    exact le_of_eq (hcnt Q (i % 2) (Nat.mod_lt i (by wr_omega)))
  have hQ1 : Q * (2 * Q - 1) ≤ 2 * Q * Q := by
    have : 2 * Q - 1 ≤ 2 * Q := Nat.sub_le _ _
    calc Q * (2 * Q - 1) ≤ Q * (2 * Q) := Nat.mul_le_mul_left Q this
      _ = 2 * Q * Q := by ring
  have hQ2 : (Q - 1) * Q ≤ Q * Q := Nat.mul_le_mul_right Q (Nat.sub_le Q 1)
  have hQ3 : 2 * Q * Q + Q * Q = 3 * Q * Q := by ring
  wr_omega

/-- Every vertex `u < 2 * Q * Q` has at most 3 incident edges in `elemWallEdgePairs Q`. -/
theorem elemWall_deg_le_three {Q : ℕ} (hQ : 2 ≤ Q) (u : ℕ) :
    ((List.finRange (elemWallEdgePairs Q).length).filter fun k =>
      (elemWallEdgePairs Q)[k].1 == u || (elemWallEdgePairs Q)[k].2 == u).length ≤ 3 := by
  classical
  -- Reuse `incident_elemWallEdgePairs_length_le_three` via direct injection into `{u-1, u+1, vnbr}`.
  let L := (List.finRange (elemWallEdgePairs Q).length).filter fun k =>
    (elemWallEdgePairs Q)[k].1 == u || (elemWallEdgePairs Q)[k].2 == u
  have hnd_pairs : (elemWallEdgePairs Q).Nodup := by
    unfold elemWallEdgePairs
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · refine List.Nodup.filterMap (fun j₁ j₂ p h1 h2 => ?_) List.nodup_range
        split_ifs at h1 <;> simp at h1; subst h1
        split_ifs at h2 <;> simp at h2
        have := h2.1; dsimp [gridVertex] at this; wr_omega
      · refine List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne e he₁ he₂ => ?_) List.nodup_range
        rcases List.mem_filterMap.mp he₁ with ⟨j₁, hj₁, h1⟩
        rcases List.mem_filterMap.mp he₂ with ⟨j₂, hj₂, h2⟩
        split_ifs at h1; simp at h1; subst h1
        split_ifs at h2; simp at h2
        exact hne (gridVertex_inj (by have := List.mem_range.mp hj₁; wr_omega)
          (by have := List.mem_range.mp hj₂; wr_omega) h2.1.symm).1
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · refine List.Nodup.filterMap (fun j₁ j₂ p h1 h2 => ?_) List.nodup_range
        split_ifs at h1 <;> simp at h1; subst h1
        split_ifs at h2 <;> simp at h2
        have := h2.1; dsimp [gridVertex] at this; wr_omega
      · refine List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne e he₁ he₂ => ?_) List.nodup_range
        rcases List.mem_filterMap.mp he₁ with ⟨j₁, hj₁, h1⟩
        rcases List.mem_filterMap.mp he₂ with ⟨j₂, hj₂, h2⟩
        split_ifs at h1; simp at h1; subst h1
        split_ifs at h2; simp at h2
        exact hne (gridVertex_inj (List.mem_range.mp hj₁) (List.mem_range.mp hj₂) h2.1.symm).1
    · intro e₁ he₁ e₂ he₂ heq; subst heq
      rcases List.mem_flatMap.mp he₁ with ⟨i₁, _, hj₁⟩
      rcases List.mem_filterMap.mp hj₁ with ⟨j₁, _, h1⟩
      rcases List.mem_flatMap.mp he₂ with ⟨i₂, _, hj₂⟩
      rcases List.mem_filterMap.mp hj₂ with ⟨j₂, _, h2⟩
      split_ifs at h1; simp at h1; subst h1
      split_ifs at h2; simp at h2
      have hfst := h2.1; have hsnd := h2.2
      dsimp [gridVertex] at hfst hsnd
      rw [Nat.add_mul, one_mul] at hsnd; wr_omega
  let other : Fin (elemWallEdgePairs Q).length → ℕ := fun k =>
    if (elemWallEdgePairs Q)[k].1 = u then (elemWallEdgePairs Q)[k].2 else (elemWallEdgePairs Q)[k].1
  have hother_inj : Set.InjOn other (L.toFinset : Set (Fin (elemWallEdgePairs Q).length)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hf1 := (List.mem_filter.mp (List.mem_toFinset.mp hk₁)).2
    have hf2 := (List.mem_filter.mp (List.mem_toFinset.mp hk₂)).2
    simp only [Bool.or_eq_true, beq_iff_eq] at hf1 hf2
    have hlt1 : (elemWallEdgePairs Q)[k₁].1 < (elemWallEdgePairs Q)[k₁].2 :=
      elemWallEdgePairs_lt (List.getElem_mem k₁.2)
    have hlt2 : (elemWallEdgePairs Q)[k₂].1 < (elemWallEdgePairs Q)[k₂].2 :=
      elemWallEdgePairs_lt (List.getElem_mem k₂.2)
    have hpair_eq : (elemWallEdgePairs Q)[k₁] = (elemWallEdgePairs Q)[k₂] := by
      dsimp only [other] at heq
      simp only [Fin.getElem_fin] at hf1 hf2 heq hlt1 hlt2 ⊢
      rcases hf1 with h1 | h1 <;> rcases hf2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at heq; exact Prod.ext (h1.trans h2.symm) heq
      · simp only [h1, show ¬ (elemWallEdgePairs Q)[k₂.1].1 = u by wr_omega, ↓reduceIte] at heq; wr_omega
      · simp only [show ¬ (elemWallEdgePairs Q)[k₁.1].1 = u by wr_omega, h2, ↓reduceIte] at heq; wr_omega
      · simp only [show ¬ (elemWallEdgePairs Q)[k₁.1].1 = u by wr_omega,
          show ¬ (elemWallEdgePairs Q)[k₂.1].1 = u by wr_omega, ↓reduceIte] at heq
        exact Prod.ext heq (h1.trans h2.symm)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_pairs).mp hpair_eq)
  let i0 := u / (2 * Q); let j0 := u % (2 * Q)
  let vnbr := if i0 % 2 = j0 % 2 then u + 2 * Q else u - 2 * Q
  let target : Finset ℕ := {u - 1, u + 1, vnbr}
  have hother_mem : ∀ k ∈ L.toFinset, other k ∈ target := by
    intro k hk
    have hf := (List.mem_filter.mp (List.mem_toFinset.mp hk)).2
    simp only [Bool.or_eq_true, beq_iff_eq, Fin.getElem_fin] at hf
    rcases mem_elemWallEdgePairs_iff.mp (List.getElem_mem k.2) with
      ⟨i, _, j, hj, _, _, heq⟩ | ⟨i, _, j, hj, hpar, _, _, heq⟩
    · have h1 : (elemWallEdgePairs Q)[k.1].1 = gridVertex (2 * Q) i j := congrArg Prod.fst heq
      have h2 : (elemWallEdgePairs Q)[k.1].2 = gridVertex (2 * Q) i (j + 1) := congrArg Prod.snd heq
      dsimp only [other]; simp only [Fin.getElem_fin]; rw [h1, h2]
      rcases hf with hf1 | hf2
      · rw [h1] at hf1
        simp only [hf1, ↓reduceIte, target, Finset.mem_insert, Finset.mem_singleton]
        right; left; rw [← hf1]; dsimp [gridVertex]; wr_omega
      · rw [h2] at hf2
        have hne : gridVertex (2 * Q) i j ≠ u := by rw [← hf2]; dsimp [gridVertex]; wr_omega
        simp only [hne, ↓reduceIte, target, Finset.mem_insert, Finset.mem_singleton]
        left; rw [← hf2]; rfl
    · have h1 : (elemWallEdgePairs Q)[k.1].1 = gridVertex (2 * Q) i j := congrArg Prod.fst heq
      have h2 : (elemWallEdgePairs Q)[k.1].2 = gridVertex (2 * Q) (i + 1) j := congrArg Prod.snd heq
      dsimp only [other]; simp only [Fin.getElem_fin]; rw [h1, h2]
      rcases hf with hf1 | hf2
      · rw [h1] at hf1
        have hi0 : i0 = i := by
          dsimp [i0]; rw [← hf1, gridVertex, Nat.mul_comm, Nat.mul_add_div (by wr_omega),
            Nat.div_eq_of_lt hj]; wr_omega
        have hj0 : j0 = j := by
          dsimp [j0]; rw [← hf1, gridVertex, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        simp only [hf1, ↓reduceIte, target, Finset.mem_insert, Finset.mem_singleton]
        right; right; simp only [vnbr, hi0, hj0, hpar, ↓reduceIte]
        rw [← hf1]; dsimp [gridVertex]; rw [Nat.add_mul, one_mul]; wr_omega
      · rw [h2] at hf2
        have hne : gridVertex (2 * Q) i j ≠ u := by
          rw [← hf2]; dsimp [gridVertex]; rw [Nat.add_mul, one_mul]; wr_omega
        have hi0 : i0 = i + 1 := by
          dsimp [i0]; rw [← hf2, gridVertex, Nat.mul_comm, Nat.mul_add_div (by wr_omega),
            Nat.div_eq_of_lt hj, Nat.add_zero]
        have hj0 : j0 = j := by
          dsimp [j0]; rw [← hf2, gridVertex, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hpar_ne : i0 % 2 ≠ j0 % 2 := by rw [hi0, hj0]; wr_omega
        simp only [hne, ↓reduceIte, target, Finset.mem_insert, Finset.mem_singleton]
        right; right; simp only [vnbr, hpar_ne, ↓reduceIte]
        rw [← hf2]; dsimp [gridVertex]; rw [Nat.add_mul, one_mul]; wr_omega
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    ← Finset.card_image_of_injOn hother_inj]
  calc (L.toFinset.image other).card ≤ target.card :=
        Finset.card_le_card fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩; exact hother_mem k hk
    _ ≤ 3 := by
      dsimp [target]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)

/-! ## 3. Branch and spanning-tree size bounds in a `RowWitness` -/

/-- In a simple graph `J`, every branch spanning tree `T` in a valid `RowWitness` has
`T.length + 1 = B.length` (hence `0 < B.length` and `T.length < B.length`). -/
theorem rowWitness_branch_tree_lt {J : Graph} (hJ : J.IsSimple) {Z : List ℕ} {R : ConcreteRow}
    {W_row : RowWitness} (hW : W_row.IsValid J Z R) {u : ℕ} (hu : u < R.graph.n) :
    0 < (W_row.branches.getD u []).length ∧
    (W_row.branchTrees.getD u []).length < (W_row.branches.getD u []).length := by
  classical
  have hbu := hW.2.2.2.1 u hu
  wr_set B := W_row.branches.getD u []
  wr_set T := W_row.branchTrees.getD u []
  have htree := hbu.2.2.2.2.2
  have hne_sub : Nonempty {v : ℕ // v ∈ (B.toFinset : Set ℕ)} := htree.1.nonempty
  obtain ⟨⟨v0, hv0⟩⟩ := hne_sub
  have hB_pos : 0 < B.length := List.length_pos_of_mem (List.mem_toFinset.mp (Finset.mem_coe.mp hv0))
  refine ⟨hB_pos, ?_⟩
  -- Map each `eid ∈ T` injectively to an edge in `((branchTreeGraph J T).induce B).edgeFinset`.
  let G_T := (branchTreeGraph J T).induce (B.toFinset : Set ℕ)
  have hcard_V : Fintype.card {v : ℕ // v ∈ (B.toFinset : Set ℕ)} = B.length := by
    rw [← List.toFinset_card_of_nodup hbu.1]
    exact Fintype.card_ofFinset B.toFinset (fun _ => Finset.mem_coe)
  have hcard_E : G_T.edgeFinset.card + 1 = B.length := by
    have h := htree.card_edgeFinset
    change G_T.edgeFinset.card + 1 = Fintype.card {v : ℕ // v ∈ (B.toFinset : Set ℕ)} at h
    wr_omega
  let toEdge (eid : ℕ) (h : eid ∈ T.toFinset) : Sym2 {v : ℕ // v ∈ (B.toFinset : Set ℕ)} :=
    have he := hbu.2.2.2.2.1 eid (List.mem_toFinset.mp h)
    s(⟨(J.edges.getD eid (0, 0)).1, Finset.mem_coe.mpr he.2.1⟩,
      ⟨(J.edges.getD eid (0, 0)).2, Finset.mem_coe.mpr he.2.2⟩)
  have htoEdge_mem : ∀ eid (h : eid ∈ T.toFinset), toEdge eid h ∈ G_T.edgeFinset := by
    intro eid h
    have he := hbu.2.2.2.2.1 eid (List.mem_toFinset.mp h)
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine ⟨?_, eid, List.mem_toFinset.mp h, he.1, Or.inl ⟨rfl, rfl⟩⟩
    have hget : J.edges.getD eid (0, 0) = J.edges[eid]'he.1 := List.getD_eq_getElem _ _ he.1
    have hne := hJ.2.1 _ (List.getElem_mem he.1)
    rw [← hget] at hne
    exact hne
  have htoEdge_inj : ∀ e1 (h1 : e1 ∈ T.toFinset) e2 (h2 : e2 ∈ T.toFinset),
      toEdge e1 h1 = toEdge e2 h2 → e1 = e2 := by
    intro e1 h1 e2 h2 heq
    have he1 := hbu.2.2.2.2.1 e1 (List.mem_toFinset.mp h1)
    have he2 := hbu.2.2.2.2.1 e2 (List.mem_toFinset.mp h2)
    have hsym : s((J.edges.getD e1 (0, 0)).1, (J.edges.getD e1 (0, 0)).2) =
        s((J.edges.getD e2 (0, 0)).1, (J.edges.getD e2 (0, 0)).2) := by
      have := congrArg (Sym2.map Subtype.val) heq
      simpa [toEdge] using this
    rw [List.getD_eq_getElem _ _ he1.1, List.getD_eq_getElem _ _ he2.1] at hsym
    have hnd := hJ.2.2
    have h1lt : e1 < (J.edges.map fun e => s(e.1, e.2)).length := by rw [List.length_map]; exact he1.1
    have h2lt : e2 < (J.edges.map fun e => s(e.1, e.2)).length := by rw [List.length_map]; exact he2.1
    exact (List.Nodup.getElem_inj_iff hnd (i := e1) (j := e2) (hi := h1lt) (hj := h2lt)).mp
      (by rw [List.getElem_map, List.getElem_map]; exact hsym)
  have hT_le : T.toFinset.card ≤ G_T.edgeFinset.card :=
    Finset.card_le_card_of_injOn
      (fun eid => if h : eid ∈ T.toFinset then toEdge eid h else s(⟨v0, hv0⟩, ⟨v0, hv0⟩))
      (fun eid h => by simp only [Finset.mem_coe] at h ⊢; simp [h, htoEdge_mem])
      (fun e1 h1 e2 h2 heq => by
        simp only [Finset.mem_coe] at h1 h2
        simp only [h1, h2, ↓reduceDIte] at heq
        exact htoEdge_inj e1 h1 e2 h2 heq)
  rw [List.toFinset_card_of_nodup hbu.2.2.2.1] at hT_le
  wr_omega

/-- The sum of branch sizes over any prefix `k ≤ R.graph.n` of a valid `RowWitness` is at most
`J.n`. -/
theorem rowWitness_sum_branches_le {J : Graph} {Z : List ℕ} {R : ConcreteRow}
    {W_row : RowWitness} (hW : W_row.IsValid J Z R) {k : ℕ} (hk : k ≤ R.graph.n) :
    ∑ u ∈ Finset.range k, (W_row.branches.getD u []).length ≤ J.n := by
  have hcard : ∀ u ∈ Finset.range k,
      (W_row.branches.getD u []).length = (W_row.branches.getD u []).toFinset.card := fun u hu => by
    have huR : u < R.graph.n := lt_of_lt_of_le (Finset.mem_range.mp hu) hk
    exact (List.toFinset_card_of_nodup (hW.2.2.2.1 u huR).1).symm
  rw [Finset.sum_congr rfl hcard, ← Finset.card_biUnion]
  · calc ((Finset.range k).biUnion fun u => (W_row.branches.getD u []).toFinset).card
        ≤ (Finset.range J.n).card := Finset.card_le_card fun v hv => by
          rcases Finset.mem_biUnion.mp hv with ⟨u, hu, hvB⟩
          have huR : u < R.graph.n := lt_of_lt_of_le (Finset.mem_range.mp hu) hk
          exact Finset.mem_range.mpr ((hW.2.2.2.1 u huR).2.1 v hvB)
      _ = J.n := Finset.card_range J.n
  · intro u₁ hu₁ u₂ hu₂ hne
    exact hW.2.2.2.2.1 u₁ (lt_of_lt_of_le (Finset.mem_range.mp hu₁) hk)
      u₂ (lt_of_lt_of_le (Finset.mem_range.mp hu₂) hk) hne

/-- The sum of branch-tree edge counts over any prefix `k ≤ R.graph.n` is at most `J.n`. -/
theorem rowWitness_sum_trees_le {J : Graph} (hJ : J.IsSimple) {Z : List ℕ} {R : ConcreteRow}
    {W_row : RowWitness} (hW : W_row.IsValid J Z R) {k : ℕ} (hk : k ≤ R.graph.n) :
    ∑ u ∈ Finset.range k, (W_row.branchTrees.getD u []).length ≤ J.n := by
  calc ∑ u ∈ Finset.range k, (W_row.branchTrees.getD u []).length
      ≤ ∑ u ∈ Finset.range k, (W_row.branches.getD u []).length :=
        Finset.sum_le_sum fun u hu =>
          Nat.le_of_lt (rowWitness_branch_tree_lt hJ hW (lt_of_lt_of_le (Finset.mem_range.mp hu) hk)).2
    _ ≤ J.n := rowWitness_sum_branches_le hW hk

/-! ## 4. BFS parent tree inside a branch and 3-contact median/arms -/

/-- A completed BFS parent tree rooted at `r0` inside branch `B` of `J`:
every local vertex `x < B.length` is visited, `dist[r0] = 0`, and every `x ≠ r0` has parent
`parV[x] < B.length` at distance `dist[x] - 1` joined to `x` by original edge `parE[x] < J.m`. -/
def IsBranchBfsTree (J : Graph) (B : List ℕ) (r0 : ℕ)
    (vis dist parV parE : List ℕ) : Prop :=
  B.Nodup ∧ (∀ v ∈ B, v < J.n) ∧ r0 < B.length ∧
  vis.length = B.length ∧ dist.length = B.length ∧
  parV.length = B.length ∧ parE.length = B.length ∧
  (∀ x < B.length, vis.getD x 0 = 1) ∧
  dist.getD r0 0 = 0 ∧ parV.getD r0 0 = r0 ∧
  ∀ x < B.length, x ≠ r0 →
    parV.getD x 0 < B.length ∧
    dist.getD (parV.getD x 0) 0 + 1 = dist.getD x 0 ∧
    ∃ h : parE.getD x 0 < J.m,
      Joins (J.edge ⟨parE.getD x 0, h⟩) (B.getD x 0) (B.getD (parV.getD x 0) 0)

/-- Every vertex in a completed BFS tree has `dist[x] < B.length`, and `dist[x] = 0 ↔ x = r0`. -/
theorem isBranchBfsTree_dist_eq_zero {J : Graph} {B : List ℕ} {r0 : ℕ}
    {vis dist parV parE : List ℕ} (hT : IsBranchBfsTree J B r0 vis dist parV parE)
    {x : ℕ} (hx : x < B.length) : dist.getD x 0 = 0 ↔ x = r0 := by
  constructor
  · intro hz
    by_contra hne
    have hstep := hT.2.2.2.2.2.2.2.2.2.2 x hx hne
    wr_omega
  · rintro rfl; exact hT.2.2.2.2.2.2.2.2.1

/-- Walk upward along `parV` from `cur` until `stop cur = true` (or `fuel` runs out), returning
`(localVerts, origEdges, stopNode)`. -/
def bfsWalkUp (parV parE : List ℕ) (stop : ℕ → Bool) : ℕ → ℕ → List ℕ × List ℕ × ℕ
  | 0, cur => ([cur], [], cur)
  | fuel + 1, cur =>
    if stop cur then ([cur], [], cur)
    else
      let p := parV.getD cur 0
      let e := parE.getD cur 0
      let r := bfsWalkUp parV parE stop fuel p
      (cur :: r.1, e :: r.2.1, r.2.2)

/-- Full specification of `bfsWalkUp` on a completed `IsBranchBfsTree`:
produces a valid duplicate-free path in `J` inside `B` along which `dist` strictly decreases. -/
theorem bfsWalkUp_spec {J : Graph} {B : List ℕ} {r0 : ℕ}
    {vis dist parV parE : List ℕ} (hT : IsBranchBfsTree J B r0 vis dist parV parE)
    (stop : ℕ → Bool) (hstop_r0 : stop r0 = true) :
    ∀ (fuel cur : ℕ), cur < B.length → dist.getD cur 0 ≤ fuel →
      let r := bfsWalkUp parV parE stop fuel cur
      let P : Path := ⟨r.1.map (B.getD · 0), r.2.1⟩
      r.2.2 < B.length ∧
      stop r.2.2 = true ∧
      dist.getD r.2.2 0 ≤ dist.getD cur 0 ∧
      r.1 ≠ [] ∧
      r.1.headD 0 = cur ∧
      r.1.getLastD 0 = r.2.2 ∧
      r.2.1.length + 1 = r.1.length ∧
      r.1.length = dist.getD cur 0 - dist.getD r.2.2 0 + 1 ∧
      (∀ x ∈ r.1, x < B.length ∧ dist.getD r.2.2 0 ≤ dist.getD x 0 ∧ dist.getD x 0 ≤ dist.getD cur 0) ∧
      (∀ x ∈ r.1, x ≠ r.2.2 → stop x = false ∧ dist.getD r.2.2 0 < dist.getD x 0) ∧
      r.1.Nodup ∧
      P.IsPathIn J {v | v < J.n} {e | e < J.m} ∧
      P.first = B.getD cur 0 ∧
      P.last = B.getD r.2.2 0 ∧
      (∀ v ∈ P.verts, v ∈ B.toFinset) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur hcur hdist
    have hcur0 : cur = r0 := (isBranchBfsTree_dist_eq_zero hT hcur).mp (by wr_omega)
    subst cur
    have hBr0 : B.getD r0 0 ∈ B := by
      rw [List.getD_eq_getElem _ _ hcur]; exact List.getElem_mem hcur
    refine ⟨hcur, hstop_r0, le_rfl, by simp [bfsWalkUp], rfl, rfl, rfl,
      by simp [bfsWalkUp], ?_, ?_, by simp [bfsWalkUp], ?_, rfl, rfl, ?_⟩
    · intro x hx; simp [bfsWalkUp] at hx; subst hx; exact ⟨hcur, le_rfl, le_rfl⟩
    · intro x hx hne; simp [bfsWalkUp] at hx; exact absurd hx hne
    · refine ⟨by simp [bfsWalkUp], by simp [bfsWalkUp], rfl, fun v hv => ?_, fun j => Fin.elim0 j⟩
      simp [bfsWalkUp] at hv; subst hv; exact hT.2.1 _ hBr0
    · intro v hv; simp [bfsWalkUp] at hv; subst hv; exact List.mem_toFinset.mpr hBr0
  | succ fuel ih =>
    intro cur hcur hdist
    have hBcur : B.getD cur 0 ∈ B := by
      rw [List.getD_eq_getElem _ _ hcur]; exact List.getElem_mem hcur
    by_cases hst : stop cur = true
    · have hwalk : bfsWalkUp parV parE stop (fuel + 1) cur = ([cur], [], cur) := by
        dsimp only [bfsWalkUp]; exact ite_eq_left hst
      dsimp only
      rw [hwalk]
      refine ⟨hcur, hst, le_rfl, by simp, rfl, rfl, rfl, by simp, ?_, ?_, by simp, ?_, rfl, rfl, ?_⟩
      · intro x hx; simp at hx; subst hx; exact ⟨hcur, le_rfl, le_rfl⟩
      · intro x hx hne; simp at hx; exact absurd hx hne
      · refine ⟨by simp, by simp, rfl, fun v hv => ?_, fun j => Fin.elim0 j⟩
        simp at hv; subst hv; exact hT.2.1 _ hBcur
      · intro v hv; simp at hv; subst hv; exact List.mem_toFinset.mpr hBcur
    · have hst_f : stop cur = false := Bool.eq_false_iff.mpr hst
      have hne_r0 : cur ≠ r0 := fun h => hst (h ▸ hstop_r0)
      obtain ⟨hp_lt, hp_dist, he_lt, he_joins⟩ := hT.2.2.2.2.2.2.2.2.2.2 cur hcur hne_r0
      have hrec := ih (parV.getD cur 0) hp_lt (by wr_omega)
      wr_set r := bfsWalkUp parV parE stop fuel (parV.getD cur 0)
      obtain ⟨hm_lt, hm_st, hm_dist, hr_ne, hr_hd, hr_last, hr_elen, hr_len, hr_rng, hr_gt,
        hr_nd, hr_Pin, hr_Pf, hr_Pl, hr_PB⟩ := hrec
      have hcur_not_r1 : cur ∉ r.1 := fun hmem => by
        have := (hr_rng cur hmem).2.2; wr_omega
      have hBcur_not_map : B.getD cur 0 ∉ r.1.map (B.getD · 0) := fun hmem => by
        rcases List.mem_map.mp hmem with ⟨x, hx, heq⟩
        have hx_lt := (hr_rng x hx).1
        rw [List.getD_eq_getElem _ _ hx_lt, List.getD_eq_getElem _ _ hcur] at heq
        exact hcur_not_r1 (((List.Nodup.getElem_inj_iff hT.1).mp heq) ▸ hx)
      have hne_m : cur ≠ r.2.2 := fun h => hst (h ▸ hm_st)
      have hr1_cons : ∃ a as, r.1 = a :: as := List.exists_cons_of_ne_nil hr_ne
      rcases hr1_cons with ⟨a, as, ha_eq⟩
      have ha_is_p : a = parV.getD cur 0 := by simpa [ha_eq] using hr_hd
      simp only [bfsWalkUp, hst_f, Bool.false_eq_true, ↓reduceIte]
      change r.2.2 < B.length ∧ stop r.2.2 = true ∧ dist.getD r.2.2 0 ≤ dist.getD cur 0 ∧
        cur :: r.1 ≠ [] ∧ (cur :: r.1).headD 0 = cur ∧ (cur :: r.1).getLastD 0 = r.2.2 ∧
        (parE.getD cur 0 :: r.2.1).length + 1 = (cur :: r.1).length ∧
        (cur :: r.1).length = dist.getD cur 0 - dist.getD r.2.2 0 + 1 ∧
        (∀ x ∈ cur :: r.1, x < B.length ∧ dist.getD r.2.2 0 ≤ dist.getD x 0 ∧ dist.getD x 0 ≤ dist.getD cur 0) ∧
        (∀ x ∈ cur :: r.1, x ≠ r.2.2 → stop x = false ∧ dist.getD r.2.2 0 < dist.getD x 0) ∧
        (cur :: r.1).Nodup ∧
        (⟨(cur :: r.1).map (B.getD · 0), parE.getD cur 0 :: r.2.1⟩ : Path).IsPathIn J {v | v < J.n} {e | e < J.m} ∧
        (⟨(cur :: r.1).map (B.getD · 0), parE.getD cur 0 :: r.2.1⟩ : Path).first = B.getD cur 0 ∧
        (⟨(cur :: r.1).map (B.getD · 0), parE.getD cur 0 :: r.2.1⟩ : Path).last = B.getD r.2.2 0 ∧
        ∀ v ∈ (cur :: r.1).map (B.getD · 0), v ∈ B.toFinset
      refine ⟨hm_lt, hm_st, by wr_omega, List.cons_ne_nil _ _, rfl, ?_, by simp [hr_elen],
        by dsimp only [List.length_cons]; rw [hr_len]; wr_omega, ?_, ?_, List.nodup_cons.mpr ⟨hcur_not_r1, hr_nd⟩, ?_, rfl, ?_, ?_⟩
      · simpa [ha_eq] using hr_last
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hcur, by wr_omega, le_rfl⟩
        · have hx0 := hr_rng x hx'; exact ⟨hx0.1, hx0.2.1, by wr_omega⟩
      · intro x hx hxm
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hst_f, by wr_omega⟩
        · exact hr_gt x hx' hxm
      · refine ⟨by simp, List.nodup_cons.mpr ⟨hBcur_not_map, hr_Pin.2.1⟩,
          by simp [hr_elen], ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hT.2.1 _ hBcur
          · exact hr_Pin.2.2.2.1 v hv'
        · intro j
          cases j using Fin.cases with
          | zero =>
            refine ⟨he_lt, he_lt, ?_⟩
            simp only [Fin.val_zero, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, ha_eq]
            rw [ha_is_p]; exact he_joins
          | succ j =>
            exact hr_Pin.2.2.2.2 j
      · simpa [Path.last, ha_eq] using hr_Pl
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact List.mem_toFinset.mpr hBcur
        · exact hr_PB v hv'

/-- If `m` lies on `bfsWalkUp parV parE stop1 fuel1 s` (`stop1 r0 = true`), then walking up from `s`
stopping at `(· == m)` reaches `m`, stays inside the same vertex list, and every vertex of the
sub-walk strictly before `m` has `dist > dist[m]`. -/
theorem bfsWalkUp_to_mem {J : Graph} {B : List ℕ} {r0 : ℕ}
    {vis dist parV parE : List ℕ} (hT : IsBranchBfsTree J B r0 vis dist parV parE)
    (stop1 : ℕ → Bool) (hstop1_r0 : stop1 r0 = true) :
    ∀ (fuel1 cur : ℕ), cur < B.length → dist.getD cur 0 ≤ fuel1 →
      ∀ (m : ℕ), m ∈ (bfsWalkUp parV parE stop1 fuel1 cur).1 →
      ∀ (fuel2 : ℕ), dist.getD cur 0 ≤ fuel2 →
        let r := bfsWalkUp parV parE (· == m) fuel2 cur
        r.2.2 = m ∧
        (∀ x ∈ r.1, x ∈ (bfsWalkUp parV parE stop1 fuel1 cur).1) ∧
        (∀ x ∈ r.1, x ≠ m → dist.getD m 0 < dist.getD x 0) := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro cur hcur hdist m hm fuel2 hdist2
    have hcur0 : cur = r0 := (isBranchBfsTree_dist_eq_zero hT hcur).mp (by wr_omega)
    subst hcur0
    simp only [bfsWalkUp, List.mem_singleton] at hm
    subst hm
    cases fuel2 with
    | zero => simp [bfsWalkUp]
    | succ fuel2 => simp [bfsWalkUp]
  | succ fuel1 ih =>
    intro cur hcur hdist m hm fuel2 hdist2
    by_cases hcm : cur = m
    · subst cur
      cases fuel2 with
      | zero =>
        refine ⟨rfl, fun x hx => by simp [bfsWalkUp] at hx; subst hx; exact hm,
          fun x hx hne => by simp [bfsWalkUp] at hx; exact absurd hx hne⟩
      | succ fuel2 =>
        have hw : bfsWalkUp parV parE (· == m) (fuel2 + 1) m = ([m], [], m) := by
          dsimp only [bfsWalkUp]; exact ite_eq_left (beq_self_eq_true m)
        dsimp only
        rw [hw]
        refine ⟨rfl, fun x hx => by simp at hx; subst hx; exact hm,
          fun x hx hne => by simp at hx; exact absurd hx hne⟩
    · have hne_r0 : cur ≠ r0 := by
        intro h; subst h
        simp only [bfsWalkUp, hstop1_r0, ↓reduceIte, List.mem_singleton] at hm
        exact hcm hm.symm
      have hst1_f : stop1 cur = false := by
        cases h : stop1 cur with
        | false => rfl
        | true =>
          simp only [bfsWalkUp, h, ↓reduceIte, List.mem_singleton] at hm
          exact absurd hm.symm hcm
      obtain ⟨hp_lt, hp_dist, _, _⟩ := hT.2.2.2.2.2.2.2.2.2.2 cur hcur hne_r0
      have hm_tail : m ∈ (bfsWalkUp parV parE stop1 fuel1 (parV.getD cur 0)).1 := by
        simp only [bfsWalkUp, hst1_f, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm
        exact hm.resolve_left (Ne.symm hcm)
      have hf2_pos : 1 ≤ fuel2 := by wr_omega
      obtain ⟨f2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by wr_omega : fuel2 ≠ 0)
      have hrec := ih (parV.getD cur 0) hp_lt (by wr_omega) m hm_tail f2 (by wr_omega)
      have hbeq_f : (cur == m) = false := beq_eq_false_iff_ne.mpr hcm
      have hspec1 := bfsWalkUp_spec hT stop1 hstop1_r0 fuel1 (parV.getD cur 0) hp_lt (by wr_omega)
      have hm_dist_lt : dist.getD m 0 < dist.getD cur 0 := by
        have := (hspec1.2.2.2.2.2.2.2.2.1 m hm_tail).2.2; wr_omega
      simp only [bfsWalkUp, hst1_f, hbeq_f, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hrec.1, fun x hx => ?_, fun x hx hxm => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hrec.2.1 x hx')
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hm_dist_lt
        · exact hrec.2.2 x hx' hxm

/-- **Three-contact BFS median and arms theorem**: given a completed BFS tree rooted at `r0`
inside branch `B` and two more local contacts `r1, r2 < B.length`, the 4-walk procedure
(`P10` from `r1` to `r0`, `P2m` from `r2` to `onP01`, `P1m` from `r1` to `m`, `Pm0` from `m` to
`r0`) produces a median `B[m] ∈ B` and three valid arms in `J` inside `B` starting at `B[m]`,
ending at `B[r0]`, `B[r1]`, `B[r2]`, and pairwise intersecting only at `B[m]`. -/
theorem bfs_deg3_arms_ok {J : Graph} {B : List ℕ} {r0 r1 r2 : ℕ}
    {vis dist parV parE : List ℕ} (hT : IsBranchBfsTree J B r0 vis dist parV parE)
    (hr1 : r1 < B.length) (hr2 : r2 < B.length)
    (hd1 : dist.getD r1 0 ≤ B.length) (hd2 : dist.getD r2 0 ≤ B.length) :
    let w10 := bfsWalkUp parV parE (· == r0) B.length r1
    let onP01 : ℕ → Bool := fun x => decide (x ∈ w10.1)
    let w2m := bfsWalkUp parV parE onP01 B.length r2
    let m := w2m.2.2
    let w1m := bfsWalkUp parV parE (· == m) B.length r1
    let wm0 := bfsWalkUp parV parE (· == r0) B.length m
    let arm0 : Path := ⟨wm0.1.map (B.getD · 0), wm0.2.1⟩
    let arm1 : Path := reversePath ⟨w1m.1.map (B.getD · 0), w1m.2.1⟩
    let arm2 : Path := reversePath ⟨w2m.1.map (B.getD · 0), w2m.2.1⟩
    m < B.length ∧
    B.getD m 0 ∈ B.toFinset ∧
    (arm0.IsPathIn J {v | v < J.n} {e | e < J.m} ∧
      arm0.first = B.getD m 0 ∧ arm0.last = B.getD r0 0 ∧ ∀ v ∈ arm0.verts, v ∈ B.toFinset) ∧
    (arm1.IsPathIn J {v | v < J.n} {e | e < J.m} ∧
      arm1.first = B.getD m 0 ∧ arm1.last = B.getD r1 0 ∧ ∀ v ∈ arm1.verts, v ∈ B.toFinset) ∧
    (arm2.IsPathIn J {v | v < J.n} {e | e < J.m} ∧
      arm2.first = B.getD m 0 ∧ arm2.last = B.getD r2 0 ∧ ∀ v ∈ arm2.verts, v ∈ B.toFinset) ∧
    (∀ v ∈ arm0.verts, v ∈ arm1.verts → v = B.getD m 0) ∧
    (∀ v ∈ arm0.verts, v ∈ arm2.verts → v = B.getD m 0) ∧
    (∀ v ∈ arm1.verts, v ∈ arm2.verts → v = B.getD m 0) := by
  dsimp only
  wr_set w10 := bfsWalkUp parV parE (· == r0) B.length r1
  wr_set onP01 : ℕ → Bool := fun x => decide (x ∈ w10.1)
  have hs10 := bfsWalkUp_spec hT (· == r0) (by simp) B.length r1 hr1 hd1
  have hr0_in_w10 : r0 ∈ w10.1 := by
    have hlast_eq : w10.2.2 = r0 := beq_iff_eq.mp hs10.2.1
    rw [← hlast_eq, ← hs10.2.2.2.2.2.1]
    have hne := hs10.2.2.2.1
    have hgl : ∀ {l : List ℕ} (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
      intro l hl
      cases l with
      | nil => exact absurd rfl hl
      | cons x xs =>
        induction xs generalizing x with
        | nil => rfl
        | cons y ys ih => exact ih y (by simp)
    rw [hgl hne]; exact List.getLast_mem hne
  have hon_r0 : onP01 r0 = true := by simp [onP01, hr0_in_w10]
  wr_set w2m := bfsWalkUp parV parE onP01 B.length r2
  have hs2m := bfsWalkUp_spec hT onP01 hon_r0 B.length r2 hr2 hd2
  wr_set m := w2m.2.2
  have hm_lt : m < B.length := hs2m.1
  have hm_in_w10 : m ∈ w10.1 := of_decide_eq_true hs2m.2.1
  have hm_dist : dist.getD m 0 ≤ B.length := by
    have := (hs10.2.2.2.2.2.2.2.2.1 m hm_in_w10).2.2; wr_omega
  wr_set w1m := bfsWalkUp parV parE (· == m) B.length r1
  have h1m_to := bfsWalkUp_to_mem hT (· == r0) (by simp) B.length r1 hr1 hd1 m hm_in_w10 B.length hd1
  have hw1m_eq : w1m = bfsWalkUp parV parE (fun x => (x == m) || (x == r0)) B.length r1 := by
    have hgen : ∀ (fuel cur : ℕ), cur < B.length → dist.getD cur 0 ≤ fuel →
        (bfsWalkUp parV parE (· == m) fuel cur).2.2 = m →
        (∀ x ∈ (bfsWalkUp parV parE (· == m) fuel cur).1, x ≠ m → dist.getD m 0 < dist.getD x 0) →
        bfsWalkUp parV parE (· == m) fuel cur =
          bfsWalkUp parV parE (fun x => (x == m) || (x == r0)) fuel cur := by
      intro fuel
      induction fuel with
      | zero => intro cur _ _ _ _; rfl
      | succ fuel ih =>
        intro cur hcur hdist hreach hgt
        by_cases hcm : cur = m
        · subst cur; simp [bfsWalkUp]
        · have hne_r0 : cur ≠ r0 := by
            intro h
            have h1 : (cur == m) = false := beq_eq_false_iff_ne.mpr hcm
            have hcur_mem : cur ∈ (bfsWalkUp parV parE (· == m) (fuel + 1) cur).1 := by
              simp [bfsWalkUp, h1]
            have hgt0 := hgt cur hcur_mem hcm
            rw [h] at hgt0
            have hz := hT.2.2.2.2.2.2.2.2.1; wr_omega
          have h1 : (cur == m) = false := beq_eq_false_iff_ne.mpr hcm
          have h2 : (cur == r0) = false := beq_eq_false_iff_ne.mpr hne_r0
          obtain ⟨hp_lt, hp_dist, _, _⟩ := hT.2.2.2.2.2.2.2.2.2.2 cur hcur hne_r0
          simp only [bfsWalkUp, h1, h2, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hreach hgt ⊢
          have hrec := ih (parV.getD cur 0) hp_lt (by wr_omega) hreach
            (fun x hx hxm => hgt x (List.mem_cons_of_mem _ hx) hxm)
          rw [hrec]
    exact hgen B.length r1 hr1 hd1 h1m_to.1 h1m_to.2.2
  have hs1m_raw := bfsWalkUp_spec hT (fun x => (x == m) || (x == r0)) (by simp) B.length r1 hr1 hd1
  rw [← hw1m_eq] at hs1m_raw
  wr_set wm0 := bfsWalkUp parV parE (· == r0) B.length m
  have hsm0 := bfsWalkUp_spec hT (· == r0) (by simp) B.length m hm_lt hm_dist
  have hsm0_end : wm0.2.2 = r0 := beq_iff_eq.mp hsm0.2.1
  have hwm0_sub_w10 : ∀ x ∈ wm0.1, x ∈ w10.1 := by
    have hgen : ∀ (fuel cur : ℕ), cur < B.length → dist.getD cur 0 ≤ fuel →
        ∀ z ∈ (bfsWalkUp parV parE (· == r0) fuel cur).1,
        ∀ (f2 : ℕ), dist.getD z 0 ≤ f2 →
          ∀ x ∈ (bfsWalkUp parV parE (· == r0) f2 z).1,
            x ∈ (bfsWalkUp parV parE (· == r0) fuel cur).1 := by
      intro fuel
      induction fuel with
      | zero =>
        intro cur hcur hdist z hz f2 hf2 x hx
        have hcur0 : cur = r0 := (isBranchBfsTree_dist_eq_zero hT hcur).mp (by wr_omega)
        subst cur
        simp only [bfsWalkUp, List.mem_singleton] at hz; subst z
        cases f2 with
        | zero => simpa [bfsWalkUp] using hx
        | succ f2 => simpa [bfsWalkUp] using hx
      | succ fuel ih =>
        intro cur hcur hdist z hz f2 hf2 x hx
        by_cases hcr : cur = r0
        · subst cur
          simp only [bfsWalkUp, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hz ⊢
          subst z
          cases f2 with
          | zero => simpa [bfsWalkUp] using hx
          | succ f2 => simpa [bfsWalkUp] using hx
        · have hbf : (cur == r0) = false := beq_eq_false_iff_ne.mpr hcr
          obtain ⟨hp_lt, hp_dist, _, _⟩ := hT.2.2.2.2.2.2.2.2.2.2 cur hcur hcr
          simp only [bfsWalkUp, hbf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hz ⊢
          rcases hz with hzc | hz'
          · subst z
            cases f2 with
            | zero => have := (isBranchBfsTree_dist_eq_zero hT hcur).mp (by wr_omega); exact absurd this hcr
            | succ f2 =>
              simp only [bfsWalkUp, hbf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact Or.inl rfl
              · right
                have hp_mem : parV.getD cur 0 ∈ (bfsWalkUp parV parE (· == r0) fuel (parV.getD cur 0)).1 := by
                  have hne := (bfsWalkUp_spec hT (· == r0) (by simp) fuel (parV.getD cur 0) hp_lt (by wr_omega)).2.2.2.1
                  have hhd := (bfsWalkUp_spec hT (· == r0) (by simp) fuel (parV.getD cur 0) hp_lt (by wr_omega)).2.2.2.2.1
                  cases h : (bfsWalkUp parV parE (· == r0) fuel (parV.getD cur 0)).1 with
                  | nil => exact absurd h hne
                  | cons a as => rw [h] at hhd; simp at hhd; subst a; exact List.mem_cons_self ..
                exact ih (parV.getD cur 0) hp_lt (by wr_omega) (parV.getD cur 0) hp_mem f2 (by wr_omega) x hx'
          · exact Or.inr (ih (parV.getD cur 0) hp_lt (by wr_omega) z hz' f2 hf2 x hx)
    exact hgen B.length r1 hr1 hd1 m hm_in_w10 B.length hm_dist
  have hwm0_lt : ∀ x ∈ wm0.1, x ≠ m → dist.getD x 0 < dist.getD m 0 := by
    intro x hx hxm
    have hle := (hsm0.2.2.2.2.2.2.2.2.1 x hx).2.2
    by_cases hmr : m = r0
    · have hlen : wm0.1.length = 1 := by
        have h1 := hsm0.2.2.2.2.2.2.2.1
        change wm0.1.length = dist.getD m 0 - dist.getD wm0.2.2 0 + 1 at h1
        rw [hsm0_end, ← hmr] at h1; wr_omega
      cases h : wm0.1 with
      | nil => exact absurd h hsm0.2.2.2.1
      | cons a as =>
        simp only [h, List.length_cons] at hlen
        have has : as = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
        subst has
        have ha : a = m := by
          have h1 := hsm0.2.2.2.2.1
          change wm0.1.headD 0 = m at h1
          rw [h] at h1; exact h1
        rw [h, List.mem_singleton] at hx; exact absurd (hx.trans ha) hxm
    · have hbf : (m == r0) = false := beq_eq_false_iff_ne.mpr hmr
      obtain ⟨hp_lt, hp_dist, _, _⟩ := hT.2.2.2.2.2.2.2.2.2.2 m hm_lt hmr
      obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (by wr_omega : B.length ≠ 0)
      have hspec_p := bfsWalkUp_spec hT (· == r0) (by simp) f (parV.getD m 0) hp_lt (by wr_omega)
      have hx' : x ∈ (bfsWalkUp parV parE (· == r0) f (parV.getD m 0)).1 := by
        have hwm : wm0 = bfsWalkUp parV parE (· == r0) (f + 1) m := by dsimp only [wm0]; rw [hf]
        rw [hwm] at hx
        simp only [bfsWalkUp, hbf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
        exact hx.resolve_left hxm
      have := (hspec_p.2.2.2.2.2.2.2.2.1 x hx').2.2; wr_omega
  -- Helper: recover unique local index from `v = B.getD x 0` (`x < B.length`).
  have hB_inj : ∀ x y, x < B.length → y < B.length → B.getD x 0 = B.getD y 0 → x = y := by
    intro x y hx hy heq
    rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy] at heq
    exact (List.Nodup.getElem_inj_iff hT.1).mp heq
  -- Prove `reversePath` helper for `arm1` and `arm2`.
  have hrev_ok : ∀ {P : Path}, P.IsPathIn J {v | v < J.n} {e | e < J.m} →
      (reversePath P).IsPathIn J {v | v < J.n} {e | e < J.m} ∧
      (reversePath P).first = P.last ∧
      (reversePath P).last = P.first ∧
      (∀ v, v ∈ (reversePath P).verts ↔ v ∈ P.verts) := by
    intro P hP
    have hlen : P.edges.length + 1 = P.verts.length := hP.2.2.1
    refine ⟨⟨by simp [reversePath, hP.1], List.nodup_reverse.mpr hP.2.1,
        by simp [reversePath, hlen], fun v hv => hP.2.2.2.1 v (List.mem_reverse.mp hv), ?_⟩,
      ?_, ?_, fun v => List.mem_reverse⟩
    · intro i
      have hi : i.1 < P.edges.length := by simpa [reversePath] using i.2
      let k : ℕ := P.edges.length - 1 - i.1
      have hk : k < P.edges.length := by wr_omega
      obtain ⟨hlt, heE, hj⟩ := hP.2.2.2.2 ⟨k, hk⟩
      have hedge_eq : (reversePath P).edges[i] = P.edges[k]'hk := by
        change (reversePath P).edges[i.1]'i.2 = P.edges[k]'hk
        simp only [reversePath, List.getElem_reverse]; congr 1
      refine ⟨hedge_eq.symm ▸ hlt, hedge_eq.symm ▸ heE, ?_⟩
      have h1 : (reversePath P).verts.getD i.1 0 = P.verts.getD (k + 1) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [reversePath]; wr_omega),
          List.getD_eq_getElem _ _ (by wr_omega)]
        simp only [reversePath, List.getElem_reverse]; congr 1; wr_omega
      have h2 : (reversePath P).verts.getD (i.1 + 1) 0 = P.verts.getD k 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [reversePath]; wr_omega),
          List.getD_eq_getElem _ _ (by wr_omega)]
        simp only [reversePath, List.getElem_reverse]; congr 1; wr_omega
      rw [h1, h2]
      have hjeq : J.edge ⟨(reversePath P).edges[i], hedge_eq.symm ▸ hlt⟩ = J.edge ⟨P.edges[k]'hk, hlt⟩ := by
        congr 1; exact Fin.ext hedge_eq
      rw [hjeq]; exact Or.symm hj
    · simp only [Path.first, Path.last, reversePath]
      have hneR : P.verts.reverse ≠ [] := by simp [hP.1]
      have hhd : ∀ {l : List ℕ} (hl : l ≠ []), l.headD 0 = l.head hl := by
        intro l hl; cases l with | nil => exact absurd rfl hl | cons _ _ => rfl
      have hgl : ∀ {l : List ℕ} (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
        intro l hl
        cases l with
        | nil => exact absurd rfl hl
        | cons a xs =>
          induction xs generalizing a with
          | nil => rfl
          | cons b ys ih => exact ih b (by simp)
      rw [hhd hneR, List.head_reverse, hgl hP.1]
    · simp only [Path.first, Path.last, reversePath]
      have hneR : P.verts.reverse ≠ [] := by simp [hP.1]
      have hhd : ∀ {l : List ℕ} (hl : l ≠ []), l.headD 0 = l.head hl := by
        intro l hl; cases l with | nil => exact absurd rfl hl | cons _ _ => rfl
      have hgl : ∀ {l : List ℕ} (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
        intro l hl
        cases l with
        | nil => exact absurd rfl hl
        | cons a xs =>
          induction xs generalizing a with
          | nil => rfl
          | cons b ys ih => exact ih b (by simp)
      rw [hgl hneR, List.getLast_reverse, hhd hP.1]
  have hrev1 := hrev_ok hs1m_raw.2.2.2.2.2.2.2.2.2.2.2.1
  have hrev2 := hrev_ok hs2m.2.2.2.2.2.2.2.2.2.2.2.1
  have hBm : B.getD m 0 ∈ B.toFinset := by
    rw [List.getD_eq_getElem _ _ hm_lt]; exact List.mem_toFinset.mpr (List.getElem_mem hm_lt)
  refine ⟨hm_lt, hBm,
    ⟨hsm0.2.2.2.2.2.2.2.2.2.2.2.1, hsm0.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hsm0.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsm0_end], hsm0.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hrev1.1, by rw [hrev1.2.1, hs1m_raw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1m_to.1],
      by rw [hrev1.2.2.1, hs1m_raw.2.2.2.2.2.2.2.2.2.2.2.2.1],
      fun v hv => hs1m_raw.2.2.2.2.2.2.2.2.2.2.2.2.2.2 v ((hrev1.2.2.2 v).mp hv)⟩,
    ⟨hrev2.1, by rw [hrev2.2.1, hs2m.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
      by rw [hrev2.2.2.1, hs2m.2.2.2.2.2.2.2.2.2.2.2.2.1],
      fun v hv => hs2m.2.2.2.2.2.2.2.2.2.2.2.2.2.2 v ((hrev2.2.2.2 v).mp hv)⟩,
    ?_, ?_, ?_⟩
  · -- `arm0 ∩ arm1 = {B[m]}`: `arm0 \ {m}` has `dist < dist[m]`, `arm1 \ {m}` has `dist > dist[m]`.
    intro v hv0 hv1
    rcases List.mem_map.mp hv0 with ⟨x, hx0, rfl⟩
    rcases List.mem_map.mp ((hrev1.2.2.2 _).mp hv1) with ⟨y, hy1, heq⟩
    have hx_lt := (hsm0.2.2.2.2.2.2.2.2.1 x hx0).1
    have hy_lt := (hs1m_raw.2.2.2.2.2.2.2.2.1 y hy1).1
    have hxy : x = y := hB_inj x y hx_lt hy_lt heq.symm
    subst hxy
    by_contra hne
    have hxm : x ≠ m := fun h => hne (by rw [h])
    have hlt := hwm0_lt x hx0 hxm
    have hgt := h1m_to.2.2 x hy1 hxm
    wr_omega
  · -- `arm0 ∩ arm2 = {B[m]}`: `arm0 ⊆ w10` (`onP01 = true`), `arm2 \ {m}` has `onP01 = false`.
    intro v hv0 hv2
    rcases List.mem_map.mp hv0 with ⟨x, hx0, rfl⟩
    rcases List.mem_map.mp ((hrev2.2.2.2 _).mp hv2) with ⟨y, hy2, heq⟩
    have hx_lt := (hsm0.2.2.2.2.2.2.2.2.1 x hx0).1
    have hy_lt := (hs2m.2.2.2.2.2.2.2.2.1 y hy2).1
    have hxy : x = y := hB_inj x y hx_lt hy_lt heq.symm
    subst hxy
    by_contra hne
    have hxm : x ≠ m := fun h => hne (by rw [h])
    have hfalse := (hs2m.2.2.2.2.2.2.2.2.2.1 x hy2 hxm).1
    have htrue : onP01 x = true := by simp [onP01, hwm0_sub_w10 x hx0]
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  · -- `arm1 ∩ arm2 = {B[m]}`: `arm1 ⊆ w10` (`onP01 = true`), `arm2 \ {m}` has `onP01 = false`.
    intro v hv1 hv2
    rcases List.mem_map.mp ((hrev1.2.2.2 _).mp hv1) with ⟨x, hx1, rfl⟩
    rcases List.mem_map.mp ((hrev2.2.2.2 _).mp hv2) with ⟨y, hy2, heq⟩
    have hx_lt := (hs1m_raw.2.2.2.2.2.2.2.2.1 x hx1).1
    have hy_lt := (hs2m.2.2.2.2.2.2.2.2.1 y hy2).1
    have hxy : x = y := hB_inj x y hx_lt hy_lt heq.symm
    subst hxy
    by_contra hne
    have hxm : x ≠ m := fun h => hne (by rw [h])
    have hfalse := (hs2m.2.2.2.2.2.2.2.2.2.1 x hy2 hxm).1
    have htrue : onP01 x = true := by dsimp [onP01]; exact decide_eq_true (h1m_to.2.1 x hx1)
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse

/-- Every vertex in a completed `IsBranchBfsTree` has `dist[x] < B.length` (since walking up from
`x` along `parV` visits `dist[x] + 1` distinct vertices of `B`). -/
theorem isBranchBfsTree_dist_lt {J : Graph} {B : List ℕ} {r0 : ℕ}
    {vis dist parV parE : List ℕ} (hT : IsBranchBfsTree J B r0 vis dist parV parE)
    {x : ℕ} (hx : x < B.length) : dist.getD x 0 < B.length := by
  have hspec := bfsWalkUp_spec hT (· == r0) (by simp) (dist.getD x 0) x hx le_rfl
  have hend : (bfsWalkUp parV parE (· == r0) (dist.getD x 0) x).2.2 = r0 :=
    beq_iff_eq.mp hspec.2.1
  have hlen : (bfsWalkUp parV parE (· == r0) (dist.getD x 0) x).1.length = dist.getD x 0 + 1 := by
    have := hspec.2.2.2.2.2.2.2.1
    rw [hend, hT.2.2.2.2.2.2.2.2.1] at this; wr_omega
  have hnd := hspec.2.2.2.2.2.2.2.2.2.2.1
  have hsub : (bfsWalkUp parV parE (· == r0) (dist.getD x 0) x).1.toFinset ⊆ Finset.range B.length :=
    fun y hy => Finset.mem_range.mpr (hspec.2.2.2.2.2.2.2.2.1 y (List.mem_toFinset.mp hy)).1
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range, hlen] at hcard
  wr_omega

/-- If a BFS on the connected branch tree `((branchTreeGraph J T).induce B)` starting from `r0`
finishes with every visited vertex's tree-neighbors also visited, then EVERY vertex `x < B.length`
is visited (`vis[x] = 1`). -/
theorem bfs_all_visited_of_connected {J : Graph} {B T : List ℕ}
    (hB_nd : B.Nodup) (hconn : ((branchTreeGraph J T).induce (B.toFinset : Set ℕ)).Connected)
    {r0 : ℕ} (hr0 : r0 < B.length) {vis : List ℕ}
    (hvis_r0 : vis.getD r0 0 = 1)
    (hclosed : ∀ x < B.length, vis.getD x 0 = 1 →
      ∀ eid ∈ T, ∀ (heid_lt : eid < J.m),
        ∀ y < B.length, Joins (J.edge ⟨eid, heid_lt⟩) (B.getD x 0) (B.getD y 0) →
          vis.getD y 0 = 1) :
    ∀ x < B.length, vis.getD x 0 = 1 := by
  intro x hx
  have hmem : ∀ z (hz : z < B.length), B.getD z 0 ∈ (B.toFinset : Set ℕ) := fun z hz => by
    rw [List.getD_eq_getElem _ _ hz]; exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem hz))
  obtain ⟨w⟩ := hconn.preconnected ⟨B.getD r0 0, hmem r0 hr0⟩ ⟨B.getD x 0, hmem x hx⟩
  suffices ∀ {a b : {v : ℕ // v ∈ (B.toFinset : Set ℕ)}}
      (_ : ((branchTreeGraph J T).induce (B.toFinset : Set ℕ)).Walk a b)
      (ia : ℕ) (hia : ia < B.length) (_ : B.getD ia 0 = a.1) (_ : vis.getD ia 0 = 1)
      (ib : ℕ) (hib : ib < B.length) (_ : B.getD ib 0 = b.1), vis.getD ib 0 = 1 from
    this w r0 hr0 rfl hvis_r0 x hx rfl
  intro a b w
  induction w with
  | nil =>
    intro ia hia ha hvis ib hib hb
    have heq : ia = ib := by
      have h1 : B[ia]'hia = B[ib]'hib := by
        rw [← List.getD_eq_getElem _ _ hia, ← List.getD_eq_getElem _ _ hib, ha, hb]
      exact (List.Nodup.getElem_inj_iff hB_nd).mp h1
    exact heq ▸ hvis
  | @cons a c b hac w' ih =>
    intro ia hia ha hvis ib hib hb
    obtain ⟨_, eid, heidT, heid_lt, hj⟩ := hac
    have hc_mem : c.1 ∈ B := List.mem_toFinset.mp (Finset.mem_coe.mp c.2)
    obtain ⟨ic, hic, hget_c⟩ := List.mem_iff_getElem.mp hc_mem
    have hc_getD : B.getD ic 0 = c.1 := (List.getD_eq_getElem _ _ hic).trans hget_c
    have hvis_ic : vis.getD ic 0 = 1 := by
      refine hclosed ia hia hvis eid heidT heid_lt ic hic ?_
      rw [ha, hc_getD]
      rwa [List.getD_eq_getElem _ _ heid_lt] at hj
    exact ih ic hic hc_getD hvis_ic ib hib hb

/-! ## 5. Wall encoding output capacity bound -/

/-- Upper bound on `(wallOfBranchArms Q medOf joinId arm1 arm2).encode.length`. -/
def wallOutCap (n Q : ℕ) : ℕ :=
  6 * n + 8 * Q * Q + 4

/-- Static upper bound on the encoded length of `wallOfBranchArms` when every arm is a duplicate-free
path inside its branch `B_u`. -/
theorem wallOfBranchArms_encode_length_le {J : Graph} {Z : List ℕ} {Q : ℕ} (hQ : 2 ≤ Q)
    {R : ConcreteRow} (hRg : R.graph = grid (2 * Q) (2 * Q))
    {W_row : RowWitness} (hW : W_row.IsValid J Z R)
    (medOf : Fin (2 * Q * Q) → ℕ)
    (joinId : Fin (elemWallEdgePairs Q).length → ℕ)
    (arm1 arm2 : Fin (elemWallEdgePairs Q).length → Path)
    (harm1_ok : ∀ k : Fin (elemWallEdgePairs Q).length,
      (arm1 k).verts.Nodup ∧ (arm1 k).edges.length + 1 = (arm1 k).verts.length ∧
      ∀ v ∈ (arm1 k).verts, v ∈ (W_row.branches.getD (elemWallEdgePairs Q)[k].1 []).toFinset)
    (harm2_ok : ∀ k : Fin (elemWallEdgePairs Q).length,
      (arm2 k).verts.Nodup ∧ (arm2 k).edges.length + 1 = (arm2 k).verts.length ∧
      ∀ v ∈ (arm2 k).verts, v ∈ (W_row.branches.getD (elemWallEdgePairs Q)[k].2 []).toFinset) :
    (wallOfBranchArms Q medOf joinId arm1 arm2).encode.length ≤ wallOutCap J.n Q := by
  have hRn : R.graph.n = (2 * Q) * (2 * Q) := by rw [hRg]; rfl
  have h2QQ_le : 2 * Q * Q ≤ R.graph.n := by rw [hRn]; wr_nlinarith
  have hwE_le : (elemWallEdgePairs Q).length ≤ 3 * Q * Q := elemWallEdgePairs_length_le_3QQ Q
  have hsum_B : ∑ u ∈ Finset.range (2 * Q * Q), (W_row.branches.getD u []).length ≤ J.n :=
    rowWitness_sum_branches_le hW h2QQ_le
  -- Bound each arm's vertex count by its branch size.
  have harm1_le : ∀ k : Fin (elemWallEdgePairs Q).length,
      (arm1 k).verts.length ≤ (W_row.branches.getD (elemWallEdgePairs Q)[k].1 []).length := fun k => by
    have hok := harm1_ok k
    have hsub : (arm1 k).verts.toFinset ⊆ (W_row.branches.getD (elemWallEdgePairs Q)[k].1 []).toFinset :=
      fun v hv => hok.2.2 v (List.mem_toFinset.mp hv)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hok.1] at hcard
    exact hcard.trans (List.toFinset_card_le _)
  have harm2_le : ∀ k : Fin (elemWallEdgePairs Q).length,
      (arm2 k).verts.length ≤ (W_row.branches.getD (elemWallEdgePairs Q)[k].2 []).length := fun k => by
    have hok := harm2_ok k
    have hsub : (arm2 k).verts.toFinset ⊆ (W_row.branches.getD (elemWallEdgePairs Q)[k].2 []).toFinset :=
      fun v hv => hok.2.2 v (List.mem_toFinset.mp hv)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hok.1] at hcard
    exact hcard.trans (List.toFinset_card_le _)
  -- Double-counting: each `u < 2 * Q * Q` appears as endpoint of at most 3 wall edges!
  have hsum_arms :
      ∑ k : Fin (elemWallEdgePairs Q).length,
        ((arm1 k).verts.length + (arm2 k).verts.length) ≤ 3 * J.n := by
    have h1 : ∑ k : Fin (elemWallEdgePairs Q).length,
        ((arm1 k).verts.length + (arm2 k).verts.length) ≤
        ∑ k : Fin (elemWallEdgePairs Q).length,
          ((W_row.branches.getD (elemWallEdgePairs Q)[k].1 []).length +
           (W_row.branches.getD (elemWallEdgePairs Q)[k].2 []).length) :=
      Finset.sum_le_sum fun k _ => Nat.add_le_add (harm1_le k) (harm2_le k)
    refine h1.trans ?_
    let bLen (u : ℕ) : ℕ := (W_row.branches.getD u []).length
    -- For each `k`, its two endpoints are distinct `< 2 * Q * Q`.
    have hsplit : ∑ k : Fin (elemWallEdgePairs Q).length,
        (bLen (elemWallEdgePairs Q)[k].1 + bLen (elemWallEdgePairs Q)[k].2) =
        ∑ u ∈ Finset.range (2 * Q * Q),
          (((Finset.univ : Finset (Fin (elemWallEdgePairs Q).length)).filter fun k =>
              (elemWallEdgePairs Q)[k].1 = u ∨ (elemWallEdgePairs Q)[k].2 = u).card * bLen u) := by
      have hrhs : ∀ u ∈ Finset.range (2 * Q * Q),
          (((Finset.univ : Finset (Fin (elemWallEdgePairs Q).length)).filter fun k =>
              (elemWallEdgePairs Q)[k].1 = u ∨ (elemWallEdgePairs Q)[k].2 = u).card * bLen u) =
          ∑ k : Fin (elemWallEdgePairs Q).length,
            if (elemWallEdgePairs Q)[k].1 = u ∨ (elemWallEdgePairs Q)[k].2 = u then bLen u else 0 := by
        intro u _
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      rw [Finset.sum_congr rfl hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hlt := elemWallEdgePairs_lt_2QQ k
      have hne : (elemWallEdgePairs Q)[k].1 ≠ (elemWallEdgePairs Q)[k].2 :=
        ne_of_lt (elemWallEdgePairs_lt (List.getElem_mem k.2))
      have hpair : (Finset.range (2 * Q * Q)).filter
          (fun u => (elemWallEdgePairs Q)[k].1 = u ∨ (elemWallEdgePairs Q)[k].2 = u) =
          {(elemWallEdgePairs Q)[k].1, (elemWallEdgePairs Q)[k].2} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h | h⟩; exact Or.inl h.symm; exact Or.inr h.symm
        · rintro (rfl | rfl); exact ⟨hlt.1, Or.inl rfl⟩; exact ⟨hlt.2, Or.inr rfl⟩
      rw [← Finset.sum_filter, hpair, Finset.sum_pair hne]
    have hdeg_le : ∀ u,
        ((Finset.univ : Finset (Fin (elemWallEdgePairs Q).length)).filter fun k =>
            (elemWallEdgePairs Q)[k].1 = u ∨ (elemWallEdgePairs Q)[k].2 = u).card ≤ 3 := by
      intro u
      have hdeg := elemWall_deg_le_three hQ u
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)] at hdeg
      refine le_trans (Finset.card_le_card fun k hk => ?_) hdeg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.or_eq_true, beq_iff_eq]
      exact hk
    rw [hsplit]
    have hst1 : ∑ u ∈ Finset.range (2 * Q * Q),
          (((Finset.univ : Finset (Fin (elemWallEdgePairs Q).length)).filter fun k =>
              (elemWallEdgePairs Q)[k].1 = u ∨ (elemWallEdgePairs Q)[k].2 = u).card * bLen u) ≤
        ∑ u ∈ Finset.range (2 * Q * Q), 3 * bLen u :=
      Finset.sum_le_sum fun u _ => Nat.mul_le_mul_right _ (hdeg_le u)
    have hst2 : ∑ u ∈ Finset.range (2 * Q * Q), 3 * bLen u =
        3 * ∑ u ∈ Finset.range (2 * Q * Q), bLen u := (Finset.mul_sum _ _ _).symm
    exact hst1.trans (hst2.le.trans (Nat.mul_le_mul_left 3 hsum_B))
  -- Compute `(wallOfBranchArms ...).encode.length`.
  simp only [LabelledWall.encode, wallOfBranchArms, encList, List.length_cons,
    List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
  have hflat : ((List.finRange (elemWallEdgePairs Q).length).map fun k =>
      (Path.encode (joinPaths (arm1 k) (joinId k) (reversePath (arm2 k)))).length).sum ≤
      2 * (elemWallEdgePairs Q).length + 2 * (3 * J.n) := by
    have hsum_eq : ∀ {α : Type} (l : List α) (f : α → ℕ),
        (l.map f).sum = ∑ i : Fin l.length, f (l[i]) := by
      intro α l f
      induction l with
      | nil => simp
      | cons a xs ih =>
        rw [List.map_cons, List.sum_cons, ih]
        symm
        simpa using Fin.sum_univ_succ (n := xs.length) (fun i : Fin (xs.length + 1) => f ((a :: xs)[i]))
    rw [hsum_eq (List.finRange (elemWallEdgePairs Q).length) _]
    have hterm : ∀ i : Fin (List.finRange (elemWallEdgePairs Q).length).length,
        (Path.encode (joinPaths (arm1 ((List.finRange _)[i])) (joinId ((List.finRange _)[i]))
          (reversePath (arm2 ((List.finRange _)[i]))))).length ≤
        2 + 2 * ((arm1 ((List.finRange _)[i])).verts.length +
                 (arm2 ((List.finRange _)[i])).verts.length) := by
      intro i
      let k := (List.finRange (elemWallEdgePairs Q).length)[i]
      have h1 := (harm1_ok k).2.1
      have h2 := (harm2_ok k).2.1
      simp only [Path.encode, joinPaths, reversePath, encList, List.length_append,
        List.length_cons, List.length_reverse]
      dsimp only [k] at h1 h2
      wr_omega
    have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    refine hle.trans ?_
    have heq_s : ∑ i : Fin (List.finRange (elemWallEdgePairs Q).length).length,
        ((arm1 ((List.finRange _)[i])).verts.length +
         (arm2 ((List.finRange _)[i])).verts.length) =
        ∑ k : Fin (elemWallEdgePairs Q).length,
          ((arm1 k).verts.length + (arm2 k).verts.length) := by
      refine Fintype.sum_equiv (finCongr (List.length_finRange)) _ _ fun i => ?_
      simp [List.getElem_finRange]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.mul_comm _ 2, ← Finset.mul_sum, heq_s, List.length_finRange]
    wr_omega
  rw [List.map_map]
  dsimp only [Function.comp_def]
  unfold wallOutCap
  have h8 : 8 * Q * Q = 2 * Q * Q + 2 * (3 * Q * Q) := by ring
  wr_omega

end MinorDecomp
