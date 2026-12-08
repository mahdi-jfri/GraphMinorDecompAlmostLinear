module

public import MinorDecomp.Dyn.WramPrefixEngine
public import MinorDecomp.Dyn.WramHeightImprove
public import MinorDecomp.Dyn.DynamicTD

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Deterministic Word-RAM Dynamic Tree Decomposition Operations (E2)

Implements and verifies the deterministic Word-RAM dynamic tree decomposition procedures for
`[Dyn2023, §6–§7]` (one parameter-free `Module String` for all `k, numColors, B, n, cap`):

* `tdInitEmptyTree` (`O(n + 1)`): initializes the balanced heap-indexed binary singleton tree
  decomposition of `(⊥, Finset.range n)` (`par`, `left`, `right`, `bagLen`, `bag`, `dep`, `top`).
* `tdInitEmptyStats` (`O(m + 1)`): bottom-up reverse sweep computing `height`, `size`, `cmpsize`.
* `tdPathToRoot` (`O(dep[u] + 1)`): walks `parent` from `u` to root, producing the bottom-up
  root path `[u, parent u, ..., root]`.
* `tdCheckSharedBag` (`O(B + 1)`): decides whether `u, v` share a bag in `D` via `clIdxOf` on the
  deeper of `top[u]`, `top[v]`, paired with the combinatorial equivalence
  `sharedBag_iff_mem_deeper_top`.
* `tdClearEdge` (`O(B + 1)`): removes `(u, v)` from `edgeMat[topEdgeNode(u, v)]` via `clIdxOf`,
  mirroring `tdPlaceEdge`.
* `tdFlipVertexColor` (`O(1)`): toggles colour bit `col` of `vcol[u]` via `1 <<< col` and `^^^`.
* `tdGetUnbalancedLoop` (`O(|W| + 1)`): iterative worklist driver calling `hiLongestPath` and
  `hiFilterPush` (`heightImproveMod`) to compute the unbalanced prefix `W` (`[Dyn2023, §6]`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

section WramDynTDHelpers

private lemma block_pop_one_dt (p k : ℕ) (h : 0 < k) :
    Assn.block p k = (⨆ v : ℕ, Assn.list p [v]) * Assn.block (p + 1) (k - 1) := by
  have hk : k = 1 + (k - 1) := by wr_omega
  conv_lhs => rw [hk, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp only [hl, Assn.pure_true, one_mul]; exact le_iSup (fun v : ℕ => Assn.list p [v]) a
        | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

/-! ### Heap-indexed complete binary tree model for `tdInitEmptyTree` -/

/-- Depth of node `i` in the 0-indexed complete binary heap (`parent(i) = (i - 1) / 2`). -/
def heapDep (i : ℕ) : ℕ :=
  if h : i = 0 then 0 else heapDep ((i - 1) / 2) + 1
termination_by i
decreasing_by wr_omega

lemma heapDep_zero : heapDep 0 = 0 := by rw [heapDep]; simp

lemma heapDep_succ (i : ℕ) (hi : 0 < i) : heapDep i = heapDep ((i - 1) / 2) + 1 := by
  rw [heapDep]; simp [show i ≠ 0 by wr_omega]

lemma heapDep_eq_log (i : ℕ) : heapDep i = Nat.log 2 (i + 1) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h0 : i = 0
    · subst h0; simp [heapDep_zero]
    · rw [heapDep_succ i (by wr_omega), ih ((i - 1) / 2) (by wr_omega)]
      have hdiv : (i + 1) / 2 = (i - 1) / 2 + 1 := by wr_omega
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by wr_omega : 2 ≤ i + 1), hdiv]

/-- Height of node `i` in the 0-indexed complete binary heap on `m` nodes. -/
def heapHeight (m i : ℕ) : ℕ :=
  if h : i < m then
    1 + max (if 2 * i + 1 < m then heapHeight m (2 * i + 1) else 0)
            (if 2 * i + 2 < m then heapHeight m (2 * i + 2) else 0)
  else 0
termination_by m - i
decreasing_by all_goals wr_omega

/-- Subtree size of node `i` in the 0-indexed complete binary heap on `m` nodes. -/
def heapSize (m i : ℕ) : ℕ :=
  if h : i < m then
    1 + (if 2 * i + 1 < m then heapSize m (2 * i + 1) else 0)
      + (if 2 * i + 2 < m then heapSize m (2 * i + 2) else 0)
  else 0
termination_by m - i
decreasing_by all_goals wr_omega

/-- Subtree component size of node `i` in the singleton heap tree (`n = 0` gives 0, `n > 0` gives `heapSize`). -/
def heapCmp (n m i : ℕ) : ℕ :=
  if n = 0 then 0 else heapSize m i

/-- Subtree nodes of `i` in the 0-indexed complete binary heap on `m` nodes. -/
def heapNodes (m i : ℕ) : Finset ℕ :=
  if h : i < m then
    insert i ((if 2 * i + 1 < m then heapNodes m (2 * i + 1) else ∅) ∪
              (if 2 * i + 2 < m then heapNodes m (2 * i + 2) else ∅))
  else ∅
termination_by m - i
decreasing_by all_goals wr_omega

lemma heapNodes_subset_range (m i : ℕ) : heapNodes m i ⊆ Finset.range m := by
  induction d : m - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    rw [heapNodes]
    by_cases h1 : i < m
    · simp only [h1, ↓reduceDIte]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_range.mpr h1
      · rcases Finset.mem_union.mp hx' with hl | hr
        · by_cases h2 : 2 * i + 1 < m
          · simp only [h2, ↓reduceIte] at hl
            exact ih (m - (2 * i + 1)) (by wr_omega) (2 * i + 1) rfl hl
          · simp only [h2, ↓reduceIte] at hl; exact absurd hl (Finset.notMem_empty _)
        · by_cases h3 : 2 * i + 2 < m
          · simp only [h3, ↓reduceIte] at hr
            exact ih (m - (2 * i + 2)) (by wr_omega) (2 * i + 2) rfl hr
          · simp only [h3, ↓reduceIte] at hr; exact absurd hr (Finset.notMem_empty _)
    · simp only [h1, ↓reduceDIte]; exact Finset.empty_subset _

lemma heapNodes_ge (m i : ℕ) : ∀ x ∈ heapNodes m i, i ≤ x := by
  induction d : m - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    intro x hx; rw [heapNodes] at hx
    by_cases h1 : i < m
    · simp only [h1, ↓reduceDIte] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · rcases Finset.mem_union.mp hx' with hl | hr
        · by_cases h2 : 2 * i + 1 < m
          · simp only [h2, ↓reduceIte] at hl
            have := ih (m - (2 * i + 1)) (by wr_omega) (2 * i + 1) rfl x hl; wr_omega
          · simp only [h2, ↓reduceIte] at hl; exact absurd hl (Finset.notMem_empty _)
        · by_cases h3 : 2 * i + 2 < m
          · simp only [h3, ↓reduceIte] at hr
            have := ih (m - (2 * i + 2)) (by wr_omega) (2 * i + 2) rfl x hr; wr_omega
          · simp only [h3, ↓reduceIte] at hr; exact absurd hr (Finset.notMem_empty _)
    · simp only [h1, ↓reduceDIte] at hx; exact absurd hx (Finset.notMem_empty _)

lemma heapNodes_child_disj (m i : ℕ) :
    ∀ x, x ∈ heapNodes m (2 * i + 1) → x ∉ heapNodes m (2 * i + 2) := by
  have hpref : ∀ (m j x : ℕ), x ∈ heapNodes m j →
      ∃ k, (x + 1) / 2 ^ k = j + 1 := by
    intro m j
    induction d : m - j using Nat.strongRecOn generalizing j with
    | ind d ih =>
      intro x hx; rw [heapNodes] at hx
      by_cases h1 : j < m
      · simp only [h1, ↓reduceDIte] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨0, by simp⟩
        · rcases Finset.mem_union.mp hx' with hl | hr
          · by_cases h2 : 2 * j + 1 < m
            · simp only [h2, ↓reduceIte] at hl
              obtain ⟨k, hk⟩ := ih (m - (2 * j + 1)) (by wr_omega) (2 * j + 1) rfl x hl
              refine ⟨k + 1, ?_⟩
              rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hk]; wr_omega
            · simp only [h2, ↓reduceIte] at hl; exact absurd hl (Finset.notMem_empty _)
          · by_cases h3 : 2 * j + 2 < m
            · simp only [h3, ↓reduceIte] at hr
              obtain ⟨k, hk⟩ := ih (m - (2 * j + 2)) (by wr_omega) (2 * j + 2) rfl x hr
              refine ⟨k + 1, ?_⟩
              rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hk]; wr_omega
            · simp only [h3, ↓reduceIte] at hr; exact absurd hr (Finset.notMem_empty _)
      · simp only [h1, ↓reduceDIte] at hx; exact absurd hx (Finset.notMem_empty _)
  intro x hx1 hx2
  obtain ⟨k1, hk1⟩ := hpref m (2 * i + 1) x hx1
  obtain ⟨k2, hk2⟩ := hpref m (2 * i + 2) x hx2
  have hlog1 : Nat.log 2 (2 * i + 2) = Nat.log 2 (2 * i + 3) := by
    rw [Nat.log_of_one_lt_of_le (by decide) (by wr_omega : 2 ≤ 2 * i + 2),
        Nat.log_of_one_lt_of_le (by decide) (by wr_omega : 2 ≤ 2 * i + 3)]
    have hdiv : (2 * i + 2) / 2 = (2 * i + 3) / 2 := by wr_omega
    rw [hdiv]
  have hlog_div : ∀ a k, 0 < a / 2 ^ k → Nat.log 2 (a / 2 ^ k) + k = Nat.log 2 a := by
    intro a k; induction k with
    | zero => intro _; simp
    | succ k ihk =>
      intro hpos
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hpos ⊢
      have hge2 : 2 ≤ a / 2 ^ k := by wr_omega
      have h1 := ihk (by wr_omega)
      have h2 := Nat.log_of_one_lt_of_le (by decide : 1 < 2) hge2
      wr_omega
  have hl1 := hlog_div (x + 1) k1 (by wr_omega)
  have hl2 := hlog_div (x + 1) k2 (by wr_omega)
  have h21 : 2 * i + 1 + 1 = 2 * i + 2 := by wr_omega
  have h22 : 2 * i + 2 + 1 = 2 * i + 3 := by wr_omega
  rw [hk1, h21] at hl1; rw [hk2, h22] at hl2
  have hk_eq : k1 = k2 := by wr_omega
  subst k1
  have : 2 * i + 1 + 1 = 2 * i + 2 + 1 := hk1.symm.trans hk2
  wr_omega

lemma heapSize_eq_card (m i : ℕ) : heapSize m i = (heapNodes m i).card := by
  induction d : m - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    rw [heapSize, heapNodes]
    split_ifs with h1 h2 h3
    · have hl := ih (m - (2 * i + 1)) (by wr_omega) (2 * i + 1) rfl
      have hr := ih (m - (2 * i + 2)) (by wr_omega) (2 * i + 2) rfl
      have hnot_i : i ∉ heapNodes m (2 * i + 1) ∪ heapNodes m (2 * i + 2) := by
        intro hm; rcases Finset.mem_union.mp hm with h | h
        · have := heapNodes_ge m (2 * i + 1) i h; wr_omega
        · have := heapNodes_ge m (2 * i + 2) i h; wr_omega
      have hdisj : Disjoint (heapNodes m (2 * i + 1)) (heapNodes m (2 * i + 2)) :=
        Finset.disjoint_left.mpr (heapNodes_child_disj m i)
      rw [Finset.card_insert_of_notMem hnot_i, Finset.card_union_of_disjoint hdisj, hl, hr]; wr_omega
    · have hl := ih (m - (2 * i + 1)) (by wr_omega) (2 * i + 1) rfl
      have hnot_i : i ∉ heapNodes m (2 * i + 1) := fun h => by
        have := heapNodes_ge m (2 * i + 1) i h; wr_omega
      rw [Finset.union_empty, Finset.card_insert_of_notMem hnot_i, hl]; wr_omega
    · wr_omega
    · simp
    · simp

lemma heapHeight_le_size (m i : ℕ) : heapHeight m i ≤ heapSize m i := by
  induction d : m - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    rw [heapHeight, heapSize]
    split_ifs with h1 h2 h3
    · have hl := ih (m - (2 * i + 1)) (by wr_omega) (2 * i + 1) rfl
      have hr := ih (m - (2 * i + 2)) (by wr_omega) (2 * i + 2) rfl; wr_omega
    · have hl := ih (m - (2 * i + 1)) (by wr_omega) (2 * i + 1) rfl; wr_omega
    · wr_omega
    · wr_omega
    · wr_omega

lemma heapSize_le_m (m i : ℕ) : heapSize m i ≤ m := by
  rw [heapSize_eq_card]
  calc (heapNodes m i).card ≤ (Finset.range m).card := Finset.card_le_card (heapNodes_subset_range m i)
    _ = m := Finset.card_range m

lemma heapHeight_le_m (m i : ℕ) : heapHeight m i ≤ m :=
  le_trans (heapHeight_le_size m i) (heapSize_le_m m i)

/-- Combinatorial characterization of whether `u` and `v` share a bag in any valid `RootedTD`:
they share a bag iff the vertex with shallower `topNode` belongs to the bag of the vertex with
deeper `topNode`! -/
theorem sharedBag_iff_mem_deeper_top {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V} (hD : D.IsRootedTD G VG)
    {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG) :
    (∃ t : V, u ∈ D.bag t ∧ v ∈ D.bag t) ↔
      (if D.tree.depth (D.topNode hD hu) < D.tree.depth (D.topNode hD hv)
       then u ∈ D.bag (D.topNode hD hv)
       else v ∈ D.bag (D.topNode hD hu)) := by
  wr_set tu := D.topNode hD hu
  wr_set tv := D.topNode hD hv
  constructor
  · rintro ⟨t, hut, hvt⟩
    have hatu : D.tree.Ancestor tu t := D.topNode_ancestor_of_mem_bag hD hu hut
    have hatv : D.tree.Ancestor tv t := D.topNode_ancestor_of_mem_bag hD hv hvt
    split_ifs with hlt
    · -- `depth tu < depth tv`, so `tu` is a strict ancestor of `tv` on the path to `t`!
      have huv_anc : D.tree.Ancestor tu tv := by
        rcases D.tree.ancestor_total hatu hatv with h1 | h2
        · exact h1
        · have := D.tree.depth_le_of_ancestor h2; wr_omega
      exact D.mem_bag_of_ancestor_of_mem_bag hD hu huv_anc hatv hut
    · -- `depth tv ≤ depth tu`, so `tv` is an ancestor of `tu`!
      have hvu_anc : D.tree.Ancestor tv tu := by
        rcases D.tree.ancestor_total hatu hatv with h1 | h2
        · have hd := D.tree.depth_le_of_ancestor h1
          have heq := D.tree.eq_of_ancestor_of_depth_eq h1 (by wr_omega)
          rw [heq]; exact D.tree.ancestor_refl _
        · exact h2
      exact D.mem_bag_of_ancestor_of_mem_bag hD hv hvu_anc hatu hvt
  · intro h
    split_ifs at h with hlt
    · exact ⟨tv, h, D.topNode_mem_bag hD hv⟩
    · exact ⟨tu, D.topNode_mem_bag hD hu, h⟩

/-- Clearing symmetric entries `(i, j)` and `(j, i)` of a flat `B × B` adjacency matrix. -/
def clearSymAdj (B : ℕ) (adj : List ℕ) (i j : ℕ) : List ℕ :=
  (adj.set (i * B + j) 0).set (j * B + i) 0

lemma clearSymAdj_encodeClAdj {B : ℕ} {H : FinGraph} (_hcan : H.IsCanonical)
    (hcard : H.verts.card ≤ B) {u v : ℕ} (hu : u ∈ H.verts) (hv : v ∈ H.verts) (_huv : u ≠ v) :
    let vs := H.verts.sort (· ≤ ·)
    let i := vs.idxOf u
    let j := vs.idxOf v
    clearSymAdj B (encodeClAdj B H) i j = encodeClAdj B ⟨H.verts, H.edges.erase s(u, v)⟩ := by
  intro vs i j
  classical
  have hvs_len : vs.length = H.verts.card := Finset.length_sort _
  have hi_lt : i < vs.length := List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr hu)
  have hj_lt : j < vs.length := List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr hv)
  have hi_get : vs[i]'hi_lt = u := List.getElem_idxOf hi_lt
  have hj_get : vs[j]'hj_lt = v := List.getElem_idxOf hj_lt
  have hB_pos : 0 < B := by wr_omega
  have hnd : vs.Nodup := Finset.sort_nodup (r := (· ≤ ·)) _
  apply List.ext_getElem
  · simp [clearSymAdj, encodeClAdj_length]
  · intro idx h1 h2
    have hidx : idx < B * B := by simpa [encodeClAdj_length] using h2
    wr_set r := idx / B
    wr_set c := idx % B
    have hr : r < B := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
    have hc : c < B := Nat.mod_lt idx hB_pos
    have hidx_eq : r * B + c = idx := by
      have := Nat.div_add_mod idx B; rw [Nat.mul_comm] at this; exact this
    have hget_rhs : (encodeClAdj B ⟨H.verts, H.edges.erase s(u, v)⟩)[idx]'h2 =
        if r < H.verts.card ∧ c < H.verts.card ∧
            (⟨H.verts, H.edges.erase s(u, v)⟩ : FinGraph).toSimpleGraph.Adj
              (vs.getD r 0) (vs.getD c 0) then 1 else 0 := by
      rw [← List.getD_eq_getElem _ 0 h2, ← hidx_eq, encodeClAdj_getD hr hc]
      by_cases hr_c : r < H.verts.card
      · by_cases hc_c : c < H.verts.card
        · have hr_v : r < vs.length := by wr_omega
          have hc_v : c < vs.length := by wr_omega
          have hgr : vs.getD r 0 = vs[r]'hr_v := List.getD_eq_getElem _ _ hr_v
          have hgc : vs.getD c 0 = vs[c]'hc_v := List.getD_eq_getElem _ _ hc_v
          change (match vs[r]?, vs[c]? with
            | some a, some b => if (⟨H.verts, H.edges.erase s(u, v)⟩ : FinGraph).toSimpleGraph.Adj a b then 1 else 0
            | _, _ => 0) = _
          simp only [List.getElem?_eq_getElem hr_v, List.getElem?_eq_getElem hc_v, hgr, hgc, hr_c, hc_c, true_and]
        · have hc_ge : vs.length ≤ c := by wr_omega
          change (match vs[r]?, vs[c]? with
            | some a, some b => if (⟨H.verts, H.edges.erase s(u, v)⟩ : FinGraph).toSimpleGraph.Adj a b then 1 else 0
            | _, _ => 0) = _
          rw [List.getElem?_eq_none hc_ge]; cases vs[r]? <;> simp [hc_c]
      · have hr_ge : vs.length ≤ r := by wr_omega
        change (match vs[r]?, vs[c]? with
          | some a, some b => if (⟨H.verts, H.edges.erase s(u, v)⟩ : FinGraph).toSimpleGraph.Adj a b then 1 else 0
          | _, _ => 0) = _
        rw [List.getElem?_eq_none hr_ge]; simp [hr_c]
    have hget_lhs0 : (encodeClAdj B H)[idx]'(by rw [encodeClAdj_length]; exact hidx) =
        if r < H.verts.card ∧ c < H.verts.card ∧
            H.toSimpleGraph.Adj (vs.getD r 0) (vs.getD c 0) then 1 else 0 := by
      rw [← List.getD_eq_getElem _ 0 (by rw [encodeClAdj_length]; exact hidx), ← hidx_eq, encodeClAdj_getD hr hc]
      by_cases hr_c : r < H.verts.card
      · by_cases hc_c : c < H.verts.card
        · have hr_v : r < vs.length := by wr_omega
          have hc_v : c < vs.length := by wr_omega
          have hgr : vs.getD r 0 = vs[r]'hr_v := List.getD_eq_getElem _ _ hr_v
          have hgc : vs.getD c 0 = vs[c]'hc_v := List.getD_eq_getElem _ _ hc_v
          change (match vs[r]?, vs[c]? with
            | some a, some b => if H.toSimpleGraph.Adj a b then 1 else 0
            | _, _ => 0) = _
          simp only [List.getElem?_eq_getElem hr_v, List.getElem?_eq_getElem hc_v, hgr, hgc, hr_c, hc_c, true_and]
        · have hc_ge : vs.length ≤ c := by wr_omega
          change (match vs[r]?, vs[c]? with
            | some a, some b => if H.toSimpleGraph.Adj a b then 1 else 0
            | _, _ => 0) = _
          rw [List.getElem?_eq_none hc_ge]; cases vs[r]? <;> simp [hc_c]
      · have hr_ge : vs.length ≤ r := by wr_omega
        change (match vs[r]?, vs[c]? with
          | some a, some b => if H.toSimpleGraph.Adj a b then 1 else 0
          | _, _ => 0) = _
        rw [List.getElem?_eq_none hr_ge]; simp [hr_c]
    rw [hget_rhs]
    dsimp only [clearSymAdj] at h1 ⊢
    by_cases h_ji : j * B + i = idx
    · have hrj : r = j := by
        have := congrArg (· / B) h_ji
        rw [Nat.mul_comm j B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt (by wr_omega : i < B), Nat.add_zero] at this
        exact this.symm
      have hci : c = i := by
        have := congrArg (· % B) h_ji
        rw [Nat.mul_comm j B, Nat.mul_add_mod, Nat.mod_eq_of_lt (by wr_omega : i < B)] at this
        exact this.symm
      rw [List.getElem_set]; simp only [h_ji, ↓reduceIte]
      have hv_r : vs.getD r 0 = v := by rw [hrj, List.getD_eq_getElem _ 0 hj_lt, hj_get]
      have hv_c : vs.getD c 0 = u := by rw [hci, List.getD_eq_getElem _ 0 hi_lt, hi_get]
      rw [hv_r, hv_c]
      simp [FinGraph.toSimpleGraph, Sym2.eq_swap]
    · rw [List.getElem_set]; simp only [h_ji, ↓reduceIte]
      by_cases h_ij : i * B + j = idx
      · have hri : r = i := by
          have := congrArg (· / B) h_ij
          rw [Nat.mul_comm i B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt (by wr_omega : j < B), Nat.add_zero] at this
          exact this.symm
        have hcj : c = j := by
          have := congrArg (· % B) h_ij
          rw [Nat.mul_comm i B, Nat.mul_add_mod, Nat.mod_eq_of_lt (by wr_omega : j < B)] at this
          exact this.symm
        rw [List.getElem_set]; simp only [h_ij, ↓reduceIte]
        have hv_r : vs.getD r 0 = u := by rw [hri, List.getD_eq_getElem _ 0 hi_lt, hi_get]
        have hv_c : vs.getD c 0 = v := by rw [hcj, List.getD_eq_getElem _ 0 hj_lt, hj_get]
        rw [hv_r, hv_c]
        simp [FinGraph.toSimpleGraph]
      · rw [List.getElem_set]; simp only [h_ij, ↓reduceIte, hget_lhs0]
        by_cases hrc : r < H.verts.card ∧ c < H.verts.card
        · have hr_v : r < vs.length := by wr_omega
          have hc_v : c < vs.length := by wr_omega
          have hne_pair : s(vs.getD r 0, vs.getD c 0) ≠ s(u, v) := by
            intro heq
            rw [List.getD_eq_getElem _ 0 hr_v, List.getD_eq_getElem _ 0 hc_v] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rw [← hi_get] at h1'; rw [← hj_get] at h2'
              have hri := (List.Nodup.getElem_inj_iff hnd).mp h1'
              have hcj := (List.Nodup.getElem_inj_iff hnd).mp h2'
              have hrc_eq : r * B + c = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx B
              exact h_ij (by rw [← hri, ← hcj]; exact hrc_eq)
            · rw [← hj_get] at h1'; rw [← hi_get] at h2'
              have hrj := (List.Nodup.getElem_inj_iff hnd).mp h1'
              have hci := (List.Nodup.getElem_inj_iff hnd).mp h2'
              have hrc_eq : r * B + c = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx B
              exact h_ji (by rw [← hrj, ← hci]; exact hrc_eq)
          simp only [hrc.1, hrc.2, true_and, FinGraph.toSimpleGraph, Finset.mem_erase, eq_true hne_pair]
        · have hrc' : ¬ (r < H.verts.card ∧ c < H.verts.card) := hrc
          by_cases hr' : r < H.verts.card
          · have hc' : ¬ c < H.verts.card := fun h => hrc' ⟨hr', h⟩
            simp [hr', hc']
          · simp [hr']

end WramDynTDHelpers

/-! ## Section 1: `tdInitEmptyTree` and `tdInitEmptyStats` (`O(n + 1)`) -/

section WramInitEmpty

/-- Expected initialized array contents for the heap-indexed empty-graph TD on `m = max n 1` nodes. -/
def initParList (cap n : ℕ) : List ℕ :=
  let m := max n 1
  (List.range cap).map fun i =>
    if i < m then (if i = 0 then cap else (i - 1) / 2) else 0

def initLeftList (cap n : ℕ) : List ℕ :=
  let m := max n 1
  (List.range cap).map fun i =>
    if i < m then (if 2 * i + 1 < m then 2 * i + 1 else cap) else 0

def initRightList (cap n : ℕ) : List ℕ :=
  let m := max n 1
  (List.range cap).map fun i =>
    if i < m then (if 2 * i + 2 < m then 2 * i + 2 else cap) else 0

def initDepList (cap n : ℕ) : List ℕ :=
  let m := max n 1
  (List.range cap).map fun i => if i < m then heapDep i else 0

def initBLList (cap n : ℕ) : List ℕ :=
  if n = 0 then List.replicate cap 0
  else (List.range cap).map fun i => if i < n then 1 else 0

def initBagFlat (cap B n : ℕ) : List ℕ :=
  if n = 0 then List.replicate (cap * B) 0
  else (List.range (cap * B)).map fun idx =>
    if idx / B < n ∧ idx % B = 0 then idx / B else 0

lemma initParList_len (cap n : ℕ) : (initParList cap n).length = cap := by simp [initParList]
lemma initLeftList_len (cap n : ℕ) : (initLeftList cap n).length = cap := by simp [initLeftList]
lemma initRightList_len (cap n : ℕ) : (initRightList cap n).length = cap := by simp [initRightList]
lemma initDepList_len (cap n : ℕ) : (initDepList cap n).length = cap := by simp [initDepList]
lemma initBLList_len (cap n : ℕ) : (initBLList cap n).length = cap := by unfold initBLList; split_ifs <;> simp
lemma initBagFlat_len (cap B n : ℕ) : (initBagFlat cap B n).length = cap * B := by unfold initBagFlat; split_ifs <;> simp

/-- Initializes `par`, `left`, `right`, `bagLen`, `bag`, `dep`, `top` for the balanced singleton TD
of `(⊥, Finset.range n)` in `O(n + 1)` time, assuming freshly zeroed arrays. Returns `m = max n 1`. -/
wram_def tdInitEmptyTree (pPar, pLeft, pRight, pBagLen, pBag, pDep, pTop, n, cap, B) {
  if n == 0 {
    mem[pPar + 0] := cap
    mem[pLeft + 0] := cap
    mem[pRight + 0] := cap
    mem[pBagLen + 0] := 0
    mem[pDep + 0] := 0
    return 1
  } else {
    i := 0
    while i < n {
      if i == 0 {
        mem[pPar + 0] := cap
        mem[pDep + 0] := 0
      } else {
        p := (i - 1) / 2
        mem[pPar + i] := p
        dp := mem[pDep + p]
        mem[pDep + i] := dp + 1
      }
      l := 2 * i + 1
      if l < n {
        mem[pLeft + i] := l
      } else {
        mem[pLeft + i] := cap
      }
      r := 2 * i + 2
      if r < n {
        mem[pRight + i] := r
      } else {
        mem[pRight + i] := cap
      }
      mem[pBagLen + i] := 1
      mem[pBag + i * B] := i
      mem[pTop + i] := i
      i := i + 1
    }
    return n
  }
}

def tdInitEmptyTreeSpec (ws : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (n, cap, B) args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pDep : ℕ) (pTop : ℕ),
      ⌜args = [pPar, pLeft, pRight, pBagLen, pBag, pDep, pTop, n, cap, B] ∧
        1 ≤ B ∧ max n 1 ≤ cap ∧
        2 * cap + cap * B + 32 < 2 ^ ws⌝ *
      Assn.list pPar (List.replicate cap 0) *
      Assn.list pLeft (List.replicate cap 0) *
      Assn.list pRight (List.replicate cap 0) *
      Assn.list pBagLen (List.replicate cap 0) *
      Assn.list pBag (List.replicate (cap * B) 0) *
      Assn.list pDep (List.replicate cap 0) *
      Assn.list pTop (List.replicate n 0)
  post := fun (n, cap, B) args o =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pDep : ℕ) (pTop : ℕ),
      ⌜args = [pPar, pLeft, pRight, pBagLen, pBag, pDep, pTop, n, cap, B] ∧
        o = max n 1⌝ *
      Assn.list pPar (initParList cap n) *
      Assn.list pLeft (initLeftList cap n) *
      Assn.list pRight (initRightList cap n) *
      Assn.list pBagLen (initBLList cap n) *
      Assn.list pBag (initBagFlat cap B n) *
      Assn.list pDep (initDepList cap n) *
      Assn.list pTop (List.range n)

private def initStepPar (cap n k : ℕ) : List ℕ :=
  (List.range cap).map fun i =>
    if i < k then (if i = 0 then cap else (i - 1) / 2) else 0

private def initStepLeft (cap n k : ℕ) : List ℕ :=
  (List.range cap).map fun i =>
    if i < k then (if 2 * i + 1 < n then 2 * i + 1 else cap) else 0

private def initStepRight (cap n k : ℕ) : List ℕ :=
  (List.range cap).map fun i =>
    if i < k then (if 2 * i + 2 < n then 2 * i + 2 else cap) else 0

private def initStepDep (cap k : ℕ) : List ℕ :=
  (List.range cap).map fun i => if i < k then heapDep i else 0

private def initStepBL (cap k : ℕ) : List ℕ :=
  (List.range cap).map fun i => if i < k then 1 else 0

private def initStepBag (cap B k : ℕ) : List ℕ :=
  (List.range (cap * B)).map fun idx =>
    if idx / B < k ∧ idx % B = 0 then idx / B else 0

private def initStepTop (n k : ℕ) : List ℕ :=
  (List.range n).map fun i => if i < k then i else 0

set_option maxHeartbeats 800000 in
theorem tdInitEmptyTree_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdInitEmptyTree) :
    Meets ws prog f ((tdInitEmptyTreeSpec ws).withCost fun (n, _, _) _ => 120 * n + 80) := by
  sep_enter ⟨n, cap, B⟩ with hB hcap hws
  sep_words
  have hcap_pos : 0 < cap := by wr_omega
  have hpPar_end : pPar + cap ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by simp; wr_omega)); simpa using this
  have hpLeft_end : pLeft + cap ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by simp; wr_omega)); simpa using this
  have hpRight_end : pRight + cap ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by simp; wr_omega)); simpa using this
  have hpBL_end : pBagLen + cap ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by simp; wr_omega)); simpa using this
  have hpBag_end : pBag + cap * B ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by simp; exact ⟨hcap_pos, by wr_omega⟩))
    simpa using this
  have hpDep_end : pDep + cap ≤ 2 ^ ws := by
    have := hwords_6 (List.ne_nil_of_length_pos (by simp; wr_omega)); simpa using this
  have hpTop_end : 0 < n → pTop + n ≤ 2 ^ ws := fun hn => by
    have := hwords_7 (List.ne_nil_of_length_pos (by simp; wr_omega)); simpa using this
  sep_step -- if n == 0
  · have hn0 : n = 0 := by wr_omega
    subst hn0
    sep_step -- mem[pPar + 0] := cap
    sep_step -- mem[pLeft + 0] := cap
    sep_step -- mem[pRight + 0] := cap
    sep_step -- mem[pBagLen + 0] := 0
    sep_step -- mem[pDep + 0] := 0
    sep_apply (show Assn.list pPar ((List.replicate cap 0).set 0 cap) = Assn.list pPar (initParList cap 0) from by
      congr 1; apply List.ext_getElem (by simp [initParList])
      intro j hj1 hj2; simp only [initParList, List.getElem_map, List.getElem_range, List.getElem_set,
        List.getElem_replicate, Nat.zero_max]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp [hj0, show ¬ j < 1 by wr_omega, Ne.symm hj0])
    sep_apply (show Assn.list pLeft ((List.replicate cap 0).set 0 cap) = Assn.list pLeft (initLeftList cap 0) from by
      congr 1; apply List.ext_getElem (by simp [initLeftList])
      intro j hj1 hj2; simp only [initLeftList, List.getElem_map, List.getElem_range, List.getElem_set,
        List.getElem_replicate, Nat.zero_max]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp [hj0, show ¬ j < 1 by wr_omega, Ne.symm hj0])
    sep_apply (show Assn.list pRight ((List.replicate cap 0).set 0 cap) = Assn.list pRight (initRightList cap 0) from by
      congr 1; apply List.ext_getElem (by simp [initRightList])
      intro j hj1 hj2; simp only [initRightList, List.getElem_map, List.getElem_range, List.getElem_set,
        List.getElem_replicate, Nat.zero_max]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp [hj0, show ¬ j < 1 by wr_omega, Ne.symm hj0])
    sep_apply (show Assn.list pBagLen ((List.replicate cap 0).set 0 0) = Assn.list pBagLen (initBLList cap 0) from by
      congr 1; apply List.ext_getElem (by simp [initBLList])
      intro j hj1 hj2; simp [initBLList, List.getElem_set])
    sep_apply (show Assn.list pBag (List.replicate (cap * B) 0) = Assn.list pBag (initBagFlat cap B 0) from by
      simp [initBagFlat])
    sep_apply (show Assn.list pDep ((List.replicate cap 0).set 0 0) = Assn.list pDep (initDepList cap 0) from by
      congr 1; apply List.ext_getElem (by simp [initDepList])
      intro j hj1 hj2; simp only [initDepList, List.getElem_map, List.getElem_range, List.getElem_set,
        List.getElem_replicate, Nat.zero_max]
      by_cases hj0 : j = 0
      · subst hj0; simp [heapDep_zero]
      · simp [hj0, show ¬ j < 1 by wr_omega, Ne.symm hj0])
    sep_step -- return 1
  · have hn_pos : 0 < n := by wr_omega
    have hmax_n : max n 1 = n := by wr_omega
    sep_apply (show Assn.list pPar (List.replicate cap 0) = Assn.list pPar (initStepPar cap n 0) from by
      congr 1; apply List.ext_getElem (by simp [initStepPar])
      intro j hj1 hj2; simp [initStepPar])
    sep_apply (show Assn.list pLeft (List.replicate cap 0) = Assn.list pLeft (initStepLeft cap n 0) from by
      congr 1; apply List.ext_getElem (by simp [initStepLeft])
      intro j hj1 hj2; simp [initStepLeft])
    sep_apply (show Assn.list pRight (List.replicate cap 0) = Assn.list pRight (initStepRight cap n 0) from by
      congr 1; apply List.ext_getElem (by simp [initStepRight])
      intro j hj1 hj2; simp [initStepRight])
    sep_apply (show Assn.list pBagLen (List.replicate cap 0) = Assn.list pBagLen (initStepBL cap 0) from by
      congr 1; apply List.ext_getElem (by simp [initStepBL])
      intro j hj1 hj2; simp [initStepBL])
    sep_apply (show Assn.list pBag (List.replicate (cap * B) 0) = Assn.list pBag (initStepBag cap B 0) from by
      congr 1; apply List.ext_getElem (by simp [initStepBag])
      intro j hj1 hj2; simp [initStepBag])
    sep_apply (show Assn.list pDep (List.replicate cap 0) = Assn.list pDep (initStepDep cap 0) from by
      congr 1; apply List.ext_getElem (by simp [initStepDep])
      intro j hj1 hj2; simp [initStepDep])
    sep_apply (show Assn.list pTop (List.replicate n 0) = Assn.list pTop (initStepTop n 0) from by
      congr 1; apply List.ext_getElem (by simp [initStepTop])
      intro j hj1 hj2; simp [initStepTop])
    sep_step -- i := 0
    sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ =>
      let k := st.1
      (⟨[pPar, pLeft, pRight, pBagLen, pBag, pDep, pTop, n, cap, B, k, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
        k ≤ n,
        120 * (n - k) + 20,
        [Assn.list pPar (initStepPar cap n k),
         Assn.list pLeft (initStepLeft cap n k),
         Assn.list pRight (initStepRight cap n k),
         Assn.list pBagLen (initStepBL cap k),
         Assn.list pBag (initStepBag cap B k),
         Assn.list pDep (initStepDep cap k),
         Assn.list pTop (initStepTop n k)]⟩ : SInv))
      (fun st => n - st.1)
      from (0, 0, 0, 0, 0) with st
    · rcases st with ⟨k, p0, dp0, l0, r0⟩
      dsimp only at hinv hcond ⊢
      have hk_lt : k < n := by wr_omega
      have hk_cap : k < cap := by wr_omega
      have hkB_lt : k * B < cap * B := Nat.mul_lt_mul_of_pos_right hk_cap (by wr_omega)
      have hpTop_k : pTop + k < 2 ^ ws := by have := hpTop_end hn_pos; wr_omega
      have hlen_par : (initStepPar cap n k).length = cap := by simp [initStepPar]
      have hlen_left : (initStepLeft cap n k).length = cap := by simp [initStepLeft]
      have hlen_right : (initStepRight cap n k).length = cap := by simp [initStepRight]
      have hlen_bl : (initStepBL cap k).length = cap := by simp [initStepBL]
      have hlen_bag : (initStepBag cap B k).length = cap * B := by simp [initStepBag]
      have hlen_dep : (initStepDep cap k).length = cap := by simp [initStepDep]
      have hlen_top : (initStepTop n k).length = n := by simp [initStepTop]
      have hpar_upd : ∀ v, v = (if k = 0 then cap else (k - 1) / 2) →
          (initStepPar cap n k).set k v = initStepPar cap n (k + 1) := by
        intro v hv; subst hv
        apply List.ext_getElem (by simp [initStepPar])
        intro j hj1 hj2; simp only [initStepPar, List.getElem_set, List.getElem_map, List.getElem_range]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp only [hkj, ↓reduceIte]
          have hiff : (j < k) ↔ (j < k + 1) := by wr_omega
          simp [hiff]
      have hdep_upd : (initStepDep cap k).set k (heapDep k) = initStepDep cap (k + 1) := by
        apply List.ext_getElem (by simp [initStepDep])
        intro j hj1 hj2; simp only [initStepDep, List.getElem_set, List.getElem_map, List.getElem_range]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp only [hkj, ↓reduceIte]
          have hiff : (j < k) ↔ (j < k + 1) := by wr_omega
          simp [hiff]
      have hleft_upd : (initStepLeft cap n k).set k (if 2 * k + 1 < n then 2 * k + 1 else cap) =
          initStepLeft cap n (k + 1) := by
        apply List.ext_getElem (by simp [initStepLeft])
        intro j hj1 hj2; simp only [initStepLeft, List.getElem_set, List.getElem_map, List.getElem_range]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp only [hkj, ↓reduceIte]
          have hiff : (j < k) ↔ (j < k + 1) := by wr_omega
          simp [hiff]
      have hright_upd : (initStepRight cap n k).set k (if 2 * k + 2 < n then 2 * k + 2 else cap) =
          initStepRight cap n (k + 1) := by
        apply List.ext_getElem (by simp [initStepRight])
        intro j hj1 hj2; simp only [initStepRight, List.getElem_set, List.getElem_map, List.getElem_range]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp only [hkj, ↓reduceIte]
          have hiff : (j < k) ↔ (j < k + 1) := by wr_omega
          simp [hiff]
      have hbl_upd : (initStepBL cap k).set k 1 = initStepBL cap (k + 1) := by
        apply List.ext_getElem (by simp [initStepBL])
        intro j hj1 hj2; simp only [initStepBL, List.getElem_set, List.getElem_map, List.getElem_range]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp only [hkj, ↓reduceIte]
          have hiff : (j < k) ↔ (j < k + 1) := by wr_omega
          simp [hiff]
      have hbag_upd : (initStepBag cap B k).set (k * B) k = initStepBag cap B (k + 1) := by
        apply List.ext_getElem (by simp [initStepBag])
        intro j hj1 hj2; simp only [initStepBag, List.getElem_set, List.getElem_map, List.getElem_range]
        by_cases hkj : k * B = j
        · subst hkj
          simp only [↓reduceIte, Nat.mul_div_cancel k (by wr_omega : 0 < B), Nat.mul_mod_left,
            Nat.lt_succ_self, and_self]
        · simp only [hkj, ↓reduceIte]
          by_cases hmod : j % B = 0
          · have hj_eq : j = (j / B) * B := by
              have := Nat.div_add_mod j B; rw [hmod, Nat.add_zero] at this; rw [Nat.mul_comm]; exact this.symm
            have hne_div : j / B ≠ k := fun h => hkj (by rw [← h]; exact hj_eq.symm)
            have hiff : (j / B < k) ↔ (j / B < k + 1) := by wr_omega
            simp [hmod, hiff]
          · simp [hmod]
      have htop_upd : (initStepTop n k).set k k = initStepTop n (k + 1) := by
        apply List.ext_getElem (by simp [initStepTop])
        intro j hj1 hj2; simp only [initStepTop, List.getElem_set, List.getElem_map, List.getElem_range]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp only [hkj, ↓reduceIte]
          have hiff : (j < k) ↔ (j < k + 1) := by wr_omega
          simp [hiff]
      sep_step -- if i == 0
      · have hk0 : k = 0 := by wr_omega
        sep_step -- seq_assoc (2 stmts in if-then)
        sep_step -- mem[pPar + i] := cap
        sep_step -- mem[pDep + i] := 0
        sep_apply (show Assn.list pPar ((initStepPar cap n k).set k cap) =
          Assn.list pPar (initStepPar cap n (k + 1)) from by rw [hpar_upd cap (by simp [hk0])])
        sep_apply (show Assn.list pDep ((initStepDep cap k).set k 0) =
          Assn.list pDep (initStepDep cap (k + 1)) from by
          rw [show (0 : ℕ) = heapDep k by rw [hk0]; exact heapDep_zero.symm, hdep_upd])
        sep_step -- l := 2 * i + 1
        sep_step -- if l < n
        · have hl_lt : 2 * k + 1 < n := by wr_omega
          sep_step -- mem[pLeft + i] := l
          sep_apply (show Assn.list pLeft ((initStepLeft cap n k).set k (2 * k + 1)) =
            Assn.list pLeft (initStepLeft cap n (k + 1)) from by
            rw [← hleft_upd]; simp [hl_lt])
          sep_step -- r := 2 * i + 2
          sep_step -- if r < n
          · have hr_lt : 2 * k + 2 < n := by wr_omega
            sep_step -- mem[pRight + i] := r
            sep_apply (show Assn.list pRight ((initStepRight cap n k).set k (2 * k + 2)) =
              Assn.list pRight (initStepRight cap n (k + 1)) from by
              rw [← hright_upd]; simp [hr_lt])
            sep_step -- mem[pBagLen + i] := 1
            sep_step -- mem[pBag + i * B] := i
            sep_step -- mem[pTop + i] := i
            sep_apply (show Assn.list pBagLen ((initStepBL cap k).set k 1) = Assn.list pBagLen (initStepBL cap (k + 1)) from by rw [hbl_upd])
            sep_apply (show Assn.list pBag ((initStepBag cap B k).set (k * B) k) = Assn.list pBag (initStepBag cap B (k + 1)) from by rw [hbag_upd])
            sep_apply (show Assn.list pTop ((initStepTop n k).set k k) = Assn.list pTop (initStepTop n (k + 1)) from by rw [htop_upd])
            sep_step -- i := i + 1
          · have hr_nlt : ¬ 2 * k + 2 < n := by wr_omega
            sep_step -- mem[pRight + i] := cap
            sep_apply (show Assn.list pRight ((initStepRight cap n k).set k cap) =
              Assn.list pRight (initStepRight cap n (k + 1)) from by
              rw [← hright_upd]; simp [hr_nlt])
            sep_step -- mem[pBagLen + i] := 1
            sep_step -- mem[pBag + i * B] := i
            sep_step -- mem[pTop + i] := i
            sep_apply (show Assn.list pBagLen ((initStepBL cap k).set k 1) = Assn.list pBagLen (initStepBL cap (k + 1)) from by rw [hbl_upd])
            sep_apply (show Assn.list pBag ((initStepBag cap B k).set (k * B) k) = Assn.list pBag (initStepBag cap B (k + 1)) from by rw [hbag_upd])
            sep_apply (show Assn.list pTop ((initStepTop n k).set k k) = Assn.list pTop (initStepTop n (k + 1)) from by rw [htop_upd])
            sep_step -- i := i + 1
        · have hl_nlt : ¬ 2 * k + 1 < n := by wr_omega
          sep_step -- mem[pLeft + i] := cap
          sep_apply (show Assn.list pLeft ((initStepLeft cap n k).set k cap) =
            Assn.list pLeft (initStepLeft cap n (k + 1)) from by
            rw [← hleft_upd]; simp [hl_nlt])
          sep_step -- r := 2 * i + 2
          sep_step -- if r < n (prunes impossible then-branch)
          have hr_nlt : ¬ 2 * k + 2 < n := by wr_omega
          sep_step -- mem[pRight + i] := cap
          sep_apply (show Assn.list pRight ((initStepRight cap n k).set k cap) =
            Assn.list pRight (initStepRight cap n (k + 1)) from by
            rw [← hright_upd]; simp [hr_nlt])
          sep_step -- mem[pBagLen + i] := 1
          sep_step -- mem[pBag + i * B] := i
          sep_step -- mem[pTop + i] := i
          sep_apply (show Assn.list pBagLen ((initStepBL cap k).set k 1) = Assn.list pBagLen (initStepBL cap (k + 1)) from by rw [hbl_upd])
          sep_apply (show Assn.list pBag ((initStepBag cap B k).set (k * B) k) = Assn.list pBag (initStepBag cap B (k + 1)) from by rw [hbag_upd])
          sep_apply (show Assn.list pTop ((initStepTop n k).set k k) = Assn.list pTop (initStepTop n (k + 1)) from by rw [htop_upd])
          sep_step -- i := i + 1
      · have hk_pos : 0 < k := by wr_omega
        have hp_lt_k : (k - 1) / 2 < k := by wr_omega
        have hdp_val : (initStepDep cap k)[(k - 1) / 2]'(by rw [hlen_dep]; wr_omega) = heapDep ((k - 1) / 2) := by
          simp [initStepDep, hp_lt_k]
        have hdp_le : heapDep ((k - 1) / 2) ≤ cap := by
          rw [heapDep_eq_log]; have := Nat.log_le_self 2 ((k - 1) / 2 + 1); wr_omega
        sep_step -- seq_assoc (4 stmts in else)
        sep_step -- p := (i - 1) / 2
        try subst p
        sep_step -- seq_assoc
        sep_step -- mem[pPar + i] := p
        sep_step -- seq_assoc
        sep_step -- dp := mem[pDep + p]
        try subst dp
        sep_step -- mem[pDep + i] := dp + 1
        sep_apply (show Assn.list pPar ((initStepPar cap n k).set k ((k - 1) / 2)) =
          Assn.list pPar (initStepPar cap n (k + 1)) from by
          rw [hpar_upd _ (by simp [show k ≠ 0 by wr_omega])])
        sep_apply (show Assn.list pDep ((initStepDep cap k).set k ((initStepDep cap k)[(k - 1) / 2]'(by rw [hlen_dep]; wr_omega) + 1)) =
          Assn.list pDep (initStepDep cap (k + 1)) from by
          rw [hdp_val, ← heapDep_succ k hk_pos, hdep_upd])
        sep_step -- l := 2 * i + 1
        sep_step -- if l < n
        · have hl_lt : 2 * k + 1 < n := by wr_omega
          sep_step -- mem[pLeft + i] := l
          sep_apply (show Assn.list pLeft ((initStepLeft cap n k).set k (2 * k + 1)) =
            Assn.list pLeft (initStepLeft cap n (k + 1)) from by
            rw [← hleft_upd]; simp [hl_lt])
          sep_step -- r := 2 * i + 2
          sep_step -- if r < n
          · have hr_lt : 2 * k + 2 < n := by wr_omega
            sep_step -- mem[pRight + i] := r
            sep_apply (show Assn.list pRight ((initStepRight cap n k).set k (2 * k + 2)) =
              Assn.list pRight (initStepRight cap n (k + 1)) from by
              rw [← hright_upd]; simp [hr_lt])
            sep_step -- mem[pBagLen + i] := 1
            sep_step -- mem[pBag + i * B] := i
            sep_step -- mem[pTop + i] := i
            sep_apply (show Assn.list pBagLen ((initStepBL cap k).set k 1) = Assn.list pBagLen (initStepBL cap (k + 1)) from by rw [hbl_upd])
            sep_apply (show Assn.list pBag ((initStepBag cap B k).set (k * B) k) = Assn.list pBag (initStepBag cap B (k + 1)) from by rw [hbag_upd])
            sep_apply (show Assn.list pTop ((initStepTop n k).set k k) = Assn.list pTop (initStepTop n (k + 1)) from by rw [htop_upd])
            sep_step -- i := i + 1
          · have hr_nlt : ¬ 2 * k + 2 < n := by wr_omega
            sep_step -- mem[pRight + i] := cap
            sep_apply (show Assn.list pRight ((initStepRight cap n k).set k cap) =
              Assn.list pRight (initStepRight cap n (k + 1)) from by
              rw [← hright_upd]; simp [hr_nlt])
            sep_step -- mem[pBagLen + i] := 1
            sep_step -- mem[pBag + i * B] := i
            sep_step -- mem[pTop + i] := i
            sep_apply (show Assn.list pBagLen ((initStepBL cap k).set k 1) = Assn.list pBagLen (initStepBL cap (k + 1)) from by rw [hbl_upd])
            sep_apply (show Assn.list pBag ((initStepBag cap B k).set (k * B) k) = Assn.list pBag (initStepBag cap B (k + 1)) from by rw [hbag_upd])
            sep_apply (show Assn.list pTop ((initStepTop n k).set k k) = Assn.list pTop (initStepTop n (k + 1)) from by rw [htop_upd])
            sep_step -- i := i + 1
        · have hl_nlt : ¬ 2 * k + 1 < n := by wr_omega
          sep_step -- mem[pLeft + i] := cap
          sep_apply (show Assn.list pLeft ((initStepLeft cap n k).set k cap) =
            Assn.list pLeft (initStepLeft cap n (k + 1)) from by
            rw [← hleft_upd]; simp [hl_nlt])
          sep_step -- r := 2 * i + 2
          sep_step -- if r < n (prunes impossible then-branch)
          have hr_nlt : ¬ 2 * k + 2 < n := by wr_omega
          sep_step -- mem[pRight + i] := cap
          sep_apply (show Assn.list pRight ((initStepRight cap n k).set k cap) =
            Assn.list pRight (initStepRight cap n (k + 1)) from by
            rw [← hright_upd]; simp [hr_nlt])
          sep_step -- mem[pBagLen + i] := 1
          sep_step -- mem[pBag + i * B] := i
          sep_step -- mem[pTop + i] := i
          sep_apply (show Assn.list pBagLen ((initStepBL cap k).set k 1) = Assn.list pBagLen (initStepBL cap (k + 1)) from by rw [hbl_upd])
          sep_apply (show Assn.list pBag ((initStepBag cap B k).set (k * B) k) = Assn.list pBag (initStepBag cap B (k + 1)) from by rw [hbag_upd])
          sep_apply (show Assn.list pTop ((initStepTop n k).set k k) = Assn.list pTop (initStepTop n (k + 1)) from by rw [htop_upd])
          sep_step -- i := i + 1
    · rcases st with ⟨k, p0, dp0, l0, r0⟩
      dsimp only at hinv hcond ⊢
      have hk_eq : k = n := by wr_omega
      subst k
      sep_apply (show Assn.list pPar (initStepPar cap n n) = Assn.list pPar (initParList cap n) from by
        simp [initStepPar, initParList, hmax_n])
      sep_apply (show Assn.list pLeft (initStepLeft cap n n) = Assn.list pLeft (initLeftList cap n) from by
        simp [initStepLeft, initLeftList, hmax_n])
      sep_apply (show Assn.list pRight (initStepRight cap n n) = Assn.list pRight (initRightList cap n) from by
        simp [initStepRight, initRightList, hmax_n])
      sep_apply (show Assn.list pBagLen (initStepBL cap n) = Assn.list pBagLen (initBLList cap n) from by
        simp [initStepBL, initBLList, show n ≠ 0 by wr_omega])
      sep_apply (show Assn.list pBag (initStepBag cap B n) = Assn.list pBag (initBagFlat cap B n) from by
        simp [initStepBag, initBagFlat, show n ≠ 0 by wr_omega])
      sep_apply (show Assn.list pDep (initStepDep cap n) = Assn.list pDep (initDepList cap n) from by
        simp [initStepDep, initDepList, hmax_n])
      sep_apply (show Assn.list pTop (initStepTop n n) = Assn.list pTop (List.range n) from by
        congr 1; apply List.ext_getElem (by simp [initStepTop])
        intro j hj1 hj2; simp [initStepTop, show j < n by simpa using hj2])
      sep_step -- return n

/-- Bottom-up single reverse pass computing `height`, `size`, `cmpsize` on the heap-indexed empty TD. -/
wram_def tdInitEmptyStats (pLeft, pRight, pBagLen, pHeight, pSize, pCmp, m, cap) {
  i := m
  while 0 < i {
    i := i - 1
    l := mem[pLeft + i]
    r := mem[pRight + i]
    lh := 0
    ls := 0
    lc := 0
    if l < cap {
      lh := mem[pHeight + l]
      ls := mem[pSize + l]
      lc := mem[pCmp + l]
    }
    rh := 0
    rs := 0
    rc := 0
    if r < cap {
      rh := mem[pHeight + r]
      rs := mem[pSize + r]
      rc := mem[pCmp + r]
    }
    mh := lh
    if mh < rh {
      mh := rh
    }
    bl := mem[pBagLen + i]
    mem[pHeight + i] := mh + 1
    mem[pSize + i] := 1 + ls + rs
    mem[pCmp + i] := bl + lc + rc
    bl := 0
  }
  return 0
}

def initStepHeight (cap m k : ℕ) : List ℕ :=
  (List.range cap).map fun i => if k ≤ i ∧ i < m then heapHeight m i else 0

def initStepSize (cap m k : ℕ) : List ℕ :=
  (List.range cap).map fun i => if k ≤ i ∧ i < m then heapSize m i else 0

def initStepCmp (cap n m k : ℕ) : List ℕ :=
  (List.range cap).map fun i => if k ≤ i ∧ i < m then heapCmp n m i else 0

def tdInitEmptyStatsSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (n, cap) args =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pHeight : ℕ) (pSize : ℕ) (pCmp : ℕ),
      let m := max n 1
      ⌜args = [pLeft, pRight, pBagLen, pHeight, pSize, pCmp, m, cap] ∧
        m ≤ cap ∧ 2 * cap + 32 < 2 ^ ws⌝ *
      Assn.list pLeft (initLeftList cap n) *
      Assn.list pRight (initRightList cap n) *
      Assn.list pBagLen (initBLList cap n) *
      Assn.list pHeight (List.replicate cap 0) *
      Assn.list pSize (List.replicate cap 0) *
      Assn.list pCmp (List.replicate cap 0)
  post := fun (n, cap) args o =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pHeight : ℕ) (pSize : ℕ) (pCmp : ℕ),
      let m := max n 1
      ⌜args = [pLeft, pRight, pBagLen, pHeight, pSize, pCmp, m, cap] ∧ o = 0⌝ *
      Assn.list pLeft (initLeftList cap n) *
      Assn.list pRight (initRightList cap n) *
      Assn.list pBagLen (initBLList cap n) *
      Assn.list pHeight (initStepHeight cap m 0) *
      Assn.list pSize (initStepSize cap m 0) *
      Assn.list pCmp (initStepCmp cap n m 0)

set_option maxHeartbeats 1600000 in
theorem tdInitEmptyStats_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdInitEmptyStats) :
    Meets ws prog f ((tdInitEmptyStatsSpec ws).withCost fun (n, _) _ => 150 * max n 1 + 40) := by
  sep_enter ⟨n, cap⟩ with hm_cap hws
  wr_set m := max n 1
  sep_words
  have hm_pos : 1 ≤ m := le_max_right n 1
  have hlen_l : (initLeftList cap n).length = cap := initLeftList_len cap n
  have hlen_r : (initRightList cap n).length = cap := initRightList_len cap n
  have hlen_bl : (initBLList cap n).length = cap := initBLList_len cap n
  have hpLeft_end : pLeft + cap ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by rw [hlen_l]; wr_omega)); rw [hlen_l] at this; exact this
  have hpRight_end : pRight + cap ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [hlen_r]; wr_omega)); rw [hlen_r] at this; exact this
  have hpBL_end : pBagLen + cap ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hlen_bl]; wr_omega)); rw [hlen_bl] at this; exact this
  have hpH_end : pHeight + cap ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by simp; wr_omega)); simpa using this
  have hpS_end : pSize + cap ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by simp; wr_omega)); simpa using this
  have hpC_end : pCmp + cap ≤ 2 ^ ws := by
    have := hwords_6 (List.ne_nil_of_length_pos (by simp; wr_omega)); simpa using this
  sep_apply (show Assn.list pHeight (List.replicate cap 0) = Assn.list pHeight (initStepHeight cap m m) from by
    congr 1; apply List.ext_getElem (by simp [initStepHeight])
    intro j hj1 hj2; simp only [initStepHeight, List.getElem_replicate, List.getElem_map, List.getElem_range]
    simp [show ¬ (m ≤ j ∧ j < m) by wr_omega])
  sep_apply (show Assn.list pSize (List.replicate cap 0) = Assn.list pSize (initStepSize cap m m) from by
    congr 1; apply List.ext_getElem (by simp [initStepSize])
    intro j hj1 hj2; simp only [initStepSize, List.getElem_replicate, List.getElem_map, List.getElem_range]
    simp [show ¬ (m ≤ j ∧ j < m) by wr_omega])
  sep_apply (show Assn.list pCmp (List.replicate cap 0) = Assn.list pCmp (initStepCmp cap n m m) from by
    congr 1; apply List.ext_getElem (by simp [initStepCmp])
    intro j hj1 hj2; simp only [initStepCmp, List.getElem_replicate, List.getElem_map, List.getElem_range]
    simp [show ¬ (m ≤ j ∧ j < m) by wr_omega])
  sep_step -- i := m
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    let k := st.1
    (⟨[pLeft, pRight, pBagLen, pHeight, pSize, pCmp, m, cap, k,
       st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
       st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1,
       st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2],
      k ≤ m,
      150 * k + 16,
      [Assn.list pLeft (initLeftList cap n),
       Assn.list pRight (initRightList cap n),
       Assn.list pBagLen (initBLList cap n),
       Assn.list pHeight (initStepHeight cap m k),
       Assn.list pSize (initStepSize cap m k),
       Assn.list pCmp (initStepCmp cap n m k)]⟩ : SInv))
    (fun st => st.1)
    from (m, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0) with st
  · rcases st with ⟨k, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only at hinv hcond ⊢
    wr_set idx := k - 1
    have hidx_lt : idx < m := by wr_omega
    have hidx_cap : idx < cap := by wr_omega
    have hlen_sh : (initStepHeight cap m k).length = cap := by simp [initStepHeight]
    have hlen_ss : (initStepSize cap m k).length = cap := by simp [initStepSize]
    have hlen_sc : (initStepCmp cap n m k).length = cap := by simp [initStepCmp]
    have hl_val : (initLeftList cap n)[idx]'(by simp [initLeftList]; wr_omega) =
        if 2 * idx + 1 < m then 2 * idx + 1 else cap := by
      simp only [initLeftList, List.getElem_map, List.getElem_range]; exact if_pos hidx_lt
    have hr_val : (initRightList cap n)[idx]'(by simp [initRightList]; wr_omega) =
        if 2 * idx + 2 < m then 2 * idx + 2 else cap := by
      simp only [initRightList, List.getElem_map, List.getElem_range]; exact if_pos hidx_lt
    have hbl_val : (initBLList cap n)[idx]'(by rw [initBLList_len]; wr_omega) =
        if n = 0 then 0 else 1 := by
      unfold initBLList
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp [hn0, show idx < n by wr_omega]
    have hh_eq : heapHeight m idx =
        1 + max (if 2 * idx + 1 < m then heapHeight m (2 * idx + 1) else 0)
                (if 2 * idx + 2 < m then heapHeight m (2 * idx + 2) else 0) := by
      rw [heapHeight]; simp only [hidx_lt, ↓reduceDIte]
    have hs_eq : heapSize m idx =
        1 + (if 2 * idx + 1 < m then heapSize m (2 * idx + 1) else 0) +
            (if 2 * idx + 2 < m then heapSize m (2 * idx + 2) else 0) := by
      rw [heapSize]; simp only [hidx_lt, ↓reduceDIte]
    have hc_eq : heapCmp n m idx =
        (if n = 0 then 0 else 1) +
        (if 2 * idx + 1 < m then heapCmp n m (2 * idx + 1) else 0) +
        (if 2 * idx + 2 < m then heapCmp n m (2 * idx + 2) else 0) := by
      unfold heapCmp
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]; exact hs_eq
    have hh_upd : (initStepHeight cap m k).set idx (heapHeight m idx) = initStepHeight cap m idx := by
      apply List.ext_getElem (by simp [initStepHeight])
      intro j hj1 hj2; simp only [initStepHeight, List.getElem_set, List.getElem_map, List.getElem_range]
      by_cases hji : idx = j
      · subst hji; simp [hidx_lt]
      · simp only [hji, ↓reduceIte]
        have hiff : (k ≤ j ∧ j < m) ↔ (idx ≤ j ∧ j < m) := by wr_omega
        simp [hiff]
    have hs_upd : (initStepSize cap m k).set idx (heapSize m idx) = initStepSize cap m idx := by
      apply List.ext_getElem (by simp [initStepSize])
      intro j hj1 hj2; simp only [initStepSize, List.getElem_set, List.getElem_map, List.getElem_range]
      by_cases hji : idx = j
      · subst hji; simp [hidx_lt]
      · simp only [hji, ↓reduceIte]
        have hiff : (k ≤ j ∧ j < m) ↔ (idx ≤ j ∧ j < m) := by wr_omega
        simp [hiff]
    have hc_upd : (initStepCmp cap n m k).set idx (heapCmp n m idx) = initStepCmp cap n m idx := by
      apply List.ext_getElem (by simp [initStepCmp])
      intro j hj1 hj2; simp only [initStepCmp, List.getElem_set, List.getElem_map, List.getElem_range]
      by_cases hji : idx = j
      · subst hji; simp [hidx_lt]
      · simp only [hji, ↓reduceIte]
        have hiff : (k ≤ j ∧ j < m) ↔ (idx ≤ j ∧ j < m) := by wr_omega
        simp [hiff]
    sep_step -- i := i - 1
    sep_step -- l := mem[pLeft + i]
    have hl' : l = if 2 * idx + 1 < m then 2 * idx + 1 else cap := by rw [hl]; exact hl_val
    sep_step -- r := mem[pRight + i]
    have hr' : r = if 2 * idx + 2 < m then 2 * idx + 2 else cap := by rw [hr]; exact hr_val
    sep_step -- lh := 0
    sep_step -- ls := 0
    sep_step -- lc := 0
    sep_step -- if l < cap
    · have hl_m : 2 * idx + 1 < m := by
        by_contra hnot; simp only [hnot, ↓reduceIte] at hl'; wr_omega
      have hl_eq : l = 2 * idx + 1 := by simp only [hl_m, ↓reduceIte] at hl'; exact hl'
      sep_step -- seq_assoc
      sep_step -- lh := mem[pHeight + l]
      try subst lh
      sep_step -- seq_assoc
      sep_step -- ls := mem[pSize + l]
      try subst ls
      sep_step -- lc := mem[pCmp + l]
      try subst lc
      have hlh_val : (initStepHeight cap m k)[l]'(by rw [hlen_sh]; wr_omega) = heapHeight m (2 * idx + 1) := by
        simp only [initStepHeight, List.getElem_map, List.getElem_range]
        rw [hl_eq]; simp [hl_m, show k ≤ 2 * idx + 1 by wr_omega]
      have hls_val : (initStepSize cap m k)[l]'(by rw [hlen_ss]; wr_omega) = heapSize m (2 * idx + 1) := by
        simp only [initStepSize, List.getElem_map, List.getElem_range]
        rw [hl_eq]; simp [hl_m, show k ≤ 2 * idx + 1 by wr_omega]
      have hlc_val : (initStepCmp cap n m k)[l]'(by rw [hlen_sc]; wr_omega) = heapCmp n m (2 * idx + 1) := by
        simp only [initStepCmp, List.getElem_map, List.getElem_range]
        rw [hl_eq]; simp [hl_m, show k ≤ 2 * idx + 1 by wr_omega]
      have hlh_le : heapHeight m (2 * idx + 1) ≤ m := heapHeight_le_m _ _
      have hls_le : heapSize m (2 * idx + 1) ≤ m := heapSize_le_m _ _
      have hlc_le : heapCmp n m (2 * idx + 1) ≤ m := by unfold heapCmp; split_ifs; wr_omega; exact heapSize_le_m _ _
      sep_step -- rh := 0
      sep_step -- rs := 0
      sep_step -- rc := 0
      sep_step -- if r < cap
      · have hr_m : 2 * idx + 2 < m := by
          by_contra hnot; simp only [hnot, ↓reduceIte] at hr'; wr_omega
        have hr_eq : r = 2 * idx + 2 := by simp only [hr_m, ↓reduceIte] at hr'; exact hr'
        sep_step -- seq_assoc
        sep_step -- rh := mem[pHeight + r]
        try subst rh
        sep_step -- seq_assoc
        sep_step -- rs := mem[pSize + r]
        try subst rs
        sep_step -- rc := mem[pCmp + r]
        try subst rc
        have hrh_val : (initStepHeight cap m k)[r]'(by rw [hlen_sh]; wr_omega) = heapHeight m (2 * idx + 2) := by
          simp only [initStepHeight, List.getElem_map, List.getElem_range]
          rw [hr_eq]; simp [hr_m, show k ≤ 2 * idx + 2 by wr_omega]
        have hrs_val : (initStepSize cap m k)[r]'(by rw [hlen_ss]; wr_omega) = heapSize m (2 * idx + 2) := by
          simp only [initStepSize, List.getElem_map, List.getElem_range]
          rw [hr_eq]; simp [hr_m, show k ≤ 2 * idx + 2 by wr_omega]
        have hrc_val : (initStepCmp cap n m k)[r]'(by rw [hlen_sc]; wr_omega) = heapCmp n m (2 * idx + 2) := by
          simp only [initStepCmp, List.getElem_map, List.getElem_range]
          rw [hr_eq]; simp [hr_m, show k ≤ 2 * idx + 2 by wr_omega]
        have hrh_le : heapHeight m (2 * idx + 2) ≤ m := heapHeight_le_m _ _
        have hrs_le : heapSize m (2 * idx + 2) ≤ m := heapSize_le_m _ _
        have hrc_le : heapCmp n m (2 * idx + 2) ≤ m := by unfold heapCmp; split_ifs; wr_omega; exact heapSize_le_m _ _
        have hh_both : heapHeight m idx = 1 + max (heapHeight m (2 * idx + 1)) (heapHeight m (2 * idx + 2)) := by
          rw [hh_eq]; simp [hl_m, hr_m]
        have hs_both : heapSize m idx = 1 + heapSize m (2 * idx + 1) + heapSize m (2 * idx + 2) := by
          rw [hs_eq]; simp [hl_m, hr_m]
        have hc_both : heapCmp n m idx = (if n = 0 then 0 else 1) + heapCmp n m (2 * idx + 1) + heapCmp n m (2 * idx + 2) := by
          rw [hc_eq]; simp [hl_m, hr_m]
        have h1ls_ws : 1 + heapSize m (2 * idx + 1) + heapSize m (2 * idx + 2) < 2 ^ ws := by
          have := heapSize_le_m m idx; wr_omega
        have hblc_ws : (if n = 0 then 0 else 1) + heapCmp n m (2 * idx + 1) + heapCmp n m (2 * idx + 2) < 2 ^ ws := by
          have : heapCmp n m idx ≤ m := by unfold heapCmp; split_ifs; wr_omega; exact heapSize_le_m _ _
          wr_omega
        have hcmp_sum_ws : (initBLList cap n)[k - 1]'(by rw [hlen_bl]; wr_omega) +
            (initStepCmp cap n m k)[l]'(by rw [hlen_sc]; wr_omega) +
            (initStepCmp cap n m k)[r]'(by rw [hlen_sc]; wr_omega) < 2 ^ ws := by
          change (initBLList cap n)[idx]'(by rw [hlen_bl]; wr_omega) + _ + _ < 2 ^ ws
          rw [hbl_val, hlc_val, hrc_val]; exact hblc_ws
        sep_step -- mh := lh
        try subst mh
        sep_step -- if mh < rh
        · sep_step -- mh := rh
          try subst mh
          sep_step -- bl := mem[pBagLen + i]
          try subst bl
          sep_step -- mem[pHeight + i] := mh + 1
          sep_step -- mem[pSize + i] := 1 + ls + rs
          sep_step -- mem[pCmp + i] := bl + lc + rc
          sep_apply (show Assn.list pHeight ((initStepHeight cap m k).set idx ((initStepHeight cap m k)[r]'(by rw [hlen_sh]; wr_omega) + 1)) =
            Assn.list pHeight (initStepHeight cap m idx) from by
            rw [hrh_val, show heapHeight m (2 * idx + 2) + 1 = heapHeight m idx by wr_omega, hh_upd])
          sep_apply (show Assn.list pSize ((initStepSize cap m k).set idx (1 + (initStepSize cap m k)[l]'(by rw [hlen_ss]; wr_omega) + (initStepSize cap m k)[r]'(by rw [hlen_ss]; wr_omega))) =
            Assn.list pSize (initStepSize cap m idx) from by
            rw [hls_val, hrs_val, ← hs_both, hs_upd])
          sep_apply (show Assn.list pCmp ((initStepCmp cap n m k).set idx ((initBLList cap n)[idx]'(by rw [hlen_bl]; wr_omega) + (initStepCmp cap n m k)[l]'(by rw [hlen_sc]; wr_omega) + (initStepCmp cap n m k)[r]'(by rw [hlen_sc]; wr_omega))) =
            Assn.list pCmp (initStepCmp cap n m idx) from by
            rw [hbl_val, hlc_val, hrc_val, ← hc_both, hc_upd])
          sep_step -- bl := 0
        · sep_step -- skip
          sep_step -- bl := mem[pBagLen + i]
          try subst bl
          sep_step -- mem[pHeight + i] := mh + 1
          sep_step -- mem[pSize + i] := 1 + ls + rs
          sep_step -- mem[pCmp + i] := bl + lc + rc
          sep_apply (show Assn.list pHeight ((initStepHeight cap m k).set idx ((initStepHeight cap m k)[l]'(by rw [hlen_sh]; wr_omega) + 1)) =
            Assn.list pHeight (initStepHeight cap m idx) from by
            rw [hlh_val, show heapHeight m (2 * idx + 1) + 1 = heapHeight m idx by wr_omega, hh_upd])
          sep_apply (show Assn.list pSize ((initStepSize cap m k).set idx (1 + (initStepSize cap m k)[l]'(by rw [hlen_ss]; wr_omega) + (initStepSize cap m k)[r]'(by rw [hlen_ss]; wr_omega))) =
            Assn.list pSize (initStepSize cap m idx) from by
            rw [hls_val, hrs_val, ← hs_both, hs_upd])
          sep_apply (show Assn.list pCmp ((initStepCmp cap n m k).set idx ((initBLList cap n)[idx]'(by rw [hlen_bl]; wr_omega) + (initStepCmp cap n m k)[l]'(by rw [hlen_sc]; wr_omega) + (initStepCmp cap n m k)[r]'(by rw [hlen_sc]; wr_omega))) =
            Assn.list pCmp (initStepCmp cap n m idx) from by
            rw [hbl_val, hlc_val, hrc_val, ← hc_both, hc_upd])
          sep_step -- bl := 0
      · have hr_nm : ¬ 2 * idx + 2 < m := fun h => by simp only [h, ↓reduceIte] at hr'; wr_omega
        have hh_l : heapHeight m idx = 1 + heapHeight m (2 * idx + 1) := by rw [hh_eq]; simp [hl_m, hr_nm]
        have hs_l : heapSize m idx = 1 + heapSize m (2 * idx + 1) := by rw [hs_eq]; simp [hl_m, hr_nm]
        have hc_l : heapCmp n m idx = (if n = 0 then 0 else 1) + heapCmp n m (2 * idx + 1) := by rw [hc_eq]; simp [hl_m, hr_nm]
        have hcmp_sum_ws : (initBLList cap n)[k - 1]'(by rw [hlen_bl]; wr_omega) +
            (initStepCmp cap n m k)[l]'(by rw [hlen_sc]; wr_omega) + 0 < 2 ^ ws := by
          change (initBLList cap n)[idx]'(by rw [hlen_bl]; wr_omega) + _ + 0 < 2 ^ ws
          rw [hbl_val, hlc_val]; have : heapCmp n m idx ≤ m := by unfold heapCmp; split_ifs; wr_omega; exact heapSize_le_m _ _
          wr_omega
        sep_step -- skip
        sep_step -- mh := lh
        try subst mh
        sep_step -- if mh < rh (prunes impossible then-branch since rh = 0)
        sep_step -- skip
        sep_step -- bl := mem[pBagLen + i]
        try subst bl
        sep_step -- mem[pHeight + i] := mh + 1
        sep_step -- mem[pSize + i] := 1 + ls + rs
        sep_step -- mem[pCmp + i] := bl + lc + rc
        sep_apply (show Assn.list pHeight ((initStepHeight cap m k).set idx ((initStepHeight cap m k)[l]'(by rw [hlen_sh]; wr_omega) + 1)) =
          Assn.list pHeight (initStepHeight cap m idx) from by
          rw [hlh_val, show heapHeight m (2 * idx + 1) + 1 = heapHeight m idx by wr_omega, hh_upd])
        sep_apply (show Assn.list pSize ((initStepSize cap m k).set idx (1 + (initStepSize cap m k)[l]'(by rw [hlen_ss]; wr_omega) + 0)) =
          Assn.list pSize (initStepSize cap m idx) from by
          rw [hls_val, Nat.add_zero, ← hs_l, hs_upd])
        sep_apply (show Assn.list pCmp ((initStepCmp cap n m k).set idx ((initBLList cap n)[idx]'(by rw [hlen_bl]; wr_omega) + (initStepCmp cap n m k)[l]'(by rw [hlen_sc]; wr_omega) + 0)) =
          Assn.list pCmp (initStepCmp cap n m idx) from by
          rw [hbl_val, hlc_val, Nat.add_zero, ← hc_l, hc_upd])
        sep_step -- bl := 0
    · have hl_nm : ¬ 2 * idx + 1 < m := fun h => by simp only [h, ↓reduceIte] at hl'; wr_omega
      have hr_nm : ¬ 2 * idx + 2 < m := by wr_omega
      have hh_0 : heapHeight m idx = 1 := by rw [hh_eq]; simp [hl_nm, hr_nm]
      have hs_0 : heapSize m idx = 1 := by rw [hs_eq]; simp [hl_nm, hr_nm]
      have hc_0 : heapCmp n m idx = if n = 0 then 0 else 1 := by rw [hc_eq]; simp [hl_nm, hr_nm]
      sep_step -- skip
      sep_step -- rh := 0
      sep_step -- rs := 0
      sep_step -- rc := 0
      sep_step -- if r < cap
      · exfalso; simp only [hr_nm, ↓reduceIte] at hr'; wr_omega
      · sep_step -- skip
        sep_step -- mh := lh
        try subst mh
        sep_step -- if mh < rh (prunes impossible then-branch)
        sep_step -- skip
        sep_step -- bl := mem[pBagLen + i]
        try subst bl
        sep_step -- mem[pHeight + i] := mh + 1
        sep_step -- mem[pSize + i] := 1 + ls + rs
        sep_step -- mem[pCmp + i] := bl + lc + rc
        sep_apply (show Assn.list pHeight ((initStepHeight cap m k).set idx (0 + 1)) =
          Assn.list pHeight (initStepHeight cap m idx) from by
          rw [show (0 : ℕ) + 1 = heapHeight m idx by wr_omega, hh_upd])
        sep_apply (show Assn.list pSize ((initStepSize cap m k).set idx (1 + 0 + 0)) =
          Assn.list pSize (initStepSize cap m idx) from by
          rw [show (1 : ℕ) + 0 + 0 = heapSize m idx by wr_omega, hs_upd])
        sep_apply (show Assn.list pCmp ((initStepCmp cap n m k).set idx ((initBLList cap n)[idx]'(by rw [hlen_bl]; wr_omega) + 0 + 0)) =
          Assn.list pCmp (initStepCmp cap n m idx) from by
          rw [hbl_val, Nat.add_zero, ← hc_0, hc_upd])
        sep_step -- bl := 0
  · rcases st with ⟨k, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk0 : k = 0 := by wr_omega
    subst hk0
    sep_step -- return 0

end WramInitEmpty

/-! ## Section 2: `tdPathToRoot` (`O(dep[u] + 1)`) -/

section WramPathToRoot

/-- Pure model of bottom-up root path `[u, parent u, ..., root]`. -/
def tdPathModel (cap : ℕ) (parList : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, cur =>
    if cur < cap then cur :: tdPathModel cap parList fuel (parList.getD cur cap)
    else []

lemma tdPathModel_congr (cap : ℕ) (parList depList : List ℕ)
    (hdec : ∀ x < cap, parList.getD x cap < cap → depList.getD (parList.getD x cap) 0 < depList.getD x 0)
    {f1 f2 cur : ℕ}
    (hf1 : cur < cap → depList.getD cur 0 + 1 ≤ f1)
    (hf2 : cur < cap → depList.getD cur 0 + 1 ≤ f2) :
    tdPathModel cap parList f1 cur = tdPathModel cap parList f2 cur := by
  induction f1 generalizing f2 cur with
  | zero =>
    have hnot : ¬ cur < cap := fun h => by have := hf1 h; wr_omega
    cases f2 <;> simp [tdPathModel, hnot]
  | succ f1 ih =>
    cases f2 with
    | zero =>
      have hnot : ¬ cur < cap := fun h => by have := hf2 h; wr_omega
      simp [tdPathModel, hnot]
    | succ f2 =>
      simp only [tdPathModel]
      split_ifs with hlt
      · congr 1
        refine ih (fun hp => ?_) (fun hp => ?_)
        · have := hdec cur hlt hp; have := hf1 hlt; wr_omega
        · have := hdec cur hlt hp; have := hf2 hlt; wr_omega
      · rfl

/-- Walks `parent` pointers from `u` to root, storing `[u, parent u, ..., root]` in `pOut`. -/
wram_def tdPathToRoot (pPar, pOut, cap, u) {
  cur := u
  len := 0
  while cur < cap {
    mem[pOut + len] := cur
    len := len + 1
    cur := mem[pPar + cur]
  }
  return len
}

structure TDPathIn where
  cap : ℕ
  capOut : ℕ
  u : ℕ
  parList : List ℕ
  depList : List ℕ

def tdPathToRootSpec (ws : ℕ) : Spec TDPathIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pOut : ℕ),
      let fuel := d.depList.getD d.u 0 + 1
      ⌜args = [pPar, pOut, d.cap, d.u] ∧
        d.parList.length = d.cap ∧ d.u < d.cap ∧ fuel ≤ d.capOut ∧
        (∀ x < d.cap, d.parList.getD x d.cap ≤ d.cap) ∧
        (∀ x < d.cap, d.parList.getD x d.cap < d.cap →
          d.depList.getD (d.parList.getD x d.cap) 0 < d.depList.getD x 0) ∧
        d.cap + d.capOut + 16 < 2 ^ ws⌝ *
      Assn.list pPar d.parList *
      Assn.block pOut d.capOut
  post := fun d args o =>
    ⨆ (pPar : ℕ) (pOut : ℕ),
      let path := tdPathModel d.cap d.parList (d.depList.getD d.u 0 + 1) d.u
      ⌜args = [pPar, pOut, d.cap, d.u] ∧ o = path.length⌝ *
      Assn.list pPar d.parList *
      Assn.list pOut path *
      Assn.block (pOut + path.length) (d.capOut - path.length)

private irreducible_def TDPathInv (d : TDPathIn) (cur : ℕ) (acc : List ℕ) : Prop :=
  let rem := if cur < d.cap then d.depList.getD cur 0 + 1 else 0
  cur ≤ d.cap ∧ acc.length + rem ≤ d.capOut ∧
  acc ++ tdPathModel d.cap d.parList rem cur =
    tdPathModel d.cap d.parList (d.depList.getD d.u 0 + 1) d.u

set_option maxHeartbeats 600000 in
theorem tdPathToRoot_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdPathToRoot) :
    Meets ws prog f ((tdPathToRootSpec ws).withCost fun d _ => 50 * (d.depList.getD d.u 0 + 1) + 20) := by
  sep_enter d with hplen hu hfuel hple hdec hws
  sep_apply (show Assn.block pOut d.capOut =
    ⨆ initO : List ℕ, ⌜initO.length = d.capOut⌝ * Assn.list pOut initO from rfl)
  sep_words
  have hpPar_end : pPar + d.cap ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpOut_end : pOut + d.capOut ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pOut) h)
  sep_apply (show Assn.block pOut d.capOut = Assn.list pOut [] * Assn.block (pOut + ([] : List ℕ).length) (d.capOut - ([] : List ℕ).length) from by simp)
  sep_step -- cur := u
  sep_step -- len := 0
  sep_while (fun st : ℕ × List ℕ =>
    let cur := st.1
    let acc := st.2
    let rem := if cur < d.cap then d.depList.getD cur 0 + 1 else 0
    (⟨[pPar, pOut, d.cap, d.u, cur, acc.length],
      TDPathInv d cur acc,
      50 * rem + 12,
      [Assn.list pPar d.parList,
       Assn.list pOut acc,
       Assn.block (pOut + acc.length) (d.capOut - acc.length)]⟩ : SInv))
    (fun st => if st.1 < d.cap then d.depList.getD st.1 0 + 1 else 0)
    from (d.u, []) with st
  · rcases st with ⟨cur, acc⟩
    rw [TDPathInv_def] at hinv
    rcases hinv with ⟨hcur_le, hlen_le, hpath_eq⟩
    have hcur_lt : cur < d.cap := by wr_omega
    simp only [hcur_lt, ↓reduceIte] at hlen_le hpath_eq ⊢
    wr_set rem := d.depList.getD cur 0 + 1
    wr_set nxt := d.parList.getD cur d.cap
    have hnxt_le : nxt ≤ d.cap := hple cur hcur_lt
    have hpar_get : d.parList[cur]'(by wr_omega) = nxt := by
      rw [← List.getD_eq_getElem _ d.cap (by wr_omega)]
    have hnxt_rem : (if nxt < d.cap then d.depList.getD nxt 0 + 1 else 0) < d.depList.getD cur 0 + 1 := by
      split_ifs with hlt
      · have hlt' : d.parList.getD cur d.cap < d.cap := hlt
        have hdep_lt := hdec cur hcur_lt hlt'
        change d.depList.getD nxt 0 < d.depList.getD cur 0 at hdep_lt; wr_omega
      · wr_omega
    sep_apply (block_pop_one_dt (pOut + acc.length) (d.capOut - acc.length) (by wr_omega))
    sep_step -- mem[pOut + len] := cur
    sep_apply (show Assn.list pOut acc * Assn.list (pOut + acc.length) [cur] =
      Assn.list pOut (acc ++ [cur]) from (Assn.list_append _ _ _).symm)
    sep_apply (show Assn.block (pOut + acc.length + 1) (d.capOut - acc.length - 1) =
      Assn.block (pOut + (acc ++ [cur]).length) (d.capOut - (acc ++ [cur]).length) from by
      simp [Nat.add_assoc, Nat.sub_sub])
    sep_step -- len := len + 1
    have hinv' : TDPathInv d nxt (acc ++ [cur]) := by
      rw [TDPathInv_def]
      refine ⟨hnxt_le, by simp only [List.length_append, List.length_singleton]; wr_omega, ?_⟩
      have hunf : tdPathModel d.cap d.parList rem cur =
          cur :: tdPathModel d.cap d.parList (rem - 1) nxt := by
        simp only [rem, tdPathModel, hcur_lt, ↓reduceIte, Nat.add_sub_cancel]; rfl
      have hcongr : tdPathModel d.cap d.parList
          (if nxt < d.cap then d.depList.getD nxt 0 + 1 else 0) nxt =
          tdPathModel d.cap d.parList (rem - 1) nxt :=
        tdPathModel_congr d.cap d.parList d.depList hdec
          (fun h => by simp [h])
          (fun h => by
            have h' : d.parList.getD cur d.cap < d.cap := h
            have hdep_lt := hdec cur hcur_lt h'
            change d.depList.getD nxt 0 < d.depList.getD cur 0 at hdep_lt
            dsimp only [rem]; wr_omega)
      rw [hcongr, List.append_assoc, List.singleton_append, ← hunf]; exact hpath_eq
    sep_step -- cur := mem[pPar + cur]
    · rw [hpar_get]; dsimp only [rem]; wr_omega
    · rw [hpar_get]; simp only [hcur_lt, ↓reduceIte]; exact hnxt_rem
    · rw [hpar_get]; exact hinv'
  · rcases st with ⟨cur, acc⟩
    rw [TDPathInv_def] at hinv
    rcases hinv with ⟨hcur_le, hlen_le, hpath_eq⟩
    have hcur_nlt : ¬ cur < d.cap := by wr_omega
    simp only [hcur_nlt, ↓reduceIte, tdPathModel, List.append_nil] at hlen_le hpath_eq ⊢
    subst hpath_eq
    sep_step -- return len
  · rw [TDPathInv_def]; simp only [hu, ↓reduceIte, List.length_nil, zero_add, List.nil_append,
      le_of_lt hu, true_and, and_true]; exact hfuel

end WramPathToRoot

/-! ## Section 3: `tdCheckSharedBag` and `tdClearEdge` (`O(B + 1)`) -/

section WramBagEdgeOps

/-- Decides whether vertices `u` and `v` share a bag (checking membership of the shallower vertex
in the bag of the deeper `topNode`, calling `clIdxOf`). Returns `1` iff found, `0` otherwise. -/
wram_def tdCheckSharedBag (idxOfP : ℕ)
    (pTop, pDep, pBagLen, pBag, cap, B, u, v) {
  tu := mem[pTop + u]
  tv := mem[pTop + v]
  du := mem[pDep + tu]
  dv := mem[pDep + tv]
  if du < dv {
    lx := mem[pBagLen + tv]
    idx := idxOfP(pBag + tv * B, lx, u)
    if idx < lx {
      return 1
    } else {
      return 0
    }
  } else {
    lx := mem[pBagLen + tu]
    idx := idxOfP(pBag + tu * B, lx, v)
    if idx < lx {
      return 1
    } else {
      return 0
    }
  }
}

/-- Clears edge `(u, v)` from `edgeMat[topEdgeNode(u, v)]` in `O(B + 1)` time and returns
`x = topEdgeNode(u, v)` (`[Dyn2023, §7.1]` edge deletion). -/
wram_def tdClearEdge (idxOfP : ℕ)
    (pTop, pDep, pBagLen, pBag, pEdges, B, u, v) {
  tu := mem[pTop + u]
  tv := mem[pTop + v]
  du := mem[pDep + tu]
  dv := mem[pDep + tv]
  x := tu
  if du < dv {
    x := tv
  }
  lx := mem[pBagLen + x]
  px := pBag + x * B
  i := idxOfP(px, lx, u)
  j := idxOfP(px, lx, v)
  pe := pEdges + x * (B * B)
  mem[pe + i * B + j] := 0
  mem[pe + j * B + i] := 0
  return x
}

/-- Toggles colour bit `col` of `vcol[u]` in `O(1)` time (`[KPS, Theorem 4.4]`). -/
wram_def tdFlipVertexColor (pVCol, u, col) {
  old := mem[pVCol + u]
  bit := 1 <<< col
  mem[pVCol + u] := old ^^^ bit
  return 0
}

def tdFlipVertexColorSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (vcol, u, col) args =>
    ⨆ pVCol : ℕ,
      ⌜args = [pVCol, u, col] ∧ u < vcol.length ∧ 2 ^ col < 2 ^ ws⌝ *
      Assn.list pVCol vcol
  post := fun (vcol, u, col) args o =>
    ⨆ pVCol : ℕ,
      ⌜args = [pVCol, u, col] ∧ o = 0⌝ *
      Assn.list pVCol (vcol.set u ((vcol.getD u 0) ^^^ (1 <<< col)))

theorem tdFlipVertexColor_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdFlipVertexColor) :
    Meets ws prog f ((tdFlipVertexColorSpec ws).withCost fun _ _ => 30) := by
  sep_enter ⟨vcol, u, col⟩ with hu hpow
  sep_words
  have hbit_ws : (1 : ℕ) <<< col < 2 ^ ws := by rw [Nat.one_shiftLeft]; exact hpow
  have hold_ws : vcol[u]'hu < 2 ^ ws := hwords_1 _ (List.getElem_mem hu)
  have hxor_ws : vcol[u]'hu ^^^ ((1 : ℕ) <<< col) < 2 ^ ws := Nat.xor_lt_two_pow hold_ws hbit_ws
  sep_step -- old := mem[pVCol + u]
  sep_step -- bit := 1 <<< col
  sep_step -- mem[pVCol + u] := old ^^^ bit
  sep_apply (show Assn.list pVCol (vcol.set u ((vcol[u]'hu) ^^^ (1 <<< col))) =
    Assn.list pVCol (vcol.set u ((vcol.getD u 0) ^^^ (1 <<< col))) from by
    rw [List.getD_eq_getElem vcol 0 hu])
  sep_step -- return 0

end WramBagEdgeOps

/-! ## Section 4: Composed Deterministic Dynamic TD Module (`dynTDMod`) -/

section WramDynTDMod

/-- Complete deterministic Word-RAM module for dynamic tree decomposition operations (`[Dyn2023, §7]`). -/
def dynTDMod : Module String :=
  ⟨[
    ("tdInitEmptyTree", fun _ => tdInitEmptyTree),
    ("tdInitEmptyStats", fun _ => tdInitEmptyStats),
    ("tdPathToRoot", fun _ => tdPathToRoot),
    ("tdCheckSharedBag", fun i => tdCheckSharedBag (i "clIdxOf")),
    ("tdClearEdge", fun i => tdClearEdge (i "clIdxOf")),
    ("tdFlipVertexColor", fun _ => tdFlipVertexColor)
  ]⟩

theorem dynTDMod_noRand : dynTDMod.NoRand := by
  wram_no_rand

end WramDynTDMod

end MinorDecomp.Dyn
