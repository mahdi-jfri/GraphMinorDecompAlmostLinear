module

public import MinorDecomp.Planarity.DfsMath
public import WordRAM.Std.Array
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Cost.Dominated
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time iterative DFS orientation on the word RAM

This file implements Pass 1A of Brandes' left-right planarity test: an iterative depth-first
search (`dfsOrient`, calling `dfsFromRoot`) over the incidence arrays `incArrays o nb ed G` of a
simple graph `G`.

In `O(n + m)` time, it computes:
* `height[0 .. n - 1]`: depth of each vertex in its DFS tree,
* `parentEdge[0 .. n - 1]`: incoming tree edge (`< m`), or `m` if the vertex is a root,
* `edgeSrc[0 .. m - 1]`, `edgeDst[0 .. m - 1]`: oriented endpoints of each edge,
* `edgeKind[0 .. m - 1]`: `1` for tree edges, `2` for back edges,
* `postOrder[0 .. n - 1]`: a postorder permutation of `0, …, n - 1`,

and proves that these arrays form a valid `DfsForest G` (`DfsInv.toDfsForest`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Planarity

/-! ## Pure state and invariant for iterative DFS -/

/-- State of the iterative DFS arrays and stack/postorder counters. -/
structure DfsState where
  curIdx : List ℕ
  height : List ℕ
  parentEdge : List ℕ
  edgeSrc : List ℕ
  edgeDst : List ℕ
  edgeKind : List ℕ
  stack : List ℕ
  postOrder : List ℕ
  sp : ℕ
  postCnt : ℕ

namespace DfsState

/-- Convert the array representation of `parentEdge` (`m` = `none`, `e < m` = `some e`) to `Option ℕ`. -/
def parentOpt (m : ℕ) (pe : List ℕ) (v : ℕ) : Option ℕ :=
  let e := pe.getD v m
  if e < m then some e else none

/-- Total number of incidences scanned so far across all vertices `0, …, n - 1`. -/
def scannedCount (G : Graph) (curIdx : List ℕ) : ℕ :=
  ((List.range G.n).map fun u => curIdx.getD u 0 - start (incNbrList G) u).sum

/-- Remaining work measure for the DFS: unscanned incidences plus unfinished vertices. -/
def remWork (G : Graph) (st : DfsState) : ℕ :=
  (2 * G.m - scannedCount G st.curIdx) + (G.n - st.postCnt)

/-- Invariant of the iterative DFS on a simple graph `G`. -/
structure Inv (G : Graph) (st : DfsState) : Prop where
  len_cur : st.curIdx.length = G.n
  len_h : st.height.length = G.n
  len_pe : st.parentEdge.length = G.n
  len_src : st.edgeSrc.length = G.m
  len_dst : st.edgeDst.length = G.m
  len_kind : st.edgeKind.length = G.m
  len_stk : st.stack.length = G.n
  len_post : st.postOrder.length = G.n
  sp_le : st.sp ≤ G.n
  post_le : st.postCnt ≤ G.n
  cur_bounds : ∀ u < G.n,
    start (incNbrList G) u ≤ st.curIdx.getD u 0 ∧
      st.curIdx.getD u 0 ≤ start (incNbrList G) (u + 1)
  scanned_oriented : ∀ u < G.n, ∀ j,
    start (incNbrList G) u ≤ j → j < st.curIdx.getD u 0 →
      st.edgeKind.getD ((incEdges G).getD j 0) 0 ≠ 0
  active_nodup : (st.stack.take st.sp).Nodup
  done_nodup : (st.postOrder.take st.postCnt).Nodup
  active_done_disj : ∀ x, x ∈ st.stack.take st.sp → x ∉ st.postOrder.take st.postCnt
  active_lt : ∀ x ∈ st.stack.take st.sp, x < G.n
  done_lt : ∀ x ∈ st.postOrder.take st.postCnt, x < G.n
  height_bound : ∀ v < G.n, st.height.getD v 0 ≤ G.n
  visited_iff : ∀ v < G.n,
    st.height.getD v 0 < G.n ↔
      v ∈ st.stack.take st.sp ∨ v ∈ st.postOrder.take st.postCnt
  done_finished : ∀ v ∈ st.postOrder.take st.postCnt,
    st.curIdx.getD v 0 = start (incNbrList G) (v + 1)
  stack_height : ∀ i < st.sp, st.height.getD (st.stack.getD i 0) 0 = i
  stack_root : 0 < st.sp → st.parentEdge.getD (st.stack.getD 0 0) 0 = G.m
  stack_step : ∀ i, i + 1 < st.sp →
    ∃ e < G.m,
      st.parentEdge.getD (st.stack.getD (i + 1) 0) 0 = e ∧
      st.edgeKind.getD e 0 = 1 ∧
      st.edgeSrc.getD e 0 = st.stack.getD i 0 ∧
      st.edgeDst.getD e 0 = st.stack.getD (i + 1) 0
  edge_kind_le : ∀ e < G.m, st.edgeKind.getD e 0 ≤ 2
  edge_oriented : ∀ e (he : e < G.m), st.edgeKind.getD e 0 ≠ 0 →
    Joins (G.edge ⟨e, he⟩) (st.edgeSrc.getD e 0) (st.edgeDst.getD e 0) ∧
    st.height.getD (st.edgeSrc.getD e 0) 0 < G.n ∧
    st.height.getD (st.edgeDst.getD e 0) 0 < G.n
  tree_spec : ∀ e < G.m, st.edgeKind.getD e 0 = 1 →
    st.parentEdge.getD (st.edgeDst.getD e 0) 0 = e ∧
    st.height.getD (st.edgeDst.getD e 0) 0 = st.height.getD (st.edgeSrc.getD e 0) 0 + 1 ∧
    (st.edgeSrc.getD e 0 ∈ st.postOrder.take st.postCnt →
      st.edgeDst.getD e 0 ∈ st.postOrder.take st.postCnt ∧
      (st.postOrder.take st.postCnt).idxOf (st.edgeDst.getD e 0) <
        (st.postOrder.take st.postCnt).idxOf (st.edgeSrc.getD e 0))
  back_spec : ∀ e < G.m, st.edgeKind.getD e 0 = 2 →
    IsAnc (parentOpt G.m st.parentEdge) (fun x => st.edgeSrc.getD x 0)
      (st.edgeDst.getD e 0) (st.edgeSrc.getD e 0)
  parent_spec : ∀ v < G.n,
    if st.height.getD v 0 = G.n then
      st.parentEdge.getD v 0 = G.m
    else
      st.parentEdge.getD v 0 = G.m ∧ st.height.getD v 0 = 0 ∨
      ∃ e < G.m, st.parentEdge.getD v 0 = e ∧ st.edgeKind.getD e 0 = 1 ∧
        st.edgeDst.getD e 0 = v ∧
        st.height.getD v 0 = st.height.getD (st.edgeSrc.getD e 0) 0 + 1

/-! ### Helper lemmas for `scannedCount` and `List.getD` -/

private theorem getD_set_self' {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_set_ne' {l : List ℕ} {i j v : ℕ} (h : j ≠ i) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, Ne.symm h]

theorem scannedCount_le {G : Graph} (hG : G.IsSimple) {curIdx : List ℕ}
    (hb : ∀ u < G.n, start (incNbrList G) u ≤ curIdx.getD u 0 ∧
      curIdx.getD u 0 ≤ start (incNbrList G) (u + 1)) :
    scannedCount G curIdx ≤ 2 * G.m := by
  rw [← start_incNbrList_n hG]
  unfold scannedCount
  suffices ∀ k ≤ G.n,
      ((List.range k).map fun u => curIdx.getD u 0 - start (incNbrList G) u).sum ≤
        start (incNbrList G) k from this G.n le_rfl
  intro k hk
  induction k with
  | zero => simp [start]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      start_succ]
    have h1 := ih (by wr_omega)
    have h2 := hb k (by wr_omega)
    rw [start_succ] at h2
    wr_omega

theorem scannedCount_set_succ {G : Graph} {curIdx : List ℕ} {u : ℕ}
    (hu : u < G.n) (hlen : curIdx.length = G.n)
    (hlo : start (incNbrList G) u ≤ curIdx.getD u 0) :
    scannedCount G (curIdx.set u (curIdx.getD u 0 + 1)) = scannedCount G curIdx + 1 := by
  unfold scannedCount
  suffices ∀ k ≤ G.n,
      ((List.range k).map fun x => (curIdx.set u (curIdx.getD u 0 + 1)).getD x 0 -
        start (incNbrList G) x).sum =
      ((List.range k).map fun x => curIdx.getD x 0 - start (incNbrList G) x).sum +
        if u < k then 1 else 0 by
    simpa [hu] using this G.n le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih (by wr_omega)]
    by_cases huk : k = u
    · subst huk
      rw [getD_set_self' (by wr_omega)]
      simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
      wr_omega
    · rw [getD_set_ne' huk]
      by_cases hlt : u < k
      · have hlt' : u < k + 1 := by wr_omega
        simp only [hlt, hlt', ↓reduceIte]; wr_omega
      · have hlt' : ¬ u < k + 1 := by wr_omega
        simp only [hlt, hlt', ↓reduceIte]; wr_omega

theorem scannedCount_init (G : Graph) :
    scannedCount G ((incOffsets G).take G.n) = 0 := by
  unfold scannedCount
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  have hget : ((incOffsets G).take G.n).getD u 0 = start (incNbrList G) u := by
    rw [List.getD_eq_getElem _ _ (by simp [length_incOffsets]; wr_omega), List.getElem_take,
      ← List.getD_eq_getElem _ 0 (by rw [length_incOffsets]; wr_omega)]
    exact offsets_getD _ (by wr_omega)
  rw [hget, Nat.sub_self]

/-- In `incArrays`, entry `k` in `[start u, start (u + 1))` gives `(incNbrs[k], incEdges[k]) ∈ incidences G u`. -/
theorem incArrays_mem {G : Graph} (hG : G.IsSimple) {u k : ℕ} (hu : u < G.n)
    (hlo : start (incNbrList G) u ≤ k) (hhi : k < start (incNbrList G) (u + 1)) :
    ∃ hj : (incEdges G).getD k 0 < G.m,
      Joins (G.edge ⟨(incEdges G).getD k 0, hj⟩) u ((incNbrs G).getD k 0) ∧
      (incNbrs G).getD k 0 < G.n ∧ (incNbrs G).getD k 0 ≠ u := by
  wr_set r := k - start (incNbrList G) u
  have hk_eq : k = start (incNbrList G) u + r := by wr_omega
  have hr_lt : r < (incidences G u).length := by
    rw [start_succ, length_incNbrList] at hhi; wr_omega
  have hnb : (incNbrs G).getD k 0 = ((incidences G u)[r]'hr_lt).1 := by
    rw [hk_eq, incNbrs, targets_getD hu (by rw [length_incNbrList]; exact hr_lt)]
    rw [incNbrList, List.getD_eq_getElem _ _ (by simp; exact hr_lt), List.getElem_map]
  have hed : (incEdges G).getD k 0 = ((incidences G u)[r]'hr_lt).2 := by
    rw [hk_eq, incEdges, ← start_incEdgeList, targets_getD hu (by rw [length_incEdgeList]; exact hr_lt)]
    rw [incEdgeList, List.getD_eq_getElem _ _ (by simp; exact hr_lt), List.getElem_map]
  have hmem : ((incNbrs G).getD k 0, (incEdges G).getD k 0) ∈ incidences G u := by
    rw [hnb, hed]; exact List.getElem_mem hr_lt
  obtain ⟨hj, hjoins⟩ := (mem_incidences_iff hG).mp hmem
  have hv_e := hG.1 _ (List.getElem_mem hj)
  have hne := hG.2.1 _ (List.getElem_mem hj)
  rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hj, Or.inl ⟨h1, h2⟩, h2 ▸ hv_e.2, fun h => hne (h1.trans (h.symm.trans h2.symm))⟩
  · exact ⟨hj, Or.inr ⟨h1, h2⟩, h1 ▸ hv_e.1, fun h => hne (h1.trans (h.trans h2.symm))⟩

/-- Every edge `e < G.m` incident to `u` appears at some index `j` in `[start u, start (u + 1))`. -/
theorem exists_inc_of_joins {G : Graph} (hG : G.IsSimple) {u v e : ℕ}
    (he : e < G.m) (hjoins : Joins (G.edge ⟨e, he⟩) u v) :
    u < G.n ∧ ∃ j, start (incNbrList G) u ≤ j ∧ j < start (incNbrList G) (u + 1) ∧
      (incEdges G).getD j 0 = e := by
  have hv_e := hG.1 _ (List.getElem_mem he)
  have hu : u < G.n := by
    rcases hjoins with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ hv_e.1
    · exact h2 ▸ hv_e.2
  have hmem : (v, e) ∈ incidences G u := (mem_incidences_iff hG).mpr ⟨he, hjoins⟩
  obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨hu, start (incNbrList G) u + r, Nat.le_add_right _ _, ?_, ?_⟩
  · rw [start_succ, length_incNbrList]; wr_omega
  · rw [incEdges, ← start_incEdgeList, targets_getD hu (by rw [length_incEdgeList]; exact hr),
      incEdgeList, List.getD_eq_getElem _ _ (by simp; exact hr), List.getElem_map, hget]

/-- Any two vertices on the active stack satisfy `IsAnc` in stack order. -/
theorem Inv.stack_anc {G : Graph} {st : DfsState} (hinv : st.Inv G) {i j : ℕ}
    (hij : i ≤ j) (hj : j < st.sp) :
    IsAnc (parentOpt G.m st.parentEdge) (fun x => st.edgeSrc.getD x 0)
      (st.stack.getD i 0) (st.stack.getD j 0) := by
  induction hij with
  | refl => exact Relation.ReflTransGen.refl
  | @step k _ ih =>
    obtain ⟨e, he, hpe, _, hsrc, _⟩ := hinv.stack_step k (by wr_omega)
    have hk1_act : st.stack.getD (k + 1) 0 ∈ st.stack.take st.sp := by
      have hlt : k + 1 < (st.stack.take st.sp).length := by
        rw [List.length_take, hinv.len_stk, Nat.min_eq_left hinv.sp_le]; wr_omega
      have : (st.stack.take st.sp)[k + 1]'hlt = st.stack.getD (k + 1) 0 := by
        rw [List.getElem_take, ← List.getD_eq_getElem st.stack 0 (by rw [hinv.len_stk]; have := hinv.sp_le; wr_omega)]
      exact this ▸ List.getElem_mem hlt
    have hk1_lt : st.stack.getD (k + 1) 0 < G.n := hinv.active_lt _ hk1_act
    have hpe_eq : st.parentEdge.getD (st.stack.getD (k + 1) 0) G.m =
        st.parentEdge.getD (st.stack.getD (k + 1) 0) 0 := by
      wr_set w := st.stack.getD (k + 1) 0
      rw [List.getD_eq_getElem _ _ (by rw [hinv.len_pe]; exact hk1_lt),
        List.getD_eq_getElem _ _ (by rw [hinv.len_pe]; exact hk1_lt)]
    have hopt : parentOpt G.m st.parentEdge (st.stack.getD (k + 1) 0) = some e := by
      unfold parentOpt; rw [hpe_eq, hpe]; simp [he]
    exact Relation.ReflTransGen.tail (ih (by wr_omega)) ⟨e, hopt, hsrc⟩

/-- If `IsAnc` holds before setting `parentEdge[v] := e` for an unvisited `v` (and setting
`edgeSrc[e] := u` for an unoriented `e`), it still holds after, provided the ancestor path only
passes through already-visited vertices. -/
theorem isAnc_mono_set {m : ℕ} {pe src : List ℕ} {v e u a b : ℕ}
    (hv_unvis : pe.getD v m = m)
    (he_unused : ∀ x, pe.getD x m ≠ e)
    (h : IsAnc (parentOpt m pe) (fun x => src.getD x 0) a b) :
    IsAnc (parentOpt m (pe.set v e)) (fun x => (src.set e u).getD x 0) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    obtain ⟨e', hpe', hsrc'⟩ := hxy
    simp only [parentOpt] at hpe'
    split_ifs at hpe' with hlt
    injection hpe' with heq
    subst heq
    have hy_ne : y ≠ v := by
      intro h; subst h; wr_omega
    have he'_ne : pe.getD y m ≠ e := he_unused y
    have hpe_new : parentOpt m (pe.set v e) y = some (pe.getD y m) := by
      unfold parentOpt
      have : (pe.set v e).getD y m = pe.getD y m := by
        simp [List.getD_eq_getElem?_getD, Ne.symm hy_ne]
      dsimp only; rw [this]; simp only [hlt, ↓reduceIte]
    have hsrc_new : (src.set e u).getD (pe.getD y m) 0 = src.getD (pe.getD y m) 0 :=
      getD_set_ne' he'_ne
    exact Relation.ReflTransGen.tail ih ⟨pe.getD y m, hpe_new, hsrc_new.trans hsrc'⟩

/-- Setting `edgeSrc[e] := u` for an unoriented edge `e` (not appearing in `parentEdge`)
preserves `IsAnc`. -/
theorem isAnc_mono_src {m : ℕ} {pe src : List ℕ} {e u a b : ℕ}
    (he_unused : ∀ x, pe.getD x m ≠ e)
    (h : IsAnc (parentOpt m pe) (fun x => src.getD x 0) a b) :
    IsAnc (parentOpt m pe) (fun x => (src.set e u).getD x 0) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    obtain ⟨e', hpe', hsrc'⟩ := hxy
    simp only [parentOpt] at hpe'
    split_ifs at hpe' with hlt
    injection hpe' with heq
    subst heq
    have he'_ne : pe.getD y m ≠ e := he_unused y
    have hsrc_new : (src.set e u).getD (pe.getD y m) 0 = src.getD (pe.getD y m) 0 :=
      getD_set_ne' he'_ne
    exact Relation.ReflTransGen.tail ih
      ⟨pe.getD y m, by unfold parentOpt; dsimp only; simp only [hlt, ↓reduceIte],
        hsrc_new.trans hsrc'⟩

private theorem length_le_of_nodup' {n : ℕ} {l : List ℕ} (hl : l.Nodup) (h : ∀ x ∈ l, x < n) :
    l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hl]
  calc l.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card fun x hx => Finset.mem_range.mpr (h x (List.mem_toFinset.mp hx))
    _ = n := Finset.card_range n

/-- Helper: `sp + postCnt ≤ G.n` from `active_nodup`, `done_nodup`, `active_done_disj`, and `< G.n`. -/
theorem Inv.sp_add_post_le {G : Graph} {st : DfsState} (hinv : st.Inv G) :
    st.sp + st.postCnt ≤ G.n := by
  have hnd : (st.stack.take st.sp ++ st.postOrder.take st.postCnt).Nodup :=
    List.nodup_append.mpr ⟨hinv.active_nodup, hinv.done_nodup,
      fun a ha b hb heq => hinv.active_done_disj a ha (heq ▸ hb)⟩
  have hlt : ∀ x ∈ st.stack.take st.sp ++ st.postOrder.take st.postCnt, x < G.n := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hinv.active_lt x h1
    · exact hinv.done_lt x h2
  have hlen := length_le_of_nodup' hnd hlt
  rw [List.length_append, List.length_take, List.length_take, hinv.len_stk, hinv.len_post,
    Nat.min_eq_left hinv.sp_le, Nat.min_eq_left hinv.post_le] at hlen
  exact hlen

/-- Helper: an unvisited vertex implies `sp + postCnt < G.n`. -/
theorem Inv.sp_add_post_lt_of_unvis {G : Graph} {st : DfsState} (hinv : st.Inv G)
    {v : ℕ} (hv : v < G.n) (hunvis : st.height.getD v 0 = G.n) :
    st.sp + st.postCnt < G.n := by
  have hnot : v ∉ st.stack.take st.sp ++ st.postOrder.take st.postCnt := by
    intro hm
    have hlt := (hinv.visited_iff v hv).mpr (List.mem_append.mp hm)
    wr_omega
  have hnd : (v :: (st.stack.take st.sp ++ st.postOrder.take st.postCnt)).Nodup :=
    List.nodup_cons.mpr ⟨hnot, List.nodup_append.mpr ⟨hinv.active_nodup, hinv.done_nodup,
      fun a ha b hb heq => hinv.active_done_disj a ha (heq ▸ hb)⟩⟩
  have hlt : ∀ x ∈ v :: (st.stack.take st.sp ++ st.postOrder.take st.postCnt), x < G.n := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv
    · rcases List.mem_append.mp hx with h1 | h2
      · exact hinv.active_lt x h1
      · exact hinv.done_lt x h2
  have hlen := length_le_of_nodup' hnd hlt
  rw [List.length_cons, List.length_append, List.length_take, List.length_take, hinv.len_stk,
    hinv.len_post, Nat.min_eq_left hinv.sp_le, Nat.min_eq_left hinv.post_le] at hlen
  wr_omega

/-- Helper: an unoriented edge `e < G.m` cannot appear as `parentEdge[x]` for any `x`. -/
theorem Inv.parentEdge_ne_of_unoriented {G : Graph} {st : DfsState} (hinv : st.Inv G)
    {e : ℕ} (he : e < G.m) (h0 : st.edgeKind.getD e 0 = 0) (x : ℕ) :
    st.parentEdge.getD x G.m ≠ e := by
  by_cases hx : x < G.n
  · have hps := hinv.parent_spec x hx
    have hpe_eq : st.parentEdge.getD x G.m = st.parentEdge.getD x 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [hinv.len_pe]; exact hx),
        List.getD_eq_getElem _ _ (by rw [hinv.len_pe]; exact hx)]
    rw [hpe_eq]
    split_ifs at hps with hh
    · wr_omega
    · rcases hps with ⟨hpm, _⟩ | ⟨e', _, hpe', hk1, _, _⟩
      · wr_omega
      · intro h; subst h; rw [hpe'] at h0; wr_omega
  · rw [List.getD_eq_default _ _ (by rw [hinv.len_pe]; wr_omega)]; wr_omega

/-- Helper: `take (k + 1)` of `l.set k x` when `k < l.length` equals `l.take k ++ [x]`. -/
private theorem take_set_succ {l : List ℕ} {k x : ℕ} (hk : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  apply List.ext_getElem
  · simp [hk]; wr_omega
  · intro i hi _
    rw [List.length_take, List.length_set, Nat.min_eq_left (by wr_omega)] at hi
    rw [List.getElem_take]
    by_cases hik : i = k
    · subst hik
      rw [List.getElem_set_self, List.getElem_append_right (by simp)]
      simp [Nat.min_eq_left (le_of_lt hk)]
    · rw [List.getElem_set_ne (Ne.symm hik), List.getElem_append_left (by simp; wr_omega),
        List.getElem_take]

/-! ### Transition 0: initial state -/

/-- Initial state before scanning any vertices satisfies `Inv G`. -/
theorem Inv.init (G : Graph) :
    Inv G ⟨(incOffsets G).take G.n, List.replicate G.n G.n, List.replicate G.n G.m,
      List.replicate G.m 0, List.replicate G.m 0, List.replicate G.m 0,
      List.replicate G.n 0, List.replicate G.n 0, 0, 0⟩ := by
  have hcur : ∀ u < G.n, ((incOffsets G).take G.n).getD u 0 = start (incNbrList G) u := by
    intro u hu
    rw [List.getD_eq_getElem _ _ (by simp [length_incOffsets]; wr_omega), List.getElem_take,
      ← List.getD_eq_getElem _ 0 (by rw [length_incOffsets]; wr_omega)]
    exact offsets_getD (n := G.n) (incNbrList G) (by wr_omega)
  have hrep : ∀ (k v i : ℕ), i < k → (List.replicate k v).getD i 0 = v := by
    intro k v i hi
    rw [List.getD_eq_getElem _ _ (by simp; exact hi), List.getElem_replicate]
  refine ⟨by simp [length_incOffsets], by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, Nat.zero_le _, Nat.zero_le _, ?_, ?_, by simp, by simp, by simp, by simp, by simp,
    ?_, ?_, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; rw [hcur u hu]; exact ⟨le_rfl, start_mono _ (Nat.le_succ u)⟩
  · intro u hu j hlo hhi; rw [hcur u hu] at hhi; wr_omega
  · intro v hv; rw [hrep G.n G.n v hv]
  · intro v hv; rw [hrep G.n G.n v hv]; simp
  · intro e he; rw [hrep G.m 0 e he]; wr_omega
  · intro e he hne; rw [hrep G.m 0 e he] at hne; exact absurd rfl hne
  · intro e he h1; rw [hrep G.m 0 e he] at h1; wr_omega
  · intro e he h2; rw [hrep G.m 0 e he] at h2; wr_omega
  · intro v hv; rw [hrep G.n G.n v hv, hrep G.n G.m v hv]; simp

/-! ### Transition 1: starting a new DFS tree at an unvisited root `r` -/

/-- Pushing an unvisited vertex `r < G.n` onto an empty stack (`sp = 0`) preserves `Inv G`. -/
theorem Inv.startRoot {G : Graph} {st : DfsState} (hinv : st.Inv G)
    (hsp0 : st.sp = 0) {r : ℕ} (hr : r < G.n) (hunvis : st.height.getD r 0 = G.n) :
    Inv G { st with
      height := st.height.set r 0
      stack := st.stack.set 0 r
      sp := 1 } := by
  have hnot_done : r ∉ st.postOrder.take st.postCnt := fun hm => by
    have := (hinv.visited_iff r hr).mpr (Or.inr hm); wr_omega
  have hstk1 : (st.stack.set 0 r).take 1 = [r] := by
    simpa using take_set_succ (l := st.stack) (k := 0) (x := r) (by rw [hinv.len_stk]; wr_omega)
  have hps_r : st.parentEdge.getD r 0 = G.m := by
    have hps := hinv.parent_spec r hr
    simp only [hunvis, ↓reduceIte] at hps; exact hps
  refine ⟨hinv.len_cur, by simp [hinv.len_h], hinv.len_pe, hinv.len_src, hinv.len_dst,
    hinv.len_kind, by simp [hinv.len_stk], hinv.len_post, by dsimp only; wr_omega, hinv.post_le,
    hinv.cur_bounds, hinv.scanned_oriented, ?_, hinv.done_nodup, ?_, ?_, hinv.done_lt,
    ?_, ?_, hinv.done_finished, ?_, ?_, ?_, hinv.edge_kind_le, ?_, ?_, hinv.back_spec, ?_⟩
  · rw [hstk1]; exact List.nodup_singleton r
  · intro x hx; rw [hstk1, List.mem_singleton] at hx; subst hx; exact hnot_done
  · intro x hx; rw [hstk1, List.mem_singleton] at hx; subst hx; exact hr
  · intro v hv
    by_cases hvr : v = r
    · subst hvr; rw [getD_set_self' (by rw [hinv.len_h]; exact hv)]; wr_omega
    · rw [getD_set_ne' hvr]; exact hinv.height_bound v hv
  · intro v hv
    dsimp only
    rw [hstk1, List.mem_singleton]
    by_cases hvr : v = r
    · subst hvr; rw [getD_set_self' (by rw [hinv.len_h]; exact hv)]; exact ⟨fun _ => Or.inl rfl, fun _ => by wr_omega⟩
    · rw [getD_set_ne' hvr, hinv.visited_iff v hv, hsp0, List.take_zero]
      simp [hvr]
  · intro i hi
    dsimp only at hi ⊢
    have hi0 : i = 0 := by wr_omega
    subst hi0
    rw [getD_set_self' (by rw [hinv.len_stk]; wr_omega),
      getD_set_self' (by rw [hinv.len_h]; exact hr)]
  · intro _
    dsimp only
    rw [getD_set_self' (by rw [hinv.len_stk]; wr_omega)]
    exact hps_r
  · intro i hi; dsimp only at hi; wr_omega
  · intro e he hne
    obtain ⟨hj, hs, hd⟩ := hinv.edge_oriented e he hne
    refine ⟨hj, ?_, ?_⟩
    · by_cases h : st.edgeSrc.getD e 0 = r
      · rw [h, getD_set_self' (by rw [hinv.len_h]; exact hr)]; wr_omega
      · rw [getD_set_ne' h]; exact hs
    · by_cases h : st.edgeDst.getD e 0 = r
      · rw [h, getD_set_self' (by rw [hinv.len_h]; exact hr)]; wr_omega
      · rw [getD_set_ne' h]; exact hd
  · intro e he h1
    dsimp only at h1 ⊢
    obtain ⟨hpe, hh, hpost⟩ := hinv.tree_spec e he h1
    have hne : st.edgeKind.getD e 0 ≠ 0 := by wr_omega
    obtain ⟨_, hs, hd⟩ := hinv.edge_oriented e he hne
    have hsr : st.edgeSrc.getD e 0 ≠ r := fun h => by rw [h] at hs; wr_omega
    have hdr : st.edgeDst.getD e 0 ≠ r := fun h => by rw [h] at hd; wr_omega
    rw [getD_set_ne' hdr, getD_set_ne' hsr]
    exact ⟨hpe, hh, hpost⟩
  · intro v hv
    by_cases hvr : v = r
    · subst hvr
      rw [getD_set_self' (by rw [hinv.len_h]; exact hr)]
      rw [ite_eq_right (by wr_omega)]
      exact Or.inl ⟨hps_r, rfl⟩
    · rw [getD_set_ne' hvr]
      have hps := hinv.parent_spec v hv
      split_ifs at hps ⊢ with hh
      · exact hps
      · rcases hps with h0 | ⟨e, he, hpe, hk1, hdst, hh'⟩
        · exact Or.inl h0
        · refine Or.inr ⟨e, he, hpe, hk1, hdst, ?_⟩
          have hs_lt := (hinv.edge_oriented e he (by wr_omega)).2.1
          have hsr : st.edgeSrc.getD e 0 ≠ r := fun h => by rw [h] at hs_lt; wr_omega
          rw [getD_set_ne' hsr]; exact hh'

/-! ### Transition 2: scanning one incidence of the stack top `u = stack[sp - 1]` -/

/-- Step 2A: advancing `curIdx[u]` past an already-oriented edge (`edgeKind[e] ≠ 0`). -/
theorem Inv.stepSkip {G : Graph} {st : DfsState} (hinv : st.Inv G)
    (hsp : 0 < st.sp)
    (hk_lt : st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0 <
      start (incNbrList G) (st.stack.getD (st.sp - 1) 0 + 1))
    (hori : st.edgeKind.getD ((incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0) 0 ≠ 0) :
    Inv G { st with
      curIdx := st.curIdx.set (st.stack.getD (st.sp - 1) 0)
        (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0 + 1) } := by
  wr_set u := st.stack.getD (st.sp - 1) 0
  have hu_act : u ∈ st.stack.take st.sp := by
    have hlt : st.sp - 1 < (st.stack.take st.sp).length := by
      rw [List.length_take, hinv.len_stk, Nat.min_eq_left hinv.sp_le]; wr_omega
    have : (st.stack.take st.sp)[st.sp - 1]'hlt = u := by
      rw [List.getElem_take, ← List.getD_eq_getElem st.stack 0 (by rw [hinv.len_stk]; have := hinv.sp_le; wr_omega)]
    exact this ▸ List.getElem_mem hlt
  have hu_lt : u < G.n := hinv.active_lt u hu_act
  have hu_not_done : u ∉ st.postOrder.take st.postCnt := hinv.active_done_disj u hu_act
  refine ⟨by simp [hinv.len_cur], hinv.len_h, hinv.len_pe, hinv.len_src, hinv.len_dst,
    hinv.len_kind, hinv.len_stk, hinv.len_post, hinv.sp_le, hinv.post_le, ?_, ?_,
    hinv.active_nodup, hinv.done_nodup, hinv.active_done_disj, hinv.active_lt, hinv.done_lt,
    hinv.height_bound, hinv.visited_iff, ?_, hinv.stack_height, hinv.stack_root, hinv.stack_step,
    hinv.edge_kind_le, hinv.edge_oriented, hinv.tree_spec, hinv.back_spec, hinv.parent_spec⟩
  · intro x hx
    by_cases hxu : x = u
    · subst hxu
      rw [getD_set_self' (by rw [hinv.len_cur]; exact hx)]
      have ⟨hlo, _⟩ := hinv.cur_bounds u hx
      wr_omega
    · rw [getD_set_ne' hxu]; exact hinv.cur_bounds x hx
  · intro x hx j hlo hhi
    by_cases hxu : x = u
    · subst hxu
      rw [getD_set_self' (by rw [hinv.len_cur]; exact hx)] at hhi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hhi with hlt | rfl
      · exact hinv.scanned_oriented u hx j hlo hlt
      · exact hori
    · rw [getD_set_ne' hxu] at hhi
      exact hinv.scanned_oriented x hx j hlo hhi
  · intro x hx
    have hxu : x ≠ u := fun h => hu_not_done (h ▸ hx)
    rw [getD_set_ne' hxu]; exact hinv.done_finished x hx

/-- Step 2B: discovering a tree edge `e = (u, v)` to an unvisited vertex `v` (`height[v] = n`). -/
theorem Inv.stepTree {G : Graph} (hG : G.IsSimple) {st : DfsState} (hinv : st.Inv G)
    (hsp : 0 < st.sp)
    (hk_lt : st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0 <
      start (incNbrList G) (st.stack.getD (st.sp - 1) 0 + 1))
    (hunori : st.edgeKind.getD ((incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0) 0 = 0)
    (hv_unvis : st.height.getD ((incNbrs G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0) 0 = G.n) :
    let u := st.stack.getD (st.sp - 1) 0
    let k := st.curIdx.getD u 0
    let v := (incNbrs G).getD k 0
    let e := (incEdges G).getD k 0
    Inv G { st with
      curIdx := st.curIdx.set u (k + 1)
      edgeSrc := st.edgeSrc.set e u
      edgeDst := st.edgeDst.set e v
      edgeKind := st.edgeKind.set e 1
      height := st.height.set v (st.height.getD u 0 + 1)
      parentEdge := st.parentEdge.set v e
      stack := st.stack.set st.sp v
      sp := st.sp + 1 } := by
  intro u k v e
  have hu_act : u ∈ st.stack.take st.sp := by
    have hlt : st.sp - 1 < (st.stack.take st.sp).length := by
      rw [List.length_take, hinv.len_stk, Nat.min_eq_left hinv.sp_le]; wr_omega
    have : (st.stack.take st.sp)[st.sp - 1]'hlt = u := by
      rw [List.getElem_take, ← List.getD_eq_getElem st.stack 0 (by rw [hinv.len_stk]; have := hinv.sp_le; wr_omega)]
    exact this ▸ List.getElem_mem hlt
  have hu_lt : u < G.n := hinv.active_lt u hu_act
  have hu_not_done : u ∉ st.postOrder.take st.postCnt := hinv.active_done_disj u hu_act
  have hk_lo : start (incNbrList G) u ≤ k := (hinv.cur_bounds u hu_lt).1
  obtain ⟨he_lt, hjoins, hv_lt, hvu_ne⟩ := incArrays_mem hG hu_lt hk_lo hk_lt
  have hsp_lt : st.sp < G.n := by
    have := hinv.sp_add_post_lt_of_unvis hv_lt hv_unvis; wr_omega
  have hv_unvis' : st.height.getD v 0 = G.n := hv_unvis
  have hv_not_act : v ∉ st.stack.take st.sp := fun hm => by
    have := (hinv.visited_iff v hv_lt).mpr (Or.inl hm); wr_omega
  have hv_not_done : v ∉ st.postOrder.take st.postCnt := fun hm => by
    have := (hinv.visited_iff v hv_lt).mpr (Or.inr hm); wr_omega
  have hu_h : st.height.getD u 0 = st.sp - 1 := hinv.stack_height (st.sp - 1) (by wr_omega)
  have hstk_take : (st.stack.set st.sp v).take (st.sp + 1) = st.stack.take st.sp ++ [v] :=
    take_set_succ (by rw [hinv.len_stk]; exact hsp_lt)
  have hv_pe_old : st.parentEdge.getD v G.m = G.m := by
    have hps := hinv.parent_spec v hv_lt
    simp only [hv_unvis', ↓reduceIte] at hps
    rwa [List.getD_eq_getElem _ _ (by rw [hinv.len_pe]; exact hv_lt),
      ← List.getD_eq_getElem _ 0 (by rw [hinv.len_pe]; exact hv_lt)]
  have he_unused : ∀ x, st.parentEdge.getD x G.m ≠ e :=
    hinv.parentEdge_ne_of_unoriented he_lt hunori
  refine ⟨by simp [hinv.len_cur], by simp [hinv.len_h], by simp [hinv.len_pe],
    by simp [hinv.len_src], by simp [hinv.len_dst], by simp [hinv.len_kind],
    by simp [hinv.len_stk], hinv.len_post, by dsimp only; wr_omega, hinv.post_le,
    ?_, ?_, ?_, hinv.done_nodup, ?_, ?_, hinv.done_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only
    by_cases hxu : x = u
    · subst hxu; rw [getD_set_self' (by rw [hinv.len_cur]; exact hx)]
      have ⟨hlo, _⟩ := hinv.cur_bounds u hx
      have hk_lt' : st.curIdx.getD u 0 < start (incNbrList G) (u + 1) := hk_lt
      have hk_def : k = st.curIdx.getD u 0 := rfl
      wr_omega
    · rw [getD_set_ne' hxu]; exact hinv.cur_bounds x hx
  · intro x hx j hlo hhi
    dsimp only at hhi ⊢
    by_cases hxu : x = u
    · subst hxu
      rw [getD_set_self' (by rw [hinv.len_cur]; exact hx)] at hhi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hhi with hlt | rfl
      · by_cases heq : (incEdges G).getD j 0 = e
        · rw [heq, getD_set_self' (by rw [hinv.len_kind]; exact he_lt)]; wr_omega
        · rw [getD_set_ne' heq]; exact hinv.scanned_oriented u hx j hlo hlt
      · rw [getD_set_self' (by rw [hinv.len_kind]; exact he_lt)]; wr_omega
    · rw [getD_set_ne' hxu] at hhi
      by_cases heq : (incEdges G).getD j 0 = e
      · rw [heq, getD_set_self' (by rw [hinv.len_kind]; exact he_lt)]; wr_omega
      · rw [getD_set_ne' heq]; exact hinv.scanned_oriented x hx j hlo hhi
  · rw [hstk_take, List.nodup_append]
    exact ⟨hinv.active_nodup, List.nodup_singleton v, fun a ha b hb heq => by
      rw [List.mem_singleton] at hb; subst hb; exact hv_not_act (heq ▸ ha)⟩
  · intro x hx
    rw [hstk_take, List.mem_append, List.mem_singleton] at hx
    rcases hx with h1 | rfl
    · exact hinv.active_done_disj x h1
    · exact hv_not_done
  · intro x hx
    rw [hstk_take, List.mem_append, List.mem_singleton] at hx
    rcases hx with h1 | rfl
    · exact hinv.active_lt x h1
    · exact hv_lt
  · intro x hx
    dsimp only
    by_cases hxv : x = v
    · subst hxv; rw [getD_set_self' (by rw [hinv.len_h]; exact hx)]; wr_omega
    · rw [getD_set_ne' hxv]; exact hinv.height_bound x hx
  · intro x hx
    dsimp only
    rw [hstk_take, List.mem_append, List.mem_singleton]
    by_cases hxv : x = v
    · subst hxv; rw [getD_set_self' (by rw [hinv.len_h]; exact hx)]
      exact ⟨fun _ => Or.inl (Or.inr rfl), fun _ => by wr_omega⟩
    · rw [getD_set_ne' hxv, hinv.visited_iff x hx]; simp [hxv]
  · intro x hx
    dsimp only
    have hxu : x ≠ u := fun h => hu_not_done (h ▸ hx)
    rw [getD_set_ne' hxu]; exact hinv.done_finished x hx
  · intro i hi
    dsimp only at hi ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [getD_set_ne' (l := st.stack) (by wr_omega)]
      have hxi_act : st.stack.getD i 0 ∈ st.stack.take st.sp := by
        have hlt' : i < (st.stack.take st.sp).length := by
          rw [List.length_take, hinv.len_stk, Nat.min_eq_left hinv.sp_le]; exact hlt
        have : (st.stack.take st.sp)[i]'hlt' = st.stack.getD i 0 := by
          rw [List.getElem_take, ← List.getD_eq_getElem st.stack 0 (by rw [hinv.len_stk]; wr_omega)]
        exact this ▸ List.getElem_mem hlt'
      have hne : st.stack.getD i 0 ≠ v := fun h => hv_not_act (h ▸ hxi_act)
      rw [getD_set_ne' hne]; exact hinv.stack_height i hlt
    · rw [getD_set_self' (l := st.stack) (by rw [hinv.len_stk]; exact hsp_lt),
        getD_set_self' (by rw [hinv.len_h]; exact hv_lt)]; wr_omega
  · intro _
    dsimp only
    rw [getD_set_ne' (l := st.stack) (by wr_omega)]
    have h0_act : st.stack.getD 0 0 ∈ st.stack.take st.sp := by
      have hlt' : 0 < (st.stack.take st.sp).length := by
        rw [List.length_take, hinv.len_stk, Nat.min_eq_left hinv.sp_le]; wr_omega
      have : (st.stack.take st.sp)[0]'hlt' = st.stack.getD 0 0 := by
        rw [List.getElem_take, ← List.getD_eq_getElem st.stack 0 (by rw [hinv.len_stk]; wr_omega)]
      exact this ▸ List.getElem_mem hlt'
    have hne : st.stack.getD 0 0 ≠ v := fun h => hv_not_act (h ▸ h0_act)
    rw [getD_set_ne' hne]; exact hinv.stack_root hsp
  · intro i hi
    dsimp only at hi ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · obtain ⟨e', he', hpe', hk1, hsrc', hdst'⟩ := hinv.stack_step i hlt
      have he'_ne : e' ≠ e := fun h => by
        rw [h] at hk1; exact absurd (hk1.symm.trans hunori) (by decide)
      have hact : st.stack.getD (i + 1) 0 ∈ st.stack.take st.sp := by
        have hlt' : i + 1 < (st.stack.take st.sp).length := by
          rw [List.length_take, hinv.len_stk, Nat.min_eq_left hinv.sp_le]; exact hlt
        have : (st.stack.take st.sp)[i + 1]'hlt' = st.stack.getD (i + 1) 0 := by
          rw [List.getElem_take, ← List.getD_eq_getElem st.stack 0 (by rw [hinv.len_stk]; wr_omega)]
        exact this ▸ List.getElem_mem hlt'
      have hne_v : st.stack.getD (i + 1) 0 ≠ v := fun h => hv_not_act (h ▸ hact)
      refine ⟨e', he', ?_, ?_, ?_, ?_⟩
      · rw [getD_set_ne' (l := st.stack) (by wr_omega), getD_set_ne' hne_v]; exact hpe'
      · rw [getD_set_ne' he'_ne]; exact hk1
      · rw [getD_set_ne' he'_ne, getD_set_ne' (l := st.stack) (by wr_omega)]; exact hsrc'
      · rw [getD_set_ne' he'_ne, getD_set_ne' (l := st.stack) (by wr_omega)]; exact hdst'
    · have hi_eq : i = st.sp - 1 := by wr_omega
      refine ⟨e, he_lt, ?_, ?_, ?_, ?_⟩
      · rw [show i + 1 = st.sp by wr_omega, getD_set_self' (by rw [hinv.len_stk]; exact hsp_lt),
          getD_set_self' (by rw [hinv.len_pe]; exact hv_lt)]
      · rw [getD_set_self' (by rw [hinv.len_kind]; exact he_lt)]
      · rw [getD_set_self' (by rw [hinv.len_src]; exact he_lt), getD_set_ne' (by wr_omega), hi_eq]
      · rw [getD_set_self' (by rw [hinv.len_dst]; exact he_lt),
          show i + 1 = st.sp by wr_omega, getD_set_self' (by rw [hinv.len_stk]; exact hsp_lt)]
  · intro e' he'
    dsimp only
    by_cases heq : e' = e
    · subst heq; rw [getD_set_self' (by rw [hinv.len_kind]; exact he')]; wr_omega
    · rw [getD_set_ne' heq]; exact hinv.edge_kind_le e' he'
  · intro e' he' hne
    dsimp only at hne ⊢
    by_cases heq : e' = e
    · subst heq
      rw [getD_set_self' (by rw [hinv.len_src]; exact he'),
        getD_set_self' (by rw [hinv.len_dst]; exact he'),
        getD_set_ne' (Ne.symm hvu_ne), getD_set_self' (by rw [hinv.len_h]; exact hv_lt)]
      exact ⟨hjoins, by wr_omega, by wr_omega⟩
    · rw [getD_set_ne' heq] at hne
      rw [getD_set_ne' heq, getD_set_ne' heq]
      obtain ⟨hj, hs, hd⟩ := hinv.edge_oriented e' he' hne
      refine ⟨hj, ?_, ?_⟩
      · have : st.edgeSrc.getD e' 0 ≠ v := fun h => by rw [h] at hs; wr_omega
        rw [getD_set_ne' this]; exact hs
      · have : st.edgeDst.getD e' 0 ≠ v := fun h => by rw [h] at hd; wr_omega
        rw [getD_set_ne' this]; exact hd
  · intro e' he' h1
    dsimp only at h1 ⊢
    by_cases heq : e' = e
    · subst heq
      rw [getD_set_self' (l := st.edgeSrc) (by rw [hinv.len_src]; exact he'),
        getD_set_self' (l := st.edgeDst) (by rw [hinv.len_dst]; exact he'),
        getD_set_self' (l := st.parentEdge) (by rw [hinv.len_pe]; exact hv_lt),
        getD_set_self' (l := st.height) (by rw [hinv.len_h]; exact hv_lt),
        getD_set_ne' (l := st.height) (Ne.symm hvu_ne)]
      exact ⟨rfl, rfl, fun hm => absurd hm hu_not_done⟩
    · rw [getD_set_ne' heq] at h1
      rw [getD_set_ne' heq, getD_set_ne' heq]
      obtain ⟨hpe', hh', hpost⟩ := hinv.tree_spec e' he' h1
      obtain ⟨_, hs, hd⟩ := hinv.edge_oriented e' he' (by wr_omega)
      have hsv : st.edgeSrc.getD e' 0 ≠ v := fun h => by rw [h] at hs; wr_omega
      have hdv : st.edgeDst.getD e' 0 ≠ v := fun h => by rw [h] at hd; wr_omega
      rw [getD_set_ne' hdv, getD_set_ne' hdv, getD_set_ne' hsv]
      exact ⟨hpe', hh', hpost⟩
  · intro e' he' h2
    dsimp only at h2 ⊢
    have heq : e' ≠ e := by
      intro h; subst h; rw [getD_set_self' (by rw [hinv.len_kind]; exact he')] at h2; wr_omega
    rw [getD_set_ne' heq] at h2
    rw [getD_set_ne' heq, getD_set_ne' heq]
    exact isAnc_mono_set hv_pe_old he_unused (hinv.back_spec e' he' h2)
  · intro x hx
    dsimp only
    by_cases hxv : x = v
    · subst hxv
      rw [getD_set_self' (by rw [hinv.len_h]; exact hx),
        getD_set_self' (by rw [hinv.len_pe]; exact hx),
        ite_eq_right (by wr_omega)]
      refine Or.inr ⟨e, he_lt, rfl, getD_set_self' (by rw [hinv.len_kind]; exact he_lt),
        getD_set_self' (by rw [hinv.len_dst]; exact he_lt), ?_⟩
      rw [getD_set_self' (by rw [hinv.len_src]; exact he_lt), getD_set_ne' (Ne.symm hvu_ne)]
    · rw [getD_set_ne' hxv, getD_set_ne' hxv]
      have hps := hinv.parent_spec x hx
      split_ifs at hps ⊢ with hh
      · exact hps
      · rcases hps with h0 | ⟨e', he', hpe', hk1, hdst', hh'⟩
        · exact Or.inl h0
        · have he'_ne : e' ≠ e := fun h => by
            rw [h] at hk1; exact absurd (hk1.symm.trans hunori) (by decide)
          have hs_lt := (hinv.edge_oriented e' he' (by wr_omega)).2.1
          have hsv : st.edgeSrc.getD e' 0 ≠ v := fun h => by rw [h] at hs_lt; wr_omega
          refine Or.inr ⟨e', he', hpe', ?_, ?_, ?_⟩
          · rw [getD_set_ne' he'_ne]; exact hk1
          · rw [getD_set_ne' he'_ne]; exact hdst'
          · rw [getD_set_ne' he'_ne, getD_set_ne' hsv]; exact hh'

/-- Step 2C: discovering a back edge `e = (u, v)` to an already-visited vertex `v` (`height[v] < n`). -/
theorem Inv.stepBack {G : Graph} (hG : G.IsSimple) {st : DfsState} (hinv : st.Inv G)
    (hsp : 0 < st.sp)
    (hk_lt : st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0 <
      start (incNbrList G) (st.stack.getD (st.sp - 1) 0 + 1))
    (hunori : st.edgeKind.getD ((incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0) 0 = 0)
    (hv_vis : st.height.getD ((incNbrs G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0) 0 < G.n) :
    let u := st.stack.getD (st.sp - 1) 0
    let k := st.curIdx.getD u 0
    let v := (incNbrs G).getD k 0
    let e := (incEdges G).getD k 0
    Inv G { st with
      curIdx := st.curIdx.set u (k + 1)
      edgeSrc := st.edgeSrc.set e u
      edgeDst := st.edgeDst.set e v
      edgeKind := st.edgeKind.set e 2 } := by
  intro u k v e
  have hu_act : u ∈ st.stack.take st.sp := by
    have hlt : st.sp - 1 < (st.stack.take st.sp).length := by
      rw [List.length_take, hinv.len_stk, Nat.min_eq_left hinv.sp_le]; wr_omega
    have : (st.stack.take st.sp)[st.sp - 1]'hlt = u := by
      rw [List.getElem_take, ← List.getD_eq_getElem st.stack 0 (by rw [hinv.len_stk]; have := hinv.sp_le; wr_omega)]
    exact this ▸ List.getElem_mem hlt
  have hu_lt : u < G.n := hinv.active_lt u hu_act
  have hu_not_done : u ∉ st.postOrder.take st.postCnt := hinv.active_done_disj u hu_act
  have hk_lo : start (incNbrList G) u ≤ k := (hinv.cur_bounds u hu_lt).1
  obtain ⟨he_lt, hjoins, hv_lt, _⟩ := incArrays_mem hG hu_lt hk_lo hk_lt
  have he_unused : ∀ x, st.parentEdge.getD x G.m ≠ e :=
    hinv.parentEdge_ne_of_unoriented he_lt hunori
  -- Crucially, `v` cannot be in `done`, because every edge incident to a finished vertex is already oriented.
  have hv_not_done : v ∉ st.postOrder.take st.postCnt := by
    intro hdone
    obtain ⟨_, j, hj_lo, hj_hi, hje⟩ := exists_inc_of_joins hG he_lt (Or.symm hjoins)
    have hfin := hinv.done_finished v hdone
    have hori := hinv.scanned_oriented v hv_lt j hj_lo (by rw [hfin]; exact hj_hi)
    rw [hje] at hori
    exact hori hunori
  have hv_act : v ∈ st.stack.take st.sp := by
    rcases (hinv.visited_iff v hv_lt).mp hv_vis with h | h
    · exact h
    · exact absurd h hv_not_done
  -- Therefore `v` lies on the active stack, hence is an ancestor of `u = stack[sp - 1]`.
  obtain ⟨idx, hidx_lt, hv_idx⟩ := List.mem_iff_getElem.mp hv_act
  have hidx_sp : idx < st.sp := by
    rw [List.length_take, hinv.len_stk, Nat.min_eq_left hinv.sp_le] at hidx_lt; exact hidx_lt
  have hv_stk : st.stack.getD idx 0 = v := by
    rw [List.getElem_take] at hv_idx
    rw [List.getD_eq_getElem st.stack 0 (by rw [hinv.len_stk]; have := hinv.sp_le; wr_omega)]; exact hv_idx
  have hv_anc_u : IsAnc (parentOpt G.m st.parentEdge) (fun x => st.edgeSrc.getD x 0) v u := by
    rw [← hv_stk]
    exact hinv.stack_anc (by wr_omega) (by wr_omega)
  have hu_vis : st.height.getD u 0 < G.n := by
    have h1 := hinv.stack_height (st.sp - 1) (by wr_omega)
    have h2 := hinv.sp_le
    change st.height.getD (st.stack.getD (st.sp - 1) 0) 0 < G.n
    wr_omega
  refine ⟨by simp [hinv.len_cur], hinv.len_h, hinv.len_pe, by simp [hinv.len_src],
    by simp [hinv.len_dst], by simp [hinv.len_kind], hinv.len_stk, hinv.len_post,
    hinv.sp_le, hinv.post_le, ?_, ?_, hinv.active_nodup, hinv.done_nodup,
    hinv.active_done_disj, hinv.active_lt, hinv.done_lt, hinv.height_bound, hinv.visited_iff,
    ?_, hinv.stack_height, hinv.stack_root, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxu : x = u
    · subst hxu; rw [getD_set_self' (by rw [hinv.len_cur]; exact hx)]
      have hk_lt' : k < start (incNbrList G) (u + 1) := hk_lt
      wr_omega
    · rw [getD_set_ne' hxu]; exact hinv.cur_bounds x hx
  · intro x hx j hlo hhi
    by_cases hxu : x = u
    · subst hxu
      rw [getD_set_self' (by rw [hinv.len_cur]; exact hx)] at hhi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hhi with hlt | rfl
      · by_cases heq : (incEdges G).getD j 0 = e
        · rw [heq, getD_set_self' (by rw [hinv.len_kind]; exact he_lt)]; wr_omega
        · rw [getD_set_ne' heq]; exact hinv.scanned_oriented u hx j hlo hlt
      · rw [getD_set_self' (by rw [hinv.len_kind]; exact he_lt)]; wr_omega
    · rw [getD_set_ne' hxu] at hhi
      by_cases heq : (incEdges G).getD j 0 = e
      · rw [heq, getD_set_self' (by rw [hinv.len_kind]; exact he_lt)]; wr_omega
      · rw [getD_set_ne' heq]; exact hinv.scanned_oriented x hx j hlo hhi
  · intro x hx
    have hxu : x ≠ u := fun h => hu_not_done (h ▸ hx)
    rw [getD_set_ne' hxu]; exact hinv.done_finished x hx
  · intro i hi
    obtain ⟨e', he', hpe', hk1, hsrc', hdst'⟩ := hinv.stack_step i hi
    have he'_ne : e' ≠ e := fun h => by
      rw [h] at hk1; exact absurd (hk1.symm.trans hunori) (by decide)
    exact ⟨e', he', hpe', by rw [getD_set_ne' he'_ne]; exact hk1,
      by rw [getD_set_ne' he'_ne]; exact hsrc', by rw [getD_set_ne' he'_ne]; exact hdst'⟩
  · intro e' he'
    by_cases heq : e' = e
    · subst heq; rw [getD_set_self' (by rw [hinv.len_kind]; exact he')]
    · rw [getD_set_ne' heq]; exact hinv.edge_kind_le e' he'
  · intro e' he' hne
    by_cases heq : e' = e
    · subst heq
      rw [getD_set_self' (by rw [hinv.len_src]; exact he'),
        getD_set_self' (by rw [hinv.len_dst]; exact he')]
      exact ⟨hjoins, hu_vis, hv_vis⟩
    · rw [getD_set_ne' heq] at hne
      rw [getD_set_ne' heq, getD_set_ne' heq]
      exact hinv.edge_oriented e' he' hne
  · intro e' he' h1
    have heq : e' ≠ e := by
      intro h; subst h; rw [getD_set_self' (by rw [hinv.len_kind]; exact he')] at h1; wr_omega
    rw [getD_set_ne' heq] at h1
    rw [getD_set_ne' heq, getD_set_ne' heq]
    exact hinv.tree_spec e' he' h1
  · intro e' he' h2
    by_cases heq : e' = e
    · subst heq
      rw [getD_set_self' (by rw [hinv.len_dst]; exact he'),
        getD_set_self' (by rw [hinv.len_src]; exact he')]
      exact isAnc_mono_src he_unused hv_anc_u
    · rw [getD_set_ne' heq] at h2
      rw [getD_set_ne' heq, getD_set_ne' heq]
      exact isAnc_mono_src he_unused (hinv.back_spec e' he' h2)
  · intro x hx
    have hps := hinv.parent_spec x hx
    split_ifs at hps ⊢ with hh
    · exact hps
    · rcases hps with h0 | ⟨e', he', hpe', hk1, hdst', hh'⟩
      · exact Or.inl h0
      · have he'_ne : e' ≠ e := fun h => by
          rw [h] at hk1; exact absurd (hk1.symm.trans hunori) (by decide)
        refine Or.inr ⟨e', he', hpe', ?_, ?_, ?_⟩
        · rw [getD_set_ne' he'_ne]; exact hk1
        · rw [getD_set_ne' he'_ne]; exact hdst'
        · rw [getD_set_ne' he'_ne]; exact hh'

/-! ### Transition 3: popping a finished vertex `u = stack[sp - 1]` -/

/-- Step 3: when `curIdx[u] = start (u + 1)`, pop `u` from `stack` and record it in `postOrder`. -/
theorem Inv.stepPop {G : Graph} (hG : G.IsSimple) {st : DfsState} (hinv : st.Inv G)
    (hsp : 0 < st.sp)
    (hk_end : st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0 =
      start (incNbrList G) (st.stack.getD (st.sp - 1) 0 + 1)) :
    let u := st.stack.getD (st.sp - 1) 0
    Inv G { st with
      postOrder := st.postOrder.set st.postCnt u
      sp := st.sp - 1
      postCnt := st.postCnt + 1 } := by
  intro u
  have hsp_post : st.sp + st.postCnt ≤ G.n := hinv.sp_add_post_le
  have hpost_lt : st.postCnt < G.n := by wr_omega
  have hstk_split : st.stack.take st.sp = st.stack.take (st.sp - 1) ++ [u] := by
    have hsp1 : st.sp = (st.sp - 1) + 1 := by wr_omega
    conv_lhs => rw [hsp1]
    rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hinv.len_stk]; wr_omega),
      Option.toList_some]
    exact congrArg (fun x => st.stack.take (st.sp - 1) ++ [x])
      (List.getD_eq_getElem st.stack 0 (by rw [hinv.len_stk]; wr_omega)).symm
  have hu_act : u ∈ st.stack.take st.sp := by rw [hstk_split]; simp
  have hu_lt : u < G.n := hinv.active_lt u hu_act
  have hu_not_done : u ∉ st.postOrder.take st.postCnt := hinv.active_done_disj u hu_act
  have hu_not_prev : u ∉ st.stack.take (st.sp - 1) := by
    have hnd := hinv.active_nodup
    rw [hstk_split, List.nodup_append] at hnd
    intro hm; exact hnd.2.2 u hm u (List.mem_singleton_self u) rfl
  have hdone_take : (st.postOrder.set st.postCnt u).take (st.postCnt + 1) =
      st.postOrder.take st.postCnt ++ [u] :=
    take_set_succ (by rw [hinv.len_post]; exact hpost_lt)
  refine ⟨hinv.len_cur, hinv.len_h, hinv.len_pe, hinv.len_src, hinv.len_dst, hinv.len_kind,
    hinv.len_stk, by simp [hinv.len_post], by dsimp only; wr_omega, by dsimp only; wr_omega, hinv.cur_bounds,
    hinv.scanned_oriented, ?_, ?_, ?_, ?_, ?_, hinv.height_bound, ?_, ?_, ?_, ?_, ?_,
    hinv.edge_kind_le, hinv.edge_oriented, ?_, hinv.back_spec, hinv.parent_spec⟩
  · have hnd := hinv.active_nodup; rw [hstk_split, List.nodup_append] at hnd; exact hnd.1
  · rw [hdone_take, List.nodup_append]
    exact ⟨hinv.done_nodup, List.nodup_singleton u, fun a ha b hb heq => by
      rw [List.mem_singleton] at hb; subst hb; exact hu_not_done (heq ▸ ha)⟩
  · intro x hx hm
    rw [hdone_take, List.mem_append, List.mem_singleton] at hm
    rcases hm with h1 | rfl
    · exact hinv.active_done_disj x (by rw [hstk_split]; exact List.mem_append_left _ hx) h1
    · exact hu_not_prev hx
  · intro x hx; exact hinv.active_lt x (by rw [hstk_split]; exact List.mem_append_left _ hx)
  · intro x hx
    rw [hdone_take, List.mem_append, List.mem_singleton] at hx
    rcases hx with h1 | rfl
    · exact hinv.done_lt x h1
    · exact hu_lt
  · intro v hv
    rw [hinv.visited_iff v hv, hstk_split, hdone_take]
    simp only [List.mem_append, List.mem_singleton]; tauto
  · intro v hv
    rw [hdone_take, List.mem_append, List.mem_singleton] at hv
    rcases hv with h1 | rfl
    · exact hinv.done_finished v h1
    · exact hk_end
  · intro i hi; dsimp only at hi ⊢; exact hinv.stack_height i (by wr_omega)
  · intro hsp'; dsimp only at hsp' ⊢; exact hinv.stack_root (by wr_omega)
  · intro i hi; dsimp only at hi ⊢; exact hinv.stack_step i (by wr_omega)
  · intro e he h1
    dsimp only at h1 ⊢
    obtain ⟨hpe, hh, hpost⟩ := hinv.tree_spec e he h1
    refine ⟨hpe, hh, fun hsrc_in => ?_⟩
    rw [hdone_take, List.mem_append, List.mem_singleton] at hsrc_in ⊢
    rcases hsrc_in with hsrc_old | hsrc_u
    · obtain ⟨hdst_old, hidx_lt⟩ := hpost hsrc_old
      refine ⟨Or.inl hdst_old, ?_⟩
      rw [List.idxOf_append_of_mem hdst_old, List.idxOf_append_of_mem hsrc_old]
      exact hidx_lt
    · obtain ⟨hjoins, _, hdst_vis⟩ := hinv.edge_oriented e he (by wr_omega)
      have hv_e := hG.1 _ (List.getElem_mem he)
      have hdst_lt : st.edgeDst.getD e 0 < G.n := by
        rcases hjoins with ⟨_, h2⟩ | ⟨h1', _⟩
        · exact h2 ▸ hv_e.2
        · exact h1' ▸ hv_e.1
      have hu_h : st.height.getD u 0 = st.sp - 1 := hinv.stack_height (st.sp - 1) (by wr_omega)
      have hdst_h : st.height.getD (st.edgeDst.getD e 0) 0 = st.sp := by
        rw [hh, hsrc_u, hu_h]; wr_omega
      have hdst_not_act : st.edgeDst.getD e 0 ∉ st.stack.take st.sp := by
        intro hm
        obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hm
        have hidx_sp : idx < st.sp := by
          rw [List.length_take, hinv.len_stk, Nat.min_eq_left hinv.sp_le] at hidx_lt; exact hidx_lt
        rw [List.getElem_take] at hget
        have hstk_eq : st.stack.getD idx 0 = st.edgeDst.getD e 0 := by
          rw [List.getD_eq_getElem _ _ (by rw [hinv.len_stk]; wr_omega)]; exact hget
        have hidx_h := hinv.stack_height idx hidx_sp
        rw [hstk_eq, hdst_h] at hidx_h
        wr_omega
      have hdst_old : st.edgeDst.getD e 0 ∈ st.postOrder.take st.postCnt := by
        rcases (hinv.visited_iff _ hdst_lt).mp hdst_vis with h | h
        · exact absurd h hdst_not_act
        · exact h
      refine ⟨Or.inl hdst_old, ?_⟩
      rw [hsrc_u, List.idxOf_append_of_mem hdst_old, List.idxOf_append_of_notMem hu_not_done]
      simp only [List.idxOf_cons_self]
      have := List.idxOf_lt_length_of_mem hdst_old
      wr_omega

/-! ### Constructing `DfsForest G` at completion -/

/-- When `sp = 0` and every vertex `v < G.n` is visited (`height[v] < G.n`), `st` defines a
valid `DfsForest G`. -/
def Inv.toDfsForest {G : Graph} (hG : G.IsSimple) {st : DfsState} (hinv : st.Inv G)
    (hsp0 : st.sp = 0) (hall : ∀ v < G.n, st.height.getD v 0 < G.n) : DfsForest G := by
  have hall_done : ∀ v < G.n, v ∈ st.postOrder.take st.postCnt := by
    intro v hv
    rcases (hinv.visited_iff v hv).mp (hall v hv) with h | h
    · rw [hsp0, List.take_zero] at h; cases h
    · exact h
  have hperm_take : (st.postOrder.take st.postCnt).Perm (List.range G.n) := by
    refine (List.perm_ext_iff_of_nodup hinv.done_nodup List.nodup_range).mpr fun x => ?_
    rw [List.mem_range]
    exact ⟨fun hx => hinv.done_lt x hx, fun hx => hall_done x hx⟩
  have hpcnt : st.postCnt = G.n := by
    have hlen := hperm_take.length_eq
    rw [List.length_take, hinv.len_post, Nat.min_eq_left hinv.post_le, List.length_range] at hlen
    exact hlen
  have htake_eq : st.postOrder.take st.postCnt = st.postOrder := by
    rw [hpcnt, ← hinv.len_post, List.take_length]
  have hperm : st.postOrder.Perm (List.range G.n) := htake_eq ▸ hperm_take
  have hall_ori : ∀ e < G.m, st.edgeKind.getD e 0 ≠ 0 := by
    intro e he
    have hv_e := hG.1 _ (List.getElem_mem he)
    have hjoins : Joins (G.edge ⟨e, he⟩) (G.edge ⟨e, he⟩).1 (G.edge ⟨e, he⟩).2 :=
      Or.inl ⟨rfl, rfl⟩
    obtain ⟨hu_lt, j, hj_lo, hj_hi, hje⟩ := exists_inc_of_joins hG he hjoins
    have hfin := hinv.done_finished _ (hall_done _ hu_lt)
    have hori := hinv.scanned_oriented _ hu_lt j hj_lo (by wr_omega)
    rwa [hje] at hori
  refine
    { height := fun v => st.height.getD v 0
      parentEdge := parentOpt G.m st.parentEdge
      edgeSrc := fun e => st.edgeSrc.getD e 0
      edgeDst := fun e => st.edgeDst.getD e 0
      isTree := fun e => decide (st.edgeKind.getD e 0 = 1)
      postOrder := st.postOrder
      edge_joins := fun e he => (hinv.edge_oriented e he (hall_ori e he)).1
      parentEdge_spec := fun v hv => ?_
      tree_parent := fun e he ht => ?_
      back_anc := fun e he hb => ?_
      postOrder_perm := hperm
      postOrder_child_lt := fun e he ht => ?_ }
  · have hps := hinv.parent_spec v hv
    have hv_vis := hall v hv
    rw [ite_eq_right (by wr_omega)] at hps
    have hpe_eq : st.parentEdge.getD v G.m = st.parentEdge.getD v 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [hinv.len_pe]; exact hv),
        List.getD_eq_getElem _ _ (by rw [hinv.len_pe]; exact hv)]
    rcases hps with ⟨hpm, hh0⟩ | ⟨e, he, hpe, hk1, hdst, hh'⟩
    · have hnone : parentOpt G.m st.parentEdge v = none := by
        unfold parentOpt; rw [hpe_eq, hpm]; simp
      rw [hnone]; exact hh0
    · have hsome : parentOpt G.m st.parentEdge v = some e := by
        unfold parentOpt; rw [hpe_eq, hpe]; simp [he]
      rw [hsome]; exact ⟨he, decide_eq_true hk1, hdst, hh'⟩
  · have hk1 : st.edgeKind.getD e 0 = 1 := of_decide_eq_true ht
    obtain ⟨hpe, _, _⟩ := hinv.tree_spec e he hk1
    have hjoins := (hinv.edge_oriented e he (by wr_omega)).1
    have hv_e := hG.1 _ (List.getElem_mem he)
    wr_set d := st.edgeDst.getD e 0
    have hdst_lt : d < G.n := by
      rcases hjoins with ⟨_, h2⟩ | ⟨h1', _⟩
      · exact h2 ▸ hv_e.2
      · exact h1' ▸ hv_e.1
    have hpe_eq : st.parentEdge.getD d G.m = st.parentEdge.getD d 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [hinv.len_pe]; exact hdst_lt),
        List.getD_eq_getElem _ _ (by rw [hinv.len_pe]; exact hdst_lt)]
    unfold parentOpt; rw [hpe_eq, hpe]; simp [he]
  · have hne1 : st.edgeKind.getD e 0 ≠ 1 := of_decide_eq_false hb
    have hne0 := hall_ori e he
    have hle2 := hinv.edge_kind_le e he
    exact hinv.back_spec e he (by wr_omega)
  · have hk1 : st.edgeKind.getD e 0 = 1 := of_decide_eq_true ht
    have hjoins := (hinv.edge_oriented e he (by wr_omega)).1
    have hv_e := hG.1 _ (List.getElem_mem he)
    have hsrc_lt : st.edgeSrc.getD e 0 < G.n := by
      rcases hjoins with ⟨h1', _⟩ | ⟨_, h2⟩
      · exact h1' ▸ hv_e.1
      · exact h2 ▸ hv_e.2
    have hpost := (hinv.tree_spec e he hk1).2.2 (hall_done _ hsrc_lt)
    rw [htake_eq] at hpost
    exact hpost.2

end DfsState

/-! ## Word-RAM procedures for Pass 1A (`dfsFromRoot` and `dfsOrient`) -/

/-- Run iterative DFS from an unvisited root `r`, returning the updated `postCnt`. -/
wram_def dfsFromRoot (o, nb, ed, cur, ht, pe, esrc, edst, ekind, stk, post, n, m, r, pcnt) {
  mem[ht + r] := 0
  mem[stk] := r
  sp := 1
  while 0 < sp {
    u := mem[stk + (sp - 1)]
    k := mem[cur + u]
    endU := mem[o + u + 1]
    if k < endU {
      mem[cur + u] := k + 1
      v := mem[nb + k]
      e := mem[ed + k]
      if mem[ekind + e] == 0 {
        mem[esrc + e] := u
        mem[edst + e] := v
        if mem[ht + v] == n {
          mem[ekind + e] := 1
          mem[ht + v] := mem[ht + u] + 1
          mem[pe + v] := e
          mem[stk + sp] := v
          sp := sp + 1
          skip
        } else {
          mem[ekind + e] := 2
          skip
        }
      } else {
        skip
      }
    } else {
      sp := sp - 1
      mem[post + pcnt] := u
      pcnt := pcnt + 1
      skip
    }
  }
  return pcnt
}

/-- Ownership assertion for the 8 working arrays of a `DfsState`. -/
def dfsArrays (cur ht pe esrc edst ekind stk post : ℕ) (st : DfsState) : Assn :=
  Assn.list cur st.curIdx * Assn.list ht st.height * Assn.list pe st.parentEdge *
  Assn.list esrc st.edgeSrc * Assn.list edst st.edgeDst * Assn.list ekind st.edgeKind *
  Assn.list stk st.stack * Assn.list post st.postOrder

/-- Postcondition facts of `dfsFromRoot`. -/
def DfsRootPost (G : Graph) (st : DfsState) (r : ℕ) (st' : DfsState) : Prop :=
  st'.Inv G ∧ st'.sp = 0 ∧ st'.height.getD r 0 < G.n ∧
    ∀ v < G.n, st.height.getD v 0 < G.n → st'.height.getD v 0 < G.n

/-- Specification of `dfsFromRoot` with amortized potential `200 * remWork G st`. -/
def dfsFromRootSpec (w : ℕ) : Spec (Graph × DfsState × ℕ) where
  pre := fun (G, st, r) args =>
    ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (cur : ℕ) (ht : ℕ) (pe : ℕ) (esrc : ℕ) (edst : ℕ)
      (ekind : ℕ) (stk : ℕ) (post : ℕ),
      ⌜args = [o, nb, ed, cur, ht, pe, esrc, edst, ekind, stk, post, G.n, G.m, r, st.postCnt] ∧
        G.IsSimple ∧ st.Inv G ∧ st.sp = 0 ∧ r < G.n ∧ st.height.getD r 0 = G.n ∧
        G.n + 2 * G.m + 2 < 2 ^ w⌝ *
      incArrays o nb ed G * dfsArrays cur ht pe esrc edst ekind stk post st *
      $ (200 * st.remWork G + 40 : ℤ)
  post := fun (G, st, r) args res =>
    ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (cur : ℕ) (ht : ℕ) (pe : ℕ) (esrc : ℕ) (edst : ℕ)
      (ekind : ℕ) (stk : ℕ) (post : ℕ) (st' : DfsState),
      ⌜args = [o, nb, ed, cur, ht, pe, esrc, edst, ekind, stk, post, G.n, G.m, r, st.postCnt] ∧
        res = st'.postCnt ∧ DfsRootPost G st r st'⌝ *
      incArrays o nb ed G * dfsArrays cur ht pe esrc edst ekind stk post st' *
      $ (200 * st'.remWork G : ℤ)

private theorem height_mono_set {ht : List ℕ} {n x v : ℕ} (hlen : ht.length = n)
    (hx : x < n) (hv : v < n) :
    ∀ u < n, ht.getD u 0 < n → (ht.set x v).getD u 0 < n := by
  intro u hu hlt
  by_cases hux : u = x
  · subst hux; rw [DfsState.getD_set_self' (by wr_omega)]; exact hv
  · rw [DfsState.getD_set_ne' hux]; exact hlt

set_option maxHeartbeats 600000 in
theorem dfsFromRoot_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dfsFromRoot) :
    Meets w p f (dfsFromRootSpec w) := by
  sep_enter ⟨G, st0, r⟩ with hG hinv0 hsp0 hr hunvis hfit
  have hcur0 := hinv0.len_cur
  have hht0 := hinv0.len_h
  have hstk0 := hinv0.len_stk
  have hpe0 := hinv0.len_pe
  have hsrc0 := hinv0.len_src
  have hdst0 := hinv0.len_dst
  have hkind0 := hinv0.len_kind
  have hpost0 := hinv0.len_post
  have hoff_len := length_incOffsets G
  have hnb_len := length_incNbrs hG
  have hed_len := length_incEdges hG
  have hunfold0 : dfsArrays cur ht pe esrc edst ekind stk post st0 =
      Assn.list cur st0.curIdx * Assn.list ht st0.height * Assn.list pe st0.parentEdge *
      Assn.list esrc st0.edgeSrc * Assn.list edst st0.edgeDst * Assn.list ekind st0.edgeKind *
      Assn.list stk st0.stack * Assn.list post st0.postOrder := rfl
  sep_apply hunfold0
  sep_step
  sep_step
  sep_step
  wr_set st1 : DfsState := { st0 with height := st0.height.set r 0, stack := st0.stack.set 0 r, sp := 1 }
  have hinv1 : st1.Inv G := hinv0.startRoot hsp0 hr hunvis
  have hrem1 : st1.remWork G = st0.remWork G := rfl
  have hr_vis1 : st1.height.getD r 0 < G.n := by
    simp only [st1]; rw [DfsState.getD_set_self' (by wr_omega)]; wr_omega
  have hmono1 : ∀ v < G.n, st0.height.getD v 0 < G.n → st1.height.getD v 0 < G.n :=
    height_mono_set hht0 hr (by wr_omega)
  have hfold1 :
      Assn.list cur st0.curIdx * Assn.list ht (st0.height.set r 0) * Assn.list pe st0.parentEdge *
      Assn.list esrc st0.edgeSrc * Assn.list edst st0.edgeDst * Assn.list ekind st0.edgeKind *
      Assn.list stk (st0.stack.set 0 r) * Assn.list post st0.postOrder =
      dfsArrays cur ht pe esrc edst ekind stk post st1 := rfl
  sep_apply hfold1
  sep_while (fun (x : DfsState × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[o, nb, ed, cur, ht, pe, esrc, edst, ekind, stk, post, G.n, G.m, r, x.1.postCnt,
        x.1.sp, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2],
      x.1.Inv G ∧ x.1.height.getD r 0 < G.n ∧
        (∀ v < G.n, st0.height.getD v 0 < G.n → x.1.height.getD v 0 < G.n),
      200 * x.1.remWork G + 10,
      [incArrays o nb ed G, dfsArrays cur ht pe esrc edst ekind stk post x.1]⟩ : SInv))
    (fun x => x.1.remWork G) from (st1, 0, 0, 0, 0, 0) with ⟨st, u0, k0, endU0, v0, e0⟩
  · -- Loop body: `0 < st.sp`
    clear st1 hinv1 hrem1 hr_vis1 hmono1 hfold1 hunfold0 hcur0 hht0 hstk0 hpe0 hsrc0 hdst0 hkind0 hpost0
    have hunfold_inc : incArrays o nb ed G =
        Assn.list o (incOffsets G) * Assn.list nb (incNbrs G) * Assn.list ed (incEdges G) := rfl
    have hunfold_dfs : dfsArrays cur ht pe esrc edst ekind stk post st =
        Assn.list cur st.curIdx * Assn.list ht st.height * Assn.list pe st.parentEdge *
        Assn.list esrc st.edgeSrc * Assn.list edst st.edgeDst * Assn.list ekind st.edgeKind *
        Assn.list stk st.stack * Assn.list post st.postOrder := rfl
    sep_apply hunfold_inc
    sep_apply hunfold_dfs
    have hsp : 0 < st.sp := hcond
    have hinv_st := hinv
    have hcur_len := hinv_st.len_cur
    have hht_len := hinv_st.len_h
    have hpe_len := hinv_st.len_pe
    have hsrc_len := hinv_st.len_src
    have hdst_len := hinv_st.len_dst
    have hkind_len := hinv_st.len_kind
    have hstk_len := hinv_st.len_stk
    have hpost_len := hinv_st.len_post
    have hsp_le := hinv_st.sp_le
    have hpost_le := hinv_st.post_le
    have hsp_post := hinv_st.sp_add_post_le
    have hu_act : st.stack.getD (st.sp - 1) 0 ∈ st.stack.take st.sp := by
      have hlt : st.sp - 1 < (st.stack.take st.sp).length := by
        rw [List.length_take, hstk_len, Nat.min_eq_left hsp_le]; wr_omega
      have : (st.stack.take st.sp)[st.sp - 1]'hlt = st.stack.getD (st.sp - 1) 0 := by
        rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega)]
      exact this ▸ List.getElem_mem hlt
    have hu_lt : st.stack.getD (st.sp - 1) 0 < G.n := hinv_st.active_lt _ hu_act
    have hstk_get : st.stack[st.sp - 1]'(by wr_omega) = st.stack.getD (st.sp - 1) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hu_lt' : st.stack[st.sp - 1]'(by wr_omega) < G.n := by rw [hstk_get]; exact hu_lt
    have hcur_bounds := hinv_st.cur_bounds (st.stack.getD (st.sp - 1) 0) hu_lt
    have hscan_le := DfsState.scannedCount_le hG hinv_st.cur_bounds
    have hstk_idx : st.sp - 1 < st.stack.length := by wr_omega
    sep_step -- u := mem[stk + sp - 1]
    have hu_eq : u = st.stack.getD (st.sp - 1) 0 := hu.trans hstk_get
    have hu_lt_u : u < G.n := by rw [hu_eq]; exact hu_lt
    sep_step -- k := mem[cur + u]
    sep_step -- endU := mem[o + u + 1]
    sep_step -- if k < endU
    · -- Branch `k < endU`
      have hk_eq : k = st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0 := by
        rw [hk, ← List.getD_eq_getElem _ 0, hu_eq]
      have hend_eq : endU = start (incNbrList G) (st.stack.getD (st.sp - 1) 0 + 1) := by
        rw [hendU, ← List.getD_eq_getElem _ 0, hu_eq]
        exact offsets_getD (n := G.n) (incNbrList G) (Nat.succ_le_of_lt hu_lt)
      have hk_lt_start : st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0 <
          start (incNbrList G) (st.stack.getD (st.sp - 1) 0 + 1) := by wr_omega
      have hk_lt_2m : k < 2 * G.m := by
        have hm := start_mono (incNbrList G) (show st.stack.getD (st.sp - 1) 0 + 1 ≤ G.n by wr_omega)
        rw [start_incNbrList_n hG] at hm; wr_omega
      obtain ⟨he_lt, _, hv_lt, _⟩ := DfsState.incArrays_mem hG hu_lt hcur_bounds.1 hk_lt_start
      have hnb_eq : (incNbrs G)[k]'(by wr_omega) = (incNbrs G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0 := by
        rw [← List.getD_eq_getElem _ 0, hk_eq]
      have hed_eq : (incEdges G)[k]'(by wr_omega) = (incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0 := by
        rw [← List.getD_eq_getElem _ 0, hk_eq]
      have hscan_succ : DfsState.scannedCount G (st.curIdx.set u (k + 1)) =
          DfsState.scannedCount G st.curIdx + 1 := by
        rw [hu_eq, hk_eq]
        exact DfsState.scannedCount_set_succ hu_lt hcur_len hcur_bounds.1
      have hscan_lt : DfsState.scannedCount G st.curIdx < 2 * G.m := by
        have hcur_b' : ∀ x < G.n, start (incNbrList G) x ≤ (st.curIdx.set u (k + 1)).getD x 0 ∧
            (st.curIdx.set u (k + 1)).getD x 0 ≤ start (incNbrList G) (x + 1) := by
          intro x hx
          by_cases hxu : x = u
          · subst hxu
            rw [DfsState.getD_set_self' (by wr_omega), hu_eq, hk_eq]
            exact ⟨by wr_omega, by wr_omega⟩
          · rw [DfsState.getD_set_ne' hxu]; exact hinv_st.cur_bounds x hx
        have := DfsState.scannedCount_le hG hcur_b'
        wr_omega
      sep_step -- mem[cur + u] := k + 1
      sep_step -- v := mem[nb + k]
      sep_step -- e := mem[ed + k]
      have hv_eq : v = (incNbrs G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0 :=
        hv.trans hnb_eq
      have he_eq : e = (incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0 :=
        he.trans hed_eq
      have hv_lt' : v < G.n := by rw [hv_eq]; exact hv_lt
      have he_lt' : e < G.m := by rw [he_eq]; exact he_lt
      sep_step -- if mem[ekind + e] == 0
      · -- Edge `e` is unoriented
        have hunori : st.edgeKind.getD ((incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0) 0 = 0 := by
          rw [← he_eq, List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_2
        sep_step -- mem[esrc + e] := u
        sep_step -- mem[edst + e] := v
        sep_step -- if mem[ht + v] == n
        · -- Tree edge: `height[v] == n`
          have hv_unvis : st.height.getD ((incNbrs G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0) 0 = G.n := by
            rw [← hv_eq, List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_3
          have hsp_lt : st.sp < G.n := by
            have := hinv_st.sp_add_post_lt_of_unvis hv_lt hv_unvis; wr_omega
          have hu_ht_lt : st.height[u]'(by wr_omega) + 1 < G.n := by
            rw [← List.getD_eq_getElem _ 0, hu_eq, hinv_st.stack_height (st.sp - 1) (by wr_omega)]; wr_omega
          sep_step -- mem[ekind + e] := 1
          sep_step -- mem[ht + v] := mem[ht + u] + 1
          sep_step -- mem[pe + v] := e
          sep_step -- mem[stk + sp] := v
          sep_step -- sp := sp + 1
          have hnext_inv := hinv_st.stepTree hG hsp hk_lt_start hunori hv_unvis
          wr_set st' : DfsState :=
            { st with
              curIdx := st.curIdx.set u (k + 1)
              edgeSrc := st.edgeSrc.set e u
              edgeDst := st.edgeDst.set e v
              edgeKind := st.edgeKind.set e 1
              height := st.height.set v (st.height[u]'(by wr_omega) + 1)
              parentEdge := st.parentEdge.set v e
              stack := st.stack.set st.sp v
              sp := st.sp + 1 }
          have hst'_eq : st' = { st with
              curIdx := st.curIdx.set (st.stack.getD (st.sp - 1) 0)
                (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0 + 1)
              edgeSrc := st.edgeSrc.set ((incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0)
                (st.stack.getD (st.sp - 1) 0)
              edgeDst := st.edgeDst.set ((incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0)
                ((incNbrs G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0)
              edgeKind := st.edgeKind.set ((incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0) 1
              height := st.height.set ((incNbrs G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0)
                (st.height.getD (st.stack.getD (st.sp - 1) 0) 0 + 1)
              parentEdge := st.parentEdge.set ((incNbrs G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0)
                ((incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0)
              stack := st.stack.set st.sp ((incNbrs G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0)
              sp := st.sp + 1 } := by
            simp only [st', ← List.getD_eq_getElem _ 0, hu_eq, hk_eq, hv_eq, he_eq]
          have hrem' : st'.remWork G + 1 = st.remWork G := by
            simp only [DfsState.remWork, st', hscan_succ]; wr_omega
          have hfold' :
              Assn.list cur (st.curIdx.set u (k + 1)) * Assn.list ht (st.height.set v (st.height[u]'(by wr_omega) + 1)) *
              Assn.list pe (st.parentEdge.set v e) * Assn.list esrc (st.edgeSrc.set e u) *
              Assn.list edst (st.edgeDst.set e v) * Assn.list ekind (st.edgeKind.set e 1) *
              Assn.list stk (st.stack.set st.sp v) * Assn.list post st.postOrder =
              dfsArrays cur ht pe esrc edst ekind stk post st' := rfl
          sep_apply hunfold_inc.symm
          sep_apply hfold'
          sep_step -- skip
          · rw [hst'_eq]; exact hnext_inv
          · exact height_mono_set hht_len hv_lt' hu_ht_lt r hr hinv_1
          · intro x hx hx0
            exact height_mono_set hht_len hv_lt' hu_ht_lt x hx (hinv_2 x hx hx0)
        · -- Back edge: `height[v] ≠ n`, hence `< n`
          have hv_vis : st.height.getD ((incNbrs G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0) 0 < G.n := by
            have hle := hinv_st.height_bound _ hv_lt
            rw [← hv_eq, List.getD_eq_getElem _ _ (by wr_omega)] at hle ⊢
            wr_omega
          sep_step -- mem[ekind + e] := 2
          have hnext_inv := hinv_st.stepBack hG hsp hk_lt_start hunori hv_vis
          wr_set st' : DfsState :=
            { st with
              curIdx := st.curIdx.set u (k + 1)
              edgeSrc := st.edgeSrc.set e u
              edgeDst := st.edgeDst.set e v
              edgeKind := st.edgeKind.set e 2 }
          have hst'_eq : st' = { st with
              curIdx := st.curIdx.set (st.stack.getD (st.sp - 1) 0)
                (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0 + 1)
              edgeSrc := st.edgeSrc.set ((incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0)
                (st.stack.getD (st.sp - 1) 0)
              edgeDst := st.edgeDst.set ((incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0)
                ((incNbrs G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0)
              edgeKind := st.edgeKind.set ((incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0) 2 } := by
            simp only [st', hu_eq, hk_eq, hv_eq, he_eq]
          have hrem' : st'.remWork G + 1 = st.remWork G := by
            simp only [DfsState.remWork, st', hscan_succ]; wr_omega
          have hfold' :
              Assn.list cur (st.curIdx.set u (k + 1)) * Assn.list ht st.height *
              Assn.list pe st.parentEdge * Assn.list esrc (st.edgeSrc.set e u) *
              Assn.list edst (st.edgeDst.set e v) * Assn.list ekind (st.edgeKind.set e 2) *
              Assn.list stk st.stack * Assn.list post st.postOrder =
              dfsArrays cur ht pe esrc edst ekind stk post st' := rfl
          sep_apply hunfold_inc.symm
          sep_apply hfold'
          sep_step -- skip
          rw [hst'_eq]; exact hnext_inv
      · -- Already oriented edge: `skip`
        have hori : st.edgeKind.getD ((incEdges G).getD (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0) 0) 0 ≠ 0 := by
          rw [← he_eq, List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_2
        have hnext_inv := hinv_st.stepSkip hsp hk_lt_start hori
        wr_set st' : DfsState := { st with curIdx := st.curIdx.set u (k + 1) }
        have hst'_eq : st' = { st with
            curIdx := st.curIdx.set (st.stack.getD (st.sp - 1) 0)
              (st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0 + 1) } := by
          simp only [st', hu_eq, hk_eq]
        have hrem' : st'.remWork G + 1 = st.remWork G := by
          simp only [DfsState.remWork, st', hscan_succ]; wr_omega
        have hfold' :
            Assn.list cur (st.curIdx.set u (k + 1)) * Assn.list ht st.height *
            Assn.list pe st.parentEdge * Assn.list esrc st.edgeSrc *
            Assn.list edst st.edgeDst * Assn.list ekind st.edgeKind *
            Assn.list stk st.stack * Assn.list post st.postOrder =
            dfsArrays cur ht pe esrc edst ekind stk post st' := rfl
        sep_apply hunfold_inc.symm
        sep_apply hfold'
        sep_step -- skip
        rw [hst'_eq]; exact hnext_inv
    · -- Branch `k ≥ endU`, hence `k = endU`: pop `u`
      have hk_eq : k = st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0 := by
        rw [hk, ← List.getD_eq_getElem _ 0, hu_eq]
      have hend_eq : endU = start (incNbrList G) (st.stack.getD (st.sp - 1) 0 + 1) := by
        rw [hendU, ← List.getD_eq_getElem _ 0, hu_eq]
        exact offsets_getD (n := G.n) (incNbrList G) (Nat.succ_le_of_lt hu_lt)
      have hk_end : st.curIdx.getD (st.stack.getD (st.sp - 1) 0) 0 =
          start (incNbrList G) (st.stack.getD (st.sp - 1) 0 + 1) := by wr_omega
      sep_step -- sp := sp - 1
      sep_step -- mem[post + pcnt] := u
      sep_step -- pcnt := pcnt + 1
      have hnext_inv := hinv_st.stepPop hG hsp hk_end
      wr_set st' : DfsState :=
        { st with postOrder := st.postOrder.set st.postCnt u, sp := st.sp - 1, postCnt := st.postCnt + 1 }
      have hst'_eq : st' = { st with
          postOrder := st.postOrder.set st.postCnt (st.stack.getD (st.sp - 1) 0)
          sp := st.sp - 1
          postCnt := st.postCnt + 1 } := by
        simp only [st', hu_eq]
      have hrem' : st'.remWork G + 1 = st.remWork G := by
        simp only [DfsState.remWork, st']; wr_omega
      have hfold' :
          Assn.list cur st.curIdx * Assn.list ht st.height *
          Assn.list pe st.parentEdge * Assn.list esrc st.edgeSrc *
          Assn.list edst st.edgeDst * Assn.list ekind st.edgeKind *
          Assn.list stk st.stack * Assn.list post (st.postOrder.set st.postCnt u) =
          dfsArrays cur ht pe esrc edst ekind stk post st' := rfl
      sep_apply hunfold_inc.symm
      sep_apply hfold'
      sep_step -- skip
      rw [hst'_eq]; exact hnext_inv
  · -- Loop exit: `sp = 0`
    have hsp_zero : st.sp = 0 := by wr_omega
    sep_run
    exact ⟨hinv, hsp_zero, hinv_1, hinv_2⟩

/-- Full DFS orientation over all components of `G`: initializes the DFS arrays and invokes
`dfsFromRoot` on each unvisited vertex `r ∈ 0 .. n - 1`. -/
wram_def dfsOrient (copyP fillP rootP : ℕ)
    (o, nb, ed, cur, ht, pe, esrc, edst, ekind, stk, post, n, m) {
  tmp := copyP(o, cur, n)
  tmp := fillP(ht, n, n)
  tmp := fillP(pe, n, m)
  pcnt := 0
  for r in 0 .. n {
    if mem[ht + r] == n {
      pcnt := rootP(o, nb, ed, cur, ht, pe, esrc, edst, ekind, stk, post, n, m, r, pcnt)
    } else {
      skip
    }
  }
  return 0
}

/-- Specification of `dfsOrient`: given `incArrays o nb ed G` and zero-initialized work arrays
(`cur, ht, pe, stk, post` of length `n`, `esrc, edst, ekind` of length `m`), computes a valid
`DfsForest G` stored in those arrays in `O(n + m)` time. -/
def dfsOrientSpec (w : ℕ) : Spec Graph where
  pre G args :=
    ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (cur : ℕ) (ht : ℕ) (pe : ℕ) (esrc : ℕ) (edst : ℕ)
      (ekind : ℕ) (stk : ℕ) (post : ℕ),
      ⌜args = [o, nb, ed, cur, ht, pe, esrc, edst, ekind, stk, post, G.n, G.m] ∧
        G.IsSimple ∧ G.n + 2 * G.m + 2 < 2 ^ w⌝ *
      incArrays o nb ed G *
      Assn.list cur (List.replicate G.n 0) * Assn.list ht (List.replicate G.n 0) *
      Assn.list pe (List.replicate G.n 0) * Assn.list esrc (List.replicate G.m 0) *
      Assn.list edst (List.replicate G.m 0) * Assn.list ekind (List.replicate G.m 0) *
      Assn.list stk (List.replicate G.n 0) * Assn.list post (List.replicate G.n 0)
  post G args v :=
    ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (cur : ℕ) (ht : ℕ) (pe : ℕ) (esrc : ℕ) (edst : ℕ)
      (ekind : ℕ) (stk : ℕ) (post : ℕ) (st : DfsState),
      ⌜args = [o, nb, ed, cur, ht, pe, esrc, edst, ekind, stk, post, G.n, G.m] ∧
        v = 0 ∧ st.Inv G ∧ st.sp = 0 ∧ (∀ u < G.n, st.height.getD u 0 < G.n)⌝ *
      incArrays o nb ed G *
      Assn.list cur st.curIdx * Assn.list ht st.height * Assn.list pe st.parentEdge *
      Assn.list esrc st.edgeSrc * Assn.list edst st.edgeDst * Assn.list ekind st.edgeKind *
      Assn.list stk st.stack * Assn.list post st.postOrder

/-- Explicit linear cost of `dfsOrient`. -/
def dfsOrientCost (n m : ℕ) : ℕ := 350 * n + 400 * m + 160

theorem dfsOrient_meets {w : ℕ} {p : Program} {f copyP fillP rootP : ℕ}
    (hp : p.procs[f]? = some (dfsOrient copyP fillP rootP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hroot : Meets w p rootP (dfsFromRootSpec w)) :
    Meets w p f ((dfsOrientSpec w).withCost fun G _ => dfsOrientCost G.n G.m) := by
  sep_enter G with hG hfit
  unfold incArrays
  -- Split `incOffsets G` (length `n + 1`) into its first `n` cells and the last cell to call `copy`.
  have hoff_split : incOffsets G = (incOffsets G).take G.n ++ [start (incNbrList G) G.n] := by
    have hlen : (incOffsets G).length = G.n + 1 := length_incOffsets G
    have hlast : (incOffsets G)[G.n]'(by wr_omega) = start (incNbrList G) G.n := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
      exact offsets_getD (n := G.n) (incNbrList G) le_rfl
    conv_lhs => rw [← List.take_append_drop G.n (incOffsets G)]
    congr 1
    rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_of_length_le (by wr_omega), hlast]
  have htake_len : ((incOffsets G).take G.n).length = G.n := by
    rw [List.length_take, length_incOffsets]; wr_omega
  sep_apply (congrArg (Assn.list o) hoff_split)
  sep_apply Assn.list_append o ((incOffsets G).take G.n) [start (incNbrList G) G.n]
  sep_step -- copyP(o, cur, n)
  sep_apply (Assn.list_append o ((incOffsets G).take G.n) [start (incNbrList G) G.n]).symm
  sep_apply (congrArg (Assn.list o) hoff_split).symm
  have hfold_inc :
      Assn.list o (incOffsets G) * Assn.list nb (incNbrs G) * Assn.list ed (incEdges G) =
      incArrays o nb ed G := rfl
  sep_apply hfold_inc
  sep_step -- fillP(ht, n, n)
  sep_step -- fillP(pe, n, m)
  sep_step -- pcnt := 0
  wr_set st0 : DfsState :=
    ⟨(incOffsets G).take G.n, List.replicate G.n G.n, List.replicate G.n G.m,
      List.replicate G.m 0, List.replicate G.m 0, List.replicate G.m 0,
      List.replicate G.n 0, List.replicate G.n 0, 0, 0⟩
  have hinv0 : st0.Inv G := DfsState.Inv.init G
  have hrem0 : st0.remWork G = 2 * G.m + G.n := by
    simp only [DfsState.remWork, st0, DfsState.scannedCount_init]; wr_omega
  have hfold_st0 :
      Assn.list cur ((incOffsets G).take G.n) * Assn.list ht (List.replicate G.n G.n) *
      Assn.list pe (List.replicate G.n G.m) * Assn.list esrc (List.replicate G.m 0) *
      Assn.list edst (List.replicate G.m 0) * Assn.list ekind (List.replicate G.m 0) *
      Assn.list stk (List.replicate G.n 0) * Assn.list post (List.replicate G.n 0) =
      dfsArrays cur ht pe esrc edst ekind stk post st0 := rfl
  sep_apply hfold_st0
  sep_for (fun r (st : DfsState) =>
    ⟨[o, nb, ed, cur, ht, pe, esrc, edst, ekind, stk, post, G.n, G.m, 0, st.postCnt, r],
      r ≤ G.n ∧ st.Inv G ∧ st.sp = 0 ∧ (∀ u < r, st.height.getD u 0 < G.n),
      200 * st.remWork G + 90 * (G.n - r) + 5,
      [incArrays o nb ed G, dfsArrays cur ht pe esrc edst ekind stk post st]⟩)
    with st
  · -- Loop body for `r < G.n`
    have hht_len := hinv_1.len_h
    have hunfold : dfsArrays cur ht pe esrc edst ekind stk post st =
        Assn.list cur st.curIdx * Assn.list ht st.height * Assn.list pe st.parentEdge *
        Assn.list esrc st.edgeSrc * Assn.list edst st.edgeDst * Assn.list ekind st.edgeKind *
        Assn.list stk st.stack * Assn.list post st.postOrder := rfl
    sep_apply hunfold
    sep_step -- if mem[ht + r] == n
    · -- Unvisited root `r`: call `dfsFromRoot`
      have hunvis : st.height.getD r 0 = G.n := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond
      sep_apply hunfold.symm
      sep_step from (G, st, r)
      · exact ‹DfsRootPost G st r _›.1
      · exact ‹DfsRootPost G st r _›.2.1
      · intro u hu
        obtain ⟨_, _, hr', hmono'⟩ := ‹DfsRootPost G st r _›
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
        · exact hmono' u (by wr_omega) (hinv_3 u hlt)
        · exact hr'
    · -- Already visited: `skip`
      have hvis : st.height.getD r 0 < G.n := by
        have hle := hinv_1.height_bound r hhi
        rw [List.getD_eq_getElem _ _ (by wr_omega)] at hle ⊢
        wr_omega
      sep_apply hunfold.symm
      sep_run
      intro u hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · exact hinv_3 u hlt
      · exact hvis
  · -- After loop (`r = G.n`)
    have hunfold : dfsArrays cur ht pe esrc edst ekind stk post st =
        Assn.list cur st.curIdx * Assn.list ht st.height * Assn.list pe st.parentEdge *
        Assn.list esrc st.edgeSrc * Assn.list edst st.edgeDst * Assn.list ekind st.edgeKind *
        Assn.list stk st.stack * Assn.list post st.postOrder := rfl
    sep_apply hunfold
    sep_run
  · -- Initial credit check
    simp only [dfsOrientCost, hrem0, htake_len, List.length_replicate]
    push_cast; wr_omega

/-- Module of Pass 1A DFS orientation procedures (`dfsFromRoot`, `dfsOrient`).
`dfsOrient` calls `copy` and `fill` from `arrayMod`. -/
def dfsOrientMod : Module String :=
  ⟨[("dfsFromRoot", fun _ => dfsFromRoot),
    ("dfsOrient", fun idx => dfsOrient (idx "copy") (idx "fill") (idx "dfsFromRoot"))]⟩

end MinorDecomp.Planarity
