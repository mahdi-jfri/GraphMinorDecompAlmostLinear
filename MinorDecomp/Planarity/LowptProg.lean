module

public import MinorDecomp.Planarity.BucketSortProg
public import MinorDecomp.Planarity.DfsOrientProg
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time lowpoints, nesting depth, and outgoing-edge sorting on the word RAM

This file implements Passes 1B and 1C of Brandes' left-right planarity test:

* `initLowpts`: initializes `(lowpt, lowpt2)` for every edge (`(height dst, height src)` for back
  edges, `(height src, height src)` for tree edges) in `O(m + 1)` time.
* `scanChildLowpts` and `propLowpts`: sweeps vertices in `D.postOrder` and folds `mergeLowpt`
  over each vertex's outgoing edges into its parent tree edge, computing `(D.lowpt e, D.lowpt2 e)`
  for every edge `e < G.m` in `O(n + m)` time.
* `computeNestingDepth`: computes `D.nestingDepth e` for every edge in `O(m + 1)` time.
* `sortOutEdges`: uses two passes of `bucketGroup` (`BucketSortProg.lean`) to produce CSR arrays
  `(outOff, outEdges)` listing the outgoing edges of every vertex in non-decreasing order of
  `D.nestingDepth`, in `O(n + m)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Planarity

/-! ## Pure list representations of DFS arrays -/

/-- Array of vertex heights `D.height 0, …, D.height (n - 1)`. -/
def heightList {G : Graph} (D : DfsForest G) : List ℕ :=
  (List.range G.n).map D.height

/-- Array of parent edges (`e` for `some e`, `G.m` for `none`). -/
def parentEdgeList {G : Graph} (D : DfsForest G) : List ℕ :=
  (List.range G.n).map fun v => (D.parentEdge v).getD G.m

/-- Array of edge sources `D.edgeSrc 0, …, D.edgeSrc (m - 1)`. -/
def edgeSrcList {G : Graph} (D : DfsForest G) : List ℕ :=
  (List.range G.m).map D.edgeSrc

/-- Array of edge targets `D.edgeDst 0, …, D.edgeDst (m - 1)`. -/
def edgeDstList {G : Graph} (D : DfsForest G) : List ℕ :=
  (List.range G.m).map D.edgeDst

/-- Array of edge kinds (`1` for tree edge, `2` for back edge). -/
def edgeKindList {G : Graph} (D : DfsForest G) : List ℕ :=
  (List.range G.m).map fun e => if D.isTree e then 1 else 2

/-- Array of mathematical `D.lowpt` values. -/
noncomputable def lowptList {G : Graph} (D : DfsForest G) : List ℕ :=
  (List.range G.m).map D.lowpt

/-- Array of mathematical `D.lowpt2` values. -/
noncomputable def lowpt2List {G : Graph} (D : DfsForest G) : List ℕ :=
  (List.range G.m).map D.lowpt2

/-- Array of mathematical `D.nestingDepth` values. -/
noncomputable def nestingDepthList {G : Graph} (D : DfsForest G) : List ℕ :=
  (List.range G.m).map D.nestingDepth

theorem length_heightList {G : Graph} (D : DfsForest G) : (heightList D).length = G.n := by
  simp [heightList]
theorem length_parentEdgeList {G : Graph} (D : DfsForest G) : (parentEdgeList D).length = G.n := by
  simp [parentEdgeList]
theorem length_edgeSrcList {G : Graph} (D : DfsForest G) : (edgeSrcList D).length = G.m := by
  simp [edgeSrcList]
theorem length_edgeDstList {G : Graph} (D : DfsForest G) : (edgeDstList D).length = G.m := by
  simp [edgeDstList]
theorem length_edgeKindList {G : Graph} (D : DfsForest G) : (edgeKindList D).length = G.m := by
  simp [edgeKindList]
theorem length_lowptList {G : Graph} (D : DfsForest G) : (lowptList D).length = G.m := by
  simp [lowptList]
theorem length_lowpt2List {G : Graph} (D : DfsForest G) : (lowpt2List D).length = G.m := by
  simp [lowpt2List]
theorem length_nestingDepthList {G : Graph} (D : DfsForest G) : (nestingDepthList D).length = G.m := by
  simp [nestingDepthList]

attribute [sep_len] length_heightList length_parentEdgeList length_edgeSrcList length_edgeDstList
  length_edgeKindList length_lowptList length_lowpt2List length_nestingDepthList

/-! ## Step 1: Initialize `lowpt` and `lowpt2` -/

/-- Initial `lowpt` value of edge `e`: `height (src e)` for tree edges, `height (dst e)` for back
edges. -/
def initLp1 {G : Graph} (D : DfsForest G) (e : ℕ) : ℕ :=
  if D.isTree e then D.height (D.edgeSrc e) else D.height (D.edgeDst e)

/-- Initial `lowpt2` value of edge `e`: `height (src e)`. -/
def initLp2 {G : Graph} (D : DfsForest G) (e : ℕ) : ℕ :=
  D.height (D.edgeSrc e)

wram_def initLowpts (ht, esrc, edst, ekind, lp1, lp2, m) {
  for e in 0 .. m {
    u := mem[esrc + e]
    hu := mem[ht + u]
    mem[lp2 + e] := hu
    if mem[ekind + e] == 1 {
      mem[lp1 + e] := hu
    } else {
      v := mem[edst + e]
      mem[lp1 + e] := mem[ht + v]
    }
  }
  return 0
}

/-- Specification of `initLowpts`. -/
def initLowptsSpec (w : ℕ) : Spec (Sigma fun G : Graph => DfsForest G × List ℕ × List ℕ) where
  pre := fun ⟨G, D, lp1_0, lp2_0⟩ args =>
    ⨆ (ht : ℕ) (esrc : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (lp2 : ℕ),
      ⌜args = [ht, esrc, edst, ekind, lp1, lp2, G.m] ∧ G.IsSimple ∧
        lp1_0.length = G.m ∧ lp2_0.length = G.m ∧ 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list esrc (edgeSrcList D) *
      Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
      Assn.list lp1 lp1_0 * Assn.list lp2 lp2_0
  post := fun ⟨G, D, _, _⟩ args res =>
    ⨆ (ht : ℕ) (esrc : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (lp2 : ℕ),
      ⌜args = [ht, esrc, edst, ekind, lp1, lp2, G.m] ∧ res = 0⌝ *
      Assn.list ht (heightList D) * Assn.list esrc (edgeSrcList D) *
      Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
      Assn.list lp1 ((List.range G.m).map (initLp1 D)) *
      Assn.list lp2 ((List.range G.m).map (initLp2 D))

theorem initLowpts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some initLowpts) :
    Meets w p f ((initLowptsSpec w).withCost fun x _ => 60 * x.1.m + 20) := by
  sep_enter ⟨G, D, lp1_0, lp2_0⟩ with hG hlp1 hlp2 hw
  sep_for (fun e (t : ℕ × ℕ × ℕ) =>
    ⟨[ht, esrc, edst, ekind, lp1, lp2, G.m, e, t.1, t.2.1, t.2.2],
      e ≤ G.m, 50 * (G.m - e) + 2,
      [Assn.list ht (heightList D), Assn.list esrc (edgeSrcList D),
        Assn.list edst (edgeDstList D), Assn.list ekind (edgeKindList D),
        Assn.list lp1 (((List.range G.m).map (initLp1 D)).take e ++ lp1_0.drop e),
        Assn.list lp2 (((List.range G.m).map (initLp2 D)).take e ++ lp2_0.drop e)]⟩)
    with ⟨u0, hu0, v0⟩
  · have ⟨hs_lt, hd_lt, _⟩ := D.edge_lt hG hhi
    have hsrc_e : (edgeSrcList D)[e]'(by simp [edgeSrcList]; exact hhi) = D.edgeSrc e := by
      simp [edgeSrcList]
    have hdst_e : (edgeDstList D)[e]'(by simp [edgeDstList]; exact hhi) = D.edgeDst e := by
      simp [edgeDstList]
    have hkind_e : (edgeKindList D)[e]'(by simp [edgeKindList]; exact hhi) =
        if D.isTree e then 1 else 2 := by
      simp [edgeKindList]
    sep_step -- u := mem[esrc + e]
    have hu_lt : u < G.n := by rw [hu, hsrc_e]; exact hs_lt
    sep_step -- hu := mem[ht + u]
    sep_step -- mem[lp2 + e] := hu
    sep_step -- if mem[ekind + e] == 1
    · have htree : D.isTree e = true := by
        rw [hkind_e] at hcond; split_ifs at hcond with ht' <;> [exact ht'; wr_omega]
      sep_run
      · refine set_take_append_drop (by simp; exact hhi) (by simp [hlp1]) ?_
        simp only [List.getElem_map, List.getElem_range, initLp1, htree, ↓reduceIte]
        simp only [heightList, List.getElem_map, List.getElem_range, hu, hsrc_e] at hhu_1
        exact hhu_1.symm
      · refine set_take_append_drop (by simp; exact hhi) (by simp [hlp2]) ?_
        simp only [List.getElem_map, List.getElem_range, initLp2]
        simp only [heightList, List.getElem_map, List.getElem_range, hu, hsrc_e] at hhu_1
        exact hhu_1.symm
    · have hback : D.isTree e = false := by
        rw [hkind_e] at hcond
        cases ht' : D.isTree e
        · rfl
        · rw [ht'] at hcond; simp at hcond
      sep_step -- v := mem[edst + e]
      have hv_lt : v < G.n := by rw [hv, hdst_e]; exact hd_lt
      sep_run
      · refine set_take_append_drop (by simp; exact hhi) (by simp [hlp1]) ?_
        simp only [List.getElem_map, List.getElem_range, initLp1, hback, Bool.false_eq_true, ↓reduceIte]
        simp only [heightList, List.getElem_map, List.getElem_range, hv, hdst_e]
      · refine set_take_append_drop (by simp; exact hhi) (by simp [hlp2]) ?_
        simp only [List.getElem_map, List.getElem_range, initLp2]
        simp only [heightList, List.getElem_map, List.getElem_range, hu, hsrc_e] at hhu_1
        exact hhu_1.symm
  · sep_run
    · rw [List.take_of_length_le (by simp), List.drop_of_length_le (by wr_omega), List.append_nil]
    · rw [List.take_of_length_le (by simp), List.drop_of_length_le (by wr_omega), List.append_nil]

/-! ## Step 2: Bottom-up postorder propagation of `(lowpt, lowpt2)` -/

/-- Fold `mergeLowpt` over the outgoing edges of `v` among incidence indices `lo .. k - 1`. -/
def foldIncLowpt {G : Graph} (D : DfsForest G) (lp1s lp2s : List ℕ) (v lo : ℕ)
    (init : ℕ × ℕ) (len : ℕ) : ℕ × ℕ :=
  (List.range len).foldl
    (fun acc r =>
      let e := (incEdges G).getD (lo + r) 0
      if D.edgeSrc e = v then
        DfsForest.mergeLowpt acc.1 acc.2 (lp1s.getD e 0) (lp2s.getD e 0)
      else acc)
    init

theorem foldIncLowpt_zero {G : Graph} (D : DfsForest G) (lp1s lp2s : List ℕ) (v lo : ℕ)
    (init : ℕ × ℕ) : foldIncLowpt D lp1s lp2s v lo init 0 = init := rfl

theorem foldIncLowpt_succ {G : Graph} (D : DfsForest G) (lp1s lp2s : List ℕ) (v lo : ℕ)
    (init : ℕ × ℕ) (len : ℕ) :
    foldIncLowpt D lp1s lp2s v lo init (len + 1) =
      let acc := foldIncLowpt D lp1s lp2s v lo init len
      let e := (incEdges G).getD (lo + len) 0
      if D.edgeSrc e = v then
        DfsForest.mergeLowpt acc.1 acc.2 (lp1s.getD e 0) (lp2s.getD e 0)
      else acc := by
  simp [foldIncLowpt, List.range_succ, List.foldl_append]

/-- Scanning all incidences of `v` folds `DfsForest.mergeLowpt` over all outgoing edges of `v` (and yields
`(D.lowpt pe, D.lowpt2 pe)` when `pe` is `v`'s parent tree edge and all outgoing edges of `v`
already hold their true `(lowpt, lowpt2)`). -/
theorem foldIncLowpt_eq_lowpt {G : Graph} (hG : G.IsSimple) (D : DfsForest G)
    {lp1s lp2s : List ℕ} {v pe : ℕ}
    (hv : v < G.n) (hpe : pe < G.m) (htree : D.isTree pe = true) (hdst : D.edgeDst pe = v)
    (hout_ok : ∀ e' < G.m, D.edgeSrc e' = v → lp1s.getD e' 0 = D.lowpt e' ∧ lp2s.getD e' 0 = D.lowpt2 e') :
    foldIncLowpt D lp1s lp2s v (start (incNbrList G) v)
      (D.height (D.edgeSrc pe), D.height (D.edgeSrc pe)) (incidences G v).length =
    (D.lowpt pe, D.lowpt2 pe) := by
  wr_set lo := start (incNbrList G) v
  wr_set es := ((List.range (incidences G v).length).map fun r => (incEdges G).getD (lo + r) 0).filter
    fun e' => D.edgeSrc e' == v
  have hfold_eq :
      foldIncLowpt D lp1s lp2s v lo (D.height (D.edgeSrc pe), D.height (D.edgeSrc pe))
        (incidences G v).length =
      es.foldl (fun p e' => DfsForest.mergeLowpt p.1 p.2 (D.lowpt e') (D.lowpt2 e'))
        (D.height (D.edgeSrc pe), D.height (D.edgeSrc pe)) := by
    suffices ∀ (k : ℕ) (hk : k ≤ (incidences G v).length) (init : ℕ × ℕ),
        foldIncLowpt D lp1s lp2s v lo init k =
        (((List.range k).map fun r => (incEdges G).getD (lo + r) 0).filter
          fun e' => D.edgeSrc e' == v).foldl
          (fun p e' => DfsForest.mergeLowpt p.1 p.2 (D.lowpt e') (D.lowpt2 e')) init from
      this (incidences G v).length le_rfl _
    intro k
    induction k with
    | zero => intro _ init; rfl
    | succ k ih =>
      intro hk init
      rw [foldIncLowpt_succ, ih (by wr_omega), List.range_succ, List.map_append, List.map_singleton,
        List.filter_append, List.foldl_append]
      wr_set e' := (incEdges G).getD (lo + k) 0
      have hk_hi : lo + k < start (incNbrList G) (v + 1) := by
        rw [start_succ, length_incNbrList]; wr_omega
      have ⟨he'_lt, _, _, _⟩ := DfsState.incArrays_mem hG hv (Nat.le_add_right _ _) hk_hi
      simp only [List.filter_cons, List.filter_nil]
      by_cases hs : D.edgeSrc e' = v
      · rw [beq_iff_eq.mpr hs]
        have ⟨h1, h2⟩ := hout_ok e' he'_lt hs
        simp only [hs, ↓reduceIte, List.foldl_cons, List.foldl_nil, h1, h2]
      · rw [beq_false_of_ne hs]
        simp only [hs, ↓reduceIte]
        rfl
  rw [hfold_eq]
  apply D.lowpt_tree_foldl hG hpe htree
  intro e'
  simp only [es, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hsrc⟩
    have hr_hi : lo + r < start (incNbrList G) (v + 1) := by
      rw [start_succ, length_incNbrList]; wr_omega
    exact ⟨(DfsState.incArrays_mem hG hv (Nat.le_add_right _ _) hr_hi).1, hsrc.trans hdst.symm⟩
  · rintro ⟨he'_lt, hsrc⟩
    have hsrc_v : D.edgeSrc e' = v := hsrc.trans hdst
    have hjoins := D.edge_joins e' he'_lt
    rw [hsrc_v] at hjoins
    obtain ⟨_, j, hj_lo, hj_hi, hje⟩ := DfsState.exists_inc_of_joins hG he'_lt hjoins
    refine ⟨⟨j - lo, ?_, ?_⟩, hsrc_v⟩
    · rw [start_succ, length_incNbrList] at hj_hi; wr_omega
    · rw [show lo + (j - lo) = j by wr_omega, hje]

wram_def scanChildLowpts (o, ed, esrc, lp1, lp2, v, pe) {
  lo := mem[o + v]
  hi := mem[o + v + 1]
  for k in lo .. hi {
    e := mem[ed + k]
    if mem[esrc + e] == v {
      a1 := mem[lp1 + pe]
      a2 := mem[lp2 + pe]
      b1 := mem[lp1 + e]
      b2 := mem[lp2 + e]
      if b1 < a1 {
        mem[lp1 + pe] := b1
        if a1 < b2 {
          mem[lp2 + pe] := a1
        } else {
          mem[lp2 + pe] := b2
        }
      } else {
        if a1 < b1 {
          if b1 < a2 {
            mem[lp2 + pe] := b1
          } else {
            skip
          }
        } else {
          if b2 < a2 {
            mem[lp2 + pe] := b2
          } else {
            skip
          }
        }
      }
    } else {
      skip
    }
  }
  return 0
}

/-- Specification of `scanChildLowpts`: updates `(lp1[pe], lp2[pe])` by folding `mergeLowpt` over
all outgoing edges of `v` in `incArrays`. Note `pe` is an incoming edge of `v`, so `edgeSrc pe ≠ v`
and `lp1[pe], lp2[pe]` are never read as `b1, b2`. -/
def scanChildLowptsSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun ⟨G, D, lp1s, lp2s, v, pe⟩ args =>
    ⨆ (o : ℕ) (ed : ℕ) (esrc : ℕ) (lp1 : ℕ) (lp2 : ℕ),
      ⌜args = [o, ed, esrc, lp1, lp2, v, pe] ∧ G.IsSimple ∧
        lp1s.length = G.m ∧ lp2s.length = G.m ∧
        v < G.n ∧ pe < G.m ∧ D.edgeSrc pe ≠ v ∧ 1 < 2 ^ w⌝ *
      Assn.list o (incOffsets G) * Assn.list ed (incEdges G) *
      Assn.list esrc (edgeSrcList D) * Assn.list lp1 lp1s * Assn.list lp2 lp2s
  post := fun ⟨G, D, lp1s, lp2s, v, pe⟩ args res =>
    ⨆ (o : ℕ) (ed : ℕ) (esrc : ℕ) (lp1 : ℕ) (lp2 : ℕ),
      let ans := foldIncLowpt D lp1s lp2s v (start (incNbrList G) v)
        (lp1s.getD pe 0, lp2s.getD pe 0) (incidences G v).length
      ⌜args = [o, ed, esrc, lp1, lp2, v, pe] ∧ res = 0⌝ *
      Assn.list o (incOffsets G) * Assn.list ed (incEdges G) *
      Assn.list esrc (edgeSrcList D) *
      Assn.list lp1 (lp1s.set pe ans.1) * Assn.list lp2 (lp2s.set pe ans.2)

private theorem list_set_getD_self {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.set i (l.getD i 0) = l := by
  rw [List.getD_eq_getElem _ _ hi, List.set_getElem_self]

theorem scanChildLowpts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some scanChildLowpts) :
    Meets w p f ((scanChildLowptsSpec w).withCost fun x _ =>
      95 * (incidences x.1 x.2.2.2.2.1).length + 30) := by
  sep_enter ⟨G, D, lp1s, lp2s, v, pe⟩ with hG hlp1 hlp2 hv hpe hpe_ne hw
  have hoff_len : (incOffsets G).length = G.n + 1 := length_incOffsets G
  have hed_len : (incEdges G).length = 2 * G.m := length_incEdges hG
  have hlo_val : (incOffsets G)[v]'(by wr_omega) = start (incNbrList G) v := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD (n := G.n) (incNbrList G) (by wr_omega)
  have hhi_val : (incOffsets G)[v + 1]'(by wr_omega) = start (incNbrList G) (v + 1) := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD (n := G.n) (incNbrList G) (by wr_omega)
  have hspan : start (incNbrList G) (v + 1) = start (incNbrList G) v + (incidences G v).length := by
    rw [start_succ, length_incNbrList]
  sep_step -- lo := mem[o + v]
  sep_step -- hi := mem[o + v + 1]
  rw [hlo_val] at hlo
  rw [hhi_val] at hhi
  sep_for (fun k (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let acc := foldIncLowpt D lp1s lp2s v (start (incNbrList G) v)
      (lp1s.getD pe 0, lp2s.getD pe 0) (k - start (incNbrList G) v)
    ⟨[o, ed, esrc, lp1, lp2, v, pe, start (incNbrList G) v, start (incNbrList G) (v + 1), k,
        t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2],
      start (incNbrList G) v ≤ k ∧ k ≤ start (incNbrList G) (v + 1),
      85 * (start (incNbrList G) (v + 1) - k) + 2,
      [Assn.list o (incOffsets G), Assn.list ed (incEdges G), Assn.list esrc (edgeSrcList D),
        Assn.list lp1 (lp1s.set pe acc.1), Assn.list lp2 (lp2s.set pe acc.2)]⟩)
    with ⟨e0, a1_0, a2_0, b1_0, b2_0⟩
  · -- Loop body: `lo ≤ k < hi`
    wr_set r := k - start (incNbrList G) v
    have hk_eq : start (incNbrList G) v + r = k := by wr_omega
    have hk_2m : k < 2 * G.m := by
      have hm := start_mono (incNbrList G) (show v + 1 ≤ G.n by wr_omega)
      rw [start_incNbrList_n hG] at hm; wr_omega
    obtain ⟨he_lt, _, _, _⟩ := DfsState.incArrays_mem hG hv (by wr_omega) (by wr_omega)
    have hed_k : (incEdges G)[k]'(by wr_omega) = (incEdges G).getD k 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hsucc : k + 1 - start (incNbrList G) v = r + 1 := by wr_omega
    sep_step -- e := mem[ed + k]
    have he_eq : e = (incEdges G).getD k 0 := he.trans hed_k
    have he_lt' : e < G.m := by rw [he_eq]; exact he_lt
    have hsrc_e : (edgeSrcList D)[e]'(by simp [edgeSrcList]; exact he_lt') = D.edgeSrc e := by
      simp [edgeSrcList]
    sep_step -- if mem[esrc + e] == v
    · have hsrc_v : D.edgeSrc e = v := by rw [← hsrc_e]; exact hcond
      have he_ne_pe : e ≠ pe := fun h => hpe_ne (h ▸ hsrc_v)
      wr_set acc := foldIncLowpt D lp1s lp2s v (start (incNbrList G) v)
        (lp1s.getD pe 0, lp2s.getD pe 0) r
      have ha1_val : (lp1s.set pe acc.1)[pe]'(by simp [hlp1]; exact hpe) = acc.1 :=
        List.getElem_set_self _
      have ha2_val : (lp2s.set pe acc.2)[pe]'(by simp [hlp2]; exact hpe) = acc.2 :=
        List.getElem_set_self _
      have hb1_val : (lp1s.set pe acc.1)[e]'(by simp [hlp1]; exact he_lt') = lp1s.getD e 0 := by
        rw [List.getElem_set_ne (Ne.symm he_ne_pe), List.getD_eq_getElem _ _ (by wr_omega)]
      have hb2_val : (lp2s.set pe acc.2)[e]'(by simp [hlp2]; exact he_lt') = lp2s.getD e 0 := by
        rw [List.getElem_set_ne (Ne.symm he_ne_pe), List.getD_eq_getElem _ _ (by wr_omega)]
      have hfold_step :
          foldIncLowpt D lp1s lp2s v (start (incNbrList G) v)
            (lp1s.getD pe 0, lp2s.getD pe 0) (k + 1 - start (incNbrList G) v) =
          DfsForest.mergeLowpt acc.1 acc.2 (lp1s.getD e 0) (lp2s.getD e 0) := by
        rw [hsucc, foldIncLowpt_succ, hk_eq, ← he_eq]
        simp only [hsrc_v, ↓reduceIte]; rfl
      sep_step -- a1 := mem[lp1 + pe]
      sep_step -- a2 := mem[lp2 + pe]
      sep_step -- b1 := mem[lp1 + e]
      sep_step -- b2 := mem[lp2 + e]
      rw [ha1_val] at ha1; rw [ha2_val] at ha2; rw [hb1_val] at hb1; rw [hb2_val] at hb2
      sep_step -- if b1 < a1
      · sep_step -- mem[lp1 + pe] := b1
        sep_step -- if a1 < b2
        · sep_run
          · rw [hfold_step, DfsForest.mergeLowpt, List.set_set]; split_ifs <;> try wr_omega
            exact congrArg (lp1s.set pe) hb1
          · rw [hfold_step, DfsForest.mergeLowpt, List.set_set]; split_ifs <;> try wr_omega
            dsimp only; rw [Nat.min_eq_left (by wr_omega), ha1]
        · sep_run
          · rw [hfold_step, DfsForest.mergeLowpt, List.set_set]; split_ifs <;> try wr_omega
            exact congrArg (lp1s.set pe) hb1
          · rw [hfold_step, DfsForest.mergeLowpt, List.set_set]; split_ifs <;> try wr_omega
            dsimp only; rw [Nat.min_eq_right (by wr_omega), hb2]
      · sep_step -- if a1 < b1
        · sep_step -- if b1 < a2
          · sep_run
            · rw [hfold_step, DfsForest.mergeLowpt]; split_ifs <;> first | wr_omega | rfl
            · rw [hfold_step, DfsForest.mergeLowpt, List.set_set]; split_ifs <;> try wr_omega
              dsimp only; rw [Nat.min_eq_right (by wr_omega), hb1]
          · sep_run
            · rw [hfold_step, DfsForest.mergeLowpt]; split_ifs <;> first | wr_omega | rfl
            · rw [hfold_step, DfsForest.mergeLowpt]; split_ifs <;> try wr_omega
              dsimp only; rw [Nat.min_eq_left (by wr_omega)]
        · sep_step -- if b2 < a2
          · sep_run
            · rw [hfold_step, DfsForest.mergeLowpt]; split_ifs <;> first | wr_omega | rfl
            · rw [hfold_step, DfsForest.mergeLowpt, List.set_set]; split_ifs <;> try wr_omega
              dsimp only; rw [Nat.min_eq_right (by wr_omega), hb2]
          · sep_run
            · rw [hfold_step, DfsForest.mergeLowpt]; split_ifs <;> first | wr_omega | rfl
            · rw [hfold_step, DfsForest.mergeLowpt]; split_ifs <;> try wr_omega
              dsimp only; rw [Nat.min_eq_left (by wr_omega)]
    · have hsrc_ne : D.edgeSrc e ≠ v := by rw [← hsrc_e]; exact hcond
      have hfold_step :
          foldIncLowpt D lp1s lp2s v (start (incNbrList G) v)
            (lp1s.getD pe 0, lp2s.getD pe 0) (k + 1 - start (incNbrList G) v) =
          foldIncLowpt D lp1s lp2s v (start (incNbrList G) v)
            (lp1s.getD pe 0, lp2s.getD pe 0) r := by
        rw [hsucc, foldIncLowpt_succ, hk_eq, ← he_eq]
        simp only [hsrc_ne, ↓reduceIte]
      sep_run
      · rw [hfold_step]
      · rw [hfold_step]
  · -- After loop (`k = start (v + 1)`)
    have hdiff : start (incNbrList G) (v + 1) - start (incNbrList G) v = (incidences G v).length := by
      wr_omega
    sep_run
  · -- Entry invariant match
    rw [hlo, Nat.sub_self, foldIncLowpt_zero, list_set_getD_self (l := lp1s) (by wr_omega)]
  · rw [hlo, Nat.sub_self, foldIncLowpt_zero, list_set_getD_self (l := lp2s) (by wr_omega)]

/-! ### Postorder propagation `propLowpts` -/

/-- Partial `(lowpt, lowpt2)` arrays after processing the first `idx` vertices of `D.postOrder`:
back edges and tree edges whose child is in `D.postOrder.take idx` hold their true `(D.lowpt,
D.lowpt2)`, while remaining tree edges still hold `(initLp1 D e, initLp2 D e)`. -/
noncomputable def postLp1 {G : Graph} (D : DfsForest G) (idx : ℕ) : List ℕ :=
  open Classical in
  (List.range G.m).map fun e =>
    if D.isTree e = false ∨ D.edgeDst e ∈ D.postOrder.take idx then D.lowpt e else initLp1 D e

noncomputable def postLp2 {G : Graph} (D : DfsForest G) (idx : ℕ) : List ℕ :=
  open Classical in
  (List.range G.m).map fun e =>
    if D.isTree e = false ∨ D.edgeDst e ∈ D.postOrder.take idx then D.lowpt2 e else initLp2 D e

theorem length_postLp1 {G : Graph} (D : DfsForest G) (idx : ℕ) : (postLp1 D idx).length = G.m := by
  simp [postLp1]

theorem length_postLp2 {G : Graph} (D : DfsForest G) (idx : ℕ) : (postLp2 D idx).length = G.m := by
  simp [postLp2]

attribute [sep_len] length_postLp1 length_postLp2

theorem postLp1_zero {G : Graph} (hG : G.IsSimple) (D : DfsForest G) :
    postLp1 D 0 = (List.range G.m).map (initLp1 D) := by
  apply List.ext_getElem (by simp [postLp1])
  intro e he _
  simp only [postLp1, List.length_map, List.length_range] at he
  simp only [postLp1, List.getElem_map, List.getElem_range, List.take_zero, List.not_mem_nil, or_false]
  cases ht : D.isTree e
  · simp [initLp1, ht, (D.lowpt_back hG he ht).1]
  · simp

theorem postLp2_zero {G : Graph} (hG : G.IsSimple) (D : DfsForest G) :
    postLp2 D 0 = (List.range G.m).map (initLp2 D) := by
  apply List.ext_getElem (by simp [postLp2])
  intro e he _
  simp only [postLp2, List.length_map, List.length_range] at he
  simp only [postLp2, List.getElem_map, List.getElem_range, List.take_zero, List.not_mem_nil, or_false]
  cases ht : D.isTree e
  · simp [initLp2, (D.lowpt_back hG he ht).2]
  · simp

theorem postLp1_end {G : Graph} (hG : G.IsSimple) (D : DfsForest G) :
    postLp1 D G.n = lowptList D := by
  have hlen : D.postOrder.length = G.n := by
    have := D.postOrder_perm.length_eq; simpa using this
  apply List.ext_getElem (by simp [postLp1, lowptList])
  intro e he _
  simp only [postLp1, List.length_map, List.length_range] at he
  simp only [postLp1, lowptList, List.getElem_map, List.getElem_range, ← hlen, List.take_length]
  have hmem : D.edgeDst e ∈ D.postOrder :=
    D.postOrder_perm.mem_iff.mpr (List.mem_range.mpr (D.edge_lt hG he).2.1)
  simp [hmem]

theorem postLp2_end {G : Graph} (hG : G.IsSimple) (D : DfsForest G) :
    postLp2 D G.n = lowpt2List D := by
  have hlen : D.postOrder.length = G.n := by
    have := D.postOrder_perm.length_eq; simpa using this
  apply List.ext_getElem (by simp [postLp2, lowpt2List])
  intro e he _
  simp only [postLp2, List.length_map, List.length_range] at he
  simp only [postLp2, lowpt2List, List.getElem_map, List.getElem_range, ← hlen, List.take_length]
  have hmem : D.edgeDst e ∈ D.postOrder :=
    D.postOrder_perm.mem_iff.mpr (List.mem_range.mpr (D.edge_lt hG he).2.1)
  simp [hmem]

/-- Every outgoing edge of `v = D.postOrder[idx]` already holds its true `(D.lowpt, D.lowpt2)`
in `(postLp1 D idx, postLp2 D idx)`. -/
theorem postLp_out_ok {G : Graph} (hG : G.IsSimple) (D : DfsForest G) {idx : ℕ}
    (hidx : idx < D.postOrder.length) {e' : ℕ} (he' : e' < G.m)
    (hsrc : D.edgeSrc e' = D.postOrder[idx]'hidx) :
    (postLp1 D idx).getD e' 0 = D.lowpt e' ∧ (postLp2 D idx).getD e' 0 = D.lowpt2 e' := by
  have hnd : D.postOrder.Nodup := D.postOrder_perm.nodup_iff.mpr List.nodup_range
  have hmem_v : D.postOrder[idx]'hidx ∈ D.postOrder := List.getElem_mem hidx
  have hidx_lt : D.postOrder.idxOf (D.postOrder[idx]'hidx) < D.postOrder.length :=
    List.idxOf_lt_length_of_mem hmem_v
  have hidx_eq : D.postOrder.idxOf (D.postOrder[idx]'hidx) = idx := by
    have h1 := List.getElem_idxOf hidx_lt
    have h2 := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨_, hidx_lt⟩) (a₂ := ⟨idx, hidx⟩) h1
    simpa using h2
  have hor : D.isTree e' = false ∨ D.edgeDst e' ∈ D.postOrder.take idx := by
    cases ht : D.isTree e'
    · exact Or.inl rfl
    · right
      have hlt := D.postOrder_child_lt e' he' ht
      rw [hsrc, hidx_eq] at hlt
      have hmem : D.edgeDst e' ∈ D.postOrder :=
        D.postOrder_perm.mem_iff.mpr (List.mem_range.mpr (D.edge_lt hG he').2.1)
      have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
      have htake_lt : D.postOrder.idxOf (D.edgeDst e') < (D.postOrder.take idx).length := by
        rw [List.length_take, Nat.min_eq_left (le_of_lt hidx)]; exact hlt
      have : (D.postOrder.take idx)[D.postOrder.idxOf (D.edgeDst e')]'htake_lt = D.edgeDst e' := by
        rw [List.getElem_take]; exact hget
      exact this ▸ List.getElem_mem htake_lt
  constructor
  · rw [List.getD_eq_getElem _ _ (by rw [length_postLp1]; exact he')]
    simp [postLp1, hor]
  · rw [List.getD_eq_getElem _ _ (by rw [length_postLp2]; exact he')]
    simp [postLp2, hor]

/-- Stepping `postLp1`/`postLp2` from `idx` to `idx + 1` when `v = D.postOrder[idx]` is a root. -/
theorem postLp_succ_root {G : Graph} (D : DfsForest G) {idx : ℕ}
    (hidx : idx < D.postOrder.length) (hroot : D.parentEdge (D.postOrder[idx]'hidx) = none) :
    postLp1 D (idx + 1) = postLp1 D idx ∧ postLp2 D (idx + 1) = postLp2 D idx := by
  have htake : D.postOrder.take (idx + 1) = D.postOrder.take idx ++ [D.postOrder[idx]'hidx] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hidx]; rfl
  have hiff : ∀ e < G.m,
      (D.isTree e = false ∨ D.edgeDst e ∈ D.postOrder.take (idx + 1)) ↔
      (D.isTree e = false ∨ D.edgeDst e ∈ D.postOrder.take idx) := by
    intro e he
    rw [htake, List.mem_append, List.mem_singleton]
    constructor
    · rintro (hb | h1 | h2)
      · exact Or.inl hb
      · exact Or.inr h1
      · cases ht : D.isTree e
        · exact Or.inl rfl
        · have hpe := D.tree_parent e he ht
          rw [h2, hroot] at hpe; cases hpe
    · rintro (hb | h1)
      · exact Or.inl hb
      · exact Or.inr (Or.inl h1)
  constructor <;> (
    apply List.ext_getElem (by simp [postLp1, postLp2])
    intro e he _
    simp only [postLp1, postLp2, List.length_map, List.length_range] at he
    simp only [postLp1, postLp2, List.getElem_map, List.getElem_range, hiff e he])

/-- Stepping `postLp1`/`postLp2` from `idx` to `idx + 1` when `v = D.postOrder[idx]` has parent
tree edge `pe`. -/
theorem postLp_succ_child {G : Graph} (D : DfsForest G) {idx pe : ℕ}
    (hidx : idx < D.postOrder.length) (hpe_opt : D.parentEdge (D.postOrder[idx]'hidx) = some pe) :
    (postLp1 D idx).set pe (D.lowpt pe) = postLp1 D (idx + 1) ∧
    (postLp2 D idx).set pe (D.lowpt2 pe) = postLp2 D (idx + 1) := by
  have hv_lt : D.postOrder[idx]'hidx < G.n :=
    List.mem_range.mp (D.postOrder_perm.mem_iff.mp (List.getElem_mem hidx))
  have hspec := D.parentEdge_spec _ hv_lt
  rw [hpe_opt] at hspec
  have htake : D.postOrder.take (idx + 1) = D.postOrder.take idx ++ [D.postOrder[idx]'hidx] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hidx]; rfl
  constructor
  · apply List.ext_getElem (by simp [postLp1])
    intro e he _
    simp only [List.length_set, length_postLp1] at he
    by_cases heq : e = pe
    · subst heq
      rw [List.getElem_set_self]
      simp only [postLp1, List.getElem_map, List.getElem_range, htake, List.mem_append,
        List.mem_singleton, hspec.2.2.1, or_true, ↓reduceIte]
    · rw [List.getElem_set_ne (Ne.symm heq)]
      simp only [postLp1, List.getElem_map, List.getElem_range, htake, List.mem_append,
        List.mem_singleton]
      have hiff : (D.isTree e = false ∨ D.edgeDst e ∈ D.postOrder.take idx) ↔
          (D.isTree e = false ∨ D.edgeDst e ∈ D.postOrder.take idx ∨ D.edgeDst e = D.postOrder[idx]'hidx) := by
        constructor
        · rintro (hb | h1); exacts [Or.inl hb, Or.inr (Or.inl h1)]
        · rintro (hb | h1 | h2)
          · exact Or.inl hb
          · exact Or.inr h1
          · cases ht : D.isTree e
            · exact Or.inl rfl
            · have hp := D.tree_parent e he ht
              rw [h2, hpe_opt] at hp; injection hp with h; exact absurd h.symm heq
      simp only [hiff.symm]
  · apply List.ext_getElem (by simp [postLp2])
    intro e he _
    simp only [List.length_set, length_postLp2] at he
    by_cases heq : e = pe
    · subst heq
      rw [List.getElem_set_self]
      simp only [postLp2, List.getElem_map, List.getElem_range, htake, List.mem_append,
        List.mem_singleton, hspec.2.2.1, or_true, ↓reduceIte]
    · rw [List.getElem_set_ne (Ne.symm heq)]
      simp only [postLp2, List.getElem_map, List.getElem_range, htake, List.mem_append,
        List.mem_singleton]
      have hiff : (D.isTree e = false ∨ D.edgeDst e ∈ D.postOrder.take idx) ↔
          (D.isTree e = false ∨ D.edgeDst e ∈ D.postOrder.take idx ∨ D.edgeDst e = D.postOrder[idx]'hidx) := by
        constructor
        · rintro (hb | h1); exacts [Or.inl hb, Or.inr (Or.inl h1)]
        · rintro (hb | h1 | h2)
          · exact Or.inl hb
          · exact Or.inr h1
          · cases ht : D.isTree e
            · exact Or.inl rfl
            · have hp := D.tree_parent e he ht
              rw [h2, hpe_opt] at hp; injection hp with h; exact absurd h.symm heq
      simp only [hiff.symm]

/-- Sum of degrees of vertices in `l`. -/
def incDegSum (G : Graph) (l : List ℕ) : ℕ :=
  (l.map fun v => (incidences G v).length).sum

theorem incDegSum_perm {G : Graph} {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    incDegSum G l₁ = incDegSum G l₂ :=
  (h.map _).sum_eq

theorem incDegSum_range {G : Graph} (hG : G.IsSimple) :
    incDegSum G (List.range G.n) = 2 * G.m := by
  have := start_incNbrList_n hG
  simpa [incDegSum, start, length_incNbrList] using this

theorem incDegSum_take_succ (G : Graph) {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    incDegSum G (l.take (i + 1)) = incDegSum G (l.take i) + (incidences G (l[i]'hi)).length := by
  simp only [incDegSum, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

theorem incDegSum_take_le (G : Graph) (l : List ℕ) (i : ℕ) :
    incDegSum G (l.take i) ≤ incDegSum G l := by
  conv_rhs => rw [← List.take_append_drop i l]
  simp only [incDegSum, List.map_append, List.sum_append]
  wr_omega

wram_def propLowpts (scanP : ℕ) (o, ed, peArr, esrc, post, lp1, lp2, n, m) {
  for idx in 0 .. n {
    v := mem[post + idx]
    pe := mem[peArr + v]
    if pe < m {
      r := scanP(o, ed, esrc, lp1, lp2, v, pe)
    } else {
      skip
    }
  }
  return 0
}

/-- Specification of `propLowpts`: sweeps `D.postOrder` to propagate `(lowpt, lowpt2)` bottom-up. -/
def propLowptsSpec (w : ℕ) : Spec (Sigma fun G : Graph => DfsForest G) where
  pre := fun ⟨G, D⟩ args =>
    ⨆ (o : ℕ) (ed : ℕ) (peArr : ℕ) (esrc : ℕ) (post : ℕ) (lp1 : ℕ) (lp2 : ℕ),
      ⌜args = [o, ed, peArr, esrc, post, lp1, lp2, G.n, G.m] ∧ G.IsSimple ∧ 1 < 2 ^ w⌝ *
      Assn.list o (incOffsets G) * Assn.list ed (incEdges G) *
      Assn.list peArr (parentEdgeList D) * Assn.list esrc (edgeSrcList D) *
      Assn.list post D.postOrder *
      Assn.list lp1 ((List.range G.m).map (initLp1 D)) *
      Assn.list lp2 ((List.range G.m).map (initLp2 D))
  post := fun ⟨G, D⟩ args res =>
    ⨆ (o : ℕ) (ed : ℕ) (peArr : ℕ) (esrc : ℕ) (post : ℕ) (lp1 : ℕ) (lp2 : ℕ),
      ⌜args = [o, ed, peArr, esrc, post, lp1, lp2, G.n, G.m] ∧ res = 0⌝ *
      Assn.list o (incOffsets G) * Assn.list ed (incEdges G) *
      Assn.list peArr (parentEdgeList D) * Assn.list esrc (edgeSrcList D) *
      Assn.list post D.postOrder *
      Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D)

/-- Explicit linear cost of `propLowpts`. -/
def propLowptsCost (n m : ℕ) : ℕ := 90 * n + 200 * m + 40

theorem propLowpts_meets {w : ℕ} {p : Program} {f scanP : ℕ}
    (hp : p.procs[f]? = some (propLowpts scanP))
    (hscan : Meets w p scanP ((scanChildLowptsSpec w).withCost fun x _ =>
      95 * (incidences x.1 x.2.2.2.2.1).length + 30)) :
    Meets w p f ((propLowptsSpec w).withCost fun x _ => propLowptsCost x.1.n x.1.m) := by
  sep_enter ⟨G, D⟩ with hG hw
  have hplen : D.postOrder.length = G.n := by
    have := D.postOrder_perm.length_eq; simpa using this
  have hdeg_tot : incDegSum G D.postOrder = 2 * G.m :=
    (incDegSum_perm D.postOrder_perm).trans (incDegSum_range hG)
  sep_apply (congrArg (Assn.list lp1) (postLp1_zero hG D)).symm
  sep_apply (congrArg (Assn.list lp2) (postLp2_zero hG D)).symm
  sep_for (fun idx (t : ℕ × ℕ × ℕ) =>
    ⟨[o, ed, peArr, esrc, post, lp1, lp2, G.n, G.m, idx, t.1, t.2.1, t.2.2],
      idx ≤ G.n,
      75 * (G.n - idx) + 95 * (2 * G.m - incDegSum G (D.postOrder.take idx)) + 2,
      [Assn.list o (incOffsets G), Assn.list ed (incEdges G), Assn.list peArr (parentEdgeList D),
        Assn.list esrc (edgeSrcList D), Assn.list post D.postOrder,
        Assn.list lp1 (postLp1 D idx), Assn.list lp2 (postLp2 D idx)]⟩)
    with ⟨v0, pe0, r0⟩
  · have hidx : idx < D.postOrder.length := by wr_omega
    have hv_lt : D.postOrder[idx]'hidx < G.n :=
      List.mem_range.mp (D.postOrder_perm.mem_iff.mp (List.getElem_mem hidx))
    have hpe_val : (parentEdgeList D)[D.postOrder[idx]'hidx]'(by simp [parentEdgeList]; exact hv_lt) =
        (D.parentEdge (D.postOrder[idx]'hidx)).getD G.m := by
      simp [parentEdgeList]
    have hdeg_step := incDegSum_take_succ G hidx
    have hdeg_le : incDegSum G (D.postOrder.take (idx + 1)) ≤ 2 * G.m := by
      rw [← hdeg_tot]; exact incDegSum_take_le G D.postOrder (idx + 1)
    sep_step -- v := mem[post + idx]
    have hv_lt' : v < G.n := by rw [hv]; exact hv_lt
    sep_step -- pe := mem[peArr + v]
    have hpe_eq : pe = (D.parentEdge (D.postOrder[idx]'hidx)).getD G.m := by
      rw [hpe, ← List.getD_eq_getElem _ 0, hv,
        List.getD_eq_getElem _ _ (by simp [parentEdgeList]; exact hv_lt), hpe_val]
    sep_step -- if pe < m
    · -- Non-root vertex: `D.parentEdge v = some pe`
      have hpe_opt : D.parentEdge (D.postOrder[idx]'hidx) = some pe := by
        cases hopt : D.parentEdge (D.postOrder[idx]'hidx) with
        | none => rw [hopt] at hpe_eq; simp at hpe_eq; wr_omega
        | some e => rw [hopt] at hpe_eq; simp at hpe_eq; rw [hpe_eq]
      have hspec := D.parentEdge_spec _ hv_lt
      rw [hpe_opt] at hspec
      have hpe_ne_v : D.edgeSrc pe ≠ D.postOrder[idx]'hidx := by
        have := (D.edge_lt hG hspec.1).2.2; rw [← hspec.2.2.1]; exact this
      have hnd : D.postOrder.Nodup := D.postOrder_perm.nodup_iff.mpr List.nodup_range
      have hv_not_prev : D.postOrder[idx]'hidx ∉ D.postOrder.take idx := by
        intro hm
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hm
        have hj_lt : j < idx := by rw [List.length_take, Nat.min_eq_left (le_of_lt hidx)] at hj; exact hj
        rw [List.getElem_take] at hget
        have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨idx, hidx⟩) hget
        simp at this; wr_omega
      have hlp1_pe : (postLp1 D idx).getD pe 0 = D.height (D.edgeSrc pe) := by
        rw [List.getD_eq_getElem _ _ (by rw [length_postLp1]; exact hspec.1)]
        simp [postLp1, hspec.2.1, hspec.2.2.1, hv_not_prev, initLp1]
      have hlp2_pe : (postLp2 D idx).getD pe 0 = D.height (D.edgeSrc pe) := by
        rw [List.getD_eq_getElem _ _ (by rw [length_postLp2]; exact hspec.1)]
        simp [postLp2, hspec.2.1, hspec.2.2.1, hv_not_prev, initLp2]
      have hfold_res : foldIncLowpt D (postLp1 D idx) (postLp2 D idx) (D.postOrder[idx]'hidx)
          (start (incNbrList G) (D.postOrder[idx]'hidx))
          ((postLp1 D idx).getD pe 0, (postLp2 D idx).getD pe 0)
          (incidences G (D.postOrder[idx]'hidx)).length = (D.lowpt pe, D.lowpt2 pe) := by
        rw [hlp1_pe, hlp2_pe]
        exact foldIncLowpt_eq_lowpt hG D hv_lt hspec.1 hspec.2.1 hspec.2.2.1
          (fun e' he' hsrc => postLp_out_ok hG D hidx he' hsrc)
      have hsucc := postLp_succ_child D hidx hpe_opt
      sep_step from ⟨G, D, postLp1 D idx, postLp2 D idx, v, pe⟩
      · rw [hv, hfold_res]; exact hsucc.1
      · rw [hv, hfold_res]; exact hsucc.2
    · -- Root vertex: `D.parentEdge v = none`
      have hroot : D.parentEdge (D.postOrder[idx]'hidx) = none := by
        cases hopt : D.parentEdge (D.postOrder[idx]'hidx) with
        | none => rfl
        | some e =>
          have hspec := D.parentEdge_spec _ hv_lt
          rw [hopt] at hspec hpe_eq
          simp at hpe_eq; wr_omega
      have hsucc := postLp_succ_root D hidx hroot
      sep_run
  · rw [postLp1_end hG D, postLp2_end hG D]
    sep_run
    have htake_all : incDegSum G (D.postOrder.take G.n) = 2 * G.m := by
      rw [← hplen, List.take_length, hdeg_tot]
    rw [htake_all]; push_cast; wr_omega
  · simp only [propLowptsCost, incDegSum, List.take_zero, List.map_nil, List.sum_nil]
    push_cast; wr_omega

/-! ## Step 3: Compute `nestingDepth` -/

wram_def computeNestingDepth (ht, esrc, lp1, lp2, nd, m) {
  for e in 0 .. m {
    u := mem[esrc + e]
    hu := mem[ht + u]
    a1 := mem[lp1 + e]
    a2 := mem[lp2 + e]
    if a2 < hu {
      mem[nd + e] := a1 + a1 + 1
    } else {
      mem[nd + e] := a1 + a1
    }
  }
  return 0
}

/-- Specification of `computeNestingDepth`. -/
def computeNestingDepthSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × List ℕ) where
  pre := fun ⟨G, D, nd0⟩ args =>
    ⨆ (ht : ℕ) (esrc : ℕ) (lp1 : ℕ) (lp2 : ℕ) (nd : ℕ),
      ⌜args = [ht, esrc, lp1, lp2, nd, G.m] ∧ G.IsSimple ∧
        nd0.length = G.m ∧ 2 * G.n + 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list esrc (edgeSrcList D) *
      Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
      Assn.list nd nd0
  post := fun ⟨G, D, _⟩ args res =>
    ⨆ (ht : ℕ) (esrc : ℕ) (lp1 : ℕ) (lp2 : ℕ) (nd : ℕ),
      ⌜args = [ht, esrc, lp1, lp2, nd, G.m] ∧ res = 0⌝ *
      Assn.list ht (heightList D) * Assn.list esrc (edgeSrcList D) *
      Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
      Assn.list nd (nestingDepthList D)

theorem computeNestingDepth_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some computeNestingDepth) :
    Meets w p f ((computeNestingDepthSpec w).withCost fun x _ => 65 * x.1.m + 20) := by
  sep_enter ⟨G, D, nd0⟩ with hG hnd0 hfit
  sep_for (fun e (t : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[ht, esrc, lp1, lp2, nd, G.m, e, t.1, t.2.1, t.2.2.1, t.2.2.2],
      e ≤ G.m, 55 * (G.m - e) + 2,
      [Assn.list ht (heightList D), Assn.list esrc (edgeSrcList D),
        Assn.list lp1 (lowptList D), Assn.list lp2 (lowpt2List D),
        Assn.list nd ((nestingDepthList D).take e ++ nd0.drop e)]⟩)
    with ⟨u0, hu0, a1_0, a2_0⟩
  · have hs_lt := (D.edge_lt hG hhi).1
    have hsrc_e : (edgeSrcList D)[e]'(by simp [edgeSrcList]; exact hhi) = D.edgeSrc e := by
      simp [edgeSrcList]
    have hlp1_e : (lowptList D)[e]'(by simp [lowptList]; exact hhi) = D.lowpt e := by
      simp [lowptList]
    have hlp2_e : (lowpt2List D)[e]'(by simp [lowpt2List]; exact hhi) = D.lowpt2 e := by
      simp [lowpt2List]
    have hnd_lt : D.nestingDepth e < 2 * G.n := D.nestingDepth_lt hG hhi
    have hlp_le : D.lowpt e ≤ D.height (D.edgeSrc e) := D.lowpt_le_height e
    have hh_lt : D.height (D.edgeSrc e) < G.n := D.height_lt_n hG hs_lt
    sep_step -- u := mem[esrc + e]
    have hu_lt : u < G.n := by rw [hu, hsrc_e]; exact hs_lt
    sep_step -- hu := mem[ht + u]
    sep_step -- a1 := mem[lp1 + e]
    sep_step -- a2 := mem[lp2 + e]
    have hhu_val : hu_1 = D.height (D.edgeSrc e) := by
      simp only [heightList, List.getElem_map, List.getElem_range, hu, hsrc_e] at hhu_1
      exact hhu_1
    have ha1_val : a1 = D.lowpt e := ha1.trans hlp1_e
    have ha2_val : a2 = D.lowpt2 e := ha2.trans hlp2_e
    sep_step -- if a2 < hu
    · sep_run
      refine set_take_append_drop (by rw [length_nestingDepthList]; exact hhi)
        (by rw [length_nestingDepthList, hnd0]) ?_
      simp only [nestingDepthList, List.getElem_map, List.getElem_range, DfsForest.nestingDepth, ha1_val]
      split_ifs <;> wr_omega
    · sep_run
      refine set_take_append_drop (by rw [length_nestingDepthList]; exact hhi)
        (by rw [length_nestingDepthList, hnd0]) ?_
      simp only [nestingDepthList, List.getElem_map, List.getElem_range, DfsForest.nestingDepth, ha1_val]
      split_ifs <;> wr_omega
  · sep_run
    rw [← length_nestingDepthList D, List.take_length, length_nestingDepthList,
      List.drop_of_length_le (by wr_omega), List.append_nil]

/-! ## Step 4: Two-pass bucket sort of outgoing edges by nesting depth -/

/-- Edges `0, …, m - 1` sorted in non-decreasing order of `D.nestingDepth`. -/
noncomputable def edgesByDepth {G : Graph} (D : DfsForest G) : List ℕ :=
  btargets (List.range G.m) (nestingDepthList D) (2 * G.n)

/-- Outgoing edges of vertex `u`, sorted in non-decreasing order of `D.nestingDepth`. -/
noncomputable def outSorted {G : Graph} (D : DfsForest G) (u : ℕ) : List ℕ :=
  bucket (edgesByDepth D) (edgeSrcList D) u

/-- CSR offsets of `outSorted D` (length `G.n + 1`). -/
noncomputable def outSortedOffsets {G : Graph} (D : DfsForest G) : List ℕ :=
  boffsets (edgesByDepth D) (edgeSrcList D) G.n

/-- CSR flattened targets of `outSorted D` (length `G.m`). -/
noncomputable def outSortedEdges {G : Graph} (D : DfsForest G) : List ℕ :=
  btargets (edgesByDepth D) (edgeSrcList D) G.n

/-- Every outgoing edge of `u < G.n` appears in `outSorted D u` once, in non-decreasing order of
`D.nestingDepth`. -/
theorem outSorted_spec {G : Graph} (hG : G.IsSimple) (D : DfsForest G) (u : ℕ) :
    (outSorted D u).Nodup ∧
    (∀ e, e ∈ outSorted D u ↔ e < G.m ∧ D.edgeSrc e = u) ∧
    (outSorted D u).Pairwise fun e₁ e₂ => D.nestingDepth e₁ ≤ D.nestingDepth e₂ := by
  have hK1 : ∀ x ∈ List.range G.m, (nestingDepthList D).getD x 0 < 2 * G.n := by
    intro x hx
    have hx_lt : x < G.m := List.mem_range.mp hx
    rw [List.getD_eq_getElem _ _ (by rw [length_nestingDepthList]; exact hx_lt)]
    simp [nestingDepthList, D.nestingDepth_lt hG hx_lt]
  have hperm : (edgesByDepth D).Perm (List.range G.m) := btargets_perm hK1
  have hnd : (edgesByDepth D).Nodup := hperm.nodup_iff.mpr List.nodup_range
  refine ⟨hnd.filter _, ?_, ?_⟩
  · intro e
    simp only [outSorted, bucket, List.mem_filter, hperm.mem_iff, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨he, hsrc⟩
      rw [List.getD_eq_getElem _ _ (by rw [length_edgeSrcList]; exact he)] at hsrc
      simp only [edgeSrcList, List.getElem_map, List.getElem_range] at hsrc
      exact ⟨he, hsrc⟩
    · rintro ⟨he, hsrc⟩
      refine ⟨he, ?_⟩
      rw [List.getD_eq_getElem _ _ (by rw [length_edgeSrcList]; exact he)]
      simp [edgeSrcList, hsrc]
  · have hpw := bucket_btargets_pairwise_le (List.range G.m) (nestingDepthList D) (edgeSrcList D) (2 * G.n) u
    refine List.Pairwise.imp_of_mem (fun {e₁ e₂} h₁ h₂ hle => ?_) hpw
    have he₁ : e₁ < G.m :=
      List.mem_range.mp (hperm.mem_iff.mp (List.mem_filter.mp h₁).1)
    have he₂ : e₂ < G.m :=
      List.mem_range.mp (hperm.mem_iff.mp (List.mem_filter.mp h₂).1)
    rw [List.getD_eq_getElem _ _ (by rw [length_nestingDepthList]; exact he₁),
      List.getD_eq_getElem _ _ (by rw [length_nestingDepthList]; exact he₂)] at hle
    simpa [nestingDepthList] using hle

wram_def sortOutEdges (fillRngP bgP : ℕ)
    (esrc, nd, perm0, cnt1, pos1, byDepth, outOff, pos2, outE, n, m) {
  r := fillRngP(perm0, m)
  r := bgP(perm0, nd, cnt1, pos1, byDepth, m, n + n)
  r := bgP(byDepth, esrc, outOff, pos2, outE, m, n)
  return 0
}

/-- Specification of `sortOutEdges`: two passes of `bucketGroup` produce `(outSortedOffsets D,
outSortedEdges D)` in `O(n + m)` time. -/
def sortOutEdgesSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun ⟨G, D, p0, pos1_0, byD0, pos2_0, outE0⟩ args =>
    ⨆ (esrc : ℕ) (nd : ℕ) (perm0 : ℕ) (cnt1 : ℕ) (pos1 : ℕ) (byDepth : ℕ)
      (outOff : ℕ) (pos2 : ℕ) (outE : ℕ),
      ⌜args = [esrc, nd, perm0, cnt1, pos1, byDepth, outOff, pos2, outE, G.n, G.m] ∧
        G.IsSimple ∧ p0.length = G.m ∧ pos1_0.length = 2 * G.n + 1 ∧ byD0.length = G.m ∧
        pos2_0.length = G.n + 1 ∧ outE0.length = G.m ∧
        G.m < 2 ^ w ∧ 2 * G.n + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list esrc (edgeSrcList D) * Assn.list nd (nestingDepthList D) *
      Assn.list perm0 p0 * Assn.list cnt1 (List.replicate (2 * G.n + 1) 0) *
      Assn.list pos1 pos1_0 * Assn.list byDepth byD0 *
      Assn.list outOff (List.replicate (G.n + 1) 0) * Assn.list pos2 pos2_0 *
      Assn.list outE outE0
  post := fun ⟨G, D, _, _, _, _, _⟩ args v =>
    ⨆ (esrc : ℕ) (nd : ℕ) (perm0 : ℕ) (cnt1 : ℕ) (pos1 : ℕ) (byDepth : ℕ)
      (outOff : ℕ) (pos2 : ℕ) (outE : ℕ),
      ⌜args = [esrc, nd, perm0, cnt1, pos1, byDepth, outOff, pos2, outE, G.n, G.m] ∧ v = 0⌝ *
      Assn.list esrc (edgeSrcList D) * Assn.list nd (nestingDepthList D) *
      Assn.list perm0 (List.range G.m) *
      Assn.list cnt1 (boffsets (List.range G.m) (nestingDepthList D) (2 * G.n)) *
      Assn.list pos1 (bposList (List.range G.m) (nestingDepthList D) (2 * G.n) G.m) *
      Assn.list byDepth (edgesByDepth D) *
      Assn.list outOff (outSortedOffsets D) *
      Assn.list pos2 (bposList (edgesByDepth D) (edgeSrcList D) G.n G.m) *
      Assn.list outE (outSortedEdges D)

/-- Explicit linear cost of `sortOutEdges`. -/
def sortOutEdgesCost (n m : ℕ) : ℕ := 250 * m + 150 * n + 450

theorem sortOutEdges_meets {w : ℕ} {p : Program} {f fillRngP bgP : ℕ}
    (hp : p.procs[f]? = some (sortOutEdges fillRngP bgP))
    (hfill : Meets w p fillRngP ((fillRangeSpec w).withCost fun xs _ => 15 * xs.length + 12))
    (hbg : Meets w p bgP ((bucketGroupSpec w).withCost fun x _ =>
      bucketGroupCost x.1.length x.2.2.2.2)) :
    Meets w p f ((sortOutEdgesSpec w).withCost fun x _ => sortOutEdgesCost x.1.n x.1.m) := by
  sep_enter ⟨G, D, p0, pos1_0, byD0, pos2_0, outE0⟩ with hG hp0 hpos1 hbyD hpos2 houtE hmlt hnlt hw
  have hkeys1 : ∀ x ∈ List.range G.m,
      x < (nestingDepthList D).length ∧ (nestingDepthList D).getD x 0 < 2 * G.n := by
    intro x hx
    have hx_lt : x < G.m := List.mem_range.mp hx
    refine ⟨by rw [length_nestingDepthList]; exact hx_lt, ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [length_nestingDepthList]; exact hx_lt)]
    simp [nestingDepthList, D.nestingDepth_lt hG hx_lt]
  have hperm1 : (edgesByDepth D).Perm (List.range G.m) :=
    btargets_perm fun x hx => (hkeys1 x hx).2
  have hlen1 : (edgesByDepth D).length = G.m := by
    simpa using hperm1.length_eq
  have hkeys2 : ∀ x ∈ edgesByDepth D,
      x < (edgeSrcList D).length ∧ (edgeSrcList D).getD x 0 < G.n := by
    intro x hx
    have hx_lt : x < G.m := List.mem_range.mp (hperm1.mem_iff.mp hx)
    refine ⟨by rw [length_edgeSrcList]; exact hx_lt, ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [length_edgeSrcList]; exact hx_lt)]
    simp [edgeSrcList, (D.edge_lt hG hx_lt).1]
  sep_step -- fillRngP(perm0, m)
  sep_step from (List.range G.m, nestingDepthList D, pos1_0, byD0, 2 * G.n)
  sep_step from (edgesByDepth D, edgeSrcList D, pos2_0, outE0, G.n)
  sep_run
  simp only [sortOutEdgesCost, bucketGroupCost, hp0, hlen1, List.length_range]
  push_cast; wr_omega

/-- Module of Pass 1B + 1C procedures (`initLowpts`, `scanChildLowpts`, `propLowpts`,
`computeNestingDepth`, `sortOutEdges`). -/
def lowptMod : Module String :=
  ⟨[("initLowpts", fun _ => initLowpts),
    ("scanChildLowpts", fun _ => scanChildLowpts),
    ("propLowpts", fun idx => propLowpts (idx "scanChildLowpts")),
    ("computeNestingDepth", fun _ => computeNestingDepth),
    ("sortOutEdges", fun idx => sortOutEdges (idx "fillRange") (idx "bucketGroup"))]⟩

end MinorDecomp.Planarity
