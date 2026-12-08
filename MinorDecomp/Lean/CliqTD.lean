module

public import MinorDecomp.Lean.CliqTDMath
public import MinorDecomp.Lean.Centroid
import MinorDecomp.Wram.FastArithHook

/-!
# Finding a bag that contains a given set (Korhonen, Lemma 3.16)

Korhonen, *Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree
Decompositions, and More*, arXiv:2411.02658v1, Lemma 3.16 (`lem:cliqtdds`):

> There is a data structure that is initialized with a tree decomposition `T = (T, bag)` of a
> graph `G` in time `O(‖T‖)`, and supports a query, where given a set of vertices `W ⊆ V(G)` such
> that there exists `t ∈ V(T)` with `W ⊆ bag(t)`, returns such `t` in `O(|W|)` time.

The tree `D.tree` is stored as adjacency arrays `Assn.adj o b D.k Tadj` (as for the centroid
program), and the bags as adjacency arrays `Assn.adj bo bb D.k (cliqBags D)`, the bag of node `t`
being the list `D.bags[t]`.

* `cliqInit` roots the tree at `0` by breadth-first search (`centroidBfs`), which gives the order
  `ord`, and then fills the array `top` of first places (`CliqTDMath.lean`). It takes
  `O(G.n + D.k + Σ_t |D.bags[t]|)` steps. Since the bags cover the vertices, this is `O(‖T‖)`.
* `cliqQuery` returns `ord[m]` for the largest `m = top[v]` over `v ∈ W`, in `O(|W| + 1)` steps.
  Its specification states the answer of the lemma: when some bag contains `W`, the returned
  node's bag contains `W` (`cliq_query_correct`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The bags of `D` as an adjacency function: the bag of node `t` is the list `D.bags[t]`. -/
def cliqBags (D : TreeDecomp) (t : ℕ) : List ℕ := D.bags.getD t []

lemma mem_cliqBags_iff (D : TreeDecomp) (t v : ℕ) : v ∈ cliqBags D t ↔ v ∈ D.bag t := by
  simp [cliqBags, TreeDecomp.bag]

/-- The data kept by the structure: `ord` is a breadth-first order of the tree from `0`, and
`top[v]` is the first place of `ord` whose bag contains `v`, for every vertex `v`. -/
structure CliqData (G : Graph) (D : TreeDecomp) (ord top : List ℕ) : Prop where
  rooted : ∃ par, RootedOrder D ord par
  len_top : top.length = G.n
  first : ∀ v < G.n, IsFirstIdx D ord v (top.getD v 0)

/-! ## One row: record a place for the vertices of one bag -/

wram_def cliqInitRow (bo, bb, topP, k, t, i) {
  lo := mem[bo + t]
  hi := mem[bo + t + 1]
  for j in lo .. hi {
    v := mem[bb + j]
    if mem[topP + v] == k {
      mem[topP + v] := i
    }
  }
  return 0
}

/-- `cliqInitRow` records the place `i` for each vertex of the bag of node `t` that has no place
yet. -/
def cliqInitRowSpec : Spec (ℕ × (ℕ → List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (k, bags, top, t, i) args => ⨆ (bo : ℕ) (bb : ℕ) (topP : ℕ),
    ⌜args = [bo, bb, topP, k, t, i] ∧ t < k ∧ i ≠ k ∧ ∀ v ∈ bags t, v < top.length⌝ *
    Assn.adj bo bb k bags * Assn.list topP top
  post := fun (k, bags, top, t, i) args r => ⨆ (bo : ℕ) (bb : ℕ) (topP : ℕ),
    ⌜args = [bo, bb, topP, k, t, i] ∧ r = 0⌝ *
    Assn.adj bo bb k bags * Assn.list topP (cliqTopRow k i top (bags t))

lemma cliqTopRow_take_succ (k i : ℕ) (top vs : List ℕ) {r : ℕ} (hr : r < vs.length) :
    cliqTopRow k i top (vs.take (r + 1)) =
      cliqTopStep k i (cliqTopRow k i top (vs.take r)) (vs.getD r 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, cliqTopRow_concat,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]

theorem cliqInitRow_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some cliqInitRow) :
    Meets w p f (cliqInitRowSpec.withCost fun x _ => 35 * (x.2.1 x.2.2.2.1).length + 30) := by
  sep_enter ⟨k, bags, top, t, i⟩
  sep_apply (adj_eq bo bb k bags).symm
  have hlo := length_offsets k bags
  have hO0 : (offsets k bags)[t]'(by wr_omega) = start bags t := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD bags (by wr_omega)]
  have hO1 : (offsets k bags)[t + 1]'(by wr_omega) = start bags t + (bags t).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD bags (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have hS0 : cliqTopRow k i top ((bags t).take (start bags t - start bags t)) = top := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_apply (congrArg (Assn.list topP) hS0).symm
  sep_for (fun j (v : ℕ) => ⟨[bo, bb, topP, k, t, i, start bags t, start bags t + (bags t).length,
      j, v], start bags t ≤ j,
    25 * (start bags t + (bags t).length - j) + 5,
    [Assn.list bo (offsets k bags), Assn.list bb (targets k bags),
      Assn.list topP (cliqTopRow k i top ((bags t).take (j - start bags t)))]⟩) with v
  · obtain ⟨r, rfl⟩ : ∃ r, j = start bags t + r := ⟨j - start bags t, by wr_omega⟩
    have hr : r < (bags t).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show start bags t + r + 1 - start bags t = r + 1 by wr_omega,
      cliqTopRow_take_succ k i top _ hr]
    have hlt := length_targets k bags
    have hsu := start_succ bags t
    have hsn := start_mono bags (show t + 1 ≤ k by wr_omega)
    have hT : (targets k bags)[start bags t + r]'(by wr_omega) = (bags t).getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD h hr]
    have hvmem : (bags t).getD r 0 ∈ bags t := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
      exact List.getElem_mem hr
    generalize hT' : cliqTopRow k i top ((bags t).take r) = T' at *
    have hTl : T'.length = top.length := by rw [← hT', length_cliqTopRow]
    have hv : (bags t).getD r 0 < T'.length := hTl ▸ h_2 _ hvmem
    have hget : T'[(bags t).getD r 0]'hv = T'.getD ((bags t).getD r 0) 0 :=
      (List.getD_eq_getElem T' 0 hv).symm
    sep_step
    rw [hT] at hv_1
    subst hv_1
    sep_step
    · have hc : T'.getD ((bags t).getD r 0) 0 = k := hget ▸ hcond
      unfold cliqTopStep
      rw [ite_eq_left hc]
      sep_run
    · have hc : T'.getD ((bags t).getD r 0) 0 ≠ k := hget ▸ hcond
      unfold cliqTopStep
      rw [ite_eq_right hc]
      sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_run
    rw [← adj_eq]
    sep_entail

/-! ## Building the structure -/

wram_def cliqInit (bfsP fillP rowP : ℕ) (o, b, k, bo, bb, n, h) {
  x := bfsP(o, b, k, h + k, h)
  x := fillP(h + k + k, n, k)
  for i in 0 .. k {
    t := mem[h + i]
    x := rowP(bo, bb, h + k + k, k, t, i)
  }
  return 0
}

/-- Input of `cliqInit`: the graph, its tree decomposition, and the adjacency function of the
tree. -/
structure CliqInitIn where
  G : Graph
  D : TreeDecomp
  Tadj : ℕ → List ℕ
  r : ℕ

/-- **Korhonen, Lemma 3.16, initialization.** Given a tree decomposition `D` of `G` whose tree is
stored as `Assn.adj o b D.k Tadj` and whose bags are stored as `Assn.adj bo bb D.k (cliqBags D)`,
and `2 * D.k + G.n` free words at `h`, `cliqInit` writes `ord` at `h`, the parent array at
`h + D.k`, and `top` at `h + 2 * D.k`, with `CliqData G D ord top`. -/
def cliqInitSpec (w : ℕ) : Spec CliqInitIn where
  pre := fun x args => ⨆ (o : ℕ) (b : ℕ) (bo : ℕ) (bb : ℕ) (h : ℕ),
    ⌜args = [o, b, x.D.k, bo, bb, x.G.n, h] ∧ x.D.IsTreeDecomposition x.G ∧
      TreeAdj x.D x.Tadj ∧ 1 < 2 ^ w ∧ h + x.D.k + x.D.k + x.G.n < 2 ^ w⌝ *
    Assn.adj o b x.D.k x.Tadj * Assn.adj bo bb x.D.k (cliqBags x.D) *
    Assn.tank h (x.D.k + x.D.k + x.G.n + x.r)
  post := fun x args r => ⨆ (o : ℕ) (b : ℕ) (bo : ℕ) (bb : ℕ) (h : ℕ)
      (ord : List ℕ) (par : List ℕ) (top : List ℕ),
    ⌜args = [o, b, x.D.k, bo, bb, x.G.n, h] ∧ r = 0 ∧ RootedOrder x.D ord par ∧
      CliqData x.G x.D ord top⌝ *
    Assn.adj o b x.D.k x.Tadj * Assn.adj bo bb x.D.k (cliqBags x.D) *
    Assn.list h ord * Assn.list (h + x.D.k) par * Assn.list (h + x.D.k + x.D.k) top *
    Assn.tank (h + x.D.k + x.D.k + x.G.n) x.r

/-- The cost of `cliqInit`. -/
def cliqInitCost (n k bagWords : ℕ) : ℕ := 14 * n + 270 * k + 35 * bagWords + 110

private lemma tank_split_cliq (h k n r : ℕ) :
    Assn.tank h (k + k + n + r) ≤
      Assn.list h (List.replicate k 0) *
      Assn.list (h + k) (List.replicate k 0) *
      Assn.list (h + k + k) (List.replicate n 0) *
      Assn.tank (h + k + k + n) r * Assn.gc := by
  refine le_trans (Assn.tank_take h (k + k + n) r) (le_of_eq ?_)
  rw [list_replicate_split h (k + k) n, list_replicate_split h k k]
  simp only [mul_assoc, Nat.add_assoc]

/-- A breadth-first order lists every node once, so summing over it sums over all nodes. -/
lemma RootedOrder.sum_map_eq_start {D : TreeDecomp} {ord par : List ℕ} (hR : RootedOrder D ord par)
    (bags : ℕ → List ℕ) :
    (ord.map fun t => (bags t).length).sum = start bags D.k := by
  have hperm : ord.Perm (List.range D.k) := by
    rw [List.perm_ext_iff_of_nodup hR.ord_nodup List.nodup_range]
    intro x
    rw [List.mem_range]
    exact ⟨hR.ord_lt x, fun hx => hR.mem_ord ⟨x, hx⟩⟩
  rw [(hperm.map _).sum_eq]
  rfl

/-- The vertices whose first places are all recorded after the last row. -/
lemma cliqTop_isFirstIdx {G : Graph} {D : TreeDecomp} {ord par : List ℕ}
    (hD : D.IsTreeDecomposition G) (hR : RootedOrder D ord par) {v : ℕ} (hv : v < G.n) :
    IsFirstIdx D ord v ((cliqTop D.k G.n ord (cliqBags D) D.k).getD v 0) := by
  rcases cliqTop_getD (ord := ord) (bags := cliqBags D) (le_refl D.k) hv with
    ⟨_, hno⟩ | ⟨hlt, hmem, hfirst⟩
  · exfalso
    obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 v hv
    have := hno (ord.idxOf t.1) (hR.idxOf_lt t)
    rw [hR.getD_idxOf t, mem_cliqBags_iff] at this
    exact this ht
  · refine ⟨hlt, (mem_cliqBags_iff D _ v).mp hmem, fun j hj => ?_⟩
    rw [← mem_cliqBags_iff]
    exact hfirst j hj

theorem cliqInit_meets {w : ℕ} {p : Program} {f bfsP fillP rowP : ℕ}
    (hp : p.procs[f]? = some (cliqInit bfsP fillP rowP))
    (hbfs : Meets w p bfsP ((centroidBfsSpec w).withCost fun x _ =>
      centroidBfsCost x.1.k (start x.2 x.1.k)))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hrow : Meets w p rowP
      (cliqInitRowSpec.withCost fun x _ => 35 * (x.2.1 x.2.2.2.1).length + 30)) :
    Meets w p f ((cliqInitSpec w).withCost fun x _ =>
      cliqInitCost x.G.n x.D.k (start (cliqBags x.D) x.D.k)) := by
  sep_enter x with hD hadj hw hfit
  have hT := hD.2.2.1
  have hstart : start x.Tadj x.D.k ≤ 2 * x.D.k := hadj.start_le hT
  sep_apply tank_split_cliq h x.D.k x.G.n x.r
  sep_step from (x.D, x.Tadj) with hR
  sep_step from (List.replicate x.G.n 0, x.D.k)
  have hbag_lt : ∀ t < x.D.k, ∀ v ∈ cliqBags x.D t, v < x.G.n := fun t ht v hv =>
    hD.2.2.2.2.1 ⟨t, ht⟩ v ((mem_cliqBags_iff x.D t v).mp hv)
  have hord_len := hR.ord_len
  let rowSum : ℕ → ℕ := fun i => ((ord.take i).map fun t => (cliqBags x.D t).length).sum
  have hfull : List.take x.D.k ord = ord := List.take_of_length_le (by wr_omega)
  have hsum_total : rowSum x.D.k = start (cliqBags x.D) x.D.k := by
    simp only [rowSum]
    rw [hfull]
    exact hR.sum_map_eq_start _
  have hsum_le : ∀ i, rowSum i ≤ start (cliqBags x.D) x.D.k := fun i => by
    rw [← hsum_total]
    simp only [rowSum]
    rw [hfull]
    exact ((List.take_sublist i ord).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  sep_for (fun i (t : ℕ) => ⟨[o, b, x.D.k, bo, bb, x.G.n, h, 0, i, t], i ≤ x.D.k,
    35 * (start (cliqBags x.D) x.D.k - rowSum i) + 70 * (x.D.k - i) + 5,
    [Assn.adj o b x.D.k x.Tadj, Assn.adj bo bb x.D.k (cliqBags x.D), Assn.list h ord,
      Assn.list (h + x.D.k) par,
      Assn.list (h + x.D.k + x.D.k) (cliqTop x.D.k x.G.n ord (cliqBags x.D) i),
      Assn.tank (h + x.D.k + x.D.k + x.G.n) x.r]⟩) with t
  · have hti : ord.getD i 0 < x.D.k := hR.getD_lt hhi
    have hord_el : ord[i]'(by wr_omega) = ord.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega), Option.getD_some]
    have hsucc : rowSum (i + 1) = rowSum i + (cliqBags x.D (ord.getD i 0)).length := by
      simp only [rowSum]
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hord_el]
    have hle := hsum_le (i + 1)
    have hlenT := length_cliqTop x.D.k x.G.n ord (cliqBags x.D) i
    sep_step
    sep_step from (x.D.k, cliqBags x.D, cliqTop x.D.k x.G.n ord (cliqBags x.D) i, ord.getD i 0, i)
    all_goals try (exact fun v hv => by rw [hlenT]; exact hbag_lt _ hti v hv)
    rw [cliqTop_succ]
  · sep_run
    exact ⟨⟨par, hR⟩, length_cliqTop _ _ _ _ _, fun v hv => cliqTop_isFirstIdx hD hR hv⟩
  all_goals first
    | (simp [cliqTop_zero]; done)
    | (have h0 : rowSum 0 = 0 := by simp [rowSum]
       rw [h0]
       simp only [cliqInitCost, centroidBfsCost, List.length_replicate]
       push_cast
       wr_omega)

/-! ## The query -/

wram_def cliqQuery (topP, ordP, wP, len) {
  best := 0
  for j in 0 .. len {
    v := mem[wP + j]
    x := mem[topP + v]
    if best < x {
      best := x
    }
  }
  r := mem[ordP + best]
  return r
}

/-- **Korhonen, Lemma 3.16, the query.** Given the data of `cliqInit` and a list `W` of vertices
at `wP`, `cliqQuery` returns a node `r < D.k` such that, whenever some bag of `D` contains `W`,
the bag of `r` contains `W`. -/
def cliqQuerySpec (w : ℕ) : Spec (Graph × TreeDecomp × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, D, ord, top, W) args => ⨆ (topP : ℕ) (ordP : ℕ) (wP : ℕ),
    ⌜args = [topP, ordP, wP, W.length] ∧ D.IsTreeDecomposition G ∧ CliqData G D ord top ∧
      (∀ v ∈ W, v < G.n) ∧ 1 < 2 ^ w⌝ *
    Assn.list topP top * Assn.list ordP ord * Assn.list wP W
  post := fun (_G, D, ord, top, W) args r => ⨆ (topP : ℕ) (ordP : ℕ) (wP : ℕ),
    ⌜args = [topP, ordP, wP, W.length] ∧ r < D.k ∧
      ∀ t : Fin D.k, (∀ v ∈ W, v ∈ D.bag t) → ∀ v ∈ W, v ∈ D.bag r⌝ *
    Assn.list topP top * Assn.list ordP ord * Assn.list wP W

lemma cliqMaxIdx_take_succ (top W : List ℕ) {j : ℕ} (hj : j < W.length) :
    cliqMaxIdx top (W.take (j + 1)) =
      if cliqMaxIdx top (W.take j) < top.getD (W.getD j 0) 0 then top.getD (W.getD j 0) 0
      else cliqMaxIdx top (W.take j) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  unfold cliqMaxIdx
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD (l := W),
    List.getElem?_eq_getElem hj, Option.getD_some]
  split_ifs with h
  · exact max_eq_right h.le
  · exact max_eq_left (Nat.le_of_not_lt h)

theorem cliqQuery_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some cliqQuery) :
    Meets w p f ((cliqQuerySpec w).withCost fun x _ => 30 * x.2.2.2.2.length + 25) := by
  sep_enter ⟨G, D, ord, top, W⟩ with hD hC hW hw
  obtain ⟨par, hR⟩ := hC.rooted
  have hT := hD.2.2.1
  have hk : 0 < D.k := RootedOrder.k_pos hT
  have htop_lt : ∀ v ∈ W, top.getD v 0 < D.k := fun v hv => (hC.first v (hW v hv)).1
  sep_step
  sep_for (fun j (s : ℕ × ℕ) => ⟨[topP, ordP, wP, W.length, cliqMaxIdx top (W.take j), j,
      s.1, s.2, 0], j ≤ W.length,
    20 * (W.length - j) + 10,
    [Assn.list topP top, Assn.list ordP ord, Assn.list wP W]⟩) with ⟨v0, x0⟩
  · have hWj : W[j]'hhi = W.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhi, Option.getD_some]
    have hvmem : W.getD j 0 ∈ W := by rw [← hWj]; exact List.getElem_mem hhi
    have hv_lt : W.getD j 0 < top.length := hC.len_top ▸ hW _ hvmem
    have hvl : W[j]'hhi < top.length := by rw [hWj]; exact hv_lt
    have hget : top[W[j]'hhi]'hvl = top.getD (W.getD j 0) 0 := by
      rw [← hWj]; exact (List.getD_eq_getElem _ _ _).symm
    sep_step
    sep_step
    subst_vars
    sep_step
    · have hc : cliqMaxIdx top (W.take j) < top.getD (W.getD j 0) 0 := hget ▸ hcond
      rw [cliqMaxIdx_take_succ top W hhi, ite_eq_left hc]
      sep_run
    · have hc : ¬ cliqMaxIdx top (W.take j) < top.getD (W.getD j 0) 0 :=
        hget ▸ Nat.not_lt.mpr hcond
      rw [cliqMaxIdx_take_succ top W hhi, ite_eq_right hc]
      sep_run
  · rw [List.take_length]
    have hm_lt : cliqMaxIdx top W < D.k := cliqMaxIdx_lt hk htop_lt
    have hord_el : ord[cliqMaxIdx top W]'(by rw [hR.ord_len]; exact hm_lt) =
        ord.getD (cliqMaxIdx top W) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hR.ord_len]; exact hm_lt),
        Option.getD_some]
    have hm_lt2 : cliqMaxIdx top W < ord.length := by rw [hR.ord_len]; exact hm_lt
    have hr1 : ord[cliqMaxIdx top W]'hm_lt2 < D.k := hord_el ▸ hR.getD_lt hm_lt
    have hr2 : ∀ t : Fin D.k, (∀ v ∈ W, v ∈ D.bag t) → ∀ v ∈ W,
        v ∈ D.bag (ord[cliqMaxIdx top W]'hm_lt2) := fun t hWt =>
      hord_el ▸ cliq_query_correct hD hR hC.first hWt
    sep_step
    sep_run

end MinorDecomp
