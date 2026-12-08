module

public import MinorDecomp.Lean.CentroidMath
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time weighted centroid on a Word RAM (`centroidMod`)

This file implements and verifies the linear-time weighted centroid algorithm of Section 5
("A linkage condition on the bags") of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

> Assign each vertex's weight to one bag containing it. From any tree node move into a branch
> carrying more than half the total weight while one exists. Such a move cannot reverse. At the
> resulting centroid, every graph component outside its bag occurs in one tree branch and has at
> most half the total weight. Subtree sums find a centroid in linear time.

## Algorithm overview
Given a tree decomposition `D` (with `k = D.k ≥ 1` nodes represented by adjacency arrays
`Assn.adj o b k Tadj`), an owner array `ownL` mapping each vertex `v < G.n` to a bag index
`(owner v).1 < k`, a weight array `wtL` of vertex weights `wt v`, and `3 * k` scratch cells from
the tank at `h`:

1. `centroidBagWt`: accumulate bag weights `sub[t] = ∑_{owner v = t} wt v` in `O(n + 1)` time.
2. `centroidBfs` + `centroidBfsScan`: BFS from node `0` to compute the parent array `par` at
   `h + k` and topological discovery order `ord` at `h + 2 * k` in `O(k)` time.
3. `centroidSubtreeSums`: scan `ord` from `k - 1` down to `1`, adding `sub[u]` into `sub[par[u]]`,
   leaving `sub[0] = total` and `sub[u] = D.branchWeight G owner wt (par u) u` for every `u ≠ 0`,
   in `O(k)` time.
4. `centroidWalk` + `centroidStep`: start at `c := 0` and repeatedly move to a child `u ≠ par[c]`
   with `2 * sub[u] > total` while one exists. Because every move strictly advances `ord.idxOf c`,
   no node is visited twice and the total work across all moves is `O(k)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pass 1: Accumulate bag weights -/

wram_def centroidBagWt (ownPtr, wtPtr, n, subPtr) {
  for v in 0 .. n {
    t := mem[ownPtr + v]
    mem[subPtr + t] := mem[subPtr + t] + mem[wtPtr + v]
  }
  return 0
}

/-- Input bundle for `centroidBagWt`. -/
structure BagWtArg where
  G : Graph
  D : TreeDecomp
  owner : ℕ → Fin D.k
  wt : ℕ → ℕ
  ownL : List ℕ
  wtL : List ℕ

/-- Accumulate vertex weights into `k` initially-zero bag accumulators at `subPtr`. -/
def centroidBagWtSpec (w : ℕ) : Spec BagWtArg where
  pre := fun x args => ⨆ (ownPtr : ℕ) (wtPtr : ℕ) (subPtr : ℕ),
    ⌜args = [ownPtr, wtPtr, x.G.n, subPtr] ∧
      x.ownL.length = x.G.n ∧ x.wtL.length = x.G.n ∧
      (∀ v < x.G.n, x.ownL.getD v 0 = (x.owner v).1 ∧ x.wtL.getD v 0 = x.wt v) ∧
      1 < 2 ^ w ∧ totalWt x.G x.wt < 2 ^ w⌝ *
    Assn.list ownPtr x.ownL * Assn.list wtPtr x.wtL * Assn.list subPtr (List.replicate x.D.k 0)
  post := fun x args r => ⨆ (ownPtr : ℕ) (wtPtr : ℕ) (subPtr : ℕ),
    ⌜args = [ownPtr, wtPtr, x.G.n, subPtr] ∧ r = 0⌝ *
    Assn.list ownPtr x.ownL * Assn.list wtPtr x.wtL *
    Assn.list subPtr (bagWtList x.D x.owner x.wt x.G.n)

theorem centroidBagWt_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some centroidBagWt) :
    Meets w p f ((centroidBagWtSpec w).withCost fun x _ => 35 * x.G.n + 15) := by
  sep_enter x
  sep_apply (congrArg (Assn.list subPtr) (bagWtList_zero x.D x.owner x.wt)).symm
  sep_for (fun v (t : ℕ) => ⟨[ownPtr, wtPtr, x.G.n, subPtr, v, t], v ≤ x.G.n,
    24 * (x.G.n - v) + 5,
    [Assn.list ownPtr x.ownL, Assn.list wtPtr x.wtL,
      Assn.list subPtr (bagWtList x.D x.owner x.wt v)]⟩) with t
  · obtain ⟨hown_v, hwt_v⟩ := h_2 v hhi
    have hown_el : x.ownL[v]'(by wr_omega) = (x.owner v).1 := by
      rw [← hown_v, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega), Option.getD_some]
    have hwt_el : x.wtL[v]'(by wr_omega) = x.wt v := by
      rw [← hwt_v, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega), Option.getD_some]
    have hblen := length_bagWtList x.D x.owner x.wt v
    have hlt_k : (x.owner v).1 < x.D.k := (x.owner v).2
    have hsub_el : (bagWtList x.D x.owner x.wt v)[(x.owner v).1]'(by wr_omega) =
        bagWt v x.D x.owner x.wt (x.owner v).1 :=
      bagWtList_getElem x.D x.owner x.wt v (by wr_omega)
    have hfit : bagWt v x.D x.owner x.wt (x.owner v).1 + x.wt v < 2 ^ w := by
      have h1 : bagWt v x.D x.owner x.wt (x.owner v).1 + x.wt v =
          bagWt (v + 1) x.D x.owner x.wt (x.owner v).1 := by
        rw [bagWt_succ, if_pos rfl]
      have h2 := bagWt_mono (by wr_omega : v + 1 ≤ x.G.n) x.D x.owner x.wt (x.owner v).1
      have h3 := bagWt_le_total x.G x.D x.owner x.wt (x.owner v).1
      wr_omega
    sep_step with ht_eq
    rw [hown_el] at ht_eq
    subst ht_eq
    sep_run
    · rw [hsub_el, hwt_el]; exact bagWtList_succ x.D x.owner x.wt v
  · sep_run

/-! ## Pass 2: Root the tree at `0` by BFS -/

wram_def centroidBfsScan (o, b, k, parPtr, ordPtr, u, tl) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  for j in lo .. hi {
    v := mem[b + j]
    if mem[parPtr + v] == k {
      mem[parPtr + v] := u
      mem[ordPtr + tl] := v
      tl := tl + 1
    }
  }
  return tl
}

/-- Scan neighbours of `u`, setting `par[v] := u` and appending `v` to `ord` for each unvisited
neighbour `v` (where `par[v] = k`). -/
def centroidBfsScanSpec : Spec (ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ) where
  pre := fun (k, Tadj, P, Qs, u) args => ⨆ (o : ℕ) (b : ℕ) (parPtr : ℕ) (ordPtr : ℕ),
    ⌜args = [o, b, k, parPtr, ordPtr, u, Qs.length] ∧ u < k ∧
      (∀ x < k, ∀ v ∈ Tadj x, v < k) ∧ TGood k P Qs⌝ *
    Assn.adj o b k Tadj * Assn.list parPtr P * Assn.list ordPtr (qcells k Qs)
  post := fun (k, Tadj, P, Qs, u) args tl' => ⨆ (o : ℕ) (b : ℕ) (parPtr : ℕ) (ordPtr : ℕ),
    ⌜args = [o, b, k, parPtr, ordPtr, u, Qs.length] ∧
      tl' = (tscan k u (P, Qs) (Tadj u)).2.length⌝ *
    Assn.adj o b k Tadj * Assn.list parPtr (tscan k u (P, Qs) (Tadj u)).1 *
    Assn.list ordPtr (qcells k (tscan k u (P, Qs) (Tadj u)).2)

theorem centroidBfsScan_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some centroidBfsScan) :
    Meets w p f (centroidBfsScanSpec.withCost fun x _ => 45 * (x.2.1 x.2.2.2.2).length + 35) := by
  sep_enter ⟨k, Tadj, P, Qs, u⟩
  sep_apply (adj_eq o b k Tadj).symm
  have hlo := length_offsets k Tadj
  have hP := h_2.len
  have hO0 : (offsets k Tadj)[u]'(by wr_omega) = start Tadj u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD Tadj (by wr_omega)]
  have hO1 : (offsets k Tadj)[u + 1]'(by wr_omega) = start Tadj u + (Tadj u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD Tadj (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have hS0 : tscan k u (P, Qs) ((Tadj u).take (start Tadj u - start Tadj u)) = (P, Qs) := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_apply (congrArg (fun S => Assn.list parPtr S.1) hS0).symm
  sep_apply (congrArg (fun S => Assn.list ordPtr (qcells k S.2)) hS0).symm
  have hS0' : Qs.length = (tscan k u (P, Qs)
      ((Tadj u).take (start Tadj u - start Tadj u))).2.length := by rw [hS0]
  rw [hS0']
  sep_for (fun j (v : ℕ) => ⟨[o, b, k, parPtr, ordPtr, u,
      (tscan k u (P, Qs) ((Tadj u).take (j - start Tadj u))).2.length,
      start Tadj u, start Tadj u + (Tadj u).length, j, v], start Tadj u ≤ j,
    35 * (start Tadj u + (Tadj u).length - j) + 5,
    [Assn.list o (offsets k Tadj), Assn.list b (targets k Tadj),
      Assn.list parPtr (tscan k u (P, Qs) ((Tadj u).take (j - start Tadj u))).1,
      Assn.list ordPtr (qcells k (tscan k u (P, Qs) ((Tadj u).take (j - start Tadj u))).2)]⟩) with v
  · obtain ⟨r, rfl⟩ : ∃ r, j = start Tadj u + r := ⟨j - start Tadj u, by wr_omega⟩
    have hr : r < (Tadj u).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show start Tadj u + r + 1 - start Tadj u = r + 1 by wr_omega, tscan_take_succ hr]
    have hsub : ∀ x ∈ (Tadj u).take r, x < k := fun x hx => h_1 u h x (List.mem_of_mem_take hx)
    have hgS := (tscan_spec h hsub h_2).1
    generalize tscan k u (P, Qs) ((Tadj u).take r) = S at hgS ⊢
    obtain ⟨P', Q'⟩ := S
    simp only at hgS ⊢
    have hlt := length_targets k Tadj
    have hsu := start_succ Tadj u
    have hsn := start_mono Tadj (show u + 1 ≤ k by wr_omega)
    have hT : (targets k Tadj)[start Tadj u + r]'(by wr_omega) = (Tadj u).getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD h hr]
    have hv : (Tadj u).getD r 0 < k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
      exact h_1 u h _ (List.getElem_mem hr)
    have hP' := hgS.len
    have hql := length_qcells k Q'
    have hget : P'[(Tadj u).getD r 0]'(by wr_omega) = P'.getD ((Tadj u).getD r 0) 0 := by
      symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega), Option.getD_some]
    sep_step
    rw [hT] at hv_1
    subst hv_1
    sep_step
    · have hc : P'.getD ((Tadj u).getD r 0) 0 = k := hget ▸ hcond
      have hQ := hgS.length_lt hv hc
      rw [trelax_pos hc]
      sep_run
      exact qcells_append k Q' _
    · have hc : P'.getD ((Tadj u).getD r 0) 0 ≠ k := hget ▸ hcond
      rw [trelax_neg hc]
      sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_run
    rw [← adj_eq]
    sep_entail

wram_def centroidBfs (scanP : ℕ) (o, b, k, parPtr, ordPtr) {
  for i in 0 .. k {
    mem[parPtr + i] := k
  }
  mem[parPtr + 0] := 0
  mem[ordPtr + 0] := 0
  hd := 0
  tl := 1
  while hd < tl {
    u := mem[ordPtr + hd]
    hd := hd + 1
    tl := scanP(o, b, k, parPtr, ordPtr, u, tl)
  }
  return 0
}

/-- Root the tree `D.tree` at `0` by BFS, writing `par` at `parPtr` and `ord` at `ordPtr`. -/
def centroidBfsSpec (w : ℕ) : Spec (TreeDecomp × (ℕ → List ℕ)) where
  pre := fun (D, Tadj) args => ⨆ (o : ℕ) (b : ℕ) (parPtr : ℕ) (ordPtr : ℕ),
    ⌜args = [o, b, D.k, parPtr, ordPtr] ∧ D.tree.IsTree ∧ TreeAdj D Tadj ∧ 1 < 2 ^ w⌝ *
    Assn.adj o b D.k Tadj * Assn.list parPtr (List.replicate D.k 0) *
    Assn.list ordPtr (List.replicate D.k 0)
  post := fun (D, Tadj) args r => ⨆ (o : ℕ) (b : ℕ) (parPtr : ℕ) (ordPtr : ℕ)
      (ord : List ℕ) (par : List ℕ),
    ⌜args = [o, b, D.k, parPtr, ordPtr] ∧ r = 0 ∧ RootedOrder D ord par⌝ *
    Assn.adj o b D.k Tadj * Assn.list parPtr par * Assn.list ordPtr ord

/-- The cost of `centroidBfs`. -/
def centroidBfsCost (k m : ℕ) : ℕ := 100 * k + 45 * m + 65

theorem centroidBfs_meets {w : ℕ} {p : Program} {f scanP : ℕ}
    (hp : p.procs[f]? = some (centroidBfs scanP))
    (hscan : Meets w p scanP
      (centroidBfsScanSpec.withCost fun x _ => 45 * (x.2.1 x.2.2.2.2).length + 35)) :
    Meets w p f ((centroidBfsSpec w).withCost fun x _ =>
      centroidBfsCost x.1.k (start x.2 x.1.k)) := by
  sep_enter ⟨D, Tadj⟩
  have hk_pos : 0 < D.k := RootedOrder.k_pos h
  sep_apply (congrArg (Assn.list parPtr) (fillD_zero D.k)).symm
  sep_apply (congrArg (Assn.list ordPtr) (qcells_nil D.k)).symm
  have hq0 := length_qcells D.k []
  have hf0 := length_fillD D.k 0
  sep_for fun i => ⟨[o, b, D.k, parPtr, ordPtr, i, 0, 0, 0],
    i ≤ D.k ∧ (fillD D.k i).length = D.k,
    20 * (D.k - i) + (70 * D.k + 45 * start Tadj D.k + 45),
    [Assn.adj o b D.k Tadj, Assn.list parPtr (fillD D.k i),
      Assn.list ordPtr (qcells D.k [])]⟩
  · sep_run
    · exact fillD_succ D.k i
    · exact length_fillD D.k _
  · sep_step
    rw [fillD_set D.k 0]
    sep_step
    have hQ1 := qcells_append D.k [] 0
    simp only [List.length_nil, List.nil_append] at hQ1
    rw [hQ1]
    sep_step
    sep_step
    have hinit := tbfsInv_init (D := D) Tadj hk_pos
    sep_while (fun (x : ℕ × List ℕ × List ℕ × ℕ) =>
        (⟨[o, b, D.k, parPtr, ordPtr, D.k, x.1, x.2.1.length, x.2.2.2],
          TbfsInv D Tadj x.1 x.2.1 x.2.2.1,
          70 * (D.k - x.1) + 45 * (start Tadj D.k - degsum Tadj (x.2.1.take x.1)) + 20,
          [Assn.adj o b D.k Tadj, Assn.list parPtr x.2.2.1,
            Assn.list ordPtr (qcells D.k x.2.1)]⟩ : SInv))
      (fun x => D.k - x.1) from (0, [0], bfsInitD D.k 0, 0) with ⟨hd, Qs, P, u⟩
    · have hle := hinv_2.good.length_le
      have hgood := hinv_2.good
      have huQ : Qs.getD hd 0 ∈ Qs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcond, Option.getD_some]
        exact List.getElem_mem hcond
      have huk := hgood.lt _ huQ
      have hql := length_qcells D.k Qs
      have hstep := hinv_2.step h_1 hcond
      have hdeg := degsum_take_succ Tadj hcond
      have hdeg' := degsum_le (G := Tadj) (hstep.good.nodup.sublist (List.take_sublist (hd + 1) _))
        (fun x hx => hstep.good.lt x (List.mem_of_mem_take hx))
      have hpre : (tscan D.k (Qs.getD hd 0) (P, Qs) (Tadj (Qs.getD hd 0))).2.take (hd + 1) =
          Qs.take (hd + 1) := by
        obtain ⟨new, hnew, -⟩ := (tscan_spec huk (h_1.1 _ huk) hgood).2.1
        rw [hnew, List.take_append_of_le_length (by wr_omega)]
      rw [hpre] at hdeg'
      sep_step
      rw [qcells_getElem] at hu_1
      subst hu_1
      have hTadj_lt := h_1.1
      sep_run
      rw [hpre]; push_cast; wr_omega
    · obtain rfl : hd = Qs.length := by have := hinv_2.hd_le; wr_omega
      obtain ⟨hlen, hR⟩ := hinv_2.toRootedOrder h h_1
      have hqeq : qcells D.k Qs = Qs := qcells_eq_of_length hlen
      rw [hqeq]
      have hdeg := degsum_le (G := Tadj) (hinv_2.good.nodup.sublist (List.take_sublist Qs.length _))
        (fun x hx => hinv_2.good.lt x (List.mem_of_mem_take hx))
      sep_step
  · simp only [centroidBfsCost]; push_cast; wr_omega

/-! ## Pass 3: Bottom-up subtree sums -/

wram_def centroidSubtreeSums (ordPtr, parPtr, subPtr, k) {
  i := k
  while 1 < i {
    i := i - 1
    u := mem[ordPtr + i]
    p := mem[parPtr + u]
    mem[subPtr + p] := mem[subPtr + p] + mem[subPtr + u]
  }
  return 0
}

/-- Input bundle for `centroidSubtreeSums`. -/
structure SubSumsArg where
  G : Graph
  D : TreeDecomp
  owner : ℕ → Fin D.k
  wt : ℕ → ℕ
  ord : List ℕ
  par : List ℕ
  hR : RootedOrder D ord par

/-- Bottom-up accumulation of subtree weights from bag weights along reverse BFS order `ord`. -/
def centroidSubtreeSumsSpec (w : ℕ) : Spec SubSumsArg where
  pre := fun x args => ⨆ (ordPtr : ℕ) (parPtr : ℕ) (subPtr : ℕ),
    ⌜args = [ordPtr, parPtr, subPtr, x.D.k] ∧ x.D.tree.IsTree ∧
      1 < 2 ^ w ∧ totalWt x.G x.wt < 2 ^ w⌝ *
    Assn.list ordPtr x.ord * Assn.list parPtr x.par *
    Assn.list subPtr (bagWtList x.D x.owner x.wt x.G.n)
  post := fun x args r => ⨆ (ordPtr : ℕ) (parPtr : ℕ) (subPtr : ℕ),
    ⌜args = [ordPtr, parPtr, subPtr, x.D.k] ∧ r = 0⌝ *
    Assn.list ordPtr x.ord * Assn.list parPtr x.par *
    Assn.list subPtr (subAt x.G x.D x.owner x.wt x.hR 1)

theorem centroidSubtreeSums_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some centroidSubtreeSums) :
    Meets w p f ((centroidSubtreeSumsSpec w).withCost fun x _ => 45 * x.D.k + 20) := by
  sep_enter x
  have hk_pos : 0 < x.D.k := RootedOrder.k_pos h
  sep_apply (congrArg (Assn.list subPtr) (subAt_k x.G x.D x.owner x.wt x.hR)).symm
  sep_step
  sep_while (fun (s : ℕ × ℕ × ℕ) =>
      (⟨[ordPtr, parPtr, subPtr, x.D.k, s.1, s.2.1, s.2.2],
        1 ≤ s.1 ∧ s.1 ≤ x.D.k,
        40 * s.1 + 10,
        [Assn.list ordPtr x.ord, Assn.list parPtr x.par,
          Assn.list subPtr (subAt x.G x.D x.owner x.wt x.hR s.1)]⟩ : SInv))
    (fun s => s.1) from (x.D.k, 0, 0) with ⟨i, u0, p0⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by wr_omega⟩
    have hj1 : 0 < j := by wr_omega
    have hj2 : j < x.D.k := by wr_omega
    have hord_len := x.hR.ord_len
    have hpar_len := x.hR.par_len
    have hsub_len := length_subAt x.G x.D x.owner x.wt x.hR (j + 1)
    have hu_el : x.ord[j]'(by wr_omega) = x.ord.getD j 0 := by
      symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega), Option.getD_some]
    have hu_lt : x.ord.getD j 0 < x.D.k := by
      rw [← hu_el]; exact x.hR.ord_lt _ (List.getElem_mem _)
    have hp_el : x.par[x.ord.getD j 0]'(by wr_omega) = x.par.getD (x.ord.getD j 0) 0 := by
      symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega), Option.getD_some]
    have hp_lt : x.par.getD (x.ord.getD j 0) 0 < x.D.k := x.hR.par_lt ⟨x.ord.getD j 0, hu_lt⟩
    have hstep_eq := subAt_step x.G x.D x.owner x.wt h x.hR hj1 hj2
    have hsub_p : (subAt x.G x.D x.owner x.wt x.hR (j + 1))[x.par.getD (x.ord.getD j 0) 0]'(by wr_omega) =
        (subAt x.G x.D x.owner x.wt x.hR (j + 1)).getD (x.par.getD (x.ord.getD j 0) 0) 0 := by
      symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega), Option.getD_some]
    have hsub_u : (subAt x.G x.D x.owner x.wt x.hR (j + 1))[x.ord.getD j 0]'(by wr_omega) =
        (subAt x.G x.D x.owner x.wt x.hR (j + 1)).getD (x.ord.getD j 0) 0 := by
      symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega), Option.getD_some]
    have hfit : (subAt x.G x.D x.owner x.wt x.hR (j + 1)).getD (x.par.getD (x.ord.getD j 0) 0) 0 +
        (subAt x.G x.D x.owner x.wt x.hR (j + 1)).getD (x.ord.getD j 0) 0 < 2 ^ w := by
      have hnew_at_p : (subAt x.G x.D x.owner x.wt x.hR j).getD (x.par.getD (x.ord.getD j 0) 0) 0 =
          (subAt x.G x.D x.owner x.wt x.hR (j + 1)).getD (x.par.getD (x.ord.getD j 0) 0) 0 +
          (subAt x.G x.D x.owner x.wt x.hR (j + 1)).getD (x.ord.getD j 0) 0 := by
        rw [← hstep_eq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hsub_len]; exact hp_lt), Option.getD_some,
          List.getElem_set_self]
      rw [← hnew_at_p]
      have h1 := subAt_getElem_le_subWt x.G x.D x.owner x.wt h x.hR j
        ⟨x.par.getD (x.ord.getD j 0) 0, hp_lt⟩
      have h2 := subWt_le_total x.G x.D x.owner x.wt x.hR ⟨x.par.getD (x.ord.getD j 0) 0, hp_lt⟩
      dsimp only at h1
      wr_omega
    sep_step
    sep_step with hu
    rw [hu_el] at hu
    subst hu
    sep_step with hp_1
    rw [hp_el] at hp_1
    subst hp_1
    sep_run
    · rw [hsub_p, hsub_u]; exact hstep_eq
  · obtain rfl : i = 1 := by wr_omega
    sep_run

/-! ## Pass 4: Top-down centroid walk -/

wram_def centroidStep (o, b, parPtr, subPtr, total, c) {
  pc := mem[parPtr + c]
  lo := mem[o + c]
  hi := mem[o + c + 1]
  for j in lo .. hi {
    u := mem[b + j]
    if u == pc {
      skip
    } else {
      if total < 2 * mem[subPtr + u] {
        return u
      }
    }
  }
  return c
}

/-- Input bundle for `centroidStep`. -/
structure WalkStepArg where
  k : ℕ
  Tadj : ℕ → List ℕ
  par : List ℕ
  sub : List ℕ
  total : ℕ
  c : ℕ

wram_def centroidWalk (stepP : ℕ) (o, b, parPtr, subPtr) {
  total := mem[subPtr + 0]
  c := 0
  moved := 1
  while moved {
    nxt := stepP(o, b, parPtr, subPtr, total, c)
    if nxt == c {
      moved := 0
    } else {
      c := nxt
    }
  }
  return c
}

/-- Input bundle for `centroidWalk`. -/
structure WalkArg where
  G : Graph
  D : TreeDecomp
  Tadj : ℕ → List ℕ
  owner : ℕ → Fin D.k
  wt : ℕ → ℕ
  ord : List ℕ
  par : List ℕ
  hR : RootedOrder D ord par

/-! ## Top-level centroid procedure -/

wram_def centroid (bagWtP bfsP sumsP walkP : ℕ) (o, b, k, ownPtr, wtPtr, n, h) {
  r := bagWtP(ownPtr, wtPtr, n, h)
  r := bfsP(o, b, k, h + k, h + k + k)
  r := sumsP(h + k + k, h + k, h, k)
  c := walkP(o, b, h + k, h)
  return c
}

/-! ## Determinism (`NoRand`) and module packaging -/

/-- Self-contained `WordRAM.Module` containing `centroid` and all of its helper procedures. -/
def centroidMod : WordRAM.Module String :=
  ⟨[("centroidBagWt", fun _ => centroidBagWt),
    ("centroidBfsScan", fun _ => centroidBfsScan),
    ("centroidBfs", fun idx => centroidBfs (idx "centroidBfsScan")),
    ("centroidSubtreeSums", fun _ => centroidSubtreeSums),
    ("centroidStep", fun _ => centroidStep),
    ("centroidWalk", fun idx => centroidWalk (idx "centroidStep")),
    ("centroid", fun idx => centroid (idx "centroidBagWt") (idx "centroidBfs")
      (idx "centroidSubtreeSums") (idx "centroidWalk"))]⟩

end MinorDecomp
