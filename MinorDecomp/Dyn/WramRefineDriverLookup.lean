module

public import MinorDecomp.Dyn.WramShrinkProcs
public import MinorDecomp.Dyn.WramPrefixList
public import MinorDecomp.Dyn.WramRefineDriverTorsoTD
public import MinorDecomp.Dyn.WramLeanRcPrep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The edge lookup of the torso, for `refRefine`

The profiles of the nodes of the prefix (`refInitPrefProfs`) look up the edges of the torso
`G_c` of the closure in a tree decomposition of `G_c` (`RefLookupTdData`). The lookup needs, for
each vertex `u`, the top node `top[u]` of `u`, the depth of each node, and for each node the
edges of `G_c` whose top node it is, as a matrix on its bag.

The shallow stage gives a tree decomposition `D_s` of `G_c` in flat arrays: parents, children,
bag sizes and bags. The stage `refLookupStage` adds the rest, in time `O(|D_s| B² + m B)`.

* `tdBfsOrders` lists the nodes of `D_s` top-down, each node after its parent.
* `tdComputeDepths` computes the depths along this order.
* `tdUpdateTopList` sets `top[u]` along this order. The last node that sets `top[u]` is the top
  node of `u`.
* `fill` clears the edge matrices, and `tdPlaceAllEdges` puts each edge of `G_c` into the matrix
  of its top node.

Its post gives `TdEdgeLookupOk` for every pair of vertices of `G_c` (`refLookup_ok`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section RefLookupStage

/-! ## The facts of the calls -/

/-- The 9-word header of a decomposition in flat arrays, as `tdLeanToShallow` writes it: the
root, the number of nodes, the capacity, the five arrays and the end of the space. -/
def refShallowHdr (rootIn ms cap pOutPar hpEnd : ℕ) : List ℕ :=
  [rootIn, ms, cap, pOutPar, pOutPar + cap, pOutPar + cap + cap, pOutPar + cap + cap + cap,
    pOutPar + cap + cap + cap + cap, hpEnd]

/-- The flat arrays of the shallow stage form a flat binary tree. The root has no parent, so its
parent entry is `cap`. -/
lemma refLookup_flatBinTree {ms cap B : ℕ} {D : RootedTD (Fin ms)} {out : RcOutTD}
    (hroot : out.outPar.getD D.tree.root.1 cap = cap) (hflat : FlatOutTDMatches D out cap B) :
    FlatBinTree ms cap D out.outPar out.outLeft out.outRight := by
  obtain ⟨hms, hP, hL, hR, -, -, hnodes⟩ := hflat
  refine ⟨hms, hP, hL, hR, fun x => ?_, fun x => (hnodes x).2.2.2.1,
    fun x => (hnodes x).2.2.2.2.1, fun x y => (hnodes x).2.2.2.2.2 y⟩
  cases hp : D.tree.parent x with
  | none =>
    have hxr : x = D.tree.root := D.tree.parent_eq_none_iff.mp hp
    subst hxr
    exact hroot
  | some p =>
    have hne : x ≠ D.tree.root := fun h => by rw [h, D.tree.parent_root] at hp; cases hp
    exact (hnodes x).2.2.1 hne p hp

/-- The depths that `tdComputeDepths` reads along the top-down order fit in a word. The parent of
the node at place `i` comes at an earlier place, so its depth is already computed, and a depth is
less than the number `ms` of nodes. -/
lemma refLookup_depPre {ws ms cap : ℕ} {D : RootedTD (Fin ms)}
    {parList leftList rightList dep0 : List ℕ}
    (ht : FlatBinTree ms cap D parList leftList rightList) (hdep0 : dep0.length = cap)
    (hws : ms < 2 ^ ws) :
    ∀ i (hi : i < (bfsQueueRun cap leftList rightList D.tree.root.1 ms).length),
      parList.getD ((bfsQueueRun cap leftList rightList D.tree.root.1 ms)[i]'hi) cap < cap →
      (computeDepthsModel cap (bfsQueueRun cap leftList rightList D.tree.root.1 ms) parList
        dep0 i).getD
        (parList.getD ((bfsQueueRun cap leftList rightList D.tree.root.1 ms)[i]'hi) cap) 0 + 1 <
        2 ^ ws := by
  have hbfs := bfsQueueRun_correct ht
  intro i hi hp
  have hx : (bfsQueueRun cap leftList rightList D.tree.root.1 ms)[i]'hi < ms :=
    (hbfs.1 ms le_rfl).2 _ (List.getElem_mem _)
  have hpar := ht.par_eq ⟨_, hx⟩
  cases hq : D.tree.parent ⟨_, hx⟩ with
  | none =>
    rw [hq] at hpar
    dsimp only at hpar
    wr_omega
  | some q =>
    rw [hq] at hpar
    dsimp only at hpar
    obtain ⟨j, hj, hjq⟩ := hbfs.2.2.2.2.2 i hi hx q hq
    have hjx : (bfsQueueRun cap leftList rightList D.tree.root.1 ms).getD j 0 < ms := by
      rw [hjq]; exact q.isLt
    have hd := computeDepthsModel_of_bfs ht hdep0 i (by wr_omega) j hj hjx
    rw [hpar, ← hjq, hd]
    exact lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_lt_of_le (depth_lt_card D.tree _)
      (Fintype.card_fin ms).le)) hws

/-- After `tdComputeDepths` on the top-down order, the depth of each node is in its entry. Each
node is on the order. -/
lemma refLookup_depth {ms cap : ℕ} {D : RootedTD (Fin ms)}
    {parList leftList rightList dep0 : List ℕ}
    (ht : FlatBinTree ms cap D parList leftList rightList) (hdep0 : dep0.length = cap) :
    ∀ x : Fin ms,
      (computeDepthsModel cap (bfsQueueRun cap leftList rightList D.tree.root.1 ms) parList dep0
        (bfsQueueRun cap leftList rightList D.tree.root.1 ms).length).getD x.1 0 =
        D.tree.depth x := by
  have hbfs := bfsQueueRun_correct ht
  have hlen : (bfsQueueRun cap leftList rightList D.tree.root.1 ms).length = ms := hbfs.2.2.1
  intro x
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem (hbfs.2.2.2.2.1 x)
  have hjx' : (bfsQueueRun cap leftList rightList D.tree.root.1 ms).getD j 0 = x.1 := by
    rw [List.getD_eq_getElem _ _ hj, hjx]
  have hd := computeDepthsModel_of_bfs ht hdep0 ms le_rfl j (by wr_omega)
    (by rw [hjx']; exact x.isLt)
  rw [hlen]
  calc _ = (computeDepthsModel cap (bfsQueueRun cap leftList rightList D.tree.root.1 ms) parList
        dep0 ms).getD ((bfsQueueRun cap leftList rightList D.tree.root.1 ms).getD j 0) 0 := by
        rw [hjx']
    _ = _ := hd
    _ = D.tree.depth x := by congr 1; exact Fin.ext hjx'

/-- The bags of the nodes of `D`, as a map on numbers that is empty above `ms`. -/
noncomputable def refLookupBagOf {ms : ℕ} (D : RootedTD (Fin ms)) : ℕ → Finset ℕ :=
  fun x => if hx : x < ms then D.bag ⟨x, hx⟩ else ∅

/-- The facts that `tdUpdateTopList` needs for each node of the top-down order: the node, its
bag, and the bag of its parent, from the flat arrays of the shallow stage. -/
lemma refLookup_topPre {ms cap B n : ℕ} {G : SimpleGraph ℕ} {D : RootedTD (Fin ms)}
    (hD : D.IsRootedTD G (Finset.range n)) {out : RcOutTD}
    (ht : FlatBinTree ms cap D out.outPar out.outLeft out.outRight)
    (hflat : FlatOutTDMatches D out cap B) (hcard : ∀ x, (D.bag x).card ≤ B) :
    ∀ i (hi : i < (bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms).length),
      (bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi < cap ∧
      out.outPar.getD ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi) cap ≤
        cap ∧
      out.outBL.getD ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi) 0 =
        (refLookupBagOf D
          ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi)).card ∧
      (refLookupBagOf D ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi)).card ≤
        B ∧
      flatRow out.outBag B ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi) =
        encodeBagRow B
          (refLookupBagOf D ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi)) ∧
      (∀ u ∈ refLookupBagOf D ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi),
        u < n) ∧
      (out.outPar.getD ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi) cap <
          cap →
        out.outPar.getD ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi) cap ≠
          (bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi ∧
        out.outBL.getD (out.outPar.getD
          ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi) cap) 0 =
          (refLookupBagOf D (out.outPar.getD
            ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi) cap)).card ∧
        (refLookupBagOf D (out.outPar.getD
          ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi) cap)).card ≤ B ∧
        flatRow out.outBag B (out.outPar.getD
          ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi) cap) =
          encodeBagRow B (refLookupBagOf D (out.outPar.getD
            ((bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms)[i]'hi) cap))) := by
  have hbfs := bfsQueueRun_correct ht
  wr_set order := bfsQueueRun cap out.outLeft out.outRight D.tree.root.1 ms with horder
  obtain ⟨hms, -, -, -, -, -, hnodes⟩ := hflat
  -- The facts of one node `y < ms`.
  have hrow : ∀ y (hy : y < ms), out.outBL.getD y 0 = (refLookupBagOf D y).card ∧
      (refLookupBagOf D y).card ≤ B ∧
      flatRow out.outBag B y = encodeBagRow B (refLookupBagOf D y) := by
    intro y hy
    have e : refLookupBagOf D y = D.bag ⟨y, hy⟩ := by simp [refLookupBagOf, hy]
    rw [e]
    exact ⟨(hnodes ⟨y, hy⟩).1, hcard _, (hnodes ⟨y, hy⟩).2.1⟩
  intro i hi
  have hx : order[i]'hi < ms := (hbfs.1 ms le_rfl).2 _ (List.getElem_mem _)
  have hpar := ht.par_eq ⟨order[i]'hi, hx⟩
  have hbag : ∀ u ∈ refLookupBagOf D (order[i]'hi), u < n := by
    intro u hu
    simp only [refLookupBagOf, hx, ↓reduceDIte] at hu
    exact Finset.mem_range.mp (hD.1 _ hu)
  have hpcap : out.outPar.getD (order[i]'hi) cap ≤ cap := by
    cases hq : D.tree.parent ⟨order[i]'hi, hx⟩ with
    | none => rw [hq] at hpar; dsimp only at hpar; wr_omega
    | some q => rw [hq] at hpar; dsimp only at hpar; have := q.isLt; wr_omega
  refine ⟨by wr_omega, hpcap, (hrow _ hx).1, (hrow _ hx).2.1, (hrow _ hx).2.2, hbag, fun hp => ?_⟩
  cases hq : D.tree.parent ⟨order[i]'hi, hx⟩ with
  | none => rw [hq] at hpar; dsimp only at hpar; wr_omega
  | some q =>
    rw [hq] at hpar
    dsimp only at hpar
    rw [hpar]
    refine ⟨fun heq => ?_, hrow q.1 q.isLt⟩
    have hqx : q = ⟨order[i]'hi, hx⟩ := Fin.ext heq
    rw [hqx] at hq
    exact D.tree.parent_ne_self _ hq

/-- **The lookup is right.** With the top nodes, the depths and the edge matrices of the
annotated form of `D`, the lookup in the flat arrays of the shallow stage answers each pair of
vertices of `G`. This is `refTdEdgeLookupOk` with the node ids `Fin.val`. -/
lemma refLookup_ok {ms cap B : ℕ} {G : Graph} {D : RootedTD (Fin ms)}
    (hD : D.IsRootedTD G.adj (Finset.range G.n)) {out : RcOutTD}
    (hflat : FlatOutTDMatches D out cap B) (hcard : ∀ x, (D.bag x).card ≤ B)
    {topList depList edgesFlat : List ℕ}
    (htop : ∀ u (hu : u < G.n), topList.getD u 0 = (D.topNode hD (Finset.mem_range.mpr hu)).1)
    (hdep : ∀ x : Fin ms, depList.getD x.1 0 = D.tree.depth x)
    (hedges : ∀ x : Fin ms, flatRow edgesFlat (B * B) x.1 =
      encodeClAdj B (bagFinGraph (D.bag x) ((annotatedOfRootedTD D hD).edges x)))
    {u v : ℕ} (hu : u < G.n) (hv : v < G.n) :
    TdEdgeLookupOk cap B G.n topList depList out.outBL out.outBag edgesFlat G.adj u v :=
  refTdEdgeLookupOk (AT := annotatedOfRootedTD D hD) (annotatedOfRootedTD_isAnnotatedTD D hD)
    (nid := Fin.val) (fun t => lt_of_lt_of_le t.isLt hflat.1) hcard
    (fun w hw => htop w (Finset.mem_range.mp hw)) hdep (fun t => (hflat.2.2.2.2.2.2 t).1)
    (fun t => (hflat.2.2.2.2.2.2 t).2.1) hedges (Finset.mem_range.mpr hu)
    (Finset.mem_range.mpr hv) hu hv

/-- The words of a graph: `n`, `m`, then the pairs of its edges. -/
lemma refGraphEncode_split (p : ℕ) (G : Graph) :
    Assn.list p G.encode =
      (p ↦ G.n) * (p + 1 ↦ G.m) * Assn.list (p + 2) (flatPairs G.edges) := by
  rw [Graph.encode, encPairs, Assn.list_cons, Assn.list_cons, mul_assoc]
  rfl

/-! ## The stage -/

/-- The lookup stage of `refRefine`. Reads the header of `D_s` at `pOutHdr`, lists its nodes
top-down at `pTopOrd` (with `pBotOrd` as scratch), computes the depths at `pDep` and the top
nodes at `pTop`, clears the edge matrices at `pEdges`, and places the edges of the graph at `pG`
into them. -/
wram_def refLookupStage (bfsP depP topP fillP placeP : ℕ)
    (pOutHdr, B, pG, pTopOrd, pBotOrd, pDep, pTop, pEdges) {
  rootIn := mem[pOutHdr]
  ms := mem[pOutHdr + 1]
  cap := mem[pOutHdr + 2]
  pPar := mem[pOutHdr + 3]
  pLeft := mem[pOutHdr + 4]
  pRight := mem[pOutHdr + 5]
  pBL := mem[pOutHdr + 6]
  pBag := mem[pOutHdr + 7]
  _a := bfsP(rootIn, ms, cap, pLeft, pRight, pTopOrd, pBotOrd)
  _b := depP(pTopOrd, ms, pPar, pDep, cap)
  _c := topP(pPar, pBL, pBag, pTop, pTopOrd, ms, cap, B)
  bb := B * B
  sz := cap * bb
  _d := fillP(pEdges, sz, 0)
  mG := mem[pG + 1]
  pPairs := pG + 2
  _e := placeP(pPairs, mG, pTop, pDep, pBL, pBag, pEdges, B)
  return 0
}

/-- The input of `refLookupStage`: the graph `G`, its tree decomposition `D` on `ms` nodes, and
the flat arrays `out` of `D` at `pOutPar` with capacity `cap` and bag stride `B`, and the end
`hpEnd` of `D` that its header holds. -/
structure RefLookupIn where
  G : Graph
  ms : ℕ
  D : RootedTD (Fin ms)
  hD : D.IsRootedTD G.adj (Finset.range G.n)
  cap : ℕ
  B : ℕ
  out : RcOutTD
  pOutPar : ℕ
  hpEnd : ℕ

/-- The lookup data that `refLookupStage` builds. -/
def refLookupTd (d : RefLookupIn) (topList depList edgesFlat : List ℕ) : RefLookupTdData :=
  ⟨d.cap, d.B, d.G.n, topList, depList, d.out.outBL, d.out.outBag, edgesFlat, d.G.adj⟩

/-- The bound on the word size that `refLookupStage` needs. -/
def refLookupWords (d : RefLookupIn) : ℕ :=
  d.cap * (d.B * d.B) + d.cap * d.B + 2 * d.cap + d.G.n + 2 * d.G.m + d.B + 64

/-- Specification of `refLookupStage`. The post gives the lookup data `refLookupTd`, with
`TdEdgeLookupOk` for every pair of vertices of `G`. -/
noncomputable def refLookupStageSpec (ws : ℕ) : Spec RefLookupIn where
  pre := fun d args =>
    ⨆ (pOutHdr : ℕ) (pG : ℕ) (pTopOrd : ℕ) (pBotOrd : ℕ) (pDep : ℕ)
      (pTop : ℕ) (pEdges : ℕ),
      ⌜args = [pOutHdr, d.B, pG, pTopOrd, pBotOrd, pDep, pTop, pEdges] ∧
        d.G.IsSimple ∧ d.out.outPar.getD d.D.tree.root.1 d.cap = d.cap ∧
        FlatOutTDMatches d.D d.out d.cap d.B ∧ (∀ x, (d.D.bag x).card ≤ d.B) ∧
        pOutHdr + 9 < 2 ^ ws ∧ pG + d.G.encode.length < 2 ^ ws ∧
        pTopOrd + d.cap < 2 ^ ws ∧ pBotOrd + d.cap < 2 ^ ws ∧
        refLookupWords d < 2 ^ ws⌝ *
      Assn.list pOutHdr (refShallowHdr d.D.tree.root.1 d.ms d.cap d.pOutPar d.hpEnd) *
      rcOutArraysAssn d.pOutPar d.cap d.out *
      Assn.list pG d.G.encode *
      Assn.block pTopOrd d.cap * Assn.block pBotOrd d.cap * Assn.block pDep d.cap *
      Assn.block pTop d.G.n * Assn.block pEdges (d.cap * (d.B * d.B))
  post := fun d args r =>
    ⨆ (pOutHdr : ℕ) (pG : ℕ) (pTopOrd : ℕ) (pBotOrd : ℕ) (pDep : ℕ)
      (pTop : ℕ) (pEdges : ℕ) (topList : List ℕ) (depList : List ℕ) (edgesFlat : List ℕ),
      ⌜args = [pOutHdr, d.B, pG, pTopOrd, pBotOrd, pDep, pTop, pEdges] ∧ r = 0 ∧
        RefLookupTdValid ws (refLookupTd d topList depList edgesFlat) ∧
        ∀ u < d.G.n, ∀ v < d.G.n, TdEdgeLookupOk d.cap d.B d.G.n topList depList d.out.outBL
          d.out.outBag edgesFlat d.G.adj u v⌝ *
      Assn.list pOutHdr (refShallowHdr d.D.tree.root.1 d.ms d.cap d.pOutPar d.hpEnd) *
      rcOutArraysAssn d.pOutPar d.cap d.out *
      Assn.list pG d.G.encode *
      Assn.block pTopOrd d.cap * Assn.block pBotOrd d.cap * Assn.list pDep depList *
      Assn.list pTop topList * Assn.list pEdges edgesFlat

set_option maxHeartbeats 1000000 in
/-- `refLookupStage` meets `refLookupStageSpec`, with the costs of its five calls. -/
theorem refLookupStage_meets {ws : ℕ} {prog : Program} {f bfsP depP topP fillP placeP : ℕ}
    {Kb Kd Kt Kf Kp : ℕ}
    (hf : prog.procs[f]? = some (refLookupStage bfsP depP topP fillP placeP))
    (hbfs : Meets ws prog bfsP ((tdBfsOrdersSpec ws).withCost fun d _ => Kb * (d.ms + 1)))
    (hdep : Meets ws prog depP ((tdComputeDepthsSpec ws).withCost fun (_, order, _, _) _ =>
      Kd * (order.length + 1)))
    (htop : Meets ws prog topP ((tdUpdateTopListSpec ws).withCost fun d _ =>
      Kt * (d.nodes.length * (d.B * d.B + 1) + 1)))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kf * (x.1.length + 1)))
    (hplace : Meets ws prog placeP ((tdPlaceAllEdgesSpec ws).withCost fun d _ =>
      Kp * (d.G0.m * (d.B + 1) + 1))) :
    Meets ws prog f ((refLookupStageSpec ws).withCost fun d _ =>
      Kb * (d.ms + 1) + Kd * (d.ms + 1) + Kt * (d.ms * (d.B * d.B + 1) + 1) +
      Kf * (d.cap * (d.B * d.B) + 1) + Kp * (d.G.m * (d.B + 1) + 1) + 120) := by
  sep_enter d with hsimp hroot hflat hcard hwH hwG hwT hwB hws
  unfold refLookupWords at hws
  have hft := refLookup_flatBinTree hroot hflat
  have hbfsC := bfsQueueRun_correct hft
  have hlen : (bfsQueueRun d.cap d.out.outLeft d.out.outRight d.D.tree.root.1 d.ms).length =
    d.ms := hbfsC.2.2.1
  have hms1 : 1 ≤ d.ms := Nat.lt_of_le_of_lt (Nat.zero_le _) d.D.tree.root.isLt
  have hmsc : d.ms ≤ d.cap := hflat.1
  have hPl : d.out.outPar.length = d.cap := hflat.2.1
  have hBLl : d.out.outBL.length = d.cap := hflat.2.2.2.2.1
  have hBagl : d.out.outBag.length = d.cap * d.B := hflat.2.2.2.2.2.1
  have hBB : d.B * d.B ≤ d.cap * (d.B * d.B) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have hEl : d.G.encode.length = d.G.m + d.G.m + 2 := by
    simp [Graph.encode, encPairs, Graph.m]; wr_omega
  -- The memory: the header, the arrays of `D_s`, and the blocks as lists.
  sep_apply (rcOutArraysAssn_def d.pOutPar d.cap d.out)
  sep_apply (show Assn.list pOutHdr (refShallowHdr d.D.tree.root.1 d.ms d.cap d.pOutPar d.hpEnd) =
    Assn.list pOutHdr [d.D.tree.root.1, d.ms, d.cap, d.pOutPar, d.pOutPar + d.cap,
      d.pOutPar + d.cap + d.cap, d.pOutPar + d.cap + d.cap + d.cap,
      d.pOutPar + d.cap + d.cap + d.cap + d.cap, d.hpEnd] from rfl)
  sep_apply (show Assn.block pDep d.cap =
    ⨆ l : List ℕ, ⌜l.length = d.cap⌝ * Assn.list pDep l from rfl)
  rename' l => dep0, h => hdep0
  sep_apply (show Assn.block pTop d.G.n =
    ⨆ l : List ℕ, ⌜l.length = d.G.n⌝ * Assn.list pTop l from rfl)
  rename' l => top0, h => htop0
  sep_apply (show Assn.block pEdges (d.cap * (d.B * d.B)) =
    ⨆ l : List ℕ, ⌜l.length = d.cap * (d.B * d.B)⌝ * Assn.list pEdges l from rfl)
  rename' l => e0, h => he0
  sep_apply refGraphEncode_split pG d.G
  -- The facts of the calls.
  have hdepPre := refLookup_depPre (ws := ws) hft hdep0 (by wr_omega)
  have hdepth := refLookup_depth hft hdep0
  have htopPre := refLookup_topPre d.hD hft hflat hcard
  have htopEq := updateTopListModel_of_bfs d.hD hft htop0
  sep_step -- rootIn
  sep_step -- ms
  sep_step -- cap
  sep_step -- pPar
  sep_step -- pLeft
  sep_step -- pRight
  sep_step -- pBL
  sep_step -- pBag
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hrootIn hms hcap hpPar
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpLeft hpRight hpBL hpBag
  subst hrootIn hms hcap hpPar hpLeft hpRight hpBL hpBag
  sep_step from (⟨d.ms, d.cap, d.D, d.out.outPar, d.out.outLeft, d.out.outRight⟩ : BfsOrdersIn)
  -- The order of the nodes, as a list `topOrd`.
  have htopEq' : ∀ u (hu : u < d.G.n),
      (updateTopListModel d.cap (bfsQueueRun d.cap d.out.outLeft d.out.outRight
        d.D.tree.root.1 d.ms) d.out.outPar (refLookupBagOf d.D) top0
        (bfsQueueRun d.cap d.out.outLeft d.out.outRight d.D.tree.root.1 d.ms).length).getD u 0 =
        (d.D.topNode d.hD (Finset.mem_range.mpr hu)).1 := by
    rw [hlen]; exact htopEq
  clear htopEq hbfsC
  generalize htopOrdE : bfsQueueRun d.cap d.out.outLeft d.out.outRight d.D.tree.root.1 d.ms =
    topOrd at *
  have hordPre : ∀ i (hi : i < topOrd.length), topOrd[i]'hi < d.cap ∧
      d.out.outPar.getD (topOrd[i]'hi) d.cap ≤ d.cap :=
    fun i hi => ⟨(htopPre i hi).1, (htopPre i hi).2.1⟩
  sep_step from (d.cap, topOrd, d.out.outPar, dep0)
  generalize hdepFE : computeDepthsModel d.cap topOrd d.out.outPar dep0 topOrd.length = depF at *
  have hdepFl : depF.length = d.cap := by rw [← hdepFE, computeDepthsModel_length, hdep0]
  clear hdepPre hordPre
  sep_step from (⟨d.cap, d.G.n, d.B, topOrd, d.out.outPar, d.out.outBL, d.out.outBag, top0,
    refLookupBagOf d.D⟩ : TdUpdateTopListIn)
  generalize htopFE : updateTopListModel d.cap topOrd d.out.outPar (refLookupBagOf d.D) top0
    topOrd.length = topF at *
  have htopFl : topF.length = d.G.n := by rw [← htopFE, updateTopListModel_length, htop0]
  clear htopPre
  -- The edge matrices.
  have hBBw : d.B * d.B < 2 ^ ws := by wr_omega
  have hCBw : d.cap * (d.B * d.B) < 2 ^ ws := by wr_omega
  sep_step -- bb
  subst hbb
  sep_step -- sz
  subst hsz
  sep_step from (e0, 0)
  sep_apply (show Assn.list pEdges (List.replicate e0.length 0) =
    Assn.list pEdges (List.replicate (d.cap * (d.B * d.B)) 0) by rw [he0])
  sep_step -- mG
  sep_step -- pPairs
  subst hmG
  have hnodesF : ∀ x : Fin d.ms, depF.getD x.1 0 = d.D.tree.depth x ∧
      d.out.outBL.getD x.1 0 = (d.D.bag x).card ∧ (d.D.bag x).card ≤ d.B ∧
      flatRow d.out.outBag d.B x.1 = encodeBagRow d.B (d.D.bag x) :=
    fun x => ⟨hdepth x, (hflat.2.2.2.2.2.2 x).1, hcard x, (hflat.2.2.2.2.2.2 x).2.1⟩
  sep_step from (⟨d.cap, d.ms, d.G.n, d.B, d.G, d.D, d.hD, topF, depF, d.out.outBL,
    d.out.outBag⟩ : PlaceAllEdgesIn) with hEl' hEdges
  have hok : ∀ u < d.G.n, ∀ v < d.G.n, TdEdgeLookupOk d.cap d.B d.G.n topF depF d.out.outBL
      d.out.outBag edges' d.G.adj u v :=
    fun u hu v hv => refLookup_ok d.hD hflat hcard htopEq' hdepth hEdges hu hv
  have hvalid : RefLookupTdValid ws (refLookupTd d topF depF edges') :=
    ⟨htopFl, hdepFl, hBLl, hBagl, hEl', by dsimp only [refLookupTd]; wr_omega⟩
  clear hEdges htopEq' hdepth hnodesF
  -- The memory back in the form of the post.
  sep_apply (rcOutArraysAssn_def d.pOutPar d.cap d.out).symm
  sep_apply (show Assn.list pOutHdr [d.D.tree.root.1, d.ms, d.cap, d.pOutPar, d.pOutPar + d.cap,
      d.pOutPar + d.cap + d.cap, d.pOutPar + d.cap + d.cap + d.cap,
      d.pOutPar + d.cap + d.cap + d.cap + d.cap, d.hpEnd] =
    Assn.list pOutHdr (refShallowHdr d.D.tree.root.1 d.ms d.cap d.pOutPar d.hpEnd) from rfl)
  sep_apply (refGraphEncode_split pG d.G).symm
  sep_apply (Assn.list_le_block hlen : Assn.list pTopOrd topOrd ≤ Assn.block pTopOrd d.ms)
  sep_apply (show Assn.block pTopOrd d.ms * Assn.block (pTopOrd + d.ms) (d.cap - d.ms) =
    Assn.block pTopOrd d.cap by rw [← Assn.block_add, Nat.add_sub_cancel' hmsc])
  sep_apply (Assn.list_le_block (by rw [List.length_reverse, hlen]) :
    Assn.list pBotOrd topOrd.reverse ≤ Assn.block pBotOrd d.ms)
  sep_apply (show Assn.block pBotOrd d.ms * Assn.block (pBotOrd + d.ms) (d.cap - d.ms) =
    Assn.block pBotOrd d.cap by rw [← Assn.block_add, Nat.add_sub_cancel' hmsc])
  sep_step -- return 0
  rw [hlen, he0]
  push_cast
  wr_linarith

/-- The cost bound of `refLookupStage_meets`. -/
lemma refLookup_cost_le (Kb Kd Kt Kf Kp ms cap BB m B1 : ℕ) :
    Kb * (ms + 1) + Kd * (ms + 1) + Kt * (ms * (BB + 1) + 1) + Kf * (cap * BB + 1) +
      Kp * (m * B1 + 1) + 120 ≤
      (Kb + Kd + Kt + Kf + Kp + 120) * ((ms + cap) * (BB + 1) + m * B1 + 1) := by
  wr_set X := (ms + cap) * (BB + 1) + m * B1 + 1 with hX
  have hA : ms + cap ≤ (ms + cap) * (BB + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hB : ms * (BB + 1) ≤ (ms + cap) * (BB + 1) := Nat.mul_le_mul_right _ (by wr_omega)
  have hC : cap * BB ≤ (ms + cap) * (BB + 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have h1 : Kb * (ms + 1) ≤ Kb * X := Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : Kd * (ms + 1) ≤ Kd * X := Nat.mul_le_mul_left _ (by wr_omega)
  have h3 : Kt * (ms * (BB + 1) + 1) ≤ Kt * X := Nat.mul_le_mul_left _ (by wr_omega)
  have h4 : Kf * (cap * BB + 1) ≤ Kf * X := Nat.mul_le_mul_left _ (by wr_omega)
  have h5 : Kp * (m * B1 + 1) ≤ Kp * X := Nat.mul_le_mul_left _ (by wr_omega)
  have h6 : 120 ≤ 120 * X := by wr_omega
  have e : (Kb + Kd + Kt + Kf + Kp + 120) * X =
      Kb * X + Kd * X + Kt * X + Kf * X + Kp * X + 120 * X := by ring
  wr_omega

/-- The cost of `refLookupStage` up to a constant, `O((ms + cap) (B² + 1) + m (B + 1) + 1)`, for
callees with the given constants `Kb`, `Kd`, `Kt`, `Kf` and `Kp`. The constant is the same for
every word size and program. -/
theorem refLookupStage_meetsO (Kb Kd Kt Kf Kp : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f bfsP depP topP fillP placeP : ℕ},
      prog.procs[f]? = some (refLookupStage bfsP depP topP fillP placeP) →
      Meets ws prog bfsP ((tdBfsOrdersSpec ws).withCost fun d _ => Kb * (d.ms + 1)) →
      Meets ws prog depP ((tdComputeDepthsSpec ws).withCost fun (_, order, _, _) _ =>
        Kd * (order.length + 1)) →
      Meets ws prog topP ((tdUpdateTopListSpec ws).withCost fun d _ =>
        Kt * (d.nodes.length * (d.B * d.B + 1) + 1)) →
      Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kf * (x.1.length + 1)) →
      Meets ws prog placeP ((tdPlaceAllEdgesSpec ws).withCost fun d _ =>
        Kp * (d.G0.m * (d.B + 1) + 1)) →
      Meets ws prog f ((refLookupStageSpec ws).withCost fun d _ =>
        K * ((d.ms + d.cap) * (d.B * d.B + 1) + d.G.m * (d.B + 1) + 1)) :=
  ⟨Kb + Kd + Kt + Kf + Kp + 120, fun hf hKb hKd hKt hKf hKp =>
    (refLookupStage_meets hf hKb hKd hKt hKf hKp).withCost_mono
      fun d _ => refLookup_cost_le Kb Kd Kt Kf Kp d.ms d.cap (d.B * d.B) d.G.m (d.B + 1)⟩

end RefLookupStage

end MinorDecomp.Dyn
