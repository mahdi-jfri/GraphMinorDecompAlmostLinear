module

public import MinorDecomp.Dyn.WramRefineDriverSpec
public import MinorDecomp.Dyn.WramRefineDriverExpand
public import MinorDecomp.Dyn.WramRefineDFS2
public import MinorDecomp.Dyn.WramRefineGraftPot

import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# The specification of the graft (`refGraftComponentsSpec`)

Step 6 of `refRefine` calls the graft `refGraftComponents`. By then the
search has found the closure `X` of the prefix `W`, the explored nodes and the blockages, and the
expansion stage has built the expanded decomposition `D_X` of the torso of `X`. The graft
replaces the explored part of the active decomposition `D` by the refined decomposition of
Lemma 5.23 (`refGraft_lemma_5_23_attached`). It also lists the new nodes bottom up, so that the
rebuild of step 6 can recompute their heights, sizes and states.

This file states what the graft gets and what it must give, in the terms of `refRefine`: the
header `DynHdr` and the arrays `DynTDArrays`.

* `RefActiveRep`: the active arrays hold a decomposition: the links of its tree, its bags, the
  rows of its edges, its heights, its top nodes and the free slots. This is the part of
  `DynTDCoreValid` that the graft reads and writes.
* `RefKeptNode` and `RefNewOrderOk`: the list of the new nodes, and the fact that every node not
  in it is a node of `D` with the same slot, bag, edges, adhesion and children. The rebuild needs
  this, since it reuses the states of those nodes.
* `refGraftFinal`: the refined decomposition as a `BTree`, in the form of
  `refGraft_lemma_5_23_attached`.
* `RefGraftIn` and `RefGraftPre`: the input, and the facts that the pre gives.
  `RefGraftPre.final_props` applies `refGraft_lemma_5_23_attached` to them.
* `RefGraftOut`: the facts of the post.
* `refGraftComponentsSpec`: the specification. Its cost is `refGraftCost`, and its scratch
  `refGraftScrWords`.

## Notes for the graft

These points of the specification may differ from what the graft expects.

* The marks `inF` cover the whole exploration of `X`, so the nodes of `W` too
  (`RefGraftPre.inF_eq`). The explored part that the graft retires is `W` together with the
  nodes of `EV` that are not in `BV`.
* `EV` lists the explored nodes outside `W` together with the blockages (`RefGraftPre.EV_mem`),
  and `BV` lists the blockages (`RefGraftPre.BV_mem`). The arrays at `pExp` and `pBlk` hold their
  slots in their first `|EV|` and `|BV|` entries.
* The bags have two strides. The bags of `D_s` and of `D_X` have the stride `dynEllAut k`, as the
  expansion stage writes them (`RefGraftPre.ds_in`, `RefGraftPre.ds_exp`). The bags of the active
  arrays have the stride `dynBagCap k = dynEllAut k + 1`, which is `h.B`
  (`RefActiveRep.bag_len`), and their rows of edges and the profile rows have `dynBagCap k ^ 2`
  words.
* The specification owns only the active arrays `par`, `left`, `right`, `bagLen`, `bag`,
  `edges`, `dep`, `height`, `top` and `freeStack`. The arrays `size`, `cmp`, `clState` and
  `witState` stay with the caller, which recomputes them on the new nodes after the graft. The
  array `dep` holds no data (`RefActiveRep` only fixes its length), so the graft may use it as
  scratch.
* The list `pOrderOut[0..kNew)` must hold every new node, each one before its parent
  (`RefNewOrderOk`). Old nodes, such as the blockages, may also be in it, since the rebuild
  recomputes every node of the list. Only the nodes outside the list must keep their slot, bag,
  edges, adhesion and children (`RefKeptNode`). The list has at most
  `mX + (2 B + 2) (|W| + |EV|) + 2` entries (`RefGraftOut.order_len`), and the free stack has
  room for that many new slots before any slot is freed (`RefGraftPre.room`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD
open scoped Classical

section RefGraftSpecFacts

/-! ## The active arrays -/

/-- The active arrays `a` of the header `h` hold the decomposition `D` with node names `nid`, for
`n` vertices and the bag size `dynBagCap k`. The links of the tree are exact (`cap` stands for no
node), and so are the bag rows, the edge rows, the heights and the top nodes. The free stack lists
the slots that no node uses, and those slots have an empty bag and no parent. The array of depths
only has the right length. -/
structure RefActiveRep {m : ℕ} (n k : ℕ) (G : SimpleGraph ℕ) (h : DynHdr) (a : DynTDArrays)
    (D : AnnotatedTD (Fin m)) (nid : Fin m → ℕ) : Prop where
  mLive_eq : h.mLive = m
  free_sum : h.mLive + h.nFree = h.cap
  root_eq : h.root = nid D.tree.root
  par_len : a.par.length = h.cap
  left_len : a.left.length = h.cap
  right_len : a.right.length = h.cap
  bagLen_len : a.bagLen.length = h.cap
  bag_len : a.bag.length = h.cap * dynBagCap k
  edges_len : a.edges.length = h.cap * (dynBagCap k * dynBagCap k)
  dep_len : a.dep.length = h.cap
  height_len : a.height.length = h.cap
  top_len : a.top.length = n
  free_len : a.freeStack.length = h.cap
  nid_lt : ∀ v : Fin m, nid v < h.cap
  nid_inj : Function.Injective nid
  parent_eq : ∀ v : Fin m, a.par.getD (nid v) h.cap =
    match D.tree.parent v with | none => h.cap | some p => nid p
  children_eq : ∀ v : Fin m,
    let l := a.left.getD (nid v) h.cap
    let r := a.right.getD (nid v) h.cap
    (l = h.cap → r = h.cap → D.tree.children v = ∅) ∧
    (l < h.cap → r = h.cap → ∃ y : Fin m, nid y = l ∧ D.tree.children v = {y}) ∧
    (l = h.cap → r < h.cap → ∃ z : Fin m, nid z = r ∧ D.tree.children v = {z}) ∧
    (l < h.cap → r < h.cap → ∃ y z : Fin m, y ≠ z ∧ nid y = l ∧ nid z = r ∧
      D.tree.children v = {y, z}) ∧
    l ≤ h.cap ∧ r ≤ h.cap
  bag_card : ∀ v : Fin m, (D.bag v).card ≤ dynBagCap k
  bagLen_eq : ∀ v : Fin m, a.bagLen.getD (nid v) 0 = (D.bag v).card
  bag_eq : ∀ v : Fin m, flatRow a.bag (dynBagCap k) (nid v) = encodeBagRow (dynBagCap k) (D.bag v)
  edgeMat_eq : ∀ v : Fin m,
    flatRow a.edges (dynBagCap k * dynBagCap k) (nid v) =
      encodeClAdj (dynBagCap k) (bagFinGraph (D.bag v) (D.edges v))
  height_eq : ∀ v : Fin m, a.height.getD (nid v) 0 = D.tree.height v
  top_eq : ∀ (hD : D.toRootedTD.IsRootedTD G (Finset.range n)) (u : ℕ) (hu : u < n),
    a.top.getD u h.cap = nid (D.toRootedTD.topNode hD (Finset.mem_range.mpr hu))
  free_nodup : (a.freeStack.take h.nFree).Nodup
  free_lt : ∀ x ∈ a.freeStack.take h.nFree, x < h.cap
  free_partition : ∀ x < h.cap, (∃ v : Fin m, nid v = x) ↔ x ∉ a.freeStack.take h.nFree
  retired_zero : ∀ x < h.cap, (∀ v : Fin m, nid v ≠ x) →
    a.bagLen.getD x 0 = 0 ∧ a.par.getD x h.cap = h.cap

/-- The input of `refRefine` holds its decomposition in the sense of `RefActiveRep`: every field
is a field of `RefDynValid` or of the exact representation `clRep`. -/
lemma RefDynValid.activeRep {numColors m : ℕ} {M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)}
    {nid : Fin m → ℕ} {W : Finset (Fin m)} (hv : RefDynValid M k φ h a s D nid W) :
    RefActiveRep s.n k s.adj h a D nid := by
  have hR := hv.clRep
  obtain ⟨-, hpl, hll, hrl, hbll, hbag, hedg, hhl, -, -, htl, -⟩ := hR.wellSized
  refine ⟨hv.mLive_eq, hv.free_sum, hR.root_eq, hpl, hll, hrl, hbll, hbag, hedg, hv.dep_len, hhl,
    htl, hv.free_len, hR.nid_lt, hR.nid_inj, fun v => ?_, hR.children_eq, fun v => ?_,
    hR.bagLen_eq, hR.bag_eq, hR.edgeMat_eq, hR.height_eq, fun hD u hu => hR.top_eq u hu,
    hv.free_nodup, hv.free_lt, hv.free_partition, hv.retired_zero⟩
  · have hq := hR.parent_eq v
    cases hpv : D.tree.parent v <;> simp only [hpv] at hq ⊢ <;> exact hq
  · have := hv.width_all v
    unfold dynBagCap
    exact this

/-! ## The new nodes -/

/-- The node `y` of the new decomposition `D'` is the node `x` of `D`, kept as it was: the same
slot, bag, edges and adhesion, and the same children (matched by their slots). -/
structure RefKeptNode {m m' : ℕ} (D : AnnotatedTD (Fin m)) (nid : Fin m → ℕ)
    (D' : AnnotatedTD (Fin m')) (nid' : Fin m' → ℕ) (x : Fin m) (y : Fin m') : Prop where
  nid_eq : nid' y = nid x
  bag_eq : D'.bag y = D.bag x
  edges_eq : D'.edges y = D.edges x
  adhesion_eq : D'.toRootedTD.adhesion y = D.toRootedTD.adhesion x
  children_new : ∀ c' : Fin m', D'.tree.parent c' = some y →
    ∃ c : Fin m, nid c = nid' c' ∧ D.tree.parent c = some x
  children_old : ∀ c : Fin m, D.tree.parent c = some x →
    ∃ c' : Fin m', nid' c' = nid c ∧ D'.tree.parent c' = some y

/-- The list `ord` of the new nodes of `D'`. It lists slots of nodes of `D'` without repeats, the
parent of a listed node is listed, and each listed node comes after its listed children. Every
node of `D'` that is not listed is a node of `D` kept as it was (`RefKeptNode`). -/
structure RefNewOrderOk {m m' : ℕ} (D : AnnotatedTD (Fin m)) (nid : Fin m → ℕ)
    (D' : AnnotatedTD (Fin m')) (nid' : Fin m' → ℕ) (ord : List ℕ) : Prop where
  nodup : ord.Nodup
  mem : ∀ s ∈ ord, ∃ y : Fin m', nid' y = s
  parent_mem : ∀ c y : Fin m', D'.tree.parent c = some y → nid' c ∈ ord → nid' y ∈ ord
  bottomUp : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length) (c y : Fin m'),
    nid' c = ord[i] → nid' y = ord[j] → D'.tree.parent c = some y → i < j
  kept : ∀ y : Fin m', nid' y ∉ ord → ∃ x : Fin m, RefKeptNode D nid D' nid' x y

/-! ## The refined decomposition -/

/-- The refined decomposition of `refGraft_lemma_5_23_attached`, as a `BTree`. For each
interface `B`, the units `xsOf B` of `B` form a weighted binary tree with the unit trees at its
leaves, and this tree hangs below the leaf `leafOf B` of `D_X`. -/
noncomputable def refGraftFinal {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph ℕ}
    {VG : Finset ℕ} {D : RootedTD V} (hD : D.IsRootedTD G VG) (hbin : D.tree.IsBinary)
    {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty) {k c : ℕ}
    {X : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c (fun v => (D.depthFun hD v : ℤ)) X)
    {mX : ℕ} (DX : RootedTD (Fin mX)) (hbinX : DX.tree.IsBinary) (leafOf : Finset ℕ → Fin mX)
    (xsOf : Finset ℕ → List (RefGraftUnit V)) : BTree :=
  let Ifaces := refGraftAllIfaces G VG D Tpref X
  let w : RefGraftUnit V → ℕ := refGraftUnitHeight G VG D Tpref X
  let treeOf : Finset ℕ → BTree := fun B =>
    if h : xsOf B = [] then BTree.leaf B
    else BTree.unary B ((refGraftWeightedLTree w (xsOf B) h).attachDirect B
      (refGraftUnitBTree hD hbin hpref hne hmin))
  let graft : Fin mX → Option BTree := fun u =>
    if h : ∃ B ∈ Ifaces, leafOf B = u then some (treeOf h.choose) else none
  rootedTDToBTree DX hbinX graft DX.tree.root

end RefGraftSpecFacts

/-! ## The input and its facts -/

section RefGraftIn

/-- The input of the graft.

* The graph `G` on the vertices `0, …, n - 1`, the parameters `M` and `k`, the active
  decomposition `D` with node names `nid`, the prefix `W` (bottom up), the header `h` and the
  arrays `a`.
* The closure `X` with its marks `inX`, and the marks `inF` of the slots of the exploration.
* The reached nodes `EV` (the exploration outside `W`, and the blockages) and the blockages `BV`,
  with the arrays `expL` and `blkL` of the search that list them, and the profile rows `profF`.
* The shallow decomposition `Ds` of the torso of `X`, with `ms` nodes and root slot `rootX`, its
  flat arrays (`capS` slots), and the arrays of its expansion `D_X` with `mX` nodes.
* The six addresses of the configuration of the graft (`pInX`, …, `pCompBuf`) and the address
  `hpX` of the arrays of `D_X`. They are part of the input, so that the post names the same
  places as the pre. -/
structure RefGraftIn where
  G : SimpleGraph ℕ
  n : ℕ
  M : ℕ
  k : ℕ
  m : ℕ
  D : AnnotatedTD (Fin m)
  nid : Fin m → ℕ
  W : List (Fin m)
  h : DynHdr
  a : DynTDArrays
  X : Finset ℕ
  inX : List ℕ
  inF : List ℕ
  EV : List (Fin m)
  BV : List (Fin m)
  expL : List ℕ
  blkL : List ℕ
  profF : List ℕ
  ms : ℕ
  Ds : RootedTD (Fin ms)
  rootX : ℕ
  capS : ℕ
  sPar : List ℕ
  sLeft : List ℕ
  sRight : List ℕ
  sBL : List ℕ
  sBag : List ℕ
  mX : ℕ
  xPar : List ℕ
  xLeft : List ℕ
  xRight : List ℕ
  xBL : List ℕ
  xBag : List ℕ
  subBase : List ℕ
  pInX : ℕ
  pInF : ℕ
  pInBlk : ℕ
  pProfFlat : ℕ
  pMapV : ℕ
  pCompBuf : ℕ
  hpX : ℕ

/-- The size of the input that the cost and the scratch of the graft grow with: the prefix, the
reached nodes and the nodes of `D_X`. -/
def RefGraftIn.size (d : RefGraftIn) : ℕ :=
  d.W.length + d.EV.length + d.mX

/-- The cost of the graft: `O((|W| + |EV| + mX) * (B + 1) * (B² + 1) + 1)`. The graft makes up
to `B` new nodes for each explored node, one for each unit that meets its bag, and each new node
has a row of `B²` edges. -/
def refGraftCost (d : RefGraftIn) : ℕ :=
  d.size * ((dynBagCap d.k + 1) * (dynBagCap d.k * dynBagCap d.k + 1)) + 1

/-- The scratch of the graft: `256 * (|W| + |EV| + mX + 1) * (B² + 1)` words. -/
def refGraftScrWords (d : RefGraftIn) : ℕ :=
  256 * (d.size + 1) * (dynBagCap d.k * dynBagCap d.k + 1)

/-- The word size that the graft needs, past the start of its scratch: the scratch, and room for
every count and address of the arrays of `D`, of the vertices and of `D_X`. It is linear in `n`,
since the number of slots and the size of `D_X` are. -/
def refGraftWordNeed (d : RefGraftIn) : ℕ :=
  refGraftScrWords d +
    64 * (d.h.cap + d.n + refExpandCap d.ms (dynEllAut d.k) + 1) *
      (dynBagCap d.k * dynBagCap d.k + 1)

/-- The facts that the pre of the graft gives.

* The header fits `n` and `k`, and `1 ≤ M`.
* `D` is a binary decomposition of `G` of width at most `leanDynWidth k + 1`, and at most
  `leanDynWidth k` outside `W`. The active arrays hold it (`RefActiveRep`), and `W` is a bottom-up
  prefix (`RefPrefixOk`).
* `X` is a weight-minimal small closure of `W`, with the size bound of
  `refGraft_lemma_5_23_attached`, and `inX` marks it.
* `EV` lists the exploration outside `W` and the blockages, `BV` lists the blockages, the
  arrays of the search start with their slots, and `inF` marks the slots of the exploration.
  The profile rows of `W` and of `EV` are valid.
* `Ds` is a binary decomposition of the torso of `X` of width at most `leanDynWidth k`, with
  `ms ≤ 14 M (|X| + 1)` nodes and height at most `24 log (M (|X| + 1)) + 25`. Its arrays have
  stride `dynEllAut k`, and the arrays of `D_X` hold its expansion, with `mX` nodes.
* The free slots have room for the new nodes. -/
structure RefGraftPre (d : RefGraftIn) : Prop where
  n_eq : d.h.n = d.n
  ell_eq : d.h.ell_aut = dynEllAut d.k
  B_eq : d.h.B = dynBagCap d.k
  one_le_M : 1 ≤ d.M
  isAnn : d.D.IsAnnotatedTD d.G (Finset.range d.n)
  isBin : d.D.tree.IsBinary
  width_all : d.D.toRootedTD.WidthAtMost (leanDynWidth d.k + 1)
  width_out : ∀ t : Fin d.m, t ∉ d.W.toFinset → (d.D.bag t).card ≤ leanDynWidth d.k + 1
  rep : RefActiveRep d.n d.k d.G d.h d.a d.D d.nid
  pref : RefPrefixOk d.D d.W
  closure : IsWeightMinimal d.G (Finset.range d.n) d.D.toRootedTD d.W.toFinset d.k
    (leanSmallClosureC d.k) (fun v => (d.D.toRootedTD.depthFun isAnn.1 v : ℤ)) d.X
  X_card : d.X.card ≤
    (leanDynWidth d.k + 1 + 1 + leanSmallClosureC d.k) * d.W.toFinset.card + leanSmallClosureC d.k
  inX_len : d.inX.length = d.n
  inX_eq : ∀ v < d.n, d.inX.getD v 0 = if v ∈ d.X then 1 else 0
  EV_nodup : d.EV.Nodup
  EV_mem : ∀ y, y ∈ d.EV ↔
    y ∈ (exploration d.G (Finset.range d.n) d.D.toRootedTD d.W.toFinset d.X \ d.W.toFinset) ∪
      blockages d.G (Finset.range d.n) d.D.toRootedTD d.W.toFinset d.X
  BV_nodup : d.BV.Nodup
  BV_mem : ∀ y, y ∈ d.BV ↔ y ∈ blockages d.G (Finset.range d.n) d.D.toRootedTD d.W.toFinset d.X
  exp_len : d.expL.length = d.h.cap
  exp_take : d.expL.take d.EV.length = d.EV.map d.nid
  blk_len : d.blkL.length = d.h.cap
  blk_take : d.blkL.take d.BV.length = d.BV.map d.nid
  inF_len : d.inF.length = d.h.cap
  inF_eq : ∀ s < d.h.cap, d.inF.getD s 0 =
    if ∃ x ∈ exploration d.G (Finset.range d.n) d.D.toRootedTD d.W.toFinset d.X, d.nid x = s
    then 1 else 0
  prof_len : d.profF.length = d.h.cap * (dynBagCap d.k * dynBagCap d.k)
  prof_ok : ∀ x, x ∈ d.W ∨ x ∈ d.EV →
    ProfRowValid d.G (Finset.range d.n) d.X d.D (dynBagCap d.k) d.profF d.nid x
  ds_in : FlatInputTDMatches d.Ds (dynEllAut d.k) d.capS d.sPar d.sLeft d.sRight d.sBL d.sBag
  ds_exp : ExpandAllInv d.ms (dynEllAut d.k) d.capS (refExpandCap d.ms (dynEllAut d.k))
    d.sPar d.sLeft d.sRight d.sBL d.sBag d.xPar d.xLeft d.xRight d.xBL d.xBag d.subBase d.ms
  mX_eq : d.mX = expandSubBase d.sBL d.ms d.ms
  mX_le : expandSubBase d.sBL d.ms d.ms ≤ refExpandCap d.ms (dynEllAut d.k)
  ds_root : d.Ds.tree.root.1 = d.rootX
  ds_td : d.Ds.IsRootedTD (torso d.G (Finset.range d.n) d.X) d.X
  ds_bin : d.Ds.tree.IsBinary
  ds_height : d.Ds.tree.height d.Ds.tree.root ≤ 24 * Nat.log 2 (d.M * (d.X.card + 1)) + 25
  ms_le : d.ms ≤ 14 * d.M * (d.X.card + 1)
  room : d.h.mLive + d.mX + (2 * dynBagCap d.k + 2) * (d.W.length + d.EV.length) + 2 ≤ d.h.cap

namespace RefGraftPre

variable {d : RefGraftIn} (hp : RefGraftPre d)

/-- The prefix is nonempty, since its list is (`RefPrefixOk.ne`). -/
lemma W_ne (hp : RefGraftPre d) : d.W.toFinset.Nonempty :=
  List.toFinset_nonempty_iff _ |>.mpr hp.pref.ne

/-- The expanded decomposition `D_X` that the arrays of `D_X` hold (`expandedTD`). -/
noncomputable def DX : RootedTD (Fin (expandSubBase d.sBL d.ms d.ms)) :=
  expandedTD hp.ds_in hp.ds_exp hp.mX_le

/-- `D_X` is binary (`expandedTD_isBinary`). -/
lemma DX_isBinary : hp.DX.tree.IsBinary :=
  expandedTD_isBinary hp.ds_in hp.ds_exp hp.mX_le

/-- The facts on `D_X` that `refGraft_lemma_5_23_attached` asks for. The first three come from
the facts of the expansion (`expandedTD_isRootedTD`, `expandedTD_isBinary`,
`expandedTD_width`). The height of `D_X` is at most twice that of `Ds` plus
`leanDynWidth k + 2` (`expandedTD_height_le`), and its size at most `2 ^ (leanDynWidth k + 2) + 1`
times that of `Ds` (`expandedTD_size_le`). -/
theorem dx_facts :
    hp.DX.IsRootedTD (torso d.G (Finset.range d.n) d.X) d.X ∧ hp.DX.tree.IsBinary ∧
    hp.DX.WidthAtMost (leanDynWidth d.k) ∧
    hp.DX.tree.height hp.DX.tree.root ≤
      48 * Nat.log 2 (d.M * (d.X.card + 1)) + leanDynWidth d.k + 52 ∧
    expandSubBase d.sBL d.ms d.ms ≤
      (2 ^ (leanDynWidth d.k + 2) + 1) * (14 * d.M * (d.X.card + 1)) := by
  refine ⟨expandedTD_isRootedTD hp.ds_td hp.ds_in hp.ds_exp hp.mX_le, hp.DX_isBinary,
    expandedTD_width (ℓ := leanDynWidth d.k) hp.ds_in hp.ds_exp hp.mX_le, ?_, ?_⟩
  · have hh := expandedTD_height_le (ℓ := leanDynWidth d.k) hp.ds_in hp.ds_exp hp.mX_le
    have := hp.ds_height
    change hp.DX.tree.height hp.DX.tree.root ≤ _ at hh
    wr_omega
  · exact le_trans (expandedTD_size_le (ℓ := leanDynWidth d.k) hp.ds_in)
      (Nat.mul_le_mul_left _ hp.ms_le)

/-- The choice of the graft for each interface `B` of a unit: a leaf `leafOf B` of `D_X` whose
bag is `B`, and a list `xsOf B` of the units of `B` without repeats. -/
def Choice (leafOf : Finset ℕ → Fin (expandSubBase d.sBL d.ms d.ms))
    (xsOf : Finset ℕ → List (RefGraftUnit (Fin d.m))) : Prop :=
  (∀ B ∈ refGraftAllIfaces d.G (Finset.range d.n) d.D.toRootedTD d.W.toFinset d.X,
      hp.DX.tree.children (leafOf B) = ∅ ∧ hp.DX.bag (leafOf B) = B) ∧
  (∀ B ∈ refGraftAllIfaces d.G (Finset.range d.n) d.D.toRootedTD d.W.toFinset d.X,
      (xsOf B).Nodup) ∧
  (∀ B ∈ refGraftAllIfaces d.G (Finset.range d.n) d.D.toRootedTD d.W.toFinset d.X,
      ∀ u, u ∈ xsOf B ↔
        u ∈ refGraftInvIface d.G (Finset.range d.n) d.D.toRootedTD d.W.toFinset d.X B)

/-- The refined decomposition for the choice `(leafOf, xsOf)` (`refGraftFinal`). -/
noncomputable def final (leafOf : Finset ℕ → Fin (expandSubBase d.sBL d.ms d.ms))
    (xsOf : Finset ℕ → List (RefGraftUnit (Fin d.m))) : BTree :=
  refGraftFinal hp.isAnn.1 hp.isBin hp.pref.isPrefix hp.W_ne hp.closure hp.DX hp.DX_isBinary
    leafOf xsOf

/-- **The refined decomposition is valid and lowers the potential** (Lemma 5.23,
`refGraft_lemma_5_23_attached`, with the facts on `D_X` of `dx_facts`). It is a binary
decomposition of `G` of width at most `leanDynWidth k`, and the potential drops by at least the
number of explored nodes outside `W` plus the heights of `W`, minus the slack `refPotSlack`. -/
theorem final_props {leafOf : Finset ℕ → Fin (expandSubBase d.sBL d.ms d.ms)}
    {xsOf : Finset ℕ → List (RefGraftUnit (Fin d.m))} (hc : hp.Choice leafOf xsOf) :
    (hp.final leafOf xsOf).toRootedTD.IsRootedTD d.G (Finset.range d.n) ∧
    (hp.final leafOf xsOf).toRootedTD.tree.IsBinary ∧
    (hp.final leafOf xsOf).toRootedTD.WidthAtMost (leanDynWidth d.k) ∧
    ((exploration d.G (Finset.range d.n) d.D.toRootedTD d.W.toFinset d.X \
        d.W.toFinset).card : ℤ) + (∑ t ∈ d.W.toFinset, d.D.tree.height t : ℤ) -
        (refPotSlack d.M d.k d.D.toRootedTD d.W.toFinset : ℤ) ≤
      (tdPotential (leanDynWidth d.k) d.D.toRootedTD : ℤ) -
        (tdPotential (leanDynWidth d.k) (hp.final leafOf xsOf).toRootedTD : ℤ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp.dx_facts
  have hL := refGraft_lemma_5_23_attached hp.isAnn.1 hp.isBin hp.one_le_M hp.pref.isPrefix
    hp.W_ne hp.width_all hp.width_out hp.closure hp.DX h1 h2 h3 h4 h5 hp.X_card leafOf hc.1
    xsOf hc.2.1 hc.2.2
  obtain ⟨g1, g2, g3, g4⟩ := hL
  refine ⟨g1, g2, g3, ?_⟩
  rw [Fintype.card_fin] at g4
  unfold refPotSlack
  push_cast at g4 ⊢
  exact g4

end RefGraftPre

/-- The facts of the post of the graft, for the new header `h'`, the new arrays `a'` and the
list `ord` of the new nodes.

* The fixed fields of the header are kept (`DynHdr.FixedEq`).
* The arrays hold a decomposition `D'` of `G` (`RefActiveRep`, `IsAnnotatedTD`).
* `D'` is the refined decomposition of `refGraft_lemma_5_23_attached` for some choice: it is
  isomorphic to `RefGraftPre.final` (`RefGraftTDIso`).
* `ord` lists the new nodes bottom up (`RefNewOrderOk`), and there are at most
  `mX + (2 B + 2) (|W| + |EV|) + 2` of them. -/
structure RefGraftOut (d : RefGraftIn) (h' : DynHdr) (a' : DynTDArrays) {m' : ℕ}
    (D' : AnnotatedTD (Fin m')) (nid' : Fin m' → ℕ) (ord : List ℕ) : Prop where
  fixed : h'.FixedEq d.h
  rep : RefActiveRep d.n d.k d.G h' a' D' nid'
  isAnn : D'.IsAnnotatedTD d.G (Finset.range d.n)
  refined : ∀ hp : RefGraftPre d, ∃ (leafOf : Finset ℕ → Fin (expandSubBase d.sBL d.ms d.ms))
    (xsOf : Finset ℕ → List (RefGraftUnit (Fin d.m))),
    hp.Choice leafOf xsOf ∧ Nonempty (RefGraftTDIso D'.toRootedTD (hp.final leafOf xsOf).toRootedTD)
  order : RefNewOrderOk d.D d.nid D' nid' ord
  order_len : ord.length ≤ d.mX + (2 * dynBagCap d.k + 2) * (d.W.length + d.EV.length) + 2

end RefGraftIn

/-! ## The specification -/

section RefGraftSpecSec

/-- **Specification of the graft `refGraftComponents`**, with the arguments
`[pCfgG, pPref, |W|, pExp, |EV|, pBlk, |BV|, pDXHdr, pActiveHdr, pOrderOut, pScr]`.

* Pre, pure part: the facts `RefGraftPre`, and the word size covers `refGraftWordNeed` past
  `pScr`.
* Pre, memory: the 6-word configuration `[pInX, pInF, pInBlk, pProfFlat, pMapV, pCompBuf]` at
  `pCfgG`; the prefix (`W` by slots) at `pPref` and the arrays of the search at `pExp` and `pBlk`;
  the 9-word header of `D_X` (`refXHdrList`) at `pDXHdr` and the arrays of `D_X` at `hpX`; the
  header `h` at `pActiveHdr` and the arrays of `D` that the graft reads and writes; the marks of
  `X` and of the exploration, a zero array of `cap` words at `pInBlk`, the profile rows, a zero
  array of `n` words at `pMapV`, and `cap` words at `pCompBuf`; the `cap` words of the order at
  `pOrderOut`; and the scratch of `refGraftScrWords d` words at `pScr`.
* Post: the return value is the number `kNew` of new nodes. For a new header `h'`, new arrays
  `a'` and a decomposition `D'`, the facts `RefGraftOut` hold for the list
  `pOrderOut[0..kNew)`. The marks at `pInF` are zero outside the slots of `W` and `EV`, and the
  marks at `pInBlk` are zero outside the slots of `BV`. The zero array at `pMapV` is zero again.
  The arrays of `D_X` come back with any content, and every other array as on entry. -/
noncomputable def refGraftComponentsSpec (ws : ℕ) : Spec RefGraftIn where
  pre := fun d args =>
    ⨆ (pCfgG : ℕ) (pPref : ℕ) (pExp : ℕ) (pBlk : ℕ) (pDXHdr : ℕ) (pActiveHdr : ℕ)
      (pOrderOut : ℕ) (pScr : ℕ),
      ⌜args = [pCfgG, pPref, d.W.length, pExp, d.EV.length, pBlk, d.BV.length, pDXHdr,
          pActiveHdr, pOrderOut, pScr] ∧
        RefGraftPre d ∧
        pScr + refGraftWordNeed d < 2 ^ ws⌝ *
      Assn.list pCfgG [d.pInX, d.pInF, d.pInBlk, d.pProfFlat, d.pMapV, d.pCompBuf] *
      Assn.list pPref (d.W.map d.nid) * Assn.list pExp d.expL * Assn.list pBlk d.blkL *
      Assn.list pDXHdr (refXHdrList d.rootX d.mX d.ms (dynEllAut d.k) d.hpX) *
      Assn.list d.hpX d.xPar *
      Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k)) d.xLeft *
      Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k) +
        refExpandCap d.ms (dynEllAut d.k)) d.xRight *
      Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k) +
        refExpandCap d.ms (dynEllAut d.k)) d.xBL *
      Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k) +
        refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k)) d.xBag *
      Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k) +
        refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k) +
        refExpandCap d.ms (dynEllAut d.k) * dynEllAut d.k) d.subBase *
      Assn.list pActiveHdr d.h.toList *
      Assn.list d.h.pPar d.a.par * Assn.list d.h.pLeft d.a.left *
      Assn.list d.h.pRight d.a.right * Assn.list d.h.pBagLen d.a.bagLen *
      Assn.list d.h.pBag d.a.bag * Assn.list d.h.pEdges d.a.edges *
      Assn.list d.h.pDep d.a.dep * Assn.list d.h.pHeight d.a.height *
      Assn.list d.h.pTop d.a.top * Assn.list d.h.pFree d.a.freeStack *
      Assn.list d.pInX d.inX * Assn.list d.pInF d.inF *
      Assn.list d.pInBlk (List.replicate d.h.cap 0) * Assn.list d.pProfFlat d.profF *
      Assn.list d.pMapV (List.replicate d.n 0) * Assn.block d.pCompBuf d.h.cap *
      Assn.block pOrderOut d.h.cap *
      Assn.block pScr (refGraftScrWords d)
  post := fun d args r =>
    ⨆ (pCfgG : ℕ) (pPref : ℕ) (pExp : ℕ) (pBlk : ℕ) (pDXHdr : ℕ) (pActiveHdr : ℕ)
      (pOrderOut : ℕ) (pScr : ℕ) (h' : DynHdr) (a' : DynTDArrays) (m' : ℕ)
      (D' : AnnotatedTD (Fin m')) (nid' : Fin m' → ℕ) (ordF : List ℕ) (inF' : List ℕ)
      (inBlk' : List ℕ) (xPar' : List ℕ) (xLeft' : List ℕ) (xRight' : List ℕ) (xBL' : List ℕ)
      (xBag' : List ℕ) (subBase' : List ℕ),
      ⌜args = [pCfgG, pPref, d.W.length, pExp, d.EV.length, pBlk, d.BV.length, pDXHdr,
          pActiveHdr, pOrderOut, pScr] ∧
        r ≤ d.h.cap ∧ ordF.length = d.h.cap ∧
        RefGraftOut d h' a' D' nid' (ordF.take r) ∧
        inF'.length = d.h.cap ∧
        (∀ s < d.h.cap, s ∉ (d.W ++ d.EV).map d.nid → inF'.getD s 0 = 0) ∧
        inBlk'.length = d.h.cap ∧
        (∀ s < d.h.cap, s ∉ d.BV.map d.nid → inBlk'.getD s 0 = 0) ∧
        xPar'.length = d.xPar.length ∧ xLeft'.length = d.xLeft.length ∧
        xRight'.length = d.xRight.length ∧ xBL'.length = d.xBL.length ∧
        xBag'.length = d.xBag.length ∧ subBase'.length = d.subBase.length⌝ *
      Assn.list pCfgG [d.pInX, d.pInF, d.pInBlk, d.pProfFlat, d.pMapV, d.pCompBuf] *
      Assn.list pPref (d.W.map d.nid) * Assn.list pExp d.expL * Assn.list pBlk d.blkL *
      Assn.list pDXHdr (refXHdrList d.rootX d.mX d.ms (dynEllAut d.k) d.hpX) *
      Assn.list d.hpX xPar' *
      Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k)) xLeft' *
      Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k) +
        refExpandCap d.ms (dynEllAut d.k)) xRight' *
      Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k) +
        refExpandCap d.ms (dynEllAut d.k)) xBL' *
      Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k) +
        refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k)) xBag' *
      Assn.list (d.hpX + refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k) +
        refExpandCap d.ms (dynEllAut d.k) + refExpandCap d.ms (dynEllAut d.k) +
        refExpandCap d.ms (dynEllAut d.k) * dynEllAut d.k) subBase' *
      Assn.list pActiveHdr h'.toList *
      Assn.list d.h.pPar a'.par * Assn.list d.h.pLeft a'.left *
      Assn.list d.h.pRight a'.right * Assn.list d.h.pBagLen a'.bagLen *
      Assn.list d.h.pBag a'.bag * Assn.list d.h.pEdges a'.edges *
      Assn.list d.h.pDep a'.dep * Assn.list d.h.pHeight a'.height *
      Assn.list d.h.pTop a'.top * Assn.list d.h.pFree a'.freeStack *
      Assn.list d.pInX d.inX * Assn.list d.pInF inF' *
      Assn.list d.pInBlk inBlk' * Assn.list d.pProfFlat d.profF *
      Assn.list d.pMapV (List.replicate d.n 0) * Assn.block d.pCompBuf d.h.cap *
      Assn.list pOrderOut ordF *
      Assn.block pScr (refGraftScrWords d)

end RefGraftSpecSec

end MinorDecomp.Dyn
