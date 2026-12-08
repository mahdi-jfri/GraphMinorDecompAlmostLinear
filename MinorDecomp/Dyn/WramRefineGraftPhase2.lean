module

public import MinorDecomp.Dyn.WramRefineGraftComp2c

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2 of the graft as one procedure (`refGraftPhase2`)

Phase 2 of the graft builds, for each unit `C` that Phase 1 found, the tree `T_C` that will hang
below a leaf of `D_X`. The procedure `refGraftPhase2` runs the subroutines of this phase in order.

1. `refGraftComputeIfaces` computes the interface of each unit: the vertices of `X` next to it.
2. Three calls of `fill` clear the heads, the counts and the last nodes of the chains.
3. `refGraftCollectCNPass` lists, for each unit, the explored nodes whose bags meet it, as a
   chain.
4. The procedure writes the 24 words of the context `RefGraftCompCtx` that the builder of the
   trees reads.
5. Seven calls of `fill` clear the arrays of the local trees and of their bags.
6. `refGraftBuildCompTreesPass` builds the trees `T_C`.

The spec states the result by the models of the subroutines: the interfaces
`RefGraftPhase2In.rIf`, the chains `RefGraftPhase2In.rCN` and the trees `RefGraftPhase2In.rT`.
The pre states the facts that the subroutines ask for (`RefGraftPhase2Valid`). The caller
derives them from the bridges of Phase 2 (`refGraft_phase2a_spec`, `refGraft_collectCN_spec` and
`refGraft_buildCompTrees_spec`).

Each array has exactly the length that its subroutine reads. The caller splits its buffers.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section RefGraftPhase2

/-- Phase 2 of the graft. It returns the number of nodes in the chains. -/
wram_def refGraftPhase2 (fillP ifaceP collectP treesP : ℕ)
    (numComps, nEdges, nBlk, numV, nTot, B, cap, mX, S_base, localCap, maxNodes,
     pEdgeU, pEdgeV, pBlk, pBagLen, pBag, pInX, pMapV, pCompId, pIfaceLen, pIface,
     pExpOrd, pCompHead, pCompCount, pLastNode, pCnNode, pCnNext,
     pCtx, pLeft, pRight, pHeight, pInBlk, pIsUnb, pBlkOfCid,
     pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag, pUnitRoot,
     pUnitWeight) {
  _a := ifaceP(numComps, nEdges, nBlk, numV, B, pEdgeU, pEdgeV, pBlk, pBagLen, pBag, pInX, pMapV,
    pCompId, pIfaceLen, pIface)
  _b := fillP(pCompHead, numComps, maxNodes)
  _c := fillP(pCompCount, numComps, 0)
  _d := fillP(pLastNode, numComps, cap)
  nCN := collectP(nTot, B, pExpOrd, pBagLen, pBag, pInX, pMapV, pCompId, pCompHead, pCompCount,
    pLastNode, pCnNode, pCnNext)
  mem[pCtx + 0] := cap
  mem[pCtx + 1] := mX
  mem[pCtx + 2] := S_base
  mem[pCtx + 3] := localCap
  mem[pCtx + 4] := B
  mem[pCtx + 5] := numV
  mem[pCtx + 6] := pLeft
  mem[pCtx + 7] := pRight
  mem[pCtx + 8] := pBagLen
  mem[pCtx + 9] := pBag
  mem[pCtx + 10] := pHeight
  mem[pCtx + 11] := pInX
  mem[pCtx + 12] := pInBlk
  mem[pCtx + 13] := pMapV
  mem[pCtx + 14] := pCompId
  mem[pCtx + 15] := pCnNode
  mem[pCtx + 16] := pCnNext
  mem[pCtx + 17] := pIsUnb
  mem[pCtx + 18] := pBlkOfCid
  mem[pCtx + 19] := pBlk
  mem[pCtx + 20] := pCompHead
  mem[pCtx + 21] := pCompCount
  mem[pCtx + 22] := pIfaceLen
  mem[pCtx + 23] := pIface
  lB := localCap * B
  mB := maxNodes * B
  _e := fillP(pLocPar, localCap, localCap)
  _f := fillP(pLocLeft, localCap, localCap)
  _g := fillP(pLocRight, localCap, localCap)
  _h := fillP(pLocBL, localCap, 0)
  _i := fillP(pLocBag, lB, 0)
  _j := fillP(pXBagLen, maxNodes, 0)
  _k := fillP(pXBag, mB, 0)
  _t := treesP(numComps, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen,
    pXBag, pUnitRoot, pUnitWeight)
  return nCN
}

/-- The input of Phase 2: the counts of Phase 1 and the sizes of the local trees; the edges, the
blockages, the decomposition, the marks of `X` and the numbering; the component of each vertex
and its unit; and the buffers that the phase writes. -/
structure RefGraftPhase2In where
  numComps : ℕ
  nEdges : ℕ
  nBlk : ℕ
  numV : ℕ
  nTot : ℕ
  cap : ℕ
  B : ℕ
  mX : ℕ
  S_base : ℕ
  localCap : ℕ
  maxNodes : ℕ
  edgeU : List ℕ
  edgeV : List ℕ
  blk : List ℕ
  bagLen : List ℕ
  bagFlat : List ℕ
  inX : List ℕ
  mapV : List ℕ
  compId : List ℕ
  ifaceLen0 : List ℕ
  ifaceFlat0 : List ℕ
  expOrd : List ℕ
  head0 : List ℕ
  count0 : List ℕ
  last0 : List ℕ
  cnNode0 : List ℕ
  cnNext0 : List ℕ
  ctx0 : List ℕ
  leftL : List ℕ
  rightL : List ℕ
  height : List ℕ
  inBlk : List ℕ
  isUnb : List ℕ
  blkOfCid : List ℕ
  inF : List ℕ
  locPar0 : List ℕ
  locLeft0 : List ℕ
  locRight0 : List ℕ
  locBL0 : List ℕ
  locBag0 : List ℕ
  xBagLen0 : List ℕ
  xBag0 : List ℕ
  unitRoot0 : List ℕ
  unitWeight0 : List ℕ

namespace RefGraftPhase2In

variable (d : RefGraftPhase2In)

/-- The interfaces of the units: their sizes and their rows. -/
def rIf : List ℕ × List ℕ :=
  refGraftComputeIfacesModel d.numComps d.nEdges d.nBlk d.numV d.B d.edgeU d.edgeV d.blk
    d.bagLen d.bagFlat d.inX d.mapV d.compId d.ifaceFlat0

/-- The chains of explored nodes of the units. -/
def rCN : RefGraftCNState :=
  refGraftCollectCNModel d.nTot d.numComps d.cap d.B d.maxNodes d.expOrd d.bagLen d.bagFlat d.inX
    d.mapV d.compId d.cnNode0 d.cnNext0

/-- The cleared arrays of the local trees and of their bags. -/
def st0 : RefGraftLocState :=
  (List.replicate d.localCap d.localCap, List.replicate d.localCap d.localCap,
   List.replicate d.localCap d.localCap, List.replicate d.localCap 0,
   List.replicate (d.localCap * d.B) 0, List.replicate d.maxNodes 0,
   List.replicate (d.maxNodes * d.B) 0)

/-- The state before the trees are built. -/
def os0 : RefGraftOuterState := (d.inF, d.st0, d.unitRoot0, d.unitWeight0)

/-- The state after the trees of the first `cid` units are built. -/
def rTAt (cid : ℕ) : RefGraftOuterState :=
  refGraftBuildCompTreesModel d.cap d.mX d.S_base d.localCap d.B d.numV d.rCN.2.2.2.2.1
    d.rCN.2.2.2.2.2 d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
    d.rIf.1 d.rIf.2 d.isUnb d.blkOfCid d.blk d.rCN.2.1 d.rCN.2.2.1 cid d.os0

/-- The state after all the trees are built. -/
def rT : RefGraftOuterState := d.rTAt d.numComps

/-- The number of nodes of the trees of the unblocked units. -/
def totalNodes : ℕ :=
  (Finset.range d.numComps).sum fun cid =>
    if d.isUnb.getD cid 0 = 1 then d.rCN.2.2.1.getD cid 0 else 0

end RefGraftPhase2In

/-- The facts that the subroutines of Phase 2 ask for: the lengths of the arrays, the facts of
the edges, the blockages and the explored nodes that the interfaces and the chains read, the
facts that the builder of the trees asks for each unit, the bound on the nodes of the trees,
and the word size. -/
irreducible_def RefGraftPhase2Valid (ws : ℕ) (d : RefGraftPhase2In) : Prop :=
  d.nEdges ≤ d.edgeU.length ∧ d.nEdges ≤ d.edgeV.length ∧ d.nBlk ≤ d.blk.length ∧
  d.bagLen.length = d.cap ∧ d.bagFlat.length = d.cap * d.B ∧ d.mapV.length = d.inX.length ∧
  d.numV + d.nBlk ≤ d.compId.length ∧ d.ifaceLen0.length = d.numComps ∧
  d.ifaceFlat0.length = d.numComps * d.B ∧
  (∀ e < d.nEdges,
    let u := d.edgeU.getD e 0; let v := d.edgeV.getD e 0
    u < d.inX.length ∧ v < d.inX.length ∧
    (d.inX.getD u 0 = 0 → d.inX.getD v 0 = 1 →
      1 ≤ d.mapV.getD u 0 ∧ d.mapV.getD u 0 - 1 < d.compId.length ∧
      d.compId.getD (d.mapV.getD u 0 - 1) 0 < d.numComps) ∧
    (d.inX.getD u 0 ≠ 0 → d.inX.getD v 0 = 0 →
      1 ≤ d.mapV.getD v 0 ∧ d.mapV.getD v 0 - 1 < d.compId.length ∧
      d.compId.getD (d.mapV.getD v 0 - 1) 0 < d.numComps)) ∧
  (∀ bIdx < d.nBlk,
    let b := d.blk.getD bIdx 0
    b < d.cap ∧ d.bagLen.getD b 0 ≤ d.B ∧
    d.compId.getD (d.numV + bIdx) 0 < d.numComps ∧
    ∀ j < d.bagLen.getD b 0, (flatRow d.bagFlat d.B b).getD j 0 < d.inX.length) ∧
  (∀ cid < d.numComps,
    (refGraftTargetIfaceSet d.nEdges d.nBlk d.numV d.B d.edgeU d.edgeV d.blk d.bagLen d.bagFlat
      d.inX d.mapV d.compId cid).card ≤ d.B) ∧
  d.head0.length = d.numComps ∧ d.count0.length = d.numComps ∧ d.last0.length = d.numComps ∧
  d.nTot ≤ d.expOrd.length ∧ d.nTot * d.B ≤ d.maxNodes ∧
  d.cnNode0.length = d.maxNodes ∧ d.cnNext0.length = d.maxNodes ∧
  (∀ i < d.nTot,
    let t := d.expOrd.getD i 0
    t < d.cap ∧ d.bagLen.getD t 0 ≤ d.B ∧
    ∀ j < d.bagLen.getD t 0,
      let v := (flatRow d.bagFlat d.B t).getD j 0
      v < d.inX.length ∧
      (d.inX.getD v 0 = 0 →
        1 ≤ d.mapV.getD v 0 ∧ d.mapV.getD v 0 - 1 < d.compId.length ∧
        d.compId.getD (d.mapV.getD v 0 - 1) 0 < d.numComps)) ∧
  d.ctx0.length = 24 ∧
  d.locPar0.length = d.localCap ∧ d.locLeft0.length = d.localCap ∧
  d.locRight0.length = d.localCap ∧ d.locBL0.length = d.localCap ∧
  d.locBag0.length = d.localCap * d.B ∧ d.xBagLen0.length = d.maxNodes ∧
  d.xBag0.length = d.maxNodes * d.B ∧
  d.rCN.2.2.2.2.1.length = d.maxNodes ∧ d.rCN.2.2.2.2.2.length = d.maxNodes ∧
  d.leftL.length = d.cap ∧ d.rightL.length = d.cap ∧ d.height.length = d.cap ∧
  d.inBlk.length = d.cap ∧ d.rIf.1.length = d.numComps ∧ d.rIf.2.length = d.numComps * d.B ∧
  d.isUnb.length = d.numComps ∧ d.blkOfCid.length = d.numComps ∧
  d.rCN.2.1.length = d.numComps ∧ d.rCN.2.2.1.length = d.numComps ∧
  (∀ cid < d.numComps,
    RefGraftOneCompValid d.cap d.mX d.S_base d.localCap d.B d.numV d.maxNodes d.numComps cid
      d.rCN.2.2.2.2.1 d.rCN.2.2.2.2.2 d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV
      d.compId d.rIf.1 d.rIf.2 d.isUnb d.blkOfCid d.blk d.rCN.2.1 d.rCN.2.2.1 (d.rTAt cid) ∧
    d.rCN.2.2.1.getD cid 0 ≤ d.maxNodes) ∧
  d.totalNodes ≤ d.nTot * d.B ∧
  d.cap * d.B + d.localCap * d.B + d.maxNodes * d.B + d.numComps * d.B + d.cap + d.localCap +
    2 * d.maxNodes + d.numComps + d.nEdges + d.numV + d.nBlk + d.B + 64 < 2 ^ ws

/-- The cost of Phase 2: the interfaces, the chains, the cleared arrays and the trees. -/
def refGraftPhase2Cost (d : RefGraftPhase2In) : ℕ :=
  d.numComps + d.nEdges * (d.B + 1) + d.nBlk * (d.B * d.B + 1) +
    d.nTot * ((d.B + 1) * (d.B * d.B + 1)) + (d.localCap + d.maxNodes) * (d.B + 1) + 1

/-- Opaque bundle of the 33 input arrays of `refGraftPhase2`, so callers frame Phase 2 as 1 atom. -/
irreducible_def refGraftPhase2PreHeap (d : RefGraftPhase2In)
    (pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface pExpOrd pCompHead
     pCompCount pLastNode pCnNode pCnNext pCtx pLeft pRight pHeight pInBlk pIsUnb pBlkOfCid
     pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag pUnitRoot pUnitWeight : ℕ) :
    Assn :=
  Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV * Assn.list pBlk d.blk *
  Assn.list pBagLen d.bagLen * Assn.list pBag d.bagFlat * Assn.list pInX d.inX *
  Assn.list pMapV d.mapV * Assn.list pCompId d.compId * Assn.list pIfaceLen d.ifaceLen0 *
  Assn.list pIface d.ifaceFlat0 * Assn.list pExpOrd d.expOrd * Assn.list pCompHead d.head0 *
  Assn.list pCompCount d.count0 * Assn.list pLastNode d.last0 *
  Assn.list pCnNode d.cnNode0 * Assn.list pCnNext d.cnNext0 * Assn.list pCtx d.ctx0 *
  Assn.list pLeft d.leftL * Assn.list pRight d.rightL * Assn.list pHeight d.height *
  Assn.list pInBlk d.inBlk * Assn.list pIsUnb d.isUnb * Assn.list pBlkOfCid d.blkOfCid *
  Assn.list pInF d.inF * Assn.list pLocPar d.locPar0 * Assn.list pLocLeft d.locLeft0 *
  Assn.list pLocRight d.locRight0 * Assn.list pLocBL d.locBL0 * Assn.list pLocBag d.locBag0 *
  Assn.list pXBagLen d.xBagLen0 * Assn.list pXBag d.xBag0 *
  Assn.list pUnitRoot d.unitRoot0 * Assn.list pUnitWeight d.unitWeight0

/-- Opaque bundle of the 33 output arrays of `refGraftPhase2`, so callers frame Phase 2 as 1 atom. -/
irreducible_def refGraftPhase2PostHeap (d : RefGraftPhase2In)
    (pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface pExpOrd pCompHead
     pCompCount pLastNode pCnNode pCnNext pCtx pLeft pRight pHeight pInBlk pIsUnb pBlkOfCid
     pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag pUnitRoot pUnitWeight : ℕ) :
    Assn :=
  Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV * Assn.list pBlk d.blk *
  Assn.list pBagLen d.bagLen * Assn.list pBag d.bagFlat * Assn.list pInX d.inX *
  Assn.list pMapV d.mapV * Assn.list pCompId d.compId * Assn.list pIfaceLen d.rIf.1 *
  Assn.list pIface d.rIf.2 * Assn.list pExpOrd d.expOrd * Assn.list pCompHead d.rCN.2.1 *
  Assn.list pCompCount d.rCN.2.2.1 * Assn.list pLastNode d.rCN.2.2.2.1 *
  Assn.list pCnNode d.rCN.2.2.2.2.1 * Assn.list pCnNext d.rCN.2.2.2.2.2 *
  Assn.block pCtx 24 *
  Assn.list pLeft d.leftL * Assn.list pRight d.rightL * Assn.list pHeight d.height *
  Assn.list pInBlk d.inBlk * Assn.list pIsUnb d.isUnb * Assn.list pBlkOfCid d.blkOfCid *
  Assn.list pInF d.rT.1 * Assn.list pLocPar d.rT.2.1.1 * Assn.list pLocLeft d.rT.2.1.2.1 *
  Assn.list pLocRight d.rT.2.1.2.2.1 * Assn.list pLocBL d.rT.2.1.2.2.2.1 *
  Assn.list pLocBag d.rT.2.1.2.2.2.2.1 * Assn.list pXBagLen d.rT.2.1.2.2.2.2.2.1 *
  Assn.list pXBag d.rT.2.1.2.2.2.2.2.2 *
  Assn.list pUnitRoot d.rT.2.2.1 * Assn.list pUnitWeight d.rT.2.2.2

/-- **Specification of `refGraftPhase2`.** The arguments are eleven scalars and thirty-three
addresses. The post gives the interfaces, the chains and the trees by the models of
`RefGraftPhase2In`. The context comes back as a block. -/
def refGraftPhase2Spec (ws : ℕ) : Spec RefGraftPhase2In where
  pre := fun d args =>
    ⨆ (pEdgeU : ℕ) (pEdgeV : ℕ) (pBlk : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pInX : ℕ) (pMapV : ℕ)
      (pCompId : ℕ) (pIfaceLen : ℕ) (pIface : ℕ) (pExpOrd : ℕ) (pCompHead : ℕ)
      (pCompCount : ℕ) (pLastNode : ℕ) (pCnNode : ℕ) (pCnNext : ℕ) (pCtx : ℕ) (pLeft : ℕ)
      (pRight : ℕ) (pHeight : ℕ) (pInBlk : ℕ) (pIsUnb : ℕ) (pBlkOfCid : ℕ) (pInF : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ) (pLocBag : ℕ) (pXBagLen : ℕ)
      (pXBag : ℕ) (pUnitRoot : ℕ) (pUnitWeight : ℕ),
      ⌜args = [d.numComps, d.nEdges, d.nBlk, d.numV, d.nTot, d.B, d.cap, d.mX, d.S_base,
          d.localCap, d.maxNodes, pEdgeU, pEdgeV, pBlk, pBagLen, pBag, pInX, pMapV, pCompId,
          pIfaceLen, pIface, pExpOrd, pCompHead, pCompCount, pLastNode, pCnNode, pCnNext, pCtx,
          pLeft, pRight, pHeight, pInBlk, pIsUnb, pBlkOfCid, pInF, pLocPar, pLocLeft, pLocRight,
          pLocBL, pLocBag, pXBagLen, pXBag, pUnitRoot, pUnitWeight] ∧
        RefGraftPhase2Valid ws d⌝ *
      refGraftPhase2PreHeap d pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface
        pExpOrd pCompHead pCompCount pLastNode pCnNode pCnNext pCtx pLeft pRight pHeight pInBlk
        pIsUnb pBlkOfCid pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag pUnitRoot
        pUnitWeight
  post := fun d args o =>
    ⨆ (pEdgeU : ℕ) (pEdgeV : ℕ) (pBlk : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pInX : ℕ) (pMapV : ℕ)
      (pCompId : ℕ) (pIfaceLen : ℕ) (pIface : ℕ) (pExpOrd : ℕ) (pCompHead : ℕ)
      (pCompCount : ℕ) (pLastNode : ℕ) (pCnNode : ℕ) (pCnNext : ℕ) (pCtx : ℕ) (pLeft : ℕ)
      (pRight : ℕ) (pHeight : ℕ) (pInBlk : ℕ) (pIsUnb : ℕ) (pBlkOfCid : ℕ) (pInF : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ) (pLocBag : ℕ) (pXBagLen : ℕ)
      (pXBag : ℕ) (pUnitRoot : ℕ) (pUnitWeight : ℕ),
      ⌜args = [d.numComps, d.nEdges, d.nBlk, d.numV, d.nTot, d.B, d.cap, d.mX, d.S_base,
          d.localCap, d.maxNodes, pEdgeU, pEdgeV, pBlk, pBagLen, pBag, pInX, pMapV, pCompId,
          pIfaceLen, pIface, pExpOrd, pCompHead, pCompCount, pLastNode, pCnNode, pCnNext, pCtx,
          pLeft, pRight, pHeight, pInBlk, pIsUnb, pBlkOfCid, pInF, pLocPar, pLocLeft, pLocRight,
          pLocBL, pLocBag, pXBagLen, pXBag, pUnitRoot, pUnitWeight] ∧
        o = d.rCN.1⌝ *
      refGraftPhase2PostHeap d pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface
        pExpOrd pCompHead pCompCount pLastNode pCnNode pCnNext pCtx pLeft pRight pHeight pInBlk
        pIsUnb pBlkOfCid pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag pUnitRoot
        pUnitWeight

/-- The context that Phase 2 writes for the builder of the trees: the sizes of Phase 2 and the
addresses of the arrays that the builder reads. -/
abbrev refGraftP2Ctx (d : RefGraftPhase2In) (pLeft pRight pBagLen pBag pHeight pInX pInBlk pMapV
    pCompId pCnNode pCnNext pIsUnb pBlkOfCid pBlk pCompHead pCompCount pIfaceLen pIface : ℕ) :
    RefGraftCompCtx :=
  ⟨d.cap, d.mX, d.S_base, d.localCap, d.B, d.numV, pLeft, pRight, pBagLen, pBag, pHeight, pInX,
   pInBlk, pMapV, pCompId, pCnNode, pCnNext, pIsUnb, pBlkOfCid, pBlk, pCompHead, pCompCount,
   pIfaceLen, pIface⟩

/-- A list of 24 words is the list of its entries. -/
lemma refGraftP2_list24 {l : List ℕ} (h : l.length = 24) :
    l = [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0, l.getD 6 0,
      l.getD 7 0, l.getD 8 0, l.getD 9 0, l.getD 10 0, l.getD 11 0, l.getD 12 0, l.getD 13 0,
      l.getD 14 0, l.getD 15 0, l.getD 16 0, l.getD 17 0, l.getD 18 0, l.getD 19 0, l.getD 20 0,
      l.getD 21 0, l.getD 22 0, l.getD 23 0] := by
  iterate 24 (rcases l with _ | ⟨_, l⟩ <;>
    first | cases h | simp only [List.length_cons, Nat.succ.injEq] at h)
  rcases l with _ | _ <;> first | rfl | cases h

/-- The sum of the costs of the subroutines of Phase 2 is within the constant times
`refGraftPhase2Cost`. Here `T` is the number of nodes of the trees, at most `B` for each explored
node. -/
lemma refGraftPhase2_cost_le {nC nE nB nT B L M T Kf Kif Kcn Kt : ℕ} (hT : T ≤ nT * B) :
    Kif * (nC + nE * (B + 1) + nB * (B * B + 1) + 1) + 3 * (Kf * (nC + 1)) +
      Kcn * (nT * (B + 1) + 1) + 4 * (Kf * (L + 1)) + Kf * (L * B + 1) + Kf * (M + 1) +
      Kf * (M * B + 1) + Kt * (T * (B * B + 1) + nC + 1) + 300 ≤
    (300 + 10 * Kf + Kif + Kcn + Kt) *
      (nC + nE * (B + 1) + nB * (B * B + 1) + nT * ((B + 1) * (B * B + 1)) + (L + M) * (B + 1) +
        1) := by
  generalize hc : nC + nE * (B + 1) + nB * (B * B + 1) + nT * ((B + 1) * (B * B + 1)) +
    (L + M) * (B + 1) + 1 = c
  have hTB : T * (B * B + 1) ≤ nT * ((B + 1) * (B * B + 1)) := by
    calc T * (B * B + 1) ≤ nT * B * (B * B + 1) := Nat.mul_le_mul_right _ hT
      _ ≤ nT * ((B + 1) * (B * B + 1)) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by wr_omega))
  have hnT : nT * (B + 1) ≤ nT * ((B + 1) * (B * B + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by wr_omega))
  have hLM : (L + M) * (B + 1) = L * B + L + (M * B + M) := by ring
  have h1 : Kif * (nC + nE * (B + 1) + nB * (B * B + 1) + 1) ≤ Kif * c :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : Kcn * (nT * (B + 1) + 1) ≤ Kcn * c := Nat.mul_le_mul_left _ (by wr_omega)
  have h3 : Kt * (T * (B * B + 1) + nC + 1) ≤ Kt * c := Nat.mul_le_mul_left _ (by wr_omega)
  have h4 : Kf * (3 * nC + 4 * L + L * B + M + M * B + 10) ≤ Kf * (10 * c) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have hF : 3 * (Kf * (nC + 1)) + 4 * (Kf * (L + 1)) + Kf * (L * B + 1) + Kf * (M + 1) +
      Kf * (M * B + 1) = Kf * (3 * nC + 4 * L + L * B + M + M * B + 10) := by ring
  have hR : (300 + 10 * Kf + Kif + Kcn + Kt) * c =
      300 * c + Kf * (10 * c) + Kif * c + Kcn * c + Kt * c := by ring
  have h5 : 1 ≤ c := by wr_omega
  wr_omega

private lemma p2_hide_Q {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, (Q' = Q ∧ True) → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q :=
  h Q ⟨rfl, trivial⟩

private lemma p2_hide_frame4 {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {A B C D : Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ F : Assn, (F = B * C * D ∧ True) → SE w p names l c [A, F] s Q) :
    SE w p names l c [A, B, C, D] s Q := by
  have h1 := h (B * C * D) ⟨rfl, trivial⟩
  have heq : ([A, B, C, D] : List Assn).prod = ([A, B * C * D] : List Assn).prod := by
    simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  simpa only [SE, heq] using h1

private lemma p2_unhide_frame4 {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {A B C D F : Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hF : F = B * C * D ∧ True) (h : SE w p names l c [A, B, C, D] s Q) :
    SE w p names l c [A, F] s Q := by
  have heq : ([A, F] : List Assn).prod = ([A, B, C, D] : List Assn).prod := by
    rw [hF.1]; simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  simpa only [SE, heq] using h

private irreducible_def p2Pre11_16 (d : RefGraftPhase2In)
    (pExpOrd pCompHead pCompCount pLastNode pCnNode pCnNext : ℕ) : Assn :=
  Assn.list pExpOrd d.expOrd * Assn.list pCompHead d.head0 *
  Assn.list pCompCount d.count0 * Assn.list pLastNode d.last0 *
  Assn.list pCnNode d.cnNode0 * Assn.list pCnNext d.cnNext0

private irreducible_def p2Pre18_23 (d : RefGraftPhase2In)
    (pLeft pRight pHeight pInBlk pIsUnb pBlkOfCid : ℕ) : Assn :=
  Assn.list pLeft d.leftL * Assn.list pRight d.rightL * Assn.list pHeight d.height *
  Assn.list pInBlk d.inBlk * Assn.list pIsUnb d.isUnb * Assn.list pBlkOfCid d.blkOfCid

private irreducible_def p2Pre24_33 (d : RefGraftPhase2In)
    (pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag pUnitRoot pUnitWeight : ℕ) :
    Assn :=
  Assn.list pInF d.inF * Assn.list pLocPar d.locPar0 * Assn.list pLocLeft d.locLeft0 *
  Assn.list pLocRight d.locRight0 * Assn.list pLocBL d.locBL0 * Assn.list pLocBag d.locBag0 *
  Assn.list pXBagLen d.xBagLen0 * Assn.list pXBag d.xBag0 *
  Assn.list pUnitRoot d.unitRoot0 * Assn.list pUnitWeight d.unitWeight0

private irreducible_def p2Mid1_16 (d : RefGraftPhase2In)
    (pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface pExpOrd pCompHead
     pCompCount pLastNode pCnNode pCnNext : ℕ) : Assn :=
  Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV * Assn.list pBlk d.blk *
  Assn.list pBagLen d.bagLen * Assn.list pBag d.bagFlat * Assn.list pInX d.inX *
  Assn.list pMapV d.mapV * Assn.list pCompId d.compId * Assn.list pIfaceLen d.rIf.1 *
  Assn.list pIface d.rIf.2 * Assn.list pExpOrd d.expOrd * Assn.list pCompHead d.rCN.2.1 *
  Assn.list pCompCount d.rCN.2.2.1 * Assn.list pLastNode d.rCN.2.2.2.1 *
  Assn.list pCnNode d.rCN.2.2.2.2.1 * Assn.list pCnNext d.rCN.2.2.2.2.2

private irreducible_def p2Idle4 (d : RefGraftPhase2In)
    (pEdgeU pEdgeV pExpOrd pLastNode : ℕ) : Assn :=
  Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV *
  Assn.list pExpOrd d.expOrd * Assn.list pLastNode d.rCN.2.2.2.1

private lemma p2_pre_unpack (d : RefGraftPhase2In)
    (pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface pExpOrd pCompHead
     pCompCount pLastNode pCnNode pCnNext pCtx pLeft pRight pHeight pInBlk pIsUnb pBlkOfCid
     pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag pUnitRoot pUnitWeight : ℕ) :
    refGraftPhase2PreHeap d pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface
      pExpOrd pCompHead pCompCount pLastNode pCnNode pCnNext pCtx pLeft pRight pHeight pInBlk
      pIsUnb pBlkOfCid pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag pUnitRoot
      pUnitWeight =
    Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV * Assn.list pBlk d.blk *
    Assn.list pBagLen d.bagLen * Assn.list pBag d.bagFlat * Assn.list pInX d.inX *
    Assn.list pMapV d.mapV * Assn.list pCompId d.compId * Assn.list pIfaceLen d.ifaceLen0 *
    Assn.list pIface d.ifaceFlat0 *
    p2Pre11_16 d pExpOrd pCompHead pCompCount pLastNode pCnNode pCnNext *
    Assn.list pCtx d.ctx0 *
    p2Pre18_23 d pLeft pRight pHeight pInBlk pIsUnb pBlkOfCid *
    p2Pre24_33 d pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag pUnitRoot
      pUnitWeight := by
  rw [refGraftPhase2PreHeap_def, p2Pre11_16_def, p2Pre18_23_def, p2Pre24_33_def]
  simp only [← mul_assoc]

private lemma p2_mid_split16 (eU eV blk bL bag inX mV cId ifL ifF exp cH cC lastN cnN cnX : Assn) :
    eU * eV * blk * bL * bag * inX * mV * cId * ifL * ifF * exp * cH * cC * lastN * cnN * cnX =
    (eU * eV * exp * lastN) * (cnN * cnX) * (blk * cH * cC) *
    (bL * bag * inX * mV * cId * ifL * ifF) := by
  rw [show eU * eV * blk * bL * bag * inX * mV * cId * ifL * ifF =
      (eU * eV) * blk * (bL * bag * inX * mV * cId * ifL * ifF) by simp only [mul_assoc]]
  generalize (eU * eV) = A; generalize (bL * bag * inX * mV * cId * ifL * ifF) = B
  have h2 : ∀ A blk B exp cH cC lastN cnN cnX : Assn,
      A * blk * B * exp * cH * cC * lastN * cnN * cnX =
      (A * exp * lastN) * (cnN * cnX) * (blk * cH * cC) * B :=
    fun _ _ _ _ _ _ _ _ _ => by ac_rfl
  simpa only [mul_assoc] using h2 A blk B exp cH cC lastN cnN cnX

private lemma p2_mid_to_trees_aux (eU eV blk bL bag inX mV cId ifL ifF exp cH cC lastN cnN cnX
    L R H iB iU bO : Assn) :
    (eU * eV * blk * bL * bag * inX * mV * cId * ifL * ifF * exp * cH * cC * lastN * cnN * cnX) *
      (L * R * H * iB * iU * bO) =
    (eU * eV * exp * lastN) * (cnN * cnX) * (H * iU * bO * blk * cH * cC) *
      (L * R * bL * bag * inX * iB * mV * cId * ifL * ifF) := by
  rw [p2_mid_split16 eU eV blk bL bag inX mV cId ifL ifF exp cH cC lastN cnN cnX]
  have h1 : ∀ I C B1 B2 L R H iB iU bO : Assn,
      (I * C * B1 * B2) * (L * R * H * iB * iU * bO) =
      I * C * (H * iU * bO * B1) * (L * R * B2 * iB) := fun _ _ _ _ _ _ _ _ _ _ => by ac_rfl
  have h2 : ∀ bL bag inX mV cId ifL ifF L R iB : Assn,
      L * R * (bL * bag * inX * mV * cId * ifL * ifF) * iB =
      L * R * bL * bag * inX * iB * mV * cId * ifL * ifF :=
    fun _ _ _ _ _ _ _ _ _ _ => by ac_rfl
  rw [h1 (eU * eV * exp * lastN) (cnN * cnX) (blk * cH * cC) (bL * bag * inX * mV * cId * ifL * ifF)
    L R H iB iU bO, h2 bL bag inX mV cId ifL ifF L R iB]
  simp only [mul_assoc]

private lemma p2_mid_to_trees (d : RefGraftPhase2In)
    (pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface pExpOrd pCompHead
     pCompCount pLastNode pCnNode pCnNext pLeft pRight pHeight pInBlk pIsUnb pBlkOfCid : ℕ) :
    p2Mid1_16 d pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface pExpOrd
      pCompHead pCompCount pLastNode pCnNode pCnNext *
    p2Pre18_23 d pLeft pRight pHeight pInBlk pIsUnb pBlkOfCid =
    p2Idle4 d pEdgeU pEdgeV pExpOrd pLastNode *
    RefGraftChainAssn
      (refGraftP2Ctx d pLeft pRight pBagLen pBag pHeight pInX pInBlk pMapV pCompId pCnNode
        pCnNext pIsUnb pBlkOfCid pBlk pCompHead pCompCount pIfaceLen pIface)
      d.rCN.2.2.2.2.1 d.rCN.2.2.2.2.2 *
    RefGraftOuterROAssn
      (refGraftP2Ctx d pLeft pRight pBagLen pBag pHeight pInX pInBlk pMapV pCompId pCnNode
        pCnNext pIsUnb pBlkOfCid pBlk pCompHead pCompCount pIfaceLen pIface)
      d.height d.isUnb d.blkOfCid d.blk d.rCN.2.1 d.rCN.2.2.1 *
    RefGraftNodeROAssn
      (refGraftP2Ctx d pLeft pRight pBagLen pBag pHeight pInX pInBlk pMapV pCompId pCnNode
        pCnNext pIsUnb pBlkOfCid pBlk pCompHead pCompCount pIfaceLen pIface)
      d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId d.rIf.1 d.rIf.2 := by
  rw [p2Mid1_16_def, p2Pre18_23_def, p2Idle4_def, RefGraftChainAssn_def, RefGraftOuterROAssn_def,
    RefGraftNodeROAssn_def]
  exact p2_mid_to_trees_aux ..

private lemma p2_post_pack (d : RefGraftPhase2In)
    (pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface pExpOrd pCompHead
     pCompCount pLastNode pCnNode pCnNext pCtx pLeft pRight pHeight pInBlk pIsUnb pBlkOfCid
     pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag pUnitRoot pUnitWeight : ℕ) :
    p2Mid1_16 d pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface pExpOrd
      pCompHead pCompCount pLastNode pCnNode pCnNext *
    Assn.block pCtx 24 *
    p2Pre18_23 d pLeft pRight pHeight pInBlk pIsUnb pBlkOfCid *
    Assn.list pInF d.rT.1 *
    RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag d.rT.2.1 *
    RefGraftUnitAssn pUnitRoot pUnitWeight d.rT.2.2.1 d.rT.2.2.2 =
    refGraftPhase2PostHeap d pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface
      pExpOrd pCompHead pCompCount pLastNode pCnNode pCnNext pCtx pLeft pRight pHeight pInBlk
      pIsUnb pBlkOfCid pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag pUnitRoot
      pUnitWeight := by
  rw [refGraftPhase2PostHeap_def, p2Mid1_16_def, p2Pre18_23_def, RefGraftLocAssn_def,
    RefGraftUnitAssn_def]
  simp only [← mul_assoc]

set_option maxHeartbeats 2000000 in
/-- **Phase 2 meets its spec**, for callees with the given constants. -/
theorem refGraftPhase2_meets {ws : ℕ} {prog : Program}
    {f fillP ifaceP collectP treesP Kf Kif Kcn Kt : ℕ}
    (hp : prog.procs[f]? = some (refGraftPhase2 fillP ifaceP collectP treesP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kf * (x.1.length + 1)))
    (hif : Meets ws prog ifaceP ((refGraftComputeIfacesSpec ws).withCost fun d _ =>
      Kif * (d.numComps + d.nEdges * (d.B + 1) + d.nBlk * (d.B * d.B + 1) + 1)))
    (hcn : Meets ws prog collectP ((refGraftCollectCNPassSpec ws).withCost fun d _ =>
      Kcn * (d.nExp * (d.B + 1) + 1)))
    (htr : Meets ws prog treesP ((refGraftBuildCompTreesPassSpec ws).withCost fun d _ =>
      Kt * (d.totalCompNodes * (d.ctx.B * d.ctx.B + 1) + d.numComps + 1))) :
    Meets ws prog f ((refGraftPhase2Spec ws).withCost fun d _ =>
      (300 + 10 * Kf + Kif + Kcn + Kt) * refGraftPhase2Cost d) := by
  sep_enter d with hvalid
  rw [RefGraftPhase2Valid_def] at hvalid
  rcases hvalid with ⟨hUL, hVL, hblkL, hblL, hbfL, hML, hcompL, hIL, hIFL, hedgeOk, hblkOk,
    hcard, hH0, hC0, hL0, hexpL, hmax, hnL, hxL, hexpOk, hctxL, hlp, hll, hlr, hlbl, hlbag, hxbl,
    hxb, hcnN, hcnX, hLL, hRL, hhL, hBL, hif1, hif2, hunbL, hboL, hchL, hccL, hvalAll, htot,
    hws⟩
  sep_words
  apply p2_hide_Q; intro Qpost hQpost
  sep_apply p2_pre_unpack d pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface
    pExpOrd pCompHead pCompCount pLastNode pCnNode pCnNext pCtx pLeft pRight pHeight pInBlk
    pIsUnb pBlkOfCid pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag pUnitRoot
    pUnitWeight
  -- Step 1: the interfaces.
  have hwI : d.cap * d.B + d.numComps * d.B + d.nEdges + d.numV + d.nBlk + d.B + 64 < 2 ^ ws := by
    wr_omega
  sep_step from ((⟨d.numComps, d.nEdges, d.nBlk, d.numV, d.cap, d.B, d.edgeU, d.edgeV, d.blk,
    d.bagLen, d.bagFlat, d.inX, d.mapV, d.compId, d.ifaceLen0, d.ifaceFlat0⟩ :
    RefGraftComputeIfacesIn))
  rw [show refGraftComputeIfacesModel d.numComps d.nEdges d.nBlk d.numV d.B d.edgeU d.edgeV d.blk
    d.bagLen d.bagFlat d.inX d.mapV d.compId d.ifaceFlat0 = d.rIf from rfl]
  -- Step 2: clear the heads, the counts and the last nodes of the chains.
  sep_apply p2Pre11_16_def d pExpOrd pCompHead pCompCount pLastNode pCnNode pCnNext
  sep_step from ((d.head0, d.maxNodes))
  sep_step from ((d.count0, 0))
  sep_step from ((d.last0, d.cap))
  rw [hH0, hC0, hL0]
  -- Step 3: the chains of explored nodes.
  have hwC : d.cap * d.B + d.maxNodes + d.numComps + d.B + 64 < 2 ^ ws := by wr_omega
  sep_step from ((⟨d.nTot, d.numComps, d.cap, d.B, d.maxNodes, d.expOrd, d.bagLen, d.bagFlat,
    d.inX, d.mapV, d.compId, List.replicate d.numComps d.maxNodes, List.replicate d.numComps 0,
    List.replicate d.numComps d.cap, d.cnNode0, d.cnNext0⟩ : RefGraftCollectCNIn))
  rw [show refGraftCollectCNModel d.nTot d.numComps d.cap d.B d.maxNodes d.expOrd d.bagLen
    d.bagFlat d.inX d.mapV d.compId d.cnNode0 d.cnNext0 = d.rCN from rfl] at hnCN ⊢
  subst hnCN
  -- Fold arrays 1..16 into `p2Mid1_16` so Steps 4 (24 stores + 2 arith) and 5 (7 fills) run on
  -- a 4-atom / 13-atom heap instead of 33 atoms!
  sep_apply (p2Mid1_16_def d pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface
    pExpOrd pCompHead pCompCount pLastNode pCnNode pCnNext).symm
  -- Step 4: the context of the builder of the trees (2-atom heap: `[pCtx, F]`!).
  sep_apply (show Assn.list pCtx d.ctx0 = Assn.list pCtx [d.ctx0.getD 0 0, d.ctx0.getD 1 0,
      d.ctx0.getD 2 0, d.ctx0.getD 3 0, d.ctx0.getD 4 0, d.ctx0.getD 5 0, d.ctx0.getD 6 0,
      d.ctx0.getD 7 0, d.ctx0.getD 8 0, d.ctx0.getD 9 0, d.ctx0.getD 10 0, d.ctx0.getD 11 0,
      d.ctx0.getD 12 0, d.ctx0.getD 13 0, d.ctx0.getD 14 0, d.ctx0.getD 15 0, d.ctx0.getD 16 0,
      d.ctx0.getD 17 0, d.ctx0.getD 18 0, d.ctx0.getD 19 0, d.ctx0.getD 20 0, d.ctx0.getD 21 0,
      d.ctx0.getD 22 0, d.ctx0.getD 23 0] from congrArg _ (refGraftP2_list24 hctxL))
  apply p2_hide_frame4; intro Fctx hFctx
  sep_step
  simp only [List.set_cons_zero]
  iterate 23 (sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  -- Step 5: clear the arrays of the local trees and of their bags.
  have hwL : d.localCap * d.B < 2 ^ ws := by wr_omega
  have hwM : d.maxNodes * d.B < 2 ^ ws := by wr_omega
  sep_step
  sep_step
  subst hlB hmB
  apply p2_unhide_frame4 hFctx; clear hFctx
  sep_apply p2Pre24_33_def d pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag
    pUnitRoot pUnitWeight
  sep_step from ((d.locPar0, d.localCap))
  sep_step from ((d.locLeft0, d.localCap))
  sep_step from ((d.locRight0, d.localCap))
  sep_step from ((d.locBL0, 0))
  sep_step from ((d.locBag0, 0))
  sep_step from ((d.xBagLen0, 0))
  sep_step from ((d.xBag0, 0))
  rw [hlp, hll, hlr, hlbl, hlbag, hxbl, hxb]
  -- Step 6: the trees. Pack into the bundles that `treesP` reads.
  sep_apply (show Assn.list pCtx [d.cap, d.mX, d.S_base, d.localCap, d.B, d.numV, pLeft, pRight,
      pBagLen, pBag, pHeight, pInX, pInBlk, pMapV, pCompId, pCnNode, pCnNext, pIsUnb, pBlkOfCid,
      pBlk, pCompHead, pCompCount, pIfaceLen, pIface] = Assn.list pCtx
      (refGraftP2Ctx d pLeft pRight pBagLen pBag pHeight pInX pInBlk pMapV pCompId pCnNode
        pCnNext pIsUnb pBlkOfCid pBlk pCompHead pCompCount pIfaceLen pIface).toList from rfl)
  sep_apply (show Assn.list pUnitRoot d.unitRoot0 * Assn.list pUnitWeight d.unitWeight0 =
      RefGraftUnitAssn pUnitRoot pUnitWeight d.unitRoot0 d.unitWeight0 from by
    rw [RefGraftUnitAssn_def])
  sep_apply (show Assn.list pLocPar (List.replicate d.localCap d.localCap) *
      Assn.list pLocLeft (List.replicate d.localCap d.localCap) *
      Assn.list pLocRight (List.replicate d.localCap d.localCap) *
      Assn.list pLocBL (List.replicate d.localCap 0) *
      Assn.list pLocBag (List.replicate (d.localCap * d.B) 0) *
      Assn.list pXBagLen (List.replicate d.maxNodes 0) *
      Assn.list pXBag (List.replicate (d.maxNodes * d.B) 0) =
      RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag d.os0.2.1 from by
    rw [RefGraftLocAssn_def]; rfl)
  sep_apply p2_mid_to_trees d pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface
    pExpOrd pCompHead pCompCount pLastNode pCnNode pCnNext pLeft pRight pHeight pInBlk pIsUnb
    pBlkOfCid
  sep_step from ((⟨
      (refGraftP2Ctx d pLeft pRight pBagLen pBag pHeight pInX pInBlk pMapV pCompId pCnNode
        pCnNext pIsUnb pBlkOfCid pBlk pCompHead pCompCount pIfaceLen pIface), d.maxNodes,
    d.numComps, d.rCN.2.2.2.2.1, d.rCN.2.2.2.2.2, d.leftL, d.rightL, d.bagLen, d.bagFlat, d.height,
    d.inX, d.inBlk, d.mapV, d.compId, d.rIf.1, d.rIf.2, d.isUnb, d.blkOfCid, d.blk, d.rCN.2.1,
    d.rCN.2.2.1, d.os0⟩ : RefGraftCompTreesPassIn))
  rw [show refGraftBuildCompTreesModel d.cap d.mX d.S_base d.localCap d.B d.numV d.rCN.2.2.2.2.1
    d.rCN.2.2.2.2.2 d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
    d.rIf.1 d.rIf.2 d.isUnb d.blkOfCid d.blk d.rCN.2.1 d.rCN.2.2.1 d.numComps d.os0 = d.rT from rfl]
  sep_apply (p2_mid_to_trees d pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface
    pExpOrd pCompHead pCompCount pLastNode pCnNode pCnNext pLeft pRight pHeight pInBlk pIsUnb
    pBlkOfCid).symm
  sep_apply (Assn.list_le_block (a := pCtx) (RefGraftCompCtx.toList_length
      (refGraftP2Ctx d pLeft pRight pBagLen pBag pHeight pInX pInBlk pMapV pCompId pCnNode
        pCnNext pIsUnb pBlkOfCid pBlk pCompHead pCompCount pIfaceLen pIface)))
  sep_apply p2_post_pack d pEdgeU pEdgeV pBlk pBagLen pBag pInX pMapV pCompId pIfaceLen pIface
    pExpOrd pCompHead pCompCount pLastNode pCnNode pCnNext pCtx pLeft pRight pHeight pInBlk
    pIsUnb pBlkOfCid pInF pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag pUnitRoot
    pUnitWeight
  rw [hQpost.1]; clear hQpost
  sep_step -- return nCN
  -- The cost: `refGraftPhase2_cost_le`, with the number of nodes of the trees.
  have hcost := refGraftPhase2_cost_le (nC := d.numComps) (nE := d.nEdges) (nB := d.nBlk)
    (L := d.localCap) (M := d.maxNodes) (Kf := Kf) (Kif := Kif) (Kcn := Kcn) (Kt := Kt) htot
  unfold refGraftPhase2Cost
  simp only [RefGraftCompTreesPassIn.totalCompNodes]
  unfold RefGraftPhase2In.totalNodes at hcost
  wr_omega

end RefGraftPhase2

end MinorDecomp.Dyn
