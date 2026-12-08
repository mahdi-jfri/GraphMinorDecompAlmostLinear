module

public import MinorDecomp.Dyn.WramRefineGraftPhase3Copy
public import MinorDecomp.Dyn.WramRefineGraftTree2f

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 3 of the graft as one procedure (`refGraftPhase3`)

Phase 3 of the graft hangs the trees of the units below the leaves of `D_X`. It works on the local
arrays, which already hold the trees of the units from Phase 2 above the first `mX` slots. The
procedure `refGraftPhase3` runs the subroutines of this phase in order.

1. `refGraftCopyDXMeta`, `refGraftDedupRight` and `refGraftCopyDXBags` copy `D_X` into the first
   `mX` slots of the local arrays.
2. `refGraftBfsS` searches the decomposition `Ds` from its root. It finds the depth of each node of
   `Ds` and, for each vertex of `X`, its top node plus one in `mapV`.
3. `refGraftFindLeavesLoop` finds, for each unit, the leaf of `D_X` that its interface goes to.
4. `refGraftClearMapVS` clears `mapV` again.
5. `fill` clears the counts of the leaves, and `refGraftGroupByLeaf` lists the units of each leaf.
6. `refGraftBuildLogTbl` writes a table of `log₂`, and `refGraftBuildWeightedTreesU` builds below
   each leaf a weighted tree whose leaves are the trees of its units.

The spec states the result by the models of the subroutines (`RefGraftPhase3In.stF` for the local
arrays). The pre states the facts that the subroutines ask for (`RefGraftPhase3Valid`). The caller
derives them from the bridges of Phase 3 (`refGraft_dx_copy_spec`, `refGraft_bfsS_spec`,
`refGraft_phase3a_spec` and `refGraft_phase3b_spec`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

section RefGraftPhase3

/-- Phase 3 of the graft. It returns the first free local slot after the weighted trees. -/
wram_def refGraftPhase3 (fillP copyMetaP dedupP copyBagsP bfsP leavesP clearP groupP logP
    treesP : ℕ)
    (mX, capX, localCap, BX, B, ms, rootX, numComps, nLog, nf0, cap,
     pXPar, pXLeft, pXRight, pXBL, pXBag, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag,
     pQueue, pDepS, pMapV, pIfaceLen, pIface, pTargetLeaf, pLeafHead, pLeafNext, pLeafCount,
     pUnitWeight, pUnitRoot, pLogTbl, pOut3, pBCount, pBOff, pBCur, pBItems, pBRoots) {
  _a := copyMetaP(mX, capX, localCap, pXPar, pXLeft, pXRight, pXBL, pLocPar, pLocLeft,
    pLocRight, pLocBL)
  _b := dedupP(mX, localCap, pLocLeft, pLocRight)
  _c := copyBagsP(mX, BX, B, pXBL, pXBag, pLocBag)
  _d := bfsP(ms, rootX, B, localCap, pLocLeft, pLocRight, pLocBL, pLocBag, pQueue, pDepS, pMapV)
  _e := leavesP(numComps, rootX, B, pLocRight, pLocBL, pLocBag, pIfaceLen, pIface, pMapV, pDepS,
    pTargetLeaf)
  _f := clearP(ms, B, pLocBL, pLocBag, pMapV)
  _g := fillP(pLeafCount, mX, 0)
  _h := groupP(numComps, pTargetLeaf, pLeafHead, pLeafNext, pLeafCount)
  _i := logP(nLog, pLogTbl)
  nf := treesP(mX, nf0, B, localCap, cap, pLeafHead, pLeafCount, pLeafNext, pUnitWeight,
    pUnitRoot, pLogTbl, pOut3, pBCount, pBOff, pBCur, pBItems, pBRoots, pLocPar, pLocLeft,
    pLocRight, pLocBL, pLocBag)
  return nf
}

/-- The input of Phase 3: the sizes of `D_X`, of the local arrays and of `Ds`, the root of `Ds`,
the number of units, the size of the table of `log₂`, the first free local slot and the bound on
the weights; the arrays of `D_X`; the local arrays; the work arrays of the search; the interfaces
of the units; the arrays of the leaves; the weights and roots of the trees of the units; and the
work arrays of the weighted trees. -/
structure RefGraftPhase3In where
  mX : ℕ
  capX : ℕ
  localCap : ℕ
  BX : ℕ
  B : ℕ
  ms : ℕ
  rootX : ℕ
  numComps : ℕ
  nLog : ℕ
  nf0 : ℕ
  cap : ℕ
  xPar : List ℕ
  xLeft : List ℕ
  xRight : List ℕ
  xBL : List ℕ
  xBag : List ℕ
  locPar0 : List ℕ
  locLeft0 : List ℕ
  locRight0 : List ℕ
  locBL0 : List ℕ
  locBag0 : List ℕ
  queue0 : List ℕ
  depS0 : List ℕ
  mapV0 : List ℕ
  ifaceLen : List ℕ
  ifaceFlat : List ℕ
  targetLeaf0 : List ℕ
  leafHead0 : List ℕ
  leafNext0 : List ℕ
  leafCount0 : List ℕ
  unitWeight : List ℕ
  unitRoot : List ℕ
  logTbl0 : List ℕ
  out3 : List ℕ
  bCount0 : List ℕ
  bOff0 : List ℕ
  bCur0 : List ℕ
  bItems0 : List ℕ
  bRoots0 : List ℕ

namespace RefGraftPhase3In

variable (d : RefGraftPhase3In)

/-- The links and bag sizes of `D_X` in the local arrays. -/
def dxMeta : List ℕ × List ℕ × List ℕ × List ℕ :=
  refGraftCopyDXMetaModel d.capX d.localCap d.xPar d.xLeft d.xRight d.xBL d.mX
    (d.locPar0, d.locLeft0, d.locRight0, d.locBL0)

/-- The right children after the repeats are cleared. -/
def locRight1 : List ℕ := refGraftDedupRightModel d.localCap d.dxMeta.2.1 d.mX d.dxMeta.2.2.1

/-- The local bags with the bags of `D_X`. -/
def locBag1 : List ℕ := refGraftCopyDXBagsModel d.BX d.B d.xBL d.xBag d.mX d.locBag0

/-- The input of the search of `Ds`. -/
def bfsIn : RefGraftBfsSIn :=
  ⟨d.ms, d.rootX, d.B, d.localCap, d.dxMeta.2.1, d.locRight1, d.dxMeta.2.2.2, d.locBag1, d.queue0,
    d.depS0, d.mapV0⟩

/-- The result of the search: the end of the queue, the queue, the depths and `mapV`. -/
def bfs : ℕ × List ℕ × List ℕ × List ℕ :=
  refGraftBfsSModel d.ms d.B d.localCap d.dxMeta.2.1 d.locRight1 d.dxMeta.2.2.2 d.locBag1 d.ms
    (1, d.queue0.set 0 d.rootX, d.depS0.set d.rootX 0, d.mapV0)

/-- The target leaves of the first `cid` units. -/
def tlAt (cid : ℕ) : List ℕ :=
  refGraftFindLeavesLoopModel d.rootX d.B d.localCap d.locRight1 d.dxMeta.2.2.2 d.locBag1
    d.ifaceLen d.ifaceFlat d.bfs.2.2.2 d.bfs.2.2.1 cid d.targetLeaf0

/-- The target leaves of all the units. -/
def tl : List ℕ := d.tlAt d.numComps

/-- `mapV` after it is cleared. -/
def mapV2 : List ℕ := refGraftClearMapVSModel d.B d.dxMeta.2.2.2 d.locBag1 d.ms d.bfs.2.2.2

/-- The lists of units of the leaves: the heads, the links and the counts. -/
def grp : List ℕ × List ℕ × List ℕ :=
  refGraftGroupByLeafModel d.tl d.numComps (d.leafHead0, d.leafNext0, List.replicate d.mX 0)

/-- The state before the weighted trees are built. -/
def st0 : RefGraftLeafBuildState :=
  ⟨d.nf0, d.bCount0, d.bOff0, d.bCur0, d.bItems0, d.bRoots0, d.dxMeta.1, d.dxMeta.2.1, d.locRight1,
    d.dxMeta.2.2.2, d.locBag1⟩

/-- The input of the builder of the weighted trees. -/
def treesIn : RefGraftBuildWeightedUIn :=
  ⟨d.mX, d.B, d.localCap, d.cap, d.grp.1, d.grp.2.2, d.grp.2.1, d.unitWeight, d.unitRoot,
    refGraftLogTblList d.nLog, d.out3, d.st0⟩

/-- The state after the weighted trees are built. -/
def stF : RefGraftLeafBuildState :=
  refGraftBuildWeightedTreesModelU d.B d.localCap d.grp.1 d.grp.2.2 d.grp.2.1 d.unitWeight
    d.unitRoot d.mX d.st0

end RefGraftPhase3In

/-- The facts that the subroutines of Phase 3 ask for: the sizes and lengths of the arrays, the
bag sizes of `D_X`, the facts of the search, of the target leaves, of the clearing and of the
builder of the weighted trees, the sum of the counts of the leaves, and the word size. -/
irreducible_def RefGraftPhase3Valid (ws : ℕ) (d : RefGraftPhase3In) : Prop :=
  d.mX ≤ d.xPar.length ∧ d.mX ≤ d.xLeft.length ∧ d.mX ≤ d.xRight.length ∧
  d.mX ≤ d.xBL.length ∧ d.xBag.length = d.capX * d.BX ∧
  d.mX ≤ d.capX ∧ d.mX ≤ d.localCap ∧ d.BX ≤ d.B ∧ d.ms ≤ d.localCap ∧
  d.locPar0.length = d.localCap ∧ d.locLeft0.length = d.localCap ∧
  d.locRight0.length = d.localCap ∧ d.locBL0.length = d.localCap ∧
  d.locBag0.length = d.localCap * d.B ∧
  (∀ u < d.mX, d.xBL.getD u 0 ≤ d.BX) ∧
  RefGraftBfsSValid d.bfsIn ∧
  d.targetLeaf0.length = d.numComps ∧
  (∀ cid < d.numComps,
    RefGraftFindOneLeafValid ⟨cid, d.rootX, d.B, d.localCap, d.numComps, d.locRight1,
      d.dxMeta.2.2.2, d.locBag1, d.ifaceLen, d.ifaceFlat, d.bfs.2.2.2, d.bfs.2.2.1, d.tlAt cid⟩) ∧
  (∀ r < d.ms, d.dxMeta.2.2.2.getD r 0 ≤ d.B ∧
    ∀ j < d.dxMeta.2.2.2.getD r 0, (flatRow d.locBag1 d.B r).getD j 0 < d.bfs.2.2.2.length) ∧
  d.leafHead0.length = d.mX ∧ d.leafNext0.length = d.numComps ∧ d.leafCount0.length = d.mX ∧
  (∀ cid < d.numComps, d.tl.getD cid 0 < d.mX) ∧
  2 ≤ d.nLog ∧ d.logTbl0.length = d.nLog ∧
  RefGraftBuildWeightedUValid ws d.treesIn ∧
  refGraftLeafCountSum d.grp.2.2 d.mX ≤ d.numComps ∧
  d.capX * d.BX + d.localCap * d.B + d.numComps * d.B + d.capX + 3 * d.localCap + d.numComps +
    d.mX + d.nLog + d.B + 64 < 2 ^ ws

/-- The cost of Phase 3: the copy of `D_X`, the search of `Ds`, the target leaves and the weighted
trees. -/
def refGraftPhase3Cost (d : RefGraftPhase3In) : ℕ :=
  (d.mX + d.ms) * (d.B + 1) + d.numComps * (d.B * d.B + 1) + d.nLog + 1

/-- Opaque bundle of the 28 input arrays of `refGraftPhase3`, so callers frame Phase 3 as 1 atom. -/
irreducible_def refGraftPhase3PreHeap (d : RefGraftPhase3In)
    (pXPar pXLeft pXRight pXBL pXBag pLocPar pLocLeft pLocRight pLocBL pLocBag pQueue pDepS
     pMapV pIfaceLen pIface pTargetLeaf pLeafHead pLeafNext pLeafCount pUnitWeight pUnitRoot
     pLogTbl pOut3 pBCount pBOff pBCur pBItems pBRoots : ℕ) : Assn :=
  Assn.list pXPar d.xPar * Assn.list pXLeft d.xLeft * Assn.list pXRight d.xRight *
  Assn.list pXBL d.xBL * Assn.list pXBag d.xBag * Assn.list pLocPar d.locPar0 *
  Assn.list pLocLeft d.locLeft0 * Assn.list pLocRight d.locRight0 *
  Assn.list pLocBL d.locBL0 * Assn.list pLocBag d.locBag0 * Assn.list pQueue d.queue0 *
  Assn.list pDepS d.depS0 * Assn.list pMapV d.mapV0 * Assn.list pIfaceLen d.ifaceLen *
  Assn.list pIface d.ifaceFlat * Assn.list pTargetLeaf d.targetLeaf0 *
  Assn.list pLeafHead d.leafHead0 * Assn.list pLeafNext d.leafNext0 *
  Assn.list pLeafCount d.leafCount0 * Assn.list pUnitWeight d.unitWeight *
  Assn.list pUnitRoot d.unitRoot * Assn.list pLogTbl d.logTbl0 * Assn.list pOut3 d.out3 *
  Assn.list pBCount d.bCount0 * Assn.list pBOff d.bOff0 * Assn.list pBCur d.bCur0 *
  Assn.list pBItems d.bItems0 * Assn.list pBRoots d.bRoots0

/-- Opaque bundle of the 28 output arrays of `refGraftPhase3`, so callers frame Phase 3 as 1 atom. -/
irreducible_def refGraftPhase3PostHeap (d : RefGraftPhase3In)
    (pXPar pXLeft pXRight pXBL pXBag pLocPar pLocLeft pLocRight pLocBL pLocBag pQueue pDepS
     pMapV pIfaceLen pIface pTargetLeaf pLeafHead pLeafNext pLeafCount pUnitWeight pUnitRoot
     pLogTbl pOut3 pBCount pBOff pBCur pBItems pBRoots : ℕ) : Assn :=
  Assn.list pXPar d.xPar * Assn.list pXLeft d.xLeft * Assn.list pXRight d.xRight *
  Assn.list pXBL d.xBL * Assn.list pXBag d.xBag * Assn.list pLocPar d.stF.locPar *
  Assn.list pLocLeft d.stF.locLeft * Assn.list pLocRight d.stF.locRight *
  Assn.list pLocBL d.stF.locBL * Assn.list pLocBag d.stF.locBag *
  Assn.list pQueue d.bfs.2.1 * Assn.list pDepS d.bfs.2.2.1 * Assn.list pMapV d.mapV2 *
  Assn.list pIfaceLen d.ifaceLen * Assn.list pIface d.ifaceFlat *
  Assn.list pTargetLeaf d.tl * Assn.list pLeafHead d.grp.1 * Assn.list pLeafNext d.grp.2.1 *
  Assn.list pLeafCount d.grp.2.2 * Assn.list pUnitWeight d.unitWeight *
  Assn.list pUnitRoot d.unitRoot * Assn.list pLogTbl (refGraftLogTblList d.nLog) *
  Assn.block pOut3 3 *
  Assn.list pBCount d.stF.bCount * Assn.list pBOff d.stF.bOff * Assn.list pBCur d.stF.bCur *
  Assn.list pBItems d.stF.bItems * Assn.list pBRoots d.stF.bRoots

/-- **Specification of `refGraftPhase3`.** The arguments are eleven scalars and twenty-eight
addresses. The post gives the local arrays, the work arrays of the search, the target leaves,
the lists of the leaves, the table of `log₂` and the work arrays of the weighted trees by the
models of `RefGraftPhase3In`. The three words at `pOut3` come back as a block. -/
def refGraftPhase3Spec (ws : ℕ) : Spec RefGraftPhase3In where
  pre := fun d args =>
    ⨆ (pXPar : ℕ) (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ) (pLocPar : ℕ)
      (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ) (pLocBag : ℕ) (pQueue : ℕ) (pDepS : ℕ)
      (pMapV : ℕ) (pIfaceLen : ℕ) (pIface : ℕ) (pTargetLeaf : ℕ) (pLeafHead : ℕ)
      (pLeafNext : ℕ) (pLeafCount : ℕ) (pUnitWeight : ℕ) (pUnitRoot : ℕ) (pLogTbl : ℕ)
      (pOut3 : ℕ) (pBCount : ℕ) (pBOff : ℕ) (pBCur : ℕ) (pBItems : ℕ) (pBRoots : ℕ),
      ⌜args = [d.mX, d.capX, d.localCap, d.BX, d.B, d.ms, d.rootX, d.numComps, d.nLog, d.nf0,
          d.cap, pXPar, pXLeft, pXRight, pXBL, pXBag, pLocPar, pLocLeft, pLocRight, pLocBL,
          pLocBag, pQueue, pDepS, pMapV, pIfaceLen, pIface, pTargetLeaf, pLeafHead, pLeafNext,
          pLeafCount, pUnitWeight, pUnitRoot, pLogTbl, pOut3, pBCount, pBOff, pBCur, pBItems,
          pBRoots] ∧
        RefGraftPhase3Valid ws d⌝ *
      refGraftPhase3PreHeap d pXPar pXLeft pXRight pXBL pXBag pLocPar pLocLeft pLocRight pLocBL
        pLocBag pQueue pDepS pMapV pIfaceLen pIface pTargetLeaf pLeafHead pLeafNext pLeafCount
        pUnitWeight pUnitRoot pLogTbl pOut3 pBCount pBOff pBCur pBItems pBRoots
  post := fun d args o =>
    ⨆ (pXPar : ℕ) (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ) (pLocPar : ℕ)
      (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ) (pLocBag : ℕ) (pQueue : ℕ) (pDepS : ℕ)
      (pMapV : ℕ) (pIfaceLen : ℕ) (pIface : ℕ) (pTargetLeaf : ℕ) (pLeafHead : ℕ)
      (pLeafNext : ℕ) (pLeafCount : ℕ) (pUnitWeight : ℕ) (pUnitRoot : ℕ) (pLogTbl : ℕ)
      (pOut3 : ℕ) (pBCount : ℕ) (pBOff : ℕ) (pBCur : ℕ) (pBItems : ℕ) (pBRoots : ℕ),
      ⌜args = [d.mX, d.capX, d.localCap, d.BX, d.B, d.ms, d.rootX, d.numComps, d.nLog, d.nf0,
          d.cap, pXPar, pXLeft, pXRight, pXBL, pXBag, pLocPar, pLocLeft, pLocRight, pLocBL,
          pLocBag, pQueue, pDepS, pMapV, pIfaceLen, pIface, pTargetLeaf, pLeafHead, pLeafNext,
          pLeafCount, pUnitWeight, pUnitRoot, pLogTbl, pOut3, pBCount, pBOff, pBCur, pBItems,
          pBRoots] ∧
        o = d.stF.nextFree⌝ *
      refGraftPhase3PostHeap d pXPar pXLeft pXRight pXBL pXBag pLocPar pLocLeft pLocRight pLocBL
        pLocBag pQueue pDepS pMapV pIfaceLen pIface pTargetLeaf pLeafHead pLeafNext pLeafCount
        pUnitWeight pUnitRoot pLogTbl pOut3 pBCount pBOff pBCur pBItems pBRoots

/-- The sum of the costs of the subroutines of Phase 3 is within the constant times
`refGraftPhase3Cost`. Here `S` is the sum of the counts of the leaves, at most the number of
units. -/
lemma refGraftPhase3_cost_le {mX ms nC nLog B S Kf Kl : ℕ} (hS : S ≤ nC) :
    110 * mX + 40 * mX + mX * (35 * B + 60) + ms * (55 * B + 145) +
      Kl * (nC * (B * B + 1) + 1) + ms * (35 * B + 65) + Kf * (mX + 1) + 70 * nC + 45 * nLog +
      (S * (35 * B + 1850) + 60 * mX) + 500 ≤
    (3000 + Kf + Kl) * ((mX + ms) * (B + 1) + nC * (B * B + 1) + nLog + 1) := by
  have hB : B ≤ B * B + 1 := by wr_nlinarith
  have hS1 : S * (35 * B + 1850) ≤ 1885 * (nC * (B * B + 1)) :=
    calc S * (35 * B + 1850) ≤ nC * (35 * B + 1850) := Nat.mul_le_mul_right _ hS
      _ ≤ nC * (1885 * (B * B + 1)) := Nat.mul_le_mul_left _ (by wr_omega)
      _ = 1885 * (nC * (B * B + 1)) := by ring
  have hnC : nC ≤ nC * (B * B + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  rw [show mX * (35 * B + 60) = 35 * (mX * B) + 60 * mX by ring,
    show ms * (55 * B + 145) = 55 * (ms * B) + 145 * ms by ring,
    show ms * (35 * B + 65) = 35 * (ms * B) + 65 * ms by ring,
    show (mX + ms) * (B + 1) = mX * B + mX + (ms * B + ms) by ring]
  generalize hc : mX * B + mX + (ms * B + ms) + nC * (B * B + 1) + nLog + 1 = c
  have h1 : Kl * (nC * (B * B + 1) + 1) ≤ Kl * c := Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : Kf * (mX + 1) ≤ Kf * c := Nat.mul_le_mul_left _ (by wr_omega)
  have hR : (3000 + Kf + Kl) * c = 3000 * c + Kf * c + Kl * c := by ring
  wr_omega

private lemma p3_hide_Q {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, (Q' = Q ∧ True) → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q :=
  h Q ⟨rfl, trivial⟩

private irreducible_def p3XRO (d : RefGraftPhase3In)
    (pXPar pXLeft pXRight pXBL pXBag : ℕ) : Assn :=
  Assn.list pXPar d.xPar * Assn.list pXLeft d.xLeft * Assn.list pXRight d.xRight *
  Assn.list pXBL d.xBL * Assn.list pXBag d.xBag

private irreducible_def p3Pre11_15 (d : RefGraftPhase3In)
    (pQueue pDepS pMapV pIfaceLen pIface : ℕ) : Assn :=
  Assn.list pQueue d.queue0 * Assn.list pDepS d.depS0 * Assn.list pMapV d.mapV0 *
  Assn.list pIfaceLen d.ifaceLen * Assn.list pIface d.ifaceFlat

private irreducible_def p3Pre16_19 (d : RefGraftPhase3In)
    (pTargetLeaf pLeafHead pLeafNext pLeafCount : ℕ) : Assn :=
  Assn.list pTargetLeaf d.targetLeaf0 * Assn.list pLeafHead d.leafHead0 *
  Assn.list pLeafNext d.leafNext0 * Assn.list pLeafCount d.leafCount0

private irreducible_def p3Pre20_28 (d : RefGraftPhase3In)
    (pUnitWeight pUnitRoot pLogTbl pOut3 pBCount pBOff pBCur pBItems pBRoots : ℕ) : Assn :=
  Assn.list pUnitWeight d.unitWeight * Assn.list pUnitRoot d.unitRoot *
  Assn.list pLogTbl d.logTbl0 * Assn.list pOut3 d.out3 *
  Assn.list pBCount d.bCount0 * Assn.list pBOff d.bOff0 * Assn.list pBCur d.bCur0 *
  Assn.list pBItems d.bItems0 * Assn.list pBRoots d.bRoots0

private irreducible_def p3Post11_16 (d : RefGraftPhase3In)
    (pQueue pDepS pMapV pIfaceLen pIface pTargetLeaf : ℕ) : Assn :=
  Assn.list pQueue d.bfs.2.1 * Assn.list pDepS d.bfs.2.2.1 * Assn.list pMapV d.mapV2 *
  Assn.list pIfaceLen d.ifaceLen * Assn.list pIface d.ifaceFlat * Assn.list pTargetLeaf d.tl

private lemma p3_pre_unpack (d : RefGraftPhase3In)
    (pXPar pXLeft pXRight pXBL pXBag pLocPar pLocLeft pLocRight pLocBL pLocBag pQueue pDepS
     pMapV pIfaceLen pIface pTargetLeaf pLeafHead pLeafNext pLeafCount pUnitWeight pUnitRoot
     pLogTbl pOut3 pBCount pBOff pBCur pBItems pBRoots : ℕ) :
    refGraftPhase3PreHeap d pXPar pXLeft pXRight pXBL pXBag pLocPar pLocLeft pLocRight pLocBL
      pLocBag pQueue pDepS pMapV pIfaceLen pIface pTargetLeaf pLeafHead pLeafNext pLeafCount
      pUnitWeight pUnitRoot pLogTbl pOut3 pBCount pBOff pBCur pBItems pBRoots =
    Assn.list pXPar d.xPar * Assn.list pXLeft d.xLeft * Assn.list pXRight d.xRight *
    Assn.list pXBL d.xBL * Assn.list pXBag d.xBag * Assn.list pLocPar d.locPar0 *
    Assn.list pLocLeft d.locLeft0 * Assn.list pLocRight d.locRight0 *
    Assn.list pLocBL d.locBL0 * Assn.list pLocBag d.locBag0 *
    p3Pre11_15 d pQueue pDepS pMapV pIfaceLen pIface *
    p3Pre16_19 d pTargetLeaf pLeafHead pLeafNext pLeafCount *
    p3Pre20_28 d pUnitWeight pUnitRoot pLogTbl pOut3 pBCount pBOff pBCur pBItems pBRoots := by
  rw [refGraftPhase3PreHeap_def, p3Pre11_15_def, p3Pre16_19_def, p3Pre20_28_def]
  simp only [← mul_assoc]

private lemma p3_post_pack (d : RefGraftPhase3In)
    (pXPar pXLeft pXRight pXBL pXBag pLocPar pLocLeft pLocRight pLocBL pLocBag pQueue pDepS
     pMapV pIfaceLen pIface pTargetLeaf pLeafHead pLeafNext pLeafCount pUnitWeight pUnitRoot
     pLogTbl pOut3 pBCount pBOff pBCur pBItems pBRoots : ℕ) :
    p3XRO d pXPar pXLeft pXRight pXBL pXBag *
    RefGraftLocTreeBagAssn pLocPar pLocLeft pLocRight pLocBL pLocBag d.stF.locPar d.stF.locLeft
      d.stF.locRight d.stF.locBL d.stF.locBag *
    p3Post11_16 d pQueue pDepS pMapV pIfaceLen pIface pTargetLeaf *
    Assn.list pLeafHead d.grp.1 * Assn.list pLeafCount d.grp.2.2 *
    RefGraftLeafROAssn pLeafNext pUnitWeight pUnitRoot pLogTbl d.grp.2.1 d.unitWeight d.unitRoot
      (refGraftLogTblList d.nLog) *
    Assn.block pOut3 3 *
    RefGraftBucketScrAssn pBCount pBOff pBCur pBItems pBRoots d.stF.bCount d.stF.bOff d.stF.bCur
      d.stF.bItems d.stF.bRoots =
    refGraftPhase3PostHeap d pXPar pXLeft pXRight pXBL pXBag pLocPar pLocLeft pLocRight pLocBL
      pLocBag pQueue pDepS pMapV pIfaceLen pIface pTargetLeaf pLeafHead pLeafNext pLeafCount
      pUnitWeight pUnitRoot pLogTbl pOut3 pBCount pBOff pBCur pBItems pBRoots := by
  rw [refGraftPhase3PostHeap_def, p3XRO_def, RefGraftLocTreeBagAssn_def, p3Post11_16_def,
    RefGraftLeafROAssn_def, RefGraftBucketScrAssn_def]
  have hswap : ∀ P h c n u1 u2 l : Assn,
      P * h * c * (n * u1 * u2 * l) = P * h * n * c * u1 * u2 * l := fun _ _ _ _ _ _ _ => by ac_rfl
  rw [hswap _ (Assn.list pLeafHead d.grp.1) (Assn.list pLeafCount d.grp.2.2)
    (Assn.list pLeafNext d.grp.2.1)]
  simp only [← mul_assoc]

set_option maxHeartbeats 2000000 in
/-- **Phase 3 meets its spec**, for callees with the costs of their `_meets` theorems. -/
theorem refGraftPhase3_meets {ws : ℕ} {prog : Program}
    {f fillP copyMetaP dedupP copyBagsP bfsP leavesP clearP groupP logP treesP Kf Kl : ℕ}
    (hp : prog.procs[f]? = some (refGraftPhase3 fillP copyMetaP dedupP copyBagsP bfsP leavesP
      clearP groupP logP treesP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kf * (x.1.length + 1)))
    (hmeta : Meets ws prog copyMetaP ((refGraftCopyDXMetaSpec ws).withCost fun d _ =>
      110 * d.mX + 30))
    (hdedup : Meets ws prog dedupP ((refGraftDedupRightSpec ws).withCost fun d _ =>
      40 * d.mX + 20))
    (hbags : Meets ws prog copyBagsP ((refGraftCopyDXBagsSpec ws).withCost fun d _ =>
      d.mX * (35 * d.B + 60) + 20))
    (hbfs : Meets ws prog bfsP ((refGraftBfsSSpec ws).withCost fun d _ =>
      d.ms * (55 * d.B + 145) + 45))
    (hleaves : Meets ws prog leavesP ((refGraftFindLeavesLoopSpec ws).withCost fun d _ =>
      Kl * (d.numComps * (d.B * d.B + 1) + 1)))
    (hclear : Meets ws prog clearP ((refGraftClearMapVSSpec ws).withCost fun d _ =>
      d.ms * (35 * d.B + 65) + 30))
    (hgroup : Meets ws prog groupP ((refGraftGroupByLeafSpec ws).withCost fun d _ =>
      70 * d.numComps + 30))
    (hlog : Meets ws prog logP ((refGraftBuildLogTblSpec ws).withCost fun (n, _) _ =>
      45 * n + 35))
    (htrees : Meets ws prog treesP ((refGraftBuildWeightedTreesUSpec ws).withCost fun d _ =>
      refGraftLeafCountSum d.leafCount d.mX * (35 * d.B + 1850) + 60 * d.mX + 35)) :
    Meets ws prog f ((refGraftPhase3Spec ws).withCost fun d _ =>
      (3000 + Kf + Kl) * refGraftPhase3Cost d) := by
  sep_enter d with hvalid
  rw [RefGraftPhase3Valid_def] at hvalid
  rcases hvalid with ⟨hxpL, hxlL, hxrL, hxblL, hxbL, hmc, hml, hBX, hms, hlp, hll, hlr, hlbl,
    hlbag, hblOk, hbfsV, htl0, hleafV, hclrV, hlh, hln, hlc, htgt, hlog2, hlogL, htrV, hsum,
    hws⟩
  sep_words
  apply p3_hide_Q; intro Qpost hQpost
  sep_apply p3_pre_unpack d pXPar pXLeft pXRight pXBL pXBag pLocPar pLocLeft pLocRight pLocBL
    pLocBag pQueue pDepS pMapV pIfaceLen pIface pTargetLeaf pLeafHead pLeafNext pLeafCount
    pUnitWeight pUnitRoot pLogTbl pOut3 pBCount pBOff pBCur pBItems pBRoots
  -- Step 1: the copy of `D_X`.
  have hwM : d.mX + d.capX + d.localCap + 32 < 2 ^ ws := by wr_omega
  sep_step from ((⟨d.mX, d.capX, d.localCap, d.xPar, d.xLeft, d.xRight, d.xBL, d.locPar0,
    d.locLeft0, d.locRight0, d.locBL0⟩ : RefGraftCopyDXMetaIn))
  rw [show refGraftCopyDXMetaModel d.capX d.localCap d.xPar d.xLeft d.xRight d.xBL d.mX
    (d.locPar0, d.locLeft0, d.locRight0, d.locBL0) = d.dxMeta from rfl]
  obtain ⟨hm1, hm2, hm3, hm4⟩ := refGraftCopyDXMetaModel_lengths d.capX d.localCap d.xPar
    d.xLeft d.xRight d.xBL d.mX (d.locPar0, d.locLeft0, d.locRight0, d.locBL0)
  change d.dxMeta.1.length = d.locPar0.length at hm1
  change d.dxMeta.2.1.length = d.locLeft0.length at hm2
  change d.dxMeta.2.2.1.length = d.locRight0.length at hm3
  change d.dxMeta.2.2.2.length = d.locBL0.length at hm4
  have hwD : d.mX + d.localCap + 32 < 2 ^ ws := by wr_omega
  sep_step from ((⟨d.mX, d.localCap, d.dxMeta.2.1, d.dxMeta.2.2.1⟩ : RefGraftDedupRightIn))
  rw [show refGraftDedupRightModel d.localCap d.dxMeta.2.1 d.mX d.dxMeta.2.2.1 = d.locRight1
    from rfl]
  have hwB : d.capX * d.BX + d.localCap * d.B + d.mX + d.B + 32 < 2 ^ ws := by wr_omega
  sep_step from ((⟨d.mX, d.BX, d.B, d.capX, d.localCap, d.xBL, d.xBag, d.locBag0⟩ :
    RefGraftCopyDXBagsIn))
  rw [show refGraftCopyDXBagsModel d.BX d.B d.xBL d.xBag d.mX d.locBag0 = d.locBag1 from rfl]
  have hb1 : d.locBag1.length = d.localCap * d.B :=
    (refGraftCopyDXBagsModel_spec hxbL hlbag hBX d.mX hml hmc hblOk).1
  -- Fold `pXPar..pXBag` into `p3XRO` for the rest of Phase 3.
  sep_apply (p3XRO_def d pXPar pXLeft pXRight pXBL pXBag).symm
  -- Step 2: the search of `Ds`.
  sep_apply p3Pre11_15_def d pQueue pDepS pMapV pIfaceLen pIface
  have hwS : d.localCap * d.B + d.localCap + 2 * d.ms + d.B + 64 < 2 ^ ws := by wr_omega
  change RefGraftBfsSValid ⟨d.ms, d.rootX, d.B, d.localCap, d.dxMeta.2.1, d.locRight1,
    d.dxMeta.2.2.2, d.locBag1, d.queue0, d.depS0, d.mapV0⟩ at hbfsV
  sep_step from ((⟨d.ms, d.rootX, d.B, d.localCap, d.dxMeta.2.1, d.locRight1, d.dxMeta.2.2.2,
    d.locBag1, d.queue0, d.depS0, d.mapV0⟩ : RefGraftBfsSIn))
  rw [show refGraftBfsSModel d.ms d.B d.localCap d.dxMeta.2.1 d.locRight1 d.dxMeta.2.2.2
    d.locBag1 d.ms (1, d.queue0.set 0 d.rootX, d.depS0.set d.rootX 0, d.mapV0) = d.bfs from rfl]
  -- Step 3: the target leaves.
  sep_apply p3Pre16_19_def d pTargetLeaf pLeafHead pLeafNext pLeafCount
  have hwL : d.localCap * d.B + d.numComps * d.B + d.localCap + d.numComps + d.B + 64 < 2 ^ ws :=
    by wr_omega
  sep_apply (show Assn.list pLocRight d.locRight1 * Assn.list pLocBL d.dxMeta.2.2.2 *
      Assn.list pLocBag d.locBag1 * Assn.list pIfaceLen d.ifaceLen * Assn.list pIface d.ifaceFlat *
      Assn.list pMapV d.bfs.2.2.2 * Assn.list pDepS d.bfs.2.2.1 =
      RefGraftFindLeafROAssn pLocRight pLocBL pLocBag pIfaceLen pIface pMapV pDepS d.locRight1
        d.dxMeta.2.2.2 d.locBag1 d.ifaceLen d.ifaceFlat d.bfs.2.2.2 d.bfs.2.2.1 from by
    rw [RefGraftFindLeafROAssn_def])
  sep_step from ((⟨d.numComps, d.rootX, d.B, d.localCap, d.locRight1, d.dxMeta.2.2.2, d.locBag1,
    d.ifaceLen, d.ifaceFlat, d.bfs.2.2.2, d.bfs.2.2.1, d.targetLeaf0⟩ : RefGraftFindLeavesLoopIn))
  sep_apply (show RefGraftFindLeafROAssn pLocRight pLocBL pLocBag pIfaceLen pIface pMapV pDepS
      d.locRight1 d.dxMeta.2.2.2 d.locBag1 d.ifaceLen d.ifaceFlat d.bfs.2.2.2 d.bfs.2.2.1 =
      Assn.list pLocRight d.locRight1 * Assn.list pLocBL d.dxMeta.2.2.2 *
      Assn.list pLocBag d.locBag1 * Assn.list pIfaceLen d.ifaceLen * Assn.list pIface d.ifaceFlat *
      Assn.list pMapV d.bfs.2.2.2 * Assn.list pDepS d.bfs.2.2.1 from by
    rw [RefGraftFindLeafROAssn_def])
  rw [show refGraftFindLeavesLoopModel d.rootX d.B d.localCap d.locRight1 d.dxMeta.2.2.2
    d.locBag1 d.ifaceLen d.ifaceFlat d.bfs.2.2.2 d.bfs.2.2.1 d.numComps d.targetLeaf0 = d.tl
    from rfl]
  -- Step 4: clear `mapV`.
  have hwC : d.localCap * d.B + d.ms + d.B + 32 < 2 ^ ws := by wr_omega
  have hm4' : d.dxMeta.2.2.2.length = d.localCap := by rw [hm4, hlbl]
  sep_step from ((⟨d.ms, d.B, d.localCap, d.dxMeta.2.2.2, d.locBag1, d.bfs.2.2.2⟩ :
    RefGraftClearMapVSIn))
  rw [show refGraftClearMapVSModel d.B d.dxMeta.2.2.2 d.locBag1 d.ms d.bfs.2.2.2 = d.mapV2
    from rfl]
  -- Step 5: the lists of units of the leaves.
  sep_step from ((d.leafCount0, 0))
  rw [hlc]
  have htlL : d.tl.length = d.numComps := by
    rw [show d.tl = refGraftFindLeavesLoopModel d.rootX d.B d.localCap d.locRight1 d.dxMeta.2.2.2
      d.locBag1 d.ifaceLen d.ifaceFlat d.bfs.2.2.2 d.bfs.2.2.1 d.numComps d.targetLeaf0 from rfl,
      refGraftFindLeavesLoopModel_length, htl0]
  have hz : ∀ ell < d.mX, (List.replicate d.mX 0).getD ell 0 = 0 := fun ell hell => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hell),
      List.getElem_replicate]
  have hwG : d.numComps + d.mX + 32 < 2 ^ ws := by wr_omega
  sep_step from ((⟨d.numComps, d.mX, d.tl, d.leafHead0, d.leafNext0, List.replicate d.mX 0⟩ :
    RefGraftGroupLeafIn))
  rw [show refGraftGroupByLeafModel d.tl d.numComps (d.leafHead0, d.leafNext0,
    List.replicate d.mX 0) = d.grp from rfl]
  -- Fold finished arrays `11..16` into `p3Post11_16`.
  sep_apply (p3Post11_16_def d pQueue pDepS pMapV pIfaceLen pIface pTargetLeaf).symm
  -- Step 6: the table of `log₂` and the weighted trees.
  sep_apply p3Pre20_28_def d pUnitWeight pUnitRoot pLogTbl pOut3 pBCount pBOff pBCur pBItems
    pBRoots
  have hwT : d.nLog + 16 < 2 ^ ws := by wr_omega
  sep_step from ((d.nLog, d.logTbl0))
  sep_apply (show Assn.list pLeafNext d.grp.2.1 * Assn.list pUnitWeight d.unitWeight *
      Assn.list pUnitRoot d.unitRoot * Assn.list pLogTbl (refGraftLogTblList d.nLog) =
      RefGraftLeafROAssn pLeafNext pUnitWeight pUnitRoot pLogTbl d.grp.2.1 d.unitWeight d.unitRoot
        (refGraftLogTblList d.nLog) from by rw [RefGraftLeafROAssn_def])
  sep_apply (show Assn.list pBCount d.bCount0 * Assn.list pBOff d.bOff0 *
      Assn.list pBCur d.bCur0 * Assn.list pBItems d.bItems0 * Assn.list pBRoots d.bRoots0 =
      RefGraftBucketScrAssn pBCount pBOff pBCur pBItems pBRoots d.st0.bCount d.st0.bOff
        d.st0.bCur d.st0.bItems d.st0.bRoots from by rw [RefGraftBucketScrAssn_def]; rfl)
  sep_apply (show Assn.list pLocPar d.dxMeta.1 * Assn.list pLocLeft d.dxMeta.2.1 *
      Assn.list pLocRight d.locRight1 * Assn.list pLocBL d.dxMeta.2.2.2 *
      Assn.list pLocBag d.locBag1 =
      RefGraftLocTreeBagAssn pLocPar pLocLeft pLocRight pLocBL pLocBag d.st0.locPar d.st0.locLeft
        d.st0.locRight d.st0.locBL d.st0.locBag from by rw [RefGraftLocTreeBagAssn_def]; rfl)
  change RefGraftBuildWeightedUValid ws ⟨d.mX, d.B, d.localCap, d.cap, d.grp.1, d.grp.2.2,
    d.grp.2.1, d.unitWeight, d.unitRoot, refGraftLogTblList d.nLog, d.out3, d.st0⟩ at htrV
  have hnf : d.st0.nextFree = d.nf0 := rfl
  sep_step from ((⟨d.mX, d.B, d.localCap, d.cap, d.grp.1, d.grp.2.2, d.grp.2.1, d.unitWeight,
    d.unitRoot, refGraftLogTblList d.nLog, d.out3, d.st0⟩ : RefGraftBuildWeightedUIn))
  rw [show refGraftBuildWeightedTreesModelU d.B d.localCap d.grp.1 d.grp.2.2 d.grp.2.1
    d.unitWeight d.unitRoot d.mX d.st0 = d.stF from rfl] at hnf_1 ⊢
  subst hnf_1
  sep_apply (Assn.list_le_block (a := pOut3) h_3)
  sep_apply p3_post_pack d pXPar pXLeft pXRight pXBL pXBag pLocPar pLocLeft pLocRight pLocBL
    pLocBag pQueue pDepS pMapV pIfaceLen pIface pTargetLeaf pLeafHead pLeafNext pLeafCount
    pUnitWeight pUnitRoot pLogTbl pOut3 pBCount pBOff pBCur pBItems pBRoots
  rw [hQpost.1]; clear hQpost
  sep_step -- return nf
  -- The cost: `refGraftPhase3_cost_le`.
  have hcost := refGraftPhase3_cost_le (mX := d.mX) (ms := d.ms) (nLog := d.nLog) (B := d.B)
    (Kf := Kf) (Kl := Kl) hsum
  unfold refGraftPhase3Cost
  wr_omega

end RefGraftPhase3

end MinorDecomp.Dyn
