module

public import MinorDecomp.Dyn.WramRefineGraftModChain5
public import MinorDecomp.Dyn.WramRefineGraftModStage2
public import MinorDecomp.Dyn.WramRefineGraftInstall3a

import Mathlib.Tactic.GCongr
import WordRAM.Sep.Bridge
import WordRAM.Sep.Tactic

/-!
# The fourth stage of the graft, part one (`refGraftStage4a`)

`refGraftStage4a` installs the new nodes in the active arrays (`refGraftInstallGeom`). The local
decomposition comes from Phase 3 in the buffers `24` to `28`, the queue of the explored nodes
from Phase 1 in buffer `0`, and the buffers `46` to `50` are the work arrays. The number `kNew`
of new nodes is `mX + nCN + numComps`, from the sizes of the earlier stages.

The post of `refGraftInstallGeom` names its outputs by `let`s. `refGraftInstallGeomOutSpec`
names them by functions of the input instead, so that the post of a call can be written out.
As in `WramRefineGraftModStage2`, the program runs on a spec with the buffers cut
(`refGraftStage4aRawSpec`), and pure lemmas turn it into `refGraftStage4aSpec`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## The outputs of the installation -/

/-- The slots of the new nodes: the top `kNew` entries of the free stack. -/
def refGraftGeomAlloc (d : RefGraftInstallGeomIn) : List ℕ :=
  (d.free0.drop (d.nFree - d.kNew)).take d.kNew

/-- The new links of the new nodes, as slots, for the local links `loc`. -/
def refGraftGeomRemap (d : RefGraftInstallGeomIn) (loc : List ℕ) : List ℕ :=
  (List.range d.kNew).map fun i =>
    refGraftRemapOne d.kNew d.localCap d.sBase d.cap (refGraftGeomAlloc d) d.blkL (loc.getD i 0)

/-- The new parents of the blockages, as slots. -/
def refGraftGeomAppPar (d : RefGraftInstallGeomIn) : List ℕ :=
  (List.range d.nBlk).map fun bIdx =>
    (refGraftGeomAlloc d).getD (d.locPar.getD (d.sBase + bIdx) 0) 0

/-- The arrays after the new nodes are written. -/
def refGraftGeomG1 (d : RefGraftInstallGeomIn) : TdGeomArrays :=
  installNodesModel d.B (refGraftGeomAlloc d) (refGraftGeomRemap d d.locPar)
    (refGraftGeomRemap d d.locLeft) (refGraftGeomRemap d d.locRight) (d.locBL.take d.kNew)
    (d.locBag.take (d.kNew * d.B)) (List.replicate (d.kNew * (d.B * d.B)) 0) d.g0 d.kNew

/-- The arrays after the explored nodes are retired. -/
def refGraftGeomRet (d : RefGraftInstallGeomIn) : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ :=
  refGraftRetireExpModel (d.nFree - d.kNew) d.cap d.expOrd d.nTot
    ((refGraftGeomG1 d).blList,
      reattachAppsModel (d.blkL.take d.nBlk) (refGraftGeomAppPar d) (refGraftGeomG1 d).parList
        d.nBlk,
      (refGraftGeomG1 d).leftList, (refGraftGeomG1 d).rightList, d.free0)

/-- The free stack after the installation. -/
def refGraftGeomFree (d : RefGraftInstallGeomIn) : List ℕ := (refGraftGeomRet d).2.2.2.2

/-- The arrays of the tree after the installation. -/
def refGraftGeomOut (d : RefGraftInstallGeomIn) : TdGeomArrays :=
  ⟨(refGraftGeomRet d).2.1, (refGraftGeomRet d).2.2.1, (refGraftGeomRet d).2.2.2.1,
    (refGraftGeomRet d).1, (refGraftGeomG1 d).bagFlat, (refGraftGeomG1 d).edgesFlat⟩

/-- `refGraftInstallGeomSpec` with the outputs named by the functions above instead of by
`let`s. -/
def refGraftInstallGeomOutSpec (ws : ℕ) : Spec RefGraftInstallGeomIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pFree : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ) (pLocBag : ℕ)
      (pExpOrd : ℕ) (pBlk : ℕ)
      (pAllocIds : ℕ) (pNPar : ℕ) (pNLeft : ℕ) (pNRight : ℕ) (pAppNewPar : ℕ),
      ⌜args = [d.kNew, d.rootLoc, d.nTot, d.nBlk, d.sBase, d.localCap, d.B, d.cap, d.nFree,
          pPar, pLeft, pRight, pBagLen, pBag, pEdges, pFree,
          pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag,
          pExpOrd, pBlk,
          pAllocIds, pNPar, pNLeft, pNRight, pAppNewPar] ∧
        RefGraftInstallGeomValid ws d⌝ *
      RefGraftGeomFreeAssn pPar pLeft pRight pBagLen pBag pEdges pFree d.g0 d.free0 *
      RefGraftLocReadAssn pLocPar pLocLeft pLocRight pLocBL pLocBag
        d.locPar d.locLeft d.locRight d.locBL d.locBag *
      Assn.list pExpOrd d.expOrd * Assn.list pBlk d.blkL *
      RefGraftPhase4aScrAssn pAllocIds pNPar pNLeft pNRight pAppNewPar
        d.alloc0 d.nPar0 d.nLeft0 d.nRight0 d.appNewPar0
  post := fun d args o =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pFree : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ) (pLocBag : ℕ)
      (pExpOrd : ℕ) (pBlk : ℕ)
      (pAllocIds : ℕ) (pNPar : ℕ) (pNLeft : ℕ) (pNRight : ℕ) (pAppNewPar : ℕ),
      ⌜args = [d.kNew, d.rootLoc, d.nTot, d.nBlk, d.sBase, d.localCap, d.B, d.cap, d.nFree,
          pPar, pLeft, pRight, pBagLen, pBag, pEdges, pFree,
          pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag,
          pExpOrd, pBlk,
          pAllocIds, pNPar, pNLeft, pNRight, pAppNewPar] ∧
        o = (refGraftGeomAlloc d).getD d.rootLoc 0⌝ *
      RefGraftGeomFreeAssn pPar pLeft pRight pBagLen pBag pEdges pFree (refGraftGeomOut d)
        (refGraftGeomFree d) *
      RefGraftLocReadAssn pLocPar pLocLeft pLocRight pLocBL pLocBag
        d.locPar d.locLeft d.locRight d.locBL d.locBag *
      Assn.list pExpOrd d.expOrd * Assn.list pBlk d.blkL *
      RefGraftPhase4aScrAssn pAllocIds pNPar pNLeft pNRight pAppNewPar
        (refGraftGeomAlloc d) (refGraftGeomRemap d d.locPar) (refGraftGeomRemap d d.locLeft)
        (refGraftGeomRemap d d.locRight) (refGraftGeomAppPar d)

/-- A procedure that meets `refGraftInstallGeomSpec` meets `refGraftInstallGeomOutSpec`: the two
posts are the same, with the `let`s unfolded. -/
theorem refGraftInstallGeom_outSpec {ws : ℕ} {prog : Program} {f : ℕ}
    {T : RefGraftInstallGeomIn → List ℕ → ℕ}
    (h : Meets ws prog f ((refGraftInstallGeomSpec ws).withCost T)) :
    Meets ws prog f ((refGraftInstallGeomOutSpec ws).withCost T) :=
  refGraftMod_weaken h (fun _ _ => le_rfl) (fun _ _ _ => le_rfl)

/-! ## The procedure -/

/-- The input of the installation of a run, with fields that reduce. -/
noncomputable abbrev RefGraftRun.dGeomr {ws : ℕ} (R : RefGraftRun ws) : RefGraftInstallGeomIn where
  kNew := R.out3b.kNew
  rootLoc := R.out3b.rootLoc.1
  nTot := R.d.nTot
  nBlk := R.d.BV.length
  sBase := R.d.sBase
  localCap := R.d.localCap
  B := dynBagCap R.d.k
  cap := R.d.h.cap
  nFree := R.d.h.nFree
  g0 := R.d.a.toGeom
  free0 := R.d.a.freeStack
  locPar := R.out3b.locPar
  locLeft := R.out3b.locLeft
  locRight := R.out3b.locRight
  locBL := R.out3b.locBL
  locBag := R.out3b.locBag
  expOrd := R.p1.expOrd
  blkL := R.d.blkL
  alloc0 := (R.s 46).take R.out3b.kNew
  nPar0 := (R.s 47).take R.out3b.kNew
  nLeft0 := (R.s 48).take R.out3b.kNew
  nRight0 := (R.s 49).take R.out3b.kNew
  appNewPar0 := (R.s 50).take R.d.BV.length

/-- Installs the new nodes, with the buffers of the scratch at `pScr`, of `L` words each. -/
wram_def refGraftStage4a (geomP : ℕ)
    (mX, nCN, numComps, rootLoc, nBlk, sBase, localCap, B, cap, nFree, pPar, pLeft, pRight,
     pBagLen, pBag, pEdges, pFree, pBlk, pScr, L) {
  b15 := pScr + 15 * L
  nTot := mem[b15 + 0]
  kNew := mX + nCN + numComps
  b24 := pScr + 24 * L
  b25 := pScr + 25 * L
  b26 := pScr + 26 * L
  b27 := pScr + 27 * L
  b28 := pScr + 28 * L
  b46 := pScr + 46 * L
  b47 := pScr + 47 * L
  b48 := pScr + 48 * L
  b49 := pScr + 49 * L
  b50 := pScr + 50 * L
  rootG := geomP(kNew, rootLoc, nTot, nBlk, sBase, localCap, B, cap, nFree, pPar, pLeft, pRight,
    pBagLen, pBag, pEdges, pFree, b24, b25, b26, b27, b28, pScr, pBlk, b46, b47, b48, b49, b50)
  return rootG
}

/-- **Specification of `refGraftStage4a`.** The pre holds the arrays of the tree and the free
stack, the local decomposition of Phase 3, the queue of the explored nodes, the slots of the
blockages, the three words of Phase 1 in buffer `15`, and the buffers `46` to `50`. In the post,
the arrays of the tree and the free stack are `RefGraftRun.g2` and `RefGraftRun.free2`, in the
bundle of the installation, and the buffers `46` to `50` are blocks. The return value is the
slot of the new root. -/
noncomputable def refGraftStage4aSpec (ws : ℕ) : Spec (RefGraftRun ws) where
  pre := fun R args =>
    ⨆ (pBlk : ℕ) (pScr : ℕ),
      ⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.d.rootX, R.d.BV.length,
          R.d.sBase, R.d.localCap, dynBagCap R.d.k, R.d.h.cap, R.d.h.nFree, R.d.h.pPar,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pFree, pBlk,
          pScr, R.d.bufLen] ∧ pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      (Assn.list R.d.h.pPar R.d.a.par * Assn.list R.d.h.pLeft R.d.a.left *
        Assn.list R.d.h.pRight R.d.a.right * Assn.list R.d.h.pBagLen R.d.a.bagLen *
        Assn.list R.d.h.pBag R.d.a.bag * Assn.list R.d.h.pEdges R.d.a.edges *
        Assn.list R.d.h.pFree R.d.a.freeStack) *
      (Assn.list (pScr + 24 * R.d.bufLen) R.out3b.locPar *
        Assn.list (pScr + 25 * R.d.bufLen) R.out3b.locLeft *
        Assn.list (pScr + 26 * R.d.bufLen) R.out3b.locRight *
        Assn.list (pScr + 27 * R.d.bufLen) R.out3b.locBL *
        Assn.list (pScr + 28 * R.d.bufLen) R.out3b.locBag) *
      Assn.list pScr R.p1.expOrd * Assn.list pBlk R.d.blkL *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      (Assn.list (pScr + 46 * R.d.bufLen) (R.s 46) * Assn.list (pScr + 47 * R.d.bufLen) (R.s 47) *
        Assn.list (pScr + 48 * R.d.bufLen) (R.s 48) *
        Assn.list (pScr + 49 * R.d.bufLen) (R.s 49) *
        Assn.list (pScr + 50 * R.d.bufLen) (R.s 50))
  post := fun R args o =>
    ⨆ (pBlk : ℕ) (pScr : ℕ),
      ⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.d.rootX, R.d.BV.length,
          R.d.sBase, R.d.localCap, dynBagCap R.d.k, R.d.h.cap, R.d.h.nFree, R.d.h.pPar,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pFree, pBlk,
          pScr, R.d.bufLen] ∧ o = R.rootG⌝ *
      RefGraftGeomFreeAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pFree R.g2 R.free2 *
      (Assn.list (pScr + 24 * R.d.bufLen) R.out3b.locPar *
        Assn.list (pScr + 25 * R.d.bufLen) R.out3b.locLeft *
        Assn.list (pScr + 26 * R.d.bufLen) R.out3b.locRight *
        Assn.list (pScr + 27 * R.d.bufLen) R.out3b.locBL *
        Assn.list (pScr + 28 * R.d.bufLen) R.out3b.locBag) *
      Assn.list pScr R.p1.expOrd * Assn.list pBlk R.d.blkL *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      (Assn.block (pScr + 46 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 47 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 48 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 49 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 50 * R.d.bufLen) R.d.bufLen)

/-- The spec of `refGraftStage4a` with the arrays in the bundles of `refGraftInstallGeomSpec`
and the buffers `46` to `50` cut, and with the post that the installation gives. -/
noncomputable def refGraftStage4aRawSpec (ws : ℕ) : Spec (RefGraftRun ws) where
  pre := fun R args =>
    ⨆ (pBlk : ℕ) (pScr : ℕ),
      ⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.d.rootX, R.d.BV.length,
          R.d.sBase, R.d.localCap, dynBagCap R.d.k, R.d.h.cap, R.d.h.nFree, R.d.h.pPar,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pFree, pBlk,
          pScr, R.d.bufLen] ∧ pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      RefGraftGeomFreeAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pFree R.d.a.toGeom R.d.a.freeStack *
      RefGraftLocReadAssn (pScr + 24 * R.d.bufLen) (pScr + 25 * R.d.bufLen)
        (pScr + 26 * R.d.bufLen) (pScr + 27 * R.d.bufLen) (pScr + 28 * R.d.bufLen)
        R.out3b.locPar R.out3b.locLeft R.out3b.locRight R.out3b.locBL R.out3b.locBag *
      Assn.list pScr R.p1.expOrd * Assn.list pBlk R.d.blkL *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      (RefGraftPhase4aScrAssn (pScr + 46 * R.d.bufLen) (pScr + 47 * R.d.bufLen)
        (pScr + 48 * R.d.bufLen) (pScr + 49 * R.d.bufLen) (pScr + 50 * R.d.bufLen)
        ((R.s 46).take R.out3b.kNew) ((R.s 47).take R.out3b.kNew) ((R.s 48).take R.out3b.kNew)
        ((R.s 49).take R.out3b.kNew) ((R.s 50).take R.d.BV.length) *
        Assn.list (pScr + 46 * R.d.bufLen + R.out3b.kNew) ((R.s 46).drop R.out3b.kNew) *
        Assn.list (pScr + 47 * R.d.bufLen + R.out3b.kNew) ((R.s 47).drop R.out3b.kNew) *
        Assn.list (pScr + 48 * R.d.bufLen + R.out3b.kNew) ((R.s 48).drop R.out3b.kNew) *
        Assn.list (pScr + 49 * R.d.bufLen + R.out3b.kNew) ((R.s 49).drop R.out3b.kNew) *
        Assn.list (pScr + 50 * R.d.bufLen + R.d.BV.length) ((R.s 50).drop R.d.BV.length))
  post := fun R args o =>
    ⨆ (pBlk : ℕ) (pScr : ℕ),
      ⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.d.rootX, R.d.BV.length,
          R.d.sBase, R.d.localCap, dynBagCap R.d.k, R.d.h.cap, R.d.h.nFree, R.d.h.pPar,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pFree, pBlk,
          pScr, R.d.bufLen] ∧ o = (refGraftGeomAlloc R.dGeomr).getD R.out3b.rootLoc.1 0⌝ *
      RefGraftGeomFreeAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pFree (refGraftGeomOut R.dGeomr) (refGraftGeomFree R.dGeomr) *
      RefGraftLocReadAssn (pScr + 24 * R.d.bufLen) (pScr + 25 * R.d.bufLen)
        (pScr + 26 * R.d.bufLen) (pScr + 27 * R.d.bufLen) (pScr + 28 * R.d.bufLen)
        R.out3b.locPar R.out3b.locLeft R.out3b.locRight R.out3b.locBL R.out3b.locBag *
      Assn.list pScr R.p1.expOrd * Assn.list pBlk R.d.blkL *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      (RefGraftPhase4aScrAssn (pScr + 46 * R.d.bufLen) (pScr + 47 * R.d.bufLen)
        (pScr + 48 * R.d.bufLen) (pScr + 49 * R.d.bufLen) (pScr + 50 * R.d.bufLen)
        (refGraftGeomAlloc R.dGeomr) (refGraftGeomRemap R.dGeomr R.out3b.locPar)
        (refGraftGeomRemap R.dGeomr R.out3b.locLeft) (refGraftGeomRemap R.dGeomr R.out3b.locRight)
        (refGraftGeomAppPar R.dGeomr) *
        Assn.list (pScr + 46 * R.d.bufLen + R.out3b.kNew) ((R.s 46).drop R.out3b.kNew) *
        Assn.list (pScr + 47 * R.d.bufLen + R.out3b.kNew) ((R.s 47).drop R.out3b.kNew) *
        Assn.list (pScr + 48 * R.d.bufLen + R.out3b.kNew) ((R.s 48).drop R.out3b.kNew) *
        Assn.list (pScr + 49 * R.d.bufLen + R.out3b.kNew) ((R.s 49).drop R.out3b.kNew) *
        Assn.list (pScr + 50 * R.d.bufLen + R.d.BV.length) ((R.s 50).drop R.d.BV.length))

/-- The cost of the installation on a run. -/
noncomputable abbrev RefGraftRun.cost4a {ws : ℕ} (R : RefGraftRun ws) : ℕ :=
  R.out3b.kNew * (dynBagCap R.d.k * dynBagCap R.d.k + 1) + R.d.BV.length + R.d.nTot + 1

set_option maxHeartbeats 1000000 in
/-- `refGraftStage4a` meets `refGraftStage4aRawSpec`, for an installation with the constant
`Kg`. -/
theorem refGraftStage4aRaw_meets {ws : ℕ} {prog : Program} {f geomP Kg : ℕ}
    (hp : prog.procs[f]? = some (refGraftStage4a geomP))
    (hgeom : Meets ws prog geomP ((refGraftInstallGeomSpec ws).withCost fun d _ =>
      Kg * (d.kNew * (d.B * d.B + 1) + d.nBlk + d.nTot + 1))) :
    Meets ws prog f ((refGraftStage4aRawSpec ws).withCost fun R _ => Kg * R.cost4a + 150) := by
  have hg := refGraftInstallGeom_outSpec hgeom
  sep_enter R with hws
  sep_words
  have hb4 : 4 ≤ R.d.bufLen := by have := R.bufLen_eq; wr_omega
  have hk := R.kNew_le
  have h64 : 64 < 2 ^ ws := by wr_omega
  have hw : R.d.bufLen < 2 ^ ws := by wr_omega
  have hkw : R.d.mX + R.cn.nCN + R.p1.numComps < 2 ^ ws := by
    have e := R.out3b_spec.1
    have hmX := R.hp.mX_eq
    wr_omega
  generalize hL0 : R.d.bufLen = L at *
  replace hL0 : R.d.bufLen = L ∧ True := ⟨hL0, trivial⟩
  obtain ⟨hm15, ha15⟩ := refGraftMod_addr_lt (i := 15) (by norm_num) hws
  obtain ⟨hm24, ha24⟩ := refGraftMod_addr_lt (i := 24) (by norm_num) hws
  obtain ⟨hm25, ha25⟩ := refGraftMod_addr_lt (i := 25) (by norm_num) hws
  obtain ⟨hm26, ha26⟩ := refGraftMod_addr_lt (i := 26) (by norm_num) hws
  obtain ⟨hm27, ha27⟩ := refGraftMod_addr_lt (i := 27) (by norm_num) hws
  obtain ⟨hm28, ha28⟩ := refGraftMod_addr_lt (i := 28) (by norm_num) hws
  obtain ⟨hm46, ha46⟩ := refGraftMod_addr_lt (i := 46) (by norm_num) hws
  obtain ⟨hm47, ha47⟩ := refGraftMod_addr_lt (i := 47) (by norm_num) hws
  obtain ⟨hm48, ha48⟩ := refGraftMod_addr_lt (i := 48) (by norm_num) hws
  obtain ⟨hm49, ha49⟩ := refGraftMod_addr_lt (i := 49) (by norm_num) hws
  obtain ⟨hm50, ha50⟩ := refGraftMod_addr_lt (i := 50) (by norm_num) hws
  iterate 13 sep_step
  obtain ⟨hL0, -⟩ := hL0
  subst hL0
  subst_vars
  -- The facts for the call come after the steps above, so that the steps do not look through
  -- them.
  have hv : RefGraftInstallGeomValid ws R.dGeomr := R.validGeom
  have hkN : R.d.mX + R.cn.nCN + R.p1.numComps = R.out3b.kNew := by
    rw [R.out3b_spec.1, R.hp.mX_eq]
  have hrl : R.d.rootX = R.out3b.rootLoc.1 := by
    rw [R.out3b_spec.2.1, ← R.hp.ds_root]
    rfl
  have hcost : Kg * (R.out3b.kNew * (dynBagCap R.d.k * dynBagCap R.d.k + 1) + R.d.BV.length +
      R.d.nTot + 1) = Kg * R.cost4a := rfl
  rw [hkN, hrl]
  sep_step from R.dGeomr
  sep_step

/-! ## From the raw spec to the spec -/

/-- Five lists are the bundle of their first parts and the five lists after them. -/
lemma refGraftMod_split5 {a1 a2 a3 a4 a5 k1 k2 k3 k4 k5 : ℕ} {s1 s2 s3 s4 s5 : List ℕ}
    (h1 : k1 ≤ s1.length) (h2 : k2 ≤ s2.length) (h3 : k3 ≤ s3.length) (h4 : k4 ≤ s4.length)
    (h5 : k5 ≤ s5.length) :
    Assn.list a1 s1 * Assn.list a2 s2 * Assn.list a3 s3 * Assn.list a4 s4 * Assn.list a5 s5 =
    RefGraftPhase4aScrAssn a1 a2 a3 a4 a5 (s1.take k1) (s2.take k2) (s3.take k3) (s4.take k4)
        (s5.take k5) *
      Assn.list (a1 + k1) (s1.drop k1) * Assn.list (a2 + k2) (s2.drop k2) *
      Assn.list (a3 + k3) (s3.drop k3) * Assn.list (a4 + k4) (s4.drop k4) *
      Assn.list (a5 + k5) (s5.drop k5) := by
  rw [RefGraftPhase4aScrAssn_def, refGraftP1_split (p := a1) h1, refGraftP1_split (p := a2) h2,
    refGraftP1_split (p := a3) h3, refGraftP1_split (p := a4) h4, refGraftP1_split (p := a5) h5]
  ac_rfl

/-- The bundle of five lists and the five lists after them are five blocks. -/
lemma refGraftMod_join5 {a1 a2 a3 a4 a5 k1 k2 k3 k4 k5 N : ℕ}
    {l1 l2 l3 l4 l5 r1 r2 r3 r4 r5 : List ℕ} (h1 : l1.length = k1) (h2 : l2.length = k2)
    (h3 : l3.length = k3) (h4 : l4.length = k4) (h5 : l5.length = k5)
    (x1 : k1 + r1.length = N) (x2 : k2 + r2.length = N) (x3 : k3 + r3.length = N)
    (x4 : k4 + r4.length = N) (x5 : k5 + r5.length = N) :
    RefGraftPhase4aScrAssn a1 a2 a3 a4 a5 l1 l2 l3 l4 l5 * Assn.list (a1 + k1) r1 *
        Assn.list (a2 + k2) r2 * Assn.list (a3 + k3) r3 * Assn.list (a4 + k4) r4 *
        Assn.list (a5 + k5) r5 ≤
      Assn.block a1 N * Assn.block a2 N * Assn.block a3 N * Assn.block a4 N *
        Assn.block a5 N := by
  rw [RefGraftPhase4aScrAssn_def]
  calc _ = (Assn.list a1 l1 * Assn.list (a1 + k1) r1) * (Assn.list a2 l2 * Assn.list (a2 + k2) r2) *
        (Assn.list a3 l3 * Assn.list (a3 + k3) r3) * (Assn.list a4 l4 * Assn.list (a4 + k4) r4) *
        (Assn.list a5 l5 * Assn.list (a5 + k5) r5) := by ac_rfl
    _ ≤ _ := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (refGraftP1_join_le_block h1 x1) (refGraftP1_join_le_block h2 x2))
        (refGraftP1_join_le_block h3 x3)) (refGraftP1_join_le_block h4 x4))
        (refGraftP1_join_le_block h5 x5)

/-- The number of blockages is at most the length of a buffer. -/
lemma RefGraftRun.BV_le_bufLen {ws : ℕ} (R : RefGraftRun ws) : R.d.BV.length ≤ R.d.bufLen :=
  le_trans (Nat.le_add_left _ _) R.buf2.2.2.2.2.1

/-- The pre of `refGraftStage4aSpec` is the pre of `refGraftStage4aRawSpec`: the arrays are put
in the bundles of the installation, and the buffers `46` to `50` are cut. -/
lemma RefGraftRun.stage4a_pre_eq {ws : ℕ} (R : RefGraftRun ws) (args : List ℕ) (pBlk pScr : ℕ) :
    (⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.d.rootX, R.d.BV.length,
          R.d.sBase, R.d.localCap, dynBagCap R.d.k, R.d.h.cap, R.d.h.nFree, R.d.h.pPar,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pFree, pBlk,
          pScr, R.d.bufLen] ∧ pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      (Assn.list R.d.h.pPar R.d.a.par * Assn.list R.d.h.pLeft R.d.a.left *
        Assn.list R.d.h.pRight R.d.a.right * Assn.list R.d.h.pBagLen R.d.a.bagLen *
        Assn.list R.d.h.pBag R.d.a.bag * Assn.list R.d.h.pEdges R.d.a.edges *
        Assn.list R.d.h.pFree R.d.a.freeStack) *
      (Assn.list (pScr + 24 * R.d.bufLen) R.out3b.locPar *
        Assn.list (pScr + 25 * R.d.bufLen) R.out3b.locLeft *
        Assn.list (pScr + 26 * R.d.bufLen) R.out3b.locRight *
        Assn.list (pScr + 27 * R.d.bufLen) R.out3b.locBL *
        Assn.list (pScr + 28 * R.d.bufLen) R.out3b.locBag) *
      Assn.list pScr R.p1.expOrd * Assn.list pBlk R.d.blkL *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      (Assn.list (pScr + 46 * R.d.bufLen) (R.s 46) * Assn.list (pScr + 47 * R.d.bufLen) (R.s 47) *
        Assn.list (pScr + 48 * R.d.bufLen) (R.s 48) *
        Assn.list (pScr + 49 * R.d.bufLen) (R.s 49) *
        Assn.list (pScr + 50 * R.d.bufLen) (R.s 50))) =
    (⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.d.rootX, R.d.BV.length,
          R.d.sBase, R.d.localCap, dynBagCap R.d.k, R.d.h.cap, R.d.h.nFree, R.d.h.pPar,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pFree, pBlk,
          pScr, R.d.bufLen] ∧ pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      RefGraftGeomFreeAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pFree R.d.a.toGeom R.d.a.freeStack *
      RefGraftLocReadAssn (pScr + 24 * R.d.bufLen) (pScr + 25 * R.d.bufLen)
        (pScr + 26 * R.d.bufLen) (pScr + 27 * R.d.bufLen) (pScr + 28 * R.d.bufLen)
        R.out3b.locPar R.out3b.locLeft R.out3b.locRight R.out3b.locBL R.out3b.locBag *
      Assn.list pScr R.p1.expOrd * Assn.list pBlk R.d.blkL *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      (RefGraftPhase4aScrAssn (pScr + 46 * R.d.bufLen) (pScr + 47 * R.d.bufLen)
        (pScr + 48 * R.d.bufLen) (pScr + 49 * R.d.bufLen) (pScr + 50 * R.d.bufLen)
        ((R.s 46).take R.out3b.kNew) ((R.s 47).take R.out3b.kNew) ((R.s 48).take R.out3b.kNew)
        ((R.s 49).take R.out3b.kNew) ((R.s 50).take R.d.BV.length) *
        Assn.list (pScr + 46 * R.d.bufLen + R.out3b.kNew) ((R.s 46).drop R.out3b.kNew) *
        Assn.list (pScr + 47 * R.d.bufLen + R.out3b.kNew) ((R.s 47).drop R.out3b.kNew) *
        Assn.list (pScr + 48 * R.d.bufLen + R.out3b.kNew) ((R.s 48).drop R.out3b.kNew) *
        Assn.list (pScr + 49 * R.d.bufLen + R.out3b.kNew) ((R.s 49).drop R.out3b.kNew) *
        Assn.list (pScr + 50 * R.d.bufLen + R.d.BV.length) ((R.s 50).drop R.d.BV.length))) := by
  have hk := R.kNew_le.2.2.1
  have hb := R.BV_le_bufLen
  have h46 : R.out3b.kNew ≤ (R.s 46).length := by rw [R.sL 46 (by norm_num)]; exact hk
  have h47 : R.out3b.kNew ≤ (R.s 47).length := by rw [R.sL 47 (by norm_num)]; exact hk
  have h48 : R.out3b.kNew ≤ (R.s 48).length := by rw [R.sL 48 (by norm_num)]; exact hk
  have h49 : R.out3b.kNew ≤ (R.s 49).length := by rw [R.sL 49 (by norm_num)]; exact hk
  have h50 : R.d.BV.length ≤ (R.s 50).length := by rw [R.sL 50 (by norm_num)]; exact hb
  rw [refGraftMod_split5 h46 h47 h48 h49 h50, RefGraftGeomFreeAssn_def, RefGraftLocReadAssn_def]
  rfl

/-- The slots of the new nodes: there are `kNew` of them. -/
lemma RefGraftRun.geomAlloc_len {ws : ℕ} (R : RefGraftRun ws) :
    (refGraftGeomAlloc R.dGeomr).length = R.out3b.kNew := by
  have h1 := R.kNew_le_nFree
  have h2 := R.hp.rep.free_sum
  have h3 := R.hp.rep.free_len
  change ((R.d.a.freeStack.drop (R.d.h.nFree - R.out3b.kNew)).take R.out3b.kNew).length = _
  rw [List.length_take, List.length_drop, h3]
  wr_omega

/-- The post of `refGraftStage4aRawSpec` gives the post of `refGraftStage4aSpec`: the outputs of
the installation are `RefGraftRun.g2`, `RefGraftRun.free2` and `RefGraftRun.rootG`, and the
buffers `46` to `50` are blocks again. -/
lemma RefGraftRun.stage4a_post_le {ws : ℕ} (R : RefGraftRun ws) (args : List ℕ)
    (o pBlk pScr : ℕ) :
    (⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.d.rootX, R.d.BV.length,
          R.d.sBase, R.d.localCap, dynBagCap R.d.k, R.d.h.cap, R.d.h.nFree, R.d.h.pPar,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pFree, pBlk,
          pScr, R.d.bufLen] ∧ o = (refGraftGeomAlloc R.dGeomr).getD R.out3b.rootLoc.1 0⌝ *
      RefGraftGeomFreeAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pFree (refGraftGeomOut R.dGeomr) (refGraftGeomFree R.dGeomr) *
      RefGraftLocReadAssn (pScr + 24 * R.d.bufLen) (pScr + 25 * R.d.bufLen)
        (pScr + 26 * R.d.bufLen) (pScr + 27 * R.d.bufLen) (pScr + 28 * R.d.bufLen)
        R.out3b.locPar R.out3b.locLeft R.out3b.locRight R.out3b.locBL R.out3b.locBag *
      Assn.list pScr R.p1.expOrd * Assn.list pBlk R.d.blkL *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      (RefGraftPhase4aScrAssn (pScr + 46 * R.d.bufLen) (pScr + 47 * R.d.bufLen)
        (pScr + 48 * R.d.bufLen) (pScr + 49 * R.d.bufLen) (pScr + 50 * R.d.bufLen)
        (refGraftGeomAlloc R.dGeomr) (refGraftGeomRemap R.dGeomr R.out3b.locPar)
        (refGraftGeomRemap R.dGeomr R.out3b.locLeft) (refGraftGeomRemap R.dGeomr R.out3b.locRight)
        (refGraftGeomAppPar R.dGeomr) *
        Assn.list (pScr + 46 * R.d.bufLen + R.out3b.kNew) ((R.s 46).drop R.out3b.kNew) *
        Assn.list (pScr + 47 * R.d.bufLen + R.out3b.kNew) ((R.s 47).drop R.out3b.kNew) *
        Assn.list (pScr + 48 * R.d.bufLen + R.out3b.kNew) ((R.s 48).drop R.out3b.kNew) *
        Assn.list (pScr + 49 * R.d.bufLen + R.out3b.kNew) ((R.s 49).drop R.out3b.kNew) *
        Assn.list (pScr + 50 * R.d.bufLen + R.d.BV.length) ((R.s 50).drop R.d.BV.length))) ≤
    (⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.d.rootX, R.d.BV.length,
          R.d.sBase, R.d.localCap, dynBagCap R.d.k, R.d.h.cap, R.d.h.nFree, R.d.h.pPar,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pFree, pBlk,
          pScr, R.d.bufLen] ∧ o = R.rootG⌝ *
      RefGraftGeomFreeAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pFree R.g2 R.free2 *
      (Assn.list (pScr + 24 * R.d.bufLen) R.out3b.locPar *
        Assn.list (pScr + 25 * R.d.bufLen) R.out3b.locLeft *
        Assn.list (pScr + 26 * R.d.bufLen) R.out3b.locRight *
        Assn.list (pScr + 27 * R.d.bufLen) R.out3b.locBL *
        Assn.list (pScr + 28 * R.d.bufLen) R.out3b.locBag) *
      Assn.list pScr R.p1.expOrd * Assn.list pBlk R.d.blkL *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      (Assn.block (pScr + 46 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 47 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 48 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 49 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 50 * R.d.bufLen) R.d.bufLen)) := by
  have e1 : refGraftGeomOut R.dGeomr = R.g2 := rfl
  have e2 : refGraftGeomFree R.dGeomr = R.free2 := rfl
  have e3 : (refGraftGeomAlloc R.dGeomr).getD R.out3b.rootLoc.1 0 = R.rootG := rfl
  have hk := R.kNew_le.2.2.1
  have hb := R.BV_le_bufLen
  have hl : ∀ loc : List ℕ, (refGraftGeomRemap R.dGeomr loc).length = R.out3b.kNew := fun _ => by
    rw [refGraftGeomRemap, List.length_map, List.length_range]
  have ha : (refGraftGeomAppPar R.dGeomr).length = R.d.BV.length := by
    rw [refGraftGeomAppPar, List.length_map, List.length_range]
  have x : ∀ i, i < 53 → ∀ k ≤ R.d.bufLen, k + ((R.s i).drop k).length = R.d.bufLen :=
    fun i hi k hk' => by rw [List.length_drop, R.sL i hi]; exact Nat.add_sub_cancel' hk'
  rw [e1, e2, e3, RefGraftLocReadAssn_def]
  exact Assn.mul_le_mul_of_le le_rfl (refGraftMod_join5 R.geomAlloc_len (hl _) (hl _) (hl _) ha
    (x 46 (by norm_num) _ hk) (x 47 (by norm_num) _ hk) (x 48 (by norm_num) _ hk)
    (x 49 (by norm_num) _ hk) (x 50 (by norm_num) _ hb))

/-- **`refGraftStage4a` meets its spec**, for an installation with the constant `Kg`. -/
theorem refGraftStage4a_meets {ws : ℕ} {prog : Program} {f geomP Kg : ℕ}
    (hp : prog.procs[f]? = some (refGraftStage4a geomP))
    (hgeom : Meets ws prog geomP ((refGraftInstallGeomSpec ws).withCost fun d _ =>
      Kg * (d.kNew * (d.B * d.B + 1) + d.nBlk + d.nTot + 1))) :
    Meets ws prog f ((refGraftStage4aSpec ws).withCost fun R _ => Kg * R.cost4a + 150) :=
  refGraftMod_weaken (refGraftStage4aRaw_meets hp hgeom)
    (fun R args => iSup_mono fun pBlk => iSup_mono fun pScr =>
      (R.stage4a_pre_eq args pBlk pScr).le)
    (fun R args o => iSup_mono fun pBlk => iSup_mono fun pScr =>
      R.stage4a_post_le args o pBlk pScr)

end MinorDecomp.Dyn
