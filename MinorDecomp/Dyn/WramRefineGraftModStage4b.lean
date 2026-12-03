module

public import MinorDecomp.Dyn.WramRefineGraftModStage4a
public import MinorDecomp.Dyn.WramRefineGraftInstall3b
public import MinorDecomp.Dyn.WramStrengthenMath

import Mathlib.Tactic.GCongr
import WordRAM.Sep.Bridge
import WordRAM.Sep.Tactic

/-!
# The fourth stage of the graft, part two (`refGraftStage4b`)

`refGraftStage4b` fixes the depths, the heights, the top nodes and the edges of the bags of the
new nodes (`refGraftInstallAux`), clears the numbers of the vertices of phase 1 in `mapV`
(`stClearMarks`), and writes the new number of live nodes, the slot of the new root and the new
number of free slots into the header.

The order at `pOrderOut` is part of the input: the spec is on pairs `(R, ord0)` of a run and the
content of the order. As for `refGraftStage4a`, `refGraftInstallAuxOutSpec` names the outputs of
the auxiliary arrays by functions of the input, and the program runs on a spec with the arrays in
the bundle of `refGraftInstallAuxSpec` (`refGraftStage4bRawSpec`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## The outputs of the auxiliary arrays -/

/-- The queue of the new nodes, top down. -/
def refGraftAuxTopOrd (d : RefGraftInstallAuxIn) : List ℕ :=
  (refGraftBfsOrdModel d.cap d.g.leftList d.g.rightList d.inBlk d.kNew
    (1, d.topOrd0.set 0 d.rootG)).2

/-- The order after the call: the new nodes bottom up, then the rest of the old order. -/
def refGraftAuxOrdOut (d : RefGraftInstallAuxIn) : List ℕ :=
  ((refGraftAuxTopOrd d).take d.kNew).reverse ++ d.ordOut0.drop d.kNew

/-- The depths after the call. -/
def refGraftAuxDep (d : RefGraftInstallAuxIn) : List ℕ :=
  computeDepthsModel d.cap (refGraftAuxTopOrd d) d.g.parList d.dep0 d.kNew

/-- The heights after the call. -/
def refGraftAuxHeight (d : RefGraftInstallAuxIn) : List ℕ :=
  refGraftUpdateHeightsModel d.cap (refGraftAuxOrdOut d) d.g.leftList d.g.rightList d.kNew
    d.height0

/-- The top nodes of the vertices after the call. -/
def refGraftAuxTop (d : RefGraftInstallAuxIn) : List ℕ :=
  updateTopListModel d.cap ((refGraftAuxOrdOut d).take d.kNew) d.g.parList d.bagOf d.top0 d.kNew

/-- The arrays of the tree after the call: the edges of the bags are placed. -/
noncomputable def refGraftAuxG (d : RefGraftInstallAuxIn) : TdGeomArrays :=
  ⟨d.g.parList, d.g.leftList, d.g.rightList, d.g.blList, d.g.bagFlat,
    refGraftPlaceEdgesFlat d.B (refGraftAuxTop d) (refGraftAuxDep d) d.edgeU d.edgeV d.bagOf
      d.edgeOf0 d.g.edgesFlat d.nEdges⟩

/-- `refGraftInstallAuxSpec` with the outputs named by the functions above. -/
def refGraftInstallAuxOutSpec (ws : ℕ) : Spec RefGraftInstallAuxIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pDep : ℕ) (pHeight : ℕ) (pTop : ℕ)
      (pInBlk : ℕ) (pEdgeU : ℕ) (pEdgeV : ℕ) (pTopOrd : ℕ) (pOrderOut : ℕ),
      ⌜args = [d.rootG, d.cap, d.B, d.nEdges,
          pPar, pLeft, pRight, pBagLen, pBag, pEdges, pDep, pHeight, pTop,
          pInBlk, pEdgeU, pEdgeV, pTopOrd, pOrderOut] ∧
        RefGraftInstallAuxValid ws d⌝ *
      RefGraftAuxActiveAssn pPar pLeft pRight pBagLen pBag pEdges pDep pHeight pTop
        d.g d.dep0 d.height0 d.top0 *
      Assn.list pInBlk d.inBlk * Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV *
      Assn.list pTopOrd d.topOrd0 * Assn.list pOrderOut d.ordOut0
  post := fun d args o =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pDep : ℕ) (pHeight : ℕ) (pTop : ℕ)
      (pInBlk : ℕ) (pEdgeU : ℕ) (pEdgeV : ℕ) (pTopOrd : ℕ) (pOrderOut : ℕ),
      ⌜args = [d.rootG, d.cap, d.B, d.nEdges,
          pPar, pLeft, pRight, pBagLen, pBag, pEdges, pDep, pHeight, pTop,
          pInBlk, pEdgeU, pEdgeV, pTopOrd, pOrderOut] ∧
        o = d.kNew⌝ *
      RefGraftAuxActiveAssn pPar pLeft pRight pBagLen pBag pEdges pDep pHeight pTop
        (refGraftAuxG d) (refGraftAuxDep d) (refGraftAuxHeight d) (refGraftAuxTop d) *
      Assn.list pInBlk d.inBlk * Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV *
      Assn.list pTopOrd (refGraftAuxTopOrd d) * Assn.list pOrderOut (refGraftAuxOrdOut d)

/-- A procedure that meets `refGraftInstallAuxSpec` meets `refGraftInstallAuxOutSpec`: the two
posts are the same, with the `let`s unfolded. -/
theorem refGraftInstallAux_outSpec {ws : ℕ} {prog : Program} {f : ℕ}
    {T : RefGraftInstallAuxIn → List ℕ → ℕ}
    (h : Meets ws prog f ((refGraftInstallAuxSpec ws).withCost T)) :
    Meets ws prog f ((refGraftInstallAuxOutSpec ws).withCost T) :=
  refGraftMod_weaken h (fun _ _ => le_rfl) (fun _ _ _ => le_rfl)

/-! ## The procedure -/

/-- The input of the auxiliary arrays of a run, for the content `ord0` of the order, with fields
that reduce. -/
noncomputable abbrev RefGraftRun.dAuxr {ws : ℕ} (R : RefGraftRun ws) (ord0 : List ℕ) :
    RefGraftInstallAuxIn where
  kNew := R.out3b.kNew
  rootG := R.rootG
  cap := R.d.h.cap
  n := R.d.n
  B := dynBagCap R.d.k
  nEdges := R.p1.nEdges
  g := R.g2
  dep0 := R.d.a.dep
  height0 := R.d.a.height
  top0 := R.d.a.top
  inBlk := R.p1.inBlk
  edgeU := R.p1.edgeU
  edgeV := R.p1.edgeV
  topOrd0 := (R.s 51).take R.out3b.kNew
  ordOut0 := ord0
  bagOf := R.bagOf
  edgeOf0 := fun _ => ∅

/-- Fixes the auxiliary arrays of the new nodes, clears `mapV` and writes the header, with the
buffers of the scratch at `pScr`, of `L` words each. -/
wram_def refGraftStage4b (auxP clearP : ℕ)
    (mX, nCN, numComps, rootG, cap, B, nFree, mLive, pPar, pLeft, pRight, pBagLen, pBag, pEdges,
     pDep, pHeight, pTop, pInBlk, pMapV, pActiveHdr, pOrderOut, pScr, L) {
  b15 := pScr + 15 * L
  nTot := mem[b15 + 0]
  numV := mem[b15 + 1]
  nEdges := mem[b15 + 2]
  kNew := mX + nCN + numComps
  b1 := pScr + L
  b2 := pScr + 2 * L
  b3 := pScr + 3 * L
  b51 := pScr + 51 * L
  k2 := auxP(rootG, cap, B, nEdges, pPar, pLeft, pRight, pBagLen, pBag, pEdges, pDep, pHeight,
    pTop, pInBlk, b2, b3, b51, pOrderOut)
  _u := clearP(b1, numV, pMapV)
  m2 := mLive - nTot + kNew
  nf2 := nFree - kNew + nTot
  mem[pActiveHdr + 7] := m2
  mem[pActiveHdr + 8] := rootG
  mem[pActiveHdr + 32] := nf2
  return k2
}

/-- The words of the header of a run, with the bag sizes of the pre (`RefGraftPre.ell_eq`,
`RefGraftPre.B_eq`). -/
abbrev RefGraftRun.hdrL {ws : ℕ} (R : RefGraftRun ws) : List ℕ :=
  [R.d.h.n, R.d.h.k, R.d.h.numColors, dynEllAut R.d.k, dynBagCap R.d.k, R.d.h.cCl, R.d.h.cap,
    R.d.h.mLive, R.d.h.root, R.d.h.shrinkT, R.d.h.heightL, R.d.h.heightC, R.d.h.Scl, R.d.h.Swit,
    R.d.h.Q, R.d.h.pPar, R.d.h.pLeft, R.d.h.pRight, R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges,
    R.d.h.pDep, R.d.h.pHeight, R.d.h.pSize, R.d.h.pCmp, R.d.h.pTop, R.d.h.pClState,
    R.d.h.pWitState, R.d.h.pClCtx, R.d.h.pWitCtx, R.d.h.pWitAcc, R.d.h.pFree, R.d.h.nFree,
    R.d.h.pScr, R.d.h.scrSize, R.d.h.M]

/-- The header of a run is `RefGraftRun.hdrL`. -/
lemma RefGraftRun.hdrL_eq {ws : ℕ} (R : RefGraftRun ws) : R.d.h.toList = R.hdrL := by
  unfold DynHdr.toList
  rw [R.hp.ell_eq, R.hp.B_eq]

/-- **Specification of `refGraftStage4b`**, on pairs `(R, ord0)` of a run and the content of the
order. The pre holds the arrays of the tree and the free stack after the installation
(`RefGraftRun.g2`, `RefGraftRun.free2`), the depths, heights and top nodes of `D`, the marks
of the blockages and the edges of Phase 1, buffer `51`, the order, the numbers of the vertices of
Phase 1 with the marks that Phase 3 leaves in `mapV`, the three words of Phase 1 in buffer `15`,
and the header. In the post, the arrays of the tree are those of `RefGraftRun.arr'` (in the
bundle of `refGraftInstallAux`), the order is `RefGraftRun.ordOut`, `mapV` is zero, the header is
`RefGraftRun.hdr'`, and buffer `51` is a block. The return value is the number of new nodes. -/
noncomputable def refGraftStage4bSpec (ws : ℕ) : Spec (RefGraftRun ws × List ℕ) where
  pre := fun (R, ord0) args =>
    ⨆ (pActiveHdr : ℕ) (pOrderOut : ℕ) (pScr : ℕ),
      ⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.rootG, R.d.h.cap,
          dynBagCap R.d.k, R.d.h.nFree, R.d.h.mLive, R.d.h.pPar, R.d.h.pLeft, R.d.h.pRight,
          R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pDep, R.d.h.pHeight, R.d.h.pTop,
          R.d.pInBlk, R.d.pMapV, pActiveHdr, pOrderOut, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws ∧
        ord0.length = R.d.h.cap⌝ *
      RefGraftGeomFreeAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pFree R.g2 R.free2 *
      Assn.list R.d.h.pDep R.d.a.dep * Assn.list R.d.h.pHeight R.d.a.height *
      Assn.list R.d.h.pTop R.d.a.top *
      Assn.list R.d.pInBlk R.p1.inBlk * Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      Assn.list (pScr + 51 * R.d.bufLen) (R.s 51) *
      Assn.list pOrderOut ord0 *
      Assn.list (pScr + R.d.bufLen) R.p1.vOf *
      Assn.list R.d.pMapV R.d3.mapV2 *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      Assn.list pActiveHdr R.hdrL
  post := fun (R, ord0) args o =>
    ⨆ (pActiveHdr : ℕ) (pOrderOut : ℕ) (pScr : ℕ),
      ⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.rootG, R.d.h.cap,
          dynBagCap R.d.k, R.d.h.nFree, R.d.h.mLive, R.d.h.pPar, R.d.h.pLeft, R.d.h.pRight,
          R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pDep, R.d.h.pHeight, R.d.h.pTop,
          R.d.pInBlk, R.d.pMapV, pActiveHdr, pOrderOut, pScr, R.d.bufLen] ∧ o = R.out3b.kNew⌝ *
      RefGraftAuxActiveAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pDep R.d.h.pHeight R.d.h.pTop (R.g3 ord0) R.dep1 (R.height1 ord0)
        (R.top1 ord0) *
      Assn.list R.d.h.pFree R.free2 *
      Assn.list R.d.pInBlk R.p1.inBlk * Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      Assn.block (pScr + 51 * R.d.bufLen) R.d.bufLen *
      Assn.list pOrderOut (R.ordOut ord0) *
      Assn.list (pScr + R.d.bufLen) R.p1.vOf *
      Assn.list R.d.pMapV (List.replicate R.d.n 0) *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      Assn.list pActiveHdr R.hdr'.toList

/-- The spec of `refGraftStage4b` with the arrays in the bundle of `refGraftInstallAuxSpec`, and
with the post that the calls give. -/
noncomputable def refGraftStage4bRawSpec (ws : ℕ) : Spec (RefGraftRun ws × List ℕ) where
  pre := fun (R, ord0) args =>
    ⨆ (pActiveHdr : ℕ) (pOrderOut : ℕ) (pScr : ℕ),
      ⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.rootG, R.d.h.cap,
          dynBagCap R.d.k, R.d.h.nFree, R.d.h.mLive, R.d.h.pPar, R.d.h.pLeft, R.d.h.pRight,
          R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pDep, R.d.h.pHeight, R.d.h.pTop,
          R.d.pInBlk, R.d.pMapV, pActiveHdr, pOrderOut, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws ∧
        ord0.length = R.d.h.cap⌝ *
      RefGraftAuxActiveAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pDep R.d.h.pHeight R.d.h.pTop R.g2 R.d.a.dep R.d.a.height R.d.a.top *
      Assn.list R.d.h.pFree R.free2 *
      Assn.list R.d.pInBlk R.p1.inBlk * Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      (Assn.list (pScr + 51 * R.d.bufLen) ((R.s 51).take R.out3b.kNew) *
        Assn.list (pScr + 51 * R.d.bufLen + R.out3b.kNew) ((R.s 51).drop R.out3b.kNew)) *
      Assn.list pOrderOut ord0 *
      (Assn.list (pScr + R.d.bufLen) (R.p1.vOf.take R.p1.numV) *
        Assn.list (pScr + R.d.bufLen + R.p1.numV) (R.p1.vOf.drop R.p1.numV)) *
      Assn.list R.d.pMapV R.d3.mapV2 *
      Assn.list (pScr + 15 * R.d.bufLen)
        [R.d.nTot, (R.p1.vOf.take R.p1.numV).length, R.p1.nEdges] *
      Assn.list pActiveHdr R.hdrL
  post := fun (R, ord0) args o =>
    ⨆ (pActiveHdr : ℕ) (pOrderOut : ℕ) (pScr : ℕ),
      ⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.rootG, R.d.h.cap,
          dynBagCap R.d.k, R.d.h.nFree, R.d.h.mLive, R.d.h.pPar, R.d.h.pLeft, R.d.h.pRight,
          R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pDep, R.d.h.pHeight, R.d.h.pTop,
          R.d.pInBlk, R.d.pMapV, pActiveHdr, pOrderOut, pScr, R.d.bufLen] ∧ o = R.out3b.kNew⌝ *
      RefGraftAuxActiveAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pDep R.d.h.pHeight R.d.h.pTop (refGraftAuxG (R.dAuxr ord0))
        (refGraftAuxDep (R.dAuxr ord0)) (refGraftAuxHeight (R.dAuxr ord0))
        (refGraftAuxTop (R.dAuxr ord0)) *
      Assn.list R.d.h.pFree R.free2 *
      Assn.list R.d.pInBlk R.p1.inBlk * Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      (Assn.list (pScr + 51 * R.d.bufLen) (refGraftAuxTopOrd (R.dAuxr ord0)) *
        Assn.list (pScr + 51 * R.d.bufLen + R.out3b.kNew) ((R.s 51).drop R.out3b.kNew)) *
      Assn.list pOrderOut (refGraftAuxOrdOut (R.dAuxr ord0)) *
      (Assn.list (pScr + R.d.bufLen) (R.p1.vOf.take R.p1.numV) *
        Assn.list (pScr + R.d.bufLen + R.p1.numV) (R.p1.vOf.drop R.p1.numV)) *
      Assn.list R.d.pMapV (clearMarksModel (R.p1.vOf.take R.p1.numV) R.d3.mapV2) *
      Assn.list (pScr + 15 * R.d.bufLen)
        [R.d.nTot, (R.p1.vOf.take R.p1.numV).length, R.p1.nEdges] *
      Assn.list pActiveHdr
        (((R.hdrL.set 7 (R.d.h.mLive - R.d.nTot + (R.d.mX + R.cn.nCN + R.p1.numComps))).set
          8 R.rootG).set 32 (R.d.h.nFree - (R.d.mX + R.cn.nCN + R.p1.numComps) + R.d.nTot))

/-- The cost of the auxiliary arrays on a run. -/
noncomputable abbrev RefGraftRun.cost4b {ws : ℕ} (R : RefGraftRun ws) : ℕ :=
  R.out3b.kNew * (dynBagCap R.d.k * dynBagCap R.d.k + 1) + R.p1.nEdges * (dynBagCap R.d.k + 1) + 1

/-- The first `numV` entries of `vOf` are vertices (`RefGraftPhase1Out.hvOf_spec`). -/
lemma RefGraftRun.vOf_take_lt {ws : ℕ} (R : RefGraftRun ws) :
    ∀ x ∈ R.p1.vOf.take R.p1.numV, x < R.d.n := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.length_take] at hi
  have h := (R.p1.hvOf_spec i (by wr_omega)).2.1
  rwa [List.getElem_take, ← List.getD_eq_getElem _ 0]

/-- There are `numV` numbered vertices. -/
lemma RefGraftRun.vOf_take_len {ws : ℕ} (R : RefGraftRun ws) :
    (R.p1.vOf.take R.p1.numV).length = R.p1.numV := by
  have h1 := R.p1.hnumV_le
  have h2 := R.p1.hvOf_len
  rw [List.length_take]
  wr_omega

set_option maxHeartbeats 1000000 in
/-- `refGraftStage4b` meets `refGraftStage4bRawSpec`, for the auxiliary arrays with the constant
`Ka`. -/
theorem refGraftStage4bRaw_meets {ws : ℕ} {prog : Program} {f auxP clearP Ka : ℕ}
    (hp : prog.procs[f]? = some (refGraftStage4b auxP clearP))
    (haux : Meets ws prog auxP ((refGraftInstallAuxSpec ws).withCost fun d _ =>
      Ka * (d.kNew * (d.B * d.B + 1) + d.nEdges * (d.B + 1) + 1)))
    (hclear : prog.procs[clearP]? = some stClearMarks) :
    Meets ws prog f ((refGraftStage4bRawSpec ws).withCost fun x _ =>
      Ka * x.1.cost4b + 45 * x.1.p1.numV + 200) := by
  have ha := refGraftInstallAux_outSpec haux
  have hc := stClearMarks_meets (ws := ws) hclear
  sep_enter ⟨R, ord0⟩ with hws hord
  sep_words
  have hb4 : 4 ≤ R.d.bufLen := by have := R.bufLen_eq; wr_omega
  have hk := R.kNew_le
  have hW := R.hws5
  have h64 : 64 < 2 ^ ws := by wr_omega
  have hw : R.d.bufLen < 2 ^ ws := by wr_omega
  have hkN : R.d.mX + R.cn.nCN + R.p1.numComps = R.out3b.kNew := by
    rw [R.out3b_spec.1, R.hp.mX_eq]
  have hfs := R.hp.rep.free_sum
  have hkf := R.kNew_le_nFree
  have hnf := R.p4a_spec.2.2.2.2.1.2.1
  have hhl : R.hdrL.length = 36 := rfl
  have hkw : R.d.mX + R.cn.nCN + R.p1.numComps < 2 ^ ws := by wr_omega
  have hm2 : R.d.h.mLive - R.d.nTot + (R.d.mX + R.cn.nCN + R.p1.numComps) < 2 ^ ws := by wr_omega
  have hn2 : R.d.h.nFree - (R.d.mX + R.cn.nCN + R.p1.numComps) + R.d.nTot < 2 ^ ws := by wr_omega
  have hvl := R.vOf_take_len
  have hvx : ∀ x ∈ R.p1.vOf.take R.p1.numV, x < R.d3.mapV2.length := by
    have hmL : R.d3.mapV2.length = R.d.n := by
      unfold RefGraftPhase3In.mapV2
      rw [refGraftClearMapVSModel_length, R.bfs_spec.2.2.2.1]
    rw [hmL]
    exact R.vOf_take_lt
  have hcw : R.d3.mapV2.length + (R.p1.vOf.take R.p1.numV).length + 16 < 2 ^ ws := by
    have hmL : R.d3.mapV2.length = R.d.n := by
      unfold RefGraftPhase3In.mapV2
      rw [refGraftClearMapVSModel_length, R.bfs_spec.2.2.2.1]
    have h1 := R.p1.hnumV_le
    have hP := R.size_prods
    have h5 := R.hws5
    have hb := R.bufLen_eq
    rw [hmL, hvl]
    wr_omega
  generalize hL0 : R.d.bufLen = L at *
  replace hL0 : R.d.bufLen = L ∧ True := ⟨hL0, trivial⟩
  obtain ⟨hm1, ha1⟩ := refGraftMod_addr_lt (i := 1) (by norm_num) hws
  obtain ⟨hm2', ha2⟩ := refGraftMod_addr_lt (i := 2) (by norm_num) hws
  obtain ⟨hm3, ha3⟩ := refGraftMod_addr_lt (i := 3) (by norm_num) hws
  obtain ⟨hm15, ha15⟩ := refGraftMod_addr_lt (i := 15) (by norm_num) hws
  obtain ⟨hm51, ha51⟩ := refGraftMod_addr_lt (i := 51) (by norm_num) hws
  iterate 9 sep_step
  have hnumV' : numV = (R.p1.vOf.take R.p1.numV).length := by
    subst hb15; rw [hnumV]; simp
  have hnEdges' : nEdges = R.p1.nEdges := by
    subst hb15; rw [hnEdges]; simp
  subst hnumV' hnEdges'
  obtain ⟨hL0, -⟩ := hL0
  subst hL0
  subst_vars
  have hv : RefGraftInstallAuxValid ws (R.dAuxr ord0) := R.validAux hord
  have hcost : Ka * (R.out3b.kNew * (dynBagCap R.d.k * dynBagCap R.d.k + 1) +
      R.p1.nEdges * (dynBagCap R.d.k + 1) + 1) = Ka * R.cost4b := rfl
  sep_step from (R.dAuxr ord0)
  sep_step from ((R.p1.vOf.take R.p1.numV, R.d3.mapV2))
  iterate 5 sep_step
  sep_step

/-! ## From the raw spec to the spec -/

/-- The first `numV` entries of `vOf` and the rest. -/
lemma RefGraftRun.numV_le_vOf {ws : ℕ} (R : RefGraftRun ws) : R.p1.numV ≤ R.p1.vOf.length :=
  le_trans R.p1.hnumV_le R.p1.hvOf_len

/-- The pre of `refGraftStage4bSpec` is the pre of `refGraftStage4bRawSpec`: the arrays are put
in the bundle of `refGraftInstallAux`, and buffers `1` and `51` are cut. -/
lemma RefGraftRun.stage4b_pre_eq {ws : ℕ} (R : RefGraftRun ws) (ord0 args : List ℕ)
    (pActiveHdr pOrderOut pScr : ℕ) :
    (⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.rootG, R.d.h.cap,
          dynBagCap R.d.k, R.d.h.nFree, R.d.h.mLive, R.d.h.pPar, R.d.h.pLeft, R.d.h.pRight,
          R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pDep, R.d.h.pHeight, R.d.h.pTop,
          R.d.pInBlk, R.d.pMapV, pActiveHdr, pOrderOut, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws ∧
        ord0.length = R.d.h.cap⌝ *
      RefGraftGeomFreeAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pFree R.g2 R.free2 *
      Assn.list R.d.h.pDep R.d.a.dep * Assn.list R.d.h.pHeight R.d.a.height *
      Assn.list R.d.h.pTop R.d.a.top *
      Assn.list R.d.pInBlk R.p1.inBlk * Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      Assn.list (pScr + 51 * R.d.bufLen) (R.s 51) *
      Assn.list pOrderOut ord0 *
      Assn.list (pScr + R.d.bufLen) R.p1.vOf *
      Assn.list R.d.pMapV R.d3.mapV2 *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      Assn.list pActiveHdr R.hdrL) =
    (⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.rootG, R.d.h.cap,
          dynBagCap R.d.k, R.d.h.nFree, R.d.h.mLive, R.d.h.pPar, R.d.h.pLeft, R.d.h.pRight,
          R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pDep, R.d.h.pHeight, R.d.h.pTop,
          R.d.pInBlk, R.d.pMapV, pActiveHdr, pOrderOut, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws ∧
        ord0.length = R.d.h.cap⌝ *
      RefGraftAuxActiveAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pDep R.d.h.pHeight R.d.h.pTop R.g2 R.d.a.dep R.d.a.height R.d.a.top *
      Assn.list R.d.h.pFree R.free2 *
      Assn.list R.d.pInBlk R.p1.inBlk * Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      (Assn.list (pScr + 51 * R.d.bufLen) ((R.s 51).take R.out3b.kNew) *
        Assn.list (pScr + 51 * R.d.bufLen + R.out3b.kNew) ((R.s 51).drop R.out3b.kNew)) *
      Assn.list pOrderOut ord0 *
      (Assn.list (pScr + R.d.bufLen) (R.p1.vOf.take R.p1.numV) *
        Assn.list (pScr + R.d.bufLen + R.p1.numV) (R.p1.vOf.drop R.p1.numV)) *
      Assn.list R.d.pMapV R.d3.mapV2 *
      Assn.list (pScr + 15 * R.d.bufLen)
        [R.d.nTot, (R.p1.vOf.take R.p1.numV).length, R.p1.nEdges] *
      Assn.list pActiveHdr R.hdrL) := by
  rw [refGraftP1_split (p := pScr + 51 * R.d.bufLen) (k := R.out3b.kNew) (xs := R.s 51)
      (by rw [R.sL 51 (by norm_num)]; exact R.kNew_le.2.2.1),
    refGraftP1_split (p := pScr + R.d.bufLen) (k := R.p1.numV) (xs := R.p1.vOf) R.numV_le_vOf,
    R.vOf_take_len, RefGraftGeomFreeAssn_def, RefGraftAuxActiveAssn_def]
  ac_rfl

/-- The post of `refGraftStage4bRawSpec` gives the post of `refGraftStage4bSpec`: the outputs of
`refGraftInstallAux` are the arrays of `RefGraftRun.g3`, `RefGraftRun.dep1`,
`RefGraftRun.height1`, `RefGraftRun.top1` and the order `RefGraftRun.ordOut`, the marks are
zero again (`RefGraftRun.mapV_clear`), and the header is `RefGraftRun.hdr'`
(`RefGraftRun.hdr'_toList`, `RefGraftRun.m'_eq`). -/
lemma RefGraftRun.stage4b_post_le {ws : ℕ} (R : RefGraftRun ws) (ord0 args : List ℕ)
    (o pActiveHdr pOrderOut pScr : ℕ) :
    (⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.rootG, R.d.h.cap,
          dynBagCap R.d.k, R.d.h.nFree, R.d.h.mLive, R.d.h.pPar, R.d.h.pLeft, R.d.h.pRight,
          R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pDep, R.d.h.pHeight, R.d.h.pTop,
          R.d.pInBlk, R.d.pMapV, pActiveHdr, pOrderOut, pScr, R.d.bufLen] ∧ o = R.out3b.kNew⌝ *
      RefGraftAuxActiveAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pDep R.d.h.pHeight R.d.h.pTop (refGraftAuxG (R.dAuxr ord0))
        (refGraftAuxDep (R.dAuxr ord0)) (refGraftAuxHeight (R.dAuxr ord0))
        (refGraftAuxTop (R.dAuxr ord0)) *
      Assn.list R.d.h.pFree R.free2 *
      Assn.list R.d.pInBlk R.p1.inBlk * Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      (Assn.list (pScr + 51 * R.d.bufLen) (refGraftAuxTopOrd (R.dAuxr ord0)) *
        Assn.list (pScr + 51 * R.d.bufLen + R.out3b.kNew) ((R.s 51).drop R.out3b.kNew)) *
      Assn.list pOrderOut (refGraftAuxOrdOut (R.dAuxr ord0)) *
      (Assn.list (pScr + R.d.bufLen) (R.p1.vOf.take R.p1.numV) *
        Assn.list (pScr + R.d.bufLen + R.p1.numV) (R.p1.vOf.drop R.p1.numV)) *
      Assn.list R.d.pMapV (clearMarksModel (R.p1.vOf.take R.p1.numV) R.d3.mapV2) *
      Assn.list (pScr + 15 * R.d.bufLen)
        [R.d.nTot, (R.p1.vOf.take R.p1.numV).length, R.p1.nEdges] *
      Assn.list pActiveHdr
        (((R.hdrL.set 7 (R.d.h.mLive - R.d.nTot + (R.d.mX + R.cn.nCN + R.p1.numComps))).set
          8 R.rootG).set 32 (R.d.h.nFree - (R.d.mX + R.cn.nCN + R.p1.numComps) + R.d.nTot))) ≤
    (⌜args = [R.d.mX, R.cn.nCN, R.p1.numComps, R.rootG, R.d.h.cap,
          dynBagCap R.d.k, R.d.h.nFree, R.d.h.mLive, R.d.h.pPar, R.d.h.pLeft, R.d.h.pRight,
          R.d.h.pBagLen, R.d.h.pBag, R.d.h.pEdges, R.d.h.pDep, R.d.h.pHeight, R.d.h.pTop,
          R.d.pInBlk, R.d.pMapV, pActiveHdr, pOrderOut, pScr, R.d.bufLen] ∧ o = R.out3b.kNew⌝ *
      RefGraftAuxActiveAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pDep R.d.h.pHeight R.d.h.pTop (R.g3 ord0) R.dep1 (R.height1 ord0)
        (R.top1 ord0) *
      Assn.list R.d.h.pFree R.free2 *
      Assn.list R.d.pInBlk R.p1.inBlk * Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      Assn.block (pScr + 51 * R.d.bufLen) R.d.bufLen *
      Assn.list pOrderOut (R.ordOut ord0) *
      Assn.list (pScr + R.d.bufLen) R.p1.vOf *
      Assn.list R.d.pMapV (List.replicate R.d.n 0) *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      Assn.list pActiveHdr R.hdr'.toList) := by
  have hkN : R.d.mX + R.cn.nCN + R.p1.numComps = R.out3b.kNew := by
    rw [R.out3b_spec.1, R.hp.mX_eq]
  have eG : refGraftAuxG (R.dAuxr ord0) = R.g3 ord0 := rfl
  have eD : refGraftAuxDep (R.dAuxr ord0) = R.dep1 := rfl
  have eH : refGraftAuxHeight (R.dAuxr ord0) = R.height1 ord0 := rfl
  have eT : refGraftAuxTop (R.dAuxr ord0) = R.top1 ord0 := rfl
  have eO : refGraftAuxOrdOut (R.dAuxr ord0) = R.ordOut ord0 := rfl
  have eQ : refGraftAuxTopOrd (R.dAuxr ord0) = R.topOrd := rfl
  have eF : R.nFree' = R.d.h.nFree - R.out3b.kNew + R.d.nTot := rfl
  have x51 : R.out3b.kNew + ((R.s 51).drop R.out3b.kNew).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 51 (by norm_num)]
    exact Nat.add_sub_cancel' R.kNew_le.2.2.1
  rw [eG, eD, eH, eT, eO, eQ, hkN, R.mapV_clear, R.vOf_take_len,
    ← refGraftP1_split (p := pScr + R.d.bufLen) (k := R.p1.numV) (xs := R.p1.vOf) R.numV_le_vOf,
    R.hdr'_toList, R.hdrL_eq, R.m'_eq, eF]
  gcongr
  exact refGraftP1_join_le_block R.topOrd_len x51

/-- **`refGraftStage4b` meets its spec**, for the auxiliary arrays with the constant `Ka`. -/
theorem refGraftStage4b_meets {ws : ℕ} {prog : Program} {f auxP clearP Ka : ℕ}
    (hp : prog.procs[f]? = some (refGraftStage4b auxP clearP))
    (haux : Meets ws prog auxP ((refGraftInstallAuxSpec ws).withCost fun d _ =>
      Ka * (d.kNew * (d.B * d.B + 1) + d.nEdges * (d.B + 1) + 1)))
    (hclear : prog.procs[clearP]? = some stClearMarks) :
    Meets ws prog f ((refGraftStage4bSpec ws).withCost fun x _ =>
      Ka * x.1.cost4b + 45 * x.1.p1.numV + 200) :=
  refGraftMod_weaken (refGraftStage4bRaw_meets hp haux hclear)
    (fun x args => iSup_mono fun pA => iSup_mono fun pO => iSup_mono fun pScr =>
      (x.1.stage4b_pre_eq x.2 args pA pO pScr).le)
    (fun x args o => iSup_mono fun pA => iSup_mono fun pO => iSup_mono fun pScr =>
      x.1.stage4b_post_le x.2 args o pA pO pScr)

end MinorDecomp.Dyn
