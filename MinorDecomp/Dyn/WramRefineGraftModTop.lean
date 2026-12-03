module

public import MinorDecomp.Dyn.WramRefineGraftModStage4b
public import MinorDecomp.Dyn.WramRefineGraftModScr
public import MinorDecomp.Dyn.WramRefineGraftModStage3

import Mathlib.Tactic.Ring
import WordRAM.Sep.Bridge
import WordRAM.Sep.Tactic

/-!
# The graft as one procedure (`refGraftComponents`)

`refGraftComponents` reads the configuration, the header of `D_X` and the header of `D`, works out
the sizes of the buffers, and runs the five stages: the three phases
(`refGraftStage1` to `refGraftStage3`) and the two parts of phase 4 (`refGraftStage4a`,
`refGraftStage4b`).

This file runs the program on a spec over pairs `(R, ord0)` of a run and the content of the
order (`refGraftComponentsRawSpec`). Its pre has the scratch cut into the `53` buffers of the
run, and its post has the arrays that the stages leave. `WramRefineGraftModTopSpec` turns it into
`refGraftComponentsSpec`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-- The words of the header of `D_X` of a run (`refXHdrList`). -/
abbrev RefGraftRun.xHdrL {ws : ℕ} (R : RefGraftRun ws) : List ℕ :=
  [R.d.rootX, R.d.mX, refExpandCap R.d.ms
    (dynEllAut R.d.k), R.d.hpX, R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k),
    R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
      (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
          (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
            (dynEllAut R.d.k) + refExpandCap R.d.ms
              (dynEllAut R.d.k), R.d.hpX + refExpandCap R.d.ms
                (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                  (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
                    (dynEllAut R.d.k) * dynEllAut R.d.k]

/-- The header of `D_X` of a run is `RefGraftRun.xHdrL`. -/
lemma RefGraftRun.xHdrL_eq {ws : ℕ} (R : RefGraftRun ws) :
    refXHdrList R.d.rootX R.d.mX R.d.ms (dynEllAut R.d.k) R.d.hpX = R.xHdrL := rfl

/-- **The graft.** The arguments are the addresses of the configuration, of the prefix, of the
arrays of the search, of the headers, of the order and of the scratch, and the lengths of the
prefix, of `EV` and of `BV`. -/
wram_def refGraftComponents (st1P st2P st3P st4aP st4bP : ℕ)
    (pCfgG, pPref, nW, pExp, nEV, pBlk, nBV, pDXHdr, pActiveHdr, pOrderOut, pScr) {
  pInX := mem[pCfgG + 0]
  pInF := mem[pCfgG + 1]
  pInBlk := mem[pCfgG + 2]
  pMapV := mem[pCfgG + 4]
  rootX := mem[pDXHdr + 0]
  mX := mem[pDXHdr + 1]
  capX := mem[pDXHdr + 2]
  hpX := mem[pDXHdr + 3]
  pXLeft := mem[pDXHdr + 4]
  pXRight := mem[pDXHdr + 5]
  pXBL := mem[pDXHdr + 6]
  pXBag := mem[pDXHdr + 7]
  BX := mem[pActiveHdr + 3]
  B := mem[pActiveHdr + 4]
  cap := mem[pActiveHdr + 6]
  mLive := mem[pActiveHdr + 7]
  root := mem[pActiveHdr + 8]
  pPar := mem[pActiveHdr + 15]
  pLeft := mem[pActiveHdr + 16]
  pRight := mem[pActiveHdr + 17]
  pBagLen := mem[pActiveHdr + 18]
  pBag := mem[pActiveHdr + 19]
  pEdges := mem[pActiveHdr + 20]
  pDep := mem[pActiveHdr + 21]
  pHeight := mem[pActiveHdr + 22]
  pTop := mem[pActiveHdr + 25]
  pFree := mem[pActiveHdr + 31]
  nFree := mem[pActiveHdr + 32]
  ms := mem[pXLeft + 0]
  nReach := nW + nEV
  L := 4 * (nReach + mX + 1) * (B * B + 1)
  maxNodes := nReach * B
  sBase := mX + 2 * maxNodes + nReach
  localCap := sBase + nBV
  numComps := st1P(cap, root, B, nBV, pPar, pLeft, pRight, pBagLen, pBag, pEdges, pInF, pInX,
    pMapV, pInBlk, pBlk, pScr, L)
  nCN := st2P(numComps, B, cap, mX, sBase, localCap, maxNodes, nBV, pBlk, pBagLen, pBag, pInX,
    pMapV, pLeft, pRight, pHeight, pInBlk, pInF, pScr, L)
  _u := st3P(mX, capX, BX, B, ms, rootX, numComps, nCN, cap, localCap, hpX, pXLeft, pXRight,
    pXBL, pXBag, pMapV, pScr, L)
  rootG := st4aP(mX, nCN, numComps, rootX, nBV, sBase, localCap, B, cap, nFree, pPar, pLeft,
    pRight, pBagLen, pBag, pEdges, pFree, pBlk, pScr, L)
  k := st4bP(mX, nCN, numComps, rootG, cap, B, nFree, mLive, pPar, pLeft, pRight, pBagLen, pBag,
    pEdges, pDep, pHeight, pTop, pInBlk, pMapV, pActiveHdr, pOrderOut, pScr, L)
  return k
}

/-- The spec of `refGraftComponents` on a run `R` and the content `ord0` of the order. The pre
is the pre of `refGraftComponentsSpec` with the scratch cut into the buffers `R.s i` and the
rest; the post holds the arrays that the stages leave. -/
noncomputable def refGraftComponentsRawSpec (ws : ℕ) : Spec (RefGraftRun ws × List ℕ) where
  pre := fun (R, ord0) args =>
    ⨆ (pCfgG : ℕ) (pPref : ℕ) (pExp : ℕ) (pBlk : ℕ) (pDXHdr : ℕ) (pActiveHdr : ℕ)
      (pOrderOut : ℕ) (pScr : ℕ),
      ⌜args = [pCfgG, pPref, R.d.W.length, pExp, R.d.EV.length, pBlk, R.d.BV.length, pDXHdr,
          pActiveHdr, pOrderOut, pScr] ∧
        pScr + refGraftWordNeed R.d < 2 ^ ws ∧ ord0.length = R.d.h.cap⌝ *
      (Assn.list pCfgG [R.d.pInX, R.d.pInF, R.d.pInBlk, R.d.pProfFlat, R.d.pMapV, R.d.pCompBuf] *
      Assn.list pPref (R.d.W.map R.d.nid) *
      Assn.list pExp R.d.expL *
      Assn.list pBlk R.d.blkL *
      Assn.list pDXHdr R.xHdrL *
      Assn.list (R.d.hpX) R.d.xPar *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k)) R.d.xRight *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k)) R.d.xBag *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) * dynEllAut R.d.k) R.d.subBase *
      Assn.list pActiveHdr R.hdrL *
      Assn.list R.d.h.pPar R.d.a.par *
      Assn.list R.d.h.pLeft R.d.a.left *
      Assn.list R.d.h.pRight R.d.a.right *
      Assn.list R.d.h.pBagLen R.d.a.bagLen *
      Assn.list R.d.h.pBag R.d.a.bag *
      Assn.list R.d.h.pEdges R.d.a.edges *
      Assn.list R.d.h.pDep R.d.a.dep *
      Assn.list R.d.h.pHeight R.d.a.height *
      Assn.list R.d.h.pTop R.d.a.top *
      Assn.list R.d.h.pFree R.d.a.freeStack *
      Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pInF R.d.inF *
      Assn.list R.d.pInBlk (List.replicate R.d.h.cap 0) *
      Assn.list R.d.pProfFlat R.d.profF *
      Assn.list R.d.pMapV (List.replicate R.d.n 0) *
      Assn.block R.d.pCompBuf R.d.h.cap *
      Assn.list pOrderOut ord0 *
      (Assn.list (pScr) (R.s 0) *
        Assn.list (pScr + R.d.bufLen) (R.s 1) *
        Assn.list (pScr + 2 * R.d.bufLen) (R.s 2) *
        Assn.list (pScr + 3 * R.d.bufLen) (R.s 3) *
        Assn.list (pScr + 4 * R.d.bufLen) (R.s 4) *
        Assn.list (pScr + 5 * R.d.bufLen) (R.s 5) *
        Assn.list (pScr + 6 * R.d.bufLen) (R.s 6) *
        Assn.list (pScr + 7 * R.d.bufLen) (R.s 7) *
        Assn.list (pScr + 8 * R.d.bufLen) (R.s 8) *
        Assn.list (pScr + 9 * R.d.bufLen) (R.s 9) *
        Assn.list (pScr + 10 * R.d.bufLen) (R.s 10) *
        Assn.list (pScr + 11 * R.d.bufLen) (R.s 11) *
        Assn.list (pScr + 12 * R.d.bufLen) (R.s 12) *
        Assn.list (pScr + 13 * R.d.bufLen) (R.s 13) *
        Assn.list (pScr + 14 * R.d.bufLen) (R.s 14) *
        Assn.list (pScr + 15 * R.d.bufLen) (R.s 15) *
        Assn.list (pScr + 16 * R.d.bufLen) (R.s 16) *
        Assn.list (pScr + 17 * R.d.bufLen) (R.s 17) *
        Assn.list (pScr + 18 * R.d.bufLen) (R.s 18) *
        Assn.list (pScr + 19 * R.d.bufLen) (R.s 19) *
        Assn.list (pScr + 20 * R.d.bufLen) (R.s 20) *
        Assn.list (pScr + 21 * R.d.bufLen) (R.s 21) *
        Assn.list (pScr + 22 * R.d.bufLen) (R.s 22) *
        Assn.list (pScr + 23 * R.d.bufLen) (R.s 23) *
        Assn.list (pScr + 24 * R.d.bufLen) (R.s 24) *
        Assn.list (pScr + 25 * R.d.bufLen) (R.s 25) *
        Assn.list (pScr + 26 * R.d.bufLen) (R.s 26) *
        Assn.list (pScr + 27 * R.d.bufLen) (R.s 27) *
        Assn.list (pScr + 28 * R.d.bufLen) (R.s 28) *
        Assn.list (pScr + 29 * R.d.bufLen) (R.s 29) *
        Assn.list (pScr + 30 * R.d.bufLen) (R.s 30) *
        Assn.list (pScr + 31 * R.d.bufLen) (R.s 31) *
        Assn.list (pScr + 32 * R.d.bufLen) (R.s 32) *
        Assn.list (pScr + 33 * R.d.bufLen) (R.s 33) *
        Assn.list (pScr + 34 * R.d.bufLen) (R.s 34) *
        Assn.list (pScr + 35 * R.d.bufLen) (R.s 35) *
        Assn.list (pScr + 36 * R.d.bufLen) (R.s 36) *
        Assn.list (pScr + 37 * R.d.bufLen) (R.s 37) *
        Assn.list (pScr + 38 * R.d.bufLen) (R.s 38) *
        Assn.list (pScr + 39 * R.d.bufLen) (R.s 39) *
        Assn.list (pScr + 40 * R.d.bufLen) (R.s 40) *
        Assn.list (pScr + 41 * R.d.bufLen) (R.s 41) *
        Assn.list (pScr + 42 * R.d.bufLen) (R.s 42) *
        Assn.list (pScr + 43 * R.d.bufLen) (R.s 43) *
        Assn.list (pScr + 44 * R.d.bufLen) (R.s 44) *
        Assn.list (pScr + 45 * R.d.bufLen) (R.s 45) *
        Assn.list (pScr + 46 * R.d.bufLen) (R.s 46) *
        Assn.list (pScr + 47 * R.d.bufLen) (R.s 47) *
        Assn.list (pScr + 48 * R.d.bufLen) (R.s 48) *
        Assn.list (pScr + 49 * R.d.bufLen) (R.s 49) *
        Assn.list (pScr + 50 * R.d.bufLen) (R.s 50) *
        Assn.list (pScr + 51 * R.d.bufLen) (R.s 51) *
        Assn.list (pScr + 52 * R.d.bufLen) (R.s 52)) *
      Assn.block (pScr + 53 * R.d.bufLen) (11 * R.d.bufLen))
  post := fun (R, ord0) args r =>
    ⨆ (pCfgG : ℕ) (pPref : ℕ) (pExp : ℕ) (pBlk : ℕ) (pDXHdr : ℕ) (pActiveHdr : ℕ)
      (pOrderOut : ℕ) (pScr : ℕ),
      ⌜args = [pCfgG, pPref, R.d.W.length, pExp, R.d.EV.length, pBlk, R.d.BV.length, pDXHdr,
          pActiveHdr, pOrderOut, pScr] ∧
        r = R.out3b.kNew ∧ ord0.length = R.d.h.cap⌝ *
      (Assn.list pCfgG [R.d.pInX, R.d.pInF, R.d.pInBlk, R.d.pProfFlat, R.d.pMapV, R.d.pCompBuf] *
      Assn.list pPref (R.d.W.map R.d.nid) *
      Assn.list pExp R.d.expL *
      Assn.list pBlk R.d.blkL *
      Assn.list pDXHdr R.xHdrL *
      Assn.list (R.d.hpX) R.d.xPar *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k)) R.d.xRight *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k)) R.d.xBag *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
        (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
          (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) * dynEllAut R.d.k) R.d.subBase *
      Assn.list pActiveHdr R.hdr'.toList *
      RefGraftAuxActiveAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pDep R.d.h.pHeight R.d.h.pTop (R.g3 ord0) R.dep1 (R.height1 ord0)
        (R.top1 ord0) *
      Assn.list R.d.h.pFree R.free2 *
      Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pInF R.d.inF *
      Assn.list R.d.pInBlk R.p1.inBlk *
      Assn.list R.d.pProfFlat R.d.profF *
      Assn.list R.d.pMapV (List.replicate R.d.n 0) *
      Assn.block R.d.pCompBuf R.d.h.cap *
      Assn.list pOrderOut (R.ordOut ord0) *
      (Assn.list (pScr) R.p1.expOrd *
        Assn.list (pScr + R.d.bufLen) R.p1.vOf *
        Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
        Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
        Assn.block (pScr + 4 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 5 * R.d.bufLen) R.d.bufLen *
        (Assn.block (pScr + 6 * R.d.bufLen) (dynBagCap R.d.k) *
        Assn.list (pScr + 6 * R.d.bufLen + dynBagCap R.d.k) ((R.s 6).drop (dynBagCap R.d.k))) *
        Assn.block (pScr + 7 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 8 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 9 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 10 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 11 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 12 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 13 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 14 * R.d.bufLen) R.d.bufLen *
        (Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
        Assn.list (pScr + 15 * R.d.bufLen + 3) ((R.s 15).drop 3)) *
        Assn.block (pScr + 16 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 17 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 18 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 19 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 20 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 21 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 22 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 23 * R.d.bufLen) R.d.bufLen *
        (Assn.list (pScr + 24 * R.d.bufLen) R.out3b.locPar *
        Assn.list (pScr + 24 * R.d.bufLen + R.d.localCap) ((R.s 24).drop R.d.localCap)) *
        (Assn.list (pScr + 25 * R.d.bufLen) R.out3b.locLeft *
        Assn.list (pScr + 25 * R.d.bufLen + R.d.localCap) ((R.s 25).drop R.d.localCap)) *
        (Assn.list (pScr + 26 * R.d.bufLen) R.out3b.locRight *
        Assn.list (pScr + 26 * R.d.bufLen + R.d.localCap) ((R.s 26).drop R.d.localCap)) *
        (Assn.list (pScr + 27 * R.d.bufLen) R.out3b.locBL *
        Assn.list (pScr + 27 * R.d.bufLen + R.d.localCap) ((R.s 27).drop R.d.localCap)) *
        (Assn.list (pScr + 28 * R.d.bufLen) R.out3b.locBag *
        Assn.list (pScr + 28 * R.d.bufLen + R.d.localCap * dynBagCap R.d.k)
          ((R.s 28).drop (R.d.localCap * dynBagCap R.d.k))) *
        Assn.block (pScr + 29 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 30 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 31 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 32 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 33 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 34 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 35 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 36 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 37 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 38 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 39 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 40 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 41 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 42 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 43 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 44 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 45 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 46 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 47 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 48 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 49 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 50 * R.d.bufLen) R.d.bufLen *
        Assn.block (pScr + 51 * R.d.bufLen) R.d.bufLen *
        Assn.list (pScr + 52 * R.d.bufLen) (R.s 52)) *
      Assn.block (pScr + 53 * R.d.bufLen) (11 * R.d.bufLen))

/-- The scratch of a run holds the `64` buffers of the run. -/
lemma RefGraftRun.scr_fit {ws : ℕ} (R : RefGraftRun ws) {p : ℕ}
    (h : p + refGraftWordNeed R.d < 2 ^ ws) : p + 64 * R.d.bufLen < 2 ^ ws := by
  have e : refGraftWordNeed R.d = 64 * R.d.bufLen +
      64 * (R.d.h.cap + R.d.n + refExpandCap R.d.ms (dynEllAut R.d.k) + 1) *
        (dynBagCap R.d.k * dynBagCap R.d.k + 1) := by
    unfold refGraftWordNeed refGraftScrWords RefGraftIn.bufLen; ring
  wr_omega

/-- The first word of the left children of `D_X` is the number `ms` of nodes of `D_s`
(`ExpandAllInv` at the root slot `0`, with `0 < ms` since `D_s` has a root). -/
lemma RefGraftRun.xLeft_zero {ws : ℕ} (R : RefGraftRun ws) (h : 0 < R.d.xLeft.length) :
    R.d.xLeft[0] = R.d.ms := by
  have hms : 0 < R.d.ms := Fin.pos R.d.Ds.tree.root
  have e := (R.hp.ds_exp.2.2.2.2.2.2 0 hms).2.2.1
  rw [List.getD_eq_getElem _ _ h] at e
  simpa using e

/-- `D_X` has room: its size is positive. -/
lemma RefGraftRun.capX_pos {ws : ℕ} (R : RefGraftRun ws) :
    0 < refExpandCap R.d.ms (dynEllAut R.d.k) := by
  have hms : 0 < R.d.ms := Fin.pos R.d.Ds.tree.root
  have h1 := R.sizes3.1
  have h2 := R.hp.mX_le
  wr_omega

section Raw

-- The size `refExpandCap` of `D_X` has a power of two in it; `whnf` on it is slow.
attribute [local irreducible] refExpandCap

set_option maxHeartbeats 2000000 in
/-- `refGraftComponents` meets `refGraftComponentsRawSpec`, for stages with the given
constants. -/
theorem refGraftComponentsRaw_meets {ws : ℕ} {prog : Program}
    {f st1P st2P st3P st4aP st4bP K1 K2 K3 Kf Kg Ka : ℕ}
    (hp : prog.procs[f]? = some (refGraftComponents st1P st2P st3P st4aP st4bP))
    (h1 : Meets ws prog st1P ((refGraftStage1Spec ws).withCost fun R _ =>
      K1 * refGraftPhase1Cost R.d1 + 200))
    (h2 : Meets ws prog st2P ((refGraftStage2Spec ws).withCost fun R _ =>
      K2 * refGraftPhase2Cost R.d2 + 300))
    (h3 : Meets ws prog st3P ((refGraftStage3Spec ws).withCost fun R _ =>
      K3 * refGraftPhase3Cost R.d3 + Kf * (R.d.bufLen + 1) + 250))
    (h4a : Meets ws prog st4aP ((refGraftStage4aSpec ws).withCost fun R _ =>
      Kg * R.cost4a + 150))
    (h4b : Meets ws prog st4bP ((refGraftStage4bSpec ws).withCost fun x _ =>
      Ka * x.1.cost4b + 45 * x.1.p1.numV + 200)) :
    Meets ws prog f ((refGraftComponentsRawSpec ws).withCost fun x _ =>
      K1 * refGraftPhase1Cost x.1.d1 + K2 * refGraftPhase2Cost x.1.d2 +
        K3 * refGraftPhase3Cost x.1.d3 + Kf * (x.1.d.bufLen + 1) + Kg * x.1.cost4a +
        Ka * x.1.cost4b + 45 * x.1.p1.numV + 2000) := by
  sep_enter ⟨R, ord0⟩ with hW hord
  sep_words
  have h64 := R.scr_fit hW
  have h53 : pScr + 53 * R.d.bufLen < 2 ^ ws := by wr_omega
  have hbw : R.d.bufLen < 2 ^ ws := by wr_omega
  -- the loads of the configuration and of the two headers
  iterate 28 sep_step
  obtain rfl : pInX = R.d.pInX := hpInX
  obtain rfl : pInF = R.d.pInF := hpInF
  obtain rfl : pInBlk = R.d.pInBlk := hpInBlk
  obtain rfl : pMapV = R.d.pMapV := hpMapV
  obtain rfl : rootX = R.d.rootX := hrootX
  obtain rfl : mX = R.d.mX := hmX
  obtain rfl : capX = refExpandCap R.d.ms (dynEllAut R.d.k) := hcapX
  obtain rfl : hpX = R.d.hpX := hhpX
  obtain rfl : pXLeft = R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) := hpXLeft
  obtain rfl : pXRight = R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) +
    refExpandCap R.d.ms (dynEllAut R.d.k) := hpXRight
  obtain rfl : pXBL = R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) +
    refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) := hpXBL
  obtain rfl : pXBag = R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) +
    refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) +
    refExpandCap R.d.ms (dynEllAut R.d.k) := hpXBag
  obtain rfl : BX = dynEllAut R.d.k := hBX
  obtain rfl : B = dynBagCap R.d.k := hB
  obtain rfl : cap = R.d.h.cap := hcap
  obtain rfl : mLive = R.d.h.mLive := hmLive
  obtain rfl : root = R.d.h.root := hroot
  obtain rfl : pPar = R.d.h.pPar := hpPar
  obtain rfl : pLeft = R.d.h.pLeft := hpLeft
  obtain rfl : pRight = R.d.h.pRight := hpRight
  obtain rfl : pBagLen = R.d.h.pBagLen := hpBagLen
  obtain rfl : pBag = R.d.h.pBag := hpBag
  obtain rfl : pEdges = R.d.h.pEdges := hpEdges
  obtain rfl : pDep = R.d.h.pDep := hpDep
  obtain rfl : pHeight = R.d.h.pHeight := hpHeight
  obtain rfl : pTop = R.d.h.pTop := hpTop
  obtain rfl : pFree = R.d.h.pFree := hpFree
  obtain rfl : nFree = R.d.h.nFree := hnFree
  -- the number of nodes of `D_s`, the first word of the left children of `D_X`
  have hxl : R.d.xLeft.length = refExpandCap R.d.ms (dynEllAut R.d.k) := R.hp.ds_exp.2.1
  have hcx := R.capX_pos
  sep_step
  obtain rfl : ms = R.d.ms := hms.trans (R.xLeft_zero (by wr_omega))
  -- the sizes of the buffers and of the local arrays
  obtain ⟨-, -, hmN, -, hlC, -, -⟩ := R.buf2
  have eN : R.d.nReach = R.d.W.length + R.d.EV.length := rfl
  have eL : 4 * (R.d.nReach + R.d.mX + 1) * (dynBagCap R.d.k * dynBagCap R.d.k + 1) =
      R.d.bufLen := rfl
  have hL4 : 4 * (R.d.nReach + R.d.mX + 1) ≤ R.d.bufLen :=
    eL ▸ Nat.le_mul_of_pos_right _ (by wr_omega)
  have hLB : dynBagCap R.d.k * dynBagCap R.d.k + 1 ≤ R.d.bufLen :=
    eL ▸ Nat.le_mul_of_pos_left _ (by wr_omega)
  have eM : R.d.maxNodes = R.d.nReach * dynBagCap R.d.k := rfl
  have eC : R.d.localCap = R.d.mX + 2 * R.d.maxNodes + R.d.nReach + R.d.BV.length := rfl
  have eC' : R.d.localCap = R.d.sBase + R.d.BV.length := rfl
  sep_step
  obtain rfl : nReach = R.d.nReach := hnReach
  sep_step
  obtain rfl : L = R.d.bufLen := hL
  sep_step
  obtain rfl : maxNodes = R.d.maxNodes := hmaxNodes
  sep_step
  obtain rfl : sBase = R.d.sBase := hsBase
  sep_step
  obtain rfl : localCap = R.d.localCap := hlocalCap
  -- the five stages
  sep_step from R
  obtain rfl : numComps = R.p1.numComps := hnumComps
  sep_step from R
  obtain rfl : nCN = R.cn.nCN := hnCN
  sep_step from R
  sep_step from R
  sep_step from (R, ord0)
  sep_step

end Raw

end MinorDecomp.Dyn
