module

public import MinorDecomp.Dyn.WramRefineGraftModStage4b
public import MinorDecomp.Dyn.WramRefineGraftModScr
public import MinorDecomp.Dyn.WramRefineGraftModStage3

import Mathlib.Tactic.Ring
import WordRAM.Sep.Bridge
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The graft as one procedure (`refGraftComponents`)

`refGraftComponents` reads the configuration, the header of `D_X` and the header of `D`, works out
the sizes of the buffers, and runs the five stages: the three phases
(`refGraftStage1` to `refGraftStage3`) and the two parts of phase 4 (`refGraftStage4a`,
`refGraftStage4b`).

This file runs the program on a spec over pairs `(R, ord0)` of a run and the content of the
order (`refGraftComponentsRawSpec`). Its pre bundles the untouched arrays and keeps the `53`
scratch buffers in `refGraftScrBufs`, opening each stage's slice on demand and collapsing dead
buffers back into `Assn.block` immediately after each stage. `WramRefineGraftModTopSpec` turns it
into `refGraftComponentsSpec`.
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

/-! ## Bundled heap assertions -/

/-- The arrays that none of the five stages read or modify. -/
irreducible_def refGraftStaticAssn {ws : ℕ} (R : RefGraftRun ws) (pPref pExp pScr : ℕ) : Assn :=
  Assn.list pPref (R.d.W.map R.d.nid) *
  Assn.list pExp R.d.expL *
  Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
    (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
      (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) * dynEllAut R.d.k) R.d.subBase *
  Assn.list R.d.pProfFlat R.d.profF *
  Assn.block R.d.pCompBuf R.d.h.cap *
  Assn.block (pScr + 53 * R.d.bufLen) (11 * R.d.bufLen)

/-- The working arrays untouched during the header/config loads at the start of
`refGraftComponents`. -/
irreducible_def refGraftWorkAssn {ws : ℕ} (R : RefGraftRun ws)
    (pBlk pOrderOut pScr : ℕ) (ord0 : List ℕ) : Assn :=
  Assn.list pBlk R.d.blkL *
  Assn.list (R.d.hpX) R.d.xPar *
  Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
    (dynEllAut R.d.k)) R.d.xRight *
  Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
    (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
  Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
    (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
      (dynEllAut R.d.k)) R.d.xBag *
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
  Assn.list R.d.pMapV (List.replicate R.d.n 0) *
  Assn.list pOrderOut ord0 *
  refGraftScrBufs pScr R.d.bufLen R.s 53

/-- The five arrays of `D_X` (read only by Stage 3). -/
irreducible_def refGraftXAssn {ws : ℕ} (R : RefGraftRun ws) : Assn :=
  Assn.list (R.d.hpX) R.d.xPar *
  Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
  Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
    (dynEllAut R.d.k)) R.d.xRight *
  Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
    (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xBL *
  Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
    (dynEllAut R.d.k) + refExpandCap R.d.ms (dynEllAut R.d.k) + refExpandCap R.d.ms
      (dynEllAut R.d.k)) R.d.xBag

/-- The spec of `refGraftComponents` on a run `R` and the content `ord0` of the order. The pre
bundles the untouched and working arrays (with the `53` scratch buffers in `refGraftScrBufs`);
the post holds the updated arrays and collapses the `53` scratch buffers back into a single
`Assn.block`. -/
noncomputable def refGraftComponentsRawSpec (ws : ℕ) : Spec (RefGraftRun ws × List ℕ) where
  pre := fun (R, ord0) args =>
    ⨆ (pCfgG : ℕ) (pPref : ℕ) (pExp : ℕ) (pBlk : ℕ) (pDXHdr : ℕ) (pActiveHdr : ℕ)
      (pOrderOut : ℕ) (pScr : ℕ),
      ⌜args = [pCfgG, pPref, R.d.W.length, pExp, R.d.EV.length, pBlk, R.d.BV.length, pDXHdr,
          pActiveHdr, pOrderOut, pScr] ∧
        pScr + refGraftWordNeed R.d < 2 ^ ws ∧ ord0.length = R.d.h.cap⌝ *
      (Assn.list pCfgG [R.d.pInX, R.d.pInF, R.d.pInBlk, R.d.pProfFlat, R.d.pMapV, R.d.pCompBuf] *
      Assn.list pDXHdr R.xHdrL *
      Assn.list pActiveHdr R.hdrL *
      Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
      refGraftStaticAssn R pPref pExp pScr *
      refGraftWorkAssn R pBlk pOrderOut pScr ord0)
  post := fun (R, ord0) args r =>
    ⨆ (pCfgG : ℕ) (pPref : ℕ) (pExp : ℕ) (pBlk : ℕ) (pDXHdr : ℕ) (pActiveHdr : ℕ)
      (pOrderOut : ℕ) (pScr : ℕ),
      ⌜args = [pCfgG, pPref, R.d.W.length, pExp, R.d.EV.length, pBlk, R.d.BV.length, pDXHdr,
          pActiveHdr, pOrderOut, pScr] ∧
        r = R.out3b.kNew ∧ ord0.length = R.d.h.cap⌝ *
      (Assn.list pCfgG [R.d.pInX, R.d.pInF, R.d.pInBlk, R.d.pProfFlat, R.d.pMapV, R.d.pCompBuf] *
      Assn.list pDXHdr R.xHdrL *
      Assn.list pActiveHdr R.hdr'.toList *
      refGraftStaticAssn R pPref pExp pScr *
      refGraftXAssn R *
      Assn.list pBlk R.d.blkL *
      RefGraftAuxActiveAssn R.d.h.pPar R.d.h.pLeft R.d.h.pRight R.d.h.pBagLen R.d.h.pBag
        R.d.h.pEdges R.d.h.pDep R.d.h.pHeight R.d.h.pTop (R.g3 ord0) R.dep1 (R.height1 ord0)
        (R.top1 ord0) *
      Assn.list R.d.h.pFree R.free2 *
      Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pInF R.d.inF *
      Assn.list R.d.pInBlk R.p1.inBlk *
      Assn.list R.d.pMapV (List.replicate R.d.n 0) *
      Assn.list pOrderOut (R.ordOut ord0) *
      Assn.block pScr (53 * R.d.bufLen))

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

/-! ## Buffer-segment opening and block-collapsing lemmas -/

section Raw

-- The size `refExpandCap` of `D_X` has a power of two in it; `whnf` on it is slow.
attribute [local irreducible] refExpandCap

private lemma list_pair_le_block (p : ℕ) {k N : ℕ} {a b : List ℕ} (ha : a.length = k)
    (h : k + b.length = N) : Assn.list p a * Assn.list (p + k) b ≤ Assn.block p N := by
  subst ha
  rw [← Assn.list_append]
  exact Assn.list_le_block (by rw [List.length_append]; exact h)

private lemma refGraftRun_drop_len {ws : ℕ} (R : RefGraftRun ws) (i : ℕ) {k : ℕ}
    (hk : k ≤ R.d.bufLen) (hi : i < 53 := by wr_omega) :
    k + ((R.s i).drop k).length = R.d.bufLen := by
  rw [List.length_drop, R.sL i hi]; wr_omega

private lemma refGraftScrBufs_split_stages (p L : ℕ) (s : ℕ → List ℕ) :
    refGraftScrBufs p L s 53 =
      Assn.list p (s 0) * Assn.list (p + L) (s 1) *
      Assn.list (p + 2 * L) (s 2) * Assn.list (p + 3 * L) (s 3) *
      Assn.list (p + 4 * L) (s 4) * Assn.list (p + 5 * L) (s 5) *
      Assn.list (p + 6 * L) (s 6) * Assn.list (p + 7 * L) (s 7) *
      Assn.list (p + 8 * L) (s 8) * Assn.list (p + 9 * L) (s 9) *
      Assn.list (p + 10 * L) (s 10) * Assn.list (p + 11 * L) (s 11) *
      Assn.list (p + 12 * L) (s 12) * Assn.list (p + 13 * L) (s 13) *
      Assn.list (p + 14 * L) (s 14) * Assn.list (p + 15 * L) (s 15) *
      refGraftScrSeg p L s 16 17 *
      refGraftScrSeg p L s 33 13 *
      refGraftScrSeg p L s 46 5 *
      Assn.list (p + 51 * L) (s 51) *
      Assn.list (p + 52 * L) (s 52) := by
  rw [show (53 : ℕ) = 16 + 37 from rfl, refGraftScrBufs_split,
      show (37 : ℕ) = 17 + 20 from rfl, refGraftScrSeg_split,
      show (20 : ℕ) = 13 + 7 from rfl, refGraftScrSeg_split,
      show (7 : ℕ) = 5 + 2 from rfl, refGraftScrSeg_split]
  simp only [refGraftScrBufs, refGraftScrSeg, Nat.zero_mul, Nat.add_zero, one_mul, ← mul_assoc]

private lemma refGraftScrSeg_16_17 (p L : ℕ) (s : ℕ → List ℕ) :
    refGraftScrSeg p L s 16 17 =
      Assn.list (p + 16 * L) (s 16) * Assn.list (p + 17 * L) (s 17) *
      Assn.list (p + 18 * L) (s 18) * Assn.list (p + 19 * L) (s 19) *
      Assn.list (p + 20 * L) (s 20) * Assn.list (p + 21 * L) (s 21) *
      Assn.list (p + 22 * L) (s 22) * Assn.list (p + 23 * L) (s 23) *
      Assn.list (p + 24 * L) (s 24) * Assn.list (p + 25 * L) (s 25) *
      Assn.list (p + 26 * L) (s 26) * Assn.list (p + 27 * L) (s 27) *
      Assn.list (p + 28 * L) (s 28) * Assn.list (p + 29 * L) (s 29) *
      Assn.list (p + 30 * L) (s 30) * Assn.list (p + 31 * L) (s 31) *
      Assn.list (p + 32 * L) (s 32) := by
  simp only [refGraftScrSeg, one_mul]

private lemma refGraftScrSeg_33_13 (p L : ℕ) (s : ℕ → List ℕ) :
    refGraftScrSeg p L s 33 13 =
      Assn.list (p + 33 * L) (s 33) * Assn.list (p + 34 * L) (s 34) *
      Assn.list (p + 35 * L) (s 35) * Assn.list (p + 36 * L) (s 36) *
      Assn.list (p + 37 * L) (s 37) * Assn.list (p + 38 * L) (s 38) *
      Assn.list (p + 39 * L) (s 39) * Assn.list (p + 40 * L) (s 40) *
      Assn.list (p + 41 * L) (s 41) * Assn.list (p + 42 * L) (s 42) *
      Assn.list (p + 43 * L) (s 43) * Assn.list (p + 44 * L) (s 44) *
      Assn.list (p + 45 * L) (s 45) := by
  simp only [refGraftScrSeg, one_mul]

private lemma refGraftScrSeg_46_5 (p L : ℕ) (s : ℕ → List ℕ) :
    refGraftScrSeg p L s 46 5 =
      Assn.list (p + 46 * L) (s 46) * Assn.list (p + 47 * L) (s 47) *
      Assn.list (p + 48 * L) (s 48) * Assn.list (p + 49 * L) (s 49) *
      Assn.list (p + 50 * L) (s 50) := by
  simp only [refGraftScrSeg, one_mul]

private lemma block_adj {p a b c d L : ℕ} (hc : c = a + b) (hd : d = b + 1) :
    Assn.block (p + a * L) (b * L) * Assn.block (p + c * L) L =
      Assn.block (p + a * L) (d * L) := by
  subst hc hd
  rw [show p + (a + b) * L = p + a * L + b * L by ring, show (b + 1) * L = b * L + L by ring]
  exact (Assn.block_add _ _ _).symm

private lemma block_adj_mul {p a b c k d L : ℕ} (hc : c = a + b) (hd : d = b + k) :
    Assn.block (p + a * L) (b * L) * Assn.block (p + c * L) (k * L) =
      Assn.block (p + a * L) (d * L) := by
  subst hc hd
  rw [show p + (a + b) * L = p + a * L + b * L by ring, show (b + k) * L = b * L + k * L by ring]
  exact (Assn.block_add _ _ _).symm

private lemma block_adj1 {p a c L : ℕ} (hc : c = a + 1) :
    Assn.block (p + a * L) L * Assn.block (p + c * L) L = Assn.block (p + a * L) (2 * L) := by
  simpa only [Nat.one_mul] using block_adj (p := p) (a := a) (b := 1) (c := c) (d := 2) (L := L) hc rfl

private lemma collapse_s1_dead {ws : ℕ} (R : RefGraftRun ws) (pScr : ℕ) :
    Assn.block (pScr + 4 * R.d.bufLen) R.d.bufLen *
    Assn.block (pScr + 5 * R.d.bufLen) R.d.bufLen *
    Assn.block (pScr + 6 * R.d.bufLen) (dynBagCap R.d.k) *
    Assn.list (pScr + 6 * R.d.bufLen + dynBagCap R.d.k) ((R.s 6).drop (dynBagCap R.d.k)) *
    Assn.block (pScr + 7 * R.d.bufLen) R.d.bufLen *
    Assn.block (pScr + 8 * R.d.bufLen) R.d.bufLen *
    Assn.block (pScr + 9 * R.d.bufLen) R.d.bufLen *
    Assn.block (pScr + 10 * R.d.bufLen) R.d.bufLen ≤
      Assn.block (pScr + 4 * R.d.bufLen) (7 * R.d.bufLen) := by
  have hBL : dynBagCap R.d.k ≤ R.d.bufLen := by
    have := R.bufLen_eq; have := Nat.le_mul_self (dynBagCap R.d.k); wr_omega
  have h6 := refGraftMod_block_join (p := pScr + 6 * R.d.bufLen) (refGraftRun_drop_len R 6 hBL)
  rw [block_adj1 rfl, mul_assoc (Assn.block (pScr + 4 * R.d.bufLen) _)]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h6) le_rfl) le_rfl) le_rfl) le_rfl) ?_
  iterate 5 rw [block_adj rfl rfl]

private lemma collapse_s2_dead (pScr L : ℕ) :
    Assn.block (pScr + 11 * L) L * Assn.block (pScr + 12 * L) L * Assn.block (pScr + 13 * L) L *
    Assn.block (pScr + 14 * L) L *
    Assn.block (pScr + 18 * L) L * Assn.block (pScr + 19 * L) L * Assn.block (pScr + 20 * L) L *
    Assn.block (pScr + 21 * L) L * Assn.block (pScr + 22 * L) L * Assn.block (pScr + 23 * L) L *
    Assn.block (pScr + 29 * L) L * Assn.block (pScr + 30 * L) L =
      Assn.block (pScr + 11 * L) (4 * L) *
      Assn.block (pScr + 18 * L) (6 * L) *
      Assn.block (pScr + 29 * L) (2 * L) := by
  rw [block_adj1 rfl, block_adj rfl rfl, block_adj rfl rfl]
  simp only [mul_assoc]
  rw [← mul_assoc (Assn.block (pScr + 18 * L) L), block_adj1 rfl,
      ← mul_assoc (Assn.block (pScr + 18 * L) _), block_adj rfl rfl,
      ← mul_assoc (Assn.block (pScr + 18 * L) _), block_adj rfl rfl,
      ← mul_assoc (Assn.block (pScr + 18 * L) _), block_adj rfl rfl,
      ← mul_assoc (Assn.block (pScr + 18 * L) _), block_adj rfl rfl,
      block_adj1 rfl]

private lemma collapse_s3_dead (pScr L : ℕ) :
    Assn.block (pScr + 16 * L) L * Assn.block (pScr + 17 * L) L *
    Assn.block (pScr + 18 * L) (6 * L) *
    Assn.block (pScr + 29 * L) (2 * L) *
    Assn.block (pScr + 31 * L) L * Assn.block (pScr + 32 * L) L *
    Assn.block (pScr + 33 * L) L * Assn.block (pScr + 34 * L) L *
    Assn.block (pScr + 35 * L) L * Assn.block (pScr + 36 * L) L *
    Assn.block (pScr + 37 * L) L * Assn.block (pScr + 38 * L) L *
    Assn.block (pScr + 39 * L) L * Assn.block (pScr + 40 * L) L *
    Assn.block (pScr + 41 * L) L * Assn.block (pScr + 42 * L) L *
    Assn.block (pScr + 43 * L) L * Assn.block (pScr + 44 * L) L *
    Assn.block (pScr + 45 * L) L =
      Assn.block (pScr + 16 * L) (8 * L) * Assn.block (pScr + 29 * L) (17 * L) := by
  rw [block_adj1 rfl, block_adj_mul rfl rfl]
  simp only [mul_assoc]
  iterate 14 rw [← mul_assoc (Assn.block (pScr + 29 * L) _), block_adj rfl rfl]
  rw [block_adj rfl rfl]

private lemma collapse_s4a_dead {ws : ℕ} (R : RefGraftRun ws) (pScr : ℕ) :
    Assn.list pScr R.p1.expOrd *
    Assn.block (pScr + 16 * R.d.bufLen) (8 * R.d.bufLen) *
    Assn.list (pScr + 24 * R.d.bufLen) R.out3b.locPar *
    Assn.list (pScr + 24 * R.d.bufLen + R.d.localCap) ((R.s 24).drop R.d.localCap) *
    Assn.list (pScr + 25 * R.d.bufLen) R.out3b.locLeft *
    Assn.list (pScr + 25 * R.d.bufLen + R.d.localCap) ((R.s 25).drop R.d.localCap) *
    Assn.list (pScr + 26 * R.d.bufLen) R.out3b.locRight *
    Assn.list (pScr + 26 * R.d.bufLen + R.d.localCap) ((R.s 26).drop R.d.localCap) *
    Assn.list (pScr + 27 * R.d.bufLen) R.out3b.locBL *
    Assn.list (pScr + 27 * R.d.bufLen + R.d.localCap) ((R.s 27).drop R.d.localCap) *
    Assn.list (pScr + 28 * R.d.bufLen) R.out3b.locBag *
    Assn.list (pScr + 28 * R.d.bufLen + R.d.localCap * dynBagCap R.d.k)
      ((R.s 28).drop (R.d.localCap * dynBagCap R.d.k)) *
    Assn.block (pScr + 29 * R.d.bufLen) (17 * R.d.bufLen) *
    Assn.block (pScr + 46 * R.d.bufLen) R.d.bufLen *
    Assn.block (pScr + 47 * R.d.bufLen) R.d.bufLen *
    Assn.block (pScr + 48 * R.d.bufLen) R.d.bufLen *
    Assn.block (pScr + 49 * R.d.bufLen) R.d.bufLen *
    Assn.block (pScr + 50 * R.d.bufLen) R.d.bufLen ≤
      Assn.block pScr R.d.bufLen * Assn.block (pScr + 16 * R.d.bufLen) (35 * R.d.bufLen) := by
  obtain ⟨-, -, -, -, hcL, hcBL, -⟩ := R.buf2
  have h0 : Assn.list pScr R.p1.expOrd ≤ Assn.block pScr R.d.bufLen :=
    Assn.list_le_block (by rw [R.p1_eq.1, RefGraftPhase1In.expOrd_length]; exact R.sL 0)
  have h24 := list_pair_le_block (pScr + 24 * R.d.bufLen) R.out3b.hpar_len
    (refGraftRun_drop_len R 24 hcL)
  have h25 := list_pair_le_block (pScr + 25 * R.d.bufLen) R.out3b.hleft_len
    (refGraftRun_drop_len R 25 hcL)
  have h26 := list_pair_le_block (pScr + 26 * R.d.bufLen) R.out3b.hright_len
    (refGraftRun_drop_len R 26 hcL)
  have h27 := list_pair_le_block (pScr + 27 * R.d.bufLen) R.out3b.hbl_len
    (refGraftRun_drop_len R 27 hcL)
  have h28 := list_pair_le_block (pScr + 28 * R.d.bufLen) R.out3b.hbag_len
    (refGraftRun_drop_len R 28 hcBL)
  simp only [mul_assoc]
  refine Assn.mul_le_mul_of_le h0 ?_
  have hrest :
      Assn.list (pScr + 24 * R.d.bufLen) R.out3b.locPar *
      (Assn.list (pScr + 24 * R.d.bufLen + R.d.localCap) ((R.s 24).drop R.d.localCap) *
      (Assn.list (pScr + 25 * R.d.bufLen) R.out3b.locLeft *
      (Assn.list (pScr + 25 * R.d.bufLen + R.d.localCap) ((R.s 25).drop R.d.localCap) *
      (Assn.list (pScr + 26 * R.d.bufLen) R.out3b.locRight *
      (Assn.list (pScr + 26 * R.d.bufLen + R.d.localCap) ((R.s 26).drop R.d.localCap) *
      (Assn.list (pScr + 27 * R.d.bufLen) R.out3b.locBL *
      (Assn.list (pScr + 27 * R.d.bufLen + R.d.localCap) ((R.s 27).drop R.d.localCap) *
      (Assn.list (pScr + 28 * R.d.bufLen) R.out3b.locBag *
      (Assn.list (pScr + 28 * R.d.bufLen + R.d.localCap * dynBagCap R.d.k)
        ((R.s 28).drop (R.d.localCap * dynBagCap R.d.k)) *
      (Assn.block (pScr + 29 * R.d.bufLen) (17 * R.d.bufLen) *
      (Assn.block (pScr + 46 * R.d.bufLen) R.d.bufLen *
      (Assn.block (pScr + 47 * R.d.bufLen) R.d.bufLen *
      (Assn.block (pScr + 48 * R.d.bufLen) R.d.bufLen *
      (Assn.block (pScr + 49 * R.d.bufLen) R.d.bufLen *
       Assn.block (pScr + 50 * R.d.bufLen) R.d.bufLen)))))))))))))) ≤
      Assn.block (pScr + 24 * R.d.bufLen) R.d.bufLen *
      (Assn.block (pScr + 25 * R.d.bufLen) R.d.bufLen *
      (Assn.block (pScr + 26 * R.d.bufLen) R.d.bufLen *
      (Assn.block (pScr + 27 * R.d.bufLen) R.d.bufLen *
      (Assn.block (pScr + 28 * R.d.bufLen) R.d.bufLen *
      (Assn.block (pScr + 29 * R.d.bufLen) (17 * R.d.bufLen) *
      (Assn.block (pScr + 46 * R.d.bufLen) R.d.bufLen *
      (Assn.block (pScr + 47 * R.d.bufLen) R.d.bufLen *
      (Assn.block (pScr + 48 * R.d.bufLen) R.d.bufLen *
      (Assn.block (pScr + 49 * R.d.bufLen) R.d.bufLen *
       Assn.block (pScr + 50 * R.d.bufLen) R.d.bufLen))))))))) := by
    rw [← mul_assoc (Assn.list (pScr + 24 * R.d.bufLen) _)]
    refine Assn.mul_le_mul_of_le h24 ?_
    rw [← mul_assoc (Assn.list (pScr + 25 * R.d.bufLen) _)]
    refine Assn.mul_le_mul_of_le h25 ?_
    rw [← mul_assoc (Assn.list (pScr + 26 * R.d.bufLen) _)]
    refine Assn.mul_le_mul_of_le h26 ?_
    rw [← mul_assoc (Assn.list (pScr + 27 * R.d.bufLen) _)]
    refine Assn.mul_le_mul_of_le h27 ?_
    rw [← mul_assoc (Assn.list (pScr + 28 * R.d.bufLen) _)]
    exact Assn.mul_le_mul_of_le h28 le_rfl
  refine le_trans (Assn.mul_le_mul_of_le le_rfl hrest) ?_
  iterate 5 rw [← mul_assoc (Assn.block (pScr + 16 * R.d.bufLen) _), block_adj rfl rfl]
  rw [← mul_assoc (Assn.block (pScr + 16 * R.d.bufLen) _), block_adj_mul rfl rfl]
  iterate 4 rw [← mul_assoc (Assn.block (pScr + 16 * R.d.bufLen) _), block_adj rfl rfl]
  rw [block_adj rfl rfl]

private lemma collapse_s4b_all {ws : ℕ} (R : RefGraftRun ws) (pScr : ℕ) :
    Assn.block pScr R.d.bufLen *
    Assn.list (pScr + R.d.bufLen) R.p1.vOf *
    Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
    Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
    Assn.block (pScr + 4 * R.d.bufLen) (7 * R.d.bufLen) *
    Assn.block (pScr + 11 * R.d.bufLen) (4 * R.d.bufLen) *
    Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
    Assn.list (pScr + 15 * R.d.bufLen + 3) ((R.s 15).drop 3) *
    Assn.block (pScr + 16 * R.d.bufLen) (35 * R.d.bufLen) *
    Assn.block (pScr + 51 * R.d.bufLen) R.d.bufLen *
    Assn.list (pScr + 52 * R.d.bufLen) (R.s 52) ≤
      Assn.block pScr (53 * R.d.bufLen) := by
  have h3L : 3 ≤ R.d.bufLen := by have := R.bufLen_eq; wr_omega
  have h1 : Assn.list (pScr + R.d.bufLen) R.p1.vOf ≤ Assn.block (pScr + R.d.bufLen) R.d.bufLen :=
    Assn.list_le_block (by rw [R.p1_eq.2.2.2.1, R.ids_facts.2.2.1]; exact R.sL 1)
  have h2 : Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU ≤
      Assn.block (pScr + 2 * R.d.bufLen) R.d.bufLen :=
    Assn.list_le_block (by rw [R.p1_eq.2.2.2.2.2.1, R.edges_facts.2.1]; exact R.sL 2)
  have h3 : Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV ≤
      Assn.block (pScr + 3 * R.d.bufLen) R.d.bufLen :=
    Assn.list_le_block (by rw [R.p1_eq.2.2.2.2.2.2.1, R.edges_facts.2.2.1]; exact R.sL 3)
  have h15 := list_pair_le_block (pScr + 15 * R.d.bufLen)
    (a := [R.d.nTot, R.p1.numV, R.p1.nEdges]) (k := 3) (N := R.d.bufLen) rfl
    (refGraftRun_drop_len R 15 h3L)
  have h52 : Assn.list (pScr + 52 * R.d.bufLen) (R.s 52) ≤
      Assn.block (pScr + 52 * R.d.bufLen) R.d.bufLen := Assn.list_le_block (R.sL 52)
  have h01 : Assn.block pScr R.d.bufLen * Assn.block (pScr + R.d.bufLen) R.d.bufLen =
      Assn.block (pScr + 0 * R.d.bufLen) (2 * R.d.bufLen) := by
    rw [Nat.zero_mul, Nat.add_zero, show 2 * R.d.bufLen = R.d.bufLen + R.d.bufLen by ring]
    exact (Assn.block_add _ _ _).symm
  have h15tail :
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      (Assn.list (pScr + 15 * R.d.bufLen + 3) ((R.s 15).drop 3) *
      (Assn.block (pScr + 16 * R.d.bufLen) (35 * R.d.bufLen) *
      (Assn.block (pScr + 51 * R.d.bufLen) R.d.bufLen *
       Assn.list (pScr + 52 * R.d.bufLen) (R.s 52)))) ≤
      Assn.block (pScr + 15 * R.d.bufLen) R.d.bufLen *
      (Assn.block (pScr + 16 * R.d.bufLen) (35 * R.d.bufLen) *
      (Assn.block (pScr + 51 * R.d.bufLen) R.d.bufLen *
       Assn.block (pScr + 52 * R.d.bufLen) R.d.bufLen)) := by
    rw [← mul_assoc (Assn.list (pScr + 15 * R.d.bufLen) _)]
    exact Assn.mul_le_mul_of_le h15 (Assn.mul_le_mul_of_le le_rfl
      (Assn.mul_le_mul_of_le le_rfl h52))
  simp only [mul_assoc]
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le h1 (Assn.mul_le_mul_of_le h2
    (Assn.mul_le_mul_of_le h3 (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
      h15tail)))))) ?_
  rw [← mul_assoc (Assn.block pScr _), h01]
  iterate 2 rw [← mul_assoc (Assn.block (pScr + 0 * R.d.bufLen) _), block_adj rfl rfl]
  rw [← mul_assoc (Assn.block (pScr + 0 * R.d.bufLen) _), block_adj_mul rfl rfl,
      ← mul_assoc (Assn.block (pScr + 0 * R.d.bufLen) _), block_adj_mul rfl rfl,
      ← mul_assoc (Assn.block (pScr + 0 * R.d.bufLen) _), block_adj rfl rfl,
      ← mul_assoc (Assn.block (pScr + 0 * R.d.bufLen) _), block_adj_mul rfl rfl,
      ← mul_assoc (Assn.block (pScr + 0 * R.d.bufLen) _), block_adj rfl rfl,
      block_adj rfl rfl, Nat.zero_mul, Nat.add_zero]

/-- Helper to unpack `refGraftWorkAssn` and `xLeft` into Stage 1's arrays plus opaque bundles for
`D_X` and later stages' scratch segments. -/
private lemma refGraft_open_work {ws : ℕ} (R : RefGraftRun ws)
    (pBlk pOrderOut pScr : ℕ) (ord0 : List ℕ) :
    Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft *
    refGraftWorkAssn R pBlk pOrderOut pScr ord0 =
      refGraftXAssn R *
      Assn.list pBlk R.d.blkL *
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
      Assn.list R.d.pMapV (List.replicate R.d.n 0) *
      Assn.list pOrderOut ord0 *
      refGraftScrBufs pScr R.d.bufLen R.s 53 := by
  have hpush : ∀ X A B : Assn, X * (A * B) = X * A * B := fun _ _ _ => (mul_assoc _ _ _).symm
  have h6 : ∀ X B P R BL BG : Assn, X * (B * P * R * BL * BG) = P * X * R * BL * BG * B :=
    fun _ _ _ _ _ _ => by ac_rfl
  rw [refGraftWorkAssn_def, refGraftXAssn_def]
  iterate 16 rw [hpush (Assn.list (R.d.hpX + refExpandCap R.d.ms (dynEllAut R.d.k)) R.d.xLeft)]
  rw [h6]

private lemma se_focus1 {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a : Assn} {bs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ F : Assn, (F = bs.prod ∧ True) → SE w p names l c [a, F] s Q) :
    SE w p names l c (a :: bs) s Q := by
  have := h bs.prod ⟨rfl, trivial⟩
  simpa only [SE, List.prod_cons, List.prod_nil, mul_one] using this

private lemma se_unfocus1 {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a F : Assn} {bs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hF : F = bs.prod ∧ True) (h : SE w p names l c (a :: bs) s Q) :
    SE w p names l c [a, F] s Q := by
  simpa only [SE, List.prod_cons, List.prod_nil, mul_one, hF.1] using h

private lemma top_rot6 {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a b c0 d e f : Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l c [b, c0, d, e, f, a] s Q) :
    SE w p names l c [a, b, c0, d, e, f] s Q := by
  have heq : ([a, b, c0, d, e, f] : List Assn).prod = ([b, c0, d, e, f, a] : List Assn).prod := by
    simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  simpa only [SE, heq] using h


set_option maxHeartbeats 600000 in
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
  apply se_hide_Q; intro Qpost hQpost
  -- the loads of the configuration and of the two headers, each on a 2-atom heap
  apply se_focus1; intro Fcfg hFcfg
  iterate 4 sep_step
  apply se_unfocus1 hFcfg; clear hFcfg
  apply top_rot6
  apply se_focus1; intro Fdx hFdx
  iterate 8 sep_step
  apply se_unfocus1 hFdx; clear hFdx
  apply top_rot6
  apply se_focus1; intro Fact hFact
  iterate 16 sep_step
  apply se_unfocus1 hFact; clear hFact
  apply top_rot6
  apply se_focus1; intro Fxl hFxl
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
  -- the sizes of the buffers and of the local arrays (on a 1-atom heap)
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
  apply se_hide_Hs; intro Hpre hHpre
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
  apply se_unhide_Hs hHpre; clear hHpre
  apply se_unfocus1 hFxl; clear hFxl
  -- open working arrays & Stage 1 scratch buffers (0..15); keep 16..50 bundled
  sep_apply refGraft_open_work R pBlk pOrderOut pScr ord0
  sep_apply refGraftScrBufs_split_stages pScr R.d.bufLen R.s
  -- Stage 1
  sep_step from R
  obtain rfl : numComps = R.p1.numComps := hnumComps
  sep_apply collapse_s1_dead R pScr
  sep_apply refGraftScrSeg_16_17 pScr R.d.bufLen R.s
  -- Stage 2
  sep_step from R
  obtain rfl : nCN = R.cn.nCN := hnCN
  sep_apply collapse_s2_dead pScr R.d.bufLen
  sep_apply refGraftXAssn_def R
  sep_apply refGraftScrSeg_33_13 pScr R.d.bufLen R.s
  -- Stage 3
  sep_step from R
  sep_apply (refGraftXAssn_def R).symm
  sep_apply collapse_s3_dead pScr R.d.bufLen
  sep_apply refGraftScrSeg_46_5 pScr R.d.bufLen R.s
  -- Stage 4a
  sep_step from R
  sep_apply collapse_s4a_dead R pScr
  -- Stage 4b
  sep_step from (R, ord0)
  sep_apply collapse_s4b_all R pScr
  rw [hQpost.1]; clear hQpost
  sep_step

end Raw

end MinorDecomp.Dyn
