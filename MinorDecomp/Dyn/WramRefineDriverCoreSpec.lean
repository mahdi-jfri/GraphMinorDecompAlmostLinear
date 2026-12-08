module

public import MinorDecomp.Dyn.WramRefineDriverTopPre
import MinorDecomp.Wram.FastArithHook

/-!
# `refRefineCore`: the stages of the refinement step

`refRefine` loads the header of the dynamic structure, lays out its scratch
(`WramRefineDriverTopMath`) and calls `refRefineCore`, which runs the stages:

1. `refDepthStage`: the depths of the nodes of `W ∪ App(W)` in the array `dep`.
2. `refRefineFront`: the closure `X` of `W`, the torso of `X` with its shallow decomposition
   `D_s`, and the profile rows of `W`.
3. `refRefineMid`: the expansion `D_X` of `D_s`, and the search for the explored nodes and the
   blockages.
4. `refRefineBack`: the graft, the two rebuilds, and the clearing of the marks of `X`.

The work is cut in two. This file states what `refRefineCore` gets and gives
(`refRefineCoreSpec`): the input of `refRefine` with the scratch already cut into its arrays
(`refCoreHeapPre`), and at the end the arrays of the new decomposition with the scratch as the
blocks of the three parts of the fixed zone and of the variable zone (`refCoreHeapPost`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD MinorDecomp MinorDecomp.Mso

section RefCoreSpec

/-- The stages of the refinement step. The registers are the fields of the header that the
stages read and the addresses of the layout of the scratch, as `refRefine` computes them; the
addresses `pRes`, `pCfg`, `pScrM`, `pExp` and `pCompBuf` are written as sums. -/
wram_def refRefineCore (depthP frontP midP backP : ℕ)
    (b, pW, kW, pScr, k, ell, cCl, cap, root, scl, swit, pPar, pLeft, pRight, pBagLen, pBag,
     pEdges, pDep, pHeight, pSize, pCmp, pClState, pWitState, pClCtx, pWitCtx, mM, pInX, pInBlk,
     pMapV, pIsApp, pLens, pSelIdx, pLamIdx, pVToX, pCBag, pCfgZ, pOrder, pOutHdr, pStack, pResM,
     pXToV, pProf, pXHdr, pBlk, pCfgG, pOrderOut, pScrG, pTabs) {
  _d := depthP(pW, kW, pLeft, pRight, pDep, cap, root)
  hp := frontP(k, cCl, ell, cap, scl, pPar, pLeft, pRight, pBagLen, pBag, pEdges, pDep,
    pClState, root, pW, kW, pScr, pOrder, pIsApp, pCfgZ, pTabs, pLens, pSelIdx, pLamIdx, pInX,
    pXToV, pVToX, pCfgZ + 22, mM, pOutHdr, pCBag, pProf)
  nApp := mem[pCfgZ + 22]
  nX := mem[pCfgZ + 22 + 1]
  nExp := midP(pOutHdr, ell, pXToV, hp, pXHdr, cCl, ell, cap, scl, pPar, pLeft, pRight,
    pBagLen, pBag, pEdges, pClState, pInX, pProf, pOrder, nApp, pOutHdr + 9, pStack,
    pXHdr + 9, pBlk, pResM, pResM + 3)
  nBlk := mem[pResM + 2]
  _b := backP(b, pCfgG, pInX, pScr, pInBlk, pProf, pMapV, pCfgG + 6, pW, kW, pXHdr + 9, nExp,
    pBlk, nBlk, pXHdr, pOrderOut, pScrG, pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight,
    pSize, pCmp, pClState, pWitState, cap, ell, scl, swit, pClCtx, pWitCtx, hp, pXToV, nX)
  return 0
}

/-- The addresses of the layout of the scratch, from the start `pScr`, for the capacity `cap`,
the number `n` of vertices and the bag bound `bB`, as `refRefine` computes them. The zero prefix
(`pScr`, `pInX`, `pInBlk`, `pMapV`), then the first part of the fixed zone at `pIsApp`, the
second at `pOrder`, the third at `pXToV`, and the variable zone at `pTabs`. -/
structure RefLayoutEq (pScr cap n bB pInX pInBlk pMapV pIsApp pLens pSelIdx pLamIdx pVToX pCBag
    pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr pBlk pCfgG pOrderOut pScrG pTabs : ℕ) :
    Prop where
  inX : pInX = pScr + cap
  inBlk : pInBlk = pInX + n
  mapV : pMapV = pInBlk + cap
  isApp : pIsApp = pMapV + n
  lens : pLens = pIsApp + cap
  selIdx : pSelIdx = pLens + cap
  lamIdx : pLamIdx = pSelIdx + cap
  vToX : pVToX = pLamIdx + cap
  cBag : pCBag = pVToX + n
  cfgZ : pCfgZ = pCBag + cap * bB
  order : pOrder = pCfgZ + 22 + 2
  outHdr : pOutHdr = pOrder + 3 * cap
  stack : pStack = pOutHdr + 9 + 16
  resM : pResM = pStack + cap
  xToV : pXToV = pResM + 3 + 2 * bB
  prof : pProf = pXToV + n
  xHdr : pXHdr = pProf + cap * (bB * bB)
  blk : pBlk = pXHdr + 9 + cap
  cfgG : pCfgG = pBlk + cap
  orderOut : pOrderOut = pCfgG + 6 + cap
  scrG : pScrG = pOrderOut + cap
  tabs : pTabs = pScrG + 256 * ((cap + 1) * (bB * bB + 1))

/-- The memory that `refRefineCore` gets: the header and the arrays of the dynamic structure
(as `refCoreHeap_split` cuts them), the list `W`, the four zero arrays of the prefix, the arrays
of the three parts of the fixed zone, and the variable zone in two blocks (the zone of the front,
`refFrontVWords`, and the rest). The order gets `3 kW` words of the `3 cap` of its block, for the
length `kW` of `W`. -/
def refCoreHeapPre {numColors : ℕ} (M k : ℕ) (s : ColoredGraph numColors)
    (φ : MSO2Formula numColors) (h : DynHdr) (a : DynTDArrays) (b pW pScr : ℕ) (Wn : List ℕ)
    (kW pInX pInBlk pMapV pIsApp pLens pSelIdx pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM
      pXToV pProf pXHdr pBlk pCfgG pOrderOut pScrG pTabs : ℕ) : Assn :=
  Assn.list b h.toList * Assn.list h.pPar a.par * Assn.list h.pLeft a.left *
    Assn.list h.pRight a.right * Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag *
    Assn.list h.pEdges a.edges * Assn.list h.pDep a.dep * Assn.list h.pClState a.clState *
    refCoreIdle h a s φ *
    Assn.list h.pWitAcc (acceptTableList (witnessDTA (dynEllAut h.k) numColors φ)) *
    Assn.list pW Wn *
    Assn.list pScr (List.replicate h.cap 0) * Assn.list pInX (List.replicate s.n 0) *
    Assn.list pInBlk (List.replicate h.cap 0) * Assn.list pMapV (List.replicate s.n 0) *
    Assn.block pIsApp h.cap * Assn.block pLens h.cap * Assn.block pSelIdx h.cap *
    Assn.block pLamIdx h.cap * Assn.block pVToX s.n * Assn.block pCBag (h.cap * (dynEllAut k + 1)) *
    Assn.block pCfgZ 22 * Assn.block (pCfgZ + 22) 2 *
    Assn.block pOrder (3 * kW) * Assn.block (pOrder + 3 * kW) (3 * h.cap - 3 * kW) *
    Assn.block pOutHdr 9 * Assn.block (pOutHdr + 9) 16 * Assn.block pStack h.cap *
    Assn.block pResM 3 * Assn.block (pResM + 3) (2 * (dynEllAut k + 1)) *
    Assn.block pXToV s.n * Assn.block pProf (h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1))) *
    Assn.block pXHdr 9 * Assn.block (pXHdr + 9) h.cap * Assn.block pBlk h.cap *
    Assn.block pCfgG 6 * Assn.block (pCfgG + 6) h.cap * Assn.block pOrderOut h.cap *
    Assn.block pScrG (refBackGraftScr h.cap k) *
    Assn.block pTabs (refFrontVWords M k h s.n) *
    Assn.block (pTabs + refFrontVWords M k h s.n)
      (refRefineScrWords M k s.n - refFixedWords h.cap s.n (dynEllAut k + 1) -
        refFrontVWords M k h s.n)

/-- The memory that `refRefineCore` gives back: the header `h'` and the arrays `a'` of the new
decomposition at the pointers of the old header `h`, the list `W`, the four zero arrays, and the
three parts of the fixed zone and the variable zone as blocks. -/
def refCoreHeapPost {numColors : ℕ} (M k : ℕ) (s : ColoredGraph numColors)
    (φ : MSO2Formula numColors) (h h' : DynHdr) (a' : DynTDArrays) (b pW pScr : ℕ) (Wn : List ℕ)
    (pInX pInBlk pMapV pIsApp pOrder pXToV pTabs : ℕ) : Assn :=
  Assn.list b h'.toList * refCoreArrays h a' s φ *
    Assn.list h.pWitAcc (acceptTableList (witnessDTA (dynEllAut h.k) numColors φ)) *
    Assn.list pW Wn *
    Assn.list pScr (List.replicate h.cap 0) * Assn.list pInX (List.replicate s.n 0) *
    Assn.list pInBlk (List.replicate h.cap 0) * Assn.list pMapV (List.replicate s.n 0) *
    Assn.block pIsApp (refZone1 h.cap s.n (dynEllAut k + 1)) *
    Assn.block pOrder (refZone2 h.cap (dynEllAut k + 1)) *
    Assn.block pXToV (refZone3 h.cap s.n (dynEllAut k + 1)) *
    Assn.block pTabs (refRefineScrWords M k s.n - refFixedWords h.cap s.n (dynEllAut k + 1))

/-- The memory of the pre of `refRefineSpec` is the memory `refCoreHeapPre` of the layout. -/
lemma refCoreHeapPre_eq {numColors : ℕ} {M k : ℕ} {s : ColoredGraph numColors}
    {φ : MSO2Formula numColors} {h : DynHdr} {a : DynTDArrays} {b pW pScr kW : ℕ} {Wn : List ℕ}
    {pInX pInBlk pMapV pIsApp pLens pSelIdx pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM
      pXToV pProf pXHdr pBlk pCfgG pOrderOut pScrG pTabs : ℕ}
    (hL : RefLayoutEq pScr h.cap s.n (dynEllAut k + 1) pInX pInBlk pMapV pIsApp pLens pSelIdx
      pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr pBlk pCfgG
      pOrderOut pScrG pTabs)
    (hn : h.n = s.n) (hkW : kW ≤ h.cap)
    (hFS : refFixedWords h.cap s.n (dynEllAut k + 1) ≤ refRefineScrWords M k s.n)
    (hVW : refFrontVWords M k h s.n ≤
      refRefineScrWords M k s.n - refFixedWords h.cap s.n (dynEllAut k + 1)) :
    DynTDCoreHeap b h a s φ * Assn.list pW Wn *
        Assn.list pScr (List.replicate (dynScrZeroWords h) 0) *
        Assn.block (pScr + dynScrZeroWords h) (refRefineScrWords M k s.n) =
      refCoreHeapPre M k s φ h a b pW pScr Wn kW pInX pInBlk pMapV pIsApp pLens pSelIdx pLamIdx
        pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr pBlk pCfgG pOrderOut
        pScrG pTabs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22⟩ := hL
  have hq : pScr + dynScrZeroWords h = pIsApp := by unfold dynScrZeroWords; wr_omega
  have hz1 : pOrder = pIsApp + refZone1 h.cap s.n (dynEllAut k + 1) := by
    unfold refZone1; generalize dynEllAut k + 1 = B at *; wr_omega
  have hz2 : pXToV = pOrder + refZone2 h.cap (dynEllAut k + 1) := by
    unfold refZone2; generalize dynEllAut k + 1 = B at *; wr_omega
  have hT : pTabs = pIsApp + refFixedWords h.cap s.n (dynEllAut k + 1) := by
    unfold refFixedWords refZone1 refZone2 refZone3
    rw [Nat.mul_assoc 256]
    subst h22 h21 h20 h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5
    wr_omega
  have hZ : dynScrZeroWords h = 2 * (s.n + h.cap) := by unfold dynScrZeroWords; rw [hn]
  rw [refCoreHeap_split b h a, hZ, refZero_split h1 h2 h3, ← hZ, hq,
    refScr_split (q := pIsApp) (S := refRefineScrWords M k s.n) hT hFS,
    refFixed_split hz1 hz2, refZone1_split h5 h6 h7 h8 h9 h10 rfl,
    refZone2_split (bB := dynEllAut k + 1) h12 rfl h13 h14 rfl,
    refZone3_split h16 h17 rfl h18 h19 rfl h20 h21,
    refBlock_split (q := pOrder) (a := 3 * kW) (S := 3 * h.cap) (by wr_omega),
    refBlock_split (q := pTabs) hVW]
  unfold refCoreHeapPre refBackGraftScr dynBagCap
  simp only [mul_assoc]

/-- The memory `refCoreHeapPost` is the memory of the post of `refRefineSpec`, for a new header
`h'` with the fixed fields of `h`. -/
lemma refCoreHeapPost_eq {numColors : ℕ} {M k : ℕ} {s : ColoredGraph numColors}
    {φ : MSO2Formula numColors} {h h' : DynHdr} {a' : DynTDArrays} {b pW pScr : ℕ} {Wn : List ℕ}
    {pInX pInBlk pMapV pIsApp pLens pSelIdx pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM
      pXToV pProf pXHdr pBlk pCfgG pOrderOut pScrG pTabs : ℕ}
    (hL : RefLayoutEq pScr h.cap s.n (dynEllAut k + 1) pInX pInBlk pMapV pIsApp pLens pSelIdx
      pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr pBlk pCfgG
      pOrderOut pScrG pTabs)
    (hfix : h'.FixedEq h) (hn : h.n = s.n)
    (hFS : refFixedWords h.cap s.n (dynEllAut k + 1) ≤ refRefineScrWords M k s.n) :
    refCoreHeapPost M k s φ h h' a' b pW pScr Wn pInX pInBlk pMapV pIsApp pOrder pXToV pTabs =
      DynTDCoreHeap b h' a' s φ * Assn.list pW Wn *
        Assn.list pScr (List.replicate (dynScrZeroWords h) 0) *
        Assn.block (pScr + dynScrZeroWords h) (refRefineScrWords M k s.n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22⟩ := hL
  have hq : pScr + dynScrZeroWords h = pIsApp := by unfold dynScrZeroWords; wr_omega
  have hz1 : pOrder = pIsApp + refZone1 h.cap s.n (dynEllAut k + 1) := by
    unfold refZone1; generalize dynEllAut k + 1 = B at *; wr_omega
  have hz2 : pXToV = pOrder + refZone2 h.cap (dynEllAut k + 1) := by
    unfold refZone2; generalize dynEllAut k + 1 = B at *; wr_omega
  have hT : pTabs = pIsApp + refFixedWords h.cap s.n (dynEllAut k + 1) := by
    unfold refFixedWords refZone1 refZone2 refZone3
    rw [Nat.mul_assoc 256]
    subst h22 h21 h20 h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5
    wr_omega
  have hZ : dynScrZeroWords h = 2 * (s.n + h.cap) := by unfold dynScrZeroWords; rw [hn]
  rw [← refCoreHeap_fixed hfix b a', hZ, refZero_split h1 h2 h3, ← hZ, hq,
    refScr_split (q := pIsApp) (S := refRefineScrWords M k s.n) hT hFS, refFixed_split hz1 hz2]
  unfold refCoreHeapPost
  ac_rfl

/-- **Specification of `refRefineCore`**, with the constant `K` of the cost of `refRefine`.

* Pre: the facts of the pre of `refRefineSpec`, the addresses of the layout (`RefLayoutEq`),
  and the memory `refCoreHeapPre`.
* Post: the facts of the post of `refRefineSpec`, the memory `refCoreHeapPost`, and
  `K * (d.unit * Φ(D'))` credits.
* Credits: `refRefine` gives `K * d.credits` credits less the cost of its loads and of the
  layout, which is at most `400`. -/
noncomputable def refRefineCoreSpec (ws : ℕ) (C : ℕ → ℕ) (C' K : ℕ) : Spec RefRefineIn where
  pre := fun d args =>
    ⨆ (b : ℕ) (pW : ℕ) (pScr : ℕ) (a : DynTDArrays) (nid : Fin d.m → ℕ) (pInX : ℕ) (pInBlk : ℕ)
      (pMapV : ℕ) (pIsApp : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pLamIdx : ℕ) (pVToX : ℕ) (pCBag : ℕ)
      (pCfgZ : ℕ) (pOrder : ℕ) (pOutHdr : ℕ) (pStack : ℕ) (pResM : ℕ) (pXToV : ℕ) (pProf : ℕ)
      (pXHdr : ℕ) (pBlk : ℕ) (pCfgG : ℕ) (pOrderOut : ℕ) (pScrG : ℕ) (pTabs : ℕ),
      ⌜args = [b, pW, d.W.length, pScr, d.hdr.k, d.hdr.ell_aut, d.hdr.cCl, d.hdr.cap,
          d.hdr.root, d.hdr.Scl, d.hdr.Swit, d.hdr.pPar, d.hdr.pLeft, d.hdr.pRight,
          d.hdr.pBagLen, d.hdr.pBag, d.hdr.pEdges, d.hdr.pDep, d.hdr.pHeight, d.hdr.pSize,
          d.hdr.pCmp, d.hdr.pClState, d.hdr.pWitState, d.hdr.pClCtx, d.hdr.pWitCtx, d.hdr.M,
          pInX, pInBlk, pMapV, pIsApp, pLens, pSelIdx, pLamIdx, pVToX, pCBag, pCfgZ, pOrder,
          pOutHdr, pStack, pResM, pXToV, pProf, pXHdr, pBlk, pCfgG, pOrderOut, pScrG, pTabs] ∧
        RefDynValid d.M d.k d.φ d.hdr a d.s d.D nid d.W.toFinset ∧
        RefPrefixOk d.D d.W ∧
        d.m < leanShrinkThreshLin d.M d.k d.s.n ∧
        TreewidthAtMost d.s.adj (Finset.range d.s.n) d.k ∧
        C (2 * d.k + 3) + C' * (2 * d.k + 2) ≤ d.M ∧
        pScr + dynScrZeroWords d.hdr + refRefineWordBound d.M d.k d.s.n < 2 ^ ws ∧
        RefLayoutEq pScr d.hdr.cap d.s.n (dynEllAut d.k + 1) pInX pInBlk pMapV pIsApp pLens
          pSelIdx pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr pBlk
          pCfgG pOrderOut pScrG pTabs⌝ *
      refCoreHeapPre d.M d.k d.s d.φ d.hdr a b pW pScr (d.W.map nid) d.W.length pInX pInBlk pMapV
        pIsApp pLens pSelIdx pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr
        pBlk pCfgG pOrderOut pScrG pTabs
  post := fun d args r =>
    ⨆ (b : ℕ) (pW : ℕ) (pScr : ℕ) (nid : Fin d.m → ℕ) (pInX : ℕ) (pInBlk : ℕ)
      (pMapV : ℕ) (pIsApp : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pLamIdx : ℕ) (pVToX : ℕ) (pCBag : ℕ)
      (pCfgZ : ℕ) (pOrder : ℕ) (pOutHdr : ℕ) (pStack : ℕ) (pResM : ℕ) (pXToV : ℕ) (pProf : ℕ)
      (pXHdr : ℕ) (pBlk : ℕ) (pCfgG : ℕ) (pOrderOut : ℕ) (pScrG : ℕ) (pTabs : ℕ)
      (h' : DynHdr) (a' : DynTDArrays) (m' : ℕ) (D' : AnnotatedTD (Fin m')) (nid' : Fin m' → ℕ),
      ⌜args = [b, pW, d.W.length, pScr, d.hdr.k, d.hdr.ell_aut, d.hdr.cCl, d.hdr.cap,
          d.hdr.root, d.hdr.Scl, d.hdr.Swit, d.hdr.pPar, d.hdr.pLeft, d.hdr.pRight,
          d.hdr.pBagLen, d.hdr.pBag, d.hdr.pEdges, d.hdr.pDep, d.hdr.pHeight, d.hdr.pSize,
          d.hdr.pCmp, d.hdr.pClState, d.hdr.pWitState, d.hdr.pClCtx, d.hdr.pWitCtx, d.hdr.M,
          pInX, pInBlk, pMapV, pIsApp, pLens, pSelIdx, pLamIdx, pVToX, pCBag, pCfgZ, pOrder,
          pOutHdr, pStack, pResM, pXToV, pProf, pXHdr, pBlk, pCfgG, pOrderOut, pScrG, pTabs] ∧
        r = 0 ∧ h'.FixedEq d.hdr ∧
        DynTDCoreValid d.M d.k d.φ h' a' d.s D' nid' ∧
        ∃ hD : d.D.toRootedTD.IsRootedTD d.s.adj (Finset.range d.s.n),
          RefPotentialDrop d.M d.k d.D.toRootedTD hD d.W.toFinset D'.toRootedTD⌝ *
      refCoreHeapPost d.M d.k d.s d.φ d.hdr h' a' b pW pScr (d.W.map nid) pInX pInBlk pMapV
        pIsApp pOrder pXToV pTabs *
      $ ((K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ)

end RefCoreSpec

end MinorDecomp.Dyn
