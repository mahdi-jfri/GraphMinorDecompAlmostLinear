module

public import MinorDecomp.Dyn.WramRefineDriverCoreSpec

import WordRAM.Sep.Tactic

/-!
# `refRefine`: the refinement step of the dynamic structure

`refRefine` reads the fields of the header that the stages use, lays out its scratch
(`WramRefineDriverTopMath`, the addresses `RefLayoutEq`), and calls `refRefineCore`
(`WramRefineDriverCoreSpec`), which runs the stages. `refRefine_meets` reduces
`refRefineSpec` to `refRefineCoreSpec`: the memory of the pre is cut into the arrays of the
layout (`refCoreHeapPre_eq`) and put back together after the call (`refCoreHeapPost_eq`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD MinorDecomp MinorDecomp.Mso

section RefTop

/-- The refinement step. The registers `n`, `k`, … are the fields of the header at `b`; the
pointers lay out the zero prefix and the fixed zone of the scratch at `pScr`, and the variable
zone starts at `pTabs`. The scratch of the graft, `256 (cap + 1) (bB² + 1)` words, is computed in
three products. -/
wram_def refRefine (coreP : ℕ) (b, pW, kW, pScr) {
  n := mem[b]
  k := mem[b + 1]
  ell := mem[b + 3]
  bB := mem[b + 4]
  cCl := mem[b + 5]
  cap := mem[b + 6]
  root := mem[b + 8]
  scl := mem[b + 12]
  swit := mem[b + 13]
  pPar := mem[b + 15]
  pLeft := mem[b + 16]
  pRight := mem[b + 17]
  pBagLen := mem[b + 18]
  pBag := mem[b + 19]
  pEdges := mem[b + 20]
  pDep := mem[b + 21]
  pHeight := mem[b + 22]
  pSize := mem[b + 23]
  pCmp := mem[b + 24]
  pClState := mem[b + 26]
  pWitState := mem[b + 27]
  pClCtx := mem[b + 28]
  pWitCtx := mem[b + 29]
  mM := mem[b + 35]
  pInX := pScr + cap
  pInBlk := pInX + n
  pMapV := pInBlk + cap
  pIsApp := pMapV + n
  pLens := pIsApp + cap
  pSelIdx := pLens + cap
  pLamIdx := pSelIdx + cap
  pVToX := pLamIdx + cap
  pCBag := pVToX + n
  pCfgZ := pCBag + cap * bB
  pRes := pCfgZ + 22
  pOrder := pRes + 2
  pOutHdr := pOrder + 3 * cap
  pCfg := pOutHdr + 9
  pStack := pCfg + 16
  pResM := pStack + cap
  pScrM := pResM + 3
  pXToV := pScrM + 2 * bB
  pProf := pXToV + n
  pXHdr := pProf + cap * (bB * bB)
  pExp := pXHdr + 9
  pBlk := pExp + cap
  pCfgG := pBlk + cap
  pCompBuf := pCfgG + 6
  pOrderOut := pCompBuf + cap
  pScrG := pOrderOut + cap
  zA := cap + 1
  zB := bB * bB + 1
  zG := zA * zB
  zS := 256 * zG
  pTabs := pScrG + zS
  _r := coreP(b, pW, kW, pScr, k, ell, cCl, cap, root, scl, swit, pPar, pLeft, pRight, pBagLen,
    pBag, pEdges, pDep, pHeight, pSize, pCmp, pClState, pWitState, pClCtx, pWitCtx, mM, pInX,
    pInBlk, pMapV, pIsApp, pLens, pSelIdx, pLamIdx, pVToX, pCBag, pCfgZ, pOrder, pOutHdr, pStack,
    pResM, pXToV, pProf, pXHdr, pBlk, pCfgG, pOrderOut, pScrG, pTabs)
  return 0
}

/-- The work of each node is positive, so the credits are positive. -/
lemma RefRefineIn.one_le_credits (d : RefRefineIn) : 1 ≤ d.credits := by
  have hu : 1 ≤ d.unit := by
    unfold RefRefineIn.unit refRefineUnit refRefineSizeFactor refRefineNodeWork
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold RefRefineIn.credits refRefineWork
  exact le_trans hu (Nat.le_mul_of_pos_right _ (by wr_omega))

set_option maxHeartbeats 2000000 in
/-- `refRefine` meets `refRefineSpec` when `refRefineCore` meets `refRefineCoreSpec`: the loads
and the layout cost at most `400`, which the constant `K ≥ 400` pays. -/
theorem refRefine_meets_core {ws : ℕ} {prog : Program} {f coreP : ℕ} {C : ℕ → ℕ} {C' K : ℕ}
    (hf : prog.procs[f]? = some (refRefine coreP))
    (hcore : Meets ws prog coreP ((refRefineCoreSpec ws C C' K).withCost fun d _ =>
      K * d.credits - 400))
    (hK : 400 ≤ K) :
    Meets ws prog f ((refRefineSpec ws C C' K).withCost fun d _ => K * d.credits) := by
  sep_enter d with hv hW hm htw hM hws
  obtain ⟨hPn, hPk, -, hPell, hPB, hPcCl, hPcap, -, -, -, hPScl, hPSwit, -, hPM⟩ := hv.params
  have hR := hv.activeRep
  -- Facts that a search of the context should not unfold are kept inside a conjunction.
  have hP := And.intro hws (And.intro hm (And.intro hM trivial))
  clear hws hm hM
  sep_apply (refCoreHeap_split (s := d.s) (φ := d.φ) b d.hdr a)
  generalize hacc : acceptTableList (witnessDTA (dynEllAut d.hdr.k) d.numColors d.φ) = acc
  have hHL := DynHdr.toList_length d.hdr
  sep_step -- n
  sep_step -- k
  sep_step -- ell
  sep_step -- bB
  sep_step -- cCl
  sep_step -- cap
  sep_step -- root
  sep_step -- scl
  sep_step -- swit
  sep_step -- pPar
  sep_step -- pLeft
  sep_step -- pRight
  sep_step -- pBagLen
  sep_step -- pBag
  sep_step -- pEdges
  sep_step -- pDep
  sep_step -- pHeight
  sep_step -- pSize
  sep_step -- pCmp
  sep_step -- pClState
  sep_step -- pWitState
  sep_step -- pClCtx
  sep_step -- pWitCtx
  sep_step -- mM
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hn hk hell hbB hcCl
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hcap hroot hscl
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hswit hpPar hpLeft
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hpRight hpBagLen
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hpBag hpEdges hpDep
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hpHeight hpSize
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hpCmp hpClState
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hpWitState hpClCtx
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hpWitCtx hmM
  rw [hPn] at hn
  rw [hPB, show dynBagCap d.k = dynEllAut d.k + 1 from rfl] at hbB
  subst n; subst k; subst ell; subst bB; subst cCl; subst cap; subst root; subst scl; subst swit
  subst pPar; subst pLeft; subst pRight; subst pBagLen; subst pBag; subst pEdges; subst pDep
  subst pHeight; subst pSize; subst pCmp; subst pClState; subst pWitState; subst pClCtx
  subst pWitCtx; subst mM
  -- The sizes, and the sums of the layout.
  have hmcap : d.m ≤ d.hdr.cap := by
    have := Fintype.card_le_of_injective (fun v : Fin d.m => (⟨nid v, hR.nid_lt v⟩ : Fin d.hdr.cap))
      (fun x y hxy => hR.nid_inj (congrArg Fin.val hxy))
    simpa using this
  have hWcap : d.W.length ≤ d.hdr.cap := refWl_length_le hv hW.nodup
  have hNeed0 := refRefineNeed_le (h := d.hdr) (m := d.m) (kW := d.W.length) (ms := 0) hPcap hmcap
    hWcap (by wr_omega)
  have hFS : refFixedWords d.hdr.cap d.s.n (dynEllAut d.k + 1) ≤ refRefineScrWords d.M d.k d.s.n :=
    le_trans (by unfold refRefineNeed; wr_omega) hNeed0
  have hVW : refFrontVWords d.M d.k d.hdr d.s.n ≤ refRefineScrWords d.M d.k d.s.n -
      refFixedWords d.hdr.cap d.s.n (dynEllAut d.k + 1) := by
    clear * - hNeed0
    unfold refRefineNeed at hNeed0
    wr_omega
  clear hNeed0 hmcap
  obtain ⟨hLay, hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11, hF12, hF13, hF14, hF15,
    hF16, hF17⟩ := refLayout_fits (ws := ws) (pScr := pScr) hFS (by
      have hws := hP.1
      unfold dynScrZeroWords refRefineWordBound at hws; rw [hPn, ← hPcap] at hws; wr_omega)
  have hLayP := And.intro hLay trivial
  clear hLay
  have hw1 : pScr + d.hdr.cap < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hR
    wr_omega) hLayP.1
  sep_step -- pInX
  have hw2 : pInX + d.s.n < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX
    subst hpInX
    wr_omega) hLayP.1
  sep_step -- pInBlk
  have hw3 : pInBlk + d.hdr.cap < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk
    subst hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pMapV
  have hw4 : pMapV + d.s.n < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV
    subst hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pIsApp
  have hw5 : pIsApp + d.hdr.cap < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp
    subst hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pLens
  have hw6 : pLens + d.hdr.cap < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens
    subst hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pSelIdx
  have hw7 : pSelIdx + d.hdr.cap < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx
    subst hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pLamIdx
  have hw8 : pLamIdx + d.hdr.cap < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx
    subst hpLamIdx hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pVToX
  have hw9 : pVToX + d.s.n < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX
    subst hpVToX hpLamIdx hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pCBag
  have hw10 : pCBag + d.hdr.cap * (dynEllAut d.k + 1) < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag
    subst hpCBag hpVToX hpLamIdx hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pCfgZ
  have hw11 : pCfgZ + 22 < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ
    subst hpCfgZ hpCBag hpVToX hpLamIdx hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pRes
  have hw12 : pCfgZ + 22 + 2 < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ
    subst hpCfgZ hpCBag hpVToX hpLamIdx hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pOrder
  have hw13 : pOrder + 3 * d.hdr.cap < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
    subst hpOrder hpCfgZ hpCBag hpVToX hpLamIdx hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pOutHdr
  have hw14 : pOutHdr + 9 < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr
    subst hpOutHdr hpOrder hpCfgZ hpCBag hpVToX hpLamIdx hpSelIdx hpLens hpIsApp hpMapV hpInBlk
      hpInX
    wr_omega) hLayP.1
  sep_step -- pCfg
  have hw15 : pOutHdr + 9 + 16 < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr
    subst hpOutHdr hpOrder hpCfgZ hpCBag hpVToX hpLamIdx hpSelIdx hpLens hpIsApp hpMapV hpInBlk
      hpInX
    wr_omega) hLayP.1
  sep_step -- pStack
  have hw16 : pStack + d.hdr.cap < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr hpStack
    subst hpStack hpOutHdr hpOrder hpCfgZ hpCBag hpVToX hpLamIdx hpSelIdx hpLens hpIsApp hpMapV
      hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pResM
  have hw17 : pResM + 3 < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr hpStack hpResM
    subst hpResM hpStack hpOutHdr hpOrder hpCfgZ hpCBag hpVToX hpLamIdx hpSelIdx hpLens hpIsApp
      hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pScrM
  have hw18 : pResM + 3 + 2 * (dynEllAut d.k + 1) < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr hpStack hpResM
    subst hpResM hpStack hpOutHdr hpOrder hpCfgZ hpCBag hpVToX hpLamIdx hpSelIdx hpLens hpIsApp
      hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pXToV
  have hw19 : pXToV + d.s.n < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr hpStack hpResM hpXToV
    subst hpXToV hpResM hpStack hpOutHdr hpOrder hpCfgZ hpCBag hpVToX hpLamIdx hpSelIdx hpLens
      hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pProf
  have hw20 : pProf +
      d.hdr.cap * ((dynEllAut d.k + 1) * (dynEllAut d.k + 1)) < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr hpStack hpResM hpXToV hpProf
    subst hpProf hpXToV hpResM hpStack hpOutHdr hpOrder hpCfgZ hpCBag hpVToX hpLamIdx hpSelIdx
      hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pXHdr
  have hw21 : pXHdr + 9 < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr hpStack hpResM hpXToV hpProf hpXHdr
    subst hpXHdr hpProf hpXToV hpResM hpStack hpOutHdr hpOrder hpCfgZ hpCBag hpVToX hpLamIdx
      hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pExp
  have hw22 : pXHdr + 9 + d.hdr.cap < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr hpStack hpResM hpXToV hpProf hpXHdr
    subst hpXHdr hpProf hpXToV hpResM hpStack hpOutHdr hpOrder hpCfgZ hpCBag hpVToX hpLamIdx
      hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pBlk
  have hw23 : pBlk + d.hdr.cap < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr hpStack hpResM hpXToV hpProf hpXHdr hpBlk
    subst hpBlk hpXHdr hpProf hpXToV hpResM hpStack hpOutHdr hpOrder hpCfgZ hpCBag hpVToX hpLamIdx
      hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pCfgG
  have hw24 : pCfgG + 6 < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr hpStack hpResM hpXToV hpProf hpXHdr hpBlk hpCfgG
    subst hpCfgG hpBlk hpXHdr hpProf hpXToV hpResM hpStack hpOutHdr hpOrder hpCfgZ hpCBag hpVToX
      hpLamIdx hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pCompBuf
  have hw25 : pCfgG + 6 + d.hdr.cap < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr hpStack hpResM hpXToV hpProf hpXHdr hpBlk hpCfgG
    subst hpCfgG hpBlk hpXHdr hpProf hpXToV hpResM hpStack hpOutHdr hpOrder hpCfgZ hpCBag hpVToX
      hpLamIdx hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pOrderOut
  have hw26 : pOrderOut + d.hdr.cap < 2 ^ ws := lt_of_le_of_lt (by
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr hpStack hpResM hpXToV hpProf hpXHdr hpBlk hpCfgG hpOrderOut
    subst hpOrderOut hpCfgG hpBlk hpXHdr hpProf hpXToV hpResM hpStack hpOutHdr hpOrder hpCfgZ hpCBag
      hpVToX hpLamIdx hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega) hLayP.1
  sep_step -- pScrG
  sep_step -- zA
  (try subst zA)
  sep_step -- zB
  (try subst zB)
  sep_step -- zG
  have h256 : 256 < 2 ^ ws := hF17
  have hwS : 256 * zG < 2 ^ ws := by rw [hzG]; exact hF9
  sep_step -- zS
  have hw27 : pScrG + 256 * zG < 2 ^ ws := by
    rw [hzG]
    refine lt_of_le_of_lt ?_ hLayP.1
    clear * - hpInX hpInBlk hpMapV hpIsApp hpLens hpSelIdx hpLamIdx hpVToX hpCBag hpCfgZ hpOrder
      hpOutHdr hpStack hpResM hpXToV hpProf hpXHdr hpBlk hpCfgG hpOrderOut hpScrG
    subst hpScrG hpOrderOut hpCfgG hpBlk hpXHdr hpProf hpXToV hpResM hpStack hpOutHdr hpOrder hpCfgZ
      hpCBag hpVToX hpLamIdx hpSelIdx hpLens hpIsApp hpMapV hpInBlk hpInX
    wr_omega
  sep_step -- pTabs
  clear hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10 hw11 hw12 hw13 hw14 hw15 hw16 hw17 hw18 hw19 hw20
    hw21 hw22 hw23 hw24 hw25 hw26 hw27 hwS h256
  -- The call of the stages.
  have hL : RefLayoutEq pScr d.hdr.cap d.s.n (dynEllAut d.k + 1) pInX pInBlk pMapV pIsApp pLens
      pSelIdx pLamIdx pVToX pCBag pCfgZ pOrder pOutHdr pStack pResM pXToV pProf pXHdr pBlk pCfgG
      pOrderOut pScrG pTabs :=
    ⟨hpInX, hpInBlk, hpMapV, hpIsApp, hpLens, hpSelIdx, hpLamIdx, hpVToX, hpCBag, hpCfgZ, hpOrder,
      hpOutHdr, hpStack, hpResM, hpXToV, hpProf, hpXHdr, hpBlk, hpCfgG, hpOrderOut, hpScrG,
      by rw [hpTabs, hzG]⟩
  clear hF1 hF2 hF3 hF4 hF5 hF6 hF7 hF8 hF9 hF10 hF11 hF12 hF13 hF14 hF15 hF16 hF17 hLayP
  subst hacc
  sep_apply (refCoreHeap_split (s := d.s) (φ := d.φ) b d.hdr a).symm
  sep_apply (refCoreHeapPre_eq (M := d.M) (k := d.k) (s := d.s) (φ := d.φ) (h := d.hdr) (a := a)
    (b := b) (pW := pW) (Wn := d.W.map nid) hL hPn hWcap hFS hVW)
  have hws := hP.1
  have hm := hP.2.1
  have hM := hP.2.2.1
  clear hP
  sep_step from d with hfix hcore hdrop
  sep_apply (refCoreHeapPost_eq (Wn := d.W.map nid_1) hL hfix hPn hFS)
  sep_step -- return
  sep_exists b, pW, pScr, nid_1, h', a', m', D', nid'
  have hcr : 400 ≤ K * d.credits := le_trans hK (Nat.le_mul_of_pos_right _ d.one_le_credits)
  clear * - hcr
  wr_omega

end RefTop

end MinorDecomp.Dyn
