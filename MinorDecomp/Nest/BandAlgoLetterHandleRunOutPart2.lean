/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunOutPart1
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (f) Preparation Part 2: Gap Cuts/Joins, Aux Descriptor, and Hole Lists (`lhRunOutPart2`)

Completes the Stage (f) preparation tables after `lhRunOutPart1`:

1. `topDMask := markListMask n D_top.verts` (`"bl.markSlice"`),
2. `topNodeMask := markListMask n (Γ_top_fin.map (A_sph.labN · - 1))` (`lhRunOutMarkGamNodes`),
3. `out.cut` and `out.join` (`lhRunOutGapCutsJoins`),
4. `out.sel` (`"bandSel"`),
5. 7-word `lhRunOutAuxDesc` at `pAuxDesc` (assembling `lhRunOutAuxTabs`),
6. `holeVMask`, `holeEMask`, `Vh`, `Eh`, and `[Vh.length, Eh.length]` (`"lcBuildHoleLists"`).

Collapses all dead Zone B scratch arrays (`pPortsMask` through `pEInv`) into a single
`Assn.block pPortsMask (6 * G.n + 5 * G.m)` and returns `pBOut := pLens + 2`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Table-Splitting Helpers Keeping `sep_step` Small -/

private noncomputable def lhRunOutP2RectRest (G : Graph) (rc : LetterCrossRectDet)
    (pt : LhRunRectPtrs) : Assn :=
  let ops := rc.rectCells.map Cell.ports
  let ovs := rc.rectCells.map Cell.verts
  let oes := rc.rectCells.map Cell.edges
  Assn.list pt.pZl rc.Zl * Assn.list pt.pZMask (markListMask G.n rc.Zl) *
  Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
  Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
  Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRCPF ops.flatten * Assn.list pt.pRCPO (csrListOffs ops) *
  Assn.list pt.pRCVF ovs.flatten * Assn.list pt.pRCVO (csrListOffs ovs) *
  Assn.list pt.pRCEF oes.flatten * Assn.list pt.pRCEO (csrListOffs oes) *
  Assn.list pt.pRVMask rc.rectVMask * Assn.list pt.pREMask rc.rectEMask *
  Assn.list pt.pInX rc.inX * Assn.list pt.pInR rc.inR *
  Assn.list pt.pInY rc.inY * Assn.list pt.pInL rc.inL

private noncomputable def lhRunOutP2SphPre (sp : LetterHandleSphereDet)
    (pt : LhRunSpherePtrs) : Assn :=
  Assn.list pt.pChDesc (pt.chDesc sp) *
  Assn.list pt.pXbA (sp.Xb 0) * Assn.list pt.pYbA (sp.Yb 0) * Assn.list pt.pLamA (sp.Λ 0) *
  Assn.list pt.pXbB (sp.Xb 1) * Assn.list pt.pYbB (sp.Yb 1) * Assn.list pt.pLamB (sp.Λ 1) *
  Assn.list pt.pOmC sp.Ωc *
  Assn.list pt.pInG1 sp.inG1 * Assn.list pt.pInG2 sp.inG2 *
  Assn.list pt.pInG3 sp.inG3 * Assn.list pt.pInG4 sp.inG4 *
  lhRunChordTabs sp.W1 pt.w1 * lhRunChordTabs sp.W2 pt.w2 *
  lhRunChordTabs sp.W3 pt.w3 * lhRunChordTabs sp.W4 pt.w4 *
  lhRunChordTabs (sp.S1 0) pt.sA1 * lhRunChordTabs (sp.S2 0) pt.sA2 *
  lhRunChordTabs (sp.S1 1) pt.sB1 * lhRunChordTabs (sp.S2 1) pt.sB2 *
  Assn.list pt.pSphT0 (mapT0Table sp.A_sph.toMap) *
  Assn.list pt.pSphT1 (mapT1Table sp.A_sph.toMap) *
  Assn.list pt.pSphT2 (mapT2Table sp.A_sph.toMap)

private noncomputable def lhRunOutP2SphMid (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunSpherePtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx st
  let rfA := lhRfA idx
  let rfR := lhRfR idx st
  let sp := lhSpD idx st
  let G := idx.S.graph
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  let dvs := sp.D.map Cycle.verts
  let des := sp.D.map Cycle.edges
  Assn.list pt.pSphLabTab (nodeMapLabTable sp.A_sph) *
  Assn.list pt.pSphIsNode (lcNodeMaskDet sp.A_sph G.n) *
  Assn.list pt.pSCFace (sp.sphCells.map Cell.face) *
  Assn.list pt.pSCNp (sp.sphCells.map fun c => c.ports.length) *
  Assn.list pt.pSCPF sps.flatten * Assn.list pt.pSCPO (csrListOffs sps) *
  Assn.list pt.pSCVF svs.flatten * Assn.list pt.pSCVO (csrListOffs svs) *
  Assn.list pt.pSCEF ses.flatten * Assn.list pt.pSCEO (csrListOffs ses) *
  Assn.list pt.pSCFA sp.sphFaceAs * Assn.list pt.pSCFB sp.sphFaceBs *
  Assn.list pt.pSCCh (lhRunSphChordTab cr rc rfA rfR sp) *
  Assn.list pt.pSphEdgeCell (lcEdgeCellTabDet sp.sphCells G.m) *
  Assn.list pt.pDVFlat dvs.flatten * Assn.list pt.pDVOffs (csrListOffs dvs) *
  Assn.list pt.pDEFlat des.flatten * Assn.list pt.pDEOffs (csrListOffs des) *
  Assn.list pt.pGamFlat sp.lv.Γ.flatten * Assn.list pt.pGamOffs (csrListOffs sp.lv.Γ) *
  Assn.list pt.pInV sp.lv.insideV.flatten *
  Assn.list pt.pInE sp.lv.insideE.flatten *
  Assn.list pt.pCoreE sp.lv.coreE.flatten

private noncomputable def lhRunOutP2SphRest (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunSpherePtrs) : Assn :=
  lhRunOutP2SphPre (lhSpD idx st) pt * lhRunOutP2SphMid idx st pt

private theorem lhRunOut_p2_split_rect (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) :
    lhRunRectTabs G rc pt =
      Assn.list pt.pDesc (pt.desc rc) *
      Assn.list pt.pSelAll rc.selAll *
      lhRunOutP2RectRest G rc pt := by
  have h : ∀ (d zl zm sa rest : Assn),
      d * zl * zm * sa * rest = d * sa * (zl * zm * rest) := by intros; ac_rfl
  unfold lhRunRectTabs lhRunOutP2RectRest
  dsimp only
  simp only [mul_assoc]
  have h2 : ∀ (d zl zm sa rest : Assn),
      d * (zl * (zm * (sa * rest))) = d * (sa * (zl * (zm * rest))) := by intros; ac_rfl
  exact h2 _ _ _ _ _

private theorem lhRunOut_p2_split_sph (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunSpherePtrs) :
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := lhRfA idx
    let rfR := lhRfR idx st
    let sp := lhSpD idx st
    let top := 3 * idx.n + 1
    lhRunSphereTabs idx cr rc rfA rfR pt =
      Assn.list pt.pDesc (pt.desc idx sp) *
      Assn.list pt.pSphLb (nodeMapLabEnc sp.A_sph) *
      Assn.list pt.pCoreVTop sp.lv.coreVTop *
      Assn.list pt.pCoreETop sp.lv.coreETop *
      Assn.list pt.pGamTop (sp.lv.Γ.getD top []) *
      Assn.list pt.pDTopV (sp.D.getD top ⟨[], []⟩).verts *
      lhRunOutP2SphRest idx st pt := by
  dsimp only
  wr_set sp := lhSpD idx st
  wr_set top := 3 * idx.n + 1
  have hL :
      lhRunSphereTabs idx (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st) pt =
        Assn.list pt.pDesc (pt.desc idx sp) * lhRunOutP2SphPre sp pt *
        Assn.list pt.pSphLb (nodeMapLabEnc sp.A_sph) * lhRunOutP2SphMid idx st pt *
        Assn.list pt.pCoreVTop sp.lv.coreVTop * Assn.list pt.pCoreETop sp.lv.coreETop *
        Assn.list pt.pGamTop (sp.lv.Γ.getD top []) *
        Assn.list pt.pDTopV (sp.D.getD top ⟨[], []⟩).verts := by
    unfold lhRunSphereTabs lhRunOutP2SphPre lhRunOutP2SphMid
    simp only [mul_assoc]
    rfl
  rw [hL]
  unfold lhRunOutP2SphRest
  have h : ∀ (d pre lb mid cv ce gt dt : Assn),
      d * pre * lb * mid * cv * ce * gt * dt = d * lb * cv * ce * gt * dt * (pre * mid) := by
    intros; ac_rfl
  exact h _ _ _ _ _ _ _ _

/-! ## 2. Procedure `lhRunOutPart2` and Specification -/

@[expose] public section

/-- Stage (f) Preparation Part 2: writes `cut`, `join`, `sel`, the 7-word `lhRunOutAuxDesc` at
`pAuxDesc`, and the hole lists `(Vh, Eh, [Vh.length, Eh.length])`. Returns `pLens + 2` (`pBOut`). -/
wram_def lhRunOutPart2 (markSliceP markGamP gapCJP selP holeListsP : ℕ)
    (nIdx, cylPtr, gapPtr, pCropDesc, pr0Desc, pSpDesc, pAuxDesc, opLen) {
  s := mem[pCropDesc + 1]
  n := mem[pCropDesc + 4]
  m := mem[pCropDesc + 5]
  pSelAll := mem[pr0Desc + 18]
  gamLen := mem[pSpDesc + 19]
  dTopLen := mem[pSpDesc + 20]
  pSphLb := mem[pSpDesc + 38]
  pCoreV := mem[pSpDesc + 62]
  pCoreE := mem[pSpDesc + 63]
  pGamTop := mem[pSpDesc + 64]
  pDTopV := mem[pSpDesc + 65]
  pVout := pAuxDesc + 7
  pEout := pVout + n
  pCut := pEout + m
  pJoin := pCut + nIdx
  pSel := pJoin + nIdx
  pOpen := pSel + nIdx
  pPortsMask := pOpen + opLen
  pTopNode := pPortsMask + 2 * n + 3 * m
  pTopD := pTopNode + n
  pHoleV := pTopD + n
  pHoleE := pHoleV + n
  pVInv := pHoleE + m
  pEInv := pVInv + n
  pVh := pEInv + m
  pEh := pVh + n
  pLens := pEh + m
  t := markSliceP(pDTopV, 0, dTopLen, pTopD, n)
  t := markGamP(pGamTop, gamLen, pSphLb, n, pTopNode)
  t := gapCJP(nIdx, s, cylPtr, gapPtr, pPortsMask, pTopD, pTopNode, pCut, pJoin)
  t := selP(pSelAll, nIdx, pSel)
  mem[pAuxDesc + 0] := pOpen
  mem[pAuxDesc + 1] := pVout
  mem[pAuxDesc + 2] := pEout
  mem[pAuxDesc + 3] := pCut
  mem[pAuxDesc + 4] := pJoin
  mem[pAuxDesc + 5] := pSel
  mem[pAuxDesc + 6] := opLen
  t := holeListsP(n, m, pCoreV, pVout, pCoreE, pEout, pHoleV, pHoleE, pVh, pVInv, pEh, pEInv, pLens)
  return pLens + 2
}

/-- Specification of `lhRunOutPart2`. -/
noncomputable def lhRunOutPart2Spec (w : ℕ) :
    Spec (Lemma107Idx × LetterHandleStripOut × LhRunInputPtrs × LhRunCropPtrs ×
      LhRunRectPtrs × LhRunSpherePtrs) where
  pre := fun (idx, st, ptIn, ptCrop, pr0, ptSp) args =>
    let G := idx.S.graph
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := lhRfA idx
    let rfR := lhRfR idx st
    let out := lhOutD idx st
    ⨆ (pAuxDesc : ℕ),
      let pVout := pAuxDesc + 7
      let pEout := pVout + G.n
      let pCut := pEout + G.m
      let pOpen := pCut + 3 * idx.n
      let pPortsMask := pOpen + out.opening.length
      let pTopNode := pPortsMask + 2 * G.n + 3 * G.m
      ⌜args = [idx.n, ptIn.cylPtr, ptIn.gapPtr, ptCrop.pDesc, pr0.pDesc, ptSp.pDesc, pAuxDesc,
               out.opening.length] ∧
        LhRunOutFacts idx st ∧
        ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧
        pr0.Fits G (rc 0) w ∧ ptSp.Fits idx cr rc rfA rfR w ∧
        pTopNode + 5 * G.n + 3 * G.m + 2 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs G (rc 0) pr0 *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      Assn.free pAuxDesc 7 *
      Assn.list pVout out.voutMask * Assn.list pEout out.eoutMask *
      Assn.free pCut (3 * idx.n) *
      Assn.list pOpen out.opening *
      Assn.list pPortsMask (markListMask G.n out.opening) *
      Assn.block (pPortsMask + G.n) (G.n + 3 * G.m) *
      Assn.free pTopNode (5 * G.n + 3 * G.m + 2)
  post := fun (idx, st, ptIn, ptCrop, pr0, ptSp) args ret =>
    let G := idx.S.graph
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := lhRfA idx
    let rfR := lhRfR idx st
    let out := lhOutD idx st
    let Vh := ascCompactList G.n out.holeVMask
    let Eh := ascCompactList G.m out.holeEMask
    ⨆ (pAuxDesc : ℕ),
      let pVout := pAuxDesc + 7
      let pEout := pVout + G.n
      let pCut := pEout + G.m
      let pJoin := pCut + idx.n
      let pSel := pJoin + idx.n
      let pOpen := pSel + idx.n
      let pPortsMask := pOpen + out.opening.length
      let pVh := pPortsMask + 6 * G.n + 5 * G.m
      let pEh := pVh + G.n
      let pLens := pEh + G.m
      let ptAux : LhRunOutAuxPtrs := ⟨pAuxDesc, pOpen, pVout, pEout, pCut, pJoin, pSel⟩
      ⌜args = [idx.n, ptIn.cylPtr, ptIn.gapPtr, ptCrop.pDesc, pr0.pDesc, ptSp.pDesc, pAuxDesc,
               out.opening.length] ∧
        ret = pLens + 2⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs G (rc 0) pr0 *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      lhRunOutAuxTabs idx st ptAux *
      Assn.block pPortsMask (6 * G.n + 5 * G.m) *
      Assn.list pVh Vh * Assn.free (pVh + Vh.length) (G.n - Vh.length) *
      Assn.list pEh Eh * Assn.free (pEh + Eh.length) (G.m - Eh.length) *
      Assn.list pLens [Vh.length, Eh.length]

/-- Cost of `lhRunOutPart2`: `O(|lpSphereWords| + |cylEnc| + n + m + idx.n + 1)`. -/
def lhRunOutPart2Cost (cylLen sphLen n m nIdx : ℕ) : ℕ :=
  150 * sphLen + 200 * cylLen + 220 * n + 220 * m + 320 * nIdx + 700

end

/-! ## 3. Verification Theorem `lhRunOutPart2_meets` -/

set_option maxHeartbeats 1600000 in
attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleOutDet lhRunOutP2RectRest lhRunOutP2SphRest in
public theorem lhRunOutPart2_meets {w : ℕ} {p : Program}
    {fn markSliceP markGamP gapCJP selP holeListsP : ℕ}
    (hp : p.procs[fn]? = some (lhRunOutPart2 markSliceP markGamP gapCJP selP holeListsP))
    (hms : Meets w p markSliceP ((layerMarkSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30))
    (hmg : Meets w p markGamP ((lhRunOutMarkGamNodesSpec w).withCost fun x _ =>
      lhRunOutMarkGamNodesCost x.2.1.length))
    (hgcj : Meets w p gapCJP ((lhRunOutGapCutsJoinsSpec w).withCost fun x _ =>
      lhRunOutGapCutsJoinsCost x.1.cylEnc.length x.1.n))
    (hsel : Meets w p selP ((layerSliceSelSpec w).withCost fun x _ => 50 * x.2 + 40))
    (hhole : Meets w p holeListsP ((lcBuildHoleListsSpec w).withCost fun x _ =>
      lcBuildHoleListsCost x.n x.m)) :
    Meets w p fn ((lhRunOutPart2Spec w).withCost fun x _ =>
      lhRunOutPart2Cost x.1.cylEnc.length
        (lpSphereWords (lhSphRec (idx := x.1) (lhSpD x.1 x.2.1) (lhOutD x.1 x.2.1).opening)).length
        x.1.S.graph.n x.1.S.graph.m x.1.n) := by
  sep_enter ⟨idx, st, ptIn, ptCrop, pr0, ptSp⟩ with hF hfIn hfCrop hfr0 hfSp hpEndW hw4
  dsimp only [lhRunOutPart2Cost]
  wr_set G := idx.S.graph
  wr_set cr := letterHandleCropDet idx
  wr_set rc := lhRcD idx st
  wr_set rfA := lhRfA idx
  wr_set rfR := lhRfR idx st
  wr_set sp := lhSpD idx st
  wr_set out := lhOutD idx st
  wr_set top := 3 * idx.n + 1
  wr_set opLenV := out.opening.length
  wr_set pVoutV := pAuxDesc + 7
  wr_set pEoutV := pVoutV + G.n
  wr_set pCutV := pEoutV + G.m
  wr_set pJoinV := pCutV + idx.n
  wr_set pSelV := pJoinV + idx.n
  wr_set pOpenV := pSelV + idx.n
  wr_set pPortsMaskV := pOpenV + opLenV
  wr_set pTopNodeV := pPortsMaskV + 2 * G.n + 3 * G.m
  wr_set pTopDV := pTopNodeV + G.n
  wr_set pHoleVV := pTopDV + G.n
  wr_set pHoleEV := pHoleVV + G.n
  wr_set pVInvV := pHoleEV + G.m
  wr_set pEInvV := pVInvV + G.n
  wr_set pVhV := pEInvV + G.m
  wr_set pEhV := pVhV + G.n
  wr_set pLensV := pEhV + G.m
  have hGnEq : idx.S.graph.n = G.n := rfl
  have hGmEq : idx.S.graph.m = G.m := rfl
  have hpEndW' : pAuxDesc + 7 + G.n + G.m + 3 * idx.n + out.opening.length +
      2 * G.n + 3 * G.m + 5 * G.n + 3 * G.m + 2 < 2 ^ w := by
    dsimp only [pCutV, pEoutV, pVoutV, opLenV] at hpEndW
    wr_omega
  -- Extract fit bounds.
  obtain ⟨hfCyl, -, hfGap⟩ := hfIn
  obtain ⟨hCrDesc, -⟩ := hfCrop
  obtain ⟨hR0Desc, -, -, hR0Sel, -⟩ := hfr0
  obtain ⟨hSpDesc, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hSpLb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hSpCV, hSpCE, hSpGamTop, hSpDTop⟩ := hfSp
  have hSpLb' : ptSp.pSphLb + sp.A_sph.F < 2 ^ w := hSpLb
  have hSpCV' : ptSp.pCoreVTop + sp.lv.coreVTop.length < 2 ^ w := hSpCV
  have hSpCE' : ptSp.pCoreETop + sp.lv.coreETop.length < 2 ^ w := hSpCE
  have hSpGamTop' : ptSp.pGamTop + (sp.lv.Γ.getD top []).length < 2 ^ w := hSpGamTop
  have hSpDTop' : ptSp.pDTopV + (sp.D.getD top ⟨[], []⟩).verts.length < 2 ^ w := hSpDTop
  -- Split input tables into touched atoms + opaque rests.
  sep_apply (show lhRunInputTabs idx ptIn =
      Assn.list ptIn.cylPtr idx.cylEnc * Assn.list ptIn.linkPtr idx.linkEnc *
      Assn.list ptIn.gapPtr idx.gapEnc from rfl)
  sep_apply (lhRunMain_cropTabs_split_desc idx ptCrop)
  sep_apply (lhRunOut_p2_split_rect G (rc 0) pr0)
  sep_apply (lhRunOut_p2_split_sph idx st ptSp)
  -- Split free buffers: `pCut` (`3 * idx.n`) and `pTopNode` (`5 * G.n + 3 * G.m + 2`).
  have hcutSplit : Assn.free pCutV (3 * idx.n) =
      Assn.free pCutV idx.n * Assn.free pJoinV idx.n * Assn.free pSelV idx.n := by
    rw [show 3 * idx.n = idx.n + (idx.n + idx.n) by wr_omega, lhRunOut_free_add, lhRunOut_free_add]
    simp only [pJoinV, pSelV, mul_assoc, Nat.add_assoc]
  have htopSplit : Assn.free pTopNodeV (5 * G.n + 3 * G.m + 2) =
      Assn.free pTopNodeV G.n * Assn.free pTopDV G.n *
      Assn.free pHoleVV G.n * Assn.free pHoleEV G.m *
      Assn.free pVInvV G.n * Assn.free pEInvV G.m *
      Assn.free pVhV G.n * Assn.free pEhV G.m * Assn.free pLensV 2 := by
    rw [show 5 * G.n + 3 * G.m + 2 =
        G.n + (G.n + (G.n + (G.m + (G.n + (G.m + (G.n + (G.m + 2))))))) by wr_omega]
    repeat rw [lhRunOut_free_add]
    simp only [pTopDV, pHoleVV, pHoleEV, pVInvV, pEInvV, pVhV, pEhV, pLensV, mul_assoc, Nat.add_assoc]
  have hpOpenEq : pCutV + 3 * idx.n = pOpenV := by dsimp only [pOpenV, pSelV, pJoinV]; wr_omega
  sep_apply (show Assn.free (pCutV + 3 * idx.n + opLenV + 2 * G.n + 3 * G.m) (5 * G.n + 3 * G.m + 2) =
      Assn.free pTopNodeV (5 * G.n + 3 * G.m + 2) by rw [hpOpenEq])
  sep_apply hcutSplit
  sep_apply htopSplit
  have hdlCr : (ptCrop.desc idx).length = 52 := rfl
  have hdlR0 : (pr0.desc (rc 0)).length = 38 := rfl
  have hdlSp : (ptSp.desc idx (lhSpD idx st)).length = 66 := rfl
  sep_apply (show Assn.list (pCutV + 3 * idx.n) out.opening = Assn.list pOpenV out.opening by
    rw [hpOpenEq])
  sep_apply (show Assn.list (pCutV + 3 * idx.n + opLenV) (markListMask G.n out.opening) =
      Assn.list pPortsMaskV (markListMask G.n out.opening) by
    rw [hpOpenEq])
  sep_apply (show Assn.block (pCutV + 3 * idx.n + opLenV + G.n) (G.n + 3 * G.m) =
      Assn.block (pPortsMaskV + G.n) (G.n + 3 * G.m) by
    rw [hpOpenEq])
  -- Step 1: load scalars and pointers from descriptors.
  iterate 11 sep_step
  obtain rfl : s = idx.s := by assumption
  obtain rfl : n = G.n := by assumption
  obtain rfl : m = G.m := by assumption
  obtain rfl : pSelAll = pr0.pSelAll := by assumption
  obtain rfl : gamLen = (sp.lv.Γ.getD top []).length := by assumption
  obtain rfl : dTopLen = (sp.D.getD top ⟨[], []⟩).verts.length := by assumption
  obtain rfl : pSphLb = ptSp.pSphLb := by assumption
  obtain rfl : pCoreV = ptSp.pCoreVTop := by assumption
  obtain rfl : pCoreE = ptSp.pCoreETop := by assumption
  obtain rfl : pGamTop = ptSp.pGamTop := by assumption
  obtain rfl : pDTopV = ptSp.pDTopV := by assumption
  -- Step 2: compute contiguous addresses.
  iterate 16 sep_step
  try subst pEout; try subst pCut; try subst pJoin; try subst pSel; try subst pOpen
  obtain rfl : pTopNode = pTopNodeV := by
    dsimp only [pTopNodeV, pPortsMaskV, pOpenV, pSelV, pJoinV, pCutV, pEoutV, pVoutV]; wr_omega
  obtain rfl : pTopD = pTopDV := by
    dsimp only [pTopDV]; wr_omega
  try subst pHoleV; try subst pHoleE; try subst pVInv; try subst pEInv
  try subst pVh; try subst pEh; try subst pLens
  -- Step 3: `layerMarkSlice` for `topDMask`.
  have hpTopDW : pTopDV + G.n + G.n + G.m + G.n + G.m + G.n + G.m + 2 < 2 ^ w := by
    dsimp only [pTopDV, pTopNodeV, pPortsMaskV, pOpenV, pSelV, pJoinV, pCutV, pEoutV, pVoutV, opLenV]
    wr_omega
  have htopDRepW : pTopDV + (List.replicate G.n 0).length < 2 ^ w := by
    rw [List.length_replicate]; wr_omega
  sep_apply (show Assn.free pTopDV G.n = Assn.list pTopDV (List.replicate G.n 0) from rfl)
  sep_step from ((sp.D.getD top ⟨[], []⟩).verts, 0, (sp.D.getD top ⟨[], []⟩).verts.length,
    List.replicate G.n 0)
  have htdEq : (((sp.D.getD top ⟨[], []⟩).verts.drop 0).take
      (sp.D.getD top ⟨[], []⟩).verts.length).foldl
      (fun a v => if v < a.length then a.set v 1 else a) (List.replicate G.n 0) =
      markListMask G.n (sp.D.getD top ⟨[], []⟩).verts := by
    rw [List.drop_zero, List.take_length]
    exact lhRunOut_markListMask_foldl G.n _
  rw [htdEq]
  -- Step 4: `lhRunOutMarkGamNodes` for `topNodeMask`.
  have hGamLtF : ∀ f ∈ sp.lv.Γ.getD top [], f < sp.A_sph.F := fun f hf => (hF.hGamTop_lt f hf).1
  sep_step from (sp.A_sph, sp.lv.Γ.getD top [], G.n)
  -- Step 5: `lhRunOutGapCutsJoins`.
  have hpmL : (markListMask G.n out.opening).length = G.n := by simp [markListMask]
  have htdL : (markListMask G.n (sp.D.getD top ⟨[], []⟩).verts).length = G.n := by
    simp [markListMask]
  have htnL : (markListMask G.n ((lcFlagsFin sp.A_sph (sp.lv.Γ.getD top [])).map
      fun z => sp.A_sph.labN z.1 - 1)).length = G.n := by simp [markListMask]
  have hgapM : StrictMono idx.gap := hF.hGap_mono
  have hrayLt : ∀ k : Fin idx.n, ∀ v ∈ (idx.P (idx.gap k)).verts, v < G.n := hF.hRay_lt
  sep_step from (idx, markListMask G.n out.opening,
    markListMask G.n (sp.D.getD top ⟨[], []⟩).verts,
    markListMask G.n ((lcFlagsFin sp.A_sph (sp.lv.Γ.getD top [])).map
      fun z => sp.A_sph.labN z.1 - 1))
  have hcutEq : ((List.range idx.n).map fun k =>
      if h : k < idx.n then bandCutDet (idx.P (idx.gap ⟨k, h⟩)) (markListMask G.n out.opening)
      else 0) = out.cut := by
    dsimp only [out, lhOutD, G]; unfold letterHandleOutDet; rfl
  have hjoinEq : ((List.range idx.n).map fun k =>
      if h : k < idx.n then
        bandJoinDet (idx.P (idx.gap ⟨k, h⟩))
          (((List.range idx.n).map fun k =>
            if h : k < idx.n then bandCutDet (idx.P (idx.gap ⟨k, h⟩)) (markListMask G.n out.opening)
            else 0).getD k 0)
          (markListMask G.n (sp.D.getD top ⟨[], []⟩).verts)
          (markListMask G.n ((lcFlagsFin sp.A_sph (sp.lv.Γ.getD top [])).map
            fun z => sp.A_sph.labN z.1 - 1))
      else 0) = out.join := by
    dsimp only [out, lhOutD, G, sp, top]; unfold letterHandleOutDet; rfl
  rw [hjoinEq, hcutEq]
  -- Step 6: `layerSliceSel` for `out.sel`.
  have hselAll4 : 4 * idx.n + 4 ≤ (rc 0).selAll.length := hF.hselAll_len
  sep_step from ((rc 0).selAll, idx.n)
  have hselEq : bandSelDet (rc 0).selAll idx.n = out.sel := by
    dsimp only [out, lhOutD, rc]; unfold letterHandleOutDet; rfl
  rw [hselEq]
  -- Step 7: write 7-word `lhRunOutAuxDesc` at `pAuxDesc`.
  sep_apply (show Assn.free pAuxDesc 7 = Assn.list pAuxDesc [0, 0, 0, 0, 0, 0, 0] from rfl)
  iterate 7 sep_step
  have hdescEq : ((((((([0, 0, 0, 0, 0, 0, 0].set 0 pOpenV).set 1 pVoutV).set 2 pEoutV).set
      3 pCutV).set 4 pJoinV).set 5 pSelV).set 6 opLenV) =
      lhRunOutAuxDesc idx st ⟨pAuxDesc, pOpenV, pVoutV, pEoutV, pCutV, pJoinV, pSelV⟩ := by
    dsimp only [lhRunOutAuxDesc, pOpenV, pVoutV, pEoutV, pCutV, pJoinV, pSelV, opLenV, out, lhOutD]
    rfl
  rw [hdescEq]
  -- Step 8: `lcBuildHoleLists`.
  have hcvL : sp.lv.coreVTop.length = G.n := hF.hcoreV_len
  have hceL : sp.lv.coreETop.length = G.m := hF.hcoreE_len
  have hSpCVn : ptSp.pCoreVTop + G.n < 2 ^ w := by rw [← hcvL]; exact hSpCV'
  have hSpCEm : ptSp.pCoreETop + G.m < 2 ^ w := by rw [← hceL]; exact hSpCE'
  have hvoL : out.voutMask.length = G.n := (lhRunOut_out_lens idx st).1
  have heoL : out.eoutMask.length = G.m := (lhRunOut_out_lens idx st).2.1
  sep_step from (⟨G.n, G.m, sp.lv.coreVTop, out.voutMask, sp.lv.coreETop, out.eoutMask⟩ :
    HoleListsInput) with hvInvL _ heInvL _
  have hhvEq : orMasks G.n sp.lv.coreVTop out.voutMask = out.holeVMask := by
    dsimp only [out, lhOutD, G, sp]; unfold letterHandleOutDet; rfl
  have hheEq : orMasks G.m sp.lv.coreETop out.eoutMask = out.holeEMask := by
    dsimp only [out, lhOutD, G, sp]; unfold letterHandleOutDet; rfl
  rw [hhvEq, hheEq]
  -- Assemble `lhRunOutAuxTabs` (Zone A).
  have hauxPack :
      Assn.list pAuxDesc (lhRunOutAuxDesc idx st ⟨pAuxDesc, pOpenV, pVoutV, pEoutV, pCutV, pJoinV, pSelV⟩) *
      Assn.list pOpenV out.opening * Assn.list pVoutV out.voutMask * Assn.list pEoutV out.eoutMask *
      Assn.list pCutV out.cut * Assn.list pJoinV out.join * Assn.list pSelV out.sel =
      lhRunOutAuxTabs idx st ⟨pAuxDesc, pOpenV, pVoutV, pEoutV, pCutV, pJoinV, pSelV⟩ := rfl
  sep_apply hauxPack
  -- Collapse all dead Zone B arrays (`pPortsMaskV .. pEInvV + G.m`) into one `Assn.block`.
  have hhvL : out.holeVMask.length = G.n := (lhRunOut_out_lens idx st).2.2.1
  have hheL : out.holeEMask.length = G.m := (lhRunOut_out_lens idx st).2.2.2.1
  have hzoneB :
      Assn.list pPortsMaskV (markListMask G.n out.opening) *
      Assn.block (pPortsMaskV + G.n) (G.n + 3 * G.m) *
      Assn.list pTopNodeV (markListMask G.n ((lcFlagsFin sp.A_sph (sp.lv.Γ.getD top [])).map
        fun z => sp.A_sph.labN z.1 - 1)) *
      Assn.list pTopDV (markListMask G.n (sp.D.getD top ⟨[], []⟩).verts) *
      Assn.list pHoleVV out.holeVMask * Assn.list pHoleEV out.holeEMask *
      Assn.list pVInvV vInv * Assn.list pEInvV eInv ≤
      Assn.block pPortsMaskV (6 * G.n + 5 * G.m) := by
    calc _ ≤ Assn.block pPortsMaskV G.n * Assn.block (pPortsMaskV + G.n) (G.n + 3 * G.m) *
              Assn.block pTopNodeV G.n * Assn.block pTopDV G.n *
              Assn.block pHoleVV G.n * Assn.block pHoleEV G.m *
              Assn.block pVInvV G.n * Assn.block pEInvV G.m := by
          refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le (Assn.list_le_block hpmL) le_rfl)
              (Assn.list_le_block htnL)) (Assn.list_le_block htdL))
              (Assn.list_le_block hhvL)) (Assn.list_le_block hheL))
              (Assn.list_le_block hvInvL)) (Assn.list_le_block heInvL)
      _ ≤ Assn.block pPortsMaskV (G.n + (G.n + 3 * G.m)) *
              Assn.block pTopNodeV G.n * Assn.block pTopDV G.n *
              Assn.block pHoleVV G.n * Assn.block pHoleEV G.m *
              Assn.block pVInvV G.n * Assn.block pEInvV G.m :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
              (lhRunOut_block_add pPortsMaskV G.n (G.n + 3 * G.m)) le_rfl) le_rfl) le_rfl)
              le_rfl) le_rfl) le_rfl
      _ ≤ Assn.block pPortsMaskV (G.n + (G.n + 3 * G.m) + G.n) * Assn.block pTopDV G.n *
              Assn.block pHoleVV G.n * Assn.block pHoleEV G.m *
              Assn.block pVInvV G.n * Assn.block pEInvV G.m :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (by
              have : pTopNodeV = pPortsMaskV + (G.n + (G.n + 3 * G.m)) := by
                dsimp only [pTopNodeV]; wr_omega
              rw [this]; exact lhRunOut_block_add pPortsMaskV _ G.n) le_rfl) le_rfl) le_rfl)
              le_rfl) le_rfl
      _ ≤ Assn.block pPortsMaskV (G.n + (G.n + 3 * G.m) + G.n + G.n) *
              Assn.block pHoleVV G.n * Assn.block pHoleEV G.m *
              Assn.block pVInvV G.n * Assn.block pEInvV G.m :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (by
              have : pTopDV = pPortsMaskV + (G.n + (G.n + 3 * G.m) + G.n) := by
                dsimp only [pTopDV, pTopNodeV]; wr_omega
              rw [this]; exact lhRunOut_block_add pPortsMaskV _ G.n) le_rfl) le_rfl) le_rfl) le_rfl
      _ ≤ Assn.block pPortsMaskV (G.n + (G.n + 3 * G.m) + G.n + G.n + G.n) *
              Assn.block pHoleEV G.m * Assn.block pVInvV G.n * Assn.block pEInvV G.m :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (by
            have : pHoleVV = pPortsMaskV + (G.n + (G.n + 3 * G.m) + G.n + G.n) := by
              dsimp only [pHoleVV, pTopDV, pTopNodeV]; wr_omega
            rw [this]; exact lhRunOut_block_add pPortsMaskV _ G.n) le_rfl) le_rfl) le_rfl
      _ ≤ Assn.block pPortsMaskV (G.n + (G.n + 3 * G.m) + G.n + G.n + G.n + G.m) *
              Assn.block pVInvV G.n * Assn.block pEInvV G.m :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (by
            have : pHoleEV = pPortsMaskV + (G.n + (G.n + 3 * G.m) + G.n + G.n + G.n) := by
              dsimp only [pHoleEV, pHoleVV, pTopDV, pTopNodeV]; wr_omega
            rw [this]; exact lhRunOut_block_add pPortsMaskV _ G.m) le_rfl) le_rfl
      _ ≤ Assn.block pPortsMaskV (G.n + (G.n + 3 * G.m) + G.n + G.n + G.n + G.m + G.n) *
              Assn.block pEInvV G.m :=
          Assn.mul_le_mul_of_le (by
            have : pVInvV = pPortsMaskV + (G.n + (G.n + 3 * G.m) + G.n + G.n + G.n + G.m) := by
              dsimp only [pVInvV, pHoleEV, pHoleVV, pTopDV, pTopNodeV]; wr_omega
            rw [this]; exact lhRunOut_block_add pPortsMaskV _ G.n) le_rfl
      _ ≤ Assn.block pPortsMaskV (G.n + (G.n + 3 * G.m) + G.n + G.n + G.n + G.m + G.n + G.m) := by
          have : pEInvV = pPortsMaskV + (G.n + (G.n + 3 * G.m) + G.n + G.n + G.n + G.m + G.n) := by
            dsimp only [pEInvV, pVInvV, pHoleEV, pHoleVV, pTopDV, pTopNodeV]; wr_omega
          rw [this]; exact lhRunOut_block_add pPortsMaskV _ G.m
      _ = Assn.block pPortsMaskV (6 * G.n + 5 * G.m) := by congr 1; wr_omega
  sep_apply hzoneB
  -- Re-fold input tables.
  sep_apply (show Assn.list ptIn.cylPtr idx.cylEnc * Assn.list ptIn.linkPtr idx.linkEnc *
      Assn.list ptIn.gapPtr idx.gapEnc = lhRunInputTabs idx ptIn from rfl)
  sep_apply (lhRunMain_cropTabs_split_desc idx ptCrop).symm
  sep_apply (lhRunOut_p2_split_rect G (rc 0) pr0).symm
  sep_apply (lhRunOut_p2_split_sph idx st ptSp).symm
  have hdTopLe : (sp.D.getD top ⟨[], []⟩).verts.length ≤
      (lpSphereWords (lhSphRec (idx := idx) sp out.opening)).length := hF.hDTop_len_le
  have hgamTopLe : (sp.lv.Γ.getD top []).length ≤
      (lpSphereWords (lhSphRec (idx := idx) sp out.opening)).length := hF.hGamTop_len_le
  have hVhEq : pTopDV + G.n + G.n + G.m + G.n + G.m =
      pAuxDesc + 7 + idx.S.graph.n + idx.S.graph.m + idx.n + idx.n + idx.n +
        (lhOutD idx st).opening.length + 6 * idx.S.graph.n + 5 * idx.S.graph.m := by
    dsimp only [pTopDV, pTopNodeV, pPortsMaskV, pOpenV, pSelV, pJoinV, pCutV, pEoutV, pVoutV,
      opLenV, out, G]
    wr_omega
  have hRetEq : pTopDV + G.n + G.n + G.m + G.n + G.m + G.n + G.m + 2 =
      pAuxDesc + 7 + idx.S.graph.n + idx.S.graph.m + idx.n + idx.n + idx.n +
        (lhOutD idx st).opening.length + 6 * idx.S.graph.n + 5 * idx.S.graph.m +
        idx.S.graph.n + idx.S.graph.m + 2 := by
    wr_omega
  have hVhFix :
      Assn.list (pTopDV + G.n + G.n + G.m + G.n + G.m) (ascCompactList G.n out.holeVMask) *
      Assn.free (pTopDV + G.n + G.n + G.m + G.n + G.m + (ascCompactList G.n out.holeVMask).length)
        (G.n - (ascCompactList G.n out.holeVMask).length) *
      Assn.list (pTopDV + G.n + G.n + G.m + G.n + G.m + G.n) (ascCompactList G.m out.holeEMask) *
      Assn.free (pTopDV + G.n + G.n + G.m + G.n + G.m + G.n + (ascCompactList G.m out.holeEMask).length)
        (G.m - (ascCompactList G.m out.holeEMask).length) *
      Assn.list (pTopDV + G.n + G.n + G.m + G.n + G.m + G.n + G.m)
        [(ascCompactList G.n out.holeVMask).length, (ascCompactList G.m out.holeEMask).length] =
      Assn.list (pAuxDesc + 7 + idx.S.graph.n + idx.S.graph.m + idx.n + idx.n + idx.n +
          (lhOutD idx st).opening.length + 6 * idx.S.graph.n + 5 * idx.S.graph.m)
        (ascCompactList idx.S.graph.n (lhOutD idx st).holeVMask) *
      Assn.free (pAuxDesc + 7 + idx.S.graph.n + idx.S.graph.m + idx.n + idx.n + idx.n +
          (lhOutD idx st).opening.length + 6 * idx.S.graph.n + 5 * idx.S.graph.m +
          (ascCompactList idx.S.graph.n (lhOutD idx st).holeVMask).length)
        (idx.S.graph.n - (ascCompactList idx.S.graph.n (lhOutD idx st).holeVMask).length) *
      Assn.list (pAuxDesc + 7 + idx.S.graph.n + idx.S.graph.m + idx.n + idx.n + idx.n +
          (lhOutD idx st).opening.length + 6 * idx.S.graph.n + 5 * idx.S.graph.m + idx.S.graph.n)
        (ascCompactList idx.S.graph.m (lhOutD idx st).holeEMask) *
      Assn.free (pAuxDesc + 7 + idx.S.graph.n + idx.S.graph.m + idx.n + idx.n + idx.n +
          (lhOutD idx st).opening.length + 6 * idx.S.graph.n + 5 * idx.S.graph.m + idx.S.graph.n +
          (ascCompactList idx.S.graph.m (lhOutD idx st).holeEMask).length)
        (idx.S.graph.m - (ascCompactList idx.S.graph.m (lhOutD idx st).holeEMask).length) *
      Assn.list (pAuxDesc + 7 + idx.S.graph.n + idx.S.graph.m + idx.n + idx.n + idx.n +
          (lhOutD idx st).opening.length + 6 * idx.S.graph.n + 5 * idx.S.graph.m + idx.S.graph.n +
          idx.S.graph.m)
        [(ascCompactList idx.S.graph.n (lhOutD idx st).holeVMask).length,
         (ascCompactList idx.S.graph.m (lhOutD idx st).holeEMask).length] := by
    rw [hVhEq]
  sep_apply hVhFix
  dsimp only [lhRunOutMarkGamNodesCost, lhRunOutGapCutsJoinsCost, lcBuildHoleListsCost]
  sep_run

end MinorDecomp
