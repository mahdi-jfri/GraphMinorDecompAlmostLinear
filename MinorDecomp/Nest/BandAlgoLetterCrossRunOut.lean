/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutAux
public import MinorDecomp.Nest.BandAlgoLetterCrossMod
import MinorDecomp.Nest.BandAlgoSepPack
import MinorDecomp.Wram.LinkAuto
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap Stage (f) Entry Procedure and Module (`BandAlgoLetterCrossRunOut`)

Implements and verifies Stage (f) (`lcRunOut`, calls 25–30) of the crosscap Lemma 10.7 program:

1. `lcRunOut (openP masksP topP cjsP childCylP emitP : ℕ)`: 6-call procedure that reads graph sizes
   and opening lengths from `cylEnc`, `pRectDesc`, and `pSpDesc`, bump-allocates contiguous work
   buffers from `hp + 2`, calls `lcRunOutOpening`, `lcRunOutMasks`, `lcRunOutTopMasks`,
   `lcRunOutCutJoinSel`, `"letterChildCylCross"`, and `lcRunOutEmit`, and returns `vEnd`.
2. `lcRunOut_meets`: proves `lcRunOut` meets `(lcRunMainOutSpec w).withCost fun x _ => lcRunOutCost x.1 x.2.1`.
3. `lcRunOutMod`: deterministic duplicate-free `WordRAM.Module String` containing the 6 `lcRunOut*`
   procedures, calling `"bandOutMasks"`, `"bandCut"`, `"bandJoin"`, `"bandSel"`,
   `"letterChildCylCross"`, `"lcBuildHoleLists"`, `"lb.fillHostHole"`, and `"lb.emitEncParts5"`
   directly from `bandLetterCrossMod` via `l107CloseRenameOwned`.
4. `lcRunOutMod_noRand`, `lcRunOutMod_names_nodup`, and `lcRunOutMod_meets`: matches the Stage (f)
   hypothesis of `bandLetterCrossMod_closed` (`Lemma107ContractClose.lean`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Entry Procedure `lcRunOut` and Module `lcRunOutMod` -/

@[expose] public section

/-- Stage (f) of the crosscap Lemma 10.7 band-step program: builds the opening, output masks,
top-level masks, `(cut, join, sel)`, auxiliary descriptor, child cylinder (`childCylP`), and
5-part encoded answer words (`emitP`). -/
wram_def lcRunOut (openP masksP topP cjsP childCylP emitP : ℕ)
    (pParam, n, cylPtr, gapPtr, pCropDesc, pRectDesc, pSpDesc, pHostDesc, hp) {
  s1 := mem[cylPtr + 2]
  nV := mem[cylPtr + s1]
  mE := mem[cylPtr + s1 + 1]
  lenR := mem[pRectDesc + 35]
  lenL := mem[pRectDesc + 37]
  lenG1 := mem[pSpDesc + 47]
  lenG2 := mem[pSpDesc + 48]
  opLen := 4 + lenG1 + lenL + lenG2 + lenR
  pOpening := hp + 2
  pPorts := pOpening + opLen
  pEdgeU := pPorts + nV
  pEdgeV := pEdgeU + mE
  pVout := pEdgeV + mE
  pEout := pVout + nV
  pTopD := pEout + mE
  pTopNode := pTopD + nV
  pCut := pTopNode + nV
  pJoin := pCut + n
  pSel := pJoin + n
  pAuxDesc := pSel + n
  hpCyl := pAuxDesc + 7
  r := openP(pRectDesc, pSpDesc, nV, pOpening, pPorts)
  r := masksP(cylPtr, pCropDesc, pRectDesc, pPorts, pEdgeU, pEdgeV, pVout, pEout)
  r := topP(pSpDesc, n, nV, pTopD, pTopNode)
  pSelAll := mem[pRectDesc + 2]
  r := cjsP(n, cylPtr, gapPtr, pSelAll, pPorts, pTopD, pTopNode,
    pOpening, opLen, pVout, pEout, pCut, pJoin, pSel, pAuxDesc)
  vCyl := childCylP(n, cylPtr, gapPtr, pSpDesc, pAuxDesc, hpCyl)
  pCoreV := mem[pSpDesc + 40]
  pCoreE := mem[pSpDesc + 41]
  pZl := mem[pRectDesc + 0]
  lenZl := mem[pRectDesc + 22]
  vEnd := emitP(nV, mE, pCoreV, pVout, pCoreE, pEout, pZl, lenZl, pHostDesc, hpCyl, hp, vCyl)
  return vEnd
}

/-- Deterministic 6-procedure Word-RAM module for Stage (f) (`lcRunOut`) of the crosscap Lemma 10.7
program. Calls shared base-module procedures (`"bandOutMasks"`, `"bandCut"`, `"bandJoin"`,
`"bandSel"`, `"letterChildCylCross"`, `"lcBuildHoleLists"`, `"lb.fillHostHole"`,
`"lb.emitEncParts5"`) directly by name from `bandLetterCrossMod`. -/
def lcRunOutMod : Module String :=
  ⟨[("lcRunOutOpening", fun _ => lcRunOutOpening),
    ("lcRunOutMasks", fun idx => lcRunOutMasks (idx "bandOutMasks")),
    ("lcRunOutTopMasks", fun _ => lcRunOutTopMasks),
    ("lcRunOutCutJoinSel", fun idx => lcRunOutCutJoinSel
      (idx "bandCut") (idx "bandJoin") (idx "bandSel")),
    ("lcRunOutEmit", fun idx => lcRunOutEmit
      (idx "lcBuildHoleLists") (idx "lb.fillHostHole") (idx "lb.emitEncParts5")),
    ("lcRunOut", fun idx => lcRunOut
      (idx "lcRunOutOpening") (idx "lcRunOutMasks") (idx "lcRunOutTopMasks")
      (idx "lcRunOutCutJoinSel") (idx "letterChildCylCross") (idx "lcRunOutEmit"))]⟩

end

/-! ## 2. Private Helpers for `lcRunOut_meets` -/

private lemma lcRunOut_rect_fits_proj {idx : Lemma107Idx} {st : LetterCrossStripOut}
    {ptRect : LcRunRectPtrs} {w : ℕ} (h : ptRect.Fits idx st w) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    ptRect.pDesc + 38 < 2 ^ w ∧
    ptRect.pZl + rc2.Zl.length < 2 ^ w ∧
    ptRect.pZMask + idx.S.graph.n < 2 ^ w ∧
    ptRect.pSelAll + rc2.selAll.length < 2 ^ w ∧
    ptRect.pRectVMask + idx.S.graph.n < 2 ^ w ∧
    ptRect.pRectEMask + idx.S.graph.m < 2 ^ w ∧
    ptRect.pInR + rc2.inR.length < 2 ^ w ∧
    ptRect.pInL + rc2.inL.length < 2 ^ w := by
  obtain ⟨h1, h2, h3, h4, _, _, _, _, _, _, _, _, _, _, _, _, _, h5, h6, _, h7, _, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma lcRunOut_sph_fits_proj {idx : Lemma107Idx} {st : LetterCrossStripOut}
    {ptSp : LcRunSpherePtrs} {w : ℕ} (h : ptSp.Fits idx st w) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    ptSp.pDesc + 75 < 2 ^ w ∧
    ptSp.pInG1 + sp.inG1.length < 2 ^ w ∧
    ptSp.pInG2 + sp.inG2.length < 2 ^ w ∧
    ptSp.pSphLb + sp.A_sph.F < 2 ^ w ∧
    ptSp.pDVFlat + (sp.D.map Cycle.verts).flatten.length < 2 ^ w ∧
    ptSp.pDVOffs + (3 * idx.n + 2) + 1 < 2 ^ w ∧
    ptSp.pGamFlat + sp.Γ.flatten.length < 2 ^ w ∧
    ptSp.pGamOffs + (3 * idx.n + 2) + 1 < 2 ^ w ∧
    ptSp.pCoreVTop + idx.S.graph.n < 2 ^ w ∧
    ptSp.pCoreETop + idx.S.graph.m < 2 ^ w := by
  obtain ⟨h1, _, _, h2, h3, _, _, _, _, _, _, _, _, _, _, _, _, _, h4,
      _, _, _, _, _, _, _, _, _, _, _, _, _, h5, h6, _, _, h7, h8,
      _, _, _, h9, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private lemma lcRunOut_cyl_n_m (idx : Lemma107Idx) :
    partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 1 + 1 < idx.cylEnc.length ∧
    idx.cylEnc[partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 1]'(by
      have h := (lcRunOut_cyl_part1_graph idx).2.2.1
      have hG := graph_encode_length idx.S.graph
      wr_omega) = idx.S.graph.n ∧
    idx.cylEnc[partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 1 + 1]'(by
      have h := (lcRunOut_cyl_part1_graph idx).2.2.1
      have hG := graph_encode_length idx.S.graph
      wr_omega) = idx.S.graph.m := by
  obtain ⟨_, _, hS1Le, hSlice⟩ := lcRunOut_cyl_part1_graph idx
  have hG := graph_encode_length idx.S.graph
  refine ⟨by wr_omega, ?_, ?_⟩
  · have h := congrArg (fun l => l.getD 0 0) hSlice
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_take, List.length_drop]; wr_omega),
      List.getElem_take, List.getElem_drop] at h
    simpa [Graph.encode] using h
  · have h := congrArg (fun l => l.getD 1 0) hSlice
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_take, List.length_drop]; wr_omega),
      List.getElem_take, List.getElem_drop] at h
    have h1 : idx.S.graph.encode.getD 1 0 = idx.S.graph.m := by
      have heq : idx.S.graph.encode =
          idx.S.graph.n :: idx.S.graph.edges.length ::
            (idx.S.graph.edges.flatMap fun p => [p.1, p.2]) := rfl
      rw [heq]; rfl
    exact h.trans h1

private lemma lcRunOut_inputTabs_eq (idx : Lemma107Idx) (ptIn : LcRunInputPtrs) :
    lcRunInputTabs idx ptIn =
      Assn.list ptIn.cylPtr idx.cylEnc * Assn.list ptIn.linkPtr idx.linkEnc *
      Assn.list ptIn.gapPtr idx.gapEnc := rfl

private lemma lcRunOut_hostTabs_eq (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptHost : LcRunHostPtrs) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let hs := letterCrossHostDet cr rc2 rf sp
    lcRunHostTabs idx st ptHost =
      Assn.list ptHost.pDesc [ptHost.pHostEnc, hs.H.encode.length, hs.holeIdx.1] *
      Assn.list ptHost.pHostEnc hs.H.encode := rfl

private lemma lcRunOut_auxTabs_eq (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptAux : LcRunOutAuxPtrs) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let out := letterCrossOutDet idx cr rc2 sp
    lcRunOutAuxTabs idx st ptAux =
      Assn.list ptAux.pDesc
        [ptAux.pOpening, ptAux.pVout, ptAux.pEout, ptAux.pCut, ptAux.pJoin, ptAux.pSel,
          out.opening.length] *
      Assn.list ptAux.pOpening out.opening *
      Assn.list ptAux.pVout out.voutMask *
      Assn.list ptAux.pEout out.eoutMask *
      Assn.list ptAux.pCut out.cut *
      Assn.list ptAux.pJoin out.join *
      Assn.list ptAux.pSel out.sel := rfl

private lemma lcRunOut_reclaim_tail {hp pAns vEnd rem : ℕ} {out : List ℕ}
    {a1 n1 a2 n2 : ℕ} (hv : vEnd = pAns + out.length) :
    Assn.block (hp + 2) (pAns - (hp + 2)) *
      Assn.list pAns out *
      Assn.free vEnd rem *
      Assn.free a1 n1 * Assn.free a2 n2 ≤
      Assn.block (hp + 2) (pAns - (hp + 2)) *
      Assn.list pAns out *
      Assn.block (pAns + out.length) (vEnd - (pAns + out.length)) *
      Assn.free vEnd rem * Assn.gc := by
  have h0 : vEnd - (pAns + out.length) = 0 := by wr_omega
  rw [h0, Assn.block_zero, mul_one]
  have hgc : Assn.free a1 n1 * Assn.free a2 n2 ≤ Assn.gc := by
    calc Assn.free a1 n1 * Assn.free a2 n2
        ≤ Assn.gc * Assn.gc := by gcongr <;> exact lcRunOut_free_le_gc _ _
      _ = Assn.gc := Assn.gc_mul_gc
  calc Assn.block (hp + 2) (pAns - (hp + 2)) * Assn.list pAns out * Assn.free vEnd rem *
        Assn.free a1 n1 * Assn.free a2 n2
      = Assn.block (hp + 2) (pAns - (hp + 2)) * Assn.list pAns out * Assn.free vEnd rem *
        (Assn.free a1 n1 * Assn.free a2 n2) := by ac_rfl
    _ ≤ _ := by gcongr

private lemma lcRunOut_collapse_4 {p0 p1 p2 p3 n0 n1 n2 n3 : ℕ} {l0 l1 l2 l3 : List ℕ}
    (h1 : p1 = p0 + n0) (h2 : p2 = p1 + n1) (h3 : p3 = p2 + n2)
    (hl0 : l0.length = n0) (hl1 : l1.length = n1) (hl2 : l2.length = n2) (hl3 : l3.length = n3) :
    Assn.list p0 l0 * Assn.list p1 l1 * Assn.list p2 l2 * Assn.list p3 l3 ≤
      Assn.block p0 (n0 + n1 + n2 + n3) := by
  subst h1 h2 h3
  simp only [Assn.block_add, ← Nat.add_assoc]
  gcongr
  · exact Assn.list_le_block hl0
  · exact Assn.list_le_block hl1
  · exact Assn.list_le_block hl2
  · exact Assn.list_le_block hl3

private lemma lcRunOut_collapse_cyl {hc pCyl vCyl : ℕ} {cyl' : List ℕ}
    (h1 : hc + 2 ≤ pCyl) (h2 : pCyl + cyl'.length ≤ vCyl) :
    (hc ↦ pCyl) * (hc + 1 ↦ cyl'.length) *
      Assn.block (hc + 2) (pCyl - (hc + 2)) *
      Assn.list pCyl cyl' *
      Assn.block (pCyl + cyl'.length) (vCyl - (pCyl + cyl'.length)) ≤
      Assn.block hc (vCyl - hc) := by
  have h12 : (hc ↦ pCyl) * (hc + 1 ↦ cyl'.length) ≤ Assn.block hc 2 := by
    rw [show (hc ↦ pCyl) * (hc + 1 ↦ cyl'.length) = Assn.list hc [pCyl, cyl'.length] by
      simp [Assn.list]]
    exact Assn.list_le_block rfl
  have hL : Assn.list pCyl cyl' ≤ Assn.block pCyl cyl'.length := Assn.list_le_block rfl
  have htot : Assn.block hc (vCyl - hc) =
      Assn.block hc 2 * Assn.block (hc + 2) (pCyl - (hc + 2)) *
      Assn.block pCyl cyl'.length *
      Assn.block (pCyl + cyl'.length) (vCyl - (pCyl + cyl'.length)) := by
    rw [show vCyl - hc = ((2 + (pCyl - (hc + 2))) + cyl'.length) + (vCyl - (pCyl + cyl'.length)) by wr_omega]
    simp only [Assn.block_add]
    have e1 : hc + (2 + (pCyl - (hc + 2))) = pCyl := by wr_omega
    have e2 : hc + (2 + (pCyl - (hc + 2)) + cyl'.length) = pCyl + cyl'.length := by wr_omega
    rw [e1, e2]
  rw [htot]
  calc _ = ((hc ↦ pCyl) * (hc + 1 ↦ cyl'.length)) *
        Assn.block (hc + 2) (pCyl - (hc + 2)) *
        Assn.list pCyl cyl' *
        Assn.block (pCyl + cyl'.length) (vCyl - (pCyl + cyl'.length)) := by ac_rfl
    _ ≤ _ := by gcongr

private lemma lcRunOut_collapse_5blocks {p0 p1 p2 p3 p4 n0 n1 n2 n3 n4 : ℕ}
    (h1 : p1 = p0 + n0) (h2 : p2 = p1 + n1) (h3 : p3 = p2 + n2) (h4 : p4 = p3 + n3) :
    Assn.block p0 n0 * Assn.block p1 n1 * Assn.block p2 n2 *
      Assn.block p3 n3 * Assn.block p4 n4 =
      Assn.block p0 (p4 + n4 - p0) := by
  subst h1 h2 h3 h4
  rw [show p0 + n0 + n1 + n2 + n3 + n4 - p0 = n0 + n1 + n2 + n3 + n4 by wr_omega]
  simp only [Assn.block_add, ← Nat.add_assoc]

private lemma lcRunOut_in_fits_proj {idx : Lemma107Idx} {ptIn : LcRunInputPtrs} {w : ℕ}
    (h : ptIn.Fits idx w) :
    ptIn.cylPtr + idx.cylEnc.length < 2 ^ w ∧ ptIn.gapPtr + idx.n < 2 ^ w :=
  ⟨h.1, by simpa [Lemma107Idx.gapEnc] using h.2.2⟩

private lemma lcRunOut_crop_fits_proj {idx : Lemma107Idx} {ptCrop : LcRunCropPtrs} {w : ℕ}
    (h : ptCrop.Fits idx w) :
    ptCrop.pDesc + 46 < 2 ^ w ∧ ptCrop.pVMask + idx.S.graph.n < 2 ^ w ∧
    ptCrop.pEMask + idx.S.graph.m < 2 ^ w :=
  ⟨h.1, h.2.2.1, h.2.2.2.1⟩

private lemma lcRunOut_host_fits_proj {idx : Lemma107Idx} {st : LetterCrossStripOut}
    {ptHost : LcRunHostPtrs} {w : ℕ} (h : ptHost.Fits idx st w) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let hs := letterCrossHostDet cr rc2 rf sp
    ptHost.pDesc + 3 < 2 ^ w ∧ ptHost.pHostEnc + hs.H.encode.length < 2 ^ w :=
  ⟨h.1, h.2⟩

private lemma lcRunOut_aux_fits_mk {idx : Lemma107Idx} {st : LetterCrossStripOut}
    {ptAux : LcRunOutAuxPtrs} {w : ℕ}
    (h1 : ptAux.pDesc + 7 < 2 ^ w)
    (h2 : ptAux.pOpening + (letterCrossOutDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)))).opening.length < 2 ^ w)
    (h3 : ptAux.pVout + idx.S.graph.n < 2 ^ w)
    (h4 : ptAux.pEout + idx.S.graph.m < 2 ^ w)
    (h5 : ptAux.pCut + idx.n < 2 ^ w)
    (h6 : ptAux.pJoin + idx.n < 2 ^ w)
    (h7 : ptAux.pSel + idx.n < 2 ^ w) :
    ptAux.Fits idx st w :=
  ⟨h1, h2, h3, h4, h5, h6, h7⟩

private lemma lcRunOut_cylEnc_len (idx : Lemma107Idx) :
    idx.cylEnc.length = (encParts (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P)).length := rfl

private lemma lcRunOut_cjs_base_lt (idx : Lemma107Idx) {w : ℕ}
    (hCylW : idx.cylEnc.length < 2 ^ w) : 9 + 2 * idx.s < 2 ^ w := by
  have hpsL := lcRunOut_cylParts_len idx
  have heL := encParts_length (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P)
  have hce := lcRunOut_cylEnc_len idx
  wr_omega

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet letterCrossOutDet letterCrossDet

private lemma lcRunOut_cropDesc_facts (idx : Lemma107Idx) (ptCrop : LcRunCropPtrs) :
    (lcRunCropDesc idx ptCrop).length = 46 ∧
    (lcRunCropDesc idx ptCrop).getD 1 0 = ptCrop.pVMask ∧
    (lcRunCropDesc idx ptCrop).getD 2 0 = ptCrop.pEMask :=
  ⟨rfl, rfl, rfl⟩

private lemma lcRunOut_rectDesc_len (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptRect : LcRunRectPtrs) : (lcRunRectDesc idx st ptRect).length = 38 := rfl

private lemma lcRunOut_rectDesc_facts (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptRect : LcRunRectPtrs) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    (lcRunRectDesc idx st ptRect).length = 38 ∧
    (lcRunRectDesc idx st ptRect)[0]'(by rw [lcRunOut_rectDesc_len]; wr_omega) = ptRect.pZl ∧
    (lcRunRectDesc idx st ptRect)[2]'(by rw [lcRunOut_rectDesc_len]; wr_omega) = ptRect.pSelAll ∧
    (lcRunRectDesc idx st ptRect)[22]'(by rw [lcRunOut_rectDesc_len]; wr_omega) = rc2.Zl.length ∧
    (lcRunRectDesc idx st ptRect)[35]'(by rw [lcRunOut_rectDesc_len]; wr_omega) = rc2.inR.length ∧
    (lcRunRectDesc idx st ptRect)[37]'(by rw [lcRunOut_rectDesc_len]; wr_omega) = rc2.inL.length ∧
    (lcRunRectDesc idx st ptRect).getD 1 0 = ptRect.pZMask ∧
    (lcRunRectDesc idx st ptRect).getD 16 0 = ptRect.pRectVMask ∧
    (lcRunRectDesc idx st ptRect).getD 17 0 = ptRect.pRectEMask ∧
    (lcRunRectDesc idx st ptRect).getD 19 0 = ptRect.pInR ∧
    (lcRunRectDesc idx st ptRect).getD 21 0 = ptRect.pInL ∧
    (lcRunRectDesc idx st ptRect).getD 30 0 = rc2.x1 ∧
    (lcRunRectDesc idx st ptRect).getD 31 0 = rc2.xR ∧
    (lcRunRectDesc idx st ptRect).getD 32 0 = rc2.yR ∧
    (lcRunRectDesc idx st ptRect).getD 33 0 = rc2.y1 ∧
    (lcRunRectDesc idx st ptRect).getD 35 0 = rc2.inR.length ∧
    (lcRunRectDesc idx st ptRect).getD 37 0 = rc2.inL.length :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma lcRunOut_spDesc_len (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptSp : LcRunSpherePtrs) : (lcRunSphereDesc idx st ptSp).length = 75 := rfl

private lemma lcRunOut_spDesc_facts (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptSp : LcRunSpherePtrs) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    (lcRunSphereDesc idx st ptSp).length = 75 ∧
    (lcRunSphereDesc idx st ptSp)[40]'(by rw [lcRunOut_spDesc_len]; wr_omega) = ptSp.pCoreVTop ∧
    (lcRunSphereDesc idx st ptSp)[41]'(by rw [lcRunOut_spDesc_len]; wr_omega) = ptSp.pCoreETop ∧
    (lcRunSphereDesc idx st ptSp)[47]'(by rw [lcRunOut_spDesc_len]; wr_omega) = sp.inG1.length ∧
    (lcRunSphereDesc idx st ptSp)[48]'(by rw [lcRunOut_spDesc_len]; wr_omega) = sp.inG2.length ∧
    (lcRunSphereDesc idx st ptSp).getD 2 0 = ptSp.pInG1 ∧
    (lcRunSphereDesc idx st ptSp).getD 3 0 = ptSp.pInG2 ∧
    (lcRunSphereDesc idx st ptSp).getD 17 0 = ptSp.pSphLb ∧
    (lcRunSphereDesc idx st ptSp).getD 31 0 = ptSp.pDVFlat ∧
    (lcRunSphereDesc idx st ptSp).getD 32 0 = ptSp.pDVOffs ∧
    (lcRunSphereDesc idx st ptSp).getD 35 0 = ptSp.pGamFlat ∧
    (lcRunSphereDesc idx st ptSp).getD 36 0 = ptSp.pGamOffs ∧
    (lcRunSphereDesc idx st ptSp).getD 47 0 = sp.inG1.length ∧
    (lcRunSphereDesc idx st ptSp).getD 48 0 = sp.inG2.length :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma lcRunOut_markListMask_len (n : ℕ) (xs : List ℕ) :
    (markListMask n xs).length = n := by simp [markListMask]

private lemma lcRunOut_graphEdgeU_len (G : Graph) : (graphEdgeU G).length = G.m := by
  simp [graphEdgeU]

private lemma lcRunOut_graphEdgeV_len (G : Graph) : (graphEdgeV G).length = G.m := by
  simp [graphEdgeV]

private lemma lcRunOut_bandVoutMaskDet_len (n : ℕ) (a b c d : List ℕ) :
    (bandVoutMaskDet n a b c d).length = n := by simp [bandVoutMaskDet]

private lemma lcRunOut_bandEoutMaskDet_len (G : Graph) (a b c : List ℕ) :
    (bandEoutMaskDet G a b c).length = G.m := by simp [bandEoutMaskDet]

private lemma lcRunOut_bandSelDet_len (selAll : List ℕ) (n : ℕ) (h : 4 * n + 4 ≤ selAll.length) :
    (bandSelDet selAll n).length = n := by
  unfold bandSelDet; simp; wr_omega

/-! ## 3. Main Correctness Theorem (`lcRunOut_meets`) -/

attribute [local irreducible]
  cylParts encParts Lemma107Idx.cylEnc Lemma107Idx.linkEnc lpSphereWords lcSphRec
  lcRunOutSpace lcRunOutCost lcRunChildCylSpace lcRunChildCylCost letterChildCylCrossCost
  lcRunInputTabs lcRunHostTabs lcRunOutAuxTabs lcRunCropTabs lcRunRectTabs lcRunSphereTabs
  lcRunCropDesc lcRunRectDesc lcRunSphereDesc lcRunHostDesc
  markListMask csrListOffs nodeMapLabEnc
  bandVoutMaskDet bandEoutMaskDet bandSelDet graphEdgeU graphEdgeV
  Lemma107Pre LcRunValidStrip LcRunSphChordOk
  LcRunInputPtrs.Fits LcRunCropPtrs.Fits LcRunRectPtrs.Fits LcRunSpherePtrs.Fits
  LcRunHostPtrs.Fits LcRunOutAuxPtrs.Fits

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 200000 in
public theorem lcRunOut_meets {w : ℕ} {p : Program}
    {fn openP masksP topP cjsP childCylP emitP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunOut openP masksP topP cjsP childCylP emitP))
    (hOpen : Meets w p openP ((lcRunOutOpeningSpec w).withCost fun x _ =>
      lcRunOutOpeningCost x.nVerts (lcRunOutOpeningList x).length))
    (hMasks : Meets w p masksP ((lcRunOutMasksSpec w).withCost fun x _ =>
      lcRunOutMasksCost x.G.n x.G.m))
    (hTop : Meets w p topP ((lcRunOutTopMasksSpec w).withCost fun x _ =>
      lcRunOutTopMasksCost x.nVerts
        (x.dvs.getD (3 * x.n + 1) []).length (x.gam.getD (3 * x.n + 1) []).length))
    (hCJS : Meets w p cjsP ((lcRunOutCutJoinSelSpec w).withCost fun x _ =>
      lcRunOutCJSCost x.n (lcRunOutRaysSum x.rays)))
    (hChild : Meets w p childCylP ((lcRunChildCylSpec w).withCost fun x _ =>
      letterChildCylCrossCost x))
    (hEmit : Meets w p emitP ((lcRunOutEmitSpec w).withCost fun x _ =>
      lcRunOutEmitCost x.nV x.mE x.H.encode.length x.cyl'.length)) :
    Meets w p fn ((lcRunMainOutSpec w).withCost fun x _ => lcRunOutCost x.1 x.2.1) := by
  sep_enter ⟨idx, st, ptIn, ptCrop, ptRect, ptSp, ptHost, rem⟩ with
    hpre hℓ hval hchord hInF hCropF hRectF hSpF hHostF hhpW
  -- Pure facts and local abbreviations
  have hFacts := lcRunOut_facts idx st hℓ hpre hval
  wr_set G := idx.S.graph
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set hs := letterCrossHostDet cr rc2 rf sp
  wr_set out := letterCrossOutDet idx cr rc2 sp
  wr_set sphLen := (lpSphereWords (lcSphRec idx.n sp out.opening)).length
  wr_set cylSpace := lcRunChildCylSpace idx.n idx.cylEnc.length sphLen idx.n
  wr_set cylCost := lcRunChildCylCost idx.n idx.cylEnc.length sphLen idx.n
  wr_set preCyl := lcRunOutPreCylLen out.opening.length G.n G.m idx.n
  wr_set postCap := lcRunOutPostCylCap cylSpace hs.H.encode.length idx.cylEnc.length
  -- Space and cost formulas
  have hOutSpaceDef : lcRunOutSpace idx st =
      2 * cylSpace + 2 * hs.H.encode.length + 30 * idx.cylEnc.length + 10 * idx.n + 100 := by
    unfold lcRunOutSpace; rfl
  have h100W : 100 < 2 ^ w := by wr_omega
  have hOutCostDef : lcRunOutCost idx st =
      3 * cylCost + 1000 * hs.H.encode.length + 3000 * idx.cylEnc.length + 1000 * idx.n + 5000 := by
    unfold lcRunOutCost; rfl
  have hOpenEq : out.opening =
      [rc2.xR] ++ sp.inG1 ++ [rc2.y1] ++ rc2.inL ++
      [rc2.x1] ++ sp.inG2.reverse ++ [rc2.yR] ++ rc2.inR.reverse :=
    lcRunOut_opening_eq idx st
  have hOpLenEq : out.opening.length =
      4 + sp.inG1.length + rc2.inL.length + sp.inG2.length + rc2.inR.length := by
    rw [hOpenEq]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]
    wr_omega
  have hOutF := lcRunOut_out_fields idx st hFacts.hD_len (fun f hf => (hFacts.hGamTop_lt f hf).1)
  have hOF4 := hOutF.2.2.2.2
  have hVoutEq := hOutF.1; have hEoutEq := hOutF.2.1; have hCutEq := hOutF.2.2.1; have hJoinEq := hOutF.2.2.2.1
  have hSelEq := hOF4.1; have hHoleVEq := hOF4.2.1; have hHoleEEq := hOF4.2.2.1; have hCyl'Eq := hOF4.2.2.2
  clear hOF4 hOutF
  -- Extract fit bounds from ptIn, ptCrop, ptRect, ptSp, ptHost
  have ⟨hCylW, hGapW⟩ := lcRunOut_in_fits_proj hInF
  have ⟨hCropDescW, hCropVW, hCropEW⟩ := lcRunOut_crop_fits_proj hCropF
  have hRF := lcRunOut_rect_fits_proj hRectF
  have hRF4 := hRF.2.2.2.2
  have hRectDescW := hRF.1; have hZlW := hRF.2.1; have hZMaskW := hRF.2.2.1; have hSelAllW := hRF.2.2.2.1
  have hRectVW := hRF4.1; have hRectEW := hRF4.2.1; have hInRW := hRF4.2.2.1; have hInLW := hRF4.2.2.2
  clear hRF4 hRF
  have hSF := lcRunOut_sph_fits_proj hSpF
  have hSF4 := hSF.2.2.2.2; have hSF8 := hSF4.2.2.2.2
  have hSpDescW := hSF.1; have hInG1W := hSF.2.1; have hInG2W := hSF.2.2.1; have hSphLbW := hSF.2.2.2.1
  have hDVFW := hSF4.1; have hDVOW := hSF4.2.1; have hGamFW := hSF4.2.2.1; have hGamOW := hSF4.2.2.2.1
  have hCoreVW := hSF8.1; have hCoreEW := hSF8.2
  clear hSF8 hSF4 hSF
  have ⟨hHostDescW, hHostEncW⟩ := lcRunOut_host_fits_proj hHostF
  -- Cylinder part 0 and part 1 facts
  wr_set ps := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  wr_set s0 := partStart ps 0
  wr_set s1 := partStart ps 1
  have hP0_lt : 1 < idx.cylEnc.length := (lcRunOut_cyl_part0 idx).1
  have hP0_1 : idx.cylEnc[1]'hP0_lt = s0 := (lcRunOut_cyl_part0 idx).2.1
  have hP0_le : s0 + 3 ≤ idx.cylEnc.length := (lcRunOut_cyl_part0 idx).2.2.1
  have hP0_s0lt : s0 < idx.cylEnc.length := by wr_omega
  have hP0_s : idx.cylEnc[s0]'hP0_s0lt = idx.s := (lcRunOut_cyl_part0 idx).2.2.2.1
  have hP1_lt : 2 < idx.cylEnc.length := (lcRunOut_cyl_part1_graph idx).1
  have hP1_2 : idx.cylEnc[2]'hP1_lt = s1 := (lcRunOut_cyl_part1_graph idx).2.1
  have hP1_le : s1 + G.encode.length ≤ idx.cylEnc.length := (lcRunOut_cyl_part1_graph idx).2.2.1
  have hP1_slice : (idx.cylEnc.drop s1).take G.encode.length = G.encode :=
    (lcRunOut_cyl_part1_graph idx).2.2.2
  have hs11Lt : s1 + 1 < idx.cylEnc.length := (lcRunOut_cyl_n_m idx).1
  have hs1Lt : s1 < idx.cylEnc.length := by wr_omega
  have hNM_n : idx.cylEnc[s1]'hs1Lt = G.n := (lcRunOut_cyl_n_m idx).2.1
  have hNM_m : idx.cylEnc[s1 + 1]'hs11Lt = G.m := (lcRunOut_cyl_n_m idx).2.2
  -- Pre-allocation budget bound (needed for Step 1 opLen and Step 2 bump-allocation)
  have hPreCapLe : 2 + preCyl + cylSpace + postCap ≤ lcRunOutSpace idx st := by
    rw [hOutSpaceDef]
    have hsp := lcRunOut_space_budget (n := idx.n) (cylLen := idx.cylEnc.length) (sphLen := sphLen)
      (hLen := hs.H.encode.length) (cyl'Len := 0) (zlLen := 0) (bLen := 0) (vLen := 0) (eLen := 0)
      hFacts.hOp_len hFacts.hGn_le hFacts.hGm_le (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    exact hsp.2
  have hPreCapLe' : 2 + out.opening.length + 4 * G.n + 3 * G.m + 3 * idx.n + 7 +
      cylSpace + postCap ≤ lcRunOutSpace idx st := by
    dsimp only [preCyl, lcRunOutPreCylLen] at hPreCapLe
    wr_omega
  have hPreBound : hp + 2 + out.opening.length + 4 * G.n + 3 * G.m + 3 * idx.n + 7 +
      cylSpace + postCap + rem < 2 ^ w := by
    wr_omega
  clear hCropF hRectF hHostF
  -- Descriptor length and entry facts (descriptors are [local irreducible])
  obtain ⟨hCropDescL, hCropD_1, hCropD_2⟩ := lcRunOut_cropDesc_facts idx ptCrop
  have hRD := lcRunOut_rectDesc_facts idx st ptRect
  have hRD4 := hRD.2.2.2.2; have hRD8 := hRD4.2.2.2.2; have hRD12 := hRD8.2.2.2.2
  have hRectDescL := hRD.1; have hRectD_0 := hRD.2.1; have hRectD_2 := hRD.2.2.1; have hRectD_22 := hRD.2.2.2.1
  have hRectD_35 := hRD4.1; have hRectD_37 := hRD4.2.1; have hRectD_g1 := hRD4.2.2.1; have hRectD_g16 := hRD4.2.2.2.1
  have hRectD_g17 := hRD8.1; have hRectD_g19 := hRD8.2.1; have hRectD_g21 := hRD8.2.2.1; have hRectD_g30 := hRD8.2.2.2.1
  have hRectD_g31 := hRD12.1; have hRectD_g32 := hRD12.2.1; have hRectD_g33 := hRD12.2.2.1
  have hRectD_g35 := hRD12.2.2.2.1; have hRectD_g37 := hRD12.2.2.2.2
  clear hRD12 hRD8 hRD4 hRD
  have hSD := lcRunOut_spDesc_facts idx st ptSp
  have hSD4 := hSD.2.2.2.2; have hSD8 := hSD4.2.2.2.2; have hSD12 := hSD8.2.2.2.2
  have hSpDescL := hSD.1; have hSpD_40 := hSD.2.1; have hSpD_41 := hSD.2.2.1; have hSpD_47 := hSD.2.2.2.1
  have hSpD_48 := hSD4.1; have hSpD_g2 := hSD4.2.1; have hSpD_g3 := hSD4.2.2.1; have hSpD_g17 := hSD4.2.2.2.1
  have hSpD_g31 := hSD8.1; have hSpD_g32 := hSD8.2.1; have hSpD_g35 := hSD8.2.2.1; have hSpD_g36 := hSD8.2.2.2.1
  have hSpD_g47 := hSD12.1; have hSpD_g48 := hSD12.2
  clear hSD12 hSD8 hSD4 hSD
  -- Focus input, rect, and sphere tables (restriction and host are focused only around their calls)
  sep_apply (lcRunOut_inputTabs_eq idx ptIn)
  sep_apply (lcRunOutRectTabs_focus idx st ptRect)
  sep_apply (lcRunOutSphTabs_focus idx st ptSp)
  -- Step 1: read s1, nV, mE, lenR, lenL, lenG1, lenG2, opLen
  sep_step; obtain rfl : s1_1 = s1 := hs1_1.trans hP1_2
  sep_step; obtain rfl : nV = G.n := hnV.trans hNM_n
  sep_step; obtain rfl : mE = G.m := hmE.trans hNM_m
  sep_step; obtain rfl : lenR = rc2.inR.length := hlenR.trans hRectD_35
  sep_step; obtain rfl : lenL = rc2.inL.length := hlenL.trans hRectD_37
  sep_step; obtain rfl : lenG1 = sp.inG1.length := hlenG1.trans hSpD_47
  sep_step; obtain rfl : lenG2 = sp.inG2.length := hlenG2.trans hSpD_48
  sep_step; obtain rfl : opLen = out.opening.length := by wr_omega
  clear hs1_1 hnV hmE hlenR hlenL hlenG1 hlenG2 hopLen hNM_n hNM_m hRectD_35 hRectD_37 hSpD_47 hSpD_48
  -- Step 2: bump-allocate 12 pre-cylinder buffers + hpCyl over 1 hidden atom `[H2]`!
  refine se_hide_mask [] fun H2 hH2 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH2 ⊢
  iterate 13 sep_step
  refine se_unpack_idx 0 rfl hH2 ?_; clear hH2
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  wr_set pOpening := hp + 2
  wr_set pPorts := pOpening + out.opening.length
  wr_set pEdgeU := pPorts + G.n
  wr_set pEdgeV := pEdgeU + G.m
  wr_set pVout := pEdgeV + G.m
  wr_set pEout := pVout + G.n
  wr_set pTopD := pEout + G.m
  wr_set pTopNode := pTopD + G.n
  wr_set pCut := pTopNode + G.n
  wr_set pJoin := pCut + idx.n
  wr_set pSel := pJoin + idx.n
  wr_set pAuxDesc := pSel + idx.n
  wr_set hpCyl := pAuxDesc + 7
  sep_apply (lcRunOut_split_free_all hp out.opening.length G.n G.m idx.n
    cylSpace postCap rem (lcRunOutSpace idx st) hPreCapLe)
  -- Call 1: lcRunOutOpening
  wr_set openIn : LcRunOutOpenIn :=
    ⟨G.n, rc2.x1, rc2.xR, rc2.yR, rc2.y1, sp.inG1, rc2.inL, sp.inG2, rc2.inR,
      lcRunRectDesc idx st ptRect, lcRunSphereDesc idx st ptSp⟩
  have hOpenInList : lcRunOutOpeningList openIn = out.opening := hOpenEq.symm
  have hOpenInLen : (lcRunOutOpeningList openIn).length = out.opening.length :=
    congrArg List.length hOpenInList
  have hOpenInLt : ∀ v ∈ lcRunOutOpeningList openIn, v < G.n := by
    rw [hOpenInList]; exact hFacts.hOp_lt
  sep_apply (show Assn.free pOpening out.opening.length =
      Assn.free pOpening (lcRunOutOpeningList openIn).length by rw [hOpenInList])
  sep_step from openIn with hpR' hpL' hpG1' hpG2'
  obtain rfl : pR = ptRect.pInR := hpR'.symm.trans hRectD_g19
  obtain rfl : pL = ptRect.pInL := hpL'.symm.trans hRectD_g21
  obtain rfl : pG1 = ptSp.pInG1 := hpG1'.symm.trans hSpD_g2
  obtain rfl : pG2 = ptSp.pInG2 := hpG2'.symm.trans hSpD_g3
  sep_apply (show Assn.list pOpening (lcRunOutOpeningList openIn) =
      Assn.list pOpening out.opening by rw [hOpenInList])
  sep_apply (show Assn.list pPorts (markListMask G.n (lcRunOutOpeningList openIn)) =
      Assn.list pPorts (markListMask G.n out.opening) by rw [hOpenInList])
  clear hpR' hpL' hpG1' hpG2' hOpenInLt hOpenInLen hRectD_g19 hRectD_g21 hRectD_g30 hRectD_g31
    hRectD_g32 hRectD_g33 hRectD_g35 hRectD_g37 hSpD_g2 hSpD_g3 hSpD_g47 hSpD_g48
    hInG1W hInG2W hInRW hInLW
  -- Call 2: lcRunOutMasks
  sep_apply (lcRunOutCropTabs_focus idx ptCrop)
  wr_set masksIn : LcRunOutMasksIn :=
    ⟨G, idx.cylEnc, s1, lcRunCropDesc idx ptCrop, lcRunRectDesc idx st ptRect,
      cr.vMask_g, markListMask G.n rc2.Zl, rc2.rectVMask, markListMask G.n out.opening,
      cr.eMask_g, rc2.rectEMask⟩
  have hGEdges : ∀ e : Fin G.m, (G.edge e).1 < G.n ∧ (G.edge e).2 < G.n := hFacts.hG_edges
  have hvMaskL : cr.vMask_g.length = G.n := hFacts.hvMask_len
  have heMaskL : cr.eMask_g.length = G.m := hFacts.heMask_len
  have hrectVL : rc2.rectVMask.length = G.n := hFacts.hrectV_len
  have hrectEL : rc2.rectEMask.length = G.m := hFacts.hrectE_len
  have hZMaskL : (markListMask G.n rc2.Zl).length = G.n := lcRunOut_markListMask_len _ _
  have hPortsML : (markListMask G.n out.opening).length = G.n := lcRunOut_markListMask_len _ _
  have hCylS1GetD : idx.cylEnc.getD 2 0 = s1 := by
    rw [List.getD_eq_getElem _ 0 hP1_lt]; exact hP1_2
  sep_step from masksIn with hpInV' hpInE' hpZ' hpRV' hpRE'
  obtain rfl : pInV = ptCrop.pVMask := hpInV'.symm.trans hCropD_1
  obtain rfl : pInE = ptCrop.pEMask := hpInE'.symm.trans hCropD_2
  obtain rfl : pZ = ptRect.pZMask := hpZ'.symm.trans hRectD_g1
  obtain rfl : pRV = ptRect.pRectVMask := hpRV'.symm.trans hRectD_g16
  obtain rfl : pRE = ptRect.pRectEMask := hpRE'.symm.trans hRectD_g17
  subst_vars
  sep_apply (lcRunOutCropTabs_focus idx ptCrop).symm
  sep_apply (show Assn.list pVout
      (bandVoutMaskDet G.n cr.vMask_g (markListMask G.n rc2.Zl) rc2.rectVMask
        (markListMask G.n out.opening)) = Assn.list pVout out.voutMask by rw [← hVoutEq])
  sep_apply (show Assn.list pEout
      (bandEoutMaskDet G cr.eMask_g (markListMask G.n rc2.Zl) rc2.rectEMask) =
      Assn.list pEout out.eoutMask by rw [← hEoutEq])
  have hMasksRectDescL : masksIn.rectDesc.length = 38 := hRectDescL
  clear hpInV' hpInE' hpZ' hpRV' hpRE' hGEdges hvMaskL heMaskL hrectVL hrectEL hZMaskL hCylS1GetD
    hP1_lt hP1_2 hP1_le hP1_slice hCropDescL hCropD_1 hCropD_2 hCropDescW hCropVW hCropEW
    hRectD_g1 hRectD_g16 hRectD_g17 hZMaskW hRectVW hRectEW
  -- Call 3: lcRunOutTopMasks
  wr_set topIn : LcRunOutTopIn :=
    ⟨idx.n, G.n, lcRunSphereDesc idx st ptSp, sp.D.map Cycle.verts, sp.Γ, nodeMapLabEnc sp.A_sph⟩
  have hDL0 : sp.D.length = 3 * idx.n + 2 := hFacts.hD_len
  have hDL : (sp.D.map Cycle.verts).length = 3 * idx.n + 2 := by rw [List.length_map]; exact hDL0
  have hGL : sp.Γ.length = 3 * idx.n + 2 := hFacts.hGam_len
  have hDTopEq : (sp.D.map Cycle.verts).getD (3 * idx.n + 1) [] =
      (sp.D.getD (3 * idx.n + 1) ⟨[], []⟩).verts :=
    lcRunOut_dvs_getD_top sp.D (by wr_omega)
  have hDTopLt : ∀ v ∈ (sp.D.map Cycle.verts).getD (3 * idx.n + 1) [], v < G.n := by
    rw [hDTopEq]; exact hFacts.hDTop_lt
  have hSphLbL : (nodeMapLabEnc sp.A_sph).length = sp.A_sph.F := nodeMapLabEnc_length sp.A_sph
  have hTopGamSpec : ∀ f ∈ sp.Γ.getD (3 * idx.n + 1) [],
      f < (nodeMapLabEnc sp.A_sph).length ∧ (nodeMapLabEnc sp.A_sph).getD f 0 - 1 < G.n := by
    intro f hf
    obtain ⟨hfF, hvLt⟩ := hFacts.hGamTop_lt f hf
    have hfF' : f < sp.A_sph.F := hfF
    refine ⟨by wr_omega, ?_⟩
    have hget : (nodeMapLabEnc sp.A_sph).getD f 0 = sp.A_sph.labN f := by
      rw [List.getD_eq_getElem _ 0 (by wr_omega)]
      simpa [NodeMap.labN, hfF'] using nodeMapLabEnc_getElem sp.A_sph ⟨f, hfF'⟩
    rw [hget]; exact hvLt
  have hTopSphLbW : ptSp.pSphLb + topIn.sphLb.length < 2 ^ w := by
    dsimp only [topIn]; rw [hSphLbL]; exact hSphLbW
  sep_step from topIn with hpDVF' hpDVO' hpGF' hpGO' hpLb'
  obtain rfl : pDVF = ptSp.pDVFlat := hpDVF'.symm.trans hSpD_g31
  obtain rfl : pDVO = ptSp.pDVOffs := hpDVO'.symm.trans hSpD_g32
  obtain rfl : pGF = ptSp.pGamFlat := hpGF'.symm.trans hSpD_g35
  obtain rfl : pGO = ptSp.pGamOffs := hpGO'.symm.trans hSpD_g36
  obtain rfl : pLb = ptSp.pSphLb := hpLb'.symm.trans hSpD_g17
  have hTopSpDescL : topIn.spDesc.length = 75 := hSpDescL
  clear hTopSphLbW hpDVF' hpDVO' hpGF' hpGO' hpLb' hDL0 hDL hGL hDTopLt hSphLbL hTopGamSpec
    hSpD_g17 hSpD_g31 hSpD_g32 hSpD_g35 hSpD_g36 hSphLbW hDVFW hDVOW hGamFW hGamOW
  -- Call 4: lcRunOutCutJoinSel
  sep_step; obtain rfl : pSelAll = ptRect.pSelAll := hpSelAll.trans hRectD_2
  clear hpSelAll hRectD_2
  wr_set rays := List.ofFn fun k : Fin idx.n => idx.P (idx.gap k)
  wr_set rayStarts := List.ofFn fun k : Fin idx.n => partStart ps (9 + 2 * idx.s + (idx.gap k).1)
  wr_set topDMask := markListMask G.n ((sp.D.map Cycle.verts).getD (3 * idx.n + 1) [])
  wr_set topNodeMask := markListMask G.n
    ((sp.Γ.getD (3 * idx.n + 1) []).map fun f => (nodeMapLabEnc sp.A_sph).getD f 0 - 1)
  wr_set cjsIn : LcRunOutCJSIn :=
    ⟨idx.n, idx.s, s0, idx.cylEnc, idx.gapEnc, rays, rayStarts, rc2.selAll,
      markListMask G.n out.opening, topDMask, topNodeMask,
      pOpening, out.opening.length, pVout, pEout⟩
  have hSelAllL : 4 * idx.n + 4 ≤ rc2.selAll.length := hFacts.hselAll_len
  have hGapEncL : idx.gapEnc.length = idx.n := by simp [Lemma107Idx.gapEnc]
  have hRaysL : rays.length = idx.n := by simp [rays]
  have hRayStartsL : rayStarts.length = idx.n := by simp [rayStarts]
  have hTopDML : topDMask.length = G.n := lcRunOut_markListMask_len _ _
  have hTopNML : topNodeMask.length = G.n := lcRunOut_markListMask_len _ _
  have hCJSBaseW : 9 + 2 * idx.s < 2 ^ w := lcRunOut_cjs_base_lt idx (by wr_omega)
  have hCJSRaysSpec : ∀ k, k < idx.n →
      let rIdx := idx.gapEnc.getD k 0
      let pid := 9 + 2 * idx.s + rIdx
      let sR := rayStarts.getD k 0
      let P := rays.getD k ⟨[], []⟩
      pid + 2 < idx.cylEnc.length ∧
      idx.cylEnc.getD (pid + 1) 0 = sR ∧
      idx.cylEnc.getD (pid + 2) 0 = sR + P.verts.length ∧
      sR + P.verts.length ≤ idx.cylEnc.length ∧
      (idx.cylEnc.drop sR).take P.verts.length = P.verts ∧
      (∀ v ∈ P.verts, v < (markListMask G.n out.opening).length ∧
        v < topDMask.length ∧ v < topNodeMask.length) := by
    intro k hk
    have hrIdx : idx.gapEnc.getD k 0 = (idx.gap ⟨k, hk⟩).1 := by
      rw [List.getD_eq_getElem _ 0 (by simp [Lemma107Idx.gapEnc, hk])]
      simp [Lemma107Idx.gapEnc]
    have hsR : rayStarts.getD k 0 = partStart ps (9 + 2 * idx.s + (idx.gap ⟨k, hk⟩).1) := by
      rw [List.getD_eq_getElem _ 0 (by simp [rayStarts, hk])]; simp [rayStarts]
    have hP : rays.getD k ⟨[], []⟩ = idx.P (idx.gap ⟨k, hk⟩) := by
      rw [List.getD_eq_getElem _ (⟨[], []⟩ : Path) (by simp [rays, hk])]; simp [rays]
    dsimp only
    rw [hrIdx, hsR, hP]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lcRunOut_cyl_rayVerts idx (idx.gap ⟨k, hk⟩).2
    simp only [Fin.eta] at h4 h5 h6
    refine ⟨h1, ?_, ?_, by dsimp only [ps] at *; wr_omega, h6, fun v hv => ?_⟩
    · rw [List.getD_eq_getElem _ 0 (by wr_omega)]; exact h2
    · rw [List.getD_eq_getElem _ 0 (by wr_omega), ← h4]; exact h3
    · have hlt : v < G.n := hFacts.hRay_lt ⟨k, hk⟩ v hv; wr_omega
  have hCylS0GetD : idx.cylEnc.getD 1 0 = s0 := by
    rw [List.getD_eq_getElem _ 0 hP0_lt]; exact hP0_1
  have hCylScylGetD : idx.cylEnc.getD s0 0 = idx.s := by
    rw [List.getD_eq_getElem _ 0 hP0_s0lt]; exact hP0_s
  have hCJSPortsW : pPorts + cjsIn.portsMask.length < 2 ^ w := by dsimp only [cjsIn]; wr_omega
  have hCJSTopDW : pTopD + cjsIn.topDMask.length < 2 ^ w := by dsimp only [cjsIn]; wr_omega
  have hCJSTopNodeW : pTopNode + cjsIn.topNodeMask.length < 2 ^ w := by dsimp only [cjsIn]; wr_omega
  sep_step from cjsIn
  clear hCJSPortsW hCJSTopDW hCJSTopNodeW hSelAllL hGapEncL hRaysL hRayStartsL hCJSBaseW
    hCJSRaysSpec hCylS0GetD hCylScylGetD hP0_lt hP0_1 hP0_le hP0_s0lt hP0_s hSelAllW hGapW hCylW
  -- Recombine sphere tabs and input tabs + aux tabs for Call 5 (letterChildCylCross)
  wr_set ptAux : LcRunOutAuxPtrs :=
    ⟨pAuxDesc, pOpening, pVout, pEout, pCut, pJoin, pSel⟩
  have hAuxFits : ptAux.Fits idx st w :=
    lcRunOut_aux_fits_mk
      (by dsimp only [ptAux]; wr_omega)
      (by change pOpening + out.opening.length < 2 ^ w; wr_omega)
      (by change pVout + G.n < 2 ^ w; wr_omega)
      (by change pEout + G.m < 2 ^ w; wr_omega)
      (by dsimp only [ptAux]; wr_omega)
      (by dsimp only [ptAux]; wr_omega)
      (by dsimp only [ptAux]; wr_omega)
  sep_apply (lcRunOut_inputTabs_eq idx ptIn).symm
  sep_apply (lcRunOutSphTabs_focus idx st ptSp).symm
  sep_apply (show Assn.list pAuxDesc [pOpening, pVout, pEout, pCut, pJoin, pSel, out.opening.length] *
      Assn.list pOpening out.opening *
      Assn.list pVout out.voutMask *
      Assn.list pEout out.eoutMask *
      Assn.list pCut (lcRunOutCutsList cjsIn) *
      Assn.list pJoin (lcRunOutJoinsList cjsIn) *
      Assn.list pSel (bandSelDet rc2.selAll idx.n) = lcRunOutAuxTabs idx st ptAux by
    rw [← hSelEq]
    have hc : lcRunOutCutsList cjsIn = out.cut := hCutEq.symm
    have hj : lcRunOutJoinsList cjsIn = out.join := hJoinEq.symm
    rw [hc, hj]
    exact (lcRunOut_auxTabs_eq idx st ptAux).symm)
  -- Call 5: letterChildCylCross
  have hChildHpW : hpCyl +
      lcRunChildCylSpace idx.n idx.cylEnc.length
        (lpSphereWords (lcSphRec idx.n sp out.opening)).length idx.n +
      (postCap + rem) < 2 ^ w := by
    change hpCyl + cylSpace + (postCap + rem) < 2 ^ w; wr_omega
  sep_step from (idx, st, ptIn, ptSp, ptAux, postCap + rem)
  clear hChildHpW
  have hCylP1 : hpCyl + 2 ≤ pCyl := by assumption
  have hCylP2 : pCyl + (letterCrossDet idx st).cyl'.length ≤ vCyl := by assumption
  have hCylVLe' : vCyl ≤ hpCyl + cylSpace := by assumption
  -- Focus sphere tabs for emit and split aux tabs back out
  sep_apply (lcRunOutSphTabs_focus_emit idx st ptSp)
  sep_apply (lcRunOut_auxTabs_eq idx st ptAux)
  -- Read pCoreV, pCoreE, pZl, lenZl
  sep_step; obtain rfl : pCoreV = ptSp.pCoreVTop := hpCoreV.trans hSpD_40
  sep_step; obtain rfl : pCoreE = ptSp.pCoreETop := hpCoreE.trans hSpD_41
  sep_step; obtain rfl : pZl = ptRect.pZl := hpZl.trans hRectD_0
  sep_step; obtain rfl : lenZl = rc2.Zl.length := hlenZl.trans hRectD_22
  clear hpCoreV hpCoreE hpZl hlenZl hSpD_40 hSpD_41 hRectD_0 hRectD_22
  -- Call 6: lcRunOutEmit
  have hCoreVL : sp.coreVTop.length = G.n := hFacts.hcoreV_len
  have hCoreEL : sp.coreETop.length = G.m := hFacts.hcoreE_len
  have hVoutML : out.voutMask.length = G.n := by rw [hVoutEq]; exact lcRunOut_bandVoutMaskDet_len ..
  have hEoutML : out.eoutMask.length = G.m := by rw [hEoutEq]; exact lcRunOut_bandEoutMaskDet_len ..
  have hZlLenLe : rc2.Zl.length ≤ G.n := hFacts.hZl_len
  wr_set emitIn : LcRunOutEmitIn :=
    ⟨G.n, G.m, sp.coreVTop, out.voutMask, sp.coreETop, out.eoutMask, rc2.Zl,
      hs.H, hs.holeIdx, (letterCrossDet idx st).cyl', ptHost.pHostEnc, pCyl⟩
  have hEmitOutEq : lcRunOutEmitOut emitIn = (letterCrossDet idx st).answerWords := by
    have hAw := lcRunOut_answerWords_eq idx st
    dsimp only [lcRunOutEmitOut, lcRunOutEmitB, lcRunOutEmitVh, lcRunOutEmitEh, emitIn]
    rw [← hHoleVEq, ← hHoleEEq, hCyl'Eq, hAw]
  have hCyl'LenLe : (letterCrossDet idx st).cyl'.length ≤ cylSpace := by wr_omega
  have hEmitSpLe : lcRunOutEmitSpace emitIn ≤ postCap := by
    have hVhLe : (lcRunOutEmitVh emitIn).length ≤ G.n := lcRunOut_ascCompact_len_le G.n _
    have hEhLe : (lcRunOutEmitEh emitIn).length ≤ G.m := lcRunOut_ascCompact_len_le G.m _
    have hBLe : (lcRunOutEmitB emitIn).encode.length ≤
        hs.H.encode.length + (lcRunOutEmitVh emitIn).length + (lcRunOutEmitEh emitIn).length :=
      lcRunOut_fillHost_len_le hs.H hs.holeIdx _ _
    have hOutL := lcRunOut_encParts5_length rc2.Zl (lcRunOutEmitB emitIn).encode
      (lcRunOutEmitVh emitIn) (lcRunOutEmitEh emitIn) (letterCrossDet idx st).cyl'
    have hsp := lcRunOut_space_budget (n := idx.n) hFacts.hOp_len hFacts.hGn_le hFacts.hGm_le
      hFacts.hZl_len hVhLe hEhLe hBLe hCyl'LenLe
    dsimp only [lcRunOutEmitSpace, lcRunOutEmitPreLen, lcRunOutEmitOut, emitIn] at hOutL ⊢
    rw [hOutL]
    exact hsp.1
  have hEmitSpW : vCyl + lcRunOutEmitSpace emitIn < 2 ^ w := by wr_omega
  have hCylEncW : pCyl + (letterCrossDet idx st).cyl'.length < 2 ^ w := by wr_omega
  sep_apply (lcRunOut_hostTabs_eq idx st ptHost)
  sep_apply (lcRunOut_split_free_post vCyl (lcRunOutEmitSpace emitIn) postCap rem hEmitSpLe)
  sep_step from emitIn
  -- Recombine remaining immutable tables and collapse work blocks in 4-to-5-atom chunks
  sep_apply (lcRunOutRectTabs_focus idx st ptRect).symm
  sep_apply (lcRunOutSphTabs_focus_emit idx st ptSp).symm
  sep_apply (lcRunOut_hostTabs_eq idx st ptHost).symm
  have hEdgeUL : (graphEdgeU G).length = G.m := lcRunOut_graphEdgeU_len G
  have hEdgeVL : (graphEdgeV G).length = G.m := lcRunOut_graphEdgeV_len G
  have hCutML : out.cut.length = idx.n := by rw [hCutEq]; simp [rays]
  have hJoinML : out.join.length = idx.n := by rw [hJoinEq]; simp [rays]
  have hSelML : out.sel.length = idx.n := by
    rw [hSelEq]; exact lcRunOut_bandSelDet_len _ _ hFacts.hselAll_len
  sep_apply (lcRunOut_collapse_4 (p0 := pOpening) (p1 := pPorts) (p2 := pEdgeU) (p3 := pEdgeV)
    (n0 := out.opening.length) (n1 := G.n) (n2 := G.m) (n3 := G.m)
    rfl rfl rfl rfl hPortsML hEdgeUL hEdgeVL)
  sep_apply (lcRunOut_collapse_4 (p0 := pVout) (p1 := pEout) (p2 := pTopD) (p3 := pTopNode)
    (n0 := G.n) (n1 := G.m) (n2 := G.n) (n3 := G.n)
    rfl rfl rfl hVoutML hEoutML hTopDML hTopNML)
  sep_apply (lcRunOut_collapse_4 (p0 := pCut) (p1 := pJoin) (p2 := pSel) (p3 := pAuxDesc)
    (n0 := idx.n) (n1 := idx.n) (n2 := idx.n) (n3 := 7)
    rfl rfl rfl hCutML hJoinML hSelML rfl)
  sep_apply (lcRunOut_collapse_cyl (hc := hpCyl) (pCyl := pCyl) (vCyl := vCyl)
    (cyl' := (letterCrossDet idx st).cyl') hCylP1 hCylP2)
  sep_apply (lcRunOut_collapse_5blocks
    (p0 := pOpening) (p1 := pVout) (p2 := pCut) (p3 := hpCyl) (p4 := vCyl)
    (n0 := out.opening.length + G.n + G.m + G.m) (n1 := G.n + G.m + G.n + G.n)
    (n2 := idx.n + idx.n + idx.n + 7) (n3 := vCyl - hpCyl) (n4 := lcRunOutEmitPreLen emitIn)
    (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega))
  sep_apply (show Assn.list (vCyl + lcRunOutEmitPreLen emitIn) (lcRunOutEmitOut emitIn) =
      Assn.list (vCyl + lcRunOutEmitPreLen emitIn) (letterCrossDet idx st).answerWords by
    rw [hEmitOutEq])
  sep_apply (show (hp + 1 ↦ (lcRunOutEmitOut emitIn).length) =
      (hp + 1 ↦ (letterCrossDet idx st).answerWords.length) by
    rw [hEmitOutEq])
  sep_apply (show Assn.free (vCyl + lcRunOutEmitSpace emitIn) rem =
      Assn.free vEnd rem by
    congr 1; dsimp only [lcRunOutEmitSpace]; wr_omega)
  sep_apply (lcRunOut_reclaim_tail (hp := hp) (pAns := vCyl + lcRunOutEmitPreLen emitIn)
    (vEnd := vEnd) (rem := rem) (out := (letterCrossDet idx st).answerWords)
    (by rw [← hEmitOutEq]; wr_omega))
  -- Total cost bound
  have hRaysSumLe : lcRunOutRaysSum rays ≤ idx.cylEnc.length := by
    have hsum := lcRunOut_gapRays_sum_le idx hFacts.hGap_mono
    have heq : lcRunOutRaysSum rays =
        ((List.finRange idx.n).map fun k => (idx.P (idx.gap k)).verts.length).sum := by
      simp [lcRunOutRaysSum, rays, List.ofFn_eq_map]; rfl
    wr_omega
  have hOpLenLe : out.opening.length ≤ G.n := hFacts.hOp_len
  have hGnLe : G.n ≤ idx.cylEnc.length := hFacts.hGn_le
  have hGmLe : G.m ≤ idx.cylEnc.length := hFacts.hGm_le
  have hDTopLenLe : ((sp.D.map Cycle.verts).getD (3 * idx.n + 1) []).length ≤ sphLen := by
    rw [hDTopEq]; exact hFacts.hDTop_len_le
  have hGamTopLenLe : (sp.Γ.getD (3 * idx.n + 1) []).length ≤ sphLen := hFacts.hGamTop_len_le
  have hCostB := lcRunOut_cost_budget (n := idx.n) (cylLen := idx.cylEnc.length) (sphLen := sphLen)
    (hLen := hs.H.encode.length) hOpLenLe hGnLe hGmLe hDTopLenLe hGamTopLenLe hRaysSumLe hCyl'LenLe
  have hChildCostEq : letterChildCylCrossCost (idx, st, ptIn, ptSp, ptAux, postCap + rem) =
      cylCost := by
    unfold letterChildCylCrossCost; rfl
  sep_run
  · rw [hOutCostDef, hChildCostEq, hOpenInList]
    dsimp only [openIn, masksIn, topIn, cjsIn, emitIn]
    wr_omega
  · dsimp only [lcRunOutEmitSpace] at hEmitSpLe
    wr_omega
  · rw [← hEmitOutEq]
    wr_omega

/-! ## 4. Module Verification (`lcRunOutMod_meets`) -/

public section

theorem lcRunOutMod_noRand : lcRunOutMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

theorem lcRunOutMod_names_nodup : lcRunOutMod.names.Nodup := by
  decide

/-- **Stage (f) crosscap module theorem (`lcRunOutMod_meets`):** matches the Stage (f) hypothesis
of `bandLetterCrossMod_closed`. -/
theorem lcRunOutMod_meets (w : ℕ) (p : Program) (idx idxBase : String → ℕ)
    (hpl : lcRunOutMod.Placed p idx)
    (hBase : bandLetterCrossMod.Placed p idxBase)
    (hExt : ∀ s, s ∉ lcRunOutMod.names → s ≠ "lcRunOut" → idx s = idxBase s)
    (hCore : Meets w p (idxBase "l107ChildCylCore") (l107ChildCylCoreSpec w)) :
    Meets w p (idx "lcRunOut")
      ((lcRunMainOutSpec w).withCost fun x _ => lcRunOutCost x.1 x.2.1) := by
  by_cases hw1 : 1 < 2 ^ w
  · have hBL := bandLetterCrossMod_sub_placed hBase (m := bandLayersMod) (by mem_step)
    have hBC := bandLetterCrossMod_sub_placed hBase (m := bandCropMod) (by mem_step)
    have hGH := bandLetterCrossMod_sub_placed hBase (m := lcGlueHostMod) (by mem_step)
    have hLB := bandLetterCrossMod_sub_placed hBase (m := bandLetterBuildMod) (by mem_step)
    have hOutMasks : Meets w p (idx "bandOutMasks")
        ((layerOutMasksSpec w).withCost fun x _ => 110 * x.G.n + 130 * x.G.m + 60) := by
      rw [hExt "bandOutMasks" (by decide) (by decide)]
      exact layerOutMasks_meets (get_proc hBL "bandOutMasks")
    have hCut : Meets w p (idx "bandCut")
        ((layerFindCutSpec w).withCost fun x _ => 80 * x.1.verts.length + 50) := by
      rw [hExt "bandCut" (by decide) (by decide)]
      exact layerFindCut_meets (get_proc hBL "bandCut")
    have hJoin : Meets w p (idx "bandJoin")
        ((layerFindJoinSpec w).withCost fun x _ => 80 * x.2.1 + 50) := by
      rw [hExt "bandJoin" (by decide) (by decide)]
      exact layerFindJoin_meets (get_proc hBL "bandJoin")
    have hSel : Meets w p (idx "bandSel")
        ((layerSliceSelSpec w).withCost fun x _ => 50 * x.2 + 40) := by
      rw [hExt "bandSel" (by decide) (by decide)]
      exact layerSliceSel_meets (get_proc hBL "bandSel")
    have hHL : Meets w p (idx "lcBuildHoleLists")
        ((lcBuildHoleListsSpec w).withCost fun x _ => lcBuildHoleListsCost x.n x.m) := by
      rw [hExt "lcBuildHoleLists" (by decide) (by decide)]
      exact lcGlueHostMod_buildHoleLists_meets hw1 hGH hBC
    have hLBm := bandLetterBuildMod_meets (w := w) hLB
    have hFH : Meets w p (idx "lb.fillHostHole")
        ((lbFillHostHoleSpec w).withCost fun x _ =>
          lbFillHostHoleCost x.H.encode.length x.Vh.length x.Eh.length) := by
      rw [hExt "lb.fillHostHole" (by decide) (by decide)]
      exact hLBm.2.2.1
    have hE5 : Meets w p (idx "lb.emitEncParts5")
        ((lbEmitEncParts5Spec w).withCost fun x _ =>
          lbEmitEncParts5Cost x.W0.length x.W1.length x.W2.length x.W3.length x.W4.length) := by
      rw [hExt "lb.emitEncParts5" (by decide) (by decide)]
      exact hLBm.2.2.2
    have hChild : Meets w p (idx "letterChildCylCross")
        ((lcRunChildCylSpec w).withCost fun x _ => letterChildCylCrossCost x) := by
      rw [hExt "letterChildCylCross" (by decide) (by decide)]
      exact bandLetterCrossMod_childCyl_meets hBase hCore
    have hOpen := lcRunOutOpening_meets (w := w) (get_proc hpl "lcRunOutOpening")
    have hMasks := lcRunOutMasks_meets (get_proc hpl "lcRunOutMasks") hOutMasks
    have hTop := lcRunOutTopMasks_meets (w := w) (get_proc hpl "lcRunOutTopMasks")
    have hCJS := lcRunOutCutJoinSel_meets (get_proc hpl "lcRunOutCutJoinSel") hCut hJoin hSel
    have hEmit := lcRunOutEmit_meets (get_proc hpl "lcRunOutEmit") hHL hFH hE5
    exact lcRunOut_meets (get_proc hpl "lcRunOut")
      hOpen hMasks hTop hCJS hChild hEmit
  · have hproc := get_proc hpl "lcRunOut"
    sep_enter ⟨idx0, st0, ptIn0, ptCrop0, ptRect0, ptSp0, ptHost0, rem0⟩ with
      _ _ _ _ _ _ _ _ _ hhpW
    exfalso
    unfold lcRunOutSpace at hhpW
    dsimp only at hhpW
    wr_omega

end

end MinorDecomp
