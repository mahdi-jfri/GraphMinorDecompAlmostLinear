module

public import MinorDecomp.Dyn.WramDynAddEdgeMath
public import MinorDecomp.Dyn.WramPlaceEdgeH
public import MinorDecomp.Dyn.WramDynDelEdge

import MinorDecomp.Dyn.WramSepHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Fast Path of Edge Insertion (`dynAddEdgeFast`)

Implements and verifies `dynAddEdgeFast (checkP placeP pathP clRebP witRebP : ℕ) (b, u, v)`, the
shared-bag fast path of `dynAddEdge`, reusing `dynDualRebTail_se` from `WramDynDelEdge.lean`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Procedure and Specification -/

section DynAddEdgeFastDef

/-- Deterministic fast-path edge insertion procedure `dynAddEdgeFast (b, u, v)`.
Returns `1` after updating `edgeMat[x]` and rebuilding closure/witness automata along the root path
if `u` and `v` share a bag, or `0` leaving memory unchanged otherwise. -/
wram_def dynAddEdgeFast (checkP placeP pathP clRebP witRebP : ℕ) (b, u, v) {
  n := mem[b]
  ell := mem[b + 3]
  bCap := mem[b + 4]
  cap := mem[b + 6]
  sCl := mem[b + 12]
  sWit := mem[b + 13]
  pPar := mem[b + 15]
  pLeft := mem[b + 16]
  pRight := mem[b + 17]
  pBagLen := mem[b + 18]
  pBag := mem[b + 19]
  pEdges := mem[b + 20]
  pHeight := mem[b + 22]
  pSize := mem[b + 23]
  pCmp := mem[b + 24]
  pTop := mem[b + 25]
  pClState := mem[b + 26]
  pWitState := mem[b + 27]
  pClCtx := mem[b + 28]
  pWitCtx := mem[b + 29]
  pScr := mem[b + 33]
  x := checkP(pTop, pHeight, pBagLen, pBag, bCap, u, v)
  if x == 1 {
    x := placeP(pTop, pHeight, pBagLen, pBag, pEdges, bCap, u, v)
    z := n + cap
    pOrder := pScr + z
    pOrder := pOrder + z
    pathLen := pathP(pPar, pOrder, cap, x)
    pAutScr := pOrder + cap
    _r1 := clRebP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pClState,
                  pOrder, pathLen, cap, ell, sCl, pClCtx, pAutScr)
    _r2 := witRebP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pWitState,
                   pOrder, pathLen, cap, ell, sWit, pWitCtx, pAutScr)
    return 1
  } else {
    return 0
  }
}

/-- Named input bundle for `dynAddEdgeFastOpSpec`. -/
structure DynAddEdgeFastIn (numColors : ℕ) where
  m : ℕ
  hp : ℕ
  b : ℕ
  h : DynHdr
  a : DynTDArrays
  s : ColoredGraph numColors
  D : AnnotatedTD (Fin m)
  nid : Fin m → ℕ
  u : ℕ
  v : ℕ
  hu : u < s.n
  hv : v < s.n
  hne : u ≠ v

/-- Layer-2 operation specification of `dynAddEdgeFast` in the `dynRep` memory form. -/
noncomputable def dynAddEdgeFastOpSpec (ws M k numColors : ℕ) (φ : MSO2Formula numColors) :
    Spec (DynAddEdgeFastIn numColors) where
  pre := fun d args =>
    ⌜args = [d.b, d.u, d.v] ∧
      s(d.u, d.v) ∉ d.s.edges ∧
      DynTDCoreValid M k φ d.h d.a d.s d.D d.nid ∧
      d.m < leanShrinkThreshLin M k d.s.n ∧
      d.D.tree.height d.D.tree.root < leanHeightLimitLin M k d.s.n ∧
      dynScrZeroWords d.h + dynDelEdgeScrWords M k d.s.n ≤ d.h.scrSize ∧
      d.hp + dynOpsWsBound M k numColors φ d.s.n < 2 ^ ws⌝ *
    DynTDCoreHeap d.b d.h d.a d.s φ *
    Assn.list d.h.pScr (List.replicate (dynScrZeroWords d.h) 0) *
    Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h)
  post := fun d args r =>
    ⨆ (h' : DynHdr) (a' : DynTDArrays) (D' : AnnotatedTD (Fin d.m)),
      ⌜args = [d.b, d.u, d.v] ∧
        ((r = 1 ∧ (∃ t : Fin d.m, d.u ∈ d.D.bag t ∧ d.v ∈ d.D.bag t) ∧
          h'.FixedEq d.h ∧
          DynTDCoreValid M k φ h' a' (d.s.addEdge d.hu d.hv d.hne) D' d.nid ∧
          D'.toRootedTD = d.D.toRootedTD ∧
          d.m < leanShrinkThreshLin M k (d.s.addEdge d.hu d.hv d.hne).n ∧
          D'.tree.height D'.tree.root < leanHeightLimitLin M k (d.s.addEdge d.hu d.hv d.hne).n) ∨
         (r = 0 ∧ ¬ (∃ t : Fin d.m, d.u ∈ d.D.bag t ∧ d.v ∈ d.D.bag t) ∧
          h' = d.h ∧ a' = d.a ∧ D' = d.D))⌝ *
      DynTDCoreHeap d.b h' a' (if r = 1 then d.s.addEdge d.hu d.hv d.hne else d.s) φ *
      Assn.list h'.pScr (List.replicate (dynScrZeroWords h') 0) *
      Assn.block (h'.pScr + dynScrZeroWords h') (h'.scrSize - dynScrZeroWords h')

end DynAddEdgeFastDef

/-! ## Section 2: Helpers and Main Verification Theorem (`dynAddEdgeFast_meets`) -/

section DynAddEdgeFastProof

private lemma dynTop_getD_eq {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid) {u : ℕ} (hu : u < s.n) :
    a.top.getD u 0 = nid (D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)) := by
  have htop_len : a.top.length = s.n := hv.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.1
  have h1 := hv.clRep.top_eq u hu; dsimp only [DynTDArrays.toClFlatTD] at h1
  rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1 ⊢; exact h1

private lemma dynCheckAns_eq_one_iff {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid) {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) :
    let tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
    let tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
    let ans := if a.height.getD (a.top.getD v 0) 0 < a.height.getD (a.top.getD u 0) 0
               then (if u ∈ D.bag tv then 1 else 0)
               else (if v ∈ D.bag tu then 1 else 0)
    (ans = 1 ↔ ∃ t : Fin m, u ∈ D.bag t ∧ v ∈ D.bag t) ∧ (ans = 0 ∨ ans = 1) := by
  intro tu tv ans
  have hans_eq : ans =
      if D.tree.height tv < D.tree.height tu
      then (if u ∈ D.bag tv then 1 else 0)
      else (if v ∈ D.bag tu then 1 else 0) := by
    have hhu := hv.clRep.height_eq tu
    have hhv := hv.clRep.height_eq tv
    dsimp only [DynTDArrays.toClFlatTD] at hhu hhv
    dsimp only [ans]
    rw [dynTop_getD_eq hv hu, dynTop_getD_eq hv hv_lt, hhu, hhv]
  constructor
  · rw [hans_eq, dynSharedBag_iff_height hv.isAnn.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv_lt)]
    change (if D.tree.height tv < D.tree.height tu then (if u ∈ D.bag tv then 1 else 0)
        else (if v ∈ D.bag tu then 1 else 0)) = 1 ↔
      if D.tree.height tv < D.tree.height tu then u ∈ D.bag tv else v ∈ D.bag tu
    split_ifs <;> simp_all
  · rw [hans_eq]; split_ifs <;> simp

private lemma dynPlaceEdgeHNode_eq_addEdgeHNode {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid) {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) (H : FinGraph) :
    let placeIn : TdPlaceEdgeHIn := {
      cap := h.cap, n := s.n, B := h.B, u := u, v := v,
      topList := a.top, heightList := a.height, blList := a.bagLen,
      bagFlat := a.bag, edgesFlat := a.edges, H := H }
    tdPlaceEdgeHNode placeIn =
      nid (dynAddEdgeHNode hv.isAnn.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv_lt)) := by
  intro placeIn
  wr_set tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
  wr_set tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
  have hhu := hv.clRep.height_eq tu
  have hhv := hv.clRep.height_eq tv
  dsimp only [DynTDArrays.toClFlatTD] at hhu hhv
  unfold tdPlaceEdgeHNode dynAddEdgeHNode; dsimp only [placeIn]
  rw [dynTop_getD_eq hv hu, dynTop_getD_eq hv hv_lt, hhu, hhv]
  split_ifs <;> rfl

private def dynAddFastBodyRest {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pPar a.par * Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
  Assn.list h.pEdges a.edges * Assn.list h.pSize a.size * Assn.list h.pCmp a.cmp *
  Assn.list h.pClState a.clState * Assn.list h.pWitState a.witState *
  Assn.list h.pClCtx [h.cCl, h.ell_aut] *
  Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
    (witnessDTA (dynEllAut h.k) numColors φ)) *
  dynDelEdgeFrame h a φ

private lemma dynAddFastBody_split_chk {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) :
    dynDelEdgeBody h a s φ =
      Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag *
      Assn.list h.pHeight a.height * Assn.list h.pTop a.top *
      dynAddFastBodyRest h a s φ := by
  rw [dynDelEdgeBody_unfold]; unfold dynAddFastBodyRest; ac_rfl

private lemma dynAddFastBodyRest_unfold {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) :
    dynAddFastBodyRest h a s φ =
      Assn.list h.pPar a.par * Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
      Assn.list h.pEdges a.edges * Assn.list h.pSize a.size * Assn.list h.pCmp a.cmp *
      Assn.list h.pClState a.clState * Assn.list h.pWitState a.witState *
      Assn.list h.pClCtx [h.cCl, h.ell_aut] *
      Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
        (witnessDTA (dynEllAut h.k) numColors φ)) *
      dynDelEdgeFrame h a φ := rfl

set_option maxHeartbeats 1200000 in
/-- Exact correctness and cost bound of `dynAddEdgeFast` given verified callees `dynCheckSharedBagH`,
`tdPlaceEdgeH`, `tdPathToRootH`, `tdRebuildBottomUp` (closure), and `witTdRebuildBottomUp`
(witness). -/
theorem dynAddEdgeFast_meets {ws M k numColors : ℕ} (φ : MSO2Formula numColors)
    {prog : Program} {f checkP placeP pathP clRebP witRebP K0 K1 K2 K3 K4 : ℕ}
    (hp : prog.procs[f]? = some (dynAddEdgeFast checkP placeP pathP clRebP witRebP))
    (hchk : Meets ws prog checkP ((dynCheckSharedBagHSpec ws).withCost fun d _ => K0 * (d.B + 1)))
    (hplc : Meets ws prog placeP ((tdPlaceEdgeHSpec ws).withCost fun d _ => K1 * (d.B + 1)))
    (hpath : Meets ws prog pathP ((tdPathToRootHSpec ws).withCost fun d _ => K2 * (d.fuel + 1)))
    (hcl : Meets ws prog clRebP
      ((tdRebuildBottomUpSpec ws (fun ell => closureAutomaton (leanSmallClosureC k) ell)
        (clStateRowRep (leanSmallClosureC k)) (clAutCtxOk (leanSmallClosureC k))
        (clAutExtraPre (leanSmallClosureC k) ws)).withCost
        fun d _ => K3 * (d.order.length * (clEvalCost (leanSmallClosureC k) d.ell + d.ell + 2) + 1)))
    (hwit : ∀ (s : ColoredGraph numColors),
      Meets ws prog witRebP
        ((tdRebuildBottomUpSpec ws
          (witAutFamily (dynEllAut k) numColors s.colorMask (witnessDTA (dynEllAut k) numColors φ))
          (witStateRepFamily (dynEllAut k) s.n (witnessDTA (dynEllAut k) numColors φ).numStates)
          (witCtxOk (dynEllAut k) s.n numColors s.colorMask (witnessDTA (dynEllAut k) numColors φ))
          (witExtraPre (dynEllAut k) s.n numColors (witnessDTA (dynEllAut k) numColors φ) ws)).withCost
          fun d _ => K4 * (d.order.length *
            (witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates + d.ell + 2) + 1))) :
    Meets ws prog f ((dynAddEdgeFastOpSpec ws M k numColors φ).withCost fun d _ =>
      (K0 + K1 + K2 + K3 + K4 + 280) * dynDelEdgeCost M k numColors φ d.s.n) := by
  sep_enter d with hnotedge hvalid hm_lt hht_lt hscr_le hws_hp
  refine dyn_se_hide_Q fun Qpost hQpost => ?_
  have hu : d.u < d.s.n := d.hu
  have hv : d.v < d.s.n := d.hv
  have hne : d.u ≠ d.v := d.hne
  have hwit_s := hwit (d.s.addEdge d.hu d.hv d.hne); clear hwit
  have hM : 1 ≤ M := hvalid.one_le_M
  have hws_all := dynDelEdge_ws_facts hM hws_hp
  have hscr_pos : 0 < d.h.scrSize - dynScrZeroWords d.h := by
    have := dynCap_pos M k d.s.n; unfold dynDelEdgeScrWords at hscr_le; dsimp only at hscr_le; wr_omega
  have hbounds : d.m < leanShrinkThreshLin M k d.s.n ∧
      d.D.tree.height d.D.tree.root < leanHeightLimitLin M k d.s.n ∧
      dynScrZeroWords d.h + dynDelEdgeScrWords M k d.s.n ≤ d.h.scrSize := ⟨hm_lt, hht_lt, hscr_le⟩
  clear hws_hp hm_lt hht_lt hscr_le
  sep_apply (show Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h) =
    ⨆ scrInit : List ℕ, ⌜scrInit.length = d.h.scrSize - dynScrZeroWords d.h⌝ *
      Assn.list (d.h.pScr + dynScrZeroWords d.h) scrInit from rfl)
  sep_words
  have hpScr_end : d.h.pScr + d.h.scrSize ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5
  sep_apply (Assn.list_le_block (a := d.h.pScr + dynScrZeroWords d.h) h)
  sep_apply (dynDelEdgeHeap_hdr_split d.b d.h d.a d.s φ)
  have htoList_len : d.h.toList.length = 36 := d.h.toList_length
  sep_words
  have hb_end : d.b + 36 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5 hwords_6
  refine dyn_se_focus1 fun Fhdr hFhdr => ?_
  sep_step; have hn1 : n = d.h.n := hn; subst hn1
  sep_step; have hell1 : ell = d.h.ell_aut := hell; subst hell1
  sep_step; have hbCap1 : bCap = d.h.B := hbCap; subst hbCap1
  sep_step; have hcap1 : cap = d.h.cap := hcap; subst hcap1
  sep_step; have hsCl1 : sCl = d.h.Scl := hsCl; subst hsCl1
  sep_step; have hsWit1 : sWit = d.h.Swit := hsWit; subst hsWit1
  sep_step; have hpPar1 : pPar = d.h.pPar := hpPar; subst hpPar1
  sep_step; have hpLeft1 : pLeft = d.h.pLeft := hpLeft; subst hpLeft1
  sep_step; have hpRight1 : pRight = d.h.pRight := hpRight; subst hpRight1
  sep_step; have hpBL1 : pBagLen = d.h.pBagLen := hpBagLen; subst hpBL1
  sep_step; have hpBag1 : pBag = d.h.pBag := hpBag; subst hpBag1
  sep_step; have hpEdg1 : pEdges = d.h.pEdges := hpEdges; subst hpEdg1
  sep_step; have hpH1 : pHeight = d.h.pHeight := hpHeight; subst hpH1
  sep_step; have hpS1 : pSize = d.h.pSize := hpSize; subst hpS1
  sep_step; have hpC1 : pCmp = d.h.pCmp := hpCmp; subst hpC1
  sep_step; have hpTop1 : pTop = d.h.pTop := hpTop; subst hpTop1
  sep_step; have hpClS1 : pClState = d.h.pClState := hpClState; subst hpClS1
  sep_step; have hpWitS1 : pWitState = d.h.pWitState := hpWitState; subst hpWitS1
  sep_step; have hpClCtx1 : pClCtx = d.h.pClCtx := hpClCtx; subst hpClCtx1
  sep_step; have hpWitCtx1 : pWitCtx = d.h.pWitCtx := hpWitCtx; subst hpWitCtx1
  sep_step; have hpScr1 : pScr = d.h.pScr := hpScr; subst hpScr1
  refine dyn_se_unfocus1 hFhdr ?_
  obtain ⟨hn, hk, hnc, hell, hB, hcCl, hcap, hshT, hhL, hhC, hScl, hSwit, hQ, hMeq⟩ := hvalid.params
  obtain ⟨hm_lt, hht_lt, hscr_le⟩ := hbounds
  sep_apply (dynAddFastBody_split_chk d.h d.a d.s φ)
  wr_set tuNode := d.D.toRootedTD.topNode hvalid.isAnn.1 (Finset.mem_range.mpr d.hu)
  wr_set tvNode := d.D.toRootedTD.topNode hvalid.isAnn.1 (Finset.mem_range.mpr d.hv)
  have htop_len : d.a.top.length = d.s.n := hvalid.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.1
  have htu_eq : d.a.top.getD d.u 0 = d.nid tuNode := dynTop_getD_eq hvalid d.hu
  have htv_eq : d.a.top.getD d.v 0 = d.nid tvNode := dynTop_getD_eq hvalid d.hv
  have htu_lt : d.a.top.getD d.u 0 < d.h.cap := by rw [htu_eq]; exact hvalid.clRep.nid_lt _
  have htv_lt : d.a.top.getD d.v 0 < d.h.cap := by rw [htv_eq]; exact hvalid.clRep.nid_lt _
  have hB_pos : 1 ≤ d.h.B := by rw [hB]; have := dynBagCap_ge_19 k; wr_omega
  have hh_len : d.a.height.length = d.h.cap := hvalid.clRep.wellSized.2.2.2.2.2.2.2.1
  have hbl_len : d.a.bagLen.length = d.h.cap := hvalid.clRep.wellSized.2.2.2.2.1
  have hbag_len : d.a.bag.length = d.h.cap * d.h.B := by rw [hB]; exact hvalid.clRep.wellSized.2.2.2.2.2.1
  have hedges_len : d.a.edges.length = d.h.cap * (d.h.B * d.h.B) := by
    rw [hB]; exact hvalid.clRep.wellSized.2.2.2.2.2.2.1
  let chkIn : DynCheckSharedHIn := {
    n := d.s.n, cap := d.h.cap, B := d.h.B, u := d.u, v := d.v,
    topList := d.a.top, hList := d.a.height, blList := d.a.bagLen, bagFlat := d.a.bag,
    bagU := d.D.bag tuNode, bagV := d.D.bag tvNode }
  have hchk_cardU : chkIn.bagU.card ≤ chkIn.B := by
    dsimp only [chkIn]; rw [hB]; have := hvalid.width_le tuNode; unfold dynBagCap dynEllAut; wr_omega
  have hchk_cardV : chkIn.bagV.card ≤ chkIn.B := by
    dsimp only [chkIn]; rw [hB]; have := hvalid.width_le tvNode; unfold dynBagCap dynEllAut; wr_omega
  have hchk_blU : chkIn.blList.getD (chkIn.topList.getD chkIn.u 0) 0 = chkIn.bagU.card := by
    dsimp only [chkIn]; rw [htu_eq]; exact hvalid.clRep.bagLen_eq tuNode
  have hchk_blV : chkIn.blList.getD (chkIn.topList.getD chkIn.v 0) 0 = chkIn.bagV.card := by
    dsimp only [chkIn]; rw [htv_eq]; exact hvalid.clRep.bagLen_eq tvNode
  have hchk_bagU : flatRow chkIn.bagFlat chkIn.B (chkIn.topList.getD chkIn.u 0) = encodeBagRow chkIn.B chkIn.bagU := by
    dsimp only [chkIn]; rw [htu_eq, hB]; exact hvalid.clRep.bag_eq tuNode
  have hchk_bagV : flatRow chkIn.bagFlat chkIn.B (chkIn.topList.getD chkIn.v 0) = encodeBagRow chkIn.B chkIn.bagV := by
    dsimp only [chkIn]; rw [htv_eq, hB]; exact hvalid.clRep.bag_eq tvNode
  have hchk_ws : chkIn.n + chkIn.cap * chkIn.B + 32 < 2 ^ ws := by
    dsimp only [chkIn]; rw [hcap, hB]; exact hws_all.2.1
  sep_step from chkIn
  clear hchk_cardU hchk_cardV hchk_blU hchk_blV hchk_bagU hchk_bagV hchk_ws
  have ⟨hsh_iff, hsh_01⟩ := dynCheckAns_eq_one_iff hvalid d.hu d.hv
  have hshared_eq : x =
      (if d.a.height.getD (d.a.top.getD d.v 0) 0 < d.a.height.getD (d.a.top.getD d.u 0) 0
       then (if d.u ∈ d.D.bag tvNode then 1 else 0)
       else (if d.v ∈ d.D.bag tuNode then 1 else 0)) := hx
  sep_step -- if x == 1
  · sep_apply (dynAddFastBodyRest_unfold d.h d.a d.s φ)
    have hsh : ∃ t : Fin d.m, d.u ∈ d.D.bag t ∧ d.v ∈ d.D.bag t :=
      hsh_iff.mp (by rw [← hshared_eq]; wr_omega)
    wr_set xNode := dynAddEdgeHNode hvalid.isAnn.1 (Finset.mem_range.mpr d.hu) (Finset.mem_range.mpr d.hv)
    have hx_mem := dynAddEdgeHNode_mem_bag hvalid.isAnn.1 (Finset.mem_range.mpr d.hu) (Finset.mem_range.mpr d.hv) hsh
    let plcIn : TdPlaceEdgeHIn := {
      cap := d.h.cap, n := d.s.n, B := d.h.B, u := d.u, v := d.v,
      topList := d.a.top, heightList := d.a.height, blList := d.a.bagLen,
      bagFlat := d.a.bag, edgesFlat := d.a.edges,
      H := bagFinGraph (d.D.bag xNode) (d.D.edges xNode) }
    have hplcNode : tdPlaceEdgeHNode plcIn = d.nid xNode := dynPlaceEdgeHNode_eq_addEdgeHNode hvalid d.hu d.hv _
    have hplc_can : plcIn.H.IsCanonical := bagFinGraph_isCanonical _ _
    have hplc_card : plcIn.H.verts.card ≤ plcIn.B := by
      dsimp only [plcIn]; rw [hB]; change (d.D.bag xNode).card ≤ dynBagCap k
      have := hvalid.width_le xNode; unfold dynBagCap dynEllAut; wr_omega
    have hplc_huH : plcIn.u ∈ plcIn.H.verts := hx_mem.1
    have hplc_hvH : plcIn.v ∈ plcIn.H.verts := hx_mem.2
    have hplc_blx : plcIn.blList.getD (tdPlaceEdgeHNode plcIn) 0 = plcIn.H.verts.card := by
      dsimp only [plcIn]; rw [hplcNode, bagFinGraph_eq_mk_of_isAnnotatedTD hvalid.isAnn xNode]
      exact hvalid.clRep.bagLen_eq xNode
    have hplc_bagx : flatRow plcIn.bagFlat plcIn.B (tdPlaceEdgeHNode plcIn) = encodeBagRow plcIn.B plcIn.H.verts := by
      dsimp only [plcIn]; rw [hplcNode, hB, bagFinGraph_eq_mk_of_isAnnotatedTD hvalid.isAnn xNode]
      exact hvalid.clRep.bag_eq xNode
    have hplc_edgx : flatRow plcIn.edgesFlat (plcIn.B * plcIn.B) (tdPlaceEdgeHNode plcIn) = encodeClAdj plcIn.B plcIn.H := by
      dsimp only [plcIn]; rw [hplcNode, hB]; exact hvalid.clRep.edgeMat_eq xNode
    have hplc_ws : plcIn.cap * (plcIn.B * plcIn.B) + plcIn.n + 32 < 2 ^ ws := by
      dsimp only [plcIn]; rw [hcap, hB]; exact hws_all.1
    sep_step from plcIn
    clear hplc_can hplc_card hplc_huH hplc_hvH hplc_blx hplc_bagx hplc_edgx hplc_ws
    wr_set edges' := flatSetRow d.a.edges (d.h.B * d.h.B) (d.nid xNode)
      (encodeClAdj d.h.B ⟨d.D.bag xNode, insert s(d.u, d.v) (d.D.edges xNode)⟩) with hedges'_def
    have hedges'_eq : flatSetRow plcIn.edgesFlat (plcIn.B * plcIn.B) (tdPlaceEdgeHNode plcIn)
        (encodeClAdj plcIn.B ⟨plcIn.H.verts, insert s(plcIn.u, plcIn.v) plcIn.H.edges⟩) = edges' := by
      dsimp only [plcIn]; rw [hplcNode, bagFinGraph_eq_mk_of_isAnnotatedTD hvalid.isAnn xNode]
    sep_apply (show Assn.list d.h.pEdges
        (flatSetRow plcIn.edgesFlat (plcIn.B * plcIn.B) (tdPlaceEdgeHNode plcIn)
          (encodeClAdj plcIn.B ⟨plcIn.H.verts, insert s(plcIn.u, plcIn.v) plcIn.H.edges⟩)) =
      Assn.list d.h.pEdges edges' from congrArg _ hedges'_eq)
    wr_set D' := dynAddEdgeTD d.D xNode d.u d.v
    have hD' : D'.IsAnnotatedTD (d.s.addEdge d.hu d.hv d.hne).adj (Finset.range d.s.n) :=
      dynAddEdgeTD_isAnnotatedTD hvalid.isAnn d.hu d.hv d.hne hsh
    have hedges_len0 : d.a.edges.length = d.h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) :=
      hvalid.clRep.wellSized.2.2.2.2.2.2.1
    have hedges'_len : edges'.length = d.h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) := by
      rw [hedges'_def, hB]; exact flatSetRow_length hedges_len0 (encodeClAdj_length _ _) (hvalid.clRep.nid_lt xNode)
    have hedges'_row : ∀ w : Fin d.m,
        flatRow edges' ((dynEllAut k + 1) * (dynEllAut k + 1)) (d.nid w) =
          encodeClAdj (dynEllAut k + 1) (bagFinGraph (D'.bag w) (D'.edges w)) := fun w => by
      by_cases hwx : w = xNode
      · rw [hwx, hedges'_def, hB]; unfold dynBagCap
        rw [flatRow_flatSetRow_self hedges_len0 (encodeClAdj_length _ _) (hvalid.clRep.nid_lt xNode)]
        rw [bagFinGraph_eq_mk_of_isAnnotatedTD hD' xNode]; simp [D', dynAddEdgeTD]
      · rw [hedges'_def, hB]; unfold dynBagCap
        rw [flatRow_flatSetRow_ne hedges_len0 (encodeClAdj_length _ _)
          (hvalid.clRep.nid_lt xNode) (hvalid.clRep.nid_lt w) (fun heq => hwx (hvalid.clRep.nid_inj heq))]
        have h0 := hvalid.clRep.edgeMat_eq w; dsimp only [DynTDArrays.toClFlatTD] at h0
        simpa [D', dynAddEdgeTD, hwx] using h0
    have h1_ws : 1 < 2 ^ ws := by have := hws_all.2.2.2.2.2.2.2.2.2.2; wr_omega
    refine dyn_se_rearrange_Hs (Hs2 :=
      [Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h),
       Assn.list d.h.pPar d.a.par, Assn.list d.h.pLeft d.a.left, Assn.list d.h.pRight d.a.right,
       Assn.list d.h.pBagLen d.a.bagLen, Assn.list d.h.pBag d.a.bag, Assn.list d.h.pEdges edges',
       Assn.list d.h.pHeight d.a.height, Assn.list d.h.pSize d.a.size, Assn.list d.h.pCmp d.a.cmp,
       Assn.list d.h.pClState d.a.clState, Assn.list d.h.pWitState d.a.witState,
       Assn.list d.h.pClCtx [d.h.cCl, d.h.ell_aut],
       Assn.list d.h.pWitCtx (witCtxList (dynEllAut d.h.k) d.s.n numColors d.s.colorMask
         (witnessDTA (dynEllAut d.h.k) numColors φ)),
       Assn.list d.b d.h.toList * Assn.list d.h.pScr (List.replicate (dynScrZeroWords d.h) 0) *
         Assn.list d.h.pTop d.a.top * dynDelEdgeFrame d.h d.a φ])
      (by dsimp only [chkIn, plcIn, List.prod_cons, List.prod_nil, mul_one]; ac_rfl) ?_
    rw [hplcNode]
    refine dynDualRebTail_se φ (s' := d.s.addEdge d.hu d.hv d.hne) (D' := D') (xNode := xNode) (retVal := 1)
      hpath hcl hwit_s hvalid rfl rfl hD' rfl (fun _ => rfl) hedges'_len hedges'_row
      (fun A hsym w hna => dynRun_eq_off_path_addEdge hvalid.isAnn hvalid.isBin d.hu d.hv d.hne hsh A hsym w hna)
      hm_lt hht_lt hscr_le hpScr_end
      hws_all.2.2.1 hws_all.2.2.2.1 hws_all.2.2.2.2.1 hws_all.2.2.2.2.2.1
      hws_all.2.2.2.2.2.2.1 hws_all.2.2.2.2.2.2.2.1 hws_all.2.2.2.2.2.2.2.2.1
      hws_all.2.2.2.2.2.2.2.2.2.1 h1_ws ?_
    intro hL2 sL2 cL2 stCl stWit pathLen fuelP hpl_le hfuel_le hhL2 hsL2 hcL2 hclF hwitF hstats hcl_st hwit_st c_rem hc_rem R
    let a' : DynTDArrays :=
      { d.a with edges := edges', height := hL2, size := sL2, cmp := cL2, clState := stCl, witState := stWit }
    have hvalid' : DynTDCoreValid M k φ d.h a' (d.s.addEdge d.hu d.hv d.hne) D' d.nid :=
      dynAddEdgeFast_coreValid hvalid d.hu d.hv d.hne hsh hhL2 hsL2 hcL2 hclF hwitF hstats hcl_st hwit_st
    have hcost_nat : K0 * (d.h.B + 1) + K1 * (d.h.B + 1) + K2 * (fuelP + 1) +
        K3 * (pathLen * (clEvalCost (leanSmallClosureC k) (dynEllAut k) + dynEllAut k + 2) + 1) +
        K4 * (pathLen * (witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates + dynEllAut k + 2) + 1) + 280 ≤
        (K0 + K1 + K2 + K3 + K4 + 280) * dynDelEdgeCost M k numColors φ d.s.n := by
      have h1 := dynEdgeMut_cost_bound (K0 := K0) (K1 := K1) (K2 := K2) (K3 := K3) (K4 := K4) (c0 := 280)
        (M := M) (k := k) (numColors := numColors) (n := d.s.n) (φ := φ) hpl_le
      have hf2 : K2 * (fuelP + 1) ≤ K2 * (leanHeightLimitLin M k d.s.n + 2) := Nat.mul_le_mul_left K2 (by wr_omega)
      rw [hB]; wr_omega
    subst hQpost
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of d.h (Assn.le_iSup_of a' (Assn.le_iSup_of D' le_rfl))) le_rfl)
    refine Assn.mul_le_mul_of_le ?_ (Assn.credits_le_gc ?_)
    · conv_rhs => rw [mul_assoc, mul_assoc]
      refine Assn.le_pure_mul ⟨rfl, Or.inl ⟨rfl, hsh, DynHdr.FixedEq.refl d.h, hvalid', rfl, hm_lt, hht_lt⟩⟩ (le_of_eq ?_)
      rw [show (if (Outcome.returned 1).value = 1 then d.s.addEdge d.hu d.hv d.hne else d.s) =
            d.s.addEdge d.hu d.hv d.hne from rfl]
      rw [dynDelEdgeHeap_hdr_split, dynDelEdgeBody_unfold]
      rw [show dynDelEdgeFrame d.h a' φ = dynDelEdgeFrame d.h d.a φ from rfl]
      dsimp only [a']; ac_rfl
    · have hZ := Nat.cast_le (α := ℤ).mpr hcost_nat
      dsimp only [chkIn, plcIn, Expr.size] at *
      push_cast at hZ hc_rem ⊢; wr_linarith only [hZ, hc_rem]
  · have hnsh : ¬ (∃ t : Fin d.m, d.u ∈ d.D.bag t ∧ d.v ∈ d.D.bag t) := fun h => by
      have := hsh_iff.mpr h; rw [← hshared_eq] at this; wr_omega
    have hcost_Z : ((K0 * (d.h.B + 1) : ℕ) : ℤ) + 280 ≤
        (((K0 + K1 + K2 + K3 + K4 + 280) * dynDelEdgeCost M k numColors φ d.s.n : ℕ) : ℤ) := by
      rw [hB]
      exact_mod_cast le_trans (by wr_omega)
        (dynEdgeMut_cost_bound (K0 := K0) (K1 := K1) (K2 := K2) (K3 := K3) (K4 := K4) (c0 := 280)
          (M := M) (k := k) (n := d.s.n) (φ := φ) (Nat.zero_le _))
    subst hQpost
    apply SE.ret (EvalsTo.const (Nat.two_pow_pos ws)) rfl rfl
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of d.h (Assn.le_iSup_of d.a (Assn.le_iSup_of d.D le_rfl))) le_rfl)
    refine le_trans (le_of_eq (mul_comm _ _)) (Assn.mul_le_mul_of_le ?_ (Assn.credits_le_gc ?_))
    · conv_rhs => rw [mul_assoc, mul_assoc]
      refine Assn.le_pure_mul ⟨rfl, Or.inr ⟨rfl, hnsh, rfl, rfl, rfl⟩⟩ (le_of_eq ?_)
      rw [show (if (Outcome.returned 0).value = 1 then d.s.addEdge d.hu d.hv d.hne else d.s) = d.s from rfl]
      rw [dynDelEdgeHeap_hdr_split, dynAddFastBody_split_chk]
      dsimp only [chkIn, List.prod_cons, List.prod_nil, mul_one]; ac_rfl
    · dsimp only [chkIn, Expr.size]; push_cast at hcost_Z ⊢; wr_linarith only [hcost_Z]

end DynAddEdgeFastProof

end MinorDecomp.Dyn
