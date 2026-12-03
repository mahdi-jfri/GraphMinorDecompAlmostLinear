module

public import MinorDecomp.Dyn.WramDynAddEdgeMath
public import MinorDecomp.Dyn.WramPlaceEdgeH
public import MinorDecomp.Dyn.WramDynDelEdge

import MinorDecomp.Dyn.WramDynAddEdgeFastPre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Fast Path of Edge Insertion (`dynAddEdgeFast`)

Implements and verifies `dynAddEdgeFast (checkP placeP pathP clRebP witRebP : ℕ) (b, u, v)`, the
shared-bag fast path of `dynAddEdge`:

1. Loads the active pointers and scalar parameters from the 36-word `DynHdr` at `b`.
2. Calls `dynCheckSharedBagH` (`checkP`) to test whether `u` and `v` share a bag in `D`
   (`dynSharedBag_iff_height`, using cached heights without exact depths).
3. If `shared = 1`, calls `tdPlaceEdgeH` (`placeP`) to insert `{u, v}` into `edgeMat[x]` at
   `x = dynAddEdgeHNode` (`= topEdgeNode` in `s.addEdge`), `tdPathToRootH` (`pathP`) to write the
   root path into `pScr + dynScrZeroWords h`, and `tdRebuildBottomUp` (`clRebP`) +
   `witTdRebuildBottomUp` (`witRebP`) along that path, returning `1`.
4. If `shared = 0`, returns `0` immediately with memory completely unchanged.

Exports `DynAddEdgeFastIn`, `dynAddEdgeFastOpSpec`, and
`dynAddEdgeFast_meets`.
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
  shared := checkP(pTop, pHeight, pBagLen, pBag, bCap, u, v)
  if shared == 1 {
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

/-- Layer-2 operation specification of `dynAddEdgeFast` in the `dynRep` memory form:
* If `u` and `v` share a bag in `d.D`, returns `r = 1` with `h'.FixedEq d.h`, `DynTDCoreValid`
  for `d.s.addEdge d.hu d.hv d.hne` and `D'` with `D'.toRootedTD = d.D.toRootedTD`, preserving both
  steady-state thresholds and keeping the zero scratch prefix zero.
* If `u` and `v` do not share a bag in `d.D`, returns `r = 0` with memory unchanged (`h' = d.h`,
  `a' = d.a`, `D' = d.D`). -/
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

/-! ## Section 2: Main Verification Theorems (`dynAddEdgeFast_meets`) -/

section DynAddEdgeFastProof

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
  have hu : d.u < d.s.n := d.hu
  have hv : d.v < d.s.n := d.hv
  have hne : d.u ≠ d.v := d.hne
  have hwit_s := hwit (d.s.addEdge d.hu d.hv d.hne)
  clear hwit
  have hM : 1 ≤ M := hvalid.one_le_M
  have hws_all := dynAddFast_ws_facts hM hws_hp
  have hscr_pos : 0 < d.h.scrSize - dynScrZeroWords d.h := by
    have := dynCap_pos M k d.s.n
    unfold dynDelEdgeScrWords at hscr_le; dsimp only at hscr_le; wr_omega
  have hbounds : d.m < leanShrinkThreshLin M k d.s.n ∧
      d.D.tree.height d.D.tree.root < leanHeightLimitLin M k d.s.n ∧
      dynScrZeroWords d.h + dynDelEdgeScrWords M k d.s.n ≤ d.h.scrSize :=
    ⟨hm_lt, hht_lt, hscr_le⟩
  clear hws_hp hm_lt hht_lt hscr_le
  -- Extract `hpScr_end` and `hb_end` with `dynAddFastBody` folded (only 4 live atoms)
  sep_apply (show Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h) =
    ⨆ scrInit : List ℕ, ⌜scrInit.length = d.h.scrSize - dynScrZeroWords d.h⌝ *
      Assn.list (d.h.pScr + dynScrZeroWords d.h) scrInit from rfl)
  sep_words
  have hpScr_end : d.h.pScr + d.h.scrSize ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5
  sep_apply (Assn.list_le_block (a := d.h.pScr + dynScrZeroWords d.h) h)
  sep_apply (dynAddFastHeap_hdr_split d.b d.h d.a d.s φ)
  have htoList_len : d.h.toList.length = 36 := d.h.toList_length
  sep_words
  have hb_end : d.b + 36 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5 hwords_6
  -- Step through the 21 header loads with only 4 live atoms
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
  -- Unpack scalar equalities and bounds now that all header loads are done
  obtain ⟨hn, hk, hnc, hell, hB, hcCl, hcap, hshT, hhL, hhC, hScl, hSwit, hQ, hMeq⟩ := hvalid.params
  obtain ⟨hm_lt, hht_lt, hscr_le⟩ := hbounds
  -- Unfold `dynAddFastBody` for the calls
  sep_apply (dynAddFastBody_unfold d.h d.a d.s φ)
  -- Call 1: `dynCheckSharedBagH`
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
  have hchk_bagU : flatRow chkIn.bagFlat chkIn.B (chkIn.topList.getD chkIn.u 0) =
      encodeBagRow chkIn.B chkIn.bagU := by
    dsimp only [chkIn]; rw [htu_eq, hB]; exact hvalid.clRep.bag_eq tuNode
  have hchk_bagV : flatRow chkIn.bagFlat chkIn.B (chkIn.topList.getD chkIn.v 0) =
      encodeBagRow chkIn.B chkIn.bagV := by
    dsimp only [chkIn]; rw [htv_eq, hB]; exact hvalid.clRep.bag_eq tvNode
  have hchk_ws : chkIn.n + chkIn.cap * chkIn.B + 32 < 2 ^ ws := by
    dsimp only [chkIn]; rw [hcap, hB]; exact hws_all.2.1
  sep_step from chkIn
  clear hchk_cardU hchk_cardV hchk_blU hchk_blV hchk_bagU hchk_bagV hchk_ws
  have ⟨hsh_iff, hsh_01⟩ := dynCheckAns_eq_one_iff hvalid d.hu d.hv
  have hshared_eq : shared =
      (if d.a.height.getD (d.a.top.getD d.v 0) 0 < d.a.height.getD (d.a.top.getD d.u 0) 0
       then (if d.u ∈ d.D.bag tvNode then 1 else 0)
       else (if d.v ∈ d.D.bag tuNode then 1 else 0)) := hshared
  -- Branch on `shared == 1`
  sep_step
  · -- Branch 1: `shared = 1` (fast path)
    have hsh : ∃ t : Fin d.m, d.u ∈ d.D.bag t ∧ d.v ∈ d.D.bag t :=
      hsh_iff.mp (by rw [← hshared_eq]; wr_omega)
    -- Call 2: `tdPlaceEdgeH`
    wr_set xNode := dynAddEdgeHNode hvalid.isAnn.1
      (Finset.mem_range.mpr d.hu) (Finset.mem_range.mpr d.hv)
    have hx_mem := dynAddEdgeHNode_mem_bag hvalid.isAnn.1
      (Finset.mem_range.mpr d.hu) (Finset.mem_range.mpr d.hv) hsh
    let plcIn : TdPlaceEdgeHIn := {
      cap := d.h.cap, n := d.s.n, B := d.h.B, u := d.u, v := d.v,
      topList := d.a.top, heightList := d.a.height, blList := d.a.bagLen,
      bagFlat := d.a.bag, edgesFlat := d.a.edges,
      H := bagFinGraph (d.D.bag xNode) (d.D.edges xNode) }
    have hplcNode : tdPlaceEdgeHNode plcIn = d.nid xNode :=
      dynPlaceEdgeHNode_eq_addEdgeHNode hvalid d.hu d.hv _
    have hplc_can : plcIn.H.IsCanonical := bagFinGraph_isCanonical _ _
    have hplc_card : plcIn.H.verts.card ≤ plcIn.B := by
      dsimp only [plcIn]; rw [hB]; change (d.D.bag xNode).card ≤ dynBagCap k
      have := hvalid.width_le xNode; unfold dynBagCap dynEllAut; wr_omega
    have hplc_huH : plcIn.u ∈ plcIn.H.verts := hx_mem.1
    have hplc_hvH : plcIn.v ∈ plcIn.H.verts := hx_mem.2
    have hplc_blx : plcIn.blList.getD (tdPlaceEdgeHNode plcIn) 0 = plcIn.H.verts.card := by
      dsimp only [plcIn]; rw [hplcNode, bagFinGraph_eq_mk_of_isAnnotatedTD hvalid.isAnn xNode]
      exact hvalid.clRep.bagLen_eq xNode
    have hplc_bagx : flatRow plcIn.bagFlat plcIn.B (tdPlaceEdgeHNode plcIn) =
        encodeBagRow plcIn.B plcIn.H.verts := by
      dsimp only [plcIn]; rw [hplcNode, hB, bagFinGraph_eq_mk_of_isAnnotatedTD hvalid.isAnn xNode]
      exact hvalid.clRep.bag_eq xNode
    have hplc_edgx : flatRow plcIn.edgesFlat (plcIn.B * plcIn.B) (tdPlaceEdgeHNode plcIn) =
        encodeClAdj plcIn.B plcIn.H := by
      dsimp only [plcIn]; rw [hplcNode, hB]; exact hvalid.clRep.edgeMat_eq xNode
    have hplc_ws : plcIn.cap * (plcIn.B * plcIn.B) + plcIn.n + 32 < 2 ^ ws := by
      dsimp only [plcIn]; rw [hcap, hB]; exact hws_all.1
    sep_step from plcIn
    clear hplc_can hplc_card hplc_huH hplc_hvH hplc_blx hplc_bagx hplc_edgx hplc_ws
    wr_set edges' := flatSetRow d.a.edges (d.h.B * d.h.B) (d.nid xNode)
      (encodeClAdj d.h.B ⟨d.D.bag xNode, insert s(d.u, d.v) (d.D.edges xNode)⟩) with hedges'_def
    have hedges'_eq : flatSetRow plcIn.edgesFlat (plcIn.B * plcIn.B) (tdPlaceEdgeHNode plcIn)
        (encodeClAdj plcIn.B ⟨plcIn.H.verts, insert s(plcIn.u, plcIn.v) plcIn.H.edges⟩) = edges' := by
      dsimp only [plcIn]
      rw [hplcNode, bagFinGraph_eq_mk_of_isAnnotatedTD hvalid.isAnn xNode]
    sep_apply (show Assn.list d.h.pEdges
        (flatSetRow plcIn.edgesFlat (plcIn.B * plcIn.B) (tdPlaceEdgeHNode plcIn)
          (encodeClAdj plcIn.B ⟨plcIn.H.verts, insert s(plcIn.u, plcIn.v) plcIn.H.edges⟩)) =
      Assn.list d.h.pEdges edges' from congrArg _ hedges'_eq)
    -- Split scratch block: `pOrder` (len `cap`) + `pAutScr` (len `3*B + max clScr witScr`) + rest
    let nOrd := d.h.cap
    let fuelP := min d.h.heightL d.h.cap
    wr_set clScr := clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k)
    wr_set witScr := witEvalScrWords (dynEllAut k)
    let nAut := 3 * d.h.B + max clScr witScr
    have hscr_enough : nOrd + nAut ≤ d.h.scrSize - dynScrZeroWords d.h := by
      dsimp only [nOrd, nAut]; rw [hcap, hB]
      unfold dynDelEdgeScrWords at hscr_le; dsimp only at hscr_le; wr_omega
    sep_apply (dynAddFastScr_split (d.h.pScr + dynScrZeroWords d.h)
      (d.h.scrSize - dynScrZeroWords d.h) nOrd nAut hscr_enough)
    have hzero_ws : d.h.n + d.h.cap < 2 ^ ws := by rw [hn, hcap]; exact hws_all.2.2.2.2.2.2.2.2.2.1
    have hpOrd_ws : d.h.pScr + dynScrZeroWords d.h < 2 ^ ws := by
      have : 0 < d.h.scrSize - dynScrZeroWords d.h := hscr_pos; wr_omega
    have hpAut_ws : d.h.pScr + dynScrZeroWords d.h + nOrd < 2 ^ ws := by
      have h1 : 0 < nAut := by dsimp only [nAut]; wr_omega
      wr_omega
    sep_step -- z := n + cap
    have hz1 : z = d.h.n + d.h.cap := hz; subst hz1
    have hpOrd1_ws : d.h.pScr + (d.h.n + d.h.cap) < 2 ^ ws := by
      unfold dynScrZeroWords at hpOrd_ws; wr_omega
    sep_step -- pOrder := pScr + z
    have hpOrd2_ws : pOrder + (d.h.n + d.h.cap) < 2 ^ ws := by
      rw [hpOrder]; unfold dynScrZeroWords at hpOrd_ws; wr_omega
    sep_step -- pOrder := pOrder + z
    have hpOrd_eq : pOrder_1 = d.h.pScr + dynScrZeroWords d.h := by
      rw [hpOrder_1, hpOrder]; unfold dynScrZeroWords; wr_omega
    subst hpOrd_eq
    -- Call 3: `tdPathToRootH`
    let pathIn : DynPathHIn := {
      cap := d.h.cap, capOut := nOrd, fuel := fuelP, u := d.nid xNode,
      parList := d.a.par, rank := dynDepthRank d.D d.nid }
    have hpar_le : ∀ z < d.h.cap, d.a.par.getD z d.h.cap ≤ d.h.cap := by
      intro z hz
      by_cases hex : ∃ w : Fin d.m, d.nid w = z
      · rcases hex with ⟨w, rfl⟩
        have hpw := hvalid.clRep.parent_eq w
        cases hp' : d.D.tree.parent w with
        | none => rw [hp'] at hpw; change d.a.par.getD (d.nid w) d.h.cap = d.h.cap at hpw; wr_omega
        | some p =>
          rw [hp'] at hpw; change d.a.par.getD (d.nid w) d.h.cap = d.nid p at hpw
          rw [hpw]; exact le_of_lt (hvalid.clRep.nid_lt p)
      · have := (hvalid.retired_zero z hz (fun w hwe => hex ⟨w, hwe⟩)).2; wr_omega
    have hdep_le_hL : d.D.tree.depth xNode + 1 ≤ d.h.heightL := by
      have := dynDepth_succ_le_height_root d.D.tree xNode; rw [hhL]; wr_omega
    have hdep_le_cap : d.D.tree.depth xNode + 1 ≤ d.h.cap := by
      have h1 := dynDepth_succ_le_m d.D xNode
      have h2 := dynShrinkThreshLin_le_dynCap M k d.s.n
      rw [hcap]; wr_omega
    have hdep_le_fuel : d.D.tree.depth xNode + 1 ≤ fuelP := le_min hdep_le_hL hdep_le_cap
    have hrank_le : dynDepthRank d.D d.nid (d.nid xNode) + 1 ≤ fuelP := by
      rw [dynDepthRank_nid hvalid.clRep.nid_inj xNode]; exact hdep_le_fuel
    have hfuel_le_cap : fuelP ≤ nOrd := Nat.min_le_right _ _
    have hrank_dec : ∀ z < d.h.cap, d.a.par.getD z d.h.cap < d.h.cap →
        dynDepthRank d.D d.nid (d.a.par.getD z d.h.cap) < dynDepthRank d.D d.nid z :=
      dynDepthRank_dec hvalid
    have hpar_len : d.a.par.length = d.h.cap := hvalid.clRep.wellSized.2.1
    have hnid_x_lt : d.nid xNode < d.h.cap := hvalid.clRep.nid_lt xNode
    have hpath_ws : d.h.cap + nOrd + 16 < 2 ^ ws := by
      rw [show nOrd = d.h.cap from rfl, hcap]; exact hws_all.2.2.1
    sep_step from pathIn
    wr_set path := (dynNodePath d.D.tree xNode).map d.nid
    have hpath_model_eq : tdPathModel d.h.cap d.a.par fuelP (d.nid xNode) = path :=
      dynPathModel_eq_map_nid_of_fuel hvalid xNode hdep_le_fuel
    have hpath_len_eq : pathLen = path.length := by rw [hpathLen, hpath_model_eq]
    subst hpath_len_eq
    sep_apply (show Assn.list (d.h.pScr + dynScrZeroWords d.h)
        (tdPathModel pathIn.cap pathIn.parList pathIn.fuel pathIn.u) =
      Assn.list (d.h.pScr + dynScrZeroWords d.h) path from congrArg _ hpath_model_eq)
    sep_apply (show Assn.block (d.h.pScr + dynScrZeroWords d.h +
        (tdPathModel pathIn.cap pathIn.parList pathIn.fuel pathIn.u).length)
        (pathIn.capOut - (tdPathModel pathIn.cap pathIn.parList pathIn.fuel pathIn.u).length) =
      Assn.block (d.h.pScr + dynScrZeroWords d.h + path.length) (nOrd - path.length) from by
        rw [hpath_model_eq])
    sep_step -- pAutScr := pOrder + cap
    have hpAut_eq : pAutScr = d.h.pScr + dynScrZeroWords d.h + nOrd := hpAutScr
    subst hpAut_eq
    -- Set up `D' = dynAddEdgeTD d.D xNode d.u d.v`
    wr_set D' := dynAddEdgeTD d.D xNode d.u d.v
    have hD' : D'.IsAnnotatedTD (d.s.addEdge d.hu d.hv d.hne).adj (Finset.range d.s.n) :=
      dynAddEdgeTD_isAnnotatedTD hvalid.isAnn d.hu d.hv d.hne hsh
    have hbin' : D'.tree.IsBinary := hvalid.isBin
    have htree : D'.tree = d.D.tree := rfl
    have hch_eq' : ∀ w : Fin d.m,
        let l := d.a.left.getD (d.nid w) d.h.cap
        let r := d.a.right.getD (d.nid w) d.h.cap
        (l = d.h.cap → r = d.h.cap → D'.tree.children w = ∅) ∧
        (l < d.h.cap → r = d.h.cap → ∃ y : Fin d.m, d.nid y = l ∧ D'.tree.children w = {y}) ∧
        (l = d.h.cap → r < d.h.cap → ∃ z : Fin d.m, d.nid z = r ∧ D'.tree.children w = {z}) ∧
        (l < d.h.cap → r < d.h.cap → ∃ y z : Fin d.m, y ≠ z ∧ d.nid y = l ∧ d.nid z = r ∧
          D'.tree.children w = {y, z}) ∧
        l ≤ d.h.cap ∧ r ≤ d.h.cap :=
      fun w => hvalid.clRep.children_eq w
    have hbl_eq' : ∀ w : Fin d.m, d.a.bagLen.getD (d.nid w) 0 = (D'.bag w).card :=
      fun w => hvalid.clRep.bagLen_eq w
    have hbag_eq' : ∀ w : Fin d.m, flatRow d.a.bag (dynEllAut k + 1) (d.nid w) =
        encodeBagRow (dynEllAut k + 1) (D'.bag w) :=
      fun w => hvalid.clRep.bag_eq w
    have hht_eq' : ∀ w : Fin d.m, d.a.height.getD (d.nid w) 0 = D'.tree.height w :=
      fun w => hvalid.clRep.height_eq w
    have hsz_eq' : ∀ w : Fin d.m, d.a.size.getD (d.nid w) 0 = D'.tree.size w :=
      fun w => hvalid.clRep.size_eq w
    have hcmp_eq' : ∀ w : Fin d.m, d.a.cmp.getD (d.nid w) 0 = (D'.component w).card :=
      fun w => hvalid.clRep.cmpsize_eq w
    have hpath_le_hL : (dynNodePath d.D.tree xNode).length ≤ leanHeightLimitLin M k d.s.n := by
      rw [dynNodePath_length]
      have := dynDepth_succ_le_height_root d.D.tree xNode; wr_omega
    have hm_le_cap : d.m ≤ d.h.cap := by
      rw [hcap]; exact le_trans (le_of_lt hm_lt) (dynShrinkThreshLin_le_dynCap M k d.s.n)
    have hedges_len0 : d.a.edges.length = d.h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) :=
      hvalid.clRep.wellSized.2.2.2.2.2.2.1
    have hedges'_len : edges'.length = d.h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) := by
      rw [hedges'_def, hB]
      exact flatSetRow_length hedges_len0 (encodeClAdj_length _ _) (hvalid.clRep.nid_lt xNode)
    have hedges'_row : ∀ w : Fin d.m,
        flatRow edges' ((dynEllAut k + 1) * (dynEllAut k + 1)) (d.nid w) =
          encodeClAdj (dynEllAut k + 1) (bagFinGraph (D'.bag w) (D'.edges w)) := fun w => by
      by_cases hwx : w = xNode
      · rw [hwx, hedges'_def, hB]; unfold dynBagCap
        rw [flatRow_flatSetRow_self hedges_len0 (encodeClAdj_length _ _) (hvalid.clRep.nid_lt xNode)]
        rw [bagFinGraph_eq_mk_of_isAnnotatedTD hD' xNode]
        simp [D', dynAddEdgeTD]
      · rw [hedges'_def, hB]; unfold dynBagCap
        rw [flatRow_flatSetRow_ne hedges_len0 (encodeClAdj_length _ _)
          (hvalid.clRep.nid_lt xNode) (hvalid.clRep.nid_lt w) (fun heq => hwx (hvalid.clRep.nid_inj heq))]
        have hrow : flatRow d.a.edges ((dynEllAut k + 1) * (dynEllAut k + 1)) (d.nid w) =
            encodeClAdj (dynEllAut k + 1) (bagFinGraph (d.D.bag w) (d.D.edges w)) :=
          hvalid.clRep.edgeMat_eq w
        simpa [D', dynAddEdgeTD, hwx] using hrow
    have hw_ell : D'.toRootedTD.WidthAtMost (dynEllAut k) := fun w =>
      le_trans (hvalid.width_le w) (by unfold dynEllAut; wr_omega)
    -- Call 4: Closure bottom-up rebuild
    let clIn : TdRebuildIn ClosureState := {
      cap := d.h.cap, ell := dynEllAut k, S := dynScl k, scrWords := clScr,
      order := path, parList := d.a.par, leftList := d.a.left, rightList := d.a.right,
      blList := d.a.bagLen, bagFlat := d.a.bag, edgesFlat := edges',
      dyn0 := ⟨d.a.height, d.a.size, d.a.cmp, d.a.clState⟩,
      hbOf := annSlotFinGraph D' d.nid,
      qOf := dynSlotRun hD' hbin' (closureAutomaton (leanSmallClosureC k) (dynEllAut k))
        (closureAutomaton_isSymmetric _ _) d.nid,
      ctx := [d.h.cCl, d.h.ell_aut] }
    have hcl_pre : TdRebuildPre ws (fun ell => closureAutomaton (leanSmallClosureC k) ell)
        (clStateRowRep (leanSmallClosureC k)) (clAutCtxOk (leanSmallClosureC k))
        (clAutExtraPre (leanSmallClosureC k) ws) clIn := by
      refine dynPathRebuild_pre hD' hbin' hw_ell
        (fun ell => closureAutomaton (leanSmallClosureC k) ell) (closureAutomaton_isSymmetric _ _)
        (clStateRowRep (leanSmallClosureC k)) (clAutCtxOk (leanSmallClosureC k))
        (clAutExtraPre (leanSmallClosureC k) ws) xNode hm_le_cap hvalid.clRep.nid_lt hvalid.clRep.nid_inj
        hvalid.clRep.wellSized.2.1 hvalid.clRep.wellSized.2.2.1 hvalid.clRep.wellSized.2.2.2.1
        hvalid.clRep.wellSized.2.2.2.2.1 hvalid.clRep.wellSized.2.2.2.2.2.1 hedges'_len
        hvalid.clRep.wellSized.2.2.2.2.2.2.2.1 hvalid.clRep.wellSized.2.2.2.2.2.2.2.2.1
        hvalid.clRep.wellSized.2.2.2.2.2.2.2.2.2.1 hvalid.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.2
        (fun w => by have h := hvalid.clRep.parent_eq w; dsimp only [DynTDArrays.toClFlatTD] at h ⊢; rw [htree]; cases hp' : d.D.tree.parent w <;> simp only [hp'] at h ⊢ <;> exact h)
        hch_eq' hbl_eq' hbag_eq' hedges'_row hht_eq' hsz_eq' hcmp_eq'
        (fun w hna => by
          rw [dynSlotRun_nid hD' hbin' _ _ hvalid.clRep.nid_inj w]
          rw [dynRun_eq_off_path_addEdge hvalid.isAnn hvalid.isBin d.hu d.hv d.hne hsh _ _ w hna]
          exact hvalid.clRep.state_eq w)
        (by unfold clAutCtxOk; rw [hcCl, hell])
        (by dsimp only [clScr]; rw [clAutWrapScrWords_eq]; have := clMaxVerts_pos (leanSmallClosureC k) (dynEllAut k); wr_omega)
        (by
          rw [hcap]
          have h1 := hws_all.2.2.2.1
          dsimp only [clScr, dynBagCap] at h1 ⊢
          have h2 : (dynNodePath D'.tree xNode).length ≤ leanHeightLimitLin M k d.s.n := hpath_le_hL
          wr_omega)
        hws_all.2.2.2.2.2.1
        (fun w dyn => dynPathRebuild_clExtraPre hD' hbin' xNode hm_le_cap hvalid.clRep.nid_lt
          hvalid.clRep.nid_inj
          (fun w => by have h := hvalid.clRep.parent_eq w; dsimp only [DynTDArrays.toClFlatTD] at h ⊢; rw [htree]; cases hp' : d.D.tree.parent w <;> simp only [hp'] at h ⊢ <;> exact h)
          hch_eq'
          (by rw [hcap]; exact hws_all.2.2.2.2.2.2.1) hws_all.2.2.2.2.2.2.2.1 w dyn)
    have hcl_scr_le : 3 * (dynEllAut k + 1) + clScr ≤ nAut := by
      dsimp only [nAut]; rw [hB]; unfold dynBagCap; exact Nat.add_le_add_left (le_max_left _ _) _
    sep_apply (dynAddFastBlock_split_prefix (d.h.pScr + dynScrZeroWords d.h + nOrd) nAut
      (3 * (dynEllAut k + 1) + clScr) hcl_scr_le)
    sep_step from clIn with _ _ hcl_inv
    sep_apply (dynAddFastBlock_split_prefix (d.h.pScr + dynScrZeroWords d.h + nOrd) nAut
      (3 * (dynEllAut k + 1) + clScr) hcl_scr_le).symm
    obtain ⟨hhL1_len, hsL1_len, hcL1_len, hclF_len, hcl_all⟩ :=
      dynPathRebuild_post (dyn0 := clIn.dyn0) hD' hbin'
        (fun ell => closureAutomaton (leanSmallClosureC k) ell) (closureAutomaton_isSymmetric _ _)
        (clStateRowRep (leanSmallClosureC k)) xNode hvalid.clRep.nid_lt hvalid.clRep.nid_inj
        (fun w => by have h := hvalid.clRep.parent_eq w; dsimp only [clIn, DynTDArrays.toClFlatTD] at h ⊢; rw [htree]; cases hp' : d.D.tree.parent w <;> simp only [hp'] at h ⊢ <;> exact h)
        hch_eq' hht_eq' hsz_eq' hcmp_eq'
        (fun w hna => by
          rw [dynSlotRun_nid hD' hbin' _ _ hvalid.clRep.nid_inj w]
          rw [dynRun_eq_off_path_addEdge hvalid.isAnn hvalid.isBin d.hu d.hv d.hne hsh _ _ w hna]
          exact hvalid.clRep.state_eq w)
        hcl_inv
    -- Call 5: Witness bottom-up rebuild
    wr_set A := witnessDTA (dynEllAut k) numColors φ
    have hsymW : (witAutFamily (dynEllAut k) numColors (d.s.addEdge d.hu d.hv d.hne).colorMask A
        (dynEllAut k)).IsSymmetric := hornerWitnessAutomaton_isSymmetric _ _ _ _
    let witIn : TdRebuildIn (WitnessStateOf (dynEllAut k) A.numStates) := {
      cap := d.h.cap, ell := dynEllAut k, S := dynSwit k A.numStates, scrWords := witScr,
      order := path, parList := d.a.par, leftList := d.a.left, rightList := d.a.right,
      blList := d.a.bagLen, bagFlat := d.a.bag, edgesFlat := edges',
      dyn0 := ⟨hL', sL', cL', d.a.witState⟩,
      hbOf := annSlotFinGraph D' d.nid,
      qOf := dynSlotRun hD' hbin'
        (witAutFamily (dynEllAut k) numColors (d.s.addEdge d.hu d.hv d.hne).colorMask A (dynEllAut k))
        hsymW d.nid,
      ctx := witCtxList (dynEllAut k) d.s.n numColors (d.s.addEdge d.hu d.hv d.hne).colorMask A }
    have hwit_pre : TdRebuildPre ws
        (witAutFamily (dynEllAut k) numColors (d.s.addEdge d.hu d.hv d.hne).colorMask A)
        (witStateRepFamily (dynEllAut k) d.s.n A.numStates)
        (witCtxOk (dynEllAut k) d.s.n numColors (d.s.addEdge d.hu d.hv d.hne).colorMask A)
        (witExtraPre (dynEllAut k) d.s.n numColors A ws) witIn := by
      refine dynPathRebuild_pre hD' hbin' hw_ell
        (witAutFamily (dynEllAut k) numColors (d.s.addEdge d.hu d.hv d.hne).colorMask A)
        hsymW
        (witStateRepFamily (dynEllAut k) d.s.n A.numStates)
        (witCtxOk (dynEllAut k) d.s.n numColors (d.s.addEdge d.hu d.hv d.hne).colorMask A)
        (witExtraPre (dynEllAut k) d.s.n numColors A ws)
        xNode hm_le_cap hvalid.witRep.nid_lt hvalid.witRep.nid_inj
        hvalid.witRep.wellSized.2.1 hvalid.witRep.wellSized.2.2.1 hvalid.witRep.wellSized.2.2.2.1
        hvalid.witRep.wellSized.2.2.2.2.1 hvalid.witRep.wellSized.2.2.2.2.2.1 hedges'_len
        hhL1_len hsL1_len hcL1_len hvalid.witRep.wellSized.2.2.2.2.2.2.2.2.2.2.2
        (fun w => by have h := hvalid.witRep.parent_eq w; dsimp only [DynTDArrays.toWitFlatTD] at h ⊢; rw [htree]; cases hp' : d.D.tree.parent w <;> simp only [hp'] at h ⊢ <;> exact h)
        hch_eq' hbl_eq' hbag_eq' hedges'_row
        (fun w => (hcl_all w).1) (fun w => (hcl_all w).2.1) (fun w => (hcl_all w).2.2.1)
        (fun w hna => by
          rw [dynSlotRun_nid hD' hbin' _ hsymW hvalid.witRep.nid_inj w]
          rw [dynRun_eq_off_path_addEdge hvalid.isAnn hvalid.isBin d.hu d.hv d.hne hsh _ _ w hna]
          exact hvalid.witRep.state_eq w)
        ⟨rfl, rfl⟩
        (witEvalScrWords_pos _)
        (by
          rw [hcap]
          have h1 := hws_all.2.2.2.2.1
          dsimp only [witScr, dynBagCap, A] at h1 ⊢
          have h2 : (dynNodePath D'.tree xNode).length ≤ leanHeightLimitLin M k d.s.n := hpath_le_hL
          wr_omega)
        hws_all.2.2.2.2.2.1
        (fun w dyn => dynPathRebuild_witExtraPre hD' hbin' A xNode hvalid.witRep.nid_inj
          hws_all.2.2.2.2.2.2.2.2.1 w dyn)
    have hwit_scr_le : 3 * (dynEllAut k + 1) + witScr ≤ nAut := by
      dsimp only [nAut]; rw [hB]; unfold dynBagCap; exact Nat.add_le_add_left (le_max_right _ _) _
    have hwit_ctx_eq : witCtxList (dynEllAut d.h.k) d.s.n numColors d.s.colorMask
        (witnessDTA (dynEllAut d.h.k) numColors φ) = witIn.ctx := by
      dsimp only [witIn, A]; rw [hk]; rfl
    sep_apply (show Assn.list d.h.pWitCtx (witCtxList (dynEllAut d.h.k) d.s.n numColors d.s.colorMask
        (witnessDTA (dynEllAut d.h.k) numColors φ)) = Assn.list d.h.pWitCtx witIn.ctx from
      congrArg _ hwit_ctx_eq)
    sep_apply (dynAddFastBlock_split_prefix (d.h.pScr + dynScrZeroWords d.h + nOrd) nAut
      (3 * (dynEllAut k + 1) + witScr) hwit_scr_le)
    sep_step from witIn with _ _ hwit_inv
    sep_apply (dynAddFastBlock_split_prefix (d.h.pScr + dynScrZeroWords d.h + nOrd) nAut
      (3 * (dynEllAut k + 1) + witScr) hwit_scr_le).symm
    sep_apply (show Assn.list d.h.pWitCtx witIn.ctx =
        Assn.list d.h.pWitCtx (witCtxList (dynEllAut d.h.k) (d.s.addEdge d.hu d.hv d.hne).n numColors
          (d.s.addEdge d.hu d.hv d.hne).colorMask (witnessDTA (dynEllAut d.h.k) numColors φ)) from by
      dsimp only [witIn, A]; rw [hk]; rfl)
    obtain ⟨hhL2_len, hsL2_len, hcL2_len, hwitF_len, hwit_all⟩ :=
      dynPathRebuild_post (dyn0 := witIn.dyn0) hD' hbin'
        (witAutFamily (dynEllAut k) numColors (d.s.addEdge d.hu d.hv d.hne).colorMask A)
        hsymW
        (witStateRepFamily (dynEllAut k) d.s.n A.numStates)
        xNode hvalid.witRep.nid_lt hvalid.witRep.nid_inj
        (fun w => by have h := hvalid.witRep.parent_eq w; dsimp only [witIn, DynTDArrays.toWitFlatTD] at h ⊢; rw [htree]; cases hp' : d.D.tree.parent w <;> simp only [hp'] at h ⊢ <;> exact h)
        hch_eq'
        (fun w => (hcl_all w).1) (fun w => (hcl_all w).2.1) (fun w => (hcl_all w).2.2.1)
        (fun w hna => by
          rw [dynSlotRun_nid hD' hbin' _ hsymW hvalid.witRep.nid_inj w]
          rw [dynRun_eq_off_path_addEdge hvalid.isAnn hvalid.isBin d.hu d.hv d.hne hsh _ _ w hna]
          exact hvalid.witRep.state_eq w)
        hwit_inv
    -- Reassemble scratch block and core heap
    have hpath_le_nOrd : path.length ≤ nOrd := by
      rw [show path.length = (dynNodePath d.D.tree xNode).length from List.length_map _,
        dynNodePath_length]
      exact hdep_le_cap
    sep_apply (dynAddFastList_block_rejoin (d.h.pScr + dynScrZeroWords d.h) nOrd path hpath_le_nOrd)
    sep_apply (dynAddFastScr_split (d.h.pScr + dynScrZeroWords d.h)
      (d.h.scrSize - dynScrZeroWords d.h) nOrd nAut hscr_enough).symm
    let a' : DynTDArrays :=
      { d.a with edges := edges', height := hL'_1, size := sL'_1, cmp := cL'_1,
                 clState := stF', witState := stF'_1 }
    have hvalid' : DynTDCoreValid M k φ d.h a' (d.s.addEdge d.hu d.hv d.hne) D' d.nid :=
      dynAddEdgeFast_coreValid hvalid d.hu d.hv d.hne hsh hhL2_len hsL2_len hcL2_len hclF_len hwitF_len
        (fun w => ⟨(hwit_all w).1, (hwit_all w).2.1, (hwit_all w).2.2.1⟩)
        (fun w => (hcl_all w).2.2.2)
        (fun w => (hwit_all w).2.2.2)
    have hcost_fin :
        K0 * (d.h.B + 1) + K1 * (d.h.B + 1) + K2 * (fuelP + 1) +
          K3 * (path.length * (clEvalCost (leanSmallClosureC k) (dynEllAut k) + dynEllAut k + 2) + 1) +
          K4 * (path.length * (witEvalCost (dynEllAut k) A.numStates + dynEllAut k + 2) + 1) + 280 ≤
        (K0 + K1 + K2 + K3 + K4 + 280) * dynDelEdgeCost M k numColors φ d.s.n := by
      have hpl_le : path.length ≤ leanHeightLimitLin M k d.s.n := by
        rw [show path.length = (dynNodePath d.D.tree xNode).length from List.length_map _]
        exact hpath_le_hL
      have hfuel_le : fuelP + 1 ≤ leanHeightLimitLin M k d.s.n + 2 := by
        have h1 : fuelP ≤ d.h.heightL := Nat.min_le_left _ _
        rw [hhL] at h1; wr_omega
      have hK2 : K2 * (fuelP + 1) ≤ K2 * (leanHeightLimitLin M k d.s.n + 2) :=
        Nat.mul_le_mul_left K2 hfuel_le
      have hbase := dynAddFast_cost_bound (K0 := K0) (K1 := K1) (K2 := K2) (K3 := K3) (K4 := K4)
        (M := M) (k := k) (n := d.s.n) (φ := φ) hpl_le
      rw [hB]
      dsimp only [A] at hbase ⊢
      wr_omega
    have hcost_Z :
        ((K0 * (d.h.B + 1) : ℕ) : ℤ) + ((K1 * (d.h.B + 1) : ℕ) : ℤ) + ((K2 * (fuelP + 1) : ℕ) : ℤ) +
          ((K3 * (path.length * (clEvalCost (leanSmallClosureC k) (dynEllAut k) + dynEllAut k + 2) + 1) : ℕ) : ℤ) +
          ((K4 * (path.length * (witEvalCost (dynEllAut k) A.numStates + dynEllAut k + 2) + 1) : ℕ) : ℤ) + 280 ≤
        (((K0 + K1 + K2 + K3 + K4 + 280) * dynDelEdgeCost M k numColors φ d.s.n : ℕ) : ℤ) := by
      exact_mod_cast hcost_fin
    have h1_ws : 1 < 2 ^ ws := by have := hws_all.2.2.2.2.2.2.2.2.2.2; wr_omega
    have hpost_pure :
        (1 = 1 ∧ (∃ t : Fin d.m, d.u ∈ d.D.bag t ∧ d.v ∈ d.D.bag t) ∧
          d.h.FixedEq d.h ∧
          DynTDCoreValid M k φ d.h a' (d.s.addEdge d.hu d.hv d.hne) D' d.nid ∧
          D'.toRootedTD = d.D.toRootedTD ∧
          d.m < leanShrinkThreshLin M k (d.s.addEdge d.hu d.hv d.hne).n ∧
          D'.tree.height D'.tree.root < leanHeightLimitLin M k (d.s.addEdge d.hu d.hv d.hne).n) :=
      ⟨rfl, hsh, DynHdr.FixedEq.refl d.h, hvalid', rfl, hm_lt, hht_lt⟩
    apply SE.ret (EvalsTo.const h1_ws) rfl rfl
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of d.h (Assn.le_iSup_of a' (Assn.le_iSup_of D' le_rfl))) le_rfl)
    refine le_trans (le_of_eq (mul_comm _ _)) (Assn.mul_le_mul_of_le ?_ (Assn.credits_le_gc ?_))
    · rw [mul_assoc, mul_assoc]
      refine Assn.le_pure_mul ⟨rfl, Or.inl hpost_pure⟩ (le_of_eq ?_)
      rw [show (if (Outcome.returned 1).value = 1 then d.s.addEdge d.hu d.hv d.hne else d.s) =
            d.s.addEdge d.hu d.hv d.hne from rfl]
      rw [dynAddFastHeap_hdr_split, dynAddFastBody_unfold]
      rw [show dynAddFastFrame d.h a' φ = dynAddFastFrame d.h d.a φ from rfl]
      dsimp only [a', chkIn, plcIn, clIn, witIn, List.prod_cons, List.prod_nil, mul_one]
      ac_rfl
    · dsimp only [chkIn, plcIn, pathIn, clIn, witIn, Expr.size]
      push_cast at hcost_Z ⊢
      wr_linarith only [hcost_Z]
  · -- Branch 2: `shared ≠ 1`, so `shared = 0` (slow path needed; memory unchanged)
    have hshared0 : shared = 0 := by rw [hshared_eq] at *; rcases hsh_01 with h0 | h1 <;> wr_omega
    have hnsh : ¬ (∃ t : Fin d.m, d.u ∈ d.D.bag t ∧ d.v ∈ d.D.bag t) := fun h => by
      have := hsh_iff.mpr h; rw [← hshared_eq] at this; wr_omega
    have hcost_Z :
        ((K0 * (d.h.B + 1) : ℕ) : ℤ) + 280 ≤
        (((K0 + K1 + K2 + K3 + K4 + 280) * dynDelEdgeCost M k numColors φ d.s.n : ℕ) : ℤ) := by
      rw [hB]
      exact_mod_cast dynAddFast_miss_cost_bound (K0 := K0) (K1 := K1) (K2 := K2) (K3 := K3)
        (K4 := K4) (M := M) (k := k) (n := d.s.n) (φ := φ)
    apply SE.ret (EvalsTo.const (Nat.two_pow_pos ws)) rfl rfl
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of d.h (Assn.le_iSup_of d.a (Assn.le_iSup_of d.D le_rfl))) le_rfl)
    refine le_trans (le_of_eq (mul_comm _ _)) (Assn.mul_le_mul_of_le ?_ (Assn.credits_le_gc ?_))
    · rw [mul_assoc, mul_assoc]
      refine Assn.le_pure_mul ⟨rfl, Or.inr ⟨rfl, hnsh, rfl, rfl, rfl⟩⟩ (le_of_eq ?_)
      rw [show (if (Outcome.returned 0).value = 1 then d.s.addEdge d.hu d.hv d.hne else d.s) =
            d.s from rfl]
      rw [dynAddFastHeap_hdr_split, dynAddFastBody_unfold]
      dsimp only [chkIn, List.prod_cons, List.prod_nil, mul_one]
      ac_rfl
    · dsimp only [chkIn, Expr.size]
      push_cast at hcost_Z ⊢
      wr_linarith only [hcost_Z]

end DynAddEdgeFastProof

end MinorDecomp.Dyn
