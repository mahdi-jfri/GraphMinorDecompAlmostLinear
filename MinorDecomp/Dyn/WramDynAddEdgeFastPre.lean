module

public import MinorDecomp.Dyn.WramDynAddEdgeMath
public import MinorDecomp.Dyn.WramPlaceEdgeH
public import MinorDecomp.Dyn.WramDynDelEdge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Helper Lemmas for the Fast Path of Edge Insertion (`WramDynAddEdgeFastPre`)

Provides the heap-splitting, word-size, cost-bound, and height-selection lemmas used by
`MinorDecomp/Dyn/WramDynAddEdgeFast.lean` (`dynAddEdgeFast_meets`):
* `dynAddFastFrame`, `dynAddFastBody`, `dynAddFastHeap_hdr_split`, `dynAddFastBody_unfold`;
* `dynAddFastScr_split`, `dynAddFastBlock_split_prefix`, `dynAddFastList_block_rejoin`;
* `dynAddFast_ws_facts`, `dynAddFast_cost_bound`, `dynAddFast_miss_cost_bound`;
* `dynTop_getD_eq`, `dynCheckAns_eq_one_iff`, `dynPlaceEdgeHNode_eq_addEdgeHNode`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section DynAddEdgeFastHelpers

/-- Untouched atoms of `DynTDCoreHeap` bundled into a single frame atom for `dynAddEdgeFast`. -/
def dynAddFastFrame {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pDep a.dep *
  Assn.list h.pWitAcc (acceptTableList (witnessDTA (dynEllAut h.k) numColors φ)) *
  Assn.list h.pFree a.freeStack

/-- All atoms of `DynTDCoreHeap` after the 36-word header at `b`, kept folded during header loads
so `sep_step` sees only 4 live atoms. -/
def dynAddFastBody {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pPar a.par * Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
  Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag * Assn.list h.pEdges a.edges *
  Assn.list h.pHeight a.height * Assn.list h.pSize a.size * Assn.list h.pCmp a.cmp *
  Assn.list h.pTop a.top * Assn.list h.pClState a.clState * Assn.list h.pWitState a.witState *
  Assn.list h.pClCtx [h.cCl, h.ell_aut] *
  Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
    (witnessDTA (dynEllAut h.k) numColors φ)) *
  dynAddFastFrame h a φ

lemma dynAddFastHeap_hdr_split {numColors : ℕ} (b : ℕ) (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) :
    DynTDCoreHeap b h a s φ = Assn.list b h.toList * dynAddFastBody h a s φ := by
  unfold DynTDCoreHeap dynAddFastBody dynAddFastFrame
  dsimp only
  ac_rfl

lemma dynAddFastBody_unfold {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) :
    dynAddFastBody h a s φ =
      Assn.list h.pPar a.par * Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
      Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag * Assn.list h.pEdges a.edges *
      Assn.list h.pHeight a.height * Assn.list h.pSize a.size * Assn.list h.pCmp a.cmp *
      Assn.list h.pTop a.top * Assn.list h.pClState a.clState * Assn.list h.pWitState a.witState *
      Assn.list h.pClCtx [h.cCl, h.ell_aut] *
      Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
        (witnessDTA (dynEllAut h.k) numColors φ)) *
      dynAddFastFrame h a φ := rfl

lemma dynAddFastScr_split (p total n1 n2 : ℕ) (h : n1 + n2 ≤ total) :
    Assn.block p total =
      Assn.block p n1 * Assn.block (p + n1) n2 * Assn.block (p + n1 + n2) (total - (n1 + n2)) := by
  have h1 : total = n1 + (n2 + (total - (n1 + n2))) := by wr_omega
  conv_lhs => rw [h1, Assn.block_add, Assn.block_add]
  rw [Nat.add_assoc, mul_assoc]

lemma dynAddFastBlock_split_prefix (p total need : ℕ) (h : need ≤ total) :
    Assn.block p total = Assn.block p need * Assn.block (p + need) (total - need) := by
  have h1 : total = need + (total - need) := by wr_omega
  conv_lhs => rw [h1, Assn.block_add]

lemma dynAddFastList_block_rejoin (p capOut : ℕ) (xs : List ℕ) (hle : xs.length ≤ capOut) :
    Assn.list p xs * Assn.block (p + xs.length) (capOut - xs.length) ≤ Assn.block p capOut := by
  have h1 : Assn.list p xs ≤ Assn.block p xs.length := Assn.list_le_block rfl
  have h2 := Assn.mul_le_mul_of_le h1 (le_refl (Assn.block (p + xs.length) (capOut - xs.length)))
  rw [← Assn.block_add, show xs.length + (capOut - xs.length) = capOut by wr_omega] at h2
  exact h2

lemma dynAddFast_ws_facts {numColors ws M k n : ℕ} {φ : MSO2Formula numColors} {hp : ℕ}
    (hM : 1 ≤ M) (hws : hp + dynOpsWsBound M k numColors φ n < 2 ^ ws) :
    let ell := dynEllAut k
    let B := dynBagCap k
    let cCl := leanSmallClosureC k
    let cap := dynCap M k n
    let Scl := dynScl k
    let A := witnessDTA ell numColors φ
    let Q := A.numStates
    let Swit := dynSwit k Q
    let σ := treeAlphabetSize ell (2 ^ numColors) 1
    let hL := leanHeightLimitLin M k n
    let clScr := clAutWrapScrWords cCl ell
    let witScr := witEvalScrWords ell
    cap * (B * B) + n + 32 < 2 ^ ws ∧
    n + cap * B + 32 < 2 ^ ws ∧
    cap + cap + 16 < 2 ^ ws ∧
    cap + cap * (B * B) + cap * Scl + 3 * B + clScr + hL + 64 < 2 ^ ws ∧
    cap + cap * (B * B) + cap * Swit + 3 * B + witScr + hL + 64 < 2 ^ ws ∧
    2 * n + B < 2 ^ ws ∧
    2 * cCl * (cap + 1) < 2 ^ ws ∧
    Scl + clScr + 64 < 2 ^ ws ∧
    n + Swit + σ * 2 * Q * Q + witScr + 64 < 2 ^ ws ∧
    n + cap < 2 ^ ws ∧
    36 < 2 ^ ws := by
  intro ell B cCl cap Scl A Q Swit σ hL clScr witScr
  have hbound : dynOpsWsBound M k numColors φ n < 2 ^ ws := by wr_omega
  unfold dynOpsWsBound at hbound
  dsimp only at hbound
  have hcap_pos : 4 ≤ cap := dynCap_pos M k n
  have hB19 : 19 ≤ B := dynBagCap_ge_19 k
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hcapB_le : cap * B ≤ cap * (B * B) := Nat.mul_le_mul_left cap hB_le_BB
  have hcap_le_BB : cap ≤ cap * (B * B) :=
    Nat.le_mul_of_pos_right cap (Nat.mul_pos (by wr_omega) (by wr_omega))
  have hn_lt_cap : n < cap := by
    have h1 := emptyHeapAT_m_lt_shrinkT hM k n
    have h2 := dynShrinkThreshLin_le_dynCap M k n
    wr_omega
  have hScl_le : Scl ≤ cap * Scl := Nat.le_mul_of_pos_left Scl (by wr_omega)
  have hSwit_le : Swit ≤ cap * Swit := Nat.le_mul_of_pos_left Swit (by wr_omega)
  change cap + cap * (B * B) + cap * Scl + cap * Swit + 3 * B + clScr + witScr + hL +
    2 * cCl * (cap + 1) + n + 2 ^ numColors + 3 ^ B + σ * 2 * Q * Q + Q + 256 < 2 ^ ws at hbound
  generalize 2 ^ numColors = p2 at hbound
  generalize 3 ^ B = p3 at hbound
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega⟩

lemma dynAddFast_cost_bound {K0 K1 K2 K3 K4 M k numColors n pathLen : ℕ}
    {φ : MSO2Formula numColors}
    (hlen : pathLen ≤ leanHeightLimitLin M k n) :
    let ell := dynEllAut k
    let B := dynBagCap k
    let cCl := leanSmallClosureC k
    let Q := (witnessDTA ell numColors φ).numStates
    let hL := leanHeightLimitLin M k n
    K0 * (B + 1) + K1 * (B + 1) + K2 * (hL + 2) +
      K3 * (pathLen * (clEvalCost cCl ell + ell + 2) + 1) +
      K4 * (pathLen * (witEvalCost ell Q + ell + 2) + 1) + 280 ≤
      (K0 + K1 + K2 + K3 + K4 + 280) * dynDelEdgeCost M k numColors φ n := by
  intro ell B cCl Q hL
  unfold dynDelEdgeCost dynDelEdgeWorkFactor
  dsimp only
  wr_set W1 := B + 1
  wr_set W2 := clEvalCost cCl ell + ell + 2
  wr_set W3 := witEvalCost ell Q + ell + 2
  wr_set W := W1 + W2 + W3 + 4
  have h0 : K0 * W1 ≤ K0 * (W * (hL + 1)) :=
    Nat.mul_le_mul_left K0 (le_trans (by wr_omega : W1 ≤ W) (Nat.le_mul_of_pos_right W (by wr_omega)))
  have h1 : K1 * W1 ≤ K1 * (W * (hL + 1)) :=
    Nat.mul_le_mul_left K1 (le_trans (by wr_omega : W1 ≤ W) (Nat.le_mul_of_pos_right W (by wr_omega)))
  have h2 : K2 * (hL + 2) ≤ K2 * (W * (hL + 1)) := by
    have : hL + 2 ≤ 4 * (hL + 1) := by wr_omega
    exact Nat.mul_le_mul_left K2 (le_trans this (Nat.mul_le_mul_right (hL + 1) (by wr_omega : 4 ≤ W)))
  have h3 : K3 * (pathLen * W2 + 1) ≤ K3 * (W * (hL + 1)) := by
    have ha : pathLen * W2 ≤ hL * W2 := Nat.mul_le_mul_right W2 hlen
    have hb : hL * W2 + 1 ≤ (hL + 1) * W2 := by
      have : (hL + 1) * W2 = hL * W2 + W2 := by ring
      have : 1 ≤ W2 := by wr_omega
      wr_omega
    have hc : (hL + 1) * W2 ≤ (hL + 1) * W := Nat.mul_le_mul_left (hL + 1) (by wr_omega)
    rw [Nat.mul_comm (hL + 1) W] at hc
    exact Nat.mul_le_mul_left K3 (le_trans (by wr_omega) hc)
  have h4 : K4 * (pathLen * W3 + 1) ≤ K4 * (W * (hL + 1)) := by
    have ha : pathLen * W3 ≤ hL * W3 := Nat.mul_le_mul_right W3 hlen
    have hb : hL * W3 + 1 ≤ (hL + 1) * W3 := by
      have : (hL + 1) * W3 = hL * W3 + W3 := by ring
      have : 1 ≤ W3 := by wr_omega
      wr_omega
    have hc : (hL + 1) * W3 ≤ (hL + 1) * W := Nat.mul_le_mul_left (hL + 1) (by wr_omega)
    rw [Nat.mul_comm (hL + 1) W] at hc
    exact Nat.mul_le_mul_left K4 (le_trans (by wr_omega) hc)
  have h5 : 280 ≤ 280 * (W * (hL + 1)) :=
    Nat.le_mul_of_pos_right 280 (Nat.mul_pos (by wr_omega) (by wr_omega))
  have hsum : (K0 + K1 + K2 + K3 + K4 + 280) * (W * (hL + 1)) =
      K0 * (W * (hL + 1)) + K1 * (W * (hL + 1)) + K2 * (W * (hL + 1)) + K3 * (W * (hL + 1)) +
      K4 * (W * (hL + 1)) + 280 * (W * (hL + 1)) := by ring
  change K0 * W1 + K1 * W1 + K2 * (hL + 2) + K3 * (pathLen * W2 + 1) + K4 * (pathLen * W3 + 1) +
      280 ≤ (K0 + K1 + K2 + K3 + K4 + 280) * (W * (hL + 1))
  wr_omega

lemma dynAddFast_miss_cost_bound {K0 K1 K2 K3 K4 M k numColors n : ℕ}
    {φ : MSO2Formula numColors} :
    K0 * (dynBagCap k + 1) + 280 ≤
      (K0 + K1 + K2 + K3 + K4 + 280) * dynDelEdgeCost M k numColors φ n :=
  le_trans (by wr_omega) (dynAddFast_cost_bound (K0 := K0) (K1 := K1) (K2 := K2) (K3 := K3)
    (K4 := K4) (M := M) (k := k) (n := n) (φ := φ) (Nat.zero_le _))

lemma dynTop_getD_eq {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid) {u : ℕ} (hu : u < s.n) :
    a.top.getD u 0 = nid (D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)) := by
  have htop_len : a.top.length = s.n := hv.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.1
  have h1 : a.top.getD u h.cap = nid (D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)) :=
    hv.clRep.top_eq u hu
  rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1 ⊢
  exact h1

lemma dynCheckAns_eq_one_iff {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) :
    let tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
    let tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
    let ans := if a.height.getD (a.top.getD v 0) 0 < a.height.getD (a.top.getD u 0) 0
               then (if u ∈ D.bag tv then 1 else 0)
               else (if v ∈ D.bag tu then 1 else 0)
    (ans = 1 ↔ ∃ t : Fin m, u ∈ D.bag t ∧ v ∈ D.bag t) ∧ (ans = 0 ∨ ans = 1) := by
  intro tu tv ans
  have htu : a.top.getD u 0 = nid tu := dynTop_getD_eq hv hu
  have htv : a.top.getD v 0 = nid tv := dynTop_getD_eq hv hv_lt
  have hhu : a.height.getD (nid tu) 0 = D.tree.height tu := hv.clRep.height_eq tu
  have hhv : a.height.getD (nid tv) 0 = D.tree.height tv := hv.clRep.height_eq tv
  have hans_eq : ans =
      if D.tree.height tv < D.tree.height tu
      then (if u ∈ D.bag tv then 1 else 0)
      else (if v ∈ D.bag tu then 1 else 0) := by
    dsimp only [ans]; rw [htu, htv, hhu, hhv]
  constructor
  · rw [hans_eq, dynSharedBag_iff_height hv.isAnn.1 (Finset.mem_range.mpr hu)
      (Finset.mem_range.mpr hv_lt)]
    change (if D.tree.height tv < D.tree.height tu then (if u ∈ D.bag tv then 1 else 0)
        else (if v ∈ D.bag tu then 1 else 0)) = 1 ↔
      if D.tree.height tv < D.tree.height tu then u ∈ D.bag tv else v ∈ D.bag tu
    split_ifs <;> simp_all
  · rw [hans_eq]; split_ifs <;> simp

lemma dynPlaceEdgeHNode_eq_addEdgeHNode {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) (H : FinGraph) :
    let placeIn : TdPlaceEdgeHIn := {
      cap := h.cap, n := s.n, B := h.B, u := u, v := v,
      topList := a.top, heightList := a.height, blList := a.bagLen,
      bagFlat := a.bag, edgesFlat := a.edges, H := H }
    tdPlaceEdgeHNode placeIn =
      nid (dynAddEdgeHNode hv.isAnn.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv_lt)) := by
  intro placeIn
  wr_set tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
  wr_set tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
  have htu : a.top.getD u 0 = nid tu := dynTop_getD_eq hv hu
  have htv : a.top.getD v 0 = nid tv := dynTop_getD_eq hv hv_lt
  have hhu : a.height.getD (nid tu) 0 = D.tree.height tu := hv.clRep.height_eq tu
  have hhv : a.height.getD (nid tv) 0 = D.tree.height tv := hv.clRep.height_eq tv
  unfold tdPlaceEdgeHNode dynAddEdgeHNode
  dsimp only [placeIn]
  rw [htu, htv, hhu, hhv]
  split_ifs <;> rfl

end DynAddEdgeFastHelpers

end MinorDecomp.Dyn
