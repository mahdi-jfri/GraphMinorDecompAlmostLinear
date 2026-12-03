module

public import MinorDecomp.Dyn.WramDynOpsRebuild

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Edge Deletion Operation (`dynDelEdge`)

Implements and verifies `dynDelEdge (clearEdgeP pathP clRebP witRebP : ℕ) (b, u, v)`, the
steady-state edge-deletion operation of the dynamic bounded-treewidth MSO₂ data structure
(`[Dyn2023, Lemma 3.9 & §7.1]`, `[KPS, Theorem 4.4]`):

1. Loads the active pointers and scalar parameters from the 36-word `DynHdr` at `b`.
2. Calls `dynClearEdgeH` (`clearEdgeP`) to clear undirected edge `(u, v)` from `edgeMat[x]`
   at `x = topEdgeNode u v` (selected by comparing cached heights without exact depths).
3. Calls `tdPathToRootH` (`pathP`) to write the root path from `x` into
   `pScr + dynScrZeroWords h` (at most `m < shrinkT ≤ cap` words, leaving the zero prefix intact).
4. Calls `tdRebuildBottomUp` (`clRebP`) and `witTdRebuildBottomUp` (`witRebP`) along that
   path using scratch after `pOrder + cap`.

Exports `dynDelEdgeScrWords`, `dynScrZeroWords_add_delEdgeScr_le_initScrSize`,
`dynDelEdgeWorkFactor`, `dynDelEdgeCost`, `DynDelEdgeIn`,
`dynDelEdgeOpSpec`, and `dynDelEdge_meets`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Scratch Size, Cost, Procedure, and Specification -/

section DynDelEdgeDef

/-- Scratch words needed by `dynDelEdge` after the `dynScrZeroWords h` zero prefix:
`dynCap M k n` words for the root path (`pathLen ≤ m < shrinkT ≤ cap`) plus
`3 * B + max clScr witScr` words for bottom-up automaton recomputation. -/
def dynDelEdgeScrWords (M k n : ℕ) : ℕ :=
  let ell := dynEllAut k
  let B := dynBagCap k
  let cCl := leanSmallClosureC k
  dynCap M k n +
    (3 * B + max (clAutWrapScrWords cCl ell) (witEvalScrWords ell))

/-- `dynDelEdge`'s scratch need fits inside the scratch arena `dynInitScrSize M k n` allocated by
`dynInit`, after the `dynScrZeroWords h` zero prefix. -/
theorem dynScrZeroWords_add_delEdgeScr_le_initScrSize {M k n : ℕ} {h : DynHdr}
    (hn : h.n = n) (hcap : h.cap = dynCap M k n) :
    dynScrZeroWords h + dynDelEdgeScrWords M k n ≤ dynInitScrSize M k n := by
  have h1 := dynShrinkScrWords_ge_rebuild M k n
  have h2 := n_add_dynCap_le_refScr M k n
  unfold dynScrZeroWords dynDelEdgeScrWords dynInitScrSize
  rw [hn, hcap]
  dsimp only at h1 ⊢
  wr_omega

/-- Parameter-only work factor per node on the root path of `dynDelEdge` (independent of `n`). -/
def dynDelEdgeWorkFactor (k numColors : ℕ) (φ : MSO2Formula numColors) : ℕ :=
  let ell := dynEllAut k
  let B := dynBagCap k
  let cCl := leanSmallClosureC k
  let Q := (witnessDTA ell numColors φ).numStates
  (B + 1) + (clEvalCost cCl ell + ell + 2) + (witEvalCost ell Q + ell + 2) + 4

/-- Named asymptotic cost function for `dynDelEdge`: `O_{k, numColors, φ}(heightL + 1)`. -/
def dynDelEdgeCost (M k numColors : ℕ) (φ : MSO2Formula numColors) (n : ℕ) : ℕ :=
  dynDelEdgeWorkFactor k numColors φ * (leanHeightLimitLin M k n + 1)

/-- Deterministic steady-state edge deletion procedure `dynDelEdge (b, u, v)`. -/
wram_def dynDelEdge (clearEdgeP pathP clRebP witRebP : ℕ) (b, u, v) {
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
  x := clearEdgeP(pTop, pHeight, pBagLen, pBag, pEdges, bCap, u, v)
  z := n + cap
  pOrder := pScr + z
  pOrder := pOrder + z
  pathLen := pathP(pPar, pOrder, cap, x)
  pAutScr := pOrder + cap
  _r1 := clRebP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pClState,
                pOrder, pathLen, cap, ell, sCl, pClCtx, pAutScr)
  _r2 := witRebP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pWitState,
                 pOrder, pathLen, cap, ell, sWit, pWitCtx, pAutScr)
  return 0
}

/-- Named input bundle for `dynDelEdgeOpSpec`. -/
structure DynDelEdgeIn (numColors : ℕ) where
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

/-- Layer-2 operation specification of `dynDelEdge` in the `dynRep` memory form:
owns `DynTDCoreHeap`, the zero scratch prefix `Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0)`,
and the scratch block after it; preserves the header (`h'.FixedEq h`), underlying `RootedTD`
(hence `tdPotential`), `DynTDCoreValid`, and both steady-state thresholds for `s.delEdge u v`,
under the single word-size condition `d.hp + dynOpsWsBound M k numColors φ d.s.n < 2 ^ ws`. -/
noncomputable def dynDelEdgeOpSpec (ws M k numColors : ℕ) (φ : MSO2Formula numColors) :
    Spec (DynDelEdgeIn numColors) where
  pre := fun d args =>
    ⌜args = [d.b, d.u, d.v] ∧
      d.u < d.s.n ∧ d.v < d.s.n ∧ s(d.u, d.v) ∈ d.s.edges ∧
      DynTDCoreValid M k φ d.h d.a d.s d.D d.nid ∧
      d.m < leanShrinkThreshLin M k d.s.n ∧
      d.D.tree.height d.D.tree.root < leanHeightLimitLin M k d.s.n ∧
      dynScrZeroWords d.h + dynDelEdgeScrWords M k d.s.n ≤ d.h.scrSize ∧
      d.hp + dynOpsWsBound M k numColors φ d.s.n < 2 ^ ws⌝ *
    DynTDCoreHeap d.b d.h d.a d.s φ *
    Assn.list d.h.pScr (List.replicate (dynScrZeroWords d.h) 0) *
    Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h)
  post := fun d args _ =>
    ⨆ (h' : DynHdr) (a' : DynTDArrays) (D' : AnnotatedTD (Fin d.m)),
      ⌜args = [d.b, d.u, d.v] ∧
        h'.FixedEq d.h ∧
        DynTDCoreValid M k φ h' a' (d.s.delEdge d.u d.v) D' d.nid ∧
        D'.toRootedTD = d.D.toRootedTD ∧
        d.m < leanShrinkThreshLin M k (d.s.delEdge d.u d.v).n ∧
        D'.tree.height D'.tree.root < leanHeightLimitLin M k (d.s.delEdge d.u d.v).n⌝ *
      DynTDCoreHeap d.b h' a' (d.s.delEdge d.u d.v) φ *
      Assn.list h'.pScr (List.replicate (dynScrZeroWords h') 0) *
      Assn.block (h'.pScr + dynScrZeroWords h') (h'.scrSize - dynScrZeroWords h')

end DynDelEdgeDef

/-! ## Section 2: Helper Lemmas for Layout, Arithmetic, and Scratch Splitting -/

section DynDelEdgeHelpers

/-- Untouched atoms of `DynTDCoreHeap` bundled into a single frame atom for `dynDelEdge`. -/
private def dynDelEdgeFrame {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pDep a.dep *
  Assn.list h.pWitAcc (acceptTableList (witnessDTA (dynEllAut h.k) numColors φ)) *
  Assn.list h.pFree a.freeStack

/-- All atoms of `DynTDCoreHeap` after the 36-word header at `b`, kept opaque during the 22
header loads so `sep_step` sees only 4 live atoms. -/
private def dynDelEdgeBody {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pPar a.par * Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
  Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag * Assn.list h.pEdges a.edges *
  Assn.list h.pHeight a.height * Assn.list h.pSize a.size * Assn.list h.pCmp a.cmp *
  Assn.list h.pTop a.top * Assn.list h.pClState a.clState * Assn.list h.pWitState a.witState *
  Assn.list h.pClCtx [h.cCl, h.ell_aut] *
  Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
    (witnessDTA (dynEllAut h.k) numColors φ)) *
  dynDelEdgeFrame h a φ

private lemma dynDelEdgeHeap_hdr_split {numColors : ℕ} (b : ℕ) (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) :
    DynTDCoreHeap b h a s φ = Assn.list b h.toList * dynDelEdgeBody h a s φ := by
  unfold DynTDCoreHeap dynDelEdgeBody dynDelEdgeFrame
  dsimp only
  ac_rfl

private lemma dynDelEdgeBody_unfold {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) :
    dynDelEdgeBody h a s φ =
      Assn.list h.pPar a.par * Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
      Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag * Assn.list h.pEdges a.edges *
      Assn.list h.pHeight a.height * Assn.list h.pSize a.size * Assn.list h.pCmp a.cmp *
      Assn.list h.pTop a.top * Assn.list h.pClState a.clState * Assn.list h.pWitState a.witState *
      Assn.list h.pClCtx [h.cCl, h.ell_aut] *
      Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
        (witnessDTA (dynEllAut h.k) numColors φ)) *
      dynDelEdgeFrame h a φ := rfl

private lemma dynDelEdgeScr_split (p total n1 n2 : ℕ) (h : n1 + n2 ≤ total) :
    Assn.block p total =
      Assn.block p n1 * Assn.block (p + n1) n2 * Assn.block (p + n1 + n2) (total - (n1 + n2)) := by
  have h1 : total = n1 + (n2 + (total - (n1 + n2))) := by wr_omega
  conv_lhs => rw [h1, Assn.block_add, Assn.block_add]
  rw [Nat.add_assoc, mul_assoc]

private lemma dynBlock_split_prefix (p total need : ℕ) (h : need ≤ total) :
    Assn.block p total = Assn.block p need * Assn.block (p + need) (total - need) := by
  have h1 : total = need + (total - need) := by wr_omega
  conv_lhs => rw [h1, Assn.block_add]

private lemma dynList_block_rejoin (p capOut : ℕ) (xs : List ℕ) (hle : xs.length ≤ capOut) :
    Assn.list p xs * Assn.block (p + xs.length) (capOut - xs.length) ≤ Assn.block p capOut := by
  have h1 : Assn.list p xs ≤ Assn.block p xs.length := Assn.list_le_block rfl
  have h2 := Assn.mul_le_mul_of_le h1 (le_refl (Assn.block (p + xs.length) (capOut - xs.length)))
  rw [← Assn.block_add, show xs.length + (capOut - xs.length) = capOut by wr_omega] at h2
  exact h2

private lemma dynDelEdge_ws_facts {numColors ws M k n : ℕ} {φ : MSO2Formula numColors} {hp : ℕ}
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
    by wr_omega, by wr_omega⟩

private lemma dynDelEdge_cost_bound {K1 K2 K3 K4 M k numColors n pathLen : ℕ}
    {φ : MSO2Formula numColors}
    (hlen : pathLen ≤ leanHeightLimitLin M k n) :
    let ell := dynEllAut k
    let B := dynBagCap k
    let cCl := leanSmallClosureC k
    let Q := (witnessDTA ell numColors φ).numStates
    let hL := leanHeightLimitLin M k n
    K1 * (B + 1) + K2 * (hL + 2) +
      K3 * (pathLen * (clEvalCost cCl ell + ell + 2) + 1) +
      K4 * (pathLen * (witEvalCost ell Q + ell + 2) + 1) + 250 ≤
      (K1 + K2 + K3 + K4 + 250) * dynDelEdgeCost M k numColors φ n := by
  intro ell B cCl Q hL
  unfold dynDelEdgeCost dynDelEdgeWorkFactor
  dsimp only
  wr_set W1 := B + 1
  wr_set W2 := clEvalCost cCl ell + ell + 2
  wr_set W3 := witEvalCost ell Q + ell + 2
  wr_set W := W1 + W2 + W3 + 4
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
  have h5 : 250 ≤ 250 * (W * (hL + 1)) :=
    Nat.le_mul_of_pos_right 250 (Nat.mul_pos (by wr_omega) (by wr_omega))
  have hsum : (K1 + K2 + K3 + K4 + 250) * (W * (hL + 1)) =
      K1 * (W * (hL + 1)) + K2 * (W * (hL + 1)) + K3 * (W * (hL + 1)) +
      K4 * (W * (hL + 1)) + 250 * (W * (hL + 1)) := by ring
  change K1 * W1 + K2 * (hL + 2) + K3 * (pathLen * W2 + 1) + K4 * (pathLen * W3 + 1) + 250 ≤
    (K1 + K2 + K3 + K4 + 250) * (W * (hL + 1))
  wr_omega

end DynDelEdgeHelpers

/-! ## Section 3: Main Verification Theorems (`dynDelEdge_meets`) -/

section DynDelEdgeProof

set_option maxHeartbeats 1200000 in
/-- Exact correctness and cost bound of `dynDelEdge` given verified callees `dynClearEdgeH`,
`tdPathToRootH`, `tdRebuildBottomUp` (closure), and `witTdRebuildBottomUp` (witness). -/
theorem dynDelEdge_meets {ws M k numColors : ℕ} (φ : MSO2Formula numColors)
    {prog : Program} {f clearEdgeP pathP clRebP witRebP K1 K2 K3 K4 : ℕ}
    (hp : prog.procs[f]? = some (dynDelEdge clearEdgeP pathP clRebP witRebP))
    (hclr : Meets ws prog clearEdgeP ((dynClearEdgeHSpec ws).withCost fun d _ => K1 * (d.B + 1)))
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
    Meets ws prog f ((dynDelEdgeOpSpec ws M k numColors φ).withCost fun d _ =>
      (K1 + K2 + K3 + K4 + 250) * dynDelEdgeCost M k numColors φ d.s.n) := by
  sep_enter d with hu hv hedge hvalid hm_lt hht_lt hscr_le hws_hp
  have hwit_s := hwit (d.s.delEdge d.u d.v)
  clear hwit
  have hM : 1 ≤ M := hvalid.one_le_M
  -- Bundle heavy bounds into a conjunction so `assumption`/`omega`/`subst` never unfold them
  have hws_all := dynDelEdge_ws_facts hM hws_hp
  have hscr_pos : 0 < d.h.scrSize - dynScrZeroWords d.h := by
    have := dynCap_pos M k d.s.n
    unfold dynDelEdgeScrWords at hscr_le; dsimp only at hscr_le; wr_omega
  have hbounds : d.m < leanShrinkThreshLin M k d.s.n ∧
      d.D.tree.height d.D.tree.root < leanHeightLimitLin M k d.s.n ∧
      dynScrZeroWords d.h + dynDelEdgeScrWords M k d.s.n ≤ d.h.scrSize :=
    ⟨hm_lt, hht_lt, hscr_le⟩
  clear hws_hp hm_lt hht_lt hscr_le
  -- Extract `hpScr_end` and `hb_end` with `dynDelEdgeBody` folded (only 4 live atoms!)
  sep_apply (show Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h) =
    ⨆ scrInit : List ℕ, ⌜scrInit.length = d.h.scrSize - dynScrZeroWords d.h⌝ *
      Assn.list (d.h.pScr + dynScrZeroWords d.h) scrInit from rfl)
  sep_words
  have hpScr_end : d.h.pScr + d.h.scrSize ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5
  sep_apply (Assn.list_le_block (a := d.h.pScr + dynScrZeroWords d.h) h)
  sep_apply (dynDelEdgeHeap_hdr_split d.b d.h d.a d.s φ)
  have htoList_len : d.h.toList.length = 36 := d.h.toList_length
  sep_words
  have hb_end : d.b + 36 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5 hwords_6
  -- Step through header loads (22 loads) with only 4 live atoms and no heavy bounds in context
  sep_step -- n := mem[b]
  have hn1 : n = d.h.n := hn; subst hn1
  sep_step -- ell := mem[b + 3]
  have hell1 : ell = d.h.ell_aut := hell; subst hell1
  sep_step -- bCap := mem[b + 4]
  have hbCap1 : bCap = d.h.B := hbCap; subst hbCap1
  sep_step -- cap := mem[b + 6]
  have hcap1 : cap = d.h.cap := hcap; subst hcap1
  sep_step -- sCl := mem[b + 12]
  have hsCl1 : sCl = d.h.Scl := hsCl; subst hsCl1
  sep_step -- sWit := mem[b + 13]
  have hsWit1 : sWit = d.h.Swit := hsWit; subst hsWit1
  sep_step -- pPar := mem[b + 15]
  have hpPar1 : pPar = d.h.pPar := hpPar; subst hpPar1
  sep_step -- pLeft := mem[b + 16]
  have hpLeft1 : pLeft = d.h.pLeft := hpLeft; subst hpLeft1
  sep_step -- pRight := mem[b + 17]
  have hpRight1 : pRight = d.h.pRight := hpRight; subst hpRight1
  sep_step -- pBagLen := mem[b + 18]
  have hpBL1 : pBagLen = d.h.pBagLen := hpBagLen; subst hpBL1
  sep_step -- pBag := mem[b + 19]
  have hpBag1 : pBag = d.h.pBag := hpBag; subst hpBag1
  sep_step -- pEdges := mem[b + 20]
  have hpEdg1 : pEdges = d.h.pEdges := hpEdges; subst hpEdg1
  sep_step -- pHeight := mem[b + 22]
  have hpH1 : pHeight = d.h.pHeight := hpHeight; subst hpH1
  sep_step -- pSize := mem[b + 23]
  have hpS1 : pSize = d.h.pSize := hpSize; subst hpS1
  sep_step -- pCmp := mem[b + 24]
  have hpC1 : pCmp = d.h.pCmp := hpCmp; subst hpC1
  sep_step -- pTop := mem[b + 25]
  have hpTop1 : pTop = d.h.pTop := hpTop; subst hpTop1
  sep_step -- pClState := mem[b + 26]
  have hpClS1 : pClState = d.h.pClState := hpClState; subst hpClS1
  sep_step -- pWitState := mem[b + 27]
  have hpWitS1 : pWitState = d.h.pWitState := hpWitState; subst hpWitS1
  sep_step -- pClCtx := mem[b + 28]
  have hpClCtx1 : pClCtx = d.h.pClCtx := hpClCtx; subst hpClCtx1
  sep_step -- pWitCtx := mem[b + 29]
  have hpWitCtx1 : pWitCtx = d.h.pWitCtx := hpWitCtx; subst hpWitCtx1
  sep_step -- pScr := mem[b + 33]
  have hpScr1 : pScr = d.h.pScr := hpScr; subst hpScr1
  -- Unpack scalar equalities and bounds now that all header loads are done
  obtain ⟨hn, hk, hnc, hell, hB, hcCl, hcap, hshT, hhL, hhC, hScl, hSwit, hQ, hMeq⟩ := hvalid.params
  obtain ⟨hm_lt, hht_lt, hscr_le⟩ := hbounds
  have hne : d.u ≠ d.v := by
    have := (d.s.edges_valid s(d.u, d.v) hedge).1; rwa [Sym2.mk_isDiag_iff] at this
  have hadj : d.s.adj.Adj d.u d.v := ⟨hne, hedge⟩
  -- Now unfold `dynDelEdgeBody` for the 4 procedure calls
  sep_apply (dynDelEdgeBody_unfold d.h d.a d.s φ)
  -- Call 1: `dynClearEdgeH`
  wr_set xNode := d.D.toRootedTD.topEdgeNode hvalid.isAnn.1
    (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv)
  let clrIn : DynClearEdgeHIn := {
    cap := d.h.cap, n := d.s.n, B := d.h.B, u := d.u, v := d.v,
    topList := d.a.top, hList := d.a.height, blList := d.a.bagLen,
    bagFlat := d.a.bag, edgesFlat := d.a.edges,
    H := bagFinGraph (d.D.bag xNode) (d.D.edges xNode) }
  have hclrNode : dynClearEdgeHNode clrIn = d.nid xNode :=
    dynClearEdgeHNode_eq_topEdgeNode hvalid hu hv hedge
  have htop_len : d.a.top.length = d.s.n := hvalid.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.1
  have htu_lt : d.a.top.getD d.u 0 < d.h.cap := by
    have h1 : d.a.top.getD d.u d.h.cap =
      d.nid (d.D.toRootedTD.topNode hvalid.isAnn.1 (Finset.mem_range.mpr hu)) := hvalid.clRep.top_eq d.u hu
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1 ⊢; rw [h1]; exact hvalid.clRep.nid_lt _
  have htv_lt : d.a.top.getD d.v 0 < d.h.cap := by
    have h1 : d.a.top.getD d.v d.h.cap =
      d.nid (d.D.toRootedTD.topNode hvalid.isAnn.1 (Finset.mem_range.mpr hv)) := hvalid.clRep.top_eq d.v hv
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1 ⊢; rw [h1]; exact hvalid.clRep.nid_lt _
  have hHsp := (d.D.toRootedTD.topEdgeNode_spec hvalid.isAnn.1
    (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv) hadj).1
  have hHcard : (bagFinGraph (d.D.bag xNode) (d.D.edges xNode)).verts.card ≤ d.h.B := by
    rw [hB]; change (d.D.bag xNode).card ≤ dynBagCap k
    have := hvalid.width_le xNode; unfold dynBagCap dynEllAut; wr_omega
  have hclr_hlen : d.a.height.length = d.h.cap := hvalid.clRep.wellSized.2.2.2.2.2.2.2.1
  have hclr_bllen : d.a.bagLen.length = d.h.cap := hvalid.clRep.wellSized.2.2.2.2.1
  have hclr_baglen : d.a.bag.length = d.h.cap * d.h.B := by rw [hB]; exact hvalid.clRep.wellSized.2.2.2.2.2.1
  have hclr_edgelen : d.a.edges.length = d.h.cap * (d.h.B * d.h.B) := by
    rw [hB]; exact hvalid.clRep.wellSized.2.2.2.2.2.2.1
  have hclr_ws : d.h.cap * (d.h.B * d.h.B) + d.s.n + 32 < 2 ^ ws := by rw [hcap, hB]; exact hws_all.1
  have hclr_can : clrIn.H.IsCanonical := bagFinGraph_isCanonical _ _
  have hclr_huH : d.u ∈ clrIn.H.verts := hHsp.1
  have hclr_hvH : d.v ∈ clrIn.H.verts := hHsp.2
  have hclr_blx : clrIn.blList.getD (dynClearEdgeHNode clrIn) 0 = clrIn.H.verts.card := by
    dsimp only [clrIn]; rw [hclrNode, bagFinGraph_eq_mk_of_isAnnotatedTD hvalid.isAnn xNode]
    exact hvalid.clRep.bagLen_eq xNode
  have hclr_bagx : flatRow clrIn.bagFlat clrIn.B (dynClearEdgeHNode clrIn) =
      encodeBagRow clrIn.B clrIn.H.verts := by
    dsimp only [clrIn]; rw [hclrNode, hB, bagFinGraph_eq_mk_of_isAnnotatedTD hvalid.isAnn xNode]
    exact hvalid.clRep.bag_eq xNode
  have hclr_edgx : flatRow clrIn.edgesFlat (clrIn.B * clrIn.B) (dynClearEdgeHNode clrIn) =
      encodeClAdj clrIn.B clrIn.H := by
    dsimp only [clrIn]; rw [hclrNode, hB]; exact hvalid.clRep.edgeMat_eq xNode
  sep_step from clrIn
  clear hclr_ws hclr_can hclr_huH hclr_hvH hclr_hlen hclr_bllen hclr_baglen hclr_edgelen
    hclr_blx hclr_bagx hclr_edgx
  -- Set up cleared edges list
  wr_set edges' := flatSetRow d.a.edges (d.h.B * d.h.B) (d.nid xNode)
    (encodeClAdj d.h.B ⟨d.D.bag xNode, (d.D.edges xNode).erase s(d.u, d.v)⟩) with hedges'_def
  have hedges'_eq : flatSetRow clrIn.edgesFlat (clrIn.B * clrIn.B) (dynClearEdgeHNode clrIn)
      (encodeClAdj clrIn.B ⟨clrIn.H.verts, clrIn.H.edges.erase s(clrIn.u, clrIn.v)⟩) = edges' := by
    dsimp only [clrIn]
    rw [hclrNode, bagFinGraph_eq_mk_of_isAnnotatedTD hvalid.isAnn xNode]
  sep_apply (show Assn.list d.h.pEdges
      (flatSetRow clrIn.edgesFlat (clrIn.B * clrIn.B) (dynClearEdgeHNode clrIn)
        (encodeClAdj clrIn.B ⟨clrIn.H.verts, clrIn.H.edges.erase s(clrIn.u, clrIn.v)⟩)) =
    Assn.list d.h.pEdges edges' from congrArg _ hedges'_eq)
  -- Split scratch block: `pOrder` (len `cap`) + `pAutScr` (len `3*B + max clScr witScr`) + rest
  let nOrd := d.h.cap
  let fuelP := min d.h.heightL d.h.cap
  wr_set clScr := clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k)
  wr_set witScr := witEvalScrWords (dynEllAut k)
  wr_set nAut := 3 * d.h.B + max clScr witScr
  have hscr_fit : nOrd + nAut ≤ d.h.scrSize - dynScrZeroWords d.h := by
    unfold dynDelEdgeScrWords at hscr_le; dsimp only at hscr_le
    dsimp only [nOrd, nAut, clScr, witScr]; rw [hcap, hB]; wr_omega
  have hz_ws : d.h.n + d.h.cap < 2 ^ ws := by rw [hn, hcap]; exact hws_all.2.2.2.2.2.2.2.2.1
  have hpScr_z1 : d.h.pScr + (d.h.n + d.h.cap) < 2 ^ ws := by
    unfold dynScrZeroWords at hpScr_end hscr_le; wr_omega
  have hpOrd_eq : d.h.pScr + (d.h.n + d.h.cap) + (d.h.n + d.h.cap) =
      d.h.pScr + dynScrZeroWords d.h := by
    unfold dynScrZeroWords; wr_omega
  have hpOrd_ws : d.h.pScr + dynScrZeroWords d.h < 2 ^ ws := by wr_omega
  have hpAut_ws : d.h.pScr + dynScrZeroWords d.h + d.h.cap < 2 ^ ws := by
    have : 1 ≤ nAut := by dsimp only [nAut]; have := dynBagCap_ge_19 k; rw [hB]; wr_omega
    dsimp only [nOrd] at hscr_fit; wr_omega
  sep_apply (dynDelEdgeScr_split (d.h.pScr + dynScrZeroWords d.h)
    (d.h.scrSize - dynScrZeroWords d.h) nOrd nAut hscr_fit)
  sep_step -- z := n + cap
  have hz1 : z = d.h.n + d.h.cap := hz; subst hz1
  sep_step -- pOrder := pScr + z
  have hpO1 : pOrder = d.h.pScr + (d.h.n + d.h.cap) := hpOrder; subst hpO1
  sep_step -- pOrder := pOrder + z
  have hpO2 : pOrder = d.h.pScr + dynScrZeroWords d.h := by rw [hpOrder_1, hpOrd_eq]
  subst hpO2
  -- Call 2: `tdPathToRootH`
  let pathIn : DynPathHIn := {
    cap := d.h.cap, capOut := nOrd, u := d.nid xNode, fuel := fuelP,
    parList := d.a.par, rank := dynDepthRank d.D d.nid }
  have hpar_le : ∀ z < d.h.cap, d.a.par.getD z d.h.cap ≤ d.h.cap := fun z hz => by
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
  have hdep_le_fuel : d.D.tree.depth xNode + 1 ≤ fuelP :=
    le_min hdep_le_hL hdep_le_cap
  have hrank_le : dynDepthRank d.D d.nid (d.nid xNode) + 1 ≤ fuelP := by
    rw [dynDepthRank_nid hvalid.clRep.nid_inj xNode]; exact hdep_le_fuel
  have hfuel_le_cap : fuelP ≤ nOrd := Nat.min_le_right _ _
  have hrank_dec : ∀ z < d.h.cap, d.a.par.getD z d.h.cap < d.h.cap →
      dynDepthRank d.D d.nid (d.a.par.getD z d.h.cap) < dynDepthRank d.D d.nid z :=
    dynDepthRank_dec hvalid
  have hpar_len : d.a.par.length = d.h.cap := hvalid.clRep.wellSized.2.1
  have hnid_x_lt : d.nid xNode < d.h.cap := hvalid.clRep.nid_lt xNode
  have hpath_ws : d.h.cap + nOrd + 16 < 2 ^ ws := by
    rw [show nOrd = d.h.cap from rfl, hcap]; exact hws_all.2.1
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
  -- Set up D' = dynDelEdgeTD
  wr_set D' := dynDelEdgeTD d.D xNode d.u d.v
  have hD' : D'.IsAnnotatedTD (d.s.delEdge d.u d.v).adj (Finset.range d.s.n) :=
    dynDelEdgeTD_isAnnotatedTD hvalid.isAnn hu hv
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
      simp [D', dynDelEdgeTD]
    · rw [hedges'_def, hB]; unfold dynBagCap
      rw [flatRow_flatSetRow_ne hedges_len0 (encodeClAdj_length _ _)
        (hvalid.clRep.nid_lt xNode) (hvalid.clRep.nid_lt w) (fun heq => hwx (hvalid.clRep.nid_inj heq))]
      have hrow : flatRow d.a.edges ((dynEllAut k + 1) * (dynEllAut k + 1)) (d.nid w) =
          encodeClAdj (dynEllAut k + 1) (bagFinGraph (d.D.bag w) (d.D.edges w)) :=
        hvalid.clRep.edgeMat_eq w
      simpa [D', dynDelEdgeTD, hwx] using hrow
  have hw_ell : D'.toRootedTD.WidthAtMost (dynEllAut k) := fun w =>
    le_trans (hvalid.width_le w) (by unfold dynEllAut; wr_omega)
  -- Call 3: Closure bottom-up rebuild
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
        rw [dynRun_eq_off_path_delEdge hvalid.isAnn hvalid.isBin hu hv _ _ w hna]
        exact hvalid.clRep.state_eq w)
      (by unfold clAutCtxOk; rw [hcCl, hell])
      (by dsimp only [clScr]; rw [clAutWrapScrWords_eq]; have := clMaxVerts_pos (leanSmallClosureC k) (dynEllAut k); wr_omega)
      (by
        rw [hcap]
        have h1 := hws_all.2.2.1
        dsimp only [clScr, dynBagCap] at h1 ⊢
        have h2 : (dynNodePath D'.tree xNode).length ≤ leanHeightLimitLin M k d.s.n := hpath_le_hL
        wr_omega)
      hws_all.2.2.2.2.1
      (fun w dyn => dynPathRebuild_clExtraPre hD' hbin' xNode hm_le_cap hvalid.clRep.nid_lt
        hvalid.clRep.nid_inj
        (fun w => by have h := hvalid.clRep.parent_eq w; dsimp only [DynTDArrays.toClFlatTD] at h ⊢; rw [htree]; cases hp' : d.D.tree.parent w <;> simp only [hp'] at h ⊢ <;> exact h)
        hch_eq'
        (by rw [hcap]; exact hws_all.2.2.2.2.2.1) hws_all.2.2.2.2.2.2.1 w dyn)
  have hcl_scr_le : 3 * (dynEllAut k + 1) + clScr ≤ nAut := by
    dsimp only [nAut]; rw [hB]; unfold dynBagCap; exact Nat.add_le_add_left (le_max_left _ _) _
  sep_apply (dynBlock_split_prefix (d.h.pScr + dynScrZeroWords d.h + nOrd) nAut
    (3 * (dynEllAut k + 1) + clScr) hcl_scr_le)
  sep_step from clIn with _ _ hcl_inv
  sep_apply (dynBlock_split_prefix (d.h.pScr + dynScrZeroWords d.h + nOrd) nAut
    (3 * (dynEllAut k + 1) + clScr) hcl_scr_le).symm
  obtain ⟨hhL1_len, hsL1_len, hcL1_len, hclF_len, hcl_all⟩ :=
    dynPathRebuild_post (dyn0 := clIn.dyn0) hD' hbin'
      (fun ell => closureAutomaton (leanSmallClosureC k) ell) (closureAutomaton_isSymmetric _ _)
      (clStateRowRep (leanSmallClosureC k)) xNode hvalid.clRep.nid_lt hvalid.clRep.nid_inj
      (fun w => by have h := hvalid.clRep.parent_eq w; dsimp only [clIn, DynTDArrays.toClFlatTD] at h ⊢; rw [htree]; cases hp' : d.D.tree.parent w <;> simp only [hp'] at h ⊢ <;> exact h)
      hch_eq' hht_eq' hsz_eq' hcmp_eq'
      (fun w hna => by
        rw [dynSlotRun_nid hD' hbin' _ _ hvalid.clRep.nid_inj w]
        rw [dynRun_eq_off_path_delEdge hvalid.isAnn hvalid.isBin hu hv _ _ w hna]
        exact hvalid.clRep.state_eq w)
      hcl_inv
  -- Call 4: Witness bottom-up rebuild
  wr_set A := witnessDTA (dynEllAut k) numColors φ
  have hsymW : (witAutFamily (dynEllAut k) numColors (d.s.delEdge d.u d.v).colorMask A
      (dynEllAut k)).IsSymmetric := hornerWitnessAutomaton_isSymmetric _ _ _ _
  let witIn : TdRebuildIn (WitnessStateOf (dynEllAut k) A.numStates) := {
    cap := d.h.cap, ell := dynEllAut k, S := dynSwit k A.numStates, scrWords := witScr,
    order := path, parList := d.a.par, leftList := d.a.left, rightList := d.a.right,
    blList := d.a.bagLen, bagFlat := d.a.bag, edgesFlat := edges',
    dyn0 := ⟨hL', sL', cL', d.a.witState⟩,
    hbOf := annSlotFinGraph D' d.nid,
    qOf := dynSlotRun hD' hbin'
      (witAutFamily (dynEllAut k) numColors (d.s.delEdge d.u d.v).colorMask A (dynEllAut k))
      hsymW d.nid,
    ctx := witCtxList (dynEllAut k) d.s.n numColors (d.s.delEdge d.u d.v).colorMask A }
  have hwit_pre : TdRebuildPre ws
      (witAutFamily (dynEllAut k) numColors (d.s.delEdge d.u d.v).colorMask A)
      (witStateRepFamily (dynEllAut k) d.s.n A.numStates)
      (witCtxOk (dynEllAut k) d.s.n numColors (d.s.delEdge d.u d.v).colorMask A)
      (witExtraPre (dynEllAut k) d.s.n numColors A ws) witIn := by
    refine dynPathRebuild_pre hD' hbin' hw_ell
      (witAutFamily (dynEllAut k) numColors (d.s.delEdge d.u d.v).colorMask A)
      hsymW
      (witStateRepFamily (dynEllAut k) d.s.n A.numStates)
      (witCtxOk (dynEllAut k) d.s.n numColors (d.s.delEdge d.u d.v).colorMask A)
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
        rw [dynRun_eq_off_path_delEdge hvalid.isAnn hvalid.isBin hu hv _ _ w hna]
        exact hvalid.witRep.state_eq w)
      ⟨rfl, rfl⟩
      (witEvalScrWords_pos _)
      (by
        rw [hcap]
        have h1 := hws_all.2.2.2.1
        dsimp only [witScr, dynBagCap, A] at h1 ⊢
        have h2 : (dynNodePath D'.tree xNode).length ≤ leanHeightLimitLin M k d.s.n := hpath_le_hL
        wr_omega)
      hws_all.2.2.2.2.1
      (fun w dyn => dynPathRebuild_witExtraPre hD' hbin' A xNode hvalid.witRep.nid_inj
        hws_all.2.2.2.2.2.2.2.1 w dyn)
  have hwit_scr_le : 3 * (dynEllAut k + 1) + witScr ≤ nAut := by
    dsimp only [nAut]; rw [hB]; unfold dynBagCap; exact Nat.add_le_add_left (le_max_right _ _) _
  have hwit_ctx_eq : witCtxList (dynEllAut d.h.k) d.s.n numColors d.s.colorMask
      (witnessDTA (dynEllAut d.h.k) numColors φ) = witIn.ctx := by
    dsimp only [witIn, A]; rw [hk]; rfl
  sep_apply (show Assn.list d.h.pWitCtx (witCtxList (dynEllAut d.h.k) d.s.n numColors d.s.colorMask
      (witnessDTA (dynEllAut d.h.k) numColors φ)) = Assn.list d.h.pWitCtx witIn.ctx from
    congrArg _ hwit_ctx_eq)
  sep_apply (dynBlock_split_prefix (d.h.pScr + dynScrZeroWords d.h + nOrd) nAut
    (3 * (dynEllAut k + 1) + witScr) hwit_scr_le)
  sep_step from witIn with _ _ hwit_inv
  sep_apply (dynBlock_split_prefix (d.h.pScr + dynScrZeroWords d.h + nOrd) nAut
    (3 * (dynEllAut k + 1) + witScr) hwit_scr_le).symm
  sep_apply (show Assn.list d.h.pWitCtx witIn.ctx =
      Assn.list d.h.pWitCtx (witCtxList (dynEllAut d.h.k) (d.s.delEdge d.u d.v).n numColors
        (d.s.delEdge d.u d.v).colorMask (witnessDTA (dynEllAut d.h.k) numColors φ)) from by
    dsimp only [witIn, A]; rw [hk]; rfl)
  obtain ⟨hhL2_len, hsL2_len, hcL2_len, hwitF_len, hwit_all⟩ :=
    dynPathRebuild_post (dyn0 := witIn.dyn0) hD' hbin'
      (witAutFamily (dynEllAut k) numColors (d.s.delEdge d.u d.v).colorMask A)
      hsymW
      (witStateRepFamily (dynEllAut k) d.s.n A.numStates)
      xNode hvalid.witRep.nid_lt hvalid.witRep.nid_inj
      (fun w => by have h := hvalid.witRep.parent_eq w; dsimp only [witIn, DynTDArrays.toWitFlatTD] at h ⊢; rw [htree]; cases hp' : d.D.tree.parent w <;> simp only [hp'] at h ⊢ <;> exact h)
      hch_eq'
      (fun w => (hcl_all w).1) (fun w => (hcl_all w).2.1) (fun w => (hcl_all w).2.2.1)
      (fun w hna => by
        rw [dynSlotRun_nid hD' hbin' _ hsymW hvalid.witRep.nid_inj w]
        rw [dynRun_eq_off_path_delEdge hvalid.isAnn hvalid.isBin hu hv _ _ w hna]
        exact hvalid.witRep.state_eq w)
      hwit_inv
  -- Reassemble scratch block and core heap
  have hpath_le_nOrd : path.length ≤ nOrd := by
    rw [show path.length = (dynNodePath d.D.tree xNode).length from List.length_map _,
      dynNodePath_length]
    exact hdep_le_cap
  sep_apply (dynList_block_rejoin (d.h.pScr + dynScrZeroWords d.h) nOrd path hpath_le_nOrd)
  sep_apply (dynDelEdgeScr_split (d.h.pScr + dynScrZeroWords d.h)
    (d.h.scrSize - dynScrZeroWords d.h) nOrd nAut hscr_fit).symm
  let a' : DynTDArrays :=
    { d.a with edges := edges', height := hL'_1, size := sL'_1, cmp := cL'_1,
               clState := stF', witState := stF'_1 }
  have hvalid' : DynTDCoreValid M k φ d.h a' (d.s.delEdge d.u d.v) D' d.nid :=
    dynDelEdge_coreValid hvalid hu hv hhL2_len hsL2_len hcL2_len hclF_len hwitF_len
      (fun w => ⟨(hwit_all w).1, (hwit_all w).2.1, (hwit_all w).2.2.1⟩)
      (fun w => (hcl_all w).2.2.2)
      (fun w => (hwit_all w).2.2.2)
  have hcost_nat : K1 * (clrIn.B + 1) + K2 * (pathIn.fuel + 1) +
      K3 * (path.length * (clEvalCost (leanSmallClosureC k) (dynEllAut k) + dynEllAut k + 2) + 1) +
      K4 * (path.length * (witEvalCost (dynEllAut k) A.numStates + dynEllAut k + 2) + 1) + 250 ≤
      (K1 + K2 + K3 + K4 + 250) * dynDelEdgeCost M k numColors φ d.s.n := by
    have h1 := dynDelEdge_cost_bound (K1 := K1) (K2 := K2) (K3 := K3) (K4 := K4)
      (M := M) (k := k) (numColors := numColors) (n := d.s.n) (φ := φ) hpath_le_hL
    have hfuel_le_hL : K2 * (fuelP + 1) ≤ K2 * (leanHeightLimitLin M k d.s.n + 2) := by
      have : fuelP ≤ leanHeightLimitLin M k d.s.n := by
        rw [← hhL]; exact Nat.min_le_left _ _
      exact Nat.mul_le_mul_left K2 (by wr_omega)
    dsimp only [clrIn, pathIn, A] at *
    rw [hB]
    have h1' : K1 * (dynBagCap k + 1) + K2 * (leanHeightLimitLin M k d.s.n + 2) +
        K3 * (path.length * (clEvalCost (leanSmallClosureC k) (dynEllAut k) + dynEllAut k + 2) + 1) +
        K4 * (path.length * (witEvalCost (dynEllAut k)
          (witnessDTA (dynEllAut k) numColors φ).numStates + dynEllAut k + 2) + 1) + 250 ≤
        (K1 + K2 + K3 + K4 + 250) * dynDelEdgeCost M k numColors φ d.s.n := by
      simpa only [path, List.length_map] using h1
    wr_omega
  have hfixed : d.h.FixedEq d.h := DynHdr.FixedEq.refl d.h
  have hm_lt' : d.m < leanShrinkThreshLin M k (d.s.delEdge d.u d.v).n := hm_lt
  have hht_lt' : D'.tree.height D'.tree.root < leanHeightLimitLin M k (d.s.delEdge d.u d.v).n := hht_lt
  apply SE.ret (EvalsTo.const (Nat.two_pow_pos ws)) rfl rfl
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of d.h (Assn.le_iSup_of a' (Assn.le_iSup_of D' le_rfl))) le_rfl)
  refine le_trans (le_of_eq (mul_comm _ _)) (Assn.mul_le_mul_of_le ?_ (Assn.credits_le_gc ?_))
  · rw [mul_assoc, mul_assoc]
    refine Assn.le_pure_mul ⟨rfl, hfixed, hvalid', rfl, hm_lt', hht_lt'⟩ (le_of_eq ?_)
    rw [dynDelEdgeHeap_hdr_split, dynDelEdgeBody_unfold]
    rw [show dynDelEdgeFrame d.h a' φ = dynDelEdgeFrame d.h d.a φ from rfl]
    dsimp only [a', clrIn, clIn, witIn, List.prod_cons, List.prod_nil, mul_one]
    ac_rfl
  · have hZ := Nat.cast_le (α := ℤ).mpr hcost_nat
    dsimp only [clIn, witIn, Expr.size]
    push_cast at hZ ⊢
    wr_linarith only [hZ]

end DynDelEdgeProof

end MinorDecomp.Dyn
