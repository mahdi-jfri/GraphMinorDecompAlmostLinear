module

public import MinorDecomp.Dyn.WramDynOpsRebuild

import MinorDecomp.Dyn.WramSepHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Edge Deletion Operation (`dynDelEdge`) and Shared Dual-Automaton Path-Rebuild Tail

Implements and verifies `dynDelEdge (clearEdgeP pathP clRebP witRebP : ℕ) (b, u, v)`
(`[Dyn2023, Lemma 3.9 & §7.1]`, `[KPS, Theorem 4.4]`), and exports the shared
heap-framing, word-size, cost-bound, and dual-automaton root-path rebuild tail
(`dynDualRebTail_se`) reused by `WramDynAddEdgeFast.lean`.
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

/-- Layer-2 operation specification of `dynDelEdge` in the `dynRep` memory form. -/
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

/-! ## Section 2: Shared Layout, Word-Size, Cost, and Dual-Rebuild Helpers -/

section DynDelEdgeHelpers

/-- Untouched atoms of `DynTDCoreHeap` bundled into a single frame atom. -/
def dynDelEdgeFrame {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pDep a.dep *
  Assn.list h.pWitAcc (acceptTableList (witnessDTA (dynEllAut h.k) numColors φ)) *
  Assn.list h.pFree a.freeStack

/-- All atoms of `DynTDCoreHeap` after the 36-word header at `b`, kept opaque during header loads. -/
def dynDelEdgeBody {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pPar a.par * Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
  Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag * Assn.list h.pEdges a.edges *
  Assn.list h.pHeight a.height * Assn.list h.pSize a.size * Assn.list h.pCmp a.cmp *
  Assn.list h.pTop a.top * Assn.list h.pClState a.clState * Assn.list h.pWitState a.witState *
  Assn.list h.pClCtx [h.cCl, h.ell_aut] *
  Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
    (witnessDTA (dynEllAut h.k) numColors φ)) *
  dynDelEdgeFrame h a φ

lemma dynDelEdgeHeap_hdr_split {numColors : ℕ} (b : ℕ) (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) :
    DynTDCoreHeap b h a s φ = Assn.list b h.toList * dynDelEdgeBody h a s φ := by
  unfold DynTDCoreHeap dynDelEdgeBody dynDelEdgeFrame
  dsimp only
  ac_rfl

lemma dynDelEdgeBody_unfold {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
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

lemma dynDelEdge_ws_facts {numColors ws M k n : ℕ} {φ : MSO2Formula numColors} {hp : ℕ}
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

lemma dynEdgeMut_cost_bound {K0 K1 K2 K3 K4 c0 M k numColors n pathLen : ℕ}
    {φ : MSO2Formula numColors} (hlen : pathLen ≤ leanHeightLimitLin M k n) :
    let ell := dynEllAut k
    let B := dynBagCap k
    let cCl := leanSmallClosureC k
    let Q := (witnessDTA ell numColors φ).numStates
    let hL := leanHeightLimitLin M k n
    K0 * (B + 1) + K1 * (B + 1) + K2 * (hL + 2) +
      K3 * (pathLen * (clEvalCost cCl ell + ell + 2) + 1) +
      K4 * (pathLen * (witEvalCost ell Q + ell + 2) + 1) + c0 ≤
      (K0 + K1 + K2 + K3 + K4 + c0) * dynDelEdgeCost M k numColors φ n := by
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
  have h5 : c0 ≤ c0 * (W * (hL + 1)) :=
    Nat.le_mul_of_pos_right c0 (Nat.mul_pos (by wr_omega) (by wr_omega))
  have hsum : (K0 + K1 + K2 + K3 + K4 + c0) * (W * (hL + 1)) =
      K0 * (W * (hL + 1)) + K1 * (W * (hL + 1)) + K2 * (W * (hL + 1)) + K3 * (W * (hL + 1)) +
      K4 * (W * (hL + 1)) + c0 * (W * (hL + 1)) := by ring
  change K0 * W1 + K1 * W1 + K2 * (hL + 2) + K3 * (pathLen * W2 + 1) + K4 * (pathLen * W3 + 1) +
      c0 ≤ (K0 + K1 + K2 + K3 + K4 + c0) * (W * (hL + 1))
  wr_omega

/-- Auxiliary procedure whose `body` is definitionally equal to the shared root-path dual-rebuild
tail of `dynDelEdge` (`retVal = 0`) and `dynAddEdgeFast` (`retVal = 1`). Not linked into any module. -/
wram_def dynDualRebTailAux (pathP clRebP witRebP retVal : ℕ)
    (b, u, v, n, ell, bCap, cap, sCl, sWit, pPar, pLeft, pRight, pBagLen, pBag, pEdges,
     pHeight, pSize, pCmp, pTop, pClState, pWitState, pClCtx, pWitCtx, pScr, x) {
  z := n + cap
  pOrder := pScr + z
  pOrder := pOrder + z
  pathLen := pathP(pPar, pOrder, cap, x)
  pAutScr := pOrder + cap
  _r1 := clRebP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pClState,
                pOrder, pathLen, cap, ell, sCl, pClCtx, pAutScr)
  _r2 := witRebP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pWitState,
                 pOrder, pathLen, cap, ell, sWit, pWitCtx, pAutScr)
  return retVal
}

lemma dyn_se_rearrange_Hs {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs1 Hs2 : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (heq : Hs1.prod = Hs2.prod) (h : SE ws p names l c Hs2 s Q) :
    SE ws p names l c Hs1 s Q := by
  simpa only [SE, heq] using h

set_option maxHeartbeats 1200000 in
/-- Shared separation-logic proof for the root-path + closure rebuild + witness rebuild + return
tail shared by `dynDelEdge` (`retVal = 0`) and `dynAddEdgeFast` (`retVal = 1`). -/
theorem dynDualRebTail_se {ws M k numColors m : ℕ} (φ : MSO2Formula numColors)
    {prog : Program} {pathP clRebP witRebP retVal K2 K3 K4 : ℕ}
    {b u v : ℕ} {h : DynHdr} {a : DynTDArrays}
    {s s' : ColoredGraph numColors} {D D' : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    {xNode : Fin m} {edges' : List ℕ} {vz vpO vpl vpA vr1 vr2 : ℕ} {c : ℤ}
    {F_extra : Assn} {Qpost : Outcome → Regs → Assn}
    (hpath : Meets ws prog pathP ((tdPathToRootHSpec ws).withCost fun d _ => K2 * (d.fuel + 1)))
    (hcl : Meets ws prog clRebP
      ((tdRebuildBottomUpSpec ws (fun ell => closureAutomaton (leanSmallClosureC k) ell)
        (clStateRowRep (leanSmallClosureC k)) (clAutCtxOk (leanSmallClosureC k))
        (clAutExtraPre (leanSmallClosureC k) ws)).withCost
        fun d _ => K3 * (d.order.length * (clEvalCost (leanSmallClosureC k) d.ell + d.ell + 2) + 1)))
    (hwit_s : Meets ws prog witRebP
      ((tdRebuildBottomUpSpec ws
        (witAutFamily (dynEllAut k) numColors s'.colorMask (witnessDTA (dynEllAut k) numColors φ))
        (witStateRepFamily (dynEllAut k) s'.n (witnessDTA (dynEllAut k) numColors φ).numStates)
        (witCtxOk (dynEllAut k) s'.n numColors s'.colorMask (witnessDTA (dynEllAut k) numColors φ))
        (witExtraPre (dynEllAut k) s'.n numColors (witnessDTA (dynEllAut k) numColors φ) ws)).withCost
        fun d _ => K4 * (d.order.length *
          (witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates + d.ell + 2) + 1)))
    (hvalid : DynTDCoreValid M k φ h a s D nid)
    (hs'_n : s'.n = s.n) (hs'_col : s'.colorMask = s.colorMask)
    (hD' : D'.IsAnnotatedTD s'.adj (Finset.range s.n))
    (hD'_tree : D'.tree = D.tree) (hD'_bag : ∀ w, D'.bag w = D.bag w)
    (hedges'_len : edges'.length = h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1)))
    (hedges'_row : ∀ w : Fin m,
      flatRow edges' ((dynEllAut k + 1) * (dynEllAut k + 1)) (nid w) =
        encodeClAdj (dynEllAut k + 1) (bagFinGraph (D'.bag w) (D'.edges w)))
    (hoff_path : ∀ {Q : Type} (A : DetTDAutomaton (dynEllAut k) Q) (hsym : A.IsSymmetric)
      (w : Fin m), ¬ D.tree.Ancestor w xNode →
      A.run hsym (BoundariedTD.ofAnnotatedTD D')
        (BG := ⟨s'.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨hD', Finset.empty_subset _, rfl⟩ (hD'_tree ▸ hvalid.isBin) w =
      A.run hsym (BoundariedTD.ofAnnotatedTD D)
        (BG := ⟨s.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨hvalid.isAnn, Finset.empty_subset _, rfl⟩ hvalid.isBin w)
    (hm_lt : m < leanShrinkThreshLin M k s.n)
    (hht_lt : D.tree.height D.tree.root < leanHeightLimitLin M k s.n)
    (hscr_le : dynScrZeroWords h + dynDelEdgeScrWords M k s.n ≤ h.scrSize)
    (hpScr_end : h.pScr + h.scrSize ≤ 2 ^ ws)
    (hws_cap2 : dynCap M k s.n + dynCap M k s.n + 16 < 2 ^ ws)
    (hws_cl : dynCap M k s.n + dynCap M k s.n * (dynBagCap k * dynBagCap k) +
      dynCap M k s.n * dynScl k + 3 * dynBagCap k +
      clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) + leanHeightLimitLin M k s.n + 64 < 2 ^ ws)
    (hws_wit : dynCap M k s.n + dynCap M k s.n * (dynBagCap k * dynBagCap k) +
      dynCap M k s.n * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates + 3 * dynBagCap k +
      witEvalScrWords (dynEllAut k) + leanHeightLimitLin M k s.n + 64 < 2 ^ ws)
    (hws_2nB : 2 * s.n + dynBagCap k < 2 ^ ws)
    (hws_cCl : 2 * leanSmallClosureC k * (dynCap M k s.n + 1) < 2 ^ ws)
    (hws_cl2 : dynScl k + clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) + 64 < 2 ^ ws)
    (hws_wit2 : s.n + dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates +
      treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
        (witnessDTA (dynEllAut k) numColors φ).numStates *
        (witnessDTA (dynEllAut k) numColors φ).numStates +
      witEvalScrWords (dynEllAut k) + 64 < 2 ^ ws)
    (hws_ncap : s.n + dynCap M k s.n < 2 ^ ws)
    (hretVal_ws : retVal < 2 ^ ws)
    (hret_post : ∀ (hL2 sL2 cL2 stCl stWit : List ℕ) (pathLen fuelP : ℕ),
      pathLen ≤ leanHeightLimitLin M k s.n →
      fuelP ≤ leanHeightLimitLin M k s.n →
      hL2.length = h.cap → sL2.length = h.cap → cL2.length = h.cap →
      stCl.length = h.cap * dynScl k →
      stWit.length = h.cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates →
      (∀ w : Fin m, hL2.getD (nid w) 0 = D'.tree.height w ∧
        sL2.getD (nid w) 0 = D'.tree.size w ∧
        cL2.getD (nid w) 0 = (D'.component w).card) →
      (∀ w : Fin m, clStateRowRep (leanSmallClosureC k) (dynEllAut k) (D'.adhesion w)
        ((closureAutomaton (leanSmallClosureC k) (dynEllAut k)).run
          (closureAutomaton_isSymmetric _ _) (BoundariedTD.ofAnnotatedTD D')
          (BG := ⟨s'.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hD', Finset.empty_subset _, rfl⟩ (hD'_tree ▸ hvalid.isBin) w)
        (flatRow stCl (dynScl k) (nid w))) →
      (∀ w : Fin m, witStateRepFamily (dynEllAut k) s.n
        (witnessDTA (dynEllAut k) numColors φ).numStates (dynEllAut k) (D'.adhesion w)
        ((witAutFamily (dynEllAut k) numColors s'.colorMask
          (witnessDTA (dynEllAut k) numColors φ) (dynEllAut k)).run
          (hornerWitnessAutomaton_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD D')
          (BG := ⟨s'.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hD', Finset.empty_subset _, rfl⟩ (hD'_tree ▸ hvalid.isBin) w)
        (flatRow stWit (dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates) (nid w))) →
      ∀ (c_rem : ℤ),
      c - ((K2 * (fuelP + 1) : ℕ) : ℤ) -
        ((K3 * (pathLen * (clEvalCost (leanSmallClosureC k) (dynEllAut k) + dynEllAut k + 2) + 1) : ℕ) : ℤ) -
        ((K4 * (pathLen * (witEvalCost (dynEllAut k)
          (witnessDTA (dynEllAut k) numColors φ).numStates + dynEllAut k + 2) + 1) : ℕ) : ℤ) - 100 ≤ c_rem →
      ∀ (R : Regs),
      let a' : DynTDArrays :=
        { a with edges := edges', height := hL2, size := sL2, cmp := cL2,
                 clState := stCl, witState := stWit }
      (Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
       Assn.list h.pPar a'.par * Assn.list h.pLeft a'.left * Assn.list h.pRight a'.right *
       Assn.list h.pBagLen a'.bagLen * Assn.list h.pBag a'.bag * Assn.list h.pEdges a'.edges *
       Assn.list h.pHeight a'.height * Assn.list h.pSize a'.size * Assn.list h.pCmp a'.cmp *
       Assn.list h.pClState a'.clState * Assn.list h.pWitState a'.witState *
       Assn.list h.pClCtx [h.cCl, h.ell_aut] *
       Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s'.n numColors s'.colorMask
         (witnessDTA (dynEllAut h.k) numColors φ)) *
       F_extra) *
      Assn.credits c_rem
      ≤ Qpost (Outcome.returned retVal) R * Assn.gc) :
    SE ws prog
      ["b", "u", "v", "n", "ell", "bCap", "cap", "sCl", "sWit",
       "pPar", "pLeft", "pRight", "pBagLen", "pBag", "pEdges",
       "pHeight", "pSize", "pCmp", "pTop", "pClState", "pWitState",
       "pClCtx", "pWitCtx", "pScr", "x", "z", "pOrder", "pathLen",
       "pAutScr", "_r1", "_r2"]
      [b, u, v, h.n, h.ell_aut, h.B, h.cap, h.Scl, h.Swit,
       h.pPar, h.pLeft, h.pRight, h.pBagLen, h.pBag, h.pEdges,
       h.pHeight, h.pSize, h.pCmp, h.pTop, h.pClState, h.pWitState,
       h.pClCtx, h.pWitCtx, h.pScr, nid xNode, vz, vpO, vpl, vpA, vr1, vr2]
      c
      [Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h),
       Assn.list h.pPar a.par, Assn.list h.pLeft a.left, Assn.list h.pRight a.right,
       Assn.list h.pBagLen a.bagLen, Assn.list h.pBag a.bag, Assn.list h.pEdges edges',
       Assn.list h.pHeight a.height, Assn.list h.pSize a.size, Assn.list h.pCmp a.cmp,
       Assn.list h.pClState a.clState, Assn.list h.pWitState a.witState,
       Assn.list h.pClCtx [h.cCl, h.ell_aut],
       Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
         (witnessDTA (dynEllAut h.k) numColors φ)),
       F_extra]
      (dynDualRebTailAux pathP clRebP witRebP retVal) Qpost := by
  dsimp only [dynDualRebTailAux]
  obtain ⟨hn, hk, hnc, hell, hB, hcCl, hcap, hshT, hhL, hhC, hScl, hSwit, hQ, hMeq⟩ := hvalid.params
  let nOrd := h.cap
  let fuelP := min h.heightL h.cap
  wr_set clScr := clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k)
  wr_set witScr := witEvalScrWords (dynEllAut k)
  wr_set nAut := 3 * h.B + max clScr witScr
  have hscr_fit : nOrd + nAut ≤ h.scrSize - dynScrZeroWords h := by
    unfold dynDelEdgeScrWords at hscr_le; dsimp only at hscr_le
    dsimp only [nOrd, nAut, clScr, witScr]; rw [hcap, hB]; wr_omega
  have hdel_pos : 0 < dynDelEdgeScrWords M k s.n := by
    have := dynCap_pos M k s.n; unfold dynDelEdgeScrWords; dsimp only; wr_omega
  have hz_ws : h.n + h.cap < 2 ^ ws := by rw [hn, hcap]; exact hws_ncap
  have hpScr_z1 : h.pScr + (h.n + h.cap) < 2 ^ ws := by
    have h1 := hscr_le; unfold dynScrZeroWords at h1; wr_omega
  have hpOrd_eq : h.pScr + (h.n + h.cap) + (h.n + h.cap) = h.pScr + dynScrZeroWords h := by
    unfold dynScrZeroWords; wr_omega
  have hpOrd_ws : h.pScr + dynScrZeroWords h < 2 ^ ws := by wr_omega
  have hpAut_ws : h.pScr + dynScrZeroWords h + h.cap < 2 ^ ws := by
    have : 1 ≤ nAut := by dsimp only [nAut]; have := dynBagCap_ge_19 k; rw [hB]; wr_omega
    dsimp only [nOrd] at hscr_fit; wr_omega
  sep_apply (dyn_block_split2 (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) nOrd nAut hscr_fit)
  refine dyn_se_hide_Hs fun Fz hFz => ?_
  sep_step -- z := n + cap
  have hz1 : z = h.n + h.cap := hz; subst hz1
  sep_step -- pOrder := pScr + z
  have hpO1 : pOrder = h.pScr + (h.n + h.cap) := hpOrder; subst hpO1
  sep_step -- pOrder := pOrder + z
  have hpO2 : pOrder = h.pScr + dynScrZeroWords h := by rw [hpOrder_1, hpOrd_eq]
  subst hpO2
  refine dyn_se_unhide_Hs hFz ?_
  let pathIn : DynPathHIn := {
    cap := h.cap, capOut := nOrd, u := nid xNode, fuel := fuelP,
    parList := a.par, rank := dynDepthRank D nid }
  have hpar_le : ∀ z < h.cap, a.par.getD z h.cap ≤ h.cap := fun z hz => by
    by_cases hex : ∃ w : Fin m, nid w = z
    · rcases hex with ⟨w, rfl⟩
      have hpw := hvalid.clRep.parent_eq w
      cases hp' : D.tree.parent w with
      | none => rw [hp'] at hpw; change a.par.getD (nid w) h.cap = h.cap at hpw; wr_omega
      | some p =>
        rw [hp'] at hpw; change a.par.getD (nid w) h.cap = nid p at hpw
        rw [hpw]; exact le_of_lt (hvalid.clRep.nid_lt p)
    · have := (hvalid.retired_zero z hz (fun w hwe => hex ⟨w, hwe⟩)).2; wr_omega
  have hdep_le_hL : D.tree.depth xNode + 1 ≤ h.heightL := by
    have := dynDepth_succ_le_height_root D.tree xNode; rw [hhL]; wr_omega
  have hdep_le_cap : D.tree.depth xNode + 1 ≤ h.cap := by
    have h1 := dynDepth_succ_le_m D xNode
    have h2 := dynShrinkThreshLin_le_dynCap M k s.n
    rw [hcap]; wr_omega
  have hdep_le_fuel : D.tree.depth xNode + 1 ≤ fuelP := le_min hdep_le_hL hdep_le_cap
  have hrank_le : dynDepthRank D nid (nid xNode) + 1 ≤ fuelP := by
    rw [dynDepthRank_nid hvalid.clRep.nid_inj xNode]; exact hdep_le_fuel
  have hfuel_le_cap : fuelP ≤ nOrd := Nat.min_le_right _ _
  have hrank_dec : ∀ z < h.cap, a.par.getD z h.cap < h.cap →
      dynDepthRank D nid (a.par.getD z h.cap) < dynDepthRank D nid z := dynDepthRank_dec hvalid
  have hpar_len : a.par.length = h.cap := hvalid.clRep.wellSized.2.1
  have hnid_x_lt : nid xNode < h.cap := hvalid.clRep.nid_lt xNode
  have hpath_ws : h.cap + nOrd + 16 < 2 ^ ws := by rw [show nOrd = h.cap from rfl, hcap]; exact hws_cap2
  sep_step from pathIn
  wr_set path := (dynNodePath D.tree xNode).map nid
  have hpath_model_eq : tdPathModel h.cap a.par fuelP (nid xNode) = path :=
    dynPathModel_eq_map_nid_of_fuel hvalid xNode hdep_le_fuel
  have hpath_len_eq : pathLen = path.length := by rw [hpathLen, hpath_model_eq]
  subst hpath_len_eq
  sep_apply (show Assn.list (h.pScr + dynScrZeroWords h)
      (tdPathModel pathIn.cap pathIn.parList pathIn.fuel pathIn.u) =
    Assn.list (h.pScr + dynScrZeroWords h) path from congrArg _ hpath_model_eq)
  sep_apply (show Assn.block (h.pScr + dynScrZeroWords h +
      (tdPathModel pathIn.cap pathIn.parList pathIn.fuel pathIn.u).length)
      (pathIn.capOut - (tdPathModel pathIn.cap pathIn.parList pathIn.fuel pathIn.u).length) =
    Assn.block (h.pScr + dynScrZeroWords h + path.length) (nOrd - path.length) from by rw [hpath_model_eq])
  refine dyn_se_hide_Hs fun Faut hFaut => ?_
  sep_step -- pAutScr := pOrder + cap
  have hpAut_eq : pAutScr = h.pScr + dynScrZeroWords h + nOrd := hpAutScr
  subst hpAut_eq
  refine dyn_se_unhide_Hs hFaut ?_
  have hbin' : D'.tree.IsBinary := hD'_tree ▸ hvalid.isBin
  have hpar_eq' : ∀ w : Fin m,
      a.par.getD (nid w) h.cap = match D'.tree.parent w with
      | none => h.cap
      | some p => nid p := fun w => by
    have hp0 := hvalid.clRep.parent_eq w; dsimp only [DynTDArrays.toClFlatTD] at hp0
    rw [hD'_tree]; cases hp' : D.tree.parent w <;> simp only [hp'] at hp0 ⊢ <;> exact hp0
  have hch_eq' : ∀ w : Fin m,
      let l := a.left.getD (nid w) h.cap; let r := a.right.getD (nid w) h.cap
      (l = h.cap → r = h.cap → D'.tree.children w = ∅) ∧
      (l < h.cap → r = h.cap → ∃ y : Fin m, nid y = l ∧ D'.tree.children w = {y}) ∧
      (l = h.cap → r < h.cap → ∃ z : Fin m, nid z = r ∧ D'.tree.children w = {z}) ∧
      (l < h.cap → r < h.cap → ∃ y z : Fin m, y ≠ z ∧ nid y = l ∧ nid z = r ∧
        D'.tree.children w = {y, z}) ∧
      l ≤ h.cap ∧ r ≤ h.cap := fun w => by rw [hD'_tree]; exact hvalid.clRep.children_eq w
  have hbl_eq' : ∀ w : Fin m, a.bagLen.getD (nid w) 0 = (D'.bag w).card := fun w => by
    rw [hD'_bag]; exact hvalid.clRep.bagLen_eq w
  have hbag_eq' : ∀ w : Fin m, flatRow a.bag (dynEllAut k + 1) (nid w) =
      encodeBagRow (dynEllAut k + 1) (D'.bag w) := fun w => by
    rw [hD'_bag]; exact hvalid.clRep.bag_eq w
  have hht_eq' : ∀ w : Fin m, a.height.getD (nid w) 0 = D'.tree.height w := fun w => by
    rw [hD'_tree]; exact hvalid.clRep.height_eq w
  have hsz_eq' : ∀ w : Fin m, a.size.getD (nid w) 0 = D'.tree.size w := fun w => by
    rw [hD'_tree]; exact hvalid.clRep.size_eq w
  have hadh' : ∀ w : Fin m, D'.adhesion w = D.adhesion w := fun w => by
    unfold RootedTD.adhesion; rw [hD'_tree, hD'_bag]; cases D.tree.parent w <;> simp [hD'_bag]
  have hcmp_eq' : ∀ w : Fin m, a.cmp.getD (nid w) 0 = (D'.component w).card := fun w => by
    have hcomp : D'.component w = D.component w := by
      unfold RootedTD.component RootedTD.bags; rw [hD'_tree, hadh' w]
      congr 1; exact Finset.biUnion_congr rfl fun u _ => hD'_bag u
    rw [hcomp]; exact hvalid.clRep.cmpsize_eq w
  have hpath_le_hL : (dynNodePath D.tree xNode).length ≤ leanHeightLimitLin M k s.n := by
    rw [dynNodePath_length]; have := dynDepth_succ_le_height_root D.tree xNode; wr_omega
  have hm_le_cap : m ≤ h.cap := by
    rw [hcap]; exact le_trans (le_of_lt hm_lt) (dynShrinkThreshLin_le_dynCap M k s.n)
  have hw_ell : D'.toRootedTD.WidthAtMost (dynEllAut k) := fun w => by
    have := hvalid.width_le w; unfold AnnotatedTD.toRootedTD at *; dsimp only at *
    rw [hD'_bag]; unfold dynEllAut; wr_omega
  have hpath_eq_D' : path = (dynNodePath D'.tree xNode).map nid := by rw [hD'_tree]
  -- Closure bottom-up rebuild
  let clIn : TdRebuildIn ClosureState := {
    cap := h.cap, ell := dynEllAut k, S := dynScl k, scrWords := clScr,
    order := (dynNodePath D'.tree xNode).map nid, parList := a.par, leftList := a.left, rightList := a.right,
    blList := a.bagLen, bagFlat := a.bag, edgesFlat := edges',
    dyn0 := ⟨a.height, a.size, a.cmp, a.clState⟩,
    hbOf := annSlotFinGraph D' nid,
    qOf := dynSlotRun hD' hbin' (closureAutomaton (leanSmallClosureC k) (dynEllAut k))
      (closureAutomaton_isSymmetric _ _) nid,
    ctx := [h.cCl, h.ell_aut] }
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
      hpar_eq' hch_eq' hbl_eq' hbag_eq' hedges'_row hht_eq' hsz_eq' hcmp_eq'
      (fun w hna => by
        rw [dynSlotRun_nid hD' hbin' _ _ hvalid.clRep.nid_inj w, hadh' w]
        rw [hoff_path _ _ w (by rwa [← hD'_tree])]
        exact hvalid.clRep.state_eq w)
      (by unfold clAutCtxOk; rw [hcCl, hell])
      (by dsimp only [clScr]; rw [clAutWrapScrWords_eq]; have := clMaxVerts_pos (leanSmallClosureC k) (dynEllAut k); wr_omega)
      (by
        rw [hcap]
        dsimp only [clScr, dynBagCap] at hws_cl ⊢
        have h2 : (dynNodePath D'.tree xNode).length ≤ leanHeightLimitLin M k s.n := by rw [hD'_tree]; exact hpath_le_hL
        wr_omega)
      hws_2nB
      (fun w dyn => dynPathRebuild_clExtraPre hD' hbin' xNode hm_le_cap hvalid.clRep.nid_lt
        hvalid.clRep.nid_inj hpar_eq' hch_eq' (by rw [hcap]; exact hws_cCl) hws_cl2 w dyn)
  have hcl_scr_le : 3 * (dynEllAut k + 1) + clScr ≤ nAut := by
    dsimp only [nAut]; rw [hB]; unfold dynBagCap; exact Nat.add_le_add_left (le_max_left _ _) _
  sep_apply (show Assn.list (h.pScr + dynScrZeroWords h) path =
      Assn.list (h.pScr + dynScrZeroWords h) clIn.order from congrArg _ hpath_eq_D')
  sep_apply (dyn_block_split_prefix (h.pScr + dynScrZeroWords h + nOrd) nAut
    (3 * (dynEllAut k + 1) + clScr) hcl_scr_le)
  have hcl_ord_len : path.length = clIn.order.length := congrArg List.length hpath_eq_D'
  rw [hcl_ord_len]
  sep_step from clIn with _ _ hcl_inv
  rw [← hcl_ord_len]
  sep_apply (dyn_block_split_prefix (h.pScr + dynScrZeroWords h + nOrd) nAut
    (3 * (dynEllAut k + 1) + clScr) hcl_scr_le).symm
  obtain ⟨hhL1_len, hsL1_len, hcL1_len, hclF_len, hcl_all⟩ :=
    dynPathRebuild_post (dyn0 := clIn.dyn0) hD' hbin'
      (fun ell => closureAutomaton (leanSmallClosureC k) ell) (closureAutomaton_isSymmetric _ _)
      (clStateRowRep (leanSmallClosureC k)) xNode hvalid.clRep.nid_lt hvalid.clRep.nid_inj
      hpar_eq' hch_eq' hht_eq' hsz_eq' hcmp_eq'
      (fun w hna => by
        rw [dynSlotRun_nid hD' hbin' _ _ hvalid.clRep.nid_inj w, hadh' w]
        rw [hoff_path _ _ w (by rwa [← hD'_tree])]
        exact hvalid.clRep.state_eq w)
      hcl_inv
  -- Witness bottom-up rebuild
  let A := witnessDTA (dynEllAut k) numColors φ
  have hsymW : (witAutFamily (dynEllAut k) numColors s'.colorMask A (dynEllAut k)).IsSymmetric :=
    hornerWitnessAutomaton_isSymmetric _ _ _ _
  let witIn : TdRebuildIn (WitnessStateOf (dynEllAut k) A.numStates) := {
    cap := h.cap, ell := dynEllAut k, S := dynSwit k A.numStates, scrWords := witScr,
    order := (dynNodePath D'.tree xNode).map nid, parList := a.par, leftList := a.left, rightList := a.right,
    blList := a.bagLen, bagFlat := a.bag, edgesFlat := edges',
    dyn0 := ⟨hL', sL', cL', a.witState⟩,
    hbOf := annSlotFinGraph D' nid,
    qOf := dynSlotRun hD' hbin' (witAutFamily (dynEllAut k) numColors s'.colorMask A (dynEllAut k)) hsymW nid,
    ctx := witCtxList (dynEllAut k) s'.n numColors s'.colorMask A }
  have hwit_pre : TdRebuildPre ws
      (witAutFamily (dynEllAut k) numColors s'.colorMask A)
      (witStateRepFamily (dynEllAut k) s'.n A.numStates)
      (witCtxOk (dynEllAut k) s'.n numColors s'.colorMask A)
      (witExtraPre (dynEllAut k) s'.n numColors A ws) witIn := by
    refine dynPathRebuild_pre hD' hbin' hw_ell
      (witAutFamily (dynEllAut k) numColors s'.colorMask A) hsymW
      (witStateRepFamily (dynEllAut k) s'.n A.numStates)
      (witCtxOk (dynEllAut k) s'.n numColors s'.colorMask A)
      (witExtraPre (dynEllAut k) s'.n numColors A ws)
      xNode hm_le_cap hvalid.witRep.nid_lt hvalid.witRep.nid_inj
      hvalid.witRep.wellSized.2.1 hvalid.witRep.wellSized.2.2.1 hvalid.witRep.wellSized.2.2.2.1
      hvalid.witRep.wellSized.2.2.2.2.1 hvalid.witRep.wellSized.2.2.2.2.2.1 hedges'_len
      hhL1_len hsL1_len hcL1_len hvalid.witRep.wellSized.2.2.2.2.2.2.2.2.2.2.2
      hpar_eq' hch_eq' hbl_eq' hbag_eq' hedges'_row
      (fun w => (hcl_all w).1) (fun w => (hcl_all w).2.1) (fun w => (hcl_all w).2.2.1)
      (fun w hna => by
        rw [dynSlotRun_nid hD' hbin' _ hsymW hvalid.witRep.nid_inj w, hadh' w]
        rw [hoff_path _ hsymW w (by rwa [← hD'_tree])]
        have hst := hvalid.witRep.state_eq w
        dsimp only [DynTDArrays.toWitFlatTD] at hst
        simpa only [hs'_n, hs'_col, witStateRepFamily, witAutFamily, A, hornerWitnessAutomaton] using hst)
      ⟨rfl, rfl⟩
      (witEvalScrWords_pos _)
      (by
        rw [hcap]
        dsimp only [witScr, dynBagCap, A] at hws_wit ⊢
        have h2 : (dynNodePath D'.tree xNode).length ≤ leanHeightLimitLin M k s.n := by rw [hD'_tree]; exact hpath_le_hL
        wr_omega)
      hws_2nB
      (fun w dyn => by
        rw [hs'_n]
        exact dynPathRebuild_witExtraPre hD' hbin' A xNode hvalid.witRep.nid_inj hws_wit2 w dyn)
  have hwit_scr_le : 3 * (dynEllAut k + 1) + witScr ≤ nAut := by
    dsimp only [nAut]; rw [hB]; unfold dynBagCap; exact Nat.add_le_add_left (le_max_right _ _) _
  have hwit_ctx_eq : witCtxList (dynEllAut h.k) s.n numColors s.colorMask
      (witnessDTA (dynEllAut h.k) numColors φ) = witIn.ctx := by
    dsimp only [witIn, A]; rw [hk, hs'_n, hs'_col]
  sep_apply (show Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
      (witnessDTA (dynEllAut h.k) numColors φ)) = Assn.list h.pWitCtx witIn.ctx from congrArg _ hwit_ctx_eq)
  sep_apply (dyn_block_split_prefix (h.pScr + dynScrZeroWords h + nOrd) nAut
    (3 * (dynEllAut k + 1) + witScr) hwit_scr_le)
  rw [hcl_ord_len]
  sep_step from witIn with _ _ hwit_inv
  rw [← hcl_ord_len]
  sep_apply (dyn_block_split_prefix (h.pScr + dynScrZeroWords h + nOrd) nAut
    (3 * (dynEllAut k + 1) + witScr) hwit_scr_le).symm
  sep_apply (show Assn.list (h.pScr + dynScrZeroWords h) witIn.order =
      Assn.list (h.pScr + dynScrZeroWords h) path from congrArg _ hpath_eq_D'.symm)
  sep_apply (show Assn.list h.pWitCtx witIn.ctx =
      Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s'.n numColors s'.colorMask
        (witnessDTA (dynEllAut h.k) numColors φ)) from by dsimp only [witIn, A]; rw [hk])
  obtain ⟨hhL2_len, hsL2_len, hcL2_len, hwitF_len, hwit_all⟩ :=
    dynPathRebuild_post (dyn0 := witIn.dyn0) hD' hbin'
      (witAutFamily (dynEllAut k) numColors s'.colorMask A) hsymW
      (witStateRepFamily (dynEllAut k) s'.n A.numStates)
      xNode hvalid.witRep.nid_lt hvalid.witRep.nid_inj hpar_eq' hch_eq'
      (fun w => (hcl_all w).1) (fun w => (hcl_all w).2.1) (fun w => (hcl_all w).2.2.1)
      (fun w hna => by
        rw [dynSlotRun_nid hD' hbin' _ hsymW hvalid.witRep.nid_inj w, hadh' w]
        rw [hoff_path _ hsymW w (by rwa [← hD'_tree])]
        have hst := hvalid.witRep.state_eq w
        dsimp only [DynTDArrays.toWitFlatTD] at hst
        simpa only [hs'_n, hs'_col, witStateRepFamily, witAutFamily, A, hornerWitnessAutomaton, witIn] using hst)
      hwit_inv
  have hpath_le_nOrd : path.length ≤ nOrd := by
    rw [show path.length = (dynNodePath D.tree xNode).length from List.length_map _, dynNodePath_length]
    exact hdep_le_cap
  sep_apply (dyn_list_block_rejoin (h.pScr + dynScrZeroWords h) nOrd path hpath_le_nOrd)
  sep_apply (dyn_block_split2 (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) nOrd nAut hscr_fit).symm
  have hpath_len_le : path.length ≤ leanHeightLimitLin M k s.n := by
    rw [show path.length = (dynNodePath D.tree xNode).length from List.length_map _]; exact hpath_le_hL
  have hfuel_le : fuelP ≤ leanHeightLimitLin M k s.n := by rw [← hhL]; exact Nat.min_le_left _ _
  apply SE.ret (EvalsTo.const hretVal_ws) rfl rfl
  refine le_trans (le_of_eq ?_) (hret_post hL'_1 sL'_1 cL'_1 stF' stF'_1 path.length fuelP
    hpath_len_le hfuel_le hhL2_len hsL2_len hcL2_len hclF_len hwitF_len
    (fun w => ⟨(hwit_all w).1, (hwit_all w).2.1, (hwit_all w).2.2.1⟩)
    (fun w => (hcl_all w).2.2.2)
    (fun w => by have := (hwit_all w).2.2.2; simpa only [hs'_n] using this)
    (c - 15 - ↑(K2 * (pathIn.fuel + 1)) - 11 -
      ↑(K3 * (path.length * (clEvalCost (leanSmallClosureC k) clIn.ell + clIn.ell + 2) + 1)) - 19 -
      ↑(K4 * (path.length * (witEvalCost (dynEllAut k)
        (witnessDTA (dynEllAut k) numColors φ).numStates + witIn.ell + 2) + 1)) - 19 -
      ↑((Expr.const retVal).size + 1))
    (by dsimp only [pathIn, clIn, witIn, Expr.size]; push_cast; wr_linarith) _)
  dsimp only [clIn, witIn]; simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl

end DynDelEdgeHelpers

/-! ## Section 3: Main Verification Theorem (`dynDelEdge_meets`) -/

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
  refine dyn_se_hide_Q fun Qpost hQpost => ?_
  have hwit_s := hwit (d.s.delEdge d.u d.v); clear hwit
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
  have hne : d.u ≠ d.v := by
    have := (d.s.edges_valid s(d.u, d.v) hedge).1; rwa [Sym2.mk_isDiag_iff] at this
  have hadj : d.s.adj.Adj d.u d.v := ⟨hne, hedge⟩
  sep_apply (dynDelEdgeBody_unfold d.h d.a d.s φ)
  wr_set xNode := d.D.toRootedTD.topEdgeNode hvalid.isAnn.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv)
  let clrIn : DynClearEdgeHIn := {
    cap := d.h.cap, n := d.s.n, B := d.h.B, u := d.u, v := d.v,
    topList := d.a.top, hList := d.a.height, blList := d.a.bagLen,
    bagFlat := d.a.bag, edgesFlat := d.a.edges,
    H := bagFinGraph (d.D.bag xNode) (d.D.edges xNode) }
  have hclrNode : dynClearEdgeHNode clrIn = d.nid xNode := dynClearEdgeHNode_eq_topEdgeNode hvalid hu hv hedge
  have htop_len : d.a.top.length = d.s.n := hvalid.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.1
  have htu_lt : d.a.top.getD d.u 0 < d.h.cap := by
    have h1 := hvalid.clRep.top_eq d.u hu; dsimp only [DynTDArrays.toClFlatTD] at h1
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1 ⊢; rw [h1]; exact hvalid.clRep.nid_lt _
  have htv_lt : d.a.top.getD d.v 0 < d.h.cap := by
    have h1 := hvalid.clRep.top_eq d.v hv; dsimp only [DynTDArrays.toClFlatTD] at h1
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
  have hclr_bagx : flatRow clrIn.bagFlat clrIn.B (dynClearEdgeHNode clrIn) = encodeBagRow clrIn.B clrIn.H.verts := by
    dsimp only [clrIn]; rw [hclrNode, hB, bagFinGraph_eq_mk_of_isAnnotatedTD hvalid.isAnn xNode]
    exact hvalid.clRep.bag_eq xNode
  have hclr_edgx : flatRow clrIn.edgesFlat (clrIn.B * clrIn.B) (dynClearEdgeHNode clrIn) = encodeClAdj clrIn.B clrIn.H := by
    dsimp only [clrIn]; rw [hclrNode, hB]; exact hvalid.clRep.edgeMat_eq xNode
  sep_step from clrIn
  clear hclr_ws hclr_can hclr_huH hclr_hvH hclr_hlen hclr_bllen hclr_baglen hclr_edgelen
    hclr_blx hclr_bagx hclr_edgx
  wr_set edges' := flatSetRow d.a.edges (d.h.B * d.h.B) (d.nid xNode)
    (encodeClAdj d.h.B ⟨d.D.bag xNode, (d.D.edges xNode).erase s(d.u, d.v)⟩) with hedges'_def
  have hedges'_eq : flatSetRow clrIn.edgesFlat (clrIn.B * clrIn.B) (dynClearEdgeHNode clrIn)
      (encodeClAdj clrIn.B ⟨clrIn.H.verts, clrIn.H.edges.erase s(clrIn.u, clrIn.v)⟩) = edges' := by
    dsimp only [clrIn]; rw [hclrNode, bagFinGraph_eq_mk_of_isAnnotatedTD hvalid.isAnn xNode]
  sep_apply (show Assn.list d.h.pEdges
      (flatSetRow clrIn.edgesFlat (clrIn.B * clrIn.B) (dynClearEdgeHNode clrIn)
        (encodeClAdj clrIn.B ⟨clrIn.H.verts, clrIn.H.edges.erase s(clrIn.u, clrIn.v)⟩)) =
    Assn.list d.h.pEdges edges' from congrArg _ hedges'_eq)
  wr_set D' := dynDelEdgeTD d.D xNode d.u d.v
  have hD' : D'.IsAnnotatedTD (d.s.delEdge d.u d.v).adj (Finset.range d.s.n) :=
    dynDelEdgeTD_isAnnotatedTD hvalid.isAnn hu hv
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
      rw [bagFinGraph_eq_mk_of_isAnnotatedTD hD' xNode]; simp [D', dynDelEdgeTD]
    · rw [hedges'_def, hB]; unfold dynBagCap
      rw [flatRow_flatSetRow_ne hedges_len0 (encodeClAdj_length _ _)
        (hvalid.clRep.nid_lt xNode) (hvalid.clRep.nid_lt w) (fun heq => hwx (hvalid.clRep.nid_inj heq))]
      have h0 := hvalid.clRep.edgeMat_eq w; dsimp only [DynTDArrays.toClFlatTD] at h0
      simpa [D', dynDelEdgeTD, hwx] using h0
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
    (by dsimp only [clrIn, List.prod_cons, List.prod_nil, mul_one]; ac_rfl) ?_
  rw [hclrNode]
  refine dynDualRebTail_se φ (s' := d.s.delEdge d.u d.v) (D' := D') (xNode := xNode) (retVal := 0)
    hpath hcl hwit_s hvalid rfl rfl hD' rfl (fun _ => rfl) hedges'_len hedges'_row
    (fun A hsym w hna => dynRun_eq_off_path_delEdge hvalid.isAnn hvalid.isBin hu hv A hsym w hna)
    hm_lt hht_lt hscr_le hpScr_end
    hws_all.2.2.1 hws_all.2.2.2.1 hws_all.2.2.2.2.1 hws_all.2.2.2.2.2.1
    hws_all.2.2.2.2.2.2.1 hws_all.2.2.2.2.2.2.2.1 hws_all.2.2.2.2.2.2.2.2.1
    hws_all.2.2.2.2.2.2.2.2.2.1 (Nat.two_pow_pos ws) ?_
  intro hL2 sL2 cL2 stCl stWit pathLen fuelP hpl_le hfuel_le hhL2 hsL2 hcL2 hclF hwitF hstats hcl_st hwit_st c_rem hc_rem R
  let a' : DynTDArrays :=
    { d.a with edges := edges', height := hL2, size := sL2, cmp := cL2, clState := stCl, witState := stWit }
  have hvalid' : DynTDCoreValid M k φ d.h a' (d.s.delEdge d.u d.v) D' d.nid :=
    dynDelEdge_coreValid hvalid hu hv hhL2 hsL2 hcL2 hclF hwitF hstats hcl_st hwit_st
  have hcost_nat : K1 * (clrIn.B + 1) + K2 * (fuelP + 1) +
      K3 * (pathLen * (clEvalCost (leanSmallClosureC k) (dynEllAut k) + dynEllAut k + 2) + 1) +
      K4 * (pathLen * (witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates + dynEllAut k + 2) + 1) + 250 ≤
      (K1 + K2 + K3 + K4 + 250) * dynDelEdgeCost M k numColors φ d.s.n := by
    have h1 := dynEdgeMut_cost_bound (K0 := 0) (K1 := K1) (K2 := K2) (K3 := K3) (K4 := K4) (c0 := 250)
      (M := M) (k := k) (numColors := numColors) (n := d.s.n) (φ := φ) hpl_le
    simp only [Nat.zero_mul, Nat.zero_add] at h1
    have hf2 : K2 * (fuelP + 1) ≤ K2 * (leanHeightLimitLin M k d.s.n + 2) := Nat.mul_le_mul_left K2 (by wr_omega)
    dsimp only [clrIn] at *; rw [hB]; wr_omega
  subst hQpost
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of d.h (Assn.le_iSup_of a' (Assn.le_iSup_of D' le_rfl))) le_rfl)
  refine Assn.mul_le_mul_of_le ?_ (Assn.credits_le_gc ?_)
  · conv_rhs => rw [mul_assoc, mul_assoc]
    refine Assn.le_pure_mul ⟨rfl, DynHdr.FixedEq.refl d.h, hvalid', rfl, hm_lt, hht_lt⟩ (le_of_eq ?_)
    rw [dynDelEdgeHeap_hdr_split, dynDelEdgeBody_unfold]
    rw [show dynDelEdgeFrame d.h a' φ = dynDelEdgeFrame d.h d.a φ from rfl]
    dsimp only [a']; ac_rfl
  · have hZ := Nat.cast_le (α := ℤ).mpr hcost_nat
    dsimp only [Expr.size] at *
    push_cast at hZ hc_rem ⊢; wr_linarith only [hZ, hc_rem]

end DynDelEdgeProof

end MinorDecomp.Dyn
