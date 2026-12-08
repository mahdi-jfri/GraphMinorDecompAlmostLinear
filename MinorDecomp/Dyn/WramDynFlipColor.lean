module

public import MinorDecomp.Dyn.WramDynOpsRebuild

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Vertex Colour Flip Operation (`dynFlipColor`)

Implements and verifies `dynFlipColor (flipP pathP witRebP : ℕ) (b, u, col)`, the steady-state
vertex-colour flip operation of the dynamic bounded-treewidth MSO₂ data structure
(`[Dyn2023, Lemma 3.9 & §7.1]`, `[KPS, Theorem 4.4]`):

1. Loads the active pointers and scalar parameters from the 36-word `DynHdr` at `b`.
2. Calls `tdFlipVertexColor` (`flipP`) on `pWitCtx + 8` to XOR bit `1 <<< col` into vertex `u`'s
   packed colour mask inside the witness context table.
3. Reads `tu := mem[pTop + u]` (`nid (topNode u)`).
4. Calls `tdPathToRootH` (`pathP`) to write the root path from `tu` into
   `pScr + dynScrZeroWords h` (at most `m < shrinkT ≤ cap` words, leaving the zero prefix intact).
5. Calls `witTdRebuildBottomUp` (`witRebP`) along that path using scratch after
   `pOrder + cap`. The closure automaton depends only on the underlying graph and is
   completely untouched.

Exports `dynFlipColorScrWords`, `dynScrZeroWords_add_flipColorScr_le_initScrSize`,
`dynFlipColorWorkFactor`, `dynFlipColorCost`, `DynFlipColorIn`,
`dynFlipColorOpSpec`, and `dynFlipColor_meets`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Procedure, Cost Function, and Operation Specification -/

section DynFlipColorDef

/-- Non-zero scratch words needed by `dynFlipColor` (placed after `dynScrZeroWords h`):
`dynCap M k n` words for the root path `pOrder` (`pathLen ≤ m < shrinkT ≤ cap`), followed by
`3 * B + witEvalScrWords ell` words for the bottom-up witness rebuild. -/
def dynFlipColorScrWords (M k n : ℕ) : ℕ :=
  let ell := dynEllAut k
  let B := dynBagCap k
  dynCap M k n + (3 * B + witEvalScrWords ell)

/-- `dynFlipColor`'s scratch need fits inside the scratch arena `dynInitScrSize M k n` allocated by
`dynInit`, after the `dynScrZeroWords h` zero prefix. -/
theorem dynScrZeroWords_add_flipColorScr_le_initScrSize {M k n : ℕ} {h : DynHdr}
    (hn : h.n = n) (hcap : h.cap = dynCap M k n) :
    dynScrZeroWords h + dynFlipColorScrWords M k n ≤ dynInitScrSize M k n := by
  have h1 := dynShrinkScrWords_ge_witRebuild M k n
  have h2 := n_add_dynCap_le_refScr M k n
  unfold dynScrZeroWords dynFlipColorScrWords dynInitScrSize
  rw [hn, hcap]
  dsimp only at h1 ⊢
  wr_omega

/-- Parameter-only work factor per node on the root path of `dynFlipColor` (independent of `n`). -/
def dynFlipColorWorkFactor (k numColors : ℕ) (φ : MSO2Formula numColors) : ℕ :=
  let ell := dynEllAut k
  let Q := (witnessDTA ell numColors φ).numStates
  (witEvalCost ell Q + ell + 2) + 4

/-- Named asymptotic cost function for `dynFlipColor`: `O_{k, numColors, φ}(heightL + 1)`. -/
def dynFlipColorCost (M k numColors : ℕ) (φ : MSO2Formula numColors) (n : ℕ) : ℕ :=
  dynFlipColorWorkFactor k numColors φ * (leanHeightLimitLin M k n + 1)

/-- Deterministic steady-state vertex-colour flip procedure `dynFlipColor (b, u, col)`. -/
wram_def dynFlipColor (flipP pathP witRebP : ℕ) (b, u, col) {
  n := mem[b]
  ell := mem[b + 3]
  cap := mem[b + 6]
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
  pWitState := mem[b + 27]
  pWitCtx := mem[b + 29]
  pScr := mem[b + 33]
  pVCol := pWitCtx + 8
  _r0 := flipP(pVCol, u, col)
  tu := mem[pTop + u]
  z := n + cap
  pOrder := pScr + z
  pOrder := pOrder + z
  pathLen := pathP(pPar, pOrder, cap, tu)
  pAutScr := pOrder + cap
  _r1 := witRebP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pWitState,
                 pOrder, pathLen, cap, ell, sWit, pWitCtx, pAutScr)
  return 0
}

/-- Ghost input bundle for `dynFlipColorOpSpec`. -/
structure DynFlipColorIn (numColors : ℕ) where
  hp : ℕ
  b : ℕ
  h : DynHdr
  a : DynTDArrays
  s : ColoredGraph numColors
  m : ℕ
  D : AnnotatedTD (Fin m)
  nid : Fin m → ℕ
  u : ℕ
  hu : u < s.n
  col : Fin numColors

/-- Layer-2 operation specification of `dynFlipColor` in the `dynRep` memory form:
owns `DynTDCoreHeap`, the zero scratch prefix `Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0)`,
and the scratch block after it; preserves the header (`h'.FixedEq h`), the annotated tree
decomposition `d.D` (hence `tdPotential`), `DynTDCoreValid`, and both steady-state thresholds for
`d.s.flipColor d.hu d.col`, under the single word-size condition
`d.hp + dynOpsWsBound M k numColors φ d.s.n < 2 ^ ws`. -/
noncomputable def dynFlipColorOpSpec (ws M k numColors : ℕ) (φ : MSO2Formula numColors) :
    Spec (DynFlipColorIn numColors) where
  pre := fun d args =>
    ⌜args = [d.b, d.u, d.col.1] ∧
      DynTDCoreValid M k φ d.h d.a d.s d.D d.nid ∧
      d.m < leanShrinkThreshLin M k d.s.n ∧
      d.D.tree.height d.D.tree.root < leanHeightLimitLin M k d.s.n ∧
      dynScrZeroWords d.h + dynFlipColorScrWords M k d.s.n ≤ d.h.scrSize ∧
      d.hp + dynOpsWsBound M k numColors φ d.s.n < 2 ^ ws⌝ *
    DynTDCoreHeap d.b d.h d.a d.s φ *
    Assn.list d.h.pScr (List.replicate (dynScrZeroWords d.h) 0) *
    Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h)
  post := fun d args _ =>
    ⨆ (h' : DynHdr) (a' : DynTDArrays),
      ⌜args = [d.b, d.u, d.col.1] ∧
        h'.FixedEq d.h ∧
        DynTDCoreValid M k φ h' a' (d.s.flipColor d.hu d.col) d.D d.nid ∧
        d.m < leanShrinkThreshLin M k (d.s.flipColor d.hu d.col).n ∧
        d.D.tree.height d.D.tree.root < leanHeightLimitLin M k (d.s.flipColor d.hu d.col).n⌝ *
      DynTDCoreHeap d.b h' a' (d.s.flipColor d.hu d.col) φ *
      Assn.list h'.pScr (List.replicate (dynScrZeroWords h') 0) *
      Assn.block (h'.pScr + dynScrZeroWords h') (h'.scrSize - dynScrZeroWords h')

end DynFlipColorDef

/-! ## Section 2: Private Heap, Word-Size, and Cost Helpers -/

section DynFlipColorHelpers

private def dynFlipColorFrame {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pDep a.dep *
  Assn.list h.pClState a.clState *
  Assn.list h.pClCtx [h.cCl, h.ell_aut] *
  Assn.list h.pWitAcc (acceptTableList (witnessDTA (dynEllAut h.k) numColors φ)) *
  Assn.list h.pFree a.freeStack

private def dynFlipColorRest {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pPar a.par * Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
  Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag * Assn.list h.pEdges a.edges *
  Assn.list h.pHeight a.height * Assn.list h.pSize a.size * Assn.list h.pCmp a.cmp *
  Assn.list h.pWitState a.witState *
  dynFlipColorFrame h a φ

private def dynFlipColorBody {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pTop a.top *
  Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
    (witnessDTA (dynEllAut h.k) numColors φ)) *
  dynFlipColorRest h a φ

private lemma dynFlipColorHeap_hdr_split {numColors : ℕ} (b : ℕ) (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) :
    DynTDCoreHeap b h a s φ = Assn.list b h.toList * dynFlipColorBody h a s φ := by
  unfold DynTDCoreHeap dynFlipColorBody dynFlipColorRest dynFlipColorFrame
  dsimp only
  ac_rfl

private lemma dynFlipColorBody_unfold {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) :
    dynFlipColorBody h a s φ =
      Assn.list h.pTop a.top *
      Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
        (witnessDTA (dynEllAut h.k) numColors φ)) *
      dynFlipColorRest h a φ := rfl

private lemma dynFlipColorRest_unfold {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (φ : MSO2Formula numColors) :
    dynFlipColorRest h a φ =
      Assn.list h.pPar a.par * Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
      Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag * Assn.list h.pEdges a.edges *
      Assn.list h.pHeight a.height * Assn.list h.pSize a.size * Assn.list h.pCmp a.cmp *
      Assn.list h.pWitState a.witState *
      dynFlipColorFrame h a φ := rfl

private lemma dynWitCtxList_split {ℓ n numColors : ℕ} (p : ℕ)
    (vcol : ℕ → Fin (2 ^ numColors))
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool))) :
    Assn.list p (witCtxList ℓ n numColors vcol A) =
      Assn.list p [ℓ, n, numColors, A.numStates, A.init.1, localColCount ℓ,
                   3 ^ (ℓ + 1), 2 ^ numColors] *
      Assn.list (p + 8) ((List.range n).map fun v => (vcol v).1) *
      Assn.list (p + 8 + n) (encodeWitDelta A) := by
  unfold witCtxList
  rw [Assn.list_append, Assn.list_append]
  have hlen8 : ([ℓ, n, numColors, A.numStates, A.init.1, localColCount ℓ,
      3 ^ (ℓ + 1), 2 ^ numColors] : List ℕ).length = 8 := rfl
  simp only [List.length_append, hlen8, List.length_map, List.length_range, Nat.add_assoc]

private lemma dynWitCtxList_flipColor_assn {numColors : ℕ} (ℓ p : ℕ)
    (s : ColoredGraph numColors) {u : ℕ} (hu : u < s.n) (col : Fin numColors)
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool))) :
    let vcols := (List.range s.n).map fun v => (s.colorMask v).1
    Assn.list p [ℓ, s.n, numColors, A.numStates, A.init.1, localColCount ℓ,
                 3 ^ (ℓ + 1), 2 ^ numColors] *
      Assn.list (p + 8) (vcols.set u ((vcols.getD u 0) ^^^ (1 <<< col.1))) *
      Assn.list (p + 8 + s.n) (encodeWitDelta A) =
    Assn.list p (witCtxList ℓ s.n numColors (s.flipColor hu col).colorMask A) := by
  intro vcols
  rw [dynWitCtxList_flipColor ℓ s hu col A, Assn.list_append, Assn.list_append]
  have hlen8 : ([ℓ, s.n, numColors, A.numStates, A.init.1, localColCount ℓ,
      3 ^ (ℓ + 1), 2 ^ numColors] : List ℕ).length = 8 := rfl
  simp only [List.length_append, hlen8, List.length_set, List.length_map, List.length_range,
    vcols, Nat.add_assoc]

private lemma dynFlipScr_split (p total n1 n2 : ℕ) (h : n1 + n2 ≤ total) :
    Assn.block p total =
      Assn.block p n1 * Assn.block (p + n1) n2 * Assn.block (p + n1 + n2) (total - (n1 + n2)) := by
  have h1 : total = n1 + (n2 + (total - (n1 + n2))) := by wr_omega
  conv_lhs => rw [h1, Assn.block_add, Assn.block_add]
  rw [Nat.add_assoc, mul_assoc]

private lemma dynFlipList_block_rejoin (p capOut : ℕ) (xs : List ℕ) (hle : xs.length ≤ capOut) :
    Assn.list p xs * Assn.block (p + xs.length) (capOut - xs.length) ≤ Assn.block p capOut := by
  have h1 : Assn.list p xs ≤ Assn.block p xs.length := Assn.list_le_block rfl
  have h2 := Assn.mul_le_mul_of_le h1 (le_refl (Assn.block (p + xs.length) (capOut - xs.length)))
  rw [← Assn.block_add, show xs.length + (capOut - xs.length) = capOut by wr_omega] at h2
  exact h2

private lemma dynFlipColor_ws_facts {numColors ws M k n : ℕ} {φ : MSO2Formula numColors} {hp : ℕ}
    (hM : 1 ≤ M) (hws : hp + dynOpsWsBound M k numColors φ n < 2 ^ ws) :
    let ell := dynEllAut k
    let B := dynBagCap k
    let cap := dynCap M k n
    let A := witnessDTA ell numColors φ
    let Q := A.numStates
    let Swit := dynSwit k Q
    let σ := treeAlphabetSize ell (2 ^ numColors) 1
    let hL := leanHeightLimitLin M k n
    let witScr := witEvalScrWords ell
    2 ^ numColors < 2 ^ ws ∧
    cap + cap + 16 < 2 ^ ws ∧
    cap + cap * (B * B) + cap * Swit + 3 * B + witScr + hL + 64 < 2 ^ ws ∧
    2 * n + B < 2 ^ ws ∧
    n + Swit + σ * 2 * Q * Q + witScr + 64 < 2 ^ ws ∧
    n + cap < 2 ^ ws := by
  intro ell B cap A Q Swit σ hL witScr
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
  have hSwit_le : Swit ≤ cap * Swit := Nat.le_mul_of_pos_left Swit (by wr_omega)
  change cap + cap * (B * B) + cap * dynScl k + cap * Swit + 3 * B +
    clAutWrapScrWords (leanSmallClosureC k) ell + witScr + hL +
    2 * leanSmallClosureC k * (cap + 1) + n + 2 ^ numColors + 3 ^ B + σ * 2 * Q * Q + Q + 256 <
    2 ^ ws at hbound
  generalize 2 ^ numColors = p2 at hbound ⊢
  generalize 3 ^ B = p3 at hbound
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma dynFlipColor_cost_bound {K1 K2 K3 M k numColors n pathLen : ℕ}
    {φ : MSO2Formula numColors}
    (hlen : pathLen ≤ leanHeightLimitLin M k n) :
    let ell := dynEllAut k
    let Q := (witnessDTA ell numColors φ).numStates
    let hL := leanHeightLimitLin M k n
    K1 * 1 + K2 * (hL + 2) + K3 * (pathLen * (witEvalCost ell Q + ell + 2) + 1) + 200 ≤
      (K1 + K2 + K3 + 200) * dynFlipColorCost M k numColors φ n := by
  intro ell Q hL
  unfold dynFlipColorCost dynFlipColorWorkFactor
  dsimp only
  wr_set W3 := witEvalCost ell Q + ell + 2
  wr_set W := W3 + 4
  have h1 : K1 * 1 ≤ K1 * (W * (hL + 1)) :=
    Nat.mul_le_mul_left K1 (Nat.mul_pos (by wr_omega) (by wr_omega))
  have h2 : K2 * (hL + 2) ≤ K2 * (W * (hL + 1)) := by
    have : hL + 2 ≤ 4 * (hL + 1) := by wr_omega
    exact Nat.mul_le_mul_left K2 (le_trans this (Nat.mul_le_mul_right (hL + 1) (by wr_omega : 4 ≤ W)))
  have h3 : K3 * (pathLen * W3 + 1) ≤ K3 * (W * (hL + 1)) := by
    have ha : pathLen * W3 ≤ hL * W3 := Nat.mul_le_mul_right W3 hlen
    have hb : hL * W3 + 1 ≤ (hL + 1) * W3 := by
      have : (hL + 1) * W3 = hL * W3 + W3 := by ring
      have : 1 ≤ W3 := by wr_omega
      wr_omega
    have hc : (hL + 1) * W3 ≤ (hL + 1) * W := Nat.mul_le_mul_left (hL + 1) (by wr_omega)
    rw [Nat.mul_comm (hL + 1) W] at hc
    exact Nat.mul_le_mul_left K3 (le_trans (by wr_omega) hc)
  have h4 : 200 ≤ 200 * (W * (hL + 1)) :=
    Nat.le_mul_of_pos_right 200 (Nat.mul_pos (by wr_omega) (by wr_omega))
  have hsum : (K1 + K2 + K3 + 200) * (W * (hL + 1)) =
      K1 * (W * (hL + 1)) + K2 * (W * (hL + 1)) + K3 * (W * (hL + 1)) +
      200 * (W * (hL + 1)) := by ring
  change K1 * 1 + K2 * (hL + 2) + K3 * (pathLen * W3 + 1) + 200 ≤
    (K1 + K2 + K3 + 200) * (W * (hL + 1))
  wr_omega

end DynFlipColorHelpers

/-! ## Section 3: Main Verification Theorems (`dynFlipColor_meets`) -/

section DynFlipColorProof

set_option maxHeartbeats 1200000 in
/-- Exact correctness and cost bound of `dynFlipColor` given verified callees `tdFlipVertexColor`,
`tdPathToRootH`, and `witTdRebuildBottomUp`. -/
theorem dynFlipColor_meets {ws M k numColors : ℕ} (φ : MSO2Formula numColors)
    {prog : Program} {f flipP pathP witRebP K1 K2 K3 : ℕ}
    (hp : prog.procs[f]? = some (dynFlipColor flipP pathP witRebP))
    (hflip : Meets ws prog flipP ((tdFlipVertexColorSpec ws).withCost fun _ _ => K1 * 1))
    (hpath : Meets ws prog pathP ((tdPathToRootHSpec ws).withCost fun d _ => K2 * (d.fuel + 1)))
    (hwit : ∀ (s : ColoredGraph numColors),
      Meets ws prog witRebP
        ((tdRebuildBottomUpSpec ws
          (witAutFamily (dynEllAut k) numColors s.colorMask (witnessDTA (dynEllAut k) numColors φ))
          (witStateRepFamily (dynEllAut k) s.n (witnessDTA (dynEllAut k) numColors φ).numStates)
          (witCtxOk (dynEllAut k) s.n numColors s.colorMask (witnessDTA (dynEllAut k) numColors φ))
          (witExtraPre (dynEllAut k) s.n numColors (witnessDTA (dynEllAut k) numColors φ) ws)).withCost
          fun d _ => K3 * (d.order.length *
            (witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates + d.ell + 2) + 1))) :
    Meets ws prog f ((dynFlipColorOpSpec ws M k numColors φ).withCost fun d _ =>
      (K1 + K2 + K3 + 200) * dynFlipColorCost M k numColors φ d.s.n) := by
  sep_enter d with hvalid hm_lt hht_lt hscr_le hws_hp
  have hwit_s := hwit (d.s.flipColor d.hu d.col)
  clear hwit
  have hM : 1 ≤ M := hvalid.one_le_M
  -- Bundle heavy bounds into conjunctions so `assumption`/`omega`/`subst` never unfold them
  have hws_all := dynFlipColor_ws_facts hM hws_hp
  have hscr_pos : 0 < d.h.scrSize - dynScrZeroWords d.h := by
    have := dynCap_pos M k d.s.n
    unfold dynFlipColorScrWords at hscr_le; dsimp only at hscr_le; wr_omega
  have hbounds : d.m < leanShrinkThreshLin M k d.s.n ∧
      d.D.tree.height d.D.tree.root < leanHeightLimitLin M k d.s.n ∧
      dynScrZeroWords d.h + dynFlipColorScrWords M k d.s.n ≤ d.h.scrSize :=
    ⟨hm_lt, hht_lt, hscr_le⟩
  clear hws_hp hm_lt hht_lt hscr_le
  -- Extract `hpScr_end` and `hb_end` with `dynFlipColorBody` folded (only 4 live atoms)
  sep_apply (show Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h) =
    ⨆ scrInit : List ℕ, ⌜scrInit.length = d.h.scrSize - dynScrZeroWords d.h⌝ *
      Assn.list (d.h.pScr + dynScrZeroWords d.h) scrInit from rfl)
  sep_words
  have hpScr_end : d.h.pScr + d.h.scrSize ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5
  sep_apply (Assn.list_le_block (a := d.h.pScr + dynScrZeroWords d.h) h)
  sep_apply (dynFlipColorHeap_hdr_split d.b d.h d.a d.s φ)
  have htoList_len : d.h.toList.length = 36 := d.h.toList_length
  sep_words
  have hb_end : d.b + 36 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5 hwords_6
  -- Step through 18 header loads with only 4 live atoms and no heavy bounds in context
  sep_step -- n := mem[b]
  have hn1 : n = d.h.n := hn; subst hn1
  sep_step -- ell := mem[b + 3]
  have hell1 : ell = d.h.ell_aut := hell; subst hell1
  sep_step -- cap := mem[b + 6]
  have hcap1 : cap = d.h.cap := hcap; subst hcap1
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
  sep_step -- pWitState := mem[b + 27]
  have hpWitS1 : pWitState = d.h.pWitState := hpWitState; subst hpWitS1
  sep_step -- pWitCtx := mem[b + 29]
  have hpWitCtx1 : pWitCtx = d.h.pWitCtx := hpWitCtx; subst hpWitCtx1
  sep_step -- pScr := mem[b + 33]
  have hpScr1 : pScr = d.h.pScr := hpScr; subst hpScr1
  -- Expose `pTop` and `pWitCtx` while keeping `dynFlipColorRest` folded (only 6 live atoms)
  sep_apply (dynFlipColorBody_unfold d.h d.a d.s φ)
  have hu : d.u < d.s.n := d.hu
  have htop_len : d.a.top.length = d.s.n := hvalid.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.1
  have hwitCtx_len_ge : 8 + d.s.n ≤
      (witCtxList (dynEllAut d.h.k) d.s.n numColors d.s.colorMask
        (witnessDTA (dynEllAut d.h.k) numColors φ)).length := by
    unfold witCtxList
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range]
    wr_omega
  sep_words
  have hpTop_end : d.h.pTop + d.s.n ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  have hpWitCtx_8 : d.h.pWitCtx + 8 < 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5 hwords_6 hwords_7 hwords_8
  -- Unpack scalar equalities now that all header loads and `sep_words` are done
  obtain ⟨hn, hk, hnc, hell, hB, hcCl, hcap, hshT, hhL, hhC, hScl, hSwit, hQ, hMeq⟩ := hvalid.params
  obtain ⟨hm_lt, hht_lt, hscr_le⟩ := hbounds
  wr_set A := witnessDTA (dynEllAut k) numColors φ
  -- Split `witCtxList` into header + `vcols` (at `pWitCtx + 8`) + `delta`
  have hwitCtx_hk : Assn.list d.h.pWitCtx (witCtxList (dynEllAut d.h.k) d.s.n numColors d.s.colorMask
        (witnessDTA (dynEllAut d.h.k) numColors φ)) =
      Assn.list d.h.pWitCtx (witCtxList (dynEllAut k) d.s.n numColors d.s.colorMask A) := by
    dsimp only [A]; rw [hk]
  sep_apply hwitCtx_hk
  sep_apply (dynWitCtxList_split d.h.pWitCtx d.s.colorMask A)
  -- Call 1: `tdFlipVertexColor` on `pWitCtx + 8`
  sep_step -- pVCol := pWitCtx + 8
  have hpVCol1 : pVCol = d.h.pWitCtx + 8 := hpVCol; subst hpVCol1
  wr_set vcols := (List.range d.s.n).map fun v => (d.s.colorMask v).1
  have hu_vcols : d.u < vcols.length := by simp [vcols]; exact hu
  have hcol_ws : 2 ^ d.col.1 < 2 ^ ws :=
    lt_trans (Nat.pow_lt_pow_right (by wr_omega : 1 < 2) d.col.2) hws_all.1
  sep_step from (vcols, d.u, d.col.1)
  clear hcol_ws hu_vcols
  -- Rejoin `witCtxList` for `s' = d.s.flipColor d.hu d.col`
  wr_set s' := d.s.flipColor d.hu d.col
  sep_apply (dynWitCtxList_flipColor_assn (dynEllAut k) d.h.pWitCtx d.s d.hu d.col A)
  -- Load `tu := mem[pTop + u]`
  wr_set xNode := d.D.toRootedTD.topNode hvalid.isAnn.1 (Finset.mem_range.mpr hu)
  have htop_u : d.a.top[d.u]'(by wr_omega) = d.nid xNode := by
    have h1 : d.a.top.getD d.u d.h.cap = d.nid xNode := hvalid.clRep.top_eq d.u hu
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at h1
  sep_step -- tu := mem[pTop + u]
  have htu_eq : tu = d.nid xNode := by rw [htu, htop_u]
  subst htu_eq
  -- Now unfold `dynFlipColorRest` for `tdPathToRootH` and `witTdRebuildBottomUp`
  sep_apply (dynFlipColorRest_unfold d.h d.a φ)
  -- Split scratch block: `pOrder` (len `cap`) + `pAutScr` (len `3 * B + witScr`) + rest
  let nOrd := d.h.cap
  let fuelP := min d.h.heightL d.h.cap
  wr_set witScr := witEvalScrWords (dynEllAut k)
  wr_set nAut := 3 * d.h.B + witScr
  have hscr_fit : nOrd + nAut ≤ d.h.scrSize - dynScrZeroWords d.h := by
    unfold dynFlipColorScrWords at hscr_le; dsimp only at hscr_le
    dsimp only [nOrd, nAut, witScr]; rw [hcap, hB]; wr_omega
  have hz_ws : d.h.n + d.h.cap < 2 ^ ws := by rw [hn, hcap]; exact hws_all.2.2.2.2.2
  have hpScr_z1 : d.h.pScr + (d.h.n + d.h.cap) < 2 ^ ws := by
    unfold dynScrZeroWords at hpScr_end hscr_le; wr_omega
  have hpOrd_eq : d.h.pScr + (d.h.n + d.h.cap) + (d.h.n + d.h.cap) =
      d.h.pScr + dynScrZeroWords d.h := by
    unfold dynScrZeroWords; wr_omega
  have hpOrd_ws : d.h.pScr + dynScrZeroWords d.h < 2 ^ ws := by wr_omega
  have hpAut_ws : d.h.pScr + dynScrZeroWords d.h + d.h.cap < 2 ^ ws := by
    have : 1 ≤ nAut := by dsimp only [nAut]; have := dynBagCap_ge_19 k; rw [hB]; wr_omega
    dsimp only [nOrd] at hscr_fit; wr_omega
  sep_apply (dynFlipScr_split (d.h.pScr + dynScrZeroWords d.h)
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
  -- Call 3: Witness bottom-up rebuild along `path`
  have hpath_le_hL : (dynNodePath d.D.tree xNode).length ≤ leanHeightLimitLin M k d.s.n := by
    rw [dynNodePath_length]
    have := dynDepth_succ_le_height_root d.D.tree xNode; wr_omega
  have hm_le_cap : d.m ≤ d.h.cap := by
    rw [hcap]; exact le_trans (le_of_lt hm_lt) (dynShrinkThreshLin_le_dynCap M k d.s.n)
  have hw_ell : d.D.toRootedTD.WidthAtMost (dynEllAut k) := fun w =>
    le_trans (hvalid.width_le w) (by unfold dynEllAut; wr_omega)
  have hsymW : (witAutFamily (dynEllAut k) numColors s'.colorMask A (dynEllAut k)).IsSymmetric :=
    hornerWitnessAutomaton_isSymmetric _ _ _ _
  have hD_s' : d.D.IsAnnotatedTD s'.adj (Finset.range d.s.n) := hvalid.isAnn
  let witIn : TdRebuildIn (WitnessStateOf (dynEllAut k) A.numStates) := {
    cap := d.h.cap, ell := dynEllAut k, S := dynSwit k A.numStates, scrWords := witScr,
    order := path, parList := d.a.par, leftList := d.a.left, rightList := d.a.right,
    blList := d.a.bagLen, bagFlat := d.a.bag, edgesFlat := d.a.edges,
    dyn0 := ⟨d.a.height, d.a.size, d.a.cmp, d.a.witState⟩,
    hbOf := annSlotFinGraph d.D d.nid,
    qOf := dynSlotRun hD_s' hvalid.isBin
      (witAutFamily (dynEllAut k) numColors s'.colorMask A (dynEllAut k)) hsymW d.nid,
    ctx := witCtxList (dynEllAut k) d.s.n numColors s'.colorMask A }
  have hwit_pre : TdRebuildPre ws
      (witAutFamily (dynEllAut k) numColors s'.colorMask A)
      (witStateRepFamily (dynEllAut k) d.s.n A.numStates)
      (witCtxOk (dynEllAut k) d.s.n numColors s'.colorMask A)
      (witExtraPre (dynEllAut k) d.s.n numColors A ws) witIn := by
    refine dynPathRebuild_pre hD_s' hvalid.isBin hw_ell
      (witAutFamily (dynEllAut k) numColors s'.colorMask A) hsymW
      (witStateRepFamily (dynEllAut k) d.s.n A.numStates)
      (witCtxOk (dynEllAut k) d.s.n numColors s'.colorMask A)
      (witExtraPre (dynEllAut k) d.s.n numColors A ws)
      xNode hm_le_cap hvalid.witRep.nid_lt hvalid.witRep.nid_inj
      hvalid.witRep.wellSized.2.1 hvalid.witRep.wellSized.2.2.1 hvalid.witRep.wellSized.2.2.2.1
      hvalid.witRep.wellSized.2.2.2.2.1 hvalid.witRep.wellSized.2.2.2.2.2.1
      hvalid.witRep.wellSized.2.2.2.2.2.2.1 hvalid.witRep.wellSized.2.2.2.2.2.2.2.1
      hvalid.witRep.wellSized.2.2.2.2.2.2.2.2.1 hvalid.witRep.wellSized.2.2.2.2.2.2.2.2.2.1
      hvalid.witRep.wellSized.2.2.2.2.2.2.2.2.2.2.2
      (fun w => by
        have h := hvalid.witRep.parent_eq w
        dsimp only [DynTDArrays.toWitFlatTD] at h ⊢
        cases hp' : d.D.tree.parent w <;> simp only [hp'] at h ⊢ <;> exact h)
      hvalid.witRep.children_eq hvalid.witRep.bagLen_eq hvalid.witRep.bag_eq
      hvalid.witRep.edgeMat_eq hvalid.witRep.height_eq hvalid.witRep.size_eq
      hvalid.witRep.cmpsize_eq
      (fun w hna => by
        rw [dynSlotRun_nid hD_s' hvalid.isBin _ hsymW hvalid.witRep.nid_inj w]
        have hrun := dynRun_eq_off_path_flipColor (ell := dynEllAut k) (φ := φ)
          hvalid.isAnn hvalid.isBin d.hu d.col w hna
        change witStateRep (dynEllAut k) d.s.n A.numStates (d.D.adhesion w)
          ((hornerWitnessAutomaton (dynEllAut k) numColors s'.colorMask φ).run
            (hornerWitnessAutomaton_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD d.D)
            (BG := ⟨d.s.adj, Finset.range d.s.n, ∅, Finset.empty_subset _,
              fun _ h => absurd h (Finset.notMem_empty _)⟩)
            ⟨hvalid.isAnn, Finset.empty_subset _, rfl⟩ hvalid.isBin w) _
        rw [hrun]
        exact hvalid.witRep.state_eq w)
      ⟨rfl, rfl⟩
      (witEvalScrWords_pos _)
      (by
        rw [hcap]
        have h1 := hws_all.2.2.1
        dsimp only [witScr, dynBagCap, A] at h1 ⊢
        wr_omega)
      hws_all.2.2.2.1
      (fun w dyn => dynPathRebuild_witExtraPre hD_s' hvalid.isBin A xNode hvalid.witRep.nid_inj
        hws_all.2.2.2.2.1 w dyn)
  have hnAut_eq : nAut = 3 * (dynEllAut k + 1) + witScr := by
    dsimp only [nAut]; rw [hB]; rfl
  sep_apply (show Assn.block (d.h.pScr + dynScrZeroWords d.h + nOrd) nAut =
    Assn.block (d.h.pScr + dynScrZeroWords d.h + nOrd) (3 * (dynEllAut k + 1) + witScr) from
    congrArg _ hnAut_eq)
  sep_step from witIn with _ _ hwit_inv
  sep_apply (show Assn.block (d.h.pScr + dynScrZeroWords d.h + nOrd) (3 * (dynEllAut k + 1) + witScr) =
    Assn.block (d.h.pScr + dynScrZeroWords d.h + nOrd) nAut from
    congrArg _ hnAut_eq.symm)
  obtain ⟨hhL1_len, hsL1_len, hcL1_len, hwitF_len, hwit_all⟩ :=
    dynPathRebuild_post (dyn0 := witIn.dyn0) hD_s' hvalid.isBin
      (witAutFamily (dynEllAut k) numColors s'.colorMask A) hsymW
      (witStateRepFamily (dynEllAut k) d.s.n A.numStates)
      xNode hvalid.witRep.nid_lt hvalid.witRep.nid_inj
      (fun w => by
        have h := hvalid.witRep.parent_eq w
        dsimp only [witIn, DynTDArrays.toWitFlatTD] at h ⊢
        cases hp' : d.D.tree.parent w <;> simp only [hp'] at h ⊢ <;> exact h)
      hvalid.witRep.children_eq hvalid.witRep.height_eq hvalid.witRep.size_eq
      hvalid.witRep.cmpsize_eq
      (fun w hna => by
        rw [dynSlotRun_nid hD_s' hvalid.isBin _ hsymW hvalid.witRep.nid_inj w]
        have hrun := dynRun_eq_off_path_flipColor (ell := dynEllAut k) (φ := φ)
          hvalid.isAnn hvalid.isBin d.hu d.col w hna
        change witStateRep (dynEllAut k) d.s.n A.numStates (d.D.adhesion w)
          ((hornerWitnessAutomaton (dynEllAut k) numColors s'.colorMask φ).run
            (hornerWitnessAutomaton_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD d.D)
            (BG := ⟨d.s.adj, Finset.range d.s.n, ∅, Finset.empty_subset _,
              fun _ h => absurd h (Finset.notMem_empty _)⟩)
            ⟨hvalid.isAnn, Finset.empty_subset _, rfl⟩ hvalid.isBin w) _
        rw [hrun]
        exact hvalid.witRep.state_eq w)
      hwit_inv
  -- Rejoin scratch block
  have hpath_le_nOrd : path.length ≤ nOrd := by
    rw [show path.length = (dynNodePath d.D.tree xNode).length from List.length_map _,
      dynNodePath_length]
    exact hdep_le_cap
  sep_apply (dynFlipList_block_rejoin (d.h.pScr + dynScrZeroWords d.h) nOrd path hpath_le_nOrd)
  sep_apply (dynFlipScr_split (d.h.pScr + dynScrZeroWords d.h)
    (d.h.scrSize - dynScrZeroWords d.h) nOrd nAut hscr_fit).symm
  -- Assemble postcondition directly via `SE.ret`
  let a' : DynTDArrays :=
    { d.a with height := hL', size := sL', cmp := cL', witState := stF' }
  have hvalid' : DynTDCoreValid M k φ d.h a' s' d.D d.nid :=
    dynFlipColor_coreValid hvalid d.hu d.col hhL1_len hsL1_len hcL1_len hwitF_len
      (fun w => ⟨(hwit_all w).1, (hwit_all w).2.1, (hwit_all w).2.2.1⟩)
      (fun w => (hwit_all w).2.2.2)
  have hcost_nat : K1 * 1 + K2 * (pathIn.fuel + 1) +
      K3 * (path.length * (witEvalCost (dynEllAut k) A.numStates + dynEllAut k + 2) + 1) + 200 ≤
      (K1 + K2 + K3 + 200) * dynFlipColorCost M k numColors φ d.s.n := by
    have h1 := dynFlipColor_cost_bound (K1 := K1) (K2 := K2) (K3 := K3)
      (M := M) (k := k) (numColors := numColors) (n := d.s.n) (φ := φ) hpath_le_hL
    have hfuel_le_hL : K2 * (fuelP + 1) ≤ K2 * (leanHeightLimitLin M k d.s.n + 2) := by
      have : fuelP ≤ leanHeightLimitLin M k d.s.n := by
        rw [← hhL]; exact Nat.min_le_left _ _
      exact Nat.mul_le_mul_left K2 (by wr_omega)
    dsimp only [pathIn, A] at *
    have h1' : K1 * 1 + K2 * (leanHeightLimitLin M k d.s.n + 2) +
        K3 * (path.length * (witEvalCost (dynEllAut k)
          (witnessDTA (dynEllAut k) numColors φ).numStates + dynEllAut k + 2) + 1) + 200 ≤
        (K1 + K2 + K3 + 200) * dynFlipColorCost M k numColors φ d.s.n := by
      simpa only [path, List.length_map] using h1
    wr_omega
  have hfixed : d.h.FixedEq d.h := DynHdr.FixedEq.refl d.h
  have hm_lt' : d.m < leanShrinkThreshLin M k s'.n := hm_lt
  have hht_lt' : d.D.tree.height d.D.tree.root < leanHeightLimitLin M k s'.n := hht_lt
  apply SE.ret (EvalsTo.const (Nat.two_pow_pos ws)) rfl rfl
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of d.h (Assn.le_iSup_of a' le_rfl)) le_rfl)
  refine le_trans (le_of_eq (mul_comm _ _)) (Assn.mul_le_mul_of_le ?_ (Assn.credits_le_gc ?_))
  · rw [mul_assoc, mul_assoc]
    refine Assn.le_pure_mul ⟨rfl, hfixed, hvalid', hm_lt', hht_lt'⟩ (le_of_eq ?_)
    rw [dynFlipColorHeap_hdr_split, dynFlipColorBody_unfold, dynFlipColorRest_unfold]
    rw [show dynFlipColorFrame d.h a' φ = dynFlipColorFrame d.h d.a φ from rfl]
    rw [show witCtxList (dynEllAut d.h.k) s'.n numColors s'.colorMask
          (witnessDTA (dynEllAut d.h.k) numColors φ) = witIn.ctx from by
      dsimp only [witIn, A, s']; rw [hk]; rfl]
    dsimp only [a', witIn, List.prod_cons, List.prod_nil, mul_one]
    ac_rfl
  · have hZ := Nat.cast_le (α := ℤ).mpr hcost_nat
    dsimp only [witIn, Expr.size]
    push_cast at hZ ⊢
    wr_linarith only [hZ]

end DynFlipColorProof

end MinorDecomp.Dyn
