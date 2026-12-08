module

public import MinorDecomp.Dyn.WramPrefixDriver
public import MinorDecomp.Dyn.WramClAutWrap
public import MinorDecomp.Dyn.WramWitnessEval
public import MinorDecomp.Dyn.WramFormulaCompile
public import MinorDecomp.Dyn.LeanShrinkLin
public import MinorDecomp.Dyn.WramLeanShallow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Dynamic Treewidth Fixed Memory Layout, Invariant, and Witness-Rebuild Wrapper (`[Dyn2023, Lemma 3.9]`)

Defines the shared fixed linear-in-`n` Word-RAM memory layout used across all dynamic treewidth
drivers:

* **Derived parameters:** `dynEllAut`, `dynBagCap`, `dynLinearFactor`, `dynScl`, `dynSwit`,
  `dynCap`, `dynShrinkLeanNeed`, and `dynShrinkScrWords`.
* **36-word header (`DynHdr`):** fixed slot layout `mem[b + 0 .. b + 35]` matching the shared
  dynamic treewidth data structure specification.
* **Active TD arrays and heap invariants:** `DynTDArrays`, `DynTDCoreHeap`, and
  `DynTDCoreValid` (an invariant without `mLive < shrinkT`, `height < heightL`, or `pScr`, for
  internal drivers such as `dynShrink`, `refRefine`, `dynStrengthen`, `dynImproveHeight`).
* **5-procedure witness-rebuild wrapper (`witPrefixMod`):** reuses `"tdAdhesion"` and
  `"tdRecomputeStats"` from `prefixDataMod` together with `"witEval"` from `witnessEvalMod`,
  exporting `"witEvalLeaf"`, `"witEvalUnary"`, `"witEvalBinary"`, `"witRecomputeNode"`, and
  `"witTdRebuildBottomUp"`, with `witPrefixMod_noRand` and `witPrefixMod_meetsO`. The constant
  of `witPrefixMod_meetsO` is the same for all automata of its family.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Shared Dynamic Treewidth Parameters -/

section DynParams

/-- Automaton width parameter `ℓ_aut = leanDynWidth k + 1 = 18 * k + 18`, giving one extra
vertex slot per bag so `addVertexOnPrefix` fits in-place without re-striding `pBag`/`pEdges`. -/
def dynEllAut (k : ℕ) : ℕ := leanDynWidth k + 1

/-- Flat bag row stride `B = ℓ_aut + 1 = 18 * k + 19`. -/
def dynBagCap (k : ℕ) : ℕ := dynEllAut k + 1

/-- Linear `[Lean]` bag-count factor
`M = max 1 (max (C (k + 2) + C' * (k + 1)) (C (2 * k + 3) + C' * (2 * k + 2)))`. -/
def dynLinearFactor (C : ℕ → ℕ) (C' k : ℕ) : ℕ :=
  max 1 (max (C (k + 2) + C' * (k + 1)) (C (2 * k + 3) + C' * (2 * k + 2)))

/-- Fixed word stride per node of `pClState`. -/
def dynScl (k : ℕ) : ℕ :=
  clStateRowWords (leanSmallClosureC k) (dynEllAut k)

/-- Fixed word stride per node of `pWitState`: `localColCount ℓ_aut * (1 + Q)`, matching
`encodeWitState_length` and `witExtraPre`. -/
def dynSwit (k Q : ℕ) : ℕ :=
  localColCount (dynEllAut k) * (1 + Q)

/-- Fixed node-slot capacity `cap = (2^(B + 3) * (4 * M * B^5 + 4) + 16) * shrinkT`. The factor
`B^5` makes room for the new nodes of `refRefine`. There are at most `(2^B + 1) * 14 M (|X| + 1)`
of them, for a closure `X` of at most `(B + 8 B^4) |W| + 8 B^4` vertices, and `|W| < shrinkT`. -/
def dynCap (M k n : ℕ) : ℕ :=
  let B := dynBagCap k
  (2 ^ (B + 3) * (4 * M * B ^ 5 + 4) + 16) * leanShrinkThreshLin M k n

/-- Closed-form upper bound on `leanShallowSpace (C (k + 2)) C' k G` when
`leanBudget (C (k + 2)) C' G ≤ M * (n + 1)` (`O_{M, k}(n + 1)`). -/
def dynShrinkLeanNeed (M k n : ℕ) : ℕ :=
  let B := M * (n + 1)
  let B0 := 3 * k + 3
  8 + (8 + (B + (3 * B) * (B0 + 4) + 8) + (12 * B + 16)) +
    ((2 * B) * (14 + 7 * B0) + 6 * B0 + 32)

/-- Scratch words needed by `dynShrink` (`O_{M, k}(n + 1)`):
extracted graph `pG` (`2 + 2 * (k * n + 1)`), 9-word output header `pOutHdr`,
`tdLeanToShallow` bump arena `dynShrinkLeanNeed M k n`, BFS / bottom-up orders (`2 * cap`),
and automaton recompute scratch (`3 * B + max (clAutWrapScrWords ...) (witEvalScrWords ...)`). -/
def dynShrinkScrWords (M k n : ℕ) : ℕ :=
  let ell := dynEllAut k
  let B := dynBagCap k
  let cCl := leanSmallClosureC k
  (2 + 2 * (k * n + 1)) + 9 + dynShrinkLeanNeed M k n +
    2 * dynCap M k n +
    (3 * B + max (clAutWrapScrWords cCl ell) (witEvalScrWords ell))

lemma dynBagCap_ge_19 (k : ℕ) : 19 ≤ dynBagCap k := by
  unfold dynBagCap dynEllAut leanDynWidth; wr_omega

lemma dynShrinkThreshLin_le_dynCap (M k n : ℕ) :
    leanShrinkThreshLin M k n ≤ dynCap M k n := by
  unfold dynCap
  have h1 : 1 ≤ 2 ^ (dynBagCap k + 3) * (4 * M * dynBagCap k ^ 5 + 4) + 16 := by wr_omega
  exact Nat.le_mul_of_pos_left _ h1

lemma dynCap_pos (M k n : ℕ) : 4 ≤ dynCap M k n :=
  le_trans (leanShrinkThreshLin_pos M k n) (dynShrinkThreshLin_le_dynCap M k n)

lemma leanShallowSpace_le_dynShrinkLeanNeed {cV cE k M n : ℕ} {G : Graph}
    (hB : leanBudget cV cE G ≤ M * (n + 1)) :
    leanShallowSpace cV cE k G ≤ dynShrinkLeanNeed M k n := by
  unfold leanShallowSpace leanBinStageSpace leanCallDecodeSpace leanBfsBinSpace
    leanRcStageSpace dynShrinkLeanNeed
  dsimp only
  wr_set B := leanBudget cV cE G
  wr_set B' := M * (n + 1)
  wr_set B0 := 3 * k + 3
  have h1 : 3 * B ≤ 3 * B' := Nat.mul_le_mul_left 3 hB
  have h2 : (3 * B) * (B0 + 4) ≤ (3 * B') * (B0 + 4) := Nat.mul_le_mul_right _ h1
  have h3 : 12 * B ≤ 12 * B' := Nat.mul_le_mul_left 12 hB
  have h4 : 2 * B ≤ 2 * B' := Nat.mul_le_mul_left 2 hB
  have h5 : (2 * B) * (14 + 7 * B0) ≤ (2 * B') * (14 + 7 * B0) := Nat.mul_le_mul_right _ h4
  wr_omega

end DynParams

/-! ## Section 2: Fixed 36-Word Header (`DynHdr`) and Active Arrays (`DynTDArrays`) -/

section DynHeaderLayout

/-- Fixed 36-word header stored at handle `b = pActiveHdr` (`mem[b + 0 .. b + 35]`). -/
structure DynHdr where
  n : ℕ
  k : ℕ
  numColors : ℕ
  ell_aut : ℕ
  B : ℕ
  cCl : ℕ
  cap : ℕ
  mLive : ℕ
  root : ℕ
  shrinkT : ℕ
  heightL : ℕ
  heightC : ℕ
  Scl : ℕ
  Swit : ℕ
  Q : ℕ
  pPar : ℕ
  pLeft : ℕ
  pRight : ℕ
  pBagLen : ℕ
  pBag : ℕ
  pEdges : ℕ
  pDep : ℕ
  pHeight : ℕ
  pSize : ℕ
  pCmp : ℕ
  pTop : ℕ
  pClState : ℕ
  pWitState : ℕ
  pClCtx : ℕ
  pWitCtx : ℕ
  pWitAcc : ℕ
  pFree : ℕ
  nFree : ℕ
  pScr : ℕ
  scrSize : ℕ
  M : ℕ

/-- Exact 36-word list encoding of `DynHdr` at `mem[b + 0 .. b + 35]`. -/
def DynHdr.toList (h : DynHdr) : List ℕ :=
  [h.n, h.k, h.numColors, h.ell_aut, h.B, h.cCl, h.cap, h.mLive, h.root,
   h.shrinkT, h.heightL, h.heightC, h.Scl, h.Swit, h.Q,
   h.pPar, h.pLeft, h.pRight, h.pBagLen, h.pBag, h.pEdges,
   h.pDep, h.pHeight, h.pSize, h.pCmp, h.pTop, h.pClState, h.pWitState,
   h.pClCtx, h.pWitCtx, h.pWitAcc, h.pFree, h.nFree, h.pScr, h.scrSize, h.M]

lemma DynHdr.toList_length (h : DynHdr) : h.toList.length = 36 := rfl

/-- All fixed scalar parameters of `DynHdr` match `(M, k, numColors, Q, n)`. -/
def DynHdr.ParamsMatch (h : DynHdr) (M k numColors Q n : ℕ) : Prop :=
  h.n = n ∧
  h.k = k ∧
  h.numColors = numColors ∧
  h.ell_aut = dynEllAut k ∧
  h.B = dynBagCap k ∧
  h.cCl = leanSmallClosureC k ∧
  h.cap = dynCap M k n ∧
  h.shrinkT = leanShrinkThreshLin M k n ∧
  h.heightL = leanHeightLimitLin M k n ∧
  h.heightC = leanHeightStepCLin M k n ∧
  h.Scl = dynScl k ∧
  h.Swit = dynSwit k Q ∧
  h.Q = Q ∧
  h.M = M

/-- Equality of all immutable fields of `DynHdr` (everything except `mLive`, `root`, `nFree`). -/
def DynHdr.FixedEq (h h' : DynHdr) : Prop :=
  h'.n = h.n ∧ h'.k = h.k ∧ h'.numColors = h.numColors ∧
  h'.ell_aut = h.ell_aut ∧ h'.B = h.B ∧ h'.cCl = h.cCl ∧
  h'.cap = h.cap ∧ h'.shrinkT = h.shrinkT ∧ h'.heightL = h.heightL ∧
  h'.heightC = h.heightC ∧ h'.Scl = h.Scl ∧ h'.Swit = h.Swit ∧ h'.Q = h.Q ∧
  h'.pPar = h.pPar ∧ h'.pLeft = h.pLeft ∧ h'.pRight = h.pRight ∧
  h'.pBagLen = h.pBagLen ∧ h'.pBag = h.pBag ∧ h'.pEdges = h.pEdges ∧
  h'.pDep = h.pDep ∧ h'.pHeight = h.pHeight ∧ h'.pSize = h.pSize ∧
  h'.pCmp = h.pCmp ∧ h'.pTop = h.pTop ∧
  h'.pClState = h.pClState ∧ h'.pWitState = h.pWitState ∧
  h'.pClCtx = h.pClCtx ∧ h'.pWitCtx = h.pWitCtx ∧ h'.pWitAcc = h.pWitAcc ∧
  h'.pFree = h.pFree ∧ h'.pScr = h.pScr ∧ h'.scrSize = h.scrSize ∧ h'.M = h.M

lemma DynHdr.FixedEq.refl (h : DynHdr) : h.FixedEq h := by
  simp [DynHdr.FixedEq]

/-- The number of words at the start of the scratch arena `pScr` that are zero between two
operations: the mark arrays of `refRefine`, two of `n` words for the vertices and two of `cap`
words for the node slots. `refRefine` needs them zero on entry, since clearing them would cost
`O(n + cap)`, and it leaves them zero. -/
def dynScrZeroWords (h : DynHdr) : ℕ := 2 * (h.n + h.cap)

/-- Contents of the 14 mutable flat arrays pointed to by `DynHdr`. -/
structure DynTDArrays where
  par : List ℕ
  left : List ℕ
  right : List ℕ
  bagLen : List ℕ
  bag : List ℕ
  edges : List ℕ
  dep : List ℕ
  height : List ℕ
  size : List ℕ
  cmp : List ℕ
  top : List ℕ
  clState : List ℕ
  witState : List ℕ
  freeStack : List ℕ

/-- View of `(h, a)` as a `FlatTD` for the closure automaton at parameters `(k, n)`. -/
def DynTDArrays.toClFlatTD (k n : ℕ) (h : DynHdr) (a : DynTDArrays) : FlatTD where
  cap := h.cap
  n := n
  ell := dynEllAut k
  S := dynScl k
  root := h.root
  parent := a.par
  left := a.left
  right := a.right
  bagLen := a.bagLen
  bag := a.bag
  edgeMat := a.edges
  height := a.height
  size := a.size
  cmpsize := a.cmp
  top := a.top
  state := a.clState

/-- View of `(h, a)` as a `FlatTD` for the witness automaton at parameters `(k, Q, n)`. -/
def DynTDArrays.toWitFlatTD (k Q n : ℕ) (h : DynHdr) (a : DynTDArrays) : FlatTD where
  cap := h.cap
  n := n
  ell := dynEllAut k
  S := dynSwit k Q
  root := h.root
  parent := a.par
  left := a.left
  right := a.right
  bagLen := a.bagLen
  bag := a.bag
  edgeMat := a.edges
  height := a.height
  size := a.size
  cmpsize := a.cmp
  top := a.top
  state := a.witState

/-- Core heap footprint of `DynHdr` at `b` together with all active TD arrays, automaton context
tables, acceptance table, and free-ID stack (excluding `pScr`). -/
def DynTDCoreHeap {numColors : ℕ} (b : ℕ) (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) : Assn :=
  let A := witnessDTA (dynEllAut h.k) numColors φ
  Assn.list b h.toList *
  Assn.list h.pPar a.par *
  Assn.list h.pLeft a.left *
  Assn.list h.pRight a.right *
  Assn.list h.pBagLen a.bagLen *
  Assn.list h.pBag a.bag *
  Assn.list h.pEdges a.edges *
  Assn.list h.pDep a.dep *
  Assn.list h.pHeight a.height *
  Assn.list h.pSize a.size *
  Assn.list h.pCmp a.cmp *
  Assn.list h.pTop a.top *
  Assn.list h.pClState a.clState *
  Assn.list h.pWitState a.witState *
  Assn.list h.pClCtx [h.cCl, h.ell_aut] *
  Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask A) *
  Assn.list h.pWitAcc (acceptTableList A) *
  Assn.list h.pFree a.freeStack

/-- Pure mathematical invariant tying `(h, a)` to an annotated binary tree decomposition
`D : AnnotatedTD (Fin m)` of `s` of width `≤ leanDynWidth k`, with exact cached `height`,
`size`, `cmpsize`, `top`, closure automaton states, witness automaton states, retired-slot zeros
(`bagLen = 0` and `par = cap`), and free-ID partition `{live} ⊔ freeStack[0..nFree) = Fin cap`.
The array `dep` has length `cap` and any content: a driver that needs depths computes them there.
Does not restrict `m < shrinkT` or `height < heightL`, so internal drivers (`dynShrink`,
`dynImproveHeight`) can use it before thresholds are restored. -/
structure DynTDCoreValid {numColors m : ℕ} (M k : ℕ) (φ : MSO2Formula numColors)
    (h : DynHdr) (a : DynTDArrays) (s : ColoredGraph numColors)
    (D : AnnotatedTD (Fin m)) (nid : Fin m → ℕ) : Prop where
  one_le_M : 1 ≤ M
  params : h.ParamsMatch M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates s.n
  mLive_eq : h.mLive = m
  free_sum : h.mLive + h.nFree = h.cap
  isAnn : D.IsAnnotatedTD s.adj (Finset.range s.n)
  isBin : D.tree.IsBinary
  width_le : D.toRootedTD.WidthAtMost (leanDynWidth k)
  clRep :
    (a.toClFlatTD k s.n h).Represents s.adj D isAnn isBin
      (fun v => le_trans (width_le v) (by change leanDynWidth k + 1 ≤ dynEllAut k + 1; unfold dynEllAut; wr_omega))
      (closureAutomaton (leanSmallClosureC k) (dynEllAut k))
      (closureAutomaton_isSymmetric _ _)
      (clStateRowRep (leanSmallClosureC k) (dynEllAut k))
      nid
  witRep :
    (a.toWitFlatTD k (witnessDTA (dynEllAut k) numColors φ).numStates s.n h).Represents
      s.adj D isAnn isBin
      (fun v => le_trans (width_le v) (by change leanDynWidth k + 1 ≤ dynEllAut k + 1; unfold dynEllAut; wr_omega))
      (hornerWitnessAutomaton (dynEllAut k) numColors s.colorMask φ)
      (hornerWitnessAutomaton_isSymmetric _ _ _ _)
      (witStateRep (dynEllAut k) s.n (witnessDTA (dynEllAut k) numColors φ).numStates)
      nid
  dep_len : a.dep.length = h.cap
  free_len : a.freeStack.length = h.cap
  free_nodup : (a.freeStack.take h.nFree).Nodup
  free_lt : ∀ x ∈ a.freeStack.take h.nFree, x < h.cap
  free_partition : ∀ x < h.cap, (∃ v : Fin m, nid v = x) ↔ x ∉ a.freeStack.take h.nFree
  retired_zero : ∀ x < h.cap, (∀ v : Fin m, nid v ≠ x) →
    a.bagLen.getD x 0 = 0 ∧ a.par.getD x h.cap = h.cap

end DynHeaderLayout

/-! ## Section 3: 5-Procedure Witness-Rebuild Wrapper (`witPrefixMod`) -/

section WitPrefixMod

/-- Five-procedure witness-automaton bottom-up rebuild wrapper reusing `"tdAdhesion"` and
`"tdRecomputeStats"` from `prefixDataMod` and calling `"witEval"` from `witnessEvalMod`. -/
def witPrefixMod : Module String :=
  ⟨[
    ("witEvalLeaf", fun i => tdEvalLeaf (i "witEval")),
    ("witEvalUnary", fun i => tdEvalUnary (i "tdAdhesion") (i "witEval")),
    ("witEvalBinary", fun i => tdEvalBinary (i "tdAdhesion") (i "witEval")),
    ("witRecomputeNode", fun i => tdRecomputeNode (i "tdRecomputeStats")
      (i "witEvalLeaf") (i "witEvalUnary") (i "witEvalBinary")),
    ("witTdRebuildBottomUp", fun i => tdRebuildBottomUp (i "witRecomputeNode"))
  ]⟩

theorem witPrefixMod_noRand : witPrefixMod.NoRand := by
  unfold witPrefixMod
  wram_no_rand

/-- `tdRecomputeNode` meets its specification with the constant `K1 + 2 K2 + K3 + 220`, from the
constants of the statistics, the adhesion and the evaluator. -/
private theorem tdRecomputeNode_meets_const {Q : Type*} {ws : ℕ} {prog : Program}
    {f statsP eval0P eval1P eval2P adhP evalP : ℕ}
    {A : ∀ ell : ℕ, DetTDAutomaton ell Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {CtxOk : ∀ _ell : ℕ, List ℕ → Prop}
    {ExtraPre : TDAutEvalIn Q → Prop}
    {TevalCost : TDAutEvalIn Q → ℕ} {K1 K2 K3 : ℕ}
    (hp : prog.procs[f]? = some (tdRecomputeNode statsP eval0P eval1P eval2P))
    (hp0 : prog.procs[eval0P]? = some (tdEvalLeaf evalP))
    (hp1 : prog.procs[eval1P]? = some (tdEvalUnary adhP evalP))
    (hp2 : prog.procs[eval2P]? = some (tdEvalBinary adhP evalP))
    (hK1 : Meets ws prog statsP ((tdRecomputeStatsSpec ws).withCost fun d _ => K1 * (d.B + 1)))
    (hK2 : Meets ws prog adhP ((tdAdhesionSpec ws).withCost
      fun (_, B, _, _, _, _, _, _) _ => K2 * (B + 1)))
    (hK3 : Meets ws prog evalP ((tdAutEvalSpec ws A StateRep CtxOk ExtraPre).withCost
      fun d _ => K3 * TevalCost d)) :
    Meets ws prog f ((tdRecomputeNodeSpec ws A StateRep CtxOk ExtraPre).withCost fun d _ =>
      (K1 + 2 * K2 + K3 + 220) * (TevalCost d.toEvalIn + d.ell + 2)) := by
  have h0 := tdEvalLeaf_meets (Teval := fun d => K3 * TevalCost d) hp0 hK3
  have h1 := tdEvalUnary_meets (Tadh := fun B => K2 * (B + 1))
    (Teval := fun d => K3 * TevalCost d) hp1 hK2 hK3
  have h2 := tdEvalBinary_meets (Tadh := fun B => K2 * (B + 1))
    (Teval := fun d => K3 * TevalCost d) hp2 hK2 hK3
  have hm := tdRecomputeNode_meets
    (Tstats := fun B => K1 * (B + 1))
    (Tadh := fun B => K2 * (B + 1))
    (Teval := fun d => K3 * TevalCost d)
    hp hK1 h0 h1 h2
  refine hm.withCost_mono fun d _ => ?_
  have ha : K1 * (d.ell + 1 + 1) ≤ K1 * (TevalCost d.toEvalIn + d.ell + 2) :=
    Nat.mul_le_mul_left K1 (by wr_omega)
  have hb : 2 * (K2 * (d.ell + 1 + 1)) ≤ 2 * K2 * (TevalCost d.toEvalIn + d.ell + 2) := by
    have := Nat.mul_le_mul_left (2 * K2)
      (show d.ell + 1 + 1 ≤ TevalCost d.toEvalIn + d.ell + 2 by wr_omega)
    have heq : 2 * (K2 * (d.ell + 1 + 1)) = 2 * K2 * (d.ell + 1 + 1) := by ring
    wr_omega
  have hc : K3 * TevalCost d.toEvalIn ≤ K3 * (TevalCost d.toEvalIn + d.ell + 2) :=
    Nat.mul_le_mul_left K3 (by wr_omega)
  have hd : 220 ≤ 220 * (TevalCost d.toEvalIn + d.ell + 2) := by wr_omega
  have hsum : (K1 + 2 * K2 + K3 + 220) * (TevalCost d.toEvalIn + d.ell + 2) =
      K1 * (TevalCost d.toEvalIn + d.ell + 2) + 2 * K2 * (TevalCost d.toEvalIn + d.ell + 2) +
      K3 * (TevalCost d.toEvalIn + d.ell + 2) + 220 * (TevalCost d.toEvalIn + d.ell + 2) := by
    ring
  wr_omega

/-- The bottom-up rebuild meets its specification with cost `K' (|order| C + 1)`, when each node
costs `K C`, for a node cost `C ≥ 1` that depends only on `ell`. -/
private theorem tdRebuildBottomUp_meets_const {Q : Type*} {ws : ℕ} {prog : Program}
    {f recompP : ℕ}
    {A : ∀ ell : ℕ, DetTDAutomaton ell Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {CtxOk : ∀ _ell : ℕ, List ℕ → Prop}
    {ExtraPre : TDAutEvalIn Q → Prop} {C : ℕ → ℕ} {K : ℕ} (hC : ∀ ell, 1 ≤ C ell)
    (hp : prog.procs[f]? = some (tdRebuildBottomUp recompP))
    (hrecomp : Meets ws prog recompP ((tdRecomputeNodeSpec ws A StateRep CtxOk ExtraPre).withCost
      fun d _ => K * C d.ell)) :
    Meets ws prog f ((tdRebuildBottomUpSpec ws A StateRep CtxOk ExtraPre).withCost fun d _ =>
      (K + 50) * (d.order.length * C d.ell + 1)) := by
  have hreb := tdRebuildBottomUp_meets (Tnode := fun d => K * C d.ell)
    (Tmax := fun d => K * C d.ell) hp hrecomp (fun _ _ _ => le_rfl)
  refine hreb.withCost_mono fun d _ => ?_
  have h1 : K * C d.ell + 50 ≤ (K + 50) * C d.ell := by
    have := hC d.ell
    wr_nlinarith
  have h2 : d.order.length * (K * C d.ell + 50) ≤ d.order.length * ((K + 50) * C d.ell) :=
    Nat.mul_le_mul_left _ h1
  wr_nlinarith

/-- Linking theorem for `witPrefixMod`: with program-independent constants `Knode`, `Kreb`,
whenever `prefixDataMod evalName`, `witnessAutMod`, `witnessEvalMod`, and `witPrefixMod` are placed
in `prog`, `"witRecomputeNode"` and `"witTdRebuildBottomUp"` meet their specifications for
`hornerWitnessAutomatonOf`. -/
theorem witPrefixMod_meetsO :
    ∃ Knode Kreb : ℕ, ∀ {ws : ℕ} {evalName : String} {prog : Program} {idx : String → ℕ},
      (prefixDataMod evalName).Placed prog idx →
      witnessAutMod.Placed prog idx →
      witnessEvalMod.Placed prog idx →
      witPrefixMod.Placed prog idx →
      (∀ (ℓ₀ numColors n : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
        (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))),
        Meets ws prog (idx "witRecomputeNode")
          ((tdRecomputeNodeSpec ws (witAutFamily ℓ₀ numColors vcol A)
            (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
            (witExtraPre ℓ₀ n numColors A ws)).withCost fun d _ =>
            Knode * (witEvalCost ℓ₀ A.numStates + d.ell + 2))) ∧
      (∀ (ℓ₀ numColors n : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
        (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))),
        Meets ws prog (idx "witTdRebuildBottomUp")
          ((tdRebuildBottomUpSpec ws (witAutFamily ℓ₀ numColors vcol A)
            (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
            (witExtraPre ℓ₀ n numColors A ws)).withCost fun d _ =>
            Kreb * (d.order.length * (witEvalCost ℓ₀ A.numStates + d.ell + 2) + 1))) := by
  obtain ⟨K3, hK3⟩ := witnessEvalMod_meetsO
  let K2 := 2 * 80 + 60
  let K1 := 6 * 30 + K2 + 20 + 130
  refine ⟨K1 + 2 * K2 + K3 + 220, K1 + 2 * K2 + K3 + 270,
    fun {ws evalName prog idx} hpd hwa hwe hwp => ?_⟩
  have hget : Meets ws prog (idx "tdGetOrZero") ((tdGetOrZeroSpec ws).withCost fun _ _ => 30 * 1) :=
    (tdGetOrZero_meets (hpd "tdGetOrZero" (fun _ => tdGetOrZero)
      (by first | mem_step | simp [prefixDataMod]))).withCost_mono fun _ _ => by wr_omega
  have hwcmp : Meets ws prog (idx "tdWriteCmp") ((tdWriteCmpSpec ws).withCost fun _ _ => 20 * 1) :=
    (tdWriteCmp_meets (hpd "tdWriteCmp" (fun _ => tdWriteCmp)
      (by first | mem_step | simp [prefixDataMod]))).withCost_mono fun _ _ => by wr_omega
  have hinter : Meets ws prog (idx "tdSortedInter")
      ((tdSortedInterSpec ws).withCost fun (as, bs, _) _ => 80 * (as.length + bs.length + 1)) :=
    (tdSortedInter_meets (hpd "tdSortedInter" (fun _ => tdSortedInter)
      (by first | mem_step | simp [prefixDataMod]))).withCost_mono fun (as, bs, _) _ => by dsimp only; wr_omega
  have hK2 : Meets ws prog (idx "tdAdhesion")
      ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => K2 * (B + 1)) :=
    (tdAdhesion_meets (Tinter := fun a b => 80 * (a + b + 1))
      (hpd "tdAdhesion" (fun i => tdAdhesion (i "tdSortedInter")) (by first | mem_step | simp [prefixDataMod]))
      hinter (fun _ _ _ _ h1 h2 => Nat.mul_le_mul_left 80 (by wr_omega))).withCost_mono
      fun (_, B, _, _, _, _, _, _) _ => by dsimp only [K2]; wr_omega
  have hK1 : Meets ws prog (idx "tdRecomputeStats")
      ((tdRecomputeStatsSpec ws).withCost fun d _ => K1 * (d.B + 1)) :=
    (tdRecomputeStats_meets (Tget := 30 * 1) (Twcmp := 20 * 1) (Tadh := fun B => K2 * (B + 1))
      (hpd "tdRecomputeStats" (fun i => tdRecomputeStats (i "tdGetOrZero") (i "tdAdhesion")
        (i "tdWriteCmp")) (by first | mem_step | simp [prefixDataMod])) hget hK2 hwcmp).withCost_mono
      fun d _ => by dsimp only [K1, K2]; wr_omega
  have hnode : ∀ (ℓ₀ numColors n : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
      (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))),
      Meets ws prog (idx "witRecomputeNode")
        ((tdRecomputeNodeSpec ws (witAutFamily ℓ₀ numColors vcol A)
          (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
          (witExtraPre ℓ₀ n numColors A ws)).withCost fun d _ =>
          (K1 + 2 * K2 + K3 + 220) * (witEvalCost ℓ₀ A.numStates + d.ell + 2)) :=
    fun ℓ₀ numColors n vcol A => tdRecomputeNode_meets_const
      (TevalCost := fun _ => witEvalCost ℓ₀ A.numStates)
      (hwp "witRecomputeNode" (fun i => tdRecomputeNode (i "tdRecomputeStats")
        (i "witEvalLeaf") (i "witEvalUnary") (i "witEvalBinary")) (by first | mem_step | simp [witPrefixMod]))
      (hwp "witEvalLeaf" (fun i => tdEvalLeaf (i "witEval")) (by first | mem_step | simp [witPrefixMod]))
      (hwp "witEvalUnary" (fun i => tdEvalUnary (i "tdAdhesion") (i "witEval"))
        (by first | mem_step | simp [witPrefixMod]))
      (hwp "witEvalBinary" (fun i => tdEvalBinary (i "tdAdhesion") (i "witEval"))
        (by first | mem_step | simp [witPrefixMod]))
      (hK1.withCost_mono fun _ _ => le_rfl)
      (hK2.withCost_mono fun (_, _, _, _, _, _, _, _) _ => le_rfl)
      (hK3 hwa hwe ℓ₀ numColors n vcol A)
  refine ⟨hnode, fun ℓ₀ numColors n vcol A => ?_⟩
  exact tdRebuildBottomUp_meets_const (C := fun ell => witEvalCost ℓ₀ A.numStates + ell + 2)
    (fun _ => by wr_omega)
    (hwp "witTdRebuildBottomUp" (fun i => tdRebuildBottomUp (i "witRecomputeNode"))
      (by first | mem_step | simp [witPrefixMod]))
    (hnode ℓ₀ numColors n vcol A)

end WitPrefixMod

end MinorDecomp.Dyn
