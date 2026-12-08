module

public import MinorDecomp.Dyn.WramStrengthenGeomP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Bottom-Up Automaton Rebuild Stage for `dynStrengthen` (`WramStrengthenRebP`, `[Dyn2023, §7.1]`)

Implements and verifies the bottom-up closure and witness automaton rebuild stage of
`dynStrengthen` along the prefix `W` produced by `dynStrengthenGeomP`:
* `dynStrengthenRebClP`: reads header fields from `b` and runs `"tdRebuildBottomUp"` on
  `pClState` with closure scratch `3 * B + clAutWrapScrWords`.
* `dynStrengthenRebWitP`: reads header fields from `b` and runs `"witTdRebuildBottomUp"` on
  `pWitState` with witness scratch `3 * B + witEvalScrWords`.
* `dynStrengthenRebuildP`: sequences both rebuilds on shared scratch `pAutScr` of size
  `3 * B + max clAutWrapScrWords witEvalScrWords` and applies
  `strengthen_refDynValid_of_rebuild` to produce `RefDynValid` for `refRefine`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section StrengthenRebP

/-- Stage 1 of rebuild: reads closure-rebuild header fields from `b` and runs `clRebP`
(`tdRebuildBottomUp`) along `pW[0..kW)`. -/
wram_def dynStrengthenRebClP (clRebP : ℕ) (b, pW, kW, pAutScr) {
  ell := mem[b + 3]
  cap := mem[b + 6]
  Scl := mem[b + 12]
  pPar := mem[b + 15]
  pLeft := mem[b + 16]
  pRight := mem[b + 17]
  pBagLen := mem[b + 18]
  pBag := mem[b + 19]
  pEdges := mem[b + 20]
  pHeight := mem[b + 22]
  pSize := mem[b + 23]
  pCmp := mem[b + 24]
  pClState := mem[b + 26]
  pClCtx := mem[b + 28]
  _r := clRebP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp,
    pClState, pW, kW, cap, ell, Scl, pClCtx, pAutScr)
  return 0
}

/-- Stage 2 of rebuild: reads witness-rebuild header fields from `b` and runs `witRebP`
(`witTdRebuildBottomUp`) along `pW[0..kW)`. -/
wram_def dynStrengthenRebWitP (witRebP : ℕ) (b, pW, kW, pAutScr) {
  ell := mem[b + 3]
  cap := mem[b + 6]
  Swit := mem[b + 13]
  pPar := mem[b + 15]
  pLeft := mem[b + 16]
  pRight := mem[b + 17]
  pBagLen := mem[b + 18]
  pBag := mem[b + 19]
  pEdges := mem[b + 20]
  pHeight := mem[b + 22]
  pSize := mem[b + 23]
  pCmp := mem[b + 24]
  pWitState := mem[b + 27]
  pWitCtx := mem[b + 29]
  _r := witRebP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp,
    pWitState, pW, kW, cap, ell, Swit, pWitCtx, pAutScr)
  return 0
}

/-- Combined rebuild stage of `dynStrengthen`: runs closure rebuild then witness rebuild
along `pW[0..kW)` sharing `pAutScr`. -/
wram_def dynStrengthenRebuildP (clWrapP witWrapP : ℕ) (b, pW, kW, pAutScr) {
  _r1 := clWrapP(b, pW, kW, pAutScr)
  _r2 := witWrapP(b, pW, kW, pAutScr)
  return 0
}

/-- Input bundle for `dynStrengthenRebClSpec` and `dynStrengthenRebuildSpec`. -/
structure DynStrengthenRebIn where
  g : DynStrengthenGeomIn
  kW : ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  top1 : List ℕ
  W_ids : List ℕ

/-- Postcondition predicate after the closure-automaton bottom-up rebuild along `W_ids`. -/
def DynStrengthenRebClPost (r : DynStrengthenRebIn) (hL₁ sL₁ cL₁ stCl : List ℕ) : Prop :=
  ∃ hv : DynTDCoreValid r.g.M r.g.k r.g.φ r.g.hdr r.g.a r.g.s r.g.D r.g.nid,
    let d := r.g
    let tu := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu)
    let tv := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv)
    let W_fin := treePathPrefixBU d.D.tree tu tv
    let D₁ := strengthenAnnTD d.D hv.isAnn d.hu d.hv
    let hD₁ := strengthenAnnTD_isAnnotatedTD d.D hv.isAnn d.hu d.hv d.huv
    let BG₁ : BoundariedGraph :=
      ⟨(d.s.addEdge d.hu d.hv d.huv).adj, Finset.range d.s.n, ∅, Finset.empty_subset _,
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    let ρCl := (closureAutomaton (leanSmallClosureC d.k) (dynEllAut d.k)).run
      (closureAutomaton_isSymmetric _ _) (BoundariedTD.ofAnnotatedTD D₁)
      (BG := BG₁) ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin
    let qCl : ℕ → ClosureState := fun idx =>
      if hex : ∃ y : Fin d.m, d.nid y = idx then ρCl (Classical.choose hex) else ρCl tu
    TdRebuildInv (fun ell => closureAutomaton (leanSmallClosureC d.k) ell)
      (clStateRowRep (leanSmallClosureC d.k)) d.hdr.cap (dynEllAut d.k) (dynScl d.k)
      d.a.par d.a.left d.a.right (annSlotFinGraph D₁ d.nid) qCl
      ⟨d.a.height, d.a.size, d.a.cmp, d.a.clState⟩ (W_fin.map d.nid) (W_fin.map d.nid).length
      ⟨hL₁, sL₁, cL₁, stCl⟩

/-- Postcondition predicate after the witness-automaton bottom-up rebuild along `W_ids`. -/
def DynStrengthenRebWitPost (r : DynStrengthenRebIn) (hL₁ sL₁ cL₁ hL sL cL stWit : List ℕ) : Prop :=
  ∃ hv : DynTDCoreValid r.g.M r.g.k r.g.φ r.g.hdr r.g.a r.g.s r.g.D r.g.nid,
    let d := r.g
    let A := witnessDTA (dynEllAut d.k) d.numColors d.φ
    let tu := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu)
    let tv := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv)
    let W_fin := treePathPrefixBU d.D.tree tu tv
    let D₁ := strengthenAnnTD d.D hv.isAnn d.hu d.hv
    let hD₁ := strengthenAnnTD_isAnnotatedTD d.D hv.isAnn d.hu d.hv d.huv
    let BG₁ : BoundariedGraph :=
      ⟨(d.s.addEdge d.hu d.hv d.huv).adj, Finset.range d.s.n, ∅, Finset.empty_subset _,
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    let ρWit := (witAutFamily (dynEllAut d.k) d.numColors d.s.colorMask A (dynEllAut d.k)).run
      (hornerWitnessAutomatonOf_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD D₁)
      (BG := BG₁) ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin
    let qWit : ℕ → WitnessStateOf (dynEllAut d.k) A.numStates := fun idx =>
      if hex : ∃ y : Fin d.m, d.nid y = idx then ρWit (Classical.choose hex) else ρWit tu
    TdRebuildInv (witAutFamily (dynEllAut d.k) d.numColors d.s.colorMask A)
      (witStateRepFamily (dynEllAut d.k) d.s.n A.numStates) d.hdr.cap (dynEllAut d.k)
      (dynSwit d.k A.numStates) d.a.par d.a.left d.a.right (annSlotFinGraph D₁ d.nid) qWit
      ⟨hL₁, sL₁, cL₁, d.a.witState⟩ (W_fin.map d.nid) (W_fin.map d.nid).length
      ⟨hL, sL, cL, stWit⟩

/-- Final postcondition predicate after `dynStrengthenRebuildP`: `RefDynValid` holds on
`strengthenAnnTD` for `s.addEdge hu hv huv` with the updated arrays. -/
def DynStrengthenRebuildPost (r : DynStrengthenRebIn) (hL sL cL stCl stWit : List ℕ) : Prop :=
  ∃ hv : DynTDCoreValid r.g.M r.g.k r.g.φ r.g.hdr r.g.a r.g.s r.g.D r.g.nid,
    let d := r.g
    let tu := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu)
    let tv := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv)
    let W_fin := treePathPrefixBU d.D.tree tu tv
    let D₁ := strengthenAnnTD d.D hv.isAnn d.hu d.hv
    let a₁ : DynTDArrays :=
      { par := d.a.par, left := d.a.left, right := d.a.right,
        bagLen := r.blList, bag := r.bagFlat, edges := r.edgesFlat,
        dep := d.a.dep, height := hL, size := sL, cmp := cL,
        top := r.top1, clState := stCl, witState := stWit, freeStack := d.a.freeStack }
    RefDynValid d.M d.k d.φ d.hdr a₁ (d.s.addEdge d.hu d.hv d.huv) D₁ d.nid W_fin.toFinset

/-- Specification of `dynStrengthenRebClP`. -/
noncomputable def dynStrengthenRebClSpec (ws : ℕ) : Spec DynStrengthenRebIn where
  pre := fun r args =>
    ⨆ (b : ℕ) (pW : ℕ) (pAutScr : ℕ),
      let d := r.g
      let Q := (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates
      ⌜args = [b, pW, r.kW, pAutScr] ∧
        DynStrengthenGeomPost d r.kW r.blList r.bagFlat r.edgesFlat r.top1 ∧
        DynStrengthenGeomWOk d r.kW r.W_ids ∧
        d.m < leanShrinkThreshLin d.M d.k d.s.n ∧
        d.D.tree.height d.D.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
        dynStrengthenWordBound d.M d.k d.numColors Q d.s.n < 2 ^ ws⌝ *
      Assn.list b d.hdr.toList *
      Assn.list d.hdr.pPar d.a.par *
      Assn.list d.hdr.pLeft d.a.left *
      Assn.list d.hdr.pRight d.a.right *
      Assn.list d.hdr.pBagLen r.blList *
      Assn.list d.hdr.pBag r.bagFlat *
      Assn.list d.hdr.pEdges r.edgesFlat *
      Assn.list d.hdr.pHeight d.a.height *
      Assn.list d.hdr.pSize d.a.size *
      Assn.list d.hdr.pCmp d.a.cmp *
      Assn.list d.hdr.pClState d.a.clState *
      Assn.list d.hdr.pClCtx [leanSmallClosureC d.k, dynEllAut d.k] *
      Assn.list pW r.W_ids *
      Assn.block pAutScr (3 * dynBagCap d.k + clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k))
  post := fun r args ret =>
    ⨆ (b : ℕ) (pW : ℕ) (pAutScr : ℕ) (hL₁ : List ℕ) (sL₁ : List ℕ) (cL₁ : List ℕ) (stCl : List ℕ),
      let d := r.g
      ⌜args = [b, pW, r.kW, pAutScr] ∧ ret = 0 ∧
        DynStrengthenRebClPost r hL₁ sL₁ cL₁ stCl⌝ *
      Assn.list b d.hdr.toList *
      Assn.list d.hdr.pPar d.a.par *
      Assn.list d.hdr.pLeft d.a.left *
      Assn.list d.hdr.pRight d.a.right *
      Assn.list d.hdr.pBagLen r.blList *
      Assn.list d.hdr.pBag r.bagFlat *
      Assn.list d.hdr.pEdges r.edgesFlat *
      Assn.list d.hdr.pHeight hL₁ *
      Assn.list d.hdr.pSize sL₁ *
      Assn.list d.hdr.pCmp cL₁ *
      Assn.list d.hdr.pClState stCl *
      Assn.list d.hdr.pClCtx [leanSmallClosureC d.k, dynEllAut d.k] *
      Assn.list pW r.W_ids *
      Assn.block pAutScr (3 * dynBagCap d.k + clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k))

/-- Input bundle for `dynStrengthenRebWitSpec`. -/
structure DynStrengthenRebWitIn where
  r : DynStrengthenRebIn
  hL₁ : List ℕ
  sL₁ : List ℕ
  cL₁ : List ℕ
  stCl : List ℕ

/-- Specification of `dynStrengthenRebWitP`. -/
noncomputable def dynStrengthenRebWitSpec (ws : ℕ) : Spec DynStrengthenRebWitIn where
  pre := fun w args =>
    ⨆ (b : ℕ) (pW : ℕ) (pAutScr : ℕ),
      let d := w.r.g
      let A := witnessDTA (dynEllAut d.k) d.numColors d.φ
      ⌜args = [b, pW, w.r.kW, pAutScr] ∧
        DynStrengthenGeomPost d w.r.kW w.r.blList w.r.bagFlat w.r.edgesFlat w.r.top1 ∧
        DynStrengthenGeomWOk d w.r.kW w.r.W_ids ∧
        DynStrengthenRebClPost w.r w.hL₁ w.sL₁ w.cL₁ w.stCl ∧
        d.m < leanShrinkThreshLin d.M d.k d.s.n ∧
        d.D.tree.height d.D.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
        dynStrengthenWordBound d.M d.k d.numColors A.numStates d.s.n < 2 ^ ws⌝ *
      Assn.list b d.hdr.toList *
      Assn.list d.hdr.pPar d.a.par *
      Assn.list d.hdr.pLeft d.a.left *
      Assn.list d.hdr.pRight d.a.right *
      Assn.list d.hdr.pBagLen w.r.blList *
      Assn.list d.hdr.pBag w.r.bagFlat *
      Assn.list d.hdr.pEdges w.r.edgesFlat *
      Assn.list d.hdr.pHeight w.hL₁ *
      Assn.list d.hdr.pSize w.sL₁ *
      Assn.list d.hdr.pCmp w.cL₁ *
      Assn.list d.hdr.pWitState d.a.witState *
      Assn.list d.hdr.pWitCtx (witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask A) *
      Assn.list pW w.r.W_ids *
      Assn.block pAutScr (3 * dynBagCap d.k + witEvalScrWords (dynEllAut d.k))
  post := fun w args ret =>
    ⨆ (b : ℕ) (pW : ℕ) (pAutScr : ℕ) (hL : List ℕ) (sL : List ℕ) (cL : List ℕ) (stWit : List ℕ),
      let d := w.r.g
      let A := witnessDTA (dynEllAut d.k) d.numColors d.φ
      ⌜args = [b, pW, w.r.kW, pAutScr] ∧ ret = 0 ∧
        DynStrengthenRebWitPost w.r w.hL₁ w.sL₁ w.cL₁ hL sL cL stWit⌝ *
      Assn.list b d.hdr.toList *
      Assn.list d.hdr.pPar d.a.par *
      Assn.list d.hdr.pLeft d.a.left *
      Assn.list d.hdr.pRight d.a.right *
      Assn.list d.hdr.pBagLen w.r.blList *
      Assn.list d.hdr.pBag w.r.bagFlat *
      Assn.list d.hdr.pEdges w.r.edgesFlat *
      Assn.list d.hdr.pHeight hL *
      Assn.list d.hdr.pSize sL *
      Assn.list d.hdr.pCmp cL *
      Assn.list d.hdr.pWitState stWit *
      Assn.list d.hdr.pWitCtx (witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask A) *
      Assn.list pW w.r.W_ids *
      Assn.block pAutScr (3 * dynBagCap d.k + witEvalScrWords (dynEllAut d.k))

/-- Specification of `dynStrengthenRebuildP`. -/
noncomputable def dynStrengthenRebuildSpec (ws : ℕ) : Spec DynStrengthenRebIn where
  pre := fun r args =>
    ⨆ (b : ℕ) (pW : ℕ) (pAutScr : ℕ),
      let d := r.g
      let A := witnessDTA (dynEllAut d.k) d.numColors d.φ
      let autScr := 3 * dynBagCap d.k +
        max (clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k)) (witEvalScrWords (dynEllAut d.k))
      ⌜args = [b, pW, r.kW, pAutScr] ∧
        DynStrengthenGeomPost d r.kW r.blList r.bagFlat r.edgesFlat r.top1 ∧
        DynStrengthenGeomWOk d r.kW r.W_ids ∧
        d.m < leanShrinkThreshLin d.M d.k d.s.n ∧
        d.D.tree.height d.D.tree.root < leanHeightLimitLin d.M d.k d.s.n ∧
        dynStrengthenWordBound d.M d.k d.numColors A.numStates d.s.n < 2 ^ ws⌝ *
      Assn.list b d.hdr.toList *
      Assn.list d.hdr.pPar d.a.par *
      Assn.list d.hdr.pLeft d.a.left *
      Assn.list d.hdr.pRight d.a.right *
      Assn.list d.hdr.pBagLen r.blList *
      Assn.list d.hdr.pBag r.bagFlat *
      Assn.list d.hdr.pEdges r.edgesFlat *
      Assn.list d.hdr.pHeight d.a.height *
      Assn.list d.hdr.pSize d.a.size *
      Assn.list d.hdr.pCmp d.a.cmp *
      Assn.list d.hdr.pClState d.a.clState *
      Assn.list d.hdr.pWitState d.a.witState *
      Assn.list d.hdr.pClCtx [leanSmallClosureC d.k, dynEllAut d.k] *
      Assn.list d.hdr.pWitCtx (witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask A) *
      Assn.list pW r.W_ids *
      Assn.block pAutScr autScr
  post := fun r args ret =>
    ⨆ (b : ℕ) (pW : ℕ) (pAutScr : ℕ)
      (hL : List ℕ) (sL : List ℕ) (cL : List ℕ) (stCl : List ℕ) (stWit : List ℕ),
      let d := r.g
      let A := witnessDTA (dynEllAut d.k) d.numColors d.φ
      let autScr := 3 * dynBagCap d.k +
        max (clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k)) (witEvalScrWords (dynEllAut d.k))
      ⌜args = [b, pW, r.kW, pAutScr] ∧ ret = 0 ∧
        DynStrengthenRebuildPost r hL sL cL stCl stWit⌝ *
      Assn.list b d.hdr.toList *
      Assn.list d.hdr.pPar d.a.par *
      Assn.list d.hdr.pLeft d.a.left *
      Assn.list d.hdr.pRight d.a.right *
      Assn.list d.hdr.pBagLen r.blList *
      Assn.list d.hdr.pBag r.bagFlat *
      Assn.list d.hdr.pEdges r.edgesFlat *
      Assn.list d.hdr.pHeight hL *
      Assn.list d.hdr.pSize sL *
      Assn.list d.hdr.pCmp cL *
      Assn.list d.hdr.pClState stCl *
      Assn.list d.hdr.pWitState stWit *
      Assn.list d.hdr.pClCtx [leanSmallClosureC d.k, dynEllAut d.k] *
      Assn.list d.hdr.pWitCtx (witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask A) *
      Assn.list pW r.W_ids *
      Assn.block pAutScr autScr

/-! ## Standalone Arithmetic & Word-Size Helpers -/

private lemma strengthen_reb_ws_bounds {M k numColors Q n m ws : ℕ}
    (hm : m < leanShrinkThreshLin M k n)
    (hws : dynStrengthenWordBound M k numColors Q n < 2 ^ ws) :
    let ell := dynEllAut k
    let B := dynBagCap k
    let cap := dynCap M k n
    let cCl := leanSmallClosureC k
    2 * m + 2 * n + B + 8 < 2 ^ ws ∧
    cap + cap * (B * B) + cap * dynScl k + 3 * B + clAutWrapScrWords cCl ell + cap + 64 < 2 ^ ws ∧
    2 * cCl * (m + 1) + dynScl k + clAutWrapScrWords cCl ell + 64 < 2 ^ ws ∧
    cap + cap * (B * B) + cap * dynSwit k Q + 3 * B + witEvalScrWords ell + cap + 64 < 2 ^ ws ∧
    n + dynSwit k Q + treeAlphabetSize ell (2 ^ numColors) 1 * 2 * Q * Q +
      witEvalScrWords ell + 64 < 2 ^ ws := by
  intro ell B cap cCl
  unfold dynStrengthenWordBound at hws
  dsimp only at hws
  change refRefineWordBound M k n +
      cap * (B * B + dynScl k + dynSwit k Q + 2 * cCl + 8) +
      treeAlphabetSize ell (2 ^ numColors) 1 * 2 * Q * Q +
      clAutWrapScrWords cCl ell + witEvalScrWords ell +
      2 * n + 256 < 2 ^ ws at hws
  have hcap4 : 4 ≤ cap := dynCap_pos M k n
  have hB_le_cap : B ≤ cap := by
    have hpow : B < 2 ^ (B + 3) := lt_trans (Nat.lt_add_of_pos_right (by wr_omega)) (Nat.lt_two_pow_self)
    have hfac : B ≤ 2 ^ (B + 3) * (4 * M * B ^ 5 + 4) + 16 := by
      have h1 : 1 ≤ 4 * M * B ^ 5 + 4 := by wr_omega
      have h2 := Nat.le_mul_of_pos_right (2 ^ (B + 3)) h1
      wr_omega
    have hsh : 1 ≤ leanShrinkThreshLin M k n := le_trans (by decide : 1 ≤ 4) (leanShrinkThreshLin_pos M k n)
    exact le_trans hfac (Nat.le_mul_of_pos_right _ hsh)
  have hm_cap : m + 1 ≤ cap := by
    have := dynShrinkThreshLin_le_dynCap M k n; wr_omega
  have hmul : cap * (B * B + dynScl k + dynSwit k Q + 2 * cCl + 8) =
      cap * (B * B) + cap * dynScl k + cap * dynSwit k Q + cap * (2 * cCl) + 8 * cap := by ring
  have h1 : 2 * cCl * (m + 1) ≤ cap * (2 * cCl) := by
    calc 2 * cCl * (m + 1) = (m + 1) * (2 * cCl) := Nat.mul_comm _ _
      _ ≤ cap * (2 * cCl) := Nat.mul_le_mul_right _ hm_cap
  have h2 : dynScl k ≤ cap * dynScl k := Nat.le_mul_of_pos_left _ (by wr_omega)
  have h3 : dynSwit k Q ≤ cap * dynSwit k Q := Nat.le_mul_of_pos_left _ (by wr_omega)
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma reb_single_cost_le {K C wLen H : ℕ} (hw : wLen ≤ 2 * H) (hC : 1 ≤ C) :
    K * (wLen * C + 1) + 120 ≤ (K + 120) * ((2 * H + 1) * C) := by
  have h1 : wLen * C + 1 ≤ (2 * H + 1) * C := by
    have ha : wLen * C ≤ (2 * H) * C := Nat.mul_le_mul_right C hw
    have hb : (2 * H + 1) * C = (2 * H) * C + C := by ring
    wr_omega
  have h2 : K * (wLen * C + 1) ≤ K * ((2 * H + 1) * C) := Nat.mul_le_mul_left K h1
  have h3 : 1 ≤ (2 * H + 1) * C := Nat.mul_pos (by wr_omega) hC
  wr_nlinarith

private lemma reb_total_cost_le {Kcl Kwit Ccl Cwit ell H : ℕ} :
    (Kcl + 120) * ((2 * H + 1) * (Ccl + ell + 2)) +
      (Kwit + 120) * ((2 * H + 1) * (Cwit + ell + 2)) + 40 ≤
      (Kcl + Kwit + 280) * ((2 * H + 1) * (Ccl + Cwit + ell + 3)) := by
  have h1 : (2 * H + 1) * (Ccl + ell + 2) ≤ (2 * H + 1) * (Ccl + Cwit + ell + 3) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : (2 * H + 1) * (Cwit + ell + 2) ≤ (2 * H + 1) * (Ccl + Cwit + ell + 3) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have h3 : 1 ≤ (2 * H + 1) * (Ccl + Cwit + ell + 3) := Nat.mul_pos (by wr_omega) (by wr_omega)
  wr_nlinarith

private lemma prefix_len_le_2H {m M k n : ℕ} {D : AnnotatedTD (Fin m)}
    (hh : D.tree.height D.tree.root < leanHeightLimitLin M k n) (tu tv : Fin m) :
    (treePathPrefixBU D.tree tu tv).length ≤ 2 * leanHeightLimitLin M k n := by
  have hnd := (treePathPrefixBU_refPrefixOk D tu tv).nodup
  have hcard : (treePathPrefixBU D.tree tu tv).length = (treePathPrefixBU D.tree tu tv).toFinset.card :=
    (List.toFinset_card_of_nodup hnd).symm
  rw [hcard, treePathPrefixBU_toFinset]
  have hpath : ∀ v : Fin m, (pathToRoot D.tree v).card ≤ D.tree.height D.tree.root := fun v => by
    have hfin : (pathToRoot D.tree v).card ≤ D.tree.depth v + 1 := by
      have hinj : Set.InjOn D.tree.depth (pathToRoot D.tree v : Set (Fin m)) := by
        intro a ha b hb hab
        rcases D.tree.ancestor_total (by simpa [pathToRoot] using ha) (by simpa [pathToRoot] using hb) with h | h
        · exact D.tree.eq_of_ancestor_of_depth_eq h hab
        · exact (D.tree.eq_of_ancestor_of_depth_eq h hab.symm).symm
      have hsub : (pathToRoot D.tree v).image D.tree.depth ⊆ Finset.range (D.tree.depth v + 1) := by
        intro d hd; rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (D.tree.depth_le_of_ancestor (by simpa [pathToRoot] using ha)))
      calc (pathToRoot D.tree v).card = ((pathToRoot D.tree v).image D.tree.depth).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (D.tree.depth v + 1)).card := Finset.card_le_card hsub
        _ = D.tree.depth v + 1 := Finset.card_range _
    have hdh : D.tree.depth v + 1 ≤ D.tree.height D.tree.root := by
      unfold RootedTree.height
      have h1 := Finset.le_sup (f := fun y => D.tree.depth y - D.tree.depth D.tree.root + 1)
        ((D.tree.mem_subtree_iff).mpr (D.tree.root_ancestor v))
      simpa [D.tree.depth_root] using h1
    wr_omega
  have hu := hpath tu
  have hv := hpath tv
  have hunion : (pathToRoot D.tree tu ∪ pathToRoot D.tree tv).card ≤
      (pathToRoot D.tree tu).card + (pathToRoot D.tree tv).card := Finset.card_union_le _ _
  wr_omega

private lemma clAutWrapScrWords_pos (c ell : ℕ) : 1 ≤ clAutWrapScrWords c ell := by
  unfold clAutWrapScrWords clEvalScrWords clTransScrWords clTransZScrWords clEnumScrWords
    clEntryWords clMaxVerts
  wr_omega

/-! ## Opaque Heap Wrappers for Fast Header Loads -/

private def rebClBody (r : DynStrengthenRebIn) (pW pAutScr : ℕ) : Assn :=
  let d := r.g
  Assn.list d.hdr.pPar d.a.par *
  Assn.list d.hdr.pLeft d.a.left *
  Assn.list d.hdr.pRight d.a.right *
  Assn.list d.hdr.pBagLen r.blList *
  Assn.list d.hdr.pBag r.bagFlat *
  Assn.list d.hdr.pEdges r.edgesFlat *
  Assn.list d.hdr.pHeight d.a.height *
  Assn.list d.hdr.pSize d.a.size *
  Assn.list d.hdr.pCmp d.a.cmp *
  Assn.list d.hdr.pClState d.a.clState *
  Assn.list d.hdr.pClCtx [leanSmallClosureC d.k, dynEllAut d.k] *
  Assn.list pW r.W_ids *
  Assn.block pAutScr (3 * dynBagCap d.k + clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k))

private def rebWitBody (w : DynStrengthenRebWitIn) (pW pAutScr : ℕ) : Assn :=
  let d := w.r.g
  let A := witnessDTA (dynEllAut d.k) d.numColors d.φ
  Assn.list d.hdr.pPar d.a.par *
  Assn.list d.hdr.pLeft d.a.left *
  Assn.list d.hdr.pRight d.a.right *
  Assn.list d.hdr.pBagLen w.r.blList *
  Assn.list d.hdr.pBag w.r.bagFlat *
  Assn.list d.hdr.pEdges w.r.edgesFlat *
  Assn.list d.hdr.pHeight w.hL₁ *
  Assn.list d.hdr.pSize w.sL₁ *
  Assn.list d.hdr.pCmp w.cL₁ *
  Assn.list d.hdr.pWitState d.a.witState *
  Assn.list d.hdr.pWitCtx (witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask A) *
  Assn.list pW w.r.W_ids *
  Assn.block pAutScr (3 * dynBagCap d.k + witEvalScrWords (dynEllAut d.k))

/-! ## Verification of `dynStrengthenRebClP`, `dynStrengthenRebWitP`, and `dynStrengthenRebuildP` -/

/-- Verification of `dynStrengthenRebClP`. -/
theorem dynStrengthenRebClP_meets {ws : ℕ} {prog : Program} {f clRebP : ℕ} {Kcl : ℕ}
    (hf : prog.procs[f]? = some (dynStrengthenRebClP clRebP))
    (hclReb : ∀ c : ℕ, Meets ws prog clRebP
      ((tdRebuildBottomUpSpec ws (fun ell => closureAutomaton c ell)
        (clStateRowRep c) (clAutCtxOk c) (clAutExtraPre c ws)).withCost fun d _ =>
        Kcl * (d.order.length * (clEvalCost c d.ell + d.ell + 2) + 1))) :
    Meets ws prog f ((dynStrengthenRebClSpec ws).withCost fun r _ =>
      let H := leanHeightLimitLin r.g.M r.g.k r.g.s.n
      let ell := dynEllAut r.g.k
      let cCl := leanSmallClosureC r.g.k
      (Kcl + 120) * ((2 * H + 1) * (clEvalCost cCl ell + ell + 2))) := by
  sep_enter r with hgp hWok hm hh hws
  -- 1. Fold non-header heap before `sep_words` so header loads see only 2 atoms
  sep_apply (show Assn.list r.g.hdr.pPar r.g.a.par * Assn.list r.g.hdr.pLeft r.g.a.left *
      Assn.list r.g.hdr.pRight r.g.a.right * Assn.list r.g.hdr.pBagLen r.blList *
      Assn.list r.g.hdr.pBag r.bagFlat * Assn.list r.g.hdr.pEdges r.edgesFlat *
      Assn.list r.g.hdr.pHeight r.g.a.height * Assn.list r.g.hdr.pSize r.g.a.size *
      Assn.list r.g.hdr.pCmp r.g.a.cmp * Assn.list r.g.hdr.pClState r.g.a.clState *
      Assn.list r.g.hdr.pClCtx [leanSmallClosureC r.g.k, dynEllAut r.g.k] *
      Assn.list pW r.W_ids *
      Assn.block pAutScr (3 * dynBagCap r.g.k + clAutWrapScrWords (leanSmallClosureC r.g.k) (dynEllAut r.g.k)) =
    rebClBody r pW pAutScr from by unfold rebClBody; ac_rfl)
  sep_words
  have hhdr_len : r.g.hdr.toList.length = 36 := r.g.hdr.toList_length
  have hpHdr_end : b + 36 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step; change ell = r.g.hdr.ell_aut at hell; subst ell
  sep_step; change cap = r.g.hdr.cap at hcap; subst cap
  sep_step; change Scl = r.g.hdr.Scl at hScl; subst Scl
  sep_step; change pPar = r.g.hdr.pPar at hpPar; subst pPar
  sep_step; change pLeft = r.g.hdr.pLeft at hpLeft; subst pLeft
  sep_step; change pRight = r.g.hdr.pRight at hpRight; subst pRight
  sep_step; change pBagLen = r.g.hdr.pBagLen at hpBagLen; subst pBagLen
  sep_step; change pBag = r.g.hdr.pBag at hpBag; subst pBag
  sep_step; change pEdges = r.g.hdr.pEdges at hpEdges; subst pEdges
  sep_step; change pHeight = r.g.hdr.pHeight at hpHeight; subst pHeight
  sep_step; change pSize = r.g.hdr.pSize at hpSize; subst pSize
  sep_step; change pCmp = r.g.hdr.pCmp at hpCmp; subst pCmp
  sep_step; change pClState = r.g.hdr.pClState at hpClState; subst pClState
  sep_step; change pClCtx = r.g.hdr.pClCtx at hpClCtx; subst pClCtx
  sep_apply (show rebClBody r pW pAutScr =
    Assn.list r.g.hdr.pPar r.g.a.par * Assn.list r.g.hdr.pLeft r.g.a.left *
      Assn.list r.g.hdr.pRight r.g.a.right * Assn.list r.g.hdr.pBagLen r.blList *
      Assn.list r.g.hdr.pBag r.bagFlat * Assn.list r.g.hdr.pEdges r.edgesFlat *
      Assn.list r.g.hdr.pHeight r.g.a.height * Assn.list r.g.hdr.pSize r.g.a.size *
      Assn.list r.g.hdr.pCmp r.g.a.cmp * Assn.list r.g.hdr.pClState r.g.a.clState *
      Assn.list r.g.hdr.pClCtx [leanSmallClosureC r.g.k, dynEllAut r.g.k] *
      Assn.list pW r.W_ids *
      Assn.block pAutScr (3 * dynBagCap r.g.k + clAutWrapScrWords (leanSmallClosureC r.g.k) (dynEllAut r.g.k)) from by
    unfold rebClBody; ac_rfl)
  -- 2. Call `clRebP` along `W_ids`
  rcases hgp with ⟨hv, hkW_eq, hW_le_cap, hbl_l, hbag_l, hedg_l, htop_l, hgeom, _, _⟩
  have hpar := hv.params
  have hell_eq : r.g.hdr.ell_aut = dynEllAut r.g.k := hpar.2.2.2.1
  have hScl_eq : r.g.hdr.Scl = dynScl r.g.k := hpar.2.2.2.2.2.2.2.2.2.2.1
  wr_set d := r.g
  wr_set cCl := leanSmallClosureC d.k
  wr_set ell := dynEllAut d.k
  wr_set tu := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu)
  wr_set tv := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv)
  wr_set W_fin := treePathPrefixBU d.D.tree tu tv
  wr_set D₁ := strengthenAnnTD d.D hv.isAnn d.hu d.hv
  wr_set hD₁ := strengthenAnnTD_isAnnotatedTD d.D hv.isAnn d.hu d.hv d.huv
  wr_set BG₁ : BoundariedGraph :=
    ⟨(d.s.addEdge d.hu d.hv d.huv).adj, Finset.range d.s.n, ∅, Finset.empty_subset _,
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  wr_set ρCl := (closureAutomaton cCl ell).run (closureAutomaton_isSymmetric _ _)
    (BoundariedTD.ofAnnotatedTD D₁) (BG := BG₁) ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin
  wr_set qCl : ℕ → ClosureState := fun idx =>
    if hex : ∃ y : Fin d.m, d.nid y = idx then ρCl (Classical.choose hex) else ρCl tu
  wr_set dCl : TdRebuildIn ClosureState :=
    ⟨d.hdr.cap, ell, dynScl d.k, clAutWrapScrWords cCl ell, W_fin.map d.nid,
     d.a.par, d.a.left, d.a.right, r.blList, r.bagFlat, r.edgesFlat,
     ⟨d.a.height, d.a.size, d.a.cmp, d.a.clState⟩, annSlotFinGraph D₁ d.nid, qCl, [cCl, ell]⟩
  have hW_eq : r.W_ids = W_fin.map d.nid := hWok.2 hv
  have hkW_len : r.kW = dCl.order.length := by
    dsimp only [dCl]; rw [List.length_map, hkW_eq]
  obtain ⟨hn_ws, hcl_ws, hcl_ext_ws, _, _⟩ := strengthen_reb_ws_bounds hm hws
  have hcl_ws' : d.hdr.cap + d.hdr.cap * (dynBagCap d.k * dynBagCap d.k) +
      d.hdr.cap * dynScl d.k + 3 * dynBagCap d.k + clAutWrapScrWords cCl ell +
      d.hdr.cap + 64 < 2 ^ ws := by
    rw [hpar.2.2.2.2.2.2.1]; exact hcl_ws
  have hdCl_pre : TdRebuildPre ws (fun e => closureAutomaton cCl e) (clStateRowRep cCl)
      (clAutCtxOk cCl) (clAutExtraPre cCl ws) dCl :=
    strengthen_tdRebuildPre_generic hv d.hu d.hv d.huv (fun e => closureAutomaton cCl e)
      (fun e => closureAutomaton_isSymmetric cCl e) (clStateRowRep cCl) (clAutCtxOk cCl)
      (clAutExtraPre cCl ws) hbl_l hbag_l hedg_l
      hv.clRep.wellSized.2.2.2.2.2.2.2.1 hv.clRep.wellSized.2.2.2.2.2.2.2.2.1
      hv.clRep.wellSized.2.2.2.2.2.2.2.2.2.1 hv.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.2
      rfl (clAutWrapScrWords_pos cCl ell) hcl_ws' hgeom
      (fun x _ => ⟨hv.clRep.height_eq x, hv.clRep.size_eq x, hv.clRep.cmpsize_eq x, hv.clRep.state_eq x⟩)
      hn_ws (fun x dyn => strengthen_clAutExtraPre hv d.hu d.hv d.huv dyn x hcl_ext_ws)
  sep_apply (show Assn.list pW r.W_ids *
      Assn.block pAutScr (3 * dynBagCap r.g.k + clAutWrapScrWords (leanSmallClosureC r.g.k) (dynEllAut r.g.k)) =
    Assn.list pW (W_fin.map d.nid) * Assn.block pAutScr (3 * (dCl.ell + 1) + dCl.scrWords) from by rw [hW_eq]; rfl)
  have hclReb_inst := hclReb cCl
  have hdCl_ell : r.g.hdr.ell_aut = dCl.ell := hell_eq
  have hdCl_S : r.g.hdr.Scl = dCl.S := hScl_eq
  sep_step from dCl
  sep_apply (show Assn.list pW (W_fin.map d.nid) * Assn.block pAutScr (3 * (dCl.ell + 1) + dCl.scrWords) =
    Assn.list pW r.W_ids *
      Assn.block pAutScr (3 * dynBagCap r.g.k + clAutWrapScrWords (leanSmallClosureC r.g.k) (dynEllAut r.g.k)) from by rw [hW_eq]; rfl)
  have hw_le_2H : dCl.order.length ≤ 2 * leanHeightLimitLin d.M d.k d.s.n := by
    dsimp only [dCl]; rw [List.length_map]; exact prefix_len_le_2H hh tu tv
  have hcost : Kcl * (dCl.order.length * (clEvalCost cCl dCl.ell + dCl.ell + 2) + 1) + 120 ≤
      (Kcl + 120) * ((2 * leanHeightLimitLin d.M d.k d.s.n + 1) * (clEvalCost cCl ell + ell + 2)) :=
    reb_single_cost_le (K := Kcl) (C := clEvalCost cCl ell + ell + 2) hw_le_2H (by wr_omega)
  have hpost : DynStrengthenRebClPost r hL' sL' cL' stF' := ⟨hv, h⟩
  sep_step -- return 0

/-- Verification of `dynStrengthenRebWitP`. -/
theorem dynStrengthenRebWitP_meets {ws : ℕ} {prog : Program} {f witRebP : ℕ} {Kwit : ℕ}
    (hf : prog.procs[f]? = some (dynStrengthenRebWitP witRebP))
    (hwitReb : ∀ (ℓ₀ numColors n : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
      (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))),
      Meets ws prog witRebP
        ((tdRebuildBottomUpSpec ws (witAutFamily ℓ₀ numColors vcol A)
          (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
          (witExtraPre ℓ₀ n numColors A ws)).withCost fun d _ =>
          Kwit * (d.order.length * (witEvalCost ℓ₀ A.numStates + d.ell + 2) + 1))) :
    Meets ws prog f ((dynStrengthenRebWitSpec ws).withCost fun w _ =>
      let H := leanHeightLimitLin w.r.g.M w.r.g.k w.r.g.s.n
      let ell := dynEllAut w.r.g.k
      let Q := (witnessDTA ell w.r.g.numColors w.r.g.φ).numStates
      (Kwit + 120) * ((2 * H + 1) * (witEvalCost ell Q + ell + 2))) := by
  sep_enter wi with hgp hWok hclP hm hh hws
  -- 1. Fold non-header heap before `sep_words` and hide `hwitReb` during header loads
  sep_apply (show Assn.list wi.r.g.hdr.pPar wi.r.g.a.par * Assn.list wi.r.g.hdr.pLeft wi.r.g.a.left *
      Assn.list wi.r.g.hdr.pRight wi.r.g.a.right * Assn.list wi.r.g.hdr.pBagLen wi.r.blList *
      Assn.list wi.r.g.hdr.pBag wi.r.bagFlat * Assn.list wi.r.g.hdr.pEdges wi.r.edgesFlat *
      Assn.list wi.r.g.hdr.pHeight wi.hL₁ * Assn.list wi.r.g.hdr.pSize wi.sL₁ *
      Assn.list wi.r.g.hdr.pCmp wi.cL₁ * Assn.list wi.r.g.hdr.pWitState wi.r.g.a.witState *
      Assn.list wi.r.g.hdr.pWitCtx (witCtxList (dynEllAut wi.r.g.k) wi.r.g.s.n wi.r.g.numColors
        wi.r.g.s.colorMask (witnessDTA (dynEllAut wi.r.g.k) wi.r.g.numColors wi.r.g.φ)) *
      Assn.list pW wi.r.W_ids *
      Assn.block pAutScr (3 * dynBagCap wi.r.g.k + witEvalScrWords (dynEllAut wi.r.g.k)) =
    rebWitBody wi pW pAutScr from by unfold rebWitBody; ac_rfl)
  sep_words
  have hhdr_len : wi.r.g.hdr.toList.length = 36 := wi.r.g.hdr.toList_length
  have hpHdr_end : b + 36 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hwitReb_inst := hwitReb (dynEllAut wi.r.g.k) wi.r.g.numColors wi.r.g.s.n wi.r.g.s.colorMask
    (witnessDTA (dynEllAut wi.r.g.k) wi.r.g.numColors wi.r.g.φ)
  clear hwitReb
  sep_step; change ell = wi.r.g.hdr.ell_aut at hell; subst ell
  sep_step; change cap = wi.r.g.hdr.cap at hcap; subst cap
  sep_step; change Swit = wi.r.g.hdr.Swit at hSwit; subst Swit
  sep_step; change pPar = wi.r.g.hdr.pPar at hpPar; subst pPar
  sep_step; change pLeft = wi.r.g.hdr.pLeft at hpLeft; subst pLeft
  sep_step; change pRight = wi.r.g.hdr.pRight at hpRight; subst pRight
  sep_step; change pBagLen = wi.r.g.hdr.pBagLen at hpBagLen; subst pBagLen
  sep_step; change pBag = wi.r.g.hdr.pBag at hpBag; subst pBag
  sep_step; change pEdges = wi.r.g.hdr.pEdges at hpEdges; subst pEdges
  sep_step; change pHeight = wi.r.g.hdr.pHeight at hpHeight; subst pHeight
  sep_step; change pSize = wi.r.g.hdr.pSize at hpSize; subst pSize
  sep_step; change pCmp = wi.r.g.hdr.pCmp at hpCmp; subst pCmp
  sep_step; change pWitState = wi.r.g.hdr.pWitState at hpWitState; subst pWitState
  sep_step; change pWitCtx = wi.r.g.hdr.pWitCtx at hpWitCtx; subst pWitCtx
  sep_apply (show rebWitBody wi pW pAutScr =
    Assn.list wi.r.g.hdr.pPar wi.r.g.a.par * Assn.list wi.r.g.hdr.pLeft wi.r.g.a.left *
      Assn.list wi.r.g.hdr.pRight wi.r.g.a.right * Assn.list wi.r.g.hdr.pBagLen wi.r.blList *
      Assn.list wi.r.g.hdr.pBag wi.r.bagFlat * Assn.list wi.r.g.hdr.pEdges wi.r.edgesFlat *
      Assn.list wi.r.g.hdr.pHeight wi.hL₁ * Assn.list wi.r.g.hdr.pSize wi.sL₁ *
      Assn.list wi.r.g.hdr.pCmp wi.cL₁ * Assn.list wi.r.g.hdr.pWitState wi.r.g.a.witState *
      Assn.list wi.r.g.hdr.pWitCtx (witCtxList (dynEllAut wi.r.g.k) wi.r.g.s.n wi.r.g.numColors
        wi.r.g.s.colorMask (witnessDTA (dynEllAut wi.r.g.k) wi.r.g.numColors wi.r.g.φ)) *
      Assn.list pW wi.r.W_ids *
      Assn.block pAutScr (3 * dynBagCap wi.r.g.k + witEvalScrWords (dynEllAut wi.r.g.k)) from by
    unfold rebWitBody; ac_rfl)
  -- 2. Call `witRebP` along `W_ids`
  rcases hgp with ⟨hv, hkW_eq, hW_le_cap, hbl_l, hbag_l, hedg_l, htop_l, hgeom, _, _⟩
  rcases hclP with ⟨_, hcl_inv⟩
  have hpar := hv.params
  have hell_eq : wi.r.g.hdr.ell_aut = dynEllAut wi.r.g.k := hpar.2.2.2.1
  have hSwit_eq : wi.r.g.hdr.Swit = dynSwit wi.r.g.k (witnessDTA (dynEllAut wi.r.g.k) wi.r.g.numColors wi.r.g.φ).numStates :=
    hpar.2.2.2.2.2.2.2.2.2.2.2.1
  wr_set d := wi.r.g
  wr_set ell := dynEllAut d.k
  wr_set A := witnessDTA ell d.numColors d.φ
  wr_set tu := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hu)
  wr_set tv := d.D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr d.hv)
  wr_set W_fin := treePathPrefixBU d.D.tree tu tv
  wr_set D₁ := strengthenAnnTD d.D hv.isAnn d.hu d.hv
  wr_set hD₁ := strengthenAnnTD_isAnnotatedTD d.D hv.isAnn d.hu d.hv d.huv
  wr_set BG₁ : BoundariedGraph :=
    ⟨(d.s.addEdge d.hu d.hv d.huv).adj, Finset.range d.s.n, ∅, Finset.empty_subset _,
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  wr_set ρWit := (witAutFamily ell d.numColors d.s.colorMask A ell).run
    (hornerWitnessAutomatonOf_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD D₁)
    (BG := BG₁) ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin
  wr_set qWit : ℕ → WitnessStateOf ell A.numStates := fun idx =>
    if hex : ∃ y : Fin d.m, d.nid y = idx then ρWit (Classical.choose hex) else ρWit tu
  wr_set dWit : TdRebuildIn (WitnessStateOf ell A.numStates) :=
    ⟨d.hdr.cap, ell, dynSwit d.k A.numStates, witEvalScrWords ell, W_fin.map d.nid,
     d.a.par, d.a.left, d.a.right, wi.r.blList, wi.r.bagFlat, wi.r.edgesFlat,
     ⟨wi.hL₁, wi.sL₁, wi.cL₁, d.a.witState⟩, annSlotFinGraph D₁ d.nid, qWit,
     witCtxList ell d.s.n d.numColors d.s.colorMask A⟩
  have hW_eq : wi.r.W_ids = W_fin.map d.nid := hWok.2 hv
  have hkW_len : wi.r.kW = dWit.order.length := by
    dsimp only [dWit]; rw [List.length_map, hkW_eq]
  obtain ⟨hn_ws, _, _, hwit_ws, hwit_ext_ws⟩ := strengthen_reb_ws_bounds hm hws
  have hwit_ws' : d.hdr.cap + d.hdr.cap * (dynBagCap d.k * dynBagCap d.k) +
      d.hdr.cap * dynSwit d.k A.numStates + 3 * dynBagCap d.k + witEvalScrWords ell +
      d.hdr.cap + 64 < 2 ^ ws := by
    rw [hpar.2.2.2.2.2.2.1]; exact hwit_ws
  have hW_set := treePathPrefixBU_toFinset d.D.tree tu tv
  have hstat_out : ∀ x : Fin d.m, x ∉ pathToRoot d.D.tree tu ∪ pathToRoot d.D.tree tv →
      wi.hL₁.getD (d.nid x) 0 = d.D.tree.height x ∧
      wi.sL₁.getD (d.nid x) 0 = d.D.tree.size x ∧
      wi.cL₁.getD (d.nid x) 0 = (d.D.component x).card ∧
      witStateRepFamily ell d.s.n A.numStates ell (d.D.adhesion x)
        ((witAutFamily ell d.numColors d.s.colorMask A ell).run
          (hornerWitnessAutomatonOf_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD d.D)
          (BG := ⟨d.s.adj, Finset.range d.s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hv.isAnn, Finset.empty_subset _, rfl⟩ hv.isBin x)
        (flatRow d.a.witState (dynSwit d.k A.numStates) (d.nid x)) := by
    intro x hx
    have hnot : ∀ j < (W_fin.map d.nid).length, (W_fin.map d.nid).getD j 0 ≠ d.nid x := by
      intro j hj heq
      have hj_fin : j < W_fin.length := by simpa using hj
      rw [List.getD_eq_getElem _ _ hj, List.getElem_map] at heq
      exact hx (hW_set ▸ List.mem_toFinset.mpr (hv.clRep.nid_inj heq ▸ List.getElem_mem hj_fin))
    have hkeep := hcl_inv.2.2.2.2.2.1 (d.nid x) (hv.clRep.nid_lt x) hnot
    exact ⟨hkeep.1.trans (hv.clRep.height_eq x), hkeep.2.1.trans (hv.clRep.size_eq x),
      hkeep.2.2.1.trans (hv.clRep.cmpsize_eq x), hv.witRep.state_eq x⟩
  have hdWit_pre : TdRebuildPre ws (witAutFamily ell d.numColors d.s.colorMask A)
      (witStateRepFamily ell d.s.n A.numStates) (witCtxOk ell d.s.n d.numColors d.s.colorMask A)
      (witExtraPre ell d.s.n d.numColors A ws) dWit :=
    strengthen_tdRebuildPre_generic hv d.hu d.hv d.huv
      (witAutFamily ell d.numColors d.s.colorMask A)
      (fun _ => hornerWitnessAutomatonOf_isSymmetric ell d.numColors d.s.colorMask A)
      (witStateRepFamily ell d.s.n A.numStates)
      (witCtxOk ell d.s.n d.numColors d.s.colorMask A)
      (witExtraPre ell d.s.n d.numColors A ws) hbl_l hbag_l hedg_l
      hcl_inv.2.1 hcl_inv.2.2.1 hcl_inv.2.2.2.1
      hv.witRep.wellSized.2.2.2.2.2.2.2.2.2.2.2
      ⟨rfl, rfl⟩ (by have := witEvalScrWords_pos ell; wr_omega) hwit_ws' hgeom hstat_out hn_ws
      (fun x dyn => strengthen_witExtraPre hv d.hu d.hv d.huv dyn x hwit_ext_ws)
  sep_apply (show Assn.list pW wi.r.W_ids *
      Assn.block pAutScr (3 * dynBagCap wi.r.g.k + witEvalScrWords (dynEllAut wi.r.g.k)) =
    Assn.list pW (W_fin.map d.nid) * Assn.block pAutScr (3 * (dWit.ell + 1) + dWit.scrWords) from by rw [hW_eq]; rfl)
  have hdWit_ell : wi.r.g.hdr.ell_aut = dWit.ell := hell_eq
  have hdWit_S : wi.r.g.hdr.Swit = dWit.S := hSwit_eq
  sep_step from dWit
  sep_apply (show Assn.list pW (W_fin.map d.nid) * Assn.block pAutScr (3 * (dWit.ell + 1) + dWit.scrWords) =
    Assn.list pW wi.r.W_ids *
      Assn.block pAutScr (3 * dynBagCap wi.r.g.k + witEvalScrWords (dynEllAut wi.r.g.k)) from by rw [hW_eq]; rfl)
  have hw_le_2H : dWit.order.length ≤ 2 * leanHeightLimitLin d.M d.k d.s.n := by
    dsimp only [dWit]; rw [List.length_map]; exact prefix_len_le_2H hh tu tv
  have hcost : Kwit * (dWit.order.length * (witEvalCost ell A.numStates + dWit.ell + 2) + 1) + 120 ≤
      (Kwit + 120) * ((2 * leanHeightLimitLin d.M d.k d.s.n + 1) * (witEvalCost ell A.numStates + ell + 2)) :=
    reb_single_cost_le (K := Kwit) (C := witEvalCost ell A.numStates + ell + 2) hw_le_2H (by wr_omega)
  have hpost : DynStrengthenRebWitPost wi.r wi.hL₁ wi.sL₁ wi.cL₁ hL' sL' cL' stF' := ⟨hv, h⟩
  sep_step -- return 0

/-- Verification of `dynStrengthenRebuildP`, yielding `RefDynValid` on `strengthenAnnTD`. -/
theorem dynStrengthenRebuildP_meets {ws : ℕ} {prog : Program}
    {f clWrapP witWrapP : ℕ} {Kcl Kwit : ℕ}
    (hf : prog.procs[f]? = some (dynStrengthenRebuildP clWrapP witWrapP))
    (hclW : Meets ws prog clWrapP ((dynStrengthenRebClSpec ws).withCost fun r _ =>
      let H := leanHeightLimitLin r.g.M r.g.k r.g.s.n
      let ell := dynEllAut r.g.k
      let cCl := leanSmallClosureC r.g.k
      (Kcl + 120) * ((2 * H + 1) * (clEvalCost cCl ell + ell + 2))))
    (hwitW : Meets ws prog witWrapP ((dynStrengthenRebWitSpec ws).withCost fun w _ =>
      let H := leanHeightLimitLin w.r.g.M w.r.g.k w.r.g.s.n
      let ell := dynEllAut w.r.g.k
      let Q := (witnessDTA ell w.r.g.numColors w.r.g.φ).numStates
      (Kwit + 120) * ((2 * H + 1) * (witEvalCost ell Q + ell + 2)))) :
    Meets ws prog f ((dynStrengthenRebuildSpec ws).withCost fun r _ =>
      let H := leanHeightLimitLin r.g.M r.g.k r.g.s.n
      let ell := dynEllAut r.g.k
      let cCl := leanSmallClosureC r.g.k
      let Q := (witnessDTA ell r.g.numColors r.g.φ).numStates
      (Kcl + Kwit + 280) * ((2 * H + 1) * (clEvalCost cCl ell + witEvalCost ell Q + ell + 3))) := by
  sep_enter r with hgp hWok hm hh hws
  wr_set d := r.g
  wr_set ell := dynEllAut d.k
  wr_set B := dynBagCap d.k
  wr_set cCl := leanSmallClosureC d.k
  wr_set clScr := 3 * B + clAutWrapScrWords cCl ell
  wr_set witScr := 3 * B + witEvalScrWords ell
  wr_set autScr := 3 * B + max (clAutWrapScrWords cCl ell) (witEvalScrWords ell)
  have hcl_le : clScr ≤ autScr := by dsimp only [clScr, autScr]; wr_omega
  have hwit_le : witScr ≤ autScr := by dsimp only [witScr, autScr]; wr_omega
  -- 1. Slice `pAutScr` to `clScr` and run `clWrapP`
  sep_apply (show Assn.block pAutScr autScr = Assn.block pAutScr clScr * Assn.block (pAutScr + clScr) (autScr - clScr) from by
    rw [← Assn.block_add, Nat.add_sub_of_le hcl_le])
  sep_step from r
  sep_apply (show Assn.block pAutScr clScr * Assn.block (pAutScr + clScr) (autScr - clScr) = Assn.block pAutScr autScr from by
    rw [← Assn.block_add, Nat.add_sub_of_le hcl_le])
  -- 2. Slice `pAutScr` to `witScr` and run `witWrapP`
  sep_apply (show Assn.block pAutScr autScr = Assn.block pAutScr witScr * Assn.block (pAutScr + witScr) (autScr - witScr) from by
    rw [← Assn.block_add, Nat.add_sub_of_le hwit_le])
  sep_step from (⟨r, hL₁, sL₁, cL₁, stCl⟩ : DynStrengthenRebWitIn)
  sep_apply (show Assn.block pAutScr witScr * Assn.block (pAutScr + witScr) (autScr - witScr) = Assn.block pAutScr autScr from by
    rw [← Assn.block_add, Nat.add_sub_of_le hwit_le])
  -- 3. Combine into `RefDynValid` via `strengthen_refDynValid_of_rebuild`
  have hpost : DynStrengthenRebuildPost r hL sL cL stCl stWit := by
    rcases hgp with ⟨hv, _, _, hbl_l, hbag_l, hedg_l, htop_l, hgeom, htop_D₁, hret⟩
    rcases h_1 with ⟨_, hcl_inv⟩
    rcases h_2 with ⟨_, hwit_inv⟩
    exact ⟨hv, strengthen_refDynValid_of_rebuild hv d.hu d.hv d.huv
      hbl_l hbag_l hedg_l htop_l hgeom htop_D₁ hret hcl_inv hwit_inv⟩
  have hcost := reb_total_cost_le (Kcl := Kcl) (Kwit := Kwit)
    (Ccl := clEvalCost cCl ell) (Cwit := witEvalCost ell (witnessDTA ell d.numColors d.φ).numStates)
    (ell := ell) (H := leanHeightLimitLin d.M d.k d.s.n)
  change (Kcl + 120) * ((2 * leanHeightLimitLin r.g.M r.g.k r.g.s.n + 1) *
        (clEvalCost (leanSmallClosureC r.g.k) (dynEllAut r.g.k) + dynEllAut r.g.k + 2)) +
      (Kwit + 120) * ((2 * leanHeightLimitLin r.g.M r.g.k r.g.s.n + 1) *
        (witEvalCost (dynEllAut r.g.k) (witnessDTA (dynEllAut r.g.k) r.g.numColors r.g.φ).numStates + dynEllAut r.g.k + 2)) + 40 ≤
    (Kcl + Kwit + 280) * ((2 * leanHeightLimitLin d.M d.k d.s.n + 1) *
      (clEvalCost cCl ell + witEvalCost ell (witnessDTA ell d.numColors d.φ).numStates + ell + 3)) at hcost
  sep_step -- return 0

end StrengthenRebP

end MinorDecomp.Dyn
