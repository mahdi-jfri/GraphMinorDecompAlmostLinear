module

public import MinorDecomp.Dyn.WramPrefixDriver

import Mathlib.Tactic.Linarith
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The rebuild stage of the refinement driver (`refRebuildStage`)

After the graft of step 6, the nodes in `pOrderOut[0..kNew)` have new bags or new
children. So their heights, sizes, component sizes and automaton states are out of date.
`refRebuildStage` recomputes them bottom up, first for the closure automaton and then for the
witness automaton, with two copies of `tdRebuildBottomUp`. The closure copy is the one of
`prefixDriverMod`, and the witness copy is `witTdRebuildBottomUp` of `witPrefixMod`.

Both copies recompute the heights, sizes and component sizes, so the second one starts from
the values of the first. Its precondition is therefore asked for every result of the first
rebuild (`RefRebuildIn.witAt`). The two evaluators need scratch of different sizes, so the stage
owns `3 (ell + 1) + max scrCl scrWit` words, and each rebuild uses the start of it.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

section RefRebuildStage

/-- The rebuild stage of `refRefine`. Recomputes the nodes `order[0..k)` bottom up, first with
`clP` (`tdRebuildBottomUp` for the closure automaton) and then with `witP`
(`witTdRebuildBottomUp` for the witness automaton). Both use the same arrays of the tree and the
same scratch. -/
wram_def refRebuildStage (clP witP : ℕ)
    (pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pClState, pWitState,
     pOrder, k, cap, ell, sCl, sWit, pClCtx, pWitCtx, pScr) {
  _a := clP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pClState,
            pOrder, k, cap, ell, sCl, pClCtx, pScr)
  _b := witP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pWitState,
             pOrder, k, cap, ell, sWit, pWitCtx, pScr)
  return 0
}

/-- Input of `refRebuildStage`: the input `cl` of the closure rebuild, and the parts of the
witness rebuild that differ from it (the row size, the size of the scratch of its evaluator, the
old rows, the states and the context). -/
structure RefRebuildIn (Q₁ Q₂ : Type*) where
  cl : TdRebuildIn Q₁
  witS : ℕ
  witScr : ℕ
  witState : List ℕ
  witQOf : ℕ → Q₂
  witCtx : List ℕ

/-- The words of scratch of `refRebuildStage`: the three rows of the evaluators and the larger of
their two scratch sizes. -/
def RefRebuildIn.scrSize {Q₁ Q₂ : Type*} (d : RefRebuildIn Q₁ Q₂) : ℕ :=
  3 * (d.cl.ell + 1) + max d.cl.scrWords d.witScr

/-- The input of the witness rebuild, when the closure rebuild left the arrays `dyn`. -/
abbrev RefRebuildIn.witAt {Q₁ Q₂ : Type*} (d : RefRebuildIn Q₁ Q₂) (dyn : TdDynArrays) :
    TdRebuildIn Q₂ :=
  { cap := d.cl.cap, ell := d.cl.ell, S := d.witS, scrWords := d.witScr,
    order := d.cl.order, parList := d.cl.parList, leftList := d.cl.leftList,
    rightList := d.cl.rightList, blList := d.cl.blList, bagFlat := d.cl.bagFlat,
    edgesFlat := d.cl.edgesFlat, dyn0 := ⟨dyn.hList, dyn.sList, dyn.cList, d.witState⟩,
    hbOf := d.cl.hbOf, qOf := d.witQOf, ctx := d.witCtx }

/-- The invariant of a finished rebuild along the whole order. -/
abbrev RefRebuildDone {Q : Type*} (A : ∀ ell : ℕ, DetTDAutomaton ell Q)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop) (d : TdRebuildIn Q)
    (dyn : TdDynArrays) : Prop :=
  TdRebuildInv A StateRep d.cap d.ell d.S d.parList d.leftList d.rightList d.hbOf d.qOf d.dyn0
    d.order d.order.length dyn

/-- Specification of `refRebuildStage`. The closure rebuild needs its precondition, and the
witness rebuild needs its precondition for every result of the closure rebuild. After the stage,
some result `⟨hL₁, sL₁, cL₁, stCl⟩` of the closure rebuild is final for the closure states, and
the witness rebuild from it is final for the heights, sizes, component sizes and witness
states. -/
def refRebuildStageSpec {Q₁ Q₂ : Type*} (ws : ℕ)
    (A₁ : ∀ ell : ℕ, DetTDAutomaton ell Q₁) (R₁ : ∀ _ell : ℕ, Finset ℕ → Q₁ → List ℕ → Prop)
    (C₁ : ∀ _ell : ℕ, List ℕ → Prop) (E₁ : TDAutEvalIn Q₁ → Prop)
    (A₂ : ∀ ell : ℕ, DetTDAutomaton ell Q₂) (R₂ : ∀ _ell : ℕ, Finset ℕ → Q₂ → List ℕ → Prop)
    (C₂ : ∀ _ell : ℕ, List ℕ → Prop) (E₂ : TDAutEvalIn Q₂ → Prop) :
    Spec (RefRebuildIn Q₁ Q₂) where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pHeight : ℕ) (pSize : ℕ) (pCmp : ℕ) (pClState : ℕ) (pWitState : ℕ) (pOrder : ℕ)
      (pClCtx : ℕ) (pWitCtx : ℕ) (pScr : ℕ),
      ⌜args = [pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pClState,
          pWitState, pOrder, d.cl.order.length, d.cl.cap, d.cl.ell, d.cl.S, d.witS, pClCtx,
          pWitCtx, pScr] ∧
        TdRebuildPre ws A₁ R₁ C₁ E₁ d.cl ∧
        (∀ dyn : TdDynArrays, RefRebuildDone A₁ R₁ d.cl dyn →
          TdRebuildPre ws A₂ R₂ C₂ E₂ (d.witAt dyn))⌝ *
      Assn.list pPar d.cl.parList * Assn.list pLeft d.cl.leftList *
      Assn.list pRight d.cl.rightList * Assn.list pBagLen d.cl.blList *
      Assn.list pBag d.cl.bagFlat * Assn.list pEdges d.cl.edgesFlat *
      Assn.list pHeight d.cl.dyn0.hList * Assn.list pSize d.cl.dyn0.sList *
      Assn.list pCmp d.cl.dyn0.cList * Assn.list pClState d.cl.dyn0.stateFlat *
      Assn.list pWitState d.witState * Assn.list pOrder d.cl.order *
      Assn.list pClCtx d.cl.ctx * Assn.list pWitCtx d.witCtx *
      Assn.block pScr d.scrSize
  post := fun d args _ =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pHeight : ℕ) (pSize : ℕ) (pCmp : ℕ) (pClState : ℕ) (pWitState : ℕ) (pOrder : ℕ)
      (pClCtx : ℕ) (pWitCtx : ℕ) (pScr : ℕ) (stCl : List ℕ) (hL : List ℕ) (sL : List ℕ)
      (cL : List ℕ) (stWit : List ℕ),
      ⌜args = [pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pClState,
          pWitState, pOrder, d.cl.order.length, d.cl.cap, d.cl.ell, d.cl.S, d.witS, pClCtx,
          pWitCtx, pScr] ∧
        ∃ hL₁ sL₁ cL₁ : List ℕ, RefRebuildDone A₁ R₁ d.cl ⟨hL₁, sL₁, cL₁, stCl⟩ ∧
          RefRebuildDone A₂ R₂ (d.witAt ⟨hL₁, sL₁, cL₁, stCl⟩) ⟨hL, sL, cL, stWit⟩⌝ *
      Assn.list pPar d.cl.parList * Assn.list pLeft d.cl.leftList *
      Assn.list pRight d.cl.rightList * Assn.list pBagLen d.cl.blList *
      Assn.list pBag d.cl.bagFlat * Assn.list pEdges d.cl.edgesFlat *
      Assn.list pHeight hL * Assn.list pSize sL * Assn.list pCmp cL *
      Assn.list pClState stCl * Assn.list pWitState stWit * Assn.list pOrder d.cl.order *
      Assn.list pClCtx d.cl.ctx * Assn.list pWitCtx d.witCtx *
      Assn.block pScr d.scrSize

/-- A block splits at any size up to its own. -/
lemma refRebuild_block_split {a n k : ℕ} (h : n ≤ k) :
    Assn.block a k = Assn.block a n * Assn.block (a + n) (k - n) := by
  rw [← Assn.block_add, Nat.add_sub_cancel' h]

/-- `refRebuildStage` meets its specification. Its cost is the costs of the two rebuilds and a
constant. -/
theorem refRebuildStage_meets {Q₁ Q₂ : Type*} {ws : ℕ} {prog : Program} {f clP witP : ℕ}
    {A₁ : ∀ ell : ℕ, DetTDAutomaton ell Q₁} {R₁ : ∀ _ell : ℕ, Finset ℕ → Q₁ → List ℕ → Prop}
    {C₁ : ∀ _ell : ℕ, List ℕ → Prop} {E₁ : TDAutEvalIn Q₁ → Prop}
    {A₂ : ∀ ell : ℕ, DetTDAutomaton ell Q₂} {R₂ : ∀ _ell : ℕ, Finset ℕ → Q₂ → List ℕ → Prop}
    {C₂ : ∀ _ell : ℕ, List ℕ → Prop} {E₂ : TDAutEvalIn Q₂ → Prop} {T₁ T₂ : ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (refRebuildStage clP witP))
    (hcl : Meets ws prog clP ((tdRebuildBottomUpSpec ws A₁ R₁ C₁ E₁).withCost fun d _ =>
      T₁ d.order.length d.ell))
    (hwit : Meets ws prog witP ((tdRebuildBottomUpSpec ws A₂ R₂ C₂ E₂).withCost fun d _ =>
      T₂ d.order.length d.ell)) :
    Meets ws prog f ((refRebuildStageSpec ws A₁ R₁ C₁ E₁ A₂ R₂ C₂ E₂).withCost fun d _ =>
      T₁ d.cl.order.length d.cl.ell + T₂ d.cl.order.length d.cl.ell + 50) := by
  sep_enter d with hpre1 hpre2
  sep_words
  have hcl_le : 3 * (d.cl.ell + 1) + d.cl.scrWords ≤ d.scrSize :=
    Nat.add_le_add_left (le_max_left _ _) _
  have hwit_le : 3 * (d.cl.ell + 1) + d.witScr ≤ d.scrSize :=
    Nat.add_le_add_left (le_max_right _ _) _
  sep_apply (refRebuild_block_split (a := pScr) hcl_le)
  sep_step from d.cl with hinv1
  have hpre2' := hpre2 _ hinv1
  sep_apply (refRebuild_block_split (a := pScr) hcl_le).symm
  sep_apply (refRebuild_block_split (a := pScr) hwit_le)
  sep_step from (d.witAt ⟨hL', sL', cL', stF'⟩) with hinv2
  sep_apply (refRebuild_block_split (a := pScr) hwit_le).symm
  sep_step -- return 0
  exact ⟨_, _, _, hinv1, hinv2⟩

end RefRebuildStage

end MinorDecomp.Dyn
