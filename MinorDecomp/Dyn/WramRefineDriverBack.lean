module

public import MinorDecomp.Dyn.WramRefineDriverBackPre
public import MinorDecomp.Dyn.WramRefineDriverGraft
public import MinorDecomp.Dyn.WramRefineDriverCells
public import MinorDecomp.Dyn.WramRefineDriverClear

import Mathlib.Tactic.Linarith
import WordRAM.Sep.Tactic

/-!
# The back of `refRefine`: graft, rebuild and clearing

The last three steps of `refRefine` run in one procedure, `refRefineBack`.

* The graft (`refGraftStage`) replaces the prefix `W` and the explored part by the new nodes. It
  writes the list of the new nodes, bottom up.
* The rebuild (`refRebuildStage`) recomputes the heights, sizes, component sizes and both states
  along that list (`refBackRebuildIn`). Its scratch is the space of the expanded decomposition
  `D_X`, which is dead after the graft, and the free words after it.
* The clearing (`tdSetMarks` with the value `0`) clears the marks of the closure `X`, so the zero
  prefix of the scratch is zero again (`markSetRep_setMarks_zero`).

The post gives the new decomposition `D'` in the steady sense (`DynTDCoreValid`), the drop of the
potential (`RefPotentialDrop`), and the bound on the explored part of `X` by the drop
(`RefGraftOut.explored_le`), which bounds the cost of `refRefine`.

The word bound of the witness rebuild adds the size of the table of the witness automaton, which
the bound on the word size of `refRefine` does not cover. The table, the rows of the states, the
edge rows and the scratch own disjoint cells, so their sizes add up to at most `2 ^ ws`
(`refTogether`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp MinorDecomp.Mso
open scoped Classical

section RefBack

/-- The arrays of the dynamic structure besides its header and the acceptance table, at the
pointers of the header `h`: the part of `DynTDCoreHeap` that the back of `refRefine` reads and
writes. -/
def refCoreArrays {numColors : ℕ} (h : DynHdr) (a : DynTDArrays) (s : ColoredGraph numColors)
    (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pPar a.par * Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
    Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag * Assn.list h.pEdges a.edges *
    Assn.list h.pDep a.dep * Assn.list h.pHeight a.height * Assn.list h.pSize a.size *
    Assn.list h.pCmp a.cmp * Assn.list h.pTop a.top * Assn.list h.pClState a.clState *
    Assn.list h.pWitState a.witState * Assn.list h.pClCtx [h.cCl, h.ell_aut] *
    Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
      (witnessDTA (dynEllAut h.k) numColors φ)) *
    Assn.list h.pFree a.freeStack

/-- The words of the arrays of `D_X`: four arrays of `capX` words, the bags, and the starts of
the subset trees. -/
def refDXWords (ms ell : ℕ) : ℕ :=
  4 * refExpandCap ms ell + refExpandCap ms ell * ell + ms

/-- The arrays of `D_X` fill `refDXWords` words. -/
lemma refDXArrays_le_block {ms ell hpX : ℕ} {xPar xLeft xRight xBL xBag subBase : List ℕ}
    (h1 : xPar.length = refExpandCap ms ell) (h2 : xLeft.length = refExpandCap ms ell)
    (h3 : xRight.length = refExpandCap ms ell) (h4 : xBL.length = refExpandCap ms ell)
    (h5 : xBag.length = refExpandCap ms ell * ell) (h6 : subBase.length = ms) :
    refDXArrays ms ell hpX xPar xLeft xRight xBL xBag subBase ≤
      Assn.block hpX (refDXWords ms ell) := by
  unfold refDXArrays refDXWords
  rw [show 4 * refExpandCap ms ell + refExpandCap ms ell * ell + ms =
      refExpandCap ms ell + refExpandCap ms ell + refExpandCap ms ell + refExpandCap ms ell +
        refExpandCap ms ell * ell + ms by ring]
  simp only [Assn.block_add, Nat.add_assoc, mul_assoc]
  exact Assn.mul_le_mul_of_le (Assn.list_le_block h1) (Assn.mul_le_mul_of_le
    (Assn.list_le_block h2) (Assn.mul_le_mul_of_le (Assn.list_le_block h3)
      (Assn.mul_le_mul_of_le (Assn.list_le_block h4) (Assn.mul_le_mul_of_le
        (Assn.list_le_block h5) (Assn.list_le_block h6)))))

/-- The arrays of `D_X` own one cell for each entry. -/
instance ownsCells_refDXArrays {w ms ell hpX : ℕ} {xPar xLeft xRight xBL xBag subBase : List ℕ} :
    OwnsCells w (refDXArrays ms ell hpX xPar xLeft xRight xBL xBag subBase)
      (xPar.length + xLeft.length + xRight.length + xBL.length + xBag.length +
        subBase.length) := by
  unfold refDXArrays
  infer_instance

/-- The back of `refRefine`. Calls the graft `graftP` (`refGraftStage`), the rebuild `rebuildP`
(`refRebuildStage`) on the list of the new nodes with the scratch at `hpX`, and `marksP`
(`tdSetMarks`) to clear the marks of `X`. Returns `0`. -/
wram_def refRefineBack (graftP rebuildP marksP : ℕ)
    (b, pCfgG, pInX, pInF, pInBlk, pProf, pMapV, pCompBuf, pW, kW, pExp, nExp, pBlk, nBlk,
     pXHdr, pOrderOut, pScrG, pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp,
     pClState, pWitState, cap, ell, scl, swit, pClCtx, pWitCtx, hpX, pXToV, nX) {
  kNew := graftP(pCfgG, pInX, pInF, pInBlk, pProf, pMapV, pCompBuf, pW, kW, pExp, nExp, pBlk,
    nBlk, pXHdr, b, pOrderOut, pScrG)
  _r := rebuildP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pClState,
    pWitState, pOrderOut, kNew, cap, ell, scl, swit, pClCtx, pWitCtx, hpX)
  _c := marksP(pXToV, nX, pInX, 0)
  return 0
}

/-- The input of `refRefineBack`: the input `g` of the graft, the graph `s` with its colors and
the formula `φ` (for the witness automaton), the list `xToV` of the vertices of `X` with its
inverse `vToX`, and the number `rest` of free words after the arrays of `D_X`. -/
structure RefBackIn where
  g : RefGraftIn
  numColors : ℕ
  φ : MSO2Formula numColors
  s : ColoredGraph numColors
  xToV : List ℕ
  vToX : List ℕ
  rest : ℕ

/-- The scratch of the graft that the caller gives, for any input of at most `cap` nodes. -/
def refBackGraftScr (cap k : ℕ) : ℕ :=
  256 * (cap + 1) * (dynBagCap k * dynBagCap k + 1)

/-- The facts of the post of `refRefineBack`, for the new header `h'`, the new arrays `a'` and the
new decomposition `D'`.

* The fixed fields of the header are kept (`DynHdr.FixedEq`).
* The arrays hold `D'` as `DynTDCoreValid` asks.
* `D'` obeys the drop of the potential of Lemma 5.1 (`RefPotentialDrop`).
* The explored part of `X` is at most the drop of the potential plus the slack, which bounds the
  cost of `refRefine`. -/
structure RefBackOut (d : RefBackIn) (h' : DynHdr) (a' : DynTDArrays) {m' : ℕ}
    (D' : AnnotatedTD (Fin m')) (nid' : Fin m' → ℕ) : Prop where
  fixed : h'.FixedEq d.g.h
  core : DynTDCoreValid d.g.M d.g.k d.φ h' a' d.s D' nid'
  drop : ∃ hD : d.g.D.toRootedTD.IsRootedTD d.s.adj (Finset.range d.s.n),
    RefPotentialDrop d.g.M d.g.k d.g.D.toRootedTD hD d.g.W.toFinset D'.toRootedTD
  explored_le : (exploration d.s.adj (Finset.range d.s.n) d.g.D.toRootedTD d.g.W.toFinset d.g.X \
      d.g.W.toFinset).card + tdPotential (leanDynWidth d.g.k) D'.toRootedTD ≤
    tdPotential (leanDynWidth d.g.k) d.g.D.toRootedTD +
      refPotSlack d.g.M d.g.k d.g.D.toRootedTD d.g.W.toFinset

/-- **Specification of `refRefineBack`.**

* Pre: the graft input `d.g` is on the graph `s` and meets `RefGraftPre`, with the marks
  `refInFMarks` of the slots of `W`, `EV` and `BV`. The decomposition is a valid input of
  `refRefine` (`RefDynValid`), the marks at `pInX` are those of `X` (`MarkSetRep`), and the words
  of `D_X` with the free words after them cover `refBackScrNeed`. The memory holds what the graft
  reads and writes (with zero marks at `pInF` and `pInBlk`), the arrays of the sizes and states,
  the free words after `D_X`, and the list `xToV`.
* Post: for a new header `h'` and new arrays `a'`, the facts `RefBackOut` hold for a new
  decomposition `D'`. The marks at `pInX` are zero, and the words of `D_X` with the free words
  after them come back as one block. -/
noncomputable def refRefineBackSpec (ws : ℕ) : Spec RefBackIn where
  pre := fun d args =>
    ⨆ (b : ℕ) (pCfgG : ℕ) (pW : ℕ) (pExp : ℕ) (pBlk : ℕ) (pXHdr : ℕ) (pOrderOut : ℕ)
      (pScrG : ℕ) (pXToV : ℕ),
      ⌜args = [b, pCfgG, d.g.pInX, d.g.pInF, d.g.pInBlk, d.g.pProfFlat, d.g.pMapV, d.g.pCompBuf,
          pW, d.g.W.length, pExp, d.g.EV.length, pBlk, d.g.BV.length, pXHdr, pOrderOut, pScrG,
          d.g.h.pPar, d.g.h.pLeft, d.g.h.pRight, d.g.h.pBagLen, d.g.h.pBag, d.g.h.pEdges,
          d.g.h.pHeight, d.g.h.pSize, d.g.h.pCmp, d.g.h.pClState, d.g.h.pWitState, d.g.h.cap,
          d.g.h.ell_aut, d.g.h.Scl, d.g.h.Swit, d.g.h.pClCtx, d.g.h.pWitCtx, d.g.hpX, pXToV,
          d.xToV.length] ∧
        d.g.G = d.s.adj ∧ d.g.n = d.s.n ∧
        RefGraftPre d.g ∧
        d.g.inF = refInFMarks d.g.h.cap (d.g.W.map d.g.nid) (d.g.EV.map d.g.nid)
          (d.g.BV.map d.g.nid) ∧
        RefDynValid d.g.M d.g.k d.φ d.g.h d.g.a d.s d.g.D d.g.nid d.g.W.toFinset ∧
        MarkSetRep d.s.n d.g.inX d.xToV d.vToX d.g.X ∧
        refBackScrNeed d.g.k d.s.n d.g.h.cap ≤ refDXWords d.g.ms (dynEllAut d.g.k) + d.rest ∧
        pScrG + refGraftWordNeed d.g < 2 ^ ws⌝ *
      Assn.block pCfgG 6 *
      Assn.list pW (d.g.W.map d.g.nid) * Assn.list pExp d.g.expL * Assn.list pBlk d.g.blkL *
      Assn.list pXHdr (refXHdrList d.g.rootX d.g.mX d.g.ms (dynEllAut d.g.k) d.g.hpX) *
      refDXArrays d.g.ms (dynEllAut d.g.k) d.g.hpX d.g.xPar d.g.xLeft d.g.xRight d.g.xBL
        d.g.xBag d.g.subBase *
      Assn.block (d.g.hpX + refDXWords d.g.ms (dynEllAut d.g.k)) d.rest *
      Assn.list b d.g.h.toList * refCoreArrays d.g.h d.g.a d.s d.φ *
      Assn.list d.g.pInX d.g.inX * Assn.list d.g.pInF (List.replicate d.g.h.cap 0) *
      Assn.list d.g.pInBlk (List.replicate d.g.h.cap 0) * Assn.list d.g.pProfFlat d.g.profF *
      Assn.list d.g.pMapV (List.replicate d.g.n 0) * Assn.block d.g.pCompBuf d.g.h.cap *
      Assn.block pOrderOut d.g.h.cap * Assn.block pScrG (refBackGraftScr d.g.h.cap d.g.k) *
      Assn.list pXToV d.xToV
  post := fun d args r =>
    ⨆ (b : ℕ) (pCfgG : ℕ) (pW : ℕ) (pExp : ℕ) (pBlk : ℕ) (pXHdr : ℕ) (pOrderOut : ℕ)
      (pScrG : ℕ) (pXToV : ℕ) (h' : DynHdr) (a' : DynTDArrays) (m' : ℕ)
      (D' : AnnotatedTD (Fin m')) (nid' : Fin m' → ℕ),
      ⌜args = [b, pCfgG, d.g.pInX, d.g.pInF, d.g.pInBlk, d.g.pProfFlat, d.g.pMapV, d.g.pCompBuf,
          pW, d.g.W.length, pExp, d.g.EV.length, pBlk, d.g.BV.length, pXHdr, pOrderOut, pScrG,
          d.g.h.pPar, d.g.h.pLeft, d.g.h.pRight, d.g.h.pBagLen, d.g.h.pBag, d.g.h.pEdges,
          d.g.h.pHeight, d.g.h.pSize, d.g.h.pCmp, d.g.h.pClState, d.g.h.pWitState, d.g.h.cap,
          d.g.h.ell_aut, d.g.h.Scl, d.g.h.Swit, d.g.h.pClCtx, d.g.h.pWitCtx, d.g.hpX, pXToV,
          d.xToV.length] ∧ r = 0 ∧
        RefBackOut d h' a' D' nid'⌝ *
      Assn.block pCfgG 6 *
      Assn.list pW (d.g.W.map d.g.nid) * Assn.list pExp d.g.expL * Assn.list pBlk d.g.blkL *
      Assn.list pXHdr (refXHdrList d.g.rootX d.g.mX d.g.ms (dynEllAut d.g.k) d.g.hpX) *
      Assn.block d.g.hpX (refDXWords d.g.ms (dynEllAut d.g.k) + d.rest) *
      Assn.list b h'.toList * refCoreArrays d.g.h a' d.s d.φ *
      Assn.list d.g.pInX (List.replicate d.s.n 0) *
      Assn.list d.g.pInF (List.replicate d.g.h.cap 0) *
      Assn.list d.g.pInBlk (List.replicate d.g.h.cap 0) * Assn.list d.g.pProfFlat d.g.profF *
      Assn.list d.g.pMapV (List.replicate d.g.n 0) * Assn.block d.g.pCompBuf d.g.h.cap *
      Assn.block pOrderOut d.g.h.cap * Assn.block pScrG (refBackGraftScr d.g.h.cap d.g.k) *
      Assn.list pXToV d.xToV

/-- The number of new nodes that the rebuild visits is at most this bound
(`RefGraftOut.order_len`). -/
def refBackLen (d : RefBackIn) : ℕ :=
  d.g.mX + (2 * dynBagCap d.g.k + 2) * (d.g.W.length + d.g.EV.length) + 2

/-- The cost of `refRefineBack`, with the constants `Kg` of the graft and `K₁`, `K₂` of the two
rebuilds: the graft, the two rebuilds on at most `refBackLen d` nodes, and the clearing. -/
def refBackCost (Kg K₁ K₂ : ℕ) (d : RefBackIn) : ℕ :=
  Kg * refGraftCost d.g + 80 * (d.g.W.length + d.g.EV.length + d.g.BV.length) +
    K₁ * (refBackLen d * (clEvalCost (leanSmallClosureC d.g.k) (dynEllAut d.g.k) +
      dynEllAut d.g.k + 2) + 1) +
    K₂ * (refBackLen d * (witEvalCost (dynEllAut d.g.k)
      (witnessDTA (dynEllAut d.g.k) d.numColors d.φ).numStates + dynEllAut d.g.k + 2) + 1) +
    40 * d.xToV.length + 500

set_option maxHeartbeats 2000000 in
/-- `refRefineBack` meets `refRefineBackSpec`. The closure rebuild and the witness rebuild run
with automata that depend on the input, so their hypotheses have one constant for all of them
(`witPrefixMod_meetsO`). -/
theorem refRefineBack_meets {ws : ℕ} {prog : Program}
    {f graftP rebuildP marksP clP witP : ℕ} {Kg K₁ K₂ : ℕ}
    (hf : prog.procs[f]? = some (refRefineBack graftP rebuildP marksP))
    (hgraft : Meets ws prog graftP ((refGraftStageSpec ws).withCost fun d _ =>
      Kg * refGraftCost d + 80 * (d.W.length + d.EV.length + d.BV.length) + 300))
    (hreb : prog.procs[rebuildP]? = some (refRebuildStage clP witP))
    (hcl : ∀ c : ℕ, Meets ws prog clP
      ((tdRebuildBottomUpSpec ws (fun ell => closureAutomaton c ell)
        (clStateRowRep c) (clAutCtxOk c) (clAutExtraPre c ws)).withCost fun d _ =>
        K₁ * (d.order.length * (clEvalCost c d.ell + d.ell + 2) + 1)))
    (hwit : ∀ (ℓ₀ numColors n : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
      (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))),
      Meets ws prog witP
        ((tdRebuildBottomUpSpec ws (witAutFamily ℓ₀ numColors vcol A)
          (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
          (witExtraPre ℓ₀ n numColors A ws)).withCost fun d _ =>
          K₂ * (d.order.length * (witEvalCost ℓ₀ A.numStates + d.ell + 2) + 1)))
    (hmarks : Meets ws prog marksP ((tdSetMarksSpec ws).withCost fun (nodes, _, _) _ =>
      40 * nodes.length + 30)) :
    Meets ws prog f ((refRefineBackSpec ws).withCost fun d _ => refBackCost Kg K₁ K₂ d) := by
  sep_enter d with hG hn hp hinF hv hmark hscr hwsG
  obtain ⟨hn', hk, -, hell, -, hcCl, -, -, -, -, hScl, hSwit, -, -⟩ := hv.params
  have hrep := hv.activeRep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hstL⟩ := hv.clRep.wellSized
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwL⟩ := hv.witRep.wellSized
  obtain ⟨hxPL, hxLL, hxRL, hxBL, hxGL, hxSL, -⟩ := hp.ds_exp
  unfold refCoreArrays
  rw [hk]
  sep_apply (show Assn.list d.g.h.pEdges d.g.a.edges * Assn.list d.g.h.pClState d.g.a.clState *
      Assn.list d.g.h.pWitCtx (witCtxList (dynEllAut d.g.k) d.s.n d.numColors d.s.colorMask
        (witnessDTA (dynEllAut d.g.k) d.numColors d.φ)) *
      Assn.list d.g.h.pWitState d.g.a.witState *
      refDXArrays d.g.ms (dynEllAut d.g.k) d.g.hpX d.g.xPar d.g.xLeft d.g.xRight d.g.xBL
        d.g.xBag d.g.subBase *
      Assn.block (d.g.hpX + refDXWords d.g.ms (dynEllAut d.g.k)) d.rest =
      refTogether (Assn.list d.g.h.pEdges d.g.a.edges *
        Assn.list d.g.h.pClState d.g.a.clState *
        Assn.list d.g.h.pWitCtx (witCtxList (dynEllAut d.g.k) d.s.n d.numColors d.s.colorMask
          (witnessDTA (dynEllAut d.g.k) d.numColors d.φ)) *
        Assn.list d.g.h.pWitState d.g.a.witState *
        refDXArrays d.g.ms (dynEllAut d.g.k) d.g.hpX d.g.xPar d.g.xLeft d.g.xRight d.g.xBL
          d.g.xBag d.g.subBase *
        Assn.block (d.g.hpX + refDXWords d.g.ms (dynEllAut d.g.k)) d.rest) from rfl)
  sep_words
  have hsum : d.g.a.edges.length + d.g.a.clState.length +
      (witCtxList (dynEllAut d.g.k) d.s.n d.numColors d.s.colorMask
        (witnessDTA (dynEllAut d.g.k) d.numColors d.φ)).length + d.g.a.witState.length +
      (d.g.xPar.length + d.g.xLeft.length + d.g.xRight.length + d.g.xBL.length +
        d.g.xBag.length + d.g.subBase.length) + d.rest ≤ 2 ^ ws := by assumption
  sep_apply (show refTogether (Assn.list d.g.h.pEdges d.g.a.edges *
        Assn.list d.g.h.pClState d.g.a.clState *
        Assn.list d.g.h.pWitCtx (witCtxList (dynEllAut d.g.k) d.s.n d.numColors d.s.colorMask
          (witnessDTA (dynEllAut d.g.k) d.numColors d.φ)) *
        Assn.list d.g.h.pWitState d.g.a.witState *
        refDXArrays d.g.ms (dynEllAut d.g.k) d.g.hpX d.g.xPar d.g.xLeft d.g.xRight d.g.xBL
          d.g.xBag d.g.subBase *
        Assn.block (d.g.hpX + refDXWords d.g.ms (dynEllAut d.g.k)) d.rest) =
      Assn.list d.g.h.pEdges d.g.a.edges * Assn.list d.g.h.pClState d.g.a.clState *
      Assn.list d.g.h.pWitCtx (witCtxList (dynEllAut d.g.k) d.s.n d.numColors d.s.colorMask
        (witnessDTA (dynEllAut d.g.k) d.numColors d.φ)) *
      Assn.list d.g.h.pWitState d.g.a.witState *
      refDXArrays d.g.ms (dynEllAut d.g.k) d.g.hpX d.g.xPar d.g.xLeft d.g.xRight d.g.xBL
        d.g.xBag d.g.subBase *
      Assn.block (d.g.hpX + refDXWords d.g.ms (dynEllAut d.g.k)) d.rest from rfl)
  -- The word bound of the two rebuilds.
  have hwctx : (witCtxList (dynEllAut d.g.k) d.s.n d.numColors d.s.colorMask
      (witnessDTA (dynEllAut d.g.k) d.numColors d.φ)).length = 8 + d.s.n +
      treeAlphabetSize (dynEllAut d.g.k) (2 ^ d.numColors) 1 * 2 *
        (witnessDTA (dynEllAut d.g.k) d.numColors d.φ).numStates *
        (witnessDTA (dynEllAut d.g.k) d.numColors d.φ).numStates := by
    simp [witCtxList, encodeWitDelta_length]
    wr_omega
  have hwsR : d.g.h.cap * (dynBagCap d.g.k * dynBagCap d.g.k) + d.g.h.cap * dynScl d.g.k +
      (8 + d.s.n + treeAlphabetSize (dynEllAut d.g.k) (2 ^ d.numColors) 1 * 2 *
        (witnessDTA (dynEllAut d.g.k) d.numColors d.φ).numStates *
        (witnessDTA (dynEllAut d.g.k) d.numColors d.φ).numStates) +
      d.g.h.cap * dynSwit d.g.k (witnessDTA (dynEllAut d.g.k) d.numColors d.φ).numStates +
      refBackScrNeed d.g.k d.s.n d.g.h.cap ≤ 2 ^ ws := by
    rw [hrep.edges_len, hwctx, hxPL, hxLL, hxRL, hxBL, hxGL, hxSL] at hsum
    have h1 : d.g.a.clState.length = d.g.h.cap * dynScl d.g.k := hstL
    have h2 : d.g.a.witState.length =
        d.g.h.cap * dynSwit d.g.k (witnessDTA (dynEllAut d.g.k) d.numColors d.φ).numStates := hwL
    rw [h1, h2] at hsum
    unfold refDXWords at hscr
    wr_omega
  -- The graft.
  have hroom := hp.room
  have hWE : d.g.W.length + d.g.EV.length ≤
      (2 * dynBagCap d.g.k + 2) * (d.g.W.length + d.g.EV.length) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have hscrG : refGraftScrWords d.g ≤ refBackGraftScr d.g.h.cap d.g.k := by
    unfold refGraftScrWords refBackGraftScr RefGraftIn.size
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by wr_omega))
  sep_apply (refRebuild_block_split (a := pScrG) hscrG)
  sep_apply (show Assn.list d.g.h.pPar d.g.a.par * Assn.list d.g.h.pLeft d.g.a.left *
      Assn.list d.g.h.pRight d.g.a.right * Assn.list d.g.h.pBagLen d.g.a.bagLen *
      Assn.list d.g.h.pBag d.g.a.bag * Assn.list d.g.h.pEdges d.g.a.edges *
      Assn.list d.g.h.pDep d.g.a.dep * Assn.list d.g.h.pHeight d.g.a.height *
      Assn.list d.g.h.pTop d.g.a.top * Assn.list d.g.h.pFree d.g.a.freeStack =
      refGraftActive d.g.h d.g.a from rfl)
  sep_step from d.g with hr hordL hout hxP' hxL' hxR' hxB' hxG' hxS'
  -- The facts of the graft.
  have hfix := hout.fixed
  have hrep' := hout.rep
  have hAT' := hout.isAnn
  obtain ⟨-, hbin', hW', -⟩ := hout.props hp
  have hordOk := hout.order
  have hordLe := hout.order_len
  rw [hG, hn] at hrep' hAT'
  -- The list of the new nodes.
  obtain ⟨ord, hordD⟩ : ∃ ord, ord = List.take kNew ordF := ⟨_, rfl⟩
  have hordLen : ord.length = kNew := by rw [hordD, List.length_take]; wr_omega
  sep_apply (show Assn.list pOrderOut ordF = Assn.list pOrderOut ord *
      Assn.list (pOrderOut + ord.length) (ordF.drop kNew) by
    rw [hordD, ← Assn.list_append, List.take_append_drop])
  rw [← hordD] at hordOk hordLe
  subst hordLen
  -- The scratch of the rebuild: the words of `D_X` and the free words after them.
  sep_apply (refDXArrays_le_block (hpX := d.g.hpX) (by rw [hxP', hxPL]) (by rw [hxL', hxLL])
    (by rw [hxR', hxRL]) (by rw [hxB', hxBL]) (by rw [hxG', hxGL]) (by rw [hxS', hxSL]))
  sep_apply (Assn.block_add d.g.hpX (refDXWords d.g.ms (dynEllAut d.g.k)) d.rest).symm
  have hmax : max (clAutWrapScrWords (leanSmallClosureC d.g.k) (dynEllAut d.g.k))
      (witEvalScrWords (dynEllAut d.g.k)) ≤ clAutWrapScrWords (leanSmallClosureC d.g.k)
        (dynEllAut d.g.k) + witEvalScrWords (dynEllAut d.g.k) :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hscR : 3 * (d.g.h.ell_aut + 1) + max (clAutWrapScrWords (leanSmallClosureC d.g.k)
      (dynEllAut d.g.k)) (witEvalScrWords (dynEllAut d.g.k)) ≤
      refDXWords d.g.ms (dynEllAut d.g.k) + d.rest := by
    unfold refBackScrNeed at hscr
    rw [hell]
    wr_omega
  sep_apply (refRebuild_block_split (a := d.g.hpX) hscR)
  -- The rebuild.
  unfold refGraftActive
  sep_apply (show Assn.list d.g.h.pClCtx [d.g.h.cCl, d.g.h.ell_aut] =
      Assn.list d.g.h.pClCtx [leanSmallClosureC d.g.k, dynEllAut d.g.k] by rw [hcCl, hell])
  have hpreR := refBack_rebuildPre (cap := d.g.h.cap) (ell := d.g.h.ell_aut) (S := d.g.h.Scl)
    (witS := d.g.h.Swit) (ws := ws) hv hfix hrep' hordOk hAT' hbin' hW' rfl hell hScl hSwit hwsR
  have hRb := refRebuildStage_meets (ws := ws)
    (T₁ := fun len ell => K₁ * (len * (clEvalCost (leanSmallClosureC d.g.k) ell + ell + 2) + 1))
    (T₂ := fun len ell => K₂ * (len * (witEvalCost (dynEllAut d.g.k)
      (witnessDTA (dynEllAut d.g.k) d.numColors d.φ).numStates + ell + 2) + 1))
    hreb (hcl (leanSmallClosureC d.g.k))
    (hwit (dynEllAut d.g.k) d.numColors d.s.n d.s.colorMask
      (witnessDTA (dynEllAut d.g.k) d.numColors d.φ))
  sep_apply (show Assn.block d.g.hpX (3 * (d.g.h.ell_aut + 1) +
      max (clAutWrapScrWords (leanSmallClosureC d.g.k) (dynEllAut d.g.k))
        (witEvalScrWords (dynEllAut d.g.k))) =
    Assn.block d.g.hpX (RefRebuildIn.scrSize (⟨⟨d.g.h.cap, d.g.h.ell_aut, d.g.h.Scl,
        clAutWrapScrWords (leanSmallClosureC d.g.k) (dynEllAut d.g.k), ord, a'.par, a'.left,
        a'.right, a'.bagLen, a'.bag, a'.edges, ⟨a'.height, d.g.a.size, d.g.a.cmp, d.g.a.clState⟩,
        refHbOf D' nid', refQOf nid' (refClRun d.g.k hAT' hbin') ∅,
        [leanSmallClosureC d.g.k, dynEllAut d.g.k]⟩,
      d.g.h.Swit, witEvalScrWords (dynEllAut d.g.k), d.g.a.witState,
      refQOf nid' (refWitRun d.g.k d.s.colorMask d.φ hAT' hbin')
        (refWitQ0 (dynEllAut d.g.k) d.numColors d.φ),
      witCtxList (dynEllAut d.g.k) d.s.n d.numColors d.s.colorMask
        (witnessDTA (dynEllAut d.g.k) d.numColors d.φ)⟩ :
      RefRebuildIn ClosureState (WitnessStateOf (dynEllAut d.g.k)
        (witnessDTA (dynEllAut d.g.k) d.numColors d.φ).numStates))) from rfl)
  sep_step from (⟨⟨d.g.h.cap, d.g.h.ell_aut, d.g.h.Scl,
      clAutWrapScrWords (leanSmallClosureC d.g.k) (dynEllAut d.g.k), ord, a'.par, a'.left,
      a'.right, a'.bagLen, a'.bag, a'.edges, ⟨a'.height, d.g.a.size, d.g.a.cmp, d.g.a.clState⟩,
      refHbOf D' nid', refQOf nid' (refClRun d.g.k hAT' hbin') ∅,
      [leanSmallClosureC d.g.k, dynEllAut d.g.k]⟩,
    d.g.h.Swit, witEvalScrWords (dynEllAut d.g.k), d.g.a.witState,
    refQOf nid' (refWitRun d.g.k d.s.colorMask d.φ hAT' hbin')
      (refWitQ0 (dynEllAut d.g.k) d.numColors d.φ),
    witCtxList (dynEllAut d.g.k) d.s.n d.numColors d.s.colorMask
      (witnessDTA (dynEllAut d.g.k) d.numColors d.φ)⟩ :
    RefRebuildIn ClosureState (WitnessStateOf (dynEllAut d.g.k)
      (witnessDTA (dynEllAut d.g.k) d.numColors d.φ).numStates)) with hdone
  rotate_left
  · exact hpreR.1
  · exact hpreR.2
  -- The clearing of the marks of `X`.
  have hmk1 := markSetRep_setMarks_pre hmark
  have hmk2 : d.g.inX.length + d.xToV.length + 0 + 16 < 2 ^ ws := by
    have h1 := hmark.1
    have h2 := markSetRep_le_n hmark
    unfold refBackScrNeed at hwsR
    wr_omega
  sep_step from ((d.xToV, d.g.inX, 0) : List ℕ × List ℕ × ℕ)
  rw [markSetRep_setMarks_zero hmark]
  -- The memory of the post.
  sep_apply (show Assn.block d.g.hpX (RefRebuildIn.scrSize (⟨⟨d.g.h.cap, d.g.h.ell_aut, d.g.h.Scl,
        clAutWrapScrWords (leanSmallClosureC d.g.k) (dynEllAut d.g.k), ord, a'.par, a'.left,
        a'.right, a'.bagLen, a'.bag, a'.edges, ⟨a'.height, d.g.a.size, d.g.a.cmp, d.g.a.clState⟩,
        refHbOf D' nid', refQOf nid' (refClRun d.g.k hAT' hbin') ∅,
        [leanSmallClosureC d.g.k, dynEllAut d.g.k]⟩,
      d.g.h.Swit, witEvalScrWords (dynEllAut d.g.k), d.g.a.witState,
      refQOf nid' (refWitRun d.g.k d.s.colorMask d.φ hAT' hbin')
        (refWitQ0 (dynEllAut d.g.k) d.numColors d.φ),
      witCtxList (dynEllAut d.g.k) d.s.n d.numColors d.s.colorMask
        (witnessDTA (dynEllAut d.g.k) d.numColors d.φ)⟩ :
      RefRebuildIn ClosureState (WitnessStateOf (dynEllAut d.g.k)
        (witnessDTA (dynEllAut d.g.k) d.numColors d.φ).numStates))) =
    Assn.block d.g.hpX (3 * (d.g.h.ell_aut + 1) +
      max (clAutWrapScrWords (leanSmallClosureC d.g.k) (dynEllAut d.g.k))
        (witEvalScrWords (dynEllAut d.g.k))) from rfl)
  sep_apply (refRebuild_block_split (a := d.g.hpX) hscR).symm
  sep_apply (refRebuild_block_split (a := pScrG) hscrG).symm
  sep_apply (Assn.list_le_block (a := pCfgG) (n := 6)
    (l := [d.g.pInX, d.g.pInF, d.g.pInBlk, d.g.pProfFlat, d.g.pMapV, d.g.pCompBuf]) rfl)
  have hOE : ord ++ ordF.drop ord.length = ordF := by
    conv_rhs => rw [← List.take_append_drop ord.length ordF]
    rw [← hordD]
  sep_apply (show Assn.list pOrderOut ord * Assn.list (pOrderOut + ord.length)
      (ordF.drop ord.length) = Assn.list pOrderOut ordF by rw [← Assn.list_append, hOE])
  sep_apply (Assn.list_le_block (a := pOrderOut) hordL)
  sep_apply (show Assn.list d.g.h.pClCtx [leanSmallClosureC d.g.k, dynEllAut d.g.k] =
      Assn.list d.g.h.pClCtx [d.g.h.cCl, d.g.h.ell_aut] by rw [hcCl, hell])
  -- The facts of the post.
  obtain ⟨hL₁, sL₁, cL₁, hcl1, hwit1⟩ := hdone
  have hcore := refBack_coreValid (cap := d.g.h.cap) (ell := d.g.h.ell_aut) (S := d.g.h.Scl)
    (witS := d.g.h.Swit) hv hfix hrep' hordOk hAT' hbin' hW' rfl hell hScl hSwit hcl1 hwit1
  have hdropS : ∃ hD : d.g.D.toRootedTD.IsRootedTD d.s.adj (Finset.range d.s.n),
      RefPotentialDrop d.g.M d.g.k d.g.D.toRootedTD hD d.g.W.toFinset D'.toRootedTD := by
    have key : ∀ (G : SimpleGraph ℕ) (n : ℕ), G = d.s.adj → n = d.s.n →
        ∀ hD : d.g.D.toRootedTD.IsRootedTD G (Finset.range n),
        RefPotentialDrop d.g.M d.g.k d.g.D.toRootedTD hD d.g.W.toFinset D'.toRootedTD →
        ∃ hD : d.g.D.toRootedTD.IsRootedTD d.s.adj (Finset.range d.s.n),
          RefPotentialDrop d.g.M d.g.k d.g.D.toRootedTD hD d.g.W.toFinset D'.toRootedTD := by
      rintro G n rfl rfl hD h
      exact ⟨hD, h⟩
    exact key _ _ hG hn _ (hout.props hp).2.2.2
  have hexpl := hout.explored_le hp
  rw [hG, hn] at hexpl
  have hpost : RefBackOut d h' ⟨a'.par, a'.left, a'.right, a'.bagLen, a'.bag, a'.edges, a'.dep,
      hL, sL, cL, a'.top, stCl, stWit, a'.freeStack⟩ D' nid' := ⟨hfix, hcore, hdropS, hexpl⟩
  -- The credits.
  have hlen : ord.length ≤ refBackLen d := by unfold refBackLen; wr_omega
  have hc1 : K₁ * (ord.length * (clEvalCost (leanSmallClosureC d.g.k) d.g.h.ell_aut +
      d.g.h.ell_aut + 2) + 1) ≤ K₁ * (refBackLen d * (clEvalCost (leanSmallClosureC d.g.k)
        (dynEllAut d.g.k) + dynEllAut d.g.k + 2) + 1) := by
    rw [hell]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
  have hc2 : K₂ * (ord.length * (witEvalCost (dynEllAut d.g.k)
      (witnessDTA (dynEllAut d.g.k) d.numColors d.φ).numStates + d.g.h.ell_aut + 2) + 1) ≤
      K₂ * (refBackLen d * (witEvalCost (dynEllAut d.g.k)
        (witnessDTA (dynEllAut d.g.k) d.numColors d.φ).numStates + dynEllAut d.g.k + 2) + 1) := by
    rw [hell]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
  sep_step -- return
  unfold refCoreArrays
  rw [hk]
  sep_exists b, pCfgG, pW, pExp, pBlk, pXHdr, pOrderOut, pScrG, pXToV, h',
    (⟨a'.par, a'.left, a'.right, a'.bagLen, a'.bag, a'.edges, a'.dep, hL, sL, cL, a'.top, stCl,
      stWit, a'.freeStack⟩ : DynTDArrays), m', D', nid'
  unfold refBackCost
  wr_omega

end RefBack

end MinorDecomp.Dyn
