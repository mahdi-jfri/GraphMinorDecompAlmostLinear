module

public import MinorDecomp.Dyn.WramStrengthenSpec

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Arithmetic, Word-Size, and Heap-Splitting Helpers for `dynStrengthen` (`WramStrengthenDriverPre`)

Provides the standalone parameter, credit, and separation-logic heap-transition lemmas used by
`dynStrengthen_meets` (`MinorDecomp/Dyn/WramStrengthenDriver.lean`):

* `strengthen_refRefineUnit_pos`: positivity of `refRefineUnit M k Q`.
* `strengthen_driver_ws_bounds`: derives the geometry, rebuild, refinement, and pointer-arithmetic
  word-size bounds from the three word-size preconditions of `dynStrengthenSpec`.
* `strengthen_driver_credits_le`: combines `addVertexOnPrefix_credits_and_prep_le` with `1 ≤ unit`
  to absorb geometry, rebuild, and driver overhead inside `K * d.credits`.
* `stDrvBody`, `stDrvGeomFrame`, `stDrvRebFrame`, `stDrvRefFrame` (kept non-exposed so the driver
  cannot unfold them during `sep_step`) and the five heap-transition lemmas `stDrv_fold_body`,
  `stDrv_body_to_geom`, `stDrv_geom_to_reb`, `stDrv_reb_to_ref`, and `stDrv_ref_to_post`.
-/

public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section StrengthenDriverHelpers

/-- `refRefineUnit M k Q` is always at least `1`. -/
lemma strengthen_refRefineUnit_pos (M k Q : ℕ) : 1 ≤ refRefineUnit M k Q := by
  unfold refRefineUnit refRefineSizeFactor refRefineNodeWork
  have h1 : 0 < M + 1 := Nat.succ_pos M
  have h2 : 0 < (clMaxVerts (leanSmallClosureC k) (dynEllAut k) + 1) ^ 2 := by positivity
  have h3 : 0 < 2 ^ (dynBagCap k + 2) := Nat.two_pow_pos _
  have h4 : 0 < (dynBagCap k + 1) ^ 2 := by positivity
  have h5 : 0 < (9 * (2 * k + 1) + 9) ^ 2 := by positivity
  have h6 : 0 < zetaNodeStepCost (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
      (leanSmallClosureC k) (dynEllAut k)
      (zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k)) +
      zetaTraceStepCost (2 * k + 1) (leanSmallClosureC k + dynEllAut k)
      (leanSmallClosureC k) (dynEllAut k)
      (zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k)) +
      bkMaxNodes (leanSmallClosureC k + dynEllAut k) +
      zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) +
      refComputeProfCost (leanSmallClosureC k) (dynEllAut k) +
      clEvalCost (leanSmallClosureC k) (dynEllAut k) + witEvalCost (dynEllAut k) Q + 1 := by
    wr_omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4) h5) h6

/-- Derives all word-size and scratch-offset bounds needed inside `dynStrengthen` from the
preconditions of `dynStrengthenSpec`. -/
lemma strengthen_driver_ws_bounds {ws M k numColors Q n pScr scrSize : ℕ}
    (hscr : 2 * (n + dynCap M k n) + dynStrengthenScrWords M k n ≤ scrSize)
    (hpScr_end : pScr + scrSize < 2 ^ ws)
    (hwb : dynStrengthenWordBound M k numColors Q n < 2 ^ ws) :
    dynCap M k n * (dynBagCap k * dynBagCap k) + dynBagCap k * dynBagCap k +
      4 * dynCap M k n + n + 64 < 2 ^ ws ∧
    2 * (n + dynCap M k n) + dynCap M k n + dynBagCap k ≤ scrSize ∧
    dynCap M k n ≤ scrSize ∧
    pScr + 2 * (n + dynCap M k n) + dynCap M k n + dynBagCap k < 2 ^ ws := by
  have hgeomTmp := refRefineScrWords_ge_geomTmp M k n
  have hscr' : 2 * (n + dynCap M k n) + refRefineScrWords M k n + dynCap M k n ≤ scrSize := by
    unfold dynStrengthenScrWords at hscr; wr_omega
  have hB2_le_ref : dynBagCap k * dynBagCap k ≤ refRefineWordBound M k n := by
    unfold refRefineWordBound
    have : dynBagCap k * dynBagCap k = (dynBagCap k) ^ 2 := (sq _).symm
    wr_omega
  have hcap_mul : dynCap M k n * (dynBagCap k * dynBagCap k) + 4 * dynCap M k n ≤
      dynCap M k n * (dynBagCap k * dynBagCap k + dynScl k + dynSwit k Q +
        2 * leanSmallClosureC k + 8) := by
    have : dynCap M k n * (dynBagCap k * dynBagCap k + dynScl k + dynSwit k Q +
          2 * leanSmallClosureC k + 8) =
        dynCap M k n * (dynBagCap k * dynBagCap k) +
          dynCap M k n * (dynScl k + dynSwit k Q + 2 * leanSmallClosureC k + 4) +
          4 * dynCap M k n := by
      ring
    wr_omega
  have hgeom_le : dynCap M k n * (dynBagCap k * dynBagCap k) + dynBagCap k * dynBagCap k +
      4 * dynCap M k n + n + 64 ≤ dynStrengthenWordBound M k numColors Q n := by
    unfold dynStrengthenWordBound; dsimp only; wr_omega
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-- Total credit accounting for `dynStrengthen`: absorbs the geometry stage, the bottom-up
automaton rebuild stage, the `refRefine` credit demand, and `120` driver steps inside
`K * (unit * (Φ(D) + dynStrengthenWork))`. -/
lemma strengthen_driver_credits_le {m M k Q n u : ℕ}
    {D : RootedTD (Fin m)} (hbin : D.tree.IsBinary)
    (hwidth : D.WidthAtMost (leanDynWidth k))
    (hm : m < leanShrinkThreshLin M k n)
    (hh : D.tree.height D.tree.root < leanHeightLimitLin M k n)
    (tu tv : Fin m)
    {Kins Krel Kpl Kcl Kwit K unit : ℕ}
    (hunit : 1 ≤ unit)
    (hK : Kins + Krel + Kpl + Kcl + Kwit + 960 ≤ K) :
    let H := leanHeightLimitLin M k n
    let B := dynBagCap k
    let ell := dynEllAut k
    let cCl := leanSmallClosureC k
    let W := pathToRoot D.tree tu ∪ pathToRoot D.tree tv
    let D₁ := addVertexOnPrefix D W u
    (Kins + Krel + Kpl + 560) * ((2 * H + 1) * (B * B + 1)) +
      (Kcl + Kwit + 280) * ((2 * H + 1) * (clEvalCost cCl ell + witEvalCost ell Q + ell + 3)) +
      K * (unit * (tdPotential (leanDynWidth k) D₁ + refRefineWork M k D₁ W)) + 120 ≤
      K * (unit * (tdPotential (leanDynWidth k) D + dynStrengthenWork M k Q n)) := by
  dsimp only
  wr_set P := dynStrengthenPrepUnits M k Q n
  have hP_pos : 1 ≤ P := by
    unfold P dynStrengthenPrepUnits; dsimp only
    exact Nat.mul_pos (by wr_omega) (by wr_omega)
  have hgeom_le : (2 * leanHeightLimitLin M k n + 1) * (dynBagCap k * dynBagCap k + 1) ≤ P := by
    unfold P dynStrengthenPrepUnits; dsimp only
    have hsq : dynBagCap k * dynBagCap k = (dynBagCap k) ^ 2 := (sq _).symm
    exact Nat.mul_le_mul_left _ (by wr_omega)
  have hreb_le : (2 * leanHeightLimitLin M k n + 1) *
      (clEvalCost (leanSmallClosureC k) (dynEllAut k) +
        witEvalCost (dynEllAut k) Q + dynEllAut k + 3) ≤ P := by
    unfold P dynStrengthenPrepUnits; dsimp only
    exact Nat.mul_le_mul_left _ (by wr_omega)
  have h1 : (Kins + Krel + Kpl + 560) *
      ((2 * leanHeightLimitLin M k n + 1) * (dynBagCap k * dynBagCap k + 1)) ≤
      (Kins + Krel + Kpl + 560) * P := Nat.mul_le_mul_left _ hgeom_le
  have h2 : (Kcl + Kwit + 280) * ((2 * leanHeightLimitLin M k n + 1) *
      (clEvalCost (leanSmallClosureC k) (dynEllAut k) +
        witEvalCost (dynEllAut k) Q + dynEllAut k + 3)) ≤
      (Kcl + Kwit + 280) * P := Nat.mul_le_mul_left _ hreb_le
  have h3 : 120 ≤ 120 * P := Nat.le_mul_of_pos_right 120 hP_pos
  have hprep_sum : (Kins + Krel + Kpl + 560) * P + (Kcl + Kwit + 280) * P + 120 * P =
      (Kins + Krel + Kpl + Kcl + Kwit + 960) * P := by ring
  have hprep_K : (Kins + Krel + Kpl + Kcl + Kwit + 960) * P ≤ K * P :=
    Nat.mul_le_mul_right P hK
  have hKP_unit : K * P ≤ K * (unit * P) := Nat.mul_le_mul_left K (Nat.le_mul_of_pos_left P hunit)
  have hadd := addVertexOnPrefix_credits_and_prep_le (Q := Q) (u := u) hbin hwidth hm hh tu tv
  dsimp only at hadd
  have hadd_u : unit * (tdPotential (leanDynWidth k)
        (addVertexOnPrefix D (pathToRoot D.tree tu ∪ pathToRoot D.tree tv) u) +
      refRefineWork M k (addVertexOnPrefix D (pathToRoot D.tree tu ∪ pathToRoot D.tree tv) u)
        (pathToRoot D.tree tu ∪ pathToRoot D.tree tv)) + unit * P ≤
      unit * (tdPotential (leanDynWidth k) D + dynStrengthenWork M k Q n) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left unit hadd
  have hadd_Ku := Nat.mul_le_mul_left K hadd_u
  rw [Nat.mul_add] at hadd_Ku
  wr_omega

private lemma strengthen_zero_split (pScr n cap : ℕ) :
    Assn.list pScr (List.replicate (2 * (n + cap)) 0) =
      Assn.list pScr (List.replicate (2 * n) 0) *
      Assn.list (pScr + 2 * n) (List.replicate cap 0) *
      Assn.list (pScr + 2 * n + cap) (List.replicate cap 0) := by
  have h1 : 2 * (n + cap) = 2 * n + (cap + cap) := by wr_omega
  rw [h1, List.replicate_add, Assn.list_append, List.length_replicate,
    List.replicate_add, Assn.list_append, List.length_replicate, mul_assoc]

private lemma strengthen_scr_split3 {pScr z refScr cap scrSize : ℕ}
    (hle : z + refScr + cap ≤ scrSize) :
    Assn.block (pScr + z) (scrSize - z) =
      Assn.block (pScr + z) refScr *
      Assn.block (pScr + z + refScr) (scrSize - z - refScr - cap) *
      Assn.block (pScr + (scrSize - cap)) cap := by
  have haddr1 : pScr + (scrSize - cap) = (pScr + z) + (refScr + (scrSize - z - refScr - cap)) := by
    wr_omega
  rw [← Assn.block_add, haddr1, ← Assn.block_add]
  exact congrArg (Assn.block (pScr + z)) (by wr_omega)

private lemma strengthen_refScr_split_geom {pAutScr M k n : ℕ} :
    let B := dynBagCap k
    let cap := dynCap M k n
    Assn.block pAutScr (refRefineScrWords M k n) =
      Assn.block pAutScr cap *
      Assn.block (pAutScr + cap) B *
      Assn.block (pAutScr + cap + B) (B * B) *
      Assn.block (pAutScr + cap + B + B * B) (refRefineScrWords M k n - (cap + B + B * B)) := by
  dsimp only
  have hle := refRefineScrWords_ge_geomTmp M k n
  have hsq : dynBagCap k * dynBagCap k = (dynBagCap k) ^ 2 := (sq _).symm
  generalize refRefineScrWords M k n = refW at hle ⊢
  generalize dynCap M k n = cap at hle ⊢
  generalize dynBagCap k = B at hle hsq ⊢
  rw [← Assn.block_add,
    show pAutScr + cap + B = pAutScr + (cap + B) by wr_omega, ← Assn.block_add,
    show pAutScr + (cap + B) + B * B = pAutScr + (cap + B + B * B) by wr_omega, ← Assn.block_add]
  exact congrArg (Assn.block pAutScr) (by wr_omega)

private lemma strengthen_refScr_split_reb {pAutScr M k n : ℕ} :
    let autScr := 3 * dynBagCap k +
      max (clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k)) (witEvalScrWords (dynEllAut k))
    Assn.block pAutScr (refRefineScrWords M k n) =
      Assn.block pAutScr autScr *
      Assn.block (pAutScr + autScr) (refRefineScrWords M k n - autScr) := by
  dsimp only
  have hle := refRefineScrWords_ge_autScr M k n
  rw [← Assn.block_add, Nat.add_sub_of_le hle]

/-- Non-exposed heap wrapper holding all non-header memory of `dynStrengthen` during header loads. -/
def stDrvBody (d : DynStrengthenIn) (a : DynTDArrays) (pScr : ℕ) : Assn :=
  let A := witnessDTA (dynEllAut d.hdr.k) d.numColors d.φ
  Assn.list d.hdr.pPar a.par * Assn.list d.hdr.pLeft a.left * Assn.list d.hdr.pRight a.right *
  Assn.list d.hdr.pBagLen a.bagLen * Assn.list d.hdr.pBag a.bag * Assn.list d.hdr.pEdges a.edges *
  Assn.list d.hdr.pDep a.dep * Assn.list d.hdr.pHeight a.height * Assn.list d.hdr.pSize a.size *
  Assn.list d.hdr.pCmp a.cmp * Assn.list d.hdr.pTop a.top *
  Assn.list d.hdr.pClState a.clState * Assn.list d.hdr.pWitState a.witState *
  Assn.list d.hdr.pClCtx [d.hdr.cCl, d.hdr.ell_aut] *
  Assn.list d.hdr.pWitCtx (witCtxList (dynEllAut d.hdr.k) d.s.n d.numColors d.s.colorMask A) *
  Assn.list d.hdr.pWitAcc (acceptTableList A) * Assn.list d.hdr.pFree a.freeStack *
  Assn.list pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
  Assn.block (pScr + dynScrZeroWords d.hdr) (d.hdr.scrSize - dynScrZeroWords d.hdr)

/-- Non-exposed frame held untouched across `geomP`. -/
def stDrvGeomFrame (d : DynStrengthenIn) (a : DynTDArrays) (pScr : ℕ) : Assn :=
  let A := witnessDTA (dynEllAut d.hdr.k) d.numColors d.φ
  let cap := dynCap d.M d.k d.s.n
  let B := dynBagCap d.k
  let z := dynScrZeroWords d.hdr
  let refScr := refRefineScrWords d.M d.k d.s.n
  Assn.list d.hdr.pLeft a.left * Assn.list d.hdr.pRight a.right * Assn.list d.hdr.pDep a.dep *
  Assn.list d.hdr.pSize a.size * Assn.list d.hdr.pCmp a.cmp *
  Assn.list d.hdr.pClState a.clState * Assn.list d.hdr.pWitState a.witState *
  Assn.list d.hdr.pClCtx [d.hdr.cCl, d.hdr.ell_aut] *
  Assn.list d.hdr.pWitCtx (witCtxList (dynEllAut d.hdr.k) d.s.n d.numColors d.s.colorMask A) *
  Assn.list d.hdr.pWitAcc (acceptTableList A) * Assn.list d.hdr.pFree a.freeStack *
  Assn.list pScr (List.replicate (2 * d.s.n) 0) *
  Assn.list (pScr + 2 * d.s.n + cap) (List.replicate cap 0) *
  Assn.block (pScr + z + cap + B + B * B) (refScr - (cap + B + B * B)) *
  Assn.block (pScr + z + refScr) (d.hdr.scrSize - z - refScr - cap)

/-- Non-exposed frame held untouched across `rebP`. -/
def stDrvRebFrame (d : DynStrengthenIn) (a : DynTDArrays) (top1 : List ℕ)
    (pScr kW : ℕ) : Assn :=
  let A := witnessDTA (dynEllAut d.hdr.k) d.numColors d.φ
  let cap := dynCap d.M d.k d.s.n
  let z := dynScrZeroWords d.hdr
  let refScr := refRefineScrWords d.M d.k d.s.n
  let autScr := 3 * dynBagCap d.k +
    max (clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k)) (witEvalScrWords (dynEllAut d.k))
  Assn.list d.hdr.pDep a.dep * Assn.list d.hdr.pTop top1 *
  Assn.list d.hdr.pWitAcc (acceptTableList A) * Assn.list d.hdr.pFree a.freeStack *
  Assn.list pScr (List.replicate z 0) *
  Assn.block (pScr + z + autScr) (refScr - autScr) *
  Assn.block (pScr + z + refScr) (d.hdr.scrSize - z - refScr - cap) *
  Assn.block (pScr + (d.hdr.scrSize - cap) + kW) (cap - kW)

/-- Non-exposed frame held untouched across `refineP`. -/
def stDrvRefFrame (d : DynStrengthenIn) (pScr kW : ℕ) : Assn :=
  let cap := dynCap d.M d.k d.s.n
  let z := dynScrZeroWords d.hdr
  let refScr := refRefineScrWords d.M d.k d.s.n
  Assn.block (pScr + z + refScr) (d.hdr.scrSize - z - refScr - cap) *
  Assn.block (pScr + (d.hdr.scrSize - cap) + kW) (cap - kW)

/-- Folds all non-header memory of `dynStrengthen` into `stDrvBody` before reading the header. -/
lemma stDrv_fold_body (d : DynStrengthenIn) (b pScr : ℕ) (a : DynTDArrays) :
    DynTDCoreHeap b d.hdr a d.s d.φ *
      Assn.list pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
      Assn.block (pScr + dynScrZeroWords d.hdr) (d.hdr.scrSize - dynScrZeroWords d.hdr) =
    Assn.list b d.hdr.toList * stDrvBody d a pScr := by
  unfold DynTDCoreHeap stDrvBody; dsimp only; ac_rfl

/-- Unpacks `stDrvBody` into the footprint of `geomP` plus `stDrvGeomFrame`. -/
lemma stDrv_body_to_geom {d : DynStrengthenIn} {a : DynTDArrays}
    {pScr pMark pW pTmp pTmpBag pTmpMat : ℕ}
    (hcap_eq : d.hdr.cap = dynCap d.M d.k d.s.n)
    (hz_eq : dynScrZeroWords d.hdr = 2 * (d.s.n + dynCap d.M d.k d.s.n))
    (hscr_le3 : dynScrZeroWords d.hdr + refRefineScrWords d.M d.k d.s.n + dynCap d.M d.k d.s.n ≤
      d.hdr.scrSize)
    (hpMark : pMark = pScr + 2 * d.s.n)
    (hpW : pW = pScr + (d.hdr.scrSize - dynCap d.M d.k d.s.n))
    (hpTmp : pTmp = pScr + dynScrZeroWords d.hdr)
    (hpTmpBag : pTmpBag = pScr + dynScrZeroWords d.hdr + dynCap d.M d.k d.s.n)
    (hpTmpMat : pTmpMat = pScr + dynScrZeroWords d.hdr + dynCap d.M d.k d.s.n + dynBagCap d.k) :
    stDrvBody d a pScr =
      Assn.list d.hdr.pPar a.par * Assn.list d.hdr.pBagLen a.bagLen *
      Assn.list d.hdr.pBag a.bag * Assn.list d.hdr.pEdges a.edges *
      Assn.list d.hdr.pHeight a.height * Assn.list d.hdr.pTop a.top *
      Assn.list pMark (List.replicate d.hdr.cap 0) * Assn.block pW d.hdr.cap *
      Assn.block pTmp d.hdr.cap * Assn.block pTmpBag (dynBagCap d.k) *
      Assn.block pTmpMat (dynBagCap d.k * dynBagCap d.k) * stDrvGeomFrame d a pScr := by
  unfold stDrvBody stDrvGeomFrame; dsimp only
  rw [hz_eq, strengthen_zero_split pScr d.s.n (dynCap d.M d.k d.s.n), ← hz_eq,
    strengthen_scr_split3 hscr_le3, strengthen_refScr_split_geom, hcap_eq,
    hpMark, hpW, hpTmp, hpTmpBag, hpTmpMat]
  generalize refRefineScrWords d.M d.k d.s.n = refW
  generalize dynCap d.M d.k d.s.n = capW
  generalize dynBagCap d.k = bW
  generalize witCtxList (dynEllAut d.hdr.k) d.s.n d.numColors d.s.colorMask
    (witnessDTA (dynEllAut d.hdr.k) d.numColors d.φ) = wCtx
  generalize acceptTableList (witnessDTA (dynEllAut d.hdr.k) d.numColors d.φ) = wAcc
  ac_rfl

/-- Transitions the heap from `geomP`'s postcondition into `rebP`'s precondition plus `stDrvRebFrame`. -/
lemma stDrv_geom_to_reb {d : DynStrengthenIn} {a : DynTDArrays}
    {blList bagFlat edgesFlat top1 : List ℕ}
    {pScr pMark pW pAutScr pTmpBag pTmpMat kW : ℕ}
    (hk_eq : d.hdr.k = d.k) (hell_eq : d.hdr.ell_aut = dynEllAut d.k)
    (hcCl_eq : d.hdr.cCl = leanSmallClosureC d.k) (hcap_eq : d.hdr.cap = dynCap d.M d.k d.s.n)
    (hz_eq : dynScrZeroWords d.hdr = 2 * (d.s.n + dynCap d.M d.k d.s.n))
    (hpMark : pMark = pScr + 2 * d.s.n)
    (hpW : pW = pScr + (d.hdr.scrSize - dynCap d.M d.k d.s.n))
    (hpAut : pAutScr = pScr + dynScrZeroWords d.hdr)
    (hpTmpBag : pTmpBag = pScr + dynScrZeroWords d.hdr + dynCap d.M d.k d.s.n)
    (hpTmpMat : pTmpMat = pScr + dynScrZeroWords d.hdr + dynCap d.M d.k d.s.n + dynBagCap d.k) :
    Assn.list d.hdr.pPar a.par * Assn.list d.hdr.pBagLen blList *
      Assn.list d.hdr.pBag bagFlat * Assn.list d.hdr.pEdges edgesFlat *
      Assn.list d.hdr.pHeight a.height * Assn.list d.hdr.pTop top1 *
      Assn.list pMark (List.replicate d.hdr.cap 0) * Assn.block (pW + kW) (d.hdr.cap - kW) *
      Assn.block pAutScr d.hdr.cap * Assn.block pTmpBag (dynBagCap d.k) *
      Assn.block pTmpMat (dynBagCap d.k * dynBagCap d.k) * stDrvGeomFrame d a pScr =
    Assn.list d.hdr.pPar a.par * Assn.list d.hdr.pLeft a.left * Assn.list d.hdr.pRight a.right *
      Assn.list d.hdr.pBagLen blList * Assn.list d.hdr.pBag bagFlat *
      Assn.list d.hdr.pEdges edgesFlat * Assn.list d.hdr.pHeight a.height *
      Assn.list d.hdr.pSize a.size * Assn.list d.hdr.pCmp a.cmp *
      Assn.list d.hdr.pClState a.clState * Assn.list d.hdr.pWitState a.witState *
      Assn.list d.hdr.pClCtx [leanSmallClosureC d.k, dynEllAut d.k] *
      Assn.list d.hdr.pWitCtx (witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask
        (witnessDTA (dynEllAut d.k) d.numColors d.φ)) *
      Assn.block pAutScr (3 * dynBagCap d.k +
        max (clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k))
          (witEvalScrWords (dynEllAut d.k))) *
      stDrvRebFrame d a top1 pScr kW := by
  unfold stDrvGeomFrame stDrvRebFrame; dsimp only
  rw [hpMark, hpW, hpAut, hpTmpBag, hpTmpMat, hcap_eq, hcCl_eq, hell_eq, hk_eq]
  have hzs := strengthen_zero_split pScr d.s.n (dynCap d.M d.k d.s.n)
  rw [← hz_eq] at hzs
  have hscr_eq := (strengthen_refScr_split_geom (pAutScr := pScr + dynScrZeroWords d.hdr)
      (M := d.M) (k := d.k) (n := d.s.n)).symm.trans
    (strengthen_refScr_split_reb (pAutScr := pScr + dynScrZeroWords d.hdr)
      (M := d.M) (k := d.k) (n := d.s.n))
  rw [hzs]
  generalize refRefineScrWords d.M d.k d.s.n = refW at hscr_eq ⊢
  generalize dynCap d.M d.k d.s.n = capW at hscr_eq ⊢
  generalize (3 * dynBagCap d.k +
    max (clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k))
      (witEvalScrWords (dynEllAut d.k))) = autW at hscr_eq ⊢
  generalize dynBagCap d.k = bW at hscr_eq ⊢
  generalize witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask
    (witnessDTA (dynEllAut d.k) d.numColors d.φ) = wCtx
  generalize acceptTableList (witnessDTA (dynEllAut d.k) d.numColors d.φ) = wAcc
  wr_set L1 := Assn.block (pScr + dynScrZeroWords d.hdr) capW *
      Assn.block (pScr + dynScrZeroWords d.hdr + capW) bW *
      Assn.block (pScr + dynScrZeroWords d.hdr + capW + bW) (bW * bW) *
      Assn.block (pScr + dynScrZeroWords d.hdr + capW + bW + bW * bW) (refW - (capW + bW + bW * bW))
  wr_set R1 := Assn.block (pScr + dynScrZeroWords d.hdr) autW *
      Assn.block (pScr + dynScrZeroWords d.hdr + autW) (refW - autW)
  wr_set Y := Assn.list d.hdr.pPar a.par * Assn.list d.hdr.pLeft a.left * Assn.list d.hdr.pRight a.right *
      Assn.list d.hdr.pBagLen blList * Assn.list d.hdr.pBag bagFlat * Assn.list d.hdr.pEdges edgesFlat *
      Assn.list d.hdr.pDep a.dep * Assn.list d.hdr.pHeight a.height * Assn.list d.hdr.pSize a.size *
      Assn.list d.hdr.pCmp a.cmp * Assn.list d.hdr.pTop top1 * Assn.list d.hdr.pClState a.clState *
      Assn.list d.hdr.pWitState a.witState *
      Assn.list d.hdr.pClCtx [leanSmallClosureC d.k, dynEllAut d.k] *
      Assn.list d.hdr.pWitCtx wCtx * Assn.list d.hdr.pWitAcc wAcc * Assn.list d.hdr.pFree a.freeStack *
      Assn.list pScr (List.replicate (2 * d.s.n) 0) *
      Assn.list (pScr + 2 * d.s.n) (List.replicate capW 0) *
      Assn.list (pScr + 2 * d.s.n + capW) (List.replicate capW 0) *
      Assn.block (pScr + dynScrZeroWords d.hdr + refW) (d.hdr.scrSize - dynScrZeroWords d.hdr - refW - capW) *
      Assn.block (pScr + (d.hdr.scrSize - capW) + kW) (capW - kW)
  have h1 : ∀ X : Assn, X = L1 * Y → X = R1 * Y := fun _ h => by rw [h, hscr_eq]
  refine (h1 _ (by dsimp only [L1, Y]; ac_rfl)).trans (by dsimp only [R1, Y]; ac_rfl)

/-- Transitions the heap from `rebP`'s postcondition into `refineP`'s precondition plus `stDrvRefFrame`. -/
lemma stDrv_reb_to_ref {d : DynStrengthenIn} {a : DynTDArrays}
    {blList bagFlat edgesFlat top1 hL sL cL stCl stWit W_ids : List ℕ}
    {b pScr pW pAutScr kW : ℕ}
    (hk_eq : d.hdr.k = d.k) (hell_eq : d.hdr.ell_aut = dynEllAut d.k)
    (hcCl_eq : d.hdr.cCl = leanSmallClosureC d.k)
    (hpAut : pAutScr = pScr + dynScrZeroWords d.hdr) :
    let a₁ : DynTDArrays :=
      { par := a.par, left := a.left, right := a.right,
        bagLen := blList, bag := bagFlat, edges := edgesFlat,
        dep := a.dep, height := hL, size := sL, cmp := cL,
        top := top1, clState := stCl, witState := stWit, freeStack := a.freeStack }
    Assn.list b d.hdr.toList *
      Assn.list d.hdr.pPar a.par * Assn.list d.hdr.pLeft a.left * Assn.list d.hdr.pRight a.right *
      Assn.list d.hdr.pBagLen blList * Assn.list d.hdr.pBag bagFlat *
      Assn.list d.hdr.pEdges edgesFlat * Assn.list d.hdr.pHeight hL *
      Assn.list d.hdr.pSize sL * Assn.list d.hdr.pCmp cL *
      Assn.list d.hdr.pClState stCl * Assn.list d.hdr.pWitState stWit *
      Assn.list d.hdr.pClCtx [leanSmallClosureC d.k, dynEllAut d.k] *
      Assn.list d.hdr.pWitCtx (witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask
        (witnessDTA (dynEllAut d.k) d.numColors d.φ)) *
      Assn.list pW W_ids *
      Assn.block pAutScr (3 * dynBagCap d.k +
        max (clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k))
          (witEvalScrWords (dynEllAut d.k))) *
      stDrvRebFrame d a top1 pScr kW =
    DynTDCoreHeap b d.hdr a₁ (d.s.addEdge d.hu d.hv d.huv) d.φ *
      Assn.list pW W_ids *
      Assn.list pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
      Assn.block (pScr + dynScrZeroWords d.hdr) (refRefineScrWords d.M d.k d.s.n) *
      stDrvRefFrame d pScr kW := by
  dsimp only
  have hcm : (d.s.addEdge d.hu d.hv d.huv).colorMask = d.s.colorMask := rfl
  have hsn : (d.s.addEdge d.hu d.hv d.huv).n = d.s.n := rfl
  unfold DynTDCoreHeap stDrvRebFrame stDrvRefFrame
  rw [hcm, hsn, hpAut, hcCl_eq, hell_eq, hk_eq]
  rw [strengthen_refScr_split_reb (pAutScr := pScr + dynScrZeroWords d.hdr) (M := d.M)
    (k := d.k) (n := d.s.n)]
  dsimp only
  generalize refRefineScrWords d.M d.k d.s.n = refW
  generalize dynCap d.M d.k d.s.n = capW
  generalize (3 * dynBagCap d.k +
    max (clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k))
      (witEvalScrWords (dynEllAut d.k))) = autW
  generalize witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask
    (witnessDTA (dynEllAut d.k) d.numColors d.φ) = wCtx
  generalize acceptTableList (witnessDTA (dynEllAut d.k) d.numColors d.φ) = wAcc
  ac_rfl

/-- Recombines `refineP`'s scratch postcondition and `stDrvRefFrame` back into the full scratch
arena of `dynStrengthenSpec.post`. -/
lemma stDrv_ref_to_post {d : DynStrengthenIn} {h' : DynHdr}
    {W_ids : List ℕ} {pScr pW kW : ℕ}
    (hz_h' : dynScrZeroWords h' = dynScrZeroWords d.hdr)
    (hscr_h' : h'.scrSize = d.hdr.scrSize)
    (hscr_le3 : dynScrZeroWords d.hdr + refRefineScrWords d.M d.k d.s.n + dynCap d.M d.k d.s.n ≤
      d.hdr.scrSize)
    (hpW : pW = pScr + (d.hdr.scrSize - dynCap d.M d.k d.s.n))
    (hlen : W_ids.length = kW) (hkW_le : kW ≤ dynCap d.M d.k d.s.n) :
    Assn.list pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
      Assn.block (pScr + dynScrZeroWords d.hdr) (refRefineScrWords d.M d.k d.s.n) *
      Assn.list pW W_ids * stDrvRefFrame d pScr kW ≤
    Assn.list pScr (List.replicate (dynScrZeroWords h') 0) *
      Assn.block (pScr + dynScrZeroWords h') (h'.scrSize - dynScrZeroWords h') := by
  unfold stDrvRefFrame; dsimp only
  rw [hz_h', hscr_h', hpW]
  have hW_bl : Assn.list (pScr + (d.hdr.scrSize - dynCap d.M d.k d.s.n)) W_ids *
      Assn.block (pScr + (d.hdr.scrSize - dynCap d.M d.k d.s.n) + kW) (dynCap d.M d.k d.s.n - kW) ≤
      Assn.block (pScr + (d.hdr.scrSize - dynCap d.M d.k d.s.n)) (dynCap d.M d.k d.s.n) := by
    refine le_trans (mul_le_mul' (Assn.list_le_block hlen) le_rfl) ?_
    rw [← Assn.block_add, Nat.add_sub_of_le hkW_le]
  have hsplit := strengthen_scr_split3 (pScr := pScr) hscr_le3
  generalize refRefineScrWords d.M d.k d.s.n = refW at hsplit ⊢
  generalize dynCap d.M d.k d.s.n = capW at hW_bl hsplit ⊢
  calc _ = Assn.list pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
          (Assn.block (pScr + dynScrZeroWords d.hdr) refW *
            Assn.block (pScr + dynScrZeroWords d.hdr + refW)
              (d.hdr.scrSize - dynScrZeroWords d.hdr - refW - capW)) *
          (Assn.list (pScr + (d.hdr.scrSize - capW)) W_ids *
            Assn.block (pScr + (d.hdr.scrSize - capW) + kW) (capW - kW)) := by ac_rfl
    _ ≤ Assn.list pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
          (Assn.block (pScr + dynScrZeroWords d.hdr) refW *
            Assn.block (pScr + dynScrZeroWords d.hdr + refW)
              (d.hdr.scrSize - dynScrZeroWords d.hdr - refW - capW)) *
          Assn.block (pScr + (d.hdr.scrSize - capW)) capW :=
        mul_le_mul' le_rfl hW_bl
    _ = _ := by rw [mul_assoc, ← hsplit]

end StrengthenDriverHelpers

end MinorDecomp.Dyn
