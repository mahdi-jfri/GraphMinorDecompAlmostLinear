/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereTopBackSpec
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): The Cell Collector in the Terms of `lhRunSphereBack`

The cell collector `lhRunSphereCells` reads three source records. Each record names the lists of
one cell table: the cells of the restriction cycle with the refinement of stage (c) of the cycle,
and the cells of each rectangle with its refinement. In `lhRunSphereBack` these lists sit inside the
folded tables of stages (a) to (c). Lemma `lhRunSphTop_cellsFrame_eq` takes the three source records
out of the folded tables. With it, Theorem `lhRunSphTop_cells_meets` turns the published spec of the
cell collector into `lhRunSphTopCellsSpec` of `BandAlgoLetterHandleRunSphereTopBackSpec.lean`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterPasteRingDet letterRing8SkelDet lhRunSphPieceRecs lhRunSphChordTab

/-! ## 1. The source records inside the folded tables -/

/-- The rest of the tables of stages (a) to (c) when the three source records are taken out. -/
@[expose] public noncomputable def lhRunSphTopCellsRest (idx : Lemma107Idx)
    (st : LetterHandleStripOut) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (pRf : LhRunRefinePtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx st
  let G := idx.S.graph
  Assn.list pRf.ann.pDesc (pRf.ann.desc cr.ring.M_out cr.ring.outerCells) *
  Assn.list pRf.recA.pDesc (pRf.recA.desc (rc 0).M_rect (rc 0).rectCells) *
  Assn.list pRf.recB.pDesc (pRf.recB.desc (rc 1).M_rect (rc 1).rectCells) *
  (lhRunSphTopCropRestC idx pCr * lhRunSphTopRefRest G cr.ring.M_out cr.ring.outerCells pRf.ann) *
  (lhRunSphTopRectRestC G (rc 0) pRc0 *
    lhRunSphTopRefRest G (rc 0).M_rect (rc 0).rectCells pRf.recA) *
  (lhRunSphTopRectRestC G (rc 1) pRc1 *
    lhRunSphTopRefRest G (rc 1).M_rect (rc 1).rectCells pRf.recB)

/-- Regrouping of a product of assertions, used by Lemma `lhRunSphTop_cellsFrame_eq`. -/
theorem lhRunSphTop_regroup4 {T R0 R1 dA dB dC OA O0 O1 SA S0 S1 XA X0 X1 : Assn}
    (hA : T * OA = SA * XA) (h0 : R0 * O0 = S0 * X0) (h1 : R1 * O1 = S1 * X1) :
    T * R0 * R1 * (dA * dB * dC * (OA * O0 * O1)) =
      SA * S0 * S1 * (dA * dB * dC * XA * X0 * X1) := by
  calc _ = (T * OA) * (R0 * O0) * (R1 * O1) * (dA * dB * dC) := by ac_rfl
    _ = _ := by rw [hA, h0, h1]; ac_rfl

/-- The folded tables that the cell collector reads are the three source records and the rest. -/
public theorem lhRunSphTop_cellsFrame_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs) (pRf : LhRunRefinePtrs) :
    lhRunSphTopCropTail idx pCr *
      lhRunRectTabs idx.S.graph (lhRcD idx st 0) pRc0 *
      lhRunRectTabs idx.S.graph (lhRcD idx st 1) pRc1 *
      lhRunRefineTabs idx (letterHandleCropDet idx) (lhRcD idx st) pRf =
    lhRunSphSrcAssn (lhRunSphMain_srcCellsA idx) (lhRunSphSrcPtrsA pCr pRf.ann) *
      lhRunSphSrcAssn (lhRunSphMain_srcCellsR idx st 0) (lhRunSphSrcPtrsR pRc0 pRf.recA) *
      lhRunSphSrcAssn (lhRunSphMain_srcCellsR idx st 1) (lhRunSphSrcPtrsR pRc1 pRf.recB) *
      lhRunSphTopCellsRest idx st pCr pRc0 pRc1 pRf := by
  rw [lhRunSphTop_refine_split, lhRunSphTop_refTail_eq]
  exact lhRunSphTop_regroup4 (lhRunSphTop_cellsA_view idx pCr pRf.ann)
    (lhRunSphTop_cellsR_view idx st 0 pRc0 pRf.recA)
    (lhRunSphTop_cellsR_view idx st 1 pRc1 pRf.recB)

/-! ## 2. The input of the cell collector -/

public theorem lhRunSphTopCellsIn_space (y : LhRunSphBackIn) :
    lhRunSphCellsSpace (lhRunSphCapN (lhRunSphTopCellsIn y)) (lhRunSphCapP (lhRunSphTopCellsIn y))
      (lhRunSphCapV (lhRunSphTopCellsIn y)) (lhRunSphCapE (lhRunSphTopCellsIn y))
      (lhRunSphTopCellsIn y).mG = lhRunSphTopCellsSpace y.idx y.st := rfl

public theorem lhRunSphTopCellsIn_capN (y : LhRunSphBackIn) :
    lhRunSphCapN (lhRunSphTopCellsIn y) = lhRunSphMain_capN y.idx y.st := rfl

public theorem lhRunSphTopCellsIn_capP (y : LhRunSphBackIn) :
    lhRunSphCapP (lhRunSphTopCellsIn y) = lhRunSphMain_capP y.idx y.st := rfl

public theorem lhRunSphTopCellsIn_capV (y : LhRunSphBackIn) :
    lhRunSphCapV (lhRunSphTopCellsIn y) = lhRunSphMain_capV y.idx y.st := rfl

public theorem lhRunSphTopCellsIn_capE (y : LhRunSphBackIn) :
    lhRunSphCapE (lhRunSphTopCellsIn y) = lhRunSphMain_capE y.idx y.st := rfl

/-- The four counts that the cell collector writes are the counts of the cells of the sphere,
by the agreement of its records with the cells of the sphere (Lemma
`lhRunSphMain_cellsRecs_eq` and the field `hRecs_cells` of `LhRunSphereFacts`). -/
public theorem lhRunSphTop_curWords (y : LhRunSphBackIn) (f : LhRunSphereFacts y.idx y.st)
    (pf : LhRunSphPasteFacts y.idx y.st) :
    lhRunSphCurWords (lhRunSphCellsRecs (lhRunSphTopCellsIn y)) =
      [(lhSpD y.idx y.st).sphCells.length,
        ((lhSpD y.idx y.st).sphCells.map Cell.ports).flatten.length,
        ((lhSpD y.idx y.st).sphCells.map Cell.verts).flatten.length,
        ((lhSpD y.idx y.st).sphCells.map Cell.edges).flatten.length] := by
  unfold lhRunSphTopCellsIn
  rw [lhRunSphMain_cellsRecs_eq _ _ _ _ _ _ _ _ _ pf, ← f.hRecs_cells]
  simp only [lhRunSphCurWords, List.length_map, List.map_map, Function.comp_def]

/-! ## 3. The spec -/

set_option maxHeartbeats 2000000 in
/-- The cell collector meets `lhRunSphTopCellsSpec` when it meets its published spec. -/
public theorem lhRunSphTop_cells_meets {w : ℕ} {p : Program} {fn : ℕ}
    (h : Meets w p fn ((lhRunSphereCellsSpec w).withCost fun x _ => lhRunSphCellsCost x)) :
    Meets w p fn ((lhRunSphTopCellsSpec w).withCost
      fun y _ => lhRunSphCellsCost (lhRunSphTopCellsIn y)) := by
  refine lhRunSphTop_meets_wrapA lhRunSphTopCellsIn
    (fun y => [y.hp + 108, y.hp + 108 + 11, y.hp + 108 + 22, y.po.pSides,
      lhRunSphTopPLift y.idx y.st y.hp2, lhRunSphMain_capN y.idx y.st,
      lhRunSphMain_capP y.idx y.st, lhRunSphMain_capV y.idx y.st, lhRunSphMain_capE y.idx y.st,
      y.idx.S.graph.m, y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n,
      y.hp + 145])
    (LhRunSphBackOk w)
    (fun y => lhRunSphTopCellsRest y.idx y.st y.pCr y.pRc0 y.pRc1 y.pRf) h ?_ ?_
  · intro y args
    dsimp only [lhRunSphTopCellsSpec, lhRunSphereCellsSpec]
    rw [lhRunSphTopCellsIn_space, lhRunSphTopCellsIn_capN, lhRunSphTopCellsIn_capP,
      lhRunSphTopCellsIn_capV, lhRunSphTopCellsIn_capE, lhRunSphTop_cellsFrame_eq]
    refine Assn.pure_mul_le.2 fun hφ => Assn.le_pure_mul hφ ?_
    obtain ⟨-, hok⟩ := hφ
    have hhp := hok.hhp
    have hfit := hok.hfit
    have hV := hok.needs.cells y.po y.hp2
      (y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n)
      (lhRunSphTopLvlSpace y.idx y.st + y.rem) (y.hp + 108) (y.hp + 108 + 11) (y.hp + 108 + 22)
      (y.hp + 145) hok.hpo hok.hw hok.hLift hok.hLifted (by wr_omega) (by wr_omega) (by wr_omega)
      (by wr_omega) (by wr_omega)
    dsimp only [lhRunSphTopCellsIn, lhRunSphMain_cellsIn]
    sep_entail
  · intro y v hok
    have hcw := lhRunSphTop_curWords y (lhRunSphereFacts_of y.idx hok.hℓ hok.hpre hok.hst)
      (lhRunSphPasteFacts_of y.idx hok.hℓ hok.hpre hok.hst)
    dsimp only [lhRunSphTopCellsSpec, lhRunSphereCellsSpec]
    rw [lhRunSphTopCellsIn_space, lhRunSphTopCellsIn_capN, lhRunSphTopCellsIn_capP,
      lhRunSphTopCellsIn_capV, lhRunSphTopCellsIn_capE, lhRunSphTop_cellsFrame_eq]
    generalize lhRunSphCellsRecs (lhRunSphTopCellsIn y) = O at hcw ⊢
    dsimp only [lhRunSphTopCellsIn, lhRunSphMain_cellsIn]
    rw [hcw]
    sep_entail

end MinorDecomp
