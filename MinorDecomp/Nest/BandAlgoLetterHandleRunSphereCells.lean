/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereCellsFinish
import WordRAM.Sep.Tactic

/-!
# Stage (d), Part 3b: The Cell Collector of the Sphere (`lhRunSphereCells`)

`lhRunSphereCells` collects the kept cells of the eight pieces of the sphere. It lays out the
tables with `lhRunSphCellsInit`, adds the cells of piece `i` with `lhRunSphereCellsOne` for
`i = 0, …, 7`, and ends with `lhRunSphCellsFinish`. Piece `i` takes its cells from the annulus `A`
when `i` is even, from the rectangle `R1` when `i % 4 = 1`, and from the rectangle `R0` otherwise.

`lhRunSphereCells_meets` proves the published spec `lhRunSphereCellsSpec` with the cost
`lhRunSphCellsCost` (`BandAlgoLetterHandleRunSphereSpecs.lean`,
`BandAlgoLetterHandleRunSphereCellsMath.lean`) from the specs of the three callees.

The loop keeps two groups of cells together. `lhRunSphCellsSrcs` is the three source tables with
their descriptors, which every turn reads. `lhRunSphCellsSrcs_split` takes out the source of piece
`i`. The side lists and the lifted maps of the pieces are split the same way by
`lhRunSphCellsArrs_split`. The facts that the call for piece `i` needs are in
`lhRunSphCells_oneValid`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. The sources of the pieces -/

/-- The descriptor pointer of piece `i`: the order of the sources is `[A, R1, A, R0]`, twice. -/
def lhRunSphPtrAt (pSrcA pSrcR0 pSrcR1 i : ℕ) : ℕ :=
  if i % 2 = 0 then pSrcA else if i % 4 = 1 then pSrcR1 else pSrcR0

/-- One source: its descriptor and its tables. -/
def lhRunSphCellsSrcOne (pSrc : ℕ) (s : LhRunSphSrcCells) (pt : LhRunSphSrcPtrs) : Assn :=
  Assn.list pSrc (pt.words s.cells.length) * lhRunSphSrcAssn s pt

/-- The three sources with their descriptors. -/
def lhRunSphCellsSrcs (x : LhRunSphCellsInput) (pSrcA pSrcR0 pSrcR1 : ℕ) : Assn :=
  lhRunSphCellsSrcOne pSrcA x.srcA x.ptA * lhRunSphCellsSrcOne pSrcR0 x.srcR0 x.ptR0 *
    lhRunSphCellsSrcOne pSrcR1 x.srcR1 x.ptR1

/-- The two sources that piece `i` does not read. -/
def lhRunSphCellsSrcRest (x : LhRunSphCellsInput) (pSrcA pSrcR0 pSrcR1 i : ℕ) : Assn :=
  if i % 2 = 0 then
    lhRunSphCellsSrcOne pSrcR0 x.srcR0 x.ptR0 * lhRunSphCellsSrcOne pSrcR1 x.srcR1 x.ptR1
  else if i % 4 = 1 then
    lhRunSphCellsSrcOne pSrcA x.srcA x.ptA * lhRunSphCellsSrcOne pSrcR0 x.srcR0 x.ptR0
  else
    lhRunSphCellsSrcOne pSrcA x.srcA x.ptA * lhRunSphCellsSrcOne pSrcR1 x.srcR1 x.ptR1

/-- The source of piece `i`, taken out of the three sources. -/
theorem lhRunSphCellsSrcs_split (x : LhRunSphCellsInput) (pSrcA pSrcR0 pSrcR1 i : ℕ) :
    lhRunSphCellsSrcs x pSrcA pSrcR0 pSrcR1 =
      Assn.list (lhRunSphPtrAt pSrcA pSrcR0 pSrcR1 i)
          ((lhRunSphPtAt x i).words (lhRunSphSrcAt x i).cells.length) *
        lhRunSphSrcAssn (lhRunSphSrcAt x i) (lhRunSphPtAt x i) *
        lhRunSphCellsSrcRest x pSrcA pSrcR0 pSrcR1 i := by
  unfold lhRunSphCellsSrcs lhRunSphCellsSrcRest lhRunSphPtrAt lhRunSphPtAt lhRunSphSrcAt
  split_ifs <;> (unfold lhRunSphCellsSrcOne; ac_rfl)

/-- The descriptor pointers at `hp` give the pointer of piece `i`. -/
theorem lhRunSphPtrAt_eq (pSrcA pSrcR0 pSrcR1 i : ℕ) (hi : i < 8)
    (h : i < [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0].length) :
    [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0][i]'h =
      lhRunSphPtrAt pSrcA pSrcR0 pSrcR1 i := by
  unfold lhRunSphPtrAt
  interval_cases i <;> rfl

/-! ## 2. The side lists and the lifted maps of the pieces -/

/-- The side lists and the lifted maps of the pieces other than piece `i`. -/
def lhRunSphCellsArrRest (x : LhRunSphCellsInput) (i : ℕ) : Assn :=
  lhRunListArrAssn (x.sidePtrs.take i) (x.sides.take i) *
    lhRunListArrAssn (x.sidePtrs.drop (i + 1)) (x.sides.drop (i + 1)) *
    lhRunListArrAssn (x.mpPtrs.take i) (x.mps.take i) *
    lhRunListArrAssn (x.mpPtrs.drop (i + 1)) (x.mps.drop (i + 1))

/-- The side list and the lifted map of piece `i`, taken out of all of them. -/
theorem lhRunSphCellsArrs_split (x : LhRunSphCellsInput) (i : ℕ) (hi : i < 8)
    (hSP : x.sidePtrs.length = 8) (hMP : x.mpPtrs.length = 8) (hS : x.sides.length = 8)
    (hM : x.mps.length = 8) :
    lhRunListArrAssn x.sidePtrs x.sides * lhRunListArrAssn x.mpPtrs x.mps =
      Assn.list (x.sidePtrs.getD i 0) (x.sides.getD i []) *
        Assn.list (x.mpPtrs.getD i 0) (x.mps.getD i []) * lhRunSphCellsArrRest x i := by
  rw [lhRunListArrAssn_split x.sidePtrs x.sides i (by wr_omega) (by wr_omega),
    lhRunListArrAssn_split x.mpPtrs x.mps i (by wr_omega) (by wr_omega),
    ← List.getD_eq_getElem x.sides [] (by wr_omega), ← List.getD_eq_getElem x.mps [] (by wr_omega)]
  unfold lhRunSphCellsArrRest
  ac_rfl

/-! ## 3. Sums over the pieces -/

/-- A measure summed over the eight pieces. -/
theorem lhRunSph_sum8 (x : LhRunSphCellsInput) (g : LhRunSphSrcCells → ℕ) :
    ((List.range 8).map fun j => g (lhRunSphSrcAt x j)).sum =
      4 * g x.srcA + 2 * g x.srcR0 + 2 * g x.srcR1 := by
  have heq : (fun j => g (lhRunSphSrcAt x j)) =
      fun j => if j % 2 = 0 then g x.srcA else if j % 4 = 1 then g x.srcR1 else g x.srcR0 := by
    funext j; unfold lhRunSphSrcAt; split_ifs <;> rfl
  rw [heq]
  exact lhRunSph_sum_range8_srcAt _ _ _

/-- The pieces before piece `i`, with piece `i`, measure at most all eight pieces. -/
theorem lhRunSph_sum_succ_le (x : LhRunSphCellsInput) (g : LhRunSphSrcCells → ℕ) (i : ℕ)
    (hi : i < 8) :
    ((List.range i).map fun j => g (lhRunSphSrcAt x j)).sum + g (lhRunSphSrcAt x i) ≤
      4 * g x.srcA + 2 * g x.srcR0 + 2 * g x.srcR1 := by
  rw [← lhRunSph_sum8 x g]
  have h := lhRunSph_sum_range_mono (f := fun j => g (lhRunSphSrcAt x j)) (show i + 1 ≤ 8 by wr_omega)
  rw [List.range_succ] at h
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at h
  exact h

/-- The cost of the pieces from `i` on is the cost of piece `i` and the cost of the pieces from
`i + 1` on. -/
theorem lhRunSph_cost_step (x : LhRunSphCellsInput) (i : ℕ) (hi : i < 8) :
    ((List.range (8 - i)).map fun j => lhRunSphCellsOneCost (lhRunSphSrcAt x (i + j))).sum =
      lhRunSphCellsOneCost (lhRunSphSrcAt x i) +
        ((List.range (8 - (i + 1))).map fun j =>
          lhRunSphCellsOneCost (lhRunSphSrcAt x (i + 1 + j))).sum := by
  rw [show 8 - i = 8 - (i + 1) + 1 by wr_omega, List.range_succ_eq_map, List.map_cons,
    List.sum_cons, List.map_map]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  rw [show i + (j + 1) = i + 1 + j by wr_omega]

/-! ## 4. The facts of the calls -/

/-- The facts that the call for piece `i` needs. -/
theorem lhRunSphCells_oneValid {w : ℕ} {x : LhRunSphCellsInput}
    {pSrcA pSrcR0 pSrcR1 pSides pLifted hp pOut : ℕ}
    (hV : LhRunSphCellsValid w x pSrcA pSrcR0 pSrcR1 pSides pLifted hp pOut) (i : ℕ)
    (hi : i < 8) :
    LhRunSphCellsOneValid w
      ⟨lhRunSphSrcAt x i, lhRunSphPtAt x i, x.sides.getD i [], x.mps.getD i [],
        lhRunSphCellsRecsPref x i, lhRunSphCapN x, lhRunSphCapP x, lhRunSphCapV x, lhRunSphCapE x,
        lhRunSphCellsQPtrs hp (lhRunSphCapN x) (lhRunSphCapP x) (lhRunSphCapV x) (lhRunSphCapE x)⟩
      (lhRunSphPtrAt pSrcA pSrcR0 pSrcR1 i) (x.sidePtrs.getD i 0) (x.mpPtrs.getD i 0)
      (hp + 8) (hp + 12) := by
  obtain ⟨hSP8, hMP8, hS8, hM8, hfA, hfB, hchB, hFitsA, hFitsR0, hFitsR1, hpSrcA, hpSrcR0,
    hpSrcR1, hpSides, hpLifted, hSideFit, hMpFit, hhpFit, hpOut, hw10⟩ := hV
  have hN := lhRunSph_sum_succ_le x (fun s => s.cells.length) i hi
  have hP := lhRunSph_sum_succ_le x (fun s => (s.cells.map Cell.ports).flatten.length) i hi
  have hVs := lhRunSph_sum_succ_le x (fun s => (s.cells.map Cell.verts).flatten.length) i hi
  have hEs := lhRunSph_sum_succ_le x (fun s => (s.cells.map Cell.edges).flatten.length) i hi
  have hON := lhRunSphCellsRecsPref_len_le x i
  have hOP := lhRunSphCellsRecsPref_flat_le x Cell.ports i
  have hOV := lhRunSphCellsRecsPref_flat_le x Cell.verts i
  have hOE := lhRunSphCellsRecsPref_flat_le x Cell.edges i
  unfold lhRunSphCellsSpace at hhpFit
  obtain ⟨hfAL, hfBL, hchL⟩ := hfA i hi
  refine ⟨lhRunSphCellsRecsPref_chords x i, hfAL, hfBL, hchL, hfB i hi, hchB i hi,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSideFit i hi, hMpFit i hi, by wr_omega, by wr_omega, hw10⟩
  · dsimp only; unfold lhRunSphCapN; wr_omega
  · dsimp only; unfold lhRunSphCapP; wr_omega
  · dsimp only; unfold lhRunSphCapV; wr_omega
  · dsimp only; unfold lhRunSphCapE; wr_omega
  · dsimp only; unfold lhRunSphPtAt lhRunSphSrcAt; split_ifs <;> assumption
  · dsimp only [LhRunSphQPtrs.Fits, lhRunSphCellsQPtrs]; wr_omega
  · unfold lhRunSphPtrAt; split_ifs <;> assumption

/-- The sizes of all kept cells are at most the capacities. -/
theorem lhRunSphCells_recs_le (x : LhRunSphCellsInput) :
    (lhRunSphCellsRecs x).length ≤ lhRunSphCapN x ∧
      (((lhRunSphCellsRecs x).map Prod.fst).map Cell.ports).flatten.length ≤ lhRunSphCapP x ∧
      (((lhRunSphCellsRecs x).map Prod.fst).map Cell.verts).flatten.length ≤ lhRunSphCapV x ∧
      (((lhRunSphCellsRecs x).map Prod.fst).map Cell.edges).flatten.length ≤ lhRunSphCapE x := by
  have hN := lhRunSph_sum8 x (fun s => s.cells.length)
  have hP := lhRunSph_sum8 x (fun s => (s.cells.map Cell.ports).flatten.length)
  have hVs := lhRunSph_sum8 x (fun s => (s.cells.map Cell.verts).flatten.length)
  have hEs := lhRunSph_sum8 x (fun s => (s.cells.map Cell.edges).flatten.length)
  have hON := lhRunSphCellsRecsPref_len_le x 8
  have hOP := lhRunSphCellsRecsPref_flat_le x Cell.ports 8
  have hOV := lhRunSphCellsRecsPref_flat_le x Cell.verts 8
  have hOE := lhRunSphCellsRecsPref_flat_le x Cell.edges 8
  simp only [List.map_map]
  unfold lhRunSphCellsRecs lhRunSphCapN lhRunSphCapP lhRunSphCapV lhRunSphCapE
  exact ⟨by wr_omega, by simpa [Function.comp_def] using hOP.trans hP.le,
    by simpa [Function.comp_def] using hOV.trans hVs.le,
    by simpa [Function.comp_def] using hOE.trans hEs.le⟩

/-- The free cells from `hp` on, cut into the parts that the procedure uses. -/
theorem lhRunSphCells_free_split (hp capN capP capV capE mG rem : ℕ) :
    Assn.free hp (lhRunSphCellsSpace capN capP capV capE mG + rem) =
      Assn.free hp 8 * Assn.free (hp + 8) 4 * Assn.free (hp + 12) 11 *
        lhRunSphOutAssn [] capN capP capV capE (lhRunSphCellsQPtrs hp capN capP capV capE) *
        Assn.free (lhRunSphCellsEdgePtr hp capN capP capV capE) mG *
        Assn.free (hp + lhRunSphCellsSpace capN capP capV capE mG) rem :=
  lhRunSph_free_split_cells hp capN capP capV capE mG rem

/-! ## 5. The proof -/

set_option maxHeartbeats 2000000 in
/-- Verification of `lhRunSphereCells` against its published spec and cost. -/
public theorem lhRunSphereCells_meets {w : ℕ} {p : Program} {fn initP cellsOneP finishP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphereCells initP cellsOneP finishP))
    (hI : Meets w p initP ((lhRunSphCellsInitSpec w).withCost fun _ _ => lhRunSphCellsInitCost))
    (hO : Meets w p cellsOneP ((lhRunSphereCellsOneSpec w).withCost fun x _ =>
      lhRunSphCellsOneCost x.src))
    (hF : Meets w p finishP ((lhRunSphCellsFinishSpec w).withCost fun x _ =>
      lhRunSphCellsFinCost x.O)) :
    Meets w p fn ((lhRunSphereCellsSpec w).withCost fun x _ => lhRunSphCellsCost x) := by
  sep_enter x with hV
  have hV' := hV
  obtain ⟨hSP8, hMP8, hS8, hM8, -, -, -, -, -, -, hpSrcA, hpSrcR0, hpSrcR1, hpSides, hpLifted,
    -, -, hhpFit, hpOut, hw10⟩ := hV'
  have hEP : lhRunSphCellsEdgePtr hp (lhRunSphCapN x) (lhRunSphCapP x) (lhRunSphCapV x)
      (lhRunSphCapE x) < 2 ^ w := by
    unfold lhRunSphCellsSpace at hhpFit; unfold lhRunSphCellsEdgePtr; wr_omega
  have hhp23 : hp + 23 < 2 ^ w := by unfold lhRunSphCellsSpace at hhpFit; wr_omega
  sep_apply lhRunSphCells_free_split hp (lhRunSphCapN x) (lhRunSphCapP x) (lhRunSphCapV x)
    (lhRunSphCapE x) x.mG x.rem
  have hSrcsEq : Assn.list pSrcA (x.ptA.words x.srcA.cells.length) *
      Assn.list pSrcR0 (x.ptR0.words x.srcR0.cells.length) *
      Assn.list pSrcR1 (x.ptR1.words x.srcR1.cells.length) * lhRunSphSrcAssn x.srcA x.ptA *
      lhRunSphSrcAssn x.srcR0 x.ptR0 * lhRunSphSrcAssn x.srcR1 x.ptR1 =
      lhRunSphCellsSrcs x pSrcA pSrcR0 pSrcR1 := by
    unfold lhRunSphCellsSrcs lhRunSphCellsSrcOne; ac_rfl
  sep_apply hSrcsEq
  sep_step from (pSrcA, pSrcR0, pSrcR1, lhRunSphCapN x, lhRunSphCapP x, lhRunSphCapV x,
    lhRunSphCapE x)
  sep_apply (show Assn.free (hp + 8) 4 =
      Assn.list (hp + 8) (lhRunSphCurWords (lhRunSphCellsRecsPref x 0)) from rfl)
  sep_apply (show lhRunSphOutAssn [] (lhRunSphCapN x) (lhRunSphCapP x) (lhRunSphCapV x)
      (lhRunSphCapE x) (lhRunSphCellsQPtrs hp (lhRunSphCapN x) (lhRunSphCapP x) (lhRunSphCapV x)
        (lhRunSphCapE x)) =
      lhRunSphOutAssn (lhRunSphCellsRecsPref x 0) (lhRunSphCapN x) (lhRunSphCapP x)
        (lhRunSphCapV x) (lhRunSphCapE x) (lhRunSphCellsQPtrs hp (lhRunSphCapN x) (lhRunSphCapP x)
          (lhRunSphCapV x) (lhRunSphCapE x)) from rfl)
  subst hqEdgeCell
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pSrcA, pSrcR0, pSrcR1, pSides, pLifted, lhRunSphCapN x, lhRunSphCapP x, lhRunSphCapV x,
      lhRunSphCapE x, x.mG, hp, pOut, lhRunSphCellsEdgePtr hp (lhRunSphCapN x) (lhRunSphCapP x)
        (lhRunSphCapV x) (lhRunSphCapE x), i, st.1, st.2.1, st.2.2.1, st.2.2.2, 0],
     i ≤ 8,
     ((List.range (8 - i)).map fun j => lhRunSphCellsOneCost (lhRunSphSrcAt x (i + j))).sum +
       60 * (8 - i) + lhRunSphCellsFinCost (lhRunSphCellsRecs x) + 60,
     [lhRunSphCellsSrcs x pSrcA pSrcR0 pSrcR1, Assn.list pSides x.sidePtrs,
      lhRunListArrAssn x.sidePtrs x.sides, Assn.list pLifted x.mpPtrs,
      lhRunListArrAssn x.mpPtrs x.mps,
      Assn.list (hp + 8) (lhRunSphCurWords (lhRunSphCellsRecsPref x i)),
      lhRunSphOutAssn (lhRunSphCellsRecsPref x i) (lhRunSphCapN x) (lhRunSphCapP x)
        (lhRunSphCapV x) (lhRunSphCapE x) (lhRunSphCellsQPtrs hp (lhRunSphCapN x) (lhRunSphCapP x)
          (lhRunSphCapV x) (lhRunSphCapE x)),
      Assn.free (lhRunSphCellsEdgePtr hp (lhRunSphCapN x) (lhRunSphCapP x) (lhRunSphCapV x)
        (lhRunSphCapE x)) x.mG,
      Assn.free (hp + lhRunSphCellsSpace (lhRunSphCapN x) (lhRunSphCapP x) (lhRunSphCapV x)
        (lhRunSphCapE x) x.mG) x.rem,
      Assn.free pOut 4, Assn.list hp [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0],
      Assn.list (hp + 12) (lhRunSphCellsQPtrs hp (lhRunSphCapN x) (lhRunSphCapP x)
        (lhRunSphCapV x) (lhRunSphCapE x)).words]⟩) with ⟨s0, ps0, pm0, d00⟩
  · have hi8 : i < 8 := by wr_omega
    sep_step
    sep_step
    sep_step
    rw [lhRunSphPtrAt_eq pSrcA pSrcR0 pSrcR1 i hi8] at hs
    rw [← List.getD_eq_getElem x.sidePtrs 0 (by wr_omega)] at hpSide
    rw [← List.getD_eq_getElem x.mpPtrs 0 (by wr_omega)] at hpMp
    subst hs hpSide hpMp
    sep_apply lhRunSphCellsSrcs_split x pSrcA pSrcR0 pSrcR1 i
    sep_apply lhRunSphCellsArrs_split x i hi8 hSP8 hMP8 hS8 hM8
    have hOV := lhRunSphCells_oneValid hV i hi8
    sep_step from (⟨lhRunSphSrcAt x i, lhRunSphPtAt x i, x.sides.getD i [], x.mps.getD i [],
        lhRunSphCellsRecsPref x i, lhRunSphCapN x, lhRunSphCapP x, lhRunSphCapV x,
        lhRunSphCapE x, lhRunSphCellsQPtrs hp (lhRunSphCapN x) (lhRunSphCapP x) (lhRunSphCapV x)
          (lhRunSphCapE x)⟩ : LhRunSphCellsOneInput)
    rw [lhRunSphCellsSrcs_split x pSrcA pSrcR0 pSrcR1 i,
      lhRunSphCellsArrs_split x i hi8 hSP8 hMP8 hS8 hM8]
    sep_entail
    rw [lhRunSph_cost_step x i hi8]
    push_cast
    wr_omega
  · have h8 : lhRunSphCellsRecsPref x 8 = lhRunSphCellsRecs x := rfl
    have hEP' : lhRunSphCellsEdgePtr hp (lhRunSphCapN x) (lhRunSphCapP x) (lhRunSphCapV x)
        (lhRunSphCapE x) = (lhRunSphCellsQPtrs hp (lhRunSphCapN x) (lhRunSphCapP x)
          (lhRunSphCapV x) (lhRunSphCapE x)).qEO + lhRunSphCapN x + 1 := by
      simp only [lhRunSphCellsEdgePtr, lhRunSphCellsQPtrs]; wr_omega
    rw [h8, hEP']
    obtain ⟨hN, hP, hVs, hE⟩ := lhRunSphCells_recs_le x
    have hch : ∀ r ∈ lhRunSphCellsRecs x, r.2.2.2.length = 10 := lhRunSphCellsRecsPref_chords x 8
    sep_step from (⟨lhRunSphCellsRecs x, lhRunSphCapN x, lhRunSphCapP x, lhRunSphCapV x,
      lhRunSphCapE x, x.mG, [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0]⟩ :
        LhRunSphCellsFinInput)
    sep_apply hSrcsEq.symm
    sep_step
  · have hc := lhRunSph_src_cost_sum x 0 (by wr_omega)
    obtain ⟨hN, -, -, hE⟩ := lhRunSphCells_recs_le x
    simp only [Nat.sub_zero, Nat.zero_add] at hc ⊢
    dsimp only [lhRunSphCellsFinCost, lcEdgeCellTabCost, lhRunSphCellsInitCost, lhRunSphCellsCost]
    wr_omega

end MinorDecomp
