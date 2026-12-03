/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsRing
public import MinorDecomp.Nest.BandAlgoGlueHandle2Prims
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Glue procedures of the band programs: handle cycle-8 skeleton corners

Pure specification and corner-index procedures for the 8-gon prism skeleton `letterHandleSkelDet`
(`letterRing8SkelDet` in `BandAlgoLetterHandleDet.lean`):

1. `HandleRing8Input`, `lhRing8Idx24`, `lhRing8Corners`, and `lhRing8Edges`: the input, boundary
   indices, corners, and edges of `letterHandleSkelDet`.
2. `lhFindMinMax` / `lhFindMinMax_meets`: looks up two endpoints in a boundary via `cropFindIdx`,
   computes their min or max via `lcMinMax`, stores `[i1, i2, b]` into a 3-word slice, and returns
   `bank[b]`.
3. `lhRing8CornersProc` / `lhRing8CornersProc_meets`: calls `lhFindMinMax` 8 times to write
   `lhRing8Idx24 x` (24 words) and `lhRing8Corners x` (16 words) in
   `O(|Xb 0| + |Xb 1| + |Yb 0| + |Yb 1| + 1)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

/-! ## 1. Pure definitions matching `letterHandleSkelDet` -/

public section

/-- Input of the handle 8-gon prism skeleton list builders (`letterHandleSkelDet`). -/
structure HandleRing8Input where
  rc : Fin 2 → LetterCrossRectDet
  Xb : Fin 2 → List ℕ
  Yb : Fin 2 → List ℕ
  inG1 : List ℕ
  inG2 : List ℕ
  inG3 : List ℕ
  inG4 : List ℕ
  W1 : LetterCrossChordDet
  W2 : LetterCrossChordDet
  W3 : LetterCrossChordDet
  W4 : LetterCrossChordDet
  S1 : Fin 2 → LetterCrossChordDet
  S2 : Fin 2 → LetterCrossChordDet
  capFlat : ℕ

/-- The 24 boundary indices `[pwB0, pcB0, b0p, pwA1, pcA1, b1p, ..., qwB0, qcB0, b7p]`
(8 triples `[i1_k, i2_k, b_k]` for `k = 0 .. 7`) of `letterHandleSkelDet`. -/
@[expose] def lhRing8Idx24 (x : HandleRing8Input) : List ℕ :=
  let pwA0 := (x.Xb 0).idxOf (lhStart x.W4); let pwA1 := (x.Xb 1).idxOf (lhStart x.W1)
  let pwB0 := (x.Xb 0).idxOf (lhEnd x.W1);   let pwB1 := (x.Xb 1).idxOf (lhEnd x.W2)
  let qwA0 := (x.Yb 0).idxOf (lhEnd x.W3);   let qwA1 := (x.Yb 1).idxOf (lhEnd x.W4)
  let qwB0 := (x.Yb 0).idxOf (lhStart x.W2); let qwB1 := (x.Yb 1).idxOf (lhStart x.W3)
  let pcA0 := (x.Xb 0).idxOf (lhStart (x.S1 0)); let pcA1 := (x.Xb 1).idxOf (lhStart (x.S1 1))
  let qcA0 := (x.Yb 0).idxOf (lhEnd (x.S1 0));   let qcA1 := (x.Yb 1).idxOf (lhEnd (x.S1 1))
  let pcB0 := (x.Xb 0).idxOf (lhEnd (x.S2 0));   let pcB1 := (x.Xb 1).idxOf (lhEnd (x.S2 1))
  let qcB0 := (x.Yb 0).idxOf (lhStart (x.S2 0)); let qcB1 := (x.Yb 1).idxOf (lhStart (x.S2 1))
  [pwB0, pcB0, max pwB0 pcB0,
   pwA1, pcA1, min pwA1 pcA1,
   qwA1, qcA1, max qwA1 qcA1,
   pwA0, pcA0, min pwA0 pcA0,
   qwA0, qcA0, max qwA0 qcA0,
   qwB1, qcB1, min qwB1 qcB1,
   pwB1, pcB1, max pwB1 pcB1,
   qwB0, qcB0, min qwB0 qcB0]

/-- The 16 corner vertices `[a0..a7, b0..b7]` of `letterHandleSkelDet`. -/
@[expose] def lhRing8Corners (x : HandleRing8Input) : List ℕ :=
  let pwA0 := (x.Xb 0).idxOf (lhStart x.W4); let pwA1 := (x.Xb 1).idxOf (lhStart x.W1)
  let pwB0 := (x.Xb 0).idxOf (lhEnd x.W1);   let pwB1 := (x.Xb 1).idxOf (lhEnd x.W2)
  let qwA0 := (x.Yb 0).idxOf (lhEnd x.W3);   let qwA1 := (x.Yb 1).idxOf (lhEnd x.W4)
  let qwB0 := (x.Yb 0).idxOf (lhStart x.W2); let qwB1 := (x.Yb 1).idxOf (lhStart x.W3)
  let pcA0 := (x.Xb 0).idxOf (lhStart (x.S1 0)); let pcA1 := (x.Xb 1).idxOf (lhStart (x.S1 1))
  let qcA0 := (x.Yb 0).idxOf (lhEnd (x.S1 0));   let qcA1 := (x.Yb 1).idxOf (lhEnd (x.S1 1))
  let pcB0 := (x.Xb 0).idxOf (lhEnd (x.S2 0));   let pcB1 := (x.Xb 1).idxOf (lhEnd (x.S2 1))
  let qcB0 := (x.Yb 0).idxOf (lhStart (x.S2 0)); let qcB1 := (x.Yb 1).idxOf (lhStart (x.S2 1))
  [(x.rc 0).xR, (x.rc 1).x1, (x.rc 1).y1, (x.rc 0).x1,
   (x.rc 0).y1, (x.rc 1).yR, (x.rc 1).xR, (x.rc 0).yR,
   (x.Xb 0).getD (max pwB0 pcB0) 0, (x.Xb 1).getD (min pwA1 pcA1) 0,
   (x.Yb 1).getD (max qwA1 qcA1) 0, (x.Xb 0).getD (min pwA0 pcA0) 0,
   (x.Yb 0).getD (max qwA0 qcA0) 0, (x.Yb 1).getD (min qwB1 qcB1) 0,
   (x.Xb 1).getD (max pwB1 pcB1) 0, (x.Yb 0).getD (min qwB0 qcB0) 0]

/-- The 8 inner edge lists `[inI0..inI7]` of `letterHandleSkelDet`. -/
@[expose] def lhRing8InnerEdgeList (x : HandleRing8Input) : List (List ℕ) :=
  [x.inG1, (x.rc 1).inL.reverse, x.inG4, (x.rc 0).inL.reverse,
   x.inG3, (x.rc 1).inR.reverse, x.inG2, (x.rc 0).inR.reverse]

/-- The first 4 outer edge lists `[inO0..inO3]` of `letterHandleSkelDet`. -/
@[expose] def lhRing8Outer03List (x : HandleRing8Input) : List (List ℕ) :=
  let pwA0 := (x.Xb 0).idxOf (lhStart x.W4); let pwA1 := (x.Xb 1).idxOf (lhStart x.W1)
  let pwB0 := (x.Xb 0).idxOf (lhEnd x.W1);   let qwA1 := (x.Yb 1).idxOf (lhEnd x.W4)
  let pcA0 := (x.Xb 0).idxOf (lhStart (x.S1 0)); let pcA1 := (x.Xb 1).idxOf (lhStart (x.S1 1))
  let qcA0 := (x.Yb 0).idxOf (lhEnd (x.S1 0));   let qcA1 := (x.Yb 1).idxOf (lhEnd (x.S1 1))
  let pcB0 := (x.Xb 0).idxOf (lhEnd (x.S2 0));   let qwA0 := (x.Yb 0).idxOf (lhEnd x.W3)
  let b0p := max pwB0 pcB0; let b1p := min pwA1 pcA1; let b2p := max qwA1 qcA1
  let b3p := min pwA0 pcA0; let b4p := max qwA0 qcA0
  let outerB (P Q mid : List ℕ) (t bp e bq : ℕ) : List ℕ :=
    lcSlice P (bp + 1) (t + 1) ++ mid ++ lcSlice Q e bq
  let outerF (P Q mid : List ℕ) (t bp e bq : ℕ) : List ℕ := (outerB P Q mid t bp e bq).reverse
  [outerF (x.Xb 1) (x.Xb 0) (lhMid x.W1) pwA1 b1p pwB0 b0p,
   outerB (x.Xb 1) (x.Yb 1) (lhMid (x.S1 1)) pcA1 b1p qcA1 b2p,
   outerF (x.Xb 0) (x.Yb 1) (lhMid x.W4) pwA0 b3p qwA1 b2p,
   outerB (x.Xb 0) (x.Yb 0) (lhMid (x.S1 0)) pcA0 b3p qcA0 b4p]

/-- The last 4 outer edge lists `[inO4..inO7]` of `letterHandleSkelDet`. -/
@[expose] def lhRing8Outer47List (x : HandleRing8Input) : List (List ℕ) :=
  let pwB0 := (x.Xb 0).idxOf (lhEnd x.W1);   let pwB1 := (x.Xb 1).idxOf (lhEnd x.W2)
  let qwA0 := (x.Yb 0).idxOf (lhEnd x.W3);   let qwB0 := (x.Yb 0).idxOf (lhStart x.W2)
  let qwB1 := (x.Yb 1).idxOf (lhStart x.W3)
  let qcA0 := (x.Yb 0).idxOf (lhEnd (x.S1 0));   let pcB0 := (x.Xb 0).idxOf (lhEnd (x.S2 0))
  let pcB1 := (x.Xb 1).idxOf (lhEnd (x.S2 1));   let qcB0 := (x.Yb 0).idxOf (lhStart (x.S2 0))
  let qcB1 := (x.Yb 1).idxOf (lhStart (x.S2 1))
  let b0p := max pwB0 pcB0; let b4p := max qwA0 qcA0; let b5p := min qwB1 qcB1
  let b6p := max pwB1 pcB1; let b7p := min qwB0 qcB0
  let outerB (P Q mid : List ℕ) (t bp e bq : ℕ) : List ℕ :=
    lcSlice P (bp + 1) (t + 1) ++ mid ++ lcSlice Q e bq
  let outerF (P Q mid : List ℕ) (t bp e bq : ℕ) : List ℕ := (outerB P Q mid t bp e bq).reverse
  [outerF (x.Yb 1) (x.Yb 0) (lhMid x.W3) qwB1 b5p qwA0 b4p,
   outerB (x.Yb 1) (x.Xb 1) (lhMid (x.S2 1)) qcB1 b5p pcB1 b6p,
   outerF (x.Yb 0) (x.Xb 1) (lhMid x.W2) qwB0 b7p pwB1 b6p,
   outerB (x.Yb 0) (x.Xb 0) (lhMid (x.S2 0)) qcB0 b7p pcB0 b0p]

/-- The 8 radial edge lists `[inR0..inR7]` of `letterHandleSkelDet`. -/
@[expose] def lhRing8RadialEdgeList (x : HandleRing8Input) : List (List ℕ) :=
  let pwA0 := (x.Xb 0).idxOf (lhStart x.W4); let pwA1 := (x.Xb 1).idxOf (lhStart x.W1)
  let pwB0 := (x.Xb 0).idxOf (lhEnd x.W1);   let pwB1 := (x.Xb 1).idxOf (lhEnd x.W2)
  let qwA0 := (x.Yb 0).idxOf (lhEnd x.W3);   let qwA1 := (x.Yb 1).idxOf (lhEnd x.W4)
  let qwB0 := (x.Yb 0).idxOf (lhStart x.W2); let qwB1 := (x.Yb 1).idxOf (lhStart x.W3)
  let pcA0 := (x.Xb 0).idxOf (lhStart (x.S1 0)); let pcA1 := (x.Xb 1).idxOf (lhStart (x.S1 1))
  let qcA0 := (x.Yb 0).idxOf (lhEnd (x.S1 0));   let qcA1 := (x.Yb 1).idxOf (lhEnd (x.S1 1))
  let pcB0 := (x.Xb 0).idxOf (lhEnd (x.S2 0));   let pcB1 := (x.Xb 1).idxOf (lhEnd (x.S2 1))
  let qcB0 := (x.Yb 0).idxOf (lhStart (x.S2 0)); let qcB1 := (x.Yb 1).idxOf (lhStart (x.S2 1))
  let b0p := max pwB0 pcB0; let b1p := min pwA1 pcA1; let b2p := max qwA1 qcA1
  let b3p := min pwA0 pcA0; let b4p := max qwA0 qcA0; let b5p := min qwB1 qcB1
  let b6p := max pwB1 pcB1; let b7p := min qwB0 qcB0
  [(lcSlice (x.Xb 0) (b0p + 1) ((x.Xb 0).length - 1)).reverse, lcSlice (x.Xb 1) 1 b1p,
   (lcSlice (x.Yb 1) (b2p + 1) ((x.Yb 1).length - 1)).reverse, lcSlice (x.Xb 0) 1 b3p,
   (lcSlice (x.Yb 0) (b4p + 1) ((x.Yb 0).length - 1)).reverse, lcSlice (x.Yb 1) 1 b5p,
   (lcSlice (x.Xb 1) (b6p + 1) ((x.Xb 1).length - 1)).reverse, lcSlice (x.Yb 0) 1 b7p]

/-- All 24 edge interior lists `[inI0..inI7, inO0..inO7, inR0..inR7]` of `letterHandleSkelDet`. -/
@[expose] def lhRing8Edges (x : HandleRing8Input) : List (List ℕ) :=
  lhRing8InnerEdgeList x ++ lhRing8Outer03List x ++ lhRing8Outer47List x ++ lhRing8RadialEdgeList x

theorem lhOuterF_eq_optRev (P Q nds : List ℕ) (phiLen t bp e bq : ℕ) :
    (lcSlice P (bp + 1) (t + 1) ++ (nds.drop 1).take (phiLen - 1) ++ lcSlice Q e bq).reverse =
      lcOptRevSlice Q e bq 1 ++ lcOptRevSlice nds 1 phiLen 1 ++
        lcOptRevSlice P (bp + 1) (t + 1) 1 := by
  simp [lcOptRevSlice, lcSlice, List.reverse_append, List.append_assoc]

theorem lhOuterB_eq_optRev (P Q nds : List ℕ) (phiLen t bp e bq : ℕ) :
    lcSlice P (bp + 1) (t + 1) ++ (nds.drop 1).take (phiLen - 1) ++ lcSlice Q e bq =
      lcOptRevSlice P (bp + 1) (t + 1) 0 ++ lcOptRevSlice nds 1 phiLen 0 ++
        lcOptRevSlice Q e bq 0 := by
  simp [lcOptRevSlice, lcSlice]

/-- All 16 chord endpoints of `x` lie in their respective boundaries `Xb φ`, `Yb φ`. -/
@[expose] def HandleRing8Input.EndsInBanks (x : HandleRing8Input) : Prop :=
  lhEnd x.W1 ∈ x.Xb 0 ∧ lhEnd (x.S2 0) ∈ x.Xb 0 ∧
  lhStart x.W1 ∈ x.Xb 1 ∧ lhStart (x.S1 1) ∈ x.Xb 1 ∧
  lhEnd x.W4 ∈ x.Yb 1 ∧ lhEnd (x.S1 1) ∈ x.Yb 1 ∧
  lhStart x.W4 ∈ x.Xb 0 ∧ lhStart (x.S1 0) ∈ x.Xb 0 ∧
  lhEnd x.W3 ∈ x.Yb 0 ∧ lhEnd (x.S1 0) ∈ x.Yb 0 ∧
  lhStart x.W3 ∈ x.Yb 1 ∧ lhStart (x.S2 1) ∈ x.Yb 1 ∧
  lhEnd x.W2 ∈ x.Xb 1 ∧ lhEnd (x.S2 1) ∈ x.Xb 1 ∧
  lhStart x.W2 ∈ x.Yb 0 ∧ lhStart (x.S2 0) ∈ x.Yb 0

end

/-! ## 2. `lhFindMinMax`: lookup two endpoints and compute min/max corner -/

@[expose] public section

/-- Find `i1 = bank.idxOf v1`, `i2 = bank.idxOf v2`, compute `b = max/min i1 i2`, write
`[i1, i2, b]` to `pOut3`, and return `bank[b]`. -/
wram_def lhFindMinMax (findIdxP minMaxP : ℕ) (pBank, lenBank, v1, v2, isMax, pOut3) {
  i1 := findIdxP(pBank, lenBank, v1)
  i2 := findIdxP(pBank, lenBank, v2)
  b := minMaxP(i1, i2, isMax)
  mem[pOut3 + 0] := i1
  mem[pOut3 + 1] := i2
  mem[pOut3 + 2] := b
  val := mem[pBank + b]
  return val
}

/-- Input of `lhFindMinMax`. -/
structure FindMinMaxInput where
  bank : List ℕ
  v1 : ℕ
  v2 : ℕ
  isMax : ℕ

/-- Specification of `lhFindMinMax`. -/
def lhFindMinMaxSpec (w : ℕ) : Spec FindMinMaxInput where
  pre := fun x args =>
    ⨆ (pBank : ℕ) (pOut3 : ℕ),
      ⌜args = [pBank, x.bank.length, x.v1, x.v2, x.isMax, pOut3] ∧
        x.v1 ∈ x.bank ∧ x.v2 ∈ x.bank ∧
        x.v1 < 2 ^ w ∧ x.v2 < 2 ^ w ∧ x.isMax < 2 ^ w ∧
        pBank + x.bank.length < 2 ^ w ∧ pOut3 + 3 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list pBank x.bank * Assn.free pOut3 3
  post := fun x args ret =>
    let i1 := x.bank.idxOf x.v1
    let i2 := x.bank.idxOf x.v2
    let b := if x.isMax = 0 then min i1 i2 else max i1 i2
    ⨆ (pBank : ℕ) (pOut3 : ℕ),
      ⌜args = [pBank, x.bank.length, x.v1, x.v2, x.isMax, pOut3] ∧
        ret = x.bank.getD b 0⌝ *
      Assn.list pBank x.bank * Assn.list pOut3 [i1, i2, b]

/-- Cost of `lhFindMinMax`: `O(|bank| + 1)`. -/
def lhFindMinMaxCost (len : ℕ) : ℕ := 2 * cropFindIdxCost len + 120

end

set_option maxHeartbeats 2000000 in
public theorem lhFindMinMax_meets {w : ℕ} {p : Program} {fn findIdxP minMaxP : ℕ}
    (hp : p.procs[fn]? = some (lhFindMinMax findIdxP minMaxP))
    (hfind : Meets w p findIdxP ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length))
    (hmm : Meets w p minMaxP ((lcMinMaxSpec w).withCost fun _ _ => 30)) :
    Meets w p fn ((lhFindMinMaxSpec w).withCost fun x _ => lhFindMinMaxCost x.bank.length) := by
  sep_enter x with hv1 hv2 hv1w hv2w himW hpB hpO hw
  rcases x with ⟨bank, v1, v2, isMax⟩
  dsimp only [lhFindMinMaxCost] at *
  wr_set j1 := bank.idxOf v1 with hj1
  wr_set j2 := bank.idxOf v2 with hj2
  have hj1Lt : j1 < bank.length := List.idxOf_lt_length_of_mem hv1
  have hj2Lt : j2 < bank.length := List.idxOf_lt_length_of_mem hv2
  wr_set bb := if isMax = 0 then min j1 j2 else max j1 j2 with hbb
  have hbbLt : bb < bank.length := by
    simp only [bb]; split_ifs <;> wr_omega
  sep_step from (bank, v1)
  sep_step from (bank, v2)
  sep_step from (j1, j2, isMax)
  have hb' : b = bb := hb
  subst hb'
  sep_apply (show Assn.free pOut3 3 = Assn.list pOut3 [0, 0, 0] from rfl)
  sep_step; sep_step; sep_step
  have h3 : ((([0, 0, 0].set 0 j1).set 1 j2).set 2 bb) = [j1, j2, bb] := rfl
  rw [h3]
  sep_step
  rw [← List.getD_eq_getElem bank 0 hbbLt]
  sep_run

/-! ## 3. `lhRing8CornersProc`: all 24 boundary indices and 16 corners of `letterHandleSkelDet` -/

@[expose] public section

/-- Compute `lhRing8Idx24 x` (24 words at `pIdx24`) and `lhRing8Corners x` (16 words at `pCorners`)
using 8 calls to `lhFindMinMax`. Reads the 8 chord node arrays from `pNdsPtrs` (8 pointers) and
their lengths from `pNdsLens` (8 lengths) in order `[W1, W2, W3, W4, S1 0, S1 1, S2 0, S2 1]`,
and the 8 inner corners `[a0..a7]` from `pA8`. -/
wram_def lhRing8CornersProc (findMM : ℕ)
    (pA8, pXb0, nXb0, pXb1, nXb1, pYb0, nYb0, pYb1, nYb1,
     pNdsPtrs, pNdsLens, pIdx24, pCorners) {
  a0 := mem[pA8 + 0]; mem[pCorners + 0] := a0
  a1 := mem[pA8 + 1]; mem[pCorners + 1] := a1
  a2 := mem[pA8 + 2]; mem[pCorners + 2] := a2
  a3 := mem[pA8 + 3]; mem[pCorners + 3] := a3
  a4 := mem[pA8 + 4]; mem[pCorners + 4] := a4
  a5 := mem[pA8 + 5]; mem[pCorners + 5] := a5
  a6 := mem[pA8 + 6]; mem[pCorners + 6] := a6
  a7 := mem[pA8 + 7]; mem[pCorners + 7] := a7
  pW1 := mem[pNdsPtrs + 0]; lW1 := mem[pNdsLens + 0]
  pW2 := mem[pNdsPtrs + 1]; lW2 := mem[pNdsLens + 1]
  pW3 := mem[pNdsPtrs + 2]; lW3 := mem[pNdsLens + 2]
  pW4 := mem[pNdsPtrs + 3]; lW4 := mem[pNdsLens + 3]
  pS10 := mem[pNdsPtrs + 4]; lS10 := mem[pNdsLens + 4]
  pS11 := mem[pNdsPtrs + 5]; lS11 := mem[pNdsLens + 5]
  pS20 := mem[pNdsPtrs + 6]; lS20 := mem[pNdsLens + 6]
  pS21 := mem[pNdsPtrs + 7]; lS21 := mem[pNdsLens + 7]
  -- k = 0: Xb0, (lhEnd W1, lhEnd (S2 0)), max
  v1 := mem[pW1 + (lW1 - 1)]; v2 := mem[pS20 + (lS20 - 1)]
  c := findMM(pXb0, nXb0, v1, v2, 1, pIdx24 + 0); mem[pCorners + 8] := c
  -- k = 1: Xb1, (lhStart W1, lhStart (S1 1)), min
  v1 := mem[pW1 + 0]; v2 := mem[pS11 + 0]
  c := findMM(pXb1, nXb1, v1, v2, 0, pIdx24 + 3); mem[pCorners + 9] := c
  -- k = 2: Yb1, (lhEnd W4, lhEnd (S1 1)), max
  v1 := mem[pW4 + (lW4 - 1)]; v2 := mem[pS11 + (lS11 - 1)]
  c := findMM(pYb1, nYb1, v1, v2, 1, pIdx24 + 6); mem[pCorners + 10] := c
  -- k = 3: Xb0, (lhStart W4, lhStart (S1 0)), min
  v1 := mem[pW4 + 0]; v2 := mem[pS10 + 0]
  c := findMM(pXb0, nXb0, v1, v2, 0, pIdx24 + 9); mem[pCorners + 11] := c
  -- k = 4: Yb0, (lhEnd W3, lhEnd (S1 0)), max
  v1 := mem[pW3 + (lW3 - 1)]; v2 := mem[pS10 + (lS10 - 1)]
  c := findMM(pYb0, nYb0, v1, v2, 1, pIdx24 + 12); mem[pCorners + 12] := c
  -- k = 5: Yb1, (lhStart W3, lhStart (S2 1)), min
  v1 := mem[pW3 + 0]; v2 := mem[pS21 + 0]
  c := findMM(pYb1, nYb1, v1, v2, 0, pIdx24 + 15); mem[pCorners + 13] := c
  -- k = 6: Xb1, (lhEnd W2, lhEnd (S2 1)), max
  v1 := mem[pW2 + (lW2 - 1)]; v2 := mem[pS21 + (lS21 - 1)]
  c := findMM(pXb1, nXb1, v1, v2, 1, pIdx24 + 18); mem[pCorners + 14] := c
  -- k = 7: Yb0, (lhStart W2, lhStart (S2 0)), min
  v1 := mem[pW2 + 0]; v2 := mem[pS20 + 0]
  c := findMM(pYb0, nYb0, v1, v2, 0, pIdx24 + 21); mem[pCorners + 15] := c
  return 0
}

/-- Input of `lhRing8CornersProc` (keeping the 8 chord-node table pointers tied from pre to post). -/
structure Ring8CornersInput where
  x : HandleRing8Input
  pW1 : ℕ
  pW2 : ℕ
  pW3 : ℕ
  pW4 : ℕ
  pS10 : ℕ
  pS11 : ℕ
  pS20 : ℕ
  pS21 : ℕ

/-- Specification of `lhRing8CornersProc`. -/
def lhRing8CornersProcSpec (w : ℕ) : Spec Ring8CornersInput where
  pre := fun inp args =>
    let x := inp.x
    let a8 := letterHandleCornersDet x.rc
    let lens := [x.W1.nds.length, x.W2.nds.length, x.W3.nds.length, x.W4.nds.length,
      (x.S1 0).nds.length, (x.S1 1).nds.length, (x.S2 0).nds.length, (x.S2 1).nds.length]
    ⨆ (pA8 : ℕ) (pXb0 : ℕ) (pXb1 : ℕ) (pYb0 : ℕ) (pYb1 : ℕ)
      (pNdsPtrs : ℕ) (pNdsLens : ℕ) (pIdx24 : ℕ) (pCorners : ℕ),
      ⌜args = [pA8, pXb0, (x.Xb 0).length, pXb1, (x.Xb 1).length,
          pYb0, (x.Yb 0).length, pYb1, (x.Yb 1).length,
          pNdsPtrs, pNdsLens, pIdx24, pCorners] ∧
        x.EndsInBanks ∧
        0 < x.W1.nds.length ∧ 0 < x.W2.nds.length ∧ 0 < x.W3.nds.length ∧ 0 < x.W4.nds.length ∧
        0 < (x.S1 0).nds.length ∧ 0 < (x.S1 1).nds.length ∧
        0 < (x.S2 0).nds.length ∧ 0 < (x.S2 1).nds.length ∧
        pA8 + 8 < 2 ^ w ∧ pNdsPtrs + 8 < 2 ^ w ∧ pNdsLens + 8 < 2 ^ w ∧
        pXb0 + (x.Xb 0).length < 2 ^ w ∧ pXb1 + (x.Xb 1).length < 2 ^ w ∧
        pYb0 + (x.Yb 0).length < 2 ^ w ∧ pYb1 + (x.Yb 1).length < 2 ^ w ∧
        inp.pW1 + x.W1.nds.length < 2 ^ w ∧ inp.pW2 + x.W2.nds.length < 2 ^ w ∧
        inp.pW3 + x.W3.nds.length < 2 ^ w ∧ inp.pW4 + x.W4.nds.length < 2 ^ w ∧
        inp.pS10 + (x.S1 0).nds.length < 2 ^ w ∧ inp.pS11 + (x.S1 1).nds.length < 2 ^ w ∧
        inp.pS20 + (x.S2 0).nds.length < 2 ^ w ∧ inp.pS21 + (x.S2 1).nds.length < 2 ^ w ∧
        pIdx24 + 24 < 2 ^ w ∧ pCorners + 16 < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.list pA8 a8 *
      Assn.list pXb0 (x.Xb 0) * Assn.list pXb1 (x.Xb 1) *
      Assn.list pYb0 (x.Yb 0) * Assn.list pYb1 (x.Yb 1) *
      Assn.list pNdsPtrs [inp.pW1, inp.pW2, inp.pW3, inp.pW4, inp.pS10, inp.pS11, inp.pS20, inp.pS21] *
      Assn.list pNdsLens lens *
      Assn.list inp.pW1 x.W1.nds * Assn.list inp.pW2 x.W2.nds *
      Assn.list inp.pW3 x.W3.nds * Assn.list inp.pW4 x.W4.nds *
      Assn.list inp.pS10 (x.S1 0).nds * Assn.list inp.pS11 (x.S1 1).nds *
      Assn.list inp.pS20 (x.S2 0).nds * Assn.list inp.pS21 (x.S2 1).nds *
      Assn.free pIdx24 24 * Assn.free pCorners 16
  post := fun inp args ret =>
    let x := inp.x
    let a8 := letterHandleCornersDet x.rc
    let lens := [x.W1.nds.length, x.W2.nds.length, x.W3.nds.length, x.W4.nds.length,
      (x.S1 0).nds.length, (x.S1 1).nds.length, (x.S2 0).nds.length, (x.S2 1).nds.length]
    ⨆ (pA8 : ℕ) (pXb0 : ℕ) (pXb1 : ℕ) (pYb0 : ℕ) (pYb1 : ℕ)
      (pNdsPtrs : ℕ) (pNdsLens : ℕ) (pIdx24 : ℕ) (pCorners : ℕ),
      ⌜args = [pA8, pXb0, (x.Xb 0).length, pXb1, (x.Xb 1).length,
          pYb0, (x.Yb 0).length, pYb1, (x.Yb 1).length,
          pNdsPtrs, pNdsLens, pIdx24, pCorners] ∧ ret = 0⌝ *
      Assn.list pA8 a8 *
      Assn.list pXb0 (x.Xb 0) * Assn.list pXb1 (x.Xb 1) *
      Assn.list pYb0 (x.Yb 0) * Assn.list pYb1 (x.Yb 1) *
      Assn.list pNdsPtrs [inp.pW1, inp.pW2, inp.pW3, inp.pW4, inp.pS10, inp.pS11, inp.pS20, inp.pS21] *
      Assn.list pNdsLens lens *
      Assn.list inp.pW1 x.W1.nds * Assn.list inp.pW2 x.W2.nds *
      Assn.list inp.pW3 x.W3.nds * Assn.list inp.pW4 x.W4.nds *
      Assn.list inp.pS10 (x.S1 0).nds * Assn.list inp.pS11 (x.S1 1).nds *
      Assn.list inp.pS20 (x.S2 0).nds * Assn.list inp.pS21 (x.S2 1).nds *
      Assn.list pIdx24 (lhRing8Idx24 x) * Assn.list pCorners (lhRing8Corners x)

/-- Cost of `lhRing8CornersProc`: `O(|Xb 0| + |Xb 1| + |Yb 0| + |Yb 1| + 1)`. -/
def lhRing8CornersProcCost (x : HandleRing8Input) : ℕ :=
  2 * (lhFindMinMaxCost (x.Xb 0).length + lhFindMinMaxCost (x.Xb 1).length +
    lhFindMinMaxCost (x.Yb 0).length + lhFindMinMaxCost (x.Yb 1).length) + 600

end

private lemma list_set16_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : ℕ) :
    ((((((((((((((((List.replicate 16 0).set 0 c0).set 1 c1).set 2 c2).set 3 c3).set 4 c4).set
      5 c5).set 6 c6).set 7 c7).set 8 c8).set 9 c9).set 10 c10).set 11 c11).set 12 c12).set
      13 c13).set 14 c14).set 15 c15 =
      [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] := rfl

private lemma free24_split (p : ℕ) :
    Assn.free p 24 =
      Assn.free (p + 0) 3 * Assn.free (p + 3) 3 * Assn.free (p + 6) 3 * Assn.free (p + 9) 3 *
      Assn.free (p + 12) 3 * Assn.free (p + 15) 3 * Assn.free (p + 18) 3 * Assn.free (p + 21) 3 := by
  simp only [Nat.add_zero]
  rw [show (24 : ℕ) = 3 + 21 from rfl, Assn.free_add',
    show (21 : ℕ) = 3 + 18 from rfl, Assn.free_add',
    show (18 : ℕ) = 3 + 15 from rfl, Assn.free_add',
    show (15 : ℕ) = 3 + 12 from rfl, Assn.free_add',
    show (12 : ℕ) = 3 + 9 from rfl, Assn.free_add',
    show (9 : ℕ) = 3 + 6 from rfl, Assn.free_add',
    show (6 : ℕ) = 3 + 3 from rfl, Assn.free_add']
  simp only [Nat.add_assoc, mul_assoc]

private lemma list24_merge (p : ℕ) (a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2
    e0 e1 e2 f0 f1 f2 g0 g1 g2 h0 h1 h2 : ℕ) :
    Assn.list (p + 0) [a0, a1, a2] * Assn.list (p + 3) [b0, b1, b2] *
      Assn.list (p + 6) [c0, c1, c2] * Assn.list (p + 9) [d0, d1, d2] *
      Assn.list (p + 12) [e0, e1, e2] * Assn.list (p + 15) [f0, f1, f2] *
      Assn.list (p + 18) [g0, g1, g2] * Assn.list (p + 21) [h0, h1, h2] =
    Assn.list p [a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2,
      e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2] := by
  simp only [Nat.add_zero]
  rw [show [a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2,
      e0, e1, e2, f0, f1, f2, g0, g1, g2, h0, h1, h2] =
      [a0, a1, a2] ++ ([b0, b1, b2] ++ ([c0, c1, c2] ++ ([d0, d1, d2] ++
      ([e0, e1, e2] ++ ([f0, f1, f2] ++ ([g0, g1, g2] ++ [h0, h1, h2])))))) from rfl]
  simp only [Assn.list_append, List.length_cons, List.length_nil, Nat.add_assoc, mul_assoc]

set_option maxHeartbeats 8000000 in
public theorem lhRing8CornersProc_meets {w : ℕ} {p : Program} {fn findMM : ℕ}
    (hp : p.procs[fn]? = some (lhRing8CornersProc findMM))
    (hmm : Meets w p findMM ((lhFindMinMaxSpec w).withCost fun x _ =>
      lhFindMinMaxCost x.bank.length)) :
    Meets w p fn ((lhRing8CornersProcSpec w).withCost fun inp _ => lhRing8CornersProcCost inp.x) := by
  sep_enter inp with hends hW1 hW2 hW3 hW4 hS10 hS11 hS20 hS21
    hpA8 hpNP hpNL hpXb0 hpXb1 hpYb0 hpYb1 hpW1 hpW2 hpW3 hpW4 hpS10 hpS11 hpS20 hpS21
    hpI24 hpC hw
  rcases inp with ⟨x, pW1, pW2, pW3, pW4, pS10, pS11, pS20, pS21⟩
  rcases x with ⟨rc, Xb, Yb, inG1, inG2, inG3, inG4, W1, W2, W3, W4, S1, S2, capFlat⟩
  dsimp only [lhRing8CornersProcCost] at *
  rcases hends with ⟨heW1, heS20, hsW1, hsS11, heW4, heS11, hsW4, hsS10,
    heW3, heS10, hsW3, hsS21, heW2, heS21, hsW2, hsS20⟩
  sep_apply (show Assn.free pCorners 16 = Assn.list pCorners (List.replicate 16 0) from rfl)
  dsimp only [letterHandleCornersDet]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; subst pW1_1; sep_step; subst lW1
  sep_step; subst pW2_1; sep_step; subst lW2
  sep_step; subst pW3_1; sep_step; subst lW3
  sep_step; subst pW4_1; sep_step; subst lW4
  sep_step; subst pS10_1; sep_step; subst lS10
  sep_step; subst pS11_1; sep_step; subst lS11
  sep_step; subst pS20_1; sep_step; subst lS20
  sep_step; subst pS21_1; sep_step; subst lS21
  sep_apply (free24_split pIdx24)
  -- k = 0
  sep_step; sep_step
  have hv1_0 : v1 = lhEnd W1 := by rw [hv1]; exact glue_getLast_eq W1.nds hW1
  have hv2_0 : v2 = lhEnd (S2 0) := by rw [hv2]; exact glue_getLast_eq (S2 0).nds hS20
  subst hv1_0; subst hv2_0; clear hv1 hv2
  sep_step from (⟨Xb 0, lhEnd W1, lhEnd (S2 0), 1⟩ : FindMinMaxInput)
  sep_step
  -- k = 1
  sep_step; sep_step
  have hv1_1 : v1 = lhStart W1 := by rw [hv1, lhStart, List.getD_eq_getElem _ _ hW1]
  have hv2_1 : v2 = lhStart (S1 1) := by rw [hv2, lhStart, List.getD_eq_getElem _ _ hS11]
  subst hv1_1; subst hv2_1; clear hv1 hv2
  sep_step from (⟨Xb 1, lhStart W1, lhStart (S1 1), 0⟩ : FindMinMaxInput)
  sep_step
  -- k = 2
  sep_step; sep_step
  have hv1_2 : v1 = lhEnd W4 := by rw [hv1]; exact glue_getLast_eq W4.nds hW4
  have hv2_2 : v2 = lhEnd (S1 1) := by rw [hv2]; exact glue_getLast_eq (S1 1).nds hS11
  subst hv1_2; subst hv2_2; clear hv1 hv2
  sep_step from (⟨Yb 1, lhEnd W4, lhEnd (S1 1), 1⟩ : FindMinMaxInput)
  sep_step
  -- k = 3
  sep_step; sep_step
  have hv1_3 : v1 = lhStart W4 := by rw [hv1, lhStart, List.getD_eq_getElem _ _ hW4]
  have hv2_3 : v2 = lhStart (S1 0) := by rw [hv2, lhStart, List.getD_eq_getElem _ _ hS10]
  subst hv1_3; subst hv2_3; clear hv1 hv2
  sep_step from (⟨Xb 0, lhStart W4, lhStart (S1 0), 0⟩ : FindMinMaxInput)
  sep_step
  -- k = 4
  sep_step; sep_step
  have hv1_4 : v1 = lhEnd W3 := by rw [hv1]; exact glue_getLast_eq W3.nds hW3
  have hv2_4 : v2 = lhEnd (S1 0) := by rw [hv2]; exact glue_getLast_eq (S1 0).nds hS10
  subst hv1_4; subst hv2_4; clear hv1 hv2
  sep_step from (⟨Yb 0, lhEnd W3, lhEnd (S1 0), 1⟩ : FindMinMaxInput)
  sep_step
  -- k = 5
  sep_step; sep_step
  have hv1_5 : v1 = lhStart W3 := by rw [hv1, lhStart, List.getD_eq_getElem _ _ hW3]
  have hv2_5 : v2 = lhStart (S2 1) := by rw [hv2, lhStart, List.getD_eq_getElem _ _ hS21]
  subst hv1_5; subst hv2_5; clear hv1 hv2
  sep_step from (⟨Yb 1, lhStart W3, lhStart (S2 1), 0⟩ : FindMinMaxInput)
  sep_step
  -- k = 6
  sep_step; sep_step
  have hv1_6 : v1 = lhEnd W2 := by rw [hv1]; exact glue_getLast_eq W2.nds hW2
  have hv2_6 : v2 = lhEnd (S2 1) := by rw [hv2]; exact glue_getLast_eq (S2 1).nds hS21
  subst hv1_6; subst hv2_6; clear hv1 hv2
  sep_step from (⟨Xb 1, lhEnd W2, lhEnd (S2 1), 1⟩ : FindMinMaxInput)
  sep_step
  -- k = 7
  sep_step; sep_step
  have hv1_7 : v1 = lhStart W2 := by rw [hv1, lhStart, List.getD_eq_getElem _ _ hW2]
  have hv2_7 : v2 = lhStart (S2 0) := by rw [hv2, lhStart, List.getD_eq_getElem _ _ hS20]
  subst hv1_7; subst hv2_7; clear hv1 hv2
  sep_step from (⟨Yb 0, lhStart W2, lhStart (S2 0), 0⟩ : FindMinMaxInput)
  sep_step
  rw [list_set16_eq]
  simp only [Nat.one_ne_zero, ↓reduceIte]
  sep_apply (list24_merge pIdx24 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  sep_run
  simp only [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hc, hc_1, hc_2, hc_3, hc_4, hc_5, hc_6, hc_7,
    lhRing8Corners, Nat.one_ne_zero, ↓reduceIte]
  rfl

end MinorDecomp
