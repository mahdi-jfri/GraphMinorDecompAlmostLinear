/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsMid
public import MinorDecomp.Nest.BandAlgoGlueAlign
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Glue Procedures for Chord Pieces: Cycle-4 Corners and Slice Helpers

First half of `lcCrossRing4Lists` (`letterCrossSphereDet`):

1. Pure definitions `CrossRing4ListsInput`, `lcCrossRing4Corners`, `lcCrossRing4Edges`, and
   `lcRing4IdxList` (the 8 endpoint indices and 4 min/max corner indices).
2. `lcRing4FindIdx` / `lcRing4FindIdx_meets`: looks up the 8 chord endpoints in `Xb` and `Yb`,
   writing `[pwA, pcA, pwB, pcB, qwA, qcA, qwB, qcB]` to `pIdx8` in `O(|Xb| + |Yb| + 1)`.
3. `lcRing4MinMaxCorners` / `lcRing4MinMaxCorners_meets`: computes `[b0p, b1p, b2p, b3p]` via
   4 `lcMinMax` calls and writes the 8 corners `lcCrossRing4Corners x` to `pCorners` in `O(1)`.
4. `lcCopySlice3` / `lcCopySlice3_meets`: concatenates 3 (optionally reversed) slices into a
   destination buffer starting at `pos` using 3 `lcCopySlice` calls, returning the new offset.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std Nest

/-! ## 1. Pure Definitions for `lcCrossRing4Lists` -/

public section

/-- Input of `lcCrossRing4Lists`. -/
structure CrossRing4ListsInput where
  xR : ℕ
  y1 : ℕ
  x1 : ℕ
  yR : ℕ
  Xb : List ℕ
  Yb : List ℕ
  inG1 : List ℕ
  inG2 : List ℕ
  inR : List ℕ
  inL : List ℕ
  ndsW1 : List ℕ
  ndsS1 : List ℕ
  ndsW2 : List ℕ
  ndsS2 : List ℕ
  capFlat : ℕ

/-- The 8 corner vertices `[a0, a1, a2, a3, b0, b1, b2, b3]` passed to `letterRing4SkelDet` in
`letterCrossSphereDet`. -/
@[expose] def lcCrossRing4Corners (x : CrossRing4ListsInput) : List ℕ :=
  let pwA := x.Xb.idxOf (x.ndsW2.getD 0 0)
  let pcA := x.Xb.idxOf (x.ndsS1.getD 0 0)
  let pwB := x.Xb.idxOf (x.ndsW1.getLastD 0)
  let pcB := x.Xb.idxOf (x.ndsS2.getLastD 0)
  let qwA := x.Yb.idxOf (x.ndsW1.getD 0 0)
  let qcA := x.Yb.idxOf (x.ndsS1.getLastD 0)
  let qwB := x.Yb.idxOf (x.ndsW2.getLastD 0)
  let qcB := x.Yb.idxOf (x.ndsS2.getD 0 0)
  let b0p := max pwB pcB
  let b1p := min qwA qcA
  let b2p := min pwA pcA
  let b3p := max qwB qcB
  [x.xR, x.y1, x.x1, x.yR,
   x.Xb.getD b0p 0, x.Yb.getD b1p 0, x.Xb.getD b2p 0, x.Yb.getD b3p 0]

/-- The 12 edge interior vertex lists passed to `letterRing4SkelDet` in `letterCrossSphereDet`. -/
@[expose] def lcCrossRing4Edges (x : CrossRing4ListsInput) : List (List ℕ) :=
  let pwA := x.Xb.idxOf (x.ndsW2.getD 0 0)
  let pcA := x.Xb.idxOf (x.ndsS1.getD 0 0)
  let pwB := x.Xb.idxOf (x.ndsW1.getLastD 0)
  let pcB := x.Xb.idxOf (x.ndsS2.getLastD 0)
  let qwA := x.Yb.idxOf (x.ndsW1.getD 0 0)
  let qcA := x.Yb.idxOf (x.ndsS1.getLastD 0)
  let qwB := x.Yb.idxOf (x.ndsW2.getLastD 0)
  let qcB := x.Yb.idxOf (x.ndsS2.getD 0 0)
  let b0p := max pwB pcB
  let b1p := min qwA qcA
  let b2p := min pwA pcA
  let b3p := max qwB qcB
  let inO0 := (lcSlice x.Yb (b1p + 1) (qwA + 1) ++ x.ndsW1.tail.dropLast ++
    lcSlice x.Xb pwB b0p).reverse
  let inO1 := (lcSlice x.Xb (b2p + 1) (pcA + 1) ++ x.ndsS1.tail.dropLast ++
    (lcSlice x.Yb (b1p + 1) (qcA + 1)).reverse).reverse
  let inO2 := lcSlice x.Xb (b2p + 1) (pwA + 1) ++ x.ndsW2.tail.dropLast ++ lcSlice x.Yb qwB b3p
  let inO3 := ((lcSlice x.Xb pcB b0p).reverse ++ x.ndsS2.tail.dropLast.reverse ++
    lcSlice x.Yb qcB b3p).reverse
  [x.inG1, x.inL, x.inG2.reverse, x.inR.reverse,
   inO0, inO1, inO2, inO3,
   (lcSlice x.Xb (b0p + 1) (x.Xb.length - 1)).reverse, lcSlice x.Yb 1 b1p,
   lcSlice x.Xb 1 b2p, (lcSlice x.Yb (b3p + 1) (x.Yb.length - 1)).reverse]

/-- The 8 endpoint indices `[pwA, pcA, pwB, pcB, qwA, qcA, qwB, qcB]` on `Xb` and `Yb`. -/
@[expose] def lcRing4Idx8 (x : CrossRing4ListsInput) : List ℕ :=
  [x.Xb.idxOf (x.ndsW2.getD 0 0),
   x.Xb.idxOf (x.ndsS1.getD 0 0),
   x.Xb.idxOf (x.ndsW1.getLastD 0),
   x.Xb.idxOf (x.ndsS2.getLastD 0),
   x.Yb.idxOf (x.ndsW1.getD 0 0),
   x.Yb.idxOf (x.ndsS1.getLastD 0),
   x.Yb.idxOf (x.ndsW2.getLastD 0),
   x.Yb.idxOf (x.ndsS2.getD 0 0)]

/-- The 4 corner indices `[b0p, b1p, b2p, b3p]` on `Xb` and `Yb`. -/
@[expose] def lcRing4B4 (x : CrossRing4ListsInput) : List ℕ :=
  let pwA := x.Xb.idxOf (x.ndsW2.getD 0 0)
  let pcA := x.Xb.idxOf (x.ndsS1.getD 0 0)
  let pwB := x.Xb.idxOf (x.ndsW1.getLastD 0)
  let pcB := x.Xb.idxOf (x.ndsS2.getLastD 0)
  let qwA := x.Yb.idxOf (x.ndsW1.getD 0 0)
  let qcA := x.Yb.idxOf (x.ndsS1.getLastD 0)
  let qwB := x.Yb.idxOf (x.ndsW2.getLastD 0)
  let qcB := x.Yb.idxOf (x.ndsS2.getD 0 0)
  [max pwB pcB, min qwA qcA, min pwA pcA, max qwB qcB]

theorem glue_getLast_eq (l : List ℕ) (hl : 0 < l.length) :
    l[l.length - 1]'(by wr_omega) = l.getLastD 0 := by
  cases l with
  | nil => simp at hl
  | cons a as =>
    induction as generalizing a with
    | nil => rfl
    | cons b bs ih => simpa using ih b

theorem glue_lcSlice_tail_dropLast (l : List ℕ) (hl : 2 ≤ l.length) :
    lcSlice l 1 (l.length - 1) = l.tail.dropLast := by
  unfold lcSlice
  rw [show l.length - 1 - 1 = l.length - 2 by wr_omega]
  exact slice_tail_dropLast l

theorem glue_csrListOffs_12 (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 : List ℕ) :
    csrListOffs [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] =
      [0,
       e0.length,
       e0.length + e1.length,
       e0.length + e1.length + e2.length,
       e0.length + e1.length + e2.length + e3.length,
       e0.length + e1.length + e2.length + e3.length + e4.length,
       e0.length + e1.length + e2.length + e3.length + e4.length + e5.length,
       e0.length + e1.length + e2.length + e3.length + e4.length + e5.length + e6.length,
       e0.length + e1.length + e2.length + e3.length + e4.length + e5.length + e6.length + e7.length,
       e0.length + e1.length + e2.length + e3.length + e4.length + e5.length + e6.length + e7.length + e8.length,
       e0.length + e1.length + e2.length + e3.length + e4.length + e5.length + e6.length + e7.length + e8.length + e9.length,
       e0.length + e1.length + e2.length + e3.length + e4.length + e5.length + e6.length + e7.length + e8.length + e9.length + e10.length,
       e0.length + e1.length + e2.length + e3.length + e4.length + e5.length + e6.length + e7.length + e8.length + e9.length + e10.length + e11.length] := by
  simp [csrListOffs, Nat.add_assoc]

end

/-! ## 2. `lcRing4FindIdx` -/

@[expose] public section

/-- Find the 8 chord endpoint positions in `Xb` and `Yb` and write them to `pIdx8` (8 words). -/
wram_def lcRing4FindIdx (findIdx : ℕ)
    (pXb, lenXb, pYb, lenYb, pW1, lenW1, pS1, lenS1, pW2, lenW2, pS2, lenS2, pIdx8) {
  w2_0 := mem[pW2 + 0]
  pwA := findIdx(pXb, lenXb, w2_0)
  s1_0 := mem[pS1 + 0]
  pcA := findIdx(pXb, lenXb, s1_0)
  w1_L := mem[pW1 + (lenW1 - 1)]
  pwB := findIdx(pXb, lenXb, w1_L)
  s2_L := mem[pS2 + (lenS2 - 1)]
  pcB := findIdx(pXb, lenXb, s2_L)
  w1_0 := mem[pW1 + 0]
  qwA := findIdx(pYb, lenYb, w1_0)
  s1_L := mem[pS1 + (lenS1 - 1)]
  qcA := findIdx(pYb, lenYb, s1_L)
  w2_L := mem[pW2 + (lenW2 - 1)]
  qwB := findIdx(pYb, lenYb, w2_L)
  s2_0 := mem[pS2 + 0]
  qcB := findIdx(pYb, lenYb, s2_0)
  mem[pIdx8 + 0] := pwA
  mem[pIdx8 + 1] := pcA
  mem[pIdx8 + 2] := pwB
  mem[pIdx8 + 3] := pcB
  mem[pIdx8 + 4] := qwA
  mem[pIdx8 + 5] := qcA
  mem[pIdx8 + 6] := qwB
  mem[pIdx8 + 7] := qcB
  return 0
}

/-- Specification of `lcRing4FindIdx`. -/
def lcRing4FindIdxSpec (w : ℕ) : Spec CrossRing4ListsInput where
  pre := fun x args =>
    ⨆ (pXb : ℕ) (pYb : ℕ) (pW1 : ℕ) (pS1 : ℕ) (pW2 : ℕ) (pS2 : ℕ) (pIdx8 : ℕ),
      ⌜args = [pXb, x.Xb.length, pYb, x.Yb.length,
          pW1, x.ndsW1.length, pS1, x.ndsS1.length, pW2, x.ndsW2.length, pS2, x.ndsS2.length,
          pIdx8] ∧
        2 ≤ x.ndsW1.length ∧ 2 ≤ x.ndsS1.length ∧ 2 ≤ x.ndsW2.length ∧ 2 ≤ x.ndsS2.length ∧
        pXb + x.Xb.length < 2 ^ w ∧ pYb + x.Yb.length < 2 ^ w ∧
        pW1 + x.ndsW1.length < 2 ^ w ∧ pS1 + x.ndsS1.length < 2 ^ w ∧
        pW2 + x.ndsW2.length < 2 ^ w ∧ pS2 + x.ndsS2.length < 2 ^ w ∧
        pIdx8 + 8 < 2 ^ w ∧ 8 < 2 ^ w⌝ *
      Assn.list pXb x.Xb * Assn.list pYb x.Yb *
      Assn.list pW1 x.ndsW1 * Assn.list pS1 x.ndsS1 *
      Assn.list pW2 x.ndsW2 * Assn.list pS2 x.ndsS2 *
      Assn.free pIdx8 8
  post := fun x args ret =>
    ⨆ (pXb : ℕ) (pYb : ℕ) (pW1 : ℕ) (pS1 : ℕ) (pW2 : ℕ) (pS2 : ℕ) (pIdx8 : ℕ),
      ⌜args = [pXb, x.Xb.length, pYb, x.Yb.length,
          pW1, x.ndsW1.length, pS1, x.ndsS1.length, pW2, x.ndsW2.length, pS2, x.ndsS2.length,
          pIdx8] ∧ ret = 0⌝ *
      Assn.list pXb x.Xb * Assn.list pYb x.Yb *
      Assn.list pW1 x.ndsW1 * Assn.list pS1 x.ndsS1 *
      Assn.list pW2 x.ndsW2 * Assn.list pS2 x.ndsS2 *
      Assn.list pIdx8 (lcRing4Idx8 x)

/-- Cost of `lcRing4FindIdx`: `O(|Xb| + |Yb| + 1)`. -/
def lcRing4FindIdxCost (x : CrossRing4ListsInput) : ℕ :=
  480 * (x.Xb.length + x.Yb.length) + 520

end

private lemma list_set8_eq (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ) :
    ((((((((List.replicate 8 0).set 0 c0).set 1 c1).set 2 c2).set 3 c3).set 4 c4).set 5 c5).set
      6 c6).set 7 c7 = [c0, c1, c2, c3, c4, c5, c6, c7] := rfl

set_option maxHeartbeats 2000000 in
public theorem lcRing4FindIdx_meets {w : ℕ} {p : Program} {fn findIdx : ℕ}
    (hp : p.procs[fn]? = some (lcRing4FindIdx findIdx))
    (hfi : Meets w p findIdx ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length)) :
    Meets w p fn ((lcRing4FindIdxSpec w).withCost fun x _ => lcRing4FindIdxCost x) := by
  sep_enter x with hW1 hS1 hW2 hS2 hpXb hpYb hpW1 hpS1 hpW2 hpS2 hpI8 hw8
  rcases x with ⟨xR, y1, x1, yR, Xb, Yb, inG1, inG2, inR, inL, ndsW1, ndsS1, ndsW2, ndsS2, capFlat⟩
  dsimp only [lcRing4FindIdxCost] at *
  have hW20 : ndsW2[0]'(by wr_omega) = ndsW2.getD 0 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hS10 : ndsS1[0]'(by wr_omega) = ndsS1.getD 0 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hW1L : ndsW1[ndsW1.length - 1]'(by wr_omega) = ndsW1.getLastD 0 := glue_getLast_eq _ (by wr_omega)
  have hS2L : ndsS2[ndsS2.length - 1]'(by wr_omega) = ndsS2.getLastD 0 := glue_getLast_eq _ (by wr_omega)
  have hW10 : ndsW1[0]'(by wr_omega) = ndsW1.getD 0 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hS1L : ndsS1[ndsS1.length - 1]'(by wr_omega) = ndsS1.getLastD 0 := glue_getLast_eq _ (by wr_omega)
  have hW2L : ndsW2[ndsW2.length - 1]'(by wr_omega) = ndsW2.getLastD 0 := glue_getLast_eq _ (by wr_omega)
  have hS20 : ndsS2[0]'(by wr_omega) = ndsS2.getD 0 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_step; rw [hW20]
  sep_step from (Xb, ndsW2.getD 0 0)
  sep_step; rw [hS10]
  sep_step from (Xb, ndsS1.getD 0 0)
  sep_step; rw [hW1L] at hw1_L; subst hw1_L
  sep_step from (Xb, ndsW1.getLastD 0)
  sep_step; rw [hS2L] at hs2_L; subst hs2_L
  sep_step from (Xb, ndsS2.getLastD 0)
  sep_step; rw [hW10]
  sep_step from (Yb, ndsW1.getD 0 0)
  sep_step; rw [hS1L] at hs1_L; subst hs1_L
  sep_step from (Yb, ndsS1.getLastD 0)
  sep_step; rw [hW2L] at hw2_L; subst hw2_L
  sep_step from (Yb, ndsW2.getLastD 0)
  sep_step; rw [hS20]
  sep_step from (Yb, ndsS2.getD 0 0)
  sep_apply (show Assn.free pIdx8 8 = Assn.list pIdx8 (List.replicate 8 0) by simp [Assn.free])
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [list_set8_eq]
  dsimp only [cropFindIdxCost]
  sep_run
  simp only [lcRing4Idx8, hpwA, hpcA, hpwB, hpcB, hqwA, hqcA, hqwB, hqcB]

/-! ## 3. `lcRing4MinMaxCorners` -/

@[expose] public section

/-- Read the 8 endpoint indices from `pIdx8`, compute `[b0p, b1p, b2p, b3p]` via 4 `lcMinMax`
calls, write them to `pB4` (4 words), and write the 8 corners `lcCrossRing4Corners x` to
`pCorners` (8 words). -/
wram_def lcRing4MinMaxCorners (minMax : ℕ)
    (xR, y1, x1, yR, pXb, pYb, pIdx8, pB4, pCorners) {
  pwA := mem[pIdx8 + 0]
  pcA := mem[pIdx8 + 1]
  pwB := mem[pIdx8 + 2]
  pcB := mem[pIdx8 + 3]
  qwA := mem[pIdx8 + 4]
  qcA := mem[pIdx8 + 5]
  qwB := mem[pIdx8 + 6]
  qcB := mem[pIdx8 + 7]
  b0p := minMax(pwB, pcB, 1)
  b1p := minMax(qwA, qcA, 0)
  b2p := minMax(pwA, pcA, 0)
  b3p := minMax(qwB, qcB, 1)
  mem[pB4 + 0] := b0p
  mem[pB4 + 1] := b1p
  mem[pB4 + 2] := b2p
  mem[pB4 + 3] := b3p
  c4 := mem[pXb + b0p]
  c5 := mem[pYb + b1p]
  c6 := mem[pXb + b2p]
  c7 := mem[pYb + b3p]
  mem[pCorners + 0] := xR
  mem[pCorners + 1] := y1
  mem[pCorners + 2] := x1
  mem[pCorners + 3] := yR
  mem[pCorners + 4] := c4
  mem[pCorners + 5] := c5
  mem[pCorners + 6] := c6
  mem[pCorners + 7] := c7
  return 0
}

/-- Specification of `lcRing4MinMaxCorners`. -/
def lcRing4MinMaxCornersSpec (w : ℕ) : Spec CrossRing4ListsInput where
  pre := fun x args =>
    ⨆ (pXb : ℕ) (pYb : ℕ) (pIdx8 : ℕ) (pB4 : ℕ) (pCorners : ℕ),
      ⌜args = [x.xR, x.y1, x.x1, x.yR, pXb, pYb, pIdx8, pB4, pCorners] ∧
        x.ndsW2.getD 0 0 ∈ x.Xb ∧ x.ndsS1.getD 0 0 ∈ x.Xb ∧
        x.ndsW1.getLastD 0 ∈ x.Xb ∧ x.ndsS2.getLastD 0 ∈ x.Xb ∧
        x.ndsW1.getD 0 0 ∈ x.Yb ∧ x.ndsS1.getLastD 0 ∈ x.Yb ∧
        x.ndsW2.getLastD 0 ∈ x.Yb ∧ x.ndsS2.getD 0 0 ∈ x.Yb ∧
        pXb + x.Xb.length < 2 ^ w ∧ pYb + x.Yb.length < 2 ^ w ∧
        pIdx8 + 8 < 2 ^ w ∧ pB4 + 4 < 2 ^ w ∧ pCorners + 8 < 2 ^ w ∧
        x.xR < 2 ^ w ∧ x.y1 < 2 ^ w ∧ x.x1 < 2 ^ w ∧ x.yR < 2 ^ w ∧ 8 < 2 ^ w⌝ *
      Assn.list pXb x.Xb * Assn.list pYb x.Yb *
      Assn.list pIdx8 (lcRing4Idx8 x) * Assn.free pB4 4 * Assn.free pCorners 8
  post := fun x args ret =>
    ⨆ (pXb : ℕ) (pYb : ℕ) (pIdx8 : ℕ) (pB4 : ℕ) (pCorners : ℕ),
      ⌜args = [x.xR, x.y1, x.x1, x.yR, pXb, pYb, pIdx8, pB4, pCorners] ∧ ret = 0⌝ *
      Assn.list pXb x.Xb * Assn.list pYb x.Yb *
      Assn.list pIdx8 (lcRing4Idx8 x) * Assn.list pB4 (lcRing4B4 x) *
      Assn.list pCorners (lcCrossRing4Corners x)

/-- Cost of `lcRing4MinMaxCorners`: `O(1)`. -/
def lcRing4MinMaxCornersCost : ℕ := 320

end

private lemma list_set4_eq (a b c d : ℕ) :
    ((((List.replicate 4 0).set 0 a).set 1 b).set 2 c).set 3 d = [a, b, c, d] := rfl

set_option maxHeartbeats 1500000 in
public theorem lcRing4MinMaxCorners_meets {w : ℕ} {p : Program} {fn minMax : ℕ}
    (hp : p.procs[fn]? = some (lcRing4MinMaxCorners minMax))
    (hmm : Meets w p minMax ((lcMinMaxSpec w).withCost fun _ _ => lcMinMaxCost)) :
    Meets w p fn ((lcRing4MinMaxCornersSpec w).withCost fun _ _ => lcRing4MinMaxCornersCost) := by
  sep_enter x with hW20 hS10 hW1L hS2L hW10 hS1L hW2L hS20
    hpXb hpYb hpI8 hpB4 hpCo hxR hy1 hx1 hyR hw8
  rcases x with ⟨xR, y1, x1, yR, Xb, Yb, inG1, inG2, inR, inL, ndsW1, ndsS1, ndsW2, ndsS2, capFlat⟩
  dsimp only [lcRing4MinMaxCornersCost, lcRing4Idx8, lcRing4B4, lcCrossRing4Corners] at *
  wr_set pwA := Xb.idxOf (ndsW2.getD 0 0)
  wr_set pcA := Xb.idxOf (ndsS1.getD 0 0)
  wr_set pwB := Xb.idxOf (ndsW1.getLastD 0)
  wr_set pcB := Xb.idxOf (ndsS2.getLastD 0)
  wr_set qwA := Yb.idxOf (ndsW1.getD 0 0)
  wr_set qcA := Yb.idxOf (ndsS1.getLastD 0)
  wr_set qwB := Yb.idxOf (ndsW2.getLastD 0)
  wr_set qcB := Yb.idxOf (ndsS2.getD 0 0)
  have hpwA : pwA < Xb.length := List.idxOf_lt_length_of_mem hW20
  have hpcA : pcA < Xb.length := List.idxOf_lt_length_of_mem hS10
  have hpwB : pwB < Xb.length := List.idxOf_lt_length_of_mem hW1L
  have hpcB : pcB < Xb.length := List.idxOf_lt_length_of_mem hS2L
  have hqwA : qwA < Yb.length := List.idxOf_lt_length_of_mem hW10
  have hqcA : qcA < Yb.length := List.idxOf_lt_length_of_mem hS1L
  have hqwB : qwB < Yb.length := List.idxOf_lt_length_of_mem hW2L
  have hqcB : qcB < Yb.length := List.idxOf_lt_length_of_mem hS20
  wr_set b0p := max pwB pcB
  wr_set b1p := min qwA qcA
  wr_set b2p := min pwA pcA
  wr_set b3p := max qwB qcB
  have hb0p : b0p < Xb.length := by wr_omega
  have hb1p : b1p < Yb.length := by wr_omega
  have hb2p : b2p < Xb.length := by wr_omega
  have hb3p : b3p < Yb.length := by wr_omega
  -- 8 loads from pIdx8
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- 4 minMax calls
  sep_step from (pwB, pcB, 1)
  have hb0' : b0p_1 = b0p := by simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte] at hb0p_1; exact hb0p_1
  subst hb0'
  sep_step from (qwA, qcA, 0)
  have hb1' : b1p_1 = b1p := by simp only [↓reduceIte] at hb1p_1; exact hb1p_1
  subst hb1'
  sep_step from (pwA, pcA, 0)
  have hb2' : b2p_1 = b2p := by simp only [↓reduceIte] at hb2p_1; exact hb2p_1
  subst hb2'
  sep_step from (qwB, qcB, 1)
  have hb3' : b3p_1 = b3p := by simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte] at hb3p_1; exact hb3p_1
  subst hb3'
  -- Write pB4
  sep_apply (show Assn.free pB4 4 = Assn.list pB4 (List.replicate 4 0) by simp [Assn.free])
  sep_step; sep_step; sep_step; sep_step
  rw [list_set4_eq]
  -- Read c4..c7 and write pCorners
  have hgc4 : Xb[b0p]'hb0p = Xb.getD b0p 0 := (List.getD_eq_getElem _ _ hb0p).symm
  have hgc5 : Yb[b1p]'hb1p = Yb.getD b1p 0 := (List.getD_eq_getElem _ _ hb1p).symm
  have hgc6 : Xb[b2p]'hb2p = Xb.getD b2p 0 := (List.getD_eq_getElem _ _ hb2p).symm
  have hgc7 : Yb[b3p]'hb3p = Yb.getD b3p 0 := (List.getD_eq_getElem _ _ hb3p).symm
  sep_step; rw [hgc4]
  sep_step; rw [hgc5]
  sep_step; rw [hgc6]
  sep_step; rw [hgc7]
  sep_apply (show Assn.free pCorners 8 = Assn.list pCorners (List.replicate 8 0) by simp [Assn.free])
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [list_set8_eq]
  dsimp only [lcMinMaxCost]
  sep_run

/-! ## 4. `lcCopySlice3` -/

@[expose] public section

/-- Input of `lcCopySlice3`: append 3 (optionally reversed) slices into `dst` starting at `pos`. -/
structure CopySlice3Input where
  srcA : List ℕ
  loA : ℕ
  hiA : ℕ
  revA : ℕ
  srcB : List ℕ
  loB : ℕ
  hiB : ℕ
  revB : ℕ
  srcC : List ℕ
  loC : ℕ
  hiC : ℕ
  revC : ℕ
  pref : List ℕ
  cap : ℕ

/-- Copy 3 slices in order into `pDst` starting at `pos` and return the updated `pos`. -/
wram_def lcCopySlice3 (copySlice : ℕ)
    (pA, loA, hiA, revA, pB, loB, hiB, revB, pC, loC, hiC, revC, pDst, pos) {
  dA := copySlice(pA, loA, hiA, pDst, pos, revA)
  pos1 := pos + dA
  dB := copySlice(pB, loB, hiB, pDst, pos1, revB)
  pos2 := pos1 + dB
  dC := copySlice(pC, loC, hiC, pDst, pos2, revC)
  return pos2 + dC
}

/-- Helper: one optionally reversed slice. -/
def lcOptRevSlice (s : List ℕ) (lo hi rev : ℕ) : List ℕ :=
  if rev = 0 then lcSlice s lo hi else (lcSlice s lo hi).reverse

/-- Specification of `lcCopySlice3`. -/
def lcCopySlice3Spec (w : ℕ) : Spec CopySlice3Input where
  pre := fun x args =>
    ⨆ (pA : ℕ) (pB : ℕ) (pC : ℕ) (pDst : ℕ),
      let dA := x.hiA - x.loA
      let dB := x.hiB - x.loB
      let dC := x.hiC - x.loC
      ⌜args = [pA, x.loA, x.hiA, x.revA, pB, x.loB, x.hiB, x.revB,
          pC, x.loC, x.hiC, x.revC, pDst, x.pref.length] ∧
        x.loA ≤ x.srcA.length ∧ x.hiA ≤ x.srcA.length ∧
        x.loB ≤ x.srcB.length ∧ x.hiB ≤ x.srcB.length ∧
        x.loC ≤ x.srcC.length ∧ x.hiC ≤ x.srcC.length ∧
        x.pref.length + dA + dB + dC ≤ x.cap ∧
        pA + x.srcA.length < 2 ^ w ∧ pB + x.srcB.length < 2 ^ w ∧
        pC + x.srcC.length < 2 ^ w ∧ pDst + x.cap < 2 ^ w ∧
        x.revA < 2 ^ w ∧ x.revB < 2 ^ w ∧ x.revC < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pA x.srcA * Assn.list pB x.srcB * Assn.list pC x.srcC *
      Assn.list pDst (x.pref ++ List.replicate (x.cap - x.pref.length) 0)
  post := fun x args ret =>
    ⨆ (pA : ℕ) (pB : ℕ) (pC : ℕ) (pDst : ℕ),
      let out := x.pref ++
        (lcOptRevSlice x.srcA x.loA x.hiA x.revA ++
         lcOptRevSlice x.srcB x.loB x.hiB x.revB ++
         lcOptRevSlice x.srcC x.loC x.hiC x.revC)
      ⌜args = [pA, x.loA, x.hiA, x.revA, pB, x.loB, x.hiB, x.revB,
          pC, x.loC, x.hiC, x.revC, pDst, x.pref.length] ∧
        ret = out.length⌝ *
      Assn.list pA x.srcA * Assn.list pB x.srcB * Assn.list pC x.srcC *
      Assn.list pDst (out ++ List.replicate (x.cap - out.length) 0)

/-- Cost of `lcCopySlice3`: `O((hiA - loA) + (hiB - loB) + (hiC - loC) + 1)`. -/
def lcCopySlice3Cost (x : CopySlice3Input) : ℕ :=
  lcCopySliceCost x.loA x.hiA + lcCopySliceCost x.loB x.hiB + lcCopySliceCost x.loC x.hiC + 100

end

private lemma lcOptRevSlice_length {s : List ℕ} {lo hi rev : ℕ}
    (hlo : lo ≤ s.length) (hhi : hi ≤ s.length) :
    (lcOptRevSlice s lo hi rev).length = hi - lo := by
  simp only [lcOptRevSlice]; split_ifs <;> simp [lcSlice_length hlo hhi]

set_option maxHeartbeats 1500000 in
public theorem lcCopySlice3_meets {w : ℕ} {p : Program} {fn copySlice : ℕ}
    (hp : p.procs[fn]? = some (lcCopySlice3 copySlice))
    (hcs : Meets w p copySlice ((lcCopySliceSpec w).withCost fun x _ => lcCopySliceCost x.lo x.hi)) :
    Meets w p fn ((lcCopySlice3Spec w).withCost fun x _ => lcCopySlice3Cost x) := by
  sep_enter x with hloA hhiA hloB hhiB hloC hhiC hcap hpA hpB hpC hpD hrA hrB hrC hw2
  rcases x with ⟨srcA, loA, hiA, revA, srcB, loB, hiB, revB, srcC, loC, hiC, revC, pref, cap⟩
  dsimp only [lcCopySlice3Cost] at *
  wr_set sA := lcOptRevSlice srcA loA hiA revA with hsA
  wr_set sB := lcOptRevSlice srcB loB hiB revB with hsB
  wr_set sC := lcOptRevSlice srcC loC hiC revC with hsC
  have hsA' : (if revA = 0 then lcSlice srcA loA hiA else (lcSlice srcA loA hiA).reverse) = sA := rfl
  have hsB' : (if revB = 0 then lcSlice srcB loB hiB else (lcSlice srcB loB hiB).reverse) = sB := rfl
  have hsC' : (if revC = 0 then lcSlice srcC loC hiC else (lcSlice srcC loC hiC).reverse) = sC := rfl
  have hsAL : sA.length = hiA - loA := lcOptRevSlice_length hloA hhiA
  have hsBL : sB.length = hiB - loB := lcOptRevSlice_length hloB hhiB
  have hsCL : sC.length = hiC - loC := lcOptRevSlice_length hloC hhiC
  have hd0 : (pref ++ List.replicate (cap - pref.length) 0).length = cap := by simp; wr_omega
  -- Slice A
  sep_step from (⟨srcA, loA, hiA, pref ++ List.replicate (cap - pref.length) 0, pref.length, revA⟩ :
    LcCopySliceInput)
  rw [hsA', glue_list_patch_prefix pref sA pref.length (hiA - loA) _ rfl hsAL]
  sep_step
  have hpos1' : pos1 = (pref ++ sA).length := by simp [hpos1, hsAL]
  subst hpos1'
  have hl1 : (pref ++ sA).length = pref.length + (hiA - loA) := by simp [hsAL]
  have hd1 : ((pref ++ sA) ++ List.replicate (cap - pref.length - (hiA - loA)) 0).length = cap := by
    simp [hsAL]; wr_omega
  -- Slice B
  sep_step from (⟨srcB, loB, hiB,
    (pref ++ sA) ++ List.replicate (cap - pref.length - (hiA - loA)) 0,
    (pref ++ sA).length, revB⟩ : LcCopySliceInput)
  rw [hsB', glue_list_patch_prefix (pref ++ sA) sB (pref ++ sA).length (hiB - loB) _ rfl hsBL]
  sep_step
  have hpos2' : pos2 = (pref ++ sA ++ sB).length := by simp [hpos2, hsBL]; wr_omega
  subst hpos2'
  have hl2 : (pref ++ sA ++ sB).length = pref.length + (hiA - loA) + (hiB - loB) := by
    simp [hsAL, hsBL]; wr_omega
  have hd2 : ((pref ++ sA ++ sB) ++
      List.replicate (cap - pref.length - (hiA - loA) - (hiB - loB)) 0).length = cap := by
    simp [hsAL, hsBL]; wr_omega
  -- Slice C
  sep_step from (⟨srcC, loC, hiC,
    (pref ++ sA ++ sB) ++ List.replicate (cap - pref.length - (hiA - loA) - (hiB - loB)) 0,
    (pref ++ sA ++ sB).length, revC⟩ : LcCopySliceInput)
  rw [hsC', glue_list_patch_prefix (pref ++ sA ++ sB) sC (pref ++ sA ++ sB).length (hiC - loC) _ rfl hsCL]
  have houtEq : (pref ++ sA ++ sB) ++ sC = pref ++ (sA ++ sB ++ sC) := by simp [List.append_assoc]
  have hremEq : cap - pref.length - (hiA - loA) - (hiB - loB) - (hiC - loC) =
      cap - (pref ++ (sA ++ sB ++ sC)).length := by simp [hsAL, hsBL, hsCL]; wr_omega
  rw [houtEq, hremEq]
  sep_run
  simp only [List.length_append, ← hsA, ← hsB, ← hsC, hsAL, hsBL, hsCL]; wr_omega

end MinorDecomp
