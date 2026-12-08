/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHostPrims
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: crosscap host skeleton lists and paste flags

First part of `letterCrossHostDet`:

1. `lcBankCornerIdx`: computes `[max (bank.idxOf a1) (bank.idxOf a2), min (bank.idxOf b1) (bank.idxOf b2)]`
   into a reusable two-word buffer (`O(|bank| + 1)`). Also reused by `lhHostLists`.
2. `lcBankSegLen`: computes `(lcBankSeg bank u v).length` (`O(|bank| + 1)`). Also reused by
   `lhHostLists`.
3. `lcCrossHostLists`: writes the four corners `[c0, c1, c2, c3]` and the six CSR edge-interior
   lists `[sX, sG1, sY, sG2, sR, sL]` of `crosscapBandSkelDet` in `letterCrossHostDet`, in
   `O(|inX| + |inY| + |Xb| + |Yb_cap| + |W1.nds| + |W2.nds| + |S1.nds| + |S2.nds| + 1)` time.
4. `lcCrossHostFlags`: writes the three paste flags `[xA, xR, xN]` of `letterCrossHostDet` in
   `O(|Xb| + nearM.F + 1)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## Pure helpers -/

public section

theorem nat_max_eq_add_sub (a b : ℕ) : a + (b - a) = max a b := by wr_omega

theorem nat_min_eq_sub_sub (a b : ℕ) : a - (a - b) = min a b := by wr_omega

theorem csrListOffs_six (a b c d e f : List ℕ) :
    csrListOffs [a, b, c, d, e, f] =
      [0, a.length, a.length + b.length, a.length + b.length + c.length,
       a.length + b.length + c.length + d.length,
       a.length + b.length + c.length + d.length + e.length,
       a.length + b.length + c.length + d.length + e.length + f.length] := by
  simp [csrListOffs, List.ofFn_succ, Nat.add_assoc]

end

/-! ## 1. `lcBankCornerIdx`: corner index pair on an inner boundary -/

@[expose] public section

/-- Write `[max (idxOf a1) (idxOf a2), min (idxOf b1) (idxOf b2)]` into `pPair[0..1]`. -/
wram_def lcBankCornerIdx (findIdxP : ℕ) (pIn, lenIn, a1, a2, b1, b2, pPair) {
  i1 := findIdxP(pIn, lenIn, a1)
  i2 := findIdxP(pIn, lenIn, a2)
  i0 := i1 + (i2 - i1)
  j1 := findIdxP(pIn, lenIn, b1)
  j2 := findIdxP(pIn, lenIn, b2)
  j0 := j1 - (j1 - j2)
  mem[pPair + 0] := i0
  mem[pPair + 1] := j0
  return 0
}

/-- Input of `lcBankCornerIdx`. -/
structure BankCornerIdxInput where
  bank : List ℕ
  a1 : ℕ
  a2 : ℕ
  b1 : ℕ
  b2 : ℕ
  old : List ℕ

/-- Specification of `lcBankCornerIdx`. -/
def lcBankCornerIdxSpec (w : ℕ) : Spec BankCornerIdxInput where
  pre := fun x args =>
    ⨆ (pIn : ℕ) (pPair : ℕ),
      ⌜args = [pIn, x.bank.length, x.a1, x.a2, x.b1, x.b2, pPair] ∧
        x.old.length = 2 ∧
        pIn + x.bank.length < 2 ^ w ∧ pPair + 2 < 2 ^ w ∧
        x.a1 < 2 ^ w ∧ x.a2 < 2 ^ w ∧ x.b1 < 2 ^ w ∧ x.b2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pIn x.bank * Assn.list pPair x.old
  post := fun x args ret =>
    ⨆ (pIn : ℕ) (pPair : ℕ),
      ⌜args = [pIn, x.bank.length, x.a1, x.a2, x.b1, x.b2, pPair] ∧ ret = 0⌝ *
      Assn.list pIn x.bank *
      Assn.list pPair [max (x.bank.idxOf x.a1) (x.bank.idxOf x.a2),
        min (x.bank.idxOf x.b1) (x.bank.idxOf x.b2)]

/-- Cost of `lcBankCornerIdx`: `O(|bank| + 1)`. -/
def lcBankCornerIdxCost (lenB : ℕ) : ℕ := 520 * lenB + 260

end

private theorem list_set_two (old : List ℕ) (h : old.length = 2) (x y : ℕ) :
    (old.set 0 x).set 1 y = [x, y] := by
  match old, h with
  | [_, _], _ => rfl

set_option maxHeartbeats 600000 in
public theorem lcBankCornerIdx_meets {w : ℕ} {p : Program} {fn findIdxP : ℕ}
    (hp : p.procs[fn]? = some (lcBankCornerIdx findIdxP))
    (hfi : Meets w p findIdxP ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length)) :
    Meets w p fn ((lcBankCornerIdxSpec w).withCost fun x _ => lcBankCornerIdxCost x.bank.length) := by
  sep_enter x with hold hpI hpP ha1 ha2 hb1 hb2 hw1
  rcases x with ⟨bank, a1, a2, b1, b2, old⟩
  dsimp only [lcBankCornerIdxCost] at *
  have hle1 : bank.idxOf a1 ≤ bank.length := List.idxOf_le_length
  have hle2 : bank.idxOf a2 ≤ bank.length := List.idxOf_le_length
  have hle3 : bank.idxOf b1 ≤ bank.length := List.idxOf_le_length
  have hle4 : bank.idxOf b2 ≤ bank.length := List.idxOf_le_length
  sep_step from (bank, a1)
  sep_step from (bank, a2)
  have hmax : bank.idxOf a1 + (bank.idxOf a2 - bank.idxOf a1) < 2 ^ w := by wr_omega
  sep_step; subst hi0
  sep_step from (bank, b1)
  sep_step from (bank, b2)
  sep_step; subst hj0
  sep_step
  sep_step
  rw [list_set_two old hold, nat_max_eq_add_sub, nat_min_eq_sub_sub]
  sep_run
  dsimp only [cropFindIdxCost]; wr_omega

/-! ## 2. `lcBankSegLen`: length of `lcBankSeg bank u v` -/

@[expose] public section

/-- Return `(lcBankSeg bank u v).length` in `O(|bank| + 1)` time. -/
wram_def lcBankSegLen (findIdxP : ℕ) (pBank, lenB, u, v) {
  iu := findIdxP(pBank, lenB, u)
  iv := findIdxP(pBank, lenB, v)
  if iv < iu {
    return iu - iv
  } else {
    return iv - iu
  }
}

/-- Specification of `lcBankSegLen`. -/
def lcBankSegLenSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (bank, u, v) args =>
    ⨆ (pBank : ℕ),
      ⌜args = [pBank, bank.length, u, v] ∧
        bank.idxOf u < bank.length ∧ bank.idxOf v < bank.length ∧
        pBank + bank.length < 2 ^ w ∧ u < 2 ^ w ∧ v < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pBank bank
  post := fun (bank, u, v) args ret =>
    ⨆ (pBank : ℕ),
      ⌜args = [pBank, bank.length, u, v] ∧ ret = (lcBankSeg bank u v).length⌝ *
      Assn.list pBank bank

/-- Cost of `lcBankSegLen`: `O(|bank| + 1)`. -/
def lcBankSegLenCost (lenB : ℕ) : ℕ := 260 * lenB + 120

end

public theorem lcBankSegLen_meets {w : ℕ} {p : Program} {fn findIdxP : ℕ}
    (hp : p.procs[fn]? = some (lcBankSegLen findIdxP))
    (hfi : Meets w p findIdxP ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length)) :
    Meets w p fn ((lcBankSegLenSpec w).withCost fun x _ => lcBankSegLenCost x.1.length) := by
  sep_enter ⟨bank, u, v⟩ with hu hv hpB huW hvW hw1
  dsimp only [lcBankSegLenCost]
  have hL := lcBankSeg_length_eq bank hu hv
  sep_step from (bank, u)
  sep_step from (bank, v)
  sep_step
  · have hret : bank.idxOf u - bank.idxOf v = (lcBankSeg bank u v).length := by
      rw [hL]; simp [hcond]
    sep_run
    dsimp only [cropFindIdxCost]; wr_omega
  · have hret : bank.idxOf v - bank.idxOf u = (lcBankSeg bank u v).length := by
      rw [hL]; simp [show ¬ bank.idxOf v < bank.idxOf u by wr_omega]
    sep_run
    dsimp only [cropFindIdxCost]; wr_omega

/-! ## 3. `lcCrossHostLists`: corners and six edge lists of `crosscapBandSkelDet` -/

@[expose] public section

/-- Input of `lcCrossHostLists`: inner boundaries, full boundaries, and the four chord node lists of
`letterCrossHostDet`, plus flat-buffer capacity `cap`. -/
structure CrossHostListsInput where
  inX : List ℕ
  inY : List ℕ
  Xb : List ℕ
  Yb_cap : List ℕ
  w1Nds : List ℕ
  w2Nds : List ℕ
  s1Nds : List ℕ
  s2Nds : List ℕ
  cap : ℕ

/-- The four corners `[c0, c1, c2, c3]` of `letterCrossHostDet`. -/
def lcCrossHostCorners (x : CrossHostListsInput) : List ℕ :=
  let iX0 := max (x.inX.idxOf (x.w2Nds.getD 0 0)) (x.inX.idxOf (x.s1Nds.getD 0 0))
  let iX1 := min (x.inX.idxOf (x.w1Nds.getLastD 0)) (x.inX.idxOf (x.s2Nds.getLastD 0))
  let iY0 := max (x.inY.idxOf (x.w2Nds.getLastD 0)) (x.inY.idxOf (x.s2Nds.getD 0 0))
  let iY1 := min (x.inY.idxOf (x.w1Nds.getD 0 0)) (x.inY.idxOf (x.s1Nds.getLastD 0))
  [x.inX.getD iX0 0, x.inX.getD iX1 0, x.inY.getD iY1 0, x.inY.getD iY0 0]

/-- The six edge-interior lists `[sX, sG1, sY, sG2, sR, sL]` of `letterCrossHostDet`. -/
def lcCrossHostEdgeLists (x : CrossHostListsInput) : List (List ℕ) :=
  let w1Start := x.w1Nds.getD 0 0; let w1End := x.w1Nds.getLastD 0
  let w2Start := x.w2Nds.getD 0 0; let w2End := x.w2Nds.getLastD 0
  let s1Start := x.s1Nds.getD 0 0; let s1End := x.s1Nds.getLastD 0
  let s2Start := x.s2Nds.getD 0 0; let s2End := x.s2Nds.getLastD 0
  let iX0 := max (x.inX.idxOf w2Start) (x.inX.idxOf s1Start)
  let iX1 := min (x.inX.idxOf w1End) (x.inX.idxOf s2End)
  let iY0 := max (x.inY.idxOf w2End) (x.inY.idxOf s2Start)
  let iY1 := min (x.inY.idxOf w1Start) (x.inY.idxOf s1End)
  let c0 := x.inX.getD iX0 0; let c1 := x.inX.getD iX1 0
  let c2 := x.inY.getD iY1 0; let c3 := x.inY.getD iY0 0
  let sX := (x.inX.drop (iX0 + 1)).take (iX1 - iX0 - 1)
  let sY := ((x.inY.drop (iY0 + 1)).take (iY1 - iY0 - 1)).reverse
  let sG1 := (lcBankSeg x.Xb c1 w1End ++ x.w1Nds.reverse.dropLast ++ lcBankSeg x.Yb_cap w1Start c2).tail
  let sG2 := (lcBankSeg x.Yb_cap c3 w2End ++ x.w2Nds.reverse.dropLast ++ lcBankSeg x.Xb w2Start c0).tail
  let sR := (lcBankSeg x.Xb c1 s2End ++ x.s2Nds.reverse.dropLast ++ lcBankSeg x.Yb_cap s2Start c3).tail
  let sL := (lcBankSeg x.Yb_cap c2 s1End ++ x.s1Nds.reverse.dropLast ++ lcBankSeg x.Xb s1Start c0).tail
  [sX, sG1, sY, sG2, sR, sL]

/-- Write the four corners `[c0, c1, c2, c3]` to `pCorners` and the six CSR edge-interior lists
`[sX, sG1, sY, sG2, sR, sL]` to `(pOffs, pFlat)`, using a 2-word scratch buffer `pPair`, and
return the total flat length. -/
wram_def lcCrossHostLists (cornerIdxP copyOffP copyRevOffP hostSideP : ℕ)
    (pInX, lenInX, pInY, lenInY, pXb, lenXb, pYb, lenYb,
     pW1, lenW1, pW2, lenW2, pS1, lenS1, pS2, lenS2,
     pPair, pCorners, pOffs, pFlat) {
  w1S := mem[pW1 + 0]
  w1E := mem[pW1 + (lenW1 - 1)]
  w2S := mem[pW2 + 0]
  w2E := mem[pW2 + (lenW2 - 1)]
  s1S := mem[pS1 + 0]
  s1E := mem[pS1 + (lenS1 - 1)]
  s2S := mem[pS2 + 0]
  s2E := mem[pS2 + (lenS2 - 1)]
  r := cornerIdxP(pInX, lenInX, w2S, s1S, w1E, s2E, pPair)
  iX0 := mem[pPair + 0]
  iX1 := mem[pPair + 1]
  r := cornerIdxP(pInY, lenInY, w2E, s2S, w1S, s1E, pPair)
  iY0 := mem[pPair + 0]
  iY1 := mem[pPair + 1]
  c0 := mem[pInX + iX0]
  c1 := mem[pInX + iX1]
  c2 := mem[pInY + iY1]
  c3 := mem[pInY + iY0]
  mem[pCorners + 0] := c0
  mem[pCorners + 1] := c1
  mem[pCorners + 2] := c2
  mem[pCorners + 3] := c3
  mem[pOffs + 0] := 0
  lX := iX1 - iX0 - 1
  r := copyOffP(pInX, iX0 + 1, pFlat, 0, lX)
  t1 := lX
  mem[pOffs + 1] := t1
  lG1 := hostSideP(pXb, lenXb, c1, pW1, lenW1, pYb, lenYb, c2, pFlat, t1)
  t2 := t1 + lG1
  mem[pOffs + 2] := t2
  lY := iY1 - iY0 - 1
  r := copyRevOffP(pInY, iY0 + 1, pFlat, t2, lY)
  t3 := t2 + lY
  mem[pOffs + 3] := t3
  lG2 := hostSideP(pYb, lenYb, c3, pW2, lenW2, pXb, lenXb, c0, pFlat, t3)
  t4 := t3 + lG2
  mem[pOffs + 4] := t4
  lR := hostSideP(pXb, lenXb, c1, pS2, lenS2, pYb, lenYb, c3, pFlat, t4)
  t5 := t4 + lR
  mem[pOffs + 5] := t5
  lL := hostSideP(pYb, lenYb, c2, pS1, lenS1, pXb, lenXb, c0, pFlat, t5)
  t6 := t5 + lL
  mem[pOffs + 6] := t6
  return t6
}

/-- Specification of `lcCrossHostLists`: writes `lcCrossHostCorners x` to `pCorners` and the CSR
representation of `lcCrossHostEdgeLists x` to `(pOffs, pFlat)`. -/
def lcCrossHostListsSpec (w : ℕ) : Spec CrossHostListsInput where
  pre := fun x args =>
    let w1S := x.w1Nds.getD 0 0; let w1E := x.w1Nds.getLastD 0
    let w2S := x.w2Nds.getD 0 0; let w2E := x.w2Nds.getLastD 0
    let s1S := x.s1Nds.getD 0 0; let s1E := x.s1Nds.getLastD 0
    let s2S := x.s2Nds.getD 0 0; let s2E := x.s2Nds.getLastD 0
    let iX0 := max (x.inX.idxOf w2S) (x.inX.idxOf s1S)
    let iX1 := min (x.inX.idxOf w1E) (x.inX.idxOf s2E)
    let iY0 := max (x.inY.idxOf w2E) (x.inY.idxOf s2S)
    let iY1 := min (x.inY.idxOf w1S) (x.inY.idxOf s1E)
    let c0 := x.inX.getD iX0 0; let c1 := x.inX.getD iX1 0
    let c2 := x.inY.getD iY1 0; let c3 := x.inY.getD iY0 0
    let edges := lcCrossHostEdgeLists x
    ⨆ (pInX : ℕ) (pInY : ℕ) (pXb : ℕ) (pYb : ℕ)
      (pW1 : ℕ) (pW2 : ℕ) (pS1 : ℕ) (pS2 : ℕ)
      (pPair : ℕ) (pCorners : ℕ) (pOffs : ℕ) (pFlat : ℕ),
      ⌜args = [pInX, x.inX.length, pInY, x.inY.length, pXb, x.Xb.length, pYb, x.Yb_cap.length,
          pW1, x.w1Nds.length, pW2, x.w2Nds.length, pS1, x.s1Nds.length, pS2, x.s2Nds.length,
          pPair, pCorners, pOffs, pFlat] ∧
        0 < x.w1Nds.length ∧ 0 < x.w2Nds.length ∧ 0 < x.s1Nds.length ∧ 0 < x.s2Nds.length ∧
        iX0 < x.inX.length ∧ iX1 < x.inX.length ∧ iY0 < x.inY.length ∧ iY1 < x.inY.length ∧
        x.Xb.idxOf c0 < x.Xb.length ∧ x.Xb.idxOf c1 < x.Xb.length ∧
        x.Xb.idxOf w1E < x.Xb.length ∧ x.Xb.idxOf w2S < x.Xb.length ∧
        x.Xb.idxOf s1S < x.Xb.length ∧ x.Xb.idxOf s2E < x.Xb.length ∧
        x.Yb_cap.idxOf c2 < x.Yb_cap.length ∧ x.Yb_cap.idxOf c3 < x.Yb_cap.length ∧
        x.Yb_cap.idxOf w1S < x.Yb_cap.length ∧ x.Yb_cap.idxOf w2E < x.Yb_cap.length ∧
        x.Yb_cap.idxOf s1E < x.Yb_cap.length ∧ x.Yb_cap.idxOf s2S < x.Yb_cap.length ∧
        edges.flatten.length + 1 ≤ x.cap ∧
        pInX + x.inX.length < 2 ^ w ∧ pInY + x.inY.length < 2 ^ w ∧
        pXb + x.Xb.length < 2 ^ w ∧ pYb + x.Yb_cap.length < 2 ^ w ∧
        pW1 + x.w1Nds.length < 2 ^ w ∧ pW2 + x.w2Nds.length < 2 ^ w ∧
        pS1 + x.s1Nds.length < 2 ^ w ∧ pS2 + x.s2Nds.length < 2 ^ w ∧
        pPair + 2 < 2 ^ w ∧ pCorners + 4 < 2 ^ w ∧ pOffs + 7 < 2 ^ w ∧
        pFlat + x.cap < 2 ^ w ∧ 6 < 2 ^ w⌝ *
      Assn.list pInX x.inX * Assn.list pInY x.inY * Assn.list pXb x.Xb * Assn.list pYb x.Yb_cap *
      Assn.list pW1 x.w1Nds * Assn.list pW2 x.w2Nds * Assn.list pS1 x.s1Nds * Assn.list pS2 x.s2Nds *
      Assn.free pPair 2 * Assn.free pCorners 4 * Assn.free pOffs 7 * Assn.free pFlat x.cap
  post := fun x args ret =>
    let edges := lcCrossHostEdgeLists x
    ⨆ (pInX : ℕ) (pInY : ℕ) (pXb : ℕ) (pYb : ℕ)
      (pW1 : ℕ) (pW2 : ℕ) (pS1 : ℕ) (pS2 : ℕ)
      (pPair : ℕ) (pCorners : ℕ) (pOffs : ℕ) (pFlat : ℕ) (pairEnd : List ℕ),
      ⌜args = [pInX, x.inX.length, pInY, x.inY.length, pXb, x.Xb.length, pYb, x.Yb_cap.length,
          pW1, x.w1Nds.length, pW2, x.w2Nds.length, pS1, x.s1Nds.length, pS2, x.s2Nds.length,
          pPair, pCorners, pOffs, pFlat] ∧
        ret = edges.flatten.length ∧ pairEnd.length = 2⌝ *
      Assn.list pInX x.inX * Assn.list pInY x.inY * Assn.list pXb x.Xb * Assn.list pYb x.Yb_cap *
      Assn.list pW1 x.w1Nds * Assn.list pW2 x.w2Nds * Assn.list pS1 x.s1Nds * Assn.list pS2 x.s2Nds *
      Assn.list pPair pairEnd *
      Assn.list pCorners (lcCrossHostCorners x) *
      Assn.list pOffs (csrListOffs edges) *
      Assn.list pFlat (edges.flatten ++ List.replicate (x.cap - edges.flatten.length) 0)

/-- Cost of `lcCrossHostLists`: linear in all boundary and chord-node list lengths. -/
def lcCrossHostListsCost (x : CrossHostListsInput) : ℕ :=
  600 * x.inX.length + 600 * x.inY.length + 1700 * x.Xb.length + 1700 * x.Yb_cap.length +
    150 * (x.w1Nds.length + x.w2Nds.length + x.s1Nds.length + x.s2Nds.length) + 3200

end

private theorem raw_le_side_add_one (b1 : List ℕ) (u : ℕ) (nds b2 : List ℕ) (v : ℕ) :
    (lcBankSeg b1 u (nds.getLastD 0)).length + (nds.length - 1) +
      (lcBankSeg b2 (nds.getD 0 0) v).length ≤ (lcHostSide b1 u nds b2 v).length + 1 := by
  unfold lcHostSide
  rw [reverse_dropLast_eq_drop_one_reverse]
  simp; wr_omega

private lemma crossHostLists_credit_ok (nX nY nXb nYb nW1 nW2 nS1 nS2 iX0 iX1 iY0 iY1 : ℕ)
    (h1 : iX1 < nX) (h2 : iY1 < nY) :
    (0 : ℤ) ≤ ↑(600 * nX + 600 * nY + 1700 * nXb + 1700 * nYb +
        150 * (nW1 + nW2 + nS1 + nS2) + 3200) -
      56 - ↑(520 * nX + 260) - 21 - ↑(520 * nY + 260) - 82 -
      ↑(45 * (iX1 - iX0 - 1) + 20) - 18 - ↑(400 * nXb + 140 * nW1 + 400 * nYb + 500) -
      30 - ↑(60 * (iY1 - iY0 - 1) + 25) - 20 - ↑(400 * nYb + 140 * nW2 + 400 * nXb + 500) -
      23 - ↑(400 * nXb + 140 * nS2 + 400 * nYb + 500) - 23 -
      ↑(400 * nYb + 140 * nS1 + 400 * nXb + 500) - 25 := by wr_omega

set_option maxHeartbeats 1600000 in
public theorem lcCrossHostLists_meets {w : ℕ} {p : Program}
    {fn cornerIdxP copyOffP copyRevOffP hostSideP : ℕ}
    (hp : p.procs[fn]? = some (lcCrossHostLists cornerIdxP copyOffP copyRevOffP hostSideP))
    (hci : Meets w p cornerIdxP ((lcBankCornerIdxSpec w).withCost fun x _ =>
      lcBankCornerIdxCost x.bank.length))
    (hcp : Meets w p copyOffP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20))
    (hcr : Meets w p copyRevOffP ((lcCopyRevOffSpec w).withCost fun x _ => lcCopyRevOffCost x.2.2.1))
    (hhs : Meets w p hostSideP ((lcWriteHostSideSpec w).withCost fun x _ =>
      lcWriteHostSideCost x.bank1.length x.nds.length x.bank2.length)) :
    Meets w p fn ((lcCrossHostListsSpec w).withCost fun x _ => lcCrossHostListsCost x) := by
  sep_enter x with hw1 hw2 hs1 hs2 hiX0 hiX1 hiY0 hiY1 hXc0 hXc1 hXw1 hXw2 hXs1 hXs2
    hYc2 hYc3 hYw1 hYw2 hYs1 hYs2 hcap hpIX hpIY hpXb hpYb hpW1 hpW2 hpS1 hpS2 hpP hpC hpO hpF hw6
  rcases x with ⟨inX, inY, Xb, Yb, w1, w2, s1, s2, cap⟩
  dsimp only [lcCrossHostListsCost] at *
  have hw1S : w1[0]'(by wr_omega) = w1.getD 0 0 := (List.getD_eq_getElem w1 0 (by wr_omega)).symm
  have hw1E : w1[w1.length - 1]'(by wr_omega) = w1.getLastD 0 := (getLastD_eq_getElem_sub_one hw1).symm
  have hw2S : w2[0]'(by wr_omega) = w2.getD 0 0 := (List.getD_eq_getElem w2 0 (by wr_omega)).symm
  have hw2E : w2[w2.length - 1]'(by wr_omega) = w2.getLastD 0 := (getLastD_eq_getElem_sub_one hw2).symm
  have hs1S : s1[0]'(by wr_omega) = s1.getD 0 0 := (List.getD_eq_getElem s1 0 (by wr_omega)).symm
  have hs1E : s1[s1.length - 1]'(by wr_omega) = s1.getLastD 0 := (getLastD_eq_getElem_sub_one hs1).symm
  have hs2S : s2[0]'(by wr_omega) = s2.getD 0 0 := (List.getD_eq_getElem s2 0 (by wr_omega)).symm
  have hs2E : s2[s2.length - 1]'(by wr_omega) = s2.getLastD 0 := (getLastD_eq_getElem_sub_one hs2).symm
  wr_set iX0 := max (inX.idxOf (w2.getD 0 0)) (inX.idxOf (s1.getD 0 0)) with hiX0_def
  wr_set iX1 := min (inX.idxOf (w1.getLastD 0)) (inX.idxOf (s2.getLastD 0)) with hiX1_def
  wr_set iY0 := max (inY.idxOf (w2.getLastD 0)) (inY.idxOf (s2.getD 0 0)) with hiY0_def
  wr_set iY1 := min (inY.idxOf (w1.getD 0 0)) (inY.idxOf (s1.getLastD 0)) with hiY1_def
  wr_set c0 := inX.getD iX0 0 with hc0_def
  wr_set c1 := inX.getD iX1 0 with hc1_def
  wr_set c2 := inY.getD iY1 0 with hc2_def
  wr_set c3 := inY.getD iY0 0 with hc3_def
  wr_set sX := (inX.drop (iX0 + 1)).take (iX1 - iX0 - 1) with hsX_def
  wr_set sG1 := lcHostSide Xb c1 w1 Yb c2 with hsG1_def
  wr_set sY := ((inY.drop (iY0 + 1)).take (iY1 - iY0 - 1)).reverse with hsY_def
  wr_set sG2 := lcHostSide Yb c3 w2 Xb c0 with hsG2_def
  wr_set sR := lcHostSide Xb c1 s2 Yb c3 with hsR_def
  wr_set sL := lcHostSide Yb c2 s1 Xb c0 with hsL_def
  have hEdgesEq : lcCrossHostEdgeLists ⟨inX, inY, Xb, Yb, w1, w2, s1, s2, cap⟩ =
      [sX, sG1, sY, sG2, sR, sL] := rfl
  have hCornEq : lcCrossHostCorners ⟨inX, inY, Xb, Yb, w1, w2, s1, s2, cap⟩ =
      [c0, c1, c2, c3] := rfl
  have hflatL : [sX, sG1, sY, sG2, sR, sL].flatten.length =
      sX.length + sG1.length + sY.length + sG2.length + sR.length + sL.length := by
    simp; wr_omega
  rw [hEdgesEq, hflatL] at hcap
  have hsXL : sX.length = iX1 - iX0 - 1 := by simp [sX]; wr_omega
  have hsYL : sY.length = iY1 - iY0 - 1 := by simp [sY]; wr_omega
  have hraw1 := raw_le_side_add_one Xb c1 w1 Yb c2
  have hraw2 := raw_le_side_add_one Yb c3 w2 Xb c0
  have hraw3 := raw_le_side_add_one Xb c1 s2 Yb c3
  have hraw4 := raw_le_side_add_one Yb c2 s1 Xb c0
  rw [← hsG1_def] at hraw1; rw [← hsG2_def] at hraw2
  rw [← hsR_def] at hraw3; rw [← hsL_def] at hraw4
  have hc0g : inX[iX0]'(by wr_omega) = c0 := (List.getD_eq_getElem inX 0 hiX0).symm
  have hc1g : inX[iX1]'(by wr_omega) = c1 := (List.getD_eq_getElem inX 0 hiX1).symm
  have hc2g : inY[iY1]'(by wr_omega) = c2 := (List.getD_eq_getElem inY 0 hiY1).symm
  have hc3g : inY[iY0]'(by wr_omega) = c3 := (List.getD_eq_getElem inY 0 hiY0).symm
  have hsXcopy : (List.replicate cap 0).take 0 ++ (inX.drop (iX0 + 1)).take (iX1 - iX0 - 1) ++
      (List.replicate cap 0).drop (0 + (iX1 - iX0 - 1)) =
      sX ++ List.replicate (cap - sX.length) 0 := by
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, ← hsX_def, hsXL]
  have hsYcopy : ((sX ++ sG1) ++ List.replicate (cap - sX.length - sG1.length) 0).take
      (sX.length + sG1.length) ++ ((inY.drop (iY0 + 1)).take (iY1 - iY0 - 1)).reverse ++
      ((sX ++ sG1) ++ List.replicate (cap - sX.length - sG1.length) 0).drop
        (sX.length + sG1.length + (iY1 - iY0 - 1)) =
      ((sX ++ sG1) ++ sY) ++ List.replicate (cap - sX.length - sG1.length - sY.length) 0 := by
    rw [← hsY_def]
    exact glue_copy_after_of (sX ++ sG1) sY (by simp) hsYL.symm
  have hflatEq : ((((sX ++ sG1) ++ sY) ++ sG2) ++ sR) ++ sL =
      [sX, sG1, sY, sG2, sR, sL].flatten := by simp [List.append_assoc]
  have hsubEq : cap - sX.length - sG1.length - sY.length - sG2.length - sR.length - sL.length =
      cap - [sX, sG1, sY, sG2, sR, sL].flatten.length := by rw [hflatL]; wr_omega
  clear_value iX0 iX1 iY0 iY1 c0 c1 c2 c3 sX sG1 sY sG2 sR sL
  generalize hPost : (fun (o : Outcome) (_ : Regs) =>
      ((lcCrossHostListsSpec w).withCost fun x _ => lcCrossHostListsCost x).post
        ⟨inX, inY, Xb, Yb, w1, w2, s1, s2, cap⟩
        [pInX, inX.length, pInY, inY.length, pXb, Xb.length, pYb, Yb.length,
         pW1, w1.length, pW2, w2.length, pS1, s1.length, pS2, s2.length,
         pPair, pCorners, pOffs, pFlat] o.value) = postFn
  sep_apply (show Assn.free pPair 2 = Assn.list pPair [0, 0] from rfl)
  sep_apply (show Assn.free pCorners 4 = Assn.list pCorners [0, 0, 0, 0] from rfl)
  sep_apply (show Assn.free pOffs 7 = Assn.list pOffs [0, 0, 0, 0, 0, 0, 0] from rfl)
  sep_apply (show Assn.free pFlat cap = Assn.list pFlat (List.replicate cap 0) from rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hw1E' : w1E = w1.getLastD 0 := hw1E_1.trans hw1E
  have hw2E' : w2E = w2.getLastD 0 := hw2E_1.trans hw2E
  have hs1E' : s1E = s1.getLastD 0 := hs1E_1.trans hs1E
  have hs2E' : s2E = s2.getLastD 0 := hs2E_1.trans hs2E
  sep_step from ⟨inX, w2.getD 0 0, s1.getD 0 0, w1.getLastD 0, s2.getLastD 0, [0, 0]⟩
  rw [← hiX0_def, ← hiX1_def]
  sep_step; sep_step
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hiX0_1 hiX1_1
  subst iX0_1 iX1_1
  sep_step from ⟨inY, w2.getLastD 0, s2.getD 0 0, w1.getD 0 0, s1.getLastD 0, [iX0, iX1]⟩
  rw [← hiY0_def, ← hiY1_def]
  sep_step; sep_step
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hiY0_1 hiY1_1
  subst iY0_1 iY1_1
  clear hci hiX0_def hiX1_def hiY0_def hiY1_def hw1S hw1E hw2S hw2E hs1S hs1E hs2S hs2E
    hw1E_1 hw2E_1 hs1E_1 hs2E_1 hw1E' hw2E' hs1E' hs2E'
  sep_step; sep_step; sep_step; sep_step
  rw [hc0g, hc1g, hc2g, hc3g]
  clear hc0g hc1g hc2g hc3g hc0_def hc1_def hc2_def hc3_def
  sep_step; sep_step; sep_step; sep_step
  sep_step
  sep_step; subst hlX
  sep_step from (inX, iX0 + 1, iX1 - iX0 - 1, List.replicate cap 0, 0)
  rw [hsXcopy]
  clear hcp hsXcopy hsX_def
  sep_step; sep_step
  have h1_rm : (lcBankSeg Xb c1 (w1.getLastD 0)).length + (w1.length - 1) +
      (lcBankSeg Yb (w1.getD 0 0) c2).length ≤ cap - sX.length := by wr_omega
  have h1_off : iX1 - iX0 - 1 = sX.length := hsXL.symm
  sep_step from ⟨Xb, c1, w1, Yb, c2, sX, cap - sX.length⟩
  rw [← hsG1_def] at hlG1 ⊢; subst hlG1
  clear h1_rm h1_off hraw1 hsG1_def
  sep_step; sep_step
  sep_step; subst hlY
  have h2_off : iX1 - iX0 - 1 + sG1.length = sX.length + sG1.length := by wr_omega
  have h2_fit : sX.length + sG1.length + (iY1 - iY0 - 1) ≤
      ((sX ++ sG1) ++ List.replicate (cap - sX.length - sG1.length) 0).length := by simp; wr_omega
  sep_step from (inY, iY0 + 1, iY1 - iY0 - 1,
    (sX ++ sG1) ++ List.replicate (cap - sX.length - sG1.length) 0, sX.length + sG1.length)
  rw [hsYcopy]
  clear hcr hsYcopy hsY_def h2_off h2_fit
  sep_step; sep_step
  have h3_rm : (lcBankSeg Yb c3 (w2.getLastD 0)).length + (w2.length - 1) +
      (lcBankSeg Xb (w2.getD 0 0) c0).length ≤ cap - sX.length - sG1.length - sY.length := by wr_omega
  have h3_off : iX1 - iX0 - 1 + sG1.length + (iY1 - iY0 - 1) = ((sX ++ sG1) ++ sY).length := by
    simp; wr_omega
  sep_step from ⟨Yb, c3, w2, Xb, c0, (sX ++ sG1) ++ sY,
    cap - sX.length - sG1.length - sY.length⟩
  rw [← hsG2_def] at hlG2 ⊢; subst hlG2
  clear h3_rm h3_off hraw2 hsG2_def
  sep_step; sep_step
  have h4_rm : (lcBankSeg Xb c1 (s2.getLastD 0)).length + (s2.length - 1) +
      (lcBankSeg Yb (s2.getD 0 0) c3).length ≤
      cap - sX.length - sG1.length - sY.length - sG2.length := by wr_omega
  have h4_off : iX1 - iX0 - 1 + sG1.length + (iY1 - iY0 - 1) + sG2.length =
      (((sX ++ sG1) ++ sY) ++ sG2).length := by simp; wr_omega
  sep_step from ⟨Xb, c1, s2, Yb, c3, ((sX ++ sG1) ++ sY) ++ sG2,
    cap - sX.length - sG1.length - sY.length - sG2.length⟩
  rw [← hsR_def] at hlR ⊢; subst hlR
  clear h4_rm h4_off hraw3 hsR_def
  sep_step; sep_step
  have h5_rm : (lcBankSeg Yb c2 (s1.getLastD 0)).length + (s1.length - 1) +
      (lcBankSeg Xb (s1.getD 0 0) c0).length ≤
      cap - sX.length - sG1.length - sY.length - sG2.length - sR.length := by wr_omega
  have h5_off : iX1 - iX0 - 1 + sG1.length + (iY1 - iY0 - 1) + sG2.length + sR.length =
      ((((sX ++ sG1) ++ sY) ++ sG2) ++ sR).length := by simp; wr_omega
  sep_step from ⟨Yb, c2, s1, Xb, c0, (((sX ++ sG1) ++ sY) ++ sG2) ++ sR,
    cap - sX.length - sG1.length - sY.length - sG2.length - sR.length⟩
  rw [← hsL_def] at hlL ⊢; subst hlL
  clear hhs h5_rm h5_off hraw4 hsL_def
  sep_step; sep_step
  dsimp only [List.set]
  have hoffsEq : [0, t1, t2, t3, t4, t5, t6] = csrListOffs [sX, sG1, sY, sG2, sR, sL] := by
    rw [csrListOffs_six]
    simp only [List.cons.injEq, and_true]
    refine ⟨trivial, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
  have hretEq : t6 =
      (lcCrossHostEdgeLists ⟨inX, inY, Xb, Yb, w1, w2, s1, s2, cap⟩).flatten.length := by
    rw [hEdgesEq, hflatL]; wr_omega
  rw [hflatEq, hsubEq, hoffsEq, ← hEdgesEq, ← hCornEq]
  subst hPost
  dsimp only [lcBankCornerIdxCost, lcCopyRevOffCost, lcWriteHostSideCost]
  sep_step

/-! ## 4. `lcCrossHostFlags`: paste flags `[xA, xR, xN]` of `letterCrossHostDet` -/

@[expose] public section

/-- Input of `lcCrossHostFlags`: boundary `Xb`, chord starts `w2Start`, `s1Start`, corners
`c0, c1, c3`, the six edge lists (in CSR form, for `sR`), and the three peeled maps with their
boundary flags. -/
structure CrossHostFlagsInput where
  Xb : List ℕ
  w2Start : ℕ
  s1Start : ℕ
  c0 : ℕ
  c1 : ℕ
  c3 : ℕ
  sR : List ℕ
  edgesFlat : List ℕ
  edgesOffs : List ℕ
  farA : NodeMap
  capA : ℕ
  farA_bdry : Fin farA.F
  farR : NodeMap
  capR : ℕ
  farR_bdry : Fin farR.F
  nearM : NodeMap
  capN : ℕ
  fOut_near : Fin nearM.F

/-- Write `[xA, xR, xN]` of `letterCrossHostDet` into `pFlags[0..2]` and return `0`. -/
wram_def lcCrossHostFlags (segLenP facePowP alignFlagP : ℕ)
    (pXb, lenXb, w2Start, s1Start, c0, c1, c3, pFlat, pOffs,
     pAT0, pAT1, bdryA, pRT0, pRT1, bdryR, pNT0, pNT1, pNLb, nearF, fOutNear, pFlags) {
  rA := segLenP(pXb, lenXb, w2Start, c0)
  xA := facePowP(pAT0, pAT1, bdryA, rA)
  rR := segLenP(pXb, lenXb, s1Start, c0)
  xR := facePowP(pRT0, pRT1, bdryR, rR)
  o4 := mem[pOffs + 4]
  o5 := mem[pOffs + 5]
  if o4 == o5 {
    nextN := c3
  } else {
    nextN := mem[pFlat + o4]
  }
  xN := alignFlagP(pNT0, pNT1, pNLb, nearF, fOutNear, c1, nextN)
  mem[pFlags + 0] := xA
  mem[pFlags + 1] := xR
  mem[pFlags + 2] := xN
  return 0
}

/-- Specification of `lcCrossHostFlags`: writes `[xA, xR, xN]` to `pFlags`. -/
def lcCrossHostFlagsSpec (w : ℕ) : Spec CrossHostFlagsInput where
  pre := fun x args =>
    ⨆ (pXb : ℕ) (pFlat : ℕ) (pOffs : ℕ)
      (pAT0 : ℕ) (pAT1 : ℕ) (pRT0 : ℕ) (pRT1 : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNLb : ℕ) (pFlags : ℕ),
      ⌜args = [pXb, x.Xb.length, x.w2Start, x.s1Start, x.c0, x.c1, x.c3, pFlat, pOffs,
          pAT0, pAT1, x.farA_bdry.1, pRT0, pRT1, x.farR_bdry.1,
          pNT0, pNT1, pNLb, x.nearM.F, x.fOut_near.1, pFlags] ∧
        x.Xb.idxOf x.w2Start < x.Xb.length ∧ x.Xb.idxOf x.s1Start < x.Xb.length ∧
        x.Xb.idxOf x.c0 < x.Xb.length ∧
        x.edgesOffs.length = 7 ∧
        (x.edgesFlat.drop (x.edgesOffs.getD 4 0)).take
          (x.edgesOffs.getD 5 0 - x.edgesOffs.getD 4 0) = x.sR ∧
        x.edgesOffs.getD 4 0 ≤ x.edgesOffs.getD 5 0 ∧
        x.edgesOffs.getD 5 0 ≤ x.edgesFlat.length ∧
        x.farA.F ≤ x.capA ∧ x.farR.F ≤ x.capR ∧ x.nearM.F ≤ x.capN ∧
        pXb + x.Xb.length < 2 ^ w ∧ pFlat + x.edgesFlat.length < 2 ^ w ∧ pOffs + 7 < 2 ^ w ∧
        pAT0 + x.capA < 2 ^ w ∧ pAT1 + x.capA < 2 ^ w ∧
        pRT0 + x.capR < 2 ^ w ∧ pRT1 + x.capR < 2 ^ w ∧
        pNT0 + x.capN < 2 ^ w ∧ pNT1 + x.capN < 2 ^ w ∧ pNLb + x.capN < 2 ^ w ∧
        pFlags + 3 < 2 ^ w ∧
        x.w2Start < 2 ^ w ∧ x.s1Start < 2 ^ w ∧ x.c0 < 2 ^ w ∧
        x.c1 + 1 < 2 ^ w ∧ x.c3 + 1 < 2 ^ w ∧ ((x.sR ++ [x.c3]).headD 0) + 1 < 2 ^ w ∧
        5 < 2 ^ w⌝ *
      Assn.list pXb x.Xb * Assn.list pFlat x.edgesFlat * Assn.list pOffs x.edgesOffs *
      Assn.list pAT0 (tab x.capA x.farA.t0N) * Assn.list pAT1 (tab x.capA x.farA.t1N) *
      Assn.list pRT0 (tab x.capR x.farR.t0N) * Assn.list pRT1 (tab x.capR x.farR.t1N) *
      Assn.list pNT0 (tab x.capN x.nearM.t0N) * Assn.list pNT1 (tab x.capN x.nearM.t1N) *
      Assn.list pNLb (tab x.capN x.nearM.labN) * Assn.free pFlags 3
  post := fun x args ret =>
    let rA := (lcBankSeg x.Xb x.w2Start x.c0).length
    let rR := (lcBankSeg x.Xb x.s1Start x.c0).length
    let xA := (x.farA.faceStep^[rA] x.farA_bdry).1
    let xR := (x.farR.faceStep^[rR] x.farR_bdry).1
    let xN := lcAlignFlag x.nearM x.fOut_near x.c1 ((x.sR ++ [x.c3]).headD 0)
    ⨆ (pXb : ℕ) (pFlat : ℕ) (pOffs : ℕ)
      (pAT0 : ℕ) (pAT1 : ℕ) (pRT0 : ℕ) (pRT1 : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNLb : ℕ) (pFlags : ℕ),
      ⌜args = [pXb, x.Xb.length, x.w2Start, x.s1Start, x.c0, x.c1, x.c3, pFlat, pOffs,
          pAT0, pAT1, x.farA_bdry.1, pRT0, pRT1, x.farR_bdry.1,
          pNT0, pNT1, pNLb, x.nearM.F, x.fOut_near.1, pFlags] ∧ ret = 0⌝ *
      Assn.list pXb x.Xb * Assn.list pFlat x.edgesFlat * Assn.list pOffs x.edgesOffs *
      Assn.list pAT0 (tab x.capA x.farA.t0N) * Assn.list pAT1 (tab x.capA x.farA.t1N) *
      Assn.list pRT0 (tab x.capR x.farR.t0N) * Assn.list pRT1 (tab x.capR x.farR.t1N) *
      Assn.list pNT0 (tab x.capN x.nearM.t0N) * Assn.list pNT1 (tab x.capN x.nearM.t1N) *
      Assn.list pNLb (tab x.capN x.nearM.labN) * Assn.list pFlags [xA, xR, xN]

/-- Cost of `lcCrossHostFlags`: `O(|Xb| + nearM.F + 1)`. -/
def lcCrossHostFlagsCost (lenXb nearF : ℕ) : ℕ := 650 * lenXb + 170 * nearF + 460

end

set_option maxHeartbeats 800000 in
public theorem lcCrossHostFlags_meets {w : ℕ} {p : Program} {fn segLenP facePowP alignFlagP : ℕ}
    (hp : p.procs[fn]? = some (lcCrossHostFlags segLenP facePowP alignFlagP))
    (hsl : Meets w p segLenP ((lcBankSegLenSpec w).withCost fun x _ => lcBankSegLenCost x.1.length))
    (hfp : Meets w p facePowP ((lcFaceStepPowSpec w).withCost fun x _ => lcFaceStepPowCost x.2.2.2))
    (haf : Meets w p alignFlagP ((lcAlignFlagProcSpec w).withCost fun x _ =>
      lcAlignFlagProcCost x.1.F)) :
    Meets w p fn ((lcCrossHostFlagsSpec w).withCost fun x _ =>
      lcCrossHostFlagsCost x.Xb.length x.nearM.F) := by
  sep_enter x with hw2 hs1 hc0 hoL hsR ho45 ho5F hcA hcR hcN hpXb hpFl hpOf hpA0 hpA1 hpR0 hpR1
    hpN0 hpN1 hpNL hpF hw2W hs1W hc0W hc1W hc3W hnxW hw5
  rcases x with ⟨Xb, w2Start, s1Start, c0, c1, c3, sR, edgesFlat, edgesOffs,
    farA, capA, farA_bdry, farR, capR, farR_bdry, nearM, capN, fOut_near⟩
  dsimp only [lcCrossHostFlagsCost] at *
  have hrAL : (lcBankSeg Xb w2Start c0).length ≤ Xb.length := lcBankSeg_length_le _ _ _
  have hrRL : (lcBankSeg Xb s1Start c0).length ≤ Xb.length := lcBankSeg_length_le _ _ _
  sep_apply (show Assn.free pFlags 3 = Assn.list pFlags [0, 0, 0] from rfl)
  sep_step from (Xb, w2Start, c0)
  sep_step from ⟨farA, capA, farA_bdry, (lcBankSeg Xb w2Start c0).length⟩
  subst hxA
  sep_step from (Xb, s1Start, c0)
  sep_step from ⟨farR, capR, farR_bdry, (lcBankSeg Xb s1Start c0).length⟩
  subst hxR
  have ho4g : edgesOffs[4]'(by wr_omega) = edgesOffs.getD 4 0 :=
    (List.getD_eq_getElem edgesOffs 0 (by wr_omega)).symm
  have ho5g : edgesOffs[5]'(by wr_omega) = edgesOffs.getD 5 0 :=
    (List.getD_eq_getElem edgesOffs 0 (by wr_omega)).symm
  sep_step
  sep_step
  sep_step
  · have hdiff0 : edgesOffs.getD 5 0 - edgesOffs.getD 4 0 = 0 := by rw [← ho4g, ← ho5g]; wr_omega
    have hsRnil : sR = [] := by rw [← hsR, hdiff0]; rfl
    have hhd : c3 = (sR ++ [c3]).headD 0 := by rw [hsRnil]; rfl
    sep_step
    sep_step from ⟨nearM, capN, fOut_near, c1, (sR ++ [c3]).headD 0⟩
    subst hxN
    sep_step; sep_step; sep_step
    dsimp only [List.set, lcBankSegLenCost, lcFaceStepPowCost, lcAlignFlagProcCost]
    sep_run
  · have hlt : edgesOffs.getD 4 0 < edgesOffs.getD 5 0 := by rw [← ho4g, ← ho5g]; wr_omega
    have hhd : edgesFlat[edgesOffs.getD 4 0]'(by wr_omega) = (sR ++ [c3]).headD 0 := by
      have hsRpos : 0 < sR.length := by rw [← hsR, List.length_take, List.length_drop]; wr_omega
      have h0 : sR[0]'hsRpos = edgesFlat[edgesOffs.getD 4 0]'(by wr_omega) := by
        have := congrArg (fun l => l.getD 0 0) hsR
        have htkpos : 0 < ((edgesFlat.drop (edgesOffs.getD 4 0)).take
            (edgesOffs.getD 5 0 - edgesOffs.getD 4 0)).length := by
          rw [List.length_take, List.length_drop]; wr_omega
        rw [List.getD_eq_getElem sR 0 hsRpos, List.getD_eq_getElem _ 0 htkpos,
          List.getElem_take, List.getElem_drop] at this
        simp only [Nat.add_zero] at this
        exact this.symm
      rw [← h0]
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hsRpos) with ⟨a, as, hs⟩
      simp [hs]
    sep_step
    have hnx : nextN = (sR ++ [c3]).headD 0 := by
      rw [hnextN]; convert hhd using 2
    sep_step from ⟨nearM, capN, fOut_near, c1, (sR ++ [c3]).headD 0⟩
    subst hxN
    sep_step; sep_step; sep_step
    dsimp only [List.set, lcBankSegLenCost, lcFaceStepPowCost, lcAlignFlagProcCost]
    sep_run

end MinorDecomp
