/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDefs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Size Reader and Chord Endpoint Extractor (`BandAlgoLetterHandleRunHostSize`)

Small Stage (e) helper procedures:
1. `lhRunHostReadSizeA`, `lhRunHostReadSizeB`, `lhRunHostReadSizeC`, and `lhRunHostReadSize`
   (3 calls): read the Stage (a)–(d) descriptors in `O(1)` time and return `lhRunHostSize idx st`.
2. `lhRunHostEnds4`: extracts `[first, last]` from four chord node lists into `pEnds[0..7]`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. `lhRunHostReadSizeA`, `lhRunHostReadSizeB`, `lhRunHostReadSizeC`, `lhRunHostReadSize` -/

@[expose] public section

def lhRunHostSizeValA (dRcA dRcB dRfA dRfRA dRfRB dSp : List ℕ) : ℕ :=
  dRfA.getD 0 0 + dRfRA.getD 0 0 + dRfRB.getD 0 0 + dSp.getD 12 0 +
  dSp.getD 0 0 + dSp.getD 1 0 + dSp.getD 2 0 +
  dSp.getD 3 0 + dSp.getD 4 0 + dSp.getD 5 0 + dSp.getD 6 0 +
  dRcA.getD 9 0 + dRcB.getD 9 0 + dRcA.getD 11 0 + dRcB.getD 11 0

def lhRunHostSizeValB (dCh : List ℕ) : ℕ :=
  ((List.range 8).map fun j => dCh.getD (6 * j + 2) 0 + dCh.getD (6 * j + 3) 0).sum

def lhRunHostSizeValC (dCr dRcA dRcB dSp : List ℕ) : ℕ :=
  dCr.getD 9 0 + dCr.getD 20 0 + dCr.getD 21 0 + dCr.getD 22 0 +
  dRcA.getD 4 0 + dRcA.getD 13 0 + dRcA.getD 14 0 + dRcA.getD 15 0 +
  dRcB.getD 4 0 + dRcB.getD 13 0 + dRcB.getD 14 0 + dRcB.getD 15 0 +
  dSp.getD 15 0 + dSp.getD 16 0 + dSp.getD 17 0 + dSp.getD 18 0 +
  dSp.getD 19 0 + 1

def lhRunHostReadSizeVal (dCr dRcA dRcB dRfA dRfRA dRfRB dSp dCh : List ℕ) : ℕ :=
  lhRunHostSizeValA dRcA dRcB dRfA dRfRA dRfRB dSp +
  lhRunHostSizeValB dCh +
  lhRunHostSizeValC dCr dRcA dRcB dSp

wram_def lhRunHostReadSizeA (pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD) {
  s := mem[pRfAD + 0] + mem[pRfRAD + 0] + mem[pRfRBD + 0] + mem[pSpD + 12]
  s := s + mem[pSpD + 0] + mem[pSpD + 1] + mem[pSpD + 2] + mem[pSpD + 3]
  s := s + mem[pSpD + 4] + mem[pSpD + 5] + mem[pSpD + 6]
  s := s + mem[pRcAD + 9] + mem[pRcBD + 9] + mem[pRcAD + 11] + mem[pRcBD + 11]
  return s
}

structure LhRunHostSizeAIn where
  dRcA : List ℕ
  dRcB : List ℕ
  dRfA : List ℕ
  dRfRA : List ℕ
  dRfRB : List ℕ
  dSp : List ℕ

def lhRunHostReadSizeASpec (w : ℕ) : Spec LhRunHostSizeAIn where
  pre := fun x args =>
    ⨆ (pRcAD : ℕ) (pRcBD : ℕ) (pRfAD : ℕ) (pRfRAD : ℕ) (pRfRBD : ℕ) (pSpD : ℕ),
      ⌜args = [pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD] ∧
        12 ≤ x.dRcA.length ∧ 12 ≤ x.dRcB.length ∧
        1 ≤ x.dRfA.length ∧ 1 ≤ x.dRfRA.length ∧ 1 ≤ x.dRfRB.length ∧
        13 ≤ x.dSp.length ∧
        pRcAD + x.dRcA.length < 2 ^ w ∧ pRcBD + x.dRcB.length < 2 ^ w ∧
        pRfAD + x.dRfA.length < 2 ^ w ∧ pRfRAD + x.dRfRA.length < 2 ^ w ∧
        pRfRBD + x.dRfRB.length < 2 ^ w ∧ pSpD + x.dSp.length < 2 ^ w ∧
        lhRunHostSizeValA x.dRcA x.dRcB x.dRfA x.dRfRA x.dRfRB x.dSp < 2 ^ w ∧
        16 < 2 ^ w⌝ *
      Assn.list pRcAD x.dRcA * Assn.list pRcBD x.dRcB *
      Assn.list pRfAD x.dRfA * Assn.list pRfRAD x.dRfRA * Assn.list pRfRBD x.dRfRB *
      Assn.list pSpD x.dSp
  post := fun x args ret =>
    ⨆ (pRcAD : ℕ) (pRcBD : ℕ) (pRfAD : ℕ) (pRfRAD : ℕ) (pRfRBD : ℕ) (pSpD : ℕ),
      ⌜args = [pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD] ∧
        ret = lhRunHostSizeValA x.dRcA x.dRcB x.dRfA x.dRfRA x.dRfRB x.dSp⌝ *
      Assn.list pRcAD x.dRcA * Assn.list pRcBD x.dRcB *
      Assn.list pRfAD x.dRfA * Assn.list pRfRAD x.dRfRA * Assn.list pRfRBD x.dRfRB *
      Assn.list pSpD x.dSp

def lhRunHostReadSizeACost : ℕ := 120

wram_def lhRunHostReadSizeB (pChD) {
  s := 0
  for j in 0 .. 8 {
    s := s + mem[pChD + 6 * j + 2] + mem[pChD + 6 * j + 3]
  }
  return s
}

def lhRunHostReadSizeBSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun dCh args =>
    ⨆ (pChD : ℕ),
      ⌜args = [pChD] ∧ 48 ≤ dCh.length ∧ pChD + dCh.length < 2 ^ w ∧
        lhRunHostSizeValB dCh < 2 ^ w ∧ 48 < 2 ^ w⌝ *
      Assn.list pChD dCh
  post := fun dCh args ret =>
    ⨆ (pChD : ℕ),
      ⌜args = [pChD] ∧ ret = lhRunHostSizeValB dCh⌝ *
      Assn.list pChD dCh

def lhRunHostReadSizeBCost : ℕ := 400

wram_def lhRunHostReadSizeC (pCrD, pRcAD, pRcBD, pSpD) {
  s := mem[pCrD + 9] + mem[pCrD + 20] + mem[pCrD + 21] + mem[pCrD + 22]
  s := s + mem[pRcAD + 4] + mem[pRcAD + 13] + mem[pRcAD + 14] + mem[pRcAD + 15]
  s := s + mem[pRcBD + 4] + mem[pRcBD + 13] + mem[pRcBD + 14] + mem[pRcBD + 15]
  s := s + mem[pSpD + 15] + mem[pSpD + 16] + mem[pSpD + 17] + mem[pSpD + 18]
  s := s + mem[pSpD + 19] + 1
  return s
}

structure LhRunHostSizeCIn where
  dCr : List ℕ
  dRcA : List ℕ
  dRcB : List ℕ
  dSp : List ℕ

def lhRunHostReadSizeCSpec (w : ℕ) : Spec LhRunHostSizeCIn where
  pre := fun x args =>
    ⨆ (pCrD : ℕ) (pRcAD : ℕ) (pRcBD : ℕ) (pSpD : ℕ),
      ⌜args = [pCrD, pRcAD, pRcBD, pSpD] ∧
        23 ≤ x.dCr.length ∧ 16 ≤ x.dRcA.length ∧ 16 ≤ x.dRcB.length ∧ 20 ≤ x.dSp.length ∧
        pCrD + x.dCr.length < 2 ^ w ∧ pRcAD + x.dRcA.length < 2 ^ w ∧
        pRcBD + x.dRcB.length < 2 ^ w ∧ pSpD + x.dSp.length < 2 ^ w ∧
        lhRunHostSizeValC x.dCr x.dRcA x.dRcB x.dSp < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.list pCrD x.dCr * Assn.list pRcAD x.dRcA * Assn.list pRcBD x.dRcB *
      Assn.list pSpD x.dSp
  post := fun x args ret =>
    ⨆ (pCrD : ℕ) (pRcAD : ℕ) (pRcBD : ℕ) (pSpD : ℕ),
      ⌜args = [pCrD, pRcAD, pRcBD, pSpD] ∧
        ret = lhRunHostSizeValC x.dCr x.dRcA x.dRcB x.dSp⌝ *
      Assn.list pCrD x.dCr * Assn.list pRcAD x.dRcA * Assn.list pRcBD x.dRcB *
      Assn.list pSpD x.dSp

def lhRunHostReadSizeCCost : ℕ := 140

wram_def lhRunHostReadSize (readA readB readC : ℕ)
    (pCrD, pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD, pChD) {
  a := readA(pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD)
  b := readB(pChD)
  c := readC(pCrD, pRcAD, pRcBD, pSpD)
  return a + b + c
}

structure LhRunHostReadSizeIn where
  dCr : List ℕ
  dRcA : List ℕ
  dRcB : List ℕ
  dRfA : List ℕ
  dRfRA : List ℕ
  dRfRB : List ℕ
  dSp : List ℕ
  dCh : List ℕ

def lhRunHostReadSizeSpec (w : ℕ) : Spec LhRunHostReadSizeIn where
  pre := fun x args =>
    ⨆ (pCrD : ℕ) (pRcAD : ℕ) (pRcBD : ℕ) (pRfAD : ℕ) (pRfRAD : ℕ) (pRfRBD : ℕ)
      (pSpD : ℕ) (pChD : ℕ),
      ⌜args = [pCrD, pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD, pChD] ∧
        23 ≤ x.dCr.length ∧ 16 ≤ x.dRcA.length ∧ 16 ≤ x.dRcB.length ∧
        1 ≤ x.dRfA.length ∧ 1 ≤ x.dRfRA.length ∧ 1 ≤ x.dRfRB.length ∧
        20 ≤ x.dSp.length ∧ 48 ≤ x.dCh.length ∧
        pCrD + x.dCr.length < 2 ^ w ∧ pRcAD + x.dRcA.length < 2 ^ w ∧
        pRcBD + x.dRcB.length < 2 ^ w ∧ pRfAD + x.dRfA.length < 2 ^ w ∧
        pRfRAD + x.dRfRA.length < 2 ^ w ∧ pRfRBD + x.dRfRB.length < 2 ^ w ∧
        pSpD + x.dSp.length < 2 ^ w ∧ pChD + x.dCh.length < 2 ^ w ∧
        lhRunHostReadSizeVal x.dCr x.dRcA x.dRcB x.dRfA x.dRfRA x.dRfRB x.dSp x.dCh < 2 ^ w ∧
        48 < 2 ^ w⌝ *
      Assn.list pCrD x.dCr * Assn.list pRcAD x.dRcA * Assn.list pRcBD x.dRcB *
      Assn.list pRfAD x.dRfA * Assn.list pRfRAD x.dRfRA * Assn.list pRfRBD x.dRfRB *
      Assn.list pSpD x.dSp * Assn.list pChD x.dCh
  post := fun x args ret =>
    ⨆ (pCrD : ℕ) (pRcAD : ℕ) (pRcBD : ℕ) (pRfAD : ℕ) (pRfRAD : ℕ) (pRfRBD : ℕ)
      (pSpD : ℕ) (pChD : ℕ),
      ⌜args = [pCrD, pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD, pChD] ∧
        ret = lhRunHostReadSizeVal x.dCr x.dRcA x.dRcB x.dRfA x.dRfRA x.dRfRB x.dSp x.dCh⌝ *
      Assn.list pCrD x.dCr * Assn.list pRcAD x.dRcA * Assn.list pRcBD x.dRcB *
      Assn.list pRfAD x.dRfA * Assn.list pRfRAD x.dRfRA * Assn.list pRfRBD x.dRfRB *
      Assn.list pSpD x.dSp * Assn.list pChD x.dCh

def lhRunHostReadSizeCost : ℕ := 720

/-! ## 2. `lhRunHostEnds4` -/

/-- Extract `[first, last]` from four non-empty node lists into `pEnds[0..7]`. -/
wram_def lhRunHostEnds4 (p0, l0, p1, l1, p2, l2, p3, l3, pEnds) {
  mem[pEnds + 0] := mem[p0 + 0]
  mem[pEnds + 1] := mem[p0 + l0 - 1]
  mem[pEnds + 2] := mem[p1 + 0]
  mem[pEnds + 3] := mem[p1 + l1 - 1]
  mem[pEnds + 4] := mem[p2 + 0]
  mem[pEnds + 5] := mem[p2 + l2 - 1]
  mem[pEnds + 6] := mem[p3 + 0]
  mem[pEnds + 7] := mem[p3 + l3 - 1]
  return 0
}

def lhRunHostEnds4Spec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (a, b, c, d) args =>
    ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (p3 : ℕ) (pEnds : ℕ),
      ⌜args = [p0, a.length, p1, b.length, p2, c.length, p3, d.length, pEnds] ∧
        0 < a.length ∧ 0 < b.length ∧ 0 < c.length ∧ 0 < d.length ∧
        p0 + a.length < 2 ^ w ∧ p1 + b.length < 2 ^ w ∧
        p2 + c.length < 2 ^ w ∧ p3 + d.length < 2 ^ w ∧
        pEnds + 8 < 2 ^ w ∧ 8 < 2 ^ w⌝ *
      Assn.list p0 a * Assn.list p1 b * Assn.list p2 c * Assn.list p3 d *
      Assn.free pEnds 8
  post := fun (a, b, c, d) args ret =>
    ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (p3 : ℕ) (pEnds : ℕ),
      ⌜args = [p0, a.length, p1, b.length, p2, c.length, p3, d.length, pEnds] ∧ ret = 0⌝ *
      Assn.list p0 a * Assn.list p1 b * Assn.list p2 c * Assn.list p3 d *
      Assn.list pEnds
        [a.getD 0 0, a.getLastD 0, b.getD 0 0, b.getLastD 0,
         c.getD 0 0, c.getLastD 0, d.getD 0 0, d.getLastD 0]

def lhRunHostEnds4Cost : ℕ := 120

end

/-! ## 3. Proofs -/

private lemma getLastD_eq_last {l : List ℕ} (h : 0 < l.length) :
    l.getLastD 0 = l[l.length - 1] := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp [List.getLastD]
    | cons b r =>
      have ht : 0 < (b :: r).length := by simp
      simpa [List.getLastD] using ih ht

private lemma sum_range_le {f : ℕ → ℕ} {k n : ℕ} (h : k ≤ n) :
    ((List.range k).map f).sum ≤ ((List.range n).map f).sum := by
  have : List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
    rw [← List.range_add]; congr 1; wr_omega
  rw [this, List.map_append, List.sum_append]
  wr_omega

public section

theorem lhRunHostReadSizeVal_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (ptCr : LhRunCropPtrs) (ptRcA ptRcB : LhRunRectPtrs) (ptRf : LhRunRefinePtrs)
    (ptSp : LhRunSpherePtrs) :
    let cr := letterHandleCropDet idx
    let rc := letterHandleRectDet idx cr st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    lhRunHostReadSizeVal (ptCr.desc idx) (ptRcA.desc (rc 0)) (ptRcB.desc (rc 1))
      (ptRf.ann.desc cr.ring.M_out cr.ring.outerCells)
      (ptRf.recA.desc (rc 0).M_rect (rc 0).rectCells)
      (ptRf.recB.desc (rc 1).M_rect (rc 1).rectCells)
      (ptSp.desc idx sp) (ptSp.chDesc sp) =
    lhRunHostSize idx st := by
  have hB : lhRunHostSizeValB (ptSp.chDesc (letterHandleSphereDet idx (letterHandleCropDet idx)
      (letterHandleRectDet idx (letterHandleCropDet idx) st)
      (letterRefineDet (letterHandleCropDet idx).ring.M_out (letterHandleCropDet idx).ring.outerCells)
      (fun φ => letterRefineDet (letterHandleRectDet idx (letterHandleCropDet idx) st φ).M_rect
        (letterHandleRectDet idx (letterHandleCropDet idx) st φ).rectCells))) =
      let sp := letterHandleSphereDet idx (letterHandleCropDet idx)
        (letterHandleRectDet idx (letterHandleCropDet idx) st)
        (letterRefineDet (letterHandleCropDet idx).ring.M_out (letterHandleCropDet idx).ring.outerCells)
        (fun φ => letterRefineDet (letterHandleRectDet idx (letterHandleCropDet idx) st φ).M_rect
          (letterHandleRectDet idx (letterHandleCropDet idx) st φ).rectCells)
      (sp.W1.Φ.length + sp.W1.nds.length) + (sp.W2.Φ.length + sp.W2.nds.length) +
      (sp.W3.Φ.length + sp.W3.nds.length) + (sp.W4.Φ.length + sp.W4.nds.length) +
      ((sp.S1 0).Φ.length + (sp.S1 0).nds.length) + ((sp.S2 0).Φ.length + (sp.S2 0).nds.length) +
      ((sp.S1 1).Φ.length + (sp.S1 1).nds.length) + ((sp.S2 1).Φ.length + (sp.S2 1).nds.length) := by
    simp only [lhRunHostSizeValB, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      LhRunSpherePtrs.chDesc, LhRunChordPtrs.desc, List.cons_append, List.nil_append]
    simp [List.getD]
    wr_omega
  dsimp only [lhRunHostReadSizeVal]
  rw [hB]
  simp only [lhRunHostSizeValA, lhRunHostSizeValC, lhRunHostSize,
    LhRunCropPtrs.desc, LhRunRectPtrs.desc, LhRunRefOnePtrs.desc, LhRunSpherePtrs.desc,
    List.getD_cons_zero, List.getD_cons_succ]
  wr_omega

theorem lhRunHostReadSizeA_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lhRunHostReadSizeA) :
    Meets w p fn ((lhRunHostReadSizeASpec w).withCost fun _ _ => lhRunHostReadSizeACost) := by
  sep_enter x with hRcAL hRcBL hRfAL hRfRAL hRfRBL hSpL
    hRcAF hRcBF hRfAF hRfRAF hRfRBF hSpF hVal hw16
  dsimp only [lhRunHostReadSizeACost]
  have hVal' : lhRunHostSizeValA x.dRcA x.dRcB x.dRfA x.dRfRA x.dRfRB x.dSp < 2 ^ w := hVal
  dsimp only [lhRunHostSizeValA] at hVal'
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega)] at hVal'
  sep_run
  dsimp only [lhRunHostSizeValA]
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega)]
  wr_omega

theorem lhRunHostReadSizeB_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lhRunHostReadSizeB) :
    Meets w p fn ((lhRunHostReadSizeBSpec w).withCost fun _ _ => lhRunHostReadSizeBCost) := by
  sep_enter dCh with hL hF hVal hw48
  dsimp only [lhRunHostReadSizeBCost]
  sep_step
  sep_for (fun j =>
    ⟨[pChD, ((List.range j).map fun k => dCh.getD (6 * k + 2) 0 + dCh.getD (6 * k + 3) 0).sum, j],
     j ≤ 8, 30 * (8 - j) + 4, [Assn.list pChD dCh]⟩)
  · have hle : ((List.range (j + 1)).map fun k =>
        dCh.getD (6 * k + 2) 0 + dCh.getD (6 * k + 3) 0).sum ≤ lhRunHostSizeValB dCh :=
      sum_range_le (by wr_omega)
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton] at hle
    have h2 : dCh.getD (6 * j + 2) 0 = dCh[6 * j + 2]'(by wr_omega) :=
      List.getD_eq_getElem _ _ (by wr_omega)
    have h3 : dCh.getD (6 * j + 3) 0 = dCh[6 * j + 3]'(by wr_omega) :=
      List.getD_eq_getElem _ _ (by wr_omega)
    rw [h2, h3] at hle
    sep_run
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, h2, h3]
    wr_omega
  · sep_run

theorem lhRunHostReadSizeC_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lhRunHostReadSizeC) :
    Meets w p fn ((lhRunHostReadSizeCSpec w).withCost fun _ _ => lhRunHostReadSizeCCost) := by
  sep_enter x with hCrL hRcAL hRcBL hSpL hCrF hRcAF hRcBF hSpF hVal hw24
  dsimp only [lhRunHostReadSizeCCost]
  have hVal' : lhRunHostSizeValC x.dCr x.dRcA x.dRcB x.dSp < 2 ^ w := hVal
  dsimp only [lhRunHostSizeValC] at hVal'
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega)] at hVal'
  sep_run
  dsimp only [lhRunHostSizeValC]
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getD_eq_getElem _ _ (by wr_omega)]
  wr_omega

theorem lhRunHostReadSize_meets {w : ℕ} {p : Program} {fn readA readB readC : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostReadSize readA readB readC))
    (hA : Meets w p readA ((lhRunHostReadSizeASpec w).withCost fun _ _ => lhRunHostReadSizeACost))
    (hB : Meets w p readB ((lhRunHostReadSizeBSpec w).withCost fun _ _ => lhRunHostReadSizeBCost))
    (hC : Meets w p readC ((lhRunHostReadSizeCSpec w).withCost fun _ _ => lhRunHostReadSizeCCost)) :
    Meets w p fn ((lhRunHostReadSizeSpec w).withCost fun _ _ => lhRunHostReadSizeCost) := by
  sep_enter x with hCrL hRcAL hRcBL hRfAL hRfRAL hRfRBL hSpL hChL
    hCrF hRcAF hRcBF hRfAF hRfRAF hRfRBF hSpF hChF hVal hw48
  dsimp only [lhRunHostReadSizeCost, lhRunHostReadSizeVal] at hVal ⊢
  sep_step from (⟨x.dRcA, x.dRcB, x.dRfA, x.dRfRA, x.dRfRB, x.dSp⟩ : LhRunHostSizeAIn)
  sep_step from x.dCh
  sep_step from (⟨x.dCr, x.dRcA, x.dRcB, x.dSp⟩ : LhRunHostSizeCIn)
  dsimp only [lhRunHostReadSizeACost, lhRunHostReadSizeBCost, lhRunHostReadSizeCCost]
  sep_run
  rw [ha, hb, hc]; rfl

theorem lhRunHostEnds4_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lhRunHostEnds4) :
    Meets w p fn ((lhRunHostEnds4Spec w).withCost fun _ _ => lhRunHostEnds4Cost) := by
  sep_enter ⟨a, b, c, d⟩ with ha hb hc hd hp0 hp1 hp2 hp3 hpE hw8
  dsimp only [lhRunHostEnds4Cost]
  sep_run
  simp only [List.getD_eq_getElem _ 0 ha, List.getD_eq_getElem _ 0 hb,
    List.getD_eq_getElem _ 0 hc, List.getD_eq_getElem _ 0 hd,
    getLastD_eq_last ha, getLastD_eq_last hb, getLastD_eq_last hc, getLastD_eq_last hd]
  rfl

end

end MinorDecomp
