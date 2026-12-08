/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHandle2Prims
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Single-Family Boundary and Lambda Builder (`lhRunSphChordBanksOne`)

One-call descriptor-reading wrapper around `lhBuildBankLambda` for one rectangle family `φ`:
reads `x1, xR, yR, y1, inX..inL` from `pRect`, carves `(Xb, Yb, Λ)` contiguously from `hp`,
writes `[|Xb|, |Yb|, |Λ|]` at `pLens3` and `[pXb, pYb, pLam]` at `pPtrs3`, and returns
`hp + |Xb| + |Yb| + |Λ|`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphChordBanksOne`. -/
structure LhRunSphChordBanksOneInput where
  rc : LetterCrossRectDet
  dRc : List ℕ
  pInX : ℕ
  pInR : ℕ
  pInY : ℕ
  pInL : ℕ

/-- Heap space carved by `lhRunSphChordBanksOne`: `|Xb| + |Yb| + |Λ|`. -/
def lhRunSphChordBanksOneSpace (rc : LetterCrossRectDet) : ℕ :=
  let nXb := rc.inX.length + 2
  let nYb := rc.inY.length + 2
  nXb + nYb + (nXb + rc.inR.length + nYb + rc.inL.length)

/-- Linear time bound of `lhRunSphChordBanksOne`. -/
def lhRunSphChordBanksOneCost (rc : LetterCrossRectDet) : ℕ :=
  lhBuildBankLambdaCost rc + 260

/-- One-call wrapper around `lhBuildBankLambda` for one rectangle descriptor `pRect`. -/
wram_def lhRunSphChordBanksOne (bankLamP : ℕ) (pRect, hp, pLens3, pPtrs3) {
  x1 := mem[pRect + 5]; xR := mem[pRect + 6]; yR := mem[pRect + 7]; y1 := mem[pRect + 8]
  nInX := mem[pRect + 9]; nInR := mem[pRect + 10]
  nInY := mem[pRect + 11]; nInL := mem[pRect + 12]
  pInX := mem[pRect + 34]; pInR := mem[pRect + 35]
  pInY := mem[pRect + 36]; pInL := mem[pRect + 37]
  nXb := nInX + 2
  nYb := nInY + 2
  nLam := (nXb + nInR) + (nYb + nInL)
  pYb := hp + nXb
  pLam := pYb + nYb
  u := bankLamP(x1, pInX, nInX, xR, yR, pInY, nInY, y1, pInR, nInR, pInL, nInL, hp, pYb, pLam)
  mem[pLens3 + 0] := nXb; mem[pLens3 + 1] := nYb; mem[pLens3 + 2] := nLam
  mem[pPtrs3 + 0] := hp; mem[pPtrs3 + 1] := pYb; mem[pPtrs3 + 2] := pLam
  ret := pLam + nLam
  return ret
}

/-- Specification of `lhRunSphChordBanksOne`. -/
def lhRunSphChordBanksOneSpec (w : ℕ) : Spec LhRunSphChordBanksOneInput where
  pre := fun x args =>
    let space := lhRunSphChordBanksOneSpace x.rc
    ⨆ (pRect : ℕ) (hp : ℕ) (pLens3 : ℕ) (pPtrs3 : ℕ),
      ⌜args = [pRect, hp, pLens3, pPtrs3] ∧
        x.dRc.length = 38 ∧
        x.dRc.getD 5 0 = x.rc.x1 ∧ x.dRc.getD 6 0 = x.rc.xR ∧
        x.dRc.getD 7 0 = x.rc.yR ∧ x.dRc.getD 8 0 = x.rc.y1 ∧
        x.dRc.getD 9 0 = x.rc.inX.length ∧ x.dRc.getD 10 0 = x.rc.inR.length ∧
        x.dRc.getD 11 0 = x.rc.inY.length ∧ x.dRc.getD 12 0 = x.rc.inL.length ∧
        x.dRc.getD 34 0 = x.pInX ∧ x.dRc.getD 35 0 = x.pInR ∧
        x.dRc.getD 36 0 = x.pInY ∧ x.dRc.getD 37 0 = x.pInL ∧
        x.rc.x1 < 2 ^ w ∧ x.rc.xR < 2 ^ w ∧ x.rc.yR < 2 ^ w ∧ x.rc.y1 < 2 ^ w ∧
        pRect + 38 < 2 ^ w ∧
        x.pInX + x.rc.inX.length < 2 ^ w ∧ x.pInR + x.rc.inR.length < 2 ^ w ∧
        x.pInY + x.rc.inY.length < 2 ^ w ∧ x.pInL + x.rc.inL.length < 2 ^ w ∧
        hp + space < 2 ^ w ∧ pLens3 + 3 < 2 ^ w ∧ pPtrs3 + 3 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pRect x.dRc *
      Assn.list x.pInX x.rc.inX * Assn.list x.pInR x.rc.inR *
      Assn.list x.pInY x.rc.inY * Assn.list x.pInL x.rc.inL *
      Assn.free hp space * Assn.free pLens3 3 * Assn.free pPtrs3 3
  post := fun x args ret =>
    let Xb := [x.rc.x1] ++ x.rc.inX ++ [x.rc.xR]
    let Yb := [x.rc.yR] ++ x.rc.inY ++ [x.rc.y1]
    let Lam := Xb ++ x.rc.inR ++ Yb ++ x.rc.inL
    let space := lhRunSphChordBanksOneSpace x.rc
    ⨆ (pRect : ℕ) (hp : ℕ) (pLens3 : ℕ) (pPtrs3 : ℕ),
      let pYb := hp + Xb.length
      let pLam := pYb + Yb.length
      ⌜args = [pRect, hp, pLens3, pPtrs3] ∧ ret = hp + space⌝ *
      Assn.list pRect x.dRc *
      Assn.list x.pInX x.rc.inX * Assn.list x.pInR x.rc.inR *
      Assn.list x.pInY x.rc.inY * Assn.list x.pInL x.rc.inL *
      Assn.list hp Xb * Assn.list pYb Yb * Assn.list pLam Lam *
      Assn.list pLens3 [Xb.length, Yb.length, Lam.length] *
      Assn.list pPtrs3 [hp, pYb, pLam]

end

private lemma free3_split_b1 (p : ℕ) :
    Assn.free p 3 = (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) := by
  simp [Assn.free, Assn.list, mul_assoc]

private lemma list3_eq_b1 (p a0 a1 a2 : ℕ) :
    (p ↦ a0) * ((p + 1) ↦ a1) * ((p + 2) ↦ a2) = Assn.list p [a0, a1, a2] := by
  simp [Assn.list, mul_assoc]

private lemma free_split_b1 (hp nXb nYb nLam : ℕ) :
    Assn.free hp (nXb + nYb + nLam) =
      Assn.free hp nXb * Assn.free (hp + nXb) nYb * Assn.free (hp + nXb + nYb) nLam := by
  rw [← Assn.free_add' hp nXb nYb, Nat.add_assoc hp nXb nYb, ← Assn.free_add' hp (nXb + nYb) nLam]

public section

set_option maxHeartbeats 800000 in
/-- Correctness and linear cost of `lhRunSphChordBanksOne`. -/
theorem lhRunSphChordBanksOne_meets {w : ℕ} {p : Program} {fn bankLamP : ℕ}
    (hproc : p.procs[fn]? = some (lhRunSphChordBanksOne bankLamP))
    (hBL : Meets w p bankLamP ((lhBuildBankLambdaSpec w).withCost fun x _ =>
      lhBuildBankLambdaCost x.rc)) :
    Meets w p fn ((lhRunSphChordBanksOneSpec w).withCost fun x _ =>
      lhRunSphChordBanksOneCost x.rc) := by
  sep_enter x with hdL h5 h6 h7 h8 h9 h10 h11 h12 h34 h35 h36 h37
    hx1 hxR hyR hy1 hpR hpX hpRn hpY hpL hhpW hpL3 hpP3 hw2
  rcases x with ⟨rc, dRc, pInX, pInR, pInY, pInL⟩
  dsimp only [lhRunSphChordBanksOneSpace, lhRunSphChordBanksOneCost] at *
  wr_set Xb := [rc.x1] ++ rc.inX ++ [rc.xR]
  wr_set Yb := [rc.yR] ++ rc.inY ++ [rc.y1]
  wr_set Lam := Xb ++ rc.inR ++ Yb ++ rc.inL
  have hXbL : Xb.length = rc.inX.length + 2 := by simp [Xb]
  have hYbL : Yb.length = rc.inY.length + 2 := by simp [Yb]
  have hLamL : Lam.length =
      rc.inX.length + 2 + rc.inR.length + (rc.inY.length + 2) + rc.inL.length := by
    simp [Lam, hXbL, hYbL]; wr_omega
  have hget : ∀ (i : ℕ) (hi : i < dRc.length), dRc[i]'hi = dRc.getD i 0 :=
    fun i hi => (List.getD_eq_getElem dRc 0 hi).symm
  have hd5 : dRc[5]'(by wr_omega) = rc.x1 := by rw [hget _ (by wr_omega), h5]
  have hd6 : dRc[6]'(by wr_omega) = rc.xR := by rw [hget _ (by wr_omega), h6]
  have hd7 : dRc[7]'(by wr_omega) = rc.yR := by rw [hget _ (by wr_omega), h7]
  have hd8 : dRc[8]'(by wr_omega) = rc.y1 := by rw [hget _ (by wr_omega), h8]
  have hd9 : dRc[9]'(by wr_omega) = rc.inX.length := by rw [hget _ (by wr_omega), h9]
  have hd10 : dRc[10]'(by wr_omega) = rc.inR.length := by rw [hget _ (by wr_omega), h10]
  have hd11 : dRc[11]'(by wr_omega) = rc.inY.length := by rw [hget _ (by wr_omega), h11]
  have hd12 : dRc[12]'(by wr_omega) = rc.inL.length := by rw [hget _ (by wr_omega), h12]
  have hd34 : dRc[34]'(by wr_omega) = pInX := by rw [hget _ (by wr_omega), h34]
  have hd35 : dRc[35]'(by wr_omega) = pInR := by rw [hget _ (by wr_omega), h35]
  have hd36 : dRc[36]'(by wr_omega) = pInY := by rw [hget _ (by wr_omega), h36]
  have hd37 : dRc[37]'(by wr_omega) = pInL := by rw [hget _ (by wr_omega), h37]
  -- 12 descriptor loads
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  rw [hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd34, hd35, hd36, hd37]
  -- 5 arithmetic steps
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply free_split_b1 hp (rc.inX.length + 2) (rc.inY.length + 2)
    (rc.inX.length + 2 + rc.inR.length + (rc.inY.length + 2) + rc.inL.length)
  -- Call 1: lhBuildBankLambda
  sep_step from (⟨rc⟩ : HandleBankLambdaInput)
  -- Store [nXb, nYb, nLam] and [hp, pYb, pLam]
  sep_apply free3_split_b1 pLens3
  sep_step; sep_step; sep_step
  sep_apply list3_eq_b1 pLens3 nXb nYb nLam
  sep_apply free3_split_b1 pPtrs3
  sep_step; sep_step; sep_step
  sep_apply list3_eq_b1 pPtrs3 hp (hp + nXb) pLam
  sep_step -- ret := pLam + nLam
  rw [show nXb = Xb.length by wr_omega, show nYb = Yb.length by wr_omega,
    show nLam = Lam.length by wr_omega,
    show pLam = hp + Xb.length + Yb.length by wr_omega]
  sep_run
  unfold lhRunSphChordBanksOneSpace; dsimp only; wr_omega

end

end MinorDecomp
