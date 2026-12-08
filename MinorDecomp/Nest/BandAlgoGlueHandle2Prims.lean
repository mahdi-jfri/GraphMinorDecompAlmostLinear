/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHostPrims
public import MinorDecomp.Nest.BandAlgoGluePiece
public import MinorDecomp.Nest.BandAlgoLetterHandleDet
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: handle chord primitives

Provides the building blocks of `lhBuildChordPieces` (`letterHandleSphereDet` and `lhFarCycleDet`):
1. `lhBuildBankLambda`: writes `Xb φ`, `Yb φ`, and `Λ φ` for one family `φ`.
2. `lhBuildOmegaGaps`: rotates `Ω_g` to `Ωc`, slices `inG1..inG4`, and computes `fa`.
3. `lhGlueFlagProc`: computes `lhGlueFlag pc a rev` in `O(pc.piece.F + 1)`.
4. `lhFarCycleStep` and `lhFarCycleProc`: computes `lhFarCycleDet M f len chs` for any nonempty
   list of `k` chords (used for both the 4-chord `farA` cycle and the 2-chord `farR φ` cycles).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## 1. `lhBuildBankLambda`: `Xb φ`, `Yb φ`, `Λ φ` -/

@[expose] public section

/-- Write `Xb = [x1] ++ inX ++ [xR]`, `Yb = [yR] ++ inY ++ [y1]`, and
`Λ = Xb ++ inR ++ Yb ++ inL`, returning `Λ.length`. -/
wram_def lhBuildBankLambda (copyOffP : ℕ)
    (x1, pInX, nInX, xR, yR, pInY, nInY, y1, pInR, nInR, pInL, nInL, pXb, pYb, pLam) {
  mem[pXb + 0] := x1
  u := copyOffP(pInX, 0, pXb, 1, nInX)
  mem[pXb + (1 + nInX)] := xR
  nXb := nInX + 2
  mem[pYb + 0] := yR
  u := copyOffP(pInY, 0, pYb, 1, nInY)
  mem[pYb + (1 + nInY)] := y1
  nYb := nInY + 2
  pos := 0
  u := copyOffP(pXb, 0, pLam, pos, nXb)
  pos := pos + nXb
  u := copyOffP(pInR, 0, pLam, pos, nInR)
  pos := pos + nInR
  u := copyOffP(pYb, 0, pLam, pos, nYb)
  pos := pos + nYb
  u := copyOffP(pInL, 0, pLam, pos, nInL)
  pos := pos + nInL
  return pos
}

/-- Input of `lhBuildBankLambda`. -/
structure HandleBankLambdaInput where
  rc : LetterCrossRectDet

/-- Specification of `lhBuildBankLambda`. -/
def lhBuildBankLambdaSpec (w : ℕ) : Spec HandleBankLambdaInput where
  pre := fun x args =>
    let r := x.rc
    let nXb := r.inX.length + 2
    let nYb := r.inY.length + 2
    let nLam := nXb + r.inR.length + nYb + r.inL.length
    ⨆ (pInX : ℕ) (pInY : ℕ) (pInR : ℕ) (pInL : ℕ) (pXb : ℕ) (pYb : ℕ) (pLam : ℕ),
      ⌜args = [r.x1, pInX, r.inX.length, r.xR, r.yR, pInY, r.inY.length, r.y1,
          pInR, r.inR.length, pInL, r.inL.length, pXb, pYb, pLam] ∧
        r.x1 < 2 ^ w ∧ r.xR < 2 ^ w ∧ r.yR < 2 ^ w ∧ r.y1 < 2 ^ w ∧
        pInX + r.inX.length < 2 ^ w ∧ pInY + r.inY.length < 2 ^ w ∧
        pInR + r.inR.length < 2 ^ w ∧ pInL + r.inL.length < 2 ^ w ∧
        pXb + nXb < 2 ^ w ∧ pYb + nYb < 2 ^ w ∧ pLam + nLam < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pInX r.inX * Assn.list pInY r.inY *
      Assn.list pInR r.inR * Assn.list pInL r.inL *
      Assn.free pXb nXb * Assn.free pYb nYb * Assn.free pLam nLam
  post := fun x args ret =>
    let r := x.rc
    let Xb := [r.x1] ++ r.inX ++ [r.xR]
    let Yb := [r.yR] ++ r.inY ++ [r.y1]
    let Λ := Xb ++ r.inR ++ Yb ++ r.inL
    ⨆ (pInX : ℕ) (pInY : ℕ) (pInR : ℕ) (pInL : ℕ) (pXb : ℕ) (pYb : ℕ) (pLam : ℕ),
      ⌜args = [r.x1, pInX, r.inX.length, r.xR, r.yR, pInY, r.inY.length, r.y1,
          pInR, r.inR.length, pInL, r.inL.length, pXb, pYb, pLam] ∧ ret = Λ.length⌝ *
      Assn.list pInX r.inX * Assn.list pInY r.inY *
      Assn.list pInR r.inR * Assn.list pInL r.inL *
      Assn.list pXb Xb * Assn.list pYb Yb * Assn.list pLam Λ

/-- Cost of `lhBuildBankLambda`: linear in `|inX| + |inY| + |inR| + |inL| + 1`. -/
def lhBuildBankLambdaCost (r : LetterCrossRectDet) : ℕ :=
  90 * (r.inX.length + r.inY.length) + 45 * (r.inR.length + r.inL.length) + 500

end

set_option maxHeartbeats 4000000 in
public theorem lhBuildBankLambda_meets {w : ℕ} {p : Program} {fn copyOffP : ℕ}
    (hp : p.procs[fn]? = some (lhBuildBankLambda copyOffP))
    (hcp : Meets w p copyOffP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lhBuildBankLambdaSpec w).withCost fun x _ => lhBuildBankLambdaCost x.rc) := by
  sep_enter x with hx1 hxR hyR hy1 hpX hpY hpR hpL hpXb hpYb hpLam hw
  rcases x with ⟨r⟩
  dsimp only [lhBuildBankLambdaCost] at *
  wr_set Xb := [r.x1] ++ r.inX ++ [r.xR] with hXb
  wr_set Yb := [r.yR] ++ r.inY ++ [r.y1] with hYb
  wr_set Λ := Xb ++ r.inR ++ Yb ++ r.inL with hLam
  have hXbL : Xb.length = r.inX.length + 2 := by simp [Xb]
  have hYbL : Yb.length = r.inY.length + 2 := by simp [Yb]
  have hLamL : Λ.length = Xb.length + r.inR.length + Yb.length + r.inL.length := by simp [Λ]; wr_omega
  sep_apply (show Assn.free pXb (r.inX.length + 2) =
    Assn.list pXb (List.replicate (r.inX.length + 2) 0) from rfl)
  sep_apply (show Assn.free pYb (r.inY.length + 2) =
    Assn.list pYb (List.replicate (r.inY.length + 2) 0) from rfl)
  sep_apply (show Assn.free pLam (r.inX.length + 2 + r.inR.length + (r.inY.length + 2) +
    r.inL.length) = Assn.list pLam (List.replicate (r.inX.length + 2 + r.inR.length +
    (r.inY.length + 2) + r.inL.length) 0) from rfl)
  sep_step
  sep_apply (show Assn.list pXb ((List.replicate (r.inX.length + 2) 0).set 0 r.x1) =
    Assn.list pXb ([r.x1] ++ List.replicate (r.inX.length + 1) 0) from rfl)
  sep_step from (r.inX, 0, r.inX.length, [r.x1] ++ List.replicate (r.inX.length + 1) 0, 1)
  have hX1 : (([r.x1] ++ List.replicate (r.inX.length + 1) 0).take 1 ++
      (r.inX.drop 0).take r.inX.length ++
      ([r.x1] ++ List.replicate (r.inX.length + 1) 0).drop (1 + r.inX.length)) =
      ([r.x1] ++ r.inX) ++ List.replicate 1 0 := by
    have := glue_copy_after_of (r := r.inX.length + 1) [r.x1] r.inX rfl rfl
    simpa using this
  rw [hX1]
  sep_step
  rw [glue_set_after ([r.x1] ++ r.inX) r.xR (by wr_omega) (by simp; wr_omega)]
  simp only [Nat.sub_self, List.replicate_zero, List.append_nil, ← hXb]
  sep_step
  sep_step
  sep_apply (show Assn.list pYb ((List.replicate (r.inY.length + 2) 0).set 0 r.yR) =
    Assn.list pYb ([r.yR] ++ List.replicate (r.inY.length + 1) 0) from rfl)
  sep_step from (r.inY, 0, r.inY.length, [r.yR] ++ List.replicate (r.inY.length + 1) 0, 1)
  have hY1 : (([r.yR] ++ List.replicate (r.inY.length + 1) 0).take 1 ++
      (r.inY.drop 0).take r.inY.length ++
      ([r.yR] ++ List.replicate (r.inY.length + 1) 0).drop (1 + r.inY.length)) =
      ([r.yR] ++ r.inY) ++ List.replicate 1 0 := by
    have := glue_copy_after_of (r := r.inY.length + 1) [r.yR] r.inY rfl rfl
    simpa using this
  rw [hY1]
  sep_step
  rw [glue_set_after ([r.yR] ++ r.inY) r.y1 (by wr_omega) (by simp; wr_omega)]
  simp only [Nat.sub_self, List.replicate_zero, List.append_nil, ← hYb]
  sep_step
  sep_step
  sep_step from (Xb, 0, Xb.length,
    List.replicate (r.inX.length + 2 + r.inR.length + (r.inY.length + 2) + r.inL.length) 0, 0)
  have hL1 : ((List.replicate (r.inX.length + 2 + r.inR.length + (r.inY.length + 2) +
      r.inL.length) 0).take 0 ++ (Xb.drop 0).take Xb.length ++
      (List.replicate (r.inX.length + 2 + r.inR.length + (r.inY.length + 2) +
      r.inL.length) 0).drop (0 + Xb.length)) =
      Xb ++ List.replicate (r.inR.length + (r.inY.length + 2) + r.inL.length) 0 := by
    have := glue_copy_after_of (r := r.inX.length + 2 + r.inR.length + (r.inY.length + 2) +
      r.inL.length) [] Xb rfl rfl
    rw [show r.inX.length + 2 + r.inR.length + (r.inY.length + 2) + r.inL.length - Xb.length =
      r.inR.length + (r.inY.length + 2) + r.inL.length by wr_omega] at this
    simpa using this
  rw [hL1]
  sep_step
  sep_step from (r.inR, 0, r.inR.length,
    Xb ++ List.replicate (r.inR.length + (r.inY.length + 2) + r.inL.length) 0, Xb.length)
  have hL2 : ((Xb ++ List.replicate (r.inR.length + (r.inY.length + 2) + r.inL.length) 0).take
      Xb.length ++ (r.inR.drop 0).take r.inR.length ++
      (Xb ++ List.replicate (r.inR.length + (r.inY.length + 2) + r.inL.length) 0).drop
        (Xb.length + r.inR.length)) =
      (Xb ++ r.inR) ++ List.replicate ((r.inY.length + 2) + r.inL.length) 0 := by
    have := glue_copy_after_of (r := r.inR.length + (r.inY.length + 2) + r.inL.length)
      Xb r.inR rfl rfl
    rw [show r.inR.length + (r.inY.length + 2) + r.inL.length - r.inR.length =
      (r.inY.length + 2) + r.inL.length by wr_omega] at this
    simpa using this
  rw [hL2]
  sep_step
  sep_step from (Yb, 0, Yb.length,
    (Xb ++ r.inR) ++ List.replicate ((r.inY.length + 2) + r.inL.length) 0,
    Xb.length + r.inR.length)
  have hL3 : (((Xb ++ r.inR) ++ List.replicate ((r.inY.length + 2) + r.inL.length) 0).take
      (Xb.length + r.inR.length) ++ (Yb.drop 0).take Yb.length ++
      ((Xb ++ r.inR) ++ List.replicate ((r.inY.length + 2) + r.inL.length) 0).drop
        (Xb.length + r.inR.length + Yb.length)) =
      (Xb ++ r.inR ++ Yb) ++ List.replicate r.inL.length 0 := by
    have := glue_copy_after_of (r := (r.inY.length + 2) + r.inL.length)
      (t := Xb.length + r.inR.length) (Xb ++ r.inR) Yb (by simp) rfl
    rw [show (r.inY.length + 2) + r.inL.length - Yb.length = r.inL.length by wr_omega] at this
    simpa [List.append_assoc] using this
  rw [hL3]
  sep_step
  sep_step from (r.inL, 0, r.inL.length,
    (Xb ++ r.inR ++ Yb) ++ List.replicate r.inL.length 0,
    Xb.length + r.inR.length + Yb.length)
  have hL4 : (((Xb ++ r.inR ++ Yb) ++ List.replicate r.inL.length 0).take
      (Xb.length + r.inR.length + Yb.length) ++ (r.inL.drop 0).take r.inL.length ++
      ((Xb ++ r.inR ++ Yb) ++ List.replicate r.inL.length 0).drop
        (Xb.length + r.inR.length + Yb.length + r.inL.length)) = Λ := by
    have := glue_copy_after_of (r := r.inL.length)
      (t := Xb.length + r.inR.length + Yb.length) (Xb ++ r.inR ++ Yb) r.inL (by simp; wr_omega) rfl
    simpa [Λ, List.append_assoc] using this
  rw [hL4]
  sep_step
  have hpos1 : pos_1 = Λ.length := by wr_omega
  rw [hpos1]
  sep_run

/-! ## 2. `lhBuildOmegaGaps`: rotated `Ωc`, gaps `inG1..inG4`, and `fa` -/

@[expose] public section

/-- Rotate `Ω_g` to `Ωc` starting at `x1A`, slice `inG1..inG4`, write their lengths at `pLens`,
and compute `fa = M.faceStep^[shift] holeOut`, returning `fa`. -/
wram_def lhBuildOmegaGaps (findIdxP rotCopyP copyOffP facePowP : ℕ)
    (pOmG, nOm, x1A, x1B, yRA, yRB, nXbA, nXbB, nYbA, nYbB,
     pT0, pT1, holeOut, pOmC, pG1, pG2, pG3, pG4, pLens) {
  shift := findIdxP(pOmG, nOm, x1A)
  u := rotCopyP(pOmG, nOm, shift, pOmC)
  pXB := findIdxP(pOmC, nOm, x1B)
  pYA := findIdxP(pOmC, nOm, yRA)
  pYB := findIdxP(pOmC, nOm, yRB)
  l1 := pXB - nXbA
  u := copyOffP(pOmC, nXbA, pG1, 0, l1)
  l2 := pYA - (pXB + nXbB)
  u := copyOffP(pOmC, pXB + nXbB, pG2, 0, l2)
  l3 := pYB - (pYA + nYbA)
  u := copyOffP(pOmC, pYA + nYbA, pG3, 0, l3)
  l4 := nOm - (pYB + nYbB)
  u := copyOffP(pOmC, pYB + nYbB, pG4, 0, l4)
  fa := facePowP(pT0, pT1, holeOut, shift)
  mem[pLens + 0] := l1
  mem[pLens + 1] := l2
  mem[pLens + 2] := l3
  mem[pLens + 3] := l4
  return fa
}

/-- Input of `lhBuildOmegaGaps`. -/
structure HandleOmegaGapsInput where
  Ω_g : List ℕ
  x1A : ℕ
  x1B : ℕ
  yRA : ℕ
  yRB : ℕ
  nXbA : ℕ
  nXbB : ℕ
  nYbA : ℕ
  nYbB : ℕ
  M : NodeMap
  cap : ℕ
  holeOut : Fin M.F

/-- Specification of `lhBuildOmegaGaps`. -/
def lhBuildOmegaGapsSpec (w : ℕ) : Spec HandleOmegaGapsInput where
  pre := fun x args =>
    let shift := x.Ω_g.idxOf x.x1A
    let Ωc := x.Ω_g.rotate shift
    let pXB := Ωc.idxOf x.x1B
    let pYA := Ωc.idxOf x.yRA
    let pYB := Ωc.idxOf x.yRB
    let inG1 := lcSlice Ωc x.nXbA pXB
    let inG2 := lcSlice Ωc (pXB + x.nXbB) pYA
    let inG3 := lcSlice Ωc (pYA + x.nYbA) pYB
    let inG4 := Ωc.drop (pYB + x.nYbB)
    ⨆ (pOmG : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pOmC : ℕ)
      (pG1 : ℕ) (pG2 : ℕ) (pG3 : ℕ) (pG4 : ℕ) (pLens : ℕ),
      ⌜args = [pOmG, x.Ω_g.length, x.x1A, x.x1B, x.yRA, x.yRB, x.nXbA, x.nXbB, x.nYbA, x.nYbB,
          pT0, pT1, x.holeOut.1, pOmC, pG1, pG2, pG3, pG4, pLens] ∧
        x.M.F ≤ x.cap ∧
        x.nXbA ≤ pXB ∧ pXB + x.nXbB ≤ pYA ∧ pYA + x.nYbA ≤ pYB ∧ pYB + x.nYbB ≤ x.Ω_g.length ∧
        x.x1A < 2 ^ w ∧ x.x1B < 2 ^ w ∧ x.yRA < 2 ^ w ∧ x.yRB < 2 ^ w ∧
        2 * x.Ω_g.length < 2 ^ w ∧
        pOmG + x.Ω_g.length < 2 ^ w ∧ pOmC + x.Ω_g.length < 2 ^ w ∧
        pT0 + x.cap < 2 ^ w ∧ pT1 + x.cap < 2 ^ w ∧
        pG1 + inG1.length < 2 ^ w ∧ pG2 + inG2.length < 2 ^ w ∧
        pG3 + inG3.length < 2 ^ w ∧ pG4 + inG4.length < 2 ^ w ∧
        pLens + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pOmG x.Ω_g *
      Assn.list pT0 (tab x.cap x.M.t0N) * Assn.list pT1 (tab x.cap x.M.t1N) *
      Assn.free pOmC x.Ω_g.length *
      Assn.free pG1 inG1.length * Assn.free pG2 inG2.length *
      Assn.free pG3 inG3.length * Assn.free pG4 inG4.length *
      Assn.free pLens 4
  post := fun x args ret =>
    let shift := x.Ω_g.idxOf x.x1A
    let Ωc := x.Ω_g.rotate shift
    let pXB := Ωc.idxOf x.x1B
    let pYA := Ωc.idxOf x.yRA
    let pYB := Ωc.idxOf x.yRB
    let inG1 := lcSlice Ωc x.nXbA pXB
    let inG2 := lcSlice Ωc (pXB + x.nXbB) pYA
    let inG3 := lcSlice Ωc (pYA + x.nYbA) pYB
    let inG4 := Ωc.drop (pYB + x.nYbB)
    ⨆ (pOmG : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pOmC : ℕ)
      (pG1 : ℕ) (pG2 : ℕ) (pG3 : ℕ) (pG4 : ℕ) (pLens : ℕ),
      ⌜args = [pOmG, x.Ω_g.length, x.x1A, x.x1B, x.yRA, x.yRB, x.nXbA, x.nXbB, x.nYbA, x.nYbB,
          pT0, pT1, x.holeOut.1, pOmC, pG1, pG2, pG3, pG4, pLens] ∧
        ret = (x.M.faceStep^[shift] x.holeOut).1⌝ *
      Assn.list pOmG x.Ω_g *
      Assn.list pT0 (tab x.cap x.M.t0N) * Assn.list pT1 (tab x.cap x.M.t1N) *
      Assn.list pOmC Ωc *
      Assn.list pG1 inG1 * Assn.list pG2 inG2 * Assn.list pG3 inG3 * Assn.list pG4 inG4 *
      Assn.list pLens [inG1.length, inG2.length, inG3.length, inG4.length]

/-- Cost of `lhBuildOmegaGaps`: `O(|Ω_g| + 1)`. -/
def lhBuildOmegaGapsCost (nOm : ℕ) : ℕ := 1600 * nOm + 500

end

private lemma list_set4_eq' (a0 a1 a2 a3 : ℕ) :
    ((((List.replicate 4 0).set 0 a0).set 1 a1).set 2 a2).set 3 a3 = [a0, a1, a2, a3] := rfl

set_option maxHeartbeats 6000000 in
public theorem lhBuildOmegaGaps_meets {w : ℕ} {p : Program}
    {fn findIdxP rotCopyP copyOffP facePowP : ℕ}
    (hp : p.procs[fn]? = some (lhBuildOmegaGaps findIdxP rotCopyP copyOffP facePowP))
    (hfind : Meets w p findIdxP ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length))
    (hrot : Meets w p rotCopyP ((cropRotateCopySpec w).withCost fun x _ =>
      cropRotateCopyCost x.1.length))
    (hcp : Meets w p copyOffP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20))
    (hpow : Meets w p facePowP ((lcFaceStepPowSpec w).withCost fun x _ =>
      lcFaceStepPowCost x.2.2.2)) :
    Meets w p fn ((lhBuildOmegaGapsSpec w).withCost fun x _ => lhBuildOmegaGapsCost x.Ω_g.length) := by
  sep_enter x with hcap h1 h2 h3 h4 hx1A hx1B hyRA hyRB h2Om hpOmG hpOmC hp0 hp1
    hpG1 hpG2 hpG3 hpG4 hpLens hw
  rcases x with ⟨Ω_g, x1A, x1B, yRA, yRB, nXbA, nXbB, nYbA, nYbB, M, cap, holeOut⟩
  dsimp only [lhBuildOmegaGapsCost] at *
  wr_set sh0 := Ω_g.idxOf x1A with hsh0
  wr_set Ωc := Ω_g.rotate sh0 with hOmC
  have hOmCL : Ωc.length = Ω_g.length := by simp [Ωc]
  have hshLe : sh0 ≤ Ω_g.length := List.idxOf_le_length
  wr_set pxb0 := Ωc.idxOf x1B with hpxb0
  wr_set pya0 := Ωc.idxOf yRA with hpya0
  wr_set pyb0 := Ωc.idxOf yRB with hpyb0
  wr_set inG1 := lcSlice Ωc nXbA pxb0
  wr_set inG2 := lcSlice Ωc (pxb0 + nXbB) pya0
  wr_set inG3 := lcSlice Ωc (pya0 + nYbA) pyb0
  wr_set inG4 := Ωc.drop (pyb0 + nYbB)
  have hl1 : inG1.length = pxb0 - nXbA := by simp [inG1, lcSlice, hOmCL]; wr_omega
  have hl2 : inG2.length = pya0 - (pxb0 + nXbB) := by simp [inG2, lcSlice, hOmCL]; wr_omega
  have hl3 : inG3.length = pyb0 - (pya0 + nYbA) := by simp [inG3, lcSlice, hOmCL]; wr_omega
  have hl4 : inG4.length = Ω_g.length - (pyb0 + nYbB) := by simp [inG4, hOmCL]
  have hg4_eq : (Ωc.drop (pyb0 + nYbB)).take (Ω_g.length - (pyb0 + nYbB)) = inG4 := by
    rw [List.take_of_length_le (by simp [hOmCL])]
  sep_step from (Ω_g, x1A)
  sep_step from (Ω_g, sh0)
  sep_step from (Ωc, x1B)
  sep_step from (Ωc, yRA)
  sep_step from (Ωc, yRB)
  sep_step
  sep_apply (show Assn.free pG1 inG1.length = Assn.list pG1 (List.replicate inG1.length 0) from rfl)
  sep_step from (Ωc, nXbA, pxb0 - nXbA, List.replicate inG1.length 0, 0)
  have hg1c : (List.replicate inG1.length 0).take 0 ++ (Ωc.drop nXbA).take (pxb0 - nXbA) ++
      (List.replicate inG1.length 0).drop (0 + (pxb0 - nXbA)) = inG1 := by
    simp [inG1, lcSlice]
  rw [hg1c]
  sep_step
  sep_apply (show Assn.free pG2 inG2.length = Assn.list pG2 (List.replicate inG2.length 0) from rfl)
  sep_step from (Ωc, pxb0 + nXbB, pya0 - (pxb0 + nXbB), List.replicate inG2.length 0, 0)
  have hg2c : (List.replicate inG2.length 0).take 0 ++
      (Ωc.drop (pxb0 + nXbB)).take (pya0 - (pxb0 + nXbB)) ++
      (List.replicate inG2.length 0).drop (0 + (pya0 - (pxb0 + nXbB))) = inG2 := by
    simp [inG2, lcSlice]
  rw [hg2c]
  sep_step
  sep_apply (show Assn.free pG3 inG3.length = Assn.list pG3 (List.replicate inG3.length 0) from rfl)
  sep_step from (Ωc, pya0 + nYbA, pyb0 - (pya0 + nYbA), List.replicate inG3.length 0, 0)
  have hg3c : (List.replicate inG3.length 0).take 0 ++
      (Ωc.drop (pya0 + nYbA)).take (pyb0 - (pya0 + nYbA)) ++
      (List.replicate inG3.length 0).drop (0 + (pyb0 - (pya0 + nYbA))) = inG3 := by
    simp [inG3, lcSlice]
  rw [hg3c]
  sep_step
  sep_apply (show Assn.free pG4 inG4.length = Assn.list pG4 (List.replicate inG4.length 0) from rfl)
  sep_step from (Ωc, pyb0 + nYbB, Ω_g.length - (pyb0 + nYbB), List.replicate inG4.length 0, 0)
  have hg4c : (List.replicate inG4.length 0).take 0 ++
      (Ωc.drop (pyb0 + nYbB)).take (Ω_g.length - (pyb0 + nYbB)) ++
      (List.replicate inG4.length 0).drop (0 + (Ω_g.length - (pyb0 + nYbB))) = inG4 := by
    simp [hg4_eq, hl4]
  rw [hg4c]
  sep_step from (⟨M, cap, holeOut, sh0⟩ : Σ M : NodeMap, ℕ × Fin M.F × ℕ)
  sep_apply (show Assn.free pLens 4 = Assn.list pLens (List.replicate 4 0) from rfl)
  sep_step; sep_step; sep_step; sep_step
  rw [list_set4_eq', show [l1, l2, l3, l4] = [inG1.length, inG2.length, inG3.length, inG4.length] by
    rw [hl1_1, hl2_1, hl3_1, hl4_1]; simp [hl1, hl2, hl3, hl4, pxb0, pya0, pyb0, Ωc, sh0]]
  dsimp only [cropFindIdxCost, cropRotateCopyCost, lcFaceStepPowCost]
  sep_run

/-! ## 3. `lhGlueFlagProc`: compute `lhGlueFlag pc a rev` -/

@[expose] public section

/-- Compute `lhGlueFlag pc a (rev == 1)` using `lcFindFaceRotProc` and `lcFaceStepPow`. -/
wram_def lhGlueFlagProc (findRotP facePowP : ℕ) (pT0, pT1, pLb, F, bdry, a, rev) {
  r := findRotP(pT0, pT1, pLb, bdry, F, a)
  z := facePowP(pT0, pT1, bdry, r)
  if rev == 1 {
    t := mem[pT1 + z]
    return t
  } else {
    return z
  }
}

/-- Input of `lhGlueFlagProc`. -/
structure HandleGlueFlagInput where
  pc : LetterCrossChordDet
  hbdry : pc.bdry < pc.piece.F
  cap : ℕ
  a : ℕ
  rev : Bool

/-- Specification of `lhGlueFlagProc`. -/
def lhGlueFlagProcSpec (w : ℕ) : Spec HandleGlueFlagInput where
  pre := fun x args =>
    let M := x.pc.piece
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pLb : ℕ),
      ⌜args = [pT0, pT1, pLb, M.F, x.pc.bdry, x.a, x.rev.toNat] ∧
        M.F ≤ x.cap ∧
        pT0 + x.cap < 2 ^ w ∧ pT1 + x.cap < 2 ^ w ∧ pLb + x.cap < 2 ^ w ∧
        M.F < 2 ^ w ∧ x.a + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 (tab x.cap M.t0N) *
      Assn.list pT1 (tab x.cap M.t1N) *
      Assn.list pLb (tab x.cap M.labN)
  post := fun x args ret =>
    let M := x.pc.piece
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pLb : ℕ),
      ⌜args = [pT0, pT1, pLb, M.F, x.pc.bdry, x.a, x.rev.toNat] ∧
        ret = lhGlueFlag x.pc x.a x.rev⌝ *
      Assn.list pT0 (tab x.cap M.t0N) *
      Assn.list pT1 (tab x.cap M.t1N) *
      Assn.list pLb (tab x.cap M.labN)

/-- Cost of `lhGlueFlagProc`: `O(pc.piece.F + 1)`. -/
def lhGlueFlagProcCost (F : ℕ) : ℕ := 160 * F + 90

end

public theorem lhGlueFlagProc_meets {w : ℕ} {p : Program} {fn findRotP facePowP : ℕ}
    (hp : p.procs[fn]? = some (lhGlueFlagProc findRotP facePowP))
    (hrot : Meets w p findRotP ((lcFindFaceRotProcSpec w).withCost fun x _ =>
      lcFindFaceRotProcCost x.2.2.2.1))
    (hpow : Meets w p facePowP ((lcFaceStepPowSpec w).withCost fun x _ =>
      lcFaceStepPowCost x.2.2.2)) :
    Meets w p fn ((lhGlueFlagProcSpec w).withCost fun x _ => lhGlueFlagProcCost x.pc.piece.F) := by
  sep_enter x with hcap hp0 hp1 hpL hFw haW hw
  rcases x with ⟨pc, hbdry, cap, a, rev⟩
  dsimp only [lhGlueFlagProcCost] at *
  wr_set M := pc.piece with hM
  wr_set r0 := lcFindFaceRot M ⟨pc.bdry, hbdry⟩ M.F a with hr0
  have hr0Le : r0 ≤ M.F := lcFindFaceRot_le M ⟨pc.bdry, hbdry⟩ M.F a
  sep_step from (⟨M, cap, ⟨pc.bdry, hbdry⟩, M.F, a⟩ : Σ M : NodeMap, ℕ × Fin M.F × ℕ × ℕ)
  have hr' : r = r0 := by assumption
  subst hr'
  sep_step from (⟨M, cap, ⟨pc.bdry, hbdry⟩, r0⟩ : Σ M : NodeMap, ℕ × Fin M.F × ℕ)
  wr_set z0 : Fin M.F := M.faceStep^[r0] ⟨pc.bdry, hbdry⟩ with hz0
  have hz' : z = z0.1 := by assumption
  subst hz'
  sep_step
  · have hrev : rev = true := by cases rev <;> simp_all
    subst hrev
    sep_step
    have ht' : t = (M.t1 z0).1 := by
      rw [ht, surf_getElem_tab]; simp [Map.t1N, z0.2]
    have hgf : lhGlueFlag pc a true = (M.t1 z0).1 := by
      unfold lhGlueFlag; simp [hbdry, M, z0, r0]
    rw [ht', ← hgf]
    dsimp only [lcFindFaceRotProcCost, lcFaceStepPowCost]
    sep_run
  · have hrev : rev = false := by cases rev <;> simp_all
    subst hrev
    have hgf : lhGlueFlag pc a false = z0.1 := by
      unfold lhGlueFlag; simp [hbdry, M, z0, r0]
    rw [← hgf]
    dsimp only [lcFindFaceRotProcCost, lcFaceStepPowCost]
    sep_run


end MinorDecomp
