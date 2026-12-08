/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHandle2Far
public import MinorDecomp.Nest.BandAlgoGlueHandle2EdgesB
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: handle chord pieces (`lhBuildChordPieces`)

The procedures of `lhBuildChordPieces` for the handle band (used by `letterHandleSphereDet` and
`letterHandleHostDet`):

1. `lhRing8Lists` / `lhRing8Lists_meets`: composes `lhRing8CornersProc`, `lhRing8InnerEdges`,
   `lhRing8Outer03`, `lhRing8Outer47`, and `lhRing8RadialEdges` to write the 16 corners
   `lhRing8Corners x` and 24-edge CSR `(lhRing8Edges x).flatten`, `csrListOffs (lhRing8Edges x)`
   of `letterHandleSkelDet` (`letterRing8SkelDet`).
2. `lhGlueFlags8`: computes the 8 glue flags
   `(letterHandlePastesDet rc W1 W2 W3 W4 S1 S2).map (·.2.2)` via 8 calls to `lhGlueFlagProc`.
3. `lhBuildChordPieces`: top-level procedure combining
   `lhRing8Lists`, `lhGlueFlags8`, and `lhFarCycleProc` (for the 4-chord far cycle `farA` of
   `letterHandleHostDet`) in linear time. Together with `lhBuildBankLambda`, `lhBuildOmegaGaps`
   (`BandAlgoGlueHandle2Prims.lean`), and `lhFarCycleProc` (also for the two 2-chord `farR φ`
   cycles), this provides every handle-specific chord-piece glue procedure of `lhBuildChordPieces`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

/-! ## 1. `lhRing8Lists`: all 16 corners and 24 edge lists of `letterHandleSkelDet` -/

@[expose] public section

/-- Write the 16 corners `lhRing8Corners x` at `pCorners`, the 24 flattened edge interior lists
`(lhRing8Edges x).flatten` at `pFlat`, and the 25 CSR offsets `csrListOffs (lhRing8Edges x)` at
`pOff25`. Returns `(lhRing8Edges x).flatten.length`. -/
wram_def lhRing8Lists (cornersP innerP outer03P outer47P radialP : ℕ)
    (pBanks8, pA8, pNdsPtrs, pNdsLens, pPhiLens, pInPtrs, pInLens, pIdx24,
     pCorners, pFlat, pOff25) {
  pXb0 := mem[pBanks8 + 0]; nXb0 := mem[pBanks8 + 1]
  pXb1 := mem[pBanks8 + 2]; nXb1 := mem[pBanks8 + 3]
  pYb0 := mem[pBanks8 + 4]; nYb0 := mem[pBanks8 + 5]
  pYb1 := mem[pBanks8 + 6]; nYb1 := mem[pBanks8 + 7]
  u := cornersP(pA8, pXb0, nXb0, pXb1, nXb1, pYb0, nYb0, pYb1, nYb1,
    pNdsPtrs, pNdsLens, pIdx24, pCorners)
  pos := innerP(pInPtrs, pInLens, pFlat, pOff25)
  pW1 := mem[pNdsPtrs + 0]; phiW1 := mem[pPhiLens + 0]
  pW2 := mem[pNdsPtrs + 1]; phiW2 := mem[pPhiLens + 1]
  pW3 := mem[pNdsPtrs + 2]; phiW3 := mem[pPhiLens + 2]
  pW4 := mem[pNdsPtrs + 3]; phiW4 := mem[pPhiLens + 3]
  pS10 := mem[pNdsPtrs + 4]; phiS10 := mem[pPhiLens + 4]
  pS11 := mem[pNdsPtrs + 5]; phiS11 := mem[pPhiLens + 5]
  pS20 := mem[pNdsPtrs + 6]; phiS20 := mem[pPhiLens + 6]
  pS21 := mem[pNdsPtrs + 7]; phiS21 := mem[pPhiLens + 7]
  pos := outer03P(pXb0, pXb1, pYb0, pYb1, pIdx24,
    pW1, phiW1, pS11, phiS11, pW4, phiW4, pS10, phiS10, pFlat, pos, pOff25 + 9)
  pos := outer47P(pXb0, pXb1, pYb0, pYb1, pIdx24,
    pW3, phiW3, pS21, phiS21, pW2, phiW2, pS20, phiS20, pFlat, pos, pOff25 + 13)
  pos := radialP(pXb0, nXb0, pXb1, nXb1, pYb0, nYb0, pYb1, nYb1,
    pIdx24, pFlat, pos, pOff25 + 17)
  return pos
}

/-- Input of `lhRing8Lists`, keeping all table pointers tied between pre and post. -/
structure Ring8ListsInput where
  x : HandleRing8Input
  pXb0 : ℕ
  pXb1 : ℕ
  pYb0 : ℕ
  pYb1 : ℕ
  pW1 : ℕ
  pW2 : ℕ
  pW3 : ℕ
  pW4 : ℕ
  pS10 : ℕ
  pS11 : ℕ
  pS20 : ℕ
  pS21 : ℕ
  pIn0 : ℕ
  pIn1 : ℕ
  pIn2 : ℕ
  pIn3 : ℕ
  pIn4 : ℕ
  pIn5 : ℕ
  pIn6 : ℕ
  pIn7 : ℕ

/-- Specification of `lhRing8Lists`. -/
def lhRing8ListsSpec (w : ℕ) : Spec Ring8ListsInput where
  pre := fun inp args =>
    let x := inp.x
    let a8 := letterHandleCornersDet x.rc
    let ndsLens := [x.W1.nds.length, x.W2.nds.length, x.W3.nds.length, x.W4.nds.length,
      (x.S1 0).nds.length, (x.S1 1).nds.length, (x.S2 0).nds.length, (x.S2 1).nds.length]
    let phiLens := [x.W1.Φ.length, x.W2.Φ.length, x.W3.Φ.length, x.W4.Φ.length,
      (x.S1 0).Φ.length, (x.S1 1).Φ.length, (x.S2 0).Φ.length, (x.S2 1).Φ.length]
    let inLens := [x.inG1.length, (x.rc 1).inL.length, x.inG4.length, (x.rc 0).inL.length,
      x.inG3.length, (x.rc 1).inR.length, x.inG2.length, (x.rc 0).inR.length]
    ⨆ (pBanks8 : ℕ) (pA8 : ℕ) (pNdsPtrs : ℕ) (pNdsLens : ℕ) (pPhiLens : ℕ)
      (pInPtrs : ℕ) (pInLens : ℕ) (pIdx24 : ℕ) (pCorners : ℕ) (pFlat : ℕ) (pOff25 : ℕ),
      ⌜args = [pBanks8, pA8, pNdsPtrs, pNdsLens, pPhiLens, pInPtrs, pInLens, pIdx24,
          pCorners, pFlat, pOff25] ∧
        x.EndsInBanks ∧
        1 ≤ x.W1.nds.length ∧ x.W1.Φ.length ≤ x.W1.nds.length ∧
        1 ≤ x.W2.nds.length ∧ x.W2.Φ.length ≤ x.W2.nds.length ∧
        1 ≤ x.W3.nds.length ∧ x.W3.Φ.length ≤ x.W3.nds.length ∧
        1 ≤ x.W4.nds.length ∧ x.W4.Φ.length ≤ x.W4.nds.length ∧
        1 ≤ (x.S1 0).nds.length ∧ (x.S1 0).Φ.length ≤ (x.S1 0).nds.length ∧
        1 ≤ (x.S1 1).nds.length ∧ (x.S1 1).Φ.length ≤ (x.S1 1).nds.length ∧
        1 ≤ (x.S2 0).nds.length ∧ (x.S2 0).Φ.length ≤ (x.S2 0).nds.length ∧
        1 ≤ (x.S2 1).nds.length ∧ (x.S2 1).Φ.length ≤ (x.S2 1).nds.length ∧
        (lhRing8Edges x).flatten.length ≤ x.capFlat ∧
        pBanks8 + 8 < 2 ^ w ∧ pA8 + 8 < 2 ^ w ∧
        pNdsPtrs + 8 < 2 ^ w ∧ pNdsLens + 8 < 2 ^ w ∧ pPhiLens + 8 < 2 ^ w ∧
        pInPtrs + 8 < 2 ^ w ∧ pInLens + 8 < 2 ^ w ∧
        inp.pXb0 + (x.Xb 0).length < 2 ^ w ∧ inp.pXb1 + (x.Xb 1).length < 2 ^ w ∧
        inp.pYb0 + (x.Yb 0).length < 2 ^ w ∧ inp.pYb1 + (x.Yb 1).length < 2 ^ w ∧
        inp.pW1 + x.W1.nds.length < 2 ^ w ∧ inp.pW2 + x.W2.nds.length < 2 ^ w ∧
        inp.pW3 + x.W3.nds.length < 2 ^ w ∧ inp.pW4 + x.W4.nds.length < 2 ^ w ∧
        inp.pS10 + (x.S1 0).nds.length < 2 ^ w ∧ inp.pS11 + (x.S1 1).nds.length < 2 ^ w ∧
        inp.pS20 + (x.S2 0).nds.length < 2 ^ w ∧ inp.pS21 + (x.S2 1).nds.length < 2 ^ w ∧
        inp.pIn0 + x.inG1.length < 2 ^ w ∧ inp.pIn1 + (x.rc 1).inL.length < 2 ^ w ∧
        inp.pIn2 + x.inG4.length < 2 ^ w ∧ inp.pIn3 + (x.rc 0).inL.length < 2 ^ w ∧
        inp.pIn4 + x.inG3.length < 2 ^ w ∧ inp.pIn5 + (x.rc 1).inR.length < 2 ^ w ∧
        inp.pIn6 + x.inG2.length < 2 ^ w ∧ inp.pIn7 + (x.rc 0).inR.length < 2 ^ w ∧
        pIdx24 + 24 < 2 ^ w ∧ pCorners + 16 < 2 ^ w ∧
        pFlat + x.capFlat < 2 ^ w ∧ pOff25 + 25 < 2 ^ w ∧ 25 < 2 ^ w⌝ *
      Assn.list pBanks8 [inp.pXb0, (x.Xb 0).length, inp.pXb1, (x.Xb 1).length,
        inp.pYb0, (x.Yb 0).length, inp.pYb1, (x.Yb 1).length] *
      Assn.list pA8 a8 *
      Assn.list pNdsPtrs [inp.pW1, inp.pW2, inp.pW3, inp.pW4,
        inp.pS10, inp.pS11, inp.pS20, inp.pS21] *
      Assn.list pNdsLens ndsLens * Assn.list pPhiLens phiLens *
      Assn.list pInPtrs [inp.pIn0, inp.pIn1, inp.pIn2, inp.pIn3,
        inp.pIn4, inp.pIn5, inp.pIn6, inp.pIn7] *
      Assn.list pInLens inLens *
      Assn.list inp.pXb0 (x.Xb 0) * Assn.list inp.pXb1 (x.Xb 1) *
      Assn.list inp.pYb0 (x.Yb 0) * Assn.list inp.pYb1 (x.Yb 1) *
      Assn.list inp.pW1 x.W1.nds * Assn.list inp.pW2 x.W2.nds *
      Assn.list inp.pW3 x.W3.nds * Assn.list inp.pW4 x.W4.nds *
      Assn.list inp.pS10 (x.S1 0).nds * Assn.list inp.pS11 (x.S1 1).nds *
      Assn.list inp.pS20 (x.S2 0).nds * Assn.list inp.pS21 (x.S2 1).nds *
      Assn.list inp.pIn0 x.inG1 * Assn.list inp.pIn1 (x.rc 1).inL *
      Assn.list inp.pIn2 x.inG4 * Assn.list inp.pIn3 (x.rc 0).inL *
      Assn.list inp.pIn4 x.inG3 * Assn.list inp.pIn5 (x.rc 1).inR *
      Assn.list inp.pIn6 x.inG2 * Assn.list inp.pIn7 (x.rc 0).inR *
      Assn.free pIdx24 24 * Assn.free pCorners 16 *
      Assn.free pFlat x.capFlat * Assn.free pOff25 25
  post := fun inp args ret =>
    let x := inp.x
    let a8 := letterHandleCornersDet x.rc
    let ndsLens := [x.W1.nds.length, x.W2.nds.length, x.W3.nds.length, x.W4.nds.length,
      (x.S1 0).nds.length, (x.S1 1).nds.length, (x.S2 0).nds.length, (x.S2 1).nds.length]
    let phiLens := [x.W1.Φ.length, x.W2.Φ.length, x.W3.Φ.length, x.W4.Φ.length,
      (x.S1 0).Φ.length, (x.S1 1).Φ.length, (x.S2 0).Φ.length, (x.S2 1).Φ.length]
    let inLens := [x.inG1.length, (x.rc 1).inL.length, x.inG4.length, (x.rc 0).inL.length,
      x.inG3.length, (x.rc 1).inR.length, x.inG2.length, (x.rc 0).inR.length]
    ⨆ (pBanks8 : ℕ) (pA8 : ℕ) (pNdsPtrs : ℕ) (pNdsLens : ℕ) (pPhiLens : ℕ)
      (pInPtrs : ℕ) (pInLens : ℕ) (pIdx24 : ℕ) (pCorners : ℕ) (pFlat : ℕ) (pOff25 : ℕ),
      ⌜args = [pBanks8, pA8, pNdsPtrs, pNdsLens, pPhiLens, pInPtrs, pInLens, pIdx24,
          pCorners, pFlat, pOff25] ∧
        ret = (lhRing8Edges x).flatten.length⌝ *
      Assn.list pBanks8 [inp.pXb0, (x.Xb 0).length, inp.pXb1, (x.Xb 1).length,
        inp.pYb0, (x.Yb 0).length, inp.pYb1, (x.Yb 1).length] *
      Assn.list pA8 a8 *
      Assn.list pNdsPtrs [inp.pW1, inp.pW2, inp.pW3, inp.pW4,
        inp.pS10, inp.pS11, inp.pS20, inp.pS21] *
      Assn.list pNdsLens ndsLens * Assn.list pPhiLens phiLens *
      Assn.list pInPtrs [inp.pIn0, inp.pIn1, inp.pIn2, inp.pIn3,
        inp.pIn4, inp.pIn5, inp.pIn6, inp.pIn7] *
      Assn.list pInLens inLens *
      Assn.list inp.pXb0 (x.Xb 0) * Assn.list inp.pXb1 (x.Xb 1) *
      Assn.list inp.pYb0 (x.Yb 0) * Assn.list inp.pYb1 (x.Yb 1) *
      Assn.list inp.pW1 x.W1.nds * Assn.list inp.pW2 x.W2.nds *
      Assn.list inp.pW3 x.W3.nds * Assn.list inp.pW4 x.W4.nds *
      Assn.list inp.pS10 (x.S1 0).nds * Assn.list inp.pS11 (x.S1 1).nds *
      Assn.list inp.pS20 (x.S2 0).nds * Assn.list inp.pS21 (x.S2 1).nds *
      Assn.list inp.pIn0 x.inG1 * Assn.list inp.pIn1 (x.rc 1).inL *
      Assn.list inp.pIn2 x.inG4 * Assn.list inp.pIn3 (x.rc 0).inL *
      Assn.list inp.pIn4 x.inG3 * Assn.list inp.pIn5 (x.rc 1).inR *
      Assn.list inp.pIn6 x.inG2 * Assn.list inp.pIn7 (x.rc 0).inR *
      Assn.list pIdx24 (lhRing8Idx24 x) * Assn.list pCorners (lhRing8Corners x) *
      Assn.list pFlat ((lhRing8Edges x).flatten ++
        List.replicate (x.capFlat - (lhRing8Edges x).flatten.length) 0) *
      Assn.list pOff25 (csrListOffs (lhRing8Edges x))

/-- Cost of `lhRing8Lists`: linear in the boundaries and total edge-list length. -/
def lhRing8ListsCost (x : HandleRing8Input) : ℕ :=
  lhRing8CornersProcCost x + 60 * (lhRing8Edges x).flatten.length + 5200

end

private lemma free25_split (p : ℕ) :
    Assn.free p 25 =
      Assn.free p 9 * Assn.free (p + 9) 4 * Assn.free (p + 13) 4 * Assn.free (p + 17) 8 := by
  rw [show (25 : ℕ) = 9 + 16 from rfl, Assn.free_add',
    show (16 : ℕ) = 4 + 12 from rfl, Assn.free_add',
    show (12 : ℕ) = 4 + 8 from rfl, Assn.free_add']
  simp only [Nat.add_assoc, mul_assoc]

private lemma lhEdgeOffsAfter_length (b : ℕ) (xs : List (List ℕ)) :
    (lhEdgeOffsAfter b xs).length = xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons _ _ ih => simp [lhEdgeOffsAfter, ih]

set_option maxHeartbeats 8000000 in
public theorem lhRing8Lists_meets {w : ℕ} {p : Program}
    {fn cornersP innerP outer03P outer47P radialP : ℕ}
    (hp : p.procs[fn]? = some (lhRing8Lists cornersP innerP outer03P outer47P radialP))
    (hc : Meets w p cornersP ((lhRing8CornersProcSpec w).withCost fun inp _ =>
      lhRing8CornersProcCost inp.x))
    (hi : Meets w p innerP ((lhRing8InnerEdgesSpec w).withCost fun inp _ =>
      lhRing8InnerEdgesCost inp.x))
    (ho0 : Meets w p outer03P ((lhRing8Outer03Spec w).withCost fun inp _ =>
      lhRing8Outer03Cost inp.x))
    (ho1 : Meets w p outer47P ((lhRing8Outer47Spec w).withCost fun inp _ =>
      lhRing8Outer47Cost inp.x))
    (hr : Meets w p radialP ((lhRing8RadialEdgesSpec w).withCost fun inp _ =>
      lhRing8RadialEdgesCost inp.x)) :
    Meets w p fn ((lhRing8ListsSpec w).withCost fun inp _ => lhRing8ListsCost inp.x) := by
  sep_enter inp with hends hW1a hW1b hW2a hW2b hW3a hW3b hW4a hW4b
    hS10a hS10b hS11a hS11b hS20a hS20b hS21a hS21b hcap
    hpB hpA hpNP hpNL hpPL hpIP hpIL hpXb0 hpXb1 hpYb0 hpYb1
    hpW1 hpW2 hpW3 hpW4 hpS10 hpS11 hpS20 hpS21
    hpIn0 hpIn1 hpIn2 hpIn3 hpIn4 hpIn5 hpIn6 hpIn7 hpI24 hpC hpF hpO hw
  rcases inp with ⟨x, pXb0, pXb1, pYb0, pYb1, pW1, pW2, pW3, pW4, pS10, pS11, pS20, pS21,
    pIn0, pIn1, pIn2, pIn3, pIn4, pIn5, pIn6, pIn7⟩
  dsimp only [lhRing8ListsCost] at *
  wr_set I := lhRing8InnerEdgeList x
  wr_set O0 := lhRing8Outer03List x
  wr_set O1 := lhRing8Outer47List x
  wr_set R := lhRing8RadialEdgeList x
  have hEL : (lhRing8Edges x).flatten.length =
      I.flatten.length + O0.flatten.length + O1.flatten.length + R.flatten.length := by
    simp [lhRing8Edges, I, O0, O1, R]; wr_omega
  have hEL' : (lhRing8Edges x).flatten.length =
      (lhRing8InnerEdgeList x).flatten.length + (lhRing8Outer03List x).flatten.length +
      (lhRing8Outer47List x).flatten.length + (lhRing8RadialEdgeList x).flatten.length := hEL
  have hIL : I.length = 8 := rfl
  have hO0L : O0.length = 4 := rfl
  have hO1L : O1.length = 4 := rfl
  sep_step; subst pXb0_1; sep_step; subst nXb0
  sep_step; subst pXb1_1; sep_step; subst nXb1
  sep_step; subst pYb0_1; sep_step; subst nYb0
  sep_step; subst pYb1_1; sep_step; subst nYb1
  sep_step from (⟨x, pW1, pW2, pW3, pW4, pS10, pS11, pS20, pS21⟩ : Ring8CornersInput)
  sep_apply (free25_split pOff25)
  sep_step from (⟨x, pIn0, pIn1, pIn2, pIn3, pIn4, pIn5, pIn6, pIn7⟩ : Ring8InnerInput)
  have hpos0 : pos = I.flatten.length := by assumption
  subst hpos0
  sep_step; subst pW1_1; sep_step; subst phiW1
  sep_step; subst pW2_1; sep_step; subst phiW2
  sep_step; subst pW3_1; sep_step; subst phiW3
  sep_step; subst pW4_1; sep_step; subst phiW4
  sep_step; subst pS10_1; sep_step; subst phiS10
  sep_step; subst pS11_1; sep_step; subst phiS11
  sep_step; subst pS20_1; sep_step; subst phiS20
  sep_step; subst pS21_1; sep_step; subst phiS21
  sep_step from (⟨x, I.flatten⟩ : Ring8OuterInput)
  have hpos1 : pos = (I.flatten ++ O0.flatten).length := by
    rwa [List.length_append]
  subst hpos1
  sep_apply (show Assn.list pFlat ((I.flatten ++ O0.flatten) ++
      List.replicate (x.capFlat - (I.flatten.length + O0.flatten.length)) 0) =
    Assn.list pFlat ((I.flatten ++ O0.flatten) ++
      List.replicate (x.capFlat - (I.flatten ++ O0.flatten).length) 0) by
    rw [List.length_append])
  sep_step from (⟨x, I.flatten ++ O0.flatten⟩ : Ring8OuterInput)
  have hpos2 : pos = (I.flatten ++ O0.flatten ++ O1.flatten).length := by
    rwa [List.length_append]
  subst hpos2
  sep_apply (show Assn.list pFlat ((I.flatten ++ O0.flatten ++ O1.flatten) ++
      List.replicate (x.capFlat - ((I.flatten ++ O0.flatten).length + O1.flatten.length)) 0) =
    Assn.list pFlat ((I.flatten ++ O0.flatten ++ O1.flatten) ++
      List.replicate (x.capFlat - (I.flatten ++ O0.flatten ++ O1.flatten).length) 0) by
    simp only [List.length_append])
  sep_step from (⟨x, I.flatten ++ O0.flatten ++ O1.flatten⟩ : Ring8RadialInput)
  have hflatEq : I.flatten ++ O0.flatten ++ O1.flatten ++ R.flatten = (lhRing8Edges x).flatten := by
    simp [lhRing8Edges, I, O0, O1, R]
  have hlenEq : (I.flatten ++ O0.flatten ++ O1.flatten).length + R.flatten.length =
      (lhRing8Edges x).flatten.length := by
    simp only [List.length_append]; wr_omega
  have hmergeOff :
      Assn.list pOff25 (0 :: lhEdgeOffsAfter 0 I) *
      Assn.list (pOff25 + 9) (lhEdgeOffsAfter I.flatten.length O0) *
      Assn.list (pOff25 + 13) (lhEdgeOffsAfter (I.flatten ++ O0.flatten).length O1) *
      Assn.list (pOff25 + 17) (lhEdgeOffsAfter (I.flatten ++ O0.flatten ++ O1.flatten).length R) =
      Assn.list pOff25 (csrListOffs (lhRing8Edges x)) := by
    rw [lhRing8Edges_csrOffs x]
    simp only [Assn.list_append, List.length_append, List.length_cons,
      lhEdgeOffsAfter_length, hIL, hO0L, hO1L, I, O0, O1, R, Nat.add_assoc, mul_assoc]
  sep_apply hmergeOff
  rw [hflatEq, hlenEq]
  dsimp only [lhRing8InnerEdgesCost, lhRing8Outer03Cost, lhRing8Outer47Cost, lhRing8RadialEdgesCost]
  sep_run

/-! ## 2. `lhGlueFlags8`: the 8 glue flags of `letterHandlePastesDet` -/

@[expose] public section

/-- Compute the 8 glue flags `(letterHandlePastesDet rc W1 W2 W3 W4 S1 S2).map (·.2.2)` into
`pGlue8` via 8 calls to `lhGlueFlagProc`. `pPiecePtrs` holds the 24 table pointers
`[pT0_0, pT1_0, pLb_0, ..., pT0_7, pT1_7, pLb_7]` and `pPieceMeta` holds the 16 metadata words
`[F_0, bdry_0, ..., F_7, bdry_7]` for `[W1, S1 1, W4, S1 0, W3, S2 1, W2, S2 0]`. -/
wram_def lhGlueFlags8 (glueFlagP : ℕ) (pPiecePtrs, pPieceMeta, pA8, pGlue8) {
  k3 := 0; k2 := 0; rev := 0
  for i in 0 .. 8 {
    t0 := mem[pPiecePtrs + k3]; k3 := k3 + 1
    t1 := mem[pPiecePtrs + k3]; k3 := k3 + 1
    lb := mem[pPiecePtrs + k3]; k3 := k3 + 1
    F := mem[pPieceMeta + k2]; k2 := k2 + 1
    bd := mem[pPieceMeta + k2]; k2 := k2 + 1
    a := mem[pA8 + i]
    g := glueFlagP(t0, t1, lb, F, bd, a, rev)
    mem[pGlue8 + i] := g
    rev := 1 - rev
  }
  return 0
}

end

/-! ## 3. `lhBuildChordPieces`: cycle-8 skeleton lists, 8 glue flags, and `farA` cycle -/

@[expose] public section

/-- **`lhBuildChordPieces`**: builds the 16 corners and 24-edge CSR of
`letterHandleSkelDet` (`letterRing8SkelDet`), the 8 glue flags of `letterHandlePastesDet`, and the
4-chord far cycle `lhFarCycleDet` of `farA` in `letterHandleHostDet`. Returns the total length of
the 24 skeleton edge lists. -/
wram_def lhBuildChordPieces (ring8P glue8P farCycP : ℕ)
    (pBanks8, pA8, pNdsPtrs, pNdsLens, pPhiLens, pInPtrs, pInLens, pIdx24,
     pCorners, pFlat, pOff25, pPiecePtrs, pPieceMeta, pGlue8, pFarArgs) {
  flatLen := ring8P(pBanks8, pA8, pNdsPtrs, pNdsLens, pPhiLens, pInPtrs, pInLens, pIdx24,
    pCorners, pFlat, pOff25)
  u := glue8P(pPiecePtrs, pPieceMeta, pA8, pGlue8)
  pT0A := mem[pFarArgs + 0]; pT1A := mem[pFarArgs + 1]; pT2A := mem[pFarArgs + 2]
  fa := mem[pFarArgs + 3]; lenOm := mem[pFarArgs + 4]
  pI1A := mem[pFarArgs + 5]; pI2A := mem[pFarArgs + 6]
  pPhiFA := mem[pFarArgs + 7]; pPhiOA := mem[pFarArgs + 8]
  pFarCyc := mem[pFarArgs + 9]; pFarMeta := mem[pFarArgs + 10]
  fl := farCycP(pT0A, pT1A, pT2A, fa, lenOm, 4, pI1A, pI2A, pPhiFA, pPhiOA, pFarCyc, pFarMeta)
  return flatLen
}

end

end MinorDecomp
