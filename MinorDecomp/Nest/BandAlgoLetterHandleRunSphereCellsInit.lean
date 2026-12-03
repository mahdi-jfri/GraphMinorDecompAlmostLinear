/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereCellsMath
import WordRAM.Sep.Tactic

/-!
# Stage (d), Part 3b-i: Header Initializer for `lhRunSphereCells` (`lhRunSphCellsInit`)

Fills the 8-word source pointer schedule `hp[0..7]` and the 11-word output buffer pointer table
`hp[12..22]`, returning `lhRunSphCellsEdgePtr hp capN capP capV capE`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Cost of `lhRunSphCellsInit` (constant). -/
def lhRunSphCellsInitCost : ℕ := 600

/-- Write `hp[0..7] = [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0]` and
`hp[12..22] = (lhRunSphCellsQPtrs hp capN capP capV capE).words`, returning `qEdgeCell`. -/
wram_def lhRunSphCellsInit (pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE, hp) {
  mem[hp + 0] := pSrcA
  mem[hp + 1] := pSrcR1
  mem[hp + 2] := pSrcA
  mem[hp + 3] := pSrcR0
  mem[hp + 4] := pSrcA
  mem[hp + 5] := pSrcR1
  mem[hp + 6] := pSrcA
  mem[hp + 7] := pSrcR0
  p := hp + 23
  mem[hp + 12] := p
  p := p + capN
  mem[hp + 13] := p
  p := p + capN
  mem[hp + 14] := p
  p := p + capN
  mem[hp + 15] := p
  p := p + capN
  mem[hp + 16] := p
  p := p + 10 * capN
  mem[hp + 17] := p
  p := p + capP
  mem[hp + 18] := p
  p := p + capN + 1
  mem[hp + 19] := p
  p := p + capV
  mem[hp + 20] := p
  p := p + capN + 1
  mem[hp + 21] := p
  p := p + capE
  mem[hp + 22] := p
  return p + capN + 1
}

/-- Specification of `lhRunSphCellsInit`. -/
def lhRunSphCellsInitSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE) args =>
    ⨆ (hp : ℕ),
      ⌜args = [pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE, hp] ∧
        pSrcA < 2 ^ w ∧ pSrcR0 < 2 ^ w ∧ pSrcR1 < 2 ^ w ∧
        lhRunSphCellsEdgePtr hp capN capP capV capE < 2 ^ w⌝ *
      Assn.free hp 8 *
      Assn.free (hp + 12) 11
  post := fun (pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE) args ret =>
    ⨆ (hp : ℕ),
      ⌜args = [pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE, hp] ∧
        ret = lhRunSphCellsEdgePtr hp capN capP capV capE⌝ *
      Assn.list hp [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0] *
      Assn.list (hp + 12) (lhRunSphCellsQPtrs hp capN capP capV capE).words

end

set_option maxHeartbeats 400000 in
/-- Verification of `lhRunSphCellsInit`. -/
public theorem lhRunSphCellsInit_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hfn : p.procs[fn]? = some lhRunSphCellsInit) :
    Meets w p fn ((lhRunSphCellsInitSpec w).withCost fun _ _ => lhRunSphCellsInitCost) := by
  sep_enter ⟨pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE⟩ with hA hR0 hR1 hFit
  dsimp only [lhRunSphCellsEdgePtr, lhRunSphCellsInitCost] at *
  sep_apply (show Assn.free hp 8 = Assn.list hp (List.replicate 8 0) by rfl)
  sep_apply (show Assn.free (hp + 12) 11 = Assn.list (hp + 12) (List.replicate 11 0) by rfl)
  generalize hr8 : List.replicate 8 0 = r8
  generalize hr11 : List.replicate 11 0 = r11
  have hr8L : r8.length = 8 := by rw [← hr8]; simp
  have hr11L : r11.length = 11 := by rw [← hr11]; simp
  iterate 30 sep_step
  subst_vars
  have h8 : ((((((((List.replicate 8 0).set 0 pSrcA).set 1 pSrcR1).set 2 pSrcA).set 3 pSrcR0).set 4
      pSrcA).set 5 pSrcR1).set 6 pSrcA).set 7 pSrcR0 =
      [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0] := rfl
  let a0 := hp + 23
  let a1 := a0 + capN
  let a2 := a1 + capN
  let a3 := a2 + capN
  let a4 := a3 + capN
  let a5 := a4 + 10 * capN
  let a6 := a5 + capP
  let a7 := a6 + capN + 1
  let a8 := a7 + capV
  let a9 := a8 + capN + 1
  let a10 := a9 + capE
  let l0 := (List.replicate 11 0).set 0 a0
  let l1 := l0.set 1 a1
  let l2 := l1.set 2 a2
  let l3 := l2.set 3 a3
  let l4 := l3.set 4 a4
  let l5 := l4.set 5 a5
  let l6 := l5.set 6 a6
  let l7 := l6.set 7 a7
  let l8 := l7.set 8 a8
  let l9 := l8.set 9 a9
  let l10 := l9.set 10 a10
  have h11 : l10 = (lhRunSphCellsQPtrs hp capN capP capV capE).words := by
    have hEval : l10 = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] := rfl
    rw [hEval]
    dsimp only [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
      lhRunSphCellsQPtrs, LhRunSphQPtrs.words]
    simp only [List.cons.injEq, and_true, true_and]
    exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega, by wr_omega⟩
  sep_apply (show Assn.list hp _ =
      Assn.list hp [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0] by rw [h8])
  sep_apply (show Assn.list (hp + 12) l10 =
      Assn.list (hp + 12) (lhRunSphCellsQPtrs hp capN capP capV capE).words by rw [h11])
  sep_step
  dsimp only [lhRunSphCellsEdgePtr, lhRunSphCellsInitCost] at *; wr_omega

end MinorDecomp
