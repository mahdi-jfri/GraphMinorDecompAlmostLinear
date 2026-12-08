/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WordRAM.Model
public import WordRAM.Sep.Layout
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDefs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Core Summary Header Writer (`lcRunHostWriteHdr`)

Writes the 13-word Stage (e) core summary header at `[hp, hp + 13)` in constant time:
`[pHMap, pMpA, pMpR, pMpN, bdryN, pGamFlat, gamLen, pSideN, pOtnN, pSideA, pOtnA, pSideR, pOtnR]`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-- Constant cost of `lcRunHostWriteHdr`. -/
def lcRunHostWriteHdrCost : ℕ := 150

/-- Write the 13-word Stage (e) core summary header at `[hp, hp + 13)`. -/
wram_def lcRunHostWriteHdr (hp, S, pHMap, fAF, fRF, bdryN, gamLen) {
  pBuf := hp + 38
  mem[hp + 0] := pHMap
  mem[hp + 1] := pBuf + 6268 * S + 3
  mem[hp + 2] := pBuf + 6268 * S + 3 + fAF
  mem[hp + 3] := pBuf + 6268 * S + 3 + fAF + fRF
  mem[hp + 4] := bdryN
  mem[hp + 5] := pBuf + 1757 * S
  mem[hp + 6] := gamLen
  mem[hp + 7] := pBuf + 2007 * S
  mem[hp + 8] := pBuf + 2507 * S
  mem[hp + 9] := pBuf + 1577 * S
  mem[hp + 10] := pBuf + 1579 * S
  mem[hp + 11] := pBuf + 1627 * S
  mem[hp + 12] := pBuf + 1629 * S
  return 0
}

/-- Specification of `lcRunHostWriteHdr`. -/
def lcRunHostWriteHdrSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (hp, S, pHMap, fAF, fRF, bdryN, gamLen) args =>
    ⌜args = [hp, S, pHMap, fAF, fRF, bdryN, gamLen] ∧
      1 ≤ S ∧ hp + 38 + 6268 * S + 3 + fAF + fRF < 2 ^ w ∧
      pHMap < 2 ^ w ∧ bdryN < 2 ^ w ∧ gamLen < 2 ^ w⌝ *
    Assn.free hp 13
  post := fun (hp, S, pHMap, fAF, fRF, bdryN, gamLen) args ret =>
    ⌜args = [hp, S, pHMap, fAF, fRF, bdryN, gamLen] ∧ ret = 0⌝ *
    Assn.list hp [pHMap,
      hp + 38 + 6268 * S + 3,
      hp + 38 + 6268 * S + 3 + fAF,
      hp + 38 + 6268 * S + 3 + fAF + fRF,
      bdryN, hp + 38 + 1757 * S, gamLen,
      hp + 38 + 2007 * S, hp + 38 + 2507 * S,
      hp + 38 + 1577 * S, hp + 38 + 1579 * S,
      hp + 38 + 1627 * S, hp + 38 + 1629 * S]

end

private theorem list13_pts_wh (p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ) :
    Assn.list p [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] =
    (p ↦ a0) * (p + 1 ↦ a1) * (p + 2 ↦ a2) * (p + 3 ↦ a3) * (p + 4 ↦ a4) * (p + 5 ↦ a5) *
    (p + 6 ↦ a6) * (p + 7 ↦ a7) * (p + 8 ↦ a8) * (p + 9 ↦ a9) * (p + 10 ↦ a10) *
    (p + 11 ↦ a11) * (p + 12 ↦ a12) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, add_assoc]
  ac_rfl

set_option maxHeartbeats 400000 in
/-- Correctness and constant cost of `lcRunHostWriteHdr`. -/
public theorem lcRunHostWriteHdr_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hproc : p.procs[fn]? = some lcRunHostWriteHdr) :
    Meets w p fn ((lcRunHostWriteHdrSpec w).withCost fun _ _ => lcRunHostWriteHdrCost) := by
  sep_enter ⟨hp, S, pHMap, fAF, fRF, bdryN, gamLen⟩ with hS1 hW hpMW hbNW hgLW
  dsimp only [lcRunHostWriteHdrCost] at *
  sep_apply (show Assn.free hp 13 =
      Assn.list hp [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] from rfl)
  sep_apply (list13_pts_wh hp 0 0 0 0 0 0 0 0 0 0 0 0 0)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (list13_pts_wh hp pHMap (hp + 38 + 6268 * S + 3) (hp + 38 + 6268 * S + 3 + fAF)
    (hp + 38 + 6268 * S + 3 + fAF + fRF) bdryN (hp + 38 + 1757 * S) gamLen
    (hp + 38 + 2007 * S) (hp + 38 + 2507 * S) (hp + 38 + 1577 * S) (hp + 38 + 1579 * S)
    (hp + 38 + 1627 * S) (hp + 38 + 1629 * S)).symm
  dsimp only [lcRunHostWriteHdrSpec]
  sep_run

end MinorDecomp
