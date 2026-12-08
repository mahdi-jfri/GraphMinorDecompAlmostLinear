/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesOk
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Descriptor of Stage (d) (`lpRunCyclesWriteDesc`)

Stage (d) keeps its six CSR tables in one block at `t`: table `k` (in the order `D1` vertices,
`D1` edges, `Γ1`, `D2` vertices, `D2` edges, `Γ2`) has its flat list at `t + k * W` and its
`nLev + 1` offsets at `t + k * W + capV`, where `W = capV + nLev + 1` (`lpRunCycOutPtrs`).
`lpRunCyclesWriteDesc` writes the 18-word descriptor of `lpRunCyclesDesc` at `pd`: the twelve
pointers, then the six flat lengths, which it reads as the last offsets.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Write the descriptor of the six tables in the block at `t` to `pd`. -/
wram_def lpRunCyclesWriteDesc (pd, t, capV, nLev) {
  W := capV + nLev + 1
  l1 := mem[t + capV + nLev]
  l2 := mem[t + W + capV + nLev]
  l3 := mem[t + 3 * W + capV + nLev]
  l4 := mem[t + 4 * W + capV + nLev]
  l5 := mem[t + 2 * W + capV + nLev]
  l6 := mem[t + 5 * W + capV + nLev]
  mem[pd] := t
  mem[pd + 1] := t + capV
  mem[pd + 2] := t + W
  mem[pd + 3] := t + W + capV
  mem[pd + 4] := t + 3 * W
  mem[pd + 5] := t + 3 * W + capV
  mem[pd + 6] := t + 4 * W
  mem[pd + 7] := t + 4 * W + capV
  mem[pd + 8] := t + 2 * W
  mem[pd + 9] := t + 2 * W + capV
  mem[pd + 10] := t + 5 * W
  mem[pd + 11] := t + 5 * W + capV
  mem[pd + 12] := l1
  mem[pd + 13] := l2
  mem[pd + 14] := l3
  mem[pd + 15] := l4
  mem[pd + 16] := l5
  mem[pd + 17] := l6
  return 0
}

/-- The pointers of the six tables in the block at `t`, with the descriptor at `hp`. -/
def lpRunCycOutPtrs (hp t capV nLev : ℕ) : LpRunCyclesPtrs :=
  let W := capV + nLev + 1
  ⟨hp, t, t + capV, t + W, t + W + capV, t + 3 * W, t + 3 * W + capV, t + 4 * W,
    t + 4 * W + capV, t + 2 * W, t + 2 * W + capV, t + 5 * W, t + 5 * W + capV⟩

/-- Input of `lpRunCyclesWriteDesc`: the block, the sizes, and the six offset lists. -/
structure LpRunCycDescIn where
  t : ℕ
  capV : ℕ
  nLev : ℕ
  OV1 : List ℕ
  OE1 : List ℕ
  OG1 : List ℕ
  OV2 : List ℕ
  OE2 : List ℕ
  OG2 : List ℕ

/-- The descriptor that `lpRunCyclesWriteDesc` writes. -/
def LpRunCycDescIn.desc (y : LpRunCycDescIn) (hp : ℕ) : List ℕ :=
  let pt := lpRunCycOutPtrs hp y.t y.capV y.nLev
  [pt.pD1VF, pt.pD1VO, pt.pD1EF, pt.pD1EO, pt.pD2VF, pt.pD2VO, pt.pD2EF, pt.pD2EO,
    pt.pG1F, pt.pG1O, pt.pG2F, pt.pG2O,
    y.OV1.getD y.nLev 0, y.OE1.getD y.nLev 0, y.OV2.getD y.nLev 0, y.OE2.getD y.nLev 0,
    y.OG1.getD y.nLev 0, y.OG2.getD y.nLev 0]

/-- The six offset lists in the block at `t`. -/
def lpRunCycOffs (y : LpRunCycDescIn) : Assn :=
  let W := y.capV + y.nLev + 1
  Assn.list (y.t + y.capV) y.OV1 * Assn.list (y.t + W + y.capV) y.OE1 *
  Assn.list (y.t + 2 * W + y.capV) y.OG1 * Assn.list (y.t + 3 * W + y.capV) y.OV2 *
  Assn.list (y.t + 4 * W + y.capV) y.OE2 * Assn.list (y.t + 5 * W + y.capV) y.OG2

/-- Spec of `lpRunCyclesWriteDesc`. -/
def lpRunCyclesWriteDescSpec (w : ℕ) : Spec LpRunCycDescIn where
  pre := fun y args =>
    ⨆ (pd : ℕ),
      ⌜args = [pd, y.t, y.capV, y.nLev] ∧ y.OV1.length = y.nLev + 1 ∧
        y.OE1.length = y.nLev + 1 ∧ y.OG1.length = y.nLev + 1 ∧ y.OV2.length = y.nLev + 1 ∧
        y.OE2.length = y.nLev + 1 ∧ y.OG2.length = y.nLev + 1 ∧ pd + 18 < 2 ^ w ∧
        y.t + 6 * (y.capV + y.nLev + 1) < 2 ^ w⌝ *
      lpRunCycOffs y * Assn.free pd 18
  post := fun y args ret =>
    ⨆ (pd : ℕ),
      ⌜args = [pd, y.t, y.capV, y.nLev] ∧ ret = 0⌝ *
      lpRunCycOffs y * Assn.list pd (y.desc pd)

end

/-- Time of `lpRunCyclesWriteDesc`. -/
@[expose] public def lpRunCyclesWriteDescCost : ℕ := 300

set_option maxHeartbeats 1000000 in
public theorem lpRunCyclesWriteDesc_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpRunCyclesWriteDesc) :
    Meets w p fn ((lpRunCyclesWriteDescSpec w).withCost fun _ _ => lpRunCyclesWriteDescCost) := by
  sep_enter y with h1 h2 h3 h4 h5 h6 hpd ht
  dsimp only [lpRunCyclesWriteDescCost]
  simp only [lpRunCycOffs]
  sep_apply (show Assn.free pd 18 =
      Assn.list pd [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] from rfl)
  sep_step
  subst hW
  sep_step; rw [← List.getD_eq_getElem _ 0] at hl1; subst hl1
  sep_step; rw [← List.getD_eq_getElem _ 0] at hl2; subst hl2
  sep_step; rw [← List.getD_eq_getElem _ 0] at hl3; subst hl3
  sep_step; rw [← List.getD_eq_getElem _ 0] at hl4; subst hl4
  sep_step; rw [← List.getD_eq_getElem _ 0] at hl5; subst hl5
  sep_step; rw [← List.getD_eq_getElem _ 0] at hl6; subst hl6
  sep_run
  all_goals simp only [LpRunCycDescIn.desc, lpRunCycOutPtrs, lpRunCycOffs, List.set_cons_succ,
    List.set_cons_zero]
  all_goals sep_entail

end MinorDecomp
