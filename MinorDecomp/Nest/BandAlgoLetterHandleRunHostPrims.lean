/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDefs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereHelpers
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Handle Base Table Writers (`BandAlgoLetterHandleRunHostPrims`)

Two small Stage (e) procedures writing the 48-word handle skeleton base tables:
1. `lhRunHostWriteT1`: writes `handleBaseT1` (48 words) using 4 calls to `lcWrite10`.
2. `lhRunHostWriteVCls`: writes `handleBaseVCls` (48 words) using 4 calls to `lcWrite10`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Write the 48-word `handleBaseT1` table at `pT1` (4 calls to `lcWrite10` + 8 stores). -/
wram_def lhRunHostWriteT1 (write10 : ℕ) (pT1) {
  r := write10(pT1, 0, 29, 4, 39, 34, 1, 8, 32, 45, 5, 12)
  r := write10(pT1, 10, 47, 42, 9, 16, 40, 33, 13, 20, 35, 38)
  r := write10(pT1, 20, 17, 24, 36, 41, 21, 28, 43, 46, 25, 0)
  r := write10(pT1, 30, 44, 37, 6, 15, 3, 18, 22, 31, 19, 2)
  mem[pT1 + 40] := 14; mem[pT1 + 41] := 23; mem[pT1 + 42] := 11; mem[pT1 + 43] := 26
  mem[pT1 + 44] := 30; mem[pT1 + 45] := 7; mem[pT1 + 46] := 27; mem[pT1 + 47] := 10
  return 0
}

def lhRunHostWriteT1Spec (w : ℕ) : Spec Unit where
  pre := fun _ args =>
    ⨆ (pT1 : ℕ),
      ⌜args = [pT1] ∧ pT1 + 48 < 2 ^ w ∧ 48 < 2 ^ w⌝ *
      Assn.free pT1 48
  post := fun _ args ret =>
    ⨆ (pT1 : ℕ),
      ⌜args = [pT1] ∧ ret = 0⌝ *
      Assn.list pT1 handleBaseT1

def lhRunHostWriteT1Cost : ℕ := 1200

/-- Write the 48-word `handleBaseVCls` table at `pVCls` (4 calls to `lcWrite10` + 8 stores). -/
wram_def lhRunHostWriteVCls (write10 : ℕ) (pVCls) {
  r := write10(pVCls, 0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 3)
  r := write10(pVCls, 10, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5)
  r := write10(pVCls, 20, 5, 6, 5, 6, 6, 7, 6, 7, 7, 0)
  r := write10(pVCls, 30, 7, 0, 1, 4, 1, 4, 5, 0, 5, 0)
  mem[pVCls + 40] := 3; mem[pVCls + 41] := 6; mem[pVCls + 42] := 3; mem[pVCls + 43] := 6
  mem[pVCls + 44] := 7; mem[pVCls + 45] := 2; mem[pVCls + 46] := 7; mem[pVCls + 47] := 2
  return 0
}

def lhRunHostWriteVClsSpec (w : ℕ) : Spec Unit where
  pre := fun _ args =>
    ⨆ (pVCls : ℕ),
      ⌜args = [pVCls] ∧ pVCls + 48 < 2 ^ w ∧ 48 < 2 ^ w⌝ *
      Assn.free pVCls 48
  post := fun _ args ret =>
    ⨆ (pVCls : ℕ),
      ⌜args = [pVCls] ∧ ret = 0⌝ *
      Assn.list pVCls handleBaseVCls

def lhRunHostWriteVClsCost : ℕ := 1200

end

public section

set_option maxHeartbeats 600000 in
theorem lhRunHostWriteT1_meets {w : ℕ} {p : Program} {fn write10 : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostWriteT1 write10))
    (hw10 : Meets w p write10 ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost)) :
    Meets w p fn ((lhRunHostWriteT1Spec w).withCost fun _ _ => lhRunHostWriteT1Cost) := by
  sep_enter _ with hp1 hw48
  dsimp only [lhRunHostWriteT1Cost]
  sep_apply (show Assn.free pT1 48 = Assn.list pT1 ([] ++ List.replicate 48 0) from rfl)
  sep_step from (⟨[], 48, 29, 4, 39, 34, 1, 8, 32, 45, 5, 12⟩ : Write10Input)
  sep_step from (⟨[29, 4, 39, 34, 1, 8, 32, 45, 5, 12], 38,
    47, 42, 9, 16, 40, 33, 13, 20, 35, 38⟩ : Write10Input)
  sep_step from (⟨[29, 4, 39, 34, 1, 8, 32, 45, 5, 12] ++ [47, 42, 9, 16, 40, 33, 13, 20, 35, 38],
    28, 17, 24, 36, 41, 21, 28, 43, 46, 25, 0⟩ : Write10Input)
  sep_step from (⟨[29, 4, 39, 34, 1, 8, 32, 45, 5, 12] ++ [47, 42, 9, 16, 40, 33, 13, 20, 35, 38] ++
    [17, 24, 36, 41, 21, 28, 43, 46, 25, 0], 18,
    44, 37, 6, 15, 3, 18, 22, 31, 19, 2⟩ : Write10Input)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  dsimp only [lcWrite10Cost]
  sep_run

set_option maxHeartbeats 600000 in
theorem lhRunHostWriteVCls_meets {w : ℕ} {p : Program} {fn write10 : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostWriteVCls write10))
    (hw10 : Meets w p write10 ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost)) :
    Meets w p fn ((lhRunHostWriteVClsSpec w).withCost fun _ _ => lhRunHostWriteVClsCost) := by
  sep_enter _ with hp1 hw48
  dsimp only [lhRunHostWriteVClsCost]
  sep_apply (show Assn.free pVCls 48 = Assn.list pVCls ([] ++ List.replicate 48 0) from rfl)
  sep_step from (⟨[], 48, 0, 1, 0, 1, 1, 2, 1, 2, 2, 3⟩ : Write10Input)
  sep_step from (⟨[0, 1, 0, 1, 1, 2, 1, 2, 2, 3], 38,
    2, 3, 3, 4, 3, 4, 4, 5, 4, 5⟩ : Write10Input)
  sep_step from (⟨[0, 1, 0, 1, 1, 2, 1, 2, 2, 3] ++ [2, 3, 3, 4, 3, 4, 4, 5, 4, 5],
    28, 5, 6, 5, 6, 6, 7, 6, 7, 7, 0⟩ : Write10Input)
  sep_step from (⟨[0, 1, 0, 1, 1, 2, 1, 2, 2, 3] ++ [2, 3, 3, 4, 3, 4, 4, 5, 4, 5] ++
    [5, 6, 5, 6, 6, 7, 6, 7, 7, 0], 18,
    7, 0, 1, 4, 1, 4, 5, 0, 5, 0⟩ : Write10Input)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  dsimp only [lcWrite10Cost]
  sep_run

end

end MinorDecomp
