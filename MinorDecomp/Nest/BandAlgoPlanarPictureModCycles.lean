/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCycles
public import MinorDecomp.Nest.BandAlgoPlanarPictureModGlue
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Sub-Module for the Planar Picture Program (`lpRunCyclesMod`)

Packages all 16 Stage (d) (`lpRunCycles`, level cycles of the planar band surface) procedures
into a deterministic linkable `Module String` with pairwise distinct names and no randomness
(`lpRunCyclesMod_noRand`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage (d) (`lpRunCycles`) of the planar Lemma 10.7
picture program. Reuses `lpGlueMod`, `lcGlueBaseMod`, `lcGlueChordsMod`, `bandCropMod`, and
`bandLayersMod`. -/
def lpRunCyclesMod : Module String :=
  ⟨[("lpRunCyclesFetch", fun idx => lpRunCyclesFetch (idx "bl.copyOff")),
    ("lpRunCyclesRing", fun idx => lpRunCyclesRing
      (idx "lpRunCyclesFetch") (idx "lcSetSlice")),
    ("lpRunCyclesRay", fun idx => lpRunCyclesRay
      (idx "lpRunCyclesFetch") (idx "bc.lastInMask")),
    ("lpRunCyclesRail", fun idx => lpRunCyclesRail (idx "bl.copyOff")),
    ("lpRunCyclesRailRays", fun idx => lpRunCyclesRailRays
      (idx "lpRunCyclesRay") (idx "lpRunCyclesRail")),
    ("lpRunCyclesGather", fun idx => lpRunCyclesGather
      (idx "lpRunCyclesRing") (idx "lpRunCyclesRailRays")),
    ("lpRunCyclesSplice", fun idx => lpRunCyclesSplice (idx "lcCopyRevSlice")),
    ("lpRunCyclesSide", fun idx => lpRunCyclesSide
      (idx "lcCycleArcAvoidingProc") (idx "lcRunMidPath")
      (idx "lpRunCyclesSplice") (idx "bandTraceCycle")),
    ("lpRunCyclesOpen", fun idx => lpRunCyclesOpen (idx "lpRunCyclesSide")),
    ("lpRunCyclesPair", fun idx => lpRunCyclesPair (idx "lpRunCyclesOpen")),
    ("lpRunCyclesLevel", fun idx => lpRunCyclesLevel
      (idx "lpRunCyclesGather") (idx "lpRunCyclesPair")),
    ("lpRunCyclesLoop", fun idx => lpRunCyclesLoop (idx "lpRunCyclesLevel")),
    ("lpRunCyclesWriteDesc", fun _ => lpRunCyclesWriteDesc),
    ("lpRunCyclesRun", fun idx => lpRunCyclesRun
      (idx "lpRunCyclesLoop") (idx "lpRunCyclesWriteDesc")),
    ("lpRunCyclesPrep", fun idx => lpRunCyclesPrep
      (idx "lcNodeMask") (idx "lcEdgeCellTab") (idx "lhRunTxOffs")),
    ("lpRunCycles", fun idx => lpRunCycles
      (idx "lpRunCyclesPrep") (idx "lpRunCyclesRun"))]⟩

/-- Procedure names of `lpRunCyclesMod`. -/
def lpRunCyclesModNames : List String :=
  ["lpRunCyclesFetch", "lpRunCyclesRing", "lpRunCyclesRay", "lpRunCyclesRail",
   "lpRunCyclesRailRays", "lpRunCyclesGather", "lpRunCyclesSplice", "lpRunCyclesSide",
   "lpRunCyclesOpen", "lpRunCyclesPair", "lpRunCyclesLevel", "lpRunCyclesLoop",
   "lpRunCyclesWriteDesc", "lpRunCyclesRun", "lpRunCyclesPrep", "lpRunCycles"]

end

public theorem lpRunCyclesMod_noRand : lpRunCyclesMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

end MinorDecomp
