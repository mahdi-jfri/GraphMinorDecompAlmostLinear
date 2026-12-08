/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePlanarFilt
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereHelpers
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereArcs
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueBase
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueChords
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Picture Glue Sub-Module (`lpGlueMod`)

Packages the three glue procedures called by the finished planar picture stages (Stages 2a and
(b)–(d)) that are not already held by any existing glue or library sub-module (`lcGlueBaseMod`,
`lcGlueChordsMod`, `lcGlueHostMod`, `lcGlueStripRectMod`, `bandCropMod`, `bandLayersMod`,
`bandRectMod`, `bandPasteMod`, `bandStripRectMod`, `bandLetterBuildMod`):

- `"lpRemapChordRow"` (`BandAlgoGluePlanarFilt`, called by Stage (c) `lpRunRefBand`);
- `"lcRunMidPath"` (`BandAlgoLetterCrossRunSphereHelpers`, called by Stage (d) `lpRunCycles`);
- `"lhRunTxOffs"` (`BandAlgoLetterHandleRunSphereArcs`, called by Stage (d) `lpRunCycles`).

Proves `lpGlueMod_noRand` and verification theorems
for all three entries.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM glue sub-module for the planar picture stages (`"lpRemapChordRow"`,
`"lcRunMidPath"`, `"lhRunTxOffs"`). Calls `"bl.copyOff"` (`bandLayersMod`), `"lcMapSliceOff"`
(`lcGlueBaseMod`), and `"lcCopyRevSlice"` (`lcGlueChordsMod`). -/
def lpGlueMod : Module String :=
  ⟨[("lpRemapChordRow", fun idx => lpRemapChordRow (idx "bl.copyOff") (idx "lcMapSliceOff")),
    ("lcRunMidPath", fun idx => lcRunMidPath (idx "lcCopyRevSlice")),
    ("lhRunTxOffs", fun _ => lhRunTxOffs)]⟩

/-- Procedure names of `lpGlueMod`. -/
def lpGlueModNames : List String :=
  ["lpRemapChordRow", "lcRunMidPath", "lhRunTxOffs"]

end

public theorem lpGlueMod_noRand : lpGlueMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-! ## Entry Verification Theorems for `lpGlueMod` -/

public section

theorem lpGlueMod_remapChordRow_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpGlueMod.Placed p idx)
    (hGB : lcGlueBaseMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lpRemapChordRow")
      ((lpRemapChordRowSpec w).withCost fun _ _ => lpRemapChordRowCost) :=
  lpRemapChordRow_meets
    (hpl.get (n := "lpRemapChordRow") (by simp [lpGlueMod]; rfl))
    (layerCopyOff_meets (hBL.get (n := "bl.copyOff") (by simp [bandLayersMod]; rfl)))
    (lcGlueBaseMod_mapSliceOff_meets (w := w) hGB)

theorem lpGlueMod_runMidPath_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpGlueMod.Placed p idx)
    (hGC : lcGlueChordsMod.Placed p idx) :
    Meets w p (idx "lcRunMidPath")
      ((lcRunMidPathSpec w).withCost fun x _ => lcRunMidPathCost x) :=
  lcRunMidPath_meets
    (hpl.get (n := "lcRunMidPath") (by simp [lpGlueMod]; rfl))
    (lcGlueChordsMod_copyRevSlice_meets (w := w) hGC)

theorem lpGlueMod_runTxOffs_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpGlueMod.Placed p idx) :
    Meets w p (idx "lhRunTxOffs")
      ((lhRunTxOffsSpec w).withCost fun paths _ => lhRunTxOffsCost paths.length) :=
  lhRunTxOffs_meets (hpl.get (n := "lhRunTxOffs") (by simp [lpGlueMod]; rfl))

end

end MinorDecomp
