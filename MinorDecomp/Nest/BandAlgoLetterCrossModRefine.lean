/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunRefine
public import MinorDecomp.Nest.BandAlgoLayersMain
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (c) Sub-Module for the Crosscap Letter Program (`lcRunRefineMod`)

Packages the two Stage (c) (`lcRunRefine` and `lcRunRefineDescBuild`) procedures into a
deterministic linkable `Module String` with pairwise distinct names
and no randomness (`lcRunRefineMod_noRand`), and verifies (`lcRunRefineMod_meets`) that in every
placement of `lcRunRefineMod` and `bandLayersMod`, given `"bandRefineMap"` meeting
`bandRefineMapSpec w`, `"lcRunRefine"` meets `lcRunRefineSpec w` in linear time `lcRunRefineCost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage (c) (`lcRunRefine`, calls 15–17) of the crosscap
Lemma 10.7 program. Calls `"bandRefineMap"` and `"bl.copyOff"` (from `bandLayersMod`). -/
def lcRunRefineMod : Module String :=
  ⟨[("lcRunRefineDescBuild", fun idx => lcRunRefineDescBuild (idx "bl.copyOff")),
    ("lcRunRefine", fun idx => lcRunRefine (idx "bandRefineMap") (idx "lcRunRefineDescBuild"))]⟩

/-- Procedure names of `lcRunRefineMod`. -/
def lcRunRefineModNames : List String :=
  ["lcRunRefineDescBuild", "lcRunRefine"]

end

public theorem lcRunRefineMod_noRand : lcRunRefineMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **Verification of `lcRunRefineMod`:** in every placement of `lcRunRefineMod` and
`bandLayersMod`, given `"bandRefineMap"` meeting `bandRefineMapSpec w` in time
`bandRefineMapCost`, `"lcRunRefine"` meets `lcRunRefineSpec w` in linear time
`lcRunRefineCost`. -/
public theorem lcRunRefineMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcRunRefineMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx)
    (hRM : Meets w p (idx "bandRefineMap") ((bandRefineMapSpec w).withCost fun x _ =>
      bandRefineMapCost x)) :
    Meets w p (idx "lcRunRefine") ((lcRunRefineSpec w).withCost fun x _ =>
      lcRunRefineCost x.1 x.2) := by
  have hCopy : Meets w p (idx "bl.copyOff") ((layerCopyOffSpec w).withCost fun x _ =>
      45 * x.2.2.1 + 20) :=
    layerCopyOff_meets (hBL.get (n := "bl.copyOff") (by simp [bandLayersMod]; rfl))
  have hDB := lcRunRefineDescBuild_meets
    (hpl.get (n := "lcRunRefineDescBuild") (by simp [lcRunRefineMod]; rfl)) hCopy
  exact lcRunRefine_meets (hpl.get (n := "lcRunRefine") (by simp [lcRunRefineMod]; rfl)) hRM hDB

end MinorDecomp
