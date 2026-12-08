/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLhRunRefine
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueBase
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (c) Sub-Module for the Handle Letter Program (`lhRunRefineMod`)

Packages the Stage (c) handle map-refinement wrapper (`lhRunRefine`) into a deterministic linkable
`Module String` with distinct names and no randomness
(`lhRunRefineMod_noRand`), and verifies (`lhRunRefineMod_meets`) that in every placement of
`lhRunRefineMod`, `lcGlueBaseMod`, `bandLayersMod`, and `bandRectMod`, `"lhRunRefine"` meets
`lhRunRefineSpec w` in linear time `lhRunRefineCost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage (c) (`lhRunRefine`, calls 18–20) of the handle
Lemma 10.7 program. Calls `"bandRefineMap"` from `lcGlueBaseMod`. -/
def lhRunRefineMod : Module String :=
  ⟨[("lhRunRefine", fun idx => lhRunRefine (idx "bandRefineMap"))]⟩

/-- Procedure names of `lhRunRefineMod`. -/
def lhRunRefineModNames : List String :=
  ["lhRunRefine"]

end

public theorem lhRunRefineMod_noRand : lhRunRefineMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **Verification of `lhRunRefineMod`:** in every placement of `lhRunRefineMod`, `lcGlueBaseMod`,
`bandLayersMod`, and `bandRectMod`, `"lhRunRefine"` meets `lhRunRefineSpec w` in linear time
`lhRunRefineCost`. -/
public theorem lhRunRefineMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lhRunRefineMod.Placed p idx)
    (hGB : lcGlueBaseMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx)
    (hBR : bandRectMod.Placed p idx) :
    Meets w p (idx "lhRunRefine") ((lhRunRefineSpec w).withCost fun x _ =>
      lhRunRefineCost x.1 x.2) :=
  lhRunRefine_meets (hpl.get (n := "lhRunRefine") (by simp [lhRunRefineMod]; rfl))
    (lcGlueBaseMod_bandRefineMap_meets (w := w) hGB hBL hBR)

end MinorDecomp
