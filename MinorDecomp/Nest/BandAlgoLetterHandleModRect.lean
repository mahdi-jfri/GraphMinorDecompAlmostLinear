/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunRect
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueStripRect
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (b) Sub-Module for the Handle Letter Program (`lhRunRectMod`)

Packages the Stage (b) handle rectangle wrapper (`lhRunRect`) into a deterministic linkable
`Module String` with distinct names and no randomness
(`lhRunRectMod_noRand`), and verifies (`lhRunRectMod_meets`) that in every placement of
`lhRunRectMod` together with `bandStripRectMod` and its glue/library modules, `"lhRunRect"` meets
`lhRunRectSpec w` in linear time `lhRunRectCost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage (b) (`lhRunRect`, calls 13–17) of the handle
Lemma 10.7 program. Calls `"bandStripRect"` from `bandStripRectMod`. -/
def lhRunRectMod : Module String :=
  ⟨[("lhRunRect", fun idx => lhRunRect (idx "bandStripRect"))]⟩

/-- Procedure names of `lhRunRectMod`. -/
def lhRunRectModNames : List String :=
  ["lhRunRect"]

end

public theorem lhRunRectMod_noRand : lhRunRectMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **Verification of `lhRunRectMod`:** in every placement of `lhRunRectMod`, `bandStripRectMod`,
`lcGlueStripRectMod`, `lcGlueBaseMod`, `lcGlueChordsMod`, `bandCropMod`, `bandLayersMod`, and
`bandRectMod`, `"lhRunRect"` meets `lhRunRectSpec w` in linear time `lhRunRectCost`. -/
public theorem lhRunRectMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lhRunRectMod.Placed p idx)
    (hBSR : bandStripRectMod.Placed p idx)
    (hGSR : lcGlueStripRectMod.Placed p idx)
    (hGB : lcGlueBaseMod.Placed p idx)
    (hGC : lcGlueChordsMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx)
    (hBR : bandRectMod.Placed p idx) :
    Meets w p (idx "lhRunRect") ((lhRunRectSpec w).withCost fun x _ => lhRunRectCost x.1 x.2) :=
  lhRunRect_meets (hpl.get (n := "lhRunRect") (by simp [lhRunRectMod]; rfl))
    (lcGlueStripRectMod_bandStripRect_meets (w := w) hBSR hGSR hGB hGC hBC hBL hBR)

end MinorDecomp
