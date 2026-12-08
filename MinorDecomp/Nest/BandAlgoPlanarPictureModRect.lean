/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRect
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueStripRect
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (b) Sub-Module for the Planar Picture Program (`lpRunRectMod`)

Packages the two Stage (b) (`lpRunRect` and `lpRunRectDescPerm`) procedures into a deterministic
linkable `Module String` with pairwise distinct names and no
randomness (`lpRunRectMod_noRand`), and verifies (`lpRunRectMod_meets`,
`lpRunRectMod_meets_placed`) that `"lpRunRect"` meets `lpRunRectSpec w` in linear time
`lpRunRectCost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage (b) (`lpRunRect`, calls 12–14) of the planar
Lemma 10.7 picture program. Calls `"bandStripRect"` and `"bl.copyOff"` (from `bandLayersMod`). -/
def lpRunRectMod : Module String :=
  ⟨[("lpRunRectDescPerm", fun idx => lpRunRectDescPerm (idx "bl.copyOff")),
    ("lpRunRect", fun idx => lpRunRect (idx "bandStripRect") (idx "lpRunRectDescPerm"))]⟩

/-- Procedure names of `lpRunRectMod`. -/
def lpRunRectModNames : List String :=
  ["lpRunRectDescPerm", "lpRunRect"]

end

public theorem lpRunRectMod_noRand : lpRunRectMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **Verification of `lpRunRectMod`:** in every placement of `lpRunRectMod` and `bandLayersMod`,
given `"bandStripRect"` meeting `bandStripRectSpec w` in time `bandStripRectCost`, `"lpRunRect"`
meets `lpRunRectSpec w` in linear time `lpRunRectCost`. -/
public theorem lpRunRectMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpRunRectMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx)
    (hSR : Meets w p (idx "bandStripRect") ((bandStripRectSpec w).withCost fun x _ =>
      bandStripRectCost x)) :
    Meets w p (idx "lpRunRect") ((lpRunRectSpec w).withCost fun x _ => lpRunRectCost x.1 x.2) := by
  have hCopy : Meets w p (idx "bl.copyOff") ((layerCopyOffSpec w).withCost fun x _ =>
      45 * x.2.2.1 + 20) :=
    layerCopyOff_meets (hBL.get (n := "bl.copyOff") (by simp [bandLayersMod]; rfl))
  have hDP := lpRunRectDescPerm_meets
    (hpl.get (n := "lpRunRectDescPerm") (by simp [lpRunRectMod]; rfl)) hCopy
  exact lpRunRect_meets (hpl.get (n := "lpRunRect") (by simp [lpRunRectMod]; rfl)) hSR hDP

/-- **End-to-end placed verification of `lpRunRectMod`:** discharges `"bandStripRect"` via
`lcGlueStripRectMod_bandStripRect_meets` from `bandStripRectMod`, `lcGlueStripRectMod`,
`lcGlueBaseMod`, `lcGlueChordsMod`, `bandCropMod`, `bandLayersMod`, and `bandRectMod`. -/
public theorem lpRunRectMod_meets_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpRunRectMod.Placed p idx)
    (hBSR : bandStripRectMod.Placed p idx)
    (hGSR : lcGlueStripRectMod.Placed p idx)
    (hGB : lcGlueBaseMod.Placed p idx)
    (hGC : lcGlueChordsMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx)
    (hBR : bandRectMod.Placed p idx) :
    Meets w p (idx "lpRunRect") ((lpRunRectSpec w).withCost fun x _ => lpRunRectCost x.1 x.2) :=
  lpRunRectMod_meets hpl hBL
    (lcGlueStripRectMod_bandStripRect_meets hBSR hGSR hGB hGC hBC hBL hBR)

end MinorDecomp
