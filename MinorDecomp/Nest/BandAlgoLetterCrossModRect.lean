/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunRect
public import MinorDecomp.Nest.BandAlgoLayersMain
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (b) Sub-Module for the Crosscap Letter Program (`lcRunRectMod`)

Packages the two Stage (b) (`lcRunRect` and `lcRunRectDescPerm`) procedures into a deterministic
linkable `Module String` with pairwise distinct names and no
randomness (`lcRunRectMod_noRand`), and verifies (`lcRunRectMod_meets`) that in every placement of
`lcRunRectMod` and `bandLayersMod`, given `"bandStripRect"` meeting `bandStripRectSpec w`,
`"lcRunRect"` meets `lcRunRectSpec w` in linear time `lcRunRectCost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage (b) (`lcRunRect`, calls 12–14) of the crosscap
Lemma 10.7 program. Calls `"bandStripRect"` and `"bl.copyOff"` (from `bandLayersMod`). -/
def lcRunRectMod : Module String :=
  ⟨[("lcRunRectDescPerm", fun idx => lcRunRectDescPerm (idx "bl.copyOff")),
    ("lcRunRect", fun idx => lcRunRect (idx "bandStripRect") (idx "lcRunRectDescPerm"))]⟩

/-- Procedure names of `lcRunRectMod`. -/
def lcRunRectModNames : List String :=
  ["lcRunRectDescPerm", "lcRunRect"]

end

public theorem lcRunRectMod_noRand : lcRunRectMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **Verification of `lcRunRectMod`:** in every placement of `lcRunRectMod` and `bandLayersMod`,
given `"bandStripRect"` meeting `bandStripRectSpec w` in time `bandStripRectCost`, `"lcRunRect"`
meets `lcRunRectSpec w` in linear time `lcRunRectCost`. -/
public theorem lcRunRectMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcRunRectMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx)
    (hSR : Meets w p (idx "bandStripRect") ((bandStripRectSpec w).withCost fun x _ =>
      bandStripRectCost x)) :
    Meets w p (idx "lcRunRect") ((lcRunRectSpec w).withCost fun x _ => lcRunRectCost x.1 x.2) := by
  have hCopy : Meets w p (idx "bl.copyOff") ((layerCopyOffSpec w).withCost fun x _ =>
      45 * x.2.2.1 + 20) :=
    layerCopyOff_meets (hBL.get (n := "bl.copyOff") (by simp [bandLayersMod]; rfl))
  have hDP := lcRunRectDescPerm_meets
    (hpl.get (n := "lcRunRectDescPerm") (by simp [lcRunRectMod]; rfl)) hCopy
  exact lcRunRect_meets (hpl.get (n := "lcRunRect") (by simp [lcRunRectMod]; rfl)) hSR hDP

end MinorDecomp
