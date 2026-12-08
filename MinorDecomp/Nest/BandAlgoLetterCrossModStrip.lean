/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunStrip
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 2a Sub-Module for the Crosscap Letter Program (`lcRunStripMod`)

Packages the Stage 2a strip wrapper (`lcRunStrip`) into a deterministic linkable `Module String`
parameterized by the crosscap strip entry name `stripEntry`, with distinct names
and no randomness (`lcRunStripMod_noRand`), and verifies
(`lcRunStripMod_meets`) that in every placement where `stripEntry` meets
`stripCutsCrosscapSpec w C`, `"lcRunStrip"` meets `lcRunStripSpec w C` in time
`lcRunStripCost C`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage 2a (`lcRunStrip`, call 11) of the crosscap
Lemma 10.7 program, calling the crosscap strip entry `stripEntry`. -/
def lcRunStripMod (stripEntry : String) : Module String :=
  ⟨[("lcRunStrip", fun idx => lcRunStrip (idx stripEntry))]⟩

/-- Procedure names of `lcRunStripMod`. -/
def lcRunStripModNames : List String :=
  ["lcRunStrip"]

end

public theorem lcRunStripMod_noRand (stripEntry : String) :
    (lcRunStripMod stripEntry).NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **Verification of `lcRunStripMod`:** in every placement of `lcRunStripMod stripEntry` where
`stripEntry` meets `stripCutsCrosscapSpec w C`, `"lcRunStrip"` meets `lcRunStripSpec w C` in
linear time `lcRunStripCost C`. -/
public theorem lcRunStripMod_meets {w : ℕ} {C : ℕ → ℕ} {p : Program} {idx : String → ℕ}
    {stripEntry : String}
    (hpl : (lcRunStripMod stripEntry).Placed p idx)
    (hStrip : Meets w p (idx stripEntry) (stripCutsCrosscapSpec w C)) :
    Meets w p (idx "lcRunStrip") ((lcRunStripSpec w C).withCost fun x _ =>
      lcRunStripCost C x.1) :=
  lcRunStrip_meets (hpl.get (n := "lcRunStrip") (by simp [lcRunStripMod]; rfl)) hStrip

end MinorDecomp
