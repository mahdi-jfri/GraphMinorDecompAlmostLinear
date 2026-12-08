/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunStrip
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 2a Sub-Module for the Handle Letter Program (`lhRunStripMod`)

Packages the Stage 2a strip wrapper (`lhRunStrip`) into a deterministic linkable `Module String`
parameterized by the handle strip entry name `stripEntry`, with distinct names
and no randomness (`lhRunStripMod_noRand`), and verifies
(`lhRunStripMod_meets`) that in every placement where `stripEntry` meets `stripCutsTwoSpec w C`,
`"lhRunStrip"` meets `lhRunStripSpec w C` in linear time `lhRunStripCost C`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage 2a (`lhRunStrip`, call 12) of the handle Lemma 10.7
program, calling the two-family strip entry `stripEntry`. -/
def lhRunStripMod (stripEntry : String) : Module String :=
  ⟨[("lhRunStrip", fun idx => lhRunStrip (idx stripEntry))]⟩

/-- Procedure names of `lhRunStripMod`. -/
def lhRunStripModNames : List String :=
  ["lhRunStrip"]

end

public theorem lhRunStripMod_noRand (stripEntry : String) :
    (lhRunStripMod stripEntry).NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **Verification of `lhRunStripMod`:** in every placement of `lhRunStripMod stripEntry` where
`stripEntry` meets `stripCutsTwoSpec w C`, `"lhRunStrip"` meets `lhRunStripSpec w C` in linear
time `lhRunStripCost C`. -/
public theorem lhRunStripMod_meets {w : ℕ} {C : ℕ → ℕ} {p : Program} {idx : String → ℕ}
    {stripEntry : String}
    (hpl : (lhRunStripMod stripEntry).Placed p idx)
    (hStrip : Meets w p (idx stripEntry) (stripCutsTwoSpec w C)) :
    Meets w p (idx "lhRunStrip") ((lhRunStripSpec w C).withCost fun x _ =>
      lhRunStripCost C x.1) :=
  lhRunStrip_meets (hpl.get (n := "lhRunStrip") (by simp [lhRunStripMod]; rfl)) hStrip

end MinorDecomp
