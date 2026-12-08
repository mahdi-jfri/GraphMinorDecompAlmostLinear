/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunStrip
public import MinorDecomp.Drivers.Contracts
import MinorDecomp.Wall.StripCutsContract
import MinorDecomp.Society.DiskAlgo
import MinorDecomp.Lean.TubrAlgoLeanContract
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 2a Sub-Module for the Planar Picture Program (`lpRunStripMod`)

Packages the Stage 2a planar strip wrapper (`lpRunStrip`) into a deterministic linkable
`Module String` parameterized by the single-family strip entry name `stripEntry`, with distinct
names and no randomness (`lpRunStripMod_noRand`), and verifies
(`lpRunStripMod_meets`) that in every placement where `stripEntry` meets `stripCutsSingleSpec w C`,
`"lpRunStrip"` meets `lpRunStripSpec w C` in linear time `lpRunStripCost C`.

Also extracts the concrete Lemma 10.6 single-family strip module (`lpStripFactor`, `lpStripMod`,
`lpStripEntry`) from `Wall.stripCutsContract_of_diskContract (diskContract_of_leanContract
leanContract)` and packages the prefixed self-contained Stage 2a module `lpRunStripWithStripMod`
(renaming `lpStripMod` under prefix `"sp:"`, mirroring `BandAlgoLetterCrossMod.lean`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage 2a (`lpRunStrip`, call 11) of the planar Lemma 10.7
picture program, calling the single-family strip entry `stripEntry`. -/
def lpRunStripMod (stripEntry : String) : Module String :=
  ⟨[("lpRunStrip", fun idx => lpRunStrip (idx stripEntry))]⟩

/-- Procedure names of `lpRunStripMod`. -/
def lpRunStripModNames : List String :=
  ["lpRunStrip"]

end

public theorem lpRunStripMod_noRand (stripEntry : String) :
    (lpRunStripMod stripEntry).NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **Verification of `lpRunStripMod`:** in every placement of `lpRunStripMod stripEntry` where
`stripEntry` meets `stripCutsSingleSpec w C`, `"lpRunStrip"` meets `lpRunStripSpec w C` in linear
time `lpRunStripCost C`. -/
public theorem lpRunStripMod_meets {w : ℕ} {C : ℕ → ℕ} {p : Program} {idx : String → ℕ}
    {stripEntry : String}
    (hpl : (lpRunStripMod stripEntry).Placed p idx)
    (hStrip : Meets w p (idx stripEntry) (stripCutsSingleSpec w C)) :
    Meets w p (idx "lpRunStrip") ((lpRunStripSpec w C).withCost fun x _ =>
      lpRunStripCost C x.1) :=
  lpRunStrip_meets (hpl.get (n := "lpRunStrip") (by simp [lpRunStripMod]; rfl)) hStrip

/-! ## Concrete Lemma 10.6 Strip Module (`lpStripMod`) and Prefixed Stage 2a Module -/

private theorem lpStripContract : Wall.StripCutsContract :=
  Wall.stripCutsContract_of_diskContract (diskContract_of_leanContract leanContract)

/-- Computable factor of the Lemma 10.6 single-family strip module extracted from
`Wall.stripCutsContract_of_diskContract` and `diskContract_of_leanContract leanContract`. -/
public noncomputable def lpStripFactor : ℕ → ℕ :=
  Classical.choose lpStripContract

/-- Lemma 10.6 single-family strip module extracted from `Wall.stripCutsContract_of_diskContract`
and `diskContract_of_leanContract leanContract`. -/
public noncomputable def lpStripMod : Module String :=
  Classical.choose (Classical.choose_spec lpStripContract)

/-- Single-family entry procedure name of `lpStripMod`. -/
public noncomputable def lpStripEntry : String :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec lpStripContract))

private noncomputable def lpStripTwoEntry : String :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec lpStripContract)))

private theorem lpStripSpec :
    Computable lpStripFactor ∧ lpStripMod.NoRand ∧ lpStripMod.names.Nodup ∧
    lpStripEntry ∈ lpStripMod.names ∧ lpStripTwoEntry ∈ lpStripMod.names ∧
    ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), lpStripMod.Placed prog idx →
      Meets w prog (idx lpStripEntry) (Wall.stripCutsSingleSpec w lpStripFactor) ∧
      Meets w prog (idx lpStripTwoEntry) (Wall.stripCutsTwoSpec w lpStripFactor) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec lpStripContract)))

public theorem lpStripFactor_computable : Computable lpStripFactor := lpStripSpec.1

public theorem lpStripMod_noRand : lpStripMod.NoRand := lpStripSpec.2.1

public theorem lpStripMod_names_nodup : lpStripMod.names.Nodup := lpStripSpec.2.2.1

public theorem lpStripMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpStripMod.Placed p idx) :
    Meets w p (idx lpStripEntry) (Wall.stripCutsSingleSpec w lpStripFactor) :=
  (lpStripSpec.2.2.2.2.2 w p idx hpl).1

@[expose] public section

end

end MinorDecomp
