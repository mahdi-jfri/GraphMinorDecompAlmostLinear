module

public import MinorDecomp.Wall.StripCutsAlgoMain
public import MinorDecomp.Society.DiskContract
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Module contract for Lemma 10.6 (`lem:strip-cuts`, Disjoint rural strips)

This file defines the uniform deterministic Word-RAM module contract `StripCutsContract` for
**Lemma 10.6** (`\label{lem:strip-cuts}`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), in the exact form of `DiskContract` (`MinorDecomp/Society/DiskContract.lean`) so that Lemma
10.7 can import it from one place.

## Contents

1. `StripCutsContract : Prop`: asserts the existence of
   - one computable parameter-dependent factor `C : ℕ → ℕ`,
   - one deterministic linkable `Module String` `m` (`m.NoRand ∧ m.names.Nodup`), and
   - two entry points `singleEntry, twoEntry ∈ m.names`,
   such that in every program placing `m` and at every machine word size `w`, `singleEntry`
   meets `stripCutsSingleSpec w C` (single-family case with guards, conclusion of
   `lemma_10_6_single` plus drawn vortex-free disk rendition in `flatBlockHitOut`) and `twoEntry`
   meets `stripCutsTwoSpec w C` (two-family case, conclusion of `lemma_10_6_two` plus both drawn
   vortex-free disk renditions in `flatBlockHitOut`).
2. `stripCutsContract_of_diskContract : DiskContract → StripCutsContract`: proves the contract
   unconditionally from `DiskContract` using `stripCutsMod`, `stripCutsFactor_computable`,
   `stripCutsMod_deterministic`, and `stripCutsMod_meets`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- **Module contract of Lemma 10.6 (`lem:strip-cuts`)** (Section 10).

There are one computable factor `C : ℕ → ℕ`, one deterministic linkable `Module String` `m`
(`m.NoRand ∧ m.names.Nodup`), and two entry procedures `singleEntry` (single-family case with
guards) and `twoEntry` (two-family case) in `m.names` such that in every program placing `m` and
at every machine word size `w`, `singleEntry` meets `stripCutsSingleSpec w C` and `twoEntry`
meets `stripCutsTwoSpec w C`.

No parameter (`p`, `n`, `C_disk`, etc.) is built into the module code, and every word-size
precondition is stated directly as `< 2 ^ w` without any `wordSize` constant. -/
def StripCutsContract : Prop :=
  ∃ (C : ℕ → ℕ) (m : Module String) (singleEntry twoEntry : String),
    Computable C ∧ m.NoRand ∧ m.names.Nodup ∧
    singleEntry ∈ m.names ∧ twoEntry ∈ m.names ∧
    ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), m.Placed prog idx →
      Meets w prog (idx singleEntry) (stripCutsSingleSpec w C) ∧
      Meets w prog (idx twoEntry) (stripCutsTwoSpec w C)

/-- Proof of `StripCutsContract` from `DiskContract` (`MinorDecomp/Society/DiskContract.lean`). -/
theorem stripCutsContract_of_diskContract : DiskContract → StripCutsContract := by
  rintro ⟨C_disk, diskMod, diskEntry, _, hNR, hND, _, _, hMeets⟩
  refine ⟨stripCutsFactor C_disk, stripCutsMod diskMod diskEntry,
    "strip_cuts_single", "strip_cuts_two",
    stripCutsFactor_computable C_disk,
    (stripCutsMod_deterministic (diskEntry := diskEntry) hNR hND).1,
    (stripCutsMod_deterministic (diskEntry := diskEntry) hNR hND).2,
    ?_, ?_, fun w prog idx hp =>
      stripCutsMod_meets (fun w' p' idx' hp' => (hMeets w' p' idx' hp').1) hp⟩
  · simp [stripCutsMod, stripCutsCoreMod, stripCutsTopMod, Module.names]
  · simp [stripCutsMod, stripCutsCoreMod, stripCutsTopMod, Module.names]

end

public section

end

end MinorDecomp.Wall
