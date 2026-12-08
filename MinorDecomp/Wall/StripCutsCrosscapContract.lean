module

public import MinorDecomp.Wall.StripCutsCrosscapAlgo
public import MinorDecomp.Society.DiskContract
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Module contract for Lemma 10.6 (`lem:strip-cuts`) — one crosscap family

Defines the uniform deterministic Word-RAM module contract `StripCutsCrosscapContract` for
**Lemma 10.6** (`\label{lem:strip-cuts}`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), for one crosscap family with proper society specified additional paths
(`Wall.Lemma106CrosscapStatement`), in the exact form of `StripCutsContract`
(`MinorDecomp/Wall/StripCutsContract.lean`).

## Contents

1. `StripCutsCrosscapContract : Prop`: asserts the existence of
   - one computable parameter-dependent factor `C : ℕ → ℕ`,
   - one deterministic linkable `WordRAM.Module String` `m` (`m.NoRand ∧ m.names.Nodup`), and
   - one entry point `entry ∈ m.names`,
   such that in every program placing `m` and at every machine word size `w`, `entry` meets
   `stripCutsCrosscapSpec w C` (exact hypotheses and conclusion of
   `Wall.Lemma106CrosscapStatement`, plus the drawn vortex-free disk rendition on `XQ ++ YQ.reverse`
   in `flatBlockHitOut`, in time and space `C p * inSz`).
2. `stripCutsCrosscapContract_of_diskContract : DiskContract → StripCutsCrosscapContract`:
   proves the contract unconditionally from `DiskContract`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- **Module contract of Lemma 10.6 (`lem:strip-cuts`) for one crosscap family**
(Section 10, `Wall.Lemma106CrosscapStatement`).

There are one computable factor `C : ℕ → ℕ`, one deterministic linkable `WordRAM.Module String` `m`
(`m.NoRand ∧ m.names.Nodup`), and one entry procedure `entry ∈ m.names` such that in every program
placing `m` and at every machine word size `w`, `entry` meets `stripCutsCrosscapSpec w C`.

No parameter (`p`, `n`, `C_disk`, etc.) is built into the module code, and every word-size
precondition is stated directly as `< 2 ^ w` without any `wordSize` constant. -/
def StripCutsCrosscapContract : Prop :=
  ∃ (C : ℕ → ℕ) (m : WordRAM.Module String) (entry : String),
    Computable C ∧ m.NoRand ∧ m.names.Nodup ∧
    entry ∈ m.names ∧
    ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), m.Placed prog idx →
      Meets w prog (idx entry) (stripCutsCrosscapSpec w C)

/-- Proof of `StripCutsCrosscapContract` from `DiskContract`
(`MinorDecomp/Society/DiskContract.lean`). -/
theorem stripCutsCrosscapContract_of_diskContract : DiskContract → StripCutsCrosscapContract := by
  rintro ⟨C_disk, diskMod, diskEntry, _, hNR, hND, _, _, hMeets⟩
  refine ⟨stripCutsFactor C_disk, stripCutsCrosscapMod diskMod diskEntry,
    "strip_cuts_crosscap",
    stripCutsFactor_computable C_disk,
    (stripCutsCrosscapMod_deterministic (diskEntry := diskEntry) hNR hND).1,
    (stripCutsCrosscapMod_deterministic (diskEntry := diskEntry) hNR hND).2,
    ?_, fun w prog idx hp =>
      stripCutsCrosscapMod_meets (fun w' p' idx' hp' => (hMeets w' p' idx' hp').1) hp⟩
  simp [stripCutsCrosscapMod, stripCutsCrosscapTopMod, WordRAM.Module.names]

end

public section

end

end MinorDecomp.Wall
