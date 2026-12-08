/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.Lemma107ContractAsm
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereMod
import MinorDecomp.Nest.Lemma107ContractClose
import MinorDecomp.Nest.Lemma107ContractCrossClosed
import MinorDecomp.Nest.BandAlgoLetterHandleRunHost
import MinorDecomp.Nest.BandAlgoLetterHandleRunHostMod
import MinorDecomp.Nest.BandAlgoLetterHandleRunOutMod
import MinorDecomp.Wram.FastArithHook

/-!
# The Contract of Lemma 10.7 (`lemma107Contract`)

Theorem 2.1 is `theorem_2_1_of_lemma107` (`Drivers/MainTheorems.lean`) applied to one contract:
`Lemma107Contract`, the program of the letter case of Lemma 10.7. This file proves the contract,
with no hypothesis, from its two letters.

* The crosscap letter is `bandLetterCrossModClosed_meets` (`Nest/Lemma107ContractCrossClosed.lean`).
* The handle letter has three stage modules, which `bandLetterHandleMod_closed`
  (`Nest/Lemma107ContractClose.lean`) joins: Stage (d) is `lhRunSphereMod`
  (`lhRunSphereMod_stage_meets`), Stage (e) is `lhRunHostMod` and Stage (f) is `lhRunOutMod`.

Then `lemma107Contract_of_letters` (`Nest/Lemma107ContractAsm.lean`) joins the two letters.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wram

/-- **The contract of Lemma 10.7.** The letter program of Lemma 10.7 meets its contract.

The handle letter comes from `bandLetterHandleMod_closed` with its three stages. Stage (d) is
`lhRunSphereMod_stage_meets`, Stage (e) is `lhRunHost_meets` placed in `lhRunHostMod`, and
Stage (f) is `lhRunOutMod_meets`. The crosscap letter is `bandLetterCrossModClosed_meets`. Then
`lemma107Contract_of_letters` joins the two letters. -/
public theorem lemma107Contract : Lemma107Contract (Lemma107Hyp.ofLetters lemma107Letter) := by
  obtain ⟨cCross, mCross, eCross, hcCross, hCrossNR, hCrossND, heCross, hCrossM⟩ :=
    bandLetterCrossModClosed_meets
  obtain ⟨cHandle, mHandle, eHandle, hcHandle, hHandleNR, hHandleND, heHandle, hHandleM⟩ :=
    bandLetterHandleMod_closed
      lhRunSphereMod_noRand lhRunSphereMod_names_nodup lhRunSphereMod_stage_meets
      lhRunHostMod_noRand lhRunHostMod_names_nodup
      (lhRunHostMod_stage_meets fun _ _ _ _ _ _ _ _ hp h1 h2 h3 h4 h5 =>
        lhRunHost_meets hp h1 h2 h3 h4 h5)
      lhRunOutMod_noRand lhRunOutMod_names_nodup lhRunOutMod_meets
  exact lemma107Contract_of_letters hcCross hcHandle
    hCrossNR hCrossND heCross hCrossM hHandleNR hHandleND heHandle hHandleM

end MinorDecomp
