/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.Lemma107ContractAsm
import MinorDecomp.Nest.Lemma107ContractClose
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereTopMod
import MinorDecomp.Nest.BandAlgoLetterCrossRunHostMod
import MinorDecomp.Nest.BandAlgoLetterCrossRunOut
import MinorDecomp.Wram.FastArithHook

/-!
# Closed Crosscap Letter Contract (`bandLetterCrossModClosed_meets`)

Closes the crosscap letter of **Lemma 10.7** (`lem:band-step` of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026)) with no other hypotheses by instantiating `bandLetterCrossMod_closed`
(`MinorDecomp/Nest/Lemma107ContractClose.lean`) with all three verified crosscap stage modules:

- Stage (d): `lcRunSphereMod` (`MinorDecomp/Nest/BandAlgoLetterCrossRunSphereTopMod.lean`),
- Stage (e): `lcRunHostMod` (`MinorDecomp/Nest/BandAlgoLetterCrossRunHostMod.lean`),
- Stage (f): `lcRunOutMod` (`MinorDecomp/Nest/BandAlgoLetterCrossRunOut.lean`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wram

/-- **Closed crosscap letter contract for Lemma 10.7 (`bandLetterCrossModClosed_meets`).**

Plugs the verified deterministic stage modules `lcRunSphereMod` (Stage (d)), `lcRunHostMod`
(Stage (e)), and `lcRunOutMod` (Stage (f)) into `bandLetterCrossMod_closed`
(`Nest/Lemma107ContractClose.lean`), yielding an unconditional deterministic, duplicate-free
Word-RAM module `m`, an entry `e ∈ m.names`, and a computable cost factor `c` such that `idx e`
meets `lemma107LetterSpec w wallBandStepD c .crosscap` in every placement of `m`. -/
public theorem bandLetterCrossModClosed_meets :
    ∃ (c : ℕ × ℕ → ℕ) (m : Module String) (e : String),
      Computable c ∧ m.NoRand ∧ m.names.Nodup ∧ e ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx e) (lemma107LetterSpec w wallBandStepD c .crosscap) :=
  bandLetterCrossMod_closed
    lcRunSphereMod_noRand lcRunSphereMod_names_nodup lcRunSphereMod_stageD_meets
    lcRunHostMod_noRand lcRunHostMod_names_nodup lcRunHostMod_stageE_meets
    lcRunOutMod_noRand lcRunOutMod_names_nodup lcRunOutMod_meets

end MinorDecomp
