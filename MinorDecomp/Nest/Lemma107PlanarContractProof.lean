/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.Lemma107PlanarContractStageA
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresHostStage
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresBridge
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresBridgeSph
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresBridgeSize
import MinorDecomp.Wram.FastArithHook

/-!
# The Contract of the Planar Case of Lemma 10.7 (`lemma107PlanarContract`)

`lemma107PlanarContract_of_stages_ef` (`Lemma107PlanarContractStageA.lean`) closes the planar
contract with every piece given except the module of stage (e). Here we give it that module:
`lpRunSpheresHostMod` with the entry `"lpRunSpheresHostMain"` and the budget
`lpRunSpheresC lpStripFactor`. `lpRunSpheresHostMod_stage_meets`
(`BandAlgoPlanarRunSpheresHostStage.lean`) proves that the entry meets the form of stage (e)
that the run calls, from the seven facts of `BandAlgoPlanarRunSpheresFacts.lean`, and the
seven `…Open_holds` theorems of `BandAlgoPlanarRunSpheresBridge*.lean` prove those facts.

The closed module renames the entry `"lpRunSpheresHostMain"` to `"lpRunSpheresHost"`, the name
the run calls, and puts the prefix `"pe:"` on every other procedure of the stage module, the
inner procedure `"lpRunSpheresHost"` of stage (e) among them (`l107PlanarRenameOwned`,
`Lemma107PlanarContractClose.lean`), so the two names do not clash.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-- **The contract of the planar case of Lemma 10.7.** -/
public theorem lemma107PlanarContract : Lemma107PlanarContract lemma107Planar :=
  lemma107PlanarContract_of_stages_ef lpRunSpheresC_lpStripFactor_computable
    lpRunSpheresHostMod_noRand lpRunSpheresHostMod_names_nodup
    (lpRunSpheresHostMod_stage_meets (lpRunSpheresOuterFact_holds lpStripFactor)
      (lpRunSpheresSphFact_holds lpStripFactor) (lpRunSpheresHostFact_holds lpStripFactor)
      (lpRunSpheresBandFact_holds lpStripFactor) (lpRunSpheresEndsFact_holds lpStripFactor)
      (lpRunSpheresChordFact_holds lpStripFactor) (lpRunSpheresSizeFact_holds lpStripFactor))

end MinorDecomp
