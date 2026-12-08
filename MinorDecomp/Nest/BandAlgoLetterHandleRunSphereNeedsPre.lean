/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereTopSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): The Pure Facts of the Stage Spec

The stage spec `lhRunSphereSpec` of the entry `lhRunSphere` has the pre of the run's spec
`lhRunMainSphereSpec` and one more pure fact, `LhRunSphereNeeds`: the pre bundles of the
skeleton, the cells and the level loop, the fit of the output, and the bounds on space and cost.
These facts depend only on the pure part of the run's pre. The statement
`LhRunSphereNeedsOfPre` says that this pure part gives them. It is proved by
`lhRunSphereNeedsOfPre_holds` (`Nest/BandAlgoLetterHandleRunSphereNeeds.lean`). With it, the
entry meets `lhRunMainSphereSpec` (`lhRunSphere_meets_main` in
`Nest/BandAlgoLetterHandleRunSphereWrap.lean`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- **The pure part of the run's pre gives the facts that stage (d) needs.** For every word size
`w`, letter step `idx`, strip output `st`, table pointers and heap words `hp` and `rem`: if the
pure facts of the pre of `lhRunMainSphereSpec` hold, then `LhRunSphereNeeds` holds. -/
def LhRunSphereNeedsOfPre : Prop :=
  ∀ (w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (ptIn : LhRunInputPtrs)
    (ptCrop : LhRunCropPtrs) (pr0 pr1 : LhRunRectPtrs) (ptRef : LhRunRefinePtrs) (hp rem : ℕ),
    Lemma107Pre wallBandStepD idx → idx.ℓ = .handle → lhRunStripPost idx st →
    ptIn.Fits idx w → ptCrop.Fits idx w →
    pr0.Fits idx.S.graph (lhRcD idx st 0) w → pr1.Fits idx.S.graph (lhRcD idx st 1) w →
    ptRef.Fits idx (letterHandleCropDet idx) (lhRcD idx st) w →
    hp + lhRunSphereSpace idx st + rem < 2 ^ w →
    LhRunSphereNeeds w idx st ptIn ptCrop pr0 pr1 ptRef

end

end MinorDecomp
