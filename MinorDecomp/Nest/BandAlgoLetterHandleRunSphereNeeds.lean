/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereNeedsPre
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereMainValid
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Handle Pure Obligations (`BandAlgoLetterHandleRunSphereNeeds`)

Discharges `LhRunSphereNeedsOfPre` (`Nest/BandAlgoLetterHandleRunSphereNeedsPre.lean`):
from the pure preconditions of `lhRunMainSphereSpec`, the full Stage (d) handle obligation bundle
`LhRunSphereNeeds` holds (linear space and time bounds, skeleton/cells/levels validity on
`lhRunSphMain_skelIn`, `lhRunSphMain_cellsIn`, `lhRunSphMain_levelsIn`, and output pointer fit
`LhRunSpherePtrs.Fits`).
-/

namespace MinorDecomp

public section

/-- **Stage (d) handle pure obligations from the run precondition:**
every well-formed handle step satisfying the pure preconditions of `lhRunMainSphereSpec`
satisfies the full `LhRunSphereNeeds` bundle required by `lhRunSphereSpec`. -/
theorem lhRunSphereNeedsOfPre_holds : LhRunSphereNeedsOfPre :=
  fun w idx _st ptIn ptCrop pr0 pr1 ptRef _hp _rem hpre hℓ hst hIn hCr hRc0 hRc1 hRf _hSpace =>
    lhRunSphMain_needs_of w idx hℓ hpre hst ptIn ptCrop pr0 pr1 ptRef hIn hCr hRc0 hRc1 hRf

end

end MinorDecomp
