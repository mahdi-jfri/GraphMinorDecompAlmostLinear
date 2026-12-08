/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresHostMod
public import MinorDecomp.Nest.BandAlgoPlanarPictureMod
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) in the Form of the Closing Theorem (`BandAlgoPlanarRunSpheresHostStage`)

The closing theorem of the planar picture (`lemma107PlanarContract_of_stage_modules`,
`Lemma107PlanarContractClose.lean`) takes stage (e) as a module `mE` with an entry `eE` that meets
`lpRunMainSpheresHostSpec w C_sh` whenever `mE` is placed with `idx`, the planar module `mPic` is
placed with `idxBase`, and the two index functions agree outside the names of `mE`.

Here `mE = lpRunSpheresHostMod`, `eE = "lpRunSpheresHostMain"`, `mPic = bandPlanarPictureMod`,
and `C_sh = lpRunSpheresC lpStripFactor`, the budget of the seven facts of
`BandAlgoPlanarRunSpheresFacts.lean` at the strip constant `lpStripFactor` of the run. The
library modules that stage (e) calls (`bandLayersMod`, `lcGlueChordsMod`, `bandCropMod`) are
parts of `bandPlanarPictureMod`, so they are placed with `idxBase`
(`bandPlanarPictureMod_sub_placed`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-- The budget of stage (e) at the strip constant of the run is computable. -/
public theorem lpRunSpheresC_lpStripFactor_computable :
    Computable (lpRunSpheresC lpStripFactor) :=
  lpRunSpheresC_computable lpStripFactor_computable

/-- Stage (e) in the form of the stage (e) hypothesis of `lemma107PlanarContract_of_stage_modules`,
with `mE = lpRunSpheresHostMod`, `eE = "lpRunSpheresHostMain"`, `mPic = bandPlanarPictureMod` and
`C_sh = lpRunSpheresC lpStripFactor`, given the seven facts at `lpStripFactor`. -/
public theorem lpRunSpheresHostMod_stage_meets
    (hO : LpRunSpheresOuterFact lpStripFactor) (hS : LpRunSpheresSphFact lpStripFactor)
    (hH : LpRunSpheresHostFact lpStripFactor) (hB : LpRunSpheresBandFact lpStripFactor)
    (hE : LpRunSpheresEndsFact lpStripFactor) (hC : LpRunSpheresChordFact lpStripFactor)
    (hZ : LpRunSpheresSizeFact lpStripFactor) :
    ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      lpRunSpheresHostMod.Placed p idx → bandPlanarPictureMod.Placed p idxBase →
      (∀ s, s ∉ lpRunSpheresHostMod.names → s ≠ "lpRunSpheresHostMain" →
        idx s = idxBase s) →
      Meets w p (idx "lpRunSpheresHostMain")
        ((lpRunMainSpheresHostSpec w (lpRunSpheresC lpStripFactor)).withCost fun x _ =>
          planarPictureCost (lpRunSpheresC lpStripFactor) x.1) := by
  intro w p idx idxBase hpl hpic hag
  exact lpRunSpheresHostMod_main_meets hO hS hH hB hE hC hZ hpl
    (bandPlanarPictureMod_sub_placed hpic (by first | mem_step | simp [lpFixedMods]))
    (bandPlanarPictureMod_sub_placed hpic (by first | mem_step | simp [lpFixedMods]))
    (bandPlanarPictureMod_sub_placed hpic (by first | mem_step | simp [lpFixedMods])) hag

end MinorDecomp
