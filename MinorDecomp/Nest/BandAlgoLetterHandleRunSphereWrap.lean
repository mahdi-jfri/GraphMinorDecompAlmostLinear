/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereNeedsPre
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereTopLemmas
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): From the Stage Spec to the Run's Spec

The stage spec `lhRunSphereSpec` of the entry `lhRunSphere` has the same post and cost as the
run's spec `lhRunMainSphereSpec`. Its pre has one more pure fact, `LhRunSphereNeeds`. The
statement `LhRunSphereNeedsOfPre` (`Nest/BandAlgoLetterHandleRunSphereNeedsPre.lean`) gives
this fact from the pure part of the run's pre. So a procedure that meets the stage spec meets the
run's spec (Theorem `lhRunSphere_meets_main`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-- The pre of the run's spec gives the pre of the stage spec, when the pure part of the first
gives `LhRunSphereNeeds`. -/
theorem lhRunSphere_main_pre_le (hNeeds : LhRunSphereNeedsOfPre) (w : ℕ)
    (y : Lemma107Idx × LetterHandleStripOut × LhRunInputPtrs × LhRunCropPtrs ×
      LhRunRectPtrs × LhRunRectPtrs × LhRunRefinePtrs × ℕ) (args : List ℕ) :
    (lhRunMainSphereSpec w).pre y args ≤ (lhRunSphereSpec w).pre y args := by
  obtain ⟨idx, st, ptIn, ptCrop, pr0, pr1, ptRef, rem⟩ := y
  dsimp only [lhRunMainSphereSpec, lhRunSphereSpec]
  refine Assn.iSup_le_iff'.2 fun hp => Assn.le_iSup_of hp ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.2 fun hφ => Assn.le_pure_mul ?_ le_rfl
  obtain ⟨ha, hpre, hℓ, hst, hIn, hCr, hR0, hR1, hRf, hfit⟩ := hφ
  exact ⟨ha, hpre, hℓ, hst, hIn, hCr, hR0, hR1, hRf, hfit,
    hNeeds w idx st ptIn ptCrop pr0 pr1 ptRef hp rem hpre hℓ hst hIn hCr hR0 hR1 hRf hfit⟩

/-- **The entry meets the run's spec.** If a procedure meets the stage spec `lhRunSphereSpec`
with the cost `lhRunSphereCost`, and the pure part of the run's pre gives `LhRunSphereNeeds`, then
it meets the run's spec `lhRunMainSphereSpec` with the same cost. The posts are the same, so only
the pre changes (Lemma `lhRunSphere_main_pre_le`). -/
public theorem lhRunSphere_meets_main (hNeeds : LhRunSphereNeedsOfPre) {w : ℕ} {p : Program}
    {fn : ℕ}
    (h : Meets w p fn ((lhRunSphereSpec w).withCost fun x _ => lhRunSphereCost x.1 x.2.1)) :
    Meets w p fn ((lhRunMainSphereSpec w).withCost fun x _ => lhRunSphereCost x.1 x.2.1) :=
  lhRunSphTop_meets_wrap id (fun _ _ => 1) h
    (fun y args => by
      rw [mul_one]
      exact lhRunSphere_main_pre_le hNeeds w y args)
    (fun y args v => by
      rw [mul_one]
      exact Assn.le_mul_gc _)

end MinorDecomp
