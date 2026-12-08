/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSpec
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostMainFacts
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) of the Handle Run in the Form the Run Calls (`BandAlgoLetterHandleRunHostTop`)

The run `bandLetterHandleRun` calls Stage (e) with the spec `lhRunMainHostSpec`
(`Nest/BandAlgoLetterHandleRunMainAux.lean`). The entry `lhRunHost` is proved against the stage
spec `lhRunHostSpec` (`Nest/BandAlgoLetterHandleRunHostSpec.lean`), which names its data by a
record `LhRunHostCtx` and asks for the bundled facts `LhRunHostCtx.Pre`. The two specs differ in
three ways.

- The run's pre holds more: the input tables `lhRunInputTabs`, and `rem` free words after the
  stage block. The stage leaves both alone, so they pass through by the frame rule.
- The run's pre gives pure facts in a flat list. `LhRunHostCtx.pre_of_main` turns them into
  `LhRunHostCtx.Pre`.
- The run's post hides the new heap pointer and the host pointers behind `⨆`. The stage post
  names them: the new heap pointer is `hp + lhRunHostSpace idx st`, and the host pointers are
  `LhRunHostCtx.ptHost`.

`lhRunHost_meets_main` does this translation. Both specs charge the same time
`lhRunHostCost idx st`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-- A pure fact right after the register fact of a pre may be assumed. -/
private theorem tri_pull_pure {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {φ : Prop} {args : List ℕ} {X : Assn}
    (h : φ → Tri w p (fun ρ => ⌜ρ = argRegs args⌝ * X) s Q) :
    Tri w p (fun ρ => ⌜ρ = argRegs args⌝ * (⌜φ⌝ * X)) s Q :=
  (Tri.pure_pre h).mono_pre fun _ => le_of_eq (mul_left_comm _ _ _)

/-- **Stage (e) in the form the run calls.** If the entry meets the stage spec `lhRunHostSpec`
with time `lhRunHostCost`, then it meets `lhRunMainHostSpec` with the same time.

The proof fixes the heap pointer `hp` of the run's pre and calls the stage spec on the record
`⟨idx, st, ptCrop, pr0, pr1, ptRef, ptSp, hp⟩`, with the input tables and the `rem` free words
at `hp + lhRunHostSpace idx st` as the frame. Its pre holds: `LhRunHostCtx.pre_of_main` gives
the facts, and the run's free block splits into the stage block and the frame
(`Assn.free_add'`). In the post, the new heap pointer is `hp + lhRunHostSpace idx st`, which
lies in the range the run asks for, and the host pointers are `LhRunHostCtx.ptHost`. -/
public theorem lhRunHost_meets_main {w : ℕ} {p : Program} {fn : ℕ}
    (h : Meets w p fn ((lhRunHostSpec w).withCost fun x _ => lhRunHostCost x.1.idx x.1.st)) :
    Meets w p fn ((lhRunMainHostSpec w).withCost fun x _ => lhRunHostCost x.1 x.2.1) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨idx, st, ptIn, ptCrop, pr0, pr1, ptRef, ptSp, rem⟩ args => ?_⟩
  dsimp only [Spec.withCost, lhRunMainHostSpec]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  refine Tri.exists_pre fun hp => ?_
  simp only [mul_assoc]
  refine tri_pull_pure fun hΦ => ?_
  obtain ⟨rfl, hpre, hℓ, hst, -, -, hCrop, hRc0, hRc1, hRef, hSp, hHeap⟩ := hΦ
  have hcPre := LhRunHostCtx.pre_of_main ⟨idx, st, ptCrop, pr0, pr1, ptRef, ptSp, hp⟩
    hℓ hpre hst hCrop hRc0 hRc1 hRef hSp hHeap
  have hT := (ht (⟨idx, st, ptCrop, pr0, pr1, ptRef, ptSp, hp⟩, ptIn.cylPtr)
    [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc, ptRef.ann.pDesc,
      ptRef.recA.pDesc, ptRef.recB.pDesc, ptSp.pDesc, hp]).frame
    (lhRunInputTabs idx ptIn * Assn.free (hp + lhRunHostSpace idx st) rem)
  dsimp only [Spec.withCost, lhRunHostSpec] at hT
  simp only [hcPre, and_true, Assn.pure_true, one_mul] at hT
  dsimp only [LhRunHostCtx.allTabs, LhRunHostCtx.hs, LhRunHostCtx.sp, LhRunHostCtx.rfA,
    LhRunHostCtx.rfR, LhRunHostCtx.rc, LhRunHostCtx.cr] at hT
  dsimp only [lhRcD]
  refine (hT.mono_pre fun ρ => le_of_eq ?_).mono_post fun o ρ => ?_
  · rw [Assn.free_add']
    ac_rfl
  · refine Assn.le_iSup_of hp (Assn.le_iSup_of (hp + lhRunHostSpace idx st)
      (Assn.le_iSup_of (LhRunHostCtx.ptHost ⟨idx, st, ptCrop, pr0, pr1, ptRef, ptSp, hp⟩) ?_))
    simp only [mul_assoc]
    rw [Assn.pure_mul_le]
    rintro ⟨-, hret, hpd, hfit⟩
    refine Assn.le_pure_mul ?_ (le_of_eq (by ac_rfl))
    refine ⟨?_, hret, hpd, hfit, ?_, ?_⟩ <;> first | trivial | wr_omega

end MinorDecomp
