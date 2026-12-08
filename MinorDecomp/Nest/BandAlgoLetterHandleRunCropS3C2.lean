/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropS3C2B
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Assembly Part 3C2: Combined Descriptor Packing (`BandAlgoLetterHandleRunCropS3C2`)

Composes `lhRunCropStage3C2A` (23 scalars into `pDesc[0..22]`) and `lhRunCropStage3C2B`
(29 pointers into `pDesc[23..51]`) into `lhRunCropStage3C2`, joining the two halves into the
52-word descriptor `Assn.list pDesc (pt.desc idx)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Procedure and Specification -/

@[expose] public section

/-- Constant time cost for combined `lhRunCropStage3C2`. -/
def lhRunCropS3C2Cost : ℕ := 1100

/-- Stage 3C2: write the 23 scalars via `stage3C2A` and the 29 pointers via `stage3C2B`. -/
wram_def lhRunCropStage3C2 (stage3C2A stage3C2B : ℕ)
    (p, c, pDesc, pHdr, pS2, pS3A, pS3B, pS3C) {
  r1 := stage3C2A(p, c, pDesc, pHdr, pS2, pS3A, pS3B, pS3C)
  r2 := stage3C2B(pDesc, pS2, pS3A, pS3B, pS3C)
  return 0
}

/-- Specification of combined `lhRunCropStage3C2`. -/
noncomputable def lhRunCropStage3C2Spec (w : ℕ) : Spec LhRunCropStage3C2In where
  pre := fun x args =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    ⨆ (pDesc : ℕ) (pHdr : ℕ) (pS2 : ℕ) (pS3A : ℕ) (pS3B : ℕ) (pS3C : ℕ),
      ⌜args = [idx.p, idx.c, pDesc, pHdr, pS2, pS3A, pS3B, pS3C] ∧
        x.s2.Fits idx w ∧ x.s3a.Fits idx w ∧ x.s3b.Fits idx w ∧ x.s3c.Fits idx w ∧
        pDesc + 52 < 2 ^ w ∧ pHdr + 19 < 2 ^ w ∧ pS2 + 9 < 2 ^ w ∧
        pS3A + 18 < 2 ^ w ∧ pS3B + 9 < 2 ^ w ∧ pS3C + 7 < 2 ^ w ∧
        2 * cylLen + 100 < 2 ^ w⌝ *
      Assn.free pDesc 52 *
      Assn.list pHdr (lhRunCropHdrList idx hf x.pCyl) *
      Assn.list pS2 (x.s2.toList idx) *
      Assn.list pS3A x.s3a.toList *
      Assn.list pS3B x.s3b.toList *
      Assn.list pS3C x.s3c.toList *
      lhRunCropS3C2ScalarTabs idx x.s3a x.s3b x.s3c
  post := fun x args ret =>
    let idx := x.idx
    let hf := x.facts
    ⨆ (pDesc : ℕ) (pHdr : ℕ) (pS2 : ℕ) (pS3A : ℕ) (pS3B : ℕ) (pS3C : ℕ),
      let pt := lhRunCropPtrsOf pDesc x.s2 x.s3a x.s3b x.s3c
      ⌜args = [idx.p, idx.c, pDesc, pHdr, pS2, pS3A, pS3B, pS3C] ∧ ret = 0⌝ *
      Assn.list pDesc (pt.desc idx) *
      Assn.list pHdr (lhRunCropHdrList idx hf x.pCyl) *
      Assn.list pS2 (x.s2.toList idx) *
      Assn.list pS3A x.s3a.toList *
      Assn.list pS3B x.s3b.toList *
      Assn.list pS3C x.s3c.toList *
      lhRunCropS3C2ScalarTabs idx x.s3a x.s3b x.s3c

end

/-! ## 2. Private Helpers -/

private lemma lhRun_s3c2_free_desc (pDesc : ℕ) :
    Assn.free pDesc 52 = Assn.free pDesc 23 * Assn.free (pDesc + 23) 29 := by
  rw [show (52 : ℕ) = 23 + 29 by rfl, Assn.free_add]; rfl

private lemma lhRun_s3c2_join_desc (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    Assn.list pt.pDesc (lhRunCropDescScalars idx) *
      Assn.list (pt.pDesc + 23) (lhRunCropDescPtrs pt) =
    Assn.list pt.pDesc (pt.desc idx) := by
  have hlen : (lhRunCropDescScalars idx).length = 23 := by simp [lhRunCropDescScalars]
  rw [show pt.pDesc + 23 = pt.pDesc + (lhRunCropDescScalars idx).length by wr_omega,
    ← Assn.list_append]
  rfl

/-! ## 3. Verification -/

set_option maxHeartbeats 400000 in
public theorem lhRunCropStage3C2_meets {w : ℕ} {p : Program}
    {fn stage3C2A stage3C2B : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage3C2 stage3C2A stage3C2B))
    (hA : Meets w p stage3C2A ((lhRunCropStage3C2ASpec w).withCost fun _ _ =>
      lhRunCropS3C2ACost))
    (hB : Meets w p stage3C2B ((lhRunCropStage3C2BSpec w).withCost fun _ _ =>
      lhRunCropS3C2BCost)) :
    Meets w p fn ((lhRunCropStage3C2Spec w).withCost fun _ _ => lhRunCropS3C2Cost) := by
  sep_enter x with hS2Fits hS3AFits hS3BFits hS3CFits hpDesc hpHdr hpS2 hpS3A hpS3B hpS3C h2cyl
  rcases x with ⟨idx, hf, pCyl, s2, s3a, s3b, s3c⟩
  dsimp only [lhRunCropStage3C2Spec, Spec.withCost, lhRunCropS3C2Cost] at *
  generalize hcylLen : idx.cylEnc.length = cylLen at *
  sep_apply (lhRun_s3c2_free_desc pDesc)
  -- Call stage3C2A
  have hA' := lhRun_meets_fix hA ⟨idx, hf, pCyl, s2, s3a, s3b, s3c⟩
  dsimp only [lhRunCropStage3C2ASpec, Spec.withCost] at hA'
  rw [hcylLen] at hA'
  clear hA
  have hpDesc23 : pDesc + 23 < 2 ^ w := by wr_omega
  sep_step from ()
  clear hA'
  -- Call stage3C2B
  have hB' := lhRun_meets_fix hB ⟨idx, s2, s3a, s3b, s3c⟩
  dsimp only [lhRunCropStage3C2BSpec, Spec.withCost] at hB'
  clear hB
  have hw52 : 52 < 2 ^ w := by wr_omega
  sep_step from ()
  clear hB'
  -- Join pDesc[0..22] and pDesc[23..51]
  have hJoin := lhRun_s3c2_join_desc idx (lhRunCropPtrsOf pDesc s2 s3a s3b s3c)
  dsimp only [lhRunCropPtrsOf] at hJoin
  sep_apply hJoin
  have hCost : lhRunCropS3C2ACost + lhRunCropS3C2BCost + 50 ≤ 1100 := by
    dsimp only [lhRunCropS3C2ACost, lhRunCropS3C2BCost]; wr_omega
  refine SE.ret (EvalsTo.const (by wr_omega)) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    Expr.size]
  sep_exists pDesc, pHdr, pS2, pS3A, pS3B, pS3C

end MinorDecomp
