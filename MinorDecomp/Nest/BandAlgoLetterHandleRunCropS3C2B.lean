/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropS3C2A
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Assembly Part 3C2B: Descriptor Pointers (`BandAlgoLetterHandleRunCropS3C2B`)

Implements and verifies `lhRunCropStage3C2B`, the second half of descriptor packing: reads the
29 output table pointers from `pS2`, `pS3A`, `pS3B`, `pS3C` and calls `lhRunCropWritePtrs` to
write slots `23..51` of `LhRunCropPtrs.desc` into `pDesc[23..51]`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pointer Suffix and Specification -/

@[expose] public section

/-- The 29-word pointer suffix (`23..51`) of `LhRunCropPtrs.desc`. -/
def lhRunCropDescPtrs (pt : LhRunCropPtrs) : List ℕ :=
  [pt.pOutT0, pt.pOutT1, pt.pOutT2, pt.pOutLb,
   pt.pOCFace, pt.pOCNp, pt.pOCPF, pt.pOCPO, pt.pOCVF, pt.pOCVO, pt.pOCEF, pt.pOCEO,
   pt.pSgG, pt.pSgSites, pt.pXSubA, pt.pYSubA, pt.pXSubB, pt.pYSubB,
   pt.pPcropA, pt.pPcropB, pt.pR0Verts, pt.pMCI0,
   pt.pKeptV, pt.pKeptE, pt.pOmG, pt.pOmMask, pt.pB0, pt.pVMask, pt.pEMask]

/-- Input bundle for Stage 3C2B. -/
structure LhRunCropStage3C2BIn where
  idx : Lemma107Idx
  s2 : LhRunCropS2Ptrs
  s3a : LhRunCropS3APtrs
  s3b : LhRunCropS3BPtrs
  s3c : LhRunCropS3CPtrs

/-- Constant time cost for `lhRunCropStage3C2B`. -/
def lhRunCropS3C2BCost : ℕ := 500

/-- Stage 3C2B: read the 29 output pointers and invoke `lhRunCropWritePtrs`. -/
wram_def lhRunCropStage3C2B (writePtrs : ℕ) (pDesc, pS2, pS3A, pS3B, pS3C) {
  pOutT0 := mem[pS3A + 2]
  pOutT1 := mem[pS3A + 3]
  pOutT2 := mem[pS3A + 4]
  pOutLb := mem[pS3A + 5]
  pOCFace := mem[pS3B + 0]
  pOCNp := mem[pS3B + 1]
  pOCPF := mem[pS3B + 2]
  pOCPO := mem[pS3B + 3]
  pOCVF := mem[pS3B + 4]
  pOCVO := mem[pS3B + 5]
  pOCEF := mem[pS3B + 6]
  pOCEO := mem[pS3B + 7]
  pSgG := mem[pS3A + 6]
  pSgSites := mem[pS3A + 7]
  pXSubA := mem[pS3A + 8]
  pYSubA := mem[pS3A + 9]
  pXSubB := mem[pS3C + 0]
  pYSubB := mem[pS3C + 1]
  pPcropA := mem[pS3C + 3]
  pPcropB := mem[pS3C + 4]
  pR0Verts := mem[pS3C + 5]
  pMCI0 := mem[pS3A + 10]
  pKeptV := mem[pS3A + 11]
  pKeptE := mem[pS3A + 12]
  pOmG := mem[pS2 + 5]
  pOmMask := mem[pS2 + 1]
  pB0 := mem[pS2 + 2]
  pVMask := mem[pS2 + 6]
  pEMask := mem[pS2 + 7]
  r2 := writePtrs(pDesc, pOutT0, pOutT1, pOutT2, pOutLb,
    pOCFace, pOCNp, pOCPF, pOCPO, pOCVF, pOCVO, pOCEF, pOCEO,
    pSgG, pSgSites, pXSubA, pYSubA, pXSubB, pYSubB,
    pPcropA, pPcropB, pR0Verts, pMCI0,
    pKeptV, pKeptE, pOmG, pOmMask, pB0, pVMask, pEMask)
  return 0
}

/-- Specification of `lhRunCropStage3C2B`. -/
noncomputable def lhRunCropStage3C2BSpec (w : ℕ) : Spec LhRunCropStage3C2BIn where
  pre := fun x args =>
    let idx := x.idx
    ⨆ (pDesc : ℕ) (pS2 : ℕ) (pS3A : ℕ) (pS3B : ℕ) (pS3C : ℕ),
      ⌜args = [pDesc, pS2, pS3A, pS3B, pS3C] ∧
        x.s2.Fits idx w ∧ x.s3a.Fits idx w ∧ x.s3b.Fits idx w ∧ x.s3c.Fits idx w ∧
        pDesc + 52 < 2 ^ w ∧ pS2 + 9 < 2 ^ w ∧
        pS3A + 18 < 2 ^ w ∧ pS3B + 9 < 2 ^ w ∧ pS3C + 7 < 2 ^ w ∧
        52 < 2 ^ w⌝ *
      Assn.free (pDesc + 23) 29 *
      Assn.list pS2 (x.s2.toList idx) *
      Assn.list pS3A x.s3a.toList *
      Assn.list pS3B x.s3b.toList *
      Assn.list pS3C x.s3c.toList
  post := fun x args ret =>
    let idx := x.idx
    ⨆ (pDesc : ℕ) (pS2 : ℕ) (pS3A : ℕ) (pS3B : ℕ) (pS3C : ℕ),
      let pt := lhRunCropPtrsOf pDesc x.s2 x.s3a x.s3b x.s3c
      ⌜args = [pDesc, pS2, pS3A, pS3B, pS3C] ∧ ret = 0⌝ *
      Assn.list (pDesc + 23) (lhRunCropDescPtrs pt) *
      Assn.list pS2 (x.s2.toList idx) *
      Assn.list pS3A x.s3a.toList *
      Assn.list pS3B x.s3b.toList *
      Assn.list pS3C x.s3c.toList

end

/-! ## 2. Private Helpers -/

private lemma lhRun_s3c2b_s2_get1 (s2 : LhRunCropS2Ptrs) (idx : Lemma107Idx)
    (h : 1 < (s2.toList idx).length) :
    (s2.toList idx)[1]'h = s2.pOmMask := by
  unfold LhRunCropS2Ptrs.toList; rfl

private lemma lhRun_s3c2b_s2_get2 (s2 : LhRunCropS2Ptrs) (idx : Lemma107Idx)
    (h : 2 < (s2.toList idx).length) :
    (s2.toList idx)[2]'h = s2.pB0 := by
  unfold LhRunCropS2Ptrs.toList; rfl

/-! ## 3. Verification -/

set_option maxHeartbeats 500000 in
public theorem lhRunCropStage3C2B_meets {w : ℕ} {p : Program}
    {fn writePtrs : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage3C2B writePtrs))
    (hWP : Meets w p writePtrs ((lhRunCropWritePtrsSpec w).withCost fun _ _ =>
      lhRunCropWritePtrsCost)) :
    Meets w p fn ((lhRunCropStage3C2BSpec w).withCost fun _ _ => lhRunCropS3C2BCost) := by
  sep_enter x with hS2Fits hS3AFits hS3BFits hS3CFits hpDesc hpS2 hpS3A hpS3B hpS3C hw52
  rcases x with ⟨idx, s2, s3a, s3b, s3c⟩
  dsimp only [lhRunCropStage3C2BSpec, Spec.withCost, lhRunCropS3C2BCost] at *
  have hpOmMask_f : s2.pOmMask < 2 ^ w := by have := hS2Fits.1; wr_omega
  have hpB0_f : s2.pB0 < 2 ^ w := by have := hS2Fits.2.1; wr_omega
  have hpOmG_f : s2.pOmG < 2 ^ w := by have := hS2Fits.2.2.2.2.1; wr_omega
  have hpVMask_f : s2.pVMask < 2 ^ w := by have := hS2Fits.2.2.2.2.2.1; wr_omega
  have hpEMask_f : s2.pEMask < 2 ^ w := by have := hS2Fits.2.2.2.2.2.2.1; wr_omega
  have hpOutT0_f : s3a.pOutT0 < 2 ^ w := by have := hS3AFits.2.2.1; wr_omega
  have hpOutT1_f : s3a.pOutT1 < 2 ^ w := by have := hS3AFits.2.2.2.1; wr_omega
  have hpOutT2_f : s3a.pOutT2 < 2 ^ w := by have := hS3AFits.2.2.2.2.1; wr_omega
  have hpOutLb_f : s3a.pOutLb < 2 ^ w := by have := hS3AFits.2.2.2.2.2.1; wr_omega
  have hpSgG_f : s3a.pSgG < 2 ^ w := by have := hS3AFits.2.2.2.2.2.2.1; wr_omega
  have hpSgSites_f : s3a.pSgSites < 2 ^ w := by have := hS3AFits.2.2.2.2.2.2.2.1; wr_omega
  have hpXSubA_f : s3a.pXSubA < 2 ^ w := by have := hS3AFits.2.2.2.2.2.2.2.2.1; wr_omega
  have hpYSubA_f : s3a.pYSubA < 2 ^ w := by have := hS3AFits.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hpMCI0_f : s3a.pMCI0 < 2 ^ w := by have := hS3AFits.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hpKeptV_f : s3a.pKeptV < 2 ^ w := by have := hS3AFits.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hpKeptE_f : s3a.pKeptE < 2 ^ w := by have := hS3AFits.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hpOCFace_f : s3b.pOCFace < 2 ^ w := by have := hS3BFits.1; wr_omega
  have hpOCNp_f : s3b.pOCNp < 2 ^ w := by have := hS3BFits.2.1; wr_omega
  have hpOCPF_f : s3b.pOCPF < 2 ^ w := by have := hS3BFits.2.2.1; wr_omega
  have hpOCPO_f : s3b.pOCPO < 2 ^ w := by have := hS3BFits.2.2.2.1; wr_omega
  have hpOCVF_f : s3b.pOCVF < 2 ^ w := by have := hS3BFits.2.2.2.2.1; wr_omega
  have hpOCVO_f : s3b.pOCVO < 2 ^ w := by have := hS3BFits.2.2.2.2.2.1; wr_omega
  have hpOCEF_f : s3b.pOCEF < 2 ^ w := by have := hS3BFits.2.2.2.2.2.2.1; wr_omega
  have hpOCEO_f : s3b.pOCEO < 2 ^ w := by have := hS3BFits.2.2.2.2.2.2.2.1; wr_omega
  have hpXSubB_f : s3c.pXSubB < 2 ^ w := by have := hS3CFits.1; wr_omega
  have hpYSubB_f : s3c.pYSubB < 2 ^ w := by have := hS3CFits.2.1; wr_omega
  have hpPcropA_f : s3c.pPcropA < 2 ^ w := by have := hS3CFits.2.2.2.1; wr_omega
  have hpPcropB_f : s3c.pPcropB < 2 ^ w := by have := hS3CFits.2.2.2.2.1; wr_omega
  have hpR0Verts_f : s3c.pR0Verts < 2 ^ w := by have := hS3CFits.2.2.2.2.2.1; wr_omega
  clear hS2Fits hS3AFits hS3BFits hS3CFits
  have hS2L : (s2.toList idx).length = 9 := rfl
  have hS3AL : s3a.toList.length = 18 := rfl
  have hS3BL : s3b.toList.length = 9 := rfl
  have hS3CL : s3c.toList.length = 7 := rfl
  generalize hS2List_def : s2.toList idx = s2List at *
  generalize hS3AList_def : s3a.toList = s3aList at *
  generalize hS3BList_def : s3b.toList = s3bList at *
  generalize hS3CList_def : s3c.toList = s3cList at *
  have hB1 : s2List[1]'(by wr_omega) = s2.pOmMask := by subst s2List; exact lhRun_s3c2b_s2_get1 s2 idx _
  have hB2 : s2List[2]'(by wr_omega) = s2.pB0 := by subst s2List; exact lhRun_s3c2b_s2_get2 s2 idx _
  have hB5 : s2List[5]'(by wr_omega) = s2.pOmG := by subst s2List; exact lhRun_s2_get5 s2 idx _
  have hB6 : s2List[6]'(by wr_omega) = s2.pVMask := by subst s2List; exact lhRun_s2_get6 s2 idx _
  have hB7 : s2List[7]'(by wr_omega) = s2.pEMask := by subst s2List; exact lhRun_s2_get7 s2 idx _
  have hA2 : s3aList[2]'(by wr_omega) = s3a.pOutT0 := by subst s3aList; rfl
  have hA3 : s3aList[3]'(by wr_omega) = s3a.pOutT1 := by subst s3aList; rfl
  have hA4 : s3aList[4]'(by wr_omega) = s3a.pOutT2 := by subst s3aList; rfl
  have hA5 : s3aList[5]'(by wr_omega) = s3a.pOutLb := by subst s3aList; rfl
  have hA6 : s3aList[6]'(by wr_omega) = s3a.pSgG := by subst s3aList; rfl
  have hA7 : s3aList[7]'(by wr_omega) = s3a.pSgSites := by subst s3aList; rfl
  have hA8 : s3aList[8]'(by wr_omega) = s3a.pXSubA := by subst s3aList; rfl
  have hA9 : s3aList[9]'(by wr_omega) = s3a.pYSubA := by subst s3aList; rfl
  have hA10 : s3aList[10]'(by wr_omega) = s3a.pMCI0 := by subst s3aList; rfl
  have hA11 : s3aList[11]'(by wr_omega) = s3a.pKeptV := by subst s3aList; rfl
  have hA12 : s3aList[12]'(by wr_omega) = s3a.pKeptE := by subst s3aList; rfl
  have hC0 : s3bList[0]'(by wr_omega) = s3b.pOCFace := by subst s3bList; rfl
  have hC1 : s3bList[1]'(by wr_omega) = s3b.pOCNp := by subst s3bList; rfl
  have hC2 : s3bList[2]'(by wr_omega) = s3b.pOCPF := by subst s3bList; rfl
  have hC3 : s3bList[3]'(by wr_omega) = s3b.pOCPO := by subst s3bList; rfl
  have hC4 : s3bList[4]'(by wr_omega) = s3b.pOCVF := by subst s3bList; rfl
  have hC5 : s3bList[5]'(by wr_omega) = s3b.pOCVO := by subst s3bList; rfl
  have hC6 : s3bList[6]'(by wr_omega) = s3b.pOCEF := by subst s3bList; rfl
  have hC7 : s3bList[7]'(by wr_omega) = s3b.pOCEO := by subst s3bList; rfl
  have hD0 : s3cList[0]'(by wr_omega) = s3c.pXSubB := by subst s3cList; rfl
  have hD1 : s3cList[1]'(by wr_omega) = s3c.pYSubB := by subst s3cList; rfl
  have hD3 : s3cList[3]'(by wr_omega) = s3c.pPcropA := by subst s3cList; rfl
  have hD4 : s3cList[4]'(by wr_omega) = s3c.pPcropB := by subst s3cList; rfl
  have hD5 : s3cList[5]'(by wr_omega) = s3c.pR0Verts := by subst s3cList; rfl
  -- Read all 29 output pointers
  sep_step; rw [hA2]
  sep_step; rw [hA3]
  sep_step; rw [hA4]
  sep_step; rw [hA5]
  sep_step; rw [hC0]
  sep_step; rw [hC1]
  sep_step; rw [hC2]
  sep_step; rw [hC3]
  sep_step; rw [hC4]
  sep_step; rw [hC5]
  sep_step; rw [hC6]
  sep_step; rw [hC7]
  sep_step; rw [hA6]
  sep_step; rw [hA7]
  sep_step; rw [hA8]
  sep_step; rw [hA9]
  sep_step; rw [hD0]
  sep_step; rw [hD1]
  sep_step; rw [hD3]
  sep_step; rw [hD4]
  sep_step; rw [hD5]
  sep_step; rw [hA10]
  sep_step; rw [hA11]
  sep_step; rw [hA12]
  sep_step; rw [hB5]
  sep_step; rw [hB1]
  sep_step; rw [hB2]
  sep_step; rw [hB6]
  sep_step; rw [hB7]
  -- Call writePtrs
  let pt := lhRunCropPtrsOf pDesc s2 s3a s3b s3c
  have hWP' := lhRun_meets_fix hWP pt
  dsimp only [lhRunCropWritePtrsSpec, Spec.withCost, pt, lhRunCropPtrsOf] at hWP'
  clear hWP
  sep_step from ()
  clear hWP'
  refine SE.ret (EvalsTo.const (by wr_omega)) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    Expr.size, lhRunCropDescPtrs, lhRunCropPtrsOf]
  sep_exists pDesc, pS2, pS3A, pS3B, pS3C
  dsimp only [lhRunCropWritePtrsCost]; decide

end MinorDecomp
