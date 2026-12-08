/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropS3C1
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Assembly Part 3C2A: Descriptor Scalars (`BandAlgoLetterHandleRunCropS3C2A`)

Implements and verifies `lhRunCropStage3C2A`, the first half of descriptor packing: reads the
pointers to the six small scalar arrays from `pS2`, `pS3A`, `pS3B`, `pS3C`, computes `g := c + p + 20`,
and calls `lhRunCropWriteScalars` to write the 23 scalars of `LhRunCropPtrs.desc` into `pDesc[0..22]`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Descriptor Helpers and Specification -/

@[expose] public section

/-- Assemble the final `LhRunCropPtrs` record from `pDesc` and the stage handoff records. -/
def lhRunCropPtrsOf (pDesc : ℕ) (s2 : LhRunCropS2Ptrs) (s3a : LhRunCropS3APtrs)
    (s3b : LhRunCropS3BPtrs) (s3c : LhRunCropS3CPtrs) : LhRunCropPtrs :=
  { pDesc := pDesc,
    pOutT0 := s3a.pOutT0, pOutT1 := s3a.pOutT1, pOutT2 := s3a.pOutT2, pOutLb := s3a.pOutLb,
    pOCFace := s3b.pOCFace, pOCNp := s3b.pOCNp, pOCPF := s3b.pOCPF, pOCPO := s3b.pOCPO,
    pOCVF := s3b.pOCVF, pOCVO := s3b.pOCVO, pOCEF := s3b.pOCEF, pOCEO := s3b.pOCEO,
    pSgG := s3a.pSgG, pSgSites := s3a.pSgSites,
    pXSubA := s3a.pXSubA, pYSubA := s3a.pYSubA,
    pXSubB := s3c.pXSubB, pYSubB := s3c.pYSubB,
    pPcropA := s3c.pPcropA, pPcropB := s3c.pPcropB, pR0Verts := s3c.pR0Verts,
    pMCI0 := s3a.pMCI0, pKeptV := s3a.pKeptV, pKeptE := s3a.pKeptE,
    pOmG := s2.pOmG, pOmMask := s2.pOmMask, pB0 := s2.pB0,
    pVMask := s2.pVMask, pEMask := s2.pEMask }

/-- The 23-word scalar prefix (`0..22`) of `LhRunCropPtrs.desc`. -/
noncomputable def lhRunCropDescScalars (idx : Lemma107Idx) : List ℕ :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0VertsLen := (lhRing idx (idx.c + 1)).verts.length
  let ops := rc.outerCells.map Cell.ports
  let ovs := rc.outerCells.map Cell.verts
  let oes := rc.outerCells.map Cell.edges
  [rc.g, idx.s, idx.K, idx.R.cells.length, idx.S.graph.n, idx.S.graph.m,
   rc.M_out.F, rc.outer_out, rc.hole_out, rc.outerCells.length,
   rc.keptV.length, rc.keptE.length, rc.Ω_g.length,
   (cr.X_sub 0).length, (cr.Y_sub 0).length, (cr.P_crop 0).encode.length,
   (cr.X_sub 1).length, (cr.Y_sub 1).length, (cr.P_crop 1).encode.length,
   r0VertsLen, ops.flatten.length, ovs.flatten.length, oes.flatten.length]

/-- The 6 small scalar arrays read by `lhRunCropStage3C2A`. -/
noncomputable def lhRunCropS3C2ScalarTabs (idx : Lemma107Idx)
    (s3a : LhRunCropS3APtrs) (s3b : LhRunCropS3BPtrs) (s3c : LhRunCropS3CPtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let ops := rc.outerCells.map Cell.ports
  let ovs := rc.outerCells.map Cell.verts
  let oes := rc.outerCells.map Cell.edges
  Assn.list s3a.pMeta [rc.M_out.F, rc.keptV.length, rc.keptE.length, 2 + 2 * rc.keptE.length] *
  Assn.list s3a.pOutHdr [rc.outer_out, rc.hole_out] *
  Assn.list s3b.pOCHdr [rc.outerCells.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length] *
  Assn.list s3a.pLensA [(cr.X_sub 0).length, (cr.Y_sub 0).length] *
  Assn.list s3c.pLensB [(cr.X_sub 1).length, (cr.Y_sub 1).length] *
  Assn.list s3c.pCropLens [(cr.P_crop 0).encode.length, (cr.P_crop 1).encode.length]

/-- Input bundle for Stage 3C2 (and 3C2A). -/
structure LhRunCropStage3C2In where
  idx : Lemma107Idx
  facts : LhRunCropFacts idx
  pCyl : ℕ
  s2 : LhRunCropS2Ptrs
  s3a : LhRunCropS3APtrs
  s3b : LhRunCropS3BPtrs
  s3c : LhRunCropS3CPtrs

/-- Constant time cost for `lhRunCropStage3C2A`. -/
def lhRunCropS3C2ACost : ℕ := 500

/-- Stage 3C2A: read the scalar array pointers and invoke `lhRunCropWriteScalars`. -/
wram_def lhRunCropStage3C2A (writeScalars : ℕ)
    (p, c, pDesc, pHdr, pS2, pS3A, pS3B, pS3C) {
  g := c + p + 20
  gLen := mem[pS2 + 0]
  pMeta := mem[pS3A + 15]
  pOutHdr := mem[pS3A + 16]
  pLensA := mem[pS3A + 17]
  pOCHdr := mem[pS3B + 8]
  pLensB := mem[pS3C + 2]
  pCropLens := mem[pS3C + 6]
  r1 := writeScalars(g, gLen, pHdr, pMeta, pOutHdr, pOCHdr, pLensA, pLensB, pCropLens, pDesc)
  return 0
}

/-- Specification of `lhRunCropStage3C2A`. -/
noncomputable def lhRunCropStage3C2ASpec (w : ℕ) : Spec LhRunCropStage3C2In where
  pre := fun x args =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    ⨆ (pDesc : ℕ) (pHdr : ℕ) (pS2 : ℕ) (pS3A : ℕ) (pS3B : ℕ) (pS3C : ℕ),
      ⌜args = [idx.p, idx.c, pDesc, pHdr, pS2, pS3A, pS3B, pS3C] ∧
        x.s3a.Fits idx w ∧ x.s3b.Fits idx w ∧ x.s3c.Fits idx w ∧
        pDesc + 23 < 2 ^ w ∧ pHdr + 19 < 2 ^ w ∧ pS2 + 9 < 2 ^ w ∧
        pS3A + 18 < 2 ^ w ∧ pS3B + 9 < 2 ^ w ∧ pS3C + 7 < 2 ^ w ∧
        2 * cylLen + 100 < 2 ^ w⌝ *
      Assn.free pDesc 23 *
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
      ⌜args = [idx.p, idx.c, pDesc, pHdr, pS2, pS3A, pS3B, pS3C] ∧ ret = 0⌝ *
      Assn.list pDesc (lhRunCropDescScalars idx) *
      Assn.list pHdr (lhRunCropHdrList idx hf x.pCyl) *
      Assn.list pS2 (x.s2.toList idx) *
      Assn.list pS3A x.s3a.toList *
      Assn.list pS3B x.s3b.toList *
      Assn.list pS3C x.s3c.toList *
      lhRunCropS3C2ScalarTabs idx x.s3a x.s3b x.s3c

end

/-! ## 2. Verification -/

set_option maxHeartbeats 400000 in
public theorem lhRunCropStage3C2A_meets {w : ℕ} {p : Program}
    {fn writeScalars : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage3C2A writeScalars))
    (hWS : Meets w p writeScalars ((lhRunCropWriteScalarsSpec w).withCost fun _ _ =>
      lhRunCropWriteScalarsCost)) :
    Meets w p fn ((lhRunCropStage3C2ASpec w).withCost fun _ _ => lhRunCropS3C2ACost) := by
  sep_enter x with hS3AFits hS3BFits hS3CFits hpDesc hpHdr hpS2 hpS3A hpS3B hpS3C h2cyl
  rcases x with ⟨idx, hf, pCyl, s2, s3a, s3b, s3c⟩
  dsimp only [lhRunCropStage3C2ASpec, Spec.withCost, lhRunCropS3C2ACost,
    lhRunCropS3C2ScalarTabs] at *
  have hDims := lhRunCrop_cyl_dims idx hf
  have hls_le := hDims.2.2.2.2.2.2.2.2.1
  have hls_eq := hDims.2.2.2.2.2.2.2.2.2.2
  clear hDims
  have hg_lt := hf.hg_lt
  have hg_val : idx.c + idx.p + 20 = idx.c + Wall.lemma106L idx.p + 1 := by
    unfold Wall.lemma106L; wr_omega
  have hg_fit : idx.c + idx.p + 20 < 2 ^ w := by wr_omega
  have hcp_fit : idx.c + idx.p < 2 ^ w := by wr_omega
  have hpMeta_f : s3a.pMeta + 4 < 2 ^ w := hS3AFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpOutHdr_f : s3a.pOutHdr + 2 < 2 ^ w := hS3AFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpLensA_f : s3a.pLensA + 2 < 2 ^ w := hS3AFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hpOCHdr_f : s3b.pOCHdr + 4 < 2 ^ w := hS3BFits.2.2.2.2.2.2.2.2
  have hpLensB_f : s3c.pLensB + 2 < 2 ^ w := hS3CFits.2.2.1
  have hpCropLens_f : s3c.pCropLens + 2 < 2 ^ w := hS3CFits.2.2.2.2.2.2
  clear hS3AFits hS3BFits hS3CFits
  generalize hcr_def : letterHandleCropDet idx = cr at *
  generalize hrc_def : cr.ring = rc at *
  have hS2L : (s2.toList idx).length = 9 := rfl
  have hS3AL : s3a.toList.length = 18 := rfl
  have hS3BL : s3b.toList.length = 9 := rfl
  have hS3CL : s3c.toList.length = 7 := rfl
  generalize hS2List_def : s2.toList idx = s2List at *
  generalize hS3AList_def : s3a.toList = s3aList at *
  generalize hS3BList_def : s3b.toList = s3bList at *
  generalize hS3CList_def : s3c.toList = s3cList at *
  generalize hHdrList_def : lhRunCropHdrList idx hf pCyl = hdrList at *
  have hB0 : s2List[0]'(by wr_omega) = rc.Ω_g.length := by
    subst s2List; exact (lhRun_s2_get0 s2 idx _).trans (by rw [hcr_def, hrc_def])
  have hA15 : s3aList[15]'(by wr_omega) = s3a.pMeta := by subst s3aList; rfl
  have hA16 : s3aList[16]'(by wr_omega) = s3a.pOutHdr := by subst s3aList; rfl
  have hA17 : s3aList[17]'(by wr_omega) = s3a.pLensA := by subst s3aList; rfl
  have hC8 : s3bList[8]'(by wr_omega) = s3b.pOCHdr := by subst s3bList; rfl
  have hD2 : s3cList[2]'(by wr_omega) = s3c.pLensB := by subst s3cList; rfl
  have hD6 : s3cList[6]'(by wr_omega) = s3c.pCropLens := by subst s3cList; rfl
  sep_step; subst g; rw [hg_val]
  sep_step; rw [hB0]
  sep_step; rw [hA15]
  sep_step; rw [hA16]
  sep_step; rw [hA17]
  sep_step; rw [hC8]
  sep_step; rw [hD2]
  sep_step; rw [hD6]
  have hWS' := lhRun_meets_fix hWS (⟨idx, hf⟩, pCyl)
  dsimp only [lhRunCropWriteScalarsSpec, Spec.withCost] at hWS'
  rw [hcr_def, hrc_def, hHdrList_def] at hWS'
  clear hWS
  have hw25 : 25 < 2 ^ w := by wr_omega
  sep_step from ()
  clear hWS'
  have hCost : lhRunCropWriteScalarsCost + 100 ≤ 500 := by
    dsimp only [lhRunCropWriteScalarsCost]; wr_omega
  refine SE.ret (EvalsTo.const (by wr_omega)) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    Expr.size, lhRunCropDescScalars, lhRunCropS3C2ScalarTabs]
  rw [hcr_def, hrc_def]
  sep_exists pDesc, pHdr, pS2, pS3A, pS3B, pS3C

end MinorDecomp
