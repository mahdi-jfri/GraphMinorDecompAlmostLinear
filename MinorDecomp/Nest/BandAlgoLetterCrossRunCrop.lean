/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropE
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Stage 1 Procedure (`lcRunCrop`, Calls 1–10) for Crosscap Lemma 10.7

Composes Stage 1 initialization (`lcRunCropInit`), cycle tracing and radial path scanning
(`lcRunCropTrace`), and output construction (`lcRunCropTail`: band restricting, restricted linkage,
cycle `r0` pullback, outer-cell filtering, and 46-word descriptor emission) into the 3-call driver
`lcRunCrop`.

- Precondition: `lcRunInputTabs idx inPt`, `LcRunCropFacts idx`, and `lcRunCropSpace` free words
  at `hp`.
- Postcondition: `lcRunInputTabs idx inPt * lcRunCropTabs idx crPt * Assn.free newHp rem * Assn.gc`
  with `crPt.pDesc = hp`, `crPt.Fits idx w`, and `newHp ≤ hp + lcRunCropSpace`.
- Cost: explicit linear bound `lcRunCropCost idx.cylEnc.length idx.linkEnc.length`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Stage 1 (calls 1–10) of the crosscap Lemma 10.7 program: computes all 26 tables and the
46-word descriptor `lcRunCropDesc idx crPt` (at `crPt.pDesc = hp`) of `letterCrossCropDet idx`,
returning the advanced heap pointer `newHp`. -/
wram_def lcRunCrop (cropInit cropTrace cropTail : ℕ)
    (pCyl, cylLen, pLink, linkLen, g, r0, r, hp) {
  hp1 := cropInit(pCyl, hp + 46)
  hp2 := cropTrace(pCyl, cylLen, g, r0, r, hp + 46, hp1)
  cur := cropTail(pCyl, cylLen, pLink, linkLen, g, r0, r, hp, hp1, hp2)
  return cur
}

/-- Specification of Stage (a) (`lcRunCrop`, calls 1–10). -/
noncomputable def lcRunCropSpec (w : ℕ) : Spec (Lemma107Idx × LcRunInputPtrs × ℕ) where
  pre := fun (idx, inPt, rem) args =>
    ⨆ (hp : ℕ),
      ⌜args = [inPt.cylPtr, idx.cylEnc.length, inPt.linkPtr, idx.linkEnc.length,
               idx.c + Wall.lemma106L idx.p + 1, idx.c + 1, idx.r, hp] ∧
        LcRunCropFacts idx ∧ inPt.Fits idx w ∧
        hp + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + rem < 2 ^ w ∧
        idx.cylEnc.length + idx.cylEnc.length < 2 ^ w ∧
        9 + 2 * idx.s + 2 * idx.r + 2 < 2 ^ w ∧ 46 < 2 ^ w⌝ *
      lcRunInputTabs idx inPt *
      Assn.free hp (lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + rem)
  post := fun (idx, inPt, rem) args newHp =>
    ⨆ (hp : ℕ) (crPt : LcRunCropPtrs),
      ⌜args = [inPt.cylPtr, idx.cylEnc.length, inPt.linkPtr, idx.linkEnc.length,
               idx.c + Wall.lemma106L idx.p + 1, idx.c + 1, idx.r, hp] ∧
        crPt.pDesc = hp ∧ crPt.Fits idx w ∧
        newHp ≤ hp + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length⌝ *
      lcRunInputTabs idx inPt *
      lcRunCropTabs idx crPt *
      Assn.free newHp rem * Assn.gc

end

section CropProof

attribute [local irreducible] letterCrossCropDet cylParts encParts Lemma107Idx.cylEnc
  TracedMap.fullTrace lcSideMaskDet lcChordTabDet lcEdgeCellTabDet lcNodeMaskDet

set_option maxHeartbeats 600000 in
/-- Verification of Stage (a) (`lcRunCrop`, calls 1–10) with explicit linear space and cost. -/
public theorem lcRunCrop_meets {w : ℕ} {p : Program}
    {fn cropInit cropTrace cropTail : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCrop cropInit cropTrace cropTail))
    (hInit : Meets w p cropInit ((lcRunCropInitSpec w).withCost fun x _ =>
      lcRunCropInitCost x.1.cylEnc.length))
    (hTrace : Meets w p cropTrace ((lcRunCropTraceSpec w).withCost fun x _ =>
      lcRunCropTraceCost x.1.cylEnc.length))
    (hTail : Meets w p cropTail ((lcRunCropTailSpec w).withCost fun x _ =>
      lcRunCropTailCost x.1.cylEnc.length x.1.linkEnc.length)) :
    Meets w p fn ((lcRunCropSpec w).withCost fun x _ =>
      lcRunCropCost x.1.cylEnc.length x.1.linkEnc.length) := by
  sep_enter ⟨idx, inPt, rem⟩ with hf hinFits hhp h2cyl hwBase hw46
  obtain ⟨hinCyl, hinLink, hinGap⟩ := hinFits
  sep_apply (show lcRunInputTabs idx inPt =
      Assn.list inPt.cylPtr idx.cylEnc * Assn.list inPt.linkPtr idx.linkEnc *
      Assn.list inPt.gapPtr idx.gapEnc from rfl)
  let initSp := lcRunCropInitSpace idx.cylEnc.length
  let traceSp := lcRunCropTraceSpace idx.cylEnc.length
  let tailSp := lcRunCropTailSpace idx.cylEnc.length idx.linkEnc.length
  have hsp1 : lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + rem =
      46 + (initSp + (traceSp + (tailSp + rem))) := by
    dsimp only [initSp, traceSp, tailSp, lcRunCropTailSpace, lcRunCropSpace,
      lcRunCropInitSpace, lcRunCropTraceSpace]; wr_omega
  rw [hsp1]
  sep_apply (lcRun_free_split_add hp 46 (initSp + (traceSp + (tailSp + rem))))
  -- Call 1: `lcRunCropInit`
  have hhpInit : (hp + 46) + initSp + (traceSp + (tailSp + rem)) < 2 ^ w := by wr_omega
  sep_step from (idx, traceSp + (tailSp + rem))
  have hwp_eq : wp.pWork = hp + 46 := by assumption
  have hwpFits : wp.Fits idx w := by assumption
  have hhp1_le : hp1 ≤ hp + 46 + initSp := by assumption
  -- Call 2: `lcRunCropTrace`
  have hhpTrace : hp1 + traceSp + (tailSp + rem) < 2 ^ w := by wr_omega
  sep_step from (idx, wp, tailSp + rem)
  have htp_eq : tp.pTrace = hp1 := by assumption
  have htpFits : tp.Fits idx w := by assumption
  have hhp2_le : hp2 ≤ hp1 + traceSp := by assumption
  -- Call 3: `lcRunCropTail`
  have hhp2_tot : hp2 ≤ hp + 46 + initSp + traceSp := by wr_omega
  sep_step from (idx, inPt, wp, tp, rem)
  have hcrDesc : crPt.pDesc = hp := by assumption
  have hcrFits : crPt.Fits idx w := by assumption
  have hcur_le : cur ≤ hp + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length := by assumption
  dsimp only [lcRunCropInitCost, lcRunCropTraceCost, lcRunCropTailCost,
    lcRunCropDoBandCost, lcRunCropDoPostACost, lcRunCropDoPostBCost,
    lcRunCropWriteDescCost, lcRunCropCost] at *
  refine SE.ret (v := cur) (n := 2) ((EvalsTo.reg 10).congr_val rfl) rfl rfl ?_
  dsimp only [Spec.withCost, lcRunCropSpec]
  sep_exists hp, crPt

end CropProof

end MinorDecomp
