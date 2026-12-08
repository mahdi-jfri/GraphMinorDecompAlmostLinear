/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelsIterProof
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereArcs
public import MinorDecomp.Nest.BandAlgoGlueStrip
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): the level loop (`lhRunSphereLevels_meets`)

`lhRunSphereLevels` builds the `3n + 2` level cycles `D_i` of the sphere, their traces `Γ_i`
and their masks. It first lays out its tables on the bump heap at `hp` and computes the offset
tables of the two path lists (`lhRunTxOffs`). Then it runs `lhRunSphLevelStep` once per level.
Level `i` writes `D_i` and `Γ_i` at the ends of the flat tables built so far and its masks into
slot `i` of the mask tables. At the end it closes the offset tables, copies the top cycle, the
top trace and the top core-edge mask (`lcCopyRevSlice`), and writes the 17-word summary.

We prove it meets `lhRunSphereLevelsSpec` from the published specs of its three callees. The
loop invariant `lhRunSphLvInv` says what the tables hold after `i` levels (the definitions of
`BandAlgoLetterHandleRunSphereLevelsFacts`). One turn of the loop is
`lhRunSphLevelsIterMeets_holds` (`BandAlgoLetterHandleRunSphereLevelsIterProof`). This file
does the rest: the code before the loop, the loop rule, and the code after it
(`lhRunSphereLevels_meets_of_iter`). At the end, the kept tables and the pad
`lhRunSphLvPadAssn` fill the space of the procedure (`lhRunSphLv_keep_pad_le`).

The 33 assignments before the loop are fast only if their side goals close early. So the
context holds one linear fact for the end of the space, the chain of table addresses, and
`70 < 2 ^ w`. Each new address register is replaced by its output pointer.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

-- The output pointers of the tables, and the scratch of one level, in the proof below.
set_option hygiene false in
local notation "PT" => lhRunSphLevelsOutPtrs x hp

set_option hygiene false in
local notation "LvTX0" => (lhRunSphLevelsOutPtrs x hp).pDTopV + x.capD

set_option hygiene false in
local notation "LvTX1" => LvTX0 + 8 * x.n

set_option hygiene false in
local notation "LvCVS" => LvTX1 + 8 * x.n

set_option hygiene false in
local notation "LvSO" => LvCVS + (3 * x.n + 2) * x.N

set_option hygiene false in
local notation "LvAS" => LvSO + 2

set_option hygiene false in
local notation "SCR" => lhRunSphLevelStepScratch x.capRayBuf x.capRailBuf x.capMid x.capD x.capCi
  x.N x.A_sph.F

set_option hygiene false in
local notation "LvEND" => LvAS + (3 * x.n + 2) * SCR

/-- The 17 words of the summary, written one by one into 17 zero words. -/
private lemma lhRunSphLv_set17 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ℕ) :
    ((((((((((((((((((List.replicate 17 0).set 0 a0).set 1 a1).set 2 a2).set 3 a3).set 4 a4).set
      5 a5).set 6 a6).set 7 a7).set 8 a8).set 9 a9).set 10 a10).set 11 a11).set 12 a12).set
      13 a13).set 14 a14).set 15 a15).set 16 a16) =
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16] := by
  simp only [List.replicate_succ, List.replicate_zero, List.set_cons_zero, List.set_cons_succ]

set_option maxHeartbeats 4000000 in
/-- `lhRunSphereLevels` meets its published spec, given the published specs of its callees and
one turn of its loop (`LhRunSphLevelsIterMeets`). -/
public theorem lhRunSphereLevels_meets_of_iter {w : ℕ} {p : Program}
    {fn txOffsP levelStepP copySliceP : ℕ}
    (hIter : LhRunSphLevelsIterMeets w p levelStepP)
    (hfn : p.procs[fn]? = some (lhRunSphereLevels txOffsP levelStepP copySliceP))
    (hTx : Meets w p txOffsP ((lhRunTxOffsSpec w).withCost fun paths _ =>
      lhRunTxOffsCost paths.length))
    (hStep : Meets w p levelStepP ((lhRunSphLevelStepSpec w).withCost fun y _ =>
      lhRunSphLevelStepCost y.1 y.2))
    (hCopy : Meets w p copySliceP ((lcCopyRevSliceSpec w).withCost fun x _ =>
      lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lhRunSphereLevelsSpec w).withCost fun x _ => lhRunSphLevelsCost x) := by
  sep_enter x with hVal
  have hR0 := hVal.hR0Len
  have hR1 := hVal.hR1Len
  have hStepV := hVal.hStep
  have hpLvlIn := hVal.hpLvlIn
  have hpLvlOut := hVal.hpLvlOut
  have hw8n := hVal.hw8n
  -- Facts about the levels, from the validity of each level.
  have hDcap : ∀ j < 3 * x.n + 2, (lhRunSphLevelsDAt x j).verts.length ≤ x.capD :=
    fun j hj => (hStepV j hj).hTr.hCapGam
  have hEV : ∀ j < 3 * x.n + 2,
      (lhRunSphLevelsDAt x j).edges.length = (lhRunSphLevelsDAt x j).verts.length :=
    fun j hj => (hStepV j hj).hTr.hEL
  have hpR0 : x.pt.pRails0 + (Transaction.mk x.rails0).encode.length < 2 ^ w :=
    (hStepV 0 (by wr_omega)).hRails.hpRails0
  have hpR1 : x.pt.pRails1 + (Transaction.mk x.rails1).encode.length < 2 ^ w :=
    (hStepV 0 (by wr_omega)).hRails.hpRails1
  -- The addresses of the tables, one after the other.
  have a2 : (PT).pDVOffs = hp + (3 * x.n + 2) * x.capD := rfl
  have a3 : (PT).pDEFlat = (PT).pDVOffs + (3 * x.n + 2 + 1) := rfl
  have a4 : (PT).pDEOffs = (PT).pDEFlat + (3 * x.n + 2) * x.capD := rfl
  have a5 : (PT).pGamFlat = (PT).pDEOffs + (3 * x.n + 2 + 1) := rfl
  have a6 : (PT).pGamOffs = (PT).pGamFlat + (3 * x.n + 2) * x.capD := rfl
  have a7 : (PT).pInV = (PT).pGamOffs + (3 * x.n + 2 + 1) := rfl
  have a8 : (PT).pInE = (PT).pInV + (3 * x.n + 2) * x.N := rfl
  have a9 : (PT).pCoreE = (PT).pInE + (3 * x.n + 2) * x.M := rfl
  have a10 : (PT).pCoreVTop = (PT).pCoreE + (3 * x.n + 2) * x.M := rfl
  have a11 : (PT).pCoreETop = (PT).pCoreVTop + x.N := rfl
  have a12 : (PT).pGamTop = (PT).pCoreETop + x.M := rfl
  have a13 : (PT).pDTopV = (PT).pGamTop + x.capD := rfl
  have hS : SCR =
      79 + x.capRayBuf + 12 + x.capRailBuf + x.N + (70 + 4 * (2 * x.capCi + 1) + x.capMid) +
        (x.capD + 3 * x.A_sph.F) := rfl
  have hSle : SCR ≤ (3 * x.n + 2) * SCR := Nat.le_mul_of_pos_left _ (by wr_omega)
  -- All the addresses below the end of the space are words.
  have hEndEq : LvEND = hp + lhRunSphLevelsSpace x := by
    have hspace : lhRunSphLevelsSpace x = 3 * ((3 * x.n + 2) * x.capD) +
        3 * (3 * x.n + 2 + 1) + (3 * x.n + 2) * x.N + 2 * ((3 * x.n + 2) * x.M) + x.N + x.M +
        2 * x.capD + 16 * x.n + (3 * x.n + 2) * x.N + 2 + (3 * x.n + 2) * SCR := rfl
    wr_omega
  have hEnd : LvEND + x.rem < 2 ^ w := by
    have := hVal.hhpFit
    wr_omega
  clear hEndEq
  dsimp only [LhRunSphLevelsInput.words]
  -- Cut the space into the regions of the tables.
  sep_apply lhRunSphLv_space_split x hp
  -- Read the parameters.
  iterate 11 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn hN hM hF hcapRayBuf
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hcapRailBuf hcapMid hcapD
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hcapCi hpRails0 hpRails1
  subst hn hN hM hF hcapRayBuf hcapRailBuf hcapMid hcapD hcapCi hpRails0 hpRails1
  -- The sizes and the addresses of the tables.
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  have h70 : 70 < 2 ^ w := by wr_omega
  sep_step
  obtain rfl : perScr = SCR := hperScr.trans hS.symm
  sep_step
  sep_step
  obtain rfl : pDVOffs = (PT).pDVOffs := hpDVOffs.trans a2.symm
  sep_step
  obtain rfl : pDEFlat = (PT).pDEFlat := hpDEFlat.trans a3.symm
  sep_step
  obtain rfl : pDEOffs = (PT).pDEOffs := hpDEOffs.trans a4.symm
  sep_step
  obtain rfl : pGamFlat = (PT).pGamFlat := hpGamFlat.trans a5.symm
  sep_step
  obtain rfl : pGamOffs = (PT).pGamOffs := hpGamOffs.trans a6.symm
  sep_step
  obtain rfl : pInV = (PT).pInV := hpInV.trans a7.symm
  sep_step
  obtain rfl : pInE = (PT).pInE := hpInE.trans a8.symm
  sep_step
  obtain rfl : pCoreE = (PT).pCoreE := hpCoreE.trans a9.symm
  sep_step
  obtain rfl : pCoreVTop = (PT).pCoreVTop := hpCoreVTop.trans a10.symm
  sep_step
  obtain rfl : pCoreETop = (PT).pCoreETop := hpCoreETop.trans a11.symm
  sep_step
  obtain rfl : pGamTop = (PT).pGamTop := hpGamTop.trans a12.symm
  sep_step
  obtain rfl : pDTopV = (PT).pDTopV := hpDTopV.trans a13.symm
  iterate 6
    sep_step
    try subst_vars
  sep_apply lhRunSphLv_words_fold x pLvlIn
  -- The offset tables of the two path lists.
  sep_apply lhRunSphLv_inAssn_split x
  sep_apply (show Assn.free LvTX0 (8 * x.n) = Assn.free LvTX0 x.rails0.length by
    rw [hR0])
  sep_step from x.rails0
  sep_apply (show Assn.free LvTX1 (8 * x.n) =
    Assn.free LvTX1 x.rails1.length by rw [hR1])
  sep_step from x.rails1
  sep_apply (lhRunSphLv_inAssn_split x).symm
  iterate 6
    sep_step
  -- The tables before the first level.
  sep_apply lhRunSphLv_flat_zero hp ((3 * x.n + 2) * x.capD) (lhRunSphLvSD x 0)
    (lhRunSphLvDV x 0) rfl rfl
  sep_apply lhRunSphLv_flat_zero (PT).pDEFlat ((3 * x.n + 2) * x.capD) (lhRunSphLvSD x 0)
    (lhRunSphLvDE x 0) rfl rfl
  sep_apply lhRunSphLv_flat_zero (PT).pGamFlat ((3 * x.n + 2) * x.capD) (lhRunSphLvSG x 0)
    (lhRunSphLvGF x 0) rfl rfl
  sep_apply lhRunSphLv_offs_zero (PT).pDVOffs (3 * x.n + 2) (lhRunSphLvSD x)
  sep_apply lhRunSphLv_offs_zero (PT).pDEOffs (3 * x.n + 2) (lhRunSphLvSD x)
  sep_apply lhRunSphLv_offs_zero (PT).pGamOffs (3 * x.n + 2) (lhRunSphLvSG x)
  sep_apply lhRunSphLv_slot_zero (PT).pInV (3 * x.n + 2) x.N (lhRunSphLvInVT x 0) rfl
  sep_apply lhRunSphLv_slot_zero (PT).pInE (3 * x.n + 2) x.M (lhRunSphLvInET x 0) rfl
  sep_apply lhRunSphLv_slot_zero (PT).pCoreE (3 * x.n + 2) x.M (lhRunSphLvCET x 0) rfl
  sep_apply lhRunSphLv_CVT_zero x (PT).pCoreVTop
  sep_apply lhRunSphLv_block_zero LvCVS (3 * x.n + 2) x.N
  sep_apply lhRunSphLv_block_zero LvAS (3 * x.n + 2) SCR
  sep_apply Assn.free_le_block LvSO 2
  have hne0 : (0 : ℕ) ≠ 3 * x.n + 2 := by wr_omega
  have hTxC0 : lhRunTxOffsCost x.rails0.length = lhRunTxOffsCost (8 * x.n) := by rw [hR0]
  have hTxC1 : lhRunTxOffsCost x.rails1.length = lhRunTxOffsCost (8 * x.n) := by rw [hR1]
  have hSum0 : ((List.range 0).map (lhRunSphLevelStepCost x)).sum = 0 := rfl
  have hSD0 : lhRunSphLvSD x 0 = 0 := rfl
  have hSG0 : lhRunSphLvSG x 0 = 0 := rfl
  have hCost : lhRunSphLevelsCost x = 2 * lhRunTxOffsCost (8 * x.n) +
      ((List.range (3 * x.n + 2)).map (lhRunSphLevelStepCost x)).sum +
      2 * lcCopyRevSliceCost x.capD + lcCopyRevSliceCost x.M + 400 * (3 * x.n + 2) + 1200 := rfl
  -- The loop over the levels.
  sep_for (fun i (b : ℕ × ℕ × ℕ) =>
    ⟨[pLvlIn, hp, pLvlOut, x.n, x.N, x.M, x.A_sph.F, x.capRayBuf, x.capRailBuf, x.capMid,
      x.capD, x.capCi, x.pt.pRails0, x.pt.pRails1, 3 * x.n + 2, (3 * x.n + 2) * x.capD, SCR,
      hp, (PT).pDVOffs, (PT).pDEFlat, (PT).pDEOffs, (PT).pGamFlat, (PT).pGamOffs, (PT).pInV,
      (PT).pInE,
      (PT).pCoreE, (PT).pCoreVTop, (PT).pCoreETop, (PT).pGamTop, (PT).pDTopV, LvTX0,
      LvTX1, LvCVS, LvSO, LvAS, LvEND,
      (Transaction.mk x.rails0).encode.length, (Transaction.mk x.rails1).encode.length,
      lhRunSphLvSD x i, lhRunSphLvSG x i,
      if i = 3 * x.n + 2 then lhRunSphLvSD x (3 * x.n + 1) else 0,
      if i = 3 * x.n + 2 then lhRunSphLvSG x (3 * x.n + 1) else 0,
      if i = 3 * x.n + 2 then (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length else 0,
      if i = 3 * x.n + 2 then (lhRunSphLvGam x (3 * x.n + 1)).length else 0,
      i, b.1, 0, b.2.1, b.2.2, 0, 0, 0],
     i ≤ 3 * x.n + 2 ∧ ∀ j < i, (lhRunSphLvGam x j).length ≤ x.capD,
     (lhRunSphLevelsCost x : ℤ) - ((2 * lhRunTxOffsCost (8 * x.n) : ℕ) : ℤ) - 600 -
       9 * ((3 * x.n + 2 : ℕ) : ℤ) -
       (((List.range i).map (lhRunSphLevelStepCost x)).sum : ℤ) - 391 * (i : ℤ),
     [Assn.list pLvlIn x.words, lhRunSphLevelsInAssn x, Assn.free pLvlOut 17,
      Assn.free LvEND x.rem,
      Assn.list LvTX0 (lhRunTxOffsList x.rails0),
      Assn.list LvTX1 (lhRunTxOffsList x.rails1),
      Assn.list hp (lhRunSphLvDV x i),
      Assn.free (hp + lhRunSphLvSD x i) ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i),
      Assn.list (PT).pDVOffs
        ((List.range i).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0),
      Assn.list (PT).pDEFlat (lhRunSphLvDE x i),
      Assn.free ((PT).pDEFlat + lhRunSphLvSD x i) ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i),
      Assn.list (PT).pDEOffs
        ((List.range i).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0),
      Assn.list (PT).pGamFlat (lhRunSphLvGF x i),
      Assn.free ((PT).pGamFlat + lhRunSphLvSG x i) ((3 * x.n + 2) * x.capD - lhRunSphLvSG x i),
      Assn.list (PT).pGamOffs
        ((List.range i).map (lhRunSphLvSG x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0),
      Assn.list (PT).pInV (lhRunSphLvInVT x i),
      Assn.free ((PT).pInV + i * x.N) ((3 * x.n + 2 - i) * x.N),
      Assn.list (PT).pInE (lhRunSphLvInET x i),
      Assn.free ((PT).pInE + i * x.M) ((3 * x.n + 2 - i) * x.M),
      Assn.list (PT).pCoreE (lhRunSphLvCET x i),
      Assn.free ((PT).pCoreE + i * x.M) ((3 * x.n + 2 - i) * x.M),
      Assn.list (PT).pCoreVTop (lhRunSphLvCVT x i), Assn.free (PT).pCoreETop x.M,
      Assn.free (PT).pGamTop x.capD, Assn.free (PT).pDTopV x.capD,
      Assn.block LvCVS (i * x.N),
      Assn.free (LvCVS + i * x.N) ((3 * x.n + 2 - i) * x.N),
      Assn.block LvSO 2,
      Assn.block LvAS (i * SCR),
      Assn.free (LvAS + i * SCR) ((3 * x.n + 2 - i) * SCR)]⟩) with ⟨slot, lD, lG⟩
  · -- One turn of the loop: `LhRunSphLevelsIterMeets`.
    exact SE.names_irrel (hIter hStep x pLvlIn hp pLvlOut hVal
      (fun o _ => ((lhRunSphereLevelsSpec w).withCost fun x _ => lhRunSphLevelsCost x).post x
        [pLvlIn, hp, pLvlOut] o.value) i (slot, lD, lG) hhi ⟨hinv, hinv_1⟩)
  · -- After the loop: close the offset tables, copy the top level and write the summary.
    simp only [↓reduceIte]
    have hTop : 3 * x.n + 1 < 3 * x.n + 2 := by wr_omega
    have hGT : (lhRunSphLvGam x (3 * x.n + 1)).length ≤ x.capD := hinv_1 _ hTop
    have hDT := hDcap _ hTop
    have hSDle : lhRunSphLvSD x (3 * x.n + 2) ≤ (3 * x.n + 2) * x.capD :=
      lhRunSphLv_sum_le _ _ hDcap
    have hSGle : lhRunSphLvSG x (3 * x.n + 2) ≤ (3 * x.n + 2) * x.capD :=
      lhRunSphLv_sum_le _ _ hinv_1
    have hSDtop : lhRunSphLvSD x (3 * x.n + 2) = lhRunSphLvSD x (3 * x.n + 1) +
        (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length := lhRunSphLv_SD_succ x (3 * x.n + 1)
    have hSGtop : lhRunSphLvSG x (3 * x.n + 2) = lhRunSphLvSG x (3 * x.n + 1) +
        (lhRunSphLvGam x (3 * x.n + 1)).length := lhRunSphLv_SG_succ x (3 * x.n + 1)
    have hDVlen := lhRunSphLv_DV_length x (3 * x.n + 2)
    have hGFlen := lhRunSphLv_GF_length x (3 * x.n + 2)
    have hCElen : (lhRunSphLvCET x (3 * x.n + 2)).length = (3 * x.n + 2) * x.M :=
      lhRunSphLv_flatten_len _ _ (fun j => (lhRunSphLv_masks_len x j).2.2.2) _
    have hGsl : ((lhRunSphLvGF x (3 * x.n + 2)).drop (lhRunSphLvSG x (3 * x.n + 1))).take
        (lhRunSphLvGam x (3 * x.n + 1)).length = lhRunSphLvGam x (3 * x.n + 1) :=
      lhRunSphLv_GF_slice x (3 * x.n + 1)
    have hDsl : ((lhRunSphLvDV x (3 * x.n + 2)).drop (lhRunSphLvSD x (3 * x.n + 1))).take
        (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length =
        (lhRunSphLevelsDAt x (3 * x.n + 1)).verts :=
      lhRunSphLv_DV_slice x (3 * x.n + 1)
    have hCEsl : ((lhRunSphLvCET x (3 * x.n + 2)).drop ((3 * x.n + 2 - 1) * x.M)).take x.M =
        (lhRunSphLevelsMasksAt x (3 * x.n + 1)).2.2.2 := by
      rw [show 3 * x.n + 2 - 1 = 3 * x.n + 1 by wr_omega]; exact lhRunSphLv_CE_slice x (3 * x.n + 1)
    have hdropM : (List.replicate x.M 0).drop x.M = [] := by simp
    have hCEtop : (lhRunSphLevelsMasksAt x (3 * x.n + 1)).2.2.2.length = x.M :=
      (lhRunSphLv_masks_len x _).2.2.2
    have hMtop : (3 * x.n + 2 - 1) * x.M + x.M ≤ (3 * x.n + 2) * x.M := by
      have h1 : 3 * x.n + 2 - 1 = 3 * x.n + 1 := by wr_omega
      have h2 : (3 * x.n + 2) * x.M = (3 * x.n + 1) * x.M + x.M := by ring
      rw [h1]
      wr_omega
    -- Close the three offset tables.
    sep_step
    sep_step
    sep_step
    sep_apply congrArg (Assn.list (PT).pDVOffs)
      (lhRunSphLv_set_prefix (lhRunSphLvSD x) (show 3 * x.n + 2 < 3 * x.n + 2 + 1 by wr_omega))
    sep_apply congrArg (Assn.list (PT).pDEOffs)
      (lhRunSphLv_set_prefix (lhRunSphLvSD x) (show 3 * x.n + 2 < 3 * x.n + 2 + 1 by wr_omega))
    sep_apply congrArg (Assn.list (PT).pGamOffs)
      (lhRunSphLv_set_prefix (lhRunSphLvSG x) (show 3 * x.n + 2 < 3 * x.n + 2 + 1 by wr_omega))
    -- Copy the top trace, the top cycle and the top core-edge mask.
    sep_apply (show Assn.free (PT).pGamTop x.capD =
      Assn.list (PT).pGamTop (List.replicate x.capD 0) from rfl)
    sep_step from (⟨lhRunSphLvGF x (3 * x.n + 2), lhRunSphLvSG x (3 * x.n + 1),
      (lhRunSphLvGam x (3 * x.n + 1)).length, List.replicate x.capD 0, 0, 0⟩ : CopyRevSliceInput)
    sep_apply (show Assn.free (PT).pDTopV x.capD =
      Assn.list (PT).pDTopV (List.replicate x.capD 0) from rfl)
    sep_step from (⟨lhRunSphLvDV x (3 * x.n + 2), lhRunSphLvSD x (3 * x.n + 1),
      (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length, List.replicate x.capD 0, 0, 0⟩ :
      CopyRevSliceInput)
    sep_apply (show Assn.free (PT).pCoreETop x.M =
      Assn.list (PT).pCoreETop (List.replicate x.M 0) from rfl)
    sep_step from (⟨lhRunSphLvCET x (3 * x.n + 2), (3 * x.n + 2 - 1) * x.M, x.M,
      List.replicate x.M 0, 0, 0⟩ : CopyRevSliceInput)
    simp only [List.take_zero, List.nil_append, Nat.zero_add, ↓reduceIte, hGsl,
      hDsl, hCEsl, hdropM, List.append_nil]
    sep_apply lhRunSphLv_copy_out (PT).pGamTop x.capD (lhRunSphLvGam x (3 * x.n + 1))
    sep_apply lhRunSphLv_copy_out (PT).pDTopV x.capD (lhRunSphLevelsDAt x (3 * x.n + 1)).verts
    -- The regions left over are empty.
    sep_apply lhRunSphLv_free_nil ((PT).pInV + (3 * x.n + 2) * x.N) (3 * x.n + 2) x.N
    sep_apply lhRunSphLv_free_nil ((PT).pInE + (3 * x.n + 2) * x.M) (3 * x.n + 2) x.M
    sep_apply lhRunSphLv_free_nil ((PT).pCoreE + (3 * x.n + 2) * x.M) (3 * x.n + 2) x.M
    sep_apply lhRunSphLv_free_nil (LvCVS + (3 * x.n + 2) * x.N) (3 * x.n + 2) x.N
    sep_apply lhRunSphLv_free_nil (LvAS + (3 * x.n + 2) * SCR) (3 * x.n + 2) SCR
    sep_apply lhRunSphLv_final_fold x hp hEV
    -- The facts of the post: the kept tables and the pad fill the space.
    have hEndEq : LvEND = hp + lhRunSphLevelsSpace x := by
      have hspace : lhRunSphLevelsSpace x = 3 * ((3 * x.n + 2) * x.capD) +
          3 * (3 * x.n + 2 + 1) + (3 * x.n + 2) * x.N + 2 * ((3 * x.n + 2) * x.M) + x.N + x.M +
          2 * x.capD + 16 * x.n + (3 * x.n + 2) * x.N + 2 + (3 * x.n + 2) * SCR := rfl
      wr_omega
    have hKP : lhRunSphLevelsKeepAssn x hp * lhRunSphLvPadAssn x hp ≤
        Assn.block hp (LvEND - hp) := by
      rw [hEndEq, Nat.add_sub_cancel_left]
      exact lhRunSphLv_keep_pad_le x hp hR0 hR1 hEV hDcap hinv_1
    have hND := lhRunSphLvPadAssn_noDebt x hp
    have hcG : lcCopyRevSliceCost (lhRunSphLvGam x (3 * x.n + 1)).length ≤
        lcCopyRevSliceCost x.capD := by
      unfold lcCopyRevSliceCost; wr_omega
    have hcD : lcCopyRevSliceCost (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length ≤
        lcCopyRevSliceCost x.capD := by
      unfold lcCopyRevSliceCost; wr_omega
    -- Write the summary and return.
    iterate 17 sep_step
    have hOut := lhRunSphLv_set17 (lhRunSphLvGam x (3 * x.n + 1)).length
      (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length (lhRunSphLvSD x (3 * x.n + 2))
      (lhRunSphLvSG x (3 * x.n + 2)) hp (PT).pDVOffs (PT).pDEFlat (PT).pDEOffs (PT).pGamFlat
      (PT).pGamOffs (PT).pInV (PT).pInE (PT).pCoreE (PT).pCoreVTop (PT).pCoreETop (PT).pGamTop
      (PT).pDTopV
    rw [← lhRunSphLv_outWords] at hOut
    sep_apply congrArg (Assn.list pLvlOut) hOut
    refine SE.ret (v := LvEND) (n := 2) ((EvalsTo.reg 35).congr_val rfl) rfl rfl ?_
    dsimp only [Spec.withCost, lhRunSphereLevelsSpec]
    sep_exists pLvlIn, hp, pLvlOut, lhRunSphLvPadAssn x hp

/-- `lhRunSphereLevels` meets its published spec, given the published specs of its callees. -/
public theorem lhRunSphereLevels_meets {w : ℕ} {p : Program}
    {fn txOffsP levelStepP copySliceP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphereLevels txOffsP levelStepP copySliceP))
    (hTx : Meets w p txOffsP ((lhRunTxOffsSpec w).withCost fun paths _ =>
      lhRunTxOffsCost paths.length))
    (hStep : Meets w p levelStepP ((lhRunSphLevelStepSpec w).withCost fun y _ =>
      lhRunSphLevelStepCost y.1 y.2))
    (hCopy : Meets w p copySliceP ((lcCopyRevSliceSpec w).withCost fun x _ =>
      lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lhRunSphereLevelsSpec w).withCost fun x _ => lhRunSphLevelsCost x) :=
  lhRunSphereLevels_meets_of_iter lhRunSphLevelsIterMeets_holds hfn hTx hStep hCopy

end MinorDecomp
