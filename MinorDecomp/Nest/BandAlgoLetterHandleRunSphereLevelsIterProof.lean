/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelsIter
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): proof of one turn of the level loop (`lhRunSphLevelsIterMeets_holds`)

Proves `LhRunSphLevelsIterMeets w p levelStepP` (stated in
`Nest/BandAlgoLetterHandleRunSphereLevelsIter.lean`), the loop-body premise `hbody` of
`SE.for_seq_any_words` for `lhRunSphereLevels_meets`.

The proof splits into the two cases of the level counter `i < 3n + 2`:
- `lhRunSphLv_iter_low`: levels `i + 1 < 3n + 2`, whose core-vertex mask is written to the scratch
  slot `LvCVS + i * x.N` and immediately absorbed into `Assn.block LvCVS ((i + 1) * x.N)`.
- `lhRunSphLv_iter_top`: the top level `i = 3n + 1`, whose core-vertex mask is written directly to
  `pCoreVTop`, recording `(offDTop, offGTop, lenDTop, lenGTop)`.

All per-iteration word-size bounds are derived once in `lhRunSphLv_iter_bounds`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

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

/-! ## 1. Per-Iteration Word-Size Bounds -/

/-- All `< 2 ^ w` arithmetic bounds needed by one turn `i < 3n + 2` of `lhRunSphLvBody`. -/
private lemma lhRunSphLv_iter_bounds {w : ℕ} (x : LhRunSphLevelsInput) (hp i : ℕ)
    (hi : i < 3 * x.n + 2)
    (hhpFit : hp + lhRunSphLevelsSpace x + x.rem < 2 ^ w)
    (hSDr : lhRunSphLvSD x i + x.capD ≤ (3 * x.n + 2) * x.capD)
    (hSGr : lhRunSphLvSG x i + x.capD ≤ (3 * x.n + 2) * x.capD)
    (hDi : (lhRunSphLevelsDAt x i).verts.length ≤ x.capD) :
    11 < 2 ^ w ∧
    3 * x.n + 2 < 2 ^ w ∧
    (3 * x.n + 2) * x.capD < 2 ^ w ∧
    (PT).pDVOffs + i < 2 ^ w ∧
    (PT).pDEOffs + i < 2 ^ w ∧
    (PT).pGamOffs + i < 2 ^ w ∧
    hp + lhRunSphLvSD x i < 2 ^ w ∧
    (PT).pDEFlat + lhRunSphLvSD x i < 2 ^ w ∧
    (PT).pGamFlat + lhRunSphLvSG x i < 2 ^ w ∧
    i * x.N < 2 ^ w ∧
    (PT).pInV + i * x.N < 2 ^ w ∧
    i * x.M < 2 ^ w ∧
    (PT).pInE + i * x.M < 2 ^ w ∧
    (PT).pCoreE + i * x.M < 2 ^ w ∧
    LvCVS + i * x.N < 2 ^ w ∧
    LvSO + 1 < 2 ^ w ∧
    i * SCR < 2 ^ w ∧
    LvAS + i * SCR < 2 ^ w ∧
    lhRunSphLvSD x i + (lhRunSphLevelsDAt x i).verts.length < 2 ^ w := by
  have hiN : i * x.N + x.N ≤ (3 * x.n + 2) * x.N := by
    have h := Nat.mul_le_mul_right x.N hi
    rwa [Nat.succ_mul] at h
  have hiM : i * x.M + x.M ≤ (3 * x.n + 2) * x.M := by
    have h := Nat.mul_le_mul_right x.M hi
    rwa [Nat.succ_mul] at h
  have hiS : i * SCR + SCR ≤ (3 * x.n + 2) * SCR := by
    have h := Nat.mul_le_mul_right SCR hi
    rwa [Nat.succ_mul] at h
  dsimp only [lhRunSphLevelsOutPtrs, lhRunSphLevelsSpace] at hhpFit ⊢
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega⟩

private lemma lhRunSphLv_offs_len (g : ℕ → ℕ) (n i : ℕ) (hi : i < n + 1) :
    ((List.range i).map g ++ List.replicate (n + 1 - i) 0).length = n + 1 := by
  simp; wr_omega

private lemma lhRunSphLv_ptDVFlat (x : LhRunSphLevelsInput) (hp : ℕ) :
    (lhRunSphLevelsOutPtrs x hp).pDVFlat = hp := rfl

private lemma lhRunSphLv_trIn_D (x : LhRunSphLevelsInput) (j : ℕ) :
    (lhRunSphLevelsTrIn x j).D = lhRunSphLevelsDAt x j := rfl

private lemma lhRunSphLv_trIn_capGam (x : LhRunSphLevelsInput) (j : ℕ) :
    (lhRunSphLevelsTrIn x j).capGam = x.capD := rfl

attribute [local irreducible] lhRunSphLevelsSpace lhRunSphLevelsOutPtrs lhRunSphLevelStepScratch
  lhRunSphLevelsInAssn lhRunSphLevelsDAt lhRunSphLevelsMasksAt lhRunSphLevelsTrIn
  lhRunSphTraceRaw lhRunSphLvGam lhRunSphLvSD lhRunSphLvSG
  lhRunSphLvDV lhRunSphLvDE lhRunSphLvGF lhRunSphLvInVT lhRunSphLvInET lhRunSphLvCET
  lhRunSphLvCVT lhRunSphLevelsCost lhRunSphLevelStepCost lhRunTxOffsCost lhRunTxOffsList
  LhRunSphLevelsInput.words

/-! ## 2. Opaque Memory-Box Definitions and Split/Merge Lemmas -/

/-- The 27 atoms untouched by the three offset writes at the start of turn `i`. -/
private noncomputable def lhIterBodyBox (x : LhRunSphLevelsInput)
    (pLvlIn hp pLvlOut i : ℕ) : Assn :=
  Assn.list pLvlIn x.words * lhRunSphLevelsInAssn x * Assn.free pLvlOut 17 *
  Assn.free LvEND x.rem *
  Assn.list LvTX0 (lhRunTxOffsList x.rails0) *
  Assn.list LvTX1 (lhRunTxOffsList x.rails1) *
  Assn.list hp (lhRunSphLvDV x i) *
  Assn.free (hp + lhRunSphLvSD x i) ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i) *
  Assn.list (PT).pDEFlat (lhRunSphLvDE x i) *
  Assn.free ((PT).pDEFlat + lhRunSphLvSD x i) ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i) *
  Assn.list (PT).pGamFlat (lhRunSphLvGF x i) *
  Assn.free ((PT).pGamFlat + lhRunSphLvSG x i) ((3 * x.n + 2) * x.capD - lhRunSphLvSG x i) *
  Assn.list (PT).pInV (lhRunSphLvInVT x i) *
  Assn.free ((PT).pInV + i * x.N) ((3 * x.n + 2 - i) * x.N) *
  Assn.list (PT).pInE (lhRunSphLvInET x i) *
  Assn.free ((PT).pInE + i * x.M) ((3 * x.n + 2 - i) * x.M) *
  Assn.list (PT).pCoreE (lhRunSphLvCET x i) *
  Assn.free ((PT).pCoreE + i * x.M) ((3 * x.n + 2 - i) * x.M) *
  Assn.list (PT).pCoreVTop (lhRunSphLvCVT x i) * Assn.free (PT).pCoreETop x.M *
  Assn.free (PT).pGamTop x.capD * Assn.free (PT).pDTopV x.capD *
  Assn.block LvCVS (i * x.N) *
  Assn.free (LvCVS + i * x.N) ((3 * x.n + 2 - i) * x.N) *
  Assn.block LvSO 2 *
  Assn.block LvAS (i * SCR) *
  Assn.free (LvAS + i * SCR) ((3 * x.n + 2 - i) * SCR)

/-- The 25 atoms untouched by `levelStepP` in the low-level case (`i + 1 < 3n + 2`). -/
private noncomputable def lhIterRestLow (x : LhRunSphLevelsInput)
    (hp pLvlOut i : ℕ) : Assn :=
  Assn.free pLvlOut 17 *
  Assn.free LvEND x.rem *
  Assn.list hp (lhRunSphLvDV x i) *
  Assn.free (hp + lhRunSphLvSD x i + x.capD) ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i - x.capD) *
  Assn.list (PT).pDVOffs
    ((List.range (i + 1)).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - (i + 1)) 0) *
  Assn.list (PT).pDEFlat (lhRunSphLvDE x i) *
  Assn.free ((PT).pDEFlat + lhRunSphLvSD x i + x.capD)
    ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i - x.capD) *
  Assn.list (PT).pDEOffs
    ((List.range (i + 1)).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - (i + 1)) 0) *
  Assn.list (PT).pGamFlat (lhRunSphLvGF x i) *
  Assn.free ((PT).pGamFlat + lhRunSphLvSG x i + x.capD)
    ((3 * x.n + 2) * x.capD - lhRunSphLvSG x i - x.capD) *
  Assn.list (PT).pGamOffs
    ((List.range (i + 1)).map (lhRunSphLvSG x) ++ List.replicate (3 * x.n + 2 + 1 - (i + 1)) 0) *
  Assn.list (PT).pInV (lhRunSphLvInVT x i) *
  Assn.free ((PT).pInV + (i + 1) * x.N) ((3 * x.n + 2 - (i + 1)) * x.N) *
  Assn.list (PT).pInE (lhRunSphLvInET x i) *
  Assn.free ((PT).pInE + (i + 1) * x.M) ((3 * x.n + 2 - (i + 1)) * x.M) *
  Assn.list (PT).pCoreE (lhRunSphLvCET x i) *
  Assn.free ((PT).pCoreE + (i + 1) * x.M) ((3 * x.n + 2 - (i + 1)) * x.M) *
  Assn.list (PT).pCoreVTop (lhRunSphLvCVT x i) * Assn.free (PT).pCoreETop x.M *
  Assn.free (PT).pGamTop x.capD * Assn.free (PT).pDTopV x.capD *
  Assn.block LvCVS (i * x.N) *
  Assn.free (LvCVS + (i + 1) * x.N) ((3 * x.n + 2 - (i + 1)) * x.N) *
  Assn.block LvAS (i * SCR) *
  Assn.free (LvAS + (i + 1) * SCR) ((3 * x.n + 2 - (i + 1)) * SCR)

/-- The 25 atoms untouched by `levelStepP` in the top-level case (`i = 3n + 1`). -/
private noncomputable def lhIterRestTop (x : LhRunSphLevelsInput)
    (hp pLvlOut : ℕ) : Assn :=
  let i := 3 * x.n + 1
  Assn.free pLvlOut 17 *
  Assn.free LvEND x.rem *
  Assn.list hp (lhRunSphLvDV x i) *
  Assn.free (hp + lhRunSphLvSD x i + x.capD) ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i - x.capD) *
  Assn.list (PT).pDVOffs
    ((List.range (i + 1)).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - (i + 1)) 0) *
  Assn.list (PT).pDEFlat (lhRunSphLvDE x i) *
  Assn.free ((PT).pDEFlat + lhRunSphLvSD x i + x.capD)
    ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i - x.capD) *
  Assn.list (PT).pDEOffs
    ((List.range (i + 1)).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - (i + 1)) 0) *
  Assn.list (PT).pGamFlat (lhRunSphLvGF x i) *
  Assn.free ((PT).pGamFlat + lhRunSphLvSG x i + x.capD)
    ((3 * x.n + 2) * x.capD - lhRunSphLvSG x i - x.capD) *
  Assn.list (PT).pGamOffs
    ((List.range (i + 1)).map (lhRunSphLvSG x) ++ List.replicate (3 * x.n + 2 + 1 - (i + 1)) 0) *
  Assn.list (PT).pInV (lhRunSphLvInVT x i) *
  Assn.free ((PT).pInV + (i + 1) * x.N) ((3 * x.n + 2 - (i + 1)) * x.N) *
  Assn.list (PT).pInE (lhRunSphLvInET x i) *
  Assn.free ((PT).pInE + (i + 1) * x.M) ((3 * x.n + 2 - (i + 1)) * x.M) *
  Assn.list (PT).pCoreE (lhRunSphLvCET x i) *
  Assn.free ((PT).pCoreE + (i + 1) * x.M) ((3 * x.n + 2 - (i + 1)) * x.M) *
  Assn.free (PT).pCoreETop x.M *
  Assn.free (PT).pGamTop x.capD * Assn.free (PT).pDTopV x.capD *
  Assn.block LvCVS (i * x.N) *
  Assn.free (LvCVS + i * x.N) x.N *
  Assn.free (LvCVS + (i + 1) * x.N) ((3 * x.n + 2 - (i + 1)) * x.N) *
  Assn.block LvAS (i * SCR) *
  Assn.free (LvAS + (i + 1) * SCR) ((3 * x.n + 2 - (i + 1)) * SCR)

/-- All 29 atoms other than `Assn.block LvSO 2` in `lhRunSphLvInv ... (i + 1) b'`. -/
private noncomputable def lhIterDoneNoSO (x : LhRunSphLevelsInput)
    (pLvlIn hp pLvlOut i : ℕ) : Assn :=
  Assn.list pLvlIn x.words * lhRunSphLevelsInAssn x * Assn.free pLvlOut 17 *
  Assn.free LvEND x.rem *
  Assn.list LvTX0 (lhRunTxOffsList x.rails0) *
  Assn.list LvTX1 (lhRunTxOffsList x.rails1) *
  (Assn.list hp (lhRunSphLvDV x (i + 1)) *
    Assn.free (hp + lhRunSphLvSD x (i + 1)) ((3 * x.n + 2) * x.capD - lhRunSphLvSD x (i + 1))) *
  Assn.list (PT).pDVOffs
    ((List.range (i + 1)).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - (i + 1)) 0) *
  (Assn.list (PT).pDEFlat (lhRunSphLvDE x (i + 1)) *
    Assn.free ((PT).pDEFlat + lhRunSphLvSD x (i + 1))
      ((3 * x.n + 2) * x.capD - lhRunSphLvSD x (i + 1))) *
  Assn.list (PT).pDEOffs
    ((List.range (i + 1)).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - (i + 1)) 0) *
  (Assn.list (PT).pGamFlat (lhRunSphLvGF x (i + 1)) *
    Assn.free ((PT).pGamFlat + lhRunSphLvSG x (i + 1))
      ((3 * x.n + 2) * x.capD - lhRunSphLvSG x (i + 1))) *
  Assn.list (PT).pGamOffs
    ((List.range (i + 1)).map (lhRunSphLvSG x) ++ List.replicate (3 * x.n + 2 + 1 - (i + 1)) 0) *
  Assn.list (PT).pInV (lhRunSphLvInVT x (i + 1)) *
  Assn.free ((PT).pInV + (i + 1) * x.N) ((3 * x.n + 2 - (i + 1)) * x.N) *
  Assn.list (PT).pInE (lhRunSphLvInET x (i + 1)) *
  Assn.free ((PT).pInE + (i + 1) * x.M) ((3 * x.n + 2 - (i + 1)) * x.M) *
  Assn.list (PT).pCoreE (lhRunSphLvCET x (i + 1)) *
  Assn.free ((PT).pCoreE + (i + 1) * x.M) ((3 * x.n + 2 - (i + 1)) * x.M) *
  Assn.list (PT).pCoreVTop (lhRunSphLvCVT x (i + 1)) * Assn.free (PT).pCoreETop x.M *
  Assn.free (PT).pGamTop x.capD * Assn.free (PT).pDTopV x.capD *
  Assn.block LvCVS ((i + 1) * x.N) *
  Assn.free (LvCVS + (i + 1) * x.N) ((3 * x.n + 2 - (i + 1)) * x.N) *
  Assn.block LvAS ((i + 1) * SCR) *
  Assn.free (LvAS + (i + 1) * SCR) ((3 * x.n + 2 - (i + 1)) * SCR)

private lemma lhIter_pack_start (x : LhRunSphLevelsInput) (pLvlIn hp pLvlOut i : ℕ) :
    Assn.list pLvlIn x.words * lhRunSphLevelsInAssn x * Assn.free pLvlOut 17 *
    Assn.free LvEND x.rem *
    Assn.list LvTX0 (lhRunTxOffsList x.rails0) *
    Assn.list LvTX1 (lhRunTxOffsList x.rails1) *
    Assn.list hp (lhRunSphLvDV x i) *
    Assn.free (hp + lhRunSphLvSD x i) ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i) *
    Assn.list (PT).pDVOffs
      ((List.range i).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0) *
    Assn.list (PT).pDEFlat (lhRunSphLvDE x i) *
    Assn.free ((PT).pDEFlat + lhRunSphLvSD x i) ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i) *
    Assn.list (PT).pDEOffs
      ((List.range i).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0) *
    Assn.list (PT).pGamFlat (lhRunSphLvGF x i) *
    Assn.free ((PT).pGamFlat + lhRunSphLvSG x i) ((3 * x.n + 2) * x.capD - lhRunSphLvSG x i) *
    Assn.list (PT).pGamOffs
      ((List.range i).map (lhRunSphLvSG x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0) *
    Assn.list (PT).pInV (lhRunSphLvInVT x i) *
    Assn.free ((PT).pInV + i * x.N) ((3 * x.n + 2 - i) * x.N) *
    Assn.list (PT).pInE (lhRunSphLvInET x i) *
    Assn.free ((PT).pInE + i * x.M) ((3 * x.n + 2 - i) * x.M) *
    Assn.list (PT).pCoreE (lhRunSphLvCET x i) *
    Assn.free ((PT).pCoreE + i * x.M) ((3 * x.n + 2 - i) * x.M) *
    Assn.list (PT).pCoreVTop (lhRunSphLvCVT x i) * Assn.free (PT).pCoreETop x.M *
    Assn.free (PT).pGamTop x.capD * Assn.free (PT).pDTopV x.capD *
    Assn.block LvCVS (i * x.N) *
    Assn.free (LvCVS + i * x.N) ((3 * x.n + 2 - i) * x.N) *
    Assn.block LvSO 2 *
    Assn.block LvAS (i * SCR) *
    Assn.free (LvAS + i * SCR) ((3 * x.n + 2 - i) * SCR) =
    Assn.list (PT).pDVOffs
      ((List.range i).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0) *
    Assn.list (PT).pDEOffs
      ((List.range i).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0) *
    Assn.list (PT).pGamOffs
      ((List.range i).map (lhRunSphLvSG x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0) *
    lhIterBodyBox x pLvlIn hp pLvlOut i := by
  unfold lhIterBodyBox; ac_rfl

private lemma lhIter_split_step_low (x : LhRunSphLevelsInput) (pLvlIn hp pLvlOut i : ℕ)
    (hi : i < 3 * x.n + 2)
    (hSDr : lhRunSphLvSD x i + x.capD ≤ (3 * x.n + 2) * x.capD)
    (hSGr : lhRunSphLvSG x i + x.capD ≤ (3 * x.n + 2) * x.capD) :
    Assn.list (PT).pDVOffs
      (((List.range i).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0).set i
        (lhRunSphLvSD x i)) *
    Assn.list (PT).pDEOffs
      (((List.range i).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0).set i
        (lhRunSphLvSD x i)) *
    Assn.list (PT).pGamOffs
      (((List.range i).map (lhRunSphLvSG x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0).set i
        (lhRunSphLvSG x i)) *
    lhIterBodyBox x pLvlIn hp pLvlOut i =
    Assn.list pLvlIn x.words * lhRunSphLevelsInAssn x *
    Assn.list LvTX0 (lhRunTxOffsList x.rails0) *
    Assn.list LvTX1 (lhRunTxOffsList x.rails1) *
    Assn.free (hp + lhRunSphLvSD x i) x.capD *
    Assn.free ((PT).pDEFlat + lhRunSphLvSD x i) x.capD *
    Assn.free ((PT).pGamFlat + lhRunSphLvSG x i) x.capD *
    Assn.free ((PT).pInV + i * x.N) x.N *
    Assn.free ((PT).pInE + i * x.M) x.M *
    Assn.free (LvCVS + i * x.N) x.N *
    Assn.free ((PT).pCoreE + i * x.M) x.M *
    Assn.free (LvAS + i * SCR) SCR *
    Assn.block LvSO 2 *
    lhIterRestLow x hp pLvlOut i := by
  have hi1 : i < 3 * x.n + 2 + 1 := by wr_omega
  unfold lhIterBodyBox lhIterRestLow
  rw [lhRunSphLv_set_prefix (lhRunSphLvSD x) hi1,
    lhRunSphLv_set_prefix (lhRunSphLvSG x) hi1,
    lhRunSphLv_free_cut (hp + lhRunSphLvSD x i) x.capD _ (by wr_omega),
    lhRunSphLv_free_cut ((PT).pDEFlat + lhRunSphLvSD x i) x.capD _ (by wr_omega),
    lhRunSphLv_free_cut ((PT).pGamFlat + lhRunSphLvSG x i) x.capD _ (by wr_omega),
    lhRunSphLv_slot_take (PT).pInV x.N (3 * x.n + 2) i hi,
    lhRunSphLv_slot_take (PT).pInE x.M (3 * x.n + 2) i hi,
    lhRunSphLv_slot_take (PT).pCoreE x.M (3 * x.n + 2) i hi,
    lhRunSphLv_slot_take LvCVS x.N (3 * x.n + 2) i hi,
    lhRunSphLv_slot_take LvAS SCR (3 * x.n + 2) i hi]
  ac_rfl

private lemma lhIter_split_step_top (x : LhRunSphLevelsInput) (pLvlIn hp pLvlOut : ℕ)
    (hSDr : lhRunSphLvSD x (3 * x.n + 1) + x.capD ≤ (3 * x.n + 2) * x.capD)
    (hSGr : lhRunSphLvSG x (3 * x.n + 1) + x.capD ≤ (3 * x.n + 2) * x.capD) :
    let i := 3 * x.n + 1
    Assn.list (PT).pDVOffs
      (((List.range i).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0).set i
        (lhRunSphLvSD x i)) *
    Assn.list (PT).pDEOffs
      (((List.range i).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0).set i
        (lhRunSphLvSD x i)) *
    Assn.list (PT).pGamOffs
      (((List.range i).map (lhRunSphLvSG x) ++ List.replicate (3 * x.n + 2 + 1 - i) 0).set i
        (lhRunSphLvSG x i)) *
    lhIterBodyBox x pLvlIn hp pLvlOut i =
    Assn.list pLvlIn x.words * lhRunSphLevelsInAssn x *
    Assn.list LvTX0 (lhRunTxOffsList x.rails0) *
    Assn.list LvTX1 (lhRunTxOffsList x.rails1) *
    Assn.free (hp + lhRunSphLvSD x i) x.capD *
    Assn.free ((PT).pDEFlat + lhRunSphLvSD x i) x.capD *
    Assn.free ((PT).pGamFlat + lhRunSphLvSG x i) x.capD *
    Assn.free ((PT).pInV + i * x.N) x.N *
    Assn.free ((PT).pInE + i * x.M) x.M *
    Assn.free (PT).pCoreVTop x.N *
    Assn.free ((PT).pCoreE + i * x.M) x.M *
    Assn.free (LvAS + i * SCR) SCR *
    Assn.block LvSO 2 *
    lhIterRestTop x hp pLvlOut := by
  dsimp only
  have hi : 3 * x.n + 1 < 3 * x.n + 2 := by wr_omega
  have hi1 : 3 * x.n + 1 < 3 * x.n + 2 + 1 := by wr_omega
  unfold lhIterBodyBox lhIterRestTop; dsimp only
  rw [lhRunSphLv_set_prefix (lhRunSphLvSD x) hi1,
    lhRunSphLv_set_prefix (lhRunSphLvSG x) hi1,
    lhRunSphLv_free_cut (hp + lhRunSphLvSD x (3 * x.n + 1)) x.capD _ (by wr_omega),
    lhRunSphLv_free_cut ((PT).pDEFlat + lhRunSphLvSD x (3 * x.n + 1)) x.capD _ (by wr_omega),
    lhRunSphLv_free_cut ((PT).pGamFlat + lhRunSphLvSG x (3 * x.n + 1)) x.capD _ (by wr_omega),
    lhRunSphLv_slot_take (PT).pInV x.N (3 * x.n + 2) (3 * x.n + 1) hi,
    lhRunSphLv_slot_take (PT).pInE x.M (3 * x.n + 2) (3 * x.n + 1) hi,
    lhRunSphLv_slot_take (PT).pCoreE x.M (3 * x.n + 2) (3 * x.n + 1) hi,
    lhRunSphLv_slot_take LvCVS x.N (3 * x.n + 2) (3 * x.n + 1) hi,
    lhRunSphLv_slot_take LvAS SCR (3 * x.n + 2) (3 * x.n + 1) hi,
    lhRunSphLv_CVT_free x (PT).pCoreVTop (3 * x.n + 1) hi]
  ac_rfl

private lemma lhIter_merge_low (x : LhRunSphLevelsInput) (pLvlIn hp pLvlOut i : ℕ)
    (hlow : i + 1 < 3 * x.n + 2)
    (hEVi : ∀ j < i + 1,
      (lhRunSphLevelsDAt x j).edges.length = (lhRunSphLevelsDAt x j).verts.length)
    (hDi : (lhRunSphLevelsDAt x i).verts.length ≤ x.capD)
    (hGi : (lhRunSphLvGam x i).length ≤ x.capD)
    (hSDr : lhRunSphLvSD x i + x.capD ≤ (3 * x.n + 2) * x.capD)
    (hSGr : lhRunSphLvSG x i + x.capD ≤ (3 * x.n + 2) * x.capD) :
    Assn.list pLvlIn x.words * lhRunSphLevelsInAssn x *
    Assn.list LvTX0 (lhRunTxOffsList x.rails0) *
    Assn.list LvTX1 (lhRunTxOffsList x.rails1) *
    Assn.list (hp + lhRunSphLvSD x i) (lhRunSphLevelsDAt x i).verts *
    Assn.free (hp + lhRunSphLvSD x i + (lhRunSphLevelsDAt x i).verts.length)
      (x.capD - (lhRunSphLevelsDAt x i).verts.length) *
    Assn.list ((PT).pDEFlat + lhRunSphLvSD x i) (lhRunSphLevelsDAt x i).edges *
    Assn.free ((PT).pDEFlat + lhRunSphLvSD x i + (lhRunSphLevelsDAt x i).edges.length)
      (x.capD - (lhRunSphLevelsDAt x i).edges.length) *
    Assn.list ((PT).pGamFlat + lhRunSphLvSG x i) (lhRunSphLvGam x i) *
    Assn.free ((PT).pGamFlat + lhRunSphLvSG x i + (lhRunSphLvGam x i).length)
      (x.capD - (lhRunSphLvGam x i).length) *
    Assn.list ((PT).pInV + i * x.N) (lhRunSphLevelsMasksAt x i).1 *
    Assn.list ((PT).pInE + i * x.M) (lhRunSphLevelsMasksAt x i).2.1 *
    Assn.list (LvCVS + i * x.N) (lhRunSphLevelsMasksAt x i).2.2.1 *
    Assn.list ((PT).pCoreE + i * x.M) (lhRunSphLevelsMasksAt x i).2.2.2 *
    Assn.block (LvAS + i * SCR) SCR *
    lhIterRestLow x hp pLvlOut i ≤
    lhIterDoneNoSO x pLvlIn hp pLvlOut i := by
  have hCV : Assn.list (LvCVS + i * x.N) (lhRunSphLevelsMasksAt x i).2.2.1 ≤
      Assn.block (LvCVS + i * x.N) x.N := lhRunSphLv_CV_block x (LvCVS + i * x.N) i
  calc _ ≤
      Assn.list pLvlIn x.words * lhRunSphLevelsInAssn x *
      Assn.list LvTX0 (lhRunTxOffsList x.rails0) *
      Assn.list LvTX1 (lhRunTxOffsList x.rails1) *
      Assn.list (hp + lhRunSphLvSD x i) (lhRunSphLevelsDAt x i).verts *
      Assn.free (hp + lhRunSphLvSD x i + (lhRunSphLevelsDAt x i).verts.length)
        (x.capD - (lhRunSphLevelsDAt x i).verts.length) *
      Assn.list ((PT).pDEFlat + lhRunSphLvSD x i) (lhRunSphLevelsDAt x i).edges *
      Assn.free ((PT).pDEFlat + lhRunSphLvSD x i + (lhRunSphLevelsDAt x i).edges.length)
        (x.capD - (lhRunSphLevelsDAt x i).edges.length) *
      Assn.list ((PT).pGamFlat + lhRunSphLvSG x i) (lhRunSphLvGam x i) *
      Assn.free ((PT).pGamFlat + lhRunSphLvSG x i + (lhRunSphLvGam x i).length)
        (x.capD - (lhRunSphLvGam x i).length) *
      Assn.list ((PT).pInV + i * x.N) (lhRunSphLevelsMasksAt x i).1 *
      Assn.list ((PT).pInE + i * x.M) (lhRunSphLevelsMasksAt x i).2.1 *
      Assn.block (LvCVS + i * x.N) x.N *
      Assn.list ((PT).pCoreE + i * x.M) (lhRunSphLevelsMasksAt x i).2.2.2 *
      Assn.block (LvAS + i * SCR) SCR *
      lhIterRestLow x hp pLvlOut i := by
        gcongr
    _ = lhIterDoneNoSO x pLvlIn hp pLvlOut i := by
        unfold lhIterRestLow lhIterDoneNoSO
        rw [← lhRunSphLv_DV_put x hp i hDi hSDr,
          ← lhRunSphLv_DE_put x (PT).pDEFlat i hEVi hDi hSDr,
          ← lhRunSphLv_GF_put x (PT).pGamFlat i hGi hSGr,
          ← lhRunSphLv_InV_put x (PT).pInV i,
          ← lhRunSphLv_InE_put x (PT).pInE i,
          ← lhRunSphLv_CE_put x (PT).pCoreE i,
          ← lhRunSphLv_slot_block LvCVS x.N i,
          ← lhRunSphLv_slot_block LvAS SCR i,
          ← lhRunSphLv_CVT_low x (PT).pCoreVTop i hlow]
        ac_rfl

private noncomputable def lhIterRestTopBlk (x : LhRunSphLevelsInput) (hp pLvlOut : ℕ) : Assn :=
  let i := 3 * x.n + 1
  Assn.free pLvlOut 17 *
  Assn.free LvEND x.rem *
  Assn.list hp (lhRunSphLvDV x i) *
  Assn.free (hp + lhRunSphLvSD x i + x.capD) ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i - x.capD) *
  Assn.list (PT).pDVOffs
    ((List.range (i + 1)).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - (i + 1)) 0) *
  Assn.list (PT).pDEFlat (lhRunSphLvDE x i) *
  Assn.free ((PT).pDEFlat + lhRunSphLvSD x i + x.capD)
    ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i - x.capD) *
  Assn.list (PT).pDEOffs
    ((List.range (i + 1)).map (lhRunSphLvSD x) ++ List.replicate (3 * x.n + 2 + 1 - (i + 1)) 0) *
  Assn.list (PT).pGamFlat (lhRunSphLvGF x i) *
  Assn.free ((PT).pGamFlat + lhRunSphLvSG x i + x.capD)
    ((3 * x.n + 2) * x.capD - lhRunSphLvSG x i - x.capD) *
  Assn.list (PT).pGamOffs
    ((List.range (i + 1)).map (lhRunSphLvSG x) ++ List.replicate (3 * x.n + 2 + 1 - (i + 1)) 0) *
  Assn.list (PT).pInV (lhRunSphLvInVT x i) *
  Assn.free ((PT).pInV + (i + 1) * x.N) ((3 * x.n + 2 - (i + 1)) * x.N) *
  Assn.list (PT).pInE (lhRunSphLvInET x i) *
  Assn.free ((PT).pInE + (i + 1) * x.M) ((3 * x.n + 2 - (i + 1)) * x.M) *
  Assn.list (PT).pCoreE (lhRunSphLvCET x i) *
  Assn.free ((PT).pCoreE + (i + 1) * x.M) ((3 * x.n + 2 - (i + 1)) * x.M) *
  Assn.free (PT).pCoreETop x.M *
  Assn.free (PT).pGamTop x.capD * Assn.free (PT).pDTopV x.capD *
  Assn.block LvCVS (i * x.N) *
  Assn.block (LvCVS + i * x.N) x.N *
  Assn.free (LvCVS + (i + 1) * x.N) ((3 * x.n + 2 - (i + 1)) * x.N) *
  Assn.block LvAS (i * SCR) *
  Assn.free (LvAS + (i + 1) * SCR) ((3 * x.n + 2 - (i + 1)) * SCR)

private lemma lhIterRestTop_le (x : LhRunSphLevelsInput) (hp pLvlOut : ℕ) :
    lhIterRestTop x hp pLvlOut ≤ lhIterRestTopBlk x hp pLvlOut := by
  unfold lhIterRestTop lhIterRestTopBlk; dsimp only
  have hFB := Assn.free_le_block (LvCVS + (3 * x.n + 1) * x.N) x.N
  gcongr

private lemma lhIter_merge_top (x : LhRunSphLevelsInput) (pLvlIn hp pLvlOut : ℕ)
    (hEVi : ∀ j < 3 * x.n + 1 + 1,
      (lhRunSphLevelsDAt x j).edges.length = (lhRunSphLevelsDAt x j).verts.length)
    (hDi : (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length ≤ x.capD)
    (hGi : (lhRunSphLvGam x (3 * x.n + 1)).length ≤ x.capD)
    (hSDr : lhRunSphLvSD x (3 * x.n + 1) + x.capD ≤ (3 * x.n + 2) * x.capD)
    (hSGr : lhRunSphLvSG x (3 * x.n + 1) + x.capD ≤ (3 * x.n + 2) * x.capD) :
    let i := 3 * x.n + 1
    Assn.list pLvlIn x.words * lhRunSphLevelsInAssn x *
    Assn.list LvTX0 (lhRunTxOffsList x.rails0) *
    Assn.list LvTX1 (lhRunTxOffsList x.rails1) *
    Assn.list (hp + lhRunSphLvSD x i) (lhRunSphLevelsDAt x i).verts *
    Assn.free (hp + lhRunSphLvSD x i + (lhRunSphLevelsDAt x i).verts.length)
      (x.capD - (lhRunSphLevelsDAt x i).verts.length) *
    Assn.list ((PT).pDEFlat + lhRunSphLvSD x i) (lhRunSphLevelsDAt x i).edges *
    Assn.free ((PT).pDEFlat + lhRunSphLvSD x i + (lhRunSphLevelsDAt x i).edges.length)
      (x.capD - (lhRunSphLevelsDAt x i).edges.length) *
    Assn.list ((PT).pGamFlat + lhRunSphLvSG x i) (lhRunSphLvGam x i) *
    Assn.free ((PT).pGamFlat + lhRunSphLvSG x i + (lhRunSphLvGam x i).length)
      (x.capD - (lhRunSphLvGam x i).length) *
    Assn.list ((PT).pInV + i * x.N) (lhRunSphLevelsMasksAt x i).1 *
    Assn.list ((PT).pInE + i * x.M) (lhRunSphLevelsMasksAt x i).2.1 *
    Assn.list (PT).pCoreVTop (lhRunSphLevelsMasksAt x i).2.2.1 *
    Assn.list ((PT).pCoreE + i * x.M) (lhRunSphLevelsMasksAt x i).2.2.2 *
    Assn.block (LvAS + i * SCR) SCR *
    lhIterRestTop x hp pLvlOut ≤
    lhIterDoneNoSO x pLvlIn hp pLvlOut i := by
  dsimp only
  have hRest := lhIterRestTop_le x hp pLvlOut
  calc _ ≤
      Assn.list pLvlIn x.words * lhRunSphLevelsInAssn x *
      Assn.list LvTX0 (lhRunTxOffsList x.rails0) *
      Assn.list LvTX1 (lhRunTxOffsList x.rails1) *
      Assn.list (hp + lhRunSphLvSD x (3 * x.n + 1)) (lhRunSphLevelsDAt x (3 * x.n + 1)).verts *
      Assn.free (hp + lhRunSphLvSD x (3 * x.n + 1) +
        (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length)
        (x.capD - (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length) *
      Assn.list ((PT).pDEFlat + lhRunSphLvSD x (3 * x.n + 1))
        (lhRunSphLevelsDAt x (3 * x.n + 1)).edges *
      Assn.free ((PT).pDEFlat + lhRunSphLvSD x (3 * x.n + 1) +
        (lhRunSphLevelsDAt x (3 * x.n + 1)).edges.length)
        (x.capD - (lhRunSphLevelsDAt x (3 * x.n + 1)).edges.length) *
      Assn.list ((PT).pGamFlat + lhRunSphLvSG x (3 * x.n + 1)) (lhRunSphLvGam x (3 * x.n + 1)) *
      Assn.free ((PT).pGamFlat + lhRunSphLvSG x (3 * x.n + 1) +
        (lhRunSphLvGam x (3 * x.n + 1)).length)
        (x.capD - (lhRunSphLvGam x (3 * x.n + 1)).length) *
      Assn.list ((PT).pInV + (3 * x.n + 1) * x.N) (lhRunSphLevelsMasksAt x (3 * x.n + 1)).1 *
      Assn.list ((PT).pInE + (3 * x.n + 1) * x.M) (lhRunSphLevelsMasksAt x (3 * x.n + 1)).2.1 *
      Assn.list (PT).pCoreVTop (lhRunSphLevelsMasksAt x (3 * x.n + 1)).2.2.1 *
      Assn.list ((PT).pCoreE + (3 * x.n + 1) * x.M) (lhRunSphLevelsMasksAt x (3 * x.n + 1)).2.2.2 *
      Assn.block (LvAS + (3 * x.n + 1) * SCR) SCR *
      lhIterRestTopBlk x hp pLvlOut := by
        gcongr
    _ = lhIterDoneNoSO x pLvlIn hp pLvlOut (3 * x.n + 1) := by
        unfold lhIterRestTopBlk lhIterDoneNoSO; dsimp only
        rw [← lhRunSphLv_DV_put x hp (3 * x.n + 1) hDi hSDr,
          ← lhRunSphLv_DE_put x (PT).pDEFlat (3 * x.n + 1) hEVi hDi hSDr,
          ← lhRunSphLv_GF_put x (PT).pGamFlat (3 * x.n + 1) hGi hSGr,
          ← lhRunSphLv_InV_put x (PT).pInV (3 * x.n + 1),
          ← lhRunSphLv_InE_put x (PT).pInE (3 * x.n + 1),
          ← lhRunSphLv_CE_put x (PT).pCoreE (3 * x.n + 1),
          ← lhRunSphLv_CVT_top x (PT).pCoreVTop,
          ← lhRunSphLv_slot_block LvCVS x.N (3 * x.n + 1),
          ← lhRunSphLv_slot_block LvAS SCR (3 * x.n + 1)]
        ac_rfl

private lemma lhIter_unpack_done (x : LhRunSphLevelsInput) (pLvlIn hp pLvlOut i : ℕ)
    (b' : ℕ × ℕ × ℕ) :
    lhIterDoneNoSO x pLvlIn hp pLvlOut i * Assn.block LvSO 2 =
    ((lhRunSphLvInv x pLvlIn hp pLvlOut (i + 1) b').setReg 44 i).own.prod := by
  unfold lhIterDoneNoSO lhRunSphLvInv SInv.setReg
  simp only [List.prod_cons, List.prod_nil, mul_one]
  ac_rfl

/-! ## 3. Case Proofs (`lhRunSphLv_iter_low`, `lhRunSphLv_iter_top`) and Main Theorem -/

attribute [local irreducible] lhIterBodyBox lhIterRestLow lhIterRestTop lhIterRestTopBlk
  lhIterDoneNoSO

/-- Low-level case (`i + 1 < 3n + 2`) of `LhRunSphLevelsIterMeets`. -/
private theorem lhRunSphLv_iter_low {w : ℕ} {p : Program} {levelStepP : ℕ}
    (hStep : Meets w p levelStepP ((lhRunSphLevelStepSpec w).withCost fun y _ =>
      lhRunSphLevelStepCost y.1 y.2))
    (x : LhRunSphLevelsInput) (pLvlIn hp pLvlOut : ℕ)
    (hVal : LhRunSphLevelsValid w x pLvlIn hp pLvlOut)
    (Q : Outcome → Regs → Assn) (i : ℕ) (b : ℕ × ℕ × ℕ)
    (hlow : i + 1 < 3 * x.n + 2)
    (hfact : (lhRunSphLvInv x pLvlIn hp pLvlOut i b).fact) :
    SE w p lhRunSphereLevels.vars (lhRunSphLvInv x pLvlIn hp pLvlOut i b).regs
      (lhRunSphLvInv x pLvlIn hp pLvlOut i b).credits
      (lhRunSphLvInv x pLvlIn hp pLvlOut i b).own (lhRunSphLvBody levelStepP)
      (outcomePost (fun ρ => ⨆ b', ((lhRunSphLvInv x pLvlIn hp pLvlOut (i + 1) b').setReg
        44 i).assn ρ) fun u => Q (.returned u)) := by
  have hi : i < 3 * x.n + 2 := by wr_omega
  have hiLe : i ≤ 3 * x.n + 2 := by wr_omega
  have hi1 : i < 3 * x.n + 2 + 1 := by wr_omega
  have hne : ¬ i = 3 * x.n + 2 := by wr_omega
  have hne1 : ¬ i + 1 = 3 * x.n + 2 := by wr_omega
  have hne2 : ¬ i = 3 * x.n + 1 := by wr_omega
  rcases hfact with ⟨-, hinvG⟩
  have hDcap : ∀ j < 3 * x.n + 2, (lhRunSphLevelsDAt x j).verts.length ≤ x.capD := fun j hj => by
    have h := (hVal.hStep j hj).hTr.hCapGam
    rwa [lhRunSphLv_trIn_D, lhRunSphLv_trIn_capGam] at h
  have hEV : ∀ j < 3 * x.n + 2,
      (lhRunSphLevelsDAt x j).edges.length = (lhRunSphLevelsDAt x j).verts.length := fun j hj => by
    have h := (hVal.hStep j hj).hTr.hEL
    rwa [lhRunSphLv_trIn_D] at h
  have hDi : (lhRunSphLevelsDAt x i).verts.length ≤ x.capD := hDcap i hi
  have hSDr := lhRunSphLv_SD_room x hi fun j hj => hDcap j (by wr_omega)
  have hSGr := lhRunSphLv_SG_room x hi hinvG
  have hSDs := lhRunSphLv_SD_succ x i
  have hSGs := lhRunSphLv_SG_succ x i
  have hSum := lhRunSphLv_sum_succ (lhRunSphLevelStepCost x) i
  have hEVi : ∀ j < i + 1,
      (lhRunSphLevelsDAt x j).edges.length = (lhRunSphLevelsDAt x j).verts.length :=
    fun j hj => hEV j (by wr_omega)
  have hVi := hVal.hStep i hi
  dsimp only at hVi
  rw [lhRunSphLv_offD_eq x hiLe, lhRunSphLv_offG_eq x hiLe, lhRunSphLv_ptDVFlat,
    ite_eq_right hne2] at hVi
  obtain ⟨hw11, hwNLv, hwCapFlat, hwDVO, hwDEO, hwGO, hwDV, hwDE, hwGF,
    hwiN, hwInV, hwiM, hwInE, hwCE, hwCVS, hwSO, hwiS, hwAS, hwSD_add⟩ :=
    lhRunSphLv_iter_bounds x hp i hi hVal.hhpFit hSDr hSGr hDi
  have hLenDVO := lhRunSphLv_offs_len (lhRunSphLvSD x) (3 * x.n + 2) i hi1
  have hLenGO := lhRunSphLv_offs_len (lhRunSphLvSG x) (3 * x.n + 2) i hi1
  dsimp only [lhRunSphLvInv, lhRunSphLvBody]
  simp only [hne, ↓reduceIte]
  -- 1. Box 27 atoms; write the three offsets `pDVOffs[i]`, `pDEOffs[i]`, `pGamOffs[i]`.
  sep_apply lhIter_pack_start x pLvlIn hp pLvlOut i
  sep_step
  sep_step
  sep_step
  -- 2. Split into the 13 `levelStepP` atoms + 1 opaque rest box; step `pCVSlot` and `if`.
  sep_apply lhIter_split_step_low x pLvlIn hp pLvlOut i hi hSDr hSGr
  sep_step
  sep_step
  sep_step
  -- 3. Call `levelStepP`.
  sep_step from (x, i)
  simp only [lhRunSphLv_gam_eq] at *
  have hGi : (lhRunSphLvGam x i).length ≤ x.capD := by assumption
  have hwSG_add : lhRunSphLvSG x i + (lhRunSphLvGam x i).length < 2 ^ w := by wr_omega
  have hGc' : ∀ j < i + 1, (lhRunSphLvGam x j).length ≤ x.capD := fun j hj => by
    rcases Nat.lt_or_ge j i with h | h
    · exact hinvG j h
    · obtain rfl : j = i := by wr_omega
      exact hGi
  -- 4. Merge all 15 updated atoms + rest box into `lhIterDoneNoSO`.
  sep_apply lhIter_merge_low x pLvlIn hp pLvlOut i hlow hEVi hDi hGi hSDr hSGr
  -- 5. Read `lenD`, `lenG`, skip the second `if`, advance `offD`, `offG`.
  sep_step; simp only [List.getElem_cons_zero] at hlenD; subst lenD
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenG; subst lenG
  sep_step
  sep_step
  sep_apply lhRunSphLv_two_block LvSO (lhRunSphLevelsDAt x i).verts.length (lhRunSphLvGam x i).length
  let b' : ℕ × ℕ × ℕ :=
    (LvCVS + i * x.N, (lhRunSphLevelsDAt x i).verts.length, (lhRunSphLvGam x i).length)
  sep_apply lhIter_unpack_done x pLvlIn hp pLvlOut i b'
  sep_step
  sep_step

/-- Top-level case (`i = 3n + 1`) of `LhRunSphLevelsIterMeets`. -/
private theorem lhRunSphLv_iter_top {w : ℕ} {p : Program} {levelStepP : ℕ}
    (hStep : Meets w p levelStepP ((lhRunSphLevelStepSpec w).withCost fun y _ =>
      lhRunSphLevelStepCost y.1 y.2))
    (x : LhRunSphLevelsInput) (pLvlIn hp pLvlOut : ℕ)
    (hVal : LhRunSphLevelsValid w x pLvlIn hp pLvlOut)
    (Q : Outcome → Regs → Assn) (b : ℕ × ℕ × ℕ)
    (hfact : (lhRunSphLvInv x pLvlIn hp pLvlOut (3 * x.n + 1) b).fact) :
    SE w p lhRunSphereLevels.vars (lhRunSphLvInv x pLvlIn hp pLvlOut (3 * x.n + 1) b).regs
      (lhRunSphLvInv x pLvlIn hp pLvlOut (3 * x.n + 1) b).credits
      (lhRunSphLvInv x pLvlIn hp pLvlOut (3 * x.n + 1) b).own (lhRunSphLvBody levelStepP)
      (outcomePost (fun ρ => ⨆ b', ((lhRunSphLvInv x pLvlIn hp pLvlOut (3 * x.n + 1 + 1) b').setReg
        44 (3 * x.n + 1)).assn ρ) fun u => Q (.returned u)) := by
  have hi : 3 * x.n + 1 < 3 * x.n + 2 := by wr_omega
  have hiLe : 3 * x.n + 1 ≤ 3 * x.n + 2 := by wr_omega
  have hi1 : 3 * x.n + 1 < 3 * x.n + 2 + 1 := by wr_omega
  have hne : ¬ 3 * x.n + 1 = 3 * x.n + 2 := by wr_omega
  have heqTop : 3 * x.n + 1 + 1 = 3 * x.n + 2 := by wr_omega
  rcases hfact with ⟨-, hinvG⟩
  have hDcap : ∀ j < 3 * x.n + 2, (lhRunSphLevelsDAt x j).verts.length ≤ x.capD := fun j hj => by
    have h := (hVal.hStep j hj).hTr.hCapGam
    rwa [lhRunSphLv_trIn_D, lhRunSphLv_trIn_capGam] at h
  have hEV : ∀ j < 3 * x.n + 2,
      (lhRunSphLevelsDAt x j).edges.length = (lhRunSphLevelsDAt x j).verts.length := fun j hj => by
    have h := (hVal.hStep j hj).hTr.hEL
    rwa [lhRunSphLv_trIn_D] at h
  have hDi : (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length ≤ x.capD := hDcap _ hi
  have hSDr := lhRunSphLv_SD_room x hi fun j hj => hDcap j (by wr_omega)
  have hSGr := lhRunSphLv_SG_room x hi hinvG
  have hSDs := lhRunSphLv_SD_succ x (3 * x.n + 1)
  have hSGs := lhRunSphLv_SG_succ x (3 * x.n + 1)
  have hSum := lhRunSphLv_sum_succ (lhRunSphLevelStepCost x) (3 * x.n + 1)
  have hEVi : ∀ j < 3 * x.n + 1 + 1,
      (lhRunSphLevelsDAt x j).edges.length = (lhRunSphLevelsDAt x j).verts.length :=
    fun j hj => hEV j (by wr_omega)
  have hVi := hVal.hStep (3 * x.n + 1) hi
  dsimp only at hVi
  rw [lhRunSphLv_offD_eq x hiLe, lhRunSphLv_offG_eq x hiLe, lhRunSphLv_ptDVFlat,
    ite_eq_left rfl] at hVi
  obtain ⟨hw11, hwNLv, hwCapFlat, hwDVO, hwDEO, hwGO, hwDV, hwDE, hwGF,
    hwiN, hwInV, hwiM, hwInE, hwCE, hwCVS, hwSO, hwiS, hwAS, hwSD_add⟩ :=
    lhRunSphLv_iter_bounds x hp (3 * x.n + 1) hi hVal.hhpFit hSDr hSGr hDi
  have hLenDVO := lhRunSphLv_offs_len (lhRunSphLvSD x) (3 * x.n + 2) (3 * x.n + 1) hi1
  have hLenGO := lhRunSphLv_offs_len (lhRunSphLvSG x) (3 * x.n + 2) (3 * x.n + 1) hi1
  dsimp only [lhRunSphLvInv, lhRunSphLvBody]
  simp only [hne, ↓reduceIte]
  -- 1. Box 27 atoms; write the three offsets.
  sep_apply lhIter_pack_start x pLvlIn hp pLvlOut (3 * x.n + 1)
  sep_step
  sep_step
  sep_step
  -- 2. Split into the 13 `levelStepP` atoms + 1 opaque rest box; step `pCVSlot` and true `if`.
  sep_apply lhIter_split_step_top x pLvlIn hp pLvlOut hSDr hSGr
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  -- 3. Call `levelStepP`.
  sep_step from (x, 3 * x.n + 1)
  simp only [lhRunSphLv_gam_eq] at *
  have hGi : (lhRunSphLvGam x (3 * x.n + 1)).length ≤ x.capD := by assumption
  have hwSG_add : lhRunSphLvSG x (3 * x.n + 1) + (lhRunSphLvGam x (3 * x.n + 1)).length < 2 ^ w := by
    wr_omega
  have hGc' : ∀ j < 3 * x.n + 1 + 1, (lhRunSphLvGam x j).length ≤ x.capD := fun j hj => by
    rcases Nat.lt_or_ge j (3 * x.n + 1) with h | h
    · exact hinvG j h
    · obtain rfl : j = 3 * x.n + 1 := by wr_omega
      exact hGi
  -- 4. Merge all 15 updated atoms + rest box into `lhIterDoneNoSO`.
  sep_apply lhIter_merge_top x pLvlIn hp pLvlOut hEVi hDi hGi hSDr hSGr
  -- 5. Read `lenD`, `lenG`, take true branch of second `if`, advance `offD`, `offG`.
  sep_step; simp only [List.getElem_cons_zero] at hlenD; subst lenD
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenG; subst lenG
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply lhRunSphLv_two_block LvSO (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length
    (lhRunSphLvGam x (3 * x.n + 1)).length
  let b' : ℕ × ℕ × ℕ :=
    ((PT).pCoreVTop, (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length,
      (lhRunSphLvGam x (3 * x.n + 1)).length)
  sep_apply lhIter_unpack_done x pLvlIn hp pLvlOut (3 * x.n + 1) b'
  sep_step
  sep_step

/-- **One turn of the handle level loop (`lhRunSphLevelsIterMeets_holds`).**
Discharges `LhRunSphLevelsIterMeets w p levelStepP` (`BandAlgoLetterHandleRunSphereLevelsIter.lean`),
the loop-body premise `hbody` of `SE.for_seq_any_words` for `lhRunSphereLevels_meets`. -/
public theorem lhRunSphLevelsIterMeets_holds {w : ℕ} {p : Program} {levelStepP : ℕ} :
    LhRunSphLevelsIterMeets w p levelStepP := by
  intro hStep x pLvlIn hp pLvlOut hVal Q i b hi hfact
  rcases Nat.lt_or_ge (i + 1) (3 * x.n + 2) with hlow | htop
  · exact lhRunSphLv_iter_low hStep x pLvlIn hp pLvlOut hVal Q i b hlow hfact
  · obtain rfl : i = 3 * x.n + 1 := by wr_omega
    exact lhRunSphLv_iter_top hStep x pLvlIn hp pLvlOut hVal Q b hfact

end MinorDecomp
