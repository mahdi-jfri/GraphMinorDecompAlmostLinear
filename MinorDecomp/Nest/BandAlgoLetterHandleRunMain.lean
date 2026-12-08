/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunMainAB
public import MinorDecomp.Nest.BandAlgoLetterHandleRunMainC
import MinorDecomp.Nest.BandAlgoLetterHandleRunOutFootprint
import MinorDecomp.Nest.BandAlgoLetterHandleRunHostMainFacts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Handle Letter Program (`bandLetterHandleRun`)

Implements and verifies the top-level deterministic Word-RAM program for the handle case of
Lemma 10.7 (`lem:band-step` of the paper) against `lemma107HandleRunSpec`
(`Nest/Lemma107ContractHandle.lean`) and `lemma107LetterSpec w wallBandStepD ... .handle`:

- `bandLetterHandleRun`: calls `stageABP` (`lhRunMainStageAB`, Stages (a) + 2a: `lhRunCrop` +
  `lhRunStrip`), `stageBP` (`lhRunMainStageB`, Stage (b): `lhRunRect`), `stageCP` (`lhRunMainStageC`,
  Stage (c): `lhRunRefine`), and Stages (d)–(f) (`lhRunSphere`, `lhRunHost`, `lhRunOut`, taken as
  spec hypotheses matching `BandAlgoLetterHandleRunTabs2.lean`), copies
  `(outPtr, out.length)` to `(hp, hp + 1)`, and returns `v`.
- `bandLetterHandleRun_meets_gc`: verifies `bandLetterHandleRun` against `lemma107HandleRunGcSpec`.
- `bandLetterHandleRun_meets`: upgrades `bandLetterHandleRun_meets_gc` via
  `bandLetterHandleRun_reclaim` to meet `lemma107HandleRunSpec w (bandLetterHandleRunC ...)`.
- `bandLetterHandleRun_meets_stages`: wires the seven stage specs (`lhRunCropSpec`,
  `lhRunStripSpec`, `lhRunRectSpec`, `lhRunRefineSpec`, `lhRunMainSphereSpec`, `lhRunMainHostSpec`,
  `lhRunMainOutSpec`) directly into `lemma107HandleRunSpec`.
- `bandLetterHandleRun_meets_letterSpec`: connects directly to
  `lemma107LetterSpec w wallBandStepD (bandLetterHandleRunC ...) .handle`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Top-level deterministic Word-RAM program for the handle case of Lemma 10.7 (`lem:band-step`).
Calls `stageABP` (`lhRunMainStageAB`), `stageBP` (`lhRunMainStageB`), `stageCP`
(`lhRunMainStageC`), `sphereP` (`lhRunSphere`), `hostP` (`lhRunHost`), and `outP` (`lhRunOut`),
writes `(outPtr, out.length)` at `(hp, hp + 1)`, and returns the heap end `v`. -/
wram_def bandLetterHandleRun (stageABP stageBP stageCP sphereP hostP outP : ℕ)
    (p, n, c, lcode, r, cylPtr, cylLen, linkPtr, linkLen, gapPtr, hp) {
  hp2 := stageABP(p, n, c, r, cylPtr, linkPtr, linkLen, hp + 2)
  hp1 := mem[hp + 2]
  pCrop := hp + 3
  hp3 := stageBP(n, pCrop, hp1, hp2)
  pRect1 := mem[hp1]
  hp4 := stageCP(pCrop, hp2, pRect1, hp3, hp1 + 1)
  pRefR0 := mem[hp1 + 1]
  pRefR1 := mem[hp1 + 2]
  hp5 := sphereP(p, n, cylPtr, pCrop, hp2, pRect1, hp3, pRefR0, pRefR1, hp4)
  hp6 := hostP(p, n, cylPtr, pCrop, hp2, pRect1, hp3, pRefR0, pRefR1, hp4, hp5)
  v := outP(p, n, cylPtr, gapPtr, pCrop, hp2, pRect1, hp4, hp5, hp6)
  outPtr := mem[hp6]
  outLen := mem[hp6 + 1]
  mem[hp] := outPtr
  mem[hp + 1] := outLen
  return v
}

end

section MainProof

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleHostDet letterHandleOutDet letterHandleDet
  cylParts encParts Lemma107Idx.cylEnc

private theorem lhRunMain_cropTabs_noDebt (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    (lhRunCropTabs idx pt).NoDebt := by
  unfold lhRunCropTabs; dsimp only
  repeat first
    | (with_reducible apply Assn.NoDebt.mul)
    | (with_reducible exact Assn.noDebt_list _ _)

private theorem lhRunMain_rectTabs_noDebt (G : Graph) (rc : LetterCrossRectDet)
    (pt : LhRunRectPtrs) : (lhRunRectTabs G rc pt).NoDebt := by
  unfold lhRunRectTabs; dsimp only
  repeat first
    | (with_reducible apply Assn.NoDebt.mul)
    | (with_reducible exact Assn.noDebt_list _ _)

private theorem lhRunMain_refOne_noDebt (G : Graph) (M0 : NodeMap) (cells : List Cell)
    (pt : LhRunRefOnePtrs) : (lhRunRefOneTabs G M0 cells pt).NoDebt := by
  unfold lhRunRefOneTabs; dsimp only
  repeat first
    | (with_reducible apply Assn.NoDebt.mul)
    | (with_reducible exact Assn.noDebt_list _ _)

private theorem lhRunMain_refineTabs_noDebt (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (pt : LhRunRefinePtrs) :
    (lhRunRefineTabs idx cr rc pt).NoDebt := by
  unfold lhRunRefineTabs
  exact Assn.NoDebt.mul
    (Assn.NoDebt.mul (lhRunMain_refOne_noDebt _ _ _ _) (lhRunMain_refOne_noDebt _ _ _ _))
    (lhRunMain_refOne_noDebt _ _ _ _)

private theorem lhRunMain_chordTabs_noDebt (pc : LetterCrossChordDet) (pt : LhRunChordPtrs) :
    (lhRunChordTabs pc pt).NoDebt := by
  unfold lhRunChordTabs; exact Assn.NoDebt.mul (Assn.noDebt_list _ _) (Assn.noDebt_list _ _)

private theorem lhRunMain_sphereTabs_noDebt (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet)
    (pt : LhRunSpherePtrs) : (lhRunSphereTabs idx cr rc rfA rfR pt).NoDebt := by
  unfold lhRunSphereTabs; dsimp only
  repeat first
    | (with_reducible apply Assn.NoDebt.mul)
    | (with_reducible exact Assn.noDebt_list _ _)
    | (with_reducible exact lhRunMain_chordTabs_noDebt _ _)

private theorem lhRunMain_hostTabs_noDebt (hs : LetterHandleHostDet) (pt : LhRunHostPtrs) :
    (lhRunHostTabs hs pt).NoDebt := by
  unfold lhRunHostTabs; exact Assn.NoDebt.mul (Assn.noDebt_list _ _) (Assn.noDebt_list _ _)

private theorem lhRunMain_finish_prod {cred : ℤ} (hcred : 0 ≤ cred)
    {hp outPtr outLen : ℕ} {P_in P_out P_free : Assn}
    {d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 : Assn}
    (hd1 : d1.NoDebt) (hd2 : d2.NoDebt) (hd3 : d3.NoDebt) (hd4 : d4.NoDebt)
    (hd5 : d5.NoDebt) (hd6 : d6.NoDebt) (hd7 : d7.NoDebt) (hd8 : d8.NoDebt)
    (hd9 : d9.NoDebt) (hd10 : d10.NoDebt) (hd11 : d11.NoDebt) (hd12 : d12.NoDebt)
    (hd13 : d13.NoDebt) (hd14 : d14.NoDebt) (hd15 : d15.NoDebt) (hd16 : d16.NoDebt) :
    $ cred * [hp ↦ outPtr, hp + 1 ↦ outLen, d1, d2, d3, d4, d5, d6, P_in, d7, d8, d9, d10, d11,
        d12, d13, d14, P_out, d15, P_free, d16].prod ≤
      (P_in * Assn.list hp [outPtr, outLen] * P_out * P_free) * Assn.gc := by
  have hdrop : ($ cred * d1 * d2 * d3 * d4 * d5 * d6 * d7 * d8 * d9 * d10 * d11 * d12 * d13 *
      d14 * d15 * d16).NoDebt :=
    (((((((((((((((((Assn.noDebt_credits hcred).mul hd1).mul hd2).mul hd3).mul hd4).mul hd5).mul
      hd6).mul hd7).mul hd8).mul hd9).mul hd10).mul hd11).mul hd12).mul hd13).mul hd14).mul hd15).mul hd16)
  have hEq : $ cred * [hp ↦ outPtr, hp + 1 ↦ outLen, d1, d2, d3, d4, d5, d6, P_in, d7, d8, d9,
      d10, d11, d12, d13, d14, P_out, d15, P_free, d16].prod =
      (P_in * Assn.list hp [outPtr, outLen] * P_out * P_free) *
      ($ cred * d1 * d2 * d3 * d4 * d5 * d6 * d7 * d8 * d9 * d10 * d11 * d12 * d13 * d14 * d15 * d16) := by
    simp only [List.prod_cons, List.prod_nil, Assn.list_cons, Assn.list_nil, mul_one]; ac_rfl
  rw [hEq]
  exact Assn.mul_le_mul_of_le le_rfl hdrop

private lemma lhRunMain_lin (a b c x : ℕ) : (a * c + b) * x = a * (c * x) + b * x := by ring

/-- Pure unit-coefficient budget summary so `bandLetterHandleRun_meets_gc` never exposes large
multipliers to `omega` inside `sep_step`. -/
private lemma lhRunMain_budgets (C_strip : ℕ → ℕ)
    (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx) :
    let C_sph := lhRunSphereCapC C_strip
    let C_host := lhRunHostCapC C_strip
    let C_out := lhRunOutCapC C_sph C_host
    let totalC := bandLetterHandleRunC C_strip
    2 + lhRunMainStageABSpace C_strip idx + lhRunMainStageBCap C_strip idx +
        lhRunMainStageCCap C_strip idx +
        lemma107Cost C_sph idx + lemma107Cost C_host idx + lemma107Cost C_out idx ≤
      lemma107Cost totalC idx ∧
    lhRunMainStageABCost C_strip idx + lhRunMainStageBCostCap C_strip idx +
        lhRunMainStageCCostCap C_strip idx +
        lemma107Cost C_sph idx + lemma107Cost C_host idx + lemma107Cost C_out idx + 500 ≤
      lemma107Cost totalC idx ∧
    2 * idx.cylEnc.length + 100 ≤ lemma107Cost totalC idx ∧
    0 < lhRunMainStageBCap C_strip idx ∧
    lhRunMainStageABSpace C_strip idx =
      1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length + lhRunStripSpace C_strip idx ∧
    lhRunCropSpace idx.cylEnc.length idx.linkEnc.length ≤
      300 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hCropSpB, hCropCostB, hStripSpB, hStripCostB⟩ := lhRunMain_crop_bounds C_strip idx hℓ hpre
  wr_set C_sph := lhRunSphereCapC C_strip
  wr_set C_host := lhRunHostCapC C_strip
  wr_set C_out := lhRunOutCapC C_sph C_host
  wr_set inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1
  have hinPos : 1 ≤ inSz := by wr_omega
  have hBud : lemma107Cost (bandLetterHandleRunC C_strip) idx =
      35000000 * (C_strip idx.p * inSz) + 435000000 * inSz +
      lemma107Cost C_sph idx + lemma107Cost C_host idx + lemma107Cost C_out idx := by
    dsimp only [lemma107Cost, bandLetterHandleRunC, C_sph, C_host, C_out, inSz]; ring
  have hBCap : lhRunMainStageBCap C_strip idx =
      8000 * (C_strip idx.p * inSz) + 100000 * inSz := by
    dsimp only [lhRunMainStageBCap, inSz]; exact lhRunMain_lin _ _ _ _
  have hCCap : lhRunMainStageCCap C_strip idx =
      530000 * (C_strip idx.p * inSz) + 6601000 * inSz := by
    dsimp only [lhRunMainStageCCap, inSz]; exact lhRunMain_lin _ _ _ _
  have hBCost : lhRunMainStageBCostCap C_strip idx =
      2000000 * (C_strip idx.p * inSz) + 25002000 * inSz := by
    dsimp only [lhRunMainStageBCostCap, inSz]; exact lhRunMain_lin _ _ _ _
  have hCCost : lhRunMainStageCCostCap C_strip idx =
      32000000 * (C_strip idx.p * inSz) + 400015000 * inSz := by
    dsimp only [lhRunMainStageCCostCap, inSz]; exact lhRunMain_lin _ _ _ _
  have hABSp : lhRunMainStageABSpace C_strip idx =
      1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length + lhRunStripSpace C_strip idx := rfl
  have hABCost : lhRunMainStageABCost C_strip idx =
      lhRunCropCost idx.cylEnc.length idx.linkEnc.length + lhRunStripCost C_strip idx + 100 := rfl
  have hSSp : lhRunStripSpace C_strip idx ≤ 4 * (C_strip idx.p * inSz) + 25 * inSz := by
    rw [lhRunMain_lin] at hStripSpB; exact hStripSpB
  have hSCost : lhRunStripCost C_strip idx ≤ 4 * (C_strip idx.p * inSz) + 700 * inSz := by
    rw [lhRunMain_lin] at hStripCostB; exact hStripCostB
  wr_set A := C_strip idx.p * inSz
  have h3B : 3 ≤ 3 * inSz := by wr_omega
  have h600B : 600 ≤ 600 * inSz := by wr_omega
  have hSp : 2 + lhRunMainStageABSpace C_strip idx + lhRunMainStageBCap C_strip idx +
      lhRunMainStageCCap C_strip idx +
      lemma107Cost C_sph idx + lemma107Cost C_host idx + lemma107Cost C_out idx ≤
      lemma107Cost (bandLetterHandleRunC C_strip) idx := by
    rw [hBud, hABSp, hBCap, hCCap]
    have hA : 4 * A + 8000 * A + 530000 * A ≤ 35000000 * A := by
      rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right A (by norm_num)
    have hB : 3 * inSz + 300 * inSz + 25 * inSz + 100000 * inSz + 6601000 * inSz ≤
        435000000 * inSz := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right inSz (by norm_num)
    have hL1 : 2 + (1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length +
        lhRunStripSpace C_strip idx) ≤ 3 * inSz + 300 * inSz + (4 * A + 25 * inSz) := by
      have h1 : 2 + 1 ≤ 3 * inSz := h3B
      have h2 := Nat.add_le_add (Nat.add_le_add h1 hCropSpB) hSSp
      wr_omega
    have hL2 : 2 + (1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length +
        lhRunStripSpace C_strip idx) + (8000 * A + 100000 * inSz) + (530000 * A + 6601000 * inSz) ≤
        (4 * A + 8000 * A + 530000 * A) +
        (3 * inSz + 300 * inSz + 25 * inSz + 100000 * inSz + 6601000 * inSz) := by
      have h := Nat.add_le_add_right
        (Nat.add_le_add_right hL1 (8000 * A + 100000 * inSz)) (530000 * A + 6601000 * inSz)
      calc _ ≤ _ := h
        _ = _ := by ring
    have hT := Nat.le_trans hL2 (Nat.add_le_add hA hB)
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hT _) _) _
  have hCo : lhRunMainStageABCost C_strip idx + lhRunMainStageBCostCap C_strip idx +
      lhRunMainStageCCostCap C_strip idx +
      lemma107Cost C_sph idx + lemma107Cost C_host idx + lemma107Cost C_out idx + 500 ≤
      lemma107Cost (bandLetterHandleRunC C_strip) idx := by
    rw [hBud, hABCost, hBCost, hCCost]
    have hA : 4 * A + 2000000 * A + 32000000 * A ≤ 35000000 * A := by
      rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right A (by norm_num)
    have hB : 24000 * inSz + 700 * inSz + 600 * inSz + 25002000 * inSz + 400015000 * inSz ≤
        435000000 * inSz := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right inSz (by norm_num)
    have hL1 : lhRunCropCost idx.cylEnc.length idx.linkEnc.length + lhRunStripCost C_strip idx + 600 ≤
        24000 * inSz + (4 * A + 700 * inSz) + 600 * inSz :=
      Nat.add_le_add (Nat.add_le_add hCropCostB hSCost) h600B
    have hL2 : (lhRunCropCost idx.cylEnc.length idx.linkEnc.length + lhRunStripCost C_strip idx + 100) +
        (2000000 * A + 25002000 * inSz) + (32000000 * A + 400015000 * inSz) + 500 ≤
        (4 * A + 2000000 * A + 32000000 * A) +
        (24000 * inSz + 700 * inSz + 600 * inSz + 25002000 * inSz + 400015000 * inSz) := by
      have h := Nat.add_le_add_right
        (Nat.add_le_add_right hL1 (2000000 * A + 25002000 * inSz)) (32000000 * A + 400015000 * inSz)
      calc _ = (lhRunCropCost idx.cylEnc.length idx.linkEnc.length + lhRunStripCost C_strip idx + 600) +
            (2000000 * A + 25002000 * inSz) + (32000000 * A + 400015000 * inSz) := by ring
        _ ≤ _ := h
        _ = _ := by ring
    have hT := Nat.le_trans hL2 (Nat.add_le_add hA hB)
    calc _ = ((lhRunCropCost idx.cylEnc.length idx.linkEnc.length + lhRunStripCost C_strip idx + 100) +
          (2000000 * A + 25002000 * inSz) + (32000000 * A + 400015000 * inSz) + 500) +
          lemma107Cost C_sph idx + lemma107Cost C_host idx + lemma107Cost C_out idx := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hT _) _) _
  have h100B : 100 * inSz ≤ lemma107Cost (bandLetterHandleRunC C_strip) idx := by
    rw [hBud]
    have h1 : 100 * inSz ≤ 435000000 * inSz := Nat.mul_le_mul_right inSz (by norm_num)
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  have hBpos : 0 < lhRunMainStageBCap C_strip idx := by
    rw [hBCap]; exact Nat.lt_of_lt_of_le (Nat.mul_pos (by norm_num) hinPos) (Nat.le_add_left _ _)
  have h2cyl : 2 * idx.cylEnc.length + 100 ≤ lemma107Cost (bandLetterHandleRunC C_strip) idx :=
    Nat.le_trans (by change 2 * idx.cylEnc.length + 100 ≤ 100 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1); wr_omega) h100B
  exact ⟨hSp, hCo, h2cyl, hBpos, hABSp, hCropSpB⟩

attribute [local irreducible] lhRunCropSpace lhRunCropCost lhRunStripSpace lhRunStripCost
  lhRunMainStageABSpace lhRunMainStageABCost lhRunMainStageBCap lhRunMainStageBCostCap
  lhRunMainStageCCap lhRunMainStageCCostCap lhRunSphereSpace lhRunSphereCost lhRunSphereCapC
  lhRunOutSpace lhRunOutCost lhRunOutCapC lhRunHostSpace lhRunHostCost lhRunHostCapC
  lemma107Cost bandLetterHandleRunC
  lhRunCropTabs lhRunRectTabs lhRunRefineTabs lhRunSphereTabs lhRunHostTabs lhRunStripHitMem
  LhRunCropPtrs.Fits LhRunRectPtrs.Fits LhRunRefinePtrs.Fits
  LhRunSpherePtrs.Fits LhRunHostPtrs.Fits lhRunStripPost LhRunSphChordOk

set_option maxHeartbeats 600000 in
/-- Verification of `bandLetterHandleRun` against `lemma107HandleRunGcSpec`. -/
public theorem bandLetterHandleRun_meets_gc {w : ℕ} {p : Program}
    {fn stageABP stageBP stageCP sphereP hostP outP : ℕ}
    {C_strip : ℕ → ℕ}
    (hproc : p.procs[fn]? = some (bandLetterHandleRun stageABP stageBP stageCP sphereP hostP outP))
    (hAB : Meets w p stageABP ((lhRunMainStageABSpec w C_strip).withCost fun x _ =>
      lhRunMainStageABCost C_strip x.1))
    (hB : Meets w p stageBP ((lhRunMainStageBSpec w C_strip).withCost fun x _ =>
      lhRunMainStageBCostCap C_strip x.1))
    (hC : Meets w p stageCP ((lhRunMainStageCSpec w C_strip).withCost fun x _ =>
      lhRunMainStageCCostCap C_strip x.1))
    (hSphere : Meets w p sphereP ((lhRunMainSphereSpec w).withCost fun x _ =>
      lhRunSphereCost x.1 x.2.1))
    (hHost : Meets w p hostP ((lhRunMainHostSpec w).withCost fun x _ =>
      lhRunHostCost x.1 x.2.1))
    (hOut : Meets w p outP ((lhRunMainOutSpec w).withCost fun x _ =>
      lhRunOutCost x.1 x.2.1)) :
    Meets w p fn (lemma107HandleRunGcSpec w (bandLetterHandleRunC C_strip)) := by
  have hSphereB := lhRunSphere_bound hSphere
  have hHostB := lhRunHost_bound hHost
  clear hSphere hHost
  sep_enter idx with hℓ hpre hcylFit hlinkFit hgapFit hhpFit
  obtain ⟨hSpBud, hCostBud, h2cylLe, hBPos, hABSpDef, hCropSpB⟩ :=
    lhRunMain_budgets C_strip idx hℓ hpre
  wr_set totalC := bandLetterHandleRunC C_strip
  generalize hTot_eq : lemma107Cost totalC idx = totCost at hhpFit hSpBud hCostBud h2cylLe ⊢
  -- 1. Reserve [hp, hp + 1] for final (outPtr, out.length) and pack lhRunInputTabs
  obtain ⟨tailOut, htailOut⟩ :
      ∃ x, x = lemma107Cost (lhRunOutCapC (lhRunSphereCapC C_strip) (lhRunHostCapC C_strip)) idx +
        idx.rem := ⟨_, rfl⟩
  obtain ⟨tailHost, htailHost⟩ :
      ∃ x, x = lemma107Cost (lhRunHostCapC C_strip) idx + tailOut := ⟨_, rfl⟩
  obtain ⟨tailSph, htailSph⟩ :
      ∃ x, x = lemma107Cost (lhRunSphereCapC C_strip) idx + tailHost := ⟨_, rfl⟩
  obtain ⟨tailC, htailC⟩ : ∃ x, x = lhRunMainStageCCap C_strip idx + tailSph := ⟨_, rfl⟩
  obtain ⟨rem1, hrem1⟩ : ∃ x, x = lhRunMainStageBCap C_strip idx + tailC := ⟨_, rfl⟩
  obtain ⟨slack0, hslack0⟩ : ∃ x, x = totCost + idx.rem - (2 + lhRunMainStageABSpace C_strip idx + rem1) :=
    ⟨_, rfl⟩
  have hFree0 : Assn.free hp (totCost + idx.rem) =
      (hp ↦ 0) * (hp + 1 ↦ 0) *
      Assn.free (hp + 2) (lhRunMainStageABSpace C_strip idx + rem1) *
      Assn.free (hp + 2 + lhRunMainStageABSpace C_strip idx + rem1) slack0 := by
    have hsum : totCost + idx.rem =
        2 + ((lhRunMainStageABSpace C_strip idx + rem1) + slack0) := by wr_omega
    rw [hsum, Assn.free_add', Assn.free_add', ← mul_assoc, ← Nat.add_assoc]
    have h2 : Assn.free hp 2 = (hp ↦ 0) * (hp + 1 ↦ 0) := by
      simp [Assn.free, Assn.list_cons, Assn.list_nil]
    rw [h2]
  sep_apply hFree0
  let inPt : LhRunInputPtrs := ⟨cylPtr, linkPtr, gapPtr⟩
  have hinFits : inPt.Fits idx w := ⟨hcylFit, hlinkFit, hgapFit⟩
  sep_apply (show Assn.list cylPtr idx.cylEnc * Assn.list linkPtr idx.linkEnc *
      Assn.list gapPtr idx.gapEnc = lhRunInputTabs idx inPt by unfold lhRunInputTabs; rfl)
  -- 2. Call stageABP (Stages (a) + 2a)
  have hABPre1 : hp + 2 + lhRunMainStageABSpace C_strip idx + rem1 < 2 ^ w := by wr_omega
  have hABPre2 : 2 * idx.cylEnc.length + 100 < 2 ^ w := by wr_omega
  have hrem1_pos : 0 < rem1 := by wr_omega
  sep_step from (idx, inPt, rem1)
  have hhp1_ge : hp + 2 + 1 + 52 ≤ hp1 := by assumption
  have hhp1_le : hp1 ≤ hp + 2 + 1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length := by assumption
  have hhp2_ge : hp1 ≤ hp2_1 := by assumption
  have hhp2_le : hp2_1 ≤ hp1 + lhRunStripSpace C_strip idx := by assumption
  have hCropCard : lhCropTabsCard idx ≤ lhRunCropSpace idx.cylEnc.length idx.linkEnc.length := by
    assumption
  have hstPost : lhRunStripPost idx st := by assumption
  have hmz_eq : mzOut = hp1 + 6 := by assumption
  have hq1_eq : q1Out = mzOut + (letterHandleCropDet idx).ring.S_g.graph.n := by assumption
  have hob1_eq : out1Buf = q1Out + ((letterHandleCropDet idx).P_crop 0).encode.length := by assumption
  have hq2_eq : q2Out = out1Buf + flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
      (letterHandleCropDet idx).ring.S_g.graph.m (letterHandleCropDet idx).ring.S_g.sites.length := by
    assumption
  have hob2_eq : out2Buf = q2Out + ((letterHandleCropDet idx).P_crop 1).encode.length := by assumption
  have hStripFit : hp1 + lhRunStripSpace C_strip idx + rem1 < 2 ^ w := by wr_omega
  have hob1Full : out1Buf + flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
      (letterHandleCropDet idx).ring.S_g.graph.m (letterHandleCropDet idx).ring.S_g.sites.length < 2 ^ w := by
    unfold lhRunStripSpace at hStripFit; dsimp only at hStripFit; wr_omega
  have hob2Full : out2Buf + flatBlockOutSpace (letterHandleCropDet idx).ring.S_g.graph.n
      (letterHandleCropDet idx).ring.S_g.graph.m (letterHandleCropDet idx).ring.S_g.sites.length < 2 ^ w := by
    unfold lhRunStripSpace at hStripFit; dsimp only at hStripFit; wr_omega
  -- 3. Read hp1, set pCrop := hp + 3, call stageBP (Stage (b))
  sep_step; sep_step
  sep_apply (show Assn.free hp2_1 rem1 = Assn.free hp2_1 (lhRunMainStageBCap C_strip idx + tailC) by
    rw [hrem1])
  have hBFit : hp2_1 + lhRunMainStageBCap C_strip idx + tailC < 2 ^ w := by wr_omega
  sep_step from (idx, st, tailC)
  have hhp3_ge : hp2_1 ≤ hp3_2 := by assumption
  have hhp3_le : hp3_2 ≤ hp2_1 + lhRunMainStageBCap C_strip idx := by assumption
  have hRectCard : lhRectTabsCard idx.S.graph (lhRcD idx st 0) +
      lhRectTabsCard idx.S.graph (lhRcD idx st 1) ≤ lhRunMainStageBCap C_strip idx := by
    assumption
  -- 4. Read pRect1 from hp1, call stageCP (Stage (c))
  sep_step
  sep_apply (show Assn.free hp3_2 tailC = Assn.free hp3_2 (lhRunMainStageCCap C_strip idx + tailSph) by
    rw [htailC])
  have hpOut_fit : hp1 + 1 + 2 < 2 ^ w := by
    have h6 : hp1 + 6 < 2 ^ w := by assumption
    wr_omega
  have hCFit : hp3_2 + lhRunMainStageCCap C_strip idx + tailSph < 2 ^ w := by wr_omega
  sep_step from (idx, st, tailSph)
  have hhp4_ge : hp3_2 ≤ hp4_1 := by assumption
  have hhp4_le : hp4_1 ≤ hp3_2 + lhRunMainStageCCap C_strip idx := by assumption
  have hRefCard : lhRefineTabsCard idx st ≤ lhRunMainStageCCap C_strip idx := by assumption
  have hRectCard' : lhRectTabsCard idx.S.graph (lhRcD idx st 0) +
      lhRectTabsCard idx.S.graph (lhRcD idx st 1) ≤
      (8000 * C_strip idx.p + 100000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    simpa only [lhRunMainStageBCap] using hRectCard
  have hRefCard' : lhRefineTabsCard idx st ≤
      (530000 * C_strip idx.p + 6601000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    simpa only [lhRunMainStageCCap] using hRefCard
  obtain ⟨hSphSpLe, hSphCostLe⟩ :=
    lhRunSphere_budget_of_bounds idx st hCropCard hCropSpB hRectCard' hRefCard'
  -- 5. Read (pRefR0, pRefR1) from (hp1 + 1, hp1 + 2), call sphereP, hostP, outP (Stages (d)–(f))
  sep_step; sep_step
  obtain ⟨slackSph, hslackSph⟩ :
      ∃ x, x = lemma107Cost (lhRunSphereCapC C_strip) idx - lhRunSphereSpace idx st := ⟨_, rfl⟩
  sep_apply (show Assn.free hp4_1 tailSph =
      Assn.free hp4_1 (lhRunSphereSpace idx st + (tailHost + slackSph)) by
    rw [htailSph, hslackSph, show lhRunSphereSpace idx st + (tailHost + (lemma107Cost (lhRunSphereCapC C_strip) idx - lhRunSphereSpace idx st)) =
      lemma107Cost (lhRunSphereCapC C_strip) idx + tailHost by wr_omega])
  have hSphFit : hp4_1 + lhRunSphereSpace idx st + (tailHost + slackSph) < 2 ^ w := by wr_omega
  sep_step from (idx, st, inPt, ptCrop_2, pr0_1, pr1_1, po, tailHost + slackSph)
  have hhp5_ge : hp4_1 ≤ newHp := by assumption
  have hhp5_le : newHp ≤ hp4_1 + lhRunSphereSpace idx st := by assumption
  have hSphFoot0 : lhRunSphCoreSize idx st ≤ lhRunSphereSpace idx st := by assumption
  have hSphFoot : lhRunSphCoreSize idx st ≤ lemma107Cost (lhRunSphereCapC C_strip) idx :=
    hSphFoot0.trans hSphSpLe
  have hTabsFoot : lhRunSphTabsSize idx st ≤ lhRunSphereSpace idx st := by assumption
  obtain ⟨hHostSpLe, hHostCostLe⟩ :=
    lhRunHost_budget_of_bounds (C_strip := C_strip) idx st hTabsFoot hSphSpLe
  obtain ⟨slackHost, hslackHost⟩ :
      ∃ x, x = lemma107Cost (lhRunHostCapC C_strip) idx - lhRunHostSpace idx st := ⟨_, rfl⟩
  obtain ⟨slackSH, hslackSH⟩ : ∃ x, x = slackHost + slackSph := ⟨_, rfl⟩
  sep_apply (show Assn.free newHp (tailHost + slackSph) =
      Assn.free newHp (lhRunHostSpace idx st + (tailOut + slackSH)) by
    rw [htailHost, hslackSH, hslackHost, show lhRunHostSpace idx st + (tailOut +
      (lemma107Cost (lhRunHostCapC C_strip) idx - lhRunHostSpace idx st + slackSph)) =
      lemma107Cost (lhRunHostCapC C_strip) idx + tailOut + slackSph by wr_omega])
  have hHostFit : newHp + lhRunHostSpace idx st + (tailOut + slackSH) < 2 ^ w := by wr_omega
  sep_step from (idx, st, inPt, ptCrop_2, pr0_1, pr1_1, po, ptSp, tailOut + slackSH)
  have hhp6_ge : newHp ≤ newHp_1 := by assumption
  have hhp6_le : newHp_1 ≤ newHp + lhRunHostSpace idx st := by assumption
  have hHostFoot0 : (letterHandleHostDet (letterHandleCropDet idx) (lhRcD idx st)
      (letterRefineDet (letterHandleCropDet idx).ring.M_out (letterHandleCropDet idx).ring.outerCells)
      (fun φ => letterRefineDet (lhRcD idx st φ).M_rect (lhRcD idx st φ).rectCells)
      (letterHandleSphereDet idx (letterHandleCropDet idx) (lhRcD idx st)
        (letterRefineDet (letterHandleCropDet idx).ring.M_out (letterHandleCropDet idx).ring.outerCells)
        (fun φ => letterRefineDet (lhRcD idx st φ).M_rect (lhRcD idx st φ).rectCells))).H.encode.length ≤
      lhRunHostSpace idx st := by assumption
  have hHostFoot := hHostFoot0.trans hHostSpLe
  obtain ⟨hOutSpLe, hOutCostLe⟩ :=
    lhRunOut_budget_of_bounds idx st hℓ hpre hstPost hSphFoot hHostFoot
  obtain ⟨slackOut, hslackOut⟩ :
      ∃ x, x = lemma107Cost (lhRunOutCapC (lhRunSphereCapC C_strip) (lhRunHostCapC C_strip)) idx -
        lhRunOutSpace idx st :=
    ⟨_, rfl⟩
  sep_apply (show Assn.free newHp_1 (tailOut + slackSH) =
      Assn.free newHp_1 (lhRunOutSpace idx st + (idx.rem + (slackOut + slackSH))) by
    rw [htailOut, hslackOut, show lhRunOutSpace idx st + (idx.rem +
        (lemma107Cost (lhRunOutCapC (lhRunSphereCapC C_strip) (lhRunHostCapC C_strip)) idx -
          lhRunOutSpace idx st + slackSH)) =
      lemma107Cost (lhRunOutCapC (lhRunSphereCapC C_strip) (lhRunHostCapC C_strip)) idx +
        idx.rem + slackSH by wr_omega])
  have hOutFit :
      newHp_1 + lhRunOutSpace idx st + (idx.rem + (slackOut + slackSH)) < 2 ^ w := by wr_omega
  sep_step from
    (idx, st, inPt, ptCrop_2, pr0_1, pr1_1, ptSp, ptHost, idx.rem + (slackOut + slackSH))
  -- 6. Copy (outPtr, out.length) from (newHp_1, newHp_1 + 1) to (hp, hp + 1) and return v
  have hout_ge : newHp_1 + 2 ≤ outPtr := by assumption
  have hout_le : outPtr + out.length ≤ v := by assumption
  have hv_le : v ≤ newHp_1 + lhRunOutSpace idx st := by assumption
  have hout_eq : out = (letterHandleDet idx st).answerWords := by assumption
  sep_apply (show Assn.free v (idx.rem + (slackOut + slackSH)) =
      Assn.free v idx.rem * Assn.free (v + idx.rem) (slackOut + slackSH) by rw [Assn.free_add'])
  sep_step; sep_step; sep_step; sep_step
  refine SE.ret (v := v) (n := 2) ((EvalsTo.reg 21).congr_val rfl) rfl rfl ?_
  have hPost : lemma107HandleRunPost idx out :=
    ⟨st, by unfold lhRunStripPost at hstPost; exact hstPost, hout_eq⟩
  have hout1_fin : hp + 2 ≤ outPtr := by wr_omega
  have hv_fin : v ≤ hp + lemma107Cost totalC idx := by rw [hTot_eq]; wr_omega
  dsimp only [lemma107HandleRunGcSpec]
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (le_iSup (fun z : LhRunOutWitness => lhRunPostCore totalC idx
      [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, cylPtr, idx.cylEnc.length,
        linkPtr, idx.linkEnc.length, gapPtr, hp] v z)
      ⟨cylPtr, linkPtr, gapPtr, hp, outPtr, out⟩) le_rfl)
  refine le_trans (lhRunMain_finish_prod (by wr_omega)
    (Assn.noDebt_free _ _) (Assn.noDebt_pointsTo _ _) (Assn.noDebt_pointsTo _ _)
    (Assn.noDebt_pointsTo _ _) (Assn.noDebt_pointsTo _ _)
    (lhRunMain_refineTabs_noDebt idx _ _ po)
    (lhRunMain_cropTabs_noDebt idx ptCrop_2)
    (lhRunMain_rectTabs_noDebt idx.S.graph (lhRcD idx st 0) pr0_1)
    (lhRunMain_rectTabs_noDebt idx.S.graph (lhRcD idx st 1) pr1_1)
    (lhRunMain_sphereTabs_noDebt idx _ _ _ _ ptSp)
    (lhRunMain_hostTabs_noDebt _ ptHost)
    (Assn.noDebt_pointsTo _ _) (Assn.noDebt_pointsTo _ _)
    (Assn.noDebt_block _ _) (Assn.noDebt_block _ _) (Assn.noDebt_free _ _)) ?_
  refine Assn.mul_le_mul_of_le ?_ le_rfl
  dsimp only [lhRunPostCore]; unfold lhRunInputTabs; simp only [inPt]
  exact le_trans (Assn.le_pure_mul (And.intro hPost
    (And.intro hv_fin (And.intro hout1_fin hout_le))) le_rfl) (le_of_eq (by ac_rfl))

end MainProof

/-- **Top-level verification of `bandLetterHandleRun` against `lemma107HandleRunSpec`.** -/
public theorem bandLetterHandleRun_meets {w : ℕ} {p : Program}
    {fn stageABP stageBP stageCP sphereP hostP outP : ℕ}
    {C_strip : ℕ → ℕ}
    (hproc : p.procs[fn]? = some (bandLetterHandleRun stageABP stageBP stageCP sphereP hostP outP))
    (hAB : Meets w p stageABP ((lhRunMainStageABSpec w C_strip).withCost fun x _ =>
      lhRunMainStageABCost C_strip x.1))
    (hB : Meets w p stageBP ((lhRunMainStageBSpec w C_strip).withCost fun x _ =>
      lhRunMainStageBCostCap C_strip x.1))
    (hC : Meets w p stageCP ((lhRunMainStageCSpec w C_strip).withCost fun x _ =>
      lhRunMainStageCCostCap C_strip x.1))
    (hSphere : Meets w p sphereP ((lhRunMainSphereSpec w).withCost fun x _ =>
      lhRunSphereCost x.1 x.2.1))
    (hHost : Meets w p hostP ((lhRunMainHostSpec w).withCost fun x _ =>
      lhRunHostCost x.1 x.2.1))
    (hOut : Meets w p outP ((lhRunMainOutSpec w).withCost fun x _ =>
      lhRunOutCost x.1 x.2.1)) :
    Meets w p fn (lemma107HandleRunSpec w (bandLetterHandleRunC C_strip)) :=
  bandLetterHandleRun_reclaim
    (bandLetterHandleRun_meets_gc hproc hAB hB hC hSphere hHost hOut)

/-- **Top-level corollary wiring the seven stage specs directly into `lemma107HandleRunSpec`.** -/
public theorem bandLetterHandleRun_meets_stages {w : ℕ} {p : Program}
    {fn stageABP stageBP stageCP cropP stripP rectP refineP sphereP hostP outP : ℕ}
    {C_strip : ℕ → ℕ}
    (hproc : p.procs[fn]? = some (bandLetterHandleRun stageABP stageBP stageCP sphereP hostP outP))
    (hprocAB : p.procs[stageABP]? = some (lhRunMainStageAB cropP stripP))
    (hprocB : p.procs[stageBP]? = some (lhRunMainStageB rectP))
    (hprocC : p.procs[stageCP]? = some (lhRunMainStageC refineP))
    (hCrop : Meets w p cropP ((lhRunCropSpec w).withCost fun x _ =>
      lhRunCropCost x.1.cylEnc.length x.1.linkEnc.length))
    (hStrip : Meets w p stripP ((lhRunStripSpec w C_strip).withCost fun x _ =>
      lhRunStripCost C_strip x.1))
    (hRect : Meets w p rectP ((lhRunRectSpec w).withCost fun x _ =>
      lhRunRectCost x.1 x.2))
    (hRefine : Meets w p refineP ((lhRunRefineSpec w).withCost fun x _ =>
      lhRunRefineCost x.1 x.2))
    (hSphere : Meets w p sphereP ((lhRunMainSphereSpec w).withCost fun x _ =>
      lhRunSphereCost x.1 x.2.1))
    (hHost : Meets w p hostP ((lhRunMainHostSpec w).withCost fun x _ =>
      lhRunHostCost x.1 x.2.1))
    (hOut : Meets w p outP ((lhRunMainOutSpec w).withCost fun x _ =>
      lhRunOutCost x.1 x.2.1)) :
    Meets w p fn (lemma107HandleRunSpec w (bandLetterHandleRunC C_strip)) :=
  bandLetterHandleRun_meets hproc
    (lhRunMainStageAB_meets hprocAB hCrop hStrip)
    (lhRunMainStageB_meets hprocB hRect)
    (lhRunMainStageC_meets hprocC hRefine)
    hSphere hHost hOut

/-- **Top-level corollary wiring the seven stage specs directly into the contract-level handle
letter specification `lemma107LetterSpec w wallBandStepD ... .handle`.** -/
public theorem bandLetterHandleRun_meets_letterSpec {w : ℕ} {p : Program}
    {fn stageABP stageBP stageCP cropP stripP rectP refineP sphereP hostP outP : ℕ}
    {C_strip : ℕ → ℕ}
    (hproc : p.procs[fn]? = some (bandLetterHandleRun stageABP stageBP stageCP sphereP hostP outP))
    (hprocAB : p.procs[stageABP]? = some (lhRunMainStageAB cropP stripP))
    (hprocB : p.procs[stageBP]? = some (lhRunMainStageB rectP))
    (hprocC : p.procs[stageCP]? = some (lhRunMainStageC refineP))
    (hCrop : Meets w p cropP ((lhRunCropSpec w).withCost fun x _ =>
      lhRunCropCost x.1.cylEnc.length x.1.linkEnc.length))
    (hStrip : Meets w p stripP ((lhRunStripSpec w C_strip).withCost fun x _ =>
      lhRunStripCost C_strip x.1))
    (hRect : Meets w p rectP ((lhRunRectSpec w).withCost fun x _ =>
      lhRunRectCost x.1 x.2))
    (hRefine : Meets w p refineP ((lhRunRefineSpec w).withCost fun x _ =>
      lhRunRefineCost x.1 x.2))
    (hSphere : Meets w p sphereP ((lhRunMainSphereSpec w).withCost fun x _ =>
      lhRunSphereCost x.1 x.2.1))
    (hHost : Meets w p hostP ((lhRunMainHostSpec w).withCost fun x _ =>
      lhRunHostCost x.1 x.2.1))
    (hOut : Meets w p outP ((lhRunMainOutSpec w).withCost fun x _ =>
      lhRunOutCost x.1 x.2.1)) :
    Meets w p fn
      (lemma107LetterSpec w wallBandStepD (bandLetterHandleRunC C_strip) .handle) :=
  lemma107HandleRun_meets_letterSpec
    (bandLetterHandleRun_meets_stages hproc hprocAB hprocB hprocC
      hCrop hStrip hRect hRefine hSphere hHost hOut)

end MinorDecomp
