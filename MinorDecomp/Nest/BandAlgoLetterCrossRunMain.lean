/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunMainAB
public import MinorDecomp.Nest.BandAlgoLetterCrossRunMainBC
import MinorDecomp.Nest.BandAlgoLetterCrossRunOutFootprint
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Crosscap Letter Program (`bandLetterCrossRun`)

Implements and verifies the top-level deterministic Word-RAM program for the crosscap case of
Lemma 10.7 (`lem:band-step` of the paper) against `lemma107CrossRunSpec`
(`Nest/Lemma107ContractCross.lean`):

- `bandLetterCrossRun`: reads `(gn, gm)` from the encoded cylinder, calls `stageABP`
  (`lcRunMainStageAB`, Stages (a) + 2a: `lcRunCrop` + `lcRunStrip`), `stageBCP`
  (`lcRunMainStageBC`, Stages (b) + (c): `lcRunRect` + `lcRunRefine`), and Stages (d)–(f)
  (`lcRunSphere`, `lcRunHost`, `lcRunOut`, taken as spec hypotheses matching
  `BandAlgoLetterCrossRunTabs2.lean`), copies `(outPtr, out.length)` to
  `(hp, hp + 1)`, and returns `v`.
- `bandLetterCrossRun_meets_gc`: verifies `bandLetterCrossRun` against `lemma107CrossRunGcSpec`.
- `bandLetterCrossRun_meets`: upgrades `bandLetterCrossRun_meets_gc` via
  `bandLetterCrossRun_reclaim` to meet `lemma107CrossRunSpec w (bandLetterCrossRunC ...)`.
- `bandLetterCrossRun_meets_stages`: top-level corollary wiring the seven stage specs
  (`lcRunCropSpec`, `lcRunStripSpec`, `lcRunRectSpec`, `lcRunRefineSpec`, `lcRunMainSphereSpec`,
  `lcRunMainHostSpec`, `lcRunMainOutSpec`) directly into `lemma107CrossRunSpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Top-level deterministic Word-RAM program for the crosscap case of Lemma 10.7 (`lem:band-step`).
Calls `stageABP` (`lcRunMainStageAB`), `stageBCP` (`lcRunMainStageBC`), `sphereP` (`lcRunSphere`),
`hostP` (`lcRunHost`), and `outP` (`lcRunOut`), writes `(outPtr, out.length)` at `(hp, hp + 1)`,
and returns the heap end `v`. -/
wram_def bandLetterCrossRun (stageABP stageBCP sphereP hostP outP : ℕ)
    (p, n, c, lcode, r, cylPtr, cylLen, linkPtr, linkLen, gapPtr, hp) {
  sG := mem[cylPtr + 2]
  gn := mem[cylPtr + sG]
  gm := mem[cylPtr + sG + 1]
  hp2 := stageABP(p, n, c, r, cylPtr, cylLen, linkPtr, linkLen, hp + 2)
  hp1 := mem[hp + 2]
  pCrop := hp + 3
  hp4 := stageBCP(n, gn, gm, pCrop, hp1, hp2)
  pRef := mem[hp1]
  hp5 := sphereP(p, n, cylPtr, pCrop, hp2, pRef, hp4)
  hp6 := hostP(p, n, cylPtr, pCrop, hp2, pRef, hp4, hp5)
  v := outP(p, n, cylPtr, gapPtr, pCrop, hp2, hp4, hp5, hp6)
  outPtr := mem[hp6]
  outLen := mem[hp6 + 1]
  mem[hp] := outPtr
  mem[hp + 1] := outLen
  return v
}

end

section MainProof

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet letterCrossOutDet letterCrossDet
  cylParts encParts Lemma107Idx.cylEnc

private theorem lcRunMain_cropTabs_noDebt (idx : Lemma107Idx) (pt : LcRunCropPtrs) :
    (lcRunCropTabs idx pt).NoDebt := by
  unfold lcRunCropTabs; dsimp only
  repeat first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul

private theorem lcRunMain_rectTabs_noDebt (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) : (lcRunRectTabs idx st pt).NoDebt := by
  unfold lcRunRectTabs; dsimp only
  repeat first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul

private theorem lcRunMain_refineTabs_noDebt (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRefinePtrs) : (lcRunRefineTabs idx st pt).NoDebt := by
  unfold lcRunRefineTabs; dsimp only
  repeat first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul

private theorem lcRunMain_sphereTabs_noDebt (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) : (lcRunSphereTabs idx st pt).NoDebt := by
  unfold lcRunSphereTabs; dsimp only
  repeat first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul

private theorem lcRunMain_hostTabs_noDebt (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunHostPtrs) : (lcRunHostTabs idx st pt).NoDebt := by
  unfold lcRunHostTabs; dsimp only
  repeat first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul

private theorem lcRunMain_finish_prod {cred : ℤ} (hcred : 0 ≤ cred)
    {hp outPtr outLen : ℕ} {P_in P_out P_free : Assn}
    {d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 : Assn}
    (hd1 : d1.NoDebt) (hd2 : d2.NoDebt) (hd3 : d3.NoDebt) (hd4 : d4.NoDebt)
    (hd5 : d5.NoDebt) (hd6 : d6.NoDebt) (hd7 : d7.NoDebt) (hd8 : d8.NoDebt)
    (hd9 : d9.NoDebt) (hd10 : d10.NoDebt) (hd11 : d11.NoDebt) (hd12 : d12.NoDebt)
    (hd13 : d13.NoDebt) (hd14 : d14.NoDebt) :
    $ cred * [hp ↦ outPtr, hp + 1 ↦ outLen, d1, d2, d3, d4, d5, P_in, d6, d7, d8, d9, d10, d11, d12,
        P_out, d13, P_free, d14].prod ≤
      (P_in * Assn.list hp [outPtr, outLen] * P_out * P_free) * Assn.gc := by
  have hdrop : ($ cred * d1 * d2 * d3 * d4 * d5 * d6 * d7 * d8 * d9 * d10 * d11 * d12 * d13 * d14).NoDebt :=
    (((((((((((((((Assn.noDebt_credits hcred).mul hd1).mul hd2).mul hd3).mul hd4).mul hd5).mul
      hd6).mul hd7).mul hd8).mul hd9).mul hd10).mul hd11).mul hd12).mul hd13).mul hd14)
  have hEq : $ cred * [hp ↦ outPtr, hp + 1 ↦ outLen, d1, d2, d3, d4, d5, P_in, d6, d7, d8, d9,
      d10, d11, d12, P_out, d13, P_free, d14].prod =
      (P_in * Assn.list hp [outPtr, outLen] * P_out * P_free) *
      ($ cred * d1 * d2 * d3 * d4 * d5 * d6 * d7 * d8 * d9 * d10 * d11 * d12 * d13 * d14) := by
    simp only [List.prod_cons, List.prod_nil, Assn.list_cons, Assn.list_nil, mul_one]; ac_rfl
  rw [hEq]
  exact Assn.mul_le_mul_of_le le_rfl hdrop

private lemma lcRunMain_lin (a b c x : ℕ) : (a * c + b) * x = a * (c * x) + b * x := by ring

/-- Pure unit-coefficient budget summary so `bandLetterCrossRun_meets_gc` never exposes large
multipliers to `omega` inside `sep_step`. -/
private lemma lcRunMain_budgets (C_strip : ℕ → ℕ)
    (idx : Lemma107Idx) (hℓ : idx.ℓ = .crosscap) (hpre : Lemma107Pre wallBandStepD idx) :
    let C_sph := lcRunSphereCapC C_strip
    let C_host := lcRunHostCapC C_strip
    let C_out := lcRunOutCapC C_sph C_host
    let totalC := bandLetterCrossRunC C_strip
    2 + lcRunMainStageABSpace C_strip idx + lcRunMainStageBCCap C_strip idx +
        lemma107Cost C_sph idx + lemma107Cost C_host idx + lemma107Cost C_out idx ≤
      lemma107Cost totalC idx ∧
    lcRunMainStageABCost C_strip idx + lcRunMainStageBCCostCap C_strip idx +
        lemma107Cost C_sph idx + lemma107Cost C_host idx + lemma107Cost C_out idx + 500 ≤
      lemma107Cost totalC idx ∧
    idx.cylEnc.length + idx.cylEnc.length ≤ lemma107Cost totalC idx ∧
    9 + 2 * idx.s + 2 * idx.r + 2 ≤ lemma107Cost totalC idx ∧
    46 ≤ lemma107Cost totalC idx ∧
    0 < lcRunMainStageBCCap C_strip idx ∧
    lcRunMainStageABSpace C_strip idx =
      1 + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + lcRunStripSpace C_strip idx ∧
    lcRunCropSpace idx.cylEnc.length idx.linkEnc.length ≤
      200 * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
  obtain ⟨_, _, _, hs_le, hr_le, _, _, _, _, _, _, _, _, _, _, _, _,
    hCropSpB, hCropCostB, hStripSpB, hStripCostB⟩ := lcRunMain_crop_bounds C_strip idx hℓ hpre
  wr_set C_sph := lcRunSphereCapC C_strip
  wr_set C_host := lcRunHostCapC C_strip
  wr_set C_out := lcRunOutCapC C_sph C_host
  wr_set inSz := idx.cylEnc.length + idx.linkEnc.length + idx.n + 1
  have hinSz_pos : 1 ≤ inSz := by wr_omega
  have hBud : lemma107Cost (bandLetterCrossRunC C_strip) idx =
      43000000 * (C_strip idx.p * inSz) + 260000000 * inSz +
      lemma107Cost C_sph idx + lemma107Cost C_host idx + lemma107Cost C_out idx := by
    dsimp only [lemma107Cost, bandLetterCrossRunC, C_sph, C_host, C_out, inSz]; ring
  have hBCCap : lcRunMainStageBCCap C_strip idx =
      670000 * (C_strip idx.p * inSz) + 4025000 * inSz := by
    dsimp only [lcRunMainStageBCCap, inSz]; exact lcRunMain_lin _ _ _ _
  have hBCCost : lcRunMainStageBCCostCap C_strip idx =
      42500000 * (C_strip idx.p * inSz) + 255215000 * inSz := by
    dsimp only [lcRunMainStageBCCostCap, inSz]; exact lcRunMain_lin _ _ _ _
  have hABSp : lcRunMainStageABSpace C_strip idx =
      1 + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + lcRunStripSpace C_strip idx := rfl
  have hABCost : lcRunMainStageABCost C_strip idx =
      lcRunCropCost idx.cylEnc.length idx.linkEnc.length + lcRunStripCost C_strip idx + 100 := rfl
  have hSSp : lcRunStripSpace C_strip idx ≤ 5 * (C_strip idx.p * inSz) + 15 * inSz := by
    rw [lcRunMain_lin] at hStripSpB; exact hStripSpB
  have hSCost : lcRunStripCost C_strip idx ≤ 5 * (C_strip idx.p * inSz) + 500 * inSz := by
    rw [lcRunMain_lin] at hStripCostB; exact hStripCostB
  wr_set A := C_strip idx.p * inSz
  have h1B : 1 ≤ inSz := hinSz_pos
  have h3B : 3 ≤ 3 * inSz := by wr_omega
  have h600B : 600 ≤ 600 * inSz := by wr_omega
  have hSp : 2 + lcRunMainStageABSpace C_strip idx + lcRunMainStageBCCap C_strip idx +
      lemma107Cost C_sph idx + lemma107Cost C_host idx + lemma107Cost C_out idx ≤
      lemma107Cost (bandLetterCrossRunC C_strip) idx := by
    rw [hBud, hABSp, hBCCap]
    have hA : 5 * A + 670000 * A ≤ 43000000 * A := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right A (by norm_num)
    have hB : 3 * inSz + 200 * inSz + 15 * inSz + 4025000 * inSz ≤ 260000000 * inSz := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right inSz (by norm_num)
    have hL1 : 2 + (1 + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + lcRunStripSpace C_strip idx) ≤
        3 * inSz + 200 * inSz + (5 * A + 15 * inSz) := by
      clear hBud hBCCap hBCCost hA hB
      wr_omega
    have hL2 : 2 + (1 + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + lcRunStripSpace C_strip idx) +
        (670000 * A + 4025000 * inSz) ≤
        (5 * A + 670000 * A) + (3 * inSz + 200 * inSz + 15 * inSz + 4025000 * inSz) := by
      have h := Nat.add_le_add_right hL1 (670000 * A + 4025000 * inSz)
      calc _ ≤ _ := h
        _ = _ := by ring
    have hT := Nat.le_trans hL2 (Nat.add_le_add hA hB)
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hT _) _) _
  have hCo : lcRunMainStageABCost C_strip idx + lcRunMainStageBCCostCap C_strip idx +
      lemma107Cost C_sph idx + lemma107Cost C_host idx + lemma107Cost C_out idx + 500 ≤
      lemma107Cost (bandLetterCrossRunC C_strip) idx := by
    rw [hBud, hABCost, hBCCost]
    have hA : 5 * A + 42500000 * A ≤ 43000000 * A := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right A (by norm_num)
    have hB : 20000 * inSz + 500 * inSz + 600 * inSz + 255215000 * inSz ≤ 260000000 * inSz := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right inSz (by norm_num)
    have hL1 : lcRunCropCost idx.cylEnc.length idx.linkEnc.length + lcRunStripCost C_strip idx + 600 ≤
        20000 * inSz + (5 * A + 500 * inSz) + 600 * inSz :=
      Nat.add_le_add (Nat.add_le_add hCropCostB hSCost) h600B
    have hL2 : (lcRunCropCost idx.cylEnc.length idx.linkEnc.length + lcRunStripCost C_strip idx + 100) +
        (42500000 * A + 255215000 * inSz) + 500 ≤
        (5 * A + 42500000 * A) + (20000 * inSz + 500 * inSz + 600 * inSz + 255215000 * inSz) := by
      have h := Nat.add_le_add_right hL1 (42500000 * A + 255215000 * inSz)
      calc _ = (lcRunCropCost idx.cylEnc.length idx.linkEnc.length + lcRunStripCost C_strip idx + 600) +
            (42500000 * A + 255215000 * inSz) := by ring
        _ ≤ _ := h
        _ = _ := by ring
    have hT := Nat.le_trans hL2 (Nat.add_le_add hA hB)
    calc _ = ((lcRunCropCost idx.cylEnc.length idx.linkEnc.length + lcRunStripCost C_strip idx + 100) +
          (42500000 * A + 255215000 * inSz) + 500) +
          lemma107Cost C_sph idx + lemma107Cost C_host idx + lemma107Cost C_out idx := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hT _) _) _
  have h100B : 100 * inSz ≤ lemma107Cost (bandLetterCrossRunC C_strip) idx := by
    rw [hBud]
    have h1 : 100 * inSz ≤ 260000000 * inSz := Nat.mul_le_mul_right inSz (by norm_num)
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  have hBCpos : 0 < lcRunMainStageBCCap C_strip idx := by
    rw [hBCCap]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (by norm_num) h1B) (Nat.le_add_left _ _)
  clear hBud hBCCap hBCCost
  refine ⟨hSp, hCo, by wr_omega, by wr_omega, by wr_omega, hBCpos, hABSp, hCropSpB⟩

attribute [local irreducible] lcRunCropSpace lcRunCropCost lcRunStripSpace lcRunStripCost
  lcRunMainStageABSpace lcRunMainStageABCost lcRunMainStageBCCap lcRunMainStageBCCostCap
  lcRunSphereSpace lcRunSphereCost lcRunSphereCapC
  lcRunHostSpace lcRunHostCost lcRunHostCapC
  lcRunOutSpace lcRunOutCost lcRunOutCapC
  lemma107Cost bandLetterCrossRunC
  lcRunInputTabs lcRunCropTabs lcRunRectTabs lcRunRefineTabs lcRunSphereTabs lcRunHostTabs

set_option maxHeartbeats 600000 in
/-- Verification of `bandLetterCrossRun` against `lemma107CrossRunGcSpec`. -/
public theorem bandLetterCrossRun_meets_gc {w : ℕ} {p : Program}
    {fn stageABP stageBCP sphereP hostP outP : ℕ}
    {C_strip : ℕ → ℕ}
    (hproc : p.procs[fn]? = some (bandLetterCrossRun stageABP stageBCP sphereP hostP outP))
    (hAB : Meets w p stageABP ((lcRunMainStageABSpec w C_strip).withCost fun x _ =>
      lcRunMainStageABCost C_strip x.1))
    (hBC : Meets w p stageBCP ((lcRunMainStageBCSpec w C_strip).withCost fun x _ =>
      lcRunMainStageBCCostCap C_strip x.1))
    (hSphere : Meets w p sphereP ((lcRunMainSphereSpec w).withCost fun x _ =>
      lcRunSphereCost x.1 x.2.1))
    (hHost : Meets w p hostP ((lcRunMainHostSpec w).withCost fun x _ =>
      lcRunHostCost x.1 x.2.1))
    (hOut : Meets w p outP ((lcRunMainOutSpec w).withCost fun x _ =>
      lcRunOutCost x.1 x.2.1)) :
    Meets w p fn (lemma107CrossRunGcSpec w (bandLetterCrossRunC C_strip)) := by
  have hSphereB := lcRunSphere_bound hSphere
  have hHostB := lcRunHost_bound hHost
  clear hSphere hHost
  sep_enter idx with hℓ hpre hcylFit hlinkFit hgapFit hhpFit
  wr_set totalC := bandLetterCrossRunC C_strip
  obtain ⟨hSpBud, hCostBud, h2cylLe, hSRLe, h46Le, hBCPos, hABSpDef, hCropSpB⟩ :=
    lcRunMain_budgets C_strip idx hℓ hpre
  generalize hTot_eq : lemma107Cost totalC idx = totCost at hhpFit hSpBud hCostBud h2cylLe hSRLe h46Le ⊢
  obtain ⟨sG, h2lt, hGlt, hsG, hgn, hgm⟩ := lcRunMain_cyl_gn_gm idx
  -- 1. Read (sG, gn, gm) from cylPtr
  sep_step; sep_step; sep_step
  have hsG_eq : sG_1 = sG := by rw [hsG_1, hsG]
  have hgn_eq : gn = idx.S.graph.n := by simp only [hgn_1, hsG_eq, hgn]
  have hgm_eq : gm = idx.S.graph.m := by simp only [hgm_1, hsG_eq, hgm]
  subst hgn_eq; subst hgm_eq; clear hsG_eq
  -- 2. Reserve [hp, hp + 1] for final (outPtr, out.length) and pack lcRunInputTabs
  obtain ⟨tailOut, htailOut⟩ :
      ∃ x, x = lemma107Cost (lcRunOutCapC (lcRunSphereCapC C_strip) (lcRunHostCapC C_strip)) idx + idx.rem := ⟨_, rfl⟩
  obtain ⟨tailHost, htailHost⟩ : ∃ x, x = lemma107Cost (lcRunHostCapC C_strip) idx + tailOut := ⟨_, rfl⟩
  obtain ⟨tailSph, htailSph⟩ :
      ∃ x, x = lemma107Cost (lcRunSphereCapC C_strip) idx + tailHost := ⟨_, rfl⟩
  obtain ⟨rem1, hrem1⟩ : ∃ x, x = lcRunMainStageBCCap C_strip idx + tailSph := ⟨_, rfl⟩
  obtain ⟨slack0, hslack0⟩ : ∃ x, x = totCost + idx.rem - (2 + lcRunMainStageABSpace C_strip idx + rem1) :=
    ⟨_, rfl⟩
  have hFree0 : Assn.free hp (totCost + idx.rem) =
      (hp ↦ 0) * (hp + 1 ↦ 0) *
      Assn.free (hp + 2) (lcRunMainStageABSpace C_strip idx + rem1) *
      Assn.free (hp + 2 + lcRunMainStageABSpace C_strip idx + rem1) slack0 := by
    have hsum : totCost + idx.rem =
        2 + ((lcRunMainStageABSpace C_strip idx + rem1) + slack0) := by wr_omega
    rw [hsum, Assn.free_add', Assn.free_add', ← mul_assoc, ← Nat.add_assoc]
    have h2 : Assn.free hp 2 = (hp ↦ 0) * (hp + 1 ↦ 0) := by
      simp [Assn.free, Assn.list_cons, Assn.list_nil]
    rw [h2]
  sep_apply hFree0
  let inPt : LcRunInputPtrs := ⟨cylPtr, linkPtr, gapPtr⟩
  have hinFits : inPt.Fits idx w := ⟨hcylFit, hlinkFit, hgapFit⟩
  sep_apply (show Assn.list cylPtr idx.cylEnc * Assn.list linkPtr idx.linkEnc *
      Assn.list gapPtr idx.gapEnc = lcRunInputTabs idx inPt by unfold lcRunInputTabs; rfl)
  -- 3. Call stageABP (Stages (a) + 2a)
  have hABPre1 : hp + 2 + lcRunMainStageABSpace C_strip idx + rem1 < 2 ^ w := by wr_omega
  have hABPre2 : idx.cylEnc.length + idx.cylEnc.length < 2 ^ w := by wr_omega
  have hABPre3 : 9 + 2 * idx.s + 2 * idx.r + 2 < 2 ^ w := by wr_omega
  have hABPre4 : 46 < 2 ^ w := by wr_omega
  have hrem1_pos : 0 < rem1 := by wr_omega
  sep_step from (idx, inPt, rem1)
  have hhp1_ge : hp + 2 + 1 ≤ hp1 := by assumption
  have hhp1_le : hp1 ≤ hp + 2 + 1 + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length := by assumption
  have hhp2_ge : hp1 ≤ hp2 := by assumption
  have hhp2_le : hp2 ≤ hp1 + lcRunStripSpace C_strip idx := by assumption
  have hCropCard : lcCropTabsCard idx ≤ lcRunCropSpace idx.cylEnc.length idx.linkEnc.length := by assumption
  have hval : LcRunValidStrip idx st := by assumption
  -- 4. Read hp1, set pCrop := hp + 3, call stageBCP (Stages (b) + (c))
  sep_step; sep_step
  sep_apply (show Assn.free hp2 rem1 = Assn.free hp2 (lcRunMainStageBCCap C_strip idx + tailSph) by
    rw [hrem1])
  have hBCFit : hp2 + lcRunMainStageBCCap C_strip idx + tailSph < 2 ^ w := by wr_omega
  sep_step from (idx, st, tailSph)
  have hhp4_ge : hp2 ≤ hp4 := by assumption
  have hhp4_le : hp4 ≤ hp2 + lcRunMainStageBCCap C_strip idx := by assumption
  have hBCCard : lcRectTabsCard idx st + lcRefineTabsCard idx st ≤ lcRunMainStageBCCap C_strip idx := by
    assumption
  have hBCCard' : lcRectTabsCard idx st + lcRefineTabsCard idx st ≤
      (670000 * C_strip idx.p + 4025000) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1) := by
    simpa only [lcRunMainStageBCCap] using hBCCard
  obtain ⟨hSphSpLe, hSphCostLe⟩ :=
    lcRunSphere_budget_of_bounds idx st hCropCard hCropSpB hBCCard'
  obtain ⟨hHostSpLe, hHostCostLe⟩ :=
    lcRunHost_budget_of_bounds idx st hCropCard hCropSpB hBCCard'
  -- 5. Read pRef from hp1, call sphereP, hostP, outP (Stages (d), (e), (f))
  sep_step
  obtain ⟨slackSph, hslackSph⟩ :
      ∃ x, x = lemma107Cost (lcRunSphereCapC C_strip) idx - lcRunSphereSpace idx st := ⟨_, rfl⟩
  sep_apply (show Assn.free hp4 tailSph =
      Assn.free hp4 (lcRunSphereSpace idx st + (tailHost + slackSph)) by
    rw [htailSph, hslackSph, show lcRunSphereSpace idx st + (tailHost + (lemma107Cost (lcRunSphereCapC C_strip) idx - lcRunSphereSpace idx st)) =
      lemma107Cost (lcRunSphereCapC C_strip) idx + tailHost by wr_omega])
  have hSphFit : hp4 + lcRunSphereSpace idx st + (tailHost + slackSph) < 2 ^ w := by wr_omega
  sep_step from (idx, st, inPt, ptCrop, ptRect, ptRef, tailHost + slackSph)
  have hhp5_ge : hp4 ≤ newHp := by assumption
  have hhp5_le : newHp ≤ hp4 + lcRunSphereSpace idx st := by assumption
  have hSphFoot0 : lcRunSphCoreSize idx st ≤ lcRunSphereSpace idx st := by assumption
  have hSphFoot : lcRunSphCoreSize idx st ≤ lemma107Cost (lcRunSphereCapC C_strip) idx :=
    hSphFoot0.trans hSphSpLe
  obtain ⟨slackHost, hslackHost⟩ :
      ∃ x, x = lemma107Cost (lcRunHostCapC C_strip) idx - lcRunHostSpace idx st := ⟨_, rfl⟩
  sep_apply (show Assn.free newHp (tailHost + slackSph) =
      Assn.free newHp (lcRunHostSpace idx st + (tailOut + (slackHost + slackSph))) by
    rw [htailHost, hslackHost, show lcRunHostSpace idx st + (tailOut + (lemma107Cost (lcRunHostCapC C_strip) idx - lcRunHostSpace idx st + slackSph)) =
      lemma107Cost (lcRunHostCapC C_strip) idx + tailOut + slackSph by wr_omega])
  have hHostFit : newHp + lcRunHostSpace idx st + (tailOut + (slackHost + slackSph)) < 2 ^ w := by wr_omega
  sep_step from (idx, st, inPt, ptCrop, ptRect, ptRef, ptSp, tailOut + (slackHost + slackSph))
  have hhp6_ge : newHp ≤ newHp_1 := by assumption
  have hhp6_le : newHp_1 ≤ newHp + lcRunHostSpace idx st := by assumption
  have hHostFoot0 : (letterCrossHostDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)))).H.encode.length ≤
      lcRunHostSpace idx st := by assumption
  have hHostFoot : (letterCrossHostDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)))).H.encode.length ≤
      lemma107Cost (lcRunHostCapC C_strip) idx :=
    hHostFoot0.trans hHostSpLe
  obtain ⟨hOutSpLe, hOutCostLe⟩ :=
    lcRunOut_budget_of_bounds idx st hℓ hpre hval hSphFoot hHostFoot
  obtain ⟨slackOut, hslackOut⟩ :
      ∃ x, x = lemma107Cost (lcRunOutCapC (lcRunSphereCapC C_strip) (lcRunHostCapC C_strip)) idx - lcRunOutSpace idx st :=
    ⟨_, rfl⟩
  sep_apply (show Assn.free newHp_1 (tailOut + (slackHost + slackSph)) =
      Assn.free newHp_1 (lcRunOutSpace idx st + (idx.rem + (slackOut + (slackHost + slackSph)))) by
    rw [htailOut, hslackOut, show lcRunOutSpace idx st + (idx.rem + (lemma107Cost (lcRunOutCapC (lcRunSphereCapC C_strip) (lcRunHostCapC C_strip)) idx - lcRunOutSpace idx st + (slackHost + slackSph))) =
      lemma107Cost (lcRunOutCapC (lcRunSphereCapC C_strip) (lcRunHostCapC C_strip)) idx + idx.rem + (slackHost + slackSph) by wr_omega])
  have hOutFit : newHp_1 + lcRunOutSpace idx st + (idx.rem + (slackOut + (slackHost + slackSph))) < 2 ^ w := by wr_omega
  sep_step from (idx, st, inPt, ptCrop, ptRect, ptSp, ptHost, idx.rem + (slackOut + (slackHost + slackSph)))
  -- 6. Copy (outPtr, out.length) from (newHp_1, newHp_1 + 1) to (hp, hp + 1) and return v
  have hout_ge : newHp_1 + 2 ≤ outPtr := by assumption
  have hout_le : outPtr + out.length ≤ v := by assumption
  have hv_le : v ≤ newHp_1 + lcRunOutSpace idx st := by assumption
  have hout_eq : out = (letterCrossDet idx st).answerWords := by assumption
  sep_apply (show Assn.free v (idx.rem + (slackOut + (slackHost + slackSph))) =
      Assn.free v idx.rem * Assn.free (v + idx.rem) (slackOut + (slackHost + slackSph)) by rw [Assn.free_add'])
  sep_step; sep_step; sep_step; sep_step
  refine SE.ret (v := v) (n := 2) ((EvalsTo.reg 21).congr_val rfl) rfl rfl ?_
  have hPost : lemma107CrossRunPost idx out := ⟨st, hval, hout_eq⟩
  have hout1_fin : hp + 2 ≤ outPtr := by wr_omega
  have hv_fin : v ≤ hp + lemma107Cost totalC idx := by rw [hTot_eq]; wr_omega
  dsimp only [lemma107CrossRunGcSpec]
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (le_iSup (fun z : LcRunOutWitness => lcRunPostCore totalC idx
      [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, cylPtr, idx.cylEnc.length,
        linkPtr, idx.linkEnc.length, gapPtr, hp] v z)
      ⟨cylPtr, linkPtr, gapPtr, hp, outPtr, out⟩) le_rfl)
  refine le_trans (lcRunMain_finish_prod (by wr_omega)
    (Assn.noDebt_free _ _) (Assn.noDebt_pointsTo _ _) (Assn.noDebt_block _ _)
    (Assn.noDebt_pointsTo _ _) (lcRunMain_refineTabs_noDebt idx st ptRef)
    (lcRunMain_cropTabs_noDebt idx ptCrop) (lcRunMain_rectTabs_noDebt idx st ptRect)
    (lcRunMain_sphereTabs_noDebt idx st ptSp) (lcRunMain_hostTabs_noDebt idx st ptHost)
    (Assn.noDebt_pointsTo _ _) (Assn.noDebt_pointsTo _ _) (Assn.noDebt_block _ _)
    (Assn.noDebt_block _ _) (Assn.noDebt_free _ _)) ?_
  refine Assn.mul_le_mul_of_le ?_ le_rfl
  dsimp only [lcRunPostCore]; unfold lcRunInputTabs; simp only [inPt]
  exact le_trans (Assn.le_pure_mul (And.intro hPost
    (And.intro hv_fin (And.intro hout1_fin hout_le))) le_rfl) (le_of_eq (by ac_rfl))

/-- **Top-level verification of `bandLetterCrossRun` against `lemma107CrossRunSpec`.** -/
public theorem bandLetterCrossRun_meets {w : ℕ} {p : Program}
    {fn stageABP stageBCP sphereP hostP outP : ℕ}
    {C_strip : ℕ → ℕ}
    (hproc : p.procs[fn]? = some (bandLetterCrossRun stageABP stageBCP sphereP hostP outP))
    (hAB : Meets w p stageABP ((lcRunMainStageABSpec w C_strip).withCost fun x _ =>
      lcRunMainStageABCost C_strip x.1))
    (hBC : Meets w p stageBCP ((lcRunMainStageBCSpec w C_strip).withCost fun x _ =>
      lcRunMainStageBCCostCap C_strip x.1))
    (hSphere : Meets w p sphereP ((lcRunMainSphereSpec w).withCost fun x _ =>
      lcRunSphereCost x.1 x.2.1))
    (hHost : Meets w p hostP ((lcRunMainHostSpec w).withCost fun x _ =>
      lcRunHostCost x.1 x.2.1))
    (hOut : Meets w p outP ((lcRunMainOutSpec w).withCost fun x _ =>
      lcRunOutCost x.1 x.2.1)) :
    Meets w p fn (lemma107CrossRunSpec w (bandLetterCrossRunC C_strip)) :=
  bandLetterCrossRun_reclaim
    (bandLetterCrossRun_meets_gc hproc hAB hBC hSphere hHost hOut)

/-- **End-to-end 7-stage verification of `bandLetterCrossRun` against `lemma107CrossRunSpec`**:
wires the concrete stage specs (`lcRunCropSpec`, `lcRunStripSpec`, `lcRunRectSpec`,
`lcRunRefineSpec`) together with the Stage (d)–(f) specs (`lcRunMainSphereSpec`,
`lcRunMainHostSpec`, `lcRunMainOutSpec`) via `lcRunMainStageAB` and `lcRunMainStageBC`. -/
public theorem bandLetterCrossRun_meets_stages {w : ℕ} {p : Program}
    {fn stageABP stageBCP cropP stripP rectP refineP sphereP hostP outP : ℕ}
    {C_strip : ℕ → ℕ}
    (hproc : p.procs[fn]? = some (bandLetterCrossRun stageABP stageBCP sphereP hostP outP))
    (hprocAB : p.procs[stageABP]? = some (lcRunMainStageAB cropP stripP))
    (hprocBC : p.procs[stageBCP]? = some (lcRunMainStageBC rectP refineP))
    (hCrop : Meets w p cropP ((lcRunCropSpec w).withCost fun x _ =>
      lcRunCropCost x.1.cylEnc.length x.1.linkEnc.length))
    (hStrip : Meets w p stripP ((lcRunStripSpec w C_strip).withCost fun x _ =>
      lcRunStripCost C_strip x.1))
    (hRect : Meets w p rectP ((lcRunRectSpec w).withCost fun x _ =>
      lcRunRectCost x.1 x.2))
    (hRefine : Meets w p refineP ((lcRunRefineSpec w).withCost fun x _ =>
      lcRunRefineCost x.1 x.2))
    (hSphere : Meets w p sphereP ((lcRunMainSphereSpec w).withCost fun x _ =>
      lcRunSphereCost x.1 x.2.1))
    (hHost : Meets w p hostP ((lcRunMainHostSpec w).withCost fun x _ =>
      lcRunHostCost x.1 x.2.1))
    (hOut : Meets w p outP ((lcRunMainOutSpec w).withCost fun x _ =>
      lcRunOutCost x.1 x.2.1)) :
    Meets w p fn (lemma107CrossRunSpec w (bandLetterCrossRunC C_strip)) :=
  bandLetterCrossRun_meets hproc
    (lcRunMainStageAB_meets hprocAB hCrop hStrip)
    (lcRunMainStageBC_meets hprocBC hRect hRefine)
    hSphere hHost hOut

end MainProof

end MinorDecomp
