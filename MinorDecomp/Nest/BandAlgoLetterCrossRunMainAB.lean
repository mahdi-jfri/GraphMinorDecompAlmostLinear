/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunMainAux
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stages (a) + 2a Driver (`lcRunMainStageAB`)

Two-call sub-procedure of `bandLetterCrossRun` running Stage (a) (`lcRunCrop`) followed by
Stage 2a (`lcRunStrip`):

- `lcRunMainStageAB`: reserves `hp` to store `hp1`, calls `cropP` at `hp + 1`, calls `stripP` at
  `hp1`, stores `hp1` at `hp`, and returns `hp2`.
- `lcRunMainStageABSpec`: preserves `lcRunInputTabs` and delivers `lcRunCropTabs`, `(hp ↦ hp1)`,
  the strip header `[mzOut, qOut, outBuf, hp2]` at `hp1`, `M_Z`, `Q_orig`, `lcRunStripHitMem`,
  `LcRunValidStrip idx st`, the footprint bounds `rPtr + st.R_st.encode.length < 2 ^ w` and
  `st.R_st.encode.length ≤ lcRunStripSpace C_strip idx`, and `Assn.free hp2 rem`.
- `lcRunMainStageAB_meets`: verifies `lcRunMainStageAB` with explicit linear space and cost.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Heap words consumed by `lcRunMainStageAB` from `hp`. -/
noncomputable def lcRunMainStageABSpace (C_strip : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  1 + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + lcRunStripSpace C_strip idx

/-- Explicit linear time bound of `lcRunMainStageAB`. -/
noncomputable def lcRunMainStageABCost (C_strip : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  lcRunCropCost idx.cylEnc.length idx.linkEnc.length + lcRunStripCost C_strip idx + 100

/-- Sub-procedure of `bandLetterCrossRun` executing Stage (a) (`cropP`) and Stage 2a (`stripP`).
Stores `hp1` at `hp` and returns `hp2`. -/
wram_def lcRunMainStageAB (cropP stripP : ℕ)
    (p, n, c, r, cylPtr, cylLen, linkPtr, linkLen, hp) {
  g := c + p + 20
  r0 := c + 1
  pCrop := hp + 1
  hp1 := cropP(cylPtr, cylLen, linkPtr, linkLen, g, r0, r, pCrop)
  hp2 := stripP(p, n, pCrop, hp1)
  mem[hp] := hp1
  return hp2
}

/-- Specification of `lcRunMainStageAB`. -/
noncomputable def lcRunMainStageABSpec (w : ℕ) (C_strip : ℕ → ℕ) :
    Spec (Lemma107Idx × LcRunInputPtrs × ℕ) where
  pre := fun (idx, inPt, rem) args =>
    ⨆ (hp : ℕ),
      ⌜args = [idx.p, idx.n, idx.c, idx.r, inPt.cylPtr, idx.cylEnc.length,
               inPt.linkPtr, idx.linkEnc.length, hp] ∧
        idx.ℓ = .crosscap ∧ Lemma107Pre wallBandStepD idx ∧
        inPt.Fits idx w ∧
        hp + lcRunMainStageABSpace C_strip idx + rem < 2 ^ w ∧
        idx.cylEnc.length + idx.cylEnc.length < 2 ^ w ∧
        9 + 2 * idx.s + 2 * idx.r + 2 < 2 ^ w ∧ 46 < 2 ^ w ∧ 0 < rem⌝ *
      lcRunInputTabs idx inPt *
      Assn.free hp (lcRunMainStageABSpace C_strip idx + rem)
  post := fun (idx, inPt, rem) args ret =>
    ⨆ (hp : ℕ) (hp1 : ℕ) (crPt : LcRunCropPtrs) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ)
      (rPtr : ℕ) (st : LetterCrossStripOut),
      let cr := letterCrossCropDet idx
      ⌜args = [idx.p, idx.n, idx.c, idx.r, inPt.cylPtr, idx.cylEnc.length,
               inPt.linkPtr, idx.linkEnc.length, hp] ∧
        crPt.pDesc = hp + 1 ∧ crPt.Fits idx w ∧
        hp + 1 ≤ hp1 ∧ hp1 ≤ hp + 1 + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length ∧
        hp1 ≤ ret ∧ ret ≤ hp1 + lcRunStripSpace C_strip idx ∧
        hp1 + 4 < 2 ^ w ∧
        mzOut = hp1 + 5 ∧
        qOut = mzOut + cr.S_g.graph.n ∧
        outBuf = qOut + cr.P_crop.encode.length ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        qOut + st.Q_orig.encode.length < 2 ^ w ∧
        outBuf + flatBlockOutSpace cr.S_g.graph.n cr.S_g.graph.m cr.S_g.sites.length < 2 ^ w ∧
        rPtr + st.R_st.encode.length < 2 ^ w ∧
        st.R_st.encode.length ≤ lcRunStripSpace C_strip idx ∧
        lcCropTabsCard idx ≤ lcRunCropSpace idx.cylEnc.length idx.linkEnc.length ∧
        LcRunValidStrip idx st⌝ *
      lcRunInputTabs idx inPt *
      lcRunCropTabs idx crPt *
      (hp ↦ hp1) *
      Assn.list hp1 [mzOut, qOut, outBuf, ret] *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      Assn.block (qOut + st.Q_orig.encode.length)
        (cr.P_crop.encode.length - st.Q_orig.encode.length) *
      lcRunStripHitMem outBuf ret cr.S_g st rPtr *
      Assn.free ret rem * Assn.gc

end

section StageABProof

attribute [local irreducible] letterCrossCropDet lcRunCropSpace lcRunCropCost
  lcRunStripSpace lcRunStripCost cylParts encParts Lemma107Idx.cylEnc

/-- Verification of `lcRunMainStageAB` with explicit linear space and cost. -/
public theorem lcRunMainStageAB_meets {w : ℕ} {p : Program} {fn cropP stripP : ℕ}
    {C_strip : ℕ → ℕ}
    (hproc : p.procs[fn]? = some (lcRunMainStageAB cropP stripP))
    (hCrop : Meets w p cropP ((lcRunCropSpec w).withCost fun x _ =>
      lcRunCropCost x.1.cylEnc.length x.1.linkEnc.length))
    (hStrip : Meets w p stripP ((lcRunStripSpec w C_strip).withCost fun x _ =>
      lcRunStripCost C_strip x.1)) :
    Meets w p fn ((lcRunMainStageABSpec w C_strip).withCost fun x _ =>
      lcRunMainStageABCost C_strip x.1) := by
  have hCropB := lcRunCrop_bound hCrop
  have hStripB := lcRunStrip_bound hStrip
  clear hCrop hStrip
  sep_enter ⟨idx, inPt, rem⟩ with hℓ hpre hinFits hhpFit h2cyl hwSR hw46 hremPos
  obtain ⟨hf, -, -, hs_le, -, hg_eq, hg_lt, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    lcRunMain_crop_bounds C_strip idx hℓ hpre
  have hSpDef : lcRunMainStageABSpace C_strip idx =
      1 + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + lcRunStripSpace C_strip idx := rfl
  have hCostDef : lcRunMainStageABCost C_strip idx =
      lcRunCropCost idx.cylEnc.length idx.linkEnc.length + lcRunStripCost C_strip idx + 100 := rfl
  have hg_w : idx.c + idx.p + 20 < 2 ^ w := by wr_omega
  have hr0_w : idx.c + 1 < 2 ^ w := by wr_omega
  sep_step
  sep_step
  sep_step
  let rem1 := lcRunStripSpace C_strip idx + rem
  have hFree0 : Assn.free hp (lcRunMainStageABSpace C_strip idx + rem) =
      (hp ↦ 0) * Assn.free (hp + 1) (lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + rem1) := by
    have hsum : lcRunMainStageABSpace C_strip idx + rem =
        1 + (lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + rem1) := by wr_omega
    rw [hsum, Assn.free_add']
    have h1 : Assn.free hp 1 = (hp ↦ 0) := by simp [Assn.free, Assn.list_cons, Assn.list_nil]
    rw [h1]
  sep_apply hFree0
  have hCropFit : hp + 1 + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + rem1 < 2 ^ w := by
    wr_omega
  have hrem1_pos : 0 < rem1 := by wr_omega
  sep_step from (idx, inPt, rem1)
  have hhp1_ge : hp + 1 ≤ hp1 := (by assumption : 0 < rem1 → hp + 1 ≤ hp1) hrem1_pos
  have hhp1_le : hp1 ≤ hp + 1 + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length := by assumption
  have hStripFit : hp1 + lcRunStripSpace C_strip idx + rem < 2 ^ w := by wr_omega
  sep_step from (idx, inPt, crPt, rem)
  have hhp2_ge : hp1 ≤ newHp := (by assumption : 0 < rem → hp1 ≤ newHp) hremPos
  have hhp2_le : newHp ≤ hp1 + lcRunStripSpace C_strip idx := by assumption
  have hmz_eq : mzOut = hp1 + 5 := by assumption
  have hq_eq : qOut = mzOut + (letterCrossCropDet idx).S_g.graph.n := by assumption
  have hob_eq : outBuf = qOut + (letterCrossCropDet idx).P_crop.encode.length := by assumption
  have hobFull : outBuf + flatBlockOutSpace (letterCrossCropDet idx).S_g.graph.n
      (letterCrossCropDet idx).S_g.graph.m (letterCrossCropDet idx).S_g.sites.length < 2 ^ w := by
    unfold lcRunStripSpace at hStripFit; dsimp only at hStripFit; wr_omega
  sep_step
  refine SE.ret (v := newHp) (n := 2) ((EvalsTo.reg 13).congr_val rfl) rfl rfl ?_
  dsimp only [lcRunMainStageABSpec]
  sep_exists hp, hp1, crPt, mzOut, qOut, outBuf, rPtr, st

end StageABProof

end MinorDecomp
