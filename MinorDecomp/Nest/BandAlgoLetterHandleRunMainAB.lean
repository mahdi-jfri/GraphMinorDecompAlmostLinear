/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunMainAux
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Handle Driver Helper: Stages (a) + 2a (`BandAlgoLetterHandleRunMainAB`)

Composes Stage (a) (`lhRunCrop`) and Stage 2a (`lhRunStrip`, footprint-upgraded via
`lhRunStrip_bound`) into a single helper procedure `lhRunMainStageAB` for `bandLetterHandleRun`,
storing `hp1` at `hp` and writing `lhRunCropTabs` at `pCrop := hp + 1`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Heap words carved from `hp` by `lhRunMainStageAB`: 1 word for `hp1`, plus Stage (a) and
Stage 2a space. -/
noncomputable def lhRunMainStageABSpace (C_strip : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length + lhRunStripSpace C_strip idx

/-- Explicit linear time bound of `lhRunMainStageAB`. -/
noncomputable def lhRunMainStageABCost (C_strip : ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  lhRunCropCost idx.cylEnc.length idx.linkEnc.length + lhRunStripCost C_strip idx + 100

/-- Helper procedure running Stage (a) (`cropP`) at `hp + 1` and Stage 2a (`stripP`) at `hp1`,
saving `hp1` at `mem[hp]` and returning `hp2`. -/
wram_def lhRunMainStageAB (cropP stripP : ℕ) (p, n, c, r, cylPtr, linkPtr, linkLen, hp) {
  pCrop := hp + 1
  hp1 := cropP(p, c, r, cylPtr, linkPtr, linkLen, pCrop)
  mem[hp] := hp1
  hp2 := stripP(p, n, pCrop, hp1)
  return hp2
}

/-- Specification of `lhRunMainStageAB`: runs Stage (a) and Stage 2a, drops Stage (a) junk and
strip-padding blocks into `Assn.gc`, and exposes all strip tables and footprint bounds needed by
Stage (b). -/
noncomputable def lhRunMainStageABSpec (w : ℕ) (C_strip : ℕ → ℕ) :
    Spec (Lemma107Idx × LhRunInputPtrs × ℕ) where
  pre := fun (idx, ptIn, rem) args =>
    ⨆ (hp : ℕ),
      ⌜args = [idx.p, idx.n, idx.c, idx.r, ptIn.cylPtr, ptIn.linkPtr, idx.linkEnc.length, hp] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧ ptIn.Fits idx w ∧
        hp + lhRunMainStageABSpace C_strip idx + rem < 2 ^ w ∧
        2 * idx.cylEnc.length + 100 < 2 ^ w ∧ 0 < rem⌝ *
      lhRunInputTabs idx ptIn *
      Assn.free hp (lhRunMainStageABSpace C_strip idx + rem)
  post := fun (idx, ptIn, rem) args ret =>
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    let ng := rc.S_g.graph.n
    let mg := rc.S_g.graph.m
    let sLen := rc.S_g.sites.length
    let tx1Len := (cr.P_crop 0).encode.length
    let tx2Len := (cr.P_crop 1).encode.length
    ⨆ (hp : ℕ) (hp1 : ℕ) (ptCrop : LhRunCropPtrs) (mzOut : ℕ) (q1Out : ℕ) (out1Buf : ℕ)
      (q2Out : ℕ) (out2Buf : ℕ) (hp3 : ℕ) (hp2 : ℕ) (rPtr1 : ℕ) (rPtr2 : ℕ)
      (st : LetterHandleStripOut),
      ⌜args = [idx.p, idx.n, idx.c, idx.r, ptIn.cylPtr, ptIn.linkPtr, idx.linkEnc.length, hp] ∧
        ret = hp2 ∧
        ptCrop.pDesc = hp + 1 ∧ ptCrop.Fits idx w ∧
        hp + 1 + 52 ≤ hp1 ∧ hp1 ≤ hp + 1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length ∧
        hp1 ≤ hp2 ∧ hp2 ≤ hp1 + lhRunStripSpace C_strip idx ∧
        hp1 + 6 < 2 ^ w ∧
        mzOut = hp1 + 6 ∧
        q1Out = mzOut + ng ∧
        out1Buf = q1Out + tx1Len ∧
        q2Out = out1Buf + flatBlockOutSpace ng mg sLen ∧
        out2Buf = q2Out + tx2Len ∧
        hp3 ≤ hp1 + lhRunStripSpace C_strip idx ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        q1Out + st.st₁.Q_orig.encode.length < 2 ^ w ∧
        out1Buf + 8 + 2 * sLen + ng + mg < 2 ^ w ∧
        q2Out + st.st₂.Q_orig.encode.length < 2 ^ w ∧
        out2Buf + 8 + 2 * sLen + ng + mg < 2 ^ w ∧
        rPtr1 + st.st₁.R_st.encode.length < 2 ^ w ∧
        rPtr2 + st.st₂.R_st.encode.length < 2 ^ w ∧
        st.st₁.R_st.encode.length + st.st₂.R_st.encode.length ≤ lhRunStripSpace C_strip idx ∧
        lhCropTabsCard idx ≤ lhRunCropSpace idx.cylEnc.length idx.linkEnc.length ∧
        lhRunStripPost idx st⌝ *
      lhRunInputTabs idx ptIn *
      (hp ↦ hp1) *
      lhRunCropTabs idx ptCrop *
      Assn.list hp1 [mzOut, q1Out, out1Buf, q2Out, out2Buf, hp2] *
      Assn.list mzOut st.M_Z *
      Assn.list q1Out st.st₁.Q_orig.encode *
      lhRunStripHitMem out1Buf hp3 rc.S_g st.st₁ rPtr1 *
      Assn.list q2Out st.st₂.Q_orig.encode *
      lhRunStripHitMem out2Buf hp2 rc.S_g st.st₂ rPtr2 *
      Assn.free hp2 rem * Assn.gc

end

section ProofAB

attribute [local irreducible] letterHandleCropDet cylParts encParts Lemma107Idx.cylEnc
  lhRunCropSpace lhRunCropCost lhRunStripSpace lhRunStripCost
  lhRunMainStageABSpace lhRunMainStageABCost

private theorem lhRunMainAB_drop_junk_se {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs Hs' : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hle : Hs.prod ≤ Hs'.prod) (h : SE w p names l c Hs' s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢
  exact h.mono_pre fun ρ => Assn.mul_le_mul_of_le le_rfl hle

private instance lhRunMainAB_affine_block {a n : ℕ} : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_block a n⟩

/-- Verification of `lhRunMainStageAB` against `lhRunMainStageABSpec`. -/
public theorem lhRunMainStageAB_meets {w : ℕ} {p : Program} {fn cropP stripP : ℕ}
    {C_strip : ℕ → ℕ}
    (hproc : p.procs[fn]? = some (lhRunMainStageAB cropP stripP))
    (hCrop : Meets w p cropP ((lhRunCropSpec w).withCost fun x _ =>
      lhRunCropCost x.1.cylEnc.length x.1.linkEnc.length))
    (hStrip : Meets w p stripP ((lhRunStripSpec w C_strip).withCost fun x _ =>
      lhRunStripCost C_strip x.1)) :
    Meets w p fn ((lhRunMainStageABSpec w C_strip).withCost fun x _ =>
      lhRunMainStageABCost C_strip x.1) := by
  have hStripB := lhRunStrip_bound hStrip
  clear hStrip
  sep_enter ⟨idx, ptIn, rem⟩ with hpre hℓ hinFits hhpFit h2cyl hremPos
  have hABSp : lhRunMainStageABSpace C_strip idx =
      1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length + lhRunStripSpace C_strip idx := by
    unfold lhRunMainStageABSpace; rfl
  have hABCost : lhRunMainStageABCost C_strip idx =
      lhRunCropCost idx.cylEnc.length idx.linkEnc.length + lhRunStripCost C_strip idx + 100 := by
    unfold lhRunMainStageABCost; rfl
  obtain ⟨hcylFit, hlinkFit, hgapFit⟩ := hinFits
  -- 1. Unpack lhRunInputTabs and split free[hp] into (hp ↦ 0) and free[hp + 1]
  sep_apply (show lhRunInputTabs idx ptIn =
      Assn.list ptIn.cylPtr idx.cylEnc * Assn.list ptIn.linkPtr idx.linkEnc *
      Assn.list ptIn.gapPtr idx.gapEnc from rfl)
  let remCrop := lhRunStripSpace C_strip idx + rem
  have hFree0 : Assn.free hp (lhRunMainStageABSpace C_strip idx + rem) =
      (hp ↦ 0) * Assn.free (hp + 1) (lhRunCropSpace idx.cylEnc.length idx.linkEnc.length + remCrop) := by
    have hsum : lhRunMainStageABSpace C_strip idx + rem =
        1 + (lhRunCropSpace idx.cylEnc.length idx.linkEnc.length + remCrop) := by
      dsimp only [remCrop]; wr_omega
    rw [hsum, Assn.free_add']
    have h1 : Assn.free hp 1 = (hp ↦ 0) := by simp [Assn.free, Assn.list_cons, Assn.list_nil]
    rw [h1]
  sep_apply hFree0
  -- 2. Call Stage (a): lhRunCrop at hp + 1
  sep_step
  have hCropFit : hp + 1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length + remCrop < 2 ^ w := by
    dsimp only [remCrop]; wr_omega
  sep_step from (idx, remCrop)
  have hhp1_ge : hp + 1 + 52 ≤ hp1 := by assumption
  have hhp1_le : hp1 ≤ hp + 1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length := by assumption
  have hjunk_le : lhRunCropTabs idx pt * junk ≤ Assn.block (hp + 1) (hp1 - (hp + 1)) := by assumption
  refine lhRunMainAB_drop_junk_se
    (Hs' := [⌜lhCropTabsCard idx ≤ hp1 - (hp + 1)⌝,
      Assn.list ptIn.cylPtr idx.cylEnc, Assn.list ptIn.linkPtr idx.linkEnc,
      Assn.list ptIn.gapPtr idx.gapEnc, (hp ↦ 0), lhRunCropTabs idx pt,
      Assn.free hp1 (hp + 1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length + remCrop - hp1),
      Assn.gc])
    (by
      simp only [List.prod_cons, List.prod_nil, mul_one]
      have hdrop := lhRunCrop_drop_junk_card hjunk_le
      calc _ = (lhRunCropTabs idx pt * junk) *
              (Assn.list ptIn.cylPtr idx.cylEnc * Assn.list ptIn.linkPtr idx.linkEnc *
               Assn.list ptIn.gapPtr idx.gapEnc * (hp ↦ 0) *
               Assn.free hp1 (hp + 1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length + remCrop - hp1)) := by
            ac_rfl
        _ ≤ (⌜lhCropTabsCard idx ≤ hp1 - (hp + 1)⌝ * (lhRunCropTabs idx pt * Assn.gc)) *
              (Assn.list ptIn.cylPtr idx.cylEnc * Assn.list ptIn.linkPtr idx.linkEnc *
               Assn.list ptIn.gapPtr idx.gapEnc * (hp ↦ 0) *
               Assn.free hp1 (hp + 1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length + remCrop - hp1)) :=
            Assn.mul_le_mul_of_le hdrop le_rfl
        _ = _ := by ac_rfl) ?_
  refine SE.norm_pure (pre := []) fun hCropCard0 => ?_
  have hCropCard : lhCropTabsCard idx ≤ lhRunCropSpace idx.cylEnc.length idx.linkEnc.length := by
    wr_omega
  -- 3. Store hp1 at mem[hp], repack lhRunInputTabs, split free[hp1], call Stage 2a: lhRunStrip
  sep_step
  sep_apply (show Assn.list ptIn.cylPtr idx.cylEnc * Assn.list ptIn.linkPtr idx.linkEnc *
      Assn.list ptIn.gapPtr idx.gapEnc = lhRunInputTabs idx ptIn from rfl)
  have hFree1 : Assn.free hp1 (hp + 1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length + remCrop - hp1) =
      Assn.free hp1 (lhRunStripSpace C_strip idx + rem) *
      Assn.free (hp1 + (lhRunStripSpace C_strip idx + rem))
        (hp + 1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length - hp1) := by
    have hsum : hp + 1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length + remCrop - hp1 =
        (lhRunStripSpace C_strip idx + rem) +
        (hp + 1 + lhRunCropSpace idx.cylEnc.length idx.linkEnc.length - hp1) := by
      dsimp only [remCrop]; wr_omega
    rw [hsum, Assn.free_add']
  sep_apply hFree1
  have hStripFit : hp1 + lhRunStripSpace C_strip idx + rem < 2 ^ w := by wr_omega
  sep_step from (idx, ptIn, pt, rem)
  have hhp2_ge : hp1 ≤ newHp := by
    have hge : 0 < rem → hp1 ≤ newHp := by assumption
    exact hge hremPos
  sep_step

end ProofAB

end MinorDecomp
