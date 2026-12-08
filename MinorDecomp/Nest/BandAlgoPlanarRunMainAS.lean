/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunMainAux
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Picture Driver — Stages (a) and 2a (`BandAlgoPlanarRunMainAS`)

Implements and verifies `lpRunMainStageAS`, which runs Stage (a) (`lpRunCrop`) at `hp + 1`,
runs Stage 2a (`lpRunStrip`) at `hp1`, stores `hp1` at `mem[hp]`, and returns `hp2`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Combined Stage (a) + Stage 2a driver: runs `cropP` at `hp + 1` returning `hp1`, runs `stripP`
at `hp1` returning `hp2`, saves `hp1` at `mem[hp]`, and returns `hp2`. -/
wram_def lpRunMainStageAS (cropP stripP : ℕ) (pParam, n, c, r, inPtr, encLen, hp) {
  hp1 := cropP(pParam, n, c, r, inPtr, encLen, hp + 1)
  hp2 := stripP(pParam, n, hp + 1, hp1)
  mem[hp] := hp1
  return hp2
}

/-- Specification of `lpRunMainStageAS`. -/
noncomputable def lpRunMainStageASSpec (w : ℕ) (C_crop : ℕ × ℕ → ℕ) (C_strip : ℕ → ℕ) :
    Spec (Lemma107PlanarInput × ℕ × ℕ) where
  pre := fun (I, inPtr, rem) args =>
    ⨆ (hp : ℕ),
      ⌜args = [I.p, I.n, I.c, I.r, inPtr, I.enc.length, hp] ∧
        I.Pre lemma107PlanarD ∧
        0 < rem ∧
        inPtr + I.enc.length < 2 ^ w ∧
        hp + 1 + planarPictureCost C_crop I + lpRunStripSpace C_strip I + rem < 2 ^ w⌝ *
      Assn.list inPtr I.enc *
      Assn.free hp (1 + planarPictureCost C_crop I + lpRunStripSpace C_strip I + rem)
  post := fun (I, inPtr, rem) args ret =>
    ⨆ (hp : ℕ) (hp1 : ℕ) (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (rPtr : ℕ)
      (ptCrop : LpRunCropPtrs) (st : PlanarStripOut),
      let cr := planarCropDet I
      ⌜args = [I.p, I.n, I.c, I.r, inPtr, I.enc.length, hp] ∧
        ptCrop.pDesc = hp + 1 ∧ ptCrop.Fits I w ∧
        hp + 1 ≤ hp1 ∧ hp1 ≤ hp + 1 + planarPictureCost C_crop I ∧
        hp1 ≤ ret ∧ ret ≤ hp1 + lpRunStripSpace C_strip I ∧
        mzOut = hp1 + 4 ∧ qOut = mzOut + cr.S_g.graph.n ∧
        outBuf = qOut + cr.P_crop.encode.length ∧
        mzOut + st.M_Z.length < 2 ^ w ∧
        qOut + st.Q_orig.encode.length < 2 ^ w ∧
        outBuf + flatBlockOutSpace cr.S_g.graph.n cr.S_g.graph.m cr.S_g.sites.length < 2 ^ w ∧
        rPtr + st.R_st.encode.length < 2 ^ w ∧
        st.R_st.encode.length ≤ lpRunStripSpace C_strip I ∧
        (∃ cc : PlanarCropCert I,
          PlanarStripPost (planarStripInput cc cr.Gd_crop cr.mCI0 rem) st)⌝ *
      Assn.list inPtr I.enc *
      (hp ↦ hp1) *
      lpRunCropTabs I ptCrop *
      Assn.list hp1 [mzOut, qOut, outBuf, ret] *
      Assn.list mzOut st.M_Z *
      Assn.list qOut st.Q_orig.encode *
      Assn.block (qOut + st.Q_orig.encode.length)
        (cr.P_crop.encode.length - st.Q_orig.encode.length) *
      lpRunStripHitMem outBuf ret cr.S_g st rPtr *
      Assn.free ret rem * Assn.gc

end

section StageASProof

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet
  cylParts encParts Lemma107PlanarInput.enc planarPictureCost

/-- `lpRunMainStageAS` meets `lpRunMainStageASSpec` with cost
`planarPictureCost C_crop I + lpRunStripCost C_strip I + 400`. -/
public theorem lpRunMainStageAS_meets {w : ℕ} {p : Program} {fn cropP stripP : ℕ}
    {C_crop : ℕ × ℕ → ℕ} {C_strip : ℕ → ℕ}
    (hproc : p.procs[fn]? = some (lpRunMainStageAS cropP stripP))
    (hcrop : Meets w p cropP ((lpRunMainCropSpec w C_crop).withCost fun x _ =>
      planarPictureCost C_crop x.1))
    (hstrip : Meets w p stripP ((lpRunStripSpec w C_strip).withCost fun x _ =>
      lpRunStripCost C_strip x.1)) :
    Meets w p fn ((lpRunMainStageASSpec w C_crop C_strip).withCost fun x _ =>
      planarPictureCost C_crop x.1 + lpRunStripCost C_strip x.1 + 400) := by
  have hstripB := lpRunStrip_bound hstrip
  sep_enter ⟨I, inPtr, rem⟩ with hpre hrem hin hhp
  have hsp1 : Assn.free hp (1 + planarPictureCost C_crop I + lpRunStripSpace C_strip I + rem) =
      (hp ↦ 0) * Assn.free (hp + 1)
        (planarPictureCost C_crop I + (lpRunStripSpace C_strip I + rem)) := by
    rw [show 1 + planarPictureCost C_crop I + lpRunStripSpace C_strip I + rem =
        1 + (planarPictureCost C_crop I + (lpRunStripSpace C_strip I + rem)) by wr_omega,
      Assn.free_add']
    simp [Assn.free]
  sep_apply hsp1
  sep_step from (I, lpRunStripSpace C_strip I + rem)
  sep_step from (I, inPtr, ptCrop, rem)
  sep_step
  sep_step
  have hobFlat : outBuf + flatBlockOutSpace (planarCropDet I).S_g.graph.n
      (planarCropDet I).S_g.graph.m (planarCropDet I).S_g.sites.length < 2 ^ w := by
    have hsp := show lpRunStripSpace C_strip I =
        4 + (planarCropDet I).S_g.graph.n + (planarCropDet I).P_crop.encode.length +
          flatBlockOutSpace (planarCropDet I).S_g.graph.n (planarCropDet I).S_g.graph.m
            (planarCropDet I).S_g.sites.length + C_strip I.p * lpRunStripInSz I from rfl
    wr_omega
  exact hobFlat

end StageASProof

end MinorDecomp
