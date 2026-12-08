/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCycles
import all MinorDecomp.Nest.BandAlgoPlanarRunCycles
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Pointer- and Chord-Preserving Spec for Planar Stage (d) (`BandAlgoPlanarRunMainCyclesKeep`)

Provides `lpRunCyclesKeepSpec`, the spec of `lpRunCycles`. Its `Spec` index includes
`(inPtr, ptCrop, ptRect, ptRef, surfCh)`, so that the caller (`lpRunMainStageD`) preserves
`inPtr + I.enc.length < 2 ^ w`, `ptCrop.Fits`, `ptRect.Fits`, `ptRef.Fits`, and
`LpSurfChordOk rb surfCh` across the call to `lpRunCycles`. The file proves
`lpRunCycles_meets_keep` from the `lpRunCyclesPrep` and `lpRunCyclesRun` hypotheses.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Pointer- and chord-table-preserving specification of Stage (d) (`lpRunCycles`). -/
noncomputable def lpRunCyclesKeepSpec (w : ℕ) :
    Spec (Lemma107PlanarInput × PlanarStripOut × ℕ × LpRunCropPtrs × LpRunRectPtrs ×
      LpRunRefBandPtrs × List ℕ) where
  pre := fun (I, st, inPtr, ptCrop, ptRect, ptRef, surfCh) args =>
    ⨆ (hp : ℕ),
      ⌜args = [I.n, I.r, I.s, I.K, I.S.graph.n, I.S.graph.m, I.enc.length, inPtr, ptCrop.pDesc,
          ptRect.pDesc, ptRef.pDesc, hp] ∧
        LpRunCyclesFacts I st surfCh ∧
        LpSurfChordOk (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
          surfCh ∧
        ptCrop.Fits I w ∧ ptRect.Fits I st w ∧ ptRef.Fits I st w ∧
        inPtr + I.enc.length < 2 ^ w ∧ hp + lpRunCyclesSpace I st < 2 ^ w⌝ *
      Assn.list inPtr I.enc * lpRunCropTabs I ptCrop * lpRunRectTabs I st ptRect *
      lpRunRefBandTabs I st ptRef surfCh * Assn.free hp (lpRunCyclesSpace I st)
  post := fun (I, st, inPtr, ptCrop, ptRect, ptRef, surfCh) args ret =>
    ⨆ (hp : ℕ) (ptCyc : LpRunCyclesPtrs),
      ⌜args = [I.n, I.r, I.s, I.K, I.S.graph.n, I.S.graph.m, I.enc.length, inPtr, ptCrop.pDesc,
          ptRect.pDesc, ptRef.pDesc, hp] ∧ ret = hp ∧ ptCyc.pDesc = hp ∧ ptCyc.Fits I st w⌝ *
      Assn.list inPtr I.enc * lpRunCropTabs I ptCrop * lpRunRectTabs I st ptRect *
      lpRunRefBandTabs I st ptRef surfCh * lpRunCyclesTabs I st ptCyc

end

set_option hygiene false in
local notation "RBd" => planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)

set_option hygiene false in
local notation "RCd" => planarRectDet I (planarCropDet I) st

set_option maxHeartbeats 2000000 in
/-- `lpRunCycles` meets `lpRunCyclesKeepSpec` with cost `lpRunCyclesCost`. -/
public theorem lpRunCycles_meets_keep {w : ℕ} {p : Program} {fn prepP runP : ℕ}
    (hproc : p.procs[fn]? = some (lpRunCycles prepP runP))
    (hprep : Meets w p prepP ((lpRunCyclesPrepSpec w).withCost fun x _ => lpRunCyclesPrepCost x))
    (hrun : Meets w p runP ((lpRunCyclesRunSpec w).withCost fun y _ =>
      lpRunCyclesRunCost y.x.nLev y.cap)) :
    Meets w p fn ((lpRunCyclesKeepSpec w).withCost fun x _ => lpRunCyclesCost x.1 x.2.1) := by
  sep_enter ⟨I, st, inPtr, ptCrop, ptRect, ptRef, surfCh⟩ with hf hch hfc hfr hff hin hsp
  have hRF := lpRunCyc_run_fits hch hfc hfr hff hin hsp
  obtain ⟨hH9, hH1, hH5⟩ := lpRunCycInHead_getD I
  obtain ⟨ha, hb⟩ := lpRunCyc_parts_le I
  have hc21 : (lpRunCropDesc I ptCrop).getD 21 0 = ptCrop.pBX0 := by
    simp only [lpRunCropDesc, List.getD_cons_succ, List.getD_cons_zero]
  have hc22 : (lpRunCropDesc I ptCrop).getD 22 0 = ptCrop.pBY0 := by
    simp only [lpRunCropDesc, List.getD_cons_succ, List.getD_cons_zero]
  have hc28 : (lpRunCropDesc I ptCrop).getD 28 0 = (planarCropDet I).g := by
    simp only [lpRunCropDesc, List.getD_cons_succ, List.getD_cons_zero]
  have hr2 : (lpRunRectDesc I st ptRect).getD 2 0 = ptRect.pSelAll := by
    simp only [lpRunRectDesc, List.getD_cons_succ, List.getD_cons_zero]
  have hr3 : (lpRunRectDesc I st ptRect).getD 3 0 = ptRect.pRailsS := by
    simp only [lpRunRectDesc, List.getD_cons_succ, List.getD_cons_zero]
  have hr23 : (lpRunRectDesc I st ptRect).getD 23 0 =
      (Transaction.mk (RCd).rails_S).encode.length := by
    simp only [lpRunRectDesc, List.getD_cons_succ, List.getD_cons_zero]
  have hf3 : (lpRunRefBandDesc I st ptRef).getD 3 0 = ptRef.pRefLb := by
    simp only [lpRunRefBandDesc, List.getD_cons_succ, List.getD_cons_zero]
  have hf10 : (lpRunRefBandDesc I st ptRef).getD 10 0 = ptRef.pSurfEF := by
    simp only [lpRunRefBandDesc, List.getD_cons_succ, List.getD_cons_zero]
  have hf11 : (lpRunRefBandDesc I st ptRef).getD 11 0 = ptRef.pSurfEO := by
    simp only [lpRunRefBandDesc, List.getD_cons_succ, List.getD_cons_zero]
  have hf14 : (lpRunRefBandDesc I st ptRef).getD 14 0 = ptRef.pSurfCh := by
    simp only [lpRunRefBandDesc, List.getD_cons_succ, List.getD_cons_zero]
  have hf17 : (lpRunRefBandDesc I st ptRef).getD 17 0 = (RBd).M_ref.F := by
    simp only [lpRunRefBandDesc, List.getD_cons_succ, List.getD_cons_zero]
  have hf21 : (lpRunRefBandDesc I st ptRef).getD 21 0 = (RBd).surfCells.length := by
    simp only [lpRunRefBandDesc, List.getD_cons_succ, List.getD_cons_zero]
  have hPF : ptRef.pRefLb + (RBd).M_ref.F < 2 ^ w ∧
      ptRef.pSurfEF + ((RBd).surfCells.map Cell.edges).flatten.length < 2 ^ w ∧
      ptRef.pSurfEO + (RBd).surfCells.length + 1 < 2 ^ w ∧
      ptRect.pRailsS + (Transaction.mk (RCd).rails_S).encode.length < 2 ^ w ∧
      hp + 18 + I.S.graph.n < 2 ^ w ∧ hp + 18 + I.S.graph.n + I.S.graph.m < 2 ^ w ∧
      hp + 18 + I.S.graph.n + I.S.graph.m + (RCd).rails_S.length < 2 ^ w ∧
      (RBd).surfCells.length < 2 ^ w ∧ 2 < 2 ^ w := by
    unfold LpRunRectPtrs.Fits at hfr
    unfold LpRunRefBandPtrs.Fits at hff
    unfold lpRunCyclesSpace at hsp
    dsimp only at hfr hff
    wr_omega
  have hw : inPtr + partStart I.parts 0 < 2 ^ w ∧ inPtr + partStart I.parts 4 < 2 ^ w ∧
      lpRunCyclesCap I st < 2 ^ w := by
    have hle : lpRunCyclesCap I st ≤ (3 * I.n + 2) * (27 * lpRunCyclesCap I st) :=
      le_trans (Nat.le_mul_of_pos_left _ (by wr_omega)) (Nat.le_mul_of_pos_left _ (by wr_omega))
    unfold lpRunCyclesSpace at hsp
    wr_omega
  have hB : (lpRunCyclesPrepCost ⟨(RBd).M_ref, (RBd).surfCells, I.S.graph.n,
        I.S.graph.m, (RCd).rails_S⟩ : ℤ) +
      (lpRunCyclesRunCost (lpRunCycData I st surfCh).nLev (lpRunCyclesCap I st) : ℤ) + 700 ≤
      (lpRunCyclesCost I st : ℤ) := by
    unfold lpRunCyclesPrepCost lpRunCyclesRunCost lpRunCyclesCost
    dsimp only [lpRunCycData, LpRunCycIn.nLev]
    wr_omega
  sep_apply (lpRunCyc_crop_split I ptCrop)
  sep_apply (lpRunCyc_rect_split I st ptRect)
  sep_apply (lpRunCyc_ref_split I st ptRef surfCh)
  sep_apply (lpRunCyc_input_split I inPtr)
  sep_apply (show Assn.free hp (lpRunCyclesSpace I st) = Assn.free hp (18 + I.S.graph.n +
      I.S.graph.m + (RCd).rails_S.length +
      (⟨lpRunCycData I st surfCh, lpRunCyclesCap I st⟩ : LpRunCycRunIn).space) from rfl)
  sep_apply (lpRunCyc_free5b hp _ _ _ _)
  refine lpRunCycles_body hprep hrun (lpRunCycData I st surfCh) (RBd).M_ref (RBd).surfCells
    I.n I.r I.s I.K I.S.graph.n I.S.graph.m I.enc.length inPtr ptCrop.pDesc ptRect.pDesc
    ptRef.pDesc hp
    (lpRunCropDesc I ptCrop) (lpRunRectDesc I st ptRect) (lpRunRefBandDesc I st ptRef)
    (lpRunCycInHead I) (cylParts I.T I.hR I.arcChoice I.hN I.P) (List.ofFn (fun j => (I.blk j).1))
    (planarCropDet I).bX0 (planarCropDet I).bY0 (RCd).selAll (RCd).rails_S surfCh
    (planarCropDet I).g
    ptCrop.pBX0 ptCrop.pBY0 ptRect.pSelAll ptRect.pRailsS ptRef.pRefLb ptRef.pSurfEF
    ptRef.pSurfEO ptRef.pSurfCh (partStart I.parts 0) (partStart I.parts 4) (lpRunCyclesCap I st)
    (lpRunCycInRest I inPtr) (lpRunCycCropRest I ptCrop) (lpRunCycRectRest I st ptRect)
    (lpRunCycRefRest I st ptRef) (by dsimp only [lpRunCycData]) (by dsimp only [lpRunCycData])
    (by dsimp only [lpRunCycData]) (by dsimp only [lpRunCycData]) (by dsimp only [lpRunCycData])
    (by dsimp only [lpRunCycData]) (by dsimp only [lpRunCycData]) (by dsimp only [lpRunCycData])
    (by dsimp only [lpRunCycData]) (by dsimp only [lpRunCycData]) (by dsimp only [lpRunCycData])
    (by dsimp only [lpRunCycData]) (by dsimp only [lpRunCycData]) (by dsimp only [lpRunCycData])
    (by unfold lpRunCyclesCap; rfl) rfl hc21 hc22 hc28 rfl hr2 hr3 hr23 rfl hf3 hf10 hf11 hf14
    hf17 hf21 hH9 hH1 hH5 (by dsimp only [lpRunCycData]) (by dsimp only [lpRunCycData]) hf.hok
    hRF hPF hw _ hB _ ?_
  intro regs
  have hS : lpRunCyclesSpace I st = 18 + I.S.graph.n + I.S.graph.m + (RCd).rails_S.length +
      (⟨lpRunCycData I st surfCh, lpRunCyclesCap I st⟩ : LpRunCycRunIn).space := rfl
  have hFit := lpRunCycOutPtrs_fits hf (w := w) (pd := hp)
    (t := hp + 18 + I.S.graph.n + I.S.graph.m + (RCd).rails_S.length) (by wr_omega) (by wr_omega)
  rw [lpRunCycOut_eq hf]
  simp only [Spec.withCost, lpRunCyclesKeepSpec, Outcome.value, lpRunCyc_input_split I,
    lpRunCyc_crop_split I, lpRunCyc_rect_split I st, lpRunCyc_ref_split I st]
  sep_exists hp,
    (lpRunCycOutPtrs hp (hp + 18 + I.S.graph.n + I.S.graph.m + (RCd).rails_S.length)
      ((lpRunCycData I st surfCh).nLev * lpRunCyclesCap I st) (lpRunCycData I st surfCh).nLev)

end MinorDecomp
