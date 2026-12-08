/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropC1
public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropC2
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Band Restriction Driver (`BandAlgoLetterCrossRunCropC`)

Implements and verifies Stage 1 call 8 (`lcRunCropDoBand`): composes
`lcRunCropBandCall` (`CropC2`) and `lcRunCropBandFinish` (`CropC1`), returning `F'`
and leaving the peeled map tables, renumbered society, boundaries, metadata, and scratch
tables `(side, oldToNew, vInv, eInv)` ready for `lcRunCropDoPost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Explicit linear time cost of `lcRunCropDoBand`. -/
def lcRunCropDoBandCost (cylLen : ℕ) : ℕ := 5000 * cylLen + 2500

/-- Stage 1 call 8: invokes `lcRunCropBandCall` then `lcRunCropBandFinish`, returning `F'`. -/
wram_def lcRunCropDoBand (bandCall bandFinish : ℕ)
    (pCyl, pWork, pTrace, pOutMap, pSgG, pSgSites, pKeptV, pKeptE, pXsub, pYsub, pMCI0, pMeta, pScr) {
  F' := bandCall(pCyl, pWork, pTrace, pOutMap, pSgG, pSgSites, pKeptV, pKeptE,
    pXsub, pYsub, pMCI0, pMeta, pScr)
  pLb := mem[pWork + 3]
  pPT2 := mem[pWork + 6]
  n := mem[pWork + 23]
  m := mem[pWork + 24]
  F := mem[pWork + 25]
  outerF := mem[pWork + 26]
  pGamG := mem[pTrace]
  omLen := mem[pTrace + 2]
  pOTN := pScr + 2 * F
  pKeptF := pScr + 4 * F + n + m + omLen
  pLens := pKeptF + 2 * F + omLen
  t := bandFinish(pLb, pPT2, F, outerF, pGamG, pScr, pKeptF, pOTN, pLens, pMeta,
    pOutMap + 3 * F, F')
  return F'
}

/-- Specification of `lcRunCropDoBand`. -/
noncomputable def lcRunCropDoBandSpec (w : ℕ) :
    Spec (Lemma107Idx × LcRunCropWorkPtrs × LcRunCropTracePtrs) where
  pre := fun (idx, wp, tp) args =>
    let cr := letterCrossCropDet idx
    let M := idx.T.map; let G := idx.S.graph
    ⨆ (pCyl : ℕ) (pOutMap : ℕ) (pSgG : ℕ) (pSgSites : ℕ) (pKeptV : ℕ) (pKeptE : ℕ)
      (pXsub : ℕ) (pYsub : ℕ) (pMCI0 : ℕ) (pMeta : ℕ) (pScr : ℕ),
      ⌜args = [pCyl, wp.pWork, tp.pTrace, pOutMap, pSgG, pSgSites, pKeptV, pKeptE,
               pXsub, pYsub, pMCI0, pMeta, pScr] ∧
        LcRunCropFacts idx ∧ wp.Fits idx w ∧ tp.Fits idx w ∧
        pCyl + idx.cylEnc.length < 2 ^ w ∧
        idx.cylEnc.length + idx.cylEnc.length < 2 ^ w ∧
        pOutMap + 4 * M.F < 2 ^ w ∧
        pSgG + (2 + 2 * G.m) < 2 ^ w ∧
        pSgSites + cr.Ω_g.length < 2 ^ w ∧
        pKeptV + G.n < 2 ^ w ∧ pKeptE + G.m < 2 ^ w ∧
        pXsub + cr.Ω_g.length < 2 ^ w ∧ pYsub + cr.Ω_g.length < 2 ^ w ∧
        pMCI0 + G.n < 2 ^ w ∧ pMeta + 8 < 2 ^ w ∧
        pScr + lcRunCropBandScrSpace idx.cylEnc.length < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      lcRunCropWorkAssn idx wp *
      lcRunCropTraceAssn idx tp *
      Assn.free pOutMap (4 * M.F) *
      Assn.free pSgG (2 + 2 * G.m) *
      Assn.free pSgSites cr.Ω_g.length *
      Assn.free pKeptV G.n * Assn.free pKeptE G.m *
      Assn.free pXsub cr.Ω_g.length * Assn.free pYsub cr.Ω_g.length *
      Assn.free pMCI0 G.n * Assn.free pMeta 8 *
      Assn.free pScr (lcRunCropBandScrSpace idx.cylEnc.length)
  post := fun (idx, wp, tp) args ret =>
    let cr := letterCrossCropDet idx
    let M := idx.T.map; let G := idx.S.graph
    ⨆ (pCyl : ℕ) (pOutMap : ℕ) (pSgG : ℕ) (pSgSites : ℕ) (pKeptV : ℕ) (pKeptE : ℕ)
      (pXsub : ℕ) (pYsub : ℕ) (pMCI0 : ℕ) (pMeta : ℕ) (pScr : ℕ)
      (side : List ℕ) (vInv : List ℕ) (eInv : List ℕ),
      ⌜args = [pCyl, wp.pWork, tp.pTrace, pOutMap, pSgG, pSgSites, pKeptV, pKeptE,
               pXsub, pYsub, pMCI0, pMeta, pScr] ∧
        ret = cr.M_out.F ∧
        side.length = M.F ∧
        (∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ cr.sideOut_g.getD z.1 0 = 1) ∧
        vInv.length = G.n ∧ eInv.length = G.m ∧
        (∀ v < G.n, cr.vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = cr.keptV.idxOf v) ∧
        (∀ e < G.m, cr.eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = cr.keptE.idxOf e) ∧
        cr.M_out.F ≤ M.F ∧ cr.keptV.length ≤ G.n ∧ cr.keptE.length ≤ G.m ∧
        cr.S_g.graph.encode.length = 2 + 2 * cr.keptE.length ∧
        cr.S_g.sites.length = cr.Ω_g.length ∧
        cr.X_sub.length ≤ cr.Ω_g.length ∧ cr.Y_sub.length ≤ cr.Ω_g.length ∧
        cr.mCI0.length = cr.keptV.length⌝ *
      Assn.list pCyl idx.cylEnc *
      lcRunCropWorkAssn idx wp *
      lcRunCropTraceAssn idx tp *
      Assn.list pOutMap (mapT0Table cr.M_out.toMap) *
      Assn.list (pOutMap + M.F) (mapT1Table cr.M_out.toMap) *
      Assn.list (pOutMap + 2 * M.F) (mapT2Table cr.M_out.toMap) *
      Assn.list (pOutMap + 3 * M.F) (nodeMapLabEnc cr.M_out) *
      Assn.list pSgG cr.S_g.graph.encode *
      Assn.list pSgSites cr.S_g.sites *
      Assn.list pKeptV cr.keptV * Assn.list pKeptE cr.keptE *
      Assn.list pXsub cr.X_sub * Assn.list pYsub cr.Y_sub *
      Assn.list pMCI0 cr.mCI0 *
      Assn.list pMeta [cr.M_out.F, cr.S_g.graph.n, cr.S_g.graph.m, cr.S_g.graph.encode.length,
        cr.outer_out, cr.hole_out, cr.X_sub.length, cr.Y_sub.length] *
      Assn.list pScr side *
      Assn.list (pScr + 2 * M.F) (oldToNewTable M.toMap cr.sideOut_g) *
      Assn.list (pScr + 3 * M.F) vInv *
      Assn.list (pScr + 3 * M.F + G.n) eInv * Assn.gc

end

private def lcCropCRestMap (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs) : Assn :=
  Assn.list wp.pT0 (tab idx.T.map.F idx.T.map.t0N) *
  Assn.list wp.pT1 (tab idx.T.map.F idx.T.map.t1N) *
  Assn.list wp.pT2 (tab idx.T.map.F idx.T.map.t2N) *
  Assn.list wp.pPT0 (mapT0Table idx.T.map.toMap) *
  Assn.list wp.pPT1 (mapT1Table idx.T.map.toMap) *
  Assn.list wp.pPLab (nodeMapLabTable idx.T.map) *
  Assn.list wp.pNodeMask (lcNodeMaskDet idx.T.map idx.S.graph.n)

private def lcCropCRestTrace (cr : LetterCrossCropDet) (tp : LcRunCropTracePtrs) : Assn :=
  Assn.list tp.pOmG cr.Ω_g * Assn.list tp.pVMask cr.vMask_g * Assn.list tp.pEMask cr.eMask_g *
  Assn.list tp.pBX0 cr.bX0 * Assn.list tp.pBY0 cr.bY0 *
  Assn.list tp.pExt [cr.x0, cr.xLast, cr.yFirst, cr.yLast] * Assn.list tp.pMCI0Old cr.mCI0Old

section DoBandProof

attribute [local irreducible] letterCrossCropDet cylParts encParts Lemma107Idx.cylEnc
  TracedMap.fullTrace lcSideMaskDet lcChordTabDet lcEdgeCellTabDet lcNodeMaskDet
  cropOuterMapDet concretePeelMap compactSocietyDet ascCompactList pullVertMask
  cropBanksDet oldToNewTable keptFlagsBySide alignCycleBySideDet lcOrientDir
  lcCropCRestMap lcCropCRestTrace

private lemma lcRunCropDoBand_trace_getElems (idx : Lemma107Idx) (tp : LcRunCropTracePtrs)
    {TD : List ℕ} (hTD : lcRunCropTraceDesc idx tp = TD) :
    ∃ hL : TD.length = 10,
    TD[0]'(by wr_omega) = tp.pGamG ∧ TD[2]'(by wr_omega) = (letterCrossCropDet idx).Ω_g.length := by
  subst hTD; exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
/-- Verification of `lcRunCropDoBand` (Stage 1 call 8) with explicit linear space and cost. -/
public theorem lcRunCropDoBand_meets {w : ℕ} {p : Program} {fn bandCall bandFinish : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropDoBand bandCall bandFinish))
    (hCall : Meets w p bandCall ((lcRunCropBandCallSpec w).withCost fun x _ =>
      lcRunCropBandCallCost x.1.cylEnc.length))
    (hFin : Meets w p bandFinish ((lcRunCropBandFinishSpec w).withCost fun x _ =>
      lcRunCropBandFinishCost x.1.T.map.F)) :
    Meets w p fn ((lcRunCropDoBandSpec w).withCost fun x _ => lcRunCropDoBandCost x.1.cylEnc.length) := by
  sep_enter ⟨idx, wp, tp⟩ with hf hwpFits htpFits hpCyl h2cyl hpOutMap hpSgG hpSgSites hpKV hpKE
    hpXs hpYs hpMCI0 hpMeta hpScr hw10
  obtain ⟨hF_le, _, hn_le, hm_le, _, _, _, _, _, _, _, _⟩ := lcRun_cylParts_size_bounds idx hf
  -- Call 1: `lcRunCropBandCall`
  sep_step from (idx, wp, tp)
  have hΓ_pos : 0 < Γ_g_fin.length := by assumption
  have hΓ_val : (letterCrossCropDet idx).Γ_gFlags = Γ_g_fin.map Fin.val := by assumption
  have hsideL : side.length = idx.T.map.F := by assumption
  have hsideIff : ∀ z : Fin idx.T.map.F, side.getD z.1 0 = 1 ↔ (letterCrossCropDet idx).sideOut_g.getD z.1 0 = 1 := by assumption
  have hM'_eq : concretePeelMap idx.T.map (idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag)
      (keptFlagsBySide idx.T.map.toMap side) = (letterCrossCropDet idx).M_out := by assumption
  have hOutO_eq : (letterCrossCropDet idx).outer_out =
      (oldToNewTable idx.T.map.toMap (letterCrossCropDet idx).sideOut_g).getD idx.T.outerFlag.1 0 := by assumption
  have hHoleO_eq : (letterCrossCropDet idx).hole_out =
      (oldToNewTable idx.T.map.toMap (letterCrossCropDet idx).sideOut_g).getD
        (let z0 := (letterCrossCropDet idx).Γ_gFlags.getD 0 0
         if (letterCrossCropDet idx).sideOut_g.getD z0 0 = 1 then idx.T.map.t2N z0 else z0) 0 := by assumption
  have hvInvL : vInv.length = idx.S.graph.n := by assumption
  have heInvL : eInv.length = idx.S.graph.m := by assumption
  have hvInvOk : ∀ v < idx.S.graph.n, (letterCrossCropDet idx).vMask_g.getD v 0 ≠ 0 →
      vInv.getD v 0 = (letterCrossCropDet idx).keptV.idxOf v := by assumption
  have heInvOk : ∀ e < idx.S.graph.m, (letterCrossCropDet idx).eMask_g.getD e 0 ≠ 0 →
      eInv.getD e 0 = (letterCrossCropDet idx).keptE.idxOf e := by assumption
  have hF'_le : (letterCrossCropDet idx).M_out.F ≤ idx.T.map.F := by assumption
  have hKV_le : (letterCrossCropDet idx).keptV.length ≤ idx.S.graph.n := by assumption
  have hKE_le : (letterCrossCropDet idx).keptE.length ≤ idx.S.graph.m := by assumption
  have hSg_encL : (letterCrossCropDet idx).S_g.graph.encode.length = 2 + 2 * (letterCrossCropDet idx).keptE.length := by assumption
  have hSg_sitesL : (letterCrossCropDet idx).S_g.sites.length = (letterCrossCropDet idx).Ω_g.length := by assumption
  have hXs_le : (letterCrossCropDet idx).X_sub.length ≤ (letterCrossCropDet idx).Ω_g.length := by assumption
  have hYs_le : (letterCrossCropDet idx).Y_sub.length ≤ (letterCrossCropDet idx).Ω_g.length := by assumption
  have hMCI_len : (letterCrossCropDet idx).mCI0.length = (letterCrossCropDet idx).keptV.length := by assumption
  have hOm_le : (letterCrossCropDet idx).Ω_g.length ≤ idx.cylEnc.length := by
    obtain ⟨_, h, _⟩ := lcRunCropDoBand_facts idx hf rfl; exact h
  generalize hD_eq : lcRunCropWorkDesc idx wp = D
  obtain ⟨hDL, hD3, _, _, hD6, _, hD23, hD24, hD25, hD26, _⟩ := lcRunCropDoBand_work_getElems idx wp hD_eq
  generalize hTD_eq : lcRunCropTraceDesc idx tp = TD
  obtain ⟨hTDL, hTD0, hTD2⟩ := lcRunCropDoBand_trace_getElems idx tp hTD_eq
  generalize hcr_eq : letterCrossCropDet idx = cr at *
  have hLinks : lcRunCropWorkDesc idx wp = D ∧ lcRunCropTraceDesc idx tp = TD ∧
      letterCrossCropDet idx = cr := ⟨hD_eq, hTD_eq, hcr_eq⟩
  clear hD_eq hTD_eq hcr_eq
  have hWorkUnp : lcRunCropWorkAssn idx wp = Assn.list wp.pWork D * lcCropCRestMap idx wp *
      Assn.list wp.pLb (tab idx.T.map.F idx.T.map.labN) *
      Assn.list wp.pPT2 (mapT2Table idx.T.map.toMap) * lcRunCropCellsAssn idx wp := by
    rw [← hLinks.1]; unfold lcRunCropWorkAssn lcRunCropMapAssn lcCropCRestMap; dsimp only; ac_rfl
  have hTraceUnp : lcRunCropTraceAssn idx tp = Assn.list tp.pTrace TD * lcCropCRestTrace cr tp *
      Assn.list tp.pGamG cr.Γ_gFlags := by
    unfold lcRunCropTraceAssn lcCropCRestTrace; rw [← hLinks.2.1, ← hLinks.2.2]; ac_rfl
  have hwpW : wp.pWork + 30 < 2 ^ w := hwpFits.1
  have htpT : tp.pTrace + 10 < 2 ^ w := htpFits.1
  have hwpLb : wp.pLb + idx.T.map.F < 2 ^ w := hwpFits.2.2.2.2.1
  have hwpPT2 : wp.pPT2 + idx.T.map.F < 2 ^ w := hwpFits.2.2.2.2.2.2.2.1
  have htpGam : tp.pGamG + cr.Γ_gFlags.length < 2 ^ w := by rw [← hLinks.2.2]; exact htpFits.2.1
  sep_apply hWorkUnp
  sep_apply hTraceUnp
  sep_step; rw [hD3]; sep_step; rw [hD6]; sep_step; rw [hD23]
  sep_step; rw [hD24]; sep_step; rw [hD25]; sep_step; rw [hD26]
  sep_step; rw [hTD0]; sep_step; rw [hTD2]
  dsimp only [lcRunCropBandScrSpace] at hpScr
  sep_step; sep_step; sep_step
  -- Call 2: `lcRunCropBandFinish`
  rw [← lcRun_oldToNewTable_congr hsideIff, ← lcRun_keptFlagsBySide_congr hsideIff]
  sep_step from (⟨idx, cr, side, Γ_g_fin⟩ : Σ idx : Lemma107Idx, LetterCrossCropDet × List ℕ × List (Fin idx.T.map.F))
  rw [lcRun_oldToNewTable_congr hsideIff]
  sep_apply hWorkUnp.symm
  sep_apply hTraceUnp.symm
  have hF'_ret : F' = cr.M_out.F := by assumption
  subst hF'_ret
  dsimp only [lcRunCropBandCallCost, lcRunCropBandFinishCost, lcRunCropDoBandCost]
  refine SE.ret ((EvalsTo.reg 13).congr_val rfl) rfl rfl ?_
  dsimp only [Spec.withCost, lcRunCropDoBandSpec]
  rw [hLinks.2.2]
  sep_exists pCyl, pOutMap, pSgG, pSgSites, pKeptV, pKeptE, pXsub, pYsub, pMCI0, pMeta, pScr,
    side, vInv, eInv
  simp only [Expr.size]; wr_omega

end DoBandProof

end MinorDecomp
