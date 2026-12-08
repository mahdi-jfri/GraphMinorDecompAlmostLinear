/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropCMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Band-Restriction Main Call (`BandAlgoLetterCrossRunCropC2`)

Implements and verifies `lcRunCropBandCall`, the first half of Stage 1 call 8:
reads workspace/trace pointers, allocates scratch sub-buffers inside `pScr`, calls
`bandCropMain`, discards internal scratch via `Assn.gc`, and exposes the live outputs
plus `(pKeptF, pLens, pMeta[0..3])` for `lcRunCropBandFinish` (`CropC1`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Scratch buffer size (in words) for `lcRunCropBandCall` and `lcRunCropDoBand` (holds `side`,
`oldToNew`, `vInv`, `eInv`, and all internal scratch arrays of `bandCropMain`). -/
def lcRunCropBandScrSpace (cylLen : ℕ) : ℕ := 10 * cylLen + 20

/-- Explicit linear time cost of `lcRunCropBandCall`. -/
def lcRunCropBandCallCost (cylLen : ℕ) : ℕ := 4600 * cylLen + 2000

/-- First half of Stage 1 call 8: runs `bandCropMain` on `(wp, tp)` and returns `F'`, leaving
the live outputs plus `pKeptF`, `pLens`, and `pMeta[0..3]` for `lcRunCropBandFinish`. -/
wram_def lcRunCropBandCall (bandCrop : ℕ)
    (pCyl, pWork, pTrace, pOutMap, pSgG, pSgSites, pKeptV, pKeptE, pXsub, pYsub, pMCI0, pMeta, pScr) {
  pPT0 := mem[pWork + 4]
  pPT1 := mem[pWork + 5]
  pPT2 := mem[pWork + 6]
  pPLab := mem[pWork + 7]
  n := mem[pWork + 23]
  m := mem[pWork + 24]
  F := mem[pWork + 25]
  outerF := mem[pWork + 26]
  sG := mem[pWork + 29]
  pGamG := mem[pTrace]
  pOmG := mem[pTrace + 1]
  omLen := mem[pTrace + 2]
  pVMask := mem[pTrace + 3]
  pEMask := mem[pTrace + 4]
  pExt := mem[pTrace + 7]
  pMCI0Old := mem[pTrace + 8]
  x0 := mem[pExt]
  xLast := mem[pExt + 1]
  yFirst := mem[pExt + 2]
  yLast := mem[pExt + 3]
  pOTN := pScr + 2 * F
  pVInv := pOTN + F
  pEInv := pVInv + n
  pOnC := pEInv + m
  pCycA := pOnC + F
  pKeptF := pCycA + omLen
  pNLabScr := pKeptF + F
  pRotBuf := pNLabScr + F
  pLens := pRotBuf + omLen
  F' := bandCrop(pPT0, pPT1, pPT2, pPLab, F, pGamG, omLen, outerF,
    pOnC, pScr, pCycA, pKeptF, pOTN, pOutMap, pOutMap + F, pOutMap + 2 * F, pNLabScr,
    pCyl + sG, n, m, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pSgG,
    pOmG, omLen, pSgSites, x0, xLast, yFirst, yLast, pRotBuf, pXsub, pYsub, pLens,
    pMCI0Old, pMCI0, pMeta)
  return F'
}

/-- Specification of `lcRunCropBandCall`. -/
noncomputable def lcRunCropBandCallSpec (w : ℕ) :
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
      (side : List ℕ) (vInv : List ℕ) (eInv : List ℕ) (Γ_g_fin : List (Fin M.F)),
      let pKeptF := pScr + 4 * M.F + G.n + G.m + cr.Ω_g.length
      let pLens := pKeptF + 2 * M.F + cr.Ω_g.length
      ⌜args = [pCyl, wp.pWork, tp.pTrace, pOutMap, pSgG, pSgSites, pKeptV, pKeptE,
               pXsub, pYsub, pMCI0, pMeta, pScr] ∧
        ret = cr.M_out.F ∧
        0 < Γ_g_fin.length ∧ cr.Γ_gFlags = Γ_g_fin.map Fin.val ∧
        side.length = M.F ∧
        (∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ cr.sideOut_g.getD z.1 0 = 1) ∧
        concretePeelMap M (M.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag)
          (keptFlagsBySide M.toMap side) = cr.M_out ∧
        cr.outer_out = (oldToNewTable M.toMap cr.sideOut_g).getD idx.T.outerFlag.1 0 ∧
        cr.hole_out = (oldToNewTable M.toMap cr.sideOut_g).getD
          (let z0 := cr.Γ_gFlags.getD 0 0; if cr.sideOut_g.getD z0 0 = 1 then M.t2N z0 else z0) 0 ∧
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
      Assn.free (pOutMap + 3 * M.F) M.F *
      Assn.list pSgG cr.S_g.graph.encode *
      Assn.list pSgSites cr.S_g.sites *
      Assn.list pKeptV cr.keptV * Assn.list pKeptE cr.keptE *
      Assn.list pXsub cr.X_sub * Assn.list pYsub cr.Y_sub *
      Assn.list pMCI0 cr.mCI0 *
      Assn.list pMeta [cr.M_out.F, cr.S_g.graph.n, cr.S_g.graph.m, cr.S_g.graph.encode.length] *
      Assn.free (pMeta + 4) 4 *
      Assn.list pScr side *
      Assn.list (pScr + 2 * M.F) (oldToNewTable M.toMap cr.sideOut_g) *
      Assn.list (pScr + 3 * M.F) vInv *
      Assn.list (pScr + 3 * M.F + G.n) eInv *
      Assn.list pKeptF ((keptFlagsBySide M.toMap cr.sideOut_g).map Fin.val) *
      Assn.list pLens [cr.X_sub.length, cr.Y_sub.length] * Assn.gc

end

private instance lcRunCropC2_affine_block {a n : ℕ} : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_block a n⟩

private def lcCropC2RestMap (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs) : Assn :=
  Assn.list wp.pT0 (tab idx.T.map.F idx.T.map.t0N) *
  Assn.list wp.pT1 (tab idx.T.map.F idx.T.map.t1N) *
  Assn.list wp.pT2 (tab idx.T.map.F idx.T.map.t2N) *
  Assn.list wp.pLb (tab idx.T.map.F idx.T.map.labN) *
  Assn.list wp.pNodeMask (lcNodeMaskDet idx.T.map idx.S.graph.n)

private def lcCropC2RestTrace (cr : LetterCrossCropDet) (tp : LcRunCropTracePtrs) : Assn :=
  Assn.list tp.pBX0 cr.bX0 * Assn.list tp.pBY0 cr.bY0

section BandCallProof

attribute [local irreducible] letterCrossCropDet cylParts encParts Lemma107Idx.cylEnc
  TracedMap.fullTrace lcSideMaskDet lcChordTabDet lcEdgeCellTabDet lcNodeMaskDet
  cropOuterMapDet concretePeelMap compactSocietyDet ascCompactList pullVertMask
  cropBanksDet oldToNewTable keptFlagsBySide alignCycleBySideDet lcOrientDir
  lcCropC2RestMap lcCropC2RestTrace

private lemma lcRunCropBandCall_trace_getElems (idx : Lemma107Idx) (tp : LcRunCropTracePtrs)
    {TD : List ℕ} (hTD : lcRunCropTraceDesc idx tp = TD) :
    ∃ hL : TD.length = 10,
    TD[0]'(by wr_omega) = tp.pGamG ∧ TD[1]'(by wr_omega) = tp.pOmG ∧
    TD[2]'(by wr_omega) = (letterCrossCropDet idx).Ω_g.length ∧
    TD[3]'(by wr_omega) = tp.pVMask ∧ TD[4]'(by wr_omega) = tp.pEMask ∧
    TD[7]'(by wr_omega) = tp.pExt ∧ TD[8]'(by wr_omega) = tp.pMCI0Old := by
  subst hTD; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1200000 in
/-- Verification of `lcRunCropBandCall` with explicit linear space and cost. -/
public theorem lcRunCropBandCall_meets {w : ℕ} {p : Program} {fn bandCrop : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropBandCall bandCrop))
    (hBC : Meets w p bandCrop ((bandCropSpec w).withCost fun x _ => bandCropCost x)) :
    Meets w p fn ((lcRunCropBandCallSpec w).withCost fun x _ => lcRunCropBandCallCost x.1.cylEnc.length) := by
  sep_enter ⟨idx, wp, tp⟩ with hf hwpFits htpFits hpCyl h2cyl hpOutMap hpSgG hpSgSites hpKV hpKE
    hpXs hpYs hpMCI0 hpMeta hpScr hw10
  obtain ⟨hF_le, _, hn_le, hm_le, _, _, _, _, _, _, _, _⟩ := lcRun_cylParts_size_bounds idx hf
  have hGenc_len : idx.S.graph.encode.length = 2 + 2 * idx.S.graph.m := lcRun_graph_encode_len idx.S.graph
  obtain ⟨hsG_le, hsplitG⟩ := lcRunCropDoBand_splitG idx pCyl
  generalize hsG_eq : partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 1 = sGv at hsG_le hsplitG
  generalize hE_eq : idx.cylEnc = E at *
  dsimp only [lcRunCropBandScrSpace] at hpScr
  generalize hD_eq : lcRunCropWorkDesc idx wp = D
  obtain ⟨hDL, _, hD4, hD5, hD6, hD7, hD23, hD24, hD25, hD26, hD29⟩ :=
    lcRunCropDoBand_work_getElems idx wp hD_eq
  rw [hsG_eq] at hD29
  generalize hTD_eq : lcRunCropTraceDesc idx tp = TD
  obtain ⟨hTDL, hTD0, hTD1, hTD2, hTD3, hTD4, hTD7, hTD8⟩ :=
    lcRunCropBandCall_trace_getElems idx tp hTD_eq
  generalize hcr_eq : letterCrossCropDet idx = cr at *
  obtain ⟨Γ_g_fin, hΓ_len_le, hΓ_len_eq, hCyc, hΓ_pos, hΓ_val, hSideOut_eq, hvML, heML, hmciL,
    hMout_eq, hSg_eq, hKV_eq, hKE_eq, hmci_eq, hXsub_eq, hYsub_eq, hOutO_eq, hHoleO_eq,
    hkeptE_ok, hOm_ok, hBanks_ok, hSg_n, hSg_m, hSg_encL, hSg_sitesL, hKV_le, hKE_le,
    hXsub_le, hYsub_le, hmci0_len, hx0_lt_n, hxL_lt_n, hyF_lt_n, hyL_lt_n⟩ :=
    lcRunCropDoBand_facts idx hf hcr_eq
  rw [hE_eq] at hΓ_len_le
  have hLinks : idx.cylEnc = E ∧ lcRunCropWorkDesc idx wp = D ∧
      lcRunCropTraceDesc idx tp = TD ∧ letterCrossCropDet idx = cr ∧
      partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 1 = sGv :=
    ⟨hE_eq, hD_eq, hTD_eq, hcr_eq, hsG_eq⟩
  clear hE_eq hD_eq hTD_eq hcr_eq hsG_eq
  have hwpW : wp.pWork + 30 < 2 ^ w := hwpFits.1
  have htpT : tp.pTrace + 10 < 2 ^ w := htpFits.1
  have htpE : tp.pExt + 4 < 2 ^ w := htpFits.2.2.2.2.2.2.2.1
  -- Unpack only touched map/trace atoms (keep untouched atoms as opaque irreducible defs)
  have hWorkUnp : lcRunCropWorkAssn idx wp = Assn.list wp.pWork D * lcCropC2RestMap idx wp *
      Assn.list wp.pPT0 (mapT0Table idx.T.map.toMap) * Assn.list wp.pPT1 (mapT1Table idx.T.map.toMap) *
      Assn.list wp.pPT2 (mapT2Table idx.T.map.toMap) * Assn.list wp.pPLab (nodeMapLabTable idx.T.map) *
      lcRunCropCellsAssn idx wp := by
    rw [← hLinks.2.1]; unfold lcRunCropWorkAssn lcRunCropMapAssn lcCropC2RestMap; dsimp only; ac_rfl
  have hTraceUnp : lcRunCropTraceAssn idx tp = Assn.list tp.pTrace TD * lcCropC2RestTrace cr tp *
      Assn.list tp.pGamG cr.Γ_gFlags * Assn.list tp.pOmG cr.Ω_g *
      Assn.list tp.pVMask cr.vMask_g * Assn.list tp.pEMask cr.eMask_g *
      Assn.list tp.pExt [cr.x0, cr.xLast, cr.yFirst, cr.yLast] * Assn.list tp.pMCI0Old cr.mCI0Old := by
    unfold lcRunCropTraceAssn lcCropC2RestTrace; rw [← hLinks.2.2.1, ← hLinks.2.2.2.1]; ac_rfl
  sep_apply hWorkUnp
  sep_apply hTraceUnp
  sep_step; rw [hD4]; sep_step; rw [hD5]; sep_step; rw [hD6]; sep_step; rw [hD7]
  sep_step; rw [hD23]; sep_step; rw [hD24]; sep_step; rw [hD25]; sep_step; rw [hD26]; sep_step; rw [hD29]
  sep_step; rw [hTD0]; sep_step; rw [hTD1]; sep_step; rw [hTD2]; sep_step; rw [hTD3]
  sep_step; rw [hTD4]; sep_step; rw [hTD7]; sep_step; rw [hTD8]
  sep_step; have hx0' : x0 = cr.x0 := by simpa using hx0
  subst hx0'
  sep_step; have hxL' : xLast = cr.xLast := by simpa using hxLast
  subst hxL'
  sep_step; have hyF' : yFirst = cr.yFirst := by simpa using hyFirst
  subst hyF'
  sep_step; have hyL' : yLast = cr.yLast := by simpa using hyLast
  subst hyL'
  clear hD4 hD5 hD6 hD7 hD23 hD24 hD25 hD26 hD29 hTD0 hTD1 hTD2 hTD3 hTD4 hTD7 hTD8
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  let Fv := idx.T.map.F; let nv := idx.S.graph.n; let mv := idx.S.graph.m; let omL := cr.Ω_g.length
  have hOutMap_sp : Assn.free pOutMap (4 * Fv) =
      Assn.free pOutMap Fv * Assn.free (pOutMap + Fv) Fv *
      Assn.free (pOutMap + 2 * Fv) Fv * Assn.free (pOutMap + 3 * Fv) Fv := by
    have h4 : 4 * Fv = Fv + Fv + Fv + Fv := by wr_omega
    rw [h4]; simp only [Assn.free_add']
    repeat apply congrArg₂ (· * ·)
    all_goals first | rfl | (congr 1; wr_omega)
  sep_apply hOutMap_sp
  sep_apply (lcRun_free_split pMeta 4 8 (by wr_omega))
  have hscr_sz : (Fv + Fv) + Fv + nv + mv + Fv + omL + Fv + Fv + omL + 2 ≤
      lcRunCropBandScrSpace E.length := by
    dsimp only [lcRunCropBandScrSpace, Fv, nv, mv, omL]; wr_omega
  sep_apply (lcRun_free_split pScr ((Fv + Fv) + Fv + nv + mv + Fv + omL + Fv + Fv + omL + 2)
    (lcRunCropBandScrSpace E.length) hscr_sz)
  have hScr_sp : Assn.free pScr ((Fv + Fv) + Fv + nv + mv + Fv + omL + Fv + Fv + omL + 2) =
      Assn.free pScr (Fv + Fv) * Assn.free pOTN Fv * Assn.free pVInv nv * Assn.free pEInv mv *
      Assn.free pOnC Fv * Assn.free pCycA omL * Assn.free pKeptF Fv * Assn.free pNLabScr Fv *
      Assn.free pRotBuf omL * Assn.free pLens 2 := by
    have h2f : Fv + Fv = 2 * Fv := by wr_omega
    rw [h2f]; simp only [Assn.free_add']
    repeat apply congrArg₂ (· * ·)
    all_goals first | rfl | (congr 1; dsimp only [Fv, nv, mv, omL]; wr_omega)
  sep_apply hScr_sp
  sep_apply (lcRunCropC_free_to_tank pScr (Fv + Fv))
  sep_apply hsplitG
  -- Call `bandCropMain`
  obtain ⟨_, _, _, _, _, hwpPT0, hwpPT1, hwpPT2, hwpPLab, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hwpFits
  obtain ⟨_, htpGam, htpOm, htpVM, htpEM, _, _, _, htpMCI⟩ := htpFits
  rw [hLinks.2.2.2.1] at htpGam htpOm
  have htpGam' : tp.pGamG + Γ_g_fin.length < 2 ^ w := by
    rw [hΓ_val, List.length_map] at htpGam; exact htpGam
  sep_apply (congrArg (Assn.list tp.pGamG) hΓ_val)
  sep_apply (show Assn.free pCycA omL = Assn.free pCycA Γ_g_fin.length by rw [hΓ_len_eq])
  have hM_val : idx.T.map.IsValid := hf.hM_val
  have hM_eul : idx.T.map.eulerChar = 2 := hf.hM_chi
  have hbc_x0 : cr.x0 < 2 ^ w := by wr_omega
  have hbc_xL : cr.xLast < 2 ^ w := by wr_omega
  have hbc_yF : cr.yFirst < 2 ^ w := by wr_omega
  have hbc_yL : cr.yLast < 2 ^ w := by wr_omega
  have hbc_keptE : ∀ e ∈ ascCompactList idx.S.graph.m cr.eMask_g, ∃ h : e < idx.S.graph.m,
      (idx.S.graph.edge ⟨e, h⟩).1 < idx.S.graph.n ∧ (idx.S.graph.edge ⟨e, h⟩).2 < idx.S.graph.n ∧
      cr.vMask_g.getD (idx.S.graph.edge ⟨e, h⟩).1 0 ≠ 0 ∧
      cr.vMask_g.getD (idx.S.graph.edge ⟨e, h⟩).2 0 ≠ 0 := by rw [← hKE_eq]; exact hkeptE_ok
  sep_step from ({
    M := idx.T.map, Γ := Γ_g_fin, f_side := idx.T.outerFlag, rTank := 0,
    G := idx.S.graph, vMask := cr.vMask_g, eMask := cr.eMask_g,
    Ω := cr.Ω_g, x0 := cr.x0, xLast := cr.xLast, yFirst := cr.yFirst, yLast := cr.yLast,
    mCI0Old := cr.mCI0Old
  } : BandCropInput)
  have hsideL : side.length = idx.T.map.F := by assumption
  have hsideIff : ∀ z : Fin idx.T.map.F, side.getD z.1 0 = 1 ↔ idx.T.map.toMap.SameFaceSide Γ_g_fin idx.T.outerFlag z := by assumption
  have hvInvL : vInv.length = idx.S.graph.n := by assumption
  have heInvL : eInv.length = idx.S.graph.m := by assumption
  have hvInvOk : ∀ v < idx.S.graph.n, cr.vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = (ascCompactList idx.S.graph.n cr.vMask_g).idxOf v := by assumption
  have heInvOk : ∀ e < idx.S.graph.m, cr.eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = (ascCompactList idx.S.graph.m cr.eMask_g).idxOf e := by assumption
  have hside_iff_cr : ∀ z : Fin idx.T.map.F, side.getD z.1 0 = 1 ↔ cr.sideOut_g.getD z.1 0 = 1 := by
    intro z; rw [hsideIff z, hSideOut_eq]; exact (lcRun_sideMask_eq_one _ _ _ z).symm
  have hM'_eq : concretePeelMap idx.T.map (idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag)
      (keptFlagsBySide idx.T.map.toMap side) = cr.M_out := by
    rw [hMout_eq, hSideOut_eq]; exact lcRun_cropOuterMap_eq hsideIff
  have hF'_le : cr.M_out.F ≤ Fv := by
    rw [← hM'_eq, lcRun_concretePeelMap_F]; exact lcRun_keptFlags_len_le idx.T.map.toMap side
  have hF'_ret : F' = cr.M_out.F := by rw [hF', hM'_eq]
  subst hF'_ret
  have hvInvOk' : ∀ v < idx.S.graph.n, cr.vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = cr.keptV.idxOf v := by
    rw [hKV_eq]; exact hvInvOk
  have heInvOk' : ∀ e < idx.S.graph.m, cr.eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = cr.keptE.idxOf e := by
    rw [hKE_eq]; exact heInvOk
  have hpOTN_eq : pOTN = pScr + 2 * idx.T.map.F := by wr_omega
  have hpVInv_eq : pVInv = pScr + 3 * idx.T.map.F := by wr_omega
  have hpEInv_eq : pEInv = pScr + 3 * idx.T.map.F + idx.S.graph.n := by wr_omega
  have hpKeptF_eq : pKeptF = pScr + 4 * idx.T.map.F + idx.S.graph.n + idx.S.graph.m + cr.Ω_g.length := by wr_omega
  have hpLens_eq : pLens = (pScr + 4 * idx.T.map.F + idx.S.graph.n + idx.S.graph.m + cr.Ω_g.length) +
      2 * idx.T.map.F + cr.Ω_g.length := by wr_omega
  -- Rewrite all outputs + pointers to exact syntactic matches with `post`
  rw [hM'_eq, ← hSg_eq, ← hKV_eq, ← hKE_eq, ← hXsub_eq, ← hYsub_eq, ← hmci_eq, ← hΓ_val,
    ← hSg_encL, ← hSg_n, ← hSg_m,
    hpOTN_eq, hpVInv_eq, hpEInv_eq, hpKeptF_eq, hpLens_eq,
    lcRun_oldToNewTable_congr hside_iff_cr, lcRun_keptFlagsBySide_congr hside_iff_cr]
  sep_apply (lcRunCropC_tank_zero (pScr + (Fv + Fv)))
  sep_apply hsplitG.symm
  sep_apply hWorkUnp.symm
  sep_apply hTraceUnp.symm
  -- Clear dead hypotheses so `sep_omega` runs instantaneously on `return F'`
  clear hf hwpW htpT htpE hGenc_len hsG_le hsplitG hx0 hxLast hyFirst hyLast hTDL hWorkUnp hTraceUnp
    hOutMap_sp hscr_sz hScr_sp hwpPT0 hwpPT1 hwpPT2 hwpPLab htpGam htpOm htpVM htpEM htpMCI
    hM_val hM_eul hbc_x0 hbc_xL hbc_yF hbc_yL hbc_keptE hkeptE_ok hOm_ok hBanks_ok
    hCyc hSideOut_eq hvML heML hmciL hMout_eq hSg_eq hKV_eq hKE_eq hmci_eq hXsub_eq hYsub_eq
    hx0_lt_n hxL_lt_n hyF_lt_n hyL_lt_n hsideIff hvInvOk heInvOk hSg_n hSg_m
    hpCyl h2cyl hpOutMap hpSgG hpSgSites hpKV hpKE hpXs hpYs hpMCI0 hpMeta hpScr hw10
    hpOTN hpVInv hpEInv hpOnC hpCycA hpKeptF hpNLabScr hpRotBuf hpLens
    hpOTN_eq hpVInv_eq hpEInv_eq hpKeptF_eq hpLens_eq hF'
  dsimp only [bandCropCost, peelMapSideCost, peelMapScanCost, peelMapBuildCost,
    markCycleFlagsCost, traceSideScanCost, alignCycleBySideCost, collectKeptFlagsCost,
    copyPeeledTablesCost, rewirePeelT1Cost, cropAscCompactCost, cropCompactGraphCost,
    cropMapIdxSliceCost, cropExtractBanksCost, cropPullVertMaskCost, lcRunCropBandCallCost,
    Fv, nv, mv, omL]
  refine SE.ret ((EvalsTo.reg 42).congr_val rfl) rfl rfl ?_
  dsimp only [Spec.withCost, lcRunCropBandCallSpec]
  rw [hLinks.1, hLinks.2.2.2.1]
  clear hLinks
  sep_exists pCyl, pOutMap, pSgG, pSgSites, pKeptV, pKeptE, pXsub, pYsub, pMCI0, pMeta, pScr,
    side, vInv, eInv, Γ_g_fin
  simp only [Expr.size]; wr_omega

end BandCallProof

end MinorDecomp
