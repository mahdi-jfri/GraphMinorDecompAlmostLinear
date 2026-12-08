/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropD
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Tail Driver (`BandAlgoLetterCrossRunCropE`)

Implements and verifies `lcRunCropTail`: given the Stage 1 work and trace tables produced by
`lcRunCropInit` and `lcRunCropTrace`, carves the output/scratch heap layout, invokes
`lcRunCropDoBand`, `lcRunCropDoPostA`, `lcRunCropDoPostB`, and `lcRunCropWriteDesc`, and
delivers `lcRunCropTabs idx crPt` with `crPt.pDesc = hp` and `crPt.Fits idx w`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Free heap space (words from `hp2`) needed by `lcRunCropTail`. -/
def lcRunCropTailSpace (cylLen linkLen : ℕ) : ℕ :=
  lcRunCropSpace cylLen linkLen - 46 - lcRunCropInitSpace cylLen - lcRunCropTraceSpace cylLen

/-- Explicit linear time cost of `lcRunCropTail`. -/
def lcRunCropTailCost (cylLen linkLen : ℕ) : ℕ :=
  lcRunCropDoBandCost cylLen + lcRunCropDoPostACost cylLen linkLen +
    lcRunCropDoPostBCost cylLen + lcRunCropWriteDescCost + 300

/-- Second half of Stage 1 (`lcRunCrop`): carves the output/scratch buffers starting at `hp2`,
invokes `cropDoBand`, `cropDoPostA`, `cropDoPostB`, and `cropWriteDesc`, and returns `cur`. -/
wram_def lcRunCropTail (cropDoBand cropDoPostA cropDoPostB cropWriteDesc : ℕ)
    (pCyl, cylLen, pLink, linkLen, g, r0, r, hp, hp1, hp2) {
  nc := mem[hp + 46 + 22]
  n := mem[hp + 46 + 23]
  m := mem[hp + 46 + 24]
  F := mem[hp + 46 + 25]
  rCap := mem[hp + 46 + 28]
  omLen := mem[hp1 + 2]
  stVr0 := mem[pCyl + 1 + 9 + r0]
  enVr0 := mem[pCyl + 1 + 9 + r0 + 1]
  lenR0 := enVr0 - stVr0
  pOutCells := hp2 + 4 * F
  pSgG := pOutCells + 2 * nc + 3 * (rCap + nc + 1)
  pSgSites := pSgG + 2 + 2 * m
  pR0Verts := pSgSites + omLen
  pKeptV := pR0Verts + lenR0
  pXsub := pKeptV + n + m
  pPcrop := pXsub + 2 * omLen
  pMeta := pPcrop + linkLen + n
  pScr := pMeta + 14
  cur := pScr + 10 * cylLen + 20
  t := cropDoBand(pCyl, hp + 46, hp1, hp2, pSgG, pSgSites, pKeptV, pKeptV + n,
    pXsub, pXsub + omLen, pPcrop + linkLen, pMeta, pScr)
  pcLen := cropDoPostA(pCyl, pLink, r0, r, hp1, pScr + 3 * F, pScr + 3 * F + n, pR0Verts, pPcrop)
  t := cropDoPostB(hp + 46, pScr, pScr + 2 * F, pOutCells, lenR0, pcLen, pMeta + 8)
  t := cropWriteDesc(g, hp + 46, hp1, pMeta, pMeta + 8, hp2, pOutCells,
    pSgG, pSgSites, pR0Verts, pKeptV, pKeptV + n, pXsub, pXsub + omLen, pPcrop, pPcrop + linkLen, hp)
  return cur
}

/-- Specification of `lcRunCropTail`. -/
noncomputable def lcRunCropTailSpec (w : ℕ) :
    Spec (Lemma107Idx × LcRunInputPtrs × LcRunCropWorkPtrs × LcRunCropTracePtrs × ℕ) where
  pre := fun (idx, inPt, wp, tp, rem) args =>
    ⨆ (hp : ℕ) (hp2 : ℕ),
      ⌜args = [inPt.cylPtr, idx.cylEnc.length, inPt.linkPtr, idx.linkEnc.length,
               idx.c + Wall.lemma106L idx.p + 1, idx.c + 1, idx.r, hp, tp.pTrace, hp2] ∧
        LcRunCropFacts idx ∧ inPt.Fits idx w ∧
        wp.pWork = hp + 46 ∧ wp.Fits idx w ∧ tp.Fits idx w ∧
        hp2 ≤ hp + 46 + lcRunCropInitSpace idx.cylEnc.length + lcRunCropTraceSpace idx.cylEnc.length ∧
        hp + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length + rem < 2 ^ w ∧
        idx.cylEnc.length + idx.cylEnc.length < 2 ^ w ∧
        9 + 2 * idx.s + 2 * idx.r + 2 < 2 ^ w ∧ 46 < 2 ^ w⌝ *
      Assn.list inPt.cylPtr idx.cylEnc *
      Assn.list inPt.linkPtr idx.linkEnc *
      Assn.list inPt.gapPtr idx.gapEnc *
      Assn.free hp 46 *
      lcRunCropWorkAssn idx wp *
      lcRunCropTraceAssn idx tp *
      Assn.free hp2 (lcRunCropTailSpace idx.cylEnc.length idx.linkEnc.length + rem)
  post := fun (idx, inPt, _wp, tp, rem) args newHp =>
    ⨆ (hp : ℕ) (hp2 : ℕ) (crPt : LcRunCropPtrs),
      ⌜args = [inPt.cylPtr, idx.cylEnc.length, inPt.linkPtr, idx.linkEnc.length,
               idx.c + Wall.lemma106L idx.p + 1, idx.c + 1, idx.r, hp, tp.pTrace, hp2] ∧
        crPt.pDesc = hp ∧ crPt.Fits idx w ∧
        newHp ≤ hp + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length⌝ *
      lcRunInputTabs idx inPt *
      lcRunCropTabs idx crPt *
      Assn.free newHp rem * Assn.gc

end

private lemma lcRunCropTail_work_getElems (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs)
    {D : List ℕ} (hD : lcRunCropWorkDesc idx wp = D) :
    ∃ hL : D.length = 30,
    D[22]'(by wr_omega) = idx.R.cells.length ∧ D[23]'(by wr_omega) = idx.S.graph.n ∧
    D[24]'(by wr_omega) = idx.S.graph.m ∧ D[25]'(by wr_omega) = idx.T.map.F ∧
    D[28]'(by wr_omega) = idx.R.encode.length := by
  subst hD; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma lcRunCropTail_setup_facts (idx : Lemma107Idx) (hf : LcRunCropFacts idx) :
    let r0f : Fin idx.s := ⟨idx.c + 1, hf.hr0_lt⟩
    idx.c + 1 + 11 < idx.cylEnc.length ∧
    idx.cylEnc.getD (idx.c + 1 + 10) 0 =
      partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (9 + (idx.c + 1)) ∧
    idx.cylEnc.getD (idx.c + 1 + 11) 0 =
      partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (9 + (idx.c + 1)) +
        (idx.C r0f).verts.length ∧
    (letterCrossCropDet idx).Ω_g.length ≤ idx.cylEnc.length ∧
    (letterCrossCropDet idx).g = idx.c + Wall.lemma106L idx.p + 1 := by
  intro r0f
  have hr0_lt := hf.hr0_lt
  have hlen_ls := lcRun_cylParts_len idx
  have hringV := lcRun_cylParts_getD_ringV idx hr0_lt
  have hlen_enc : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).length < idx.cylEnc.length := by
    show _ < (encParts _).length; rw [encParts_length]; wr_omega
  have hstV := encParts_getD_start (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (i := 9 + (idx.c + 1)) (by wr_omega)
  have henV := encParts_getD_start (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (i := 9 + (idx.c + 1) + 1) (by wr_omega)
  have hsucc := partStart_succ (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (i := 9 + (idx.c + 1)) (by wr_omega)
  rw [hringV] at hsucc
  have hOm_le : (letterCrossCropDet idx).Ω_g.length ≤ idx.cylEnc.length := by
    have hg_lt := hf.hg_lt
    have h1 := lcRun_ring_len_le_enc idx hg_lt
    have hFg : (idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩)
        (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩)).length ≤
        (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩).verts.length := by
      rw [idx.T.fullTrace_length]; unfold Rendition.cycleNodes; exact List.length_filter_le _ _
    have hΩL : (letterCrossCropDet idx).Ω_g.length = (idx.T.fullTrace idx.hR
        (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩)
        (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩)).length := by
      rw [hf.hRawG_eq.2.2.2.2.1]; simp only [List.length_map, alignCycleBySideDet, lcOrientDir]
      split_ifs <;> simp [Map.reverseCycle]
    wr_omega
  refine ⟨by wr_omega, ?_, ?_, hOm_le, rfl⟩
  · show (encParts _).getD _ 0 = _; rw [show idx.c + 1 + 10 = 9 + (idx.c + 1) + 1 by wr_omega]; exact hstV
  · show (encParts _).getD _ 0 = _; rw [show idx.c + 1 + 11 = 9 + (idx.c + 1) + 1 + 1 by wr_omega, henV, hsucc]

private theorem lcRunCropTail_fits_helper {idx : Lemma107Idx} {tp : LcRunCropTracePtrs}
    {w hp hp2 Elen Llen rem pOutCells pSgG pSgSites pR0Verts pKeptV pXsub pPcrop pMeta cur : ℕ}
    (hhp : hp + (160 * Elen + 2 * Llen + 200) + rem < 2 ^ w)
    (hhp2_le : hp2 ≤ hp + 46 + (35 * Elen + 50) + (28 * Elen + 50))
    (htpFits : tp.Fits idx w)
    (hF : idx.T.map.F ≤ Elen) (hR : idx.R.encode.length ≤ Elen)
    (hn : idx.S.graph.n ≤ Elen) (hm : idx.S.graph.m ≤ Elen) (hnc : idx.R.cells.length ≤ Elen)
    (hOm : (letterCrossCropDet idx).Ω_g.length ≤ Elen)
    (hr0 : (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0) ≤ Elen)
    (hF' : (letterCrossCropDet idx).M_out.F ≤ idx.T.map.F)
    (hKV : (letterCrossCropDet idx).keptV.length ≤ idx.S.graph.n)
    (hKE : (letterCrossCropDet idx).keptE.length ≤ idx.S.graph.m)
    (hSgE : (letterCrossCropDet idx).S_g.graph.encode.length = 2 + 2 * (letterCrossCropDet idx).keptE.length)
    (hSgS : (letterCrossCropDet idx).S_g.sites.length = (letterCrossCropDet idx).Ω_g.length)
    (hXs : (letterCrossCropDet idx).X_sub.length ≤ (letterCrossCropDet idx).Ω_g.length)
    (hYs : (letterCrossCropDet idx).Y_sub.length ≤ (letterCrossCropDet idx).Ω_g.length)
    (hMCI : (letterCrossCropDet idx).mCI0.length = (letterCrossCropDet idx).keptV.length)
    (hOc : (letterCrossCropDet idx).outerCells.length ≤ idx.R.cells.length)
    (hOp : ((letterCrossCropDet idx).outerCells.map Cell.ports).flatten.length ≤ idx.R.encode.length)
    (hOv : ((letterCrossCropDet idx).outerCells.map Cell.verts).flatten.length ≤ idx.R.encode.length)
    (hOe : ((letterCrossCropDet idx).outerCells.map Cell.edges).flatten.length ≤ idx.R.encode.length)
    (hPc : (letterCrossCropDet idx).P_crop.encode.length ≤ Llen)
    (hpOC : pOutCells = hp2 + 4 * idx.T.map.F)
    (hpSgG : pSgG = pOutCells + 2 * idx.R.cells.length + 3 * (idx.R.encode.length + idx.R.cells.length + 1))
    (hpSgS : pSgSites = pSgG + 2 + 2 * idx.S.graph.m)
    (hpR0 : pR0Verts = pSgSites + (letterCrossCropDet idx).Ω_g.length)
    (hpKV : pKeptV = pR0Verts + (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0))
    (hpXs : pXsub = pKeptV + idx.S.graph.n + idx.S.graph.m)
    (hpPc : pPcrop = pXsub + 2 * (letterCrossCropDet idx).Ω_g.length)
    (hpMeta : pMeta = pPcrop + Llen + idx.S.graph.n)
    (hcur : cur = (pMeta + 14) + 10 * Elen + 20) :
    let nc := idx.R.cells.length; let rCap := idx.R.encode.length; let F := idx.T.map.F
    let qPF := pOutCells + 2 * nc
    let qVF := qPF + rCap + nc + 1
    let qEF := qVF + rCap + nc + 1
    LcRunCropPtrs.Fits idx
      { pDesc := hp, pOmG := tp.pOmG, pVMask := tp.pVMask, pEMask := tp.pEMask,
        pOutT0 := hp2, pOutT1 := hp2 + F, pOutT2 := hp2 + 2 * F, pOutLb := hp2 + 3 * F,
        pOutFace := pOutCells, pOutNp := pOutCells + nc,
        pOutPF := qPF, pOutPO := qPF + rCap,
        pOutVF := qVF, pOutVO := qVF + rCap,
        pOutEF := qEF, pOutEO := qEF + rCap,
        pSgG := pSgG, pSgSites := pSgSites, pR0Verts := pR0Verts,
        pKeptV := pKeptV, pKeptE := pKeptV + idx.S.graph.n,
        pBX0 := tp.pBX0, pBY0 := tp.pBY0,
        pXsub := pXsub, pYsub := pXsub + (letterCrossCropDet idx).Ω_g.length,
        pPcrop := pPcrop, pMCI0 := pPcrop + Llen } w := by
  obtain ⟨_, _, htpOm, htpVM, htpEM, htpBX, htpBY, _, _⟩ := htpFits
  dsimp only [LcRunCropPtrs.Fits]
  -- bound each carved pointer linearly in `hp`, `Elen`, and `Llen`
  have h1 : hp2 ≤ hp + 63 * Elen + 146 := by clear * - hhp2_le; wr_omega
  have h2 : pOutCells ≤ hp + 67 * Elen + 146 := by clear * - h1 hpOC hF; wr_omega
  have h3 : pSgG ≤ hp + 75 * Elen + 149 := by clear * - h2 hpSgG hnc hR; wr_omega
  have h4 : pSgSites ≤ hp + 77 * Elen + 151 := by clear * - h3 hpSgS hm; wr_omega
  have h5 : pR0Verts ≤ hp + 78 * Elen + 151 := by clear * - h4 hpR0 hOm; wr_omega
  have h6 : pKeptV ≤ hp + 79 * Elen + 151 := by clear * - h5 hpKV hr0; wr_omega
  have h7 : pXsub ≤ hp + 81 * Elen + 151 := by clear * - h6 hpXs hn hm; wr_omega
  have h8 : pPcrop ≤ hp + 83 * Elen + 151 := by clear * - h7 hpPc hOm; wr_omega
  refine ⟨by clear * - hhp; wr_omega, htpOm, htpVM, htpEM,
    by clear * - hhp h1 hF hF'; wr_omega, by clear * - hhp h1 hF hF'; wr_omega,
    by clear * - hhp h1 hF hF'; wr_omega, by clear * - hhp h1 hF hF'; wr_omega,
    by clear * - hhp h2 hnc hOc; wr_omega, by clear * - hhp h2 hnc hOc; wr_omega,
    by clear * - hhp h2 hnc hR hOp; wr_omega, by clear * - hhp h2 hnc hR hOc; wr_omega,
    by clear * - hhp h2 hnc hR hOv; wr_omega, by clear * - hhp h2 hnc hR hOc; wr_omega,
    by clear * - hhp h2 hnc hR hOe; wr_omega, by clear * - hhp h2 hnc hR hOc; wr_omega,
    by clear * - hhp h3 hSgE hKE hm; wr_omega, by clear * - hhp h4 hSgS hOm; wr_omega,
    by clear * - hhp h5 hr0; wr_omega,
    by clear * - hhp h6 hKV hn; wr_omega, by clear * - hhp h6 hKE hn hm; wr_omega,
    htpBX, htpBY,
    by clear * - hhp h7 hXs hOm; wr_omega, by clear * - hhp h7 hYs hOm; wr_omega,
    by clear * - hhp h8 hPc; wr_omega, by clear * - hhp h8 hMCI hKV hn; wr_omega⟩

private def lcCropTailRestTrace (idx : Lemma107Idx) (tp : LcRunCropTracePtrs) : Assn :=
  let cr := letterCrossCropDet idx
  Assn.list tp.pGamG cr.Γ_gFlags *
  Assn.list tp.pOmG cr.Ω_g * Assn.list tp.pVMask cr.vMask_g * Assn.list tp.pEMask cr.eMask_g *
  Assn.list tp.pBX0 cr.bX0 * Assn.list tp.pBY0 cr.bY0 *
  Assn.list tp.pExt [cr.x0, cr.xLast, cr.yFirst, cr.yLast] * Assn.list tp.pMCI0Old cr.mCI0Old

section CropTailProof

attribute [local irreducible] letterCrossCropDet cylParts encParts Lemma107Idx.cylEnc
  TracedMap.fullTrace lcSideMaskDet lcChordTabDet lcEdgeCellTabDet lcNodeMaskDet
  lcCropTailRestTrace

private lemma lcRunCropTail_trace_omLen (idx : Lemma107Idx) (tp : LcRunCropTracePtrs)
    {TD : List ℕ} (hTD : lcRunCropTraceDesc idx tp = TD) :
    ∃ hL : TD.length = 10, TD[2]'(by wr_omega) = (letterCrossCropDet idx).Ω_g.length := by
  subst hTD; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- Verification of `lcRunCropTail` with explicit linear space and cost. -/
public theorem lcRunCropTail_meets {w : ℕ} {p : Program}
    {fn cropDoBand cropDoPostA cropDoPostB cropWriteDesc : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropTail cropDoBand cropDoPostA cropDoPostB cropWriteDesc))
    (hBand : Meets w p cropDoBand ((lcRunCropDoBandSpec w).withCost fun x _ =>
      lcRunCropDoBandCost x.1.cylEnc.length))
    (hPostA : Meets w p cropDoPostA ((lcRunCropDoPostASpec w).withCost fun x _ =>
      lcRunCropDoPostACost x.1.cylEnc.length x.1.linkEnc.length))
    (hPostB : Meets w p cropDoPostB ((lcRunCropDoPostBSpec w).withCost fun x _ =>
      lcRunCropDoPostBCost x.1.cylEnc.length))
    (hDesc : Meets w p cropWriteDesc ((lcRunCropWriteDescSpec w).withCost fun _ _ =>
      lcRunCropWriteDescCost)) :
    Meets w p fn ((lcRunCropTailSpec w).withCost fun x _ =>
      lcRunCropTailCost x.1.cylEnc.length x.1.linkEnc.length) := by
  sep_enter ⟨idx, inPt, wp, tp, rem⟩ with hf hinFits hwp_eq hwpFits htpFits hhp2_le hhp h2cyl hwBase hw46
  obtain ⟨hF_le, hR_le, hn_le, hm_le, hnc_le, _, _, _, _, _, _, _⟩ :=
    lcRun_cylParts_size_bounds idx hf
  have hr0_lt : idx.c + 1 < idx.s := hf.hr0_lt
  have hg_lt : idx.c + Wall.lemma106L idx.p + 1 < idx.s := hf.hg_lt
  let r0f : Fin idx.s := ⟨idx.c + 1, hr0_lt⟩
  have hlenR0_le : (idx.C r0f).verts.length ≤ idx.cylEnc.length := lcRun_ring_len_le_enc idx hr0_lt
  obtain ⟨hE_gt, hstV_E, henV_E, hOm_le, hg_eq_cr⟩ := lcRunCropTail_setup_facts idx hf
  obtain ⟨hinCyl, hinLink, hinGap⟩ := hinFits
  generalize hD_eq : lcRunCropWorkDesc idx wp = D
  obtain ⟨hDL, hD22, hD23, hD24, hD25, hD28⟩ := lcRunCropTail_work_getElems idx wp hD_eq
  generalize hTD_eq : lcRunCropTraceDesc idx tp = TD
  obtain ⟨hTDL, hTD2⟩ := lcRunCropTail_trace_omLen idx tp hTD_eq
  have hDescLinks : lcRunCropWorkDesc idx wp = D ∧ lcRunCropTraceDesc idx tp = TD := ⟨hD_eq, hTD_eq⟩
  clear hD_eq hTD_eq
  have hwpW : wp.pWork + 30 < 2 ^ w := hwpFits.1
  have htpT : tp.pTrace + 10 < 2 ^ w := htpFits.1
  have hWorkUnp : lcRunCropWorkAssn idx wp = Assn.list wp.pWork D *
      lcRunCropMapAssn idx wp * lcRunCropCellsAssn idx wp := by rw [← hDescLinks.1]; rfl
  have hTraceUnp1 : lcRunCropTraceAssn idx tp =
      Assn.list tp.pTrace TD * lcCropTailRestTrace idx tp := by
    unfold lcRunCropTraceAssn lcCropTailRestTrace; dsimp only; rw [← hDescLinks.2]; ac_rfl
  sep_apply hWorkUnp
  sep_apply hTraceUnp1
  rw [hwp_eq]
  sep_step; rw [hD22]
  sep_step; rw [hD23]
  sep_step; rw [hD24]
  sep_step; rw [hD25]
  sep_step; rw [hD28]
  sep_step; rw [hTD2]
  sep_step
  sep_step
  sep_step; have hlenR0_sub : enVr0 - stVr0 = (idx.C r0f).verts.length := by
    rw [hstVr0, henVr0, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0,
      show idx.c + 11 = idx.c + 1 + 10 by wr_omega,
      show idx.c + 12 = idx.c + 1 + 11 by wr_omega, hstV_E, henV_E]
    exact Nat.add_sub_cancel_left _ _
  rw [hlenR0_sub]
  rw [← hwp_eq]
  sep_apply hWorkUnp.symm
  sep_apply hTraceUnp1.symm
  clear hD22 hD23 hD24 hD25 hD28 hTD2 hstVr0 henVr0 hlenR0_sub hWorkUnp hTraceUnp1
  dsimp only [lcRunCropSpace, lcRunCropInitSpace, lcRunCropTraceSpace] at hhp hhp2_le
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- Split `Assn.free hp2 (lcRunCropTailSpace + rem)` into output/scratch blocks + `Assn.free cur rem`
  let Fv := idx.T.map.F; let ncv := idx.R.cells.length; let rCapv := idx.R.encode.length
  let nv := idx.S.graph.n; let mv := idx.S.graph.m; let omL := (letterCrossCropDet idx).Ω_g.length
  let r0L := (idx.C r0f).verts.length
  let ocSz := 2 * ncv + 3 * (rCapv + ncv + 1)
  let tailSp := lcRunCropTailSpace idx.cylEnc.length idx.linkEnc.length
  let bSz : ℕ := 4 * Fv + ocSz + (2 + 2 * mv) + omL + r0L + nv + mv + omL + omL +
    idx.linkEnc.length + nv + 8 + 6 + (10 * idx.cylEnc.length + 20)
  have hbSz_le : bSz + rem ≤ tailSp + rem := by
    dsimp only [bSz, ocSz, tailSp, lcRunCropTailSpace, lcRunCropSpace, lcRunCropInitSpace,
      lcRunCropTraceSpace, Fv, ncv, rCapv, nv, mv, omL, r0L]; wr_omega
  sep_apply (lcRun_free_split hp2 bSz (tailSp + rem) (by wr_omega))
  sep_apply (lcRun_free_split (hp2 + bSz) rem (tailSp + rem - bSz) (by wr_omega))
  have hsplitB : Assn.free hp2 bSz =
      Assn.free hp2 (4 * Fv) * Assn.free pOutCells ocSz * Assn.free pSgG (2 + 2 * mv) *
      Assn.free pSgSites omL * Assn.free pR0Verts r0L * Assn.free pKeptV nv *
      Assn.free (pKeptV + nv) mv * Assn.free pXsub omL * Assn.free (pXsub + omL) omL *
      Assn.free pPcrop idx.linkEnc.length * Assn.free (pPcrop + idx.linkEnc.length) nv *
      Assn.free pMeta 8 * Assn.free (pMeta + 8) 6 * Assn.free (pMeta + 14) (10 * idx.cylEnc.length + 20) := by
    have hbs : bSz = 4 * Fv + ocSz + (2 + 2 * mv) + omL + r0L + nv + mv + omL + omL +
        idx.linkEnc.length + nv + 8 + 6 + (10 * idx.cylEnc.length + 20) := rfl
    rw [hbs, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
        Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
        Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
    repeat apply congrArg₂ (· * ·)
    all_goals first | rfl | (apply congrArg (fun p => Assn.free p _); dsimp only [ocSz, Fv, ncv, rCapv, nv, mv, omL, r0L]; wr_omega)
  sep_apply hsplitB
  -- Call 1: `lcRunCropDoBand`
  have hpScr0 : (pMeta + 14) + lcRunCropBandScrSpace idx.cylEnc.length < 2 ^ w := by
    dsimp only [lcRunCropBandScrSpace]; wr_omega
  rw [show 10 * idx.cylEnc.length + 20 = lcRunCropBandScrSpace idx.cylEnc.length from rfl]
  sep_step from (idx, wp, tp)
  have hsideL : side.length = idx.T.map.F := by assumption
  have hsideIff : ∀ z : Fin idx.T.map.F, side.getD z.1 0 = 1 ↔ (letterCrossCropDet idx).sideOut_g.getD z.1 0 = 1 := by assumption
  have hvInvL : vInv.length = idx.S.graph.n := by assumption
  have heInvL : eInv.length = idx.S.graph.m := by assumption
  have hvInvOk : ∀ v < idx.S.graph.n, (letterCrossCropDet idx).vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = (letterCrossCropDet idx).keptV.idxOf v := by assumption
  have heInvOk : ∀ e < idx.S.graph.m, (letterCrossCropDet idx).eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = (letterCrossCropDet idx).keptE.idxOf e := by assumption
  have hF'_le : (letterCrossCropDet idx).M_out.F ≤ idx.T.map.F := by assumption
  have hKV_le : (letterCrossCropDet idx).keptV.length ≤ idx.S.graph.n := by assumption
  have hKE_le : (letterCrossCropDet idx).keptE.length ≤ idx.S.graph.m := by assumption
  have hSg_encL : (letterCrossCropDet idx).S_g.graph.encode.length = 2 + 2 * (letterCrossCropDet idx).keptE.length := by assumption
  have hSg_sitesL : (letterCrossCropDet idx).S_g.sites.length = (letterCrossCropDet idx).Ω_g.length := by assumption
  have hXs_le : (letterCrossCropDet idx).X_sub.length ≤ (letterCrossCropDet idx).Ω_g.length := by assumption
  have hYs_le : (letterCrossCropDet idx).Y_sub.length ≤ (letterCrossCropDet idx).Ω_g.length := by assumption
  have hMCI_len : (letterCrossCropDet idx).mCI0.length = (letterCrossCropDet idx).keptV.length := by assumption
  -- Call 2: `lcRunCropDoPostA`
  have hr0L_if : (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0) = r0L := by
    simp [hr0_lt, r0L, r0f]
  have hpR0_if : pR0Verts + (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0) < 2 ^ w := by
    rw [hr0L_if]; wr_omega
  rw [← hr0L_if]
  sep_step from (idx, tp, vInv, eInv)
  have hpcLen_eq : pcLen = (letterCrossCropDet idx).P_crop.encode.length := by assumption
  have hPc_le : (letterCrossCropDet idx).P_crop.encode.length ≤ idx.linkEnc.length := by assumption
  subst pcLen
  -- Call 3: `lcRunCropDoPostB`
  have hr0w : (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0) < 2 ^ w := by
    rw [hr0L_if]; wr_omega
  have hpcw : (letterCrossCropDet idx).P_crop.encode.length < 2 ^ w := by wr_omega
  sep_step from (idx, wp, side)
  have hOc_le : (letterCrossCropDet idx).outerCells.length ≤ idx.R.cells.length := by assumption
  have hOp_le : ((letterCrossCropDet idx).outerCells.map Cell.ports).flatten.length ≤ idx.R.encode.length := by assumption
  have hOv_le : ((letterCrossCropDet idx).outerCells.map Cell.verts).flatten.length ≤ idx.R.encode.length := by assumption
  have hOe_le : ((letterCrossCropDet idx).outerCells.map Cell.edges).flatten.length ≤ idx.R.encode.length := by assumption
  clear hpScr0 hpR0_if hr0w hpcw hsplitB
  -- Call 4: `lcRunCropWriteDesc`
  sep_apply (show lcRunCropWorkAssn idx wp = Assn.list wp.pWork (lcRunCropWorkDesc idx wp) *
      lcRunCropMapAssn idx wp * lcRunCropCellsAssn idx wp from rfl)
  sep_apply (show lcRunCropTraceAssn idx tp =
      Assn.list tp.pTrace (lcRunCropTraceDesc idx tp) *
      Assn.list tp.pGamG (letterCrossCropDet idx).Γ_gFlags *
      Assn.list tp.pOmG (letterCrossCropDet idx).Ω_g *
      Assn.list tp.pVMask (letterCrossCropDet idx).vMask_g *
      Assn.list tp.pEMask (letterCrossCropDet idx).eMask_g *
      Assn.list tp.pBX0 (letterCrossCropDet idx).bX0 *
      Assn.list tp.pBY0 (letterCrossCropDet idx).bY0 *
      Assn.list tp.pExt [(letterCrossCropDet idx).x0, (letterCrossCropDet idx).xLast,
        (letterCrossCropDet idx).yFirst, (letterCrossCropDet idx).yLast] *
      Assn.list tp.pMCI0Old (letterCrossCropDet idx).mCI0Old from rfl)
  have htpE : tp.pExt + 4 < 2 ^ w := htpFits.2.2.2.2.2.2.2.1
  have hgw : (letterCrossCropDet idx).g < 2 ^ w := by rw [hg_eq_cr]; wr_omega
  sep_step from (idx, wp, tp)
  -- Construct `crPt`, prove `crPt.Fits`, and close return via `SE.ret` + `sep_exists`
  let qPF := pOutCells + 2 * ncv
  let qVF := qPF + rCapv + ncv + 1
  let qEF := qVF + rCapv + ncv + 1
  let crPt : LcRunCropPtrs :=
    { pDesc := hp, pOmG := tp.pOmG, pVMask := tp.pVMask, pEMask := tp.pEMask,
      pOutT0 := hp2, pOutT1 := hp2 + Fv, pOutT2 := hp2 + 2 * Fv, pOutLb := hp2 + 3 * Fv,
      pOutFace := pOutCells, pOutNp := pOutCells + ncv,
      pOutPF := qPF, pOutPO := qPF + rCapv,
      pOutVF := qVF, pOutVO := qVF + rCapv,
      pOutEF := qEF, pOutEO := qEF + rCapv,
      pSgG := pSgG, pSgSites := pSgSites, pR0Verts := pR0Verts,
      pKeptV := pKeptV, pKeptE := pKeptV + nv, pBX0 := tp.pBX0, pBY0 := tp.pBY0,
      pXsub := pXsub, pYsub := pXsub + omL, pPcrop := pPcrop, pMCI0 := pPcrop + idx.linkEnc.length }
  have hcur_eq : hp2 + bSz = cur := by
    dsimp only [bSz, ocSz, Fv, ncv, rCapv, nv, mv, omL, r0L]; wr_omega
  rw [hcur_eq]
  have hcrFits : crPt.Fits idx w := by
    have hr0_if_le : (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0) ≤ idx.cylEnc.length := by
      rw [hr0L_if]; exact hlenR0_le
    have hpKV' : pKeptV = pR0Verts + (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0) := by
      rw [hr0L_if]; exact hpKeptV
    have hfits := lcRunCropTail_fits_helper hhp hhp2_le htpFits hF_le hR_le hn_le hm_le hnc_le
      hOm_le hr0_if_le hF'_le hKV_le hKE_le hSg_encL hSg_sitesL hXs_le hYs_le hMCI_len
      hOc_le hOp_le hOv_le hOe_le hPc_le hpOutCells hpSgG hpSgSites hpR0Verts hpKV' hpXsub hpPcrop
      hpMeta hcur
    simpa only [crPt, qPF, qVF, qEF, Fv, ncv, rCapv, nv, omL] using hfits
  have hcur_le0 : cur ≤ hp + lcRunCropSpace idx.cylEnc.length idx.linkEnc.length := by
    dsimp only [lcRunCropSpace]; wr_omega
  dsimp only [lcRunCropTailCost, lcRunCropDoBandCost, lcRunCropDoPostACost,
    lcRunCropDoPostBCost, lcRunCropWriteDescCost] at *
  refine SE.ret (v := cur) (n := 2) ((EvalsTo.reg 28).congr_val rfl) rfl rfl ?_
  dsimp only [Spec.withCost, lcRunCropTailSpec, lcRunInputTabs, lcRunCropTabs]
  sep_exists hp, hp2, crPt
  unfold lcRunCropMapAssn lcRunCropCellsAssn
  sep_entail

end CropTailProof

end MinorDecomp
