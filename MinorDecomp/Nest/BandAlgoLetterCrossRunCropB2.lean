/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropB
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Cycle `C_g` Trace, Orientation, Masks, and Trace Driver (`BandAlgoLetterCrossRunCropB2`)

Completes Stage 1 calls 4–7 via two small sub-procedures and a driver:
1. `lcRunCropTraceGRays`: traces `C_g` (`lcRunCropTraceOne`), extracts `Ω_raw` (`lcFlagLabels`),
   marks `omMask` (`lcSetSlice`), and scans the `2r` radial paths (`lcRunCropRays`).
2. `lcRunCropTraceGMasks`: orients and aligns `Γ_g, Ω_g` (`lcOrientAlign`), and builds
   `vMask_g` (`lcInnerVertMask`) and `eMask_g` (`layerMarkSideCells`).
3. `lcRunCropTrace`: allocates Stage 1 trace outputs and scratch buffers from `hp`, calls
   `lcRunCropTraceGRays`, `lcRunCropTraceGMasks`, and `lcRunCropTraceR0`, writes the 10-word
   descriptor `lcRunCropTraceDesc` via `lcWrite10`, and returns `newHp`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 0. Pure Helper Lemmas (Before `[local irreducible]`) -/

private lemma lcRunCropTraceG_sideMask_len (M : Map) (C : List (Fin M.F)) (f : Fin M.F) :
    (lcSideMaskDet M C f).length = M.F := by simp [lcSideMaskDet]

private lemma lcRunCropTraceG_cyl_ring (idx : Lemma107Idx) {rIdx : ℕ} (hr : rIdx < idx.s) :
    rIdx + 11 < idx.cylEnc.length ∧
    idx.cylEnc.getD (rIdx + 10) 0 = partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (9 + rIdx) ∧
    idx.cylEnc.getD (rIdx + 11) 0 =
      partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (9 + rIdx) + (idx.C ⟨rIdx, hr⟩).verts.length := by
  have hlen_ls := lcRun_cylParts_len idx
  have hringV := lcRun_cylParts_getD_ringV idx hr
  have hlen_enc : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).length < idx.cylEnc.length := by
    show _ < (encParts _).length; rw [encParts_length]; wr_omega
  have hst : idx.cylEnc.getD (9 + rIdx + 1) 0 =
      partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (9 + rIdx) :=
    encParts_getD_start _ (by wr_omega)
  have hen : idx.cylEnc.getD (9 + rIdx + 1 + 1) 0 =
      partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (9 + rIdx + 1) :=
    encParts_getD_start _ (by wr_omega)
  have hsucc := partStart_succ (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) (i := 9 + rIdx) (by wr_omega)
  rw [hringV] at hsucc
  refine ⟨by wr_omega, ?_, ?_⟩
  · rw [show rIdx + 10 = 9 + rIdx + 1 by wr_omega]; exact hst
  · rw [show rIdx + 11 = 9 + rIdx + 1 + 1 by wr_omega, hen, hsucc]

private lemma lcRunCropTraceG_raw_facts (idx : Lemma107Idx) (hf : LcRunCropFacts idx)
    {cr : LetterCrossCropDet} {F_g : List (Fin idx.T.map.F)} {sideIn Ω_raw : List ℕ}
    (hcr : letterCrossCropDet idx = cr)
    (hFg : idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩)
      (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩) = F_g)
    (hside : lcSideMaskDet idx.T.map.toMap F_g idx.T.centerFlag = sideIn)
    (hOm : (F_g.map fun z => idx.T.map.labN z.1 - 1) = Ω_raw) :
    (alignCycleBySideDet idx.T.map.toMap
      (lcOrientDir idx.T.map F_g Ω_raw cr.x0 cr.xLast cr.yFirst) sideIn).map Fin.val = cr.Γ_gFlags ∧
    ((alignCycleBySideDet idx.T.map.toMap
      (lcOrientDir idx.T.map F_g Ω_raw cr.x0 cr.xLast cr.yFirst) sideIn).map
      fun z => idx.T.map.labN z.1 - 1) = cr.Ω_g ∧
    cr.vMask_g = innerSideVertMask idx.S.graph.n idx.R.cells
      (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1)
      (lcLabCodes idx.T.map) cr.Ω_g sideIn ∧
    cr.eMask_g = innerSideEdgeMask idx.S.graph.m idx.R.cells
      (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1) sideIn := by
  subst hcr hFg hside hOm
  obtain ⟨_, _, _, h1, h2, _, _, h3, h4, _⟩ := hf.hRawG_eq
  exact ⟨h1.symm, h2.symm, h3, h4⟩

/-! ## 1. `lcRunCropTraceGRays`: Trace `C_g`, Build `Ω_raw`/`omMask`, Scan Radial Paths -/

@[expose] public section

/-- Scratch space (in words) consumed by `lcRunCropTraceGRays` (holds `pTmp`, `pGam`, `pOnC`,
`pTank`, `pCycA`, `pOmRaw`, `pOmMask`). -/
def lcRunCropTraceGRaysSpace (cylLen : ℕ) : ℕ := 9 * cylLen + 20

/-- Explicit linear time cost of `lcRunCropTraceGRays`. -/
def lcRunCropTraceGRaysCost (cylLen : ℕ) : ℕ := 1800 * cylLen + 1400

/-- Trace `C_g` (`traceOne`), extract `Ω_raw` (`flagLabels`), mark `omMask` (`setSlice`), and
scan the `2r` radial paths (`cropRays`). Leaves `F_g` at `pBuf + lenC`, `onC` at `pBuf + 2*lenC`,
`sideIn` at `pBuf + 2*lenC + F`, and `Ω_raw` at `pBuf + 3*lenC + 3*F`, returning `|F_g|`. -/
wram_def lcRunCropTraceGRays (traceOne flagLabels setSlice cropRays : ℕ)
    (pCyl, g, r, pWork, pBuf, pBX0, pBY0, pExt) {
  pLb := mem[pWork + 3]
  pPT0 := mem[pWork + 4]
  pPT1 := mem[pWork + 5]
  pPT2 := mem[pWork + 6]
  pNode := mem[pWork + 8]
  pCh := mem[pWork + 17]
  pEC := mem[pWork + 18]
  s := mem[pWork + 20]
  n := mem[pWork + 23]
  F := mem[pWork + 25]
  ctrF := mem[pWork + 27]
  stV := mem[pCyl + 1 + 9 + g]
  enV := mem[pCyl + 1 + 9 + g + 1]
  lenC := enV - stV
  pGam := pBuf + lenC
  pOnC := pGam + lenC
  pTank := pOnC + F
  pCycA := pTank + 2 * F
  pOmRaw := pCycA + lenC
  pOmMask := pOmRaw + lenC
  lenF := traceOne(pCyl, g, s, F, ctrF, pPT0, pPT1, pPT2, pNode, pCh, pEC,
    pBuf, pGam, pOnC, pTank, pCycA)
  t := flagLabels(pLb, pGam, lenF, pOmRaw)
  t := setSlice(pOmRaw, 0, lenF, pOmMask, n, 1)
  t := cropRays(pCyl, s, r, pOmMask, pBX0, pBY0, pExt)
  return lenF
}

/-- Specification of `lcRunCropTraceGRays`. -/
noncomputable def lcRunCropTraceGRaysSpec (w : ℕ) : Spec (Lemma107Idx × LcRunCropWorkPtrs) where
  pre := fun (idx, wp) args =>
    ⨆ (pCyl : ℕ) (pBuf : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pExt : ℕ),
      ⌜args = [pCyl, idx.c + Wall.lemma106L idx.p + 1, idx.r, wp.pWork, pBuf, pBX0, pBY0, pExt] ∧
        LcRunCropFacts idx ∧ wp.Fits idx w ∧
        pCyl + idx.cylEnc.length < 2 ^ w ∧
        pBuf + lcRunCropTraceGRaysSpace idx.cylEnc.length < 2 ^ w ∧
        pBX0 + idx.r < 2 ^ w ∧ pBY0 + idx.r < 2 ^ w ∧ pExt + 4 < 2 ^ w ∧
        9 + 2 * idx.s + 2 * idx.r + 2 < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      lcRunCropWorkAssn idx wp *
      Assn.free pBuf (lcRunCropTraceGRaysSpace idx.cylEnc.length) *
      Assn.free pBX0 idx.r * Assn.free pBY0 idx.r * Assn.free pExt 4
  post := fun (idx, wp) args ret =>
    let cr := letterCrossCropDet idx
    let M := idx.T.map
    ⨆ (pCyl : ℕ) (pBuf : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pExt : ℕ)
      (lenCg : ℕ) (F_g : List (Fin M.F)),
      let sideIn := lcSideMaskDet M.toMap F_g idx.T.centerFlag
      let Ω_raw := F_g.map fun z => M.labN z.1 - 1
      ⌜args = [pCyl, idx.c + Wall.lemma106L idx.p + 1, idx.r, wp.pWork, pBuf, pBX0, pBY0, pExt] ∧
        ret = F_g.length ∧ F_g.length ≤ lenCg ∧
        (∃ h : idx.c + Wall.lemma106L idx.p + 1 < idx.s,
          lenCg = (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩).verts.length ∧
          F_g = idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩)
            (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩))⌝ *
      Assn.list pCyl idx.cylEnc *
      lcRunCropWorkAssn idx wp *
      Assn.list (pBuf + lenCg) (F_g.map Fin.val) *
      Assn.list (pBuf + 2 * lenCg) (cycleMarkArray M.toMap F_g) *
      Assn.list (pBuf + 2 * lenCg + M.F) sideIn *
      Assn.list (pBuf + 3 * lenCg + 3 * M.F) Ω_raw *
      Assn.list pBX0 cr.bX0 * Assn.list pBY0 cr.bY0 *
      Assn.list pExt [cr.x0, cr.xLast, cr.yFirst, cr.yLast] * Assn.gc

end

private lemma lcRunCropTraceGRays_work (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs)
    {D : List ℕ} (hD : lcRunCropWorkDesc idx wp = D) :
    ∃ hL : D.length = 30,
    D[3]'(by wr_omega) = wp.pLb ∧ D[4]'(by wr_omega) = wp.pPT0 ∧ D[5]'(by wr_omega) = wp.pPT1 ∧
    D[6]'(by wr_omega) = wp.pPT2 ∧ D[8]'(by wr_omega) = wp.pNodeMask ∧ D[17]'(by wr_omega) = wp.pChTab ∧
    D[18]'(by wr_omega) = wp.pEdgeCell ∧ D[20]'(by wr_omega) = idx.s ∧ D[23]'(by wr_omega) = idx.S.graph.n ∧
    D[25]'(by wr_omega) = idx.T.map.F ∧ D[27]'(by wr_omega) = idx.T.centerFlag.1 := by
  subst hD; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. `lcRunCropTraceGMasks`: Orient/Align `(Γ_g, Ω_g)` and Build `(vMask_g, eMask_g)` -/

@[expose] public section

/-- Explicit linear time cost of `lcRunCropTraceGMasks`. -/
def lcRunCropTraceGMasksCost (cylLen : ℕ) : ℕ := 1500 * cylLen + 1000

/-- Orient and align `(Γ_g, Ω_g)` (`orientAlign`) and build `vMask_g` (`innerVMask`) and
`eMask_g` (`markSideCells`) from the outputs of `lcRunCropTraceGRays`. Returns `|Ω_g|`. -/
wram_def lcRunCropTraceGMasks (orientAlign innerVMask markSideCells : ℕ)
    (pWork, pGam, pOnC, pTank, pOmRaw, lenF, pExt, pRot, pDir, pGamG, pOmG, pVMask, pEMask) {
  pLb := mem[pWork + 3]
  pPT0 := mem[pWork + 4]
  pPT2 := mem[pWork + 6]
  pVF := mem[pWork + 13]
  pVO := mem[pWork + 14]
  pEF := mem[pWork + 15]
  pEO := mem[pWork + 16]
  pShr := mem[pWork + 19]
  nc := mem[pWork + 22]
  n := mem[pWork + 23]
  m := mem[pWork + 24]
  F := mem[pWork + 25]
  x0 := mem[pExt]
  xL := mem[pExt + 1]
  yF := mem[pExt + 2]
  t := orientAlign(pPT0, pPT2, pLb, pGam, lenF, pOmRaw, lenF, x0, xL, yF, pTank,
    pRot, pDir, pGamG, pOmG)
  t := innerVMask(pVF, pVO, nc, pShr, pLb, F, pTank, pOnC, pOmG, lenF, pOmG, 0, pVMask, n)
  t := markSideCells(pEF, pEO, nc, pTank, pShr, pEMask, m)
  return lenF
}

/-- Specification of `lcRunCropTraceGMasks` taking `F_g` explicitly in the ghost state. -/
noncomputable def lcRunCropTraceGMasksSpec (w : ℕ) :
    Spec (Σ idx : Lemma107Idx, LcRunCropWorkPtrs × List (Fin idx.T.map.F)) where
  pre := fun ⟨idx, wp, F_g⟩ args =>
    let cr := letterCrossCropDet idx
    let M := idx.T.map; let G := idx.S.graph
    let sideIn := lcSideMaskDet M.toMap F_g idx.T.centerFlag
    let Ω_raw := F_g.map fun z => M.labN z.1 - 1
    ⨆ (pGam : ℕ) (pOnC : ℕ) (pTank : ℕ) (pOmRaw : ℕ) (pExt : ℕ)
      (pRot : ℕ) (pDir : ℕ) (pGamG : ℕ) (pOmG : ℕ) (pVMask : ℕ) (pEMask : ℕ),
      ⌜args = [wp.pWork, pGam, pOnC, pTank, pOmRaw, F_g.length, pExt,
               pRot, pDir, pGamG, pOmG, pVMask, pEMask] ∧
        LcRunCropFacts idx ∧ wp.Fits idx w ∧
        (∃ h : idx.c + Wall.lemma106L idx.p + 1 < idx.s,
          F_g = idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩)
            (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩) ∧
          F_g.length ≤ (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩).verts.length) ∧
        idx.cylEnc.length + idx.cylEnc.length < 2 ^ w ∧
        pGam + F_g.length < 2 ^ w ∧ pOnC + M.F < 2 ^ w ∧ pTank + M.F < 2 ^ w ∧
        pOmRaw + F_g.length < 2 ^ w ∧ pExt + 4 < 2 ^ w ∧
        pRot + F_g.length < 2 ^ w ∧ pDir + F_g.length < 2 ^ w ∧
        pGamG + F_g.length < 2 ^ w ∧ pOmG + F_g.length < 2 ^ w ∧
        pVMask + G.n < 2 ^ w ∧ pEMask + G.m < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      lcRunCropWorkAssn idx wp *
      Assn.list pGam (F_g.map Fin.val) *
      Assn.list pOnC (cycleMarkArray M.toMap F_g) *
      Assn.list pTank sideIn *
      Assn.list pOmRaw Ω_raw *
      Assn.list pExt [cr.x0, cr.xLast, cr.yFirst, cr.yLast] *
      Assn.free pRot F_g.length * Assn.free pDir F_g.length *
      Assn.free pGamG F_g.length * Assn.free pOmG F_g.length *
      Assn.free pVMask G.n * Assn.free pEMask G.m
  post := fun ⟨idx, wp, F_g⟩ args ret =>
    let cr := letterCrossCropDet idx
    ⨆ (pGam : ℕ) (pOnC : ℕ) (pTank : ℕ) (pOmRaw : ℕ) (pExt : ℕ)
      (pRot : ℕ) (pDir : ℕ) (pGamG : ℕ) (pOmG : ℕ) (pVMask : ℕ) (pEMask : ℕ),
      ⌜args = [wp.pWork, pGam, pOnC, pTank, pOmRaw, F_g.length, pExt,
               pRot, pDir, pGamG, pOmG, pVMask, pEMask] ∧
        ret = cr.Ω_g.length ∧
        cr.Ω_g.length = F_g.length ∧ cr.Γ_gFlags.length = cr.Ω_g.length⌝ *
      lcRunCropWorkAssn idx wp *
      Assn.list pExt [cr.x0, cr.xLast, cr.yFirst, cr.yLast] *
      Assn.list pGamG cr.Γ_gFlags * Assn.list pOmG cr.Ω_g *
      Assn.list pVMask cr.vMask_g * Assn.list pEMask cr.eMask_g * Assn.gc

end

private lemma lcRunCropTraceGMasks_work (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs)
    {D : List ℕ} (hD : lcRunCropWorkDesc idx wp = D) :
    ∃ hL : D.length = 30,
    D[3]'(by wr_omega) = wp.pLb ∧ D[4]'(by wr_omega) = wp.pPT0 ∧ D[6]'(by wr_omega) = wp.pPT2 ∧
    D[13]'(by wr_omega) = wp.pVF ∧ D[14]'(by wr_omega) = wp.pVO ∧ D[15]'(by wr_omega) = wp.pEF ∧
    D[16]'(by wr_omega) = wp.pEO ∧ D[19]'(by wr_omega) = wp.pShr ∧ D[22]'(by wr_omega) = idx.R.cells.length ∧
    D[23]'(by wr_omega) = idx.S.graph.n ∧ D[24]'(by wr_omega) = idx.S.graph.m ∧
    D[25]'(by wr_omega) = idx.T.map.F := by
  subst hD; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section TraceGProofs

attribute [local irreducible] letterCrossCropDet cylParts encParts Lemma107Idx.cylEnc
  TracedMap.fullTrace lcSideMaskDet lcChordTabDet lcEdgeCellTabDet lcNodeMaskDet

set_option maxHeartbeats 600000 in
/-- Verification of `lcRunCropTraceGRays` with explicit linear space and cost. -/
public theorem lcRunCropTraceGRays_meets {w : ℕ} {p : Program}
    {fn traceOne flagLabels setSlice cropRays : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropTraceGRays traceOne flagLabels setSlice cropRays))
    (hTO : Meets w p traceOne ((lcRunCropTraceOneSpec w).withCost fun x _ => lcRunCropTraceOneCost x.1.cylEnc.length))
    (hFL : Meets w p flagLabels ((lcFlagLabelsSpec w).withCost fun x _ => lcFlagLabelsCost x.2.2.length))
    (hSS : Meets w p setSlice ((lcSetSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30))
    (hCR : Meets w p cropRays ((lcRunCropRaysSpec w).withCost fun x _ => lcRunCropRaysCost x.1.cylEnc.length)) :
    Meets w p fn ((lcRunCropTraceGRaysSpec w).withCost fun x _ => lcRunCropTraceGRaysCost x.1.cylEnc.length) := by
  sep_enter ⟨idx, wp⟩ with hf hwpFits hpCyl hpBuf hpBX hpBY hpExt hwBase hw10
  have hg_lt : idx.c + Wall.lemma106L idx.p + 1 < idx.s := hf.hg_lt
  let gIdx := idx.c + Wall.lemma106L idx.p + 1
  let gf : Fin idx.s := ⟨gIdx, hg_lt⟩
  obtain ⟨hF_le, _, hn_le, _, _, _, _, _, _, _, _, _⟩ := lcRun_cylParts_size_bounds idx hf
  have hlenC_le : (idx.C gf).verts.length ≤ idx.cylEnc.length := lcRun_ring_len_le_enc idx hg_lt
  obtain ⟨hE_gt, hstV_E, henV_E⟩ := lcRunCropTraceG_cyl_ring idx hg_lt
  dsimp only [lcRunCropTraceGRaysSpace] at hpBuf
  generalize hD_eq : lcRunCropWorkDesc idx wp = D
  obtain ⟨hDL, hD3, hD4, hD5, hD6, hD8, hD17, hD18, hD20, hD23, hD25, hD27⟩ :=
    lcRunCropTraceGRays_work idx wp hD_eq
  have hDLink : True ∧ lcRunCropWorkDesc idx wp = D := ⟨trivial, hD_eq⟩
  clear hD_eq
  have hwpW : wp.pWork + 30 < 2 ^ w := hwpFits.1
  sep_apply (show lcRunCropWorkAssn idx wp = Assn.list wp.pWork D *
      lcRunCropMapAssn idx wp * lcRunCropCellsAssn idx wp by rw [← hDLink.2]; rfl)
  -- Read 11 work-descriptor slots
  sep_step; rw [hD3]; sep_step; rw [hD4]; sep_step; rw [hD5]; sep_step; rw [hD6]
  sep_step; rw [hD8]; sep_step; rw [hD17]; sep_step; rw [hD18]; sep_step; rw [hD20]
  sep_step; rw [hD23]; sep_step; rw [hD25]; sep_step; rw [hD27]
  -- Read `stV, enV, lenC` from `idx.cylEnc`
  sep_step
  sep_step
  sep_step; have hsub : enV - stV = (idx.C gf).verts.length := by
    rw [hstV, henV, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]
    rw [show idx.c + Wall.lemma106L idx.p + 11 = gIdx + 10 by wr_omega,
        show idx.c + Wall.lemma106L idx.p + 12 = gIdx + 11 by wr_omega, hstV_E, henV_E]
    exact Nat.add_sub_cancel_left _ _
  rw [hsub]
  clear hstV henV hsub hstV_E henV_E hD3 hD4 hD5 hD6 hD8 hD17 hD18 hD20 hD23 hD25 hD27
  -- Compute 6 scratch pointers
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  let lenCv := (idx.C gf).verts.length
  let Fv := idx.T.map.F
  let nv := idx.S.graph.n
  have hbuf_sz : lenCv + lenCv + Fv + (Fv + Fv) + lenCv + lenCv + nv ≤
      lcRunCropTraceGRaysSpace idx.cylEnc.length := by
    dsimp only [lenCv, Fv, nv, lcRunCropTraceGRaysSpace]; wr_omega
  sep_apply (lcRun_free_split pBuf (lenCv + lenCv + Fv + (Fv + Fv) + lenCv + lenCv + nv)
    (lcRunCropTraceGRaysSpace idx.cylEnc.length) hbuf_sz)
  have hsplitBuf : Assn.free pBuf (lenCv + lenCv + Fv + (Fv + Fv) + lenCv + lenCv + nv) =
      Assn.free pBuf lenCv * Assn.free pGam lenCv * Assn.free pOnC Fv *
      Assn.free pTank (Fv + Fv) * Assn.free pCycA lenCv * Assn.free pOmRaw lenCv *
      Assn.free pOmMask nv := by
    have hff : Fv + Fv = 2 * Fv := by wr_omega
    rw [hff]; simp only [Assn.free_add']
    repeat apply congrArg₂ (· * ·)
    all_goals first | rfl | (congr 1; dsimp only [lenCv, Fv, nv]; wr_omega)
  sep_apply hsplitBuf
  -- Unpack only the needed map & cell atoms
  sep_apply (show lcRunCropMapAssn idx wp =
      Assn.list wp.pT0 (tab Fv idx.T.map.t0N) * Assn.list wp.pT1 (tab Fv idx.T.map.t1N) *
      Assn.list wp.pT2 (tab Fv idx.T.map.t2N) * Assn.list wp.pLb (tab Fv idx.T.map.labN) *
      Assn.list wp.pPT0 (mapT0Table idx.T.map.toMap) * Assn.list wp.pPT1 (mapT1Table idx.T.map.toMap) *
      Assn.list wp.pPT2 (mapT2Table idx.T.map.toMap) * Assn.list wp.pPLab (nodeMapLabTable idx.T.map) *
      Assn.list wp.pNodeMask (lcNodeMaskDet idx.T.map nv) from rfl)
  sep_apply (show lcRunCropCellsAssn idx wp =
      (Assn.list wp.pFace (idx.R.cells.map Cell.face) *
       Assn.list wp.pNp (idx.R.cells.map fun c => c.ports.length) *
       Assn.list wp.pPF ((idx.R.cells.map Cell.ports).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.ports).flatten.length) 0) *
       Assn.list wp.pPO (csrListOffs (idx.R.cells.map Cell.ports)) *
       Assn.list wp.pVF ((idx.R.cells.map Cell.verts).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.verts).flatten.length) 0) *
       Assn.list wp.pVO (csrListOffs (idx.R.cells.map Cell.verts)) *
       Assn.list wp.pEF ((idx.R.cells.map Cell.edges).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.edges).flatten.length) 0) *
       Assn.list wp.pEO (csrListOffs (idx.R.cells.map Cell.edges)) *
       Assn.list wp.pShr (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1)) *
      Assn.list wp.pChTab (lcChordTabDet idx.R.cells fun k =>
        (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + 3 * idx.s + 2 * idx.K + k) []) *
      Assn.list wp.pEdgeCell (lcEdgeCellTabDet idx.R.cells idx.S.graph.m) by
    dsimp only [lcRunCropCellsAssn]; ac_rfl)
  obtain ⟨_, _, _, _, hwpLb, hwpPT0, hwpPT1, hwpPT2, _, hwpNode, _, _, _, _, _, _, _, _,
    hwpCh, hwpEC, _⟩ := hwpFits
  -- Call 1: `lcRunCropTraceOne`
  sep_step from (⟨idx, gf⟩ : Σ idx : Lemma107Idx, Fin idx.s)
  wr_set F_g := idx.T.fullTrace idx.hR (idx.hN.grounded gf) (idx.hN.avoids_center gf)
  wr_set sideIn := lcSideMaskDet idx.T.map.toMap F_g idx.T.centerFlag
  have hlenF_eq : lenF = F_g.length := by assumption
  have hFg_le : F_g.length ≤ lenCv := by assumption
  subst hlenF_eq
  -- Call 2: `lcFlagLabels`
  sep_apply (lcRun_free_split pOmRaw F_g.length lenCv hFg_le)
  sep_step from (⟨idx.T.map, Fv, F_g⟩ : Σ M : NodeMap, ℕ × List (Fin M.F))
  wr_set Ω_raw := F_g.map fun z => idx.T.map.labN z.1 - 1
  have hOmRaw_len : Ω_raw.length = F_g.length := by simp [Ω_raw]
  -- Call 3: `lcSetSlice`
  have hrep_len : (List.replicate nv 0).length = nv := List.length_replicate
  have hOmRaw_fit : pOmRaw + Ω_raw.length < 2 ^ w := by rw [hOmRaw_len]; wr_omega
  have hpOmMask_fit : pOmMask + (List.replicate nv 0).length < 2 ^ w := by rw [hrep_len]; wr_omega
  have h0_le : 0 + F_g.length ≤ Ω_raw.length := by wr_omega
  sep_apply (show Assn.free pOmMask nv = Assn.list pOmMask (List.replicate nv 0) from rfl)
  sep_step from (Ω_raw, 0, F_g.length, List.replicate nv 0, 1)
  have homMask_eq : lcSetFold ((Ω_raw.drop 0).take F_g.length) 1 (List.replicate nv 0) =
      markListMask nv Ω_raw := by
    rw [List.drop_zero, ← hOmRaw_len, List.take_length, lcSetFold_markListMask]
  rw [homMask_eq]
  clear hrep_len hOmRaw_fit hpOmMask_fit h0_le
  -- Call 4: `lcRunCropRays`
  have hpOmMask_n : pOmMask + idx.S.graph.n < 2 ^ w := by wr_omega
  have hOmRaw_ex : ∃ h : idx.c + Wall.lemma106L idx.p + 1 < idx.s,
      Ω_raw = (idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩)
        (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩)).map fun z => idx.T.map.labN z.1 - 1 :=
    ⟨hg_lt, rfl⟩
  sep_step from (idx, Ω_raw)
  clear hOmRaw_ex hpOmMask_n
  -- Rebundle work assertion and normalize output pointers
  sep_apply (show Assn.list wp.pT0 (tab Fv idx.T.map.t0N) * Assn.list wp.pT1 (tab Fv idx.T.map.t1N) *
      Assn.list wp.pT2 (tab Fv idx.T.map.t2N) * Assn.list wp.pLb (tab Fv idx.T.map.labN) *
      Assn.list wp.pPT0 (mapT0Table idx.T.map.toMap) * Assn.list wp.pPT1 (mapT1Table idx.T.map.toMap) *
      Assn.list wp.pPT2 (mapT2Table idx.T.map.toMap) * Assn.list wp.pPLab (nodeMapLabTable idx.T.map) *
      Assn.list wp.pNodeMask (lcNodeMaskDet idx.T.map nv) = lcRunCropMapAssn idx wp from rfl)
  sep_apply (show (Assn.list wp.pFace (idx.R.cells.map Cell.face) *
       Assn.list wp.pNp (idx.R.cells.map fun c => c.ports.length) *
       Assn.list wp.pPF ((idx.R.cells.map Cell.ports).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.ports).flatten.length) 0) *
       Assn.list wp.pPO (csrListOffs (idx.R.cells.map Cell.ports)) *
       Assn.list wp.pVF ((idx.R.cells.map Cell.verts).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.verts).flatten.length) 0) *
       Assn.list wp.pVO (csrListOffs (idx.R.cells.map Cell.verts)) *
       Assn.list wp.pEF ((idx.R.cells.map Cell.edges).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.edges).flatten.length) 0) *
       Assn.list wp.pEO (csrListOffs (idx.R.cells.map Cell.edges)) *
       Assn.list wp.pShr (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1)) *
      Assn.list wp.pChTab (lcChordTabDet idx.R.cells fun k =>
        (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + 3 * idx.s + 2 * idx.K + k) []) *
      Assn.list wp.pEdgeCell (lcEdgeCellTabDet idx.R.cells idx.S.graph.m) = lcRunCropCellsAssn idx wp by
    dsimp only [lcRunCropCellsAssn]; ac_rfl)
  sep_apply (show Assn.list wp.pWork D * lcRunCropMapAssn idx wp * lcRunCropCellsAssn idx wp =
      lcRunCropWorkAssn idx wp by rw [← hDLink.2]; rfl)
  sep_apply (show Assn.list pOnC (cycleMarkArray idx.T.map.toMap F_g) =
      Assn.list (pBuf + 2 * lenCv) (cycleMarkArray idx.T.map.toMap F_g) by congr 1; wr_omega)
  sep_apply (show Assn.list pTank sideIn = Assn.list (pBuf + 2 * lenCv + Fv) sideIn by congr 1; wr_omega)
  sep_apply (show Assn.list pOmRaw Ω_raw = Assn.list (pBuf + 3 * lenCv + 3 * Fv) Ω_raw by
    congr 1; wr_omega)
  have hpost_ex : ∃ h : idx.c + Wall.lemma106L idx.p + 1 < idx.s,
      lenCv = (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩).verts.length ∧
      F_g = idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩)
        (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩) := ⟨hg_lt, rfl, rfl⟩
  dsimp only [lcRunCropTraceOneCost, lcFlagLabelsCost, lcRunCropRaysCost,
    lcRunCropTraceGRaysCost, lenCv, Fv, nv] at *
  sep_step

set_option maxHeartbeats 600000 in
/-- Verification of `lcRunCropTraceGMasks` with explicit linear cost. -/
public theorem lcRunCropTraceGMasks_meets {w : ℕ} {p : Program}
    {fn orientAlign innerVMask markSideCells : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropTraceGMasks orientAlign innerVMask markSideCells))
    (hOA : Meets w p orientAlign ((lcOrientAlignSpec w).withCost fun x _ => lcOrientAlignCost x.Ω.length x.C.length))
    (hIV : Meets w p innerVMask ((lcInnerVertMaskSpec w).withCost fun x _ => lcInnerVertMaskCost x))
    (hSC : Meets w p markSideCells ((layerMarkSideCellsSpec w).withCost fun x _ =>
      70 * x.1.flatten.length + 120 * x.1.length + 50)) :
    Meets w p fn ((lcRunCropTraceGMasksSpec w).withCost fun x _ => lcRunCropTraceGMasksCost x.1.cylEnc.length) := by
  sep_enter ⟨idx, wp, F_g⟩ with hf hwpFits hFg_ex h2cyl hpGam hpOnC hpTank hpOmRaw hpExt
    hpRot hpDir hpGamG hpOmG hpVM hpEM hw10
  obtain ⟨hg_lt, hFg_eq, hFg_le_C⟩ := hFg_ex
  obtain ⟨hF_le, hR_le, hn_le, hm_le, hnc_le, _, _, _, _, _, hvF_le, heF_le⟩ :=
    lcRun_cylParts_size_bounds idx hf
  have hlenC_le : (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩).verts.length ≤ idx.cylEnc.length :=
    lcRun_ring_len_le_enc idx hg_lt
  have hFg_le : F_g.length ≤ idx.cylEnc.length := by wr_omega
  generalize hD_eq : lcRunCropWorkDesc idx wp = D
  obtain ⟨hDL, hD3, hD4, hD6, hD13, hD14, hD15, hD16, hD19, hD22, hD23, hD24, hD25⟩ :=
    lcRunCropTraceGMasks_work idx wp hD_eq
  have hDLink : True ∧ lcRunCropWorkDesc idx wp = D := ⟨trivial, hD_eq⟩
  clear hD_eq
  have hwpW : wp.pWork + 30 < 2 ^ w := hwpFits.1
  sep_apply (show lcRunCropWorkAssn idx wp = Assn.list wp.pWork D *
      lcRunCropMapAssn idx wp * lcRunCropCellsAssn idx wp by rw [← hDLink.2]; rfl)
  -- Read 12 slots from `D` and 3 words from `pExt`
  sep_step; rw [hD3]; sep_step; rw [hD4]; sep_step; rw [hD6]
  sep_step; rw [hD13]; sep_step; rw [hD14]; sep_step; rw [hD15]; sep_step; rw [hD16]
  sep_step; rw [hD19]; sep_step; rw [hD22]; sep_step; rw [hD23]; sep_step; rw [hD24]; sep_step; rw [hD25]
  wr_set cr := letterCrossCropDet idx
  sep_step; have hx0' : x0 = cr.x0 := by simpa using hx0
  subst hx0'
  sep_step; have hxL' : xL = cr.xLast := by simpa using hxL
  subst hxL'
  sep_step; have hyF' : yF = cr.yFirst := by simpa using hyF
  subst hyF'
  clear hD3 hD4 hD6 hD13 hD14 hD15 hD16 hD19 hD22 hD23 hD24 hD25
  -- Unpack only the needed map & cell atoms
  let Fv := idx.T.map.F; let nv := idx.S.graph.n
  sep_apply (show lcRunCropMapAssn idx wp =
      (Assn.list wp.pT0 (tab Fv idx.T.map.t0N) * Assn.list wp.pT1 (tab Fv idx.T.map.t1N) *
       Assn.list wp.pT2 (tab Fv idx.T.map.t2N) * Assn.list wp.pPT1 (mapT1Table idx.T.map.toMap) *
       Assn.list wp.pPLab (nodeMapLabTable idx.T.map) * Assn.list wp.pNodeMask (lcNodeMaskDet idx.T.map nv)) *
      Assn.list wp.pLb (tab Fv idx.T.map.labN) *
      Assn.list wp.pPT0 (mapT0Table idx.T.map.toMap) *
      Assn.list wp.pPT2 (mapT2Table idx.T.map.toMap) by dsimp only [lcRunCropMapAssn]; ac_rfl)
  sep_apply (show lcRunCropCellsAssn idx wp =
      (Assn.list wp.pFace (idx.R.cells.map Cell.face) *
       Assn.list wp.pNp (idx.R.cells.map fun c => c.ports.length) *
       Assn.list wp.pPF ((idx.R.cells.map Cell.ports).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.ports).flatten.length) 0) *
       Assn.list wp.pPO (csrListOffs (idx.R.cells.map Cell.ports)) *
       Assn.list wp.pChTab (lcChordTabDet idx.R.cells fun k =>
         (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + 3 * idx.s + 2 * idx.K + k) []) *
       Assn.list wp.pEdgeCell (lcEdgeCellTabDet idx.R.cells idx.S.graph.m)) *
      Assn.list wp.pVF ((idx.R.cells.map Cell.verts).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.verts).flatten.length) 0) *
      Assn.list wp.pVO (csrListOffs (idx.R.cells.map Cell.verts)) *
      Assn.list wp.pEF ((idx.R.cells.map Cell.edges).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.edges).flatten.length) 0) *
      Assn.list wp.pEO (csrListOffs (idx.R.cells.map Cell.edges)) *
      Assn.list wp.pShr (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1) by
    dsimp only [lcRunCropCellsAssn]; ac_rfl)
  obtain ⟨_, _, _, _, hwpLb, hwpPT0, _, hwpPT2, _, _, _, _, _, _, hwpVF, hwpVO, hwpEF, hwpEO,
    _, _, hwpShr⟩ := hwpFits
  wr_set sideIn := lcSideMaskDet idx.T.map.toMap F_g idx.T.centerFlag
  wr_set Ω_raw := F_g.map fun z => idx.T.map.labN z.1 - 1
  have hsideIn_len : sideIn.length = Fv := lcRunCropTraceG_sideMask_len _ _ _
  have hOmRaw_len : Ω_raw.length = F_g.length := by simp [Ω_raw]
  have h2Om_w : 2 * Ω_raw.length < 2 ^ w := by wr_omega
  obtain ⟨hΓ_eq, hΩ_eq, hvMask_raw, heMask_raw⟩ :=
    lcRunCropTraceG_raw_facts idx hf rfl hFg_eq.symm rfl rfl
  -- Call 1: `lcOrientAlign`
  sep_step from ({
    M := idx.T.map, cap := Fv, C := F_g, Ω := Ω_raw, side := sideIn,
    x0 := cr.x0, xL := cr.xLast, yF := cr.yFirst
  } : OrientAlignInput)
  wr_set Γ_dir := lcOrientDir idx.T.map F_g Ω_raw cr.x0 cr.xLast cr.yFirst
  wr_set Γ_g_fin := alignCycleBySideDet idx.T.map.toMap Γ_dir sideIn
  have hΓ_len : Γ_g_fin.length = F_g.length := by
    simp only [Γ_g_fin, alignCycleBySideDet, List.length_map, Γ_dir, lcOrientDir]
    split_ifs <;> simp [Map.reverseCycle]
  rw [hΓ_eq, hΩ_eq]
  -- Call 2: `lcInnerVertMask` (with `Cv = []`)
  sep_apply (lcRun_list_pad_split wp.pVF (idx.R.cells.map Cell.verts).flatten
    (idx.R.encode.length - (idx.R.cells.map Cell.verts).flatten.length))
  sep_apply (show Assn.list pOmG cr.Ω_g = Assn.list pOmG cr.Ω_g * Assn.list pOmG [] by
    simp [Assn.list])
  have hwpVF_flat : wp.pVF + (idx.R.cells.map Cell.verts).flatten.length < 2 ^ w := by wr_omega
  have hsh_len : (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1).length =
      idx.R.cells.length := List.length_ofFn
  have hsh_lt : ∀ u ∈ List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1,
      u < idx.T.map.F := hf.hShrunk_lt
  have honC_len : (cycleMarkArray idx.T.map.toMap F_g).length = idx.T.map.F :=
    (cycleMarkArray_spec hf.hM_val.1 F_g).1
  have hΩg_len : cr.Ω_g.length = F_g.length := by rw [← hΩ_eq]; simp [hΓ_len]
  have hΓg_len : cr.Γ_gFlags.length = cr.Ω_g.length := by rw [← hΓ_eq, hΩg_len]; simp [hΓ_len]
  sep_step from ({
    M := idx.T.map, cells := idx.R.cells,
    shrunk := List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1,
    side := sideIn, onC := cycleMarkArray idx.T.map.toMap F_g,
    Ω := cr.Ω_g, Cv := [], n := nv
  } : InnerVertMaskInput)
  sep_apply (lcRun_list_pad_split wp.pVF (idx.R.cells.map Cell.verts).flatten
    (idx.R.encode.length - (idx.R.cells.map Cell.verts).flatten.length)).symm
  have hvMask_eq : closedInnerVertMask nv
      (innerSideVertMask nv idx.R.cells
        (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1)
        (lcLabCodes idx.T.map) cr.Ω_g sideIn) [] = cr.vMask_g := by
    rw [closedInnerVertMask_nil]; exact hvMask_raw.symm
  rw [hvMask_eq]
  -- Call 3: `layerMarkSideCells`
  sep_apply (lcRun_list_pad_split wp.pEF (idx.R.cells.map Cell.edges).flatten
    (idx.R.encode.length - (idx.R.cells.map Cell.edges).flatten.length))
  have hwpEF_flat : wp.pEF + (idx.R.cells.map Cell.edges).flatten.length < 2 ^ w := by wr_omega
  have hrepM_len : (List.replicate idx.S.graph.m 0).length = idx.S.graph.m := List.length_replicate
  have hpEMask_fit : pEMask + (List.replicate idx.S.graph.m 0).length < 2 ^ w := by rw [hrepM_len]; wr_omega
  sep_apply (show Assn.free pEMask idx.S.graph.m = Assn.list pEMask (List.replicate idx.S.graph.m 0) from rfl)
  have hsh_lt_side : ∀ u ∈ List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1,
      u < sideIn.length := by rw [hsideIn_len]; exact hf.hShrunk_lt
  sep_step from (idx.R.cells.map Cell.edges, sideIn,
    List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1,
    List.replicate idx.S.graph.m 0)
  sep_apply (lcRun_list_pad_split wp.pEF (idx.R.cells.map Cell.edges).flatten
    (idx.R.encode.length - (idx.R.cells.map Cell.edges).flatten.length)).symm
  have heMask_eq : markSideCellsFold (idx.R.cells.map Cell.edges) sideIn
      (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1)
      (idx.R.cells.map Cell.edges).length (List.replicate idx.S.graph.m 0) = cr.eMask_g := by
    rw [List.length_map, markSideCellsFold_innerSideEdgeMask]
    exact heMask_raw.symm
  rw [heMask_eq]
  -- Rebundle work assertion and close return
  sep_apply (show (Assn.list wp.pT0 (tab Fv idx.T.map.t0N) * Assn.list wp.pT1 (tab Fv idx.T.map.t1N) *
       Assn.list wp.pT2 (tab Fv idx.T.map.t2N) * Assn.list wp.pPT1 (mapT1Table idx.T.map.toMap) *
       Assn.list wp.pPLab (nodeMapLabTable idx.T.map) * Assn.list wp.pNodeMask (lcNodeMaskDet idx.T.map nv)) *
      Assn.list wp.pLb (tab Fv idx.T.map.labN) *
      Assn.list wp.pPT0 (mapT0Table idx.T.map.toMap) *
      Assn.list wp.pPT2 (mapT2Table idx.T.map.toMap) = lcRunCropMapAssn idx wp by
    dsimp only [lcRunCropMapAssn]; ac_rfl)
  sep_apply (show (Assn.list wp.pFace (idx.R.cells.map Cell.face) *
       Assn.list wp.pNp (idx.R.cells.map fun c => c.ports.length) *
       Assn.list wp.pPF ((idx.R.cells.map Cell.ports).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.ports).flatten.length) 0) *
       Assn.list wp.pPO (csrListOffs (idx.R.cells.map Cell.ports)) *
       Assn.list wp.pChTab (lcChordTabDet idx.R.cells fun k =>
         (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + 3 * idx.s + 2 * idx.K + k) []) *
       Assn.list wp.pEdgeCell (lcEdgeCellTabDet idx.R.cells idx.S.graph.m)) *
      Assn.list wp.pVF ((idx.R.cells.map Cell.verts).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.verts).flatten.length) 0) *
      Assn.list wp.pVO (csrListOffs (idx.R.cells.map Cell.verts)) *
      Assn.list wp.pEF ((idx.R.cells.map Cell.edges).flatten ++ List.replicate (idx.R.encode.length - (idx.R.cells.map Cell.edges).flatten.length) 0) *
      Assn.list wp.pEO (csrListOffs (idx.R.cells.map Cell.edges)) *
      Assn.list wp.pShr (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1) =
      lcRunCropCellsAssn idx wp by dsimp only [lcRunCropCellsAssn]; ac_rfl)
  sep_apply (show Assn.list wp.pWork D * lcRunCropMapAssn idx wp * lcRunCropCellsAssn idx wp =
      lcRunCropWorkAssn idx wp by rw [← hDLink.2]; rfl)
  dsimp only [lcOrientAlignCost, lcInnerVertMaskCost, lcRunCropTraceGMasksCost, Fv, nv] at *
  sep_step

end TraceGProofs

/-! ## 3. `lcRunCropTrace`: Combined Stage 1 Trace Driver (Calls 4–7) -/

@[expose] public section

/-- Heap space (in words) consumed by `lcRunCropTrace`. -/
def lcRunCropTraceSpace (cylLen : ℕ) : ℕ := 28 * cylLen + 50

/-- Explicit linear time cost of `lcRunCropTrace`. -/
def lcRunCropTraceCost (cylLen : ℕ) : ℕ := 5500 * cylLen + 4000

/-- Stage 1 tracing driver (calls 4–7): allocates trace outputs and scratch from `hp`, calls
`lcRunCropTraceGRays`, `lcRunCropTraceGMasks`, and `lcRunCropTraceR0`, writes the 10-word
descriptor `lcRunCropTraceDesc` at `hp` via `lcWrite10`, and returns `newHp`. -/
wram_def lcRunCropTrace (write10 traceGRays traceGMasks traceR0 : ℕ)
    (pCyl, cylLen, g, r0, r, pWork, hp) {
  n := mem[pWork + 23]
  m := mem[pWork + 24]
  F := mem[pWork + 25]
  stVg := mem[pCyl + 1 + 9 + g]
  enVg := mem[pCyl + 1 + 9 + g + 1]
  lenCg := enVg - stVg
  pGamG := hp + 10
  pOmG := pGamG + lenCg
  pVMask := pOmG + lenCg
  pEMask := pVMask + n
  pBX0 := pEMask + m
  pBY0 := pBX0 + r
  pExt := pBY0 + r
  pMCI0Old := pExt + 4
  pBufG := pMCI0Old + n
  pRot := pBufG + 9 * cylLen + 20
  pDir := pRot + lenCg
  pBufR0 := pDir + lenCg
  cur := pBufR0 + 8 * cylLen + 10
  lenFg := traceGRays(pCyl, g, r, pWork, pBufG, pBX0, pBY0, pExt)
  t := traceGMasks(pWork, pBufG + lenCg, pBufG + 2 * lenCg, pBufG + 2 * lenCg + F,
    pBufG + 3 * lenCg + 3 * F, lenFg, pExt, pRot, pDir, pGamG, pOmG, pVMask, pEMask)
  t := traceR0(pCyl, r0, pWork, pBufR0, pMCI0Old)
  t := write10(hp, 0, pGamG, pOmG, lenFg, pVMask, pEMask, pBX0, pBY0, pExt, pMCI0Old, 0)
  return cur
}

/-- Specification of `lcRunCropTrace`. -/
noncomputable def lcRunCropTraceSpec (w : ℕ) : Spec (Lemma107Idx × LcRunCropWorkPtrs × ℕ) where
  pre := fun (idx, wp, rem) args =>
    ⨆ (pCyl : ℕ) (hp : ℕ),
      ⌜args = [pCyl, idx.cylEnc.length, idx.c + Wall.lemma106L idx.p + 1, idx.c + 1, idx.r,
               wp.pWork, hp] ∧
        LcRunCropFacts idx ∧ wp.Fits idx w ∧
        pCyl + idx.cylEnc.length < 2 ^ w ∧
        idx.cylEnc.length + idx.cylEnc.length < 2 ^ w ∧
        hp + lcRunCropTraceSpace idx.cylEnc.length + rem < 2 ^ w ∧
        9 + 2 * idx.s + 2 * idx.r + 2 < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      lcRunCropWorkAssn idx wp *
      Assn.free hp (lcRunCropTraceSpace idx.cylEnc.length + rem)
  post := fun (idx, wp, rem) args newHp =>
    ⨆ (pCyl : ℕ) (hp : ℕ) (tp : LcRunCropTracePtrs),
      ⌜args = [pCyl, idx.cylEnc.length, idx.c + Wall.lemma106L idx.p + 1, idx.c + 1, idx.r,
               wp.pWork, hp] ∧
        tp.pTrace = hp ∧ tp.Fits idx w ∧
        newHp ≤ hp + lcRunCropTraceSpace idx.cylEnc.length⌝ *
      Assn.list pCyl idx.cylEnc *
      lcRunCropWorkAssn idx wp *
      lcRunCropTraceAssn idx tp *
      Assn.free newHp rem * Assn.gc

end

private lemma lcRunCropTrace_work_nmF (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs)
    {D : List ℕ} (hD : lcRunCropWorkDesc idx wp = D) :
    ∃ hL : D.length = 30,
    D[23]'(by wr_omega) = idx.S.graph.n ∧ D[24]'(by wr_omega) = idx.S.graph.m ∧
    D[25]'(by wr_omega) = idx.T.map.F := by
  subst hD; exact ⟨rfl, rfl, rfl, rfl⟩

private lemma lcRunCropTrace_fits_helper {idx : Lemma107Idx}
    {w hp Elen rem lenCg pOmG pVMask pEMask pBX0 pBY0 pExt pMCI0Old pBufG pRot pDir pBufR0 cur : ℕ}
    (hhp : hp + (28 * Elen + 50) + rem < 2 ^ w)
    (hlenCg : lenCg ≤ Elen) (hn : idx.S.graph.n ≤ Elen) (hm : idx.S.graph.m ≤ Elen)
    (hr : idx.r ≤ Elen)
    (hOm_le : (letterCrossCropDet idx).Ω_g.length ≤ lenCg)
    (hGam_eq : (letterCrossCropDet idx).Γ_gFlags.length = (letterCrossCropDet idx).Ω_g.length)
    (hpOmG : pOmG = hp + 10 + lenCg)
    (hpVM : pVMask = pOmG + lenCg)
    (hpEM : pEMask = pVMask + idx.S.graph.n)
    (hpBX : pBX0 = pEMask + idx.S.graph.m)
    (hpBY : pBY0 = pBX0 + idx.r)
    (hpExt : pExt = pBY0 + idx.r)
    (hpMCI : pMCI0Old = pExt + 4)
    (hpBufG : pBufG = pMCI0Old + idx.S.graph.n)
    (hpRot : pRot = pBufG + 9 * Elen + 20)
    (hpDir : pDir = pRot + lenCg)
    (hpBufR0 : pBufR0 = pDir + lenCg)
    (hcur : cur = pBufR0 + 8 * Elen + 10) :
    LcRunCropTracePtrs.Fits idx
      { pTrace := hp, pGamG := hp + 10, pOmG := pOmG, pVMask := pVMask, pEMask := pEMask,
        pBX0 := pBX0, pBY0 := pBY0, pExt := pExt, pMCI0Old := pMCI0Old } w := by
  dsimp only [LcRunCropTracePtrs.Fits]
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

section TraceDriverProof

attribute [local irreducible] letterCrossCropDet cylParts encParts Lemma107Idx.cylEnc
  TracedMap.fullTrace lcSideMaskDet lcChordTabDet lcEdgeCellTabDet lcNodeMaskDet

set_option maxHeartbeats 600000 in
/-- Verification of `lcRunCropTrace` (calls 4–7) with explicit linear space and cost. -/
public theorem lcRunCropTrace_meets {w : ℕ} {p : Program}
    {fn write10 traceGRays traceGMasks traceR0 : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropTrace write10 traceGRays traceGMasks traceR0))
    (hW10 : Meets w p write10 ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost))
    (hTR : Meets w p traceGRays ((lcRunCropTraceGRaysSpec w).withCost fun x _ => lcRunCropTraceGRaysCost x.1.cylEnc.length))
    (hTM : Meets w p traceGMasks ((lcRunCropTraceGMasksSpec w).withCost fun x _ => lcRunCropTraceGMasksCost x.1.cylEnc.length))
    (hTR0 : Meets w p traceR0 ((lcRunCropTraceR0Spec w).withCost fun x _ => lcRunCropTraceR0Cost x.1.cylEnc.length)) :
    Meets w p fn ((lcRunCropTraceSpec w).withCost fun x _ => lcRunCropTraceCost x.1.cylEnc.length) := by
  sep_enter ⟨idx, wp, rem⟩ with hf hwpFits hpCyl h2cyl hhp hwBase hw10
  have hg_lt : idx.c + Wall.lemma106L idx.p + 1 < idx.s := hf.hg_lt
  let gIdx := idx.c + Wall.lemma106L idx.p + 1
  let gf : Fin idx.s := ⟨gIdx, hg_lt⟩
  obtain ⟨hF_le, _, hn_le, hm_le, _, _, _, hr_le, _, _, _, _⟩ := lcRun_cylParts_size_bounds idx hf
  have hlenCg_le : (idx.C gf).verts.length ≤ idx.cylEnc.length := lcRun_ring_len_le_enc idx hg_lt
  obtain ⟨hE_gt, hstV_E, henV_E⟩ := lcRunCropTraceG_cyl_ring idx hg_lt
  dsimp only [lcRunCropTraceSpace] at hhp
  generalize hD_eq : lcRunCropWorkDesc idx wp = D
  obtain ⟨hDL, hD23, hD24, hD25⟩ := lcRunCropTrace_work_nmF idx wp hD_eq
  have hDLink : True ∧ lcRunCropWorkDesc idx wp = D := ⟨trivial, hD_eq⟩
  clear hD_eq
  have hwpW : wp.pWork + 30 < 2 ^ w := hwpFits.1
  sep_apply (show lcRunCropWorkAssn idx wp = Assn.list wp.pWork D *
      lcRunCropMapAssn idx wp * lcRunCropCellsAssn idx wp by rw [← hDLink.2]; rfl)
  -- Read `n, m, F` from `D` and `stVg, enVg, lenCg` from `idx.cylEnc`
  sep_step; rw [hD23]; sep_step; rw [hD24]; sep_step; rw [hD25]
  sep_step; sep_step; sep_step
  have hsub : enVg - stVg = (idx.C gf).verts.length := by
    rw [hstVg, henVg, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]
    rw [show idx.c + Wall.lemma106L idx.p + 11 = gIdx + 10 by wr_omega,
        show idx.c + Wall.lemma106L idx.p + 12 = gIdx + 11 by wr_omega, hstV_E, henV_E]
    exact Nat.add_sub_cancel_left _ _
  rw [hsub]
  sep_apply (show Assn.list wp.pWork D * lcRunCropMapAssn idx wp * lcRunCropCellsAssn idx wp =
      lcRunCropWorkAssn idx wp by rw [← hDLink.2]; rfl)
  clear hstVg henVg hsub hstV_E henV_E hD23 hD24 hD25
  -- Run the 13 pointer bumps
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  let lenCv := (idx.C gf).verts.length
  let nv := idx.S.graph.n; let mv := idx.S.graph.m; let Elen := idx.cylEnc.length
  let usedSz : ℕ := 10 + lenCv + lenCv + nv + mv + idx.r + idx.r + 4 + nv +
    (9 * Elen + 20) + lenCv + lenCv + (8 * Elen + 10)
  have hused_le : usedSz ≤ lcRunCropTraceSpace Elen := by
    dsimp only [usedSz, lcRunCropTraceSpace, lenCv, nv, mv, Elen]; wr_omega
  sep_apply (lcRun_free_split hp usedSz (lcRunCropTraceSpace Elen + rem) (by wr_omega))
  sep_apply (lcRun_free_split (hp + usedSz) rem (lcRunCropTraceSpace Elen + rem - usedSz) (by wr_omega))
  have hsplitUsed : Assn.free hp usedSz =
      Assn.free hp 10 * Assn.free (hp + 10) lenCv * Assn.free pOmG lenCv *
      Assn.free pVMask nv * Assn.free pEMask mv * Assn.free pBX0 idx.r *
      Assn.free pBY0 idx.r * Assn.free pExt 4 * Assn.free (pExt + 4) nv *
      Assn.free pBufG (lcRunCropTraceGRaysSpace Elen) * Assn.free pRot lenCv *
      Assn.free pDir lenCv * Assn.free pBufR0 (lcRunCropTraceR0Space Elen) := by
    have hus : usedSz = 10 + lenCv + lenCv + nv + mv + idx.r + idx.r + 4 + nv +
        lcRunCropTraceGRaysSpace Elen + lenCv + lenCv + lcRunCropTraceR0Space Elen := rfl
    rw [hus]; simp only [Assn.free_add']
    repeat apply congrArg₂ (· * ·)
    all_goals first | rfl | (congr 1; dsimp only [lenCv, nv, mv, Elen, lcRunCropTraceGRaysSpace, lcRunCropTraceR0Space]; wr_omega)
  sep_apply hsplitUsed
  have hpBufG0 : pBufG + lcRunCropTraceGRaysSpace idx.cylEnc.length < 2 ^ w := by
    dsimp only [lcRunCropTraceGRaysSpace]; wr_omega
  have hpBufR00 : pBufR0 + lcRunCropTraceR0Space idx.cylEnc.length < 2 ^ w := by
    dsimp only [lcRunCropTraceR0Space]; wr_omega
  -- Call 1: `traceGRays`
  sep_step from (idx, wp)
  have hFg_le_len : F_g.length ≤ lenCg := by assumption
  obtain ⟨hg_lt', hlenCg_eq, hFg_eq⟩ : ∃ h : idx.c + Wall.lemma106L idx.p + 1 < idx.s,
      lenCg = (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩).verts.length ∧
      F_g = idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩)
        (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩) := by assumption
  have hlenCg_id : lenCg = lenCv := hlenCg_eq
  subst hlenCg_id
  -- Call 2: `traceGMasks`
  sep_apply (lcRun_free_split pRot F_g.length lenCv hFg_le_len)
  sep_apply (lcRun_free_split pDir F_g.length lenCv hFg_le_len)
  sep_apply (lcRun_free_split (hp + 10) F_g.length lenCv hFg_le_len)
  sep_apply (lcRun_free_split pOmG F_g.length lenCv hFg_le_len)
  have hFg_ex' : ∃ h : idx.c + Wall.lemma106L idx.p + 1 < idx.s,
      F_g = idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩)
        (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩) ∧
      F_g.length ≤ (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩).verts.length :=
    ⟨hg_lt', hFg_eq, hFg_le_len⟩
  sep_step from (⟨idx, wp, F_g⟩ : Σ idx : Lemma107Idx, LcRunCropWorkPtrs × List (Fin idx.T.map.F))
  have hOm_eq_Fg : (letterCrossCropDet idx).Ω_g.length = F_g.length := by assumption
  have hGam_eq : (letterCrossCropDet idx).Γ_gFlags.length = (letterCrossCropDet idx).Ω_g.length := by assumption
  -- Call 3: `traceR0`
  sep_step from (idx, wp)
  clear hpBufG0 hpBufR00 hsplitUsed hFg_ex'
  -- Call 4: `write10`
  sep_apply (show Assn.free hp 10 = Assn.list hp ([] ++ List.replicate 10 0) from rfl)
  sep_step from (⟨[], 10, hp + 10, pOmG, (letterCrossCropDet idx).Ω_g.length,
    pVMask, pEMask, pBX0, pBY0, pExt, pExt + 4, 0⟩ : Write10Input)
  let tp : LcRunCropTracePtrs :=
    { pTrace := hp, pGamG := hp + 10, pOmG := pOmG, pVMask := pVMask, pEMask := pEMask,
      pBX0 := pBX0, pBY0 := pBY0, pExt := pExt, pMCI0Old := pExt + 4 }
  sep_apply (show Assn.list hp (([] ++ [hp + 10, pOmG, (letterCrossCropDet idx).Ω_g.length,
      pVMask, pEMask, pBX0, pBY0, pExt, pExt + 4, 0]) ++ List.replicate (10 - 10) 0) *
      Assn.list (hp + 10) (letterCrossCropDet idx).Γ_gFlags * Assn.list pOmG (letterCrossCropDet idx).Ω_g *
      Assn.list pVMask (letterCrossCropDet idx).vMask_g * Assn.list pEMask (letterCrossCropDet idx).eMask_g *
      Assn.list pBX0 (letterCrossCropDet idx).bX0 * Assn.list pBY0 (letterCrossCropDet idx).bY0 *
      Assn.list pExt [(letterCrossCropDet idx).x0, (letterCrossCropDet idx).xLast,
        (letterCrossCropDet idx).yFirst, (letterCrossCropDet idx).yLast] *
      Assn.list (pExt + 4) (letterCrossCropDet idx).mCI0Old = lcRunCropTraceAssn idx tp from rfl)
  sep_apply (show Assn.free (hp + usedSz) rem = Assn.free cur rem by
    congr 1; dsimp only [usedSz, lenCv, nv, mv, Elen]; wr_omega)
  have hOm_le : (letterCrossCropDet idx).Ω_g.length ≤ lenCv := by wr_omega
  have htp_fits : tp.Fits idx w :=
    lcRunCropTrace_fits_helper hhp hlenCg_le hn_le hm_le hr_le hOm_le hGam_eq
      hpOmG hpVMask hpEMask hpBX0 hpBY0 hpExt rfl hpBufG hpRot hpDir hpBufR0 hcur
  have hcur_le0 : cur ≤ hp + lcRunCropTraceSpace idx.cylEnc.length := by dsimp only [lcRunCropTraceSpace]; wr_omega
  dsimp only [lcWrite10Cost, lcRunCropTraceGRaysCost, lcRunCropTraceGMasksCost,
    lcRunCropTraceR0Cost, lcRunCropTraceCost] at *
  sep_step

end TraceDriverProof

end MinorDecomp
