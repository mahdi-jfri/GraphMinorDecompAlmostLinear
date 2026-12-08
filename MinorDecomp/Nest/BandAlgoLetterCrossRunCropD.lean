/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropD2
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Descriptor Writer (`BandAlgoLetterCrossRunCropD`)

Implements and verifies `lcRunCropWriteDesc`, writing the 46-word descriptor
`lcRunCropDesc idx crPt` at `pDesc` via four calls to `lcWrite10` plus six stores.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Explicit constant time cost of `lcRunCropWriteDesc`. -/
def lcRunCropWriteDescCost : ℕ := 1200

/-- Write the 46-word descriptor `lcRunCropDesc idx crPt` at `pDesc` via four calls to `lcWrite10`
plus six stores, reading scalars from `pWork`, `pTrace`, `pExt`, `pMeta`, and `pPostMeta`. -/
wram_def lcRunCropWriteDesc (write10 : ℕ)
    (g, pWork, pTrace, pMeta, pPostMeta, pOutMap, pOutCells,
     pSgG, pSgSites, pR0Verts, pKeptV, pKeptE, pXsub, pYsub, pPcrop, pMCI0, pDesc) {
  nc := mem[pWork + 22]
  F := mem[pWork + 25]
  rCap := mem[pWork + 28]
  pOmG := mem[pTrace + 1]
  omLen := mem[pTrace + 2]
  pVMask := mem[pTrace + 3]
  pEMask := mem[pTrace + 4]
  pBX0 := mem[pTrace + 5]
  pBY0 := mem[pTrace + 6]
  pExt := mem[pTrace + 7]
  x0 := mem[pExt]
  xLast := mem[pExt + 1]
  yFirst := mem[pExt + 2]
  yLast := mem[pExt + 3]
  F' := mem[pMeta]
  n' := mem[pMeta + 1]
  m' := mem[pMeta + 2]
  gLen := mem[pMeta + 3]
  outO := mem[pMeta + 4]
  holeO := mem[pMeta + 5]
  xLen := mem[pMeta + 6]
  yLen := mem[pMeta + 7]
  kc := mem[pPostMeta]
  r0Len := mem[pPostMeta + 1]
  pcLen := mem[pPostMeta + 2]
  tp := mem[pPostMeta + 3]
  tv := mem[pPostMeta + 4]
  te := mem[pPostMeta + 5]
  qPF := pOutCells + 2 * nc
  qVF := qPF + rCap + nc + 1
  qEF := qVF + rCap + nc + 1
  t := write10(pDesc, 0, pOmG, pVMask, pEMask,
    pOutMap, pOutMap + F, pOutMap + 2 * F, pOutMap + 3 * F,
    pOutCells, pOutCells + nc, qPF)
  t := write10(pDesc, 10, qPF + rCap, qVF, qVF + rCap, qEF, qEF + rCap,
    pSgG, pSgSites, pR0Verts, pKeptV, pKeptE)
  t := write10(pDesc, 20, pBX0, pBY0, pXsub, pYsub, pPcrop, pMCI0,
    g, x0, xLast, yFirst)
  t := write10(pDesc, 30, yLast, outO, holeO, omLen, F', kc, gLen, n', m', r0Len)
  mem[pDesc + 40] := xLen
  mem[pDesc + 41] := yLen
  mem[pDesc + 42] := pcLen
  mem[pDesc + 43] := tp
  mem[pDesc + 44] := tv
  mem[pDesc + 45] := te
  return 0
}

/-- Specification of `lcRunCropWriteDesc`. -/
noncomputable def lcRunCropWriteDescSpec (w : ℕ) :
    Spec (Lemma107Idx × LcRunCropWorkPtrs × LcRunCropTracePtrs) where
  pre := fun (idx, wp, tp) args =>
    let cr := letterCrossCropDet idx
    let r0 := idx.c + 1
    let r0Len := if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts.length else 0
    let ops := cr.outerCells.map Cell.ports
    let ovs := cr.outerCells.map Cell.verts
    let oes := cr.outerCells.map Cell.edges
    let M := idx.T.map; let nc := idx.R.cells.length; let rCap := idx.R.encode.length
    ⨆ (pMeta : ℕ) (pPostMeta : ℕ) (pOutMap : ℕ) (pOutCells : ℕ)
      (pSgG : ℕ) (pSgSites : ℕ) (pR0Verts : ℕ) (pKeptV : ℕ) (pKeptE : ℕ)
      (pXsub : ℕ) (pYsub : ℕ) (pPcrop : ℕ) (pMCI0 : ℕ) (pDesc : ℕ),
      ⌜args = [cr.g, wp.pWork, tp.pTrace, pMeta, pPostMeta, pOutMap, pOutCells,
               pSgG, pSgSites, pR0Verts, pKeptV, pKeptE, pXsub, pYsub, pPcrop, pMCI0, pDesc] ∧
        wp.pWork + 30 < 2 ^ w ∧ tp.pTrace + 10 < 2 ^ w ∧ tp.pExt + 4 < 2 ^ w ∧
        pMeta + 8 < 2 ^ w ∧ pPostMeta + 6 < 2 ^ w ∧ pDesc + 46 < 2 ^ w ∧
        pOutMap + 4 * M.F < 2 ^ w ∧
        pOutCells + 2 * nc + 3 * (rCap + nc + 1) < 2 ^ w ∧
        pSgG < 2 ^ w ∧ pSgSites < 2 ^ w ∧ pR0Verts < 2 ^ w ∧ pKeptV < 2 ^ w ∧ pKeptE < 2 ^ w ∧
        pXsub < 2 ^ w ∧ pYsub < 2 ^ w ∧ pPcrop < 2 ^ w ∧ pMCI0 < 2 ^ w ∧
        cr.g < 2 ^ w ∧ 46 < 2 ^ w⌝ *
      Assn.list wp.pWork (lcRunCropWorkDesc idx wp) *
      Assn.list tp.pTrace (lcRunCropTraceDesc idx tp) *
      Assn.list tp.pExt [cr.x0, cr.xLast, cr.yFirst, cr.yLast] *
      Assn.list pMeta [cr.M_out.F, cr.S_g.graph.n, cr.S_g.graph.m, cr.S_g.graph.encode.length,
        cr.outer_out, cr.hole_out, cr.X_sub.length, cr.Y_sub.length] *
      Assn.list pPostMeta [cr.outerCells.length, r0Len, cr.P_crop.encode.length,
        ops.flatten.length, ovs.flatten.length, oes.flatten.length] *
      Assn.free pDesc 46
  post := fun (idx, wp, tp) args ret =>
    let cr := letterCrossCropDet idx
    let r0 := idx.c + 1
    let r0Len := if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts.length else 0
    let ops := cr.outerCells.map Cell.ports
    let ovs := cr.outerCells.map Cell.verts
    let oes := cr.outerCells.map Cell.edges
    let M := idx.T.map; let nc := idx.R.cells.length; let rCap := idx.R.encode.length
    ⨆ (pMeta : ℕ) (pPostMeta : ℕ) (pOutMap : ℕ) (pOutCells : ℕ)
      (pSgG : ℕ) (pSgSites : ℕ) (pR0Verts : ℕ) (pKeptV : ℕ) (pKeptE : ℕ)
      (pXsub : ℕ) (pYsub : ℕ) (pPcrop : ℕ) (pMCI0 : ℕ) (pDesc : ℕ),
      let qPF := pOutCells + 2 * nc
      let qVF := qPF + rCap + nc + 1
      let qEF := qVF + rCap + nc + 1
      let crPt : LcRunCropPtrs :=
        { pDesc := pDesc, pOmG := tp.pOmG, pVMask := tp.pVMask, pEMask := tp.pEMask,
          pOutT0 := pOutMap, pOutT1 := pOutMap + M.F, pOutT2 := pOutMap + 2 * M.F,
          pOutLb := pOutMap + 3 * M.F,
          pOutFace := pOutCells, pOutNp := pOutCells + nc,
          pOutPF := qPF, pOutPO := qPF + rCap,
          pOutVF := qVF, pOutVO := qVF + rCap,
          pOutEF := qEF, pOutEO := qEF + rCap,
          pSgG := pSgG, pSgSites := pSgSites, pR0Verts := pR0Verts,
          pKeptV := pKeptV, pKeptE := pKeptE, pBX0 := tp.pBX0, pBY0 := tp.pBY0,
          pXsub := pXsub, pYsub := pYsub, pPcrop := pPcrop, pMCI0 := pMCI0 }
      ⌜args = [cr.g, wp.pWork, tp.pTrace, pMeta, pPostMeta, pOutMap, pOutCells,
               pSgG, pSgSites, pR0Verts, pKeptV, pKeptE, pXsub, pYsub, pPcrop, pMCI0, pDesc] ∧
        ret = 0⌝ *
      Assn.list wp.pWork (lcRunCropWorkDesc idx wp) *
      Assn.list tp.pTrace (lcRunCropTraceDesc idx tp) *
      Assn.list tp.pExt [cr.x0, cr.xLast, cr.yFirst, cr.yLast] *
      Assn.list pMeta [cr.M_out.F, cr.S_g.graph.n, cr.S_g.graph.m, cr.S_g.graph.encode.length,
        cr.outer_out, cr.hole_out, cr.X_sub.length, cr.Y_sub.length] *
      Assn.list pPostMeta [cr.outerCells.length, r0Len, cr.P_crop.encode.length,
        ops.flatten.length, ovs.flatten.length, oes.flatten.length] *
      Assn.list pDesc (lcRunCropDesc idx crPt)

end

private lemma lcRunCropWriteDesc_work_getElems (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs)
    {D : List ℕ} (hD : lcRunCropWorkDesc idx wp = D) :
    ∃ hL : D.length = 30,
    D[22]'(by wr_omega) = idx.R.cells.length ∧ D[25]'(by wr_omega) = idx.T.map.F ∧
    D[28]'(by wr_omega) = idx.R.encode.length := by
  subst hD; exact ⟨rfl, rfl, rfl, rfl⟩

section WriteDescProof

attribute [local irreducible] letterCrossCropDet cylParts encParts Lemma107Idx.cylEnc
  TracedMap.fullTrace lcSideMaskDet lcChordTabDet lcEdgeCellTabDet lcNodeMaskDet

private lemma lcRunCropWriteDesc_trace_getElems (idx : Lemma107Idx) (tp : LcRunCropTracePtrs)
    {TD : List ℕ} (hTD : lcRunCropTraceDesc idx tp = TD) :
    ∃ hL : TD.length = 10,
    TD[1]'(by wr_omega) = tp.pOmG ∧ TD[2]'(by wr_omega) = (letterCrossCropDet idx).Ω_g.length ∧
    TD[3]'(by wr_omega) = tp.pVMask ∧ TD[4]'(by wr_omega) = tp.pEMask ∧
    TD[5]'(by wr_omega) = tp.pBX0 ∧ TD[6]'(by wr_omega) = tp.pBY0 ∧
    TD[7]'(by wr_omega) = tp.pExt := by
  subst hTD; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma lcRun_desc_tail6 (A : List ℕ) (hA : A.length = 40) (a b c d e f : ℕ) :
    (((((((A ++ List.replicate 6 0).set 40 a).set 41 b).set 42 c).set 43 d).set 44 e).set 45 f) =
      A ++ [a, b, c, d, e, f] := by
  rw [glue_set_after A a (by wr_omega) hA.symm]
  rw [glue_set_after (A ++ [a]) b (by wr_omega) (by simp [hA])]
  rw [glue_set_after (A ++ [a] ++ [b]) c (by wr_omega) (by simp [hA])]
  rw [glue_set_after (A ++ [a] ++ [b] ++ [c]) d (by wr_omega) (by simp [hA])]
  rw [glue_set_after (A ++ [a] ++ [b] ++ [c] ++ [d]) e (by wr_omega) (by simp [hA])]
  rw [glue_set_after (A ++ [a] ++ [b] ++ [c] ++ [d] ++ [e]) f (by wr_omega) (by simp [hA])]
  simp [List.append_assoc]

set_option maxHeartbeats 800000 in
/-- Verification of `lcRunCropWriteDesc` with explicit constant cost. -/
public theorem lcRunCropWriteDesc_meets {w : ℕ} {p : Program} {fn write10 : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropWriteDesc write10))
    (hW10 : Meets w p write10 ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost)) :
    Meets w p fn ((lcRunCropWriteDescSpec w).withCost fun _ _ => lcRunCropWriteDescCost) := by
  sep_enter ⟨idx, wp, tp⟩ with hwpW htpT htpE hpMeta hpPM hpDesc hpOM hpOC
    hpSgG hpSgS hpR0 hpKV hpKE hpXs hpYs hpPc hpMCI hgw hw46
  generalize hD_eq : lcRunCropWorkDesc idx wp = D
  obtain ⟨hDL, hD22, hD25, hD28⟩ := lcRunCropWriteDesc_work_getElems idx wp hD_eq
  generalize hTD_eq : lcRunCropTraceDesc idx tp = TD
  obtain ⟨hTDL, hTD1, hTD2, hTD3, hTD4, hTD5, hTD6, hTD7⟩ :=
    lcRunCropWriteDesc_trace_getElems idx tp hTD_eq
  generalize hcr_eq : letterCrossCropDet idx = cr at *
  have hLinks : lcRunCropWorkDesc idx wp = D ∧ lcRunCropTraceDesc idx tp = TD ∧
      letterCrossCropDet idx = cr := ⟨hD_eq, hTD_eq, hcr_eq⟩
  clear hD_eq hTD_eq hcr_eq
  sep_step; rw [hD22] at *; sep_step; rw [hD25] at *; sep_step; rw [hD28] at *
  sep_step; rw [hTD1] at *; sep_step; rw [hTD2] at *; sep_step; rw [hTD3] at *; sep_step; rw [hTD4] at *
  sep_step; rw [hTD5] at *; sep_step; rw [hTD6] at *; sep_step; rw [hTD7] at *
  clear hD22 hD25 hD28 hTD1 hTD2 hTD3 hTD4 hTD5 hTD6 hTD7
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hx0; subst x0
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hxLast; subst xLast
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hyFirst; subst yFirst
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hyLast; subst yLast
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hF'; subst F'
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn'; subst n'
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hm'; subst m'
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hgLen; subst gLen
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at houtO; subst outO
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hholeO; subst holeO
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hxLen; subst xLen
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hyLen; subst yLen
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hkc; subst kc
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hr0Len; subst r0Len
  let r0Len := if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpcLen; subst pcLen
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at htp_1; subst tp_1
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at htv; subst tv
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hte; subst te
  sep_step; sep_step; sep_step
  sep_apply (show Assn.free pDesc 46 = Assn.list pDesc ([] ++ List.replicate 46 0) from rfl)
  sep_step from (⟨[], 46, tp.pOmG, tp.pVMask, tp.pEMask,
    pOutMap, pOutMap + idx.T.map.F, pOutMap + 2 * idx.T.map.F, pOutMap + 3 * idx.T.map.F,
    pOutCells, pOutCells + idx.R.cells.length, qPF⟩ : Write10Input)
  sep_step from (⟨[tp.pOmG, tp.pVMask, tp.pEMask,
    pOutMap, pOutMap + idx.T.map.F, pOutMap + 2 * idx.T.map.F, pOutMap + 3 * idx.T.map.F,
    pOutCells, pOutCells + idx.R.cells.length, qPF], 36,
    qPF + idx.R.encode.length, qVF, qVF + idx.R.encode.length, qEF, qEF + idx.R.encode.length,
    pSgG, pSgSites, pR0Verts, pKeptV, pKeptE⟩ : Write10Input)
  sep_step from (⟨[tp.pOmG, tp.pVMask, tp.pEMask,
    pOutMap, pOutMap + idx.T.map.F, pOutMap + 2 * idx.T.map.F, pOutMap + 3 * idx.T.map.F,
    pOutCells, pOutCells + idx.R.cells.length, qPF,
    qPF + idx.R.encode.length, qVF, qVF + idx.R.encode.length, qEF, qEF + idx.R.encode.length,
    pSgG, pSgSites, pR0Verts, pKeptV, pKeptE], 26,
    tp.pBX0, tp.pBY0, pXsub, pYsub, pPcrop, pMCI0, cr.g, cr.x0, cr.xLast, cr.yFirst⟩ : Write10Input)
  sep_step from (⟨[tp.pOmG, tp.pVMask, tp.pEMask,
    pOutMap, pOutMap + idx.T.map.F, pOutMap + 2 * idx.T.map.F, pOutMap + 3 * idx.T.map.F,
    pOutCells, pOutCells + idx.R.cells.length, qPF,
    qPF + idx.R.encode.length, qVF, qVF + idx.R.encode.length, qEF, qEF + idx.R.encode.length,
    pSgG, pSgSites, pR0Verts, pKeptV, pKeptE,
    tp.pBX0, tp.pBY0, pXsub, pYsub, pPcrop, pMCI0, cr.g, cr.x0, cr.xLast, cr.yFirst], 16,
    cr.yLast, cr.outer_out, cr.hole_out, cr.Ω_g.length, cr.M_out.F, cr.outerCells.length,
    cr.S_g.graph.encode.length, cr.S_g.graph.n, cr.S_g.graph.m, r0Len⟩ : Write10Input)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [lcRun_desc_tail6 _ rfl]
  have hdesc_eq :
      ([tp.pOmG, tp.pVMask, tp.pEMask,
        pOutMap, pOutMap + idx.T.map.F, pOutMap + 2 * idx.T.map.F, pOutMap + 3 * idx.T.map.F,
        pOutCells, pOutCells + idx.R.cells.length, qPF,
        qPF + idx.R.encode.length, qVF, qVF + idx.R.encode.length, qEF, qEF + idx.R.encode.length,
        pSgG, pSgSites, pR0Verts, pKeptV, pKeptE,
        tp.pBX0, tp.pBY0, pXsub, pYsub, pPcrop, pMCI0, cr.g, cr.x0, cr.xLast, cr.yFirst] ++
       [cr.yLast, cr.outer_out, cr.hole_out, cr.Ω_g.length, cr.M_out.F, cr.outerCells.length,
        cr.S_g.graph.encode.length, cr.S_g.graph.n, cr.S_g.graph.m, r0Len]) ++
      [cr.X_sub.length, cr.Y_sub.length, cr.P_crop.encode.length,
       (cr.outerCells.map Cell.ports).flatten.length,
       (cr.outerCells.map Cell.verts).flatten.length,
       (cr.outerCells.map Cell.edges).flatten.length] =
      lcRunCropDesc idx
        { pDesc := pDesc, pOmG := tp.pOmG, pVMask := tp.pVMask, pEMask := tp.pEMask,
          pOutT0 := pOutMap, pOutT1 := pOutMap + idx.T.map.F,
          pOutT2 := pOutMap + 2 * idx.T.map.F, pOutLb := pOutMap + 3 * idx.T.map.F,
          pOutFace := pOutCells, pOutNp := pOutCells + idx.R.cells.length,
          pOutPF := qPF, pOutPO := qPF + idx.R.encode.length,
          pOutVF := qVF, pOutVO := qVF + idx.R.encode.length,
          pOutEF := qEF, pOutEO := qEF + idx.R.encode.length,
          pSgG := pSgG, pSgSites := pSgSites, pR0Verts := pR0Verts,
          pKeptV := pKeptV, pKeptE := pKeptE, pBX0 := tp.pBX0, pBY0 := tp.pBY0,
          pXsub := pXsub, pYsub := pYsub, pPcrop := pPcrop, pMCI0 := pMCI0 } := by
    rw [← hLinks.2.2]; rfl
  rw [hdesc_eq]
  dsimp only [lcWrite10Cost, lcRunCropWriteDescCost] at *
  refine SE.ret (EvalsTo.const (by wr_omega)) rfl rfl ?_
  dsimp only [Spec.withCost, lcRunCropWriteDescSpec]
  rw [hLinks.1, hLinks.2.1, hLinks.2.2]
  sep_exists pMeta, pPostMeta, pOutMap, pOutCells, pSgG, pSgSites, pR0Verts,
    pKeptV, pKeptE, pXsub, pYsub, pPcrop, pMCI0, pDesc
  simp only [Expr.size]; wr_omega

end WriteDescProof

end MinorDecomp
