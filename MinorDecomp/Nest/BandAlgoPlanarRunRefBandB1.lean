/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandA
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Stage (c) Part B1 (`BandAlgoPlanarRunRefBandB1`)

Implements and verifies `lpRunRefBandB1`, which computes `(nS, pLen, vLen, eLen)` from the
Stage (a) and Stage (b) descriptors, writes the 28-word Stage (c) output descriptor at `hp`
via `writeDescP`, and concatenates the 3 surface-cell CSR tables (terminals, verts, edges) via
`finishCsrP`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Concrete Stage (c) output pointer record constructed by `lpRunRefBandB`. -/
noncomputable def lpRunRefBandOutPtrs (c : LpRunRefBandCoreIn) (m : LpRunRefBandMid) :
    LpRunRefBandPtrs :=
  let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
  let sR := bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩
  let nS := c.cr.outerCells.length + c.rc2.rectCells.length
  let pLen := (c.cr.outerCells.map Cell.ports).flatten.length +
    (c.rc2.rectCells.map Cell.ports).flatten.length
  let vLen := (c.cr.outerCells.map Cell.verts).flatten.length +
    (c.rc2.rectCells.map Cell.verts).flatten.length
  let eLen := (c.cr.outerCells.map Cell.edges).flatten.length +
    (c.rc2.rectCells.map Cell.edges).flatten.length
  let c0 := c.hp + 28 + lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP
  { pDesc := c.hp, pRefT0 := m.pRefT0, pRefT1 := m.pRefT1, pRefT2 := m.pRefT2, pRefLb := m.pRefLb
    pSurfFace := c0, pSurfNp := c0 + nS
    pSurfPF := c0 + nS + nS, pSurfPO := c0 + nS + nS + pLen
    pSurfVF := c0 + nS + nS + pLen + nS + 1
    pSurfVO := c0 + nS + nS + pLen + nS + 1 + vLen
    pSurfEF := c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1
    pSurfEO := c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen
    pSurfFA := c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen + nS + 1
    pSurfFB := c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen + nS + 1 + nS
    pSurfCh := c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen + nS + 1 + nS + nS
    pInG1 := c.hp + 47 + sA + sR, pInG2 := c.hp + 47 + sA + sR + c.rb.inG1.length }

/-- 28-word Stage (c) output descriptor list written at `pt.pDesc`. -/
def lpRunRefBandOutDesc (rb : PlanarRefBandDet) (pt : LpRunRefBandPtrs) : List ℕ :=
  let sps := rb.surfCells.map Cell.ports
  let svs := rb.surfCells.map Cell.verts
  let ses := rb.surfCells.map Cell.edges
  [pt.pRefT0, pt.pRefT1, pt.pRefT2, pt.pRefLb,
    pt.pSurfFace, pt.pSurfNp, pt.pSurfPF, pt.pSurfPO,
    pt.pSurfVF, pt.pSurfVO, pt.pSurfEF, pt.pSurfEO,
    pt.pSurfFA, pt.pSurfFB, pt.pSurfCh, pt.pInG1, pt.pInG2,
    rb.M_ref.F, rb.outer_ref, rb.f_open1, rb.f_open2,
    rb.surfCells.length, sps.flatten.length, svs.flatten.length, ses.flatten.length,
    rb.inG1.length, rb.inG2.length, rb.shift]

/-- Six input CSR arrays from `lpRunCropTabs` read by `lpRunRefBandB1`. -/
def lpRunRefBandCropCsr (cr : PlanarCropDet) (pt : LpRunCropPtrs) : Assn :=
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  Assn.list pt.pOutPF ops.flatten * Assn.list pt.pOutPO (csrListOffs ops) *
  Assn.list pt.pOutVF ovs.flatten * Assn.list pt.pOutVO (csrListOffs ovs) *
  Assn.list pt.pOutEF oes.flatten * Assn.list pt.pOutEO (csrListOffs oes)

/-- Six input CSR arrays from `lpRunRectTabs` read by `lpRunRefBandB1`. -/
def lpRunRefBandRectCsr (rc2 : PlanarRectDet) (pt : LpRunRectPtrs) : Assn :=
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  Assn.list pt.pRectPF rps.flatten * Assn.list pt.pRectPO (csrListOffs rps) *
  Assn.list pt.pRectVF rvs.flatten * Assn.list pt.pRectVO (csrListOffs rvs) *
  Assn.list pt.pRectEF res.flatten * Assn.list pt.pRectEO (csrListOffs res)

/-- Six concatenated surface-cell CSR output arrays written by `lpRunRefBandB1`. -/
def lpRunRefBandOutCsr (rb : PlanarRefBandDet) (pt : LpRunRefBandPtrs) : Assn :=
  let sps := rb.surfCells.map Cell.ports
  let svs := rb.surfCells.map Cell.verts
  let ses := rb.surfCells.map Cell.edges
  Assn.list pt.pSurfPF sps.flatten * Assn.list pt.pSurfPO (csrListOffs sps) *
  Assn.list pt.pSurfVF svs.flatten * Assn.list pt.pSurfVO (csrListOffs svs) *
  Assn.list pt.pSurfEF ses.flatten * Assn.list pt.pSurfEO (csrListOffs ses)

/-- Explicit linear time bound of `lpRunRefBandB1`. -/
def lpRunRefBandB1Cost (cr : PlanarCropDet) (rc2 : PlanarRectDet) : ℕ :=
  let ops := cr.outerCells.map Cell.ports; let rps := rc2.rectCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts; let rvs := rc2.rectCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges; let res := rc2.rectCells.map Cell.edges
  lpRunRefBandWriteDescCost +
  (lpRunRefBandConcatCsrCost ops rps + lpRunRefBandConcatCsrCost ovs rvs +
    lpRunRefBandConcatCsrCost oes res + 400) + 120

/-- Stage (c) part B1: computes surface-cell sizes, writes `outD` at `hp`, and concatenates
the three CSR tables (terminals, verts, edges). -/
wram_def lpRunRefBandB1 (writeDescP finishCsrP : ℕ) (pCropDesc, pRectDesc, hp, hpCells) {
  pSkelMeta := hp + 28
  pPasteMeta := hp + 36
  nS := mem[pCropDesc + 37] + mem[pRectDesc + 26]
  pLen := mem[pCropDesc + 46] + mem[pRectDesc + 27]
  vLen := mem[pCropDesc + 47] + mem[pRectDesc + 28]
  eLen := mem[pCropDesc + 48] + mem[pRectDesc + 29]
  u := writeDescP(hp, pSkelMeta, pPasteMeta, nS, pLen, vLen, eLen, hpCells)
  u := finishCsrP(pCropDesc, pRectDesc, hp)
  return 0
}

/-- Specification of `lpRunRefBandB1`. -/
noncomputable def lpRunRefBandB1Spec (w : ℕ) : Spec (LpRunRefBandCoreIn × LpRunRefBandMid) where
  pre := fun (c, m) args =>
    let c0 := c.hp + 28 + lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP
    let pt := lpRunRefBandOutPtrs c m
    let nS := c.cr.outerCells.length + c.rc2.rectCells.length
    let pLen := (c.cr.outerCells.map Cell.ports).flatten.length +
      (c.rc2.rectCells.map Cell.ports).flatten.length
    let vLen := (c.cr.outerCells.map Cell.verts).flatten.length +
      (c.rc2.rectCells.map Cell.verts).flatten.length
    let eLen := (c.cr.outerCells.map Cell.edges).flatten.length +
      (c.rc2.rectCells.map Cell.edges).flatten.length
    ⌜args = [c.ptCrop.pDesc, c.ptRect.pDesc, c.hp, c0] ∧ LpRunRefBandCoreValid c w⌝ *
    Assn.list c.ptCrop.pDesc c.cropD * lpRunRefBandCropCsr c.cr c.ptCrop *
    Assn.list c.ptRect.pDesc c.rectD * lpRunRefBandRectCsr c.rc2 c.ptRect *
    Assn.list (c.hp + 28) (lpRunRefBandSkelMeta c) *
    Assn.list (c.hp + 36) (lpRunRefBandPasteMeta c m.pRefT0 m.pRefT1 m.pRefT2 m.pRefLb m.pMapA m.pMapR) *
    Assn.free c.hp 28 *
    Assn.free pt.pSurfPF pLen * Assn.free pt.pSurfPO (nS + 1) *
    Assn.free pt.pSurfVF vLen * Assn.free pt.pSurfVO (nS + 1) *
    Assn.free pt.pSurfEF eLen * Assn.free pt.pSurfEO (nS + 1)
  post := fun (c, m) args ret =>
    let c0 := c.hp + 28 + lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP
    let pt := lpRunRefBandOutPtrs c m
    ⌜args = [c.ptCrop.pDesc, c.ptRect.pDesc, c.hp, c0] ∧ ret = 0⌝ *
    Assn.list c.ptCrop.pDesc c.cropD * lpRunRefBandCropCsr c.cr c.ptCrop *
    Assn.list c.ptRect.pDesc c.rectD * lpRunRefBandRectCsr c.rc2 c.ptRect *
    Assn.list (c.hp + 28) (lpRunRefBandSkelMeta c) *
    Assn.list (c.hp + 36) (lpRunRefBandPasteMeta c m.pRefT0 m.pRefT1 m.pRefT2 m.pRefLb m.pMapA m.pMapR) *
    Assn.list c.hp (lpRunRefBandOutDesc c.rb pt) *
    lpRunRefBandOutCsr c.rb pt

end

private lemma refBandB1_bounds {c : LpRunRefBandCoreIn} {m : LpRunRefBandMid} {w : ℕ}
    (hV : LpRunRefBandCoreValid c w) :
    let c0 := c.hp + 28 + lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP
    let pt := lpRunRefBandOutPtrs c m
    let nA := c.cr.outerCells.length; let nR := c.rc2.rectCells.length; let nS := nA + nR
    let pLen := (c.cr.outerCells.map Cell.ports).flatten.length +
      (c.rc2.rectCells.map Cell.ports).flatten.length
    let vLen := (c.cr.outerCells.map Cell.verts).flatten.length +
      (c.rc2.rectCells.map Cell.verts).flatten.length
    let eLen := (c.cr.outerCells.map Cell.edges).flatten.length +
      (c.rc2.rectCells.map Cell.edges).flatten.length
    c.hp + 28 < 2 ^ w ∧ c.hp + 28 + 8 < 2 ^ w ∧ c.hp + 36 + 10 < 2 ^ w ∧
    c0 + 16 * nS + 3 + pLen + vLen + eLen < 2 ^ w ∧
    pt.pSurfPF + pLen < 2 ^ w ∧ pt.pSurfPO + (nS + 1) < 2 ^ w ∧
    pt.pSurfVF + vLen < 2 ^ w ∧ pt.pSurfVO + (nS + 1) < 2 ^ w ∧
    pt.pSurfEF + eLen < 2 ^ w ∧ pt.pSurfEO + (nS + 1) < 2 ^ w ∧
    49 < 2 ^ w := by
  have hSp := hV.hSpaceW
  dsimp only [lpRunRefBandSpaceAt, lpRunRefBandSpaceA, lpRunRefBandSpaceB, lpRunRefBandOutPtrs] at hSp ⊢
  have hsA : bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩ =
      4 * c.cr.M_out.F + 66 * c.cr.outerCells.length + c.G.n + c.G.m + 11 := rfl
  have hsR : bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩ =
      4 * c.rc2.M_rect.F + 66 * c.rc2.rectCells.length + c.G.n + c.G.m + 11 := rfl
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma refBandB1_desc_eq {c : LpRunRefBandCoreIn} {m : LpRunRefBandMid}
    (hrb : c.rb = planarRefBandDet c.cr c.rc2) :
    let sM := lpRunRefBandSkelMeta c
    let pM := lpRunRefBandPasteMeta c m.pRefT0 m.pRefT1 m.pRefT2 m.pRefLb m.pMapA m.pMapR
    let nS := c.cr.outerCells.length + c.rc2.rectCells.length
    let pLen := (c.cr.outerCells.map Cell.ports).flatten.length +
      (c.rc2.rectCells.map Cell.ports).flatten.length
    let vLen := (c.cr.outerCells.map Cell.verts).flatten.length +
      (c.rc2.rectCells.map Cell.verts).flatten.length
    let eLen := (c.cr.outerCells.map Cell.edges).flatten.length +
      (c.rc2.rectCells.map Cell.edges).flatten.length
    let c0 := c.hp + 28 + lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP
    [pM.getD 0 0, pM.getD 1 0, pM.getD 2 0, pM.getD 3 0,
      c0, c0 + nS, c0 + nS + nS, c0 + nS + nS + pLen,
      c0 + nS + nS + pLen + nS + 1, c0 + nS + nS + pLen + nS + 1 + vLen,
      c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1,
      c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen,
      c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen + nS + 1,
      c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen + nS + 1 + nS,
      c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen + nS + 1 + nS + nS,
      sM.getD 4 0, sM.getD 5 0,
      pM.getD 4 0, pM.getD 5 0, pM.getD 6 0, pM.getD 7 0,
      nS, pLen, vLen, eLen,
      sM.getD 1 0, sM.getD 2 0, sM.getD 0 0] =
    lpRunRefBandOutDesc c.rb (lpRunRefBandOutPtrs c m) := by
  have hProj := lpRunRefBand_surfCells_proj c.cr c.rc2
  rw [← hrb] at hProj
  obtain ⟨hSL, _, _, hSP, hSV, hSE⟩ := hProj
  have hpL : (c.rb.surfCells.map Cell.ports).flatten.length =
      (c.cr.outerCells.map Cell.ports).flatten.length +
      (c.rc2.rectCells.map Cell.ports).flatten.length := by
    rw [hSP, List.flatten_append, List.length_append]
  have hvL : (c.rb.surfCells.map Cell.verts).flatten.length =
      (c.cr.outerCells.map Cell.verts).flatten.length +
      (c.rc2.rectCells.map Cell.verts).flatten.length := by
    rw [hSV, List.flatten_append, List.length_append]
  have heL : (c.rb.surfCells.map Cell.edges).flatten.length =
      (c.cr.outerCells.map Cell.edges).flatten.length +
      (c.rc2.rectCells.map Cell.edges).flatten.length := by
    rw [hSE, List.flatten_append, List.length_append]
  simp only [lpRunRefBandSkelMeta, lpRunRefBandPasteMeta, lpRunRefBandOutDesc, lpRunRefBandOutPtrs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    hSL, hpL, hvL, heL]

private lemma refBandB1_getElem_eq {L : List ℕ} {i v : ℕ} (hi : i < L.length) (h : L.getD i 0 = v) :
    L[i]'hi = v := by
  rw [← List.getD_eq_getElem L 0 hi]; exact h

/-- Verification of `lpRunRefBandB1`. -/
public theorem lpRunRefBandB1_meets {w : ℕ} {p : Program} {fn writeDescP finishCsrP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandB1 writeDescP finishCsrP))
    (hDesc : Meets w p writeDescP ((lpRunRefBandWriteDescSpec w).withCost fun _ _ =>
      lpRunRefBandWriteDescCost))
    (hCsr : Meets w p finishCsrP ((lpRunRefBandFinishCsrSpec w).withCost fun x _ =>
      lpRunRefBandFinishCsrCost x)) :
    Meets w p fn ((lpRunRefBandB1Spec w).withCost fun x _ =>
      lpRunRefBandB1Cost x.1.cr x.1.rc2) := by
  sep_enter ⟨c, m⟩ with hV
  have hBd := refBandB1_bounds (m := m) hV
  have hDescEq := refBandB1_desc_eq (m := m) hV.hrb
  have hProj := lpRunRefBand_surfCells_proj c.cr c.rc2
  rw [← hV.hrb] at hProj
  have hSP := hProj.2.2.2.1; have hSV := hProj.2.2.2.2.1; have hSE := hProj.2.2.2.2.2
  have hcDL := hV.hcSlots.1
  have hc9 := hV.hcSlots.2.2.2.2.2.2.2.2.1
  have hc10 := hV.hcSlots.2.2.2.2.2.2.2.2.2.1
  have hc11 := hV.hcSlots.2.2.2.2.2.2.2.2.2.2.1
  have hc12 := hV.hcSlots.2.2.2.2.2.2.2.2.2.2.2.1
  have hc13 := hV.hcSlots.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc14 := hV.hcSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc37 := hV.hcSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc46 := hV.hcSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc47 := hV.hcSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc48 := hV.hcSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrDL := hV.hrSlots.1
  have hr10 := hV.hrSlots.2.2.2.2.2.2.2.1
  have hr11 := hV.hrSlots.2.2.2.2.2.2.2.2.1
  have hr12 := hV.hrSlots.2.2.2.2.2.2.2.2.2.1
  have hr13 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.1
  have hr14 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.1
  have hr15 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr26 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr27 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr28 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr29 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcDescW := hV.hcFit.1
  have hcPFW := hV.hcFit.2.2.2.2.2.2.2.2.1; have hcPOW := hV.hcFit.2.2.2.2.2.2.2.2.2.1
  have hcVFW := hV.hcFit.2.2.2.2.2.2.2.2.2.2.1; have hcVOW := hV.hcFit.2.2.2.2.2.2.2.2.2.2.2.1
  have hcEFW := hV.hcFit.2.2.2.2.2.2.2.2.2.2.2.2.1; have hcEOW := hV.hcFit.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrDescW := hV.hrFit.1
  have hrPFW := hV.hrFit.2.2.2.2.2.2.2.1; have hrPOW := hV.hrFit.2.2.2.2.2.2.2.2.1
  have hrVFW := hV.hrFit.2.2.2.2.2.2.2.2.2.1; have hrVOW := hV.hrFit.2.2.2.2.2.2.2.2.2.2.1
  have hrEFW := hV.hrFit.2.2.2.2.2.2.2.2.2.2.2.1; have hrEOW := hV.hrFit.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hpDW, hpSMW, hpPMW, hc0W, hSPFW, hSPOW, hSVFW, hSVOW, hSEFW, hSEOW, h49w⟩ := hBd
  clear hV hProj
  generalize hsM : lpRunRefBandSkelMeta c = sM at hDescEq ⊢
  generalize hpM : lpRunRefBandPasteMeta c m.pRefT0 m.pRefT1 m.pRefT2 m.pRefLb m.pMapA m.pMapR = pM at hDescEq ⊢
  generalize hc0 : c.hp + 28 + lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP = c0 at hc0W hDescEq ⊢
  generalize hpt : lpRunRefBandOutPtrs c m = pt at hSPFW hSPOW hSVFW hSVOW hSEFW hSEOW hDescEq ⊢
  have hsML : sM.length = 8 := by rw [← hsM]; rfl
  have hpML : pM.length = 10 := by rw [← hpM]; rfl
  have h28w : 28 < 2 ^ w := by wr_omega
  have hUnfC : lpRunRefBandCropCsr c.cr c.ptCrop =
      Assn.list c.ptCrop.pOutPF (c.cr.outerCells.map Cell.ports).flatten *
      Assn.list c.ptCrop.pOutPO (csrListOffs (c.cr.outerCells.map Cell.ports)) *
      Assn.list c.ptCrop.pOutVF (c.cr.outerCells.map Cell.verts).flatten *
      Assn.list c.ptCrop.pOutVO (csrListOffs (c.cr.outerCells.map Cell.verts)) *
      Assn.list c.ptCrop.pOutEF (c.cr.outerCells.map Cell.edges).flatten *
      Assn.list c.ptCrop.pOutEO (csrListOffs (c.cr.outerCells.map Cell.edges)) := rfl
  have hUnfR : lpRunRefBandRectCsr c.rc2 c.ptRect =
      Assn.list c.ptRect.pRectPF (c.rc2.rectCells.map Cell.ports).flatten *
      Assn.list c.ptRect.pRectPO (csrListOffs (c.rc2.rectCells.map Cell.ports)) *
      Assn.list c.ptRect.pRectVF (c.rc2.rectCells.map Cell.verts).flatten *
      Assn.list c.ptRect.pRectVO (csrListOffs (c.rc2.rectCells.map Cell.verts)) *
      Assn.list c.ptRect.pRectEF (c.rc2.rectCells.map Cell.edges).flatten *
      Assn.list c.ptRect.pRectEO (csrListOffs (c.rc2.rectCells.map Cell.edges)) := rfl
  dsimp only [lpRunRefBandB1Cost]
  sep_apply hUnfC
  sep_apply hUnfR
  clear hUnfC hUnfR
  sep_step; sep_step
  try subst pSkelMeta
  try subst pPasteMeta
  have hc37e : c.cropD[37]'(by wr_omega) = c.cr.outerCells.length := refBandB1_getElem_eq (by wr_omega) hc37
  have hc46e : c.cropD[46]'(by wr_omega) = (c.cr.outerCells.map Cell.ports).flatten.length :=
    refBandB1_getElem_eq (by wr_omega) hc46
  have hc47e : c.cropD[47]'(by wr_omega) = (c.cr.outerCells.map Cell.verts).flatten.length :=
    refBandB1_getElem_eq (by wr_omega) hc47
  have hc48e : c.cropD[48]'(by wr_omega) = (c.cr.outerCells.map Cell.edges).flatten.length :=
    refBandB1_getElem_eq (by wr_omega) hc48
  have hr26e : c.rectD[26]'(by wr_omega) = c.rc2.rectCells.length := refBandB1_getElem_eq (by wr_omega) hr26
  have hr27e : c.rectD[27]'(by wr_omega) = (c.rc2.rectCells.map Cell.ports).flatten.length :=
    refBandB1_getElem_eq (by wr_omega) hr27
  have hr28e : c.rectD[28]'(by wr_omega) = (c.rc2.rectCells.map Cell.verts).flatten.length :=
    refBandB1_getElem_eq (by wr_omega) hr28
  have hr29e : c.rectD[29]'(by wr_omega) = (c.rc2.rectCells.map Cell.edges).flatten.length :=
    refBandB1_getElem_eq (by wr_omega) hr29
  sep_step; rw [hc37e, hr26e] at hnS; try subst nS
  sep_step; rw [hc46e, hr27e] at hpLen; try subst pLen
  sep_step; rw [hc47e, hr28e] at hvLen; try subst vLen
  sep_step; rw [hc48e, hr29e] at heLen; try subst eLen
  clear hc37e hc46e hc47e hc48e hr26e hr27e hr28e hr29e
  -- 1. `writeDescP`
  sep_step from (sM, pM, c.cr.outerCells.length + c.rc2.rectCells.length,
    (c.cr.outerCells.map Cell.ports).flatten.length + (c.rc2.rectCells.map Cell.ports).flatten.length,
    (c.cr.outerCells.map Cell.verts).flatten.length + (c.rc2.rectCells.map Cell.verts).flatten.length,
    (c.cr.outerCells.map Cell.edges).flatten.length + (c.rc2.rectCells.map Cell.edges).flatten.length,
    c0)
  rw [hDescEq]
  -- 2. `finishCsrP`
  generalize houtD : lpRunRefBandOutDesc c.rb pt = outD
  have hoL : outD.length = 28 := by rw [← houtD]; rfl
  have ho6 : outD.getD 6 0 = pt.pSurfPF := by rw [← houtD]; rfl
  have ho7 : outD.getD 7 0 = pt.pSurfPO := by rw [← houtD]; rfl
  have ho8 : outD.getD 8 0 = pt.pSurfVF := by rw [← houtD]; rfl
  have ho9 : outD.getD 9 0 = pt.pSurfVO := by rw [← houtD]; rfl
  have ho10 : outD.getD 10 0 = pt.pSurfEF := by rw [← houtD]; rfl
  have ho11 : outD.getD 11 0 = pt.pSurfEO := by rw [← houtD]; rfl
  have hLen1 : (c.cr.outerCells.map Cell.verts).length = (c.cr.outerCells.map Cell.ports).length := by simp
  have hLen2 : (c.cr.outerCells.map Cell.edges).length = (c.cr.outerCells.map Cell.ports).length := by simp
  have hLen3 : (c.rc2.rectCells.map Cell.verts).length = (c.rc2.rectCells.map Cell.ports).length := by simp
  have hLen4 : (c.rc2.rectCells.map Cell.edges).length = (c.rc2.rectCells.map Cell.ports).length := by simp
  have hc37' : c.cropD.getD 37 0 = (c.cr.outerCells.map Cell.ports).length := by
    rw [List.length_map]; exact hc37
  have hr26' : c.rectD.getD 26 0 = (c.rc2.rectCells.map Cell.ports).length := by
    rw [List.length_map]; exact hr26
  have hnA_eq : c.cr.outerCells.length = (c.cr.outerCells.map Cell.ports).length := (List.length_map ..).symm
  have hnR_eq : c.rc2.rectCells.length = (c.rc2.rectCells.map Cell.ports).length := (List.length_map ..).symm
  rw [hnA_eq] at hcPOW hcVOW hcEOW hSPOW hSVOW hSEOW ⊢
  rw [hnR_eq] at hrPOW hrVOW hrEOW hSPOW hSVOW hSEOW ⊢
  simp only [← hc9, ← hc10, ← hc11, ← hc12, ← hc13, ← hc14,
    ← hr10, ← hr11, ← hr12, ← hr13, ← hr14, ← hr15,
    ← ho6, ← ho7, ← ho8, ← ho9, ← ho10, ← ho11]
    at hcPFW hcPOW hcVFW hcVOW hcEFW hcEOW hrPFW hrPOW hrVFW hrVOW hrEFW hrEOW
       hSPFW hSPOW hSVFW hSVOW hSEFW hSEOW ⊢
  have hKeep := (⟨hsM, hpM, hc0, hpt, houtD, hc9, hc10, hc11, hc12, hc13, hc14,
    hr10, hr11, hr12, hr13, hr14, hr15, ho6, ho7, ho8, ho9, ho10, ho11⟩ :
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hsM hpM hc0 hpt houtD hDescEq hsML hpML h28w hc0W hpSMW hpPMW hnA_eq hnR_eq hc37 hr26
    hc9 hc10 hc11 hc12 hc13 hc14 hr10 hr11 hr12 hr13 hr14 hr15 ho6 ho7 ho8 ho9 ho10 ho11
  sep_step from (LpRunRefBandFinishCsrInput.mk
    (c.cr.outerCells.map Cell.ports) (c.rc2.rectCells.map Cell.ports)
    (c.cr.outerCells.map Cell.verts) (c.rc2.rectCells.map Cell.verts)
    (c.cr.outerCells.map Cell.edges) (c.rc2.rectCells.map Cell.edges)
    c.cropD c.rectD outD)
  obtain ⟨hsM, hpM, hc0, hpt, houtD, hc9, hc10, hc11, hc12, hc13, hc14,
    hr10, hr11, hr12, hr13, hr14, hr15, ho6, ho7, ho8, ho9, ho10, ho11⟩ := hKeep
  simp only [hc9, hc10, hc11, hc12, hc13, hc14, hr10, hr11, hr12, hr13, hr14, hr15,
    ho6, ho7, ho8, ho9, ho10, ho11]
  rw [← hSP, ← hSV, ← hSE]
  refine SE.ret (EvalsTo.const (by wr_omega)) rfl rfl ?_
  dsimp only [Spec.withCost, lpRunRefBandB1Spec, List.foldr, lpRunRefBandCropCsr,
    lpRunRefBandRectCsr, lpRunRefBandOutCsr]
  rw [← hsM, ← hpM, ← hc0, ← hpt, ← houtD]
  sep_entail
  dsimp [Expr.size, lpRunRefBandFinishCsrCost]; wr_omega

end MinorDecomp
