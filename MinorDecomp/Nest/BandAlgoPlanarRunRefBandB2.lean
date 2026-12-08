/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandB1
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Stage (c) Part B2 (`BandAlgoPlanarRunRefBandB2`)

Implements and verifies `lpRunRefBandB2`, which loads `hpR` from `hp + 46` and dispatches
`finishMetaP` to fill the 5 surface-cell metadata tables (`surfFace`, `surfNp`, `surfFA`,
`surfFB`, `surfCh`) and proves `LpSurfChordOk c.rb (lpRunRefBandSurfCh c)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Concrete remapped 10-word chord table produced by Stage (c). -/
noncomputable def lpRunRefBandSurfCh (c : LpRunRefBandCoreIn) : List ℕ :=
  let nA := c.cr.outerCells.length
  let nR := c.rc2.rectCells.length
  let chA := lcRefineChordTabDet c.cr.M_out.F c.rb.M_A c.cr.outerCells nA
  let chR := lcRefineChordTabDet c.rc2.M_rect.F c.rb.M_R c.rc2.rectCells nR
  let mapA := tab c.rb.M_A.F c.xP.mapAFn
  let mapR := tab c.rb.M_R.F c.xP.mapRFn
  lpRunRefBandRemapTab mapA chA nA ++ lpRunRefBandRemapTab mapR chR nR

/-- Five surface-cell metadata output arrays written by `lpRunRefBandB2`. -/
noncomputable def lpRunRefBandOutMeta (c : LpRunRefBandCoreIn) (pt : LpRunRefBandPtrs) : Assn :=
  Assn.list pt.pSurfFace (c.rb.surfCells.map Cell.face) *
  Assn.list pt.pSurfNp (c.rb.surfCells.map fun x => x.ports.length) *
  Assn.list pt.pSurfFA c.rb.surfFaceAs *
  Assn.list pt.pSurfFB c.rb.surfFaceBs *
  Assn.list pt.pSurfCh (lpRunRefBandSurfCh c)

/-- Explicit linear time bound of `lpRunRefBandB2`. -/
def lpRunRefBandB2Cost (cr : PlanarCropDet) (rc2 : PlanarRectDet) : ℕ :=
  lpRunRefBandFinishMetaCost cr.outerCells.length rc2.rectCells.length + 80

/-- Stage (c) part B2: loads `hpR` from `hp + 46` and calls `finishMetaP`. -/
wram_def lpRunRefBandB2 (finishMetaP : ℕ) (pCropDesc, pRectDesc, hp) {
  pPasteMeta := hp + 36
  pSave := hp + 46
  hpA := hp + 47
  hpR := mem[pSave]
  u := finishMetaP(pCropDesc, pRectDesc, hpA, hpR, pPasteMeta, hp)
  return 0
}

/-- Specification of `lpRunRefBandB2`. -/
noncomputable def lpRunRefBandB2Spec (w : ℕ) : Spec (LpRunRefBandCoreIn × LpRunRefBandMid) where
  pre := fun (c, m) args =>
    let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
    let pt := lpRunRefBandOutPtrs c m
    let nS := c.cr.outerCells.length + c.rc2.rectCells.length
    ⌜args = [c.ptCrop.pDesc, c.ptRect.pDesc, c.hp] ∧
      LpRunRefBandCoreValid c w ∧ lpRunRefBandMidOk c m w⌝ *
    Assn.list c.ptCrop.pDesc c.cropD * Assn.list c.ptRect.pDesc c.rectD *
    Assn.list c.ptCrop.pOutNp (c.cr.outerCells.map fun x => x.ports.length) *
    Assn.list c.ptRect.pRectNp (c.rc2.rectCells.map fun x => x.ports.length) *
    ((c.hp + 46) ↦ (c.hp + 47 + sA)) *
    Assn.list (c.hp + 36) (lpRunRefBandPasteMeta c m.pRefT0 m.pRefT1 m.pRefT2 m.pRefLb m.pMapA m.pMapR) *
    Assn.list (c.hp + 47) (lpRunRefBandAnnDesc c m.poA) *
    Assn.list (c.hp + 47 + sA) (lpRunRefBandRectRefDesc c m.poR) *
    Assn.list c.hp (lpRunRefBandOutDesc c.rb pt) *
    lpRunRefBandA1Cells c m.poA m.poR *
    Assn.list m.pMapA (tab c.rb.M_A.F c.xP.mapAFn) *
    Assn.list m.pMapR (tab c.rb.M_R.F c.xP.mapRFn) *
    Assn.free pt.pSurfFace nS * Assn.free pt.pSurfNp nS *
    Assn.free pt.pSurfFA nS * Assn.free pt.pSurfFB nS *
    Assn.free pt.pSurfCh (10 * nS)
  post := fun (c, m) args ret =>
    let pt := lpRunRefBandOutPtrs c m
    ⌜args = [c.ptCrop.pDesc, c.ptRect.pDesc, c.hp] ∧ ret = 0⌝ *
    Assn.list c.ptCrop.pDesc c.cropD * Assn.list c.ptRect.pDesc c.rectD *
    Assn.list c.ptCrop.pOutNp (c.cr.outerCells.map fun x => x.ports.length) *
    Assn.list c.ptRect.pRectNp (c.rc2.rectCells.map fun x => x.ports.length) *
    Assn.list c.hp (lpRunRefBandOutDesc c.rb pt) *
    lpRunRefBandOutMeta c pt

/-- The concrete chord table `lpRunRefBandSurfCh c` satisfies `LpSurfChordOk c.rb`. -/
theorem lpRunRefBand_surfCh_ok {c : LpRunRefBandCoreIn} {w : ℕ}
    (hV : LpRunRefBandCoreValid c w) :
    LpSurfChordOk c.rb (lpRunRefBandSurfCh c) := by
  have hPF := lpRunRefBand_paste_fields hV.hrb hV.hxP
  have hsch := hPF.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hmapA_get : ∀ z < c.rb.M_A.F, (tab c.rb.M_A.F c.xP.mapAFn).getD z 0 = c.xP.mapAFn z :=
    fun z hz => by rw [List.getD_eq_getElem _ _ (by simp; wr_omega), surf_getElem_tab]
  have hmapR_get : ∀ z < c.rb.M_R.F, (tab c.rb.M_R.F c.xP.mapRFn).getD z 0 = c.xP.mapRFn z :=
    fun z hz => by rw [List.getD_eq_getElem _ _ (by simp; wr_omega), surf_getElem_tab]
  have hsfa := hPF.2.2.2.2.2.2.2.2.2.2.2.1
  -- The two renumberings come from pastes, so they keep the order of the flags.
  have hmonoA : Monotone c.xP.mapAFn := fun a b h => by
    rw [hV.hxP]
    exact lcPasteNDet_inL_mono _ _ _ _ (lcPasteNDet_inL_mono _ _ _ _ h)
  have hmonoR : Monotone c.xP.mapRFn := fun a b h => by
    rw [hV.hxP]
    exact lcPasteNDet_inR_mono _ _ _ _ h
  have hok := lpRunRefBand_surfChordOk hV.hF c.xP.mapAFn c.xP.mapRFn
    (tab c.rb.M_A.F c.xP.mapAFn) (tab c.rb.M_R.F c.xP.mapRFn)
    (by rw [← hV.hrb]; exact hsch)
    (by rw [← hV.hrb]; exact hsfa) hmonoA hmonoR
    (by rw [← hV.hrb]; exact hmapA_get)
    (by rw [← hV.hrb]; exact hmapR_get)
  simpa only [lpRunRefBandSurfCh, ← hV.hrb] using hok

end

private lemma refBandB2_map_tab_eq (L : List ℕ) (n : ℕ) (f : ℕ → ℕ) (h : ∀ z ∈ L, z < n) :
    L.map ((tab n f).getD · 0) = L.map f := by
  apply List.map_congr_left
  intro z hz
  have hz' := h z hz
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), surf_getElem_tab]

private lemma refBandB2_ch_slice_bd (ch : List ℕ) (n F : ℕ) (hL : 10 * n ≤ ch.length)
    (h : ∀ k < n, ∀ s, 4 ≤ s → s < 10 → ch.getD (10 * k + s) 0 < F) :
    ∀ k < n, ∀ z ∈ (ch.drop (10 * k + 4)).take 6, z < F := by
  intro k hk z hz
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
  have hj6 : j < 6 := by simp at hj; wr_omega
  have hidx : 10 * k + (4 + j) < ch.length := by wr_omega
  simp only [List.getElem_take, List.getElem_drop]
  have hgd := List.getD_eq_getElem ch 0 hidx
  have heq : ch[10 * k + 4 + j]'(by wr_omega) = ch[10 * k + (4 + j)]'hidx := by congr 1; wr_omega
  rw [heq, ← hgd]
  exact h k hk (4 + j) (by wr_omega) (by wr_omega)

private lemma refBandB2_meta_facts {c : LpRunRefBandCoreIn} {m : LpRunRefBandMid} {w : ℕ}
    (hV : LpRunRefBandCoreValid c w) :
    let nA := c.cr.outerCells.length; let nR := c.rc2.rectCells.length
    let chA := lcRefineChordTabDet c.cr.M_out.F c.rb.M_A c.cr.outerCells nA
    let chR := lcRefineChordTabDet c.rc2.M_rect.F c.rb.M_R c.rc2.rectCells nR
    let mapA := tab c.rb.M_A.F c.xP.mapAFn; let mapR := tab c.rb.M_R.F c.xP.mapRFn
    let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
    let pt := lpRunRefBandOutPtrs c m
    c.rb.faceAs_A.length = nA ∧ c.rb.faceBs_A.length = nA ∧
    c.rb.faceAs_R.length = nR ∧ c.rb.faceBs_R.length = nR ∧
    chA.length = 10 * nA ∧ chR.length = 10 * nR ∧
    mapA.length = c.rb.M_A.F ∧ mapR.length = c.rb.M_R.F ∧
    (∀ z ∈ c.rb.faceAs_A, z < mapA.length) ∧ (∀ z ∈ c.rb.faceBs_A, z < mapA.length) ∧
    (∀ z ∈ c.rb.faceAs_R, z < mapR.length) ∧ (∀ z ∈ c.rb.faceBs_R, z < mapR.length) ∧
    (∀ k < nA, ∀ z ∈ (chA.drop (10 * k + 4)).take 6, z < mapA.length) ∧
    (∀ k < nR, ∀ z ∈ (chR.drop (10 * k + 4)).take 6, z < mapR.length) ∧
    c.rb.faceAs_A.map (mapA.getD · 0) ++ c.rb.faceAs_R.map (mapR.getD · 0) = c.rb.surfFaceAs ∧
    c.rb.faceBs_A.map (mapA.getD · 0) ++ c.rb.faceBs_R.map (mapR.getD · 0) = c.rb.surfFaceBs ∧
    c.rb.surfCells.map Cell.face = c.rb.surfFaceAs ∧
    c.rb.surfCells.map (fun x => x.ports.length) =
      c.cr.outerCells.map (fun x => x.ports.length) ++ c.rc2.rectCells.map (fun x => x.ports.length) ∧
    c.hp + 47 + 11 < 2 ^ w ∧ c.hp + 47 + sA + 11 < 2 ^ w ∧
    c.hp + 36 + 10 < 2 ^ w ∧ c.hp + 28 < 2 ^ w ∧
    pt.pSurfFace + (nA + nR) < 2 ^ w ∧ pt.pSurfNp + (nA + nR) < 2 ^ w ∧
    pt.pSurfFA + (nA + nR) < 2 ^ w ∧ pt.pSurfFB + (nA + nR) < 2 ^ w ∧
    pt.pSurfCh + 10 * (nA + nR) < 2 ^ w ∧ 10 * (nA + nR) + 10 < 2 ^ w ∧ 49 < 2 ^ w := by
  have hD := lpRunRefBand_det_fields c.cr c.rc2
  have hProj := lpRunRefBand_surfCells_proj c.cr c.rc2
  have hPF := lpRunRefBand_paste_fields hV.hrb hV.hxP
  rw [← hV.hrb] at hD hProj
  have hFA_f := hD.2.1; have hFB_f := hD.2.2.1
  have hFR_f := hD.2.2.2.2.2.1; have hFBR_f := hD.2.2.2.2.2.2.1
  have hSFA := hProj.2.1; have hSNp := hProj.2.2.1
  have hsfa_xP := hPF.2.2.2.2.2.2.2.2.2.2.2.1
  have hsfb_xP := hPF.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFA_A_lt := hV.hF.hFA_A_lt; have hFB_A_lt := hV.hF.hFB_A_lt
  have hFA_R_lt := hV.hF.hFA_R_lt; have hFB_R_lt := hV.hF.hFB_R_lt
  have hChA_lt := hV.hF.hChA_lt; have hChR_lt := hV.hF.hChR_lt
  rw [← hV.hrb] at hFA_A_lt hFB_A_lt hFA_R_lt hFB_R_lt hChA_lt hChR_lt
  have hfaAL : c.rb.faceAs_A.length = c.cr.outerCells.length := by rw [hFA_f]; simp [lcRefineFaceAs]
  have hfbAL : c.rb.faceBs_A.length = c.cr.outerCells.length := by rw [hFB_f]; simp [lcRefineFaceBs]
  have hfaRL : c.rb.faceAs_R.length = c.rc2.rectCells.length := by rw [hFR_f]; simp [lcRefineFaceAs]
  have hfbRL : c.rb.faceBs_R.length = c.rc2.rectCells.length := by rw [hFBR_f]; simp [lcRefineFaceBs]
  have hchAL : (lcRefineChordTabDet c.cr.M_out.F c.rb.M_A c.cr.outerCells c.cr.outerCells.length).length =
      10 * c.cr.outerCells.length := lcRefineChordTabDet_length _ _ _ _
  have hchRL : (lcRefineChordTabDet c.rc2.M_rect.F c.rb.M_R c.rc2.rectCells c.rc2.rectCells.length).length =
      10 * c.rc2.rectCells.length := lcRefineChordTabDet_length _ _ _ _
  have hmapAL : (tab c.rb.M_A.F c.xP.mapAFn).length = c.rb.M_A.F := surf_length_tab _ _
  have hmapRL : (tab c.rb.M_R.F c.xP.mapRFn).length = c.rb.M_R.F := surf_length_tab _ _
  have hSp := hV.hSpaceW
  dsimp only [lpRunRefBandSpaceAt, lpRunRefBandSpaceA, lpRunRefBandSpaceB, lpRunRefBandOutPtrs] at hSp ⊢
  have hsA : bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩ =
      4 * c.cr.M_out.F + 66 * c.cr.outerCells.length + c.G.n + c.G.m + 11 := rfl
  have hsR : bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩ =
      4 * c.rc2.M_rect.F + 66 * c.rc2.rectCells.length + c.G.n + c.G.m + 11 := rfl
  clear hD hProj hPF hV
  refine ⟨hfaAL, hfbAL, hfaRL, hfbRL, hchAL, hchRL, hmapAL, hmapRL,
    fun z hz => by rw [hmapAL]; exact hFA_A_lt z hz,
    fun z hz => by rw [hmapAL]; exact hFB_A_lt z hz,
    fun z hz => by rw [hmapRL]; exact hFA_R_lt z hz,
    fun z hz => by rw [hmapRL]; exact hFB_R_lt z hz,
    by rw [hmapAL]; exact refBandB2_ch_slice_bd _ _ _ (by wr_omega) hChA_lt,
    by rw [hmapRL]; exact refBandB2_ch_slice_bd _ _ _ (by wr_omega) hChR_lt,
    by rw [refBandB2_map_tab_eq _ _ _ hFA_A_lt, refBandB2_map_tab_eq _ _ _ hFA_R_lt, hsfa_xP],
    by rw [refBandB2_map_tab_eq _ _ _ hFB_A_lt, refBandB2_map_tab_eq _ _ _ hFB_R_lt, hsfb_xP],
    hSFA, hSNp, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-- Verification of `lpRunRefBandB2`. -/
public theorem lpRunRefBandB2_meets {w : ℕ} {p : Program} {fn finishMetaP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandB2 finishMetaP))
    (hMeta : Meets w p finishMetaP ((lpRunRefBandFinishMetaSpec w).withCost fun x _ =>
      lpRunRefBandFinishMetaCost x.1.fAA.length x.1.fAR.length)) :
    Meets w p fn ((lpRunRefBandB2Spec w).withCost fun x _ =>
      lpRunRefBandB2Cost x.1.cr x.1.rc2) := by
  sep_enter ⟨c, m⟩ with hV hMidOk
  have hMF := refBandB2_meta_facts (m := m) hV
  have hcDL := hV.hcSlots.1
  have hc8 := hV.hcSlots.2.2.2.2.2.2.2.1
  have hc37 := hV.hcSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrDL := hV.hrSlots.1
  have hr9 := hV.hrSlots.2.2.2.2.2.2.1
  have hr26 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcDescW := hV.hcFit.1; have hcNpW := hV.hcFit.2.2.2.2.2.2.2.1
  have hrDescW := hV.hrFit.1; have hrNpW := hV.hrFit.2.2.2.2.2.2.1
  obtain ⟨hpoAFAW, hpoAFBW, hpoAChW, hpoRFAW, hpoRFBW, hpoRChW,
    _, _, _, _, hMapAW, hMapRW⟩ := hMidOk
  obtain ⟨hfaAL, hfbAL, hfaRL, hfbRL, hchAL, hchRL, hmapAL, hmapRL,
    hbdAA, hbdBA, hbdAR, hbdBR, hbdChA, hbdChR,
    hsFA_eq, hsFB_eq, hSFA, hSNp, hhpAW, hhpRW, hpPMW, hpDW,
    hSFW, hSNpW, hSFAW, hSFBW, hSChW, h10w, h49w⟩ := hMF
  clear hV
  generalize hannD : lpRunRefBandAnnDesc c m.poA = annD
  generalize hrectRefD : lpRunRefBandRectRefDesc c m.poR = rectRefD
  generalize hpM : lpRunRefBandPasteMeta c m.pRefT0 m.pRefT1 m.pRefT2 m.pRefLb m.pMapA m.pMapR = pM
  generalize hpt : lpRunRefBandOutPtrs c m = pt at hSFW hSNpW hSFAW hSFBW hSChW ⊢
  generalize houtD : lpRunRefBandOutDesc c.rb pt = outD
  generalize hsA : bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩ = sA at hhpRW ⊢
  have haL : annD.length = 11 := by rw [← hannD]; rfl
  have hrrL : rectRefD.length = 11 := by rw [← hrectRefD]; rfl
  have hpML : pM.length = 10 := by rw [← hpM]; rfl
  have hoL : outD.length = 28 := by rw [← houtD]; rfl
  have ha6 : annD.getD 6 0 = m.poA.pFA := by rw [← hannD]; rfl
  have ha7 : annD.getD 7 0 = m.poA.pFB := by rw [← hannD]; rfl
  have ha8 : annD.getD 8 0 = m.poA.pCh := by rw [← hannD]; rfl
  have hpm8 : pM.getD 8 0 = m.pMapA := by rw [← hpM]; rfl
  have hpm9 : pM.getD 9 0 = m.pMapR := by rw [← hpM]; rfl
  have hrr6 : rectRefD.getD 6 0 = m.poR.pFA := by rw [← hrectRefD]; rfl
  have hrr7 : rectRefD.getD 7 0 = m.poR.pFB := by rw [← hrectRefD]; rfl
  have hrr8 : rectRefD.getD 8 0 = m.poR.pCh := by rw [← hrectRefD]; rfl
  have ho4 : outD.getD 4 0 = pt.pSurfFace := by rw [← houtD]; rfl
  have ho5 : outD.getD 5 0 = pt.pSurfNp := by rw [← houtD]; rfl
  have ho12 : outD.getD 12 0 = pt.pSurfFA := by rw [← houtD]; rfl
  have ho13 : outD.getD 13 0 = pt.pSurfFB := by rw [← houtD]; rfl
  have ho14 : outD.getD 14 0 = pt.pSurfCh := by rw [← houtD]; rfl
  have hUnfCells : lpRunRefBandA1Cells c m.poA m.poR =
      Assn.list m.poA.pFA c.rb.faceAs_A * Assn.list m.poA.pFB c.rb.faceBs_A *
      Assn.list m.poA.pCh (lcRefineChordTabDet c.cr.M_out.F c.rb.M_A c.cr.outerCells c.cr.outerCells.length) *
      Assn.list m.poR.pFA c.rb.faceAs_R * Assn.list m.poR.pFB c.rb.faceBs_R *
      Assn.list m.poR.pCh (lcRefineChordTabDet c.rc2.M_rect.F c.rb.M_R c.rc2.rectCells c.rc2.rectCells.length) := rfl
  dsimp only [lpRunRefBandB2Cost]
  sep_apply hUnfCells
  clear hUnfCells
  sep_step; sep_step; sep_step; sep_step
  try subst pPasteMeta
  try subst pSave
  try subst hpA
  try subst hpR
  generalize hchA_d : lcRefineChordTabDet c.cr.M_out.F c.rb.M_A c.cr.outerCells c.cr.outerCells.length = chA
    at hchAL hbdChA ⊢
  generalize hchR_d : lcRefineChordTabDet c.rc2.M_rect.F c.rb.M_R c.rc2.rectCells c.rc2.rectCells.length = chR
    at hchRL hbdChR ⊢
  generalize hmapA_d : tab c.rb.M_A.F c.xP.mapAFn = mapA at hmapAL hbdAA hbdBA hbdChA hsFA_eq hsFB_eq ⊢
  generalize hmapR_d : tab c.rb.M_R.F c.xP.mapRFn = mapR at hmapRL hbdAR hbdBR hbdChR hsFA_eq hsFB_eq ⊢
  have hchAL_le : 10 * c.rb.faceAs_A.length ≤ chA.length := by rw [hfaAL]; wr_omega
  have hchRL_le : 10 * c.rb.faceAs_R.length ≤ chR.length := by rw [hfaRL]; wr_omega
  have hnpAL : (c.cr.outerCells.map (fun x => x.ports.length)).length = c.rb.faceAs_A.length := by
    rw [List.length_map, hfaAL]
  have hnpRL : (c.rc2.rectCells.map (fun x => x.ports.length)).length = c.rb.faceAs_R.length := by
    rw [List.length_map, hfaRL]
  rw [← hchAL] at hpoAChW
  rw [← hchRL] at hpoRChW
  rw [← hmapAL] at hMapAW
  rw [← hmapRL] at hMapRW
  rw [← hfaAL] at hc37 hfbAL hpoAFAW hpoAFBW hcNpW hSFW hSNpW hSFAW hSFBW hSChW h10w hbdChA ⊢
  rw [← hfaRL] at hr26 hfbRL hpoRFAW hpoRFBW hrNpW hSFW hSNpW hSFAW hSFBW hSChW h10w hbdChR ⊢
  simp only [← ha6, ← ha7, ← ha8, ← hpm8, ← hpm9, ← hrr6, ← hrr7, ← hrr8,
    ← hc8, ← hr9, ← ho4, ← ho5, ← ho12, ← ho13, ← ho14]
    at hpoAFAW hpoAFBW hpoAChW hMapAW hpoRFAW hpoRFBW hpoRChW hMapRW
       hcNpW hrNpW hSFW hSNpW hSFAW hSFBW hSChW ⊢
  have hKeep := (⟨hannD, hrectRefD, hpM, hpt, houtD, hsA, hchA_d, hchR_d, hmapA_d, hmapR_d,
    hfaAL, hfaRL, hsFA_eq, hsFB_eq, hSFA, hSNp, hc8, hr9, ho4, ho5, ho12, ho13, ho14⟩ :
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hannD hrectRefD hpM hpt houtD hsA hchA_d hchR_d hmapA_d hmapR_d hfaAL hfaRL
    hchAL hchRL hmapAL hmapRL hsFA_eq hsFB_eq hSFA hSNp ha6 ha7 ha8 hpm8 hpm9
    hrr6 hrr7 hrr8 hc8 hr9 ho4 ho5 ho12 ho13 ho14
  sep_step from (LpRunRefBandSurfMetaInput.mk
    c.rb.faceAs_A c.rb.faceBs_A chA mapA
    c.rb.faceAs_R c.rb.faceBs_R chR mapR
    (c.cr.outerCells.map (fun x => x.ports.length))
    (c.rc2.rectCells.map (fun x => x.ports.length)),
    c.cropD, c.rectD, annD, rectRefD, pM, outD)
  obtain ⟨hannD, hrectRefD, hpM, hpt, houtD, hsA, hchA_d, hchR_d, hmapA_d, hmapR_d,
    hfaAL, hfaRL, hsFA_eq, hsFB_eq, hSFA, hSNp, hc8, hr9, ho4, ho5, ho12, ho13, ho14⟩ := hKeep
  simp only [hc8, hr9, ho4, ho5, ho12, ho13, ho14]
  rw [hfaAL, hfaRL, hsFA_eq, hsFB_eq, ← hSFA, ← hSNp, ← hchA_d, ← hchR_d, ← hmapA_d, ← hmapR_d]
  refine SE.ret (EvalsTo.const (by wr_omega)) rfl rfl ?_
  dsimp only [Spec.withCost, lpRunRefBandB2Spec, List.foldr, lpRunRefBandOutMeta, lpRunRefBandSurfCh]
  rw [← hpt, ← houtD]
  sep_entail
  dsimp [Expr.size]; wr_omega

end MinorDecomp
