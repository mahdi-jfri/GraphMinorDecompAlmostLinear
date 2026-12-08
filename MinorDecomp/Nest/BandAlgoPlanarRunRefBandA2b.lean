/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandA2a
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Stage (c) Double-Paste Dispatch (`BandAlgoPlanarRunRefBandA2b`)

Implements and verifies `lpRunRefBandA2b`, which reads `hpR` from `hp + 46` and calls
`callPasteP` to produce the 10-word paste metadata (`hp + 36`), the refined-band map `M_ref`,
and the face-remapping tables `mapA`, `mapR`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- 10-word paste metadata list written at `c.hp + 36`. -/
def lpRunRefBandPasteMeta (c : LpRunRefBandCoreIn)
    (pRefT0 pRefT1 pRefT2 pRefLb pMapA pMapR : ℕ) : List ℕ :=
  [pRefT0, pRefT1, pRefT2, pRefLb, c.rb.M_ref.F,
    c.rb.outer_ref, c.rb.f_open1, c.rb.f_open2, pMapA, pMapR]

/-- Word-size bounds on the pointers produced by `lpRunRefBandA2b`. -/
def lpRunRefBandA2bOk (c : LpRunRefBandCoreIn)
    (pRefT0 pRefT1 pRefT2 pRefLb pMapA pMapR w : ℕ) : Prop :=
  pRefT0 + c.rb.M_ref.F < 2 ^ w ∧ pRefT1 + c.rb.M_ref.F < 2 ^ w ∧
  pRefT2 + c.rb.M_ref.F < 2 ^ w ∧ pRefLb + c.rb.M_ref.F < 2 ^ w ∧
  pMapA + c.rb.M_A.F < 2 ^ w ∧ pMapR + c.rb.M_R.F < 2 ^ w

/-- Paste-output tables produced by `lpRunRefBandA2b` and consumed by `lpRunRefBandB`. -/
noncomputable def lpRunRefBandA2bOut (c : LpRunRefBandCoreIn)
    (pRefT0 pRefT1 pRefT2 pRefLb pMapA pMapR : ℕ) : Assn :=
  Assn.list (c.hp + 36) (lpRunRefBandPasteMeta c pRefT0 pRefT1 pRefT2 pRefLb pMapA pMapR) *
  Assn.list pMapA (tab c.rb.M_A.F c.xP.mapAFn) *
  Assn.list pMapR (tab c.rb.M_R.F c.xP.mapRFn) *
  Assn.list pRefT0 (mapT0Table c.rb.M_ref.toMap) *
  Assn.list pRefT1 (mapT1Table c.rb.M_ref.toMap) *
  Assn.list pRefT2 (mapT2Table c.rb.M_ref.toMap) *
  Assn.list pRefLb (nodeMapLabEnc c.rb.M_ref)

/-- Explicit linear time bound of `lpRunRefBandA2b`. -/
noncomputable def lpRunRefBandA2bCost (xP : LpRunRefBandPasteInput) : ℕ :=
  lpRunRefBandCallPasteCost xP + 80

/-- Stage (c) double-paste dispatch: loads `hpR` from `hp + 46`, calls `callPasteP`,
and returns `hpCells`. -/
wram_def lpRunRefBandA2b (callPasteP : ℕ) (pCropDesc, pRectDesc, hp, hpPaste) {
  pSkelMeta := hp + 28
  pPasteMeta := hp + 36
  pSave := hp + 46
  hpA := hp + 47
  hpR := mem[pSave]
  hpCells := callPasteP(pCropDesc, pRectDesc, hpA, hpR, pSkelMeta, pPasteMeta, hpPaste)
  return hpCells
}

/-- Specification of `lpRunRefBandA2b`. -/
noncomputable def lpRunRefBandA2bSpec (w : ℕ) :
    Spec (LpRunRefBandCoreIn × LhRunRefOnePtrs × LhRunRefOnePtrs) where
  pre := fun (c, poA, poR) args =>
    let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
    let sR := bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩
    let sS := lpRunRefBandSkelSpace (lpRunRefBandSkelInputAt c.cr c.rc2 c.rb)
    let sP := lpRunRefBandPasteSpace c.xP
    ⌜args = [c.ptCrop.pDesc, c.ptRect.pDesc, c.hp, c.hp + 47 + sA + sR + sS] ∧
      LpRunRefBandCoreValid c w ∧ lpRunRefBandA1Ok c poA poR w⌝ *
    Assn.list c.ptCrop.pDesc c.cropD * Assn.list c.ptRect.pDesc c.rectD *
    ((c.hp + 46) ↦ (c.hp + 47 + sA)) *
    Assn.list (c.hp + 28) (lpRunRefBandSkelMeta c) *
    Assn.list (c.hp + 47) (lpRunRefBandAnnDesc c poA) *
    Assn.list (c.hp + 47 + sA) (lpRunRefBandRectRefDesc c poR) *
    lpRunRefBandA1Maps c poA poR *
    Assn.list (c.hp + 47 + sA + sR + c.rb.inG1.length + c.rb.inG2.length) c.rb.B.encode *
    Assn.free (c.hp + 36) 10 * Assn.free (c.hp + 47 + sA + sR + sS) sP
  post := fun (c, poA, poR) args ret =>
    let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
    let sR := bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩
    let sS := lpRunRefBandSkelSpace (lpRunRefBandSkelInputAt c.cr c.rc2 c.rb)
    ⨆ (pRefT0 : ℕ) (pRefT1 : ℕ) (pRefT2 : ℕ) (pRefLb : ℕ) (pMapA : ℕ) (pMapR : ℕ),
      ⌜args = [c.ptCrop.pDesc, c.ptRect.pDesc, c.hp, c.hp + 47 + sA + sR + sS] ∧
        ret = c.hp + 28 + lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP ∧
        lpRunRefBandA2bOk c pRefT0 pRefT1 pRefT2 pRefLb pMapA pMapR w⌝ *
      Assn.list c.ptCrop.pDesc c.cropD * Assn.list c.ptRect.pDesc c.rectD *
      ((c.hp + 46) ↦ (c.hp + 47 + sA)) *
      Assn.list (c.hp + 28) (lpRunRefBandSkelMeta c) *
      Assn.list (c.hp + 47) (lpRunRefBandAnnDesc c poA) *
      Assn.list (c.hp + 47 + sA) (lpRunRefBandRectRefDesc c poR) *
      lpRunRefBandA2bOut c pRefT0 pRefT1 pRefT2 pRefLb pMapA pMapR

end

private lemma refBandA2b_pasteHyp {c : LpRunRefBandCoreIn} {w : ℕ}
    (hV : LpRunRefBandCoreValid c w) : LpRunRefBandPasteHyp c.xP := by
  rw [hV.hxP]
  have hrb := hV.hrb
  have hF := hV.hF
  rw [hrb]
  refine ⟨hF.hOuterLt, ?_, hF.hMA_cl, hF.hB_cl, ?_, ?_⟩
  · dsimp only [lpRunRefBandPasteInputAt]; have := hF.hB_F; wr_omega
  · dsimp only [lpRunRefBandPasteInputAt]; exact hF.hPaste1
  · dsimp only [lpRunRefBandPasteInputAt]; exact hF.hPaste2

private lemma refBandA2b_bounds {c : LpRunRefBandCoreIn} {w : ℕ}
    (hV : LpRunRefBandCoreValid c w) :
    let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
    let sR := bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩
    let sS := lpRunRefBandSkelSpace (lpRunRefBandSkelInputAt c.cr c.rc2 c.rb)
    c.xP.lenR < 2 ^ w ∧
    c.hp + 47 + 11 < 2 ^ w ∧ c.hp + 47 + sA + 11 < 2 ^ w ∧
    c.hp + 28 + 8 < 2 ^ w ∧ c.hp + 36 + 10 < 2 ^ w ∧
    c.hp + 47 + sA + sR + c.rb.inG1.length + c.rb.inG2.length + c.xP.B.encode.length < 2 ^ w ∧
    c.hp + 47 + sA + sR + sS + lpRunRefBandPasteSpace c.xP < 2 ^ w ∧
    4 * (c.xP.M_A.F + c.xP.B.F) + 1 < 2 ^ w ∧
    4 * (c.xP.p1.1.F + c.xP.M_R.F) + 1 < 2 ^ w ∧ 49 < 2 ^ w := by
  have hPF := lpRunRefBand_paste_fields hV.hrb hV.hxP
  have hxP_B := hPF.2.1; have hxP_lenR := hPF.2.2.2.2.2.2.1
  have hD := lpRunRefBand_det_fields c.cr c.rc2
  rw [← hV.hrb] at hD
  have hsh : c.rb.shift = c.cr.Ω_g.idxOf c.rc2.x1 := hD.2.2.2.2.2.2.2.2.1
  have hG1 : c.rb.inG1 = lcSlice (c.cr.Ω_g.rotate c.rb.shift) (c.rc2.inX.length + 2)
      ((c.cr.Ω_g.rotate c.rb.shift).idxOf c.rc2.yR) := hD.2.2.2.2.2.2.2.2.2.1
  have hG2 : c.rb.inG2 = (c.cr.Ω_g.rotate c.rb.shift).drop
      ((c.cr.Ω_g.rotate c.rb.shift).idxOf c.rc2.yR + c.rc2.inY.length + 2) :=
    hD.2.2.2.2.2.2.2.2.2.2.1
  have hB_F := hV.hF.hB_F; rw [← hV.hrb] at hB_F
  have hSp := hV.hSpaceW
  dsimp only [lpRunRefBandSpaceAt, lpRunRefBandSpaceA] at hSp
  wr_set xS := lpRunRefBandSkelInputAt c.cr c.rc2 c.rb
  have hxS_sh : xS.shift = c.rb.shift := hsh.symm
  have hxS_rot : xS.rotΩ = c.cr.Ω_g.rotate c.rb.shift := by
    dsimp only [LpRunRefBandSkelInput.rotΩ]; rw [hxS_sh]; rfl
  have hxS_iYR : xS.iYR = (c.cr.Ω_g.rotate c.rb.shift).idxOf c.rc2.yR := by
    dsimp only [LpRunRefBandSkelInput.iYR]; rw [hxS_rot]; rfl
  have hxS_G1 : xS.inG1 = c.rb.inG1 := by
    dsimp only [LpRunRefBandSkelInput.inG1]; rw [hxS_rot, hxS_iYR, hG1]; rfl
  have hxS_G2 : xS.inG2 = c.rb.inG2 := by
    dsimp only [LpRunRefBandSkelInput.inG2]; rw [hxS_rot, hxS_iYR, hG2]; rfl
  have hxS_flat : xS.flatL.length = c.rc2.inX.length + c.rb.inG1.length + c.rc2.inY.length +
      c.rb.inG2.length + c.rc2.inR.length + c.rc2.inL.length := by
    have hf : xS.flatL = c.rc2.inX ++ c.rb.inG1 ++ c.rc2.inY ++ c.rb.inG2 ++ c.rc2.inR ++ c.rc2.inL := by
      dsimp only [LpRunRefBandSkelInput.flatL]; rw [hxS_G1, hxS_G2]; rfl
    rw [hf]; simp only [List.length_append]
  have hxS_BF : xS.BF = c.rb.B.F := by dsimp only [LpRunRefBandSkelInput.BF]; rw [hxS_flat, hB_F]
  have hxP_BF : c.xP.B.F = c.rb.B.F := congrArg (fun M => M.F) hxP_B
  have hBenc : c.xP.B.encode.length = 1 + 4 * c.xP.B.F := surf_encode_length c.xP.B
  have hsA : bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩ =
      4 * c.cr.M_out.F + 66 * c.cr.outerCells.length + c.G.n + c.G.m + 11 := rfl
  have hsR : bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩ =
      4 * c.rc2.M_rect.F + 66 * c.rc2.rectCells.length + c.G.n + c.G.m + 11 := rfl
  have hsS : lpRunRefBandSkelSpace xS =
      xS.inG1.length + xS.inG2.length + (1 + 4 * xS.BF) + xS.Ω.length +
      59 + xS.flatL.length + 4 * xS.BF := rfl
  have hsP : lpRunRefBandPasteSpace c.xP =
      12 * c.xP.M_A.F + 7 * c.xP.B.F + 12 * c.xP.M_R.F + 7 * c.xP.p1.1.F +
      4 * c.xP.M_ref.F + 8 := rfl
  clear hD hPF hV
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by rw [hxS_G1, hxS_G2, hxS_BF] at hsS; wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-- Verification of `lpRunRefBandA2b`. -/
public theorem lpRunRefBandA2b_meets {w : ℕ} {p : Program} {fn callPasteP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandA2b callPasteP))
    (hPaste : Meets w p callPasteP ((lpRunRefBandCallPasteSpec w).withCost fun x _ =>
      lpRunRefBandCallPasteCost x.1)) :
    Meets w p fn ((lpRunRefBandA2bSpec w).withCost fun x _ =>
      lpRunRefBandA2bCost x.1.xP) := by
  sep_enter ⟨c, poA, poR⟩ with hV hA1Ok
  have hHyp := refBandA2b_pasteHyp hV
  have hBd := refBandA2b_bounds hV
  have hPF := lpRunRefBand_paste_fields hV.hrb hV.hxP
  have hxP_MA := hPF.1; have hxP_B := hPF.2.1; have hxP_MR := hPF.2.2.1
  have hxP_fRect := hPF.2.2.2.1; have hxP_outerOut := hPF.2.2.2.2.1
  have hxP_omLen := hPF.2.2.2.2.2.1; have hxP_lenR := hPF.2.2.2.2.2.2.1
  have hPost : c.xP.M_ref = c.rb.M_ref ∧ c.xP.outer_ref = c.rb.outer_ref ∧
      c.xP.f_open1 = c.rb.f_open1 ∧ c.xP.f_open2 = c.rb.f_open2 :=
    ⟨hPF.2.2.2.2.2.2.2.1, hPF.2.2.2.2.2.2.2.2.1,
      hPF.2.2.2.2.2.2.2.2.2.1, hPF.2.2.2.2.2.2.2.2.2.2.1⟩
  have hpoAT0W := hA1Ok.1; have hpoAT1W := hA1Ok.2.1
  have hpoAT2W := hA1Ok.2.2.1; have hpoALbW := hA1Ok.2.2.2.1
  have hpoRT0W := hA1Ok.2.2.2.2.2.2.2.1; have hpoRT1W := hA1Ok.2.2.2.2.2.2.2.2.1
  have hpoRT2W := hA1Ok.2.2.2.2.2.2.2.2.2.1; have hpoRLbW := hA1Ok.2.2.2.2.2.2.2.2.2.2.1
  have hcDL := hV.hcSlots.1
  have hc33 := hV.hcSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc35 := hV.hcSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrDL := hV.hrSlots.1
  have hr25 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr34 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr35 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr36 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr37 := hV.hrSlots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcDescW := hV.hcFit.1; have hrDescW := hV.hrFit.1
  obtain ⟨hlenRw, hhpAW, hhpRW, hpSMW, hpPMW, houtBW, hPasteSpW, hF1w, hF2w, h49w⟩ := hBd
  clear hV hA1Ok hPF
  have hlenR_eq :
      4 + c.rectD.getD 34 0 + c.rectD.getD 35 0 + c.rectD.getD 36 0 + c.rectD.getD 37 0 = c.xP.lenR := by
    rw [hr34, hr35, hr36, hr37, hxP_lenR]
  have hc33' : c.cropD.getD 33 0 = c.xP.outer_out := by rw [hc33, hxP_outerOut]
  have hc35' : c.cropD.getD 35 0 = c.xP.omLen := by rw [hc35, hxP_omLen]
  have hr25' : c.rectD.getD 25 0 = c.xP.f_rect := by rw [hr25, hxP_fRect]
  generalize hannD : lpRunRefBandAnnDesc c poA = annD
  generalize hrectRefD : lpRunRefBandRectRefDesc c poR = rectRefD
  generalize hsM : lpRunRefBandSkelMeta c = sM
  generalize hsA : bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩ = sA at hhpRW houtBW hPasteSpW ⊢
  generalize hsR : bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩ = sR at houtBW hPasteSpW ⊢
  generalize hsS : lpRunRefBandSkelSpace (lpRunRefBandSkelInputAt c.cr c.rc2 c.rb) = sS at hPasteSpW ⊢
  have haL : annD.length = 11 := by rw [← hannD]; rfl
  have hrrL : rectRefD.length = 11 := by rw [← hrectRefD]; rfl
  have hsL : sM.length = 8 := by rw [← hsM]; rfl
  have ha0 : annD.getD 0 0 = c.xP.M_A.F := by rw [← hannD, hxP_MA]; rfl
  have hrr0 : rectRefD.getD 0 0 = c.xP.M_R.F := by rw [← hrectRefD, hxP_MR]; rfl
  have hs3 : sM.getD 3 0 = c.xP.x1_face := by rw [← hsM]; rfl
  have hs7 : sM.getD 7 0 = c.xP.B.F := by rw [← hsM, hxP_B]; rfl
  have ha2 : annD.getD 2 0 = poA.pT0 := by rw [← hannD]; rfl
  have ha3 : annD.getD 3 0 = poA.pT1 := by rw [← hannD]; rfl
  have ha4 : annD.getD 4 0 = poA.pT2 := by rw [← hannD]; rfl
  have ha5 : annD.getD 5 0 = poA.pLb := by rw [← hannD]; rfl
  have hrr2 : rectRefD.getD 2 0 = poR.pT0 := by rw [← hrectRefD]; rfl
  have hrr3 : rectRefD.getD 3 0 = poR.pT1 := by rw [← hrectRefD]; rfl
  have hrr4 : rectRefD.getD 4 0 = poR.pT2 := by rw [← hrectRefD]; rfl
  have hrr5 : rectRefD.getD 5 0 = poR.pLb := by rw [← hrectRefD]; rfl
  have hs6 : sM.getD 6 0 = c.hp + 47 + sA + sR + c.rb.inG1.length + c.rb.inG2.length := by
    rw [← hsM, ← hsA, ← hsR]; rfl
  have hUnfMaps : lpRunRefBandA1Maps c poA poR =
      Assn.list poA.pT0 (mapT0Table c.rb.M_A.toMap) * Assn.list poA.pT1 (mapT1Table c.rb.M_A.toMap) *
      Assn.list poA.pT2 (mapT2Table c.rb.M_A.toMap) * Assn.list poA.pLb (nodeMapLabEnc c.rb.M_A) *
      Assn.list poR.pT0 (mapT0Table c.rb.M_R.toMap) * Assn.list poR.pT1 (mapT1Table c.rb.M_R.toMap) *
      Assn.list poR.pT2 (mapT2Table c.rb.M_R.toMap) * Assn.list poR.pLb (nodeMapLabEnc c.rb.M_R) := rfl
  dsimp only [lpRunRefBandA2bCost]
  sep_apply hUnfMaps
  clear hUnfMaps hxP_fRect hxP_outerOut hxP_omLen hxP_lenR hr34 hr35 hr36 hr37 hc33 hc35 hr25
  sep_step; sep_step; sep_step; sep_step; sep_step
  try subst pSkelMeta
  try subst pPasteMeta
  try subst pSave
  try subst hpA
  try subst hpR
  rw [← hxP_MA, ← hxP_MR, ← hxP_B]
  rw [← hxP_MA] at hpoAT0W hpoAT1W hpoAT2W hpoALbW
  rw [← hxP_MR] at hpoRT0W hpoRT1W hpoRT2W hpoRLbW
  simp only [← ha2, ← ha3, ← ha4, ← ha5, ← hrr2, ← hrr3, ← hrr4, ← hrr5, ← hs6]
    at hpoAT0W hpoAT1W hpoAT2W hpoALbW hpoRT0W hpoRT1W hpoRT2W hpoRLbW houtBW ⊢
  have hSpaces := (⟨hsA, hsR, hsS⟩ : _ ∧ _ ∧ _)
  clear hsA hsR hsS ha2 ha3 ha4 ha5 hrr2 hrr3 hrr4 hrr5 hs6
  sep_step from (c.xP, c.cropD, c.rectD, annD, rectRefD, sM)
    with hRefT0W hRefT1W hRefT2W hRefLbW hMapAW hMapRW
  try subst hpCells
  obtain ⟨hsA, hsR, hsS⟩ := hSpaces
  obtain ⟨hxP_Mref, hxP_outer, hxP_open1, hxP_open2⟩ := hPost
  rw [hxP_MA, hxP_MR, hxP_B, hxP_Mref, hxP_outer, hxP_open1, hxP_open2]
  rw [hxP_Mref] at hRefT0W hRefT1W hRefT2W hRefLbW
  rw [hxP_MA] at hMapAW
  rw [hxP_MR] at hMapRW
  have hOk : lpRunRefBandA2bOk c pRefT0 pRefT1 pRefT2 pRefLb pMapA pMapR w :=
    ⟨hRefT0W, hRefT1W, hRefT2W, hRefLbW, hMapAW, hMapRW⟩
  have hRetEq : c.hp + 47 + sA + sR + sS + lpRunRefBandPasteSpace c.xP =
      c.hp + 28 + lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP := by
    rw [← hsA, ← hsR, ← hsS]; dsimp only [lpRunRefBandSpaceA]; wr_omega
  refine SE.ret ((EvalsTo.reg 9).congr_val (by
    change c.hp + 47 + sA + sR + sS + lpRunRefBandPasteSpace c.xP =
      c.hp + 28 + lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP
    exact hRetEq)) rfl rfl ?_
  dsimp only [Spec.withCost, lpRunRefBandA2bSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (le_iSup_of_le pRefT0 (le_iSup_of_le pRefT1 (le_iSup_of_le pRefT2
      (le_iSup_of_le pRefLb (le_iSup_of_le pMapA (le_iSup_of_le pMapR le_rfl)))))) le_rfl)
  dsimp only [List.foldr, lpRunRefBandA2bOut, lpRunRefBandPasteMeta]
  rw [← hannD, ← hrectRefD, ← hsM, ← hsA]
  sep_entail
  dsimp [Expr.size]; wr_omega

end MinorDecomp
