/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandB2
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Stage (c) Second Half (`BandAlgoPlanarRunRefBandB`)

Composes `lpRunRefBandB1` and `lpRunRefBandB2` into the second half `lpRunRefBandB` of
Stage (c), consuming the intermediate tables (`lpRunRefBandMidTabs`) and free buffers for
`outD` and the 11 surface-cell arrays, preserving `lpRunRefBandCropUsed * lpRunRefBandRectUsed`,
and delivering `lpRunRefBandOutTabs c.rb ptRef surfCh` with `ptRef.pDesc = c.hp`,
`LpSurfChordOk c.rb surfCh`, and `lpRunRefBandOutFits c.rb ptRef w`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Word-size fit condition on `pt` parameterized by `rb : PlanarRefBandDet`. -/
def lpRunRefBandOutFits (rb : PlanarRefBandDet) (pt : LpRunRefBandPtrs) (w : ℕ) : Prop :=
  let sps := rb.surfCells.map Cell.ports
  let svs := rb.surfCells.map Cell.verts
  let ses := rb.surfCells.map Cell.edges
  pt.pDesc + 28 < 2 ^ w ∧
  pt.pRefT0 + rb.M_ref.F < 2 ^ w ∧ pt.pRefT1 + rb.M_ref.F < 2 ^ w ∧
  pt.pRefT2 + rb.M_ref.F < 2 ^ w ∧ pt.pRefLb + rb.M_ref.F < 2 ^ w ∧
  pt.pSurfFace + rb.surfCells.length < 2 ^ w ∧ pt.pSurfNp + rb.surfCells.length < 2 ^ w ∧
  pt.pSurfPF + sps.flatten.length < 2 ^ w ∧ pt.pSurfPO + rb.surfCells.length + 1 < 2 ^ w ∧
  pt.pSurfVF + svs.flatten.length < 2 ^ w ∧ pt.pSurfVO + rb.surfCells.length + 1 < 2 ^ w ∧
  pt.pSurfEF + ses.flatten.length < 2 ^ w ∧ pt.pSurfEO + rb.surfCells.length + 1 < 2 ^ w ∧
  pt.pSurfFA + rb.surfCells.length < 2 ^ w ∧ pt.pSurfFB + rb.surfCells.length < 2 ^ w ∧
  pt.pSurfCh + 10 * rb.surfCells.length < 2 ^ w ∧
  pt.pInG1 + rb.inG1.length < 2 ^ w ∧ pt.pInG2 + rb.inG2.length < 2 ^ w

/-- Output tables of Stage (c) parameterized by `rb : PlanarRefBandDet`. -/
def lpRunRefBandOutTabs (rb : PlanarRefBandDet) (pt : LpRunRefBandPtrs) (surfCh : List ℕ) : Assn :=
  let sps := rb.surfCells.map Cell.ports
  let svs := rb.surfCells.map Cell.verts
  let ses := rb.surfCells.map Cell.edges
  Assn.list pt.pDesc (lpRunRefBandOutDesc rb pt) *
  Assn.list pt.pRefT0 (mapT0Table rb.M_ref.toMap) *
  Assn.list pt.pRefT1 (mapT1Table rb.M_ref.toMap) *
  Assn.list pt.pRefT2 (mapT2Table rb.M_ref.toMap) *
  Assn.list pt.pRefLb (nodeMapLabEnc rb.M_ref) *
  Assn.list pt.pSurfFace (rb.surfCells.map Cell.face) *
  Assn.list pt.pSurfNp (rb.surfCells.map fun x => x.ports.length) *
  Assn.list pt.pSurfPF sps.flatten * Assn.list pt.pSurfPO (csrListOffs sps) *
  Assn.list pt.pSurfVF svs.flatten * Assn.list pt.pSurfVO (csrListOffs svs) *
  Assn.list pt.pSurfEF ses.flatten * Assn.list pt.pSurfEO (csrListOffs ses) *
  Assn.list pt.pSurfFA rb.surfFaceAs * Assn.list pt.pSurfFB rb.surfFaceBs *
  Assn.list pt.pSurfCh surfCh * Assn.list pt.pInG1 rb.inG1 * Assn.list pt.pInG2 rb.inG2

/-- Explicit linear time bound of `lpRunRefBandB`. -/
def lpRunRefBandBCost (cr : PlanarCropDet) (rc2 : PlanarRectDet) : ℕ :=
  lpRunRefBandB1Cost cr rc2 + lpRunRefBandB2Cost cr rc2 + 60

/-- Second half of Stage (c): runs `partB1P` and `partB2P`, returning `hp`. -/
wram_def lpRunRefBandB (partB1P partB2P : ℕ) (pCropDesc, pRectDesc, hp, hpCells) {
  u := partB1P(pCropDesc, pRectDesc, hp, hpCells)
  u := partB2P(pCropDesc, pRectDesc, hp)
  return hp
}

/-- Specification of `lpRunRefBandB`. -/
noncomputable def lpRunRefBandBSpec (w : ℕ) : Spec (LpRunRefBandCoreIn × LpRunRefBandMid) where
  pre := fun (c, m) args =>
    let c0 := c.hp + 28 + lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP
    ⌜args = [c.ptCrop.pDesc, c.ptRect.pDesc, c.hp, c0] ∧
      LpRunRefBandCoreValid c w ∧ lpRunRefBandMidOk c m w⌝ *
    lpRunRefBandCropUsed c.cr c.ptCrop c.cropD *
    lpRunRefBandRectUsed c.rc2 c.ptRect c.rectD *
    lpRunRefBandMidTabs c m *
    Assn.free c.hp 28 * Assn.free c0 (lpRunRefBandSpaceB c.cr c.rc2)
  post := fun (c, _) args ret =>
    let c0 := c.hp + 28 + lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP
    ⨆ (ptRef : LpRunRefBandPtrs) (surfCh : List ℕ),
      ⌜args = [c.ptCrop.pDesc, c.ptRect.pDesc, c.hp, c0] ∧
        ret = c.hp ∧ ptRef.pDesc = c.hp ∧
        LpSurfChordOk c.rb surfCh ∧
        lpRunRefBandOutFits c.rb ptRef w⌝ *
      lpRunRefBandCropUsed c.cr c.ptCrop c.cropD *
      lpRunRefBandRectUsed c.rc2 c.ptRect c.rectD *
      lpRunRefBandOutTabs c.rb ptRef surfCh

end

private lemma refBandB_free_split (c0 nS pLen vLen eLen : ℕ) :
    Assn.free c0 (17 * nS + 3 + pLen + vLen + eLen) =
      Assn.free c0 nS * Assn.free (c0 + nS) nS *
      Assn.free (c0 + nS + nS) pLen * Assn.free (c0 + nS + nS + pLen) (nS + 1) *
      Assn.free (c0 + nS + nS + pLen + nS + 1) vLen *
      Assn.free (c0 + nS + nS + pLen + nS + 1 + vLen) (nS + 1) *
      Assn.free (c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1) eLen *
      Assn.free (c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen) (nS + 1) *
      Assn.free (c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen + nS + 1) nS *
      Assn.free (c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen + nS + 1 + nS) nS *
      Assn.free (c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen + nS + 1 + nS + nS) (10 * nS) := by
  have hjoin : ∀ a m n, Assn.free a m * Assn.free (a + m) n = Assn.free a (m + n) :=
    fun a m n => (Assn.free_add' a m n).symm
  rw [show c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen + nS + 1 + nS + nS =
      c0 + (nS + nS + pLen + (nS + 1) + vLen + (nS + 1) + eLen + (nS + 1) + nS + nS) by wr_omega]
  rw [show c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen + nS + 1 + nS =
      c0 + (nS + nS + pLen + (nS + 1) + vLen + (nS + 1) + eLen + (nS + 1) + nS) by wr_omega]
  rw [show c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen + nS + 1 =
      c0 + (nS + nS + pLen + (nS + 1) + vLen + (nS + 1) + eLen + (nS + 1)) by wr_omega]
  rw [show c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 + eLen =
      c0 + (nS + nS + pLen + (nS + 1) + vLen + (nS + 1) + eLen) by wr_omega]
  rw [show c0 + nS + nS + pLen + nS + 1 + vLen + nS + 1 =
      c0 + (nS + nS + pLen + (nS + 1) + vLen + (nS + 1)) by wr_omega]
  rw [show c0 + nS + nS + pLen + nS + 1 + vLen =
      c0 + (nS + nS + pLen + (nS + 1) + vLen) by wr_omega]
  rw [show c0 + nS + nS + pLen + nS + 1 = c0 + (nS + nS + pLen + (nS + 1)) by wr_omega]
  rw [show c0 + nS + nS + pLen = c0 + (nS + nS + pLen) by wr_omega]
  rw [show c0 + nS + nS = c0 + (nS + nS) by wr_omega]
  rw [hjoin, hjoin, hjoin, hjoin, hjoin, hjoin, hjoin, hjoin, hjoin, hjoin]; congr 1; wr_omega

private lemma refBandB_free_split_ptrs (c : LpRunRefBandCoreIn) (m : LpRunRefBandMid) :
    let c0 := c.hp + 28 + lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP
    let pt := lpRunRefBandOutPtrs c m
    let nS := c.cr.outerCells.length + c.rc2.rectCells.length
    let pLen := (c.cr.outerCells.map Cell.ports).flatten.length +
      (c.rc2.rectCells.map Cell.ports).flatten.length
    let vLen := (c.cr.outerCells.map Cell.verts).flatten.length +
      (c.rc2.rectCells.map Cell.verts).flatten.length
    let eLen := (c.cr.outerCells.map Cell.edges).flatten.length +
      (c.rc2.rectCells.map Cell.edges).flatten.length
    Assn.free c0 (lpRunRefBandSpaceB c.cr c.rc2) =
      Assn.free pt.pSurfFace nS * Assn.free pt.pSurfNp nS *
      Assn.free pt.pSurfPF pLen * Assn.free pt.pSurfPO (nS + 1) *
      Assn.free pt.pSurfVF vLen * Assn.free pt.pSurfVO (nS + 1) *
      Assn.free pt.pSurfEF eLen * Assn.free pt.pSurfEO (nS + 1) *
      Assn.free pt.pSurfFA nS * Assn.free pt.pSurfFB nS *
      Assn.free pt.pSurfCh (10 * nS) :=
  refBandB_free_split _ _ _ _ _

private lemma refBandB_split_crop (cr : PlanarCropDet) (pt : LpRunCropPtrs) (cropD : List ℕ) :
    lpRunRefBandCropUsed cr pt cropD =
      Assn.list pt.pDesc cropD *
      Assn.list pt.pOutNp (cr.outerCells.map fun c => c.ports.length) *
      lpRunRefBandCropCsr cr pt *
      (Assn.list pt.pOmG cr.Ω_g *
       Assn.list pt.pOutT0 (mapT0Table cr.M_out.toMap) * Assn.list pt.pOutT1 (mapT1Table cr.M_out.toMap) *
       Assn.list pt.pOutT2 (mapT2Table cr.M_out.toMap) * Assn.list pt.pOutLb (nodeMapLabEnc cr.M_out) *
       Assn.list pt.pOutFace (cr.outerCells.map Cell.face)) := by
  unfold lpRunRefBandCropUsed lpRunRefBandCropRef lpRunRefBandCropCsr; dsimp only; ac_rfl

private lemma refBandB_split_rect (rc2 : PlanarRectDet) (pt : LpRunRectPtrs) (rectD : List ℕ) :
    lpRunRefBandRectUsed rc2 pt rectD =
      Assn.list pt.pDesc rectD *
      Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length) *
      lpRunRefBandRectCsr rc2 pt *
      (lpRunRefBandRectSides rc2 pt *
       Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap) *
       Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap) *
       Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap) *
       Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect) *
       Assn.list pt.pRectFace (rc2.rectCells.map Cell.face)) := by
  unfold lpRunRefBandRectUsed lpRunRefBandRectRef lpRunRefBandRectCsr; dsimp only; ac_rfl

private lemma refBandB_out_join (c : LpRunRefBandCoreIn) (m : LpRunRefBandMid) :
    let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
    let sR := bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩
    let pt := lpRunRefBandOutPtrs c m
    Assn.list c.hp (lpRunRefBandOutDesc c.rb pt) *
    Assn.list m.pRefT0 (mapT0Table c.rb.M_ref.toMap) *
    Assn.list m.pRefT1 (mapT1Table c.rb.M_ref.toMap) *
    Assn.list m.pRefT2 (mapT2Table c.rb.M_ref.toMap) *
    Assn.list m.pRefLb (nodeMapLabEnc c.rb.M_ref) *
    lpRunRefBandOutMeta c pt *
    lpRunRefBandOutCsr c.rb pt *
    Assn.list (c.hp + 47 + sA + sR) c.rb.inG1 *
    Assn.list (c.hp + 47 + sA + sR + c.rb.inG1.length) c.rb.inG2 =
    lpRunRefBandOutTabs c.rb pt (lpRunRefBandSurfCh c) := by
  unfold lpRunRefBandOutTabs lpRunRefBandOutMeta lpRunRefBandOutCsr lpRunRefBandOutPtrs
  dsimp only; ac_rfl

private lemma refBandB_outFits {c : LpRunRefBandCoreIn} {m : LpRunRefBandMid} {w : ℕ}
    (hV : LpRunRefBandCoreValid c w) (hMid : lpRunRefBandMidOk c m w) :
    lpRunRefBandOutFits c.rb (lpRunRefBandOutPtrs c m) w := by
  have hProj := lpRunRefBand_surfCells_proj c.cr c.rc2
  rw [← hV.hrb] at hProj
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
  have hD := lpRunRefBand_det_fields c.cr c.rc2
  rw [← hV.hrb] at hD
  have hsh : c.rb.shift = c.cr.Ω_g.idxOf c.rc2.x1 := hD.2.2.2.2.2.2.2.2.1
  have hG1 : c.rb.inG1 = lcSlice (c.cr.Ω_g.rotate c.rb.shift) (c.rc2.inX.length + 2)
      ((c.cr.Ω_g.rotate c.rb.shift).idxOf c.rc2.yR) := hD.2.2.2.2.2.2.2.2.2.1
  have hG2 : c.rb.inG2 = (c.cr.Ω_g.rotate c.rb.shift).drop
      ((c.cr.Ω_g.rotate c.rb.shift).idxOf c.rc2.yR + c.rc2.inY.length + 2) :=
    hD.2.2.2.2.2.2.2.2.2.2.1
  have hSp := hV.hSpaceW
  dsimp only [lpRunRefBandSpaceAt, lpRunRefBandSpaceA, lpRunRefBandSpaceB] at hSp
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
  have hsS : lpRunRefBandSkelSpace xS =
      xS.inG1.length + xS.inG2.length + (1 + 4 * xS.BF) + xS.Ω.length +
      59 + xS.flatL.length + 4 * xS.BF := rfl
  rw [hxS_G1, hxS_G2] at hsS
  change c.hp + (28 + (19 + bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩ +
    bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩ + lpRunRefBandSkelSpace xS +
    lpRunRefBandPasteSpace c.xP) + (17 * (c.cr.outerCells.length + c.rc2.rectCells.length) + 3 +
    ((c.cr.outerCells.map Cell.ports).flatten.length + (c.rc2.rectCells.map Cell.ports).flatten.length) +
    ((c.cr.outerCells.map Cell.verts).flatten.length + (c.rc2.rectCells.map Cell.verts).flatten.length) +
    ((c.cr.outerCells.map Cell.edges).flatten.length + (c.rc2.rectCells.map Cell.edges).flatten.length))) < 2 ^ w at hSp
  obtain ⟨_, _, _, _, _, _, hT0, hT1, hT2, hLb, _, _⟩ := hMid
  clear hD hV
  dsimp only [lpRunRefBandOutFits, lpRunRefBandOutPtrs, lpRunRefBandSpaceA]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [hSL, hpL, hvL, heL]
  have hSkelEq : lpRunRefBandSkelSpace (lpRunRefBandSkelInputAt c.cr c.rc2 c.rb) =
      lpRunRefBandSkelSpace xS := rfl
  rw [hSkelEq]
  exact ⟨by wr_omega, hT0, hT1, hT2, hLb, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-- Verification of `lpRunRefBandB`. -/
public theorem lpRunRefBandB_meets {w : ℕ} {p : Program} {fn partB1P partB2P : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandB partB1P partB2P))
    (hB1 : Meets w p partB1P ((lpRunRefBandB1Spec w).withCost fun x _ =>
      lpRunRefBandB1Cost x.1.cr x.1.rc2))
    (hB2 : Meets w p partB2P ((lpRunRefBandB2Spec w).withCost fun x _ =>
      lpRunRefBandB2Cost x.1.cr x.1.rc2)) :
    Meets w p fn ((lpRunRefBandBSpec w).withCost fun x _ =>
      lpRunRefBandBCost x.1.cr x.1.rc2) := by
  sep_enter ⟨c, m⟩ with hV hMidOk
  have hChordOk : LpSurfChordOk c.rb (lpRunRefBandSurfCh c) := lpRunRefBand_surfCh_ok hV
  have hFits : lpRunRefBandOutFits c.rb (lpRunRefBandOutPtrs c m) w := refBandB_outFits hV hMidOk
  have hUnfMid : lpRunRefBandMidTabs c m =
      ((c.hp + 46) ↦ (c.hp + 47 + bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩)) *
      Assn.list (c.hp + 28) (lpRunRefBandSkelMeta c) *
      Assn.list (c.hp + 47) (lpRunRefBandAnnDesc c m.poA) *
      Assn.list (c.hp + 47 + bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩)
        (lpRunRefBandRectRefDesc c m.poR) *
      lpRunRefBandA1Cells c m.poA m.poR *
      Assn.list (c.hp + 47 + bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩ +
        bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩) c.rb.inG1 *
      Assn.list (c.hp + 47 + bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩ +
        bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩ + c.rb.inG1.length) c.rb.inG2 *
      Assn.list (c.hp + 36) (lpRunRefBandPasteMeta c m.pRefT0 m.pRefT1 m.pRefT2 m.pRefLb m.pMapA m.pMapR) *
      Assn.list m.pMapA (tab c.rb.M_A.F c.xP.mapAFn) *
      Assn.list m.pMapR (tab c.rb.M_R.F c.xP.mapRFn) *
      Assn.list m.pRefT0 (mapT0Table c.rb.M_ref.toMap) *
      Assn.list m.pRefT1 (mapT1Table c.rb.M_ref.toMap) *
      Assn.list m.pRefT2 (mapT2Table c.rb.M_ref.toMap) *
      Assn.list m.pRefLb (nodeMapLabEnc c.rb.M_ref) := by
    unfold lpRunRefBandMidTabs lpRunRefBandA2bOut; dsimp only; ac_rfl
  dsimp only [lpRunRefBandBCost]
  sep_apply (refBandB_split_crop c.cr c.ptCrop c.cropD)
  sep_apply (refBandB_split_rect c.rc2 c.ptRect c.rectD)
  sep_apply hUnfMid
  sep_apply (refBandB_free_split_ptrs c m)
  -- 1. `partB1P`
  sep_step from (c, m)
  -- 2. `partB2P`
  sep_step from (c, m)
  -- Refold Restriction, Rect, and OutTabs
  sep_apply (refBandB_split_crop c.cr c.ptCrop c.cropD).symm
  sep_apply (refBandB_split_rect c.rc2 c.ptRect c.rectD).symm
  sep_apply (refBandB_out_join c m)
  refine SE.ret ((EvalsTo.reg 2).congr_val rfl) rfl rfl ?_
  dsimp only [Spec.withCost, lpRunRefBandBSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (le_iSup_of_le (lpRunRefBandOutPtrs c m) (le_iSup_of_le (lpRunRefBandSurfCh c) le_rfl)) le_rfl)
  sep_entail
  dsimp [Expr.size]; wr_omega

end MinorDecomp
