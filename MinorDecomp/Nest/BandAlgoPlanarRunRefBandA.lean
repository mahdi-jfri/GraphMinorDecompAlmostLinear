/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandA2b
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Stage (c) First Half (`BandAlgoPlanarRunRefBandA`)

Composes `lpRunRefBandA1`, `lpRunRefBandA2a`, and `lpRunRefBandA2b` into the first half
`lpRunRefBandA` of Stage (c), preserving `lpRunRefBandCropUsed * lpRunRefBandRectUsed`
and delivering the exact intermediate tables (`lpRunRefBandMidTabs`) needed by `lpRunRefBandB`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Bundled intermediate pointers passed from `lpRunRefBandA` to `lpRunRefBandB`. -/
structure LpRunRefBandMid where
  poA : LhRunRefOnePtrs
  poR : LhRunRefOnePtrs
  pRefT0 : ℕ
  pRefT1 : ℕ
  pRefT2 : ℕ
  pRefLb : ℕ
  pMapA : ℕ
  pMapR : ℕ

/-- Word-size bounds on the intermediate pointers `m` passed from `lpRunRefBandA` to `lpRunRefBandB`. -/
def lpRunRefBandMidOk (c : LpRunRefBandCoreIn) (m : LpRunRefBandMid) (w : ℕ) : Prop :=
  let nA := c.cr.outerCells.length
  let nR := c.rc2.rectCells.length
  m.poA.pFA + nA < 2 ^ w ∧ m.poA.pFB + nA < 2 ^ w ∧ m.poA.pCh + 10 * nA < 2 ^ w ∧
  m.poR.pFA + nR < 2 ^ w ∧ m.poR.pFB + nR < 2 ^ w ∧ m.poR.pCh + 10 * nR < 2 ^ w ∧
  m.pRefT0 + c.rb.M_ref.F < 2 ^ w ∧ m.pRefT1 + c.rb.M_ref.F < 2 ^ w ∧
  m.pRefT2 + c.rb.M_ref.F < 2 ^ w ∧ m.pRefLb + c.rb.M_ref.F < 2 ^ w ∧
  m.pMapA + c.rb.M_A.F < 2 ^ w ∧ m.pMapR + c.rb.M_R.F < 2 ^ w

/-- Intermediate heap tables produced by `lpRunRefBandA` and consumed by `lpRunRefBandB`. -/
noncomputable def lpRunRefBandMidTabs (c : LpRunRefBandCoreIn) (m : LpRunRefBandMid) : Assn :=
  let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
  let sR := bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩
  ((c.hp + 46) ↦ (c.hp + 47 + sA)) *
  Assn.list (c.hp + 28) (lpRunRefBandSkelMeta c) *
  Assn.list (c.hp + 47) (lpRunRefBandAnnDesc c m.poA) *
  Assn.list (c.hp + 47 + sA) (lpRunRefBandRectRefDesc c m.poR) *
  lpRunRefBandA1Cells c m.poA m.poR *
  Assn.list (c.hp + 47 + sA + sR) c.rb.inG1 *
  Assn.list (c.hp + 47 + sA + sR + c.rb.inG1.length) c.rb.inG2 *
  lpRunRefBandA2bOut c m.pRefT0 m.pRefT1 m.pRefT2 m.pRefLb m.pMapA m.pMapR

/-- Explicit linear time bound of `lpRunRefBandA`. -/
noncomputable def lpRunRefBandACost (G : Graph) (cr : PlanarCropDet) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (xP : LpRunRefBandPasteInput) : ℕ :=
  lpRunRefBandA1Cost G cr rc2 +
  lpRunRefBandA2aCost cr rc2 rb +
  lpRunRefBandA2bCost xP + 80

/-- First half of Stage (c): runs `partA1P`, `partA2aP`, and `partA2bP`, returning `hpCells`. -/
wram_def lpRunRefBandA (partA1P partA2aP partA2bP : ℕ) (gn, gm, pCropDesc, pRectDesc, hp) {
  hpSkel := partA1P(gn, gm, pCropDesc, pRectDesc, hp)
  hpPaste := partA2aP(pCropDesc, pRectDesc, hp, hpSkel)
  hpCells := partA2bP(pCropDesc, pRectDesc, hp, hpPaste)
  return hpCells
}

/-- Specification of `lpRunRefBandA`. -/
noncomputable def lpRunRefBandASpec (w : ℕ) : Spec LpRunRefBandCoreIn where
  pre := fun c args =>
    ⌜args = [c.G.n, c.G.m, c.ptCrop.pDesc, c.ptRect.pDesc, c.hp] ∧
      LpRunRefBandCoreValid c w⌝ *
    lpRunRefBandCropUsed c.cr c.ptCrop c.cropD *
    lpRunRefBandRectUsed c.rc2 c.ptRect c.rectD *
    Assn.free (c.hp + 28) (lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP)
  post := fun c args ret =>
    ⨆ (m : LpRunRefBandMid),
      ⌜args = [c.G.n, c.G.m, c.ptCrop.pDesc, c.ptRect.pDesc, c.hp] ∧
        ret = c.hp + 28 + lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP ∧
        lpRunRefBandMidOk c m w⌝ *
      lpRunRefBandCropUsed c.cr c.ptCrop c.cropD *
      lpRunRefBandRectUsed c.rc2 c.ptRect c.rectD *
      lpRunRefBandMidTabs c m

end

private lemma refBandA_free_split (hp sA sR sS sP : ℕ) :
    Assn.free (hp + 28) (19 + sA + sR + sS + sP) =
      Assn.free (hp + 28) 8 * Assn.free (hp + 36) 10 *
      Assn.free (hp + 46) (1 + sA + sR) *
      Assn.free (hp + 47 + sA + sR) sS * Assn.free (hp + 47 + sA + sR + sS) sP := by
  have hjoin : ∀ a m n, Assn.free a m * Assn.free (a + m) n = Assn.free a (m + n) :=
    fun a m n => (Assn.free_add' a m n).symm
  rw [show hp + 47 + sA + sR + sS = hp + 28 + (8 + 10 + (1 + sA + sR) + sS) by wr_omega]
  rw [show hp + 47 + sA + sR = hp + 28 + (8 + 10 + (1 + sA + sR)) by wr_omega]
  rw [show hp + 46 = hp + 28 + (8 + 10) by wr_omega]
  rw [show hp + 36 = hp + 28 + 8 by wr_omega]
  rw [hjoin, hjoin, hjoin, hjoin]; congr 1; wr_omega

private lemma refBandA_split_maps (c : LpRunRefBandCoreIn) (poA poR : LhRunRefOnePtrs) :
    lpRunRefBandA1Maps c poA poR =
      Assn.list poA.pT0 (mapT0Table c.rb.M_A.toMap) *
      Assn.list poA.pT1 (mapT1Table c.rb.M_A.toMap) *
      (Assn.list poA.pT2 (mapT2Table c.rb.M_A.toMap) * Assn.list poA.pLb (nodeMapLabEnc c.rb.M_A) *
       Assn.list poR.pT0 (mapT0Table c.rb.M_R.toMap) * Assn.list poR.pT1 (mapT1Table c.rb.M_R.toMap) *
       Assn.list poR.pT2 (mapT2Table c.rb.M_R.toMap) * Assn.list poR.pLb (nodeMapLabEnc c.rb.M_R)) := by
  unfold lpRunRefBandA1Maps; ac_rfl

/-- Verification of `lpRunRefBandA`. -/
public theorem lpRunRefBandA_meets {w : ℕ} {p : Program}
    {fn partA1P partA2aP partA2bP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandA partA1P partA2aP partA2bP))
    (hA1 : Meets w p partA1P ((lpRunRefBandA1Spec w).withCost fun c _ =>
      lpRunRefBandA1Cost c.G c.cr c.rc2))
    (hA2a : Meets w p partA2aP ((lpRunRefBandA2aSpec w).withCost fun x _ =>
      lpRunRefBandA2aCost x.1.cr x.1.rc2 x.1.rb))
    (hA2b : Meets w p partA2bP ((lpRunRefBandA2bSpec w).withCost fun x _ =>
      lpRunRefBandA2bCost x.1.xP)) :
    Meets w p fn ((lpRunRefBandASpec w).withCost fun c _ =>
      lpRunRefBandACost c.G c.cr c.rc2 c.rb c.xP) := by
  sep_enter c with hV
  have hUnfC : lpRunRefBandCropUsed c.cr c.ptCrop c.cropD =
      Assn.list c.ptCrop.pDesc c.cropD * Assn.list c.ptCrop.pOmG c.cr.Ω_g *
      lpRunRefBandCropRef c.cr c.ptCrop := rfl
  have hUnfR : lpRunRefBandRectUsed c.rc2 c.ptRect c.rectD =
      Assn.list c.ptRect.pDesc c.rectD * lpRunRefBandRectSides c.rc2 c.ptRect *
      lpRunRefBandRectRef c.rc2 c.ptRect := rfl
  have hSpA : lpRunRefBandSpaceA c.G c.cr c.rc2 c.rb c.xP =
      19 + bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩ +
      bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩ +
      lpRunRefBandSkelSpace (lpRunRefBandSkelInputAt c.cr c.rc2 c.rb) +
      lpRunRefBandPasteSpace c.xP := rfl
  dsimp only [lpRunRefBandACost]
  sep_apply hUnfC
  sep_apply hUnfR
  rw [hSpA]
  sep_apply (refBandA_free_split c.hp _ _ _ _)
  -- 1. `partA1P`
  sep_step from c with hA1Ok
  try subst hpSkel
  have hT0W : poA.pT0 + c.rb.M_A.F < 2 ^ w := hA1Ok.1
  have hT1W : poA.pT1 + c.rb.M_A.F < 2 ^ w := hA1Ok.2.1
  -- 2. `partA2aP`
  sep_apply (refBandA_split_maps c poA poR)
  sep_step from (c, poA)
  try subst hpPaste
  -- 3. `partA2bP`
  sep_apply (refBandA_split_maps c poA poR).symm
  sep_step from (c, poA, poR) with hA2bOk
  try subst hpCells
  let m : LpRunRefBandMid := ⟨poA, poR, pRefT0, pRefT1, pRefT2, pRefLb, pMapA, pMapR⟩
  have hMidOk : lpRunRefBandMidOk c m w :=
    ⟨hA1Ok.2.2.2.2.1, hA1Ok.2.2.2.2.2.1, hA1Ok.2.2.2.2.2.2.1,
      hA1Ok.2.2.2.2.2.2.2.2.2.2.2.1, hA1Ok.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hA1Ok.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hA2bOk.1, hA2bOk.2.1, hA2bOk.2.2.1, hA2bOk.2.2.2.1,
      hA2bOk.2.2.2.2.1, hA2bOk.2.2.2.2.2⟩
  refine SE.ret ((EvalsTo.reg 7).congr_val rfl) rfl rfl ?_
  dsimp only [Spec.withCost, lpRunRefBandASpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup_of_le m le_rfl) le_rfl)
  dsimp only [List.foldr, lpRunRefBandCropUsed, lpRunRefBandRectUsed, lpRunRefBandMidTabs, m]
  sep_entail
  dsimp [Expr.size]; wr_omega

end MinorDecomp
