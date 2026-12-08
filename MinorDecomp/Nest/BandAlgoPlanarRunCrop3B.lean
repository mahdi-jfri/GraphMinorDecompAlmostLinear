/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop3B2
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 3B: Combined Main Restriction & Post-Main (`BandAlgoPlanarRunCrop3B`)

Combines `lpCropCallMain` and `lpCropPostMain` into `lpCropMain`: runs `bandCropMain`, builds
`nodeMapLabEnc cr.M_out` via `cropMapIdxSlice`, fills the 27-word descriptor at `pCD`, and returns
`cur + lpCropMainSpace`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Combined main restriction and post-main sub-stage (2 calls: `lpCropCallMain` +
`lpCropPostMain`). -/
wram_def lpCropMain (callMainP postMainP : ℕ) (inPtr, pSD, pOD, pMD, pCD, cur) {
  cur := callMainP(inPtr, pSD, pOD, pMD, pCD, cur)
  cur := postMainP(pSD, pCD, cur)
  return cur
}

/-- Buffer arena size for `lpCropMain`. -/
noncomputable def lpCropMainSpace (x : LpCropCallMainInput) : ℕ :=
  lpCropCallMainSpace x + (planarCropDet x.I).M_out.F

def lpCropMainCost (E : ℕ) : ℕ := 4000 * E + 2600

/-- Spec of `lpCropMain`. -/
def lpCropMainSpec (w : ℕ) : Spec LpCropCallMainInput where
  pre := fun x args =>
    let I := x.I
    let E := I.enc.length
    let F := I.T.map.F
    let cr := planarCropDet I
    let lG := (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)).length
    ⨆ (inPtr : ℕ) (pMD : ℕ) (pCD : ℕ) (cur : ℕ),
      ⌜args = [inPtr, x.ptS.pSD, x.ptO.pOD, pMD, pCD, cur] ∧ I.Pre lemma107PlanarD ∧
        inPtr + E < 2 ^ w ∧
        x.ptS.pSD + 24 < 2 ^ w ∧ x.ptS.pT0 + F < 2 ^ w ∧ x.ptS.pT1 + F < 2 ^ w ∧
        x.ptS.pT2 + F < 2 ^ w ∧ x.ptS.pLab + F < 2 ^ w ∧ x.ptS.pLbN + F < 2 ^ w ∧
        x.ptO.pOD + 17 < 2 ^ w ∧ x.ptO.pGamG + lG < 2 ^ w ∧ x.ptO.pOmG + lG < 2 ^ w ∧
        pMD + 3 < 2 ^ w ∧ x.pVMask + I.S.graph.n < 2 ^ w ∧
        x.pEMask + I.S.graph.m < 2 ^ w ∧ x.pMCI0Old + I.S.graph.n < 2 ^ w ∧
        pCD + 27 < 2 ^ w ∧ cur + lpCropMainSpace x < 2 ^ w ∧
        2 * lG < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list inPtr I.enc *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.ptS.pT0 (mapT0Table I.T.map.toMap) *
      Assn.list x.ptS.pT1 (mapT1Table I.T.map.toMap) *
      Assn.list x.ptS.pT2 (mapT2Table I.T.map.toMap) *
      Assn.list x.ptS.pLab (nodeMapLabTable I.T.map) *
      Assn.list x.ptS.pLbN (tab F I.T.map.labN) *
      Assn.list x.ptO.pOD (lpCropOrientDesc I x.ptO) *
      Assn.list x.ptO.pGamG cr.Γ_gFlags *
      Assn.list x.ptO.pOmG cr.Ω_g *
      Assn.list pMD [x.pVMask, x.pEMask, x.pMCI0Old] *
      Assn.list x.pVMask cr.vMask_g *
      Assn.list x.pEMask cr.eMask_g *
      Assn.list x.pMCI0Old cr.mCI0Old *
      Assn.free pCD 27 *
      Assn.free cur (lpCropMainSpace x)
  post := fun x args ret =>
    let I := x.I
    let F := I.T.map.F
    let nG := I.S.graph.n
    let mG := I.S.graph.m
    let cr := planarCropDet I
    let Γg := lcFlagsFin I.T.map cr.Γ_gFlags
    let lG := (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)).length
    ⨆ (inPtr : ℕ) (pMD : ℕ) (pCD : ℕ) (cur : ℕ)
      (side : List ℕ) (vInv : List ℕ) (eInv : List ℕ) (Q : Assn),
      let pTank := cur + F
      let pCycA := cur + 3 * F
      let pKeptF := cur + 3 * F + lG
      let pOTN := cur + 4 * F + lG
      let pNT0 := cur + 5 * F + lG
      let pNT1 := cur + 6 * F + lG
      let pNT2 := cur + 7 * F + lG
      let pKeptV := cur + 9 * F + lG
      let pVInv := cur + 9 * F + lG + nG
      let pKeptE := cur + 9 * F + lG + 2 * nG
      let pEInv := cur + 9 * F + lG + 2 * nG + mG
      let pGOut := cur + 9 * F + lG + 2 * nG + 2 * mG
      let pSites := cur + 9 * F + lG + 2 * nG + 4 * mG + 2
      let pXg := cur + 9 * F + 3 * lG + 2 * nG + 4 * mG + 2
      let pYg := cur + 9 * F + 4 * lG + 2 * nG + 4 * mG + 2
      let pLens := cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 2
      let pMCI0 := cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 4
      let pMeta := cur + 9 * F + 5 * lG + 3 * nG + 4 * mG + 4
      let pOutLb := cur + lpCropCallMainSpace x
      let d27 := [pNT0, pNT1, pNT2, pTank, pOTN, pGOut, pSites, pKeptV, pKeptE,
        pVInv, pEInv, pXg, pYg, pMCI0, pKeptF, pCycA, pLens, pMeta,
        pOutLb, cr.outer_out, cr.hole_out, cr.M_out.F, cr.keptV.length,
        cr.keptE.length, 2 + 2 * cr.keptE.length, cr.X_sub.length, cr.Y_sub.length]
      ⌜args = [inPtr, x.ptS.pSD, x.ptO.pOD, pMD, pCD, cur] ∧
        ret = cur + lpCropMainSpace x ∧
        side.length = F ∧
        (∀ z : Fin F, side.getD z.1 0 = 1 ↔ I.T.map.toMap.SameFaceSide Γg I.T.outerFlag z) ∧
        vInv.length = nG ∧ eInv.length = mG ∧
        (∀ v < nG, cr.vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = cr.keptV.idxOf v) ∧
        (∀ e < mG, cr.eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = cr.keptE.idxOf e) ∧
        (Assn.list pNT0 (mapT0Table cr.M_out.toMap) *
         Assn.list pNT1 (mapT1Table cr.M_out.toMap) *
         Assn.list pNT2 (mapT2Table cr.M_out.toMap) *
         Assn.list pOutLb (nodeMapLabEnc cr.M_out) *
         Assn.list pTank side *
         Assn.list pOTN (oldToNewTable I.T.map.toMap cr.sideOut_g) *
         Assn.list pGOut cr.S_g.graph.encode *
         Assn.list pSites cr.S_g.sites *
         Assn.list pKeptV cr.keptV *
         Assn.list pKeptE cr.keptE *
         Assn.list pVInv vInv *
         Assn.list pEInv eInv *
         Assn.list pXg cr.X_sub *
         Assn.list pYg cr.Y_sub *
         Assn.list pMCI0 cr.mCI0 *
         Q ≤ Assn.block cur (lpCropMainSpace x))⌝ *
      Assn.list inPtr I.enc *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.ptS.pT0 (mapT0Table I.T.map.toMap) *
      Assn.list x.ptS.pT1 (mapT1Table I.T.map.toMap) *
      Assn.list x.ptS.pT2 (mapT2Table I.T.map.toMap) *
      Assn.list x.ptS.pLab (nodeMapLabTable I.T.map) *
      Assn.list x.ptS.pLbN (tab F I.T.map.labN) *
      Assn.list x.ptO.pOD (lpCropOrientDesc I x.ptO) *
      Assn.list x.ptO.pGamG cr.Γ_gFlags *
      Assn.list x.ptO.pOmG cr.Ω_g *
      Assn.list pMD [x.pVMask, x.pEMask, x.pMCI0Old] *
      Assn.list x.pVMask cr.vMask_g *
      Assn.list x.pEMask cr.eMask_g *
      Assn.list x.pMCI0Old cr.mCI0Old *
      Assn.list pCD d27 *
      Assn.list pNT0 (mapT0Table cr.M_out.toMap) *
      Assn.list pNT1 (mapT1Table cr.M_out.toMap) *
      Assn.list pNT2 (mapT2Table cr.M_out.toMap) *
      Assn.list pOutLb (nodeMapLabEnc cr.M_out) *
      Assn.list pTank side *
      Assn.list pOTN (oldToNewTable I.T.map.toMap cr.sideOut_g) *
      Assn.list pGOut cr.S_g.graph.encode *
      Assn.list pSites cr.S_g.sites *
      Assn.list pKeptV cr.keptV *
      Assn.list pKeptE cr.keptE *
      Assn.list pVInv vInv *
      Assn.list pEInv eInv *
      Assn.list pXg cr.X_sub *
      Assn.list pYg cr.Y_sub *
      Assn.list pMCI0 cr.mCI0 * Q

end

private lemma lpC3B_rearr
    (t0 t1 t2 lb sd otn g s kv ke vi ei xg yg mc kf ca le me q : Assn) :
    (t0 * t1 * t2 * lb * sd * otn * g * s * kv * ke * vi * ei * xg * yg * mc) *
      (kf * ca * le * me * q) =
    (t0 * t1 * t2 * sd * otn * g * s * kv * ke * vi * ei * xg * yg * mc *
      kf * ca * le * me * q) * lb := by ac_rfl

set_option maxHeartbeats 1200000 in
public theorem lpCropMain_meets {w : ℕ} {prog : Program} {fn callMainP postMainP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropMain callMainP postMainP))
    (hCall : Meets w prog callMainP ((lpCropCallMainSpec w).withCost fun x _ =>
      lpCropCallMainCost x.I.enc.length))
    (hPost : Meets w prog postMainP ((lpCropPostMainSpec w).withCost fun x _ =>
      lpCropPostMainCost x.I.enc.length)) :
    Meets w prog fn ((lpCropMainSpec w).withCost fun x _ => lpCropMainCost x.I.enc.length) := by
  sep_enter ⟨I, hg, hr0, ptS, ptO, pVM0, pEM0, pMC0⟩ with
    hpre hinFit hpSD hpT0 hpT1 hpT2 hpLab hpLb hpOD hpGam hpOm hpMD hpVM hpEM hpMC hpCD hcurFit h2l hw2
  dsimp only [lpCropMainCost, lpCropCallMainCost, lpCropPostMainCost]
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set F := I.T.map.F; wr_set nG := I.S.graph.n; wr_set mG := I.S.graph.m
  wr_set cr := planarCropDet I with hcr_def
  wr_set Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩) with hFg_def
  wr_set lG := Fg.length
  wr_set Γg := lcFlagsFin I.T.map cr.Γ_gFlags with hΓg_def
  wr_set C' := I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag with hC'_def
  wr_set keptF := keptFlagsBySide I.T.map.toMap cr.sideOut_g with hKF_def
  let cmIn : LpCropCallMainInput := ⟨I, hg, hr0, ptS, ptO, pVM0, pEM0, pMC0⟩
  wr_set sz1 := lpCropCallMainSpace cmIn
  have hsz1 : sz1 = 9 * F + 5 * lG + 3 * nG + 4 * mG + 8 := rfl
  have hsp : lpCropMainSpace cmIn = sz1 + cr.M_out.F := rfl
  have hKFL : keptF.length = cr.M_out.F := by
    have h := congrArg List.length rf.hMout_labN
    simpa only [List.length_map, surf_length_tab] using h
  have hMoutF_le : cr.M_out.F ≤ F := by
    rw [← hKFL]; dsimp only [keptF, keptFlagsBySide]
    exact le_trans (List.length_filter_le _ _) (by simp [F])
  have hC'L : C'.length = lG := by
    have h1 : Γg.length = cr.Γ_gFlags.length := by
      rw [← List.length_map Fin.val]; exact congrArg List.length rf.hΓg_val
    have h2 : cr.Γ_gFlags.length = lG := by
      rw [(lpCO_rawG_eq I hpre hg).2.2.2.1]
      simp only [alignCycleBySideDet, lcOrientDir, List.length_map]
      split_ifs <;> simp [Map.reverseCycle, lG, Fg]
    simp only [C', Map.alignCycleToSide, List.length_map]; wr_omega
  -- Split `pCD` (18 + 9) and `cur` (`sz1 + cr.M_out.F`)
  have hcur1 : cur + lpCropCallMainSpace cmIn < 2 ^ w := by
    change cur + sz1 < 2 ^ w; rw [hsp] at hcurFit; wr_omega
  sep_apply (show Assn.free pCD 27 = Assn.free pCD 18 * Assn.free (pCD + 18) 9 by
    symm; exact lpCS_fstep rfl)
  sep_apply (show Assn.free cur (lpCropMainSpace cmIn) =
      Assn.free cur sz1 * Assn.free (cur + sz1) cr.M_out.F by
    rw [hsp]; exact (lpCS_fstep rfl).symm)
  -- Call 1: `lpCropCallMain`
  sep_step from cmIn
  have hc1 : cur_1 = cur + sz1 := by wr_omega
  subst hc1
  have h1_blk :
      Assn.list (cur + 5 * F + lG) (mapT0Table cr.M_out.toMap) *
      Assn.list (cur + 6 * F + lG) (mapT1Table cr.M_out.toMap) *
      Assn.list (cur + 7 * F + lG) (mapT2Table cr.M_out.toMap) *
      Assn.list (cur + F) side *
      Assn.list (cur + 4 * F + lG) (oldToNewTable I.T.map.toMap cr.sideOut_g) *
      Assn.list (cur + 9 * F + lG + 2 * nG + 2 * mG) cr.S_g.graph.encode *
      Assn.list (cur + 9 * F + lG + 2 * nG + 4 * mG + 2) cr.S_g.sites *
      Assn.list (cur + 9 * F + lG) cr.keptV *
      Assn.list (cur + 9 * F + lG + 2 * nG) cr.keptE *
      Assn.list (cur + 9 * F + lG + nG) vInv *
      Assn.list (cur + 9 * F + lG + 2 * nG + mG) eInv *
      Assn.list (cur + 9 * F + 3 * lG + 2 * nG + 4 * mG + 2) cr.X_sub *
      Assn.list (cur + 9 * F + 4 * lG + 2 * nG + 4 * mG + 2) cr.Y_sub *
      Assn.list (cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 4) cr.mCI0 *
      Assn.list (cur + 3 * F + lG) (keptF.map Fin.val) *
      Assn.list (cur + 3 * F) (C'.map Fin.val) *
      Assn.list (cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 2) [cr.X_sub.length, cr.Y_sub.length] *
      Assn.list (cur + 9 * F + 5 * lG + 3 * nG + 4 * mG + 4)
        [cr.M_out.F, cr.keptV.length, cr.keptE.length, 2 + 2 * cr.keptE.length] *
      Q ≤ Assn.block cur sz1 := by assumption
  -- Prepare `LpCropPostMainInput` and Call 2: `lpCropPostMain`
  wr_set pTank := cur + F
  wr_set pCycA := cur + 3 * F
  wr_set pKeptF := cur + 3 * F + lG
  wr_set pOTN := cur + 4 * F + lG
  wr_set pNT0 := cur + 5 * F + lG
  wr_set pNT1 := cur + 6 * F + lG
  wr_set pNT2 := cur + 7 * F + lG
  wr_set pKeptV := cur + 9 * F + lG
  wr_set pVInv := cur + 9 * F + lG + nG
  wr_set pKeptE := cur + 9 * F + lG + 2 * nG
  wr_set pEInv := cur + 9 * F + lG + 2 * nG + mG
  wr_set pGOut := cur + 9 * F + lG + 2 * nG + 2 * mG
  wr_set pSites := cur + 9 * F + lG + 2 * nG + 4 * mG + 2
  wr_set pXg := cur + 9 * F + 3 * lG + 2 * nG + 4 * mG + 2
  wr_set pYg := cur + 9 * F + 4 * lG + 2 * nG + 4 * mG + 2
  wr_set pLens := cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 2
  wr_set pMCI0 := cur + 9 * F + 5 * lG + 2 * nG + 4 * mG + 4
  wr_set pMeta := cur + 9 * F + 5 * lG + 3 * nG + 4 * mG + 4
  wr_set d18 : List ℕ := [pNT0, pNT1, pNT2, pTank, pOTN, pGOut, pSites, pKeptV, pKeptE,
    pVInv, pEInv, pXg, pYg, pMCI0, pKeptF, pCycA, pLens, pMeta]
  have hpm_d18 : d18.length = 18 := rfl
  have hpm_4 : d18.getD 4 0 = pOTN := rfl
  have hpm_14 : d18.getD 14 0 = pKeptF := rfl
  have hpm_15 : d18.getD 15 0 = pCycA := rfl
  have hpm_16 : d18.getD 16 0 = pLens := rfl
  have hpm_17 : d18.getD 17 0 = pMeta := rfl
  have hpm_fits : pOTN + F < 2 ^ w ∧ pKeptF + cr.M_out.F < 2 ^ w ∧
      pCycA + C'.length < 2 ^ w ∧ pLens + 2 < 2 ^ w ∧ pMeta + 4 < 2 ^ w ∧
      cur + sz1 + cr.M_out.F < 2 ^ w := by
    dsimp only [pOTN, pKeptF, pCycA, pLens, pMeta]; rw [hsp] at hcurFit; wr_omega
  have hpm_f1 : pOTN + I.T.map.F < 2 ^ w := hpm_fits.1
  have hpm_f2 : pKeptF + (planarCropDet I).M_out.F < 2 ^ w := hpm_fits.2.1
  have hpm_f3 : pCycA + C'.length < 2 ^ w := hpm_fits.2.2.1
  have hpm_f4 : pLens + 2 < 2 ^ w := hpm_fits.2.2.2.1
  have hpm_f5 : pMeta + 4 < 2 ^ w := hpm_fits.2.2.2.2.1
  have hpm_f6 : cur + sz1 + (planarCropDet I).M_out.F < 2 ^ w := hpm_fits.2.2.2.2.2
  sep_step from (⟨I, hg, hr0, ptS, d18, pOTN, pKeptF, pCycA, pLens, pMeta⟩ : LpCropPostMainInput)
  have hc2 : cur_1 = cur + sz1 + cr.M_out.F := by wr_omega
  subst hc2
  -- Build combined `Q'` and block witness
  wr_set pOutLb := cur + sz1
  wr_set Q' : Assn :=
    Assn.list pKeptF (keptF.map Fin.val) *
    Assn.list pCycA (C'.map Fin.val) *
    Assn.list pLens [cr.X_sub.length, cr.Y_sub.length] *
    Assn.list pMeta [cr.M_out.F, cr.keptV.length, cr.keptE.length, 2 + 2 * cr.keptE.length] * Q
  have hQ'_blk :
      Assn.list pNT0 (mapT0Table cr.M_out.toMap) *
      Assn.list pNT1 (mapT1Table cr.M_out.toMap) *
      Assn.list pNT2 (mapT2Table cr.M_out.toMap) *
      Assn.list pOutLb (nodeMapLabEnc cr.M_out) *
      Assn.list pTank side *
      Assn.list pOTN (oldToNewTable I.T.map.toMap cr.sideOut_g) *
      Assn.list pGOut cr.S_g.graph.encode *
      Assn.list pSites cr.S_g.sites *
      Assn.list pKeptV cr.keptV *
      Assn.list pKeptE cr.keptE *
      Assn.list pVInv vInv *
      Assn.list pEInv eInv *
      Assn.list pXg cr.X_sub *
      Assn.list pYg cr.Y_sub *
      Assn.list pMCI0 cr.mCI0 * Q' ≤ Assn.block cur (lpCropMainSpace cmIn) := by
    have hlb : Assn.list pOutLb (nodeMapLabEnc cr.M_out) ≤ Assn.block pOutLb cr.M_out.F :=
      Assn.list_le_block (by simp [nodeMapLabEnc])
    dsimp only [Q']; rw [lpC3B_rearr, hsp]
    exact lpCS_bstep' h1_blk hlb rfl
  refine SE.ret (v := cur + sz1 + cr.M_out.F) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropMainSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of inPtr (Assn.le_iSup_of pMD (Assn.le_iSup_of pCD (Assn.le_iSup_of cur
      (Assn.le_iSup_of side (Assn.le_iSup_of vInv (Assn.le_iSup_of eInv
        (Assn.le_iSup_of Q' le_rfl)))))))) le_rfl)
  dsimp only [Q', d18]
  sep_entail
  all_goals
    try dsimp only [lpCropCallMainCost, lpCropPostMainCost, lpCropMainSpace, cmIn, sz1, cr]
    try wr_omega

end MinorDecomp
