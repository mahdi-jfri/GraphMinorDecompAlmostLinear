/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop2B1
public import MinorDecomp.Nest.BandAlgoPlanarRunCrop2B2
public import MinorDecomp.Nest.BandAlgoPlanarRunCrop2B3
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 2B: Combined Orientation Sub-Stage (`BandAlgoPlanarRunCrop2B`)

Combines `lpCropPeelSide`, `lpCropOmMask`, `lpCropRayWrap`, and `lpCropAlignB` into `lpCropOrient`,
producing the 17-word `lpCropOrientDesc` at `hp` and `lpCropOrientTabs` in `O(E + 1)` time and
`lpCropOrientSpace E = 20 * E + 40` heap words.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Combined Stage (a) Part 2 orientation sub-stage:
writes the 17-word `lpCropOrientDesc` at `hp` and returns the new heap cursor `≤ hp + 20 * E + 40`. -/
wram_def lpCropOrient (peelSideP omMaskP rayWrapP alignBP : ℕ) (r, inPtr, pSD, hp) {
  cur := hp + 18
  cur := peelSideP(pSD, hp, cur)
  pOmMask := cur
  cur := omMaskP(pSD, hp, cur)
  cur := rayWrapP(r, inPtr, pSD, hp, pOmMask, cur)
  cur := alignBP(pSD, hp, cur)
  return cur
}

/-- Spec of `lpCropOrient` (with trailing free slack `rem`). -/
def lpCropOrientSpec (w : ℕ) : Spec (LpCropPeelSideInput × ℕ) where
  pre := fun ⟨x, rem⟩ args =>
    let I := x.I
    let E := I.enc.length
    ⨆ (inPtr : ℕ) (hp : ℕ),
      ⌜args = [I.r, inPtr, x.ptS.pSD, hp] ∧ I.Pre lemma107PlanarD ∧
        x.ptS.Fits I x.hg x.hr0 w ∧ inPtr + E < 2 ^ w ∧
        hp + lpCropOrientSpace E + rem < 2 ^ w⌝ *
      Assn.list inPtr I.enc *
      lpCropSetupTabs I x.ptS x.hg x.hr0 *
      Assn.free hp (lpCropOrientSpace E + rem)
  post := fun ⟨x, rem⟩ args ret =>
    ⨆ (inPtr : ℕ) (hp : ℕ) (pt : LpCropOrientPtrs) (Q : Assn),
      let I := x.I
      let E := I.enc.length
      ⌜args = [I.r, inPtr, x.ptS.pSD, hp] ∧ pt.pOD = hp ∧
        hp ≤ ret ∧ ret ≤ hp + lpCropOrientSpace E ∧ pt.Fits I x.hg x.hr0 w ∧
        lpCropOrientTabs I pt x.hg x.hr0 * Q ≤ Assn.block hp (ret - hp)⌝ *
      Assn.list inPtr I.enc *
      lpCropSetupTabs I x.ptS x.hg x.hr0 *
      lpCropOrientTabs I pt x.hg x.hr0 * Q *
      Assn.free ret (hp + lpCropOrientSpace E - ret + rem)

end

private lemma lpCO_fits_helper {hp E F nG lG lR K r nGp W : ℕ}
    (hW : hp + (20 * E + 40) < W)
    (hF : F ≤ E) (hn : nG ≤ E) (hlG : lG ≤ F) (hlR : lR ≤ F)
    (hK : K ≤ E) (hr : 2 * r ≤ E) (hgp : 2 * nGp ≤ E) :
    let cur0 := hp + 18
    let cur1 := cur0 + (6 * F + 2 * lG + 2 * lR)
    let cur2 := cur1 + nG
    let cur3 := cur2 + (K + 2 * r + 2 * nGp)
    hp + 17 < W ∧
    cur0 + F < W ∧ cur0 + F + F < W ∧
    cur0 + 3 * F + lG + F < W ∧ cur0 + 4 * F + lG + F < W ∧
    cur0 + 6 * F + 2 * lG + lR + lR < W ∧
    cur3 + 2 * lG + lG < W ∧ cur3 + 3 * lG + lG < W ∧
    cur2 + K < W ∧ cur2 + K + r < W ∧ cur2 + K + r + r < W ∧
    cur2 + K + r + r + nGp < W ∧ cur2 + K + r + r + nGp + nGp < W := by
  dsimp only
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma lpCO_rearrAll (d17 d1 onCg sg onCr0 sr0 or0 omRaw qp omM br bx by0 ba bb gam omG qa : Assn) :
    (d17 * onCg * sg * onCr0 * sr0 * or0 * gam * omG * br * bx * by0 * ba * bb) *
      (d1 * omRaw * qp * omM * qa) =
    (d17 * d1) * (onCg * sg * onCr0 * sr0 * omRaw * or0 * qp) * omM *
      (br * bx * by0 * ba * bb) * (gam * omG * qa) := by ac_rfl

private noncomputable def lpCO_setupRest (I : Lemma107PlanarInput) (ptS : LpCropSetupPtrs)
    (hr0 : I.c + 1 < I.s) : Assn :=
  let E := I.enc.length
  let pss := I.R.cells.map Cell.ports
  let vss := I.R.cells.map Cell.verts
  let ess := I.R.cells.map Cell.edges
  let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
  Assn.list ptS.pT1 (mapT1Table I.T.map.toMap) *
  Assn.list ptS.pLab (nodeMapLabTable I.T.map) *
  Assn.list ptS.pPF (pss.flatten ++ List.replicate (E - pss.flatten.length) 0) *
  Assn.list ptS.pPO (csrListOffs pss) *
  Assn.list ptS.pVF (vss.flatten ++ List.replicate (E - vss.flatten.length) 0) *
  Assn.list ptS.pVO (csrListOffs vss) *
  Assn.list ptS.pEF (ess.flatten ++ List.replicate (E - ess.flatten.length) 0) *
  Assn.list ptS.pEO (csrListOffs ess) *
  Assn.list ptS.pShrunk (List.ofFn fun i : Fin I.R.cells.length =>
    (I.T.shrunkFace I.arcChoice i).1) *
  Assn.list ptS.pRawR0 (Fr0.map Fin.val)

private lemma lpCO_setup_split (I : Lemma107PlanarInput) (ptS : LpCropSetupPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) :
    lpCropSetupTabs I ptS hg hr0 =
      Assn.list ptS.pSD (lpCropSetupDesc I ptS hg hr0) *
      Assn.list ptS.pT0 (mapT0Table I.T.map.toMap) *
      Assn.list ptS.pT2 (mapT2Table I.T.map.toMap) *
      Assn.list ptS.pLbN (tab I.T.map.F I.T.map.labN) *
      Assn.list ptS.pRawG ((I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
        (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)).map Fin.val) *
      lpCO_setupRest I ptS hr0 := by
  dsimp only [lpCropSetupTabs, lpCO_setupRest]; ac_rfl

set_option maxHeartbeats 1200000 in
public theorem lpCropOrient_meets {w : ℕ} {prog : Program}
    {fn peelSideP omMaskP rayWrapP alignBP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropOrient peelSideP omMaskP rayWrapP alignBP))
    (hPeel : Meets w prog peelSideP ((lpCropPeelSideSpec w).withCost fun x _ =>
      lpCropPeelSideCost x.I.T.map.F))
    (hMask : Meets w prog omMaskP ((lpCropOmMaskSpec w).withCost fun x _ =>
      lpCropOmMaskCost x.I.enc.length))
    (hRay : Meets w prog rayWrapP ((lpCropRayWrapSpec w).withCost fun x _ =>
      lpCropRayWrapCost x.I.enc.length))
    (hAlign : Meets w prog alignBP ((lpCropAlignBSpec w).withCost fun x _ =>
      lpCropAlignBCost x.I.enc.length)) :
    Meets w prog fn ((lpCropOrientSpec w).withCost fun x _ => lpCropOrientCost x.1.I.enc.length) := by
  sep_enter ⟨⟨I, hg, hr0, ptS⟩, rem⟩ with hpre hfitsS hinFit hhpFit
  dsimp only [lpCropOrientCost, lpCropPeelSideCost, lpCropOmMaskCost, lpCropRayWrapCost,
    lpCropAlignBCost]
  have hb := planarInputBounds I
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set E := I.enc.length
  wr_set F := I.T.map.F
  wr_set nG := I.S.graph.n
  wr_set K := I.K
  wr_set r := I.r
  wr_set nGp := I.Gd.length
  wr_set Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
  wr_set Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
  wr_set lG := Fg.length
  wr_set lR := Fr0.length
  wr_set cr := planarCropDet I
  have hF_le : F ≤ E := hb.hF
  have hn_le : nG ≤ E := hb.hn
  have hlG_le : lG ≤ F := rf.hrawG_len
  have hlR_le : lR ≤ F := rf.hrawR0_len
  have hK_le : K ≤ E := hb.hK
  have hr_le : 2 * r ≤ E := hb.hr
  have hgp_le : 2 * nGp ≤ E := by dsimp only [nGp]; rw [← rf.hgpairs_len]; exact hb.hgpairs
  have hW : hp_1 + (20 * E + 40) < 2 ^ w := by dsimp [lpCropOrientSpace] at hhpFit; wr_omega
  have h10w : 10 < 2 ^ w := by wr_omega
  have h2lG : 2 * lG < 2 ^ w := by wr_omega
  have hF_fits : ptS.pSD + 24 < 2 ^ w ∧ ptS.pT0 + F < 2 ^ w ∧ ptS.pT2 + F < 2 ^ w ∧
      ptS.pLbN + F < 2 ^ w ∧ ptS.pRawG + lG < 2 ^ w := by
    rcases hfitsS with ⟨h0, h1, _, h3, _, h5, _, _, _, _, _, _, _, h13, _⟩
    exact ⟨h0, h1, h3, h5, h13⟩
  let psIn : LpCropPeelSideInput := ⟨I, hg, hr0, ptS⟩
  wr_set sz1 := lpCropPeelSideSpace psIn
  wr_set sz3 := lpCropRayWrapSpace I
  wr_set cur0 := hp_1 + 18
  wr_set cur1 := cur0 + sz1
  wr_set cur2 := cur1 + nG
  wr_set cur3 := cur2 + sz3
  wr_set pOnCg := cur0
  wr_set pSideG := cur0 + F
  wr_set pOnCr0 := cur0 + 3 * F + lG
  wr_set pSideR0 := cur0 + 4 * F + lG
  wr_set pOmRaw := cur0 + 6 * F + lG + lR
  wr_set pOmR0 := cur0 + 6 * F + 2 * lG + lR
  wr_set pBRay := cur2
  wr_set pBX0 := cur2 + K
  wr_set pBY0 := pBX0 + r
  wr_set pBGdA := pBY0 + r
  wr_set pBGdB := pBGdA + nGp
  let alIn : LpCropAlignBInput :=
    ⟨I, hg, hr0, ptS, pOnCg, pSideG, pOnCr0, pSideR0, pOmR0, pBRay, pBX0, pBY0, pBGdA, pBGdB, pOmRaw⟩
  wr_set sz4 := lpCropAlignBSpace alIn
  wr_set cur4 := cur3 + sz4
  have hsz1 : sz1 = 6 * F + 2 * lG + 2 * lR := rfl
  have hsz3 : sz3 = K + 2 * r + 2 * nGp := rfl
  have hsz4 : sz4 = 4 * lG := rfl
  have htot : 18 + sz1 + nG + sz3 + sz4 ≤ lpCropOrientSpace E := by
    dsimp only [lpCropOrientSpace]; wr_omega
  have hpOR_fit : pOmRaw + (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)).length < 2 ^ w := by
    change pOmRaw + lG < 2 ^ w; wr_omega
  have hal_pSD : alIn.ptS.pSD + 24 < 2 ^ w := hF_fits.1
  have hal_pT0 : alIn.ptS.pT0 + alIn.I.T.map.F < 2 ^ w := hF_fits.2.1
  have hal_pT2 : alIn.ptS.pT2 + alIn.I.T.map.F < 2 ^ w := hF_fits.2.2.1
  have hal_pLbN : alIn.ptS.pLbN + alIn.I.T.map.F < 2 ^ w := hF_fits.2.2.2.1
  have hal_pSG : alIn.pSideG + alIn.I.T.map.F < 2 ^ w := by
    dsimp only [alIn, pSideG, cur0]; wr_omega
  have hal_pOR : alIn.pOmRaw + (alIn.I.T.fullTrace alIn.I.hR
      (alIn.I.hN.grounded ⟨alIn.I.c + Wall.lemma106L alIn.I.p + 1, alIn.hg⟩)
      (alIn.I.hN.avoids_center ⟨alIn.I.c + Wall.lemma106L alIn.I.p + 1, alIn.hg⟩)).length < 2 ^ w :=
    hpOR_fit
  have hal_pRG : alIn.ptS.pRawG + (alIn.I.T.fullTrace alIn.I.hR
      (alIn.I.hN.grounded ⟨alIn.I.c + Wall.lemma106L alIn.I.p + 1, alIn.hg⟩)
      (alIn.I.hN.avoids_center ⟨alIn.I.c + Wall.lemma106L alIn.I.p + 1, alIn.hg⟩)).length < 2 ^ w :=
    hF_fits.2.2.2.2
  have hal_2lG : 2 * (alIn.I.T.fullTrace alIn.I.hR
      (alIn.I.hN.grounded ⟨alIn.I.c + Wall.lemma106L alIn.I.p + 1, alIn.hg⟩)
      (alIn.I.hN.avoids_center ⟨alIn.I.c + Wall.lemma106L alIn.I.p + 1, alIn.hg⟩)).length < 2 ^ w :=
    h2lG
  have hal_cur : cur3 + lpCropAlignBSpace alIn < 2 ^ w := by
    change cur3 + sz4 < 2 ^ w; dsimp only [cur3, cur2, cur1, cur0]; wr_omega
  have hcur4_le : cur4 ≤ hp_1 + lpCropOrientSpace I.enc.length := by
    dsimp only [cur4, cur3, cur2, cur1, cur0, lpCropOrientSpace]; wr_omega
  -- Split `Assn.free hp_1` into descriptor slices + 4 call arenas + trailing free
  sep_apply (show Assn.free hp_1 (lpCropOrientSpace E + rem) =
      Assn.free hp_1 5 * Assn.free (hp_1 + 5) 2 * Assn.free (hp_1 + 7) 10 * Assn.free (hp_1 + 17) 1 *
      Assn.free cur0 sz1 * Assn.free cur1 nG * Assn.free cur2 sz3 * Assn.free cur3 sz4 *
      Assn.free cur4 (hp_1 + lpCropOrientSpace E - cur4 + rem) by
    symm; repeat rw [lpCS_fstep (by wr_omega)]
    congr 1; wr_omega)
  -- Step 0: `cur := hp + 18`
  sep_step
  -- Call 1: `lpCropPeelSide`
  sep_step from psIn
  have hc1 : cur = cur1 := by wr_omega
  subst hc1
  have h1_blk : Assn.list pOnCg (cycleMarkArray I.T.map.toMap Fg) *
      Assn.list pSideG cr.sideIn_g *
      Assn.list pOnCr0 (cycleMarkArray I.T.map.toMap Fr0) *
      Assn.list pSideR0 (lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag) *
      Assn.list pOmRaw (Fg.map fun z => I.T.map.labN z.1 - 1) *
      Assn.list pOmR0 ((I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag).map fun z => I.T.map.labN z.1 - 1) *
      QP ≤ Assn.block cur0 sz1 := by assumption
  -- Split `lpCropSetupTabs` into the 5 touched tables + 1 opaque frame atom
  sep_apply (lpCO_setup_split I ptS hg hr0)
  -- Call 2: `pOmMask := cur; cur := omMaskP(...)`
  sep_step
  sep_step from (⟨I, hg, hr0, ptS, pOmRaw⟩ : LpCropOmMaskInput)
  have hc2 : cur = cur2 := by wr_omega
  subst hc2
  -- Call 3: `cur := rayWrapP(...)`
  sep_step from (⟨I, hg, hr0, ptS, cur1⟩ : LpCropRayWrapInput)
  have hc3 : cur = cur3 := by wr_omega
  subst hc3
  have h3_blk : Assn.list pBRay cr.bRay * Assn.list pBX0 cr.bX0 * Assn.list pBY0 cr.bY0 *
      Assn.list pBGdA ((List.range nGp).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0) *
      Assn.list pBGdB ((List.range nGp).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0) ≤
      Assn.block cur2 sz3 := by assumption
  -- Call 4: `cur := alignBP(...)`
  sep_step from alIn
  have hc4 : cur = cur4 := by wr_omega
  subst hc4
  have h4_blk : Assn.list (cur3 + 2 * lG) cr.Γ_gFlags * Assn.list (cur3 + 3 * lG) cr.Ω_g * QA ≤
      Assn.block cur3 sz4 := by assumption
  -- Assemble `LpCropOrientPtrs`, `Fits`, and block witness
  wr_set pGamG := cur3 + 2 * lG
  wr_set pOmG := cur3 + 3 * lG
  let pt : LpCropOrientPtrs :=
    ⟨hp_1, pOnCg, pSideG, pOnCr0, pSideR0, pOmR0, pGamG, pOmG, pBRay, pBX0, pBY0, pBGdA, pBGdB⟩
  have hfitsO : pt.Fits I hg hr0 w := by
    dsimp only [LpCropOrientPtrs.Fits, pt, pOnCg, pSideG, pOnCr0, pSideR0, pOmR0, pGamG, pOmG,
      pBRay, pBX0, pBY0, pBGdA, pBGdB, cur3, cur2, cur1, cur0]
    rw [hsz1, hsz3]
    exact lpCO_fits_helper hW hF_le hn_le hlG_le hlR_le hK_le hr_le hgp_le
  wr_set Ωraw := Fg.map fun z => I.T.map.labN z.1 - 1
  wr_set Q : Assn := Assn.list (hp_1 + 17) [pOmRaw] * Assn.list pOmRaw Ωraw * QP *
    Assn.list cur1 cr.omMask * QA
  have hQ_blk : lpCropOrientTabs I pt hg hr0 * Q ≤ Assn.block hp_1 (cur4 - hp_1) := by
    have hd17 : Assn.list hp_1 (lpCropOrientDesc I pt) ≤ Assn.block hp_1 17 :=
      Assn.list_le_block (by simp [lpCropOrientDesc])
    have hd1 : Assn.list (hp_1 + 17) [pOmRaw] ≤ Assn.block (hp_1 + 17) 1 :=
      Assn.list_le_block (by simp)
    have hdesc : Assn.list hp_1 (lpCropOrientDesc I pt) * Assn.list (hp_1 + 17) [pOmRaw] ≤
        Assn.block hp_1 18 := lpCS_bstep' hd17 hd1 (by wr_omega)
    have hmask : Assn.list cur1 cr.omMask ≤ Assn.block cur1 nG :=
      Assn.list_le_block (by simp [cr, planarCropDet, markListMask, nG])
    dsimp only [lpCropOrientTabs, Q, pt]
    rw [lpCO_rearrAll, show cur4 - hp_1 = 18 + sz1 + nG + sz3 + sz4 by wr_omega]
    exact lpCS_bstep' (lpCS_bstep' (lpCS_bstep' (lpCS_bstep' hdesc h1_blk (by wr_omega))
      hmask (by wr_omega)) h3_blk (by wr_omega)) h4_blk (by wr_omega)
  refine SE.ret (v := cur4) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropOrientSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of inPtr (Assn.le_iSup_of hp_1 (Assn.le_iSup_of pt (Assn.le_iSup_of Q le_rfl)))) le_rfl)
  rw [lpCO_setup_split I ptS hg hr0]
  dsimp only [lpCropOrientTabs, Q, pt] at hQ_blk ⊢
  sep_entail
  unfold lpCropPeelSideCost lpCropOmMaskCost lpCropRayWrapCost lpCropAlignBCost
  dsimp only [psIn, alIn]; wr_omega

end MinorDecomp
