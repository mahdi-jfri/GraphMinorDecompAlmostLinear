/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunTabs
public import MinorDecomp.Nest.BandAlgoPlanarRunCrop3B
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) First Half: Setup, Orient, Masks, and Main Restriction (`BandAlgoPlanarRunCropPre`)

Combines Calls 1–4 of Stage (a) (`lpCropSetup`, `lpCropOrient`, `lpCropMasks`, `lpCropMain`)
into `lpCropPre`: writes the 4-word header `[pSD, pOD, pMD, pCD]` at `hp` and returns the
next free heap pointer `≤ hp + lpCropPreSpace E`. The stage `lpCropStage`
(`BandAlgoPlanarRunCrop.lean`) calls it.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pure Helpers and Frame Splits -/

@[expose] public section

/-- Opaque bundle of the 11 kept output tables from `lpCropMain`. -/
noncomputable def lpCSt_cKeep (cr : PlanarCropDet)
    (pNT0 pNT1 pNT2 pOutLb pGOut pSites pKeptV pKeptE pXg pYg pMCI0 : ℕ) : Assn :=
  Assn.list pNT0 (mapT0Table cr.M_out.toMap) *
  Assn.list pNT1 (mapT1Table cr.M_out.toMap) *
  Assn.list pNT2 (mapT2Table cr.M_out.toMap) *
  Assn.list pOutLb (nodeMapLabEnc cr.M_out) *
  Assn.list pGOut cr.S_g.graph.encode *
  Assn.list pSites cr.S_g.sites *
  Assn.list pKeptV cr.keptV *
  Assn.list pKeptE cr.keptE *
  Assn.list pXg cr.X_sub *
  Assn.list pYg cr.Y_sub *
  Assn.list pMCI0 cr.mCI0

/-- Output pointer record produced by `lpCropPre` and consumed by `lpCropStage`. -/
structure LpCropPrePtrs where
  ptS : LpCropSetupPtrs
  ptO : LpCropOrientPtrs
  pMD : ℕ
  pVM : ℕ
  pEM : ℕ
  pMC : ℕ
  pCD : ℕ
  c4 : ℕ
  pTank : ℕ
  pCycA : ℕ
  pKeptF : ℕ
  pOTN : ℕ
  pNT0 : ℕ
  pNT1 : ℕ
  pNT2 : ℕ
  pKeptV : ℕ
  pVInv : ℕ
  pKeptE : ℕ
  pEInv : ℕ
  pGOut : ℕ
  pSites : ℕ
  pXg : ℕ
  pYg : ℕ
  pLens : ℕ
  pMCI0 : ℕ
  pMeta : ℕ
  pOutLb : ℕ

/-- The 27-word descriptor written at `pp.pCD` by `lpCropMain`. -/
noncomputable def LpCropPrePtrs.d27 (cr : PlanarCropDet) (pp : LpCropPrePtrs) : List ℕ :=
  [pp.pNT0, pp.pNT1, pp.pNT2, pp.pTank, pp.pOTN, pp.pGOut, pp.pSites, pp.pKeptV, pp.pKeptE,
   pp.pVInv, pp.pEInv, pp.pXg, pp.pYg, pp.pMCI0, pp.pKeptF, pp.pCycA, pp.pLens, pp.pMeta,
   pp.pOutLb, cr.outer_out, cr.hole_out, cr.M_out.F, cr.keptV.length,
   cr.keptE.length, 2 + 2 * cr.keptE.length, cr.X_sub.length, cr.Y_sub.length]

/-- Word-size fit condition on all pointers exported by `lpCropPre`. -/
def LpCropPrePtrs.Fits (I : Lemma107PlanarInput) (hg : I.c + Wall.lemma106L I.p + 1 < I.s)
    (hr0 : I.c + 1 < I.s) (pp : LpCropPrePtrs) (w : ℕ) : Prop :=
  let cr := planarCropDet I
  let F := I.T.map.F
  let nG := I.S.graph.n
  let mG := I.S.graph.m
  pp.ptS.Fits I hg hr0 w ∧
  pp.ptO.Fits I hg hr0 w ∧
  pp.pMD + 3 < 2 ^ w ∧ pp.pVM + nG < 2 ^ w ∧ pp.pEM + mG < 2 ^ w ∧
  pp.pCD + 27 < 2 ^ w ∧
  pp.pTank + F < 2 ^ w ∧ pp.pOTN + F < 2 ^ w ∧
  pp.pVInv + nG < 2 ^ w ∧ pp.pEInv + mG < 2 ^ w ∧
  pp.pNT0 + cr.M_out.F < 2 ^ w ∧ pp.pNT1 + cr.M_out.F < 2 ^ w ∧
  pp.pNT2 + cr.M_out.F < 2 ^ w ∧ pp.pOutLb + cr.M_out.F < 2 ^ w ∧
  pp.pGOut + cr.S_g.graph.encode.length < 2 ^ w ∧
  pp.pSites + cr.S_g.sites.length < 2 ^ w ∧
  pp.pKeptV + cr.keptV.length < 2 ^ w ∧ pp.pKeptE + cr.keptE.length < 2 ^ w ∧
  pp.pXg + cr.X_sub.length < 2 ^ w ∧ pp.pYg + cr.Y_sub.length < 2 ^ w ∧
  pp.pMCI0 + cr.mCI0.length < 2 ^ w

/-- Memory ownership of `lpCropPre`'s live tables (everything before `Q`). -/
noncomputable def lpCropPreTabs (I : Lemma107PlanarInput) (hg : I.c + Wall.lemma106L I.p + 1 < I.s)
    (hr0 : I.c + 1 < I.s) (hp : ℕ) (pp : LpCropPrePtrs)
    (side vInv eInv : List ℕ) : Assn :=
  let cr := planarCropDet I
  Assn.list hp [pp.ptS.pSD, pp.ptO.pOD, pp.pMD, pp.pCD] *
  lpCropSetupTabs I pp.ptS hg hr0 *
  lpCropOrientTabs I pp.ptO hg hr0 *
  Assn.list pp.pMD [pp.pVM, pp.pEM, pp.pMC] *
  Assn.list pp.pVM cr.vMask_g *
  Assn.list pp.pEM cr.eMask_g *
  Assn.list pp.pMC cr.mCI0Old *
  Assn.list pp.pCD (pp.d27 cr) *
  lpCSt_cKeep cr pp.pNT0 pp.pNT1 pp.pNT2 pp.pOutLb pp.pGOut pp.pSites
    pp.pKeptV pp.pKeptE pp.pXg pp.pYg pp.pMCI0 *
  Assn.list pp.pTank side *
  Assn.list pp.pOTN (oldToNewTable I.T.map.toMap cr.sideOut_g) *
  Assn.list pp.pVInv vInv *
  Assn.list pp.pEInv eInv

end

private lemma lpCP_graph_enc_len (G : Graph) : G.encode.length = 2 + 2 * G.edges.length := by
  have hflat : ∀ es : List (ℕ × ℕ), (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
    intro es; induction es with
    | nil => simp
    | cons _ _ ih => simp [ih]; wr_omega
  simp [Graph.encode, encPairs, hflat]; wr_omega

private lemma lpCP_bank_lens (Ω : List ℕ) (x0 xL yF yL : ℕ) :
    (cropBanksDet Ω x0 xL yF yL).1.length ≤ Ω.length ∧
    (cropBanksDet Ω x0 xL yF yL).2.length ≤ Ω.length := by
  unfold cropBanksDet
  refine ⟨?_, ?_⟩
  · simp only [List.length_take, List.length_rotate]; wr_omega
  · simp only [List.length_take, List.length_drop, List.length_rotate]; wr_omega

private lemma lpCP_cr_facts (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (rf : PlanarCropRunFacts I) (hg : I.c + Wall.lemma106L I.p + 1 < I.s) :
    let cr := planarCropDet I
    let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    cr.Ω_g.length = Fg.length ∧
    cr.M_out.F ≤ I.T.map.F ∧
    cr.keptV.length ≤ I.S.graph.n ∧
    cr.keptE.length ≤ I.S.graph.m ∧
    cr.S_g.graph.encode.length = 2 + 2 * cr.keptE.length ∧
    cr.S_g.sites.length = cr.Ω_g.length ∧
    cr.X_sub.length ≤ cr.Ω_g.length ∧
    cr.Y_sub.length ≤ cr.Ω_g.length ∧
    cr.mCI0.length = cr.keptV.length := by
  have hΩL : (planarCropDet I).Ω_g.length =
      (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
        (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)).length := by
    have h1 := (lpCO_rawG_eq I hpre hg).2.2.2.2
    rw [h1]; simp only [alignCycleBySideDet, lcOrientDir, List.length_map]
    split_ifs <;> simp [Map.reverseCycle]
  have hMoutF : (planarCropDet I).M_out.F ≤ I.T.map.F := by
    have h := congrArg List.length rf.hMout_labN
    simp only [List.length_map, surf_length_tab] at h
    rw [← h]; unfold keptFlagsBySide
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hkV : (planarCropDet I).keptV.length ≤ I.S.graph.n := by
    have hEq : (planarCropDet I).keptV = ascCompactList I.S.graph.n (planarCropDet I).vMask_g := by
      delta planarCropDet; dsimp (config := { zeta := false }) only
    rw [hEq]; unfold ascCompactList; exact le_trans (List.length_filter_le _ _) (by simp)
  have hkE : (planarCropDet I).keptE.length ≤ I.S.graph.m := by
    have hEq : (planarCropDet I).keptE = ascCompactList I.S.graph.m (planarCropDet I).eMask_g := by
      delta planarCropDet; dsimp (config := { zeta := false }) only
    rw [hEq]; unfold ascCompactList; exact le_trans (List.length_filter_le _ _) (by simp)
  have hSg : (planarCropDet I).S_g = compactSocietyDet I.S.graph
      (planarCropDet I).vMask_g (planarCropDet I).eMask_g (planarCropDet I).Ω_g := by
    delta planarCropDet; dsimp (config := { zeta := false }) only
  have hSge : (planarCropDet I).S_g.graph.edges.length = (planarCropDet I).keptE.length := by
    rw [hSg]; dsimp only [compactSocietyDet, compactGraphDet]
    have hEq : (planarCropDet I).keptE = ascCompactList I.S.graph.m (planarCropDet I).eMask_g := by
      delta planarCropDet; dsimp (config := { zeta := false }) only
    rw [hEq, List.length_map]
  have hSgEnc : (planarCropDet I).S_g.graph.encode.length = 2 + 2 * (planarCropDet I).keptE.length := by
    rw [lpCP_graph_enc_len, hSge]
  have hSgS : (planarCropDet I).S_g.sites.length = (planarCropDet I).Ω_g.length := by
    rw [hSg]; dsimp only [compactSocietyDet]; exact List.length_map _
  have hXY : (planarCropDet I).X_sub.length ≤ (planarCropDet I).Ω_g.length ∧
      (planarCropDet I).Y_sub.length ≤ (planarCropDet I).Ω_g.length := by
    have hX : (planarCropDet I).X_sub = (cropBanksDet (planarCropDet I).Ω_g
        (planarCropDet I).x0 (planarCropDet I).xLast (planarCropDet I).yFirst
        (planarCropDet I).yLast).1.map fun v => (planarCropDet I).vInv.getD v 0 := by
      delta planarCropDet; dsimp (config := { zeta := false }) only
    have hY : (planarCropDet I).Y_sub = (cropBanksDet (planarCropDet I).Ω_g
        (planarCropDet I).x0 (planarCropDet I).xLast (planarCropDet I).yFirst
        (planarCropDet I).yLast).2.map fun v => (planarCropDet I).vInv.getD v 0 := by
      delta planarCropDet; dsimp (config := { zeta := false }) only
    rw [hX, hY, List.length_map, List.length_map]
    exact lpCP_bank_lens _ _ _ _ _
  have hmCI0 : (planarCropDet I).mCI0.length = (planarCropDet I).keptV.length := by
    have hEq : (planarCropDet I).mCI0 =
        pullVertMask (planarCropDet I).keptV (planarCropDet I).mCI0Old := by
      delta planarCropDet; dsimp (config := { zeta := false }) only
    rw [hEq]; simp [pullVertMask]
  exact ⟨hΩL, hMoutF, hkV, hkE, hSgEnc, hSgS, hXY.1, hXY.2, hmCI0⟩

private noncomputable def lpCP_setupMaskRest (I : Lemma107PlanarInput) (ptS : LpCropSetupPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) : Assn :=
  let E := I.enc.length
  let pss := I.R.cells.map Cell.ports
  let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
  let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
  Assn.list ptS.pT0 (mapT0Table I.T.map.toMap) *
  Assn.list ptS.pT1 (mapT1Table I.T.map.toMap) *
  Assn.list ptS.pT2 (mapT2Table I.T.map.toMap) *
  Assn.list ptS.pLab (nodeMapLabTable I.T.map) *
  Assn.list ptS.pPF (pss.flatten ++ List.replicate (E - pss.flatten.length) 0) *
  Assn.list ptS.pPO (csrListOffs pss) *
  Assn.list ptS.pRawG (Fg.map Fin.val) *
  Assn.list ptS.pRawR0 (Fr0.map Fin.val)

private lemma lpCP_setup_mask_split (I : Lemma107PlanarInput) (ptS : LpCropSetupPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) :
    let E := I.enc.length
    let vss := I.R.cells.map Cell.verts
    let ess := I.R.cells.map Cell.edges
    lpCropSetupTabs I ptS hg hr0 =
      Assn.list ptS.pSD (lpCropSetupDesc I ptS hg hr0) *
      Assn.list ptS.pLbN (tab I.T.map.F I.T.map.labN) *
      Assn.list ptS.pVF (vss.flatten ++ List.replicate (E - vss.flatten.length) 0) *
      Assn.list ptS.pVO (csrListOffs vss) *
      Assn.list ptS.pEF (ess.flatten ++ List.replicate (E - ess.flatten.length) 0) *
      Assn.list ptS.pEO (csrListOffs ess) *
      Assn.list ptS.pShrunk (List.ofFn fun i : Fin I.R.cells.length =>
        (I.T.shrunkFace I.arcChoice i).1) *
      lpCP_setupMaskRest I ptS hg hr0 := by
  dsimp only [lpCropSetupTabs, lpCP_setupMaskRest]; ac_rfl

private noncomputable def lpCP_orientMaskRest (I : Lemma107PlanarInput)
    (ptO : LpCropOrientPtrs) : Assn :=
  let cr := planarCropDet I
  let bGdA := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0
  let bGdB := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0
  Assn.list ptO.pGamG cr.Γ_gFlags *
  Assn.list ptO.pBRay cr.bRay *
  Assn.list ptO.pBX0 cr.bX0 *
  Assn.list ptO.pBY0 cr.bY0 *
  Assn.list ptO.pBGdA bGdA *
  Assn.list ptO.pBGdB bGdB

private lemma lpCP_orient_mask_split (I : Lemma107PlanarInput) (ptO : LpCropOrientPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) :
    let cr := planarCropDet I
    let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
      (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
    let sideInR0 := lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag
    let Ωr0 := (I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag).map fun z => I.T.map.labN z.1 - 1
    lpCropOrientTabs I ptO hg hr0 =
      Assn.list ptO.pOD (lpCropOrientDesc I ptO) *
      Assn.list ptO.pOnCg (cycleMarkArray I.T.map.toMap Fg) *
      Assn.list ptO.pSideG cr.sideIn_g *
      Assn.list ptO.pOnCr0 (cycleMarkArray I.T.map.toMap Fr0) *
      Assn.list ptO.pSideR0 sideInR0 *
      Assn.list ptO.pOmR0 Ωr0 *
      Assn.list ptO.pOmG cr.Ω_g *
      lpCP_orientMaskRest I ptO := by
  dsimp only [lpCropOrientTabs, lpCP_orientMaskRest]
  wr_set cr := planarCropDet I; clear_value cr; ac_rfl

private noncomputable def lpCP_setupMainRest (I : Lemma107PlanarInput) (ptS : LpCropSetupPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) : Assn :=
  let E := I.enc.length
  let pss := I.R.cells.map Cell.ports
  let vss := I.R.cells.map Cell.verts
  let ess := I.R.cells.map Cell.edges
  let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
  let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
  Assn.list ptS.pPF (pss.flatten ++ List.replicate (E - pss.flatten.length) 0) *
  Assn.list ptS.pPO (csrListOffs pss) *
  Assn.list ptS.pVF (vss.flatten ++ List.replicate (E - vss.flatten.length) 0) *
  Assn.list ptS.pVO (csrListOffs vss) *
  Assn.list ptS.pEF (ess.flatten ++ List.replicate (E - ess.flatten.length) 0) *
  Assn.list ptS.pEO (csrListOffs ess) *
  Assn.list ptS.pShrunk (List.ofFn fun i : Fin I.R.cells.length =>
    (I.T.shrunkFace I.arcChoice i).1) *
  Assn.list ptS.pRawG (Fg.map Fin.val) *
  Assn.list ptS.pRawR0 (Fr0.map Fin.val)

private lemma lpCP_setup_main_split (I : Lemma107PlanarInput) (ptS : LpCropSetupPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) :
    lpCropSetupTabs I ptS hg hr0 =
      Assn.list ptS.pSD (lpCropSetupDesc I ptS hg hr0) *
      Assn.list ptS.pT0 (mapT0Table I.T.map.toMap) *
      Assn.list ptS.pT1 (mapT1Table I.T.map.toMap) *
      Assn.list ptS.pT2 (mapT2Table I.T.map.toMap) *
      Assn.list ptS.pLab (nodeMapLabTable I.T.map) *
      Assn.list ptS.pLbN (tab I.T.map.F I.T.map.labN) *
      lpCP_setupMainRest I ptS hg hr0 := by
  dsimp only [lpCropSetupTabs, lpCP_setupMainRest]; ac_rfl

private noncomputable def lpCP_orientMainRest (I : Lemma107PlanarInput) (ptO : LpCropOrientPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) : Assn :=
  let cr := planarCropDet I
  let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
  let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
  let sideInR0 := lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag
  let Ωr0 := (I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag).map fun z => I.T.map.labN z.1 - 1
  let bGdA := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0
  let bGdB := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0
  Assn.list ptO.pOnCg (cycleMarkArray I.T.map.toMap Fg) *
  Assn.list ptO.pSideG cr.sideIn_g *
  Assn.list ptO.pOnCr0 (cycleMarkArray I.T.map.toMap Fr0) *
  Assn.list ptO.pSideR0 sideInR0 *
  Assn.list ptO.pOmR0 Ωr0 *
  Assn.list ptO.pBRay cr.bRay *
  Assn.list ptO.pBX0 cr.bX0 *
  Assn.list ptO.pBY0 cr.bY0 *
  Assn.list ptO.pBGdA bGdA *
  Assn.list ptO.pBGdB bGdB

private lemma lpCP_orient_main_split (I : Lemma107PlanarInput) (ptO : LpCropOrientPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) :
    let cr := planarCropDet I
    lpCropOrientTabs I ptO hg hr0 =
      Assn.list ptO.pOD (lpCropOrientDesc I ptO) *
      Assn.list ptO.pGamG cr.Γ_gFlags *
      Assn.list ptO.pOmG cr.Ω_g *
      lpCP_orientMainRest I ptO hg hr0 := by
  dsimp only [lpCropOrientTabs, lpCP_orientMainRest]
  wr_set cr := planarCropDet I; clear_value cr; ac_rfl

private lemma lpCP_main_rearr
    (t0 t1 t2 lb tk otn g s kv ke vi ei xg yg mc q : Assn) :
    (t0 * t1 * t2 * lb * g * s * kv * ke * xg * yg * mc) * (tk * otn * vi * ei * q) =
    t0 * t1 * t2 * lb * tk * otn * g * s * kv * ke * vi * ei * xg * yg * mc * q := by ac_rfl

private lemma lpCP_blk_rearr
    (hdr sT oT mD vm em mc cD cK tk otn vi ei q1 q2 q4 : Assn) :
    (hdr * sT * oT * mD * vm * em * mc * cD * cK * tk * otn * vi * ei) * (q1 * q2 * q4) =
    hdr * (sT * q1) * (oT * q2) * (mD * vm * em * mc) * (cD * (cK * (tk * otn * vi * ei * q4))) := by
  ac_rfl

private lemma lpCP_fits_helper
    {c4 F lG nG mG mF kV kE sS xL yL mC W : ℕ}
    (hc4 : c4 + (9 * F + 5 * lG + 3 * nG + 4 * mG + 8 + mF) < W)
    (hmF : mF ≤ F) (hkV : kV ≤ nG) (hkE : kE ≤ mG)
    (hsS : sS = lG) (hxL : xL ≤ lG) (hyL : yL ≤ lG) (hmC : mC = kV) :
    c4 + F + F < W ∧
    c4 + 4 * F + lG + F < W ∧
    c4 + 9 * F + lG + nG + nG < W ∧
    c4 + 9 * F + lG + 2 * nG + mG + mG < W ∧
    c4 + 5 * F + lG + mF < W ∧
    c4 + 6 * F + lG + mF < W ∧
    c4 + 7 * F + lG + mF < W ∧
    c4 + (9 * F + 5 * lG + 3 * nG + 4 * mG + 8) + mF < W ∧
    c4 + 9 * F + lG + 2 * nG + 2 * mG + (2 + 2 * kE) < W ∧
    c4 + 9 * F + lG + 2 * nG + 4 * mG + 2 + sS < W ∧
    c4 + 9 * F + lG + kV < W ∧
    c4 + 9 * F + lG + 2 * nG + kE < W ∧
    c4 + 9 * F + 3 * lG + 2 * nG + 4 * mG + 2 + xL < W ∧
    c4 + 9 * F + 4 * lG + 2 * nG + 4 * mG + 2 + yL < W ∧
    c4 + 9 * F + 5 * lG + 2 * nG + 4 * mG + 4 + mC < W := by
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-! ## 2. Procedure `lpCropPre` (4 Calls: `lpCropSetup`, `lpCropOrient`, `lpCropMasks`, `lpCropMain`) -/

@[expose] public section

/-- Heap space budget for `lpCropPre`. -/
def lpCropPreSpace (E : ℕ) : ℕ := 84 * E + 130

/-- Explicit linear time bound for `lpCropPre`. -/
def lpCropPreCost (E : ℕ) : ℕ := 12700 * E + 8400

/-- First half of Stage (a): invokes `lpCropSetup`, `lpCropOrient`, `lpCropMasks`, and `lpCropMain`,
stores `[pSD, pOD, pMD, pCD]` at `hp .. hp + 3`, and returns the next free heap pointer. -/
wram_def lpCropPre (setupP orientP masksP mainP : ℕ) (p, c, r, inPtr, inLen, hp) {
  pSD := hp + 4
  cur := setupP(p, c, inPtr, inLen, pSD)
  pOD := cur
  cur := orientP(r, inPtr, pSD, pOD)
  pMD := cur
  cur := masksP(c, inPtr, pSD, pOD, pMD)
  pCD := cur
  cur := cur + 27
  cur := mainP(inPtr, pSD, pOD, pMD, pCD, cur)
  mem[hp] := pSD
  mem[hp + 1] := pOD
  mem[hp + 2] := pMD
  mem[hp + 3] := pCD
  return cur
}

/-- Word-RAM specification of `lpCropPre` with trailing free slack `rem`. -/
def lpCropPreSpec (w : ℕ) : Spec (Lemma107PlanarInput × ℕ) where
  pre := fun ⟨I, rem⟩ args =>
    let E := I.enc.length
    ⨆ (inPtr : ℕ) (hp : ℕ),
      ⌜args = [I.p, I.c, I.r, inPtr, E, hp] ∧ I.Pre lemma107PlanarD ∧
        inPtr + E < 2 ^ w ∧ hp + lpCropPreSpace E + rem < 2 ^ w⌝ *
      Assn.list inPtr I.enc * Assn.free hp (lpCropPreSpace E + rem)
  post := fun ⟨I, rem⟩ args ret =>
    let E := I.enc.length
    let F := I.T.map.F
    let nG := I.S.graph.n
    let mG := I.S.graph.m
    let cr := planarCropDet I
    let Γg := lcFlagsFin I.T.map cr.Γ_gFlags
    ⨆ (inPtr : ℕ) (hp : ℕ)
      (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s)
      (pp : LpCropPrePtrs) (side : List ℕ) (vInv : List ℕ) (eInv : List ℕ) (Q : Assn),
      ⌜args = [I.p, I.c, I.r, inPtr, E, hp] ∧
        hp + 4 ≤ ret ∧ ret ≤ hp + lpCropPreSpace E ∧ pp.Fits I hg hr0 w ∧
        side.length = F ∧
        (∀ z : Fin F, side.getD z.1 0 = 1 ↔ I.T.map.toMap.SameFaceSide Γg I.T.outerFlag z) ∧
        vInv.length = nG ∧ eInv.length = mG ∧
        (∀ v < nG, cr.vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = cr.keptV.idxOf v) ∧
        (∀ e < mG, cr.eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = cr.keptE.idxOf e) ∧
        lpCropPreTabs I hg hr0 hp pp side vInv eInv * Q ≤ Assn.block hp (ret - hp)⌝ *
      Assn.list inPtr I.enc *
      lpCropPreTabs I hg hr0 hp pp side vInv eInv * Q *
      Assn.free ret (hp + lpCropPreSpace E - ret + rem)

end

private lemma lpCP_cKeep_eq (cr : PlanarCropDet)
    (pNT0 pNT1 pNT2 pOutLb pGOut pSites pKeptV pKeptE pXg pYg pMCI0 : ℕ) :
    Assn.list pNT0 (mapT0Table cr.M_out.toMap) *
    Assn.list pNT1 (mapT1Table cr.M_out.toMap) *
    Assn.list pNT2 (mapT2Table cr.M_out.toMap) *
    Assn.list pOutLb (nodeMapLabEnc cr.M_out) *
    Assn.list pGOut cr.S_g.graph.encode *
    Assn.list pSites cr.S_g.sites *
    Assn.list pKeptV cr.keptV *
    Assn.list pKeptE cr.keptE *
    Assn.list pXg cr.X_sub *
    Assn.list pYg cr.Y_sub *
    Assn.list pMCI0 cr.mCI0 =
    lpCSt_cKeep cr pNT0 pNT1 pNT2 pOutLb pGOut pSites pKeptV pKeptE pXg pYg pMCI0 := rfl

attribute [local irreducible] planarCropDet lpCropSetupTabs lpCropOrientTabs
  lpCropSetupDesc lpCropOrientDesc lpCSt_cKeep

set_option maxHeartbeats 800000 in
public theorem lpCropPre_meets {w : ℕ} {prog : Program} {fn setupP orientP masksP mainP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropPre setupP orientP masksP mainP))
    (hSetup : Meets w prog setupP ((lpCropSetupSpec w).withCost fun x _ =>
      lpCropSetupCost x.1.enc.length))
    (hOrient : Meets w prog orientP ((lpCropOrientSpec w).withCost fun x _ =>
      lpCropOrientCost x.1.I.enc.length))
    (hMasks : Meets w prog masksP ((lpCropMasksSpec w).withCost fun x _ =>
      lpCropMasksCost x.I.enc.length))
    (hMain : Meets w prog mainP ((lpCropMainSpec w).withCost fun x _ =>
      lpCropMainCost x.I.enc.length)) :
    Meets w prog fn ((lpCropPreSpec w).withCost fun x _ => lpCropPreCost x.1.enc.length) := by
  sep_enter ⟨I, rem⟩ with hpre hinFit hhpFit
  dsimp only [lpCropPreCost, lpCropSetupCost, lpCropOrientCost, lpCropMasksCost, lpCropMainCost]
  have hb := planarInputBounds I
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set E := I.enc.length; wr_set F := I.T.map.F; wr_set nG := I.S.graph.n; wr_set mG := I.S.graph.m
  have hF_le : F ≤ E := hb.hF; have hn_le : nG ≤ E := hb.hn; have hm_le : mG ≤ E := hb.hm
  have hE10 : 10 ≤ E := hb.hE_pos
  have hw2 : 2 < 2 ^ w := by dsimp [lpCropPreSpace] at hhpFit; wr_omega
  have hhp4 : hp_1 + 4 < 2 ^ w := by dsimp [lpCropPreSpace] at hhpFit; wr_omega
  -- Split `hp_1` into 4-word header and arena for Call 1 (`lpCropSetup`)
  wr_set rem1 := lpCropPreSpace E - 4 - lpCropSetupSpace E + rem
  sep_apply (show Assn.free hp_1 (lpCropPreSpace E + rem) =
      Assn.list hp_1 [0, 0, 0, 0] * Assn.free (hp_1 + 4) (lpCropSetupSpace E + rem1) by
    have h4 : Assn.list hp_1 [0, 0, 0, 0] = Assn.free hp_1 4 := rfl
    rw [h4, show lpCropPreSpace E + rem = 4 + (lpCropSetupSpace E + rem1) by
      dsimp [rem1, lpCropPreSpace, lpCropSetupSpace]; wr_omega]
    exact Assn.free_add' hp_1 4 _)
  -- Call 1: `lpCropSetup`
  wr_set pSD := hp_1 + 4
  sep_step
  have hpSD_fit : pSD + lpCropSetupSpace E + rem1 < 2 ^ w := by
    dsimp [pSD, rem1, lpCropPreSpace, lpCropSetupSpace] at hhpFit ⊢; wr_omega
  sep_step from (⟨I, rem1⟩ : Lemma107PlanarInput × ℕ)
  have h1_blk : lpCropSetupTabs I pt hg hr0 * Q ≤ Assn.block pSD (cur - pSD) := by assumption
  have hpSD_eq : pt.pSD = pSD := by assumption
  have hcur1_lo : pSD ≤ cur := by assumption
  have hcur1_hi : cur ≤ pSD + lpCropSetupSpace E := by assumption
  have hptS_fits : pt.Fits I hg hr0 w := by assumption
  -- Pure facts about `cr` and cycle `g`
  wr_set Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩) with hFg_def
  wr_set lG := Fg.length
  have hlG_le : lG ≤ E := le_trans rf.hrawG_len hb.hF
  have h2l : 2 * lG < 2 ^ w := by dsimp [lpCropPreSpace] at hhpFit; wr_omega
  obtain ⟨hcr_Ω, hcr_MoutF, hcr_kV, hcr_kE, hcr_SgE, hcr_SgS, hcr_Xsub, hcr_Ysub, hcr_mCI0⟩ :=
    lpCP_cr_facts I hpre rf hg
  -- Call 2: `lpCropOrient`
  wr_set pOD := cur
  sep_step
  wr_set rem2 := hp_1 + lpCropPreSpace E - cur - lpCropOrientSpace E + rem
  have hfree2_eq : pSD + lpCropSetupSpace E - cur + rem1 = lpCropOrientSpace E + rem2 := by
    dsimp [pSD, rem1, rem2, lpCropPreSpace, lpCropSetupSpace, lpCropOrientSpace] at hcur1_lo hcur1_hi ⊢
    wr_omega
  rw [hfree2_eq]
  have hpOD_fit : pOD + lpCropOrientSpace E + rem2 < 2 ^ w := by
    dsimp [pOD, pSD, rem2, lpCropPreSpace, lpCropSetupSpace, lpCropOrientSpace] at hhpFit hcur1_lo hcur1_hi ⊢
    wr_omega
  sep_step from (⟨⟨I, hg, hr0, pt⟩, rem2⟩ : LpCropPeelSideInput × ℕ)
  have h2_blk : lpCropOrientTabs I pt_1 hg hr0 * Q_1 ≤ Assn.block pOD (cur_1 - pOD) := by assumption
  have hpOD_eq : pt_1.pOD = pOD := by assumption
  have hcur2_lo : pOD ≤ cur_1 := by assumption
  have hcur2_hi : cur_1 ≤ pOD + lpCropOrientSpace E := by assumption
  have hptO_fits : pt_1.Fits I hg hr0 w := by assumption
  -- Split remaining free space for Calls 3 & 4
  wr_set pMD := cur_1
  sep_step
  wr_set sz3 := lpCropMasksSpace I
  have hsz3_le : sz3 ≤ 3 * E + 3 := by dsimp [sz3, lpCropMasksSpace]; wr_omega
  wr_set pVM := pMD + 3; wr_set pEM := pMD + 3 + nG; wr_set pMC := pMD + 3 + nG + mG
  wr_set pCD0 := pMD + sz3
  wr_set sz4 := lpCropMainSpace ⟨I, hg, hr0, pt, pt_1, pVM, pEM, pMC⟩
  have hsz4_le : sz4 ≤ 22 * E + 8 := by
    dsimp [sz4, lpCropMainSpace, lpCropCallMainSpace]
    change 9 * F + 5 * lG + 3 * nG + 4 * mG + 8 + (planarCropDet I).M_out.F ≤ 22 * E + 8; wr_omega
  wr_set curEnd := pCD0 + 27 + sz4
  have hcurEnd_le : curEnd ≤ hp_1 + lpCropPreSpace E := by
    dsimp [curEnd, pCD0, pMD, pOD, pSD, lpCropPreSpace, lpCropSetupSpace, lpCropOrientSpace] at hcur1_lo hcur1_hi hcur2_lo hcur2_hi ⊢
    wr_omega
  have hrem_tot : pOD + lpCropOrientSpace E - cur_1 + rem2 =
      sz3 + 27 + sz4 + (hp_1 + lpCropPreSpace E - curEnd + rem) := by
    dsimp [rem2, curEnd, pCD0, pMD, pOD, pSD, lpCropPreSpace, lpCropSetupSpace, lpCropOrientSpace] at hcur1_lo hcur1_hi hcur2_lo hcur2_hi hcurEnd_le ⊢
    wr_omega
  sep_apply (show Assn.free pMD (pOD + lpCropOrientSpace E - cur_1 + rem2) =
      Assn.free pMD sz3 * Assn.free pCD0 27 * Assn.free (pCD0 + 27) sz4 *
      Assn.free curEnd (hp_1 + lpCropPreSpace E - curEnd + rem) by
    rw [hrem_tot]; symm; repeat rw [lpCS_fstep (by wr_omega)])
  have ⟨hsdF, ht0F, ht1F, ht2F, hlbF, hlnF, _, _, hvfF, hvoF, hefF, heoF, hshF, _, _⟩ := hptS_fits
  have ⟨hodF, honCgF, hsdGF, honCr0F, hsdR0F, homR0F, hgamF, homGF, _, _, _, _, _⟩ := hptO_fits
  have hpMD_fit : pMD + sz3 < 2 ^ w := by dsimp [curEnd, pCD0] at hcurEnd_le; wr_omega
  -- Call 3: `lpCropMasks`
  sep_apply (lpCP_setup_mask_split I pt hg hr0)
  sep_apply (lpCP_orient_mask_split I pt_1 hg hr0)
  sep_step from (⟨I, hg, hr0, pt, pt_1⟩ : LpCropMasksInput)
  have h3_blk :
      Assn.list pMD [pVM, pEM, pMC] * Assn.list pVM (planarCropDet I).vMask_g *
      Assn.list pEM (planarCropDet I).eMask_g * Assn.list pMC (planarCropDet I).mCI0Old ≤
      Assn.block pMD sz3 := by assumption
  have hc3_eq : cur_2 = pCD0 := by wr_omega
  subst hc3_eq
  sep_apply (lpCP_setup_mask_split I pt hg hr0).symm
  sep_apply (lpCP_orient_mask_split I pt_1 hg hr0).symm
  -- Call 4: `lpCropMain`
  sep_step; sep_step
  have hpMD3_fit : pMD + 3 < 2 ^ w := by dsimp [sz3, lpCropMasksSpace] at hpMD_fit; wr_omega
  have hpVM_fit : pVM + nG < 2 ^ w := by dsimp [pVM, sz3, lpCropMasksSpace] at hpMD_fit ⊢; wr_omega
  have hpEM_fit : pEM + mG < 2 ^ w := by dsimp [pEM, sz3, lpCropMasksSpace] at hpMD_fit ⊢; wr_omega
  have hpMC_fit : pMC + nG < 2 ^ w := by dsimp [pMC, sz3, lpCropMasksSpace] at hpMD_fit ⊢; wr_omega
  have hpCD27_fit : pCD0 + 27 < 2 ^ w := by dsimp [curEnd] at hcurEnd_le; wr_omega
  have hpCur4_fit : pCD0 + 27 + sz4 < 2 ^ w := by dsimp [curEnd] at hcurEnd_le; wr_omega
  sep_apply (lpCP_setup_main_split I pt hg hr0)
  sep_apply (lpCP_orient_main_split I pt_1 hg hr0)
  sep_step from (⟨I, hg, hr0, pt, pt_1, pVM, pEM, pMC⟩ : LpCropCallMainInput)
  have hsideL : side.length = F := by assumption
  have hsideIff : ∀ z : Fin F, side.getD z.1 0 = 1 ↔
      I.T.map.toMap.SameFaceSide (lcFlagsFin I.T.map (planarCropDet I).Γ_gFlags) I.T.outerFlag z := by
    assumption
  have hvInvL : vInv.length = nG := by assumption
  have heInvL : eInv.length = mG := by assumption
  have hvInvOk : ∀ v < nG, (planarCropDet I).vMask_g.getD v 0 ≠ 0 →
      vInv.getD v 0 = (planarCropDet I).keptV.idxOf v := by assumption
  have heInvOk : ∀ e < mG, (planarCropDet I).eMask_g.getD e 0 ≠ 0 →
      eInv.getD e 0 = (planarCropDet I).keptE.idxOf e := by assumption
  wr_set c4 := pCD0 + 27
  wr_set pTank := c4 + F; wr_set pCycA := c4 + 3 * F; wr_set pKeptF := c4 + 3 * F + lG
  wr_set pOTN := c4 + 4 * F + lG; wr_set pNT0 := c4 + 5 * F + lG; wr_set pNT1 := c4 + 6 * F + lG
  wr_set pNT2 := c4 + 7 * F + lG; wr_set pKeptV := c4 + 9 * F + lG; wr_set pVInv := c4 + 9 * F + lG + nG
  wr_set pKeptE := c4 + 9 * F + lG + 2 * nG; wr_set pEInv := c4 + 9 * F + lG + 2 * nG + mG
  wr_set pGOut := c4 + 9 * F + lG + 2 * nG + 2 * mG
  wr_set pSites := c4 + 9 * F + lG + 2 * nG + 4 * mG + 2
  wr_set pXg := c4 + 9 * F + 3 * lG + 2 * nG + 4 * mG + 2
  wr_set pYg := c4 + 9 * F + 4 * lG + 2 * nG + 4 * mG + 2
  wr_set pLens := c4 + 9 * F + 5 * lG + 2 * nG + 4 * mG + 2
  wr_set pMCI0 := c4 + 9 * F + 5 * lG + 2 * nG + 4 * mG + 4
  wr_set pMeta := c4 + 9 * F + 5 * lG + 3 * nG + 4 * mG + 4
  wr_set pOutLb := c4 + lpCropCallMainSpace ⟨I, hg, hr0, pt, pt_1, pVM, pEM, pMC⟩
  have h4_blk :
      Assn.list pNT0 (mapT0Table (planarCropDet I).M_out.toMap) *
      Assn.list pNT1 (mapT1Table (planarCropDet I).M_out.toMap) *
      Assn.list pNT2 (mapT2Table (planarCropDet I).M_out.toMap) *
      Assn.list pOutLb (nodeMapLabEnc (planarCropDet I).M_out) *
      Assn.list pTank side * Assn.list pOTN (oldToNewTable I.T.map.toMap (planarCropDet I).sideOut_g) *
      Assn.list pGOut (planarCropDet I).S_g.graph.encode *
      Assn.list pSites (planarCropDet I).S_g.sites *
      Assn.list pKeptV (planarCropDet I).keptV * Assn.list pKeptE (planarCropDet I).keptE *
      Assn.list pVInv vInv * Assn.list pEInv eInv *
      Assn.list pXg (planarCropDet I).X_sub * Assn.list pYg (planarCropDet I).Y_sub *
      Assn.list pMCI0 (planarCropDet I).mCI0 * Q_2 ≤ Assn.block c4 sz4 := by assumption
  have hc4_eq : cur_2 = curEnd := by wr_omega
  subst hc4_eq
  sep_apply (lpCP_setup_main_split I pt hg hr0).symm
  sep_apply (lpCP_orient_main_split I pt_1 hg hr0).symm
  -- Fold Call 4's 11 kept tables into `lpCSt_cKeep`
  sep_apply (lpCP_cKeep_eq (planarCropDet I) pNT0 pNT1 pNT2 pOutLb pGOut pSites pKeptV pKeptE pXg pYg pMCI0)
  -- Store `[pSD, pOD, pMD, pCD0]` at `hp_1 .. hp_1 + 3`
  sep_step; sep_step; sep_step; sep_step
  dsimp only [List.set_cons_zero, List.set_cons_succ]
  -- Assemble `pp : LpCropPrePtrs`, `pp.Fits`, and `lpCropPreTabs * Qall ≤ Assn.block`
  let pp : LpCropPrePtrs := {
    ptS := pt, ptO := pt_1, pMD := pMD, pVM := pVM, pEM := pEM, pMC := pMC, pCD := pCD0,
    c4 := c4, pTank := pTank, pCycA := pCycA, pKeptF := pKeptF, pOTN := pOTN,
    pNT0 := pNT0, pNT1 := pNT1, pNT2 := pNT2, pKeptV := pKeptV, pVInv := pVInv,
    pKeptE := pKeptE, pEInv := pEInv, pGOut := pGOut, pSites := pSites,
    pXg := pXg, pYg := pYg, pLens := pLens, pMCI0 := pMCI0, pMeta := pMeta, pOutLb := pOutLb }
  have hc4_bd : c4 + (9 * F + 5 * lG + 3 * nG + 4 * mG + 8 + (planarCropDet I).M_out.F) < 2 ^ w :=
    hpCur4_fit
  have hfits := lpCP_fits_helper hc4_bd hcr_MoutF hcr_kV hcr_kE (hcr_SgS.trans hcr_Ω)
    (hcr_Ω ▸ hcr_Xsub) (hcr_Ω ▸ hcr_Ysub) hcr_mCI0
  have hpp_fits : pp.Fits I hg hr0 w := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := hfits
    dsimp only [LpCropPrePtrs.Fits, pp]
    rw [hcr_SgE]
    exact ⟨hptS_fits, hptO_fits, hpMD3_fit, hpVM_fit, hpEM_fit, hpCD27_fit,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩
  wr_set Qall : Assn := Q * Q_1 * Q_2
  have hQall_blk : lpCropPreTabs I hg hr0 hp_1 pp side vInv eInv * Qall ≤
      Assn.block hp_1 (curEnd - hp_1) := by
    dsimp only [lpCropPreTabs, pp, Qall]
    rw [lpCP_blk_rearr]
    have hb0 : Assn.list hp_1 [pt.pSD, pt_1.pOD, pMD, pCD0] ≤ Assn.block hp_1 4 :=
      Assn.list_le_block rfl
    have hb4a : Assn.list pCD0 (pp.d27 (planarCropDet I)) ≤ Assn.block pCD0 27 :=
      Assn.list_le_block rfl
    have hb4b : lpCSt_cKeep (planarCropDet I) pNT0 pNT1 pNT2 pOutLb pGOut pSites pKeptV pKeptE pXg pYg pMCI0 *
        (Assn.list pTank side * Assn.list pOTN (oldToNewTable I.T.map.toMap (planarCropDet I).sideOut_g) *
          Assn.list pVInv vInv * Assn.list pEInv eInv * Q_2) ≤ Assn.block c4 sz4 := by
      rw [← lpCP_cKeep_eq, lpCP_main_rearr]; exact h4_blk
    have hb4 := lpCS_bstep' hb4a hb4b rfl
    have hs1 := lpCS_bstep' hb0 h1_blk (by wr_omega)
    have hs2 := lpCS_bstep' hs1 h2_blk (by wr_omega)
    have hs3 := lpCS_bstep' hs2 h3_blk (by wr_omega)
    have hs4 := lpCS_bstep' hs3 hb4 (by wr_omega)
    have hlen : 4 + (cur - pSD) + (cur_1 - pOD) + sz3 + (27 + sz4) = curEnd - hp_1 := by
      dsimp [curEnd, pCD0, pMD, pOD, pSD]; wr_omega
    rwa [hlen] at hs4
  refine SE.ret (v := curEnd) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropPreSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of inPtr (Assn.le_iSup_of hp_1 (Assn.le_iSup_of hg (Assn.le_iSup_of hr0
      (Assn.le_iSup_of pp (Assn.le_iSup_of side (Assn.le_iSup_of vInv (Assn.le_iSup_of eInv
        (Assn.le_iSup_of Qall le_rfl))))))))) le_rfl)
  dsimp only [lpCropPreTabs, pp, LpCropPrePtrs.d27, Qall] at hQall_blk ⊢
  rw [hpSD_eq, hpOD_eq] at hQall_blk ⊢
  sep_entail
  all_goals
    try dsimp only [lpCropSetupCost, lpCropOrientCost, lpCropMasksCost, lpCropMainCost]
    try wr_omega

end MinorDecomp
