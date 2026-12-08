/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCropPre
public import MinorDecomp.Nest.BandAlgoPlanarRunCrop3E
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Combined Restriction Stage (`BandAlgoPlanarRunCrop`)

Combines `lpCropPre` (Calls 1–4), `lpCropTxAndR0`, `lpCropOuterCells`, and `lpCropPackDesc` into
`lpCropStage`, writing the 49-word `lpRunCropDesc` at `hp`, assembling `lpRunCropTabs I pt`, and
collapsing all intermediate scratch into `lpRunCropTabs I pt * Q ≤ Assn.block hp (ret - hp)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pure Helpers and Frame Splits -/

private lemma lpCSt_graph_enc_len (G : Graph) : G.encode.length = 2 + 2 * G.edges.length := by
  have hflat : ∀ es : List (ℕ × ℕ), (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
    intro es; induction es with
    | nil => simp
    | cons _ _ ih => simp [ih]; wr_omega
  simp [Graph.encode, encPairs, hflat]; wr_omega

private lemma lpCSt_outer_bounds (cells : List Cell) (shrunk : List ℕ) (M : Map) (side : List ℕ) :
    let O := cropOuterCellsDet cells shrunk M side
    O.length ≤ cells.length ∧
    (O.map Cell.ports).flatten.length ≤ (cells.map Cell.ports).flatten.length ∧
    (O.map Cell.verts).flatten.length ≤ (cells.map Cell.verts).flatten.length ∧
    (O.map Cell.edges).flatten.length ≤ (cells.map Cell.edges).flatten.length := by
  refine ⟨lcOuterPref_length_le cells shrunk M side cells.length, ?_, ?_, ?_⟩
  · simpa [lcOuterPref_full, List.take_of_length_le] using lcOuterPref_flat_le cells shrunk M side
      Cell.ports (fun _ _ h => (lcOuterCell_lists h).1) cells.length le_rfl
  · simpa [lcOuterPref_full, List.take_of_length_le] using lcOuterPref_flat_le cells shrunk M side
      Cell.verts (fun _ _ h => (lcOuterCell_lists h).2.1) cells.length le_rfl
  · simpa [lcOuterPref_full, List.take_of_length_le] using lcOuterPref_flat_le cells shrunk M side
      Cell.edges (fun _ _ h => (lcOuterCell_lists h).2.2) cells.length le_rfl

private lemma lpCSt_parts_len_le (I : Lemma107PlanarInput) :
    (Transaction.mk I.L).encode.length ≤ I.enc.length ∧
    (Transaction.mk I.Gd).encode.length ≤ I.enc.length := by
  have hL : I.parts.length = 7 := by unfold Lemma107PlanarInput.parts; rfl
  have h1 : I.parts.getD 1 [] = (Transaction.mk I.L).encode := by
    unfold Lemma107PlanarInput.parts; simp [List.getD_eq_getElem?_getD]
  have h2 : I.parts.getD 2 [] = (Transaction.mk I.Gd).encode := by
    unfold Lemma107PlanarInput.parts; simp [List.getD_eq_getElem?_getD]
  have hE : I.enc.length = (encParts I.parts).length := rfl
  have hp1 := partStart_add_le I.parts (i := 1) (by wr_omega)
  have hp2 := partStart_add_le I.parts (i := 2) (by wr_omega)
  rw [h1] at hp1; rw [h2] at hp2; wr_omega

private lemma lpCSt_cr_facts (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (rf : PlanarCropRunFacts I) (hg : I.c + Wall.lemma106L I.p + 1 < I.s) :
    let cr := planarCropDet I
    let E := I.enc.length
    let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    cr.g = I.c + I.p + 20 ∧
    cr.Ω_g.length = Fg.length ∧
    cr.S_g.graph.n = cr.keptV.length ∧
    cr.S_g.graph.m = cr.keptE.length ∧
    cr.S_g.graph.encode.length = 2 + 2 * cr.keptE.length ∧
    cr.P_crop.encode.length ≤ E ∧
    cr.Gd_crop.encode.length ≤ E ∧
    cr.outerCells.length ≤ I.R.cells.length ∧
    (cr.outerCells.map Cell.ports).flatten.length ≤ E ∧
    (cr.outerCells.map Cell.verts).flatten.length ≤ E ∧
    (cr.outerCells.map Cell.edges).flatten.length ≤ E := by
  have hb := planarInputBounds I
  have hPL := lpCSt_parts_len_le I
  have hgEq : (planarCropDet I).g = I.c + I.p + 20 := by
    change I.c + Wall.lemma106L I.p + 1 = I.c + I.p + 20
    simp [Wall.lemma106L]; wr_omega
  have hΩL : (planarCropDet I).Ω_g.length =
      (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
        (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)).length := by
    have h1 := (lpCO_rawG_eq I hpre hg).2.2.2.2
    rw [h1]; simp only [alignCycleBySideDet, lcOrientDir, List.length_map]
    split_ifs <;> simp [Map.reverseCycle]
  have hSg : (planarCropDet I).S_g = compactSocietyDet I.S.graph
      (planarCropDet I).vMask_g (planarCropDet I).eMask_g (planarCropDet I).Ω_g := by
    delta planarCropDet; dsimp (config := { zeta := false }) only
  have hSgn : (planarCropDet I).S_g.graph.n = (planarCropDet I).keptV.length := by
    rw [hSg]; dsimp only [compactSocietyDet, compactGraphDet]
    have hEq : (planarCropDet I).keptV = ascCompactList I.S.graph.n (planarCropDet I).vMask_g := by
      delta planarCropDet; dsimp (config := { zeta := false }) only
    rw [hEq]
  have hSge : (planarCropDet I).S_g.graph.edges.length = (planarCropDet I).keptE.length := by
    rw [hSg]; dsimp only [compactSocietyDet, compactGraphDet]
    have hEq : (planarCropDet I).keptE = ascCompactList I.S.graph.m (planarCropDet I).eMask_g := by
      delta planarCropDet; dsimp (config := { zeta := false }) only
    rw [hEq, List.length_map]
  have hSgEnc : (planarCropDet I).S_g.graph.encode.length = 2 + 2 * (planarCropDet I).keptE.length := by
    rw [lpCSt_graph_enc_len, hSge]
  have hOeq : (planarCropDet I).outerCells = cropOuterCellsDet I.R.cells
      (List.ofFn fun i : Fin I.R.cells.length => (I.T.shrunkFace I.arcChoice i).1)
      I.T.map.toMap (planarCropDet I).sideOut_g := by
    delta planarCropDet; dsimp (config := { zeta := false }) only
  have hOb := lpCSt_outer_bounds I.R.cells
    (List.ofFn fun i : Fin I.R.cells.length => (I.T.shrunkFace I.arcChoice i).1)
    I.T.map.toMap (planarCropDet I).sideOut_g
  rw [← hOeq] at hOb
  exact ⟨hgEq, hΩL, hSgn, hSge, hSgEnc, le_trans rf.hP_crop_enc_le hPL.1,
    le_trans rf.hGd_crop_enc_le hPL.2, hOb.1, le_trans hOb.2.1 hb.hports_flat,
    le_trans hOb.2.2.1 hb.hverts_flat, le_trans hOb.2.2.2 hb.hedges_flat⟩

private lemma lpCSt_d27_slots (cr : PlanarCropDet) (pp : LpCropPrePtrs) :
    (pp.d27 cr).length = 27 ∧
    (pp.d27 cr).getD 3 0 = pp.pTank ∧
    (pp.d27 cr).getD 4 0 = pp.pOTN ∧
    (pp.d27 cr).getD 9 0 = pp.pVInv ∧
    (pp.d27 cr).getD 10 0 = pp.pEInv :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma lpCSt_desc_eq (I : Lemma107PlanarInput)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s)
    (pp : LpCropPrePtrs) (pPc pGdc pR0 qF qN qPF qPO qVF qVO qEF qEO hp : ℕ)
    (hcr_g : (planarCropDet I).g = I.c + I.p + 20)
    (hcr_Ω : (planarCropDet I).Ω_g.length =
      (I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
        (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)).length)
    (hcr_Sgn : (planarCropDet I).S_g.graph.n = (planarCropDet I).keptV.length)
    (hcr_Sgm : (planarCropDet I).S_g.graph.m = (planarCropDet I).keptE.length)
    (hcr_SgE : (planarCropDet I).S_g.graph.encode.length = 2 + 2 * (planarCropDet I).keptE.length) :
    let cr := planarCropDet I
    let O := cr.outerCells
    let ops := O.map Cell.ports
    let ovs := O.map Cell.verts
    let oes := O.map Cell.edges
    let dTD := [pPc, pGdc, pR0, cr.P_crop.encode.length, cr.Gd_crop.encode.length,
      (I.C ⟨I.c + 1, hr0⟩).verts.length]
    let dXD := [qF, qN, qPF, qPO, qVF, qVO, qEF, qEO, O.length,
      ops.flatten.length, ovs.flatten.length, oes.flatten.length]
    let pt : LpRunCropPtrs := {
      pDesc := hp, pOmG := pp.ptO.pOmG, pVMask := pp.pVM, pEMask := pp.pEM,
      pOutT0 := pp.pNT0, pOutT1 := pp.pNT1, pOutT2 := pp.pNT2, pOutLb := pp.pOutLb,
      pOutFace := qF, pOutNp := qN, pOutPF := qPF, pOutPO := qPO,
      pOutVF := qVF, pOutVO := qVO, pOutEF := qEF, pOutEO := qEO,
      pSgG := pp.pGOut, pSgSites := pp.pSites, pR0Verts := pR0,
      pKeptV := pp.pKeptV, pKeptE := pp.pKeptE,
      pBRay := pp.ptO.pBRay, pBX0 := pp.ptO.pBX0, pBY0 := pp.ptO.pBY0,
      pXsub := pp.pXg, pYsub := pp.pYg, pPcrop := pPc, pGdcrop := pGdc, pMCI0 := pp.pMCI0 }
    lpCropPackDescList ⟨I.p, I.c, lpCropSetupDesc I pp.ptS hg hr0, lpCropOrientDesc I pp.ptO,
      [pp.pVM, pp.pEM, pp.pMC], pp.d27 cr, dTD, dXD⟩ = lpRunCropDesc I pt := by
  dsimp only [lpCropPackDescList, lpRunCropDesc, lpCropSetupDesc, lpCropOrientDesc, LpCropPrePtrs.d27]
  rw [hcr_g, hcr_Ω, hcr_Sgn, hcr_Sgm, hcr_SgE, dite_eq_left hr0]
  wr_set cr := planarCropDet I; clear_value cr; rfl

private noncomputable def lpCSt_xKeep (cr : PlanarCropDet)
    (qFace qNp qPF qPO qVF qVO qEF qEO : ℕ) : Assn :=
  let O := cr.outerCells
  let ops := O.map Cell.ports
  let ovs := O.map Cell.verts
  let oes := O.map Cell.edges
  Assn.list qFace (O.map Cell.face) *
  Assn.list qNp (O.map fun c => c.ports.length) *
  Assn.list qPF ops.flatten *
  Assn.list qPO (csrListOffs ops) *
  Assn.list qVF ovs.flatten *
  Assn.list qVO (csrListOffs ovs) *
  Assn.list qEF oes.flatten *
  Assn.list qEO (csrListOffs oes)

private lemma lpCSt_xKeep_eq (cr : PlanarCropDet) (qFace qNp qPF qPO qVF qVO qEF qEO : ℕ) :
    let O := cr.outerCells
    let ops := O.map Cell.ports; let ovs := O.map Cell.verts; let oes := O.map Cell.edges
    Assn.list qFace (O.map Cell.face) * Assn.list qNp (O.map fun c => c.ports.length) *
    Assn.list qPF ops.flatten * Assn.list qPO (csrListOffs ops) *
    Assn.list qVF ovs.flatten * Assn.list qVO (csrListOffs ovs) *
    Assn.list qEF oes.flatten * Assn.list qEO (csrListOffs oes) =
    lpCSt_xKeep cr qFace qNp qPF qPO qVF qVO qEF qEO := rfl

private noncomputable def lpCSt_orientTxRest (I : Lemma107PlanarInput) (ptO : LpCropOrientPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) : Assn :=
  let cr := planarCropDet I
  let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
  let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
  let sideInR0 := lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag
  let Ωr0 := (I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag).map fun z => I.T.map.labN z.1 - 1
  Assn.list ptO.pOnCg (cycleMarkArray I.T.map.toMap Fg) *
  Assn.list ptO.pSideG cr.sideIn_g *
  Assn.list ptO.pOnCr0 (cycleMarkArray I.T.map.toMap Fr0) *
  Assn.list ptO.pSideR0 sideInR0 *
  Assn.list ptO.pOmR0 Ωr0 *
  Assn.list ptO.pGamG cr.Γ_gFlags *
  Assn.list ptO.pOmG cr.Ω_g *
  Assn.list ptO.pBRay cr.bRay

private lemma lpCSt_orient_tx_split (I : Lemma107PlanarInput) (ptO : LpCropOrientPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) :
    let cr := planarCropDet I
    let bGdA := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0
    let bGdB := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0
    lpCropOrientTabs I ptO hg hr0 =
      Assn.list ptO.pOD (lpCropOrientDesc I ptO) *
      Assn.list ptO.pBX0 cr.bX0 * Assn.list ptO.pBY0 cr.bY0 *
      Assn.list ptO.pBGdA bGdA * Assn.list ptO.pBGdB bGdB *
      lpCSt_orientTxRest I ptO hg hr0 := by
  dsimp only [lpCropOrientTabs, lpCSt_orientTxRest]
  wr_set cr := planarCropDet I; clear_value cr; ac_rfl

private noncomputable def lpCSt_setupOuterRest (I : Lemma107PlanarInput) (ptS : LpCropSetupPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) : Assn :=
  let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
  let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
  Assn.list ptS.pT0 (mapT0Table I.T.map.toMap) *
  Assn.list ptS.pT1 (mapT1Table I.T.map.toMap) *
  Assn.list ptS.pT2 (mapT2Table I.T.map.toMap) *
  Assn.list ptS.pLab (nodeMapLabTable I.T.map) *
  Assn.list ptS.pLbN (tab I.T.map.F I.T.map.labN) *
  Assn.list ptS.pRawG (Fg.map Fin.val) *
  Assn.list ptS.pRawR0 (Fr0.map Fin.val)

private lemma lpCSt_setup_outer_split (I : Lemma107PlanarInput) (ptS : LpCropSetupPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) :
    let E := I.enc.length
    let pss := I.R.cells.map Cell.ports
    let vss := I.R.cells.map Cell.verts
    let ess := I.R.cells.map Cell.edges
    lpCropSetupTabs I ptS hg hr0 =
      Assn.list ptS.pSD (lpCropSetupDesc I ptS hg hr0) *
      Assn.list ptS.pPF (pss.flatten ++ List.replicate (E - pss.flatten.length) 0) *
      Assn.list ptS.pPO (csrListOffs pss) *
      Assn.list ptS.pVF (vss.flatten ++ List.replicate (E - vss.flatten.length) 0) *
      Assn.list ptS.pVO (csrListOffs vss) *
      Assn.list ptS.pEF (ess.flatten ++ List.replicate (E - ess.flatten.length) 0) *
      Assn.list ptS.pEO (csrListOffs ess) *
      Assn.list ptS.pShrunk (List.ofFn fun i : Fin I.R.cells.length =>
        (I.T.shrunkFace I.arcChoice i).1) *
      lpCSt_setupOuterRest I ptS hg hr0 := by
  dsimp only [lpCropSetupTabs, lpCSt_setupOuterRest]; ac_rfl

private noncomputable def lpCSt_orientDrop (I : Lemma107PlanarInput) (ptO : LpCropOrientPtrs)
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
  Assn.list ptO.pGamG cr.Γ_gFlags *
  Assn.list ptO.pBGdA bGdA *
  Assn.list ptO.pBGdB bGdB

private lemma lpCSt_orient_tx_to_final (I : Lemma107PlanarInput) (ptO : LpCropOrientPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) :
    let cr := planarCropDet I
    let bGdA := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).1 0
    let bGdB := (List.range I.Gd.length).map fun j => cr.bRay.getD (I.gpairs.getD j (0, 0)).2 0
    Assn.list ptO.pBX0 cr.bX0 * Assn.list ptO.pBY0 cr.bY0 *
      Assn.list ptO.pBGdA bGdA * Assn.list ptO.pBGdB bGdB *
      lpCSt_orientTxRest I ptO hg hr0 =
    Assn.list ptO.pOmG cr.Ω_g * Assn.list ptO.pBRay cr.bRay *
      Assn.list ptO.pBX0 cr.bX0 * Assn.list ptO.pBY0 cr.bY0 *
      lpCSt_orientDrop I ptO hg hr0 := by
  dsimp only [lpCSt_orientTxRest, lpCSt_orientDrop]
  wr_set cr := planarCropDet I; clear_value cr; ac_rfl

private lemma lpCSt_orient_final_split (I : Lemma107PlanarInput) (ptO : LpCropOrientPtrs)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s) :
    let cr := planarCropDet I
    lpCropOrientTabs I ptO hg hr0 =
      Assn.list ptO.pOD (lpCropOrientDesc I ptO) *
      (Assn.list ptO.pOmG cr.Ω_g * Assn.list ptO.pBRay cr.bRay *
        Assn.list ptO.pBX0 cr.bX0 * Assn.list ptO.pBY0 cr.bY0) *
      lpCSt_orientDrop I ptO hg hr0 := by
  dsimp only [lpCropOrientTabs, lpCSt_orientDrop]
  wr_set cr := planarCropDet I; clear_value cr; ac_rfl

private lemma lpCSt_preTabs_eq (I : Lemma107PlanarInput)
    (hg : I.c + Wall.lemma106L I.p + 1 < I.s) (hr0 : I.c + 1 < I.s)
    (pMeta : ℕ) (pp : LpCropPrePtrs) (side vInv eInv : List ℕ) :
    let cr := planarCropDet I
    lpCropPreTabs I hg hr0 pMeta pp side vInv eInv =
      Assn.list pMeta [pp.ptS.pSD, pp.ptO.pOD, pp.pMD, pp.pCD] *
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
      Assn.list pp.pEInv eInv := rfl

private lemma lpCSt_tabs_eq (I : Lemma107PlanarInput) (hr0 : I.c + 1 < I.s)
    (pp : LpCropPrePtrs) (pPc pGdc pR0 qF qN qPF qPO qVF qVO qEF qEO hp : ℕ) :
    let cr := planarCropDet I
    let r0Verts := (I.C ⟨I.c + 1, hr0⟩).verts.map fun v => cr.vInv.getD v 0
    let pt : LpRunCropPtrs := {
      pDesc := hp, pOmG := pp.ptO.pOmG, pVMask := pp.pVM, pEMask := pp.pEM,
      pOutT0 := pp.pNT0, pOutT1 := pp.pNT1, pOutT2 := pp.pNT2, pOutLb := pp.pOutLb,
      pOutFace := qF, pOutNp := qN, pOutPF := qPF, pOutPO := qPO,
      pOutVF := qVF, pOutVO := qVO, pOutEF := qEF, pOutEO := qEO,
      pSgG := pp.pGOut, pSgSites := pp.pSites, pR0Verts := pR0,
      pKeptV := pp.pKeptV, pKeptE := pp.pKeptE,
      pBRay := pp.ptO.pBRay, pBX0 := pp.ptO.pBX0, pBY0 := pp.ptO.pBY0,
      pXsub := pp.pXg, pYsub := pp.pYg, pPcrop := pPc, pGdcrop := pGdc, pMCI0 := pp.pMCI0 }
    lpRunCropTabs I pt =
      Assn.list hp (lpRunCropDesc I pt) *
      (Assn.list pp.ptO.pOmG cr.Ω_g * Assn.list pp.ptO.pBRay cr.bRay *
        Assn.list pp.ptO.pBX0 cr.bX0 * Assn.list pp.ptO.pBY0 cr.bY0) *
      (Assn.list pp.pVM cr.vMask_g * Assn.list pp.pEM cr.eMask_g) *
      lpCSt_cKeep cr pp.pNT0 pp.pNT1 pp.pNT2 pp.pOutLb pp.pGOut pp.pSites
        pp.pKeptV pp.pKeptE pp.pXg pp.pYg pp.pMCI0 *
      (Assn.list pPc cr.P_crop.encode * Assn.list pGdc cr.Gd_crop.encode * Assn.list pR0 r0Verts) *
      lpCSt_xKeep cr qF qN qPF qPO qVF qVO qEF qEO := by
  dsimp only [lpRunCropTabs, lpCSt_cKeep, lpCSt_xKeep]
  rw [dite_eq_left hr0]
  wr_set cr := planarCropDet I; clear_value cr; ac_rfl

private lemma lpCSt_rearr_blk
    (desc hdr sT oD oKeep oDrop mD vM eM mC cD cK tk otn vi ei qPre tD tK xD xK q6 : Assn) :
    (desc * oKeep * (vM * eM) * cK * tK * xK) *
      (hdr * sT * oD * oDrop * mD * mC * cD * tk * otn * vi * ei * qPre * tD * xD * q6) =
    desc *
      ((hdr * sT * (oD * oKeep * oDrop) * mD * vM * eM * mC * cD * cK * tk * otn * vi * ei) * qPre) *
      (tD * tK) * (xD * xK * q6) := by ac_rfl

private lemma lpCSt_tail_fits
    {pTD0 pXD0 nc E pL gL r0L oL opL ovL oeL W : ℕ}
    (hpTD : pTD0 + (6 + pL + gL + r0L) < W)
    (hpXD : pXD0 + (15 + 5 * nc + 3 * E) < W)
    (hoL : oL ≤ nc) (hopL : opL ≤ E) (hovL : ovL ≤ E) (hoeL : oeL ≤ E) :
    pTD0 + 6 < W ∧ pXD0 + 12 < W ∧
    pXD0 + 12 + oL < W ∧ pXD0 + 12 + nc + oL < W ∧
    pXD0 + 12 + 2 * nc + opL < W ∧ pXD0 + 12 + 2 * nc + E + oL + 1 < W ∧
    pXD0 + 13 + 3 * nc + E + ovL < W ∧ pXD0 + 13 + 3 * nc + 2 * E + oL + 1 < W ∧
    pXD0 + 14 + 4 * nc + 2 * E + oeL < W ∧ pXD0 + 14 + 4 * nc + 3 * E + oL + 1 < W ∧
    pTD0 + 6 + pL + gL + r0L < W ∧ pTD0 + 6 + pL < W ∧ pTD0 + 6 + pL + gL < W := by
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma lpCSt_desc_len (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    (lpRunCropDesc I pt).length = 49 := by
  simp [lpRunCropDesc]

/-! ## 2. Stage (a) Combined Procedure `lpCropStage` -/

@[expose] public section

/-- Heap space budget for Stage (a) (`lpCropStage`). -/
def lpCropStageSpace (E : ℕ) : ℕ := 98 * E + 200

/-- Explicit linear time bound for Stage (a) (`lpCropStage`). -/
def lpCropStageCost (E : ℕ) : ℕ := 14600 * E + 10200

/-- Stage (a) combined procedure (4 calls: `lpCropPre`, `lpCropTxAndR0`, `lpCropOuterCells`,
`lpCropPackDesc`). Writes the 49-word `lpRunCropDesc` at `hp` and returns the next free heap
pointer `≤ hp + lpCropStageSpace E`. -/
wram_def lpCropStage (preP txR0P outerP packP : ℕ) (p, c, r, inPtr, inLen, hp) {
  pMeta := hp + 49
  cur := preP(p, c, r, inPtr, inLen, pMeta)
  pSD := mem[pMeta]
  pOD := mem[pMeta + 1]
  pMD := mem[pMeta + 2]
  pCD := mem[pMeta + 3]
  pTD := cur
  cur := txR0P(r, c, inPtr, pOD, pCD, pTD)
  pXD := cur
  cur := outerP(inLen, pSD, pCD, pXD)
  t := packP(p, c, pSD, pOD, pMD, pCD, pTD, pXD, hp)
  return cur
}

/-- Word-RAM specification of Stage (a) (`lpCropStage`) with trailing free slack `rem`. -/
def lpCropStageSpec (w : ℕ) : Spec (Lemma107PlanarInput × ℕ) where
  pre := fun ⟨I, rem⟩ args =>
    let E := I.enc.length
    ⨆ (inPtr : ℕ) (hp : ℕ),
      ⌜args = [I.p, I.c, I.r, inPtr, E, hp] ∧ I.Pre lemma107PlanarD ∧
        inPtr + E < 2 ^ w ∧ hp + lpCropStageSpace E + rem < 2 ^ w⌝ *
      Assn.list inPtr I.enc * Assn.free hp (lpCropStageSpace E + rem)
  post := fun ⟨I, rem⟩ args ret =>
    let E := I.enc.length
    ⨆ (inPtr : ℕ) (hp : ℕ) (pt : LpRunCropPtrs) (Q : Assn),
      ⌜args = [I.p, I.c, I.r, inPtr, E, hp] ∧ pt.pDesc = hp ∧
        hp ≤ ret ∧ ret ≤ hp + lpCropStageSpace E ∧ pt.Fits I w ∧
        lpRunCropTabs I pt * Q ≤ Assn.block hp (ret - hp)⌝ *
      Assn.list inPtr I.enc * lpRunCropTabs I pt * Q *
      Assn.free ret (hp + lpCropStageSpace E - ret + rem)

end

attribute [local irreducible] planarCropDet lpCropSetupTabs lpCropOrientTabs
  lpCropSetupDesc lpCropOrientDesc lpCSt_cKeep lpCSt_xKeep lpCropPreTabs
  LpCropPrePtrs.d27 lpRunCropTabs lpRunCropDesc
  lpCSt_orientTxRest lpCSt_setupOuterRest lpCSt_orientDrop
  Lemma107PlanarInput.Pre LpCropPrePtrs.Fits LpCropSetupPtrs.Fits LpCropOrientPtrs.Fits

set_option maxHeartbeats 1200000 in
public theorem lpCropStage_meets {w : ℕ} {prog : Program} {fn preP txR0P outerP packP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropStage preP txR0P outerP packP))
    (hPre : Meets w prog preP ((lpCropPreSpec w).withCost fun x _ => lpCropPreCost x.1.enc.length))
    (hTxR0 : Meets w prog txR0P ((lpCropTxAndR0Spec w).withCost fun x _ =>
      lpCropTxAndR0Cost x.I.enc.length))
    (hOuter : Meets w prog outerP ((lpCropOuterCellsSpec w).withCost fun x _ =>
      lpCropOuterCellsCost x.I.enc.length))
    (hPack : Meets w prog packP ((lpCropPackDescSpec w).withCost fun _ _ => lpCropPackDescCost)) :
    Meets w prog fn ((lpCropStageSpec w).withCost fun x _ => lpCropStageCost x.1.enc.length) := by
  sep_enter ⟨I, rem⟩ with hpre hinFit hhpFit
  dsimp only [lpCropStageCost, lpCropPreCost, lpCropTxAndR0Cost, lpCropOuterCellsCost,
    lpCropPackDescCost]
  have hb := planarInputBounds I
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set E := I.enc.length; wr_set F := I.T.map.F; wr_set nG := I.S.graph.n
  wr_set mG := I.S.graph.m; wr_set nc := I.R.cells.length
  have hnc_le : nc ≤ E := hb.hnc; have hs_le : I.s ≤ E := hb.hs; have hE10 : 10 ≤ E := hb.hE_pos
  have hw2 : 2 < 2 ^ w := by dsimp [lpCropStageSpace] at hhpFit; wr_omega
  have hhp49 : hp_1 + 49 < 2 ^ w := by dsimp [lpCropStageSpace] at hhpFit; wr_omega
  have hhp53 : hp_1 + 49 + 4 < 2 ^ w := by dsimp [lpCropStageSpace] at hhpFit; wr_omega
  -- Split `hp_1` into 49-word descriptor slot and arena for Call 1 (`lpCropPre`)
  wr_set pMeta := hp_1 + 49
  wr_set rem1 := lpCropStageSpace E - 49 - lpCropPreSpace E + rem
  sep_apply (show Assn.free hp_1 (lpCropStageSpace E + rem) =
      Assn.free hp_1 49 * Assn.free pMeta (lpCropPreSpace E + rem1) by
    rw [show lpCropStageSpace E + rem = 49 + (lpCropPreSpace E + rem1) by
      dsimp [rem1, lpCropStageSpace, lpCropPreSpace]; wr_omega]
    exact Assn.free_add' hp_1 49 _)
  -- Call 1: `lpCropPre`
  sep_step
  have hpMeta_fit : pMeta + lpCropPreSpace E + rem1 < 2 ^ w := by
    dsimp [pMeta, rem1, lpCropStageSpace, lpCropPreSpace] at hhpFit ⊢; wr_omega
  sep_step from (⟨I, rem1⟩ : Lemma107PlanarInput × ℕ)
  have hcur1_lo : pMeta + 4 ≤ cur := by assumption
  have hcur1_hi : cur ≤ pMeta + lpCropPreSpace E := by assumption
  have hpp_fits : pp.Fits I hg hr0 w := by assumption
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
  have h1_blk : lpCropPreTabs I hg hr0 pMeta pp side vInv eInv * Q ≤
      Assn.block pMeta (cur - pMeta) := by assumption
  -- Extract pure facts and open `lpCropPreTabs`
  wr_set lenR0 := (I.C ⟨I.c + 1, hr0⟩).verts.length
  have hlenR0_le : lenR0 ≤ E := hb.hring_v ⟨I.c + 1, hr0⟩
  have hg_fit : I.c + I.p + 20 < 2 ^ w := by
    have hL106 : Wall.lemma106L I.p = I.p + 19 := rfl
    dsimp [lpCropStageSpace] at hhpFit; wr_omega
  obtain ⟨hcr_g, hcr_Ω, hcr_Sgn, hcr_Sgm, hcr_SgE, hcr_Pc, hcr_Gdc,
    hcr_OL, hcr_ops, hcr_ovs, hcr_oes⟩ := lpCSt_cr_facts I hpre rf hg
  obtain ⟨hd27L, hd27_3, hd27_4, hd27_9, hd27_10⟩ := lpCSt_d27_slots (planarCropDet I) pp
  obtain ⟨hptS_fits, hptO_fits, hpMD3, hpVMF, hpEMF, hpCD27, hpTkF, hpOTF, hpVIF, hpEIF,
    hpNT0F, hpNT1F, hpNT2F, hpOLbF, hpGOF, hpSiF, hpKVF, hpKEF, hpXgF, hpYgF, hpMCI0F⟩ := by
    unfold LpCropPrePtrs.Fits at hpp_fits; exact hpp_fits
  obtain ⟨hsdF, _, _, _, _, _, hpfF, hpoF, hvfF, hvoF, hefF, heoF, hshF, _, _⟩ := by
    unfold LpCropSetupPtrs.Fits at hptS_fits; exact hptS_fits
  obtain ⟨hodF, _, _, _, _, _, _, homGF, hbrF, hbxF, hbyF, hgaF, hgbF⟩ := by
    unfold LpCropOrientPtrs.Fits at hptO_fits; exact hptO_fits
  sep_apply (lpCSt_preTabs_eq I hg hr0 pMeta pp side vInv eInv)
  -- Load `[pSD, pOD, pMD, pCD]` from `pMeta`
  sep_step; simp only [List.getElem_cons_zero] at hpSD; subst hpSD
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpOD; subst hpOD
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpMD; subst hpMD
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpCD; subst hpCD
  -- Split remaining free space for Call 2 (`lpCropTxAndR0`) and Call 3 (`lpCropOuterCells`)
  wr_set pTD0 := cur
  wr_set sz5 := lpCropTxAndR0Space I hr0
  have hsz5_le : sz5 ≤ 3 * E + 6 := by
    dsimp [sz5, lpCropTxAndR0Space]
    change 6 + (planarCropDet I).P_crop.encode.length + (planarCropDet I).Gd_crop.encode.length + lenR0 ≤ 3 * E + 6
    wr_omega
  wr_set pXD0 := pTD0 + sz5
  wr_set sz6 := lpCropOuterCellsSpace E nc
  have hsz6_le : sz6 ≤ 8 * E + 15 := by dsimp [sz6, lpCropOuterCellsSpace]; wr_omega
  wr_set curEnd := pXD0 + sz6
  have hcurEnd_le : curEnd ≤ hp_1 + lpCropStageSpace E := by
    dsimp [curEnd, pXD0, pTD0, pMeta, lpCropStageSpace, lpCropPreSpace] at hcur1_lo hcur1_hi ⊢
    wr_omega
  have hrem_tot : pMeta + lpCropPreSpace E - pTD0 + rem1 =
      sz5 + sz6 + (hp_1 + lpCropStageSpace E - curEnd + rem) := by
    dsimp [rem1, curEnd, pXD0, pTD0, pMeta, lpCropStageSpace, lpCropPreSpace] at hcur1_lo hcur1_hi hcurEnd_le ⊢
    wr_omega
  sep_apply (show Assn.free pTD0 (pMeta + lpCropPreSpace E - pTD0 + rem1) =
      Assn.free pTD0 sz5 * Assn.free pXD0 sz6 *
      Assn.free curEnd (hp_1 + lpCropStageSpace E - curEnd + rem) by
    rw [hrem_tot, Assn.free_add' pTD0 (sz5 + sz6) _, Assn.free_add' pTD0 sz5 sz6, ← Nat.add_assoc])
  have hpTD_fit : pTD0 + sz5 < 2 ^ w := by dsimp [curEnd, pXD0] at hcurEnd_le; wr_omega
  have hpXD_fit : pXD0 + sz6 < 2 ^ w := by dsimp [curEnd] at hcurEnd_le; wr_omega
  have hpTD_bd : pTD0 + (6 + (planarCropDet I).P_crop.encode.length +
      (planarCropDet I).Gd_crop.encode.length + lenR0) < 2 ^ w := hpTD_fit
  have hpXD_bd : pXD0 + (15 + 5 * nc + 3 * E) < 2 ^ w := hpXD_fit
  have htail := lpCSt_tail_fits hpTD_bd hpXD_bd hcr_OL hcr_ops hcr_ovs hcr_oes
  obtain ⟨hpTD6, hpXD12, hqF, hqN, hqPF, hqPO, hqVF, hqVO, hqEF, hqEO, hpR0F, hpPcF, hpGdcF⟩ :=
    htail
  -- Call 2: `lpCropTxAndR0`
  sep_step
  sep_apply (lpCSt_orient_tx_split I pp.ptO hg hr0)
  sep_step from (⟨I, hg, hr0, pp.ptO, pp.d27 (planarCropDet I), pp.pVInv, pp.pEInv, vInv, eInv⟩ :
    LpCropTxAndR0Input)
  wr_set pPc := pTD0 + 6
  wr_set pGdc := pPc + (planarCropDet I).P_crop.encode.length
  wr_set pR0 := pGdc + (planarCropDet I).Gd_crop.encode.length
  wr_set dTD : List ℕ := [pPc, pGdc, pR0, (planarCropDet I).P_crop.encode.length,
    (planarCropDet I).Gd_crop.encode.length, lenR0]
  wr_set r0Verts := (I.C ⟨I.c + 1, hr0⟩).verts.map fun v => (planarCropDet I).vInv.getD v 0
  have h5_blk :
      Assn.list pTD0 dTD * Assn.list pPc (planarCropDet I).P_crop.encode *
      Assn.list pGdc (planarCropDet I).Gd_crop.encode * Assn.list pR0 r0Verts ≤
      Assn.block pTD0 sz5 := by assumption
  have hc5_eq : cur_1 = pXD0 := by wr_omega
  subst hc5_eq
  -- Call 3: `lpCropOuterCells` (leave `lpCropOrientTabs` split so `pOD` stays exposed for Call 4)
  sep_step
  sep_apply (lpCSt_setup_outer_split I pp.ptS hg hr0)
  sep_step from (⟨I, hg, hr0, pp.ptS, pp.d27 (planarCropDet I), pp.pTank, pp.pOTN, side⟩ :
    LpCropOuterCellsInput)
  wr_set qFace := pXD0 + 12; wr_set qNp := pXD0 + 12 + nc; wr_set qPF := pXD0 + 12 + 2 * nc
  wr_set qPO := pXD0 + 12 + 2 * nc + E; wr_set qVF := pXD0 + 13 + 3 * nc + E
  wr_set qVO := pXD0 + 13 + 3 * nc + 2 * E; wr_set qEF := pXD0 + 14 + 4 * nc + 2 * E
  wr_set qEO := pXD0 + 14 + 4 * nc + 3 * E
  wr_set O := (planarCropDet I).outerCells
  wr_set ops := O.map Cell.ports; wr_set ovs := O.map Cell.verts; wr_set oes := O.map Cell.edges
  wr_set dXD : List ℕ := [qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO, O.length,
    ops.flatten.length, ovs.flatten.length, oes.flatten.length]
  have h6_blk :
      Assn.list pXD0 dXD * Assn.list qFace (O.map Cell.face) *
      Assn.list qNp (O.map fun c => c.ports.length) *
      Assn.list qPF ops.flatten * Assn.list qPO (csrListOffs ops) *
      Assn.list qVF ovs.flatten * Assn.list qVO (csrListOffs ovs) *
      Assn.list qEF oes.flatten * Assn.list qEO (csrListOffs oes) * Q_1 ≤
      Assn.block pXD0 sz6 := by assumption
  have hc6_eq : cur_1 = curEnd := by wr_omega
  subst hc6_eq
  -- Call 4: `lpCropPackDesc` (`pSD` and `pOD` are already exposed atoms!)
  have hdSD_L : (lpCropSetupDesc I pp.ptS hg hr0).length = 24 := by
    unfold lpCropSetupDesc; rfl
  have hdOD_L : (lpCropOrientDesc I pp.ptO).length = 17 := by
    unfold lpCropOrientDesc; rfl
  have hdMD_L : ([pp.pVM, pp.pEM, pp.pMC] : List ℕ).length = 3 := rfl
  have hdTD_L : dTD.length = 6 := rfl
  have hdXD_L : dXD.length = 12 := rfl
  sep_step from (⟨I.p, I.c, lpCropSetupDesc I pp.ptS hg hr0, lpCropOrientDesc I pp.ptO,
    [pp.pVM, pp.pEM, pp.pMC], pp.d27 (planarCropDet I), dTD, dXD⟩ : LpCropPackDescInput)
  sep_apply (lpCSt_orient_tx_to_final I pp.ptO hg hr0)
  -- Assemble `ptOut : LpRunCropPtrs`, `ptOut.Fits I w`, and `lpRunCropTabs I ptOut * Qall ≤ Assn.block`
  let ptOut : LpRunCropPtrs := {
    pDesc := hp_1, pOmG := pp.ptO.pOmG, pVMask := pp.pVM, pEMask := pp.pEM,
    pOutT0 := pp.pNT0, pOutT1 := pp.pNT1, pOutT2 := pp.pNT2, pOutLb := pp.pOutLb,
    pOutFace := qFace, pOutNp := qNp, pOutPF := qPF, pOutPO := qPO,
    pOutVF := qVF, pOutVO := qVO, pOutEF := qEF, pOutEO := qEO,
    pSgG := pp.pGOut, pSgSites := pp.pSites, pR0Verts := pR0,
    pKeptV := pp.pKeptV, pKeptE := pp.pKeptE,
    pBRay := pp.ptO.pBRay, pBX0 := pp.ptO.pBX0, pBY0 := pp.ptO.pBY0,
    pXsub := pp.pXg, pYsub := pp.pYg, pPcrop := pPc, pGdcrop := pGdc, pMCI0 := pp.pMCI0 }
  have hdesc_eq : lpCropPackDescList ⟨I.p, I.c, lpCropSetupDesc I pp.ptS hg hr0,
      lpCropOrientDesc I pp.ptO, [pp.pVM, pp.pEM, pp.pMC], pp.d27 (planarCropDet I), dTD, dXD⟩ =
      lpRunCropDesc I ptOut :=
    lpCSt_desc_eq I hg hr0 pp pPc pGdc pR0 qFace qNp qPF qPO qVF qVO qEF qEO hp_1
      hcr_g hcr_Ω hcr_Sgn hcr_Sgm hcr_SgE
  have hpt_fits : ptOut.Fits I w := by
    dsimp only [LpRunCropPtrs.Fits, ptOut]
    rw [dite_eq_left hr0, hcr_Ω]
    exact ⟨hhp49, homGF, hpVMF, hpEMF, hpNT0F, hpNT1F, hpNT2F, hpOLbF,
      hqF, hqN, hqPF, hqPO, hqVF, hqVO, hqEF, hqEO,
      hpGOF, hpSiF, hpR0F, hpKVF, hpKEF, hbrF, hbxF, hbyF, hpXgF, hpYgF, hpPcF, hpGdcF, hpMCI0F⟩
  have htabs_eq := lpCSt_tabs_eq I hr0 pp pPc pGdc pR0 qFace qNp qPF qPO qVF qVO qEF qEO hp_1
  wr_set Qall : Assn :=
    Assn.list pMeta [pp.ptS.pSD, pp.ptO.pOD, pp.pMD, pp.pCD] *
    lpCropSetupTabs I pp.ptS hg hr0 *
    Assn.list pp.ptO.pOD (lpCropOrientDesc I pp.ptO) *
    lpCSt_orientDrop I pp.ptO hg hr0 *
    Assn.list pp.pMD [pp.pVM, pp.pEM, pp.pMC] *
    Assn.list pp.pMC (planarCropDet I).mCI0Old *
    Assn.list pp.pCD (pp.d27 (planarCropDet I)) *
    Assn.list pp.pTank side *
    Assn.list pp.pOTN (oldToNewTable I.T.map.toMap (planarCropDet I).sideOut_g) *
    Assn.list pp.pVInv vInv * Assn.list pp.pEInv eInv * Q *
    Assn.list pTD0 dTD * Assn.list pXD0 dXD * Q_1
  have hQall_blk : lpRunCropTabs I ptOut * Qall ≤ Assn.block hp_1 (curEnd - hp_1) := by
    rw [htabs_eq]
    dsimp only [Qall]
    rw [lpCSt_rearr_blk]
    have hb0 : Assn.list hp_1 (lpRunCropDesc I ptOut) ≤ Assn.block hp_1 49 :=
      Assn.list_le_block (lpCSt_desc_len I ptOut)
    have hb1 :
        (Assn.list pMeta [pp.ptS.pSD, pp.ptO.pOD, pp.pMD, pp.pCD] *
         lpCropSetupTabs I pp.ptS hg hr0 *
         (Assn.list pp.ptO.pOD (lpCropOrientDesc I pp.ptO) *
          (Assn.list pp.ptO.pOmG (planarCropDet I).Ω_g * Assn.list pp.ptO.pBRay (planarCropDet I).bRay *
            Assn.list pp.ptO.pBX0 (planarCropDet I).bX0 * Assn.list pp.ptO.pBY0 (planarCropDet I).bY0) *
          lpCSt_orientDrop I pp.ptO hg hr0) *
         Assn.list pp.pMD [pp.pVM, pp.pEM, pp.pMC] *
         Assn.list pp.pVM (planarCropDet I).vMask_g *
         Assn.list pp.pEM (planarCropDet I).eMask_g *
         Assn.list pp.pMC (planarCropDet I).mCI0Old *
         Assn.list pp.pCD (pp.d27 (planarCropDet I)) *
         lpCSt_cKeep (planarCropDet I) pp.pNT0 pp.pNT1 pp.pNT2 pp.pOutLb pp.pGOut pp.pSites
           pp.pKeptV pp.pKeptE pp.pXg pp.pYg pp.pMCI0 *
         Assn.list pp.pTank side *
         Assn.list pp.pOTN (oldToNewTable I.T.map.toMap (planarCropDet I).sideOut_g) *
         Assn.list pp.pVInv vInv * Assn.list pp.pEInv eInv) * Q ≤
        Assn.block pMeta (cur - pMeta) := by
      rw [← lpCSt_orient_final_split I pp.ptO hg hr0, ← lpCSt_preTabs_eq]; exact h1_blk
    have hb5 : Assn.list pTD0 dTD *
        (Assn.list pPc (planarCropDet I).P_crop.encode *
         Assn.list pGdc (planarCropDet I).Gd_crop.encode * Assn.list pR0 r0Verts) ≤
        Assn.block pTD0 sz5 := by
      simpa [mul_assoc] using h5_blk
    have hb6 : Assn.list pXD0 dXD *
        lpCSt_xKeep (planarCropDet I) qFace qNp qPF qPO qVF qVO qEF qEO * Q_1 ≤
        Assn.block pXD0 sz6 := by
      rw [← lpCSt_xKeep_eq]; simpa [mul_assoc] using h6_blk
    have hs1 := lpCS_bstep' hb0 hb1 (by wr_omega)
    have hs2 := lpCS_bstep' hs1 hb5 (by wr_omega)
    have hs3 := lpCS_bstep' hs2 hb6 (by dsimp [pXD0, pTD0]; wr_omega)
    have hlen : 49 + (cur - pMeta) + sz5 + sz6 = curEnd - hp_1 := by
      dsimp [curEnd, pXD0, pTD0, pMeta]; wr_omega
    rwa [hlen] at hs3
  rw [hdesc_eq]
  refine SE.ret (v := curEnd) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropStageSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of inPtr (Assn.le_iSup_of hp_1 (Assn.le_iSup_of ptOut
      (Assn.le_iSup_of Qall le_rfl)))) le_rfl)
  rw [htabs_eq, ← lpCSt_xKeep_eq] at hQall_blk ⊢
  dsimp only [Qall] at hQall_blk ⊢
  rw [lpCSt_setup_outer_split I pp.ptS hg hr0] at hQall_blk ⊢
  sep_entail
  all_goals
    try dsimp only [lpCropPreCost, lpCropTxAndR0Cost, lpCropOuterCellsCost, lpCropPackDescCost]
    try wr_omega

end MinorDecomp
