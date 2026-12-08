/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarDet
public import MinorDecomp.Nest.BandAlgoLetterHandleCertAnnulus
public import MinorDecomp.Nest.BandAlgoLetterHandleCertRing
public import MinorDecomp.Nest.BandAlgoLetterHandleCertCrop
public import MinorDecomp.Nest.Lemma107PlanarData
import all MinorDecomp.Nest.InnerCrop
import all MinorDecomp.Nest.InnerCropRing
import all MinorDecomp.Nest.Claim10A
import all MinorDecomp.Nest.Lemma107PlanarData
import MinorDecomp.Nest.Orientation
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Certification for Planar Lemma 10.7 (`BandAlgoPlanarCertCrop`)

1. `PlanarCropCert`: certifies that every field of `planarCropDet I` matches a nest cycle
   restriction `rc : RingCropData`, last contacts `bRay`, planar boundaries `planarCropBankX/Y`,
   restricted linkage `P_crop`, restricted guards `Gd_crop`, and inner-cycle mask `mCI0`.
2. `planarCropDet_cert`: constructs `PlanarCropCert I` from `I.Pre lemma107PlanarD`, using
   `preparePlanarStepInputs` + `planarCrop_prepare` (`pre.hidx_xy.1`) for the orientation test,
   `buildOuterAnnulus_det`, and `compactSocietyDet_eq_toSocietyEmbed`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

/-! ## 1. Small private helpers and Stage 1 field expansion -/

private lemma planar_path_first_mem {P : Path} (h : P.verts ≠ []) : P.first ∈ P.verts := by
  have hpos : 0 < P.verts.length := List.length_pos_iff.mpr h
  unfold Path.first
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
  exact List.getElem_mem hpos

private lemma fullTrace_lab_some {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (r : Fin s) :
    let F := T.fullTrace hR (hN.grounded r) (hN.avoids_center r)
    ∀ z ∈ F, ∃ v, T.map.lab z = some v := by
  intro F z hz
  obtain ⟨Ω, hΩ_labs, _⟩ := T.posTrace_fullTrace_verts_cyclicSublist hR (hN.grounded r) (hN.avoids_center r)
  have hΓ_cyc : T.map.IsCycle (T.posTrace F) := (onDiskSide_or_onOuterSide_posTrace T hR hN r).1
  obtain ⟨c, hc, hse⟩ := (T.posTrace_onCycle_iff F z).mpr ⟨z, hz, T.map.toMap.sameEdge_refl z⟩
  have hmem_lab : ∀ d ∈ T.posTrace F, ∃ v, T.map.lab d = some v := fun d hd => by
    have hm := List.mem_map_of_mem (f := T.map.lab) hd; rw [hΩ_labs] at hm
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hm; exact ⟨v, hv.symm⟩
  obtain ⟨v, hv⟩ := hmem_lab c hc
  rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with rfl | rfl | rfl | rfl
  · exact ⟨v, hv⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨w, hw⟩ := hmem_lab _ (List.getElem_mem (Nat.mod_lt (k + 1) hΓ_cyc.1))
    exact ⟨w, (T.valid.lab_eq_of_sameVertex (hΓ_cyc.2.2.2 ⟨k, hk⟩)).trans hw⟩
  · exact ⟨v, ((T.valid.2.1 c).2).trans hv⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨w, hw⟩ := hmem_lab _ (List.getElem_mem (Nat.mod_lt (k + 1) hΓ_cyc.1))
    exact ⟨w, by
      rw [T.valid.1.t0_t2, (T.valid.2.1 _).2]
      exact (T.valid.lab_eq_of_sameVertex (hΓ_cyc.2.2.2 ⟨k, hk⟩)).trans hw⟩

private lemma planarCropDet_fields (I : Lemma107PlanarInput)
    (F_g F_r0 : List (Fin I.T.map.F)) (sideIn sideOut omMask Ω_g : List ℕ)
    (bRay bX0 bY0 : List ℕ) (x0 xLast yFirst yLast : ℕ)
    (Γ_dir : List (Fin I.T.map.F))
    (hraw : lcFlagsFin I.T.map (traceCycleDet (lpRing I (I.c + Wall.lemma106L I.p + 1))
        (lcIsNodeFn I.T.map I.S.graph.n) (lcEdgeCellFn I.R.cells I.S.graph.m)
        (fun k a b => if hk : k < I.R.cells.length then
          if hc : k = I.R.center then 0 else ((I.T.cellData ⟨k, hk⟩ hc).chord a b).1
          else 0)) = F_g)
    (hrawR0 : lcFlagsFin I.T.map (traceCycleDet (lpRing I (I.c + 1))
        (lcIsNodeFn I.T.map I.S.graph.n) (lcEdgeCellFn I.R.cells I.S.graph.m)
        (fun k a b => if hk : k < I.R.cells.length then
          if hc : k = I.R.center then 0 else ((I.T.cellData ⟨k, hk⟩ hc).chord a b).1
          else 0)) = F_r0)
    (hsideIn : lcSideMaskDet I.T.map.toMap F_g I.T.centerFlag = sideIn)
    (hsideOut : lcSideMaskDet I.T.map.toMap F_g I.T.outerFlag = sideOut)
    (hom : markListMask I.S.graph.n (F_g.map fun z => I.T.map.labN z.1 - 1) = omMask)
    (hbRay : ((List.range I.K).map fun k => lastIdxInMask omMask (lpRay I k).verts) = bRay)
    (hbX0 : ((List.range I.r).map fun j => bRay.getD (lpBlk I j) 0) = bX0)
    (hbY0 : ((List.range I.r).map fun j => bRay.getD (lpBlk I (2 * I.r - 1 - j)) 0) = bY0)
    (hx0 : (lpRay I (lpBlk I 0)).verts.getD (bRay.getD (lpBlk I 0) 0) 0 = x0)
    (hxLast : (lpRay I (lpBlk I (I.r - 1))).verts.getD (bRay.getD (lpBlk I (I.r - 1)) 0) 0 = xLast)
    (hyFirst : (lpRay I (lpBlk I I.r)).verts.getD (bRay.getD (lpBlk I I.r) 0) 0 = yFirst)
    (hyLast : (lpRay I (lpBlk I (2 * I.r - 1))).verts.getD (bRay.getD (lpBlk I (2 * I.r - 1)) 0) 0 = yLast)
    (hdir : (if ((F_g.map fun z => I.T.map.labN z.1 - 1).rotate
          ((F_g.map fun z => I.T.map.labN z.1 - 1).idxOf x0)).idxOf xLast <
        ((F_g.map fun z => I.T.map.labN z.1 - 1).rotate
          ((F_g.map fun z => I.T.map.labN z.1 - 1).idxOf x0)).idxOf yFirst then F_g
        else I.T.map.toMap.reverseCycle F_g) = Γ_dir)
    (hΩ : (alignCycleBySideDet I.T.map.toMap Γ_dir sideIn).map
        (fun z => I.T.map.labN z.1 - 1) = Ω_g) :
    let G := I.S.graph
    let M := I.T.map
    let shrunkFlags := List.ofFn fun i : Fin I.R.cells.length => (I.T.shrunkFace I.arcChoice i).1
    let labCodes := List.ofFn fun z : Fin M.F => labCode (M.lab z)
    let Γ_g_fin := alignCycleBySideDet M.toMap Γ_dir sideIn
    let vMask_g := innerSideVertMask G.n I.R.cells shrunkFlags labCodes Ω_g sideIn
    let eMask_g := innerSideEdgeMask G.m I.R.cells shrunkFlags sideIn
    let sideInR0 := lcSideMaskDet M.toMap F_r0 I.T.centerFlag
    let Ω_r0 := (alignCycleBySideDet M.toMap F_r0 sideInR0).map fun z => M.labN z.1 - 1
    let mCI0Old := closedInnerVertMask G.n
      (innerSideVertMask G.n I.R.cells shrunkFlags labCodes Ω_r0 sideInR0) (lpRing I (I.c + 1)).verts
    let keptOut := keptFlagsBySide M.toMap sideOut
    let keptV := ascCompactList G.n vMask_g
    let keptE := ascCompactList G.m eMask_g
    let vInv := ascInvTable G.n keptV
    let eInv := ascInvTable G.m keptE
    let banks := cropBanksDet Ω_g x0 xLast yFirst yLast
    let P_crop : Transaction := ⟨(List.range I.r).map fun j =>
      cropLinkagePathDet (bX0.getD j 0) (bY0.getD j 0) vInv eInv (I.L.getD j ⟨[], []⟩)⟩
    let Gd_crop : Transaction := ⟨(List.range I.Gd.length).map fun j =>
      let pr := I.gpairs.getD j (0, 0)
      cropLinkagePathDet (bRay.getD pr.1 0) (bRay.getD pr.2 0) vInv eInv (I.Gd.getD j ⟨[], []⟩)⟩
    planarCropDet I = {
      g := I.c + Wall.lemma106L I.p + 1
      Γ_gFlags := Γ_g_fin.map Fin.val
      Ω_g := Ω_g, omMask := omMask
      sideIn_g := sideIn, sideOut_g := sideOut
      vMask_g := vMask_g, eMask_g := eMask_g, mCI0Old := mCI0Old
      M_out := cropOuterMapDet M Γ_g_fin sideOut
      outer_out := keptOut.idxOf I.T.outerFlag
      hole_out := keptOut.idxOf (M.t2 ((alignCycleBySide M.toMap Γ_g_fin sideOut).getD 0 I.T.outerFlag))
      outerCells := cropOuterCellsDet I.R.cells shrunkFlags M.toMap sideOut
      M_in := cropInnerMapDet M Γ_g_fin sideIn
      S_g := compactSocietyDet G vMask_g eMask_g Ω_g
      keptV := keptV, keptE := keptE, vInv := vInv, eInv := eInv
      innerCells := cropInnerCellsDet I.R.cells I.R.center shrunkFlags M.toMap sideIn vInv eInv
      bRay := bRay, bX0 := bX0, bY0 := bY0
      x0 := x0, xLast := xLast, yFirst := yFirst, yLast := yLast
      X_g := banks.1, Y_g := banks.2
      X_sub := banks.1.map fun v => vInv.getD v 0
      Y_sub := banks.2.map fun v => vInv.getD v 0
      P_crop := P_crop, Gd_crop := Gd_crop, mCI0 := pullVertMask keptV mCI0Old } := by
  subst hΩ hdir hyLast hyFirst hxLast hx0 hbY0 hbX0 hbRay hom hsideOut hsideIn hrawR0 hraw
  rfl

public section

/-! ## 2. Stage 1 certificate structure (`PlanarCropCert`) -/

/-- The restricted planar linkage transaction in `rc.S_g` from last contacts `bRay`. -/
@[expose] def planarCropTx {I : Lemma107PlanarInput} {g : Fin I.s}
    (rc : RingCropData I.T I.hR I.arcChoice I.hN g) (bRay : Fin I.K → ℕ) : Transaction :=
  ⟨List.ofFn fun i : Fin I.r =>
    pullPath rc.vInv rc.eInv ((letterPath I.L I.r 0 i.1).subpath
      (bRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩))
      ((letterPath I.L I.r 0 i.1).verts.length - 1 -
        bRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)))⟩

/-- The restricted X-boundary in `rc.S_g` from last contacts `bRay`. -/
@[expose] def planarCropBankXSub {I : Lemma107PlanarInput} {g : Fin I.s}
    (hn : 10 ≤ I.n) (hr : lemma107PlanarD I.p * I.n ≤ I.r)
    (rc : RingCropData I.T I.hR I.arcChoice I.hN g) (bRay : Fin I.K → ℕ) : List ℕ :=
  (planarCropBankX (lemma107Planar_r_pos hn hr) I.P I.blk rc.Ω_g bRay).map rc.vInv

/-- The restricted Y-boundary in `rc.S_g` from last contacts `bRay`. -/
@[expose] def planarCropBankYSub {I : Lemma107PlanarInput} {g : Fin I.s}
    (hn : 10 ≤ I.n) (hr : lemma107PlanarD I.p * I.n ≤ I.r)
    (rc : RingCropData I.T I.hR I.arcChoice I.hN g) (bRay : Fin I.K → ℕ) : List ℕ :=
  (planarCropBankY (lemma107Planar_r_pos hn hr) I.P I.blk rc.Ω_g bRay).map rc.vInv

/-- Certificate that `planarCropDet I` produces a valid nest cycle restriction `rc`, exact last
contacts `bRay`, planar boundaries, restricted linkage `P_crop`, restricted guards `Gd_crop`, and
inner-cycle mask `mCI0`. -/
structure PlanarCropCert (I : Lemma107PlanarInput) where
  hn : 10 ≤ I.n
  hs : 0 < I.s
  hc_room : I.c + lemma107PlanarD I.p * I.n < I.s
  hr : lemma107PlanarD I.p * I.n ≤ I.r
  rc : RingCropData I.T I.hR I.arcChoice I.hN
    ⟨I.c + Wall.lemma106L I.p + 1, bandStep_g_lt hn hc_room⟩
  hM_out_node : ∀ v ∈ (I.T.outerSubgraph I.arcChoice rc.Γ_g).verts,
    rc.M_out.IsNode v ↔ I.R.map.IsNode v
  hrings : RingCropOuterRings I.T I.hR I.arcChoice I.hN
    ⟨I.c + Wall.lemma106L I.p + 1, bandStep_g_lt hn hc_room⟩ rc
  bRay : Fin I.K → ℕ
  hbRay : ∀ a : Fin I.K, IsLastContact (I.P a) rc.Ω_g (bRay a)
  hg_eq : (planarCropDet I).g = I.c + Wall.lemma106L I.p + 1
  hΩ_eq : (planarCropDet I).Ω_g = rc.Ω_g
  homMask_eq : (planarCropDet I).omMask = markListMask I.S.graph.n rc.Ω_g
  hbRay_getD : ∀ a : Fin I.K, (planarCropDet I).bRay.getD a.1 0 = bRay a
  hbX0_getD : ∀ j : Fin I.r, (planarCropDet I).bX0.getD j.1 0 =
    bRay (I.blk ⟨j.1, by simp [BandKind.blocks]; wr_omega⟩)
  hbY0_getD : ∀ j : Fin I.r, (planarCropDet I).bY0.getD j.1 0 =
    bRay (I.blk ⟨2 * I.r - 1 - j.1, by simp [BandKind.blocks]; wr_omega⟩)
  hM_out_eq : (planarCropDet I).M_out = rc.M_out
  houter_out_eq : (planarCropDet I).outer_out = rc.outer_out.1
  hhole_out_eq : (planarCropDet I).hole_out = rc.hole_out.1
  houterCells_eq : (planarCropDet I).outerCells = rc.outerCells
  hS_g_eq : (planarCropDet I).S_g = rc.S_g
  hkeptV_getD : ∀ u < rc.S_g.graph.n, (planarCropDet I).keptV.getD u 0 = rc.emb.vEmb u
  hkeptE_getD : ∀ i < rc.S_g.graph.m, (planarCropDet I).keptE.getD i 0 = rc.emb.eEmb i
  hvInv_getD : ∀ v < I.S.graph.n, (planarCropDet I).vInv.getD v 0 = rc.vInv v
  heInv_getD : ∀ e < I.S.graph.m, (planarCropDet I).eInv.getD e 0 = rc.eInv e
  hvMask_len : (planarCropDet I).vMask_g.length = I.S.graph.n
  hvMask_iff : ∀ v < I.S.graph.n, (planarCropDet I).vMask_g.getD v 0 ≠ 0 ↔
    v ∈ (I.T.innerSubgraph I.arcChoice rc.Γ_g).verts
  heMask_len : (planarCropDet I).eMask_g.length = I.S.graph.m
  heMask_iff : ∀ e < I.S.graph.m, (planarCropDet I).eMask_g.getD e 0 ≠ 0 ↔
    e ∈ (I.T.innerSubgraph I.arcChoice rc.Γ_g).edges
  hX_g_eq : (planarCropDet I).X_g =
    planarCropBankX (lemma107Planar_r_pos hn hr) I.P I.blk rc.Ω_g bRay
  hY_g_eq : (planarCropDet I).Y_g =
    planarCropBankY (lemma107Planar_r_pos hn hr) I.P I.blk rc.Ω_g bRay
  hX_sub_eq : (planarCropDet I).X_sub = planarCropBankXSub hn hr rc bRay
  hY_sub_eq : (planarCropDet I).Y_sub = planarCropBankYSub hn hr rc bRay
  hP_crop_eq : (planarCropDet I).P_crop = planarCropTx rc bRay
  hGd_crop_len : (planarCropDet I).Gd_crop.paths.length = I.Gd.length
  hGd_crop_get : ∀ (j : Fin I.Gd.length) (a b : Fin I.K),
    (I.Gd[j]).first = (I.P a).first → (I.Gd[j]).last = (I.P b).first →
    (planarCropDet I).Gd_crop.paths[j.1]'(hGd_crop_len.symm ▸ j.2) =
      pullPath rc.vInv rc.eInv ((I.Gd[j]).subpath (bRay a) ((I.Gd[j]).verts.length - 1 - bRay b))
  hN_off : rc.T_g.IsNest rc.hR_g (fun j : Fin (Wall.lemma106L I.p) =>
    rc.C_sub ⟨I.c + 1 + j.1, by have := j.2; dsimp; wr_omega⟩)
  hOT : Wall.IsOrthogonalPlanarTransaction rc.T_g rc.hR_g rc.arcChoice_g (by simp [Wall.lemma106L])
    hN_off (planarCropTx rc bRay) (planarCropBankXSub hn hr rc bRay) (planarCropBankYSub hn hr rc bRay)
  hP_last : ∀ i : Fin (planarCropTx rc bRay).paths.length,
    (planarCropTx rc bRay).paths[i].last ∈ planarCropBankYSub hn hr rc bRay
  hP_Xsub : (List.ofFn fun i : Fin (planarCropTx rc bRay).paths.length =>
    (planarCropTx rc bRay).paths[i].first).Sublist (planarCropBankXSub hn hr rc bRay)
  hmCI0_len : (planarCropDet I).mCI0.length = rc.S_g.graph.n
  hmCI0_iff : ∀ u < rc.S_g.graph.n, (planarCropDet I).mCI0.getD u 0 ≠ 0 ↔
    u ∈ (rc.T_g.innerSubgraph rc.arcChoice_g (rc.T_g.fullTrace rc.hR_g
      (hN_off.grounded ⟨0, by simp [Wall.lemma106L]⟩)
      (hN_off.avoids_center ⟨0, by simp [Wall.lemma106L]⟩))).verts ∨
    u ∈ (rc.C_sub ⟨I.c + 1, by
      have hLpos : 0 < Wall.lemma106L I.p := by simp [Wall.lemma106L]
      dsimp; wr_omega⟩).verts

private theorem lpRay_of_lt (I : Lemma107PlanarInput) {k : ℕ} (hk : k < I.K) :
    lpRay I k = I.P ⟨k, hk⟩ := dite_eq_left hk

private theorem lpBlk_of_lt (I : Lemma107PlanarInput) {j : ℕ}
    (hj : j < BandKind.planar.blocks * I.r) :
    lpBlk I j = (I.blk ⟨j, hj⟩).1 := dite_eq_left hj

set_option maxHeartbeats 2000000 in
/-- **Stage 1 certificate:** for any valid planar Lemma 10.7 input `I`, `planarCropDet I` matches
a nest cycle restriction `rc` and all restricted boundaries, linkage paths, specified additional
paths, and inner-cycle masks. -/
theorem planarCropDet_cert (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD) :
    Nonempty (PlanarCropCert I) := by
  classical
  obtain ⟨hp, hn, hS, hNoM, hCyl, hs, hc, hP, hc_room, hr, hblk, hL, hlink, hout, hgap, hin⟩ := hpre
  let G := I.S.graph; let T := I.T; let M := T.map
  let g_fin : Fin I.s := ⟨I.c + Wall.lemma106L I.p + 1, bandStep_g_lt hn hc_room⟩
  have hg_lt : I.c + Wall.lemma106L I.p + 1 < I.s := g_fin.2
  have hg_pos : 0 < g_fin.1 := by dsimp only [g_fin]; wr_omega
  have hr0_lt : I.c + 1 < I.s := lt_of_le_of_lt (by wr_omega) hg_lt
  let r0_fin : Fin I.s := ⟨I.c + 1, hr0_lt⟩
  have hr_pos : 0 < I.r := lemma107Planar_r_pos hn hr
  have hr2 : 2 ≤ I.r := by
    have hD : 1 ≤ wallBandStepD I.p := by
      unfold wallBandStepD bandStepD
      have := le_max_right I.p (Wall.lemma106L I.p + 8 * Wall.lemma106A I.p + 8); wr_omega
    have hmul : 1 * 10 ≤ wallBandStepD I.p * I.n := Nat.mul_le_mul hD hn
    have hr' : wallBandStepD I.p * I.n ≤ I.r := hr
    wr_omega
  -- Build nest cycle restriction `rc` on `buildOuterAnnulus_det` and `compactSocietyDet`.
  let F_g := T.fullTrace I.hR (I.hN.grounded g_fin) (I.hN.avoids_center g_fin)
  let Γ_g := T.posTrace F_g
  have hFg_cyc : M.IsCycle F_g :=
    T.fullTrace_isCycle I.hR (I.hN.grounded g_fin) (I.hN.avoids_center g_fin)
  have hΓg_cyc : M.IsCycle Γ_g := (onDiskSide_or_onOuterSide_posTrace T I.hR I.hN g_fin).1
  obtain ⟨Ω_g, hΩ_labs, hΩ_cyc⟩ := T.posTrace_fullTrace_verts_cyclicSublist I.hR
    (I.hN.grounded g_fin) (I.hN.avoids_center g_fin)
  have hΩ_nd : Ω_g.Nodup :=
    hΩ_cyc.nodup (T.orientedVerts_nodup I.hR (I.hN.grounded g_fin) (I.hN.avoids_center g_fin))
  have hΩ_track : ∀ v, v ∈ Ω_g ↔ v ∈ T.trackNodes Γ_g := fun v => by
    constructor
    · intro hv
      obtain ⟨c, hc', hlc⟩ := List.mem_map.mp (hΩ_labs ▸ List.mem_map_of_mem hv)
      exact ⟨c, hc', hlc⟩
    · rintro ⟨c, hc', hlc⟩
      obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp (hΩ_labs ▸ List.mem_map.mpr ⟨c, hc', hlc⟩)
      exact (Option.some.inj hu_eq) ▸ hu
  let sideIn := lcSideMaskDet M.toMap Γ_g T.centerFlag
  let sideOut := lcSideMaskDet M.toMap Γ_g T.outerFlag
  have hsideIn : ∀ z : Fin M.F, sideIn.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_g T.centerFlag z :=
    lcSideMaskDet_getD_eq_one M.toMap Γ_g T.centerFlag
  have hsideIn_disk : ∀ z : Fin M.F, sideIn.getD z.1 0 = 1 ↔ T.onDiskSide Γ_g z := fun z =>
    (hsideIn z).trans ⟨fun h => h.symm, fun h => h.symm⟩
  have hsideOut : ∀ z : Fin M.F, sideOut.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_g T.outerFlag z :=
    lcSideMaskDet_getD_eq_one M.toMap Γ_g T.outerFlag
  obtain ⟨out_det, hout_det_M, hout_det_outer, hout_det_hole, hout_det_cells⟩ :=
    buildOuterAnnulus_det T I.hR hCyl I.arcChoice I.hN g_fin Ω_g hΩ_labs
  let shrunkFlags := List.ofFn fun i : Fin I.R.cells.length => (T.shrunkFace I.arcChoice i).1
  let labCodes := List.ofFn fun z : Fin M.F => labCode (M.lab z)
  let vMask_g := innerSideVertMask G.n I.R.cells shrunkFlags labCodes Ω_g sideIn
  let eMask_g := innerSideEdgeMask G.m I.R.cells shrunkFlags sideIn
  have hvMask_iff : ∀ v < G.n, vMask_g.getD v 0 ≠ 0 ↔
      v ∈ (T.innerSubgraph I.arcChoice Γ_g).verts := fun v hv => by
    simpa [vMask_g, shrunkFlags, labCodes, G] using
      (innerSideVertMask_iff T I.arcChoice hΩ_track hsideIn_disk).2 v hv
  have heMask_iff : ∀ e < G.m, eMask_g.getD e 0 ≠ 0 ↔
      e ∈ (T.innerSubgraph I.arcChoice Γ_g).edges := fun e he => by
    simpa [eMask_g, shrunkFlags, G] using
      (innerSideEdgeMask_iff T I.arcChoice hsideIn_disk).2 e he
  have hIg_sub : (T.innerSubgraph I.arcChoice Γ_g).IsSubgraphOf G :=
    (T.inner_outer_partition I.hR hCyl I.arcChoice hΓg_cyc
      (onDiskSide_or_onOuterSide_posTrace T I.hR I.hN g_fin).2.1).1
  have hΩ_in_Ig : ∀ v ∈ Ω_g, v ∈ (T.innerSubgraph I.arcChoice Γ_g).verts := fun v hv =>
    Or.inl (Or.inl ((hΩ_track v).mp hv))
  let res_emb := (T.innerSubgraph I.arcChoice Γ_g).toSocietyEmbed G hIg_sub Ω_g hΩ_nd hΩ_in_Ig
  have hcomp := compactSocietyDet_eq_toSocietyEmbed hIg_sub hΩ_nd hΩ_in_Ig hvMask_iff heMask_iff
  let φ_in_det := peelMapDetIso T.valid T.sphere hΓg_cyc T.centerFlag sideIn hsideIn
  have hD_S_eq : compactSocietyDet G vMask_g eMask_g Ω_g = res_emb.1 := hcomp.1
  let D_in : InnerSocData T I.hR I.arcChoice I.hN g_fin Ω_g :=
    buildInnerSoc_of_parts T I.hR hCyl I.arcChoice I.hN g_fin Ω_g hΩ_labs
      res_emb.1 res_emb.2.2.2.1 res_emb.2.1 res_emb.2.2.1.1 res_emb.2.2.1.2
      res_emb.2.2.2.2.1 res_emb.2.2.2.2.2.1 res_emb.2.2.2.2.2.2.1 res_emb.2.2.2.2.2.2.2
      hΓg_cyc φ_in_det.symm
  let IT := buildInnerTraced T I.hR I.arcChoice I.hN g_fin D_in
  let rc := cropAtRing_of_parts T I.hR hCyl I.arcChoice I.hN g_fin Ω_g
    hΩ_labs hΩ_cyc hΩ_nd hΩ_track out_det D_in IT
  have hrc_fields := cropAtRing_of_parts_fields T I.hR hCyl I.arcChoice I.hN g_fin Ω_g
    hΩ_labs hΩ_cyc hΩ_nd hΩ_track out_det D_in IT
  have hrc_Ω : rc.Ω_g = Ω_g := rfl
  -- Prepare planar step inputs and `PlanarCropPreStrip` at `rc`.
  obtain ⟨inp⟩ := preparePlanarStepInputs T I.hR I.arcChoice hn hs I.hN I.P hP ⟨I.c, hc⟩ hc_room
    I.r hr2 I.blk hblk I.L I.Gd I.gpairs hL hlink hout
  obtain ⟨pre⟩ := planarCrop_prepare T hS I.hR hCyl I.arcChoice hn hs I.hN hc_room hr
    inp.P_paths inp.radX₀ inp.radY₀ inp.radG1 inp.radG2
    inp.hRadX₀_orth inp.hRadY₀_orth inp.hG1_orth inp.hG2_orth inp.hAll_disj inp.hAll_cyc
    (I.L ++ I.Gd) inp.R_crop inp.hL_path inp.hL_disj inp.hR_orth inp.hR_disj inp.hcot
    inp.hP_in_crop inp.hP_disj I.Gd inp.hguards_disj inp.hguards_miss_P inp.hguards_in_crop rc
  -- Last contacts `bRay` on `rc.Ω_g`.
  let omMask := markListMask G.n Ω_g
  let bRay : Fin I.K → ℕ := fun a => lastIdxInMask omMask (I.P a).verts
  have hbRay : ∀ a : Fin I.K, IsLastContact (I.P a) rc.Ω_g (bRay a) := fun a => by
    obtain ⟨-, hb, hbΩ, hsuf⟩ := letterRing_lastIdx T I.hR hCyl I.arcChoice hs I.hN g_fin hg_pos
      rc (hP.1 a)
    exact ⟨hb, hbΩ, hsuf⟩
  have hbX0_eq : ∀ i : Fin I.r,
      bRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩) = pre.bX0 i := fun i => by
    obtain ⟨hb, hmem, hsuf⟩ := hbRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩)
    have hrad := inp.hradX₀_eq i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := Nat.lt_of_succ_lt (pre.hbX0 i)
      exact hsuf (pre.bX0 i) (hrad ▸ hlt') hlt
        (path_verts_getElem_congr hrad hlt' (hrad ▸ hlt') ▸ pre.hbX0_Ω i)
    · exact pre.hbX0_suf i _ (hrad.symm ▸ hb) hgt
        (path_verts_getElem_congr hrad.symm hb (hrad.symm ▸ hb) ▸ hmem)
  have hbY0_eq : ∀ i : Fin I.r,
      bRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩) = pre.bY0 i := fun i => by
    obtain ⟨hb, hmem, hsuf⟩ := hbRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)
    have hrad := inp.hradY₀_eq i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := Nat.lt_of_succ_lt (pre.hbY0 i)
      exact hsuf (pre.bY0 i) (hrad ▸ hlt') hlt
        (path_verts_getElem_congr hrad hlt' (hrad ▸ hlt') ▸ pre.hbY0_Ω i)
    · exact pre.hbY0_suf i _ (hrad.symm ▸ hb) hgt
        (path_verts_getElem_congr hrad.symm hb (hrad.symm ▸ hb) ▸ hmem)
  have hbR_eq : ∀ (j : Fin inp.kR) (a : Fin I.K), inp.R_crop j = I.P a → bRay a = pre.bR j := by
    intro j a hja; obtain ⟨hb, hmem, hsuf⟩ := hbRay a
    exact pre.bR_eq_of_last j (hja.symm ▸ hb)
      (path_verts_getElem_congr hja (hja.symm ▸ hb) hb ▸ hmem)
      (fun k hk hlt => path_verts_getElem_congr hja hk (hja ▸ hk) ▸ hsuf k (hja ▸ hk) hlt)
  -- The four boundary endpoints on `Ω_g`.
  let x0 := (I.P (I.blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
    (bRay (I.blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)) 0
  let xLast := (I.P (I.blk ⟨I.r - 1, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
    (bRay (I.blk ⟨I.r - 1, by simp [BandKind.blocks]; wr_omega⟩)) 0
  let yFirst := (I.P (I.blk ⟨I.r, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
    (bRay (I.blk ⟨I.r, by simp [BandKind.blocks]; wr_omega⟩)) 0
  let yLast := (I.P (I.blk ⟨2 * I.r - 1, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
    (bRay (I.blk ⟨2 * I.r - 1, by simp [BandKind.blocks]; wr_omega⟩)) 0
  have hpt_radX : ∀ (i : Fin I.r),
      (I.P (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
        (bRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩)) 0 =
      (inp.radX₀ i).verts[pre.bX0 i]'(Nat.lt_of_succ_lt (pre.hbX0 i)) := fun i => by
    have hlt := (hbRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩)).1
    rw [List.getD_eq_getElem _ _ hlt]
    have hrad := inp.hradX₀_eq i
    have hb1 := hbX0_eq i
    have hlt' := Nat.lt_of_succ_lt (pre.hbX0 i)
    have hcongr := path_verts_getElem_congr hrad hlt' (by rw [← hrad]; exact hlt')
    simp only [hb1]; exact hcongr.symm
  have hpt_radY : ∀ (i : Fin I.r),
      (I.P (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)).verts.getD
        (bRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)) 0 =
      (inp.radY₀ i).verts[pre.bY0 i]'(Nat.lt_of_succ_lt (pre.hbY0 i)) := fun i => by
    have hlt := (hbRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)).1
    rw [List.getD_eq_getElem _ _ hlt]
    have hrad := inp.hradY₀_eq i
    have hb1 := hbY0_eq i
    have hlt' := Nat.lt_of_succ_lt (pre.hbY0 i)
    have hcongr := path_verts_getElem_congr hrad hlt' (by rw [← hrad]; exact hlt')
    simp only [hb1]; exact hcongr.symm
  have hx0_pre : x0 = pre.x0_v := (hpt_radX ⟨0, hr_pos⟩).trans pre.hx0_v.symm
  have hxLast_pre : xLast = (inp.radX₀ ⟨I.r - 1, by wr_omega⟩).verts[pre.bX0 ⟨I.r - 1, by wr_omega⟩]'(
      Nat.lt_of_succ_lt (pre.hbX0 ⟨I.r - 1, by wr_omega⟩)) := hpt_radX ⟨I.r - 1, by wr_omega⟩
  have hyFirst_pre : yFirst = (inp.radY₀ ⟨I.r - 1, by wr_omega⟩).verts[pre.bY0 ⟨I.r - 1, by wr_omega⟩]'(
      Nat.lt_of_succ_lt (pre.hbY0 ⟨I.r - 1, by wr_omega⟩)) := by
    have hidx : (⟨I.r, by simp [BandKind.blocks]; wr_omega⟩ : Fin (BandKind.planar.blocks * I.r)) =
        ⟨2 * I.r - 1 - (I.r - 1), by simp [BandKind.blocks]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
    dsimp only [yFirst]; rw [hidx]; exact hpt_radY ⟨I.r - 1, by wr_omega⟩
  have hyLast_pre : yLast = (inp.radY₀ ⟨0, hr_pos⟩).verts[pre.bY0 ⟨0, hr_pos⟩]'(
      Nat.lt_of_succ_lt (pre.hbY0 ⟨0, hr_pos⟩)) := by
    have hidx : (⟨2 * I.r - 1, by simp [BandKind.blocks]; wr_omega⟩ : Fin (BandKind.planar.blocks * I.r)) =
        ⟨2 * I.r - 1 - 0, by simp [BandKind.blocks]; wr_omega⟩ := Fin.ext rfl
    dsimp only [yLast]; rw [hidx]; exact hpt_radY ⟨0, hr_pos⟩
  have hpt_mem_Ω : ∀ a : Fin I.K, (I.P a).verts.getD (bRay a) 0 ∈ Ω_g := fun a => by
    obtain ⟨hb, hmem, _⟩ := hbRay a
    rw [List.getD_eq_getElem _ _ hb]; exact hmem
  have hx0Ω : x0 ∈ Ω_g := hpt_mem_Ω _
  have hxLastΩ : xLast ∈ Ω_g := hpt_mem_Ω _
  have hyFirstΩ : yFirst ∈ Ω_g := hpt_mem_Ω _
  have hxLast_ne : xLast ≠ x0 := by
    intro heq
    have h0 := List.getElem_mem (hbRay (I.blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩)).1
    have h1 := List.getElem_mem (hbRay (I.blk ⟨I.r - 1, by simp [BandKind.blocks]; wr_omega⟩)).1
    have hx0_eq : x0 = _ := List.getD_eq_getElem _ _ (hbRay _).1
    have hx1_eq : xLast = _ := List.getD_eq_getElem _ _ (hbRay _).1
    have hne : I.blk ⟨I.r - 1, by simp [BandKind.blocks]; wr_omega⟩ ≠
        I.blk ⟨0, by simp [BandKind.blocks]; wr_omega⟩ := fun h => by
      have := hblk.injective h; have := congrArg Fin.val this; dsimp at this; wr_omega
    exact Set.disjoint_left.mp (hP.2.1 _ _ hne) (hx1_eq ▸ h1) (heq ▸ hx0_eq ▸ h0)
  have hord_Ω : (Ω_g.rotate (Ω_g.idxOf x0)).idxOf xLast <
      (Ω_g.rotate (Ω_g.idxOf x0)).idxOf yFirst := by
    rw [hx0_pre, hxLast_pre, hyFirst_pre]; exact pre.hidx_xy.1
  -- 1. Traced cycle and labels.
  let chordT (k a b : ℕ) : ℕ :=
    if hk : k < I.R.cells.length then
      if hc' : k = I.R.center then 0 else ((T.cellData ⟨k, hk⟩ hc').chord a b).1
    else 0
  have hrawFin : lcFlagsFin M (traceCycleDet (lpRing I (I.c + Wall.lemma106L I.p + 1))
      (lcIsNodeFn M G.n) (lcEdgeCellFn I.R.cells G.m) chordT) = F_g := by
    rw [lpRing, dite_eq_left hg_lt]
    exact traceCycleDet_eq_fullTrace T I.hR (I.hN.grounded g_fin) (I.hN.avoids_center g_fin)
  have hsideIn_raw : lcSideMaskDet M.toMap F_g T.centerFlag = sideIn := by
    apply List.ext_getElem (by simp [lcSideMaskDet, sideIn])
    intro i h1 _; have hi : i < M.F := by simpa [lcSideMaskDet] using h1
    simp only [lcSideMaskDet, sideIn, List.getElem_ofFn]
    have hiff : M.toMap.SameFaceSide F_g T.centerFlag ⟨i, hi⟩ ↔
        M.toMap.SameFaceSide Γ_g T.centerFlag ⟨i, hi⟩ :=
      ⟨fun h => ((T.posTrace_sameFaceSide_iff F_g ⟨i, hi⟩ T.centerFlag).mpr h.symm).symm,
       fun h => ((T.posTrace_sameFaceSide_iff F_g ⟨i, hi⟩ T.centerFlag).mp h.symm).symm⟩
    simp [hiff]
  have hsideOut_raw : lcSideMaskDet M.toMap F_g T.outerFlag = sideOut := by
    apply List.ext_getElem (by simp [lcSideMaskDet, sideOut])
    intro i h1 _; have hi : i < M.F := by simpa [lcSideMaskDet] using h1
    simp only [lcSideMaskDet, sideOut, List.getElem_ofFn]
    have hiff : M.toMap.SameFaceSide F_g T.outerFlag ⟨i, hi⟩ ↔
        M.toMap.SameFaceSide Γ_g T.outerFlag ⟨i, hi⟩ :=
      ⟨fun h => ((T.posTrace_sameFaceSide_iff F_g ⟨i, hi⟩ T.outerFlag).mpr h.symm).symm,
       fun h => ((T.posTrace_sameFaceSide_iff F_g ⟨i, hi⟩ T.outerFlag).mp h.symm).symm⟩
    simp [hiff]
  let Ω_raw := F_g.map fun z => M.labN z.1 - 1
  have hΩ_raw_labs : F_g.map M.lab = Ω_raw.map some := by
    dsimp only [Ω_raw]; rw [List.map_map]
    apply List.map_congr_left; intro z hz
    obtain ⟨v, hv⟩ := fullTrace_lab_some T I.hR I.hN g_fin z hz
    have hN := (labN_eq_succ_iff M (z := z)).mpr hv
    simp [Function.comp_apply, hN]; exact hv
  have hΩ_raw_eq : (T.IsPositivelyOriented F_g → Ω_raw = Ω_g) ∧
      (¬ T.IsPositivelyOriented F_g → Ω_g = (Ω_raw.rotate 1).reverse) := by
    constructor
    · intro hpos
      have h1 : Γ_g.map M.lab = F_g.map M.lab := by
        simp only [Γ_g, TracedMap.posTrace, ite_eq_left hpos]
        exact alignOrient_map_lab T.valid T.orient F_g
      exact List.map_injective_iff.mpr (Option.some_injective _)
        (hΩ_raw_labs.symm.trans (h1.symm.trans hΩ_labs))
    · intro hneg
      have h1 : Γ_g.map M.lab = (M.toMap.reverseCycle F_g).map M.lab := by
        simp only [Γ_g, TracedMap.posTrace, ite_eq_right hneg]
        exact reverseCycle_alignOrient_map_lab T.valid T.orient F_g
      exact List.map_injective_iff.mpr (Option.some_injective _)
        (hΩ_labs.symm.trans (h1.trans (reverseCycle_labs T.valid hFg_cyc hΩ_raw_labs)))
  have hΩ_raw_mem : ∀ v, v ∈ Ω_raw ↔ v ∈ Ω_g := fun v => by
    by_cases hpos : T.IsPositivelyOriented F_g
    · rw [hΩ_raw_eq.1 hpos]
    · rw [hΩ_raw_eq.2 hpos, List.mem_reverse, List.mem_rotate]
  have homMask_eq : markListMask G.n Ω_raw = omMask := by
    unfold omMask markListMask
    apply List.map_congr_left; intro i _; simp [hΩ_raw_mem i]
  -- 2. Orientation test matches `T.IsPositivelyOriented F_g`.
  have hdir_iff : (Ω_raw.rotate (Ω_raw.idxOf x0)).idxOf xLast <
      (Ω_raw.rotate (Ω_raw.idxOf x0)).idxOf yFirst ↔ T.IsPositivelyOriented F_g := by
    by_cases hpos : T.IsPositivelyOriented F_g
    · simp only [hpos, iff_true]; rw [hΩ_raw_eq.1 hpos]; exact hord_Ω
    · simp only [hpos, iff_false]
      have hOg : Ω_g = (Ω_raw.rotate 1).reverse := hΩ_raw_eq.2 hpos
      have hrev : Ω_g.reverse = Ω_raw.rotate 1 := by rw [hOg, List.reverse_reverse]
      have hnd_raw : Ω_raw.Nodup := by
        have := List.nodup_reverse.mpr hΩ_nd; rw [hrev] at this; exact List.nodup_rotate.mp this
      have hx0_mem : x0 ∈ Ω_raw := (hΩ_raw_mem _).mpr hx0Ω
      have hix := List.idxOf_lt_length_iff.mpr hx0_mem
      have hrot_eq : Ω_raw.rotate (Ω_raw.idxOf x0) = Ω_g.reverse.rotate (Ω_g.reverse.idxOf x0) := by
        have hj_lt : (Ω_raw.rotate 1).idxOf x0 < (Ω_raw.rotate 1).length :=
          List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr hx0_mem)
        have hget1 := List.getElem_idxOf hj_lt
        rw [List.getElem_rotate] at hget1
        have hmod : ((Ω_raw.rotate 1).idxOf x0 + 1) % Ω_raw.length = Ω_raw.idxOf x0 :=
          hnd_raw.getElem_inj_iff.mp (hget1.trans (List.getElem_idxOf hix).symm)
        rw [hrev, List.rotate_rotate]
        conv_rhs => rw [← List.rotate_mod, Nat.add_comm, hmod]
      rw [hrot_eq]
      have h2 : (Ω_g.rotate (Ω_g.idxOf x0)).idxOf yFirst < Ω_g.length := by
        have := List.idxOf_lt_length_iff.mpr ((List.mem_rotate (n := Ω_g.idxOf x0)).mpr hyFirstΩ)
        rwa [List.length_rotate] at this
      exact idxOf_rotate_reverse_gt hΩ_nd hx0Ω hxLastΩ hyFirstΩ hord_Ω h2 hxLast_ne
  -- 3. Aligned trace and Ω_g.
  let Γ_dir := if T.IsPositivelyOriented F_g then F_g else M.toMap.reverseCycle F_g
  have hΓ_dir_align : ∀ (f_side : Fin M.F) (side : List ℕ),
      (∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_g f_side z) →
      alignCycleBySide M.toMap (alignCycleBySideDet M.toMap Γ_dir sideIn) side =
        M.toMap.alignCycleToSide Γ_g f_side := by
    intro f_side side hs_side
    obtain ⟨_, hsep_F, hcov_F⟩ := M.toMap.cycle_two_sides T.valid.1 T.sphere hFg_cyc
    have hcov_F' : ∀ f' : Fin M.F, ∀ g ∈ F_g,
        M.SameFaceSide F_g g f' ∨ M.SameFaceSide F_g (M.t2 g) f' :=
      fun f' g hg => (hcov_F g hg f').imp (fun h => h.symm) (fun h => h.symm)
    have halign_Γdir : M.toMap.alignCycleToSide Γ_dir T.centerFlag =
        M.toMap.alignCycleToSide Γ_g T.centerFlag := by
      dsimp only [Γ_dir, Γ_g, TracedMap.posTrace]
      by_cases hpos : T.IsPositivelyOriented F_g
      · simp only [hpos, ↓reduceIte]
        exact (alignCycleBySide_alignOrient T.valid.1 T.orient F_g T.centerFlag hsep_F
          (hcov_F' T.centerFlag)).symm
      · simp only [hpos, ↓reduceIte]
        exact (alignCycleBySide_reverseAlignOrient T.valid.1 T.orient F_g T.centerFlag hsep_F
          (hcov_F' T.centerFlag)).symm
    have hdet_eq : alignCycleBySideDet M.toMap Γ_dir sideIn =
        M.toMap.alignCycleToSide Γ_g T.centerFlag := by
      rw [← halign_Γdir]; unfold alignCycleBySideDet Map.alignCycleToSide
      apply List.map_congr_left; intro c _
      have hs_dir : sideIn.getD c.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_dir T.centerFlag c := by
        rw [hsideIn c]; dsimp only [Γ_dir, Γ_g, TracedMap.posTrace]
        by_cases hpos : T.IsPositivelyOriented F_g
        · simp only [hpos, ↓reduceIte]; exact alignOrient_sameFaceSide_iff T.orient F_g T.centerFlag c
        · simp only [hpos, ↓reduceIte]
          exact (reverseCycle_sameFaceSide_iff T.valid.1 _ _ _).trans
            ((alignOrient_sameFaceSide_iff T.orient F_g _ _).trans
              (reverseCycle_sameFaceSide_iff T.valid.1 F_g _ _).symm)
      by_cases hc' : M.toMap.SameFaceSide Γ_dir T.centerFlag c
      · rw [ite_eq_left (hs_dir.mpr hc'), ite_eq_left hc']
      · rw [ite_eq_right (fun h => hc' (hs_dir.mp h)), ite_eq_right hc']
    rw [hdet_eq]
    have hside_eq : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔
        M.toMap.SameFaceSide (M.toMap.alignCycleToSide Γ_g T.centerFlag) f_side z := fun z => by
      rw [hs_side z]; exact (M.toMap.alignCycleToSide_sameFaceSide_iff Γ_g T.centerFlag f_side z).symm
    rw [alignCycleBySide_eq _ f_side side hside_eq]
    exact alignCycleToSide_twice T.valid.1 T.sphere hΓg_cyc T.centerFlag f_side
  have hΩ_det_eq : (alignCycleBySideDet M.toMap Γ_dir sideIn).map (fun z => M.labN z.1 - 1) =
      Ω_g := by
    have hlab_eq : (alignCycleBySideDet M.toMap Γ_dir sideIn).map M.lab = Ω_g.map some := by
      have hl1 : (alignCycleBySideDet M.toMap Γ_dir sideIn).map M.lab = Γ_dir.map M.lab := by
        unfold alignCycleBySideDet; rw [List.map_map]
        apply List.map_congr_left; intro z _; dsimp only [Function.comp_apply]
        split_ifs
        · rfl
        · exact (T.valid.2.1 z).2
      rw [hl1]
      have hl2 : Γ_dir.map M.lab = Γ_g.map M.lab := by
        dsimp only [Γ_dir, Γ_g, TracedMap.posTrace]
        by_cases hpos : T.IsPositivelyOriented F_g
        · simp only [hpos, ↓reduceIte]; exact (alignOrient_map_lab T.valid T.orient F_g).symm
        · simp only [hpos, ↓reduceIte]; exact (reverseCycle_alignOrient_map_lab T.valid T.orient F_g).symm
      exact hl2.trans hΩ_labs
    have hsome : ((alignCycleBySideDet M.toMap Γ_dir sideIn).map
        (fun z => M.labN z.1 - 1)).map some = Ω_g.map some := by
      rw [← hlab_eq, List.map_map]
      apply List.map_congr_left; intro z hz
      have hm := List.mem_map_of_mem (f := M.lab) hz; rw [hlab_eq] at hm
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
      have hN := (labN_eq_succ_iff M (z := z)).mpr hv.symm
      simp [Function.comp_apply, hv.symm, hN]
    exact List.map_injective_iff.mpr (Option.some_injective _) hsome
  -- 4. Cycle `c + 1`, radial path tables, and `planarCropDet_fields`.
  let F_r0 := T.fullTrace I.hR (I.hN.grounded r0_fin) (I.hN.avoids_center r0_fin)
  have hrawR0 : lcFlagsFin M (traceCycleDet (lpRing I (I.c + 1))
      (lcIsNodeFn M G.n) (lcEdgeCellFn I.R.cells G.m) chordT) = F_r0 := by
    rw [lpRing, dite_eq_left hr0_lt]
    exact traceCycleDet_eq_fullTrace T I.hR (I.hN.grounded r0_fin) (I.hN.avoids_center r0_fin)
  let bRayL := (List.range I.K).map fun k => lastIdxInMask omMask (lpRay I k).verts
  let bX0L := (List.range I.r).map fun j => bRayL.getD (lpBlk I j) 0
  let bY0L := (List.range I.r).map fun j => bRayL.getD (lpBlk I (2 * I.r - 1 - j)) 0
  have hbRayL_get : ∀ a : Fin I.K, bRayL.getD a.1 0 = bRay a := fun a => by
    rw [List.getD_eq_getElem _ _ (by simp [bRayL, a.2])]
    simp [bRayL, bRay, lpRay_of_lt I a.2]
  have hbX0L_get : ∀ j : Fin I.r,
      bX0L.getD j.1 0 = bRay (I.blk ⟨j.1, by simp [BandKind.blocks]; wr_omega⟩) := fun j => by
    rw [List.getD_eq_getElem _ _ (by simp [bX0L, j.2])]
    simp only [bX0L, List.getElem_map, List.getElem_range]
    rw [lpBlk_of_lt I (by simp [BandKind.blocks]; wr_omega)]; exact hbRayL_get _
  have hbY0L_get : ∀ j : Fin I.r,
      bY0L.getD j.1 0 = bRay (I.blk ⟨2 * I.r - 1 - j.1, by simp [BandKind.blocks]; wr_omega⟩) := fun j => by
    rw [List.getD_eq_getElem _ _ (by simp [bY0L, j.2])]
    simp only [bY0L, List.getElem_map, List.getElem_range]
    rw [lpBlk_of_lt I (by simp [BandKind.blocks]; wr_omega)]; exact hbRayL_get _
  have hx0_det : (lpRay I (lpBlk I 0)).verts.getD (bRayL.getD (lpBlk I 0) 0) 0 = x0 := by
    rw [lpBlk_of_lt I (by simp [BandKind.blocks]; wr_omega), lpRay_of_lt I (I.blk _).2, hbRayL_get]
  have hxLast_det : (lpRay I (lpBlk I (I.r - 1))).verts.getD (bRayL.getD (lpBlk I (I.r - 1)) 0) 0 = xLast := by
    rw [lpBlk_of_lt I (by simp [BandKind.blocks]; wr_omega), lpRay_of_lt I (I.blk _).2, hbRayL_get]
  have hyFirst_det : (lpRay I (lpBlk I I.r)).verts.getD (bRayL.getD (lpBlk I I.r) 0) 0 = yFirst := by
    rw [lpBlk_of_lt I (by simp [BandKind.blocks]; wr_omega), lpRay_of_lt I (I.blk _).2, hbRayL_get]
  have hyLast_det : (lpRay I (lpBlk I (2 * I.r - 1))).verts.getD (bRayL.getD (lpBlk I (2 * I.r - 1)) 0) 0 = yLast := by
    rw [lpBlk_of_lt I (by simp [BandKind.blocks]; wr_omega), lpRay_of_lt I (I.blk _).2, hbRayL_get]
  have hdir_det : (if (Ω_raw.rotate (Ω_raw.idxOf x0)).idxOf xLast <
      (Ω_raw.rotate (Ω_raw.idxOf x0)).idxOf yFirst then F_g else M.toMap.reverseCycle F_g) =
      Γ_dir := by
    dsimp only [Γ_dir]
    by_cases hpos : T.IsPositivelyOriented F_g
    · rw [ite_eq_left (hdir_iff.mpr hpos), ite_eq_left hpos]
    · rw [ite_eq_right (fun h => hpos (hdir_iff.mp h)), ite_eq_right hpos]
  have hcr_eq := planarCropDet_fields I F_g F_r0 sideIn sideOut omMask Ω_g bRayL bX0L bY0L
    x0 xLast yFirst yLast Γ_dir hrawFin hrawR0 hsideIn_raw hsideOut_raw homMask_eq rfl rfl rfl
    hx0_det hxLast_det hyFirst_det hyLast_det hdir_det hΩ_det_eq
  -- 5. Boundaries, P_crop, Gd_crop, and mCI0.
  have hbanks_fst : (cropBanksDet Ω_g x0 xLast yFirst yLast).1 = pre.X_g := by
    dsimp only [cropBanksDet]; rw [pre.hXg_eq, hx0_pre, hxLast_pre, hrc_Ω]
  have hbanks_snd : (cropBanksDet Ω_g x0 xLast yFirst yLast).2 = pre.Y_g := by
    dsimp only [cropBanksDet]; rw [pre.hYg_eq, hx0_pre, hyFirst_pre, hyLast_pre, hrc_Ω]
  have hXg_eq : (planarCropDet I).X_g = planarCropBankX hr_pos I.P I.blk rc.Ω_g bRay := by
    rw [hcr_eq]; rfl
  have hYg_eq : (planarCropDet I).Y_g = planarCropBankY hr_pos I.P I.blk rc.Ω_g bRay := by
    rw [hcr_eq]; rfl
  have hXg_pre : (planarCropDet I).X_g = pre.X_g := by rw [hcr_eq]; exact hbanks_fst
  have hYg_pre : (planarCropDet I).Y_g = pre.Y_g := by rw [hcr_eq]; exact hbanks_snd
  have hmap_vInv : ∀ l : List ℕ, (∀ v ∈ l, v ∈ rc.Ω_g) →
      l.map (fun v => (ascInvTable G.n (ascCompactList G.n vMask_g)).getD v 0) = l.map rc.vInv :=
    fun l hl => List.map_congr_left fun v hv =>
      hcomp.2.2.2.1 v (letterRing_Ω_lt T I.hR hCyl I.arcChoice I.hN g_fin rc (hl v hv))
  have hXg_sub_Ω : ∀ v ∈ pre.X_g, v ∈ rc.Ω_g := fun v hv => by
    rw [pre.hXg_eq] at hv; exact List.mem_rotate.mp (List.mem_of_mem_take hv)
  have hYg_sub_Ω : ∀ v ∈ pre.Y_g, v ∈ rc.Ω_g := fun v hv => by
    rw [pre.hYg_eq] at hv; exact List.mem_rotate.mp (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  have hXsub_pre : (planarCropDet I).X_sub = pre.X_g.map rc.vInv := by
    rw [hcr_eq]; dsimp only; rw [hbanks_fst]; exact hmap_vInv pre.X_g hXg_sub_Ω
  have hYsub_pre : (planarCropDet I).Y_sub = pre.Y_g.map rc.vInv := by
    rw [hcr_eq]; dsimp only; rw [hbanks_snd]; exact hmap_vInv pre.Y_g hYg_sub_Ω
  have hXsub_eq : (planarCropDet I).X_sub =
      (planarCropBankX hr_pos I.P I.blk rc.Ω_g bRay).map rc.vInv := by
    rw [← hXg_eq, hXg_pre]; exact hXsub_pre
  have hYsub_eq : (planarCropDet I).Y_sub =
      (planarCropBankY hr_pos I.P I.blk rc.Ω_g bRay).map rc.vInv := by
    rw [← hYg_eq, hYg_pre]; exact hYsub_pre
  have hPcrop_pre : (planarCropDet I).P_crop =
      ⟨List.ofFn fun i : Fin I.r =>
        pullPath rc.vInv rc.eInv ((inp.P_paths i).subpath (pre.bX0 i)
          ((inp.P_paths i).verts.length - 1 - pre.bY0 i))⟩ := by
    rw [hcr_eq]; dsimp only; apply congrArg Transaction.mk
    apply List.ext_getElem (by simp)
    intro j h1 _; have hj : j < I.r := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [hbX0L_get ⟨j, hj⟩, hbY0L_get ⟨j, hj⟩, hbX0_eq ⟨j, hj⟩, hbY0_eq ⟨j, hj⟩]
    have hLj : I.L.getD j ⟨[], []⟩ = inp.P_paths ⟨j, hj⟩ := by
      rw [inp.hP_paths_eq ⟨j, hj⟩]; simp [letterPath]
    rw [hLj]
    have hQ := inp.hL_path _ (inp.hP_in_crop ⟨j, hj⟩).1
    have hlen := (pre.hcrop_P ⟨j, hj⟩).1
    exact cropLinkagePathDet_eq rc.emb hcomp.2.2.2.1 hcomp.2.2.2.2 hQ (by wr_omega) (by wr_omega)
  have hPcrop_eq : (planarCropDet I).P_crop =
      ⟨List.ofFn fun i : Fin I.r =>
        pullPath rc.vInv rc.eInv ((letterPath I.L I.r 0 i.1).subpath
          (bRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩))
          ((letterPath I.L I.r 0 i.1).verts.length - 1 -
            bRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩)))⟩ := by
    rw [hPcrop_pre]; apply congrArg Transaction.mk; apply List.ext_getElem (by simp)
    intro j h1 _; have hj : j < I.r := by simpa using h1
    simp only [List.getElem_ofFn, inp.hP_paths_eq ⟨j, hj⟩, hbX0_eq ⟨j, hj⟩, hbY0_eq ⟨j, hj⟩]
  have hGd_len : (planarCropDet I).Gd_crop.paths.length = I.Gd.length := by
    rw [hcr_eq]; simp
  have hray_uniq : ∀ a b : Fin I.K, (I.P a).first = (I.P b).first → a = b := fun a b hab => by
    by_contra hne
    exact Set.disjoint_left.mp (hP.2.1 a b hne)
      (planar_path_first_mem (hP.1 a).1.1.1) (hab ▸ planar_path_first_mem (hP.1 b).1.1.1)
  have hGd_get : ∀ (j : Fin I.Gd.length) (a b : Fin I.K),
      (I.Gd[j]).first = (I.P a).first → (I.Gd[j]).last = (I.P b).first →
      (planarCropDet I).Gd_crop.paths[j.1]'(hGd_len.symm ▸ j.2) =
        pullPath rc.vInv rc.eInv ((I.Gd[j]).subpath (bRay a) ((I.Gd[j]).verts.length - 1 - bRay b)) := by
    intro j a b hfa hlb
    obtain ⟨h1, h2, hgf, hgl⟩ := inp.hGd_ends j
    have ha_eq : a = ⟨(I.gpairs[j.1]'(inp.hGd_len ▸ j.2)).1, h1⟩ :=
      hray_uniq a _ (hfa.symm.trans hgf)
    have hb_eq : b = ⟨(I.gpairs[j.1]'(inp.hGd_len ▸ j.2)).2, h2⟩ :=
      hray_uniq b _ (hlb.symm.trans hgl)
    have hgA_eq : bRay a = pre.bR (pre.gA j) := by
      obtain ⟨cA, hcA⟩ := inp.hR_crop_isP (pre.gA j)
      obtain ⟨h0g, h0eq⟩ := pre.hgPref j 0 (Nat.zero_le _)
      have hpos_r : 0 < (inp.R_crop (pre.gA j)).verts.length := by have := pre.hbR (pre.gA j); wr_omega
      have hf1 : (I.Gd[j]).verts[0]'h0g = (I.Gd[j]).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem h0g]; rfl
      have hf2 : (inp.R_crop (pre.gA j)).verts[0]'hpos_r = (inp.R_crop (pre.gA j)).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_r]; rfl
      have ha_cA : a = cA := hray_uniq a cA (by rw [← hfa, ← hf1, h0eq, hf2, hcA])
      exact hbR_eq (pre.gA j) a (ha_cA ▸ hcA)
    have hgB_eq : bRay b = pre.bR (pre.gB j) := by
      obtain ⟨cB, hcB⟩ := inp.hR_crop_isP (pre.gB j)
      obtain ⟨h0g, h0eq⟩ := pre.hgSuff j 0 (Nat.zero_le _)
      have hpos_r : 0 < (inp.R_crop (pre.gB j)).verts.length := by have := pre.hbR (pre.gB j); wr_omega
      have hlen_g := pre.hgLen j
      have hlt_last : (I.Gd[j]).verts.length - 1 - 0 < (I.Gd[j]).verts.length := by wr_omega
      have hl1 : (I.Gd[j]).verts[(I.Gd[j]).verts.length - 1 - 0]'hlt_last = (I.Gd[j]).last := by
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by wr_omega)]; rfl
      have hf2 : (inp.R_crop (pre.gB j)).verts[0]'hpos_r = (inp.R_crop (pre.gB j)).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_r]; rfl
      have hb_cB : b = cB := hray_uniq b cB (by rw [← hlb, ← hl1, h0eq, hf2, hcB])
      exact hbR_eq (pre.gB j) b (hb_cB ▸ hcB)
    have hQ : (I.Gd[j]).IsPathIn G {v | v < G.n} {e | e < G.m} :=
      inp.hL_path _ (List.mem_append_right _ (List.getElem_mem j.2))
    have hlen := pre.hgLen j
    have hstep : (planarCropDet I).Gd_crop.paths[j.1]'(hGd_len.symm ▸ j.2) =
        cropLinkagePathDet (bRayL.getD (I.gpairs.getD j.1 (0, 0)).1 0)
          (bRayL.getD (I.gpairs.getD j.1 (0, 0)).2 0)
          (ascInvTable G.n (ascCompactList G.n vMask_g))
          (ascInvTable G.m (ascCompactList G.m eMask_g)) (I.Gd.getD j.1 ⟨[], []⟩) := by
      simp only [hcr_eq, List.getElem_map, List.getElem_range]; rfl
    rw [hstep, List.getD_eq_getElem I.gpairs _ (inp.hGd_len ▸ j.2),
      List.getD_eq_getElem I.Gd _ j.2]
    have hb1 : bRayL.getD (I.gpairs[j.1]'(inp.hGd_len ▸ j.2)).1 0 = bRay a := by
      rw [ha_eq]; exact hbRayL_get ⟨_, h1⟩
    have hb2 : bRayL.getD (I.gpairs[j.1]'(inp.hGd_len ▸ j.2)).2 0 = bRay b := by
      rw [hb_eq]; exact hbRayL_get ⟨_, h2⟩
    rw [hb1, hb2]
    exact cropLinkagePathDet_eq rc.emb hcomp.2.2.2.1 hcomp.2.2.2.2 hQ (by wr_omega) (by wr_omega)
  -- 6. `mCI0` characterization.
  have hmCI0_spec : (planarCropDet I).mCI0.length = rc.S_g.graph.n ∧
      ∀ u < rc.S_g.graph.n, (planarCropDet I).mCI0.getD u 0 ≠ 0 ↔
        u ∈ (rc.T_g.innerSubgraph rc.arcChoice_g (rc.T_g.fullTrace rc.hR_g
          (pre.hN_off.grounded ⟨0, by simp [Wall.lemma106L]⟩)
          (pre.hN_off.avoids_center ⟨0, by simp [Wall.lemma106L]⟩))).verts ∨
        u ∈ (rc.C_sub ⟨I.c + 1, by
          have hLpos : 0 < Wall.lemma106L I.p := by simp [Wall.lemma106L]
          change I.c + 1 < I.c + Wall.lemma106L I.p + 1; wr_omega⟩).verts := by
    let sideInR0 := lcSideMaskDet M.toMap F_r0 T.centerFlag
    have hsideR0_disk : ∀ z : Fin M.F, sideInR0.getD z.1 0 = 1 ↔ T.onDiskSide F_r0 z := fun z =>
      (lcSideMaskDet_getD_eq_one M.toMap F_r0 T.centerFlag z).trans ⟨fun h => h.symm, fun h => h.symm⟩
    let Ω_r0 := (alignCycleBySideDet M.toMap F_r0 sideInR0).map fun z => M.labN z.1 - 1
    have hΩr0_track : ∀ v, v ∈ Ω_r0 ↔ v ∈ T.trackNodes F_r0 := fun v => by
      simp only [Ω_r0, alignCycleBySideDet, List.mem_map, TracedMap.trackNodes, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, ⟨z, hz, rfl⟩, hvw⟩
        obtain ⟨u, hu⟩ := fullTrace_lab_some T I.hR I.hN r0_fin z hz
        have hlabw : M.lab (if sideInR0.getD z.1 0 = 1 then z else M.t2 z) = some u := by
          split_ifs
          · exact hu
          · exact ((T.valid.2.1 z).2).trans hu
        have hN := (labN_eq_succ_iff M (z := if sideInR0.getD z.1 0 = 1 then z else M.t2 z)).mpr hlabw
        rw [hN] at hvw; simp only [Nat.add_sub_cancel] at hvw
        exact ⟨z, hz, hvw ▸ hu⟩
      · rintro ⟨z, hz, hlab⟩
        refine ⟨if sideInR0.getD z.1 0 = 1 then z else M.t2 z, ⟨z, hz, rfl⟩, ?_⟩
        have hlabw : M.lab (if sideInR0.getD z.1 0 = 1 then z else M.t2 z) = some v := by
          split_ifs
          · exact hlab
          · exact ((T.valid.2.1 z).2).trans hlab
        have hN := (labN_eq_succ_iff M (z := if sideInR0.getD z.1 0 = 1 then z else M.t2 z)).mpr hlabw
        rw [hN]; simp
    have hinV_r0 : ∀ v < G.n,
        (innerSideVertMask G.n I.R.cells shrunkFlags labCodes Ω_r0 sideInR0).getD v 0 ≠ 0 ↔
        v ∈ (T.innerSubgraph I.arcChoice F_r0).verts := fun v hv => by
      simpa [shrunkFlags, labCodes, G] using
        (innerSideVertMask_iff T I.arcChoice hΩr0_track hsideR0_disk).2 v hv
    have hkeptV_len : (ascCompactList G.n vMask_g).length = rc.S_g.graph.n := by
      rw [show rc.S_g = compactSocietyDet G vMask_g eMask_g Ω_g from hD_S_eq.symm]; rfl
    let r0_sub : Fin g_fin.1 := ⟨I.c + 1, by
      have hLpos : 0 < Wall.lemma106L I.p := by simp [Wall.lemma106L]
      dsimp only [g_fin]; wr_omega⟩
    have hpm := pullVertMask_closedInner_iff T I.hR hCyl I.arcChoice I.hN g_fin rc r0_sub
      hkeptV_len hcomp.2.1 hinV_r0
    rw [hcr_eq]; dsimp only; rw [lpRing, dite_eq_left hr0_lt]
    exact ⟨hpm.1, fun u hu => (hpm.2 u hu).trans Iff.rfl⟩
  -- Assemble `PlanarCropCert`.
  exact ⟨{
    hn := hn, hs := hs, hc_room := hc_room, hr := hr, rc := rc
    hM_out_node := hrc_fields.2.2.2.2.2.2.1
    hrings := hrc_fields.2.2.2.2.2.2.2
    bRay := bRay, hbRay := hbRay
    hg_eq := by rw [hcr_eq]
    hΩ_eq := by rw [hcr_eq]; rfl
    homMask_eq := by rw [hcr_eq]; rfl
    hbRay_getD := fun a => by rw [hcr_eq]; exact hbRayL_get a
    hbX0_getD := fun j => by rw [hcr_eq]; exact hbX0L_get j
    hbY0_getD := fun j => by rw [hcr_eq]; exact hbY0L_get j
    hM_out_eq := by
      rw [hcr_eq]
      change cropOuterMapDet M (alignCycleBySideDet M.toMap Γ_dir sideIn) sideOut = out_det.M_out
      rw [hout_det_M, cropOuterMapDet, hΓ_dir_align T.outerFlag sideOut hsideOut]
    houter_out_eq := by rw [hcr_eq]; exact hout_det_outer.symm
    hhole_out_eq := by
      rw [hcr_eq]; dsimp only; rw [hΓ_dir_align T.outerFlag sideOut hsideOut]; exact hout_det_hole.symm
    houterCells_eq := by rw [hcr_eq]; exact hout_det_cells.symm
    hS_g_eq := by rw [hcr_eq]; exact hD_S_eq
    hkeptV_getD := fun u hu => by rw [hcr_eq]; exact hcomp.2.1 u hu
    hkeptE_getD := fun i hi => by rw [hcr_eq]; exact hcomp.2.2.1 i hi
    hvInv_getD := fun v hv => by rw [hcr_eq]; exact hcomp.2.2.2.1 v hv
    heInv_getD := fun e he => by rw [hcr_eq]; exact hcomp.2.2.2.2 e he
    hvMask_len := by rw [hcr_eq]; exact markListMask_length G.n _
    hvMask_iff := fun v hv => by rw [hcr_eq]; exact hvMask_iff v hv
    heMask_len := by rw [hcr_eq]; exact markListMask_length G.m _
    heMask_iff := fun e he => by rw [hcr_eq]; exact heMask_iff e he
    hX_g_eq := hXg_eq, hY_g_eq := hYg_eq
    hX_sub_eq := hXsub_eq, hY_sub_eq := hYsub_eq
    hP_crop_eq := hPcrop_eq
    hGd_crop_len := hGd_len, hGd_crop_get := hGd_get
    hN_off := pre.hN_off
    hOT := by
      unfold planarCropTx planarCropBankXSub planarCropBankYSub
      rw [← hPcrop_eq, ← hXsub_eq, ← hYsub_eq, hPcrop_pre, hXsub_pre, hYsub_pre]
      exact pre.hOT
    hP_last := fun i => by
      have hi : i.1 < I.r := by simpa [planarCropTx] using i.2
      unfold planarCropBankYSub
      rw [← hYsub_eq, hYsub_pre]
      have hget : (planarCropTx rc bRay).paths[i] =
          pullPath rc.vInv rc.eInv ((inp.P_paths ⟨i.1, hi⟩).subpath (pre.bX0 ⟨i.1, hi⟩)
            ((inp.P_paths ⟨i.1, hi⟩).verts.length - 1 - pre.bY0 ⟨i.1, hi⟩)) := by
        change (planarCropTx rc bRay).paths[i.1]'i.2 = _
        simp only [planarCropTx, List.getElem_ofFn,
          inp.hP_paths_eq ⟨i.1, hi⟩, hbX0_eq ⟨i.1, hi⟩, hbY0_eq ⟨i.1, hi⟩]
      rw [hget]; exact pre.hPtx_last ⟨i.1, hi⟩
    hP_Xsub := by
      unfold planarCropBankXSub
      rw [← hXsub_eq, hXsub_pre]
      have hlist : (List.ofFn fun i : Fin (planarCropTx rc bRay).paths.length =>
          (planarCropTx rc bRay).paths[i].first) =
          (List.ofFn fun i : Fin I.r =>
            (pullPath rc.vInv rc.eInv ((inp.P_paths i).subpath (pre.bX0 i)
              ((inp.P_paths i).verts.length - 1 - pre.bY0 i))).first) := by
        apply List.ext_getElem (by simp [planarCropTx])
        intro k hk _
        have hk' : k < I.r := by simpa [planarCropTx] using hk
        simp only [List.getElem_ofFn]
        change ((planarCropTx rc bRay).paths[k]'(by simp [planarCropTx]; exact hk')).first = _
        simp only [planarCropTx, List.getElem_ofFn,
          inp.hP_paths_eq ⟨k, hk'⟩, hbX0_eq ⟨k, hk'⟩, hbY0_eq ⟨k, hk'⟩]
      rw [hlist]; exact pre.hPtx_Xsub
    hmCI0_len := hmCI0_spec.1
    hmCI0_iff := hmCI0_spec.2 }⟩

end

end MinorDecomp
