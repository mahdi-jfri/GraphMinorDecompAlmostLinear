/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossCertAnnulus
import all MinorDecomp.Nest.InnerCropRing
import all MinorDecomp.Nest.Claim10A
import MinorDecomp.Nest.Orientation
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD

/-!
# Stage 1 Certification for Crosscap Lemma 10.7 (`BandAlgoLetterCrossCertCrop`)

Certifies Stage 1 (`letterCrossCropDet`) against `cropAtRing_of_parts` and
`letterCrossCrop_of_rc`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

public section

/-! ## 3. Bullet 1 — `LetterCrossCropCert` and `letterCrossCropDet_cert` -/

/-- Certified Stage 1 bundle tying `letterCrossCropDet idx` to `RingCropData` and
`LetterCrossCrop`. -/
structure LetterCrossCropCert (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K) where
  rc : RingCropData idx.T idx.hR idx.arcChoice idx.hN
    ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt hn hc_room⟩
  hM_out_node : ∀ v ∈ (idx.T.outerSubgraph idx.arcChoice rc.Γ_g).verts,
    rc.M_out.IsNode v ↔ idx.R.map.IsNode v
  hrings : RingCropOuterRings idx.T idx.hR idx.arcChoice idx.hN
    ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt hn hc_room⟩ rc
  bX0 : Fin idx.r → ℕ
  bY0 : Fin idx.r → ℕ
  lcr : LetterCrossCrop idx.T idx.hR idx.arcChoice hn hs idx.hN hc_room
    (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩)
    (fun j => idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
    (fun j => idx.P (letterBlkY (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
    Fin.elim0 (fun k => idx.P (idx.gap k)) rc bX0 bY0
  hg_eq : (letterCrossCropDet idx).g = idx.c + Wall.lemma106L idx.p + 1
  hΩ_eq : (letterCrossCropDet idx).Ω_g = rc.Ω_g
  hM_out_eq : (letterCrossCropDet idx).M_out = rc.M_out
  houter_out_eq : (letterCrossCropDet idx).outer_out = rc.outer_out.1
  hhole_out_eq : (letterCrossCropDet idx).hole_out = rc.hole_out.1
  houterCells_eq : (letterCrossCropDet idx).outerCells = rc.outerCells
  hS_g_eq : (letterCrossCropDet idx).S_g = rc.S_g
  hkeptV_getD : ∀ u < rc.S_g.graph.n, (letterCrossCropDet idx).keptV.getD u 0 = rc.emb.vEmb u
  hkeptE_getD : ∀ i < rc.S_g.graph.m, (letterCrossCropDet idx).keptE.getD i 0 = rc.emb.eEmb i
  hvInv_getD : ∀ v < idx.S.graph.n, (letterCrossCropDet idx).vInv.getD v 0 = rc.vInv v
  heInv_getD : ∀ e < idx.S.graph.m, (letterCrossCropDet idx).eInv.getD e 0 = rc.eInv e
  hvMask_len : (letterCrossCropDet idx).vMask_g.length = idx.S.graph.n
  hvMask_iff : ∀ v < idx.S.graph.n, (letterCrossCropDet idx).vMask_g.getD v 0 ≠ 0 ↔
    v ∈ (idx.T.innerSubgraph idx.arcChoice rc.Γ_g).verts
  heMask_len : (letterCrossCropDet idx).eMask_g.length = idx.S.graph.m
  heMask_iff : ∀ e < idx.S.graph.m, (letterCrossCropDet idx).eMask_g.getD e 0 ≠ 0 ↔
    e ∈ (idx.T.innerSubgraph idx.arcChoice rc.Γ_g).edges
  hbX0_eq : ∀ j : Fin idx.r, (letterCrossCropDet idx).bX0.getD j.1 0 = bX0 j
  hbY0_eq : ∀ j : Fin idx.r, (letterCrossCropDet idx).bY0.getD j.1 0 = bY0 j
  hX_g_eq : (letterCrossCropDet idx).X_g = lcr.X_g
  hY_g_eq : (letterCrossCropDet idx).Y_g = lcr.Y_g
  hX_sub_eq : (letterCrossCropDet idx).X_sub = lcr.X_g.map rc.vInv
  hY_sub_eq : (letterCrossCropDet idx).Y_sub = lcr.Y_g.map rc.vInv
  hP_crop_eq : (letterCrossCropDet idx).P_crop =
    letterCropTx rc (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩) bX0 bY0
  hmCI0_len : (letterCrossCropDet idx).mCI0.length = rc.S_g.graph.n
  hmCI0_iff : ∀ u < rc.S_g.graph.n, (letterCrossCropDet idx).mCI0.getD u 0 ≠ 0 ↔
    u ∈ (rc.T_g.innerSubgraph rc.arcChoice_g (rc.T_g.fullTrace rc.hR_g
      ((letterBandRings_isNest hn hc_room rc).grounded ⟨0, by simp [Wall.lemma106L]⟩)
      ((letterBandRings_isNest hn hc_room rc).avoids_center ⟨0, by simp [Wall.lemma106L]⟩))).verts ∨
    u ∈ (letterBandRings hn hc_room rc ⟨0, by simp [Wall.lemma106L]⟩).verts

/-- Single-pass structural unpacking of `letterCrossCropDet idx`, avoiding repeated
zeta-expansion of its internal `let` bindings. -/
private lemma letterCrossCropDet_fields (idx : Lemma107Idx)
    (F_g F_r0 : List (Fin idx.T.map.F)) (sideIn sideOut : List ℕ)
    (Ω_g : List ℕ) (bX0 bY0 : List ℕ) (x0 xLast yFirst yLast : ℕ)
    (Γ_dir : List (Fin idx.T.map.F))
    (hraw : lcFlagsFin idx.T.map (traceCycleDet
        (if h : idx.c + Wall.lemma106L idx.p + 1 < idx.s then
          idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩ else ⟨[], []⟩)
        (lcIsNodeFn idx.T.map idx.S.graph.n) (lcEdgeCellFn idx.R.cells idx.S.graph.m)
        (fun k a b => if hk : k < idx.R.cells.length then
          if hc : k = idx.R.center then 0 else ((idx.T.cellData ⟨k, hk⟩ hc).chord a b).1 else 0)) = F_g)
    (hrawR0 : lcFlagsFin idx.T.map (traceCycleDet
        (if h : idx.c + 1 < idx.s then idx.C ⟨idx.c + 1, h⟩ else ⟨[], []⟩)
        (lcIsNodeFn idx.T.map idx.S.graph.n) (lcEdgeCellFn idx.R.cells idx.S.graph.m)
        (fun k a b => if hk : k < idx.R.cells.length then
          if hc : k = idx.R.center then 0 else ((idx.T.cellData ⟨k, hk⟩ hc).chord a b).1 else 0)) = F_r0)
    (hsideIn : lcSideMaskDet idx.T.map.toMap F_g idx.T.centerFlag = sideIn)
    (hsideOut : lcSideMaskDet idx.T.map.toMap F_g idx.T.outerFlag = sideOut)
    (hbX0 : (List.range idx.r).map (fun j => lastIdxInMask
        (markListMask idx.S.graph.n (F_g.map fun z => idx.T.map.labN z.1 - 1))
        (if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩).verts) = bX0)
    (hbY0 : (List.range idx.r).map (fun j => lastIdxInMask
        (markListMask idx.S.graph.n (F_g.map fun z => idx.T.map.labN z.1 - 1))
        (if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩).verts) = bY0)
    (hx0 : (if h : 0 < idx.K then idx.P ⟨0, h⟩ else ⟨[], []⟩).verts.getD (bX0.getD 0 0) 0 = x0)
    (hxLast : (if h : idx.r - 1 < idx.K then idx.P ⟨idx.r - 1, h⟩ else ⟨[], []⟩).verts.getD (bX0.getD (idx.r - 1) 0) 0 = xLast)
    (hyFirst : (if h : idx.r + 0 < idx.K then idx.P ⟨idx.r + 0, h⟩ else ⟨[], []⟩).verts.getD (bY0.getD 0 0) 0 = yFirst)
    (hyLast : (if h : idx.r + (idx.r - 1) < idx.K then idx.P ⟨idx.r + (idx.r - 1), h⟩ else ⟨[], []⟩).verts.getD (bY0.getD (idx.r - 1) 0) 0 = yLast)
    (hdir : (if let Ω_raw := F_g.map fun z => idx.T.map.labN z.1 - 1
        let L_raw := Ω_raw.rotate (Ω_raw.idxOf x0)
        L_raw.idxOf xLast < L_raw.idxOf yFirst then F_g else idx.T.map.toMap.reverseCycle F_g) = Γ_dir)
    (hΩ : (alignCycleBySideDet idx.T.map.toMap Γ_dir sideIn).map (fun z => idx.T.map.labN z.1 - 1) = Ω_g) :
    let G := idx.S.graph
    let M := idx.T.map
    let shrunkFlags := List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1
    let labCodes := List.ofFn fun z : Fin M.F => labCode (M.lab z)
    let Γ_g_fin := alignCycleBySideDet M.toMap Γ_dir sideIn
    let vMask_g := innerSideVertMask G.n idx.R.cells shrunkFlags labCodes Ω_g sideIn
    let eMask_g := innerSideEdgeMask G.m idx.R.cells shrunkFlags sideIn
    let keptV := ascCompactList G.n vMask_g
    let keptE := ascCompactList G.m eMask_g
    let vInv := ascInvTable G.n keptV
    let eInv := ascInvTable G.m keptE
    let banks := cropBanksDet Ω_g x0 xLast yFirst yLast
    let sideInR0 := lcSideMaskDet M.toMap F_r0 idx.T.centerFlag
    let Ω_r0 := (alignCycleBySideDet M.toMap F_r0 sideInR0).map fun z => M.labN z.1 - 1
    let Cr0 := if h : idx.c + 1 < idx.s then idx.C ⟨idx.c + 1, h⟩ else ⟨[], []⟩
    letterCrossCropDet idx = {
      g := idx.c + Wall.lemma106L idx.p + 1
      Γ_gFlags := Γ_g_fin.map Fin.val
      Ω_g := Ω_g
      sideIn_g := sideIn
      sideOut_g := sideOut
      vMask_g := vMask_g
      eMask_g := eMask_g
      mCI0Old := closedInnerVertMask G.n (innerSideVertMask G.n idx.R.cells shrunkFlags labCodes Ω_r0 sideInR0) Cr0.verts
      M_out := cropOuterMapDet M Γ_g_fin sideOut
      outer_out := (keptFlagsBySide M.toMap sideOut).idxOf idx.T.outerFlag
      hole_out := (keptFlagsBySide M.toMap sideOut).idxOf
        (M.t2 ((alignCycleBySide M.toMap Γ_g_fin sideOut).getD 0 idx.T.outerFlag))
      outerCells := cropOuterCellsDet idx.R.cells shrunkFlags M.toMap sideOut
      M_in := cropInnerMapDet M Γ_g_fin sideIn
      S_g := compactSocietyDet G vMask_g eMask_g Ω_g
      keptV := keptV, keptE := keptE, vInv := vInv, eInv := eInv
      innerCells := cropInnerCellsDet idx.R.cells idx.R.center shrunkFlags M.toMap sideIn vInv eInv
      bX0 := bX0, bY0 := bY0
      x0 := x0, xLast := xLast, yFirst := yFirst, yLast := yLast
      X_g := banks.1, Y_g := banks.2
      X_sub := banks.1.map fun v => vInv.getD v 0
      Y_sub := banks.2.map fun v => vInv.getD v 0
      P_crop := ⟨(List.range idx.r).map fun j =>
        cropLinkagePathDet (bX0.getD j 0) (bY0.getD j 0) vInv eInv (idx.L.getD j ⟨[], []⟩)⟩
      mCI0 := pullVertMask keptV (closedInnerVertMask G.n
        (innerSideVertMask G.n idx.R.cells shrunkFlags labCodes Ω_r0 sideInR0) Cr0.verts)
    } := by
  subst hΩ hdir hyLast hyFirst hxLast hx0 hbY0 hbX0 hsideOut hsideIn hrawR0 hraw
  rfl

set_option maxHeartbeats 800000 in
/-- **Bullet 1 (`letterCrossCropDet_cert`):** certifies Stage 1 (`letterCrossCropDet idx`) against
`cropAtRing_of_parts` and `letterCrossCrop_of_rc`. -/
theorem letterCrossCropDet_cert (idx : Lemma107Idx) (hℓ : idx.ℓ = .crosscap)
    (hpre : Lemma107Pre wallBandStepD idx) :
    have hn : 10 ≤ idx.n := hpre.2.1
    have hs : 0 < idx.s := hpre.2.2.2.2.2.choose
    have hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s :=
      hpre.2.2.2.2.2.choose_spec.choose_spec.2.1
    have hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K := by
      have h := hpre.2.2.2.2.2.choose_spec.choose_spec.2.2.2.1
      rw [hℓ] at h
      simpa [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps,
        letterCross_blocks] using h
    Nonempty (LetterCrossCropCert idx hn hs hc_room hK) := by
  classical
  obtain ⟨hp5, hn, hS, hnoKp, hCyl, hs, hc, hP, hc_room, hr, hK0, hlink0, hgap, hgap_ge⟩ := hpre
  have hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K := by
    rw [hℓ] at hK0
    simpa [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps,
      letterCross_blocks] using hK0
  let blk : Fin ((BandKind.letter .crosscap).blocks * idx.r) → Fin idx.K :=
    fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩
  have hblk : StrictMono blk := fun a b hab => hab
  have hlink : IsRayLinkage idx.S idx.P (bandRayPairs (.letter .crosscap) idx.r blk) idx.L
      (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, hc⟩) := by
    rw [hℓ] at hlink0; rwa [surfaceWordPairs_crosscap_eq hK] at hlink0
  have hL_len : idx.L.length = ((BandKind.letter .crosscap).pairs idx.r).length := by
    have h1 := hlink.2.1.1
    rw [bandRayPairs] at h1; simpa using h1
  have hin : ∀ k i, (blk i).1 < (idx.gap k).1 := fun k i => by
    have h1 := hgap_ge k; rw [hℓ] at h1
    have hi : i.1 < 2 * idx.r := by simpa [letterCross_blocks] using i.2
    simp [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps] at h1
    change i.1 < (idx.gap k).1; wr_omega
  let G := idx.S.graph; let T := idx.T; let M := T.map
  let g_fin : Fin idx.s := ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt hn hc_room⟩
  let r0_fin : Fin idx.s := ⟨idx.c + 1, by
    have := bandStep_g_lt hn hc_room
    wr_omega⟩
  let F_g := T.fullTrace idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  let Γ_g := T.posTrace F_g
  have hFg_cyc : M.IsCycle F_g := T.fullTrace_isCycle idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  have hΓg_cyc : M.IsCycle Γ_g := (onDiskSide_or_onOuterSide_posTrace T idx.hR idx.hN g_fin).1
  obtain ⟨Ω_g, hΩ_labs, hΩ_cyc⟩ :=
    T.posTrace_fullTrace_verts_cyclicSublist idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  have hΩ_nd : Ω_g.Nodup := hΩ_cyc.nodup (T.orientedVerts_nodup idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin))
  have hΩ_track : ∀ v, v ∈ Ω_g ↔ v ∈ T.trackNodes Γ_g := fun v => by
    constructor
    · intro hv
      obtain ⟨c, hc, hlc⟩ := List.mem_map.mp (hΩ_labs ▸ List.mem_map_of_mem hv)
      exact ⟨c, hc, hlc⟩
    · rintro ⟨c, hc, hlc⟩
      obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp (hΩ_labs ▸ List.mem_map.mpr ⟨c, hc, hlc⟩)
      exact (Option.some.inj hu_eq) ▸ hu
  -- 1. Build concrete `rc` directly on P1's `cropOuterMapDet`, `cropInnerMapDet`, `compactSocietyDet`.
  let sideIn := lcSideMaskDet M.toMap Γ_g T.centerFlag
  let sideOut := lcSideMaskDet M.toMap Γ_g T.outerFlag
  have hsideIn : ∀ z : Fin M.F, sideIn.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_g T.centerFlag z :=
    lcSideMaskDet_getD_eq_one M.toMap Γ_g T.centerFlag
  have hsideOut : ∀ z : Fin M.F, sideOut.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_g T.outerFlag z :=
    lcSideMaskDet_getD_eq_one M.toMap Γ_g T.outerFlag
  have hsideIn_disk : ∀ z : Fin M.F, sideIn.getD z.1 0 = 1 ↔ T.onDiskSide Γ_g z := fun z =>
    (hsideIn z).trans ⟨fun h => h.symm, fun h => h.symm⟩
  have hsideOut_out : ∀ z : Fin M.F, sideOut.getD z.1 0 = 1 ↔ T.onOuterSide Γ_g z := fun z =>
    (hsideOut z).trans ⟨fun h => h.symm, fun h => h.symm⟩
  -- Outer annulus via `buildOuterAnnulus_det`.
  obtain ⟨out_det, hout_det_M, hout_det_outer, hout_det_hole, hout_det_cells⟩ :=
    buildOuterAnnulus_det T idx.hR hCyl idx.arcChoice idx.hN g_fin Ω_g hΩ_labs
  -- Inner society via `compactSocietyDet_eq_toSocietyEmbed` + `buildInnerSoc_of_parts`.
  let shrunkFlags := List.ofFn fun i : Fin idx.R.cells.length => (T.shrunkFace idx.arcChoice i).1
  let labCodes := List.ofFn fun z : Fin M.F => labCode (M.lab z)
  let vMask_g := innerSideVertMask G.n idx.R.cells shrunkFlags labCodes Ω_g sideIn
  let eMask_g := innerSideEdgeMask G.m idx.R.cells shrunkFlags sideIn
  have hvMask_iff : ∀ v < G.n, vMask_g.getD v 0 ≠ 0 ↔ v ∈ (T.innerSubgraph idx.arcChoice Γ_g).verts := by
    intro v hv
    have h := (innerSideVertMask_iff T idx.arcChoice hΩ_track hsideIn_disk).2 v hv
    simpa [vMask_g, shrunkFlags, labCodes, G] using h
  have heMask_iff : ∀ e < G.m, eMask_g.getD e 0 ≠ 0 ↔ e ∈ (T.innerSubgraph idx.arcChoice Γ_g).edges := by
    intro e he
    have h := (innerSideEdgeMask_iff T idx.arcChoice hsideIn_disk).2 e he
    simpa [eMask_g, shrunkFlags, G] using h
  have hIg_sub : (T.innerSubgraph idx.arcChoice Γ_g).IsSubgraphOf G :=
    (T.inner_outer_partition idx.hR hCyl idx.arcChoice hΓg_cyc
      (onDiskSide_or_onOuterSide_posTrace T idx.hR idx.hN g_fin).2.1).1
  have hΩ_in_Ig : ∀ v ∈ Ω_g, v ∈ (T.innerSubgraph idx.arcChoice Γ_g).verts := fun v hv =>
    Or.inl (Or.inl ((hΩ_track v).mp hv))
  let res_emb := (T.innerSubgraph idx.arcChoice Γ_g).toSocietyEmbed G hIg_sub Ω_g hΩ_nd hΩ_in_Ig
  have hcomp := compactSocietyDet_eq_toSocietyEmbed hIg_sub hΩ_nd hΩ_in_Ig hvMask_iff heMask_iff
  let φ_in_det := peelMapDetIso T.valid T.sphere hΓg_cyc T.centerFlag sideIn hsideIn
  have hD_S_eq : compactSocietyDet G vMask_g eMask_g Ω_g = res_emb.1 := hcomp.1
  let D_in : InnerSocData T idx.hR idx.arcChoice idx.hN g_fin Ω_g :=
    buildInnerSoc_of_parts T idx.hR hCyl idx.arcChoice idx.hN g_fin Ω_g hΩ_labs
      res_emb.1 res_emb.2.2.2.1 res_emb.2.1 res_emb.2.2.1.1 res_emb.2.2.1.2
      res_emb.2.2.2.2.1 res_emb.2.2.2.2.2.1 res_emb.2.2.2.2.2.2.1 res_emb.2.2.2.2.2.2.2
      hΓg_cyc φ_in_det.symm
  let IT := buildInnerTraced T idx.hR idx.arcChoice idx.hN g_fin D_in
  let rc := cropAtRing_of_parts T idx.hR hCyl idx.arcChoice idx.hN g_fin Ω_g
    hΩ_labs hΩ_cyc hΩ_nd hΩ_track out_det D_in IT
  have hrc_fields := cropAtRing_of_parts_fields T idx.hR hCyl idx.arcChoice idx.hN g_fin Ω_g
    hΩ_labs hΩ_cyc hΩ_nd hΩ_track out_det D_in IT
  -- 2. Unique last contact indices `bX0, bY0` via `lastIdxInMask_eq_unique` + `letterCrossCrop_of_rc`.
  let omMask := markListMask G.n Ω_g
  let radX : Fin idx.r → Path := fun j => idx.P (letterBlkX blk j)
  let radY : Fin idx.r → Path := fun j => idx.P (letterBlkY blk j)
  have hlast_orth : ∀ (Q : Path),
      T.IsOrthogonal idx.arcChoice hs (fun m => T.fullTrace idx.hR (idx.hN.grounded m) (idx.hN.avoids_center m)) idx.C Q →
      let b := lastIdxInMask omMask Q.verts
      ∃ hb_lt : b < Q.verts.length, Q.verts[b]'hb_lt ∈ rc.Ω_g ∧
        ∀ k (hk : k < Q.verts.length), b < k → Q.verts[k]'hk ∉ rc.Ω_g := by
    intro Q hQ
    obtain ⟨b_max, hb_lt, hb_Ω, _, hb_after, _⟩ :=
      cropOrthogonalRadialAtRing T idx.hR hCyl idx.arcChoice hs idx.hN g_fin (by dsimp [g_fin]; wr_omega) rc hQ
    have hb_last : ∀ k (hk : k < Q.verts.length), b_max < k → Q.verts[k]'hk ∉ rc.Ω_g :=
      fun k hk hgt => (hb_after k hk hgt).2
    have hv_lt : ∀ k (hk : k < Q.verts.length), Q.verts[k]'hk < G.n := fun k hk =>
      hQ.1.1.2.2.2.1 _ (List.getElem_mem hk)
    have hmask_iff : ∀ k (hk : k < Q.verts.length),
        omMask.getD (Q.verts[k]'hk) 0 ≠ 0 ↔ Q.verts[k]'hk ∈ rc.Ω_g := fun k hk =>
      markListMask_getD_ne_zero G.n Ω_g (hv_lt k hk)
    have heq : lastIdxInMask omMask Q.verts = b_max :=
      lastIdxInMask_eq_unique omMask Q.verts hb_lt ((hmask_iff b_max hb_lt).mpr hb_Ω)
        (fun k hk hgt => Classical.byContradiction fun hnz => hb_last k hk hgt ((hmask_iff k hk).mp hnz))
    refine ⟨heq.symm ▸ hb_lt, ?_, ?_⟩
    · simpa [heq] using hb_Ω
    · intro k hk hgt; exact hb_last k hk (heq ▸ hgt)
  let bX0 : Fin idx.r → ℕ := fun j => lastIdxInMask omMask (radX j).verts
  let bY0 : Fin idx.r → ℕ := fun j => lastIdxInMask omMask (radY j).verts
  have hbX0_spec := fun j => hlast_orth (radX j) (hP.1 _)
  have hbY0_spec := fun j => hlast_orth (radY j) (hP.1 _)
  obtain ⟨lcr⟩ := letterCrossCrop_of_rc T hS idx.hR hCyl idx.arcChoice hn hs idx.hN hc_room hr
    (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩) radX radY Fin.elim0 (fun k => idx.P (idx.gap k))
    (fun j => hP.1 _) (fun j => hP.1 _) (fun j => j.elim0) (fun k => hP.1 _)
    (letterCross_all_disj hP hblk hgap hin) (letterCross_all_cyc hP hblk hgap hin)
    idx.L (fun t : Fin (letterCrossSel blk).length => idx.P (letterCrossSel blk)[t])
    (letterCross_L_path hL_len hlink) (letterCross_L_disj' hL_len hlink) (fun _ => hP.1 _)
    (fun a b hab => hP.2.1 _ _ fun h => hab (Fin.ext ((List.Nodup.getElem_inj_iff (letterCrossSel_nodup blk hblk)).mp h)))
    (letterCross_cot hlink) (letterCross_P_in_crop hL_len hlink hblk) (letterCross_P_disj hlink)
    rc bX0 bY0
    (fun j => (hbX0_spec j).choose) (fun j => (hbY0_spec j).choose)
    (fun j => (hbX0_spec j).choose_spec.1) (fun j => (hbY0_spec j).choose_spec.1)
    (fun j => (hbX0_spec j).choose_spec.2) (fun j => (hbY0_spec j).choose_spec.2)
  -- 3. Now match every field of `letterCrossCropDet idx` against `(rc, lcr)`.
  let cr := letterCrossCropDet idx
  have hg_lt : idx.c + Wall.lemma106L idx.p + 1 < idx.s := g_fin.2
  have hr0_lt : idx.c + 1 < idx.s := r0_fin.2
  -- `rawFin = F_g`
  let chordT (k a b : ℕ) : ℕ :=
    if hk : k < idx.R.cells.length then
      if hc' : k = idx.R.center then 0 else ((T.cellData ⟨k, hk⟩ hc').chord a b).1
    else 0
  have hrawFin : lcFlagsFin M (traceCycleDet (if h : idx.c + Wall.lemma106L idx.p + 1 < idx.s then
      idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩ else ⟨[], []⟩)
      (lcIsNodeFn M G.n) (lcEdgeCellFn idx.R.cells G.m) chordT) = F_g := by
    rw [dite_eq_left hg_lt]
    exact traceCycleDet_eq_fullTrace T idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  -- `sideIn_raw = sideIn` and `sideOut_raw = sideOut`
  have hsideIn_raw : lcSideMaskDet M.toMap F_g T.centerFlag = sideIn := by
    apply List.ext_getElem (by simp [lcSideMaskDet, sideIn])
    intro i h1 h2
    have hi : i < M.F := by simpa [lcSideMaskDet] using h1
    simp only [lcSideMaskDet, sideIn, List.getElem_ofFn]
    have hiff : M.toMap.SameFaceSide F_g T.centerFlag ⟨i, hi⟩ ↔ M.toMap.SameFaceSide Γ_g T.centerFlag ⟨i, hi⟩ :=
      ⟨fun h => ((T.posTrace_sameFaceSide_iff F_g ⟨i, hi⟩ T.centerFlag).mpr h.symm).symm,
       fun h => ((T.posTrace_sameFaceSide_iff F_g ⟨i, hi⟩ T.centerFlag).mp h.symm).symm⟩
    simp [hiff]
  have hsideOut_raw : lcSideMaskDet M.toMap F_g T.outerFlag = sideOut := by
    apply List.ext_getElem (by simp [lcSideMaskDet, sideOut])
    intro i h1 h2
    have hi : i < M.F := by simpa [lcSideMaskDet] using h1
    simp only [lcSideMaskDet, sideOut, List.getElem_ofFn]
    have hiff : M.toMap.SameFaceSide F_g T.outerFlag ⟨i, hi⟩ ↔ M.toMap.SameFaceSide Γ_g T.outerFlag ⟨i, hi⟩ :=
      ⟨fun h => ((T.posTrace_sameFaceSide_iff F_g ⟨i, hi⟩ T.outerFlag).mpr h.symm).symm,
       fun h => ((T.posTrace_sameFaceSide_iff F_g ⟨i, hi⟩ T.outerFlag).mp h.symm).symm⟩
    simp [hiff]
  -- `Ω_raw` has the same vertices as `Ω_g`, so `omMask_raw = omMask` and `(bX0, bY0, x0, xLast, yFirst, yLast)` agree!
  let Ω_raw := F_g.map fun z => M.labN z.1 - 1
  have hFg_lab_some : ∀ z ∈ F_g, ∃ v, M.lab z = some v := fun z hz => by
    have hmem : z ∈ F_g := hz
    have hon : M.OnCycle Γ_g z := (T.posTrace_onCycle_iff F_g z).mpr ⟨z, hmem, M.toMap.sameEdge_refl z⟩
    obtain ⟨c, hc, hse⟩ := hon
    have hc_lab : ∃ v, M.lab c = some v := by
      have hm := List.mem_map_of_mem (f := M.lab) hc
      rw [hΩ_labs] at hm
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
      exact ⟨v, hv.symm⟩
    obtain ⟨v, hv⟩ := hc_lab
    rcases (M.toMap.sameEdge_iff T.valid.1).mp hse with rfl | rfl | rfl | rfl
    · exact ⟨v, hv⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hnext := hΓg_cyc.2.2.2 ⟨k, hk⟩
      have hm2 := List.mem_map_of_mem (f := M.lab) (List.getElem_mem (Nat.mod_lt (k + 1) hΓg_cyc.1))
      rw [hΩ_labs] at hm2
      obtain ⟨w, _, hw⟩ := List.mem_map.mp hm2
      exact ⟨w, (T.valid.lab_eq_of_sameVertex hnext).trans hw.symm⟩
    · exact ⟨v, ((T.valid.2.1 c).2).trans hv⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hnext := hΓg_cyc.2.2.2 ⟨k, hk⟩
      have hm2 := List.mem_map_of_mem (f := M.lab) (List.getElem_mem (Nat.mod_lt (k + 1) hΓg_cyc.1))
      rw [hΩ_labs] at hm2
      obtain ⟨w, _, hw⟩ := List.mem_map.mp hm2
      exact ⟨w, by rw [T.valid.1.t0_t2, (T.valid.2.1 _).2]; exact (T.valid.lab_eq_of_sameVertex hnext).trans hw.symm⟩
  have hΩ_raw_labs : F_g.map M.lab = Ω_raw.map some := by
    dsimp only [Ω_raw]; rw [List.map_map]
    apply List.map_congr_left; intro z hz
    obtain ⟨v, hv⟩ := hFg_lab_some z hz
    have hN := (labN_eq_succ_iff M (z := z)).mpr hv
    simp [Function.comp_apply, hv, hN]
  have hΩ_raw_eq : (T.IsPositivelyOriented F_g → Ω_raw = Ω_g) ∧
      (¬ T.IsPositivelyOriented F_g → Ω_g = (Ω_raw.rotate 1).reverse) := by
    constructor
    · intro hpos
      have h1 : Γ_g.map M.lab = F_g.map M.lab := by
        simp only [Γ_g, TracedMap.posTrace, ite_eq_left hpos]
        exact alignOrient_map_lab T.valid T.orient F_g
      have h2 : Ω_raw.map some = Ω_g.map some := hΩ_raw_labs.symm.trans (h1.symm.trans hΩ_labs)
      exact List.map_injective_iff.mpr (Option.some_injective ℕ) h2
    · intro hneg
      have h1 : Γ_g.map M.lab = (M.toMap.reverseCycle F_g).map M.lab := by
        simp only [Γ_g, TracedMap.posTrace, ite_eq_right hneg]
        exact reverseCycle_alignOrient_map_lab T.valid T.orient F_g
      have h2 : Ω_g.map some = (Ω_raw.rotate 1).reverse.map some :=
        hΩ_labs.symm.trans (h1.trans (reverseCycle_labs T.valid hFg_cyc hΩ_raw_labs))
      exact List.map_injective_iff.mpr (Option.some_injective ℕ) h2
  have hΩ_raw_mem : ∀ v, v ∈ Ω_raw ↔ v ∈ Ω_g := fun v => by
    by_cases hpos : T.IsPositivelyOriented F_g
    · rw [hΩ_raw_eq.1 hpos]
    · rw [hΩ_raw_eq.2 hpos, List.mem_reverse, List.mem_rotate]
  have homMask_eq : markListMask G.n Ω_raw = omMask := by
    unfold omMask markListMask
    apply List.map_congr_left; intro i _
    simp [hΩ_raw_mem i]
  -- Now prove orientation predicate `L_raw.idxOf xLast < L_raw.idxOf yFirst ↔ T.IsPositivelyOriented F_g`!
  have hradX_eq : ∀ j : Fin idx.r, (if h : j.1 < idx.K then idx.P ⟨j.1, h⟩ else ⟨[], []⟩) = radX j :=
    fun j => dite_eq_left (letterBlkX blk j).2
  have hradY_eq : ∀ j : Fin idx.r, (if h : idx.r + j.1 < idx.K then idx.P ⟨idx.r + j.1, h⟩ else ⟨[], []⟩) = radY j :=
    fun j => dite_eq_left (letterBlkY blk j).2
  have hmP_pos : 0 < idx.r := lcr.hmP_pos
  have hr_ge2 : 2 ≤ idx.r := by
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L idx.p
    have h2 : 8 * 1 * 10 ≤ wallBandStepD idx.p * idx.n :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (wall_lemma106A_pos idx.p)) hn)
        (Nat.mul_le_mul_right idx.n h1)
    wr_omega
  have hx0_eq : (radX ⟨0, hmP_pos⟩).verts.getD (bX0 ⟨0, hmP_pos⟩) 0 = lcr.x0_v := by
    rw [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbX0 ⟨0, hmP_pos⟩)), ← lcr.hx0_v]
  let xL_v := (radX ⟨idx.r - 1, by wr_omega⟩).verts[bX0 ⟨idx.r - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt (lcr.hbX0 ⟨idx.r - 1, by wr_omega⟩))
  let yF_v := (radY ⟨0, hmP_pos⟩).verts[bY0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (lcr.hbY0 ⟨0, hmP_pos⟩))
  let yL_v := (radY ⟨idx.r - 1, by wr_omega⟩).verts[bY0 ⟨idx.r - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt (lcr.hbY0 ⟨idx.r - 1, by wr_omega⟩))
  have hdir_iff : (Ω_raw.rotate (Ω_raw.idxOf lcr.x0_v)).idxOf xL_v <
      (Ω_raw.rotate (Ω_raw.idxOf lcr.x0_v)).idxOf yF_v ↔ T.IsPositivelyOriented F_g := by
    by_cases hpos : T.IsPositivelyOriented F_g
    · simp only [hpos, iff_true]
      rw [hΩ_raw_eq.1 hpos]
      exact lcr.hidx_xy.1
    · simp only [hpos, iff_false]
      have hrot_eq : Ω_raw.rotate (Ω_raw.idxOf lcr.x0_v) = Ω_g.reverse.rotate (Ω_g.reverse.idxOf lcr.x0_v) := by
        have hOg : Ω_g = (Ω_raw.rotate 1).reverse := hΩ_raw_eq.2 hpos
        have hrev : Ω_g.reverse = Ω_raw.rotate 1 := by rw [hOg, List.reverse_reverse]
        rw [hrev, List.rotate_rotate]
        have hnd_raw : Ω_raw.Nodup := by
          have := List.nodup_reverse.mpr hΩ_nd; rw [hrev] at this; exact List.nodup_rotate.mp this
        have hx0_mem : lcr.x0_v ∈ Ω_raw := (hΩ_raw_mem _).mpr (lcr.hx0_v ▸ lcr.hbX0_Ω ⟨0, hmP_pos⟩)
        have hidx1 : (Ω_raw.rotate 1).idxOf lcr.x0_v = (Ω_raw.idxOf lcr.x0_v + Ω_raw.length - 1) % Ω_raw.length := by
          have hLpos : 0 < Ω_raw.length := List.length_pos_of_mem hx0_mem
          have hix := List.idxOf_lt_length_iff.mpr hx0_mem
          have hget : (Ω_raw.rotate 1)[(Ω_raw.idxOf lcr.x0_v + Ω_raw.length - 1) % Ω_raw.length]'(by
              simp; exact Nat.mod_lt _ hLpos) = lcr.x0_v := by
            simp only [List.getElem_rotate]
            have hmod : ((Ω_raw.idxOf lcr.x0_v + Ω_raw.length - 1) % Ω_raw.length + 1) % Ω_raw.length =
                Ω_raw.idxOf lcr.x0_v := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : Ω_raw.idxOf lcr.x0_v + Ω_raw.length - 1 + 1 = Ω_raw.idxOf lcr.x0_v + Ω_raw.length := by wr_omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hix]
            simp only [hmod]; exact List.getElem_idxOf hix
          have hix1 : (Ω_raw.rotate 1).idxOf lcr.x0_v < (Ω_raw.rotate 1).length :=
            List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr hx0_mem)
          have hget_idx : (Ω_raw.rotate 1)[(Ω_raw.rotate 1).idxOf lcr.x0_v]'hix1 =
              (Ω_raw.rotate 1)[(Ω_raw.idxOf lcr.x0_v + Ω_raw.length - 1) % Ω_raw.length]'(by
                simp; exact Nat.mod_lt _ hLpos) :=
            (List.getElem_idxOf hix1).trans hget.symm
          exact ((List.nodup_rotate.mpr hnd_raw).getElem_inj_iff).mp hget_idx
        rw [hidx1, ← List.rotate_mod Ω_raw (1 + _)]
        have hLpos : 0 < Ω_raw.length := List.length_pos_of_mem hx0_mem
        have hix := List.idxOf_lt_length_iff.mpr hx0_mem
        have hmod2 : (1 + (Ω_raw.idxOf lcr.x0_v + Ω_raw.length - 1) % Ω_raw.length) % Ω_raw.length =
            Ω_raw.idxOf lcr.x0_v := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : 1 + (Ω_raw.idxOf lcr.x0_v + Ω_raw.length - 1) = Ω_raw.idxOf lcr.x0_v + Ω_raw.length := by wr_omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hix]
        rw [hmod2]
      rw [hrot_eq]
      have hxL_ne_x0 : xL_v ≠ lcr.x0_v := by
        intro heq
        have hdisj := letterCross_all_disj hP hblk hgap hin
          ⟨0, by simp; wr_omega⟩ ⟨idx.r - 1, by simp; wr_omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; wr_omega)
        have hm0 : lcr.x0_v ∈ (radX ⟨0, hmP_pos⟩).verts := lcr.hx0_v ▸ List.getElem_mem _
        have hm1 : xL_v ∈ (radX ⟨idx.r - 1, by wr_omega⟩).verts := List.getElem_mem _
        have hget0 : (List.ofFn radX ++ List.ofFn (Fin.elim0 : Fin 0 → Path) ++ List.ofFn radY ++
            List.ofFn fun k => idx.P (idx.gap k))[0]'(by simp; wr_omega) = radX ⟨0, hmP_pos⟩ := by
          rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
            List.getElem_append_left (by simp; wr_omega)]; simp
        have hget1 : (List.ofFn radX ++ List.ofFn (Fin.elim0 : Fin 0 → Path) ++ List.ofFn radY ++
            List.ofFn fun k => idx.P (idx.gap k))[idx.r - 1]'(by simp; wr_omega) = radX ⟨idx.r - 1, by wr_omega⟩ := by
          rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
            List.getElem_append_left (by simp; wr_omega)]; simp
        exact Set.disjoint_left.mp hdisj (by rw [Fin.getElem_fin, hget0]; exact hm0)
          (by rw [Fin.getElem_fin, hget1, ← heq]; exact hm1)
      have hyF_lt : (rc.Ω_g.rotate (rc.Ω_g.idxOf lcr.x0_v)).idxOf yF_v < Ω_g.length := by
        have h := lt_trans lcr.hidx_xy.2.1 lcr.hidx_xy.2.2
        rwa [List.length_rotate] at h
      exact idxOf_rotate_reverse_gt hΩ_nd (lcr.hx0_v ▸ lcr.hbX0_Ω ⟨0, hmP_pos⟩)
        (lcr.hbX0_Ω ⟨idx.r - 1, by wr_omega⟩) (lcr.hbY0_Ω ⟨0, hmP_pos⟩)
        lcr.hidx_xy.1 hyF_lt hxL_ne_x0
  -- Deduce `Γ_dir`, `Γ_g_fin`, and `cr.Ω_g = rc.Ω_g`!
  let Γ_dir := if T.IsPositivelyOriented F_g then F_g else M.toMap.reverseCycle F_g
  have hΓ_dir_align : ∀ (f_side : Fin M.F) (side : List ℕ),
      (∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_g f_side z) →
      alignCycleBySide M.toMap (alignCycleBySideDet M.toMap Γ_dir sideIn) side =
        M.toMap.alignCycleToSide Γ_g f_side := by
    intro f_side side hs_side
    obtain ⟨_, hsep_F, hcov_F⟩ := M.toMap.cycle_two_sides T.valid.1 T.sphere hFg_cyc
    have hsep_F' : ∀ g ∈ F_g, ¬ M.SameFaceSide F_g g (M.t2 g) := hsep_F
    have hcov_F' : ∀ f' : Fin M.F, ∀ g ∈ F_g, M.SameFaceSide F_g g f' ∨ M.SameFaceSide F_g (M.t2 g) f' :=
      fun f' g hg => (hcov_F g hg f').imp (fun h => h.symm) (fun h => h.symm)
    have halign_Γdir : M.toMap.alignCycleToSide Γ_dir T.centerFlag = M.toMap.alignCycleToSide Γ_g T.centerFlag := by
      dsimp only [Γ_dir, Γ_g, TracedMap.posTrace]
      by_cases hpos : T.IsPositivelyOriented F_g
      · simp only [hpos, ↓reduceIte]
        exact (alignCycleBySide_alignOrient T.valid.1 T.orient F_g T.centerFlag hsep_F' (hcov_F' T.centerFlag)).symm
      · simp only [hpos, ↓reduceIte]
        exact (alignCycleBySide_reverseAlignOrient T.valid.1 T.orient F_g T.centerFlag hsep_F' (hcov_F' T.centerFlag)).symm
    have hdet_eq : alignCycleBySideDet M.toMap Γ_dir sideIn = M.toMap.alignCycleToSide Γ_g T.centerFlag := by
      rw [← halign_Γdir]
      unfold alignCycleBySideDet Map.alignCycleToSide
      apply List.map_congr_left; intro c _
      have hs_dir : sideIn.getD c.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_dir T.centerFlag c := by
        rw [hsideIn c]
        dsimp only [Γ_dir, Γ_g, TracedMap.posTrace]
        by_cases hpos : T.IsPositivelyOriented F_g
        · simp only [hpos, ↓reduceIte]; exact alignOrient_sameFaceSide_iff T.orient F_g T.centerFlag c
        · simp only [hpos, ↓reduceIte]
          exact (reverseCycle_sameFaceSide_iff T.valid.1 _ _ _).trans
            ((alignOrient_sameFaceSide_iff T.orient F_g _ _).trans
              (reverseCycle_sameFaceSide_iff T.valid.1 F_g _ _).symm)
      by_cases hc : M.toMap.SameFaceSide Γ_dir T.centerFlag c
      · rw [ite_eq_left (hs_dir.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (hs_dir.mp h)), ite_eq_right hc]
    rw [hdet_eq]
    -- `alignCycleBySide M.toMap (alignCycleToSide Γ_g T.centerFlag) side = alignCycleToSide Γ_g f_side`
    have hside_eq : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔
        M.toMap.SameFaceSide (M.toMap.alignCycleToSide Γ_g T.centerFlag) f_side z := by
      intro z
      rw [hs_side z]
      exact (M.toMap.alignCycleToSide_sameFaceSide_iff Γ_g T.centerFlag f_side z).symm
    rw [alignCycleBySide_eq _ f_side side hside_eq]
    unfold Map.alignCycleToSide
    rw [List.map_map]
    apply List.map_congr_left; intro c hc
    dsimp only [Function.comp_apply]
    obtain ⟨_, hsep_g, hcov_g⟩ := M.toMap.cycle_two_sides T.valid.1 T.sphere hΓg_cyc
    have hsfs_al := fun z => M.toMap.alignCycleToSide_sameFaceSide_iff Γ_g T.centerFlag f_side z
    unfold Map.alignCycleToSide at hsfs_al
    simp only [hsfs_al]
    by_cases h1 : M.SameFaceSide Γ_g T.centerFlag c
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      rcases hcov_g c hc f_side with ha | hb
      · have hnot : ¬ M.SameFaceSide Γ_g f_side (M.t2 c) := fun h =>
          hsep_g c hc (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ha) h)
        rw [ite_eq_right hnot, ite_eq_left ha, T.valid.1.t2_t2]
      · have hnot : ¬ M.SameFaceSide Γ_g f_side c := fun h =>
          hsep_g c hc (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hb)
        rw [ite_eq_left hb, ite_eq_right hnot]
  have hΩ_det_eq : (alignCycleBySideDet M.toMap Γ_dir sideIn).map (fun z => M.labN z.1 - 1) = Ω_g := by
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
    have hsome : ((alignCycleBySideDet M.toMap Γ_dir sideIn).map (fun z => M.labN z.1 - 1)).map some =
        Ω_g.map some := by
      rw [← hlab_eq, List.map_map]
      apply List.map_congr_left; intro z hz
      have hm := List.mem_map_of_mem (f := M.lab) hz
      rw [hlab_eq] at hm
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
      have hN := (labN_eq_succ_iff M (z := z)).mpr hv.symm
      simp [Function.comp_apply, hv.symm, hN]
    exact List.map_injective_iff.mpr (Option.some_injective ℕ) hsome
  -- Unpack `cr := letterCrossCropDet idx` in one pass via `letterCrossCropDet_fields`.
  let F_r0 := T.fullTrace idx.hR (idx.hN.grounded r0_fin) (idx.hN.avoids_center r0_fin)
  have hrawR0 : lcFlagsFin M (traceCycleDet (if h : idx.c + 1 < idx.s then
      idx.C ⟨idx.c + 1, h⟩ else ⟨[], []⟩) (lcIsNodeFn M G.n) (lcEdgeCellFn idx.R.cells G.m) chordT) = F_r0 := by
    rw [dite_eq_left hr0_lt]
    exact traceCycleDet_eq_fullTrace T idx.hR (idx.hN.grounded r0_fin) (idx.hN.avoids_center r0_fin)
  let bX0L := List.ofFn bX0
  let bY0L := List.ofFn bY0
  have hbX0L : (List.range idx.r).map (fun j => lastIdxInMask (markListMask G.n Ω_raw)
      (if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩).verts) = bX0L := by
    apply List.ext_getElem (by simp [bX0L])
    intro j h1 _
    have hj : j < idx.r := by simpa using h1
    simp only [bX0L, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact congrArg₂ lastIdxInMask homMask_eq (congrArg Path.verts (hradX_eq ⟨j, hj⟩))
  have hbY0L : (List.range idx.r).map (fun j => lastIdxInMask (markListMask G.n Ω_raw)
      (if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩).verts) = bY0L := by
    apply List.ext_getElem (by simp [bY0L])
    intro j h1 _
    have hj : j < idx.r := by simpa using h1
    simp only [bY0L, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact congrArg₂ lastIdxInMask homMask_eq (congrArg Path.verts (hradY_eq ⟨j, hj⟩))
  have hbX0_get : ∀ j : Fin idx.r, bX0L.getD j.1 0 = bX0 j := fun j => by
    rw [List.getD_eq_getElem _ _ (by simp [bX0L, j.2])]; simp [bX0L]
  have hbY0_get : ∀ j : Fin idx.r, bY0L.getD j.1 0 = bY0 j := fun j => by
    rw [List.getD_eq_getElem _ _ (by simp [bY0L, j.2])]; simp [bY0L]
  have hx0_det : (if h : 0 < idx.K then idx.P ⟨0, h⟩ else ⟨[], []⟩).verts.getD (bX0L.getD 0 0) 0 = lcr.x0_v := by
    rw [hbX0_get ⟨0, hmP_pos⟩, hradX_eq ⟨0, hmP_pos⟩]; exact hx0_eq
  have hxLast_det : (if h : idx.r - 1 < idx.K then idx.P ⟨idx.r - 1, h⟩ else ⟨[], []⟩).verts.getD
      (bX0L.getD (idx.r - 1) 0) 0 = xL_v := by
    rw [hbX0_get ⟨idx.r - 1, by wr_omega⟩, hradX_eq ⟨idx.r - 1, by wr_omega⟩,
      List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbX0 ⟨idx.r - 1, by wr_omega⟩))]
  have hyFirst_det : (if h : idx.r + 0 < idx.K then idx.P ⟨idx.r + 0, h⟩ else ⟨[], []⟩).verts.getD
      (bY0L.getD 0 0) 0 = yF_v := by
    rw [hbY0_get ⟨0, hmP_pos⟩, hradY_eq ⟨0, hmP_pos⟩,
      List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbY0 ⟨0, hmP_pos⟩))]
  have hyLast_det : (if h : idx.r + (idx.r - 1) < idx.K then idx.P ⟨idx.r + (idx.r - 1), h⟩ else ⟨[], []⟩).verts.getD
      (bY0L.getD (idx.r - 1) 0) 0 = yL_v := by
    rw [hbY0_get ⟨idx.r - 1, by wr_omega⟩, hradY_eq ⟨idx.r - 1, by wr_omega⟩,
      List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbY0 ⟨idx.r - 1, by wr_omega⟩))]
  have hdir_det : (if let Ω_raw' := F_g.map fun z => M.labN z.1 - 1
      let L_raw := Ω_raw'.rotate (Ω_raw'.idxOf lcr.x0_v)
      L_raw.idxOf xL_v < L_raw.idxOf yF_v then F_g else M.toMap.reverseCycle F_g) = Γ_dir := by
    dsimp only [Γ_dir]
    by_cases hpos : T.IsPositivelyOriented F_g
    · rw [ite_eq_left (hdir_iff.mpr hpos), ite_eq_left hpos]
    · rw [ite_eq_right (fun h => hpos (hdir_iff.mp h)), ite_eq_right hpos]
  have hcr_eq := letterCrossCropDet_fields idx F_g F_r0 sideIn sideOut Ω_g bX0L bY0L
    lcr.x0_v xL_v yF_v yL_v Γ_dir
    hrawFin hrawR0 hsideIn_raw hsideOut_raw hbX0L hbY0L hx0_det hxLast_det hyFirst_det hyLast_det
    hdir_det hΩ_det_eq
  have hcr_Ω : cr.Ω_g = rc.Ω_g := by rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]; rfl
  have hcr_vMask : cr.vMask_g = vMask_g := by rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]
  have hcr_eMask : cr.eMask_g = eMask_g := by rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]
  have hcr_M_out : cr.M_out = rc.M_out := by
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]
    change cropOuterMapDet M (alignCycleBySideDet M.toMap Γ_dir sideIn) sideOut = out_det.M_out
    rw [hout_det_M, cropOuterMapDet, hΓ_dir_align T.outerFlag sideOut hsideOut]
  have hcr_outer_out : cr.outer_out = rc.outer_out.1 := by
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]; exact hout_det_outer.symm
  have hcr_hole_out : cr.hole_out = rc.hole_out.1 := by
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]
    dsimp only; rw [hΓ_dir_align T.outerFlag sideOut hsideOut]; exact hout_det_hole.symm
  have hcr_outerCells : cr.outerCells = rc.outerCells := by
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]; exact hout_det_cells.symm
  have hcr_S_g : cr.S_g = rc.S_g := by
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]; exact hD_S_eq
  have hcr_keptV : ∀ u < rc.S_g.graph.n, cr.keptV.getD u 0 = rc.emb.vEmb u := fun u hu => by
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]; exact hcomp.2.1 u hu
  have hcr_keptE : ∀ i < rc.S_g.graph.m, cr.keptE.getD i 0 = rc.emb.eEmb i := fun i hi => by
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]; exact hcomp.2.2.1 i hi
  have hcr_vInv : ∀ v < G.n, cr.vInv.getD v 0 = rc.vInv v := fun v hv => by
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]; exact hcomp.2.2.2.1 v hv
  have hcr_eInv : ∀ e < G.m, cr.eInv.getD e 0 = rc.eInv e := fun e he => by
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]; exact hcomp.2.2.2.2 e he
  have hXg_det : (cropBanksDet Ω_g lcr.x0_v xL_v yF_v yL_v).1 = lcr.X_g := lcr.hXg_eq.symm
  have hYg_det : (cropBanksDet Ω_g lcr.x0_v xL_v yF_v yL_v).2 = lcr.Y_g := lcr.hYg_eq.symm
  have hcr_X_g : cr.X_g = lcr.X_g := by
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]; exact hXg_det
  have hcr_Y_g : cr.Y_g = lcr.Y_g := by
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]; exact hYg_det
  have hcr_X_sub : cr.X_sub = lcr.X_g.map rc.vInv := by
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]
    dsimp only; rw [hXg_det]
    apply List.map_congr_left; intro v hv
    have hvΩ : v ∈ rc.Ω_g := List.mem_rotate.mp ((lcr.hXY_sub_LΩ.subset (List.mem_append_left _ hv)))
    exact hcomp.2.2.2.1 v (hIg_sub.1 v (hΩ_in_Ig v hvΩ))
  have hcr_Y_sub : cr.Y_sub = lcr.Y_g.map rc.vInv := by
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]
    dsimp only; rw [hYg_det]
    apply List.map_congr_left; intro v hv
    have hvΩ : v ∈ rc.Ω_g := List.mem_rotate.mp ((lcr.hXY_sub_LΩ.subset (List.mem_append_right _ hv)))
    exact hcomp.2.2.2.1 v (hIg_sub.1 v (hΩ_in_Ig v hvΩ))
  have hcr_P_crop : cr.P_crop =
      letterCropTx rc (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩) bX0 bY0 := by
    have hP_val : cr.P_crop = ⟨(List.range idx.r).map fun j =>
        cropLinkagePathDet (bX0L.getD j 0) (bY0L.getD j 0)
          (ascInvTable G.n (ascCompactList G.n vMask_g))
          (ascInvTable G.m (ascCompactList G.m eMask_g))
          (idx.L.getD j ⟨[], []⟩)⟩ := by
      rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]
    rw [hP_val]
    unfold letterCropTx letterCropPath
    apply congrArg Transaction.mk
    apply List.ext_getElem (by simp)
    intro j h1 _
    have hj : j < idx.r := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [hbX0_get ⟨j, hj⟩, hbY0_get ⟨j, hj⟩]
    have hspec_j := (letterCross_L_spec hlink ⟨j, hj⟩).1
    have hcp_j := (lcr.hcrop_P ⟨j, hj⟩).1
    exact cropLinkagePathDet_eq rc.emb hcomp.2.2.2.1 hcomp.2.2.2.2 hspec_j (by wr_omega) (by wr_omega)
  -- `cr.mCI0` via `pullVertMask_closedInner_iff`!
  have hcr_mCI0_spec : cr.mCI0.length = rc.S_g.graph.n ∧
      ∀ u < rc.S_g.graph.n, cr.mCI0.getD u 0 ≠ 0 ↔
        u ∈ (rc.T_g.innerSubgraph rc.arcChoice_g (rc.T_g.fullTrace rc.hR_g
          ((letterBandRings_isNest hn hc_room rc).grounded ⟨0, by simp [Wall.lemma106L]⟩)
          ((letterBandRings_isNest hn hc_room rc).avoids_center ⟨0, by simp [Wall.lemma106L]⟩))).verts ∨
        u ∈ (letterBandRings hn hc_room rc ⟨0, by simp [Wall.lemma106L]⟩).verts := by
    let sideInR0 := lcSideMaskDet M.toMap F_r0 T.centerFlag
    have hsideR0_disk : ∀ z : Fin M.F, sideInR0.getD z.1 0 = 1 ↔ T.onDiskSide F_r0 z := fun z =>
      (lcSideMaskDet_getD_eq_one M.toMap F_r0 T.centerFlag z).trans ⟨fun h => h.symm, fun h => h.symm⟩
    let Ω_r0 := (alignCycleBySideDet M.toMap F_r0 sideInR0).map fun z => M.labN z.1 - 1
    have hΩr0_track : ∀ v, v ∈ Ω_r0 ↔ v ∈ T.trackNodes F_r0 := by
      have hFr0_lab : ∀ z ∈ F_r0, ∃ v, M.lab z = some v := fun z hz => by
        obtain ⟨Ω0, hΩ0_labs, _⟩ := T.posTrace_fullTrace_verts_cyclicSublist idx.hR (idx.hN.grounded r0_fin) (idx.hN.avoids_center r0_fin)
        have hpos_on := (T.posTrace_onCycle_iff F_r0 z).mpr ⟨z, hz, M.toMap.sameEdge_refl z⟩
        obtain ⟨c, hc, hse⟩ := hpos_on
        have hΓ0_cyc : M.IsCycle (T.posTrace F_r0) := (onDiskSide_or_onOuterSide_posTrace T idx.hR idx.hN r0_fin).1
        have hmem_lab : ∀ d ∈ T.posTrace F_r0, ∃ v, M.lab d = some v := fun d hd => by
          have hm := List.mem_map_of_mem (f := M.lab) hd; rw [hΩ0_labs] at hm
          obtain ⟨v, _, hv⟩ := List.mem_map.mp hm; exact ⟨v, hv.symm⟩
        obtain ⟨v, hv⟩ := hmem_lab c hc
        rcases (M.toMap.sameEdge_iff T.valid.1).mp hse with rfl | rfl | rfl | rfl
        · exact ⟨v, hv⟩
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
          obtain ⟨w, hw⟩ := hmem_lab _ (List.getElem_mem (Nat.mod_lt (k + 1) hΓ0_cyc.1))
          exact ⟨w, (T.valid.lab_eq_of_sameVertex (hΓ0_cyc.2.2.2 ⟨k, hk⟩)).trans hw⟩
        · exact ⟨v, ((T.valid.2.1 c).2).trans hv⟩
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
          obtain ⟨w, hw⟩ := hmem_lab _ (List.getElem_mem (Nat.mod_lt (k + 1) hΓ0_cyc.1))
          exact ⟨w, by rw [T.valid.1.t0_t2, (T.valid.2.1 _).2]; exact (T.valid.lab_eq_of_sameVertex (hΓ0_cyc.2.2.2 ⟨k, hk⟩)).trans hw⟩
      intro v; simp only [Ω_r0, alignCycleBySideDet, List.mem_map, TracedMap.trackNodes, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, ⟨z, hz, rfl⟩, hvw⟩
        obtain ⟨u, hu⟩ := hFr0_lab z hz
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
        (innerSideVertMask G.n idx.R.cells shrunkFlags labCodes Ω_r0 sideInR0).getD v 0 ≠ 0 ↔
        v ∈ (T.innerSubgraph idx.arcChoice F_r0).verts := fun v hv => by
      simpa [shrunkFlags, labCodes, G] using (innerSideVertMask_iff T idx.arcChoice hΩr0_track hsideR0_disk).2 v hv
    have hkeptV_len : (ascCompactList G.n vMask_g).length = rc.S_g.graph.n := by
      rw [ascCompactList_eq_finset_sort G.n vMask_g (T.innerSubgraph idx.arcChoice Γ_g).verts hvMask_iff,
        Finset.length_sort]
      change _ = (((Finset.range G.n).filter (· ∈ (T.innerSubgraph idx.arcChoice Γ_g).verts)).sort (· ≤ ·)).length
      rw [Finset.length_sort]
    let r0_sub : Fin g_fin.1 := ⟨idx.c + 1, by
      dsimp only [g_fin]
      have hLpos : 0 < Wall.lemma106L idx.p := by simp [Wall.lemma106L]
      wr_omega⟩
    have hpm := pullVertMask_closedInner_iff T idx.hR hCyl idx.arcChoice idx.hN g_fin rc r0_sub
      hkeptV_len hcomp.2.1 hinV_r0
    rw [show cr = letterCrossCropDet idx from rfl, hcr_eq]
    dsimp only; rw [dite_eq_left hr0_lt]
    exact ⟨hpm.1, fun u hu => (hpm.2 u hu).trans Iff.rfl⟩
  exact ⟨{
    rc := rc
    hM_out_node := hrc_fields.2.2.2.2.2.2.1
    hrings := hrc_fields.2.2.2.2.2.2.2
    bX0 := bX0, bY0 := bY0, lcr := lcr
    hg_eq := by rw [hcr_eq]
    hΩ_eq := hcr_Ω
    hM_out_eq := hcr_M_out
    houter_out_eq := hcr_outer_out
    hhole_out_eq := hcr_hole_out
    houterCells_eq := hcr_outerCells
    hS_g_eq := hcr_S_g
    hkeptV_getD := hcr_keptV
    hkeptE_getD := hcr_keptE
    hvInv_getD := hcr_vInv
    heInv_getD := hcr_eInv
    hvMask_len := by rw [show letterCrossCropDet idx = cr from rfl, hcr_vMask]; exact markListMask_length G.n _
    hvMask_iff := fun v hv => by rw [show letterCrossCropDet idx = cr from rfl, hcr_vMask]; exact hvMask_iff v hv
    heMask_len := by rw [show letterCrossCropDet idx = cr from rfl, hcr_eMask]; exact markListMask_length G.m _
    heMask_iff := fun e he => by rw [show letterCrossCropDet idx = cr from rfl, hcr_eMask]; exact heMask_iff e he
    hbX0_eq := fun j => by rw [hcr_eq]; exact hbX0_get j
    hbY0_eq := fun j => by rw [hcr_eq]; exact hbY0_get j
    hX_g_eq := hcr_X_g
    hY_g_eq := hcr_Y_g
    hX_sub_eq := hcr_X_sub
    hY_sub_eq := hcr_Y_sub
    hP_crop_eq := hcr_P_crop
    hmCI0_len := hcr_mCI0_spec.1
    hmCI0_iff := hcr_mCI0_spec.2
  }⟩

end

end MinorDecomp
