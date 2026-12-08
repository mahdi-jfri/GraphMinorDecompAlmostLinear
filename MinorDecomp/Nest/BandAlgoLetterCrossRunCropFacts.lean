/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
public import MinorDecomp.Nest.BandAlgoLetterCrossCertCrop
import all MinorDecomp.Nest.BandAlgoLetterKindLemmas
import all MinorDecomp.Nest.BandAlgoLetterCrossCertCrop
import all MinorDecomp.Nest.BandAlgoLetterHandleCertAnnulus
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Pure Facts for Crosscap Lemma 10.7 (`BandAlgoLetterCrossRunCropFacts`)

Extracts the bundled pure preconditions `LcRunCropFacts idx` from `Lemma107Pre wallBandStepD idx`
(via `letterCrossCropDet_cert`), using single-pass structural unpacking of `letterCrossCropDet`
so downstream `lcRunCrop` proofs never unfold `letterCrossCropDet`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-- All pure mathematical facts about `idx` and `letterCrossCropDet idx` needed to verify the 10
calls of `lcRunCrop` (derived once from `letterCrossCropDet_cert`). -/
structure LcRunCropFacts (idx : Lemma107Idx) : Prop where
  hp5 : 5 ≤ idx.p
  hn10 : 10 ≤ idx.n
  hs : 0 < idx.s
  hr_pos : 0 < idx.r
  hg_lt : idx.c + Wall.lemma106L idx.p + 1 < idx.s
  hr0_lt : idx.c + 1 < idx.s
  h2r_le_K : 2 * idx.r ≤ idx.K
  hL_len : idx.L.length = idx.r
  hM_val : idx.T.map.IsValid
  hM_chi : idx.T.map.eulerChar = 2
  hR_pos : 0 < idx.R.cells.length
  hCg_edges : (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩).edges.length =
    (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩).verts.length
  hCg_verts_lt : ∀ v ∈ (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩).verts, v < idx.S.graph.n
  hCg_edges_lt : ∀ e ∈ (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩).edges, e < idx.S.graph.m
  hCr0_edges : (idx.C ⟨idx.c + 1, hr0_lt⟩).edges.length =
    (idx.C ⟨idx.c + 1, hr0_lt⟩).verts.length
  hCr0_verts_lt : ∀ v ∈ (idx.C ⟨idx.c + 1, hr0_lt⟩).verts, v < idx.S.graph.n
  hCr0_edges_lt : ∀ e ∈ (idx.C ⟨idx.c + 1, hr0_lt⟩).edges, e < idx.S.graph.m
  hRays_lt : ∀ k : Fin idx.K, ∀ v ∈ (idx.P k).verts, v < idx.S.graph.n
  hPorts_lt : ∀ v ∈ (idx.R.cells.map Cell.ports).flatten, v < idx.S.graph.n
  hShrunk_lt : ∀ u ∈ (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1),
    u < idx.T.map.F
  hRawG_eq :
    let cr := letterCrossCropDet idx
    let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩)
      (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩)
    let F_r0 := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + 1, hr0_lt⟩)
      (idx.hN.avoids_center ⟨idx.c + 1, hr0_lt⟩)
    let Ω_raw := F_g.map fun z => idx.T.map.labN z.1 - 1
    let sideIn := lcSideMaskDet idx.T.map.toMap F_g idx.T.centerFlag
    let Γ_dir := lcOrientDir idx.T.map F_g Ω_raw cr.x0 cr.xLast cr.yFirst
    let Γ_g_fin := alignCycleBySideDet idx.T.map.toMap Γ_dir sideIn
    let sideInR0 := lcSideMaskDet idx.T.map.toMap F_r0 idx.T.centerFlag
    let Ω_r0 := (alignCycleBySideDet idx.T.map.toMap F_r0 sideInR0).map fun z => idx.T.map.labN z.1 - 1
    let shrunkFlags := List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1
    idx.T.map.toMap.IsCycle F_g ∧
    idx.T.map.toMap.IsCycle Γ_g_fin ∧
    0 < Γ_g_fin.length ∧
    cr.Γ_gFlags = Γ_g_fin.map Fin.val ∧
    cr.Ω_g = Γ_g_fin.map (fun z => idx.T.map.labN z.1 - 1) ∧
    cr.sideIn_g = sideIn ∧
    cr.sideOut_g = lcSideMaskDet idx.T.map.toMap Γ_g_fin idx.T.outerFlag ∧
    cr.vMask_g = innerSideVertMask idx.S.graph.n idx.R.cells shrunkFlags (lcLabCodes idx.T.map) cr.Ω_g sideIn ∧
    cr.eMask_g = innerSideEdgeMask idx.S.graph.m idx.R.cells shrunkFlags sideIn ∧
    cr.mCI0Old = closedInnerVertMask idx.S.graph.n
      (innerSideVertMask idx.S.graph.n idx.R.cells shrunkFlags (lcLabCodes idx.T.map) Ω_r0 sideInR0)
      (idx.C ⟨idx.c + 1, hr0_lt⟩).verts ∧
    cr.M_out = cropOuterMapDet idx.T.map Γ_g_fin cr.sideOut_g ∧
    cr.outerCells = cropOuterCellsDet idx.R.cells shrunkFlags idx.T.map.toMap cr.sideOut_g ∧
    cr.S_g = compactSocietyDet idx.S.graph cr.vMask_g cr.eMask_g cr.Ω_g ∧
    cr.keptV = ascCompactList idx.S.graph.n cr.vMask_g ∧
    cr.keptE = ascCompactList idx.S.graph.m cr.eMask_g ∧
    cr.mCI0 = pullVertMask cr.keptV cr.mCI0Old ∧
    cr.X_sub = (cropBanksDet cr.Ω_g cr.x0 cr.xLast cr.yFirst cr.yLast).1.map cr.keptV.idxOf ∧
    cr.Y_sub = (cropBanksDet cr.Ω_g cr.x0 cr.xLast cr.yFirst cr.yLast).2.map cr.keptV.idxOf ∧
    cr.bX0 = (List.range idx.r).map (fun j =>
      lastIdxInMask (markListMask idx.S.graph.n Ω_raw)
        (if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩).verts) ∧
    cr.bY0 = (List.range idx.r).map (fun j =>
      lastIdxInMask (markListMask idx.S.graph.n Ω_raw)
        (if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩).verts) ∧
    (∀ j (hj : j < idx.r),
      cr.bX0.getD j 0 < (idx.P ⟨j, by wr_omega⟩).verts.length ∧
      cr.bY0.getD j 0 < (idx.P ⟨idx.r + j, by wr_omega⟩).verts.length) ∧
    cr.x0 = (idx.P ⟨0, by wr_omega⟩).verts.getD (cr.bX0.getD 0 0) 0 ∧
    cr.xLast = (idx.P ⟨idx.r - 1, by wr_omega⟩).verts.getD (cr.bX0.getD (idx.r - 1) 0) 0 ∧
    cr.yFirst = (idx.P ⟨idx.r, by wr_omega⟩).verts.getD (cr.bY0.getD 0 0) 0 ∧
    cr.yLast = (idx.P ⟨idx.r + (idx.r - 1), by wr_omega⟩).verts.getD (cr.bY0.getD (idx.r - 1) 0) 0 ∧
    cr.sideOut_g.getD idx.T.outerFlag.1 0 = 1 ∧
    cr.outer_out = (oldToNewTable idx.T.map.toMap cr.sideOut_g).getD idx.T.outerFlag.1 0 ∧
    cr.hole_out = (oldToNewTable idx.T.map.toMap cr.sideOut_g).getD
      (let z0 := cr.Γ_gFlags.getD 0 0; if cr.sideOut_g.getD z0 0 = 1 then idx.T.map.t2N z0 else z0) 0 ∧
    (∀ e ∈ cr.keptE, ∃ h : e < idx.S.graph.m,
      (idx.S.graph.edge ⟨e, h⟩).1 < idx.S.graph.n ∧ (idx.S.graph.edge ⟨e, h⟩).2 < idx.S.graph.n ∧
      cr.vMask_g.getD (idx.S.graph.edge ⟨e, h⟩).1 0 ≠ 0 ∧
      cr.vMask_g.getD (idx.S.graph.edge ⟨e, h⟩).2 0 ≠ 0) ∧
    (∀ v ∈ cr.Ω_g, v < idx.S.graph.n ∧ cr.vMask_g.getD v 0 ≠ 0) ∧
    (let L := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)
     L.idxOf cr.xLast < L.idxOf cr.yFirst ∧ L.idxOf cr.yFirst < L.idxOf cr.yLast ∧
     L.idxOf cr.yLast < L.length) ∧
    (∀ v ∈ (idx.C ⟨idx.c + 1, hr0_lt⟩).verts, v < idx.S.graph.n ∧ cr.vMask_g.getD v 0 ≠ 0) ∧
    (∀ j < idx.r,
      let Q := idx.L.getD j ⟨[], []⟩
      let ba := cr.bX0.getD j 0
      let bb := cr.bY0.getD j 0
      Q.edges.length + 1 = Q.verts.length ∧ ba + bb + 1 < Q.verts.length ∧
      (∀ v ∈ Q.verts, v < idx.S.graph.n) ∧ (∀ e ∈ Q.edges, e < idx.S.graph.m) ∧
      (∀ v ∈ (Q.verts.drop ba).take (Q.verts.length - bb - ba), cr.vMask_g.getD v 0 ≠ 0) ∧
      (∀ e ∈ (Q.edges.drop ba).take (Q.verts.length - bb - ba - 1), cr.eMask_g.getD e 0 ≠ 0))
  hCyl : idx.R.IsCylindrical
  hInvCrop :
    let cr := letterCrossCropDet idx
    cr.vInv = ascInvTable idx.S.graph.n cr.keptV ∧
    cr.eInv = ascInvTable idx.S.graph.m cr.keptE ∧
    cr.P_crop = ⟨(List.range idx.r).map fun j =>
      cropLinkagePathDet (cr.bX0.getD j 0) (cr.bY0.getD j 0) cr.vInv cr.eInv (idx.L.getD j ⟨[], []⟩)⟩

private theorem idxOf_fin_map_val {n : ℕ} (l : List (Fin n)) (a : Fin n) :
    (l.map Fin.val).idxOf a.1 = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b tl ih =>
    by_cases h : b = a
    · subst h; simp
    · have h' : b.1 ≠ a.1 := fun e => h (Fin.ext e)
      simp [h, h', ih]

/-- Single-pass structural equation for `letterCrossCropDet idx`, avoiding repeated zeta-expansion. -/
private theorem lcRunCrop_det_unpack (idx : Lemma107Idx)
    (F_g F_r0 : List (Fin idx.T.map.F)) (hr0 : idx.c + 1 < idx.s)
    (hrawG : lcFlagsFin idx.T.map (traceCycleDet
        (if h : idx.c + Wall.lemma106L idx.p + 1 < idx.s then
          idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩ else ⟨[], []⟩)
        (lcIsNodeFn idx.T.map idx.S.graph.n) (lcEdgeCellFn idx.R.cells idx.S.graph.m)
        (fun k a b => if hk : k < idx.R.cells.length then
          if hc : k = idx.R.center then 0 else ((idx.T.cellData ⟨k, hk⟩ hc).chord a b).1 else 0)) = F_g)
    (hrawR0 : lcFlagsFin idx.T.map (traceCycleDet
        (if h : idx.c + 1 < idx.s then idx.C ⟨idx.c + 1, h⟩ else ⟨[], []⟩)
        (lcIsNodeFn idx.T.map idx.S.graph.n) (lcEdgeCellFn idx.R.cells idx.S.graph.m)
        (fun k a b => if hk : k < idx.R.cells.length then
          if hc : k = idx.R.center then 0 else ((idx.T.cellData ⟨k, hk⟩ hc).chord a b).1 else 0)) = F_r0) :
    let G := idx.S.graph
    let M := idx.T.map
    let Ω_raw := F_g.map fun z => M.labN z.1 - 1
    let sideIn := lcSideMaskDet M.toMap F_g idx.T.centerFlag
    let sideOut := lcSideMaskDet M.toMap F_g idx.T.outerFlag
    let omMask := markListMask G.n Ω_raw
    let radX (j : ℕ) : Path := if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩
    let radY (j : ℕ) : Path := if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩
    let bX0 := (List.range idx.r).map fun j => lastIdxInMask omMask (radX j).verts
    let bY0 := (List.range idx.r).map fun j => lastIdxInMask omMask (radY j).verts
    let x0 := (radX 0).verts.getD (bX0.getD 0 0) 0
    let xLast := (radX (idx.r - 1)).verts.getD (bX0.getD (idx.r - 1) 0) 0
    let yFirst := (radY 0).verts.getD (bY0.getD 0 0) 0
    let yLast := (radY (idx.r - 1)).verts.getD (bY0.getD (idx.r - 1) 0) 0
    let Γ_dir := lcOrientDir M F_g Ω_raw x0 xLast yFirst
    let Γ_g_fin := alignCycleBySideDet M.toMap Γ_dir sideIn
    let Ω_g := Γ_g_fin.map fun z => M.labN z.1 - 1
    let shrunkFlags := List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1
    let vMask_g := innerSideVertMask G.n idx.R.cells shrunkFlags (lcLabCodes M) Ω_g sideIn
    let eMask_g := innerSideEdgeMask G.m idx.R.cells shrunkFlags sideIn
    let sideInR0 := lcSideMaskDet M.toMap F_r0 idx.T.centerFlag
    let Ω_r0 := (alignCycleBySideDet M.toMap F_r0 sideInR0).map fun z => M.labN z.1 - 1
    let mCI0Old := closedInnerVertMask G.n
      (innerSideVertMask G.n idx.R.cells shrunkFlags (lcLabCodes M) Ω_r0 sideInR0) (idx.C ⟨idx.c + 1, hr0⟩).verts
    let keptV := ascCompactList G.n vMask_g
    let keptE := ascCompactList G.m eMask_g
    let vInv := ascInvTable G.n keptV
    let eInv := ascInvTable G.m keptE
    let banks := cropBanksDet Ω_g x0 xLast yFirst yLast
    letterCrossCropDet idx = {
      g := idx.c + Wall.lemma106L idx.p + 1
      Γ_gFlags := Γ_g_fin.map Fin.val, Ω_g := Ω_g
      sideIn_g := sideIn, sideOut_g := sideOut
      vMask_g := vMask_g, eMask_g := eMask_g, mCI0Old := mCI0Old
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
      mCI0 := pullVertMask keptV mCI0Old
    } := by
  subst hrawG hrawR0
  dsimp only [letterCrossCropDet, lcOrientDir, lcLabCodes]
  rw [dite_eq_left hr0]

private lemma lcRunCrop_bank_order (idx : Lemma107Idx)
    (hn10 : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (h2r : 2 * idx.r ≤ idx.K) (hr2 : 2 ≤ idx.r)
    (cc : LetterCrossCropCert idx hn10 hs hc_room hK)
    (cr : LetterCrossCropDet)
    (hcr_Ω : cr.Ω_g = cc.rc.Ω_g)
    (hbX0 : ∀ j : Fin idx.r, cr.bX0.getD j.1 0 = cc.bX0 j)
    (hbY0 : ∀ j : Fin idx.r, cr.bY0.getD j.1 0 = cc.bY0 j)
    (hx0 : cr.x0 = (idx.P ⟨0, by wr_omega⟩).verts.getD (cr.bX0.getD 0 0) 0)
    (hxL : cr.xLast = (idx.P ⟨idx.r - 1, by wr_omega⟩).verts.getD (cr.bX0.getD (idx.r - 1) 0) 0)
    (hyF : cr.yFirst = (idx.P ⟨idx.r, by wr_omega⟩).verts.getD (cr.bY0.getD 0 0) 0)
    (hyL : cr.yLast = (idx.P ⟨idx.r + (idx.r - 1), by wr_omega⟩).verts.getD (cr.bY0.getD (idx.r - 1) 0) 0) :
    let L := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)
    L.idxOf cr.xLast < L.idxOf cr.yFirst ∧ L.idxOf cr.yFirst < L.idxOf cr.yLast ∧
    L.idxOf cr.yLast < L.length := by
  have hr_pos : 0 < idx.r := by wr_omega
  let blk : Fin ((BandKind.letter .crosscap).blocks * idx.r) → Fin idx.K :=
    fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩
  have hfin0 : (⟨0, by wr_omega⟩ : Fin idx.K) = letterBlkX blk ⟨0, hr_pos⟩ :=
    Fin.ext (by simp [letterBlkX, blk])
  have hfin1 : (⟨idx.r - 1, by wr_omega⟩ : Fin idx.K) = letterBlkX blk ⟨idx.r - 1, by wr_omega⟩ :=
    Fin.ext (by simp [letterBlkX, blk])
  have hfin2 : (⟨idx.r, by wr_omega⟩ : Fin idx.K) = letterBlkY blk ⟨0, hr_pos⟩ :=
    Fin.ext (by simp [letterBlkY, blk])
  have hfin3 : (⟨idx.r + (idx.r - 1), by wr_omega⟩ : Fin idx.K) = letterBlkY blk ⟨idx.r - 1, by wr_omega⟩ :=
    Fin.ext (by simp [letterBlkY, blk])
  have hx0_eq : cr.x0 = cc.lcr.x0_v := by
    rw [hx0, cc.lcr.hx0_v, hbX0 ⟨0, hr_pos⟩, hfin0]
    exact List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (cc.lcr.hbX0 ⟨0, hr_pos⟩))
  have hxL_eq : cr.xLast = (idx.P (letterBlkX blk ⟨idx.r - 1, by wr_omega⟩)).verts[cc.bX0 ⟨idx.r - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt (cc.lcr.hbX0 ⟨idx.r - 1, by wr_omega⟩)) := by
    rw [hxL, hbX0 ⟨idx.r - 1, by wr_omega⟩, hfin1]
    exact List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (cc.lcr.hbX0 ⟨idx.r - 1, by wr_omega⟩))
  have hyF_eq : cr.yFirst = (idx.P (letterBlkY blk ⟨0, hr_pos⟩)).verts[cc.bY0 ⟨0, hr_pos⟩]'(Nat.lt_of_succ_lt (cc.lcr.hbY0 ⟨0, hr_pos⟩)) := by
    rw [hyF, hbY0 ⟨0, hr_pos⟩, hfin2]
    exact List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (cc.lcr.hbY0 ⟨0, hr_pos⟩))
  have hyL_eq : cr.yLast = (idx.P (letterBlkY blk ⟨idx.r - 1, by wr_omega⟩)).verts[cc.bY0 ⟨idx.r - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt (cc.lcr.hbY0 ⟨idx.r - 1, by wr_omega⟩)) := by
    rw [hyL, hbY0 ⟨idx.r - 1, by wr_omega⟩, hfin3]
    exact List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (cc.lcr.hbY0 ⟨idx.r - 1, by wr_omega⟩))
  dsimp only
  rw [hcr_Ω, hx0_eq, hxL_eq, hyF_eq, hyL_eq]
  exact cc.lcr.hidx_xy

private lemma lcRunCrop_path_in_mask (idx : Lemma107Idx)
    (hn10 : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn10 hs hc_room hK)
    (cr : LetterCrossCropDet)
    (hcr_S_g : cr.S_g = compactSocietyDet idx.S.graph cr.vMask_g cr.eMask_g cr.Ω_g)
    (hcr_keptV : cr.keptV = ascCompactList idx.S.graph.n cr.vMask_g)
    (hcr_keptE : cr.keptE = ascCompactList idx.S.graph.m cr.eMask_g)
    (hS_g_rc : cr.S_g = cc.rc.S_g)
    (hkeptV_getD : ∀ u < cc.rc.S_g.graph.n, cr.keptV.getD u 0 = cc.rc.emb.vEmb u)
    (hkeptE_getD : ∀ u < cc.rc.S_g.graph.m, cr.keptE.getD u 0 = cc.rc.emb.eEmb u)
    (hbX0 : ∀ j : Fin idx.r, cr.bX0.getD j.1 0 = cc.bX0 j)
    (hbY0 : ∀ j : Fin idx.r, cr.bY0.getD j.1 0 = cc.bY0 j)
    {j : ℕ} (hj : j < idx.r)
    (hQ_path : (idx.L.getD j ⟨[], []⟩).IsPathIn idx.S.graph {v | v < idx.S.graph.n} {e | e < idx.S.graph.m}) :
    let Q := idx.L.getD j ⟨[], []⟩
    let ba := cr.bX0.getD j 0
    let bb := cr.bY0.getD j 0
    Q.edges.length + 1 = Q.verts.length ∧ ba + bb + 1 < Q.verts.length ∧
    (∀ v ∈ Q.verts, v < idx.S.graph.n) ∧ (∀ e ∈ Q.edges, e < idx.S.graph.m) ∧
    (∀ v ∈ (Q.verts.drop ba).take (Q.verts.length - bb - ba), cr.vMask_g.getD v 0 ≠ 0) ∧
    (∀ e ∈ (Q.edges.drop ba).take (Q.verts.length - bb - ba - 1), cr.eMask_g.getD e 0 ≠ 0) := by
  dsimp only
  rw [hbX0 ⟨j, hj⟩, hbY0 ⟨j, hj⟩]
  have hQ_E : (idx.L.getD j ⟨[], []⟩).edges.length + 1 = (idx.L.getD j ⟨[], []⟩).verts.length :=
    hQ_path.2.2.1
  obtain ⟨hsub_len, _, _, hQsub_path, _, _, _, hpush⟩ := cc.lcr.hcrop_P ⟨j, hj⟩
  have hkeptV_len : cr.keptV.length = cc.rc.S_g.graph.n := by
    rw [← hS_g_rc, hcr_S_g, hcr_keptV]; rfl
  have hkeptE_len : cr.keptE.length = cc.rc.S_g.graph.m := by
    rw [← hS_g_rc, hcr_S_g, hcr_keptE]; simp [compactSocietyDet, compactGraphDet, Graph.m]
  refine ⟨hQ_E, hsub_len, hQ_path.2.2.2.1, fun e he => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact (hQ_path.2.2.2.2 ⟨i, hi⟩).1, ?_, ?_⟩
  · intro v hv
    have hsub_v : v ∈ ((idx.L.getD j ⟨[], []⟩).subpath (cc.bX0 ⟨j, hj⟩)
        ((idx.L.getD j ⟨[], []⟩).verts.length - 1 - cc.bY0 ⟨j, hj⟩)).verts := by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      simp only [List.length_take, List.length_drop] at hk
      simp only [Path.subpath, List.mem_map, List.mem_range]
      refine ⟨k, by wr_omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take, List.getElem_drop]
    rw [← hpush] at hsub_v
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hsub_v
    have hult : u < cc.rc.S_g.graph.n := hQsub_path.2.2.2.1 u hu
    have hmem_k : cc.rc.emb.vEmb u ∈ cr.keptV := by
      rw [← hkeptV_getD u hult, List.getD_eq_getElem _ _ (hkeptV_len.symm ▸ hult)]
      exact List.getElem_mem _
    exact ((mem_ascCompactList idx.S.graph.n cr.vMask_g _).mp (hcr_keptV ▸ hmem_k)).2
  · intro e he
    have hsub_e : e ∈ ((idx.L.getD j ⟨[], []⟩).subpath (cc.bX0 ⟨j, hj⟩)
        ((idx.L.getD j ⟨[], []⟩).verts.length - 1 - cc.bY0 ⟨j, hj⟩)).edges := by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      simp only [List.length_take, List.length_drop] at hk
      simp only [Path.subpath, List.mem_map, List.mem_range]
      refine ⟨k, by wr_omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take, List.getElem_drop]
    rw [← hpush] at hsub_e
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hsub_e
    have hult : u < cc.rc.S_g.graph.m := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      exact (hQsub_path.2.2.2.2 ⟨i, hi⟩).1
    have hmem_k : cc.rc.emb.eEmb u ∈ cr.keptE := by
      rw [← hkeptE_getD u hult, List.getD_eq_getElem _ _ (hkeptE_len.symm ▸ hult)]
      exact List.getElem_mem _
    exact ((mem_ascCompactList idx.S.graph.m cr.eMask_g _).mp (hcr_keptE ▸ hmem_k)).2

/-- Extract all Stage 1 pure facts from `Lemma107Pre wallBandStepD idx` (via
`letterCrossCropDet_cert`). -/
theorem lcRunCropFacts_of (idx : Lemma107Idx) (hℓ : idx.ℓ = .crosscap)
    (hpre : Lemma107Pre wallBandStepD idx) : LcRunCropFacts idx := by
  classical
  have ⟨cc⟩ := letterCrossCropDet_cert idx hℓ hpre
  obtain ⟨hp5, hn10, hS, hnoKp, hCyl, hs, hc, hP, hc_room, hr_ge, hK0, hlink0, hgap, hgap_ge⟩ := hpre
  have hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K := by
    rw [hℓ] at hK0
    simpa [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps,
      letterCross_blocks] using hK0
  have h2r : 2 * idx.r ≤ idx.K := by simpa [letterCross_blocks] using hK
  have hDge : 1 ≤ wallBandStepD idx.p := by
    have := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L idx.p
    have : 1 ≤ Wall.lemma106A idx.p := by unfold Wall.lemma106A; wr_omega
    change 1 ≤ bandStepD Wall.lemma106A Wall.lemma106L idx.p; wr_omega
  have hr2 : 2 ≤ idx.r := by
    have : 1 * 10 ≤ wallBandStepD idx.p * idx.n := Nat.mul_le_mul hDge hn10
    wr_omega
  have hr_pos : 0 < idx.r := by wr_omega
  have hg_lt : idx.c + Wall.lemma106L idx.p + 1 < idx.s := bandStep_g_lt hn10 hc_room
  have hr0_lt : idx.c + 1 < idx.s := by wr_omega
  let g_fin : Fin idx.s := ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩
  let r0_fin : Fin idx.s := ⟨idx.c + 1, hr0_lt⟩
  let blk : Fin ((BandKind.letter .crosscap).blocks * idx.r) → Fin idx.K :=
    fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩
  have hlink : IsRayLinkage idx.S idx.P (bandRayPairs (.letter .crosscap) idx.r blk) idx.L
      (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, hc⟩) := by
    rw [hℓ] at hlink0; rwa [surfaceWordPairs_crosscap_eq hK] at hlink0
  have hL_len : idx.L.length = idx.r := by
    have h1 := hlink.2.1.1
    rw [letterCross_bandRayPairs] at h1
    simpa using h1
  let G := idx.S.graph; let T := idx.T; let M := T.map
  let F_g := T.fullTrace idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  let F_r0 := T.fullTrace idx.hR (idx.hN.grounded r0_fin) (idx.hN.avoids_center r0_fin)
  have hFg_cyc : M.toMap.IsCycle F_g :=
    T.fullTrace_isCycle idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  have hrawG : lcFlagsFin M (traceCycleDet
      (if h : idx.c + Wall.lemma106L idx.p + 1 < idx.s then
        idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩ else ⟨[], []⟩)
      (lcIsNodeFn M G.n) (lcEdgeCellFn idx.R.cells G.m)
      (fun k a b => if hk : k < idx.R.cells.length then
        if hc' : k = idx.R.center then 0 else ((T.cellData ⟨k, hk⟩ hc').chord a b).1 else 0)) = F_g := by
    rw [dite_eq_left hg_lt]
    exact traceCycleDet_eq_fullTrace T idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  have hrawR0 : lcFlagsFin M (traceCycleDet
      (if h : idx.c + 1 < idx.s then idx.C ⟨idx.c + 1, h⟩ else ⟨[], []⟩)
      (lcIsNodeFn M G.n) (lcEdgeCellFn idx.R.cells G.m)
      (fun k a b => if hk : k < idx.R.cells.length then
        if hc' : k = idx.R.center then 0 else ((T.cellData ⟨k, hk⟩ hc').chord a b).1 else 0)) = F_r0 := by
    rw [dite_eq_left hr0_lt]
    exact traceCycleDet_eq_fullTrace T idx.hR (idx.hN.grounded r0_fin) (idx.hN.avoids_center r0_fin)
  -- Single-pass unpack of `letterCrossCropDet idx`:
  wr_set cr := letterCrossCropDet idx
  have hunp := lcRunCrop_det_unpack idx F_g F_r0 hr0_lt hrawG hrawR0
  change cr = _ at hunp
  let Ω_raw := F_g.map fun z => M.labN z.1 - 1
  let sideIn := lcSideMaskDet M.toMap F_g T.centerFlag
  let sideOut_raw := lcSideMaskDet M.toMap F_g T.outerFlag
  let Γ_dir := lcOrientDir M F_g Ω_raw cr.x0 cr.xLast cr.yFirst
  let Γ_g_fin := alignCycleBySideDet M.toMap Γ_dir sideIn
  let sideInR0 := lcSideMaskDet M.toMap F_r0 T.centerFlag
  let Ω_r0 := (alignCycleBySideDet M.toMap F_r0 sideInR0).map fun z => M.labN z.1 - 1
  let shrunkFlags := List.ofFn fun i : Fin idx.R.cells.length => (T.shrunkFace idx.arcChoice i).1
  have hcr_bX0 : cr.bX0 = (List.range idx.r).map fun j =>
      lastIdxInMask (markListMask G.n Ω_raw) (if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩).verts := by
    rw [hunp]
  have hcr_bY0 : cr.bY0 = (List.range idx.r).map fun j =>
      lastIdxInMask (markListMask G.n Ω_raw) (if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩).verts := by
    rw [hunp]
  have hcr_x0 : cr.x0 = (idx.P ⟨0, by wr_omega⟩).verts.getD (cr.bX0.getD 0 0) 0 := by
    rw [hunp]; dsimp only; rw [dite_eq_left (by wr_omega)]
  have hcr_xLast : cr.xLast = (idx.P ⟨idx.r - 1, by wr_omega⟩).verts.getD (cr.bX0.getD (idx.r - 1) 0) 0 := by
    rw [hunp]; dsimp only; rw [dite_eq_left (by wr_omega)]
  have hcr_yFirst : cr.yFirst = (idx.P ⟨idx.r, by wr_omega⟩).verts.getD (cr.bY0.getD 0 0) 0 := by
    rw [hunp]; dsimp only
    rw [show idx.r + 0 = idx.r from Nat.add_zero idx.r, dite_eq_left (by wr_omega)]
  have hcr_yLast : cr.yLast = (idx.P ⟨idx.r + (idx.r - 1), by wr_omega⟩).verts.getD (cr.bY0.getD (idx.r - 1) 0) 0 := by
    rw [hunp]; dsimp only; rw [dite_eq_left (by wr_omega)]
  have hcr_Γ : cr.Γ_gFlags = Γ_g_fin.map Fin.val := by
    dsimp only [Γ_g_fin, Γ_dir]; rw [hunp]
  have hcr_Ω : cr.Ω_g = Γ_g_fin.map (fun z => M.labN z.1 - 1) := by
    dsimp only [Γ_g_fin, Γ_dir]; rw [hunp]
  have hcr_sideIn : cr.sideIn_g = sideIn := by rw [hunp]
  have hcr_sideOut_raw : cr.sideOut_g = sideOut_raw := by rw [hunp]
  have hcr_vMask : cr.vMask_g = innerSideVertMask G.n idx.R.cells shrunkFlags (lcLabCodes M) cr.Ω_g sideIn := by
    rw [hunp]
  have hcr_eMask : cr.eMask_g = innerSideEdgeMask G.m idx.R.cells shrunkFlags sideIn := by rw [hunp]
  have hcr_mCI0Old : cr.mCI0Old = closedInnerVertMask G.n
      (innerSideVertMask G.n idx.R.cells shrunkFlags (lcLabCodes M) Ω_r0 sideInR0) (idx.C r0_fin).verts := by
    rw [hunp]
  have hcr_M_out : cr.M_out = cropOuterMapDet M Γ_g_fin cr.sideOut_g := by
    dsimp only [Γ_g_fin, Γ_dir]; rw [hunp]
  have hcr_outerCells : cr.outerCells = cropOuterCellsDet idx.R.cells shrunkFlags M.toMap cr.sideOut_g := by
    rw [hunp]
  have hcr_outer_out : cr.outer_out = (keptFlagsBySide M.toMap cr.sideOut_g).idxOf T.outerFlag := by
    rw [hunp]
  have hcr_hole_out : cr.hole_out = (keptFlagsBySide M.toMap cr.sideOut_g).idxOf
      (M.t2 ((alignCycleBySide M.toMap Γ_g_fin cr.sideOut_g).getD 0 T.outerFlag)) := by
    dsimp only [Γ_g_fin, Γ_dir]; rw [hunp]
  have hcr_S_g : cr.S_g = compactSocietyDet G cr.vMask_g cr.eMask_g cr.Ω_g := by rw [hunp]
  have hcr_keptV : cr.keptV = ascCompactList G.n cr.vMask_g := by rw [hunp]
  have hcr_keptE : cr.keptE = ascCompactList G.m cr.eMask_g := by rw [hunp]
  have hcr_mCI0 : cr.mCI0 = pullVertMask cr.keptV cr.mCI0Old := by rw [hunp]
  have hcr_Xg : cr.X_g = (cropBanksDet cr.Ω_g cr.x0 cr.xLast cr.yFirst cr.yLast).1 := by rw [hunp]
  have hcr_Yg : cr.Y_g = (cropBanksDet cr.Ω_g cr.x0 cr.xLast cr.yFirst cr.yLast).2 := by rw [hunp]
  have hcr_Xsub_raw : cr.X_sub = cr.X_g.map (fun v => (ascInvTable G.n cr.keptV).getD v 0) := by rw [hunp]
  have hcr_Ysub_raw : cr.Y_sub = cr.Y_g.map (fun v => (ascInvTable G.n cr.keptV).getD v 0) := by rw [hunp]
  have hcr_vInv : cr.vInv = ascInvTable G.n cr.keptV := by rw [hunp]
  have hcr_eInv : cr.eInv = ascInvTable G.m cr.keptE := by rw [hunp]
  have hcr_Pcrop : cr.P_crop = ⟨(List.range idx.r).map fun j =>
      cropLinkagePathDet (cr.bX0.getD j 0) (cr.bY0.getD j 0) cr.vInv cr.eInv (idx.L.getD j ⟨[], []⟩)⟩ := by
    rw [hunp]
  clear hunp hrawG hrawR0
  -- Cycle and side-mask equivalences:
  have hΓdir_cyc : M.toMap.IsCycle Γ_dir := by
    unfold Γ_dir lcOrientDir; split_ifs
    · exact hFg_cyc
    · exact M.toMap.reverseCycle_isCycle T.valid.1 hFg_cyc
  have hsideIn_iff : ∀ z : Fin M.F, sideIn.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide F_g T.centerFlag z :=
    lcSideMaskDet_getD_eq_one M.toMap F_g T.centerFlag
  have hΓdir_sfs : ∀ z w : Fin M.F, M.toMap.SameFaceSide Γ_dir z w ↔ M.toMap.SameFaceSide F_g z w := by
    intro z w; unfold Γ_dir lcOrientDir; split_ifs
    · exact Iff.rfl
    · exact reverseCycle_sameFaceSide_iff T.valid.1 F_g z w
  have hΓg_eq_align : Γ_g_fin = M.toMap.alignCycleToSide Γ_dir T.centerFlag := by
    unfold Γ_g_fin alignCycleBySideDet Map.alignCycleToSide
    apply List.map_congr_left; intro z _
    have hiff : sideIn.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_dir T.centerFlag z :=
      (hsideIn_iff z).trans (hΓdir_sfs T.centerFlag z).symm
    by_cases h : M.toMap.SameFaceSide Γ_dir T.centerFlag z
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h1 => h (hiff.mp h1)), ite_eq_right h]
  have hΓg_cyc : M.toMap.IsCycle Γ_g_fin := by
    rw [hΓg_eq_align]
    exact M.toMap.alignCycleToSide_isCycle T.valid.1 hΓdir_cyc T.centerFlag
  have hΓg_sfs : ∀ z w : Fin M.F, M.toMap.SameFaceSide Γ_g_fin z w ↔ M.toMap.SameFaceSide F_g z w := by
    intro z w; rw [hΓg_eq_align]
    exact (M.toMap.alignCycleToSide_sameFaceSide_iff Γ_dir T.centerFlag z w).trans (hΓdir_sfs z w)
  have hsideOut_eq : cr.sideOut_g = lcSideMaskDet M.toMap Γ_g_fin T.outerFlag := by
    rw [hcr_sideOut_raw]
    apply List.ext_getElem (by simp [sideOut_raw, lcSideMaskDet])
    intro i h1 _
    have hi : i < M.F := by simpa [sideOut_raw, lcSideMaskDet] using h1
    simp only [sideOut_raw, lcSideMaskDet, List.getElem_ofFn, hΓg_sfs T.outerFlag ⟨i, hi⟩]
  have hΩ_lt : ∀ v ∈ cr.Ω_g, v < G.n := fun v hv => by
    rw [cc.hΩ_eq] at hv
    have h1 := (cc.rc.hΩ_track v).mp hv
    exact idx.hR.node_lt ((T.isNode_iff v).mp ⟨h1.choose, h1.choose_spec.2⟩)
  have hcr_Xsub : cr.X_sub = (cropBanksDet cr.Ω_g cr.x0 cr.xLast cr.yFirst cr.yLast).1.map cr.keptV.idxOf := by
    rw [hcr_Xsub_raw, hcr_Xg]
    apply List.map_congr_left; intro v hv
    dsimp only [cropBanksDet] at hv
    have hvlt := hΩ_lt v (List.mem_rotate.mp (List.mem_of_mem_take hv))
    rw [List.getD_eq_getElem _ _ (by simp [ascInvTable, hvlt])]; simp [ascInvTable]
  have hcr_Ysub : cr.Y_sub = (cropBanksDet cr.Ω_g cr.x0 cr.xLast cr.yFirst cr.yLast).2.map cr.keptV.idxOf := by
    rw [hcr_Ysub_raw, hcr_Yg]
    apply List.map_congr_left; intro v hv
    dsimp only [cropBanksDet] at hv
    have hvlt := hΩ_lt v (List.mem_rotate.mp (List.mem_of_mem_drop (List.mem_of_mem_take hv)))
    rw [List.getD_eq_getElem _ _ (by simp [ascInvTable, hvlt])]; simp [ascInvTable]
  have houter_side : cr.sideOut_g.getD T.outerFlag.1 0 = 1 := by
    rw [hsideOut_eq, lcSideMaskDet_getD_eq_one]; exact Relation.EqvGen.refl _
  let C_out := M.toMap.alignCycleToSide Γ_g_fin T.outerFlag
  have hCout_pos : 0 < C_out.length := by
    have : C_out.length = Γ_g_fin.length := by simp [C_out, Map.alignCycleToSide]
    rw [this]; exact hΓg_cyc.1
  have hAlign_eq : alignCycleBySide M.toMap Γ_g_fin cr.sideOut_g = C_out := by
    unfold alignCycleBySide C_out Map.alignCycleToSide
    apply List.map_congr_left; intro z _
    have hiff : cr.sideOut_g.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_g_fin T.outerFlag z := by
      rw [hsideOut_eq]; exact lcSideMaskDet_getD_eq_one M.toMap Γ_g_fin T.outerFlag z
    by_cases h : M.toMap.SameFaceSide Γ_g_fin T.outerFlag z
    · rw [ite_eq_left (beq_iff_eq.mpr (hiff.mpr h)), ite_eq_left h]
    · have hne : (cr.sideOut_g.getD z.1 0 == 1) = false :=
        beq_false_of_ne (fun h1 => h (hiff.mp h1))
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right h]
  have hc0_side : cr.sideOut_g.getD (C_out.getD 0 T.outerFlag).1 0 = 1 := by
    rw [hsideOut_eq, lcSideMaskDet_getD_eq_one]
    have hmem : C_out.getD 0 T.outerFlag ∈ C_out := by
      rw [List.getD_eq_getElem _ _ hCout_pos]; exact List.getElem_mem hCout_pos
    have h1 := M.toMap.alignCycleToSide_on_side T.valid.1 T.sphere hΓg_cyc T.outerFlag _ hmem
    exact (M.toMap.alignCycleToSide_sameFaceSide_iff Γ_g_fin T.outerFlag _ _).mp h1
  have houter_otn : cr.outer_out = (oldToNewTable M.toMap cr.sideOut_g).getD T.outerFlag.1 0 := by
    rw [hcr_outer_out, lcOtn_eq M.toMap cr.sideOut_g T.outerFlag.2 houter_side, idxOf_fin_map_val]
  have hhole_otn : cr.hole_out = (oldToNewTable M.toMap cr.sideOut_g).getD
      (let z0 := cr.Γ_gFlags.getD 0 0; if cr.sideOut_g.getD z0 0 = 1 then M.t2N z0 else z0) 0 := by
    let z0f : Fin M.F := Γ_g_fin[0]'hΓg_cyc.1
    have hz0_eq : cr.Γ_gFlags.getD 0 0 = z0f.1 := by
      rw [hcr_Γ, List.getD_eq_getElem _ _ (by simp [hΓg_cyc.1]), List.getElem_map]
    have ht2c0_eq : (M.t2 (C_out.getD 0 T.outerFlag)).1 =
        if cr.sideOut_g.getD z0f.1 0 = 1 then M.t2N z0f.1 else z0f.1 := by
      rw [← hAlign_eq, List.getD_eq_getElem _ _ (by simp [alignCycleBySide, hΓg_cyc.1])]
      simp only [alignCycleBySide, List.getElem_map]
      by_cases hs1 : cr.sideOut_g.getD z0f.1 0 = 1
      · have hbeq : (cr.sideOut_g.getD z0f.1 0 == 1) = true := beq_iff_eq.mpr hs1
        change (M.t2 (if (cr.sideOut_g.getD z0f.1 0 == 1) = true then z0f else M.t2 z0f)).1 = _
        rw [hbeq, ite_eq_left rfl, ite_eq_left hs1]
        simp [Map.t2N, z0f.2]
      · have hbeq : (cr.sideOut_g.getD z0f.1 0 == 1) = false := beq_false_of_ne hs1
        change (M.t2 (if (cr.sideOut_g.getD z0f.1 0 == 1) = true then z0f else M.t2 z0f)).1 = _
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hs1]
        rw [T.valid.1.t2_t2]
    have hmem_kept : M.t2 (C_out.getD 0 T.outerFlag) ∈ keptFlagsBySide M.toMap cr.sideOut_g := by
      unfold keptFlagsBySide
      refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq]
      exact Or.inr (by rw [T.valid.1.t2_t2]; exact hc0_side)
    rw [hcr_hole_out, hAlign_eq, ← oldToNewTable_getD_eq M.toMap cr.sideOut_g _ hmem_kept,
      ht2c0_eq, hz0_eq]
  have hIg_sub : (T.innerSubgraph idx.arcChoice cc.rc.Γ_g).IsSubgraphOf G :=
    (T.inner_outer_partition idx.hR hCyl idx.arcChoice
      (cc.rc.hΓ_eq ▸ (onDiskSide_or_onOuterSide_posTrace T idx.hR idx.hN g_fin).1)
      (cc.rc.hΓ_eq ▸ (onDiskSide_or_onOuterSide_posTrace T idx.hR idx.hN g_fin).2.1)).1
  refine ⟨hp5, hn10, hs, hr_pos, hg_lt, hr0_lt, h2r, hL_len, T.valid, T.sphere,
    by have := hCyl.1; wr_omega,
    (idx.hN.grounded g_fin).1.2.1, (idx.hN.grounded g_fin).1.2.2.2.2.1,
    fun e he => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      exact (idx.hN.grounded g_fin).1.edge_lt ⟨j, hj⟩,
    (idx.hN.grounded r0_fin).1.2.1, (idx.hN.grounded r0_fin).1.2.2.2.2.1,
    fun e he => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      exact (idx.hN.grounded r0_fin).1.edge_lt ⟨j, hj⟩,
    fun k v hv => (hP.1 k).1.1.2.2.2.1 v hv,
    fun v hv => by
      obtain ⟨ps, hps, hvp⟩ := List.mem_flatten.mp hv
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hps
      have hc_spec := idx.hR.2.2.2.2.1 c hc
      exact hc_spec.2.2.1 v (hc_spec.2.1 v hvp),
    fun u hu => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact (T.shrunkFace idx.arcChoice i).2,
    ?_, hCyl, ⟨hcr_vInv, hcr_eInv, hcr_Pcrop⟩⟩
  refine ⟨hFg_cyc, hΓg_cyc, hΓg_cyc.1, hcr_Γ, hcr_Ω, hcr_sideIn, hsideOut_eq,
    hcr_vMask, hcr_eMask, hcr_mCI0Old, hcr_M_out, hcr_outerCells, hcr_S_g, hcr_keptV, hcr_keptE, hcr_mCI0,
    hcr_Xsub, hcr_Ysub, hcr_bX0, hcr_bY0, ?_, hcr_x0, hcr_xLast, hcr_yFirst, hcr_yLast,
    houter_side, houter_otn, hhole_otn, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [cc.hbX0_eq ⟨j, hj⟩, cc.hbY0_eq ⟨j, hj⟩]
    have hx := cc.lcr.hbX0 ⟨j, hj⟩
    have hy := cc.lcr.hbY0 ⟨j, hj⟩
    simp only [letterBlkX, letterBlkY] at hx hy
    exact ⟨by wr_omega, by wr_omega⟩
  · intro e he
    have he_lt := ((mem_ascCompactList G.m cr.eMask_g e).mp (hcr_keptE ▸ he)).1
    have he_nz := ((mem_ascCompactList G.m cr.eMask_g e).mp (hcr_keptE ▸ he)).2
    have he_in := (cc.heMask_iff e he_lt).mp he_nz
    obtain ⟨_, h1, h2⟩ := hIg_sub.2 e he_in
    have h1lt := hIg_sub.1 _ h1
    have h2lt := hIg_sub.1 _ h2
    exact ⟨he_lt, h1lt, h2lt, (cc.hvMask_iff _ h1lt).mpr h1, (cc.hvMask_iff _ h2lt).mpr h2⟩
  · intro v hv
    have hvlt := hΩ_lt v hv
    rw [cc.hΩ_eq] at hv
    exact ⟨hvlt, (cc.hvMask_iff v hvlt).mpr (Or.inl (Or.inl ((cc.rc.hΩ_track v).mp hv)))⟩
  · exact lcRunCrop_bank_order idx hn10 hs hc_room hK h2r hr2 cc cr cc.hΩ_eq cc.hbX0_eq cc.hbY0_eq
      hcr_x0 hcr_xLast hcr_yFirst hcr_yLast
  · intro v hv
    have hvlt := (idx.hN.grounded r0_fin).1.2.2.2.2.1 v hv
    refine ⟨hvlt, (cc.hvMask_iff v hvlt).mpr ?_⟩
    have hlt_rg : r0_fin < g_fin := by
      show idx.c + 1 < idx.c + Wall.lemma106L idx.p + 1
      have : 0 < Wall.lemma106L idx.p := by simp [Wall.lemma106L]
      wr_omega
    have hpart := T.lemma_10_3_part1 idx.hR hCyl idx.arcChoice idx.hN hlt_rg
    obtain ⟨_, _, _, hV_union, _, _, _, _, _⟩ :=
      T.inner_outer_partition idx.hR hCyl idx.arcChoice hFg_cyc (idx.hN.separates g_fin)
    have hv_in_Fg : v ∈ (T.innerSubgraph idx.arcChoice F_g).verts := by
      have hmem : v ∈ (T.innerSubgraph idx.arcChoice F_g).verts ∪
          (T.outerSubgraph idx.arcChoice F_g).verts := by rw [hV_union]; exact hvlt
      exact hmem.resolve_right fun hO => Set.disjoint_left.mp hpart.1 (Or.inr hv) (Or.inl hO)
    rw [cc.rc.hΓ_eq]
    rcases hv_in_Fg with (⟨c, hc, hlab⟩ | ⟨i, hi, hvcell⟩) | ⟨z, hlab, hz⟩
    · have hon := (T.posTrace_onCycle_iff F_g c).mpr ⟨c, hc, M.toMap.sameEdge_refl c⟩
      obtain ⟨d, hd, hse⟩ := hon
      have hΓ_cyc : M.IsCycle (T.posTrace F_g) := T.posTrace_isCycle hFg_cyc
      apply Or.inl; apply Or.inl
      rcases (M.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
      · exact ⟨d, hd, h ▸ hlab⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
        exact ⟨(T.posTrace F_g)[(k + 1) % (T.posTrace F_g).length]'(Nat.mod_lt _ hΓ_cyc.1),
          List.getElem_mem _,
          (T.valid.lab_eq_of_sameVertex (hΓ_cyc.2.2.2 ⟨k, hk⟩)).symm.trans (h ▸ hlab)⟩
      · exact ⟨d, hd, (T.valid.lab_eq_of_sameVertex (M.toMap.sameVertex_t2 d)).trans (h ▸ hlab)⟩
      · have hct02 : M.lab (M.t0 (M.t2 d)) = some v := h ▸ hlab
        rw [T.valid.1.t0_t2] at hct02
        have hct0 : M.lab (M.t0 d) = some v :=
          (T.valid.lab_eq_of_sameVertex (M.toMap.sameVertex_t2 (M.t0 d))).trans hct02
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
        exact ⟨(T.posTrace F_g)[(k + 1) % (T.posTrace F_g).length]'(Nat.mod_lt _ hΓ_cyc.1),
          List.getElem_mem _,
          (T.valid.lab_eq_of_sameVertex (hΓ_cyc.2.2.2 ⟨k, hk⟩)).symm.trans hct0⟩
    · exact Or.inl (Or.inr ⟨i, (onDiskSide_or_onOuterSide_posTrace T idx.hR idx.hN g_fin).2.2.1 _ |>.mpr hi, hvcell⟩)
    · exact Or.inr ⟨z, hlab, (onDiskSide_or_onOuterSide_posTrace T idx.hR idx.hN g_fin).2.2.1 _ |>.mpr hz⟩
  · intro j hj
    exact lcRunCrop_path_in_mask idx hn10 hs hc_room hK cc cr hcr_S_g hcr_keptV hcr_keptE
      cc.hS_g_eq cc.hkeptV_getD cc.hkeptE_getD cc.hbX0_eq cc.hbY0_eq hj
      (letterCross_L_spec hlink ⟨j, hj⟩).1

end

end MinorDecomp
