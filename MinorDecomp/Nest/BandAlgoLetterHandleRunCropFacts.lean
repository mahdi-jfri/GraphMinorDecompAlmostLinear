/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropMath
public import MinorDecomp.Nest.BandAlgoLetterHandleCertCrop
import all MinorDecomp.Nest.BandAlgoLetterKindLemmas
import all MinorDecomp.Nest.BandAlgoLetterHandleCertRing
import all MinorDecomp.Nest.BandAlgoLetterHandleCertCrop
import all MinorDecomp.Nest.BandAlgoLetterHandleCertAnnulus
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Pure Facts for Handle Lemma 10.7 (`BandAlgoLetterHandleRunCropFacts`)

Extracts the bundled pure preconditions `LhRunCropFacts idx` from `Lemma107Pre wallBandStepD idx`
and `idx.ℓ = .handle` (via `letterHandleCropDet_cert`), using a single-pass structural unpack of
`letterHandleCropDet idx` so downstream `lhRunCrop` proofs never unfold `letterHandleCropDet`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-- All pure mathematical facts about `idx` and `letterHandleCropDet idx` needed to verify the 11
calls of Stage (a) (`lhRunCrop`), derived once from `letterHandleCropDet_cert`. -/
structure LhRunCropFacts (idx : Lemma107Idx) : Prop where
  hp5 : 5 ≤ idx.p
  hn10 : 10 ≤ idx.n
  hs : 0 < idx.s
  hr2 : 2 ≤ idx.r
  hg_lt : idx.c + Wall.lemma106L idx.p + 1 < idx.s
  hr0_lt : idx.c + 1 < idx.s
  h4r_le_K : 4 * idx.r ≤ idx.K
  hL_len : idx.L.length = 2 * idx.r
  hM_val : idx.T.map.IsValid
  hM_chi : idx.T.map.eulerChar = 2
  hCyl : idx.R.IsCylindrical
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
  hCrop :
    let cr := letterHandleCropDet idx
    let rc := cr.ring
    let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩)
      (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩)
    let F_r0 := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + 1, hr0_lt⟩)
      (idx.hN.avoids_center ⟨idx.c + 1, hr0_lt⟩)
    let Ω_raw := F_g.map fun z => idx.T.map.labN z.1 - 1
    let omMask := markListMask idx.S.graph.n Ω_raw
    let b0 := (List.range (4 * idx.r)).map fun k => lastIdxInMask omMask (lhRay idx k).verts
    let pt (k : ℕ) : ℕ := (lhRay idx k).verts.getD (b0.getD k 0) 0
    let sideIn := lcSideMaskDet idx.T.map.toMap F_g idx.T.centerFlag
    let Γ_dir := lcOrientDir idx.T.map F_g Ω_raw (pt 0) (pt (idx.r - 1)) (pt idx.r)
    let Γ_g_fin := alignCycleBySideDet idx.T.map.toMap Γ_dir sideIn
    let sideInR0 := lcSideMaskDet idx.T.map.toMap F_r0 idx.T.centerFlag
    let Ω_r0 := (alignCycleBySideDet idx.T.map.toMap F_r0 sideInR0).map fun z => idx.T.map.labN z.1 - 1
    let shrunkFlags := List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1
    idx.T.map.toMap.IsCycle F_g ∧
    idx.T.map.toMap.IsCycle Γ_g_fin ∧
    0 < Γ_g_fin.length ∧
    rc.g = idx.c + Wall.lemma106L idx.p + 1 ∧
    rc.Γ_gFlags = Γ_g_fin.map Fin.val ∧
    rc.Ω_g = Γ_g_fin.map (fun z => idx.T.map.labN z.1 - 1) ∧
    rc.omMask = omMask ∧
    rc.sideIn_g = sideIn ∧
    rc.sideOut_g = lcSideMaskDet idx.T.map.toMap Γ_g_fin idx.T.outerFlag ∧
    rc.vMask_g = innerSideVertMask idx.S.graph.n idx.R.cells shrunkFlags (lcLabCodes idx.T.map) rc.Ω_g sideIn ∧
    rc.eMask_g = innerSideEdgeMask idx.S.graph.m idx.R.cells shrunkFlags sideIn ∧
    rc.mCI0Old = closedInnerVertMask idx.S.graph.n
      (innerSideVertMask idx.S.graph.n idx.R.cells shrunkFlags (lcLabCodes idx.T.map) Ω_r0 sideInR0)
      (idx.C ⟨idx.c + 1, hr0_lt⟩).verts ∧
    rc.M_out = cropOuterMapDet idx.T.map Γ_g_fin rc.sideOut_g ∧
    rc.outerCells = cropOuterCellsDet idx.R.cells shrunkFlags idx.T.map.toMap rc.sideOut_g ∧
    rc.S_g = compactSocietyDet idx.S.graph rc.vMask_g rc.eMask_g rc.Ω_g ∧
    rc.keptV = ascCompactList idx.S.graph.n rc.vMask_g ∧
    rc.keptE = ascCompactList idx.S.graph.m rc.eMask_g ∧
    rc.vInv = ascInvTable idx.S.graph.n rc.keptV ∧
    rc.eInv = ascInvTable idx.S.graph.m rc.keptE ∧
    rc.b0 = b0 ∧
    rc.mCI0 = pullVertMask rc.keptV rc.mCI0Old ∧
    (∀ k (hk : k < 4 * idx.r), b0.getD k 0 < (idx.P ⟨k, by wr_omega⟩).verts.length) ∧
    (∀ φ : Fin 2,
      let xF := pt (lhRayX idx.r φ 0)
      let xL := pt (lhRayX idx.r φ (idx.r - 1))
      let yF := pt (lhRayY idx.r φ (idx.r - 1))
      let yL := pt (lhRayY idx.r φ 0)
      cr.X_sub φ = (cropBanksDet rc.Ω_g xF xL yF yL).1.map rc.keptV.idxOf ∧
      cr.Y_sub φ = (cropBanksDet rc.Ω_g xF xL yF yL).2.map rc.keptV.idxOf ∧
      (let L := rc.Ω_g.rotate (rc.Ω_g.idxOf xF)
       L.idxOf xL < L.idxOf yF ∧ L.idxOf yF < L.idxOf yL ∧ L.idxOf yL < L.length) ∧
      cr.P_crop φ = lcCropTxDet idx.L (φ.1 * idx.r) idx.r
        ((List.range idx.r).map fun j => b0.getD (lhRayX idx.r φ j) 0)
        ((List.range idx.r).map fun j => b0.getD (lhRayY idx.r φ j) 0)
        rc.vInv rc.eInv) ∧
    rc.sideOut_g.getD idx.T.outerFlag.1 0 = 1 ∧
    rc.sideOut_g.getD ((idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag).getD 0 idx.T.outerFlag).1 0 = 1 ∧
    rc.outer_out = (oldToNewTable idx.T.map.toMap rc.sideOut_g).getD idx.T.outerFlag.1 0 ∧
    rc.hole_out = (oldToNewTable idx.T.map.toMap rc.sideOut_g).getD
      (idx.T.map.t2 ((idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag).getD 0 idx.T.outerFlag)).1 0 ∧
    (∀ e ∈ rc.keptE, ∃ h : e < idx.S.graph.m,
      (idx.S.graph.edge ⟨e, h⟩).1 < idx.S.graph.n ∧ (idx.S.graph.edge ⟨e, h⟩).2 < idx.S.graph.n ∧
      rc.vMask_g.getD (idx.S.graph.edge ⟨e, h⟩).1 0 ≠ 0 ∧
      rc.vMask_g.getD (idx.S.graph.edge ⟨e, h⟩).2 0 ≠ 0) ∧
    (∀ v ∈ rc.Ω_g, v < idx.S.graph.n ∧ rc.vMask_g.getD v 0 ≠ 0) ∧
    (∀ v ∈ (idx.C ⟨idx.c + 1, hr0_lt⟩).verts, v < idx.S.graph.n ∧ rc.vMask_g.getD v 0 ≠ 0) ∧
    (∀ (φ : Fin 2) (j : ℕ), j < idx.r →
      let Q := idx.L.getD (φ.1 * idx.r + j) ⟨[], []⟩
      let ba := b0.getD (lhRayX idx.r φ j) 0
      let bb := b0.getD (lhRayY idx.r φ j) 0
      Q.edges.length + 1 = Q.verts.length ∧ ba + bb + 1 < Q.verts.length ∧
      (∀ v ∈ Q.verts, v < idx.S.graph.n) ∧ (∀ e ∈ Q.edges, e < idx.S.graph.m) ∧
      (∀ v ∈ (Q.verts.drop ba).take (Q.verts.length - bb - ba), rc.vMask_g.getD v 0 ≠ 0) ∧
      (∀ e ∈ (Q.edges.drop ba).take (Q.verts.length - bb - ba - 1), rc.eMask_g.getD e 0 ≠ 0))

private theorem lhIdxOf_fin_map_val {n : ℕ} (l : List (Fin n)) (a : Fin n) :
    (l.map Fin.val).idxOf a.1 = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b tl ih =>
    by_cases h : b = a
    · subst h; simp
    · have h' : b.1 ≠ a.1 := fun e => h (Fin.ext e)
      simp [h, h', ih]

/-- Single-pass structural equation for `letterRingCropDet idx nRays`. -/
private theorem lhRunCrop_ring_unpack (idx : Lemma107Idx) (nRays : ℕ)
    (F_g F_r0 : List (Fin idx.T.map.F)) (hr0 : idx.c + 1 < idx.s)
    (hrawG : lcFlagsFin idx.T.map (traceCycleDet (lhRing idx (idx.c + Wall.lemma106L idx.p + 1))
        (lcIsNodeFn idx.T.map idx.S.graph.n) (lcEdgeCellFn idx.R.cells idx.S.graph.m)
        (fun k a b => if hk : k < idx.R.cells.length then
          if hc : k = idx.R.center then 0 else ((idx.T.cellData ⟨k, hk⟩ hc).chord a b).1 else 0)) = F_g)
    (hrawR0 : lcFlagsFin idx.T.map (traceCycleDet (lhRing idx (idx.c + 1))
        (lcIsNodeFn idx.T.map idx.S.graph.n) (lcEdgeCellFn idx.R.cells idx.S.graph.m)
        (fun k a b => if hk : k < idx.R.cells.length then
          if hc : k = idx.R.center then 0 else ((idx.T.cellData ⟨k, hk⟩ hc).chord a b).1 else 0)) = F_r0) :
    let G := idx.S.graph
    let M := idx.T.map
    let Ω_raw := F_g.map fun z => M.labN z.1 - 1
    let sideIn := lcSideMaskDet M.toMap F_g idx.T.centerFlag
    let sideOut := lcSideMaskDet M.toMap F_g idx.T.outerFlag
    let omMask := markListMask G.n Ω_raw
    let b0 := (List.range nRays).map fun k => lastIdxInMask omMask (lhRay idx k).verts
    let pt (k : ℕ) : ℕ := (lhRay idx k).verts.getD (b0.getD k 0) 0
    let Γ_dir := lcOrientDir M F_g Ω_raw (pt 0) (pt (idx.r - 1)) (pt idx.r)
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
    letterRingCropDet idx nRays = {
      g := idx.c + Wall.lemma106L idx.p + 1
      Γ_gFlags := Γ_g_fin.map Fin.val, Ω_g := Ω_g, omMask := omMask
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
      b0 := b0, mCI0 := pullVertMask keptV mCI0Old
    } := by
  have hCr0 : lhRing idx (idx.c + 1) = idx.C ⟨idx.c + 1, hr0⟩ := by
    dsimp only [lhRing]; exact dite_eq_left hr0
  dsimp only [letterRingCropDet, lcOrientDir, lcLabCodes]
  rw [hrawG, hrawR0, hCr0]

set_option maxHeartbeats 600000 in
/-- Extract all Stage (a) pure facts from `Lemma107Pre wallBandStepD idx` and `idx.ℓ = .handle`
(via `letterHandleCropDet_cert`). -/
theorem lhRunCropFacts_of (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) : LhRunCropFacts idx := by
  classical
  have H : LetterHandlePre idx := letterHandlePre_of idx hℓ hpre
  obtain ⟨cc⟩ := letterHandleCropDet_cert H
  obtain ⟨hp5, hn10, hS, hnoKp, hCyl, hs, hc, hP, hc_room, hr_ge, hK0, hlink0, hgap, hgap_ge⟩ := hpre
  have h4r : 4 * idx.r ≤ idx.K := by rw [← letterHandle_blocks]; exact H.hK
  have hDge : 1 ≤ wallBandStepD idx.p := by
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L idx.p
    have h2 : 1 ≤ Wall.lemma106A idx.p := by unfold Wall.lemma106A; wr_omega
    unfold wallBandStepD; wr_omega
  have hr2 : 2 ≤ idx.r := by
    have : 1 * 10 ≤ wallBandStepD idx.p * idx.n := Nat.mul_le_mul hDge hn10
    wr_omega
  have hg_lt : idx.c + Wall.lemma106L idx.p + 1 < idx.s := bandStep_g_lt hn10 hc_room
  have hr0_lt : idx.c + 1 < idx.s := by wr_omega
  let g_fin : Fin idx.s := ⟨idx.c + Wall.lemma106L idx.p + 1, hg_lt⟩
  let r0_fin : Fin idx.s := ⟨idx.c + 1, hr0_lt⟩
  have hL_len : idx.L.length = 2 * idx.r := by
    have h1 := H.hlink.2.1.1
    rw [bandRayPairs, List.length_map] at h1
    have h1' : idx.L.length = idx.r + idx.r := by
      simpa [BandKind.pairs, surfaceWordPairs, surfaceWordPairsAux] using h1
    wr_omega
  let G := idx.S.graph; let T := idx.T; let M := T.map
  let F_g := T.fullTrace idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  let F_r0 := T.fullTrace idx.hR (idx.hN.grounded r0_fin) (idx.hN.avoids_center r0_fin)
  have hFg_cyc : M.toMap.IsCycle F_g :=
    T.fullTrace_isCycle idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  have hrawG : lcFlagsFin M (traceCycleDet (lhRing idx (idx.c + Wall.lemma106L idx.p + 1))
      (lcIsNodeFn M G.n) (lcEdgeCellFn idx.R.cells G.m)
      (fun k a b => if hk : k < idx.R.cells.length then
        if hc' : k = idx.R.center then 0 else ((T.cellData ⟨k, hk⟩ hc').chord a b).1 else 0)) = F_g := by
    dsimp only [lhRing]; rw [dite_eq_left hg_lt]
    exact traceCycleDet_eq_fullTrace T idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  have hrawR0 : lcFlagsFin M (traceCycleDet (lhRing idx (idx.c + 1))
      (lcIsNodeFn M G.n) (lcEdgeCellFn idx.R.cells G.m)
      (fun k a b => if hk : k < idx.R.cells.length then
        if hc' : k = idx.R.center then 0 else ((T.cellData ⟨k, hk⟩ hc').chord a b).1 else 0)) = F_r0 := by
    dsimp only [lhRing]; rw [dite_eq_left hr0_lt]
    exact traceCycleDet_eq_fullTrace T idx.hR (idx.hN.grounded r0_fin) (idx.hN.avoids_center r0_fin)
  refine ⟨hp5, hn10, hs, hr2, hg_lt, hr0_lt, h4r, hL_len, T.valid, T.sphere, hCyl,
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
    ?_⟩
  dsimp only
  generalize hcr_def : letterHandleCropDet idx = cr
  generalize hrc_def : cr.ring = rc
  have hrc_eq : rc = letterRingCropDet idx (4 * idx.r) := by
    rw [← hrc_def, ← hcr_def]; exact cc.hring
  have hcr_bX0 : ∀ φ j, cr.bX0 φ j = rc.b0.getD (lhRayX idx.r φ j) 0 := fun φ j => by
    rw [← hcr_def, letterHandleCropDet_bX0, ← hrc_eq]
  have hcr_bY0 : ∀ φ j, cr.bY0 φ j = rc.b0.getD (lhRayY idx.r φ j) 0 := fun φ j => by
    rw [← hcr_def, letterHandleCropDet_bY0, ← hrc_eq]
  have hcr_X_sub : ∀ φ, cr.X_sub φ = (cr.X_g φ).map (fun v => rc.vInv.getD v 0) := fun φ => by
    rw [← hcr_def, letterHandleCropDet_X_sub, ← hrc_eq]
  have hcr_Y_sub : ∀ φ, cr.Y_sub φ = (cr.Y_g φ).map (fun v => rc.vInv.getD v 0) := fun φ => by
    rw [← hcr_def, letterHandleCropDet_Y_sub, ← hrc_eq]
  have hcr_banks : ∀ φ, (cr.X_g φ, cr.Y_g φ) =
      cropBanksDet rc.Ω_g
        ((lhRay idx (lhRayX idx.r φ 0)).verts.getD (cr.bX0 φ 0) 0)
        ((lhRay idx (lhRayX idx.r φ (idx.r - 1))).verts.getD (cr.bX0 φ (idx.r - 1)) 0)
        ((lhRay idx (lhRayY idx.r φ (idx.r - 1))).verts.getD (cr.bY0 φ (idx.r - 1)) 0)
        ((lhRay idx (lhRayY idx.r φ 0)).verts.getD (cr.bY0 φ 0) 0) := fun φ => by
    rw [← hcr_def, letterHandleCropDet_banks, ← hrc_eq]
  have hcr_P_crop : ∀ φ, cr.P_crop φ = ⟨(List.range idx.r).map fun j =>
      cropLinkagePathDet (cr.bX0 φ j) (cr.bY0 φ j) rc.vInv rc.eInv
        (idx.L.getD (lhRayX idx.r φ j) ⟨[], []⟩)⟩ := fun φ => by
    rw [← hcr_def, letterHandleCropDet_P_crop, ← hrc_eq]
  have hunp := lhRunCrop_ring_unpack idx (4 * idx.r) F_g F_r0 hr0_lt hrawG hrawR0
  rw [← hrc_eq] at hunp
  let Ω_raw := F_g.map fun z => M.labN z.1 - 1
  let omMask := markListMask G.n Ω_raw
  let b0 := (List.range (4 * idx.r)).map fun k => lastIdxInMask omMask (lhRay idx k).verts
  let pt (k : ℕ) : ℕ := (lhRay idx k).verts.getD (b0.getD k 0) 0
  let sideIn := lcSideMaskDet M.toMap F_g T.centerFlag
  let sideOut_raw := lcSideMaskDet M.toMap F_g T.outerFlag
  let Γ_dir := lcOrientDir M F_g Ω_raw (pt 0) (pt (idx.r - 1)) (pt idx.r)
  let Γ_g_fin := alignCycleBySideDet M.toMap Γ_dir sideIn
  let sideInR0 := lcSideMaskDet M.toMap F_r0 T.centerFlag
  let Ω_r0 := (alignCycleBySideDet M.toMap F_r0 sideInR0).map fun z => M.labN z.1 - 1
  let shrunkFlags := List.ofFn fun i : Fin idx.R.cells.length => (T.shrunkFace idx.arcChoice i).1
  have hrc_g : rc.g = idx.c + Wall.lemma106L idx.p + 1 := by rw [hunp]
  have hrc_Γ : rc.Γ_gFlags = Γ_g_fin.map Fin.val := by dsimp only [Γ_g_fin, Γ_dir]; rw [hunp]
  have hrc_Ω : rc.Ω_g = Γ_g_fin.map (fun z => M.labN z.1 - 1) := by dsimp only [Γ_g_fin, Γ_dir]; rw [hunp]
  have hrc_omMask : rc.omMask = omMask := by rw [hunp]
  have hrc_sideIn : rc.sideIn_g = sideIn := by rw [hunp]
  have hrc_sideOut_raw : rc.sideOut_g = sideOut_raw := by rw [hunp]
  have hrc_vMask : rc.vMask_g = innerSideVertMask G.n idx.R.cells shrunkFlags (lcLabCodes M) rc.Ω_g sideIn := by
    rw [hunp]
  have hrc_eMask : rc.eMask_g = innerSideEdgeMask G.m idx.R.cells shrunkFlags sideIn := by rw [hunp]
  have hrc_mCI0Old : rc.mCI0Old = closedInnerVertMask G.n
      (innerSideVertMask G.n idx.R.cells shrunkFlags (lcLabCodes M) Ω_r0 sideInR0) (idx.C r0_fin).verts := by
    rw [hunp]
  have hrc_M_out : rc.M_out = cropOuterMapDet M Γ_g_fin rc.sideOut_g := by
    dsimp only [Γ_g_fin, Γ_dir]; rw [hunp]
  have hrc_outerCells : rc.outerCells = cropOuterCellsDet idx.R.cells shrunkFlags M.toMap rc.sideOut_g := by
    rw [hunp]
  have hrc_outer_out : rc.outer_out = (keptFlagsBySide M.toMap rc.sideOut_g).idxOf T.outerFlag := by
    rw [hunp]
  have hrc_hole_out : rc.hole_out = (keptFlagsBySide M.toMap rc.sideOut_g).idxOf
      (M.t2 ((alignCycleBySide M.toMap Γ_g_fin rc.sideOut_g).getD 0 T.outerFlag)) := by
    dsimp only [Γ_g_fin, Γ_dir]; rw [hunp]
  have hrc_S_g : rc.S_g = compactSocietyDet G rc.vMask_g rc.eMask_g rc.Ω_g := by rw [hunp]
  have hrc_keptV : rc.keptV = ascCompactList G.n rc.vMask_g := by rw [hunp]
  have hrc_keptE : rc.keptE = ascCompactList G.m rc.eMask_g := by rw [hunp]
  have hrc_vInv : rc.vInv = ascInvTable G.n rc.keptV := by rw [hunp]
  have hrc_eInv : rc.eInv = ascInvTable G.m rc.keptE := by rw [hunp]
  have hrc_b0 : rc.b0 = b0 := by rw [hunp]
  have hrc_mCI0 : rc.mCI0 = pullVertMask rc.keptV rc.mCI0Old := by rw [hunp]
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
  have hsideOut_eq : rc.sideOut_g = lcSideMaskDet M.toMap Γ_g_fin T.outerFlag := by
    rw [hrc_sideOut_raw]
    apply List.ext_getElem (by simp [sideOut_raw, lcSideMaskDet])
    intro i h1 _
    have hi : i < M.F := by simpa [sideOut_raw, lcSideMaskDet] using h1
    simp only [sideOut_raw, lcSideMaskDet, List.getElem_ofFn, hΓg_sfs T.outerFlag ⟨i, hi⟩]
  have hΩ_lt : ∀ v ∈ rc.Ω_g, v < G.n := fun v hv => by
    rw [hrc_eq, cc.ring.hΩ_eq] at hv
    exact letterRing_Ω_lt T idx.hR hCyl idx.arcChoice idx.hN g_fin cc.ring.rc hv
  have houter_side : rc.sideOut_g.getD T.outerFlag.1 0 = 1 := by
    rw [hsideOut_eq, lcSideMaskDet_getD_eq_one]; exact Relation.EqvGen.refl _
  let C_out := M.toMap.alignCycleToSide Γ_g_fin T.outerFlag
  have hCout_pos : 0 < C_out.length := by
    have : C_out.length = Γ_g_fin.length := by simp [C_out, Map.alignCycleToSide]
    rw [this]; exact hΓg_cyc.1
  have hc0_side : rc.sideOut_g.getD (C_out.getD 0 T.outerFlag).1 0 = 1 := by
    rw [hsideOut_eq, lcSideMaskDet_getD_eq_one]
    have hmem : C_out.getD 0 T.outerFlag ∈ C_out := by
      rw [List.getD_eq_getElem _ _ hCout_pos]; exact List.getElem_mem hCout_pos
    have h1 := M.toMap.alignCycleToSide_on_side T.valid.1 T.sphere hΓg_cyc T.outerFlag _ hmem
    exact (M.toMap.alignCycleToSide_sameFaceSide_iff Γ_g_fin T.outerFlag _ _).mp h1
  have houter_otn : rc.outer_out = (oldToNewTable M.toMap rc.sideOut_g).getD T.outerFlag.1 0 := by
    rw [hrc_outer_out, lcOtn_eq M.toMap rc.sideOut_g T.outerFlag.2 houter_side, lhIdxOf_fin_map_val]
  have hhole_otn : rc.hole_out = (oldToNewTable M.toMap rc.sideOut_g).getD
      (M.t2 (C_out.getD 0 T.outerFlag)).1 0 := by
    have hAlign_eq : alignCycleBySide M.toMap Γ_g_fin rc.sideOut_g = C_out := by
      unfold alignCycleBySide C_out Map.alignCycleToSide
      apply List.map_congr_left; intro z _
      have hiff : rc.sideOut_g.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide Γ_g_fin T.outerFlag z := by
        rw [hsideOut_eq]; exact lcSideMaskDet_getD_eq_one M.toMap Γ_g_fin T.outerFlag z
      by_cases h : M.toMap.SameFaceSide Γ_g_fin T.outerFlag z
      · have h1 : (rc.sideOut_g.getD z.1 0 == 1) = true := beq_iff_eq.mpr (hiff.mpr h)
        rw [ite_eq_left h1, ite_eq_left h]
      · have h1 : (rc.sideOut_g.getD z.1 0 == 1) ≠ true := fun heq => h (hiff.mp (beq_iff_eq.mp heq))
        rw [ite_eq_right h1, ite_eq_right h]
    have hmem_kept : M.t2 (C_out.getD 0 T.outerFlag) ∈ keptFlagsBySide M.toMap rc.sideOut_g := by
      simp only [keptFlagsBySide, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
        beq_iff_eq]
      exact Or.inr (by rw [T.valid.1.t2_t2]; exact hc0_side)
    rw [hrc_hole_out, hAlign_eq, oldToNewTable_getD_eq M.toMap rc.sideOut_g _ hmem_kept]
  have hIg_sub : (T.innerSubgraph idx.arcChoice cc.ring.rc.Γ_g).IsSubgraphOf G := by
    have hI := (T.inner_outer_partition idx.hR hCyl idx.arcChoice
      (onDiskSide_or_onOuterSide_posTrace T idx.hR idx.hN g_fin).1
      (onDiskSide_or_onOuterSide_posTrace T idx.hR idx.hN g_fin).2.1).1
    rwa [← cc.ring.rc.hΓ_eq] at hI
  refine ⟨hFg_cyc, hΓg_cyc, hΓg_cyc.1, hrc_g, hrc_Γ, hrc_Ω, hrc_omMask, hrc_sideIn, hsideOut_eq,
    hrc_vMask, hrc_eMask, hrc_mCI0Old, hrc_M_out, hrc_outerCells, hrc_S_g, hrc_keptV, hrc_keptE,
    hrc_vInv, hrc_eInv, hrc_b0, hrc_mCI0, ?_, ?_, houter_side, hc0_side, houter_otn, hhole_otn,
    ?_, ?_, ?_, ?_⟩
  · -- b0[k] < (idx.P k).verts.length for all k < 4r
    intro k hk
    have hb := cc.ring.hb0_eq k hk
    rw [← hrc_eq, hrc_b0] at hb
    rw [hb, lhRay_of_lt idx (by wr_omega)]
    exact (letterRing_lastIdx T idx.hR hCyl idx.arcChoice hs idx.hN g_fin
      (by change 0 < idx.c + Wall.lemma106L idx.p + 1; wr_omega)
      cc.ring.rc (hP.1 ⟨k, by wr_omega⟩)).2.1
  · -- Family boundaries, boundary ordering, and P_crop for φ : Fin 2
    intro φ
    have hbx : ∀ j, cr.bX0 φ j = b0.getD (lhRayX idx.r φ j) 0 := fun j => by
      rw [hcr_bX0, hrc_b0]
    have hby : ∀ j, cr.bY0 φ j = b0.getD (lhRayY idx.r φ j) 0 := fun j => by
      rw [hcr_bY0, hrc_b0]
    have hbanks : (cr.X_g φ, cr.Y_g φ) =
        cropBanksDet rc.Ω_g (pt (lhRayX idx.r φ 0)) (pt (lhRayX idx.r φ (idx.r - 1)))
          (pt (lhRayY idx.r φ (idx.r - 1))) (pt (lhRayY idx.r φ 0)) := by
      rw [hcr_banks φ, hbx 0, hbx (idx.r - 1), hby (idx.r - 1), hby 0]
    have hX_eq : cr.X_sub φ =
        (cropBanksDet rc.Ω_g (pt (lhRayX idx.r φ 0)) (pt (lhRayX idx.r φ (idx.r - 1)))
          (pt (lhRayY idx.r φ (idx.r - 1))) (pt (lhRayY idx.r φ 0))).1.map rc.keptV.idxOf := by
      rw [hcr_X_sub φ, (Prod.mk.inj hbanks).1, hrc_vInv]
      apply List.map_congr_left; intro v hv
      have hvlt := hΩ_lt v (List.mem_rotate.mp (List.mem_of_mem_take hv))
      rw [List.getD_eq_getElem _ _ (by simp [ascInvTable, hvlt])]; simp [ascInvTable]
    have hY_eq : cr.Y_sub φ =
        (cropBanksDet rc.Ω_g (pt (lhRayX idx.r φ 0)) (pt (lhRayX idx.r φ (idx.r - 1)))
          (pt (lhRayY idx.r φ (idx.r - 1))) (pt (lhRayY idx.r φ 0))).2.map rc.keptV.idxOf := by
      rw [hcr_Y_sub φ, (Prod.mk.inj hbanks).2, hrc_vInv]
      apply List.map_congr_left; intro v hv
      have hvlt := hΩ_lt v (List.mem_rotate.mp (List.mem_of_mem_drop (List.mem_of_mem_take hv)))
      rw [List.getD_eq_getElem _ _ (by simp [ascInvTable, hvlt])]; simp [ascInvTable]
    have hptX : ∀ (j : ℕ) (hj : j < idx.r),
        pt (lhRayX idx.r φ j) =
          (lhRadX idx H.hK φ ⟨j, hj⟩).verts[lhB0 idx cc.ring.rc.Ω_g (lhRadX idx H.hK φ ⟨j, hj⟩)]'(
            Nat.lt_of_succ_lt (cc.lcr.hbX0 φ ⟨j, hj⟩)) := fun j hj => by
      have h := lhCrop_ptX H cc.ring cc.lcr φ hj
      rw [letterHandleCropDet_bX0, ← hrc_eq, hrc_b0] at h
      exact h
    have hptY : ∀ (j : ℕ) (hj : j < idx.r),
        pt (lhRayY idx.r φ j) =
          (lhRadY idx H.hK φ ⟨j, hj⟩).verts[lhB0 idx cc.ring.rc.Ω_g (lhRadY idx H.hK φ ⟨j, hj⟩)]'(
            Nat.lt_of_succ_lt (cc.lcr.hbY0 φ ⟨j, hj⟩)) := fun j hj => by
      have h := lhCrop_ptY H cc.ring cc.lcr φ hj
      rw [letterHandleCropDet_bY0, ← hrc_eq, hrc_b0] at h
      exact h
    have hord : let L := rc.Ω_g.rotate (rc.Ω_g.idxOf (pt (lhRayX idx.r φ 0)))
        L.idxOf (pt (lhRayX idx.r φ (idx.r - 1))) < L.idxOf (pt (lhRayY idx.r φ (idx.r - 1))) ∧
        L.idxOf (pt (lhRayY idx.r φ (idx.r - 1))) < L.idxOf (pt (lhRayY idx.r φ 0)) ∧
        L.idxOf (pt (lhRayY idx.r φ 0)) < L.length := by
      dsimp only
      rw [hrc_eq, cc.ring.hΩ_eq, hptX 0 (by wr_omega), hptX (idx.r - 1) (by wr_omega),
        hptY (idx.r - 1) (by wr_omega), hptY 0 (by wr_omega)]
      fin_cases φ
      · exact cc.lcr.hordA.2.1
      · exact cc.lcr.hordB.2.1
    have hPcrop : cr.P_crop φ = lcCropTxDet idx.L (φ.1 * idx.r) idx.r
        ((List.range idx.r).map fun j => b0.getD (lhRayX idx.r φ j) 0)
        ((List.range idx.r).map fun j => b0.getD (lhRayY idx.r φ j) 0)
        rc.vInv rc.eInv := by
      rw [hcr_P_crop φ]
      simp only [lcCropTxDet, Transaction.mk.injEq]
      apply List.map_congr_left; intro j hj
      rw [List.mem_range] at hj
      have hb1 : ((List.range idx.r).map fun j => b0.getD (lhRayX idx.r φ j) 0).getD j 0 =
          b0.getD (lhRayX idx.r φ j) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hj])]; simp
      have hb2 : ((List.range idx.r).map fun j => b0.getD (lhRayY idx.r φ j) 0).getD j 0 =
          b0.getD (lhRayY idx.r φ j) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hj])]; simp
      rw [hb1, hb2, hbx j, hby j]
      rfl
    exact ⟨hX_eq, hY_eq, hord, hPcrop⟩
  · -- Kept edges endpoints in vMask_g
    intro e he
    have he_lt := ((mem_ascCompactList G.m rc.eMask_g e).mp (hrc_keptE ▸ he)).1
    have he_nz := ((mem_ascCompactList G.m rc.eMask_g e).mp (hrc_keptE ▸ he)).2
    have he_in := (cc.ring.heMask_iff e he_lt).mp (hrc_eq ▸ he_nz)
    obtain ⟨_, h1, h2⟩ := hIg_sub.2 e he_in
    have h1lt := hIg_sub.1 _ h1
    have h2lt := hIg_sub.1 _ h2
    exact ⟨he_lt, h1lt, h2lt, hrc_eq.symm ▸ (cc.ring.hvMask_iff _ h1lt).mpr h1,
      hrc_eq.symm ▸ (cc.ring.hvMask_iff _ h2lt).mpr h2⟩
  · -- Ω_g vertices in vMask_g
    intro v hv
    have hvlt := hΩ_lt v hv
    rw [hrc_eq, cc.ring.hΩ_eq] at hv
    exact ⟨hvlt, hrc_eq.symm ▸ (cc.ring.hvMask_iff v hvlt).mpr
      (Or.inl (Or.inl ((cc.ring.rc.hΩ_track v).mp hv)))⟩
  · -- Cr0.verts in vMask_g
    intro v hv
    have hvlt := (idx.hN.grounded r0_fin).1.2.2.2.2.1 v hv
    refine ⟨hvlt, hrc_eq.symm ▸ (cc.ring.hvMask_iff v hvlt).mpr ?_⟩
    have hlt : r0_fin < g_fin := by
      change idx.c + 1 < idx.c + Wall.lemma106L idx.p + 1
      dsimp only [Wall.lemma106L]; wr_omega
    have hpart := T.lemma_10_3_part1 idx.hR hCyl idx.arcChoice idx.hN hlt
    obtain ⟨_, _, _, hV_union, _, _, _, _, _⟩ :=
      T.inner_outer_partition idx.hR hCyl idx.arcChoice hFg_cyc (idx.hN.separates g_fin)
    have hv_in_Fg : v ∈ (T.innerSubgraph idx.arcChoice F_g).verts := by
      have hmem : v ∈ (T.innerSubgraph idx.arcChoice F_g).verts ∪ (T.outerSubgraph idx.arcChoice F_g).verts := by
        rw [hV_union]; exact hvlt
      exact hmem.resolve_right fun hO => Set.disjoint_left.mp hpart.1 (Or.inr hv) (Or.inl hO)
    rw [cc.ring.rc.hΓ_eq]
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
    · exact Or.inl (Or.inr ⟨i, (T.posTrace_sameFaceSide_iff F_g _ _).mpr hi, hvcell⟩)
    · exact Or.inr ⟨z, hlab, (T.posTrace_sameFaceSide_iff F_g _ _).mpr hz⟩
  · -- Linkage paths restriction preconditions for both families
    intro φ j hj
    let Q := idx.L.getD (φ.1 * idx.r + j) ⟨[], []⟩
    have hQ_path : Q.IsPathIn G {v | v < G.n} {e | e < G.m} :=
      (letterHandle_L_spec H.hlink φ ⟨j, hj⟩).1
    have hQ_E : Q.edges.length + 1 = Q.verts.length := hQ_path.2.2.1
    have hba_eq : b0.getD (lhRayX idx.r φ j) 0 = lhB0 idx cc.ring.rc.Ω_g (lhRadX idx H.hK φ ⟨j, hj⟩) := by
      have h := cc.hbX0_eq φ ⟨j, hj⟩
      rw [letterHandleCropDet_bX0, ← hrc_eq, hrc_b0] at h
      exact h
    have hbb_eq : b0.getD (lhRayY idx.r φ j) 0 = lhB0 idx cc.ring.rc.Ω_g (lhRadY idx H.hK φ ⟨j, hj⟩) := by
      have h := cc.hbY0_eq φ ⟨j, hj⟩
      rw [letterHandleCropDet_bY0, ← hrc_eq, hrc_b0] at h
      exact h
    rw [hba_eq, hbb_eq]
    obtain ⟨hsub_len, _, _, hQsub_path, _, _, _, hpush⟩ := cc.lcr.hcrop_P φ ⟨j, hj⟩
    have hkeptV_len : rc.keptV.length = cc.ring.rc.S_g.graph.n := by
      rw [← cc.ring.hS_g_eq, ← hrc_eq, hrc_S_g, hrc_keptV]; rfl
    have hkeptE_len : rc.keptE.length = cc.ring.rc.S_g.graph.m := by
      rw [← cc.ring.hS_g_eq, ← hrc_eq, hrc_S_g, hrc_keptE]; simp [compactSocietyDet, compactGraphDet, Graph.m]
    refine ⟨hQ_E, hsub_len, hQ_path.2.2.2.1, fun e he => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      exact (hQ_path.2.2.2.2 ⟨i, hi⟩).1, ?_, ?_⟩
    · intro v hv
      have hsub_v : v ∈ (Q.subpath (lhB0 idx cc.ring.rc.Ω_g (lhRadX idx H.hK φ ⟨j, hj⟩))
          (Q.verts.length - 1 - lhB0 idx cc.ring.rc.Ω_g (lhRadY idx H.hK φ ⟨j, hj⟩))).verts := by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
        simp only [List.length_take, List.length_drop] at hk
        simp only [Path.subpath, List.mem_map, List.mem_range]
        refine ⟨k, by dsimp only [Q] at hQ_E ⊢; wr_omega, ?_⟩
        rw [List.getD_eq_getElem _ _ (by dsimp only [Q] at hQ_E ⊢; wr_omega), List.getElem_take, List.getElem_drop]
      rw [← hpush] at hsub_v
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hsub_v
      have hult : u < cc.ring.rc.S_g.graph.n := hQsub_path.2.2.2.1 u hu
      have hmem_k : cc.ring.rc.emb.vEmb u ∈ rc.keptV := by
        rw [← cc.ring.hkeptV_getD u hult, ← hrc_eq, List.getD_eq_getElem _ _ (hkeptV_len.symm ▸ hult)]
        exact List.getElem_mem _
      exact ((mem_ascCompactList G.n rc.vMask_g _).mp (hrc_keptV ▸ hmem_k)).2
    · intro e he
      have hsub_e : e ∈ (Q.subpath (lhB0 idx cc.ring.rc.Ω_g (lhRadX idx H.hK φ ⟨j, hj⟩))
          (Q.verts.length - 1 - lhB0 idx cc.ring.rc.Ω_g (lhRadY idx H.hK φ ⟨j, hj⟩))).edges := by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
        simp only [List.length_take, List.length_drop] at hk
        simp only [Path.subpath, List.mem_map, List.mem_range]
        refine ⟨k, by dsimp only [Q] at hQ_E ⊢; wr_omega, ?_⟩
        rw [List.getD_eq_getElem _ _ (by dsimp only [Q] at hQ_E ⊢; wr_omega), List.getElem_take, List.getElem_drop]
      rw [← hpush] at hsub_e
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hsub_e
      have hult : u < cc.ring.rc.S_g.graph.m := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
        exact (hQsub_path.2.2.2.2 ⟨i, hi⟩).1
      have hmem_k : cc.ring.rc.emb.eEmb u ∈ rc.keptE := by
        rw [← cc.ring.hkeptE_getD u hult, ← hrc_eq, List.getD_eq_getElem _ _ (hkeptE_len.symm ▸ hult)]
        exact List.getElem_mem _
      exact ((mem_ascCompactList G.m rc.eMask_g _).mp (hrc_keptE ▸ hmem_k)).2

end

end MinorDecomp
