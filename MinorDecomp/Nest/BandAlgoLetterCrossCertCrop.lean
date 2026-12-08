/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertAnnulus
public import MinorDecomp.Nest.BandAlgoLetterHandleCertRing
public import MinorDecomp.Nest.Lemma107LetterCrop
public import MinorDecomp.Nest.Lemma107LetterCrossIn
import MinorDecomp.Nest.BandAlgoLetterHandleCertCrop
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Certification for Crosscap Lemma 10.7 (`BandAlgoLetterCrossCertCrop`)

Certifies Stage 1 (`letterCrossCropDet`) against `letterRingCropDet_cert` and
`letterCrossCrop_of_rc`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

lemma surfaceWordPairs_crosscap_eq {K r : ℕ} (hK : (BandKind.letter .crosscap).blocks * r ≤ K) :
    surfaceWordPairs [.crosscap] r =
      bandRayPairs (.letter .crosscap) r (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) := by
  rw [letterCross_bandRayPairs]
  have h1 : surfaceWordPairs [.crosscap] r = (List.range r).map (fun j => (j, r + j)) := by
    simp [surfaceWordPairs, surfaceWordPairsAux]
  rw [h1]
  apply List.ext_getElem (by simp)
  intro i h1' h2'
  simp [letterBlkX, letterBlkY]

/-! ## 1. `LetterCrossCropCert` -/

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

end

/-! ## 2. Relating `letterCrossCropDet` to `letterRingCropDet idx (2 * idx.r)` -/

private lemma cross_ring_align (idx : Lemma107Idx) (hr : 2 ≤ idx.r) :
    let cr := letterCrossCropDet idx
    let rc := letterRingCropDet idx (2 * idx.r)
    cr.g = rc.g ∧ cr.Ω_g = rc.Ω_g ∧ cr.M_out = rc.M_out ∧
    cr.outer_out = rc.outer_out ∧ cr.hole_out = rc.hole_out ∧
    cr.outerCells = rc.outerCells ∧ cr.S_g = rc.S_g ∧
    cr.keptV = rc.keptV ∧ cr.keptE = rc.keptE ∧ cr.vInv = rc.vInv ∧ cr.eInv = rc.eInv ∧
    cr.vMask_g = rc.vMask_g ∧ cr.eMask_g = rc.eMask_g ∧ cr.mCI0 = rc.mCI0 ∧
    (∀ j < idx.r, cr.bX0.getD j 0 = rc.b0.getD j 0) ∧
    (∀ j < idx.r, cr.bY0.getD j 0 = rc.b0.getD (idx.r + j) 0) ∧
    (cr.X_g, cr.Y_g) = cropBanksDet rc.Ω_g
      ((lhRay idx 0).verts.getD (rc.b0.getD 0 0) 0)
      ((lhRay idx (idx.r - 1)).verts.getD (rc.b0.getD (idx.r - 1) 0) 0)
      ((lhRay idx idx.r).verts.getD (rc.b0.getD idx.r 0) 0)
      ((lhRay idx (idx.r + (idx.r - 1))).verts.getD (rc.b0.getD (idx.r + (idx.r - 1)) 0) 0) ∧
    cr.X_sub = cr.X_g.map (fun v => rc.vInv.getD v 0) ∧
    cr.Y_sub = cr.Y_g.map (fun v => rc.vInv.getD v 0) ∧
    cr.P_crop = ⟨(List.range idx.r).map fun j =>
      cropLinkagePathDet (cr.bX0.getD j 0) (cr.bY0.getD j 0)
        rc.vInv rc.eInv (idx.L.getD j ⟨[], []⟩)⟩ := by
  have hget : ∀ (f : ℕ → ℕ) (n k : ℕ), k < n →
      ((List.range n).map f).getD k 0 = f k := fun f n k hk => by
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
  have hX : ∀ (omMask : List ℕ) (j : ℕ), j < idx.r →
      ((List.range idx.r).map fun j => lastIdxInMask omMask (lhRay idx j).verts).getD j 0 =
      ((List.range (2 * idx.r)).map fun k => lastIdxInMask omMask (lhRay idx k).verts).getD j 0 := by
    intro omMask j hj
    rw [hget _ _ _ hj, hget _ _ _ (by wr_omega)]
  have hY : ∀ (omMask : List ℕ) (j : ℕ), j < idx.r →
      ((List.range idx.r).map fun j => lastIdxInMask omMask (lhRay idx (idx.r + j)).verts).getD j 0 =
      ((List.range (2 * idx.r)).map fun k => lastIdxInMask omMask (lhRay idx k).verts).getD (idx.r + j) 0 := by
    intro omMask j hj
    rw [hget _ _ _ hj, hget _ _ _ (by wr_omega)]
  unfold letterCrossCropDet letterRingCropDet
  dsimp only [lhRing, lhRay] at hX hY ⊢
  have h0 : ∀ omMask, ((List.range idx.r).map fun j => lastIdxInMask omMask
      (if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩).verts).getD 0 0 =
      ((List.range (2 * idx.r)).map fun k => lastIdxInMask omMask
        (if h : k < idx.K then idx.P ⟨k, h⟩ else ⟨[], []⟩).verts).getD 0 0 :=
    fun omMask => hX omMask 0 (by wr_omega)
  have h1 : ∀ omMask, ((List.range idx.r).map fun j => lastIdxInMask omMask
      (if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩).verts).getD (idx.r - 1) 0 =
      ((List.range (2 * idx.r)).map fun k => lastIdxInMask omMask
        (if h : k < idx.K then idx.P ⟨k, h⟩ else ⟨[], []⟩).verts).getD (idx.r - 1) 0 :=
    fun omMask => hX omMask (idx.r - 1) (by wr_omega)
  have h2 : ∀ omMask, ((List.range idx.r).map fun j => lastIdxInMask omMask
      (if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩).verts).getD 0 0 =
      ((List.range (2 * idx.r)).map fun k => lastIdxInMask omMask
        (if h : k < idx.K then idx.P ⟨k, h⟩ else ⟨[], []⟩).verts).getD idx.r 0 :=
    fun omMask => by simpa [Nat.add_zero] using hY omMask 0 (by wr_omega)
  have h3 : ∀ omMask, ((List.range idx.r).map fun j => lastIdxInMask omMask
      (if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩).verts).getD (idx.r - 1) 0 =
      ((List.range (2 * idx.r)).map fun k => lastIdxInMask omMask
        (if h : k < idx.K then idx.P ⟨k, h⟩ else ⟨[], []⟩).verts).getD (idx.r + (idx.r - 1)) 0 :=
    fun omMask => hY omMask (idx.r - 1) (by wr_omega)
  simp only [h0, h1, h2, h3, Nat.add_zero]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, fun j hj => hX _ j hj, fun j hj => hY _ j hj,
    trivial, trivial, trivial, trivial⟩

/-! ## 3. `letterCrossCropDet_cert` -/

public section

set_option maxHeartbeats 800000 in
/-- **Bullet 1 (`letterCrossCropDet_cert`):** certifies Stage 1 (`letterCrossCropDet idx`) against
`letterRingCropDet_cert` and `letterCrossCrop_of_rc`. -/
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
  have h2rK : 2 * idx.r ≤ idx.K := by simpa [letterCross_blocks] using hK
  have hr2 : 2 ≤ idx.r := by
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L idx.p
    have h2 : 8 * 1 * 10 ≤ wallBandStepD idx.p * idx.n :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (wall_lemma106A_pos idx.p)) hn)
        (Nat.mul_le_mul_right idx.n h1)
    wr_omega
  let blk : Fin ((BandKind.letter .crosscap).blocks * idx.r) → Fin idx.K :=
    fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩
  have hblk : StrictMono blk := fun a b hab => hab
  have hlink : IsRayLinkage idx.S idx.P (bandRayPairs (.letter .crosscap) idx.r blk) idx.L
      (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, hc⟩) := by
    rw [hℓ] at hlink0; rwa [surfaceWordPairs_crosscap_eq hK] at hlink0
  have hL_len : idx.L.length = ((BandKind.letter .crosscap).pairs idx.r).length := by
    have h1 := hlink.2.1.1; rw [bandRayPairs] at h1; simpa using h1
  have hin : ∀ k i, (blk i).1 < (idx.gap k).1 := fun k i => by
    have h1 := hgap_ge k; rw [hℓ] at h1
    have hi : i.1 < 2 * idx.r := by simpa [letterCross_blocks] using i.2
    simp [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps] at h1
    change i.1 < (idx.gap k).1; wr_omega
  let radX : Fin idx.r → Path := fun j => idx.P (letterBlkX blk j)
  let radY : Fin idx.r → Path := fun j => idx.P (letterBlkY blk j)
  have hradX : ∀ j : Fin idx.r, lhRay idx j.1 = radX j := fun j =>
    lhRay_of_lt idx (by wr_omega : j.1 < idx.K)
  have hradY : ∀ j : Fin idx.r, lhRay idx (idx.r + j.1) = radY j := fun j =>
    lhRay_of_lt idx (by wr_omega : idx.r + j.1 < idx.K)
  have hradY0 : lhRay idx idx.r = radY ⟨0, by wr_omega⟩ := by
    simpa [Nat.add_zero] using hradY ⟨0, by wr_omega⟩
  have mkLcr : ∀ (rc : RingCropData idx.T idx.hR idx.arcChoice idx.hN
      ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt hn hc_room⟩),
      Nonempty (LetterCrossCrop idx.T idx.hR idx.arcChoice hn hs idx.hN hc_room
        (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩) radX radY Fin.elim0
        (fun k => idx.P (idx.gap k)) rc
        (fun j => lastIdxInMask (markListMask idx.S.graph.n rc.Ω_g) (radX j).verts)
        (fun j => lastIdxInMask (markListMask idx.S.graph.n rc.Ω_g) (radY j).verts)) := fun rc => by
    have hlastX := fun j => letterRing_lastIdx idx.T idx.hR hCyl idx.arcChoice hs idx.hN
      ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt hn hc_room⟩ (by dsimp; wr_omega) rc (hP.1 (letterBlkX blk j))
    have hlastY := fun j => letterRing_lastIdx idx.T idx.hR hCyl idx.arcChoice hs idx.hN
      ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt hn hc_room⟩ (by dsimp; wr_omega) rc (hP.1 (letterBlkY blk j))
    exact letterCrossCrop_of_rc idx.T hS idx.hR hCyl idx.arcChoice hn hs idx.hN hc_room hr
      (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩) radX radY Fin.elim0 (fun k => idx.P (idx.gap k))
      (fun j => hP.1 _) (fun j => hP.1 _) (fun j => j.elim0) (fun k => hP.1 _)
      (letterCross_all_disj hP hblk hgap hin) (letterCross_all_cyc hP hblk hgap hin)
      idx.L (fun t : Fin (letterCrossSel blk).length => idx.P (letterCrossSel blk)[t])
      (letterCross_L_path hL_len hlink) (letterCross_L_disj' hL_len hlink) (fun _ => hP.1 _)
      (fun a b hab => hP.2.1 _ _ fun h => hab (Fin.ext ((List.Nodup.getElem_inj_iff (letterCrossSel_nodup blk hblk)).mp h)))
      (letterCross_cot hlink) (letterCross_P_in_crop hL_len hlink hblk) (letterCross_P_disj hlink)
      rc _ _ (fun j => (hlastX j).2.1) (fun j => (hlastY j).2.1)
      (fun j => (hlastX j).2.2.1) (fun j => (hlastY j).2.2.1)
      (fun j => (hlastX j).2.2.2) (fun j => (hlastY j).2.2.2)
  have hord : ∀ rc : RingCropData idx.T idx.hR idx.arcChoice idx.hN
      ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt hn hc_room⟩,
      (rc.Ω_g.rotate (rc.Ω_g.idxOf (letterRingPt idx rc.Ω_g 0))).idxOf
          (letterRingPt idx rc.Ω_g (idx.r - 1)) <
        (rc.Ω_g.rotate (rc.Ω_g.idxOf (letterRingPt idx rc.Ω_g 0))).idxOf
          (letterRingPt idx rc.Ω_g idx.r) := fun rc => by
    obtain ⟨lcr⟩ := mkLcr rc
    have hp0 : letterRingPt idx rc.Ω_g 0 = lcr.x0_v := by
      unfold letterRingPt; rw [hradX ⟨0, by wr_omega⟩,
        List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbX0 ⟨0, by wr_omega⟩)), ← lcr.hx0_v]
    have hp1 : letterRingPt idx rc.Ω_g (idx.r - 1) =
        (radX ⟨idx.r - 1, by wr_omega⟩).verts[lastIdxInMask (markListMask idx.S.graph.n rc.Ω_g)
          (radX ⟨idx.r - 1, by wr_omega⟩).verts]'(Nat.lt_of_succ_lt (lcr.hbX0 ⟨idx.r - 1, by wr_omega⟩)) := by
      unfold letterRingPt; rw [hradX ⟨idx.r - 1, by wr_omega⟩,
        List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbX0 ⟨idx.r - 1, by wr_omega⟩))]
    have hp2 : letterRingPt idx rc.Ω_g idx.r =
        (radY ⟨0, by wr_omega⟩).verts[lastIdxInMask (markListMask idx.S.graph.n rc.Ω_g)
          (radY ⟨0, by wr_omega⟩).verts]'(Nat.lt_of_succ_lt (lcr.hbY0 ⟨0, by wr_omega⟩)) := by
      unfold letterRingPt; rw [hradY0,
        List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbY0 ⟨0, by wr_omega⟩))]
    rw [hp0, hp1, hp2]; exact lcr.hidx_xy.1
  obtain ⟨ring⟩ := letterRingCropDet_cert idx hn hCyl hs hc_room hP h2rK hr2 (by wr_omega) hord
  obtain ⟨lcr⟩ := mkLcr ring.rc
  obtain ⟨hg, hΩ, hMout, hout, hhole, hcells, hSg, hKV, hKE, hVI, hEI, hVM, hEM, hmCI,
    hbX, hbY, hbanks, hXsub, hYsub, hPcrop⟩ := cross_ring_align idx hr2
  have hbX_eq : ∀ j : Fin idx.r, (letterCrossCropDet idx).bX0.getD j.1 0 =
      lastIdxInMask (markListMask idx.S.graph.n ring.rc.Ω_g) (radX j).verts := fun j => by
    rw [hbX j.1 j.2, ring.hb0_eq j.1 (by wr_omega), hradX j]
  have hbY_eq : ∀ j : Fin idx.r, (letterCrossCropDet idx).bY0.getD j.1 0 =
      lastIdxInMask (markListMask idx.S.graph.n ring.rc.Ω_g) (radY j).verts := fun j => by
    rw [hbY j.1 j.2, ring.hb0_eq (idx.r + j.1) (by wr_omega), hradY j]
  have hXY_eq : ((letterCrossCropDet idx).X_g, (letterCrossCropDet idx).Y_g) = (lcr.X_g, lcr.Y_g) := by
    rw [hbanks, ring.hΩ_eq,
      ring.hb0_eq 0 (by wr_omega), ring.hb0_eq (idx.r - 1) (by wr_omega),
      ring.hb0_eq idx.r (by wr_omega), ring.hb0_eq (idx.r + (idx.r - 1)) (by wr_omega),
      hradX ⟨0, by wr_omega⟩, hradX ⟨idx.r - 1, by wr_omega⟩,
      hradY0, hradY ⟨idx.r - 1, by wr_omega⟩,
      List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbX0 ⟨0, by wr_omega⟩)),
      List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbX0 ⟨idx.r - 1, by wr_omega⟩)),
      List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbY0 ⟨0, by wr_omega⟩)),
      List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (lcr.hbY0 ⟨idx.r - 1, by wr_omega⟩))]
    exact Prod.ext (by rw [← lcr.hx0_v]; exact lcr.hXg_eq.symm)
      (by rw [← lcr.hx0_v]; exact lcr.hYg_eq.symm)
  have hXg := (Prod.mk.inj hXY_eq).1
  have hYg := (Prod.mk.inj hXY_eq).2
  refine ⟨{
    rc := ring.rc, hM_out_node := ring.hM_out_node, hrings := ring.hrings
    bX0 := _, bY0 := _, lcr := lcr
    hg_eq := hg.trans ring.hg_eq, hΩ_eq := hΩ.trans ring.hΩ_eq
    hM_out_eq := hMout.trans ring.hM_out_eq
    houter_out_eq := hout.trans ring.houter_out_eq
    hhole_out_eq := hhole.trans ring.hhole_out_eq
    houterCells_eq := hcells.trans ring.houterCells_eq
    hS_g_eq := hSg.trans ring.hS_g_eq
    hkeptV_getD := fun u hu => by rw [hKV]; exact ring.hkeptV_getD u hu
    hkeptE_getD := fun i hi => by rw [hKE]; exact ring.hkeptE_getD i hi
    hvInv_getD := fun v hv => by rw [hVI]; exact ring.hvInv_getD v hv
    heInv_getD := fun e he => by rw [hEI]; exact ring.heInv_getD e he
    hvMask_len := by rw [hVM]; exact ring.hvMask_len
    hvMask_iff := fun v hv => by rw [hVM]; exact ring.hvMask_iff v hv
    heMask_len := by rw [hEM]; exact ring.heMask_len
    heMask_iff := fun e he => by rw [hEM]; exact ring.heMask_iff e he
    hbX0_eq := hbX_eq, hbY0_eq := hbY_eq
    hX_g_eq := hXg, hY_g_eq := hYg
    hX_sub_eq := by
      rw [hXsub, hXg]
      apply List.map_congr_left; intro v hv
      exact ring.hvInv_getD v (letterRing_Ω_lt idx.T idx.hR hCyl idx.arcChoice idx.hN _ ring.rc
        (List.mem_rotate.mp (lcr.hXY_sub_LΩ.subset (List.mem_append_left _ hv))))
    hY_sub_eq := by
      rw [hYsub, hYg]
      apply List.map_congr_left; intro v hv
      exact ring.hvInv_getD v (letterRing_Ω_lt idx.T idx.hR hCyl idx.arcChoice idx.hN _ ring.rc
        (List.mem_rotate.mp (lcr.hXY_sub_LΩ.subset (List.mem_append_right _ hv))))
    hP_crop_eq := by
      rw [hPcrop]; unfold letterCropTx letterCropPath
      apply congrArg Transaction.mk; apply List.ext_getElem (by simp)
      intro j h1 _; have hj : j < idx.r := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [hbX_eq ⟨j, hj⟩, hbY_eq ⟨j, hj⟩]
      have hspec_j := (letterCross_L_spec hlink ⟨j, hj⟩).1
      have hcp_j := (lcr.hcrop_P ⟨j, hj⟩).1
      exact cropLinkagePathDet_eq ring.rc.emb ring.hvInv_getD ring.heInv_getD hspec_j (by wr_omega) (by wr_omega)
    hmCI0_len := by rw [hmCI]; exact ring.hmCI0_len
    hmCI0_iff := fun u hu => by rw [hmCI]; exact ring.hmCI0_iff u hu
  }⟩

end

end MinorDecomp
