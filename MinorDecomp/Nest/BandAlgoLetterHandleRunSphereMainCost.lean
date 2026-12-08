/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereMainSpace

import MinorDecomp.Nest.BandAlgoLetterHandleCertFront
import MinorDecomp.Nest.BandAlgoLetterHandleCertLevels
import MinorDecomp.Nest.BandAlgoLetterHandleRunMainAux
import MinorDecomp.Nest.BandAlgoLetterRunSphereCells
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Handle Main Pure Lemmas — Part 3: Level Contacts and Linear Cost Bounds

Proves the per-level contact / capacity bounds (`lhRunSphMain_prepRayCap_le`,
`lhRunSphMain_prepRailCap_le`, `lhRunSphMain_levelContacts`, `lhRunSphMain_midEdge_and_capD`) and
the exact total linear Stage (d) cost bound `lhRunSphMain_cost_le` showing that the sum of all
eight Stage (d) sub-procedure costs plus top-level glue is at most `lhRunSphereCost idx st`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

private lemma lhRunSphMain_cylRay_eq (idx : Lemma107Idx) (k : ℕ) (hk : k < idx.K) :
    (Path.mk ((lhRunSphMain_cylPs idx).getD (9 + 2 * idx.s + k) [])
      ((lhRunSphMain_cylPs idx).getD (9 + 2 * idx.s + idx.K + k) [])) =
      lhRay idx k := by
  have h1 := cylParts_getD_rayVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨k, hk⟩
  have h2 := cylParts_getD_rayEdges idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨k, hk⟩
  unfold lhRay
  rw [dite_eq_left hk]
  cases hP : idx.P ⟨k, hk⟩ with
  | mk vs es =>
    simp only [hP] at h1 h2
    simp only [Nat.add_assoc] at h1 h2 ⊢
    rw [h1, h2]

public section

/-- Auxiliary: `lhRunSphPrepRayOff rIn 8 ≤ 18 * idx.cylEnc.length`. -/
theorem lhRunSphMain_prepRayCap_le (idx : Lemma107Idx) (st : LetterHandleStripOut) (i : ℕ) :
    lhRunSphPrepRayOff
      ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n, (letterHandleCropDet idx).ring.g, i,
       (lhRcD idx st 0).selAll, (lhRcD idx st 1).selAll, (letterHandleCropDet idx).ring.b0,
       18 * idx.cylEnc.length⟩ 8 ≤ 18 * idx.cylEnc.length := by
  unfold lhRunSphPrepRayOff lhRunSphPrepRing lhRunSphPrepRads lhRunSphPrepRayIdxs
  simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
    List.sum_cons, List.sum_nil]
  have h : ∀ k, ((lhRunSphMain_cylPs idx).getD k []).length ≤ idx.cylEnc.length :=
    lhRunSphMain_encParts_part_le (lhRunSphMain_cylPs idx)
  have := h (9 + (letterHandleCropDet idx).ring.g + 1 + i)
  have := h (9 + idx.s + (letterHandleCropDet idx).ring.g + 1 + i)
  have := h (9 + 2 * idx.s + (lhRcD idx st 0).selAll.getD (2 + i) 0)
  have := h (9 + 2 * idx.s + idx.K + (lhRcD idx st 0).selAll.getD (2 + i) 0)
  have := h (9 + 2 * idx.s + (lhRcD idx st 0).selAll.getD (8 * idx.n - 3 - i) 0)
  have := h (9 + 2 * idx.s + idx.K + (lhRcD idx st 0).selAll.getD (8 * idx.n - 3 - i) 0)
  have := h (9 + 2 * idx.s + (idx.r + (lhRcD idx st 1).selAll.getD (2 + i) 0))
  have := h (9 + 2 * idx.s + idx.K + (idx.r + (lhRcD idx st 1).selAll.getD (2 + i) 0))
  have := h (9 + 2 * idx.s + (idx.r + (lhRcD idx st 1).selAll.getD (8 * idx.n - 3 - i) 0))
  have := h (9 + 2 * idx.s + idx.K + (idx.r + (lhRcD idx st 1).selAll.getD (8 * idx.n - 3 - i) 0))
  have := h (9 + 2 * idx.s + (3 * idx.r - 1 - (lhRcD idx st 0).selAll.getD (2 + i) 0))
  have := h (9 + 2 * idx.s + idx.K + (3 * idx.r - 1 - (lhRcD idx st 0).selAll.getD (2 + i) 0))
  have := h (9 + 2 * idx.s + (3 * idx.r - 1 - (lhRcD idx st 0).selAll.getD (8 * idx.n - 3 - i) 0))
  have := h (9 + 2 * idx.s + idx.K + (3 * idx.r - 1 - (lhRcD idx st 0).selAll.getD (8 * idx.n - 3 - i) 0))
  have := h (9 + 2 * idx.s + (4 * idx.r - 1 - (lhRcD idx st 1).selAll.getD (2 + i) 0))
  have := h (9 + 2 * idx.s + idx.K + (4 * idx.r - 1 - (lhRcD idx st 1).selAll.getD (2 + i) 0))
  have := h (9 + 2 * idx.s + (4 * idx.r - 1 - (lhRcD idx st 1).selAll.getD (8 * idx.n - 3 - i) 0))
  have := h (9 + 2 * idx.s + idx.K + (4 * idx.r - 1 - (lhRcD idx st 1).selAll.getD (8 * idx.n - 3 - i) 0))
  wr_omega

/-- Auxiliary: `lhRunSphPrepRailOff rails 4 ≤ 4 * rTot`. -/
theorem lhRunSphMain_prepRailCap_le (idx : Lemma107Idx) (st : LetterHandleStripOut) (i : ℕ) :
    let rc := lhRcD idx st
    let rTot := (Transaction.mk (rc 0).rails_S).encode.length +
      (Transaction.mk (rc 1).rails_S).encode.length
    lhRunSphPrepRailOff
      (lhRunSphPrepRailsList ⟨(rc 0).rails_S, (rc 1).rails_S, idx.n, i, 4 * rTot⟩) 4 ≤
      4 * rTot := by
  unfold lhRunSphPrepRailOff lhRunSphPrepRailsList
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  have h0 := lhRunSphMain_tx_path_le (Transaction.mk (lhRcD idx st 0).rails_S) (2 + i)
  have h1 := lhRunSphMain_tx_path_le (Transaction.mk (lhRcD idx st 0).rails_S) (8 * idx.n - 3 - i)
  have h2 := lhRunSphMain_tx_path_le (Transaction.mk (lhRcD idx st 1).rails_S) (2 + i)
  have h3 := lhRunSphMain_tx_path_le (Transaction.mk (lhRcD idx st 1).rails_S) (8 * idx.n - 3 - i)
  dsimp only at h0 h1 h2 h3
  wr_omega

/-- Per-level contact membership and `ax ≤ bx < rad.verts.length` bounds. -/
theorem lhRunSphMain_levelContacts (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) (i : ℕ) (hi : i < 3 * idx.n + 2) :
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rIn : LhRunSphPrepRaysInput :=
      ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n, cr.ring.g, i,
       (rc 0).selAll, (rc 1).selAll, cr.ring.b0, 18 * idx.cylEnc.length⟩
    let Ci := lhRunSphPrepRing rIn
    let rads := lhRunSphPrepRads rIn
    let bVals := lhRunSphPrepBVals rIn
    (∀ j < 8,
      (lhRunSphContactVerts idx.S.graph.n Ci.verts (rads.map Path.verts)).getD j 0 ∈ Ci.verts) ∧
    (∀ j < 8,
      (lhRunSphContactIdxs idx.S.graph.n Ci.verts (rads.map Path.verts)).getD j 0 ≤
        bVals.getD j 0 ∧
      bVals.getD j 0 < (rads.getD j ⟨[], []⟩).verts.length ∧
      bVals.getD j 0 ≤ (rads.getD j ⟨[], []⟩).edges.length) := by
  have f := lhRunSphereFacts_of idx hℓ hpre hst
  obtain ⟨H, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  wr_set su := lhSetup hrun
  have hn10 := f.hn10
  have h4rK := f.h4r_le_K
  have ha_lt : 2 + i < 8 * idx.n := by wr_omega
  have hb_lt : 8 * idx.n - 3 - i < 8 * idx.n := by wr_omega
  have hring : lhRunSphPrepRing
      ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n, (letterHandleCropDet idx).ring.g, i,
       (lhRcD idx st 0).selAll, (lhRcD idx st 1).selAll, (letterHandleCropDet idx).ring.b0,
       18 * idx.cylEnc.length⟩ =
      lhRingAtDet idx (letterHandleCropDet idx) i := by
    have hlt : (letterHandleCropDet idx).ring.g + 1 + i < idx.s := by have := f.hg_room; wr_omega
    have h1 := cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P
      ⟨(letterHandleCropDet idx).ring.g + 1 + i, hlt⟩
    have h2 := cylParts_getD_ringEdges idx.T idx.hR idx.arcChoice idx.hN idx.P
      ⟨(letterHandleCropDet idx).ring.g + 1 + i, hlt⟩
    unfold lhRunSphPrepRing lhRingAtDet lhRing
    rw [dite_eq_left hlt]
    cases hC : idx.C ⟨(letterHandleCropDet idx).ring.g + 1 + i, hlt⟩ with
    | mk vs es =>
      simp only [hC] at h1 h2
      simp only [Nat.add_assoc] at h1 h2 ⊢
      rw [h1, h2]
  have hOneX : ∀ (φ : Fin 2) (k : Fin (8 * idx.n)),
      let rad := lhRadXDet idx (lhRcD idx st) φ k.1
      let b := lhBxDet (letterHandleCropDet idx) (lhRcD idx st) φ k.1
      let Ci := lhRingAtDet idx (letterHandleCropDet idx) i
      rad.verts.getD (lastIdxInMask (markListMask idx.S.graph.n Ci.verts) rad.verts) 0 ∈ Ci.verts ∧
      lastIdxInMask (markListMask idx.S.graph.n Ci.verts) rad.verts ≤ b ∧
      b < rad.verts.length ∧ b ≤ rad.edges.length := by
    intro φ k
    dsimp only
    have hrad_eq := lhRadXDet_eq hrun φ k
    have hbx_eq := lhBxDet_eq hrun φ k
    have hax := letterHandle_contactX hrun su.cyc ⟨i, by wr_omega⟩ φ k
    have hring_eq := lhRingAtDet_eq hrun ⟨i, by wr_omega⟩
    have hax_lt : su.cyc.ax ⟨i, by wr_omega⟩ φ k < run.bX0 φ (run.sel φ k) :=
      su.cyc.hax ⟨i, by wr_omega⟩ φ k
    have hbx_lt := run.hbX0 φ (run.sel φ k)
    have hlen : (lhRadX idx H.hK φ (run.sel φ k)).edges.length + 1 =
        (lhRadX idx H.hK φ (run.sel φ k)).verts.length :=
      (H.hP.1 ⟨lhRayX idx.r φ (run.sel φ k),
        by have := (run.sel φ k).2; have := H.hK; unfold lhRayX; fin_cases φ <;> simp <;> wr_omega⟩).1.1.2.2.1
    have hC := su.cyc.hax_C ⟨i, by wr_omega⟩ φ k
    rw [hax, hrad_eq, hbx_eq, hring_eq]
    refine ⟨?_, by wr_omega, by wr_omega, by wr_omega⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact hC
  have hOneY : ∀ (φ : Fin 2) (k : Fin (8 * idx.n)),
      let rad := lhRadYDet idx (lhRcD idx st) φ k.1
      let b := lhByDet (letterHandleCropDet idx) (lhRcD idx st) φ k.1
      let Ci := lhRingAtDet idx (letterHandleCropDet idx) i
      rad.verts.getD (lastIdxInMask (markListMask idx.S.graph.n Ci.verts) rad.verts) 0 ∈ Ci.verts ∧
      lastIdxInMask (markListMask idx.S.graph.n Ci.verts) rad.verts ≤ b ∧
      b < rad.verts.length ∧ b ≤ rad.edges.length := by
    intro φ k
    dsimp only
    have hrad_eq := lhRadYDet_eq hrun φ k
    have hby_eq := lhByDet_eq hrun φ k
    have hay := letterHandle_contactY hrun su.cyc ⟨i, by wr_omega⟩ φ k
    have hring_eq := lhRingAtDet_eq hrun ⟨i, by wr_omega⟩
    have hay_lt : su.cyc.ay ⟨i, by wr_omega⟩ φ k < run.bY0 φ (run.sel φ k) :=
      su.cyc.hay ⟨i, by wr_omega⟩ φ k
    have hby_lt := run.hbY0 φ (run.sel φ k)
    have hlen : (lhRadY idx H.hK φ (run.sel φ k)).edges.length + 1 =
        (lhRadY idx H.hK φ (run.sel φ k)).verts.length :=
      (H.hP.1 ⟨lhRayY idx.r φ (run.sel φ k),
        by have := (run.sel φ k).2; have := H.hK; unfold lhRayY; fin_cases φ <;> simp <;> wr_omega⟩).1.1.2.2.1
    have hC := su.cyc.hay_C ⟨i, by wr_omega⟩ φ k
    rw [hay, hrad_eq, hby_eq, hring_eq]
    refine ⟨?_, by wr_omega, by wr_omega, by wr_omega⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact hC
  have hs0a : (lhRcD idx st 0).selAll.getD (2 + i) 0 < idx.r := f.hSel_lt 0 (2 + i) ha_lt
  have hs0b : (lhRcD idx st 0).selAll.getD (8 * idx.n - 3 - i) 0 < idx.r := f.hSel_lt 0 _ hb_lt
  have hs1a : (lhRcD idx st 1).selAll.getD (2 + i) 0 < idx.r := f.hSel_lt 1 (2 + i) ha_lt
  have hs1b : (lhRcD idx st 1).selAll.getD (8 * idx.n - 3 - i) 0 < idx.r := f.hSel_lt 1 _ hb_lt
  have hrads : lhRunSphPrepRads
      ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n, (letterHandleCropDet idx).ring.g, i,
       (lhRcD idx st 0).selAll, (lhRcD idx st 1).selAll, (letterHandleCropDet idx).ring.b0,
       18 * idx.cylEnc.length⟩ =
      [lhRadXDet idx (lhRcD idx st) 0 (2 + i), lhRadXDet idx (lhRcD idx st) 0 (8 * idx.n - 3 - i),
       lhRadXDet idx (lhRcD idx st) 1 (2 + i), lhRadXDet idx (lhRcD idx st) 1 (8 * idx.n - 3 - i),
       lhRadYDet idx (lhRcD idx st) 0 (2 + i), lhRadYDet idx (lhRcD idx st) 0 (8 * idx.n - 3 - i),
       lhRadYDet idx (lhRcD idx st) 1 (2 + i), lhRadYDet idx (lhRcD idx st) 1 (8 * idx.n - 3 - i)] := by
    simp only [lhRunSphPrepRads, lhRunSphPrepRayIdxs, List.map_cons, List.map_nil]
    rw [lhRunSphMain_cylRay_eq idx _ (by wr_omega), lhRunSphMain_cylRay_eq idx _ (by wr_omega),
        lhRunSphMain_cylRay_eq idx _ (by wr_omega), lhRunSphMain_cylRay_eq idx _ (by wr_omega),
        lhRunSphMain_cylRay_eq idx _ (by wr_omega), lhRunSphMain_cylRay_eq idx _ (by wr_omega),
        lhRunSphMain_cylRay_eq idx _ (by wr_omega), lhRunSphMain_cylRay_eq idx _ (by wr_omega)]
    simp only [lhRadXDet, lhRadYDet, lhRayX, lhRayY, lhSelDet, Fin.val_zero, Fin.val_one,
      zero_mul, zero_add, one_mul]
  have hbvals : lhRunSphPrepBVals
      ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n, (letterHandleCropDet idx).ring.g, i,
       (lhRcD idx st 0).selAll, (lhRcD idx st 1).selAll, (letterHandleCropDet idx).ring.b0,
       18 * idx.cylEnc.length⟩ =
      [lhBxDet (letterHandleCropDet idx) (lhRcD idx st) 0 (2 + i),
       lhBxDet (letterHandleCropDet idx) (lhRcD idx st) 0 (8 * idx.n - 3 - i),
       lhBxDet (letterHandleCropDet idx) (lhRcD idx st) 1 (2 + i),
       lhBxDet (letterHandleCropDet idx) (lhRcD idx st) 1 (8 * idx.n - 3 - i),
       lhByDet (letterHandleCropDet idx) (lhRcD idx st) 0 (2 + i),
       lhByDet (letterHandleCropDet idx) (lhRcD idx st) 0 (8 * idx.n - 3 - i),
       lhByDet (letterHandleCropDet idx) (lhRcD idx st) 1 (2 + i),
       lhByDet (letterHandleCropDet idx) (lhRcD idx st) 1 (8 * idx.n - 3 - i)] := by
    have hbX : ∀ φ s, (letterHandleCropDet idx).bX0 φ s =
        (letterHandleCropDet idx).ring.b0.getD (lhRayX idx.r φ s) 0 := fun _ _ => rfl
    have hbY : ∀ φ s, (letterHandleCropDet idx).bY0 φ s =
        (letterHandleCropDet idx).ring.b0.getD (lhRayY idx.r φ s) 0 := fun _ _ => rfl
    simp only [lhRunSphPrepBVals, lhRunSphPrepRayIdxs, List.map_cons, List.map_nil,
      lhBxDet, lhByDet, hbX, hbY, lhRayX, lhRayY, lhSelDet, Fin.val_zero, Fin.val_one,
      zero_mul, zero_add, one_mul]
  have hX0a := hOneX 0 ⟨2 + i, ha_lt⟩
  have hX0b := hOneX 0 ⟨8 * idx.n - 3 - i, hb_lt⟩
  have hX1a := hOneX 1 ⟨2 + i, ha_lt⟩
  have hX1b := hOneX 1 ⟨8 * idx.n - 3 - i, hb_lt⟩
  have hY0a := hOneY 0 ⟨2 + i, ha_lt⟩
  have hY0b := hOneY 0 ⟨8 * idx.n - 3 - i, hb_lt⟩
  have hY1a := hOneY 1 ⟨2 + i, ha_lt⟩
  have hY1b := hOneY 1 ⟨8 * idx.n - 3 - i, hb_lt⟩
  dsimp only
  rw [hring, hrads, hbvals]
  constructor
  · intro j hj
    match j, hj with
    | 0, _ => exact hX0a.1
    | 1, _ => exact hX0b.1
    | 2, _ => exact hX1a.1
    | 3, _ => exact hX1b.1
    | 4, _ => exact hY0a.1
    | 5, _ => exact hY0b.1
    | 6, _ => exact hY1a.1
    | 7, _ => exact hY1b.1
  · intro j hj
    match j, hj with
    | 0, _ => exact hX0a.2
    | 1, _ => exact hX0b.2
    | 2, _ => exact hX1a.2
    | 3, _ => exact hX1b.2
    | 4, _ => exact hY0a.2
    | 5, _ => exact hY0b.2
    | 6, _ => exact hY1a.2
    | 7, _ => exact hY1b.2

/-- Per-level mid-path edge-length and spliced cycle-length bounds (`capMid`, `capD`). -/
theorem lhRunSphMain_midEdge_and_capD (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) (i : ℕ) (hi : i < 3 * idx.n + 2) :
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rTot := (Transaction.mk (rc 0).rails_S).encode.length +
      (Transaction.mk (rc 1).rails_S).encode.length
    let rIn : LhRunSphPrepRaysInput :=
      ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n, cr.ring.g, i,
       (rc 0).selAll, (rc 1).selAll, cr.ring.b0, 18 * idx.cylEnc.length⟩
    let mIn : LhRunSphPrepRailsInput := ⟨(rc 0).rails_S, (rc 1).rails_S, idx.n, i, 4 * rTot⟩
    let oIn : LhRunSphOneCycleInput :=
      ⟨lhRunSphPrepRing rIn, idx.S.graph.n, lhRunSphPrepRads rIn, [], [], lhRunSphPrepBVals rIn,
       lhRunSphPrepRailsList mIn, [], [],
       12 * idx.cylEnc.length + 4 * rTot + 4, 8 * (2 * idx.cylEnc.length + rTot + 1)⟩
    (∀ j < 4, lhRunSphMidEdgeLen (lhRunSphOneMidsIn oIn) j ≤ 2 * idx.cylEnc.length + rTot) ∧
    lhRunSphMidOff (lhRunSphOneMidsIn oIn) 4 ≤ 8 * (2 * idx.cylEnc.length + rTot + 1) ∧
    ((lhRunSphOneSegs oIn).map fun P => P.edges.length).sum ≤
      12 * idx.cylEnc.length + 4 * rTot + 4 ∧
    (lhRunSphOneCycleOut oIn).verts.length ≤ 12 * idx.cylEnc.length + 4 * rTot + 4 := by
  have ⟨_, hAB⟩ := lhRunSphMain_levelContacts idx hℓ hpre hst i hi
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx st
  wr_set rTot := (Transaction.mk (rc 0).rails_S).encode.length +
    (Transaction.mk (rc 1).rails_S).encode.length
  wr_set rIn : LhRunSphPrepRaysInput :=
    ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n, cr.ring.g, i,
     (rc 0).selAll, (rc 1).selAll, cr.ring.b0, 18 * idx.cylEnc.length⟩
  wr_set mIn : LhRunSphPrepRailsInput := ⟨(rc 0).rails_S, (rc 1).rails_S, idx.n, i, 4 * rTot⟩
  wr_set oIn : LhRunSphOneCycleInput :=
    ⟨lhRunSphPrepRing rIn, idx.S.graph.n, lhRunSphPrepRads rIn, [], [], lhRunSphPrepBVals rIn,
     lhRunSphPrepRailsList mIn, [], [],
     12 * idx.cylEnc.length + 4 * rTot + 4, 8 * (2 * idx.cylEnc.length + rTot + 1)⟩
  have hradELe : ∀ j < 8, ((lhRunSphPrepRads rIn).getD j ⟨[], []⟩).edges.length ≤
      idx.cylEnc.length := by
    intro j hj
    have h := lhRunSphMain_encParts_part_le (lhRunSphMain_cylPs idx)
    match j, hj with
    | 0, _ => exact h _
    | 1, _ => exact h _
    | 2, _ => exact h _
    | 3, _ => exact h _
    | 4, _ => exact h _
    | 5, _ => exact h _
    | 6, _ => exact h _
    | 7, _ => exact h _
  have hrailELe : ∀ j < 4, ((lhRunSphPrepRailsList mIn).getD j ⟨[], []⟩).edges.length ≤ rTot := by
    intro j hj
    have h0 := lhRunSphMain_tx_path_le (Transaction.mk (rc 0).rails_S) (2 + i)
    have h1 := lhRunSphMain_tx_path_le (Transaction.mk (rc 0).rails_S) (8 * idx.n - 3 - i)
    have h2 := lhRunSphMain_tx_path_le (Transaction.mk (rc 1).rails_S) (2 + i)
    have h3 := lhRunSphMain_tx_path_le (Transaction.mk (rc 1).rails_S) (8 * idx.n - 3 - i)
    dsimp only at h0 h1 h2 h3
    match j, hj with
    | 0, _ => change ((rc 0).rails_S.getD (2 + i) ⟨[], []⟩).edges.length ≤ rTot; wr_omega
    | 1, _ => change ((rc 0).rails_S.getD (8 * idx.n - 3 - i) ⟨[], []⟩).edges.length ≤ rTot; wr_omega
    | 2, _ => change ((rc 1).rails_S.getD (2 + i) ⟨[], []⟩).edges.length ≤ rTot; wr_omega
    | 3, _ => change ((rc 1).rails_S.getD (8 * idx.n - 3 - i) ⟨[], []⟩).edges.length ≤ rTot; wr_omega
  have hMidLe : ∀ j < 4, lhRunSphMidEdgeLen (lhRunSphOneMidsIn oIn) j ≤
      2 * idx.cylEnc.length + rTot := by
    intro j hj
    unfold lhRunSphMidEdgeLen lhRunSphOneMidsIn
    dsimp only [oIn]
    have hb1 := (hAB j (by wr_omega)).2.2
    have hb2 := (hAB (4 + j) (by wr_omega)).2.2
    have he1 := hradELe j (by wr_omega)
    have he2 := hradELe (4 + j) (by wr_omega)
    have hr := hrailELe j hj
    wr_omega
  have hCapMid : lhRunSphMidOff (lhRunSphOneMidsIn oIn) 4 ≤
      8 * (2 * idx.cylEnc.length + rTot + 1) := by
    unfold lhRunSphMidOff
    rw [show List.range 4 = [0, 1, 2, 3] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have h0 := hMidLe 0 (by wr_omega); have h1 := hMidLe 1 (by wr_omega)
    have h2 := hMidLe 2 (by wr_omega); have h3 := hMidLe 3 (by wr_omega)
    wr_omega
  have hCiLe : (lhRunSphPrepRing rIn).verts.length ≤ idx.cylEnc.length :=
    lhRunSphMain_encParts_part_le (lhRunSphMain_cylPs idx) _
  have harcELe : ∀ (u v : ℕ) (av : List ℕ),
      (lcCycleArcAvoiding (lhRunSphPrepRing rIn) u v av).edges.length ≤ idx.cylEnc.length :=
    fun u v av => (lhRunSphMain_arcEdges_le _ u v av).trans hCiLe
  have hmidPathELe : ∀ j < 4,
      ((lhRunSphFourMidsOut (lhRunSphOneMidsIn oIn)).getD j ⟨[], []⟩).edges.length ≤
        2 * idx.cylEnc.length + rTot := by
    intro j hj
    have hml := hMidLe j hj
    have hsub : ∀ (P : Path) (a b : ℕ), (P.subpath a b).edges.length = b - a := by
      intro P a b; unfold Path.subpath; simp only [List.length_map, List.length_range]
    have happ : ∀ (P Q : Path), (P.append Q).edges.length = P.edges.length + Q.edges.length := by
      intro P Q; simp [Path.append]
    unfold lhRunSphFourMidsOut
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map, List.getElem_range]
    unfold lhRunSphMidAt lcMidPath
    simp only [happ, hsub, Path.reverse, List.length_reverse]
    unfold lhRunSphMidEdgeLen at hml
    wr_omega
  have hCapD : ((lhRunSphOneSegs oIn).map fun P => P.edges.length).sum ≤
      12 * idx.cylEnc.length + 4 * rTot + 4 := by
    unfold lhRunSphOneSegs lhRunSphFourArcsOut
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hadd : ∀ a b c d e f g h : ℕ,
        a ≤ 2 * idx.cylEnc.length + rTot → b ≤ idx.cylEnc.length →
        c ≤ 2 * idx.cylEnc.length + rTot → d ≤ idx.cylEnc.length →
        e ≤ 2 * idx.cylEnc.length + rTot → f ≤ idx.cylEnc.length →
        g ≤ 2 * idx.cylEnc.length + rTot → h ≤ idx.cylEnc.length →
        a + (b + (c + (d + (e + (f + (g + (h + 0))))))) ≤
          12 * idx.cylEnc.length + 4 * rTot + 4 := by wr_omega
    exact hadd _ _ _ _ _ _ _ _
      (hmidPathELe 0 (by wr_omega)) (harcELe _ _ _)
      (hmidPathELe 3 (by wr_omega)) (harcELe _ _ _)
      (hmidPathELe 1 (by wr_omega)) (harcELe _ _ _)
      (hmidPathELe 2 (by wr_omega)) (harcELe _ _ _)
  have hDlen : (lhRunSphOneCycleOut oIn).verts.length ≤ 12 * idx.cylEnc.length + 4 * rTot + 4 := by
    have f := lhRunSphereFacts_of idx hℓ hpre hst
    have hD_eq : lhRunSphOneCycleOut oIn = (lhSpD idx st).D.getD i ⟨[], []⟩ :=
      lhRunSphMain_levelsDAt_eq idx st f f.hfOpen_lt
        ⟨0, 0, 0⟩
        ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
        ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
        ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0 0 0 i hi
    have hEL : (lhRunSphOneCycleOut oIn).edges.length = (lhRunSphOneCycleOut oIn).verts.length := by
      rw [hD_eq]; exact f.hD_edges i hi
    have hEsum : (lhRunSphOneCycleOut oIn).edges.length =
        ((lhRunSphOneSegs oIn).map fun P => P.edges.length).sum := by
      unfold lhRunSphOneCycleOut gluePathsToCycle
      simp only [List.length_flatMap]
      have h8 : (lhRunSphOneSegs oIn).length = 8 := rfl
      have hr8 : lhRunSphSegRevs.length = 8 := rfl
      have hzip : ∀ (ps : List Path) (bs : List ℕ), ps.length = bs.length →
          ((List.zipWith lhRunOrientPath ps bs).map fun P => P.edges.length) =
            ps.map fun P => P.edges.length := by
        intro ps bs hlen
        induction ps generalizing bs with
        | nil => cases bs <;> simp at hlen ⊢
        | cons p ps ih =>
          cases bs with
          | nil => simp at hlen
          | cons b bs =>
            simp only [List.zipWith_cons_cons, List.map_cons]
            congr 1
            · unfold lhRunOrientPath; split_ifs <;> simp [Path.reverse]
            · exact ih bs (by simpa using hlen)
      rw [hzip _ _ (by wr_omega)]
    wr_omega
  exact ⟨hMidLe, hCapMid, hCapD, hDlen⟩

end

/-- Auxiliary pure lemma: every level `i < 3n + 2` satisfies the per-level `lhRunSphLevelStepCost`
upper bound `≤ 140000 * lhRunSphereSize idx st`. -/
private lemma lhRunSphMain_levelStepCost_le (idx : Lemma107Idx) {st : LetterHandleStripOut}
    (hfOpen : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (hp3 hp4 remL i : ℕ)
    (hAsphF : (lhSpD idx st).A_sph.F ≤ 156 * lhRunSphereSize idx st)
    (hCapN : (lhSpD idx st).sphCells.length ≤ 4 * lhRunSphereSize idx st)
    (hCapV : ((lhSpD idx st).sphCells.map Cell.verts).flatten.length ≤ 4 * lhRunSphereSize idx st)
    (hCapE : ((lhSpD idx st).sphCells.map Cell.edges).flatten.length ≤ 4 * lhRunSphereSize idx st)
    (_hN : idx.S.graph.n ≤ lhRunSphereSize idx st)
    (_hM : idx.S.graph.m ≤ lhRunSphereSize idx st)
    (hMidEdgeLe : ∀ j < 4,
      lhRunSphMidEdgeLen (lhRunSphOneMidsIn
        ⟨lhRunSphPrepRing ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n,
           (letterHandleCropDet idx).ring.g, i, (lhRcD idx st 0).selAll, (lhRcD idx st 1).selAll,
           (letterHandleCropDet idx).ring.b0, 18 * idx.cylEnc.length⟩,
         idx.S.graph.n,
         lhRunSphPrepRads ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n,
           (letterHandleCropDet idx).ring.g, i, (lhRcD idx st 0).selAll, (lhRcD idx st 1).selAll,
           (letterHandleCropDet idx).ring.b0, 18 * idx.cylEnc.length⟩,
         [], [],
         lhRunSphPrepBVals ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n,
           (letterHandleCropDet idx).ring.g, i, (lhRcD idx st 0).selAll, (lhRcD idx st 1).selAll,
           (letterHandleCropDet idx).ring.b0, 18 * idx.cylEnc.length⟩,
         lhRunSphPrepRailsList ⟨(lhRcD idx st 0).rails_S, (lhRcD idx st 1).rails_S, idx.n, i,
           4 * ((Transaction.mk (lhRcD idx st 0).rails_S).encode.length +
             (Transaction.mk (lhRcD idx st 1).rails_S).encode.length)⟩,
         [], [],
         12 * idx.cylEnc.length + 4 * ((Transaction.mk (lhRcD idx st 0).rails_S).encode.length +
           (Transaction.mk (lhRcD idx st 1).rails_S).encode.length) + 4,
         8 * (2 * idx.cylEnc.length + ((Transaction.mk (lhRcD idx st 0).rails_S).encode.length +
           (Transaction.mk (lhRcD idx st 1).rails_S).encode.length) + 1)⟩) j ≤
        2 * idx.cylEnc.length + ((Transaction.mk (lhRcD idx st 0).rails_S).encode.length +
          (Transaction.mk (lhRcD idx st 1).rails_S).encode.length))
    (hDLenLe : (lhRunSphLevelsDAt
      (lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 remL) i).verts.length ≤
      12 * idx.cylEnc.length + 4 * ((Transaction.mk (lhRcD idx st 0).rails_S).encode.length +
        (Transaction.mk (lhRcD idx st 1).rails_S).encode.length) + 4) :
    lhRunSphLevelStepCost
      (lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 remL) i ≤
      140000 * lhRunSphereSize idx st := by
  wr_set S := lhRunSphereSize idx st
  wr_set rTot := (Transaction.mk (lhRcD idx st 0).rails_S).encode.length +
    (Transaction.mk (lhRcD idx st 1).rails_S).encode.length
  have hS_pos : 1 ≤ S := by dsimp only [S, lhRunSphereSize]; wr_omega
  have hCyl : idx.cylEnc.length ≤ S := by dsimp only [S, lhRunSphereSize]; wr_omega
  have hRTot : rTot ≤ S := by dsimp only [rTot, S, lhRunSphereSize]; wr_omega
  have hCR : idx.cylEnc.length + rTot ≤ S := by dsimp only [rTot, S, lhRunSphereSize]; wr_omega
  unfold lhRunSphLevelStepCost lhRunSphPrepRaysCost lhRunSphPrepRailsCost
    lhRunSphOneCycleCost lhRunSphTraceMaskCost lhRunSphLevelsTrIn
  dsimp only
  generalize (lhRunSphLevelsDAt
      (lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 remL)
      i).verts.length = dLen at hDLenLe ⊢
  dsimp only [lhRunSphMain_levelsIn]
  have hcyl : ∀ k, ((lhRunSphMain_cylPs idx).getD k []).length ≤ idx.cylEnc.length :=
    lhRunSphMain_encParts_part_le (lhRunSphMain_cylPs idx)
  have hCiLe : (lhRunSphPrepRing ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n,
      (letterHandleCropDet idx).ring.g, i, (lhRcD idx st 0).selAll, (lhRcD idx st 1).selAll,
      (letterHandleCropDet idx).ring.b0, 18 * idx.cylEnc.length⟩).verts.length ≤
      idx.cylEnc.length :=
    hcyl _
  have hRadFlat : ((lhRunSphPrepRads ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n,
      (letterHandleCropDet idx).ring.g, i, (lhRcD idx st 0).selAll, (lhRcD idx st 1).selAll,
      (letterHandleCropDet idx).ring.b0, 18 * idx.cylEnc.length⟩).map Path.verts).flatten.length ≤
      8 * idx.cylEnc.length := by
    simp only [lhRunSphPrepRads, lhRunSphPrepRayIdxs, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
    have := hcyl (9 + 2 * idx.s + (lhRcD idx st 0).selAll.getD (2 + i) 0)
    have := hcyl (9 + 2 * idx.s + (lhRcD idx st 0).selAll.getD (8 * idx.n - 3 - i) 0)
    have := hcyl (9 + 2 * idx.s + (idx.r + (lhRcD idx st 1).selAll.getD (2 + i) 0))
    have := hcyl (9 + 2 * idx.s + (idx.r + (lhRcD idx st 1).selAll.getD (8 * idx.n - 3 - i) 0))
    have := hcyl (9 + 2 * idx.s + (3 * idx.r - 1 - (lhRcD idx st 0).selAll.getD (2 + i) 0))
    have := hcyl (9 + 2 * idx.s + (3 * idx.r - 1 - (lhRcD idx st 0).selAll.getD (8 * idx.n - 3 - i) 0))
    have := hcyl (9 + 2 * idx.s + (4 * idx.r - 1 - (lhRcD idx st 1).selAll.getD (2 + i) 0))
    have := hcyl (9 + 2 * idx.s + (4 * idx.r - 1 - (lhRcD idx st 1).selAll.getD (8 * idx.n - 3 - i) 0))
    wr_omega
  have hRailsE : ((lhRunSphPrepRailsList ⟨(lhRcD idx st 0).rails_S, (lhRcD idx st 1).rails_S,
      idx.n, i, 4 * rTot⟩).map fun P => P.edges.length).sum ≤ 2 * rTot := by
    simp only [lhRunSphPrepRailsList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have h0 := lhRunSphMain_tx_path_le (Transaction.mk (lhRcD idx st 0).rails_S) (2 + i)
    have h1 := lhRunSphMain_tx_path_le (Transaction.mk (lhRcD idx st 0).rails_S) (8 * idx.n - 3 - i)
    have h2 := lhRunSphMain_tx_path_le (Transaction.mk (lhRcD idx st 1).rails_S) (2 + i)
    have h3 := lhRunSphMain_tx_path_le (Transaction.mk (lhRcD idx st 1).rails_S) (8 * idx.n - 3 - i)
    dsimp only at h0 h1 h2 h3
    wr_omega
  have hMidsSum : ((List.range 4).map (lhRunSphMidEdgeLen (lhRunSphOneMidsIn
        ⟨lhRunSphPrepRing ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n,
           (letterHandleCropDet idx).ring.g, i, (lhRcD idx st 0).selAll, (lhRcD idx st 1).selAll,
           (letterHandleCropDet idx).ring.b0, 18 * idx.cylEnc.length⟩,
         idx.S.graph.n,
         lhRunSphPrepRads ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n,
           (letterHandleCropDet idx).ring.g, i, (lhRcD idx st 0).selAll, (lhRcD idx st 1).selAll,
           (letterHandleCropDet idx).ring.b0, 18 * idx.cylEnc.length⟩,
         [], [],
         lhRunSphPrepBVals ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n,
           (letterHandleCropDet idx).ring.g, i, (lhRcD idx st 0).selAll, (lhRcD idx st 1).selAll,
           (letterHandleCropDet idx).ring.b0, 18 * idx.cylEnc.length⟩,
         lhRunSphPrepRailsList ⟨(lhRcD idx st 0).rails_S, (lhRcD idx st 1).rails_S, idx.n, i,
           4 * rTot⟩,
         [], [],
         12 * idx.cylEnc.length + 4 * rTot + 4,
         8 * (2 * idx.cylEnc.length + rTot + 1)⟩))).sum ≤
      4 * (2 * idx.cylEnc.length + rTot) := by
    rw [show List.range 4 = [0, 1, 2, 3] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have h0 := hMidEdgeLe 0 (by wr_omega); have h1 := hMidEdgeLe 1 (by wr_omega)
    have h2 := hMidEdgeLe 2 (by wr_omega); have h3 := hMidEdgeLe 3 (by wr_omega)
    dsimp only [rTot] at *
    wr_omega
  have hPrepRay := lhRunSphMain_prepRayCap_le idx st i
  dsimp only [rTot] at hRailsE hMidsSum hRTot hCR
  wr_omega

public section

/-- Total Stage (d) cost across all 8 sub-procedures plus top-level glue is at most
`lhRunSphereCost idx st`. -/
theorem lhRunSphMain_cost_le (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) (hfOpen : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (pRf : LhRunRefinePtrs) (po : LhRunChordBuildPtrs) (hp2 hp3 hp4 remS remC remL : ℕ) :
    let xSkel := lhRunSphMain_skelIn idx st po remS
    let xCells := lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 remC
    let xLvls := lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 remL
    lhRunBuildChordPiecesCost idx st + lhRunSphSkelCost xSkel +
      lhRunSphUnpackCost (lhSpD idx st).A_sph.F + lhRunSphPackSrcsCost +
      lhRunSphCellsCost xCells + lhRunSphPackLvlInCost +
      lhRunSphLevelsCost xLvls + lhRunSphWriteDescCost + 10000 ≤
      lhRunSphereCost idx st := by
  have f := lhRunSphereFacts_of idx hℓ hpre hst
  have pf := lhRunSphPasteFacts_of idx hℓ hpre hst
  obtain ⟨hedges, _, hPastes, hAsphF⟩ := lhRunSphMain_edges_and_F_le idx hℓ hpre hst
  obtain ⟨-, hN_cyl, hM_cyl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    lhRunMain_crop_bounds (fun _ => 0) idx hℓ hpre
  wr_set S := lhRunSphereSize idx st
  wr_set xSkel := lhRunSphMain_skelIn idx st po remS
  wr_set xCells := lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 remC
  wr_set xLvls := lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 remL
  have hS_pos : 1 ≤ S := by dsimp only [S, lhRunSphereSize]; wr_omega
  have hCyl : idx.cylEnc.length ≤ S := by dsimp only [S, lhRunSphereSize]; wr_omega
  have hN : idx.S.graph.n ≤ S := hN_cyl.trans hCyl
  have hM : idx.S.graph.m ≤ S := hM_cyl.trans hCyl
  have hRTot : (Transaction.mk (lhRcD idx st 0).rails_S).encode.length +
      (Transaction.mk (lhRcD idx st 1).rails_S).encode.length ≤ S := by
    dsimp only [S, lhRunSphereSize]; wr_omega
  have hFs : (lhRfA idx).M.F + (lhRfR idx st 0).M.F + (lhRfR idx st 1).M.F ≤ S := by
    dsimp only [S, lhRunSphereSize, lhRfA, lhRfR]; wr_omega
  have hSum1 : idx.S.graph.n + idx.S.graph.m + idx.cylEnc.length +
      (lhRfA idx).M.F + (lhRfR idx st 0).M.F + (lhRfR idx st 1).M.F + 1 ≤ 3 * S := by
    have h0 : idx.cylEnc.length + (lhRfA idx).M.F + (lhRfR idx st 0).M.F +
        (lhRfR idx st 1).M.F + 1 ≤ S := by
      dsimp only [S, lhRunSphereSize, lhRfA, lhRfR]; wr_omega
    wr_omega
  have hCapN : lhRunSphCapN xCells ≤ 4 * S := by
    dsimp only [lhRunSphCapN, xCells, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsA,
      lhRunSphMain_srcCellsR, S, lhRunSphereSize]; wr_omega
  have hCapP : lhRunSphCapP xCells ≤ 4 * S := by
    dsimp only [lhRunSphCapP, xCells, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsA,
      lhRunSphMain_srcCellsR, S, lhRunSphereSize]; wr_omega
  have hCapV : lhRunSphCapV xCells ≤ 4 * S := by
    dsimp only [lhRunSphCapV, xCells, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsA,
      lhRunSphMain_srcCellsR, S, lhRunSphereSize]; wr_omega
  have hCapE : lhRunSphCapE xCells ≤ 4 * S := by
    dsimp only [lhRunSphCapE, xCells, lhRunSphMain_cellsIn, lhRunSphMain_srcCellsA,
      lhRunSphMain_srcCellsR, S, lhRunSphereSize]; wr_omega
  have hC1 : lhRunBuildChordPiecesCost idx st ≤ 204000 * S := by
    unfold lhRunBuildChordPiecesCost; dsimp only; wr_omega
  have hC2 : lhRunSphSkelCost xSkel ≤ 950000 * S := by
    unfold lhRunSphSkelCost lhRunSphSkelACost lhRunSphSkelBCost lhRunPackSphTrackCost
    dsimp only [xSkel, lhRunSphMain_skelIn]
    rw [lhRunSphMain_skelMap_eq idx st]
    wr_omega
  have hC3 : lhRunSphUnpackCost (lhSpD idx st).A_sph.F ≤ 43000 * S := by
    unfold lhRunSphUnpackCost; wr_omega
  have hC4 : lhRunSphPackSrcsCost ≤ 700 * S := by
    unfold lhRunSphPackSrcsCost; wr_omega
  have hC5 : lhRunSphCellsCost xCells ≤ 17000 * S := by
    unfold lhRunSphCellsCost; wr_omega
  have hC6 : lhRunSphPackLvlInCost ≤ 700 * S := by
    unfold lhRunSphPackLvlInCost; wr_omega
  have hC8 : lhRunSphWriteDescCost ≤ 1500 * S := by
    unfold lhRunSphWriteDescCost; wr_omega
  have hOeq : lhRunSphCellsRecs xCells =
      lhRunSphPieceRecs (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st) (lhSpD idx st) :=
    lhRunSphMain_cellsRecs_eq idx st pCr pRc0 pRc1 pRf po hp2 remC pf
  have hSphN : (lhSpD idx st).sphCells.length ≤ 4 * S := by
    rw [← f.hRecs_cells, ← hOeq, List.length_map]
    have h1 := lhRunSphCellsRecsPref_len_le xCells 8
    simp only [lhRunSphSrcAt] at h1
    rw [show (List.map (fun i => (if i % 2 = 0 then xCells.srcA else if i % 4 = 1 then xCells.srcR1 else xCells.srcR0).cells.length) (List.range 8)) =
        (List.map (fun i => if i % 2 = 0 then xCells.srcA.cells.length else if i % 4 = 1 then xCells.srcR1.cells.length else xCells.srcR0.cells.length) (List.range 8)) by
      refine List.map_congr_left fun j _ => ?_; split_ifs <;> rfl] at h1
    rw [lhRunSph_sum_range8_srcAt] at h1
    change (lhRunSphCellsRecs xCells).length ≤ _ at h1
    have h2 : lhRunSphCapN xCells = 4 * xCells.srcA.cells.length +
        2 * xCells.srcR0.cells.length + 2 * xCells.srcR1.cells.length := rfl
    wr_omega
  have hSphV : ((lhSpD idx st).sphCells.map Cell.verts).flatten.length ≤ 4 * S := by
    rw [← f.hRecs_cells, ← hOeq, List.map_map]
    have h1 := lhRunSphCellsRecsPref_flat_le xCells Cell.verts 8
    simp only [lhRunSphSrcAt] at h1
    rw [show (List.map (fun i => (List.map Cell.verts (if i % 2 = 0 then xCells.srcA else if i % 4 = 1 then xCells.srcR1 else xCells.srcR0).cells).flatten.length) (List.range 8)) =
        (List.map (fun i => if i % 2 = 0 then (List.map Cell.verts xCells.srcA.cells).flatten.length else if i % 4 = 1 then (List.map Cell.verts xCells.srcR1.cells).flatten.length else (List.map Cell.verts xCells.srcR0.cells).flatten.length) (List.range 8)) by
      refine List.map_congr_left fun j _ => ?_; split_ifs <;> rfl] at h1
    rw [lhRunSph_sum_range8_srcAt] at h1
    change (List.map (fun r => r.1.verts) (lhRunSphCellsRecs xCells)).flatten.length ≤ _ at h1
    have h2 : lhRunSphCapV xCells = 4 * (xCells.srcA.cells.map Cell.verts).flatten.length +
        2 * (xCells.srcR0.cells.map Cell.verts).flatten.length +
        2 * (xCells.srcR1.cells.map Cell.verts).flatten.length := rfl
    simpa [Function.comp_def] using h1.trans (by wr_omega)
  have hSphE : ((lhSpD idx st).sphCells.map Cell.edges).flatten.length ≤ 4 * S := by
    rw [← f.hRecs_cells, ← hOeq, List.map_map]
    have h1 := lhRunSphCellsRecsPref_flat_le xCells Cell.edges 8
    simp only [lhRunSphSrcAt] at h1
    rw [show (List.map (fun i => (List.map Cell.edges (if i % 2 = 0 then xCells.srcA else if i % 4 = 1 then xCells.srcR1 else xCells.srcR0).cells).flatten.length) (List.range 8)) =
        (List.map (fun i => if i % 2 = 0 then (List.map Cell.edges xCells.srcA.cells).flatten.length else if i % 4 = 1 then (List.map Cell.edges xCells.srcR1.cells).flatten.length else (List.map Cell.edges xCells.srcR0.cells).flatten.length) (List.range 8)) by
      refine List.map_congr_left fun j _ => ?_; split_ifs <;> rfl] at h1
    rw [lhRunSph_sum_range8_srcAt] at h1
    change (List.map (fun r => r.1.edges) (lhRunSphCellsRecs xCells)).flatten.length ≤ _ at h1
    have h2 : lhRunSphCapE xCells = 4 * (xCells.srcA.cells.map Cell.edges).flatten.length +
        2 * (xCells.srcR0.cells.map Cell.edges).flatten.length +
        2 * (xCells.srcR1.cells.map Cell.edges).flatten.length := rfl
    simpa [Function.comp_def] using h1.trans (by wr_omega)
  have hSumLvls : ((List.range (3 * idx.n + 2)).map (lhRunSphLevelStepCost xLvls)).sum ≤
      (3 * idx.n + 2) * (140000 * S) := by
    have hEach : ∀ i ∈ List.range (3 * idx.n + 2), lhRunSphLevelStepCost xLvls i ≤ 140000 * S := by
      intro i hi
      rw [List.mem_range] at hi
      obtain ⟨hMidLe, _, _, hDlen⟩ := lhRunSphMain_midEdge_and_capD idx hℓ hpre hst i hi
      exact lhRunSphMain_levelStepCost_le idx hfOpen pIn pCr pRc0 pRc1 hp3 hp4 remL
        i hAsphF hSphN hSphV hSphE hN hM hMidLe hDlen
    have hsum_le : ∀ (L : List ℕ), (∀ i ∈ L, lhRunSphLevelStepCost xLvls i ≤ 140000 * S) →
        (L.map (lhRunSphLevelStepCost xLvls)).sum ≤ (L.map fun _ => 140000 * S).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hL a List.mem_cons_self)
          (ih fun b hb => hL b (List.mem_cons_of_mem a hb))
    calc ((List.range (3 * idx.n + 2)).map (lhRunSphLevelStepCost xLvls)).sum
        ≤ ((List.range (3 * idx.n + 2)).map fun _ => 140000 * S).sum := hsum_le _ hEach
      _ = (3 * idx.n + 2) * (140000 * S) := by
          simp [List.map_const', List.sum_replicate]
  have hC7 : lhRunSphLevelsCost xLvls ≤ (425000 * idx.n + 300000) * S := by
    unfold lhRunSphLevelsCost lhRunTxOffsCost lcCopyRevSliceCost
    have hsum' : ((List.range (3 * idx.n + 2)).map (lhRunSphLevelStepCost xLvls)).sum ≤
        (420000 * idx.n + 280000) * S := by
      have hlin : (3 * idx.n + 2) * (140000 * S) = (420000 * idx.n + 280000) * S := by ring
      exact hSumLvls.trans_eq hlin
    have hxlv_n : xLvls.n = idx.n := rfl
    have hxlv_m : xLvls.M = idx.S.graph.m := rfl
    have hxlv_cD : xLvls.capD = 12 * idx.cylEnc.length +
        4 * ((Transaction.mk (lhRcD idx st 0).rails_S).encode.length +
          (Transaction.mk (lhRcD idx st 1).rails_S).encode.length) + 4 := rfl
    rw [hxlv_n, hxlv_m, hxlv_cD]
    have hn_le : idx.n ≤ S := by dsimp only [S, lhRunSphereSize]; wr_omega
    have h1 : 2 * (80 * (8 * idx.n) + 35) +
        2 * (60 * (12 * idx.cylEnc.length + 4 * ((Transaction.mk (lhRcD idx st 0).rails_S).encode.length +
          (Transaction.mk (lhRcD idx st 1).rails_S).encode.length) + 4) + 25) +
        (60 * idx.S.graph.m + 25) + 400 * (3 * idx.n + 2) + 1200 ≤ 8000 * S := by
      wr_linarith [hS_pos, hn_le, hM, hCyl, hRTot]
    have h2 : (420000 * idx.n + 280000) * S + 8000 * S ≤ (425000 * idx.n + 300000) * S := by
      have heq : (420000 * idx.n + 280000) * S + 8000 * S =
          (420000 * idx.n + 288000) * S := by ring
      rw [heq]
      exact Nat.mul_le_mul_right S
        (Nat.add_le_add (Nat.mul_le_mul_right idx.n (by decide)) (by decide))
    wr_linarith [hsum', h1, h2]
  have hFin : 204000 * S + 950000 * S + 43000 * S + 700 * S + 17000 * S + 700 * S +
      (425000 * idx.n + 300000) * S + 1500 * S + 10000 ≤ lhRunSphereCost idx st := by
    unfold lhRunSphereCost
    change _ ≤ (1000000 * idx.n + 4000000) * S
    have h10k : 10000 ≤ 10000 * S := Nat.le_mul_of_pos_right _ hS_pos
    have hsum : 204000 * S + 950000 * S + 43000 * S + 700 * S + 17000 * S + 700 * S +
        (425000 * idx.n + 300000) * S + 1500 * S + 10000 * S =
        (425000 * idx.n + 1526900) * S := by ring
    have hle : (425000 * idx.n + 1526900) * S ≤ (1000000 * idx.n + 4000000) * S :=
      Nat.mul_le_mul_right S (by wr_omega)
    wr_omega
  have hTotal : lhRunBuildChordPiecesCost idx st + lhRunSphSkelCost xSkel +
      lhRunSphUnpackCost (lhSpD idx st).A_sph.F + lhRunSphPackSrcsCost +
      lhRunSphCellsCost xCells + lhRunSphPackLvlInCost +
      lhRunSphLevelsCost xLvls + lhRunSphWriteDescCost + 10000 ≤
      204000 * S + 950000 * S + 43000 * S + 700 * S + 17000 * S + 700 * S +
      (425000 * idx.n + 300000) * S + 1500 * S + 10000 := by
    clear f pf hOeq hSphN hSphV hSphE hSumLvls hFin
    wr_omega
  exact hTotal.trans hFin

end

end MinorDecomp
