/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesNeeds
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereFacts
import MinorDecomp.Nest.BandAlgoLetterHandleCertFront
import MinorDecomp.Nest.BandAlgoGlueRefineFilter
import MinorDecomp.Surface.PasteScan
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: Space and Cost Budget Fields of `LhRunChordPiecesNeeds`

Proves the two budget fields `space` and `cost` of `LhRunChordPiecesNeeds w idx st` under the pure
hypotheses of `LhRunChordPiecesNeedsOfPre`:

- `lhRunChordPiecesNeeds_space`: the 145 output words plus the bump-heap budgets of the five calls
  (`lhRunSphChordBanks`, `lhRunSphChordPathsW`, `lhRunSphChordCopyRails`, `lhRunChordEight`,
  `lhRunSphChordSkel`) fit in `lhRunBuildChordPiecesSpace idx st`.
- `lhRunChordPiecesNeeds_cost`: the five call costs plus 600 steps fit in
  `lhRunBuildChordPiecesCost idx st`.

Key bounds derived from the run certification (`lhSetup hrun`, `lhRunSphereFacts_of`):
- `8 * idx.n ≤ idx.S.graph.n` and `10 ≤ idx.n` (from the pairwise disjoint nest cycles in `idx.hN`).
- `Ω_g.length ≤ idx.S.graph.n`, `Ω_g.length ≤ (lhRfA idx).M.F`, and
  `((lhSpD idx st).Λ φ).length ≤ (lhRfR idx st φ).M.F` (via `surf_faceLength_le`).
- Each of the 8 chord paths `lhRunChordPathsD idx st k` (`k < 8`) is a simple path in `idx.S.graph`,
  so its vertex list is `Nodup` and has length `≤ idx.S.graph.n`, and its traced cycle length
  `cycLen` satisfies `cycLen ≤ 2 * M.F` (since `tr.2` is a `Nodup` sublist of `lcNodeList M`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Elementary Length and Cycle-Length Bounds -/

private lemma list_nodup_lt_length_le {L : List ℕ} {N : ℕ}
    (hnd : L.Nodup) (hlt : ∀ v ∈ L, v < N) : L.length ≤ N := by
  have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
  have hsub : L.toFinset ⊆ Finset.range N := fun v hv =>
    Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_range] at hle
  exact hle

private lemma isPathIn_verts_length_le {G : Graph} {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m}) :
    P.verts.length ≤ G.n ∧ P.verts.Nodup :=
  ⟨list_nodup_lt_length_le hP.2.1 (fun _ hv => hP.2.2.2.1 _ hv), hP.2.1⟩

private lemma markListMask_mem_of_getD_ne_zero {N : ℕ} {ls : List ℕ} {v : ℕ}
    (h : (markListMask N ls).getD v 0 ≠ 0) : v ∈ ls := by
  by_cases hv : v < N
  · rw [List.getD_eq_getElem _ _ (by simp [markListMask, hv])] at h
    simp only [markListMask, List.getElem_map, List.getElem_range] at h
    split_ifs at h with hm
    · exact hm
    · exact absurd rfl h
  · rw [List.getD_eq_default _ _ (by simp [markListMask]; wr_omega)] at h
    exact absurd rfl h

private lemma lcNodeList_length_le (M : NodeMap) : (lcNodeList M).length ≤ M.F := by
  unfold lcNodeList
  exact le_trans (List.length_filterMap_le _ _) (by rw [List.length_range])

private lemma tracePathDet_fst_length_le_F (x : LhRunChordOneIn) (hnd : x.P.verts.Nodup) :
    x.tr.1.length ≤ x.M.F := by
  let p : ℕ → Bool := fun i => decide ((x.isNodeTab).getD (x.P.verts.getD i 0) 0 ≠ 0)
  let nodeIdxs := (List.range x.P.verts.length).filter p
  let nds := nodeIdxs.map fun i => x.P.verts.getD i 0
  have h1 : x.tr.1.length = nodeIdxs.length - 1 := by
    change ((List.range (nodeIdxs.length - 1)).map _).length = _
    rw [List.length_map, List.length_range]
  have h2 : nds.length = nodeIdxs.length := List.length_map _
  have hnd_idx : nodeIdxs.Nodup := (List.nodup_range).filter _
  have hnd_nds : nds.Nodup := by
    rw [List.nodup_map_iff_inj_on hnd_idx]
    intro i hi j hj hij
    have hi' : i < x.P.verts.length := List.mem_range.mp (List.mem_filter.mp hi).1
    have hj' : j < x.P.verts.length := List.mem_range.mp (List.mem_filter.mp hj).1
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) hij)
  have hsub : nds.toFinset ⊆ (lcNodeList x.M).toFinset := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hp : (x.isNodeTab).getD (x.P.verts.getD i 0) 0 ≠ 0 :=
      of_decide_eq_true (List.mem_filter.mp hi).2
    rw [LhRunChordOneIn.isNodeTab, lcNodeMaskDet_eq_markListMask] at hp
    exact List.mem_toFinset.mpr (markListMask_mem_of_getD_ne_zero hp)
  have hcard : nds.length ≤ (lcNodeList x.M).length := by
    calc nds.length = nds.toFinset.card := (List.toFinset_card_of_nodup hnd_nds).symm
      _ ≤ (lcNodeList x.M).toFinset.card := Finset.card_le_card hsub
      _ ≤ (lcNodeList x.M).length := List.toFinset_card_le _
  have hF := lcNodeList_length_le x.M
  wr_omega

private lemma chordOne_cycLen_le (x : LhRunChordOneIn) (hnd : x.P.verts.Nodup)
    (hΩpos : 0 < x.Ω.length) (hΩF : x.Ω.length ≤ x.M.F) :
    x.cycLen ≤ 2 * x.M.F := by
  unfold LhRunChordOneIn.cycLen
  have htr := tracePathDet_fst_length_le_F x hnd
  have hmod : (x.i1 + x.Ω.length - x.i2) % x.Ω.length < x.Ω.length := Nat.mod_lt _ hΩpos
  wr_omega

private lemma chordOne_space_le (x : LhRunChordOneIn) {N : ℕ}
    (hV : x.P.verts.length ≤ N) (hnd : x.P.verts.Nodup)
    (hΩpos : 0 < x.Ω.length) (hΩF : x.Ω.length ≤ x.M.F) :
    lhRunChordOneSpace x ≤ 15 + 3 * N + 17 * x.M.F := by
  have hcyc := chordOne_cycLen_le x hnd hΩpos hΩF
  unfold lhRunChordOneSpace lhRunSphTraceChordSpace lhRunSphPeelEmitChordSpace
  wr_omega

private lemma chordOne_cost_le (x : LhRunChordOneIn) {N : ℕ}
    (hV : x.P.verts.length ≤ N) (hnd : x.P.verts.Nodup)
    (hΩpos : 0 < x.Ω.length) (hΩF : x.Ω.length ≤ x.M.F) :
    lhRunChordOneCost x ≤ 1842 * x.M.F + 285 * N + 1905 := by
  have hcyc := chordOne_cycLen_le x hnd hΩpos hΩF
  unfold lhRunChordOneCost lhRunSphTraceChordCost lhRunSphPeelEmitChordCost
    rectTraceRailCost cropFindIdxCost lcChordCycleCost
    lcPeelCycleCost peelMapSideCost peelMapScanCost peelMapBuildCost
    markCycleFlagsCost traceSideScanCost alignCycleBySideCost
    collectKeptFlagsCost copyPeeledTablesCost rewirePeelT1Cost lhGlueFlagProcCost
  wr_omega

private lemma nest_cycles_s_le_gn (idx : Lemma107Idx) : idx.s ≤ idx.S.graph.n := by
  have h1 : ∀ i : Fin idx.s, 0 < (idx.C i).verts.length ∧
      ∀ v ∈ (idx.C i).verts, v < idx.S.graph.n := fun i => by
    have hcyc := (idx.hN.grounded i).1
    exact ⟨hcyc.1, hcyc.2.2.2.2.1⟩
  let f : Fin idx.s → Fin idx.S.graph.n := fun i =>
    ⟨(idx.C i).verts[0]'(h1 i).1, (h1 i).2 _ (List.getElem_mem _)⟩
  have hinj : Function.Injective f := by
    intro i1 i2 heq
    have hval : (idx.C i1).verts[0]'(h1 i1).1 = (idx.C i2).verts[0]'(h1 i2).1 :=
      congrArg Fin.val heq
    by_contra hne
    have hdisj := idx.hN.disjoint i1 i2 hne
    have hm1 : (idx.C i1).verts[0]'(h1 i1).1 ∈ {v | v ∈ (idx.C i1).verts} := List.getElem_mem _
    have hm2 : (idx.C i1).verts[0]'(h1 i1).1 ∈ {v | v ∈ (idx.C i2).verts} :=
      hval ▸ List.getElem_mem _
    exact Set.disjoint_left.mp hdisj hm1 hm2
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_fin] using hcard

/-! ## 2. Bundled Pure Size Facts for the Handle Run -/

private structure LhNeedsSizeBounds (idx : Lemma107Idx) (st : LetterHandleStripOut) : Prop where
  h8n_le : 8 * idx.n ≤ idx.S.graph.n
  hn10 : 10 ≤ idx.n
  hΩ_le_N : (letterHandleCropDet idx).ring.Ω_g.length ≤ idx.S.graph.n
  hΩ_pos : 0 < (lhSpD idx st).Ωc.length
  hΩ_le_FA : (lhSpD idx st).Ωc.length ≤ (lhRfA idx).M.F
  hΛ_pos : ∀ φ : Fin 2, 0 < ((lhSpD idx st).Λ φ).length
  hΛ_le_FR : ∀ φ : Fin 2, ((lhSpD idx st).Λ φ).length ≤ (lhRfR idx st φ).M.F
  hP_le_N : ∀ k < 8, (lhRunChordPathsD idx st k).verts.length ≤ idx.S.graph.n ∧
    (lhRunChordPathsD idx st k).verts.Nodup
  hRails_e : ∀ φ : Fin 2,
    ((lhRcD idx st φ).rails_S.getD (3 * idx.n + 4) ⟨[], []⟩).edges.length + 1 =
      ((lhRcD idx st φ).rails_S.getD (3 * idx.n + 4) ⟨[], []⟩).verts.length ∧
    ((lhRcD idx st φ).rails_S.getD (5 * idx.n - 5) ⟨[], []⟩).edges.length + 1 =
      ((lhRcD idx st φ).rails_S.getD (5 * idx.n - 5) ⟨[], []⟩).verts.length

private lemma lhNeedsPathsD_eq {idx : Lemma107Idx} {H : LetterHandlePre idx}
    {cc : LetterHandleCropCert H} {st : LetterHandleStripOut}
    {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
      (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}
    (hrun : LetterHandleRunHit cc st run) :
    let su := lhSetup hrun
    lhRunChordPathsD idx st 0 = su.pathW1 ∧
    lhRunChordPathsD idx st 1 = su.pathW2 ∧
    lhRunChordPathsD idx st 2 = su.pathW3 ∧
    lhRunChordPathsD idx st 3 = su.pathW4 ∧
    lhRunChordPathsD idx st 4 = su.pathS1 0 ∧
    lhRunChordPathsD idx st 5 = su.pathS2 0 ∧
    lhRunChordPathsD idx st 6 = su.pathS1 1 ∧
    lhRunChordPathsD idx st 7 = su.pathS2 1 := by
  intro su
  have hlegX : ∀ (φ : Fin 2) (k : Fin (8 * idx.n)),
      (lhRadXDet idx (lhRcD idx st) φ k.1).subpath
        (lastIdxInMask (markListMask idx.S.graph.n
          (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)).verts)
          (lhRadXDet idx (lhRcD idx st) φ k.1).verts)
        (bandCutDet (lhRadXDet idx (lhRcD idx st) φ k.1) (letterHandleCropDet idx).ring.omMask) =
      su.legX φ k := fun φ k => by
    have hc : lastIdxInMask (markListMask idx.S.graph.n
        (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)).verts)
        (lhRadXDet idx (lhRcD idx st) φ k.1).verts = su.cyc.ax (letterEx idx.n) φ k :=
      letterHandle_contactX hrun su.cyc (letterEx idx.n) φ k
    rw [hc, lhSpD_fX hrun φ k, lhRadXDet_eq hrun φ k]
    rfl
  have hlegY : ∀ (φ : Fin 2) (k : Fin (8 * idx.n)),
      (lhRadYDet idx (lhRcD idx st) φ k.1).subpath
        (lastIdxInMask (markListMask idx.S.graph.n
          (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)).verts)
          (lhRadYDet idx (lhRcD idx st) φ k.1).verts)
        (bandCutDet (lhRadYDet idx (lhRcD idx st) φ k.1) (letterHandleCropDet idx).ring.omMask) =
      su.legY φ k := fun φ k => by
    have hc : lastIdxInMask (markListMask idx.S.graph.n
        (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)).verts)
        (lhRadYDet idx (lhRcD idx st) φ k.1).verts = su.cyc.ay (letterEx idx.n) φ k :=
      letterHandle_contactY hrun su.cyc (letterEx idx.n) φ k
    rw [hc, lhSpD_fY hrun φ k, lhRadYDet_eq hrun φ k]
    rfl
  have harcs : lhLevelArcsDet idx.S.graph.n idx.n (lhRadXDet idx (lhRcD idx st))
      (lhRadYDet idx (lhRcD idx st))
      (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)) (3 * idx.n + 2) =
      (su.cyc.arc1 (letterEx idx.n), su.cyc.arc2 (letterEx idx.n),
        su.cyc.arc3 (letterEx idx.n), su.cyc.arc4 (letterEx idx.n)) :=
    letterHandle_levelArcs hrun su.cyc (letterEx idx.n)
  have haS : 2 + (3 * idx.n + 2) = su.aS.1 := rfl
  have hbS : 8 * idx.n - 3 - (3 * idx.n + 2) = su.bS.1 := rfl
  have haS' : 3 * idx.n + 4 = su.aS.1 := by show 3 * idx.n + 4 = 2 + (3 * idx.n + 2); wr_omega
  have hbS' : 5 * idx.n - 5 = su.bS.1 := by show 5 * idx.n - 5 = 8 * idx.n - 3 - (3 * idx.n + 2); wr_omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lhRunChordPathsD, lhRunChordPathWDet]
    rw [haS, hbS, hlegX 1 su.aS, hlegX 0 su.bS, harcs]; rfl
  · simp only [lhRunChordPathsD, lhRunChordPathWDet]
    rw [hbS, hlegY 0 su.bS, hlegX 1 su.bS, harcs]; rfl
  · simp only [lhRunChordPathsD, lhRunChordPathWDet]
    rw [haS, hbS, hlegY 1 su.bS, hlegY 0 su.aS, harcs]; rfl
  · simp only [lhRunChordPathsD, lhRunChordPathWDet]
    rw [haS, hlegX 0 su.aS, hlegY 1 su.aS, harcs]; rfl
  · simp only [lhRunChordPathsD]
    rw [haS']; exact lhRailDet_eq hrun 0 su.aS
  · simp only [lhRunChordPathsD]
    rw [hbS']; exact congrArg Path.reverse (lhRailDet_eq hrun 0 su.bS)
  · simp only [lhRunChordPathsD]
    rw [haS']; exact lhRailDet_eq hrun 1 su.aS
  · simp only [lhRunChordPathsD]
    rw [hbS']; exact congrArg Path.reverse (lhRailDet_eq hrun 1 su.bS)

private theorem lhNeedsSizeBounds_of (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) : LhNeedsSizeBounds idx st := by
  have hF := lhRunSphereFacts_of idx hℓ hpre hst
  have H := letterHandlePre_of idx hℓ hpre
  obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  wr_set su := lhSetup hrun
  have h8n_le : 8 * idx.n ≤ idx.S.graph.n := by
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L idx.p
    have h2 : 8 * idx.n ≤ wallBandStepD idx.p * idx.n := by
      have ha := wall_lemma106A_pos idx.p
      calc 8 * idx.n = 8 * 1 * idx.n := by wr_omega
        _ ≤ 8 * Wall.lemma106A idx.p * idx.n :=
            Nat.mul_le_mul_right idx.n (Nat.mul_le_mul_left 8 ha)
        _ ≤ wallBandStepD idx.p * idx.n := Nat.mul_le_mul_right idx.n h1
    have h3 := H.hc_room
    have h4 := nest_cycles_s_le_gn idx
    wr_omega
  have hΩ_le_N : (letterHandleCropDet idx).ring.Ω_g.length ≤ idx.S.graph.n := by
    rw [lhCr_Ω_g hrun]
    exact list_nodup_lt_length_le su.ext.rc.hΩ_nd
      (fun _ hv => letterRing_Ω_lt idx.T idx.hR H.hCyl idx.arcChoice idx.hN _ su.ext.rc hv)
  have hΩ_le_FA : (lhSpD idx st).Ωc.length ≤ (lhRfA idx).M.F := by
    have hfl : su.msA.M'.toMap.faceLength (letterHole su.ext.rc su.msA) = su.ext.rc.Ω_g.length := by
      have h := congrArg List.length (letterAnnulus_props su.ext.rc su.msA).2.2.2.2.2.1
      simpa [NodeMap.faceLabs, Map.faceFlags] using h
    have hle : su.msA.M'.toMap.faceLength (letterHole su.ext.rc su.msA) ≤ su.msA.M'.F :=
      surf_faceLength_le su.msA.M'.toMap (letterHole su.ext.rc su.msA)
    have hrot : (lhSpD idx st).Ωc.length = (letterHandleCropDet idx).ring.Ω_g.length :=
      List.length_rotate _ _
    rw [hrot, lhCr_Ω_g hrun, ← hfl, (lhRfA_meta hrun).1]
    exact hle
  have hΩ_pos : 0 < (lhSpD idx st).Ωc.length := by
    rw [lhSpD_Ωc hrun, su.Ωc_eq]
    have hXb : 0 < (su.Xb 0).length := by simp [LetterHandleSetup.Xb]
    simp only [List.length_append]
    wr_omega
  have hΛ_pos : ∀ φ : Fin 2, 0 < ((lhSpD idx st).Λ φ).length := fun φ => by
    change 0 < (([(lhRcD idx st φ).x1] ++ (lhRcD idx st φ).inX ++ [(lhRcD idx st φ).xR]) ++
      (lhRcD idx st φ).inR ++
      ([(lhRcD idx st φ).yR] ++ (lhRcD idx st φ).inY ++ [(lhRcD idx st φ).y1]) ++
      (lhRcD idx st φ).inL).length
    simp only [List.length_append, List.length_singleton]
    wr_omega
  have hΛ_le_FR : ∀ φ : Fin 2, ((lhSpD idx st).Λ φ).length ≤ (lhRfR idx st φ).M.F := fun φ => by
    have hfl : (su.msR φ).M'.toMap.faceLength (su.fr φ) = (su.Λ φ).length := by
      have h := congrArg List.length (su.cap_labs φ)
      simpa [NodeMap.faceLabs, Map.faceFlags] using h
    have hle : (su.msR φ).M'.toMap.faceLength (su.fr φ) ≤ (su.msR φ).M'.F :=
      surf_faceLength_le (su.msR φ).M'.toMap (su.fr φ)
    rw [lhSpD_Λ hrun φ, ← hfl, (lhRfR_meta hrun φ).1]
    exact hle
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := lhNeedsPathsD_eq hrun
  have ha := su.aS_inner
  have hb := su.bS_inner
  have hP_le_N : ∀ k < 8, (lhRunChordPathsD idx st k).verts.length ≤ idx.S.graph.n ∧
      (lhRunChordPathsD idx st k).verts.Nodup := by
    intro k hk
    interval_cases k
    · rw [hp0]; exact isPathIn_verts_length_le su.pathW1_props.1
    · rw [hp1]; exact isPathIn_verts_length_le su.pathW2_props.1
    · rw [hp2]; exact isPathIn_verts_length_le su.pathW3_props.1
    · rw [hp3]; exact isPathIn_verts_length_le su.pathW4_props.1
    · rw [hp4]; exact isPathIn_verts_length_le (su.rail_props 0 su.aS ha.1 ha.2).1
    · rw [hp5]; exact isPathIn_verts_length_le (Path.reverse_isPathIn (su.rail_props 0 su.bS hb.1 hb.2).1)
    · rw [hp6]; exact isPathIn_verts_length_le (su.rail_props 1 su.aS ha.1 ha.2).1
    · rw [hp7]; exact isPathIn_verts_length_le (Path.reverse_isPathIn (su.rail_props 1 su.bS hb.1 hb.2).1)
  have hRails_e : ∀ φ : Fin 2,
      ((lhRcD idx st φ).rails_S.getD (3 * idx.n + 4) ⟨[], []⟩).edges.length + 1 =
        ((lhRcD idx st φ).rails_S.getD (3 * idx.n + 4) ⟨[], []⟩).verts.length ∧
      ((lhRcD idx st φ).rails_S.getD (5 * idx.n - 5) ⟨[], []⟩).edges.length + 1 =
        ((lhRcD idx st φ).rails_S.getD (5 * idx.n - 5) ⟨[], []⟩).verts.length := fun φ => by
    have hn := hF.hn10
    exact ⟨(hF.hRail_path φ (3 * idx.n + 4) (by wr_omega)).1,
      (hF.hRail_path φ (5 * idx.n - 5) (by wr_omega)).1⟩
  exact ⟨h8n_le, hF.hn10, hΩ_le_N, hΩ_pos, hΩ_le_FA, hΛ_pos, hΛ_le_FR, hP_le_N, hRails_e⟩

/-! ## 3. Per-Component Space and Cost Bounds -/

private lemma lhNeeds_banks_space_le {idx : Lemma107Idx} {st : LetterHandleStripOut}
    (B : LhNeedsSizeBounds idx st) :
    lhRunSphChordBanksSpace (lhRcD idx st 0) (lhRcD idx st 1)
        (letterHandleCropDet idx).ring.Ω_g.length ≤
      2 * (lhRfR idx st 0).M.F + 2 * (lhRfR idx st 1).M.F + 5 * idx.S.graph.n + 4 := by
  have hL0 : ((lhSpD idx st).Λ 0).length =
      (lhRcD idx st 0).inX.length + 2 + (lhRcD idx st 0).inR.length +
        ((lhRcD idx st 0).inY.length + 2) + (lhRcD idx st 0).inL.length := by
    change (([(lhRcD idx st 0).x1] ++ (lhRcD idx st 0).inX ++ [(lhRcD idx st 0).xR]) ++
      (lhRcD idx st 0).inR ++
      ([(lhRcD idx st 0).yR] ++ (lhRcD idx st 0).inY ++ [(lhRcD idx st 0).y1]) ++
      (lhRcD idx st 0).inL).length = _
    simp only [List.length_append, List.length_singleton]
    wr_omega
  have hL1 : ((lhSpD idx st).Λ 1).length =
      (lhRcD idx st 1).inX.length + 2 + (lhRcD idx st 1).inR.length +
        ((lhRcD idx st 1).inY.length + 2) + (lhRcD idx st 1).inL.length := by
    change (([(lhRcD idx st 1).x1] ++ (lhRcD idx st 1).inX ++ [(lhRcD idx st 1).xR]) ++
      (lhRcD idx st 1).inR ++
      ([(lhRcD idx st 1).yR] ++ (lhRcD idx st 1).inY ++ [(lhRcD idx st 1).y1]) ++
      (lhRcD idx st 1).inL).length = _
    simp only [List.length_append, List.length_singleton]
    wr_omega
  have hF0 := B.hΛ_le_FR 0
  have hF1 := B.hΛ_le_FR 1
  have hΩ := B.hΩ_le_N
  unfold lhRunSphChordBanksSpace lhRunSphChordBanksOneSpace lhRunSphChordOmegaSpace
  dsimp only
  wr_omega

private lemma lhNeeds_banks_cost_le {idx : Lemma107Idx} {st : LetterHandleStripOut}
    (B : LhNeedsSizeBounds idx st) :
    lhRunSphChordBanksCost (lhRcD idx st 0) (lhRcD idx st 1)
        (letterHandleCropDet idx).ring.Ω_g.length ≤
      90 * (lhRfR idx st 0).M.F + 90 * (lhRfR idx st 1).M.F + 1600 * idx.S.graph.n + 2440 := by
  have hL0 : ((lhSpD idx st).Λ 0).length =
      (lhRcD idx st 0).inX.length + 2 + (lhRcD idx st 0).inR.length +
        ((lhRcD idx st 0).inY.length + 2) + (lhRcD idx st 0).inL.length := by
    change (([(lhRcD idx st 0).x1] ++ (lhRcD idx st 0).inX ++ [(lhRcD idx st 0).xR]) ++
      (lhRcD idx st 0).inR ++
      ([(lhRcD idx st 0).yR] ++ (lhRcD idx st 0).inY ++ [(lhRcD idx st 0).y1]) ++
      (lhRcD idx st 0).inL).length = _
    simp only [List.length_append, List.length_singleton]
    wr_omega
  have hL1 : ((lhSpD idx st).Λ 1).length =
      (lhRcD idx st 1).inX.length + 2 + (lhRcD idx st 1).inR.length +
        ((lhRcD idx st 1).inY.length + 2) + (lhRcD idx st 1).inL.length := by
    change (([(lhRcD idx st 1).x1] ++ (lhRcD idx st 1).inX ++ [(lhRcD idx st 1).xR]) ++
      (lhRcD idx st 1).inR ++
      ([(lhRcD idx st 1).yR] ++ (lhRcD idx st 1).inY ++ [(lhRcD idx st 1).y1]) ++
      (lhRcD idx st 1).inL).length = _
    simp only [List.length_append, List.length_singleton]
    wr_omega
  have hF0 := B.hΛ_le_FR 0
  have hF1 := B.hΛ_le_FR 1
  have hΩ := B.hΩ_le_N
  unfold lhRunSphChordBanksCost lhRunSphChordBanksOneCost lhBuildBankLambdaCost
    lhRunSphChordOmegaCost lhBuildOmegaGapsCost
  wr_omega

private lemma lhNeeds_rails_space_le {idx : Lemma107Idx} {st : LetterHandleStripOut}
    (B : LhNeedsSizeBounds idx st) :
    lhRunSphChordRailsUsed (lhRunChordRails0 idx st) ≤ 8 * idx.S.graph.n := by
  have hv4 := (B.hP_le_N 4 (by wr_omega)).1
  have hv5 := (B.hP_le_N 5 (by wr_omega)).1
  have hv6 := (B.hP_le_N 6 (by wr_omega)).1
  have hv7 := (B.hP_le_N 7 (by wr_omega)).1
  have he0 := B.hRails_e 0
  have he1 := B.hRails_e 1
  simp only [lhRunChordPathsD] at hv4 hv5 hv6 hv7
  unfold lhRunSphChordRailsUsed lhRunSphChordRails4 lhRunChordRails0
  simp only [Path.reverse, List.length_reverse] at hv5 hv7 ⊢
  wr_omega

private lemma lhNeeds_rails_cost_le {idx : Lemma107Idx} {st : LetterHandleStripOut}
    (B : LhNeedsSizeBounds idx st) :
    lhRunSphChordCopyRailsCost (lhRunChordRailsD idx st) ≤ 680 * idx.S.graph.n + 1200 := by
  have hv4 := (B.hP_le_N 4 (by wr_omega)).1
  have hv5 := (B.hP_le_N 5 (by wr_omega)).1
  have hv6 := (B.hP_le_N 6 (by wr_omega)).1
  have hv7 := (B.hP_le_N 7 (by wr_omega)).1
  have h8n := B.h8n_le
  have hn10 := B.hn10
  simp only [lhRunChordPathsD] at hv4 hv5 hv6 hv7
  unfold lhRunSphChordCopyRailsCost lhRunSphChordCopyRail1Cost lcTxPathOffCost
    lhRunSphChordRails4 lhRunChordRailsD
  simp only [Path.reverse, List.length_reverse] at hv5 hv7 ⊢
  wr_omega

private lemma lhNeeds_eight_space_le {idx : Lemma107Idx} {st : LetterHandleStripOut}
    (B : LhNeedsSizeBounds idx st) :
    (lhRunChordEightD idx st).space ≤
      120 + 24 * idx.S.graph.n + 68 * (lhRfA idx).M.F +
        34 * (lhRfR idx st 0).M.F + 34 * (lhRfR idx st 1).M.F := by
  have hS : ∀ k < 8, lhRunChordOneSpace ((lhRunChordEightD idx st).chord k) ≤
      15 + 3 * idx.S.graph.n + 17 * ((lhRunChordEightD idx st).chord k).M.F := by
    intro k hk
    have hp := B.hP_le_N k hk
    interval_cases k
    · exact chordOne_space_le _ hp.1 hp.2 B.hΩ_pos B.hΩ_le_FA
    · exact chordOne_space_le _ hp.1 hp.2 B.hΩ_pos B.hΩ_le_FA
    · exact chordOne_space_le _ hp.1 hp.2 B.hΩ_pos B.hΩ_le_FA
    · exact chordOne_space_le _ hp.1 hp.2 B.hΩ_pos B.hΩ_le_FA
    · exact chordOne_space_le _ hp.1 hp.2 (B.hΛ_pos 0) (B.hΛ_le_FR 0)
    · exact chordOne_space_le _ hp.1 hp.2 (B.hΛ_pos 0) (B.hΛ_le_FR 0)
    · exact chordOne_space_le _ hp.1 hp.2 (B.hΛ_pos 1) (B.hΛ_le_FR 1)
    · exact chordOne_space_le _ hp.1 hp.2 (B.hΛ_pos 1) (B.hΛ_le_FR 1)
  have h0 := hS 0 (by wr_omega); have h1 := hS 1 (by wr_omega)
  have h2 := hS 2 (by wr_omega); have h3 := hS 3 (by wr_omega)
  have h4 := hS 4 (by wr_omega); have h5 := hS 5 (by wr_omega)
  have h6 := hS 6 (by wr_omega); have h7 := hS 7 (by wr_omega)
  unfold LhRunChordEightData.space LhRunChordEightData.S
  have hm0 : ((lhRunChordEightD idx st).chord 0).M.F = (lhRfA idx).M.F := rfl
  have hm1 : ((lhRunChordEightD idx st).chord 1).M.F = (lhRfA idx).M.F := rfl
  have hm2 : ((lhRunChordEightD idx st).chord 2).M.F = (lhRfA idx).M.F := rfl
  have hm3 : ((lhRunChordEightD idx st).chord 3).M.F = (lhRfA idx).M.F := rfl
  have hm4 : ((lhRunChordEightD idx st).chord 4).M.F = (lhRfR idx st 0).M.F := rfl
  have hm5 : ((lhRunChordEightD idx st).chord 5).M.F = (lhRfR idx st 0).M.F := rfl
  have hm6 : ((lhRunChordEightD idx st).chord 6).M.F = (lhRfR idx st 1).M.F := rfl
  have hm7 : ((lhRunChordEightD idx st).chord 7).M.F = (lhRfR idx st 1).M.F := rfl
  wr_omega

private lemma lhNeeds_eight_cost_le {idx : Lemma107Idx} {st : LetterHandleStripOut}
    (B : LhNeedsSizeBounds idx st) :
    (lhRunChordEightD idx st).cost ≤
      7368 * (lhRfA idx).M.F + 3684 * (lhRfR idx st 0).M.F + 3684 * (lhRfR idx st 1).M.F +
        2280 * idx.S.graph.n + 16040 := by
  have hC : ∀ k < 8, lhRunChordOneCost ((lhRunChordEightD idx st).chord k) ≤
      1842 * ((lhRunChordEightD idx st).chord k).M.F + 285 * idx.S.graph.n + 1905 := by
    intro k hk
    have hp := B.hP_le_N k hk
    interval_cases k
    · exact chordOne_cost_le _ hp.1 hp.2 B.hΩ_pos B.hΩ_le_FA
    · exact chordOne_cost_le _ hp.1 hp.2 B.hΩ_pos B.hΩ_le_FA
    · exact chordOne_cost_le _ hp.1 hp.2 B.hΩ_pos B.hΩ_le_FA
    · exact chordOne_cost_le _ hp.1 hp.2 B.hΩ_pos B.hΩ_le_FA
    · exact chordOne_cost_le _ hp.1 hp.2 (B.hΛ_pos 0) (B.hΛ_le_FR 0)
    · exact chordOne_cost_le _ hp.1 hp.2 (B.hΛ_pos 0) (B.hΛ_le_FR 0)
    · exact chordOne_cost_le _ hp.1 hp.2 (B.hΛ_pos 1) (B.hΛ_le_FR 1)
    · exact chordOne_cost_le _ hp.1 hp.2 (B.hΛ_pos 1) (B.hΛ_le_FR 1)
  have h0 := hC 0 (by wr_omega); have h1 := hC 1 (by wr_omega)
  have h2 := hC 2 (by wr_omega); have h3 := hC 3 (by wr_omega)
  have h4 := hC 4 (by wr_omega); have h5 := hC 5 (by wr_omega)
  have h6 := hC 6 (by wr_omega); have h7 := hC 7 (by wr_omega)
  unfold LhRunChordEightData.cost LhRunChordEightData.C
  have hm0 : ((lhRunChordEightD idx st).chord 0).M.F = (lhRfA idx).M.F := rfl
  have hm1 : ((lhRunChordEightD idx st).chord 1).M.F = (lhRfA idx).M.F := rfl
  have hm2 : ((lhRunChordEightD idx st).chord 2).M.F = (lhRfA idx).M.F := rfl
  have hm3 : ((lhRunChordEightD idx st).chord 3).M.F = (lhRfA idx).M.F := rfl
  have hm4 : ((lhRunChordEightD idx st).chord 4).M.F = (lhRfR idx st 0).M.F := rfl
  have hm5 : ((lhRunChordEightD idx st).chord 5).M.F = (lhRfR idx st 0).M.F := rfl
  have hm6 : ((lhRunChordEightD idx st).chord 6).M.F = (lhRfR idx st 1).M.F := rfl
  have hm7 : ((lhRunChordEightD idx st).chord 7).M.F = (lhRfR idx st 1).M.F := rfl
  wr_omega

/-! ## 4. Public Budget Field Theorems -/

/-- Field `space` of `LhRunChordPiecesNeeds`: the 145 output words plus the bump-heap budgets of
the five sub-calls fit inside `lhRunBuildChordPiecesSpace idx st`. -/
public theorem lhRunChordPiecesNeeds_space
    (_w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (_pIn : LhRunInputPtrs)
    (_pCr : LhRunCropPtrs) (_pRc0 _pRc1 : LhRunRectPtrs) (_pRf : LhRunRefinePtrs) (_hp _rem : ℕ)
    (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx) (hst : lhRunStripPost idx st)
    (_hpIn : _pIn.Fits idx _w) (_hpCr : _pCr.Fits idx _w)
    (_hpRc0 : _pRc0.Fits idx.S.graph (lhRcD idx st 0) _w)
    (_hpRc1 : _pRc1.Fits idx.S.graph (lhRcD idx st 1) _w)
    (_hpRf : _pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) _w)
    (_hhp : _hp + lhRunBuildChordPiecesSpace idx st + _rem < 2 ^ _w)
    (_hw128 : 128 < 2 ^ _w) :
    145 + lhRunSphChordBanksSpace (lhRcD idx st 0) (lhRcD idx st 1)
        (letterHandleCropDet idx).ring.Ω_g.length +
      lhRunSphChordPathsWSpace idx + lhRunSphChordRailsUsed (lhRunChordRails0 idx st) +
      (lhRunChordEightD idx st).space + lhRunSphChordSkelSpace idx st ≤
      lhRunBuildChordPiecesSpace idx st := by
  have B := lhNeedsSizeBounds_of idx hℓ hpre hst
  have h1 := lhNeeds_banks_space_le B
  have h2 := lhNeeds_rails_space_le B
  have h3 := lhNeeds_eight_space_le B
  have hGn : 80 ≤ idx.S.graph.n := by have := B.h8n_le; have := B.hn10; wr_omega
  unfold lhRunSphChordPathsWSpace lhRunSphChordSkelSpace lhRunBuildChordPiecesSpace
  dsimp only
  wr_omega

/-- Field `cost` of `LhRunChordPiecesNeeds`: the five sub-call costs plus 600 steps fit inside
`lhRunBuildChordPiecesCost idx st`. -/
public theorem lhRunChordPiecesNeeds_cost
    (_w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (_pIn : LhRunInputPtrs)
    (_pCr : LhRunCropPtrs) (_pRc0 _pRc1 : LhRunRectPtrs) (_pRf : LhRunRefinePtrs) (_hp _rem : ℕ)
    (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx) (hst : lhRunStripPost idx st)
    (_hpIn : _pIn.Fits idx _w) (_hpCr : _pCr.Fits idx _w)
    (_hpRc0 : _pRc0.Fits idx.S.graph (lhRcD idx st 0) _w)
    (_hpRc1 : _pRc1.Fits idx.S.graph (lhRcD idx st 1) _w)
    (_hpRf : _pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) _w)
    (_hhp : _hp + lhRunBuildChordPiecesSpace idx st + _rem < 2 ^ _w)
    (_hw128 : 128 < 2 ^ _w) :
    lhRunSphChordBanksCost (lhRcD idx st 0) (lhRcD idx st 1)
        (letterHandleCropDet idx).ring.Ω_g.length +
      lhRunSphChordPathsWCost idx + lhRunSphChordCopyRailsCost (lhRunChordRailsD idx st) +
      (lhRunChordEightD idx st).cost + lhRunSphChordSkelCost idx st + 600 ≤
      lhRunBuildChordPiecesCost idx st := by
  have B := lhNeedsSizeBounds_of idx hℓ hpre hst
  have h1 := lhNeeds_banks_cost_le B
  have h2 := lhNeeds_rails_cost_le B
  have h3 := lhNeeds_eight_cost_le B
  have hGn : 80 ≤ idx.S.graph.n := by have := B.h8n_le; have := B.hn10; wr_omega
  unfold lhRunSphChordPathsWCost lhRunSphChordSkelCost lhRunBuildChordPiecesCost
  dsimp only
  wr_omega

end MinorDecomp
