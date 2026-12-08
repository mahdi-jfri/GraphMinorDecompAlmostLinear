/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesFacts
public import MinorDecomp.Nest.BandAlgoPlanarCertMain
import all MinorDecomp.Nest.BandAlgoLayersTraceMath
import all MinorDecomp.Nest.BandAlgoPlanarCertCycles
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Facts and Input Header Reads for `bandPlanarPictureRun` (`BandAlgoPlanarRunMainCyclesFacts`)

1. `lpRunCyclesFacts_of_pre`: derives `LpRunCyclesFacts I st surfCh` (all fields of
   `(lpRunCycData I st surfCh).Ok` plus agreement of `cycD 0/1` and `cycΓ 0/1` with
   `planarCyclesDet`) from `I.Pre lemma107PlanarD`, a Stage 1 certificate `cc : PlanarCropCert I`,
   `PlanarStripPost`, and `LpSurfChordOk`.
2. `lpRunMain_enc_reads`: proves the offsets and entries read from `I.enc` by
   `bandPlanarPictureRun` to recover `I.s`, `I.K`, `I.S.graph.n`, and `I.S.graph.m`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

/-! ## 1. Helper Lemmas -/

private lemma lastIdxInMask_of_exists_le (mask vs : List ℕ) (M : ℕ)
    (hex : ∃ k, ∃ hk : k < vs.length, mask.getD (vs[k]'hk) 0 ≠ 0)
    (hle : ∀ k (hk : k < vs.length), mask.getD (vs[k]'hk) 0 ≠ 0 → k ≤ M) :
    lastIdxInMask mask vs ≤ M ∧
    lastIdxInMask mask vs < vs.length ∧
    mask.getD (vs.getD (lastIdxInMask mask vs) 0) 0 ≠ 0 := by
  classical
  let S : Finset ℕ := (Finset.range vs.length).filter fun k => mask.getD (vs.getD k 0) 0 ≠ 0
  have hne : S.Nonempty := by
    obtain ⟨k, hk, hmk⟩ := hex
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩⟩
    rwa [List.getD_eq_getElem _ _ hk]
  let b := S.max' hne
  have hb_mem : b ∈ S := Finset.max'_mem S hne
  have hb_lt : b < vs.length := Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1
  have hb_mk : mask.getD (vs[b]'hb_lt) 0 ≠ 0 := by
    have h := (Finset.mem_filter.mp hb_mem).2
    rwa [List.getD_eq_getElem _ _ hb_lt] at h
  have hb_suf : ∀ k (hk : k < vs.length), b < k → mask.getD (vs[k]'hk) 0 = 0 := by
    intro k hk hbk
    by_contra hne0
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by
      rwa [List.getD_eq_getElem _ _ hk]⟩
    have hle_b := Finset.le_max' S k hk_mem
    wr_omega
  have heq : lastIdxInMask mask vs = b := lastIdxInMask_eq_unique mask vs hb_lt hb_mk hb_suf
  rw [heq]
  refine ⟨hle b hb_lt hb_mk, hb_lt, ?_⟩
  rwa [List.getD_eq_getElem _ _ hb_lt]

private lemma lpMarkMask_getD_ne_zero (N : ℕ) (ls : List ℕ) {v : ℕ} (hv : v < N) :
    (markListMask N ls).getD v 0 ≠ 0 ↔ v ∈ ls := by
  rw [List.getD_eq_getElem _ _ (by simp [markListMask, hv])]
  simp only [markListMask, List.getElem_map, List.getElem_range]
  split_ifs with h <;> simp [h]

private lemma lpCrop_bX0_len (I : Lemma107PlanarInput) :
    (planarCropDet I).bX0.length = I.r := by
  simp [planarCropDet]

private lemma lpCrop_bY0_len (I : Lemma107PlanarInput) :
    (planarCropDet I).bY0.length = I.r := by
  simp [planarCropDet]

private lemma lpRect_selAll_len (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut) :
    (planarRectDet I cr st).selAll.length = 8 * I.n := by
  simp [planarRectDet]

private lemma lpRect_railsS_len (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut) :
    (planarRectDet I cr st).rails_S.length = 8 * I.n := by
  simp [planarRectDet]

private lemma traceCycleDet_chord_congr {G : Graph} {M M_det : NodeMap}
    (φ : NodeMapIso M M_det) (hM : M.IsValid)
    {cs cs_det : List Cell}
    (hcs_len : cs_det.length = cs.length)
    (hcs_edges : ∀ k : Fin cs.length, (cs_det[k.1]'(hcs_len.symm ▸ k.2)).edges = cs[k].edges)
    (hcs_ports : ∀ k : Fin cs.length, (cs_det[k.1]'(hcs_len.symm ▸ k.2)).ports = cs[k].ports)
    (hcell_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_edisj : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ → ∀ e, e ∈ cs[k₁].edges → e ∉ cs[k₂].edges)
    (hcell_np : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ v ∈ cs[k₁].verts, v ∈ cs[k₂].verts → M.IsNode v)
    {D : Cycle} (hD : D.IsCycleIn G)
    (hD_cov : ∀ e ∈ D.edges, ∃ k : Fin cs.length, e ∈ cs[k].edges)
    {Γ : List (Fin M.F)} (hΓ_cyc : M.toMap.IsCycle Γ) (hΓ_len : 4 ≤ Γ.length)
    (hΓ_lab : ∀ c ∈ Γ, (∃ v ∈ D.verts, M.lab c = some v) ∧ ∃ v ∈ D.verts, M.lab (M.t0 c) = some v)
    (hΓ_nodes : ∀ v, (∃ c ∈ Γ, M.lab c = some v) ↔ v ∈ D.verts ∧ M.IsNode v)
    {ch1 ch2 : ℕ → ℕ → ℕ → ℕ}
    (hch : ∀ k < cs_det.length,
      let c := cs_det.getD k emptyCell
      ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → ch1 k a b = ch2 k a b) :
    traceCycleDet D (lcIsNodeFn M_det G.n) (lcEdgeCellFn cs_det G.m) ch1 =
    traceCycleDet D (lcIsNodeFn M_det G.n) (lcEdgeCellFn cs_det G.m) ch2 := by
  classical
  let isNode := lcIsNodeFn M_det G.n
  let edgeCell := lcEdgeCellFn cs_det G.m
  have hisNode : ∀ v < G.n, isNode v = true ↔ M.IsNode v := fun v hv =>
    (lcIsNodeFn_spec M_det G.n hv).trans (φ.isNode_iff v)
  have hedgeCell : ∀ (k : Fin cs.length), ∀ e ∈ cs[k].edges, edgeCell e = k.1 := by
    intro k e he
    obtain ⟨hlt, _, _⟩ := hcell_edges cs[k] (List.getElem_mem k.2) e he
    have hk_det : k.1 < cs_det.length := hcs_len.symm ▸ k.2
    have he_det : e ∈ (cs_det[k.1]'hk_det).edges := by rw [hcs_edges k]; exact he
    exact lcEdgeCellFn_eq cs_det G.m hlt (k := ⟨k.1, hk_det⟩) he_det fun k' he' => by
      have hk'_lt : k'.1 < cs.length := hcs_len ▸ k'.2
      let k'' : Fin cs.length := ⟨k'.1, hk'_lt⟩
      have he'_cs : e ∈ cs[k''].edges := by rw [← hcs_edges k'']; exact he'
      by_contra hne
      have hne'' : k'' ≠ k := fun h => hne (Fin.ext (by simpa [k''] using congrArg Fin.val h))
      exact hcell_edisj k'' k hne'' e he'_cs he
  let nodeIdxs : List (Fin D.verts.length) :=
    (List.finRange D.verts.length).filter (fun idx => decide (M.IsNode D.verts[idx]))
  have hidxs_eq : traceCycleNodeIdxs D isNode = nodeIdxs.map Fin.val := by
    unfold traceCycleNodeIdxs
    have hrg : List.range D.verts.length = (List.finRange D.verts.length).map Fin.val := by
      apply List.ext_getElem (by simp); intro j _ _; simp
    rw [hrg, List.filter_map]
    congr 1
    apply List.filter_congr
    intro idx _
    simp only [Function.comp_apply]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.getD_eq_getElem _ _ idx.2]
    exact hisNode _ (hD.2.2.2.2.1 _ (List.getElem_mem idx.2))
  have hmap_nodeIdxs : nodeIdxs.map (fun idx : Fin D.verts.length => D.verts[idx]) =
      D.verts.filter (fun v => decide (M.IsNode v)) := by
    have hv : D.verts = (List.finRange D.verts.length).map (fun idx => D.verts[idx]) := by
      apply List.ext_getElem (by simp); intro j _ _; simp
    conv_rhs => rw [hv]
    rw [List.filter_map]; rfl
  have hBlen : Γ.length = nodeIdxs.length := by
    have hBlab : ∀ c ∈ Γ, ∃ v, M.lab c = some v := fun c hc => by
      obtain ⟨⟨v, _, hv⟩, _⟩ := hΓ_lab c hc; exact ⟨v, hv⟩
    have h1 := NodeMap.cycle_length_eq_filter_nodes hM hΓ_cyc hBlab hD.2.2.1 hΓ_nodes
    have h2 := congrArg List.length hmap_nodeIdxs
    simpa [h1] using h2.symm
  have hKpos : 0 < nodeIdxs.length := by wr_omega
  have hidx_mono : ∀ s t : Fin nodeIdxs.length, s < t → (nodeIdxs[s]).1 < (nodeIdxs[t]).1 := by
    have hsort : nodeIdxs.Pairwise (fun a b : Fin D.verts.length => a.1 < b.1) := by
      apply List.Pairwise.filter
      rw [List.pairwise_iff_getElem]; intro a b ha hb hab; simp [hab]
    intro s t hst; exact (List.pairwise_iff_getElem.mp hsort) s.1 t.1 s.2 t.2 hst
  have hidx_isNode : ∀ t : Fin nodeIdxs.length, M.IsNode D.verts[nodeIdxs[t]] := fun t => by
    have hmem : nodeIdxs[t] ∈ (List.finRange D.verts.length).filter
        (fun idx => decide (M.IsNode D.verts[idx])) := List.getElem_mem t.2
    simpa using (List.mem_filter.mp hmem).2
  have hidx_comp : ∀ q : Fin D.verts.length, M.IsNode D.verts[q] → q ∈ nodeIdxs := fun q hq =>
    List.mem_filter.mpr ⟨List.mem_finRange q, decide_eq_true hq⟩
  have hmid_not := nodeIdxs_mid_not_node hD nodeIdxs (by wr_omega) hidx_mono hidx_comp
  have hidx_inj : Function.Injective (fun t : Fin nodeIdxs.length => nodeIdxs[t]) := fun s t hij => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact Nat.ne_of_lt (hidx_mono s t h) (congrArg Fin.val hij)
    · exact Nat.ne_of_lt (hidx_mono t s h) (congrArg Fin.val hij.symm)
  let nxt (t : Fin nodeIdxs.length) : Fin nodeIdxs.length :=
    ⟨(t.1 + 1) % nodeIdxs.length, Nat.mod_lt _ hKpos⟩
  have hne_nxt : ∀ t : Fin nodeIdxs.length, nodeIdxs[t] ≠ nodeIdxs[nxt t] := fun t heq => by
    have h2 : t.1 = (t.1 + 1) % nodeIdxs.length := congrArg Fin.val (hidx_inj heq)
    by_cases ht : t.1 + 1 < nodeIdxs.length
    · rw [Nat.mod_eq_of_lt ht] at h2; wr_omega
    · rw [show t.1 + 1 = nodeIdxs.length by wr_omega, Nat.mod_self] at h2; wr_omega
  unfold traceCycleDet
  apply List.ext_getElem (by simp)
  intro t h1 _
  have ht : t < nodeIdxs.length := by
    rw [List.length_map, List.length_range, hidxs_eq, List.length_map] at h1; exact h1
  simp only [List.getElem_map, List.getElem_range]
  have gi : (traceCycleNodeIdxs D isNode).getD t 0 = (nodeIdxs[t]'ht).1 := by
    rw [hidxs_eq, List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map]
  have gj : (traceCycleNodeIdxs D isNode).getD ((t + 1) % (traceCycleNodeIdxs D isNode).length) 0 =
      (nodeIdxs[(t + 1) % nodeIdxs.length]'(Nat.mod_lt _ hKpos)).1 := by
    rw [hidxs_eq, List.length_map, List.getD_eq_getElem _ _ (by simp [Nat.mod_lt _ hKpos]),
      List.getElem_map]
  rw [gi, gj]
  let ia : Fin D.verts.length := nodeIdxs[t]'ht
  let ib : Fin D.verts.length := nodeIdxs[nxt ⟨t, ht⟩]
  have he_idx : ia.1 < D.edges.length := hD.2.1.symm ▸ ia.2
  obtain ⟨k, hk⟩ := hD_cov (D.edges[ia.1]'he_idx) (List.getElem_mem he_idx)
  obtain ⟨hva, hvb⟩ := cycle_arc_stays_in_cell hcell_edges hcell_sh hD hD_cov
    (hne_nxt ⟨t, ht⟩) (hmid_not ⟨t, ht⟩) hk
  have ha : D.verts[ia.1]'ia.2 ∈ cs[k].ports :=
    hcell_np cs[k] (List.getElem_mem k.2) _ hva (hidx_isNode ⟨t, ht⟩)
  have hb : D.verts[ib.1]'ib.2 ∈ cs[k].ports :=
    hcell_np cs[k] (List.getElem_mem k.2) _ hvb (hidx_isNode (nxt ⟨t, ht⟩))
  have hab : D.verts[ia.1]'ia.2 ≠ D.verts[ib.1]'ib.2 := fun heq =>
    hne_nxt ⟨t, ht⟩ (Fin.ext ((List.Nodup.getElem_inj_iff hD.2.2.1).mp heq))
  have hk_det : k.1 < cs_det.length := hcs_len.symm ▸ k.2
  have ha' : D.verts[ia.1]'ia.2 ∈ (cs_det.getD k.1 emptyCell).ports := by
    rw [List.getD_eq_getElem _ _ hk_det, hcs_ports k]; exact ha
  have hb' : D.verts[ib.1]'ib.2 ∈ (cs_det.getD k.1 emptyCell).ports := by
    rw [List.getD_eq_getElem _ _ hk_det, hcs_ports k]; exact hb
  have ge : edgeCell (D.edges.getD ia.1 0) = k.1 := by
    rw [List.getD_eq_getElem _ _ he_idx]; exact hedgeCell k _ hk
  have hv1 : D.verts.getD ia.1 0 = D.verts[ia.1]'ia.2 := List.getD_eq_getElem _ _ ia.2
  have hv2 : D.verts.getD ib.1 0 = D.verts[ib.1]'ib.2 := List.getD_eq_getElem _ _ ib.2
  change ch1 (edgeCell (D.edges.getD ia.1 0)) (D.verts.getD ia.1 0) (D.verts.getD ib.1 0) =
    ch2 (edgeCell (D.edges.getD ia.1 0)) (D.verts.getD ia.1 0) (D.verts.getD ib.1 0)
  rw [ge, hv1, hv2]
  exact hch k.1 hk_det _ ha' _ hb' hab

/-! ## 2. Stage (d) Facts from Precondition and Strip Postcondition -/

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet planarCyclesDet

public section

/-- Derives `LpRunCyclesFacts I st surfCh` from `I.Pre lemma107PlanarD`, a Stage 1 certificate `cc`,
the strip postcondition `PlanarStripPost`, and `LpSurfChordOk`. -/
theorem lpRunCyclesFacts_of_pre {I : Lemma107PlanarInput} {st : PlanarStripOut}
    {surfCh : List ℕ} {cc : PlanarCropCert I} {srem : ℕ}
    (hpre : I.Pre lemma107PlanarD)
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st)
    (hch : LpSurfChordOk
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)) surfCh) :
    LpRunCyclesFacts I st surfCh := by
  classical
  obtain ⟨bc⟩ := planarRefBandDet_cert I hpre cc hst
  have hcycCert := planarCyclesDet_cert I cc bc
  obtain ⟨_, st_drawn', _, _, _, hst_paths', _, _, _, _, _, hrails_S', _, _, _, _, _, _, _, _, _, _⟩ :=
    planarStrip_of_post cc hst
  wr_set cr := planarCropDet I
  wr_set rc2 := planarRectDet I cr st
  wr_set rb := planarRefBandDet cr rc2
  wr_set cyc := planarCyclesDet I cr rc2 rb
  wr_set x := lpRunCycData I st surfCh
  have hB := planarInputBounds I
  have hP := hpre.2.2.2.2.2.2.2.1
  have hCyl := hpre.2.2.2.2.1
  have hcyl_len : x.cylPs.length = 9 + 3 * I.s + 2 * I.K + I.R.cells.length := by
    simp [x, lpRunCycData, cylParts]; wr_omega
  have hring_eq : ∀ (i : ℕ) (hi : i < 3 * I.n + 2),
      x.ring i = I.C ⟨I.c + Wall.lemma106L I.p + 1 + 1 + i,
        planarMergeRingLt hi (bandStep_g_room cc.hn cc.hc_room)⟩ := by
    intro i hi
    have hgi : cr.g + 1 + i = I.c + Wall.lemma106L I.p + 1 + 1 + i := by
      have hg : cr.g = I.c + Wall.lemma106L I.p + 1 := cc.hg_eq
      wr_omega
    let rFin : Fin I.s := ⟨I.c + Wall.lemma106L I.p + 1 + 1 + i,
      planarMergeRingLt hi (bandStep_g_room cc.hn cc.hc_room)⟩
    have hv := cylParts_getD_ringVerts I.T I.hR I.arcChoice I.hN I.P rFin
    have he := cylParts_getD_ringEdges I.T I.hR I.arcChoice I.hN I.P rFin
    unfold LpRunCycIn.ring LpRunCycIn.ringV LpRunCycIn.ringE
    change (⟨(cylParts I.T I.hR I.arcChoice I.hN I.P).getD (9 + (cr.g + 1 + i)) [],
             (cylParts I.T I.hR I.arcChoice I.hN I.P).getD (9 + I.s + (cr.g + 1 + i)) []⟩ : Cycle) =
      I.C rFin
    rw [hgi, hv, he]
  have hray_eq : ∀ a : Fin I.K, x.ray a.1 = I.P a := fun a => by
    have hv := cylParts_getD_rayVerts I.T I.hR I.arcChoice I.hN I.P a
    have he := cylParts_getD_rayEdges I.T I.hR I.arcChoice I.hN I.P a
    unfold LpRunCycIn.ray LpRunCycIn.rayV LpRunCycIn.rayE
    change (⟨(cylParts I.T I.hR I.arcChoice I.hN I.P).getD (9 + 2 * I.s + a.1) [],
             (cylParts I.T I.hR I.arcChoice I.hN I.P).getD (9 + 2 * I.s + I.K + a.1) []⟩ : Path) =
      I.P a
    rw [hv, he]
  have hsel_len : rc2.selAll.length = 8 * I.n := lpRect_selAll_len I cr st
  have hsel_lt : ∀ k < 8 * I.n, rc2.selAll.getD k 0 < I.r := fun k hk => by
    rw [bc.hselAll ⟨k, hk⟩]; exact (bc.sel ⟨k, hk⟩).2
  have hblk_len : x.blk.length = 2 * I.r := by
    simp [x, lpRunCycData, BandKind.blocks]
  have hbX_len : cr.bX0.length = I.r := lpCrop_bX0_len I
  have hbY_len : cr.bY0.length = I.r := lpCrop_bY0_len I
  have hrails_len : rc2.rails_S.length = 8 * I.n := lpRect_railsS_len I cr st
  have hjX_eq : ∀ k : Fin (8 * I.n),
      x.jX k.1 = (I.blk ⟨(bc.sel k).1, by simp [BandKind.blocks]; have := (bc.sel k).2; wr_omega⟩).1 := fun k => by
    unfold LpRunCycIn.jX
    change (List.ofFn fun j => (I.blk j).1).getD (rc2.selAll.getD k.1 0) 0 = _
    rw [bc.hselAll k, List.getD_eq_getElem _ _ (by simp [BandKind.blocks]; have := (bc.sel k).2; wr_omega)]
    simp
  have hjY_eq : ∀ k : Fin (8 * I.n),
      x.jY k.1 = (I.blk ⟨2 * I.r - 1 - (bc.sel k).1, by simp [BandKind.blocks]; have := (bc.sel k).2; wr_omega⟩).1 := fun k => by
    unfold LpRunCycIn.jY
    change (List.ofFn fun j => (I.blk j).1).getD (2 * I.r - 1 - rc2.selAll.getD k.1 0) 0 = _
    rw [bc.hselAll k, List.getD_eq_getElem _ _ (by simp [BandKind.blocks]; have := (bc.sel k).2; wr_omega)]
    simp
  have hbX_eq : ∀ k : Fin (8 * I.n),
      x.bX k.1 = cc.bRay (I.blk ⟨(bc.sel k).1, by simp [BandKind.blocks]; have := (bc.sel k).2; wr_omega⟩) := fun k => by
    unfold LpRunCycIn.bX
    change cr.bX0.getD (rc2.selAll.getD k.1 0) 0 = _
    rw [bc.hselAll k]; exact cc.hbX0_getD (bc.sel k)
  have hbY_eq : ∀ k : Fin (8 * I.n),
      x.bY k.1 = cc.bRay (I.blk ⟨2 * I.r - 1 - (bc.sel k).1, by simp [BandKind.blocks]; have := (bc.sel k).2; wr_omega⟩) := fun k => by
    unfold LpRunCycIn.bY
    change cr.bY0.getD (rc2.selAll.getD k.1 0) 0 = _
    rw [bc.hselAll k]; exact cc.hbY0_getD (bc.sel k)
  -- Helper: `x.cycD o i = (bc.G.sph o).D i` for `i < 3 * I.n + 2`.
  have hcycD0 : ∀ i : Fin (3 * I.n + 2), x.cycD 0 i.1 = (bc.G.sph ⟨0, by decide⟩).D i := by
    intro i
    have hkR : 8 * I.n - 3 - i.1 < 8 * I.n := by have := cc.hn; have := i.2; wr_omega
    have hkL : 2 + i.1 < 8 * I.n := by have := cc.hn; have := i.2; wr_omega
    let fR : Fin (8 * I.n) := ⟨8 * I.n - 3 - i.1, hkR⟩
    let fL : Fin (8 * I.n) := ⟨2 + i.1, hkL⟩
    have hD0_eq : x.cycD 0 i.1 = spliceCycleDet [
      lcCycleArcAvoiding (x.ring i.1)
        ((x.ray (x.jX fR.1)).verts.getD (lastIdxInMask (markListMask I.S.graph.n (x.ring i.1).verts) (x.ray (x.jX fR.1)).verts) 0)
        ((x.ray (x.jY fR.1)).verts.getD (lastIdxInMask (markListMask I.S.graph.n (x.ring i.1).verts) (x.ray (x.jY fR.1)).verts) 0)
        [(x.ray (x.jX fL.1)).verts.getD (lastIdxInMask (markListMask I.S.graph.n (x.ring i.1).verts) (x.ray (x.jX fL.1)).verts) 0,
         (x.ray (x.jY fL.1)).verts.getD (lastIdxInMask (markListMask I.S.graph.n (x.ring i.1).verts) (x.ray (x.jY fL.1)).verts) 0],
      (lcMidPath (x.ray (x.jX fR.1))
        (lastIdxInMask (markListMask I.S.graph.n (x.ring i.1).verts) (x.ray (x.jX fR.1)).verts)
        (x.bX fR.1) (rc2.rails_S.getD fR.1 ⟨[], []⟩)
        (x.ray (x.jY fR.1))
        (lastIdxInMask (markListMask I.S.graph.n (x.ring i.1).verts) (x.ray (x.jY fR.1)).verts)
        (x.bY fR.1)).reverse] := rfl
    rw [hD0_eq, hring_eq i.1 i.2, hjX_eq fR, hjY_eq fR, hjX_eq fL, hjY_eq fL,
      hray_eq, hray_eq, hray_eq, hray_eq, hbX_eq fR, hbY_eq fR, ← bc.hrails_S fR]
    exact (bc.hD_det i).1.symm
  have hcycD1 : ∀ i : Fin (3 * I.n + 2), x.cycD 1 i.1 = (bc.G.sph ⟨1, by decide⟩).D i := by
    intro i
    have hkR : 8 * I.n - 3 - i.1 < 8 * I.n := by have := cc.hn; have := i.2; wr_omega
    have hkL : 2 + i.1 < 8 * I.n := by have := cc.hn; have := i.2; wr_omega
    let fR : Fin (8 * I.n) := ⟨8 * I.n - 3 - i.1, hkR⟩
    let fL : Fin (8 * I.n) := ⟨2 + i.1, hkL⟩
    have hD1_eq : x.cycD 1 i.1 = spliceCycleDet [
      lcCycleArcAvoiding (x.ring i.1)
        ((x.ray (x.jY fL.1)).verts.getD (lastIdxInMask (markListMask I.S.graph.n (x.ring i.1).verts) (x.ray (x.jY fL.1)).verts) 0)
        ((x.ray (x.jX fL.1)).verts.getD (lastIdxInMask (markListMask I.S.graph.n (x.ring i.1).verts) (x.ray (x.jX fL.1)).verts) 0)
        [(x.ray (x.jX fR.1)).verts.getD (lastIdxInMask (markListMask I.S.graph.n (x.ring i.1).verts) (x.ray (x.jX fR.1)).verts) 0,
         (x.ray (x.jY fR.1)).verts.getD (lastIdxInMask (markListMask I.S.graph.n (x.ring i.1).verts) (x.ray (x.jY fR.1)).verts) 0],
      lcMidPath (x.ray (x.jX fL.1))
        (lastIdxInMask (markListMask I.S.graph.n (x.ring i.1).verts) (x.ray (x.jX fL.1)).verts)
        (x.bX fL.1) (rc2.rails_S.getD fL.1 ⟨[], []⟩)
        (x.ray (x.jY fL.1))
        (lastIdxInMask (markListMask I.S.graph.n (x.ring i.1).verts) (x.ray (x.jY fL.1)).verts)
        (x.bY fL.1)] := rfl
    rw [hD1_eq, hring_eq i.1 i.2, hjX_eq fR, hjY_eq fR, hjX_eq fL, hjY_eq fL,
      hray_eq, hray_eq, hray_eq, hray_eq, hbX_eq fL, hbY_eq fL, ← bc.hrails_S fL]
    exact (bc.hD_det i).2.symm
  -- RayOk for any radial path `a : Fin I.K` at any level `i < 3 * I.n + 2`:
  have hrayOk : ∀ (i : Fin (3 * I.n + 2)) (a : Fin I.K), x.RayOk i.1 a.1 (cc.bRay a) := by
    intro i a
    let rFin : Fin I.s := ⟨I.c + Wall.lemma106L I.p + 1 + 1 + i.1,
      planarMergeRingLt i.2 (bandStep_g_room cc.hn cc.hc_room)⟩
    have hP_orth := hP.1 a
    have hP_path := hP_orth.1.1
    obtain ⟨fg, hfg, hfg_Ω, _, _, _, _, _, htrim_rings⟩ :=
      trimGapRadialAtCrop I.T I.hR hCyl I.arcChoice cc.hs I.hN cc.rc hP_orth
    obtain ⟨hb_lt, _, hb_suf⟩ := cc.hbRay a
    have hfg_le_b : fg ≤ cc.bRay a := by
      by_contra hgt
      exact hb_suf fg hfg (by wr_omega) hfg_Ω
    obtain ⟨horth_out, hv_iff, _⟩ := htrim_rings rFin (Fin.mk_lt_mk.mpr (by wr_omega))
    have hex_out : ∃ v, v ∈ ((I.P a).subpath 0 fg).verts ∧ v ∈ (I.C rFin).verts := by
      obtain ⟨a₀, a₁, ha01, ha1_lt, hC_iff, _⟩ := horth_out
      have ha0_lt : a₀ < ((I.P a).subpath 0 fg).verts.length := by wr_omega
      exact ⟨((I.P a).subpath 0 fg).verts[a₀]'ha0_lt, List.getElem_mem ha0_lt,
        (hC_iff ⟨a₀, ha0_lt⟩).mpr ⟨le_rfl, ha01⟩⟩
    have hex_idx : ∃ k, ∃ hk : k < (I.P a).verts.length,
        (markListMask I.S.graph.n (I.C rFin).verts).getD ((I.P a).verts[k]'hk) 0 ≠ 0 := by
      obtain ⟨v, hv_sub, hv_C⟩ := hex_out
      have hv_P : v ∈ (I.P a).verts := ((hv_iff v).mp ⟨hv_sub, hv_C⟩).1
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_P
      exact ⟨k, hk, (lpMarkMask_getD_ne_zero I.S.graph.n _ (hP_path.2.2.2.1 _ (List.getElem_mem hk))).mpr hv_C⟩
    have hle_fg : ∀ k (hk : k < (I.P a).verts.length),
        (markListMask I.S.graph.n (I.C rFin).verts).getD ((I.P a).verts[k]'hk) 0 ≠ 0 → k ≤ fg := by
      intro k hk hmk
      have hv_C : (I.P a).verts[k]'hk ∈ (I.C rFin).verts :=
        (lpMarkMask_getD_ne_zero I.S.graph.n _ (hP_path.2.2.2.1 _ (List.getElem_mem hk))).mp hmk
      have hv_sub : (I.P a).verts[k]'hk ∈ ((I.P a).subpath 0 fg).verts :=
        ((hv_iff _).mpr ⟨List.getElem_mem hk, hv_C⟩).1
      simp only [Path.subpath, List.mem_map, List.mem_range] at hv_sub
      obtain ⟨t, ht, htv⟩ := hv_sub
      have ht_lt : t < (I.P a).verts.length := by wr_omega
      rw [Nat.zero_add, List.getD_eq_getElem _ _ ht_lt] at htv
      have htk : t = k := (List.Nodup.getElem_inj_iff hP_path.2.1).mp htv
      wr_omega
    obtain ⟨hlast_le, hlast_lt, hlast_mk⟩ :=
      lastIdxInMask_of_exists_le (markListMask I.S.graph.n (I.C rFin).verts) (I.P a).verts fg hex_idx hle_fg
    have hlast_mem : (I.P a).verts.getD
        (lastIdxInMask (markListMask I.S.graph.n (I.C rFin).verts) (I.P a).verts) 0 ∈ (I.C rFin).verts := by
      have hv_lt : (I.P a).verts.getD
          (lastIdxInMask (markListMask I.S.graph.n (I.C rFin).verts) (I.P a).verts) 0 < I.S.graph.n := by
        rw [List.getD_eq_getElem _ _ hlast_lt]
        exact hP_path.2.2.2.1 _ (List.getElem_mem hlast_lt)
      exact (lpMarkMask_getD_ne_zero I.S.graph.n _ hv_lt).mp hlast_mk
    unfold LpRunCycIn.RayOk LpRunCycIn.mask
    have hxgn : x.gn = I.S.graph.n := rfl
    rw [hxgn, hring_eq i.1 i.2, hray_eq a]
    refine ⟨?_, hP_path.2.2.1, hP_path.2.2.2.1, le_trans hlast_le hfg_le_b, hb_lt, hlast_mem⟩
    have hra : x.rayE a.1 = 9 + 2 * I.s + I.K + a.1 := rfl
    have ha2 := a.2
    wr_omega
  -- RailOk for any `k < 8 * I.n`:
  have hrailOk : ∀ k : Fin (8 * I.n), x.RailOk k.1 := fun k => by
    unfold LpRunCycIn.RailOk
    have hxr : x.rails = rc2.rails_S := rfl
    rw [hxr]
    refine ⟨by rw [hrails_len]; exact k.2, ?_⟩
    rw [← hrails_S' k]
    have hp := (hst_paths' k).2.2.1
    change ((st_drawn'.rails k).edges.map cc.rc.emb.eEmb).length + 1 =
      ((st_drawn'.rails k).verts.map cc.rc.emb.vEmb).length
    simp [hp]
  -- Cell edge disjointness / coverage facts for `bc.rb`:
  have hcs_edges : ∀ k : Fin bc.rb.surfCells.length,
      (rb.surfCells[k.1]'(bc.hsurfCells_len.symm ▸ k.2)).edges = bc.rb.surfCells[k].edges := fun k => by
    rw [bc.hsurfCells_get k]
  have hcs_ports : ∀ k : Fin bc.rb.surfCells.length,
      (rb.surfCells[k.1]'(bc.hsurfCells_len.symm ▸ k.2)).ports = bc.rb.surfCells[k].ports := fun k => by
    rw [bc.hsurfCells_get k]
  have hcell_edges : ∀ c ∈ bc.rb.surfCells, ∀ e ∈ c.edges,
      ∃ h : e < I.S.graph.m, (I.S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (I.S.graph.edge ⟨e, h⟩).2 ∈ c.verts :=
    fun c hc e he => let ⟨h, _, h1, h2⟩ := bc.rb.hcells_edges c hc e he; ⟨h, h1, h2⟩
  have hcell_edisj : ∀ k₁ k₂ : Fin bc.rb.surfCells.length, k₁ ≠ k₂ →
      ∀ e, e ∈ bc.rb.surfCells[k₁].edges → e ∉ bc.rb.surfCells[k₂].edges := fun k₁ k₂ hne e he1 he2 => by
    obtain ⟨_, hor, _, _⟩ := bc.rb.hcells_edges _ (List.getElem_mem k₁.2) e he1
    obtain ⟨_, _, huniq⟩ := bc.rb.hcells_cov e hor
    exact hne ((huniq k₁ he1).trans (huniq k₂ he2).symm)
  have hD_cov0 : ∀ i : Fin (3 * I.n + 2), ∀ e ∈ ((bc.G.sph ⟨0, by decide⟩).D i).edges,
      ∃ k : Fin bc.rb.surfCells.length, e ∈ bc.rb.surfCells[k].edges := fun i e he => by
    obtain ⟨j, hj⟩ := (bc.G.sph ⟨0, by decide⟩).D_cov i e he
    obtain ⟨_, _, hc_eq, _, _, _⟩ := bc.peel0.hcells_get j
    rw [hc_eq] at hj; exact ⟨_, hj⟩
  have hD_cov1 : ∀ i : Fin (3 * I.n + 2), ∀ e ∈ ((bc.G.sph ⟨1, by decide⟩).D i).edges,
      ∃ k : Fin bc.rb.surfCells.length, e ∈ bc.rb.surfCells[k].edges := fun i e he => by
    obtain ⟨j, hj⟩ := (bc.G.sph ⟨1, by decide⟩).D_cov i e he
    obtain ⟨_, _, hc_eq, _, _, _⟩ := bc.peel1.hcells_get j
    rw [hc_eq] at hj; exact ⟨_, hj⟩
  -- TraceOk helper:
  have htraceOk : ∀ (D : Cycle), D.IsCycleIn I.S.graph →
      (∀ e ∈ D.edges, ∃ k : Fin bc.rb.surfCells.length, e ∈ bc.rb.surfCells[k].edges) →
      x.TraceOk D := by
    intro D hD hcov
    have hxN : x.isNode = lcNodeMaskDet rb.M_ref I.S.graph.n := rfl
    have hxEC : x.edgeCell = lcEdgeCellTabDet rb.surfCells I.S.graph.m := rfl
    have hxCh : x.chTab = surfCh := rfl
    refine ⟨fun v hv => ?_, fun e he => ?_⟩
    · rw [hxN, lcRun_nodeMask_length]
      exact hD.2.2.2.2.1 v hv
    · obtain ⟨k, hke⟩ := hcov e he
      have hpos : 0 < rb.surfCells.length := by
        rw [bc.hsurfCells_len]; exact Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
      obtain ⟨he_lt, _, _⟩ := hcell_edges _ (List.getElem_mem k.2) e hke
      refine ⟨?_, ?_⟩
      · rw [hxEC, lcRun_edgeCellTab_length]; exact he_lt
      · rw [hxEC, hxCh, hch.hlen]
        have hlt := lcRun_edgeCellTab_lt rb.surfCells I.S.graph.m e hpos
        wr_omega
  -- Assemble `x.Ok`:
  have hok : x.Ok := {
    hn := cc.hn
    hcyl := hB.hcyl_len
    hgn := hB.hn
    hsel := ⟨hsel_len, hsel_lt⟩
    hblk := hblk_len
    hbX := ⟨hbX_len, hbY_len⟩
    hlev := fun i hi => by
      let iFin : Fin (3 * I.n + 2) := ⟨i, hi⟩
      let rFin : Fin I.s := ⟨I.c + Wall.lemma106L I.p + 1 + 1 + i,
        planarMergeRingLt hi (bandStep_g_room cc.hn cc.hc_room)⟩
      have hC_cyc := (I.hN.grounded rFin).1
      have hxn : x.n = I.n := rfl
      have hxkR : x.kR i = 8 * I.n - 3 - i := rfl
      have hkR : 8 * I.n - 3 - i < 8 * I.n := by have := cc.hn; wr_omega
      have hkL : 2 + i < 8 * I.n := by have := cc.hn; wr_omega
      have hringE_eq : x.ringE i = 9 + I.s + (cr.g + 1 + i) := rfl
      have hcr_g : cr.g = I.c + Wall.lemma106L I.p + 1 := cc.hg_eq
      have hrFin_lt : I.c + Wall.lemma106L I.p + 1 + 1 + i < I.s := rFin.2
      refine {
        hring := by wr_omega
        hC := by
          rw [hring_eq i hi]
          exact ⟨hC_cyc.2.1, by have := hC_cyc.1; wr_omega, hC_cyc.2.2.2.2.1⟩
        hXR := by
          rw [hxkR, hjX_eq ⟨8 * I.n - 3 - i, hkR⟩, hbX_eq ⟨8 * I.n - 3 - i, hkR⟩]
          exact hrayOk iFin _
        hYR := by
          rw [hxkR, hjY_eq ⟨8 * I.n - 3 - i, hkR⟩, hbY_eq ⟨8 * I.n - 3 - i, hkR⟩]
          exact hrayOk iFin _
        hXL := by
          rw [hjX_eq ⟨2 + i, hkL⟩, hbX_eq ⟨2 + i, hkL⟩]
          exact hrayOk iFin _
        hYL := by
          rw [hjY_eq ⟨2 + i, hkL⟩, hbY_eq ⟨2 + i, hkL⟩]
          exact hrayOk iFin _
        hrR := by rw [hxkR]; exact hrailOk ⟨8 * I.n - 3 - i, hkR⟩
        hrL := hrailOk ⟨2 + i, hkL⟩
        htr0 := by
          rw [hcycD0 iFin]
          exact htraceOk _ ((bc.G.sph ⟨0, by decide⟩).D_cyc iFin) (hD_cov0 iFin)
        htr1 := by
          rw [hcycD1 iFin]
          exact htraceOk _ ((bc.G.sph ⟨1, by decide⟩).D_cyc iFin) (hD_cov1 iFin) } }
  -- Prove `hD1`, `hD2`, `hG1`, `hG2`:
  have hD1 : (List.range (3 * I.n + 2)).map (x.cycD 0) = cyc.D1 := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range]; exact hcycCert.hD1_len.symm
    · intro i h1 h2
      have hi : i < 3 * I.n + 2 := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      rw [hcycD0 ⟨i, hi⟩, ← hcycCert.hD1_get ⟨i, hi⟩, List.getD_eq_getElem _ _ h2]
  have hD2 : (List.range (3 * I.n + 2)).map (x.cycD 1) = cyc.D2 := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range]; exact hcycCert.hD2_len.symm
    · intro i h1 h2
      have hi : i < 3 * I.n + 2 := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      rw [hcycD1 ⟨i, hi⟩, ← hcycCert.hD2_get ⟨i, hi⟩, List.getD_eq_getElem _ _ h2]
  obtain ⟨_, _, hΓ1_f, hΓ2_f⟩ := planarCyclesDet_fields I cr rc2 rb
  have hG1 : (List.range (3 * I.n + 2)).map (x.cycΓ 0) = cyc.Γ1 := by
    rw [hΓ1_f, ← hD1, List.map_map]
    apply List.map_congr_left
    intro i hi_mem
    have hi : i < 3 * I.n + 2 := List.mem_range.mp hi_mem
    let iFin : Fin (3 * I.n + 2) := ⟨i, hi⟩
    simp only [Function.comp_apply, LpRunCycIn.cycΓ]
    have htr_lhs : traceCycleDet (x.cycD 0 i)
        (fun v => decide (x.isNode.getD v 0 ≠ 0))
        (fun e => x.edgeCell.getD e 0) (chordLookup10 x.chTab) =
      traceCycleDet (x.cycD 0 i)
        (fun v => decide ((lcNodeMaskDet rb.M_ref I.S.graph.n).getD v 0 ≠ 0))
        (fun e => (lcEdgeCellTabDet rb.surfCells I.S.graph.m).getD e 0)
        (chordLookup10 surfCh) := rfl
    rw [htr_lhs, lcRun_isNode_eq, ← lcEdgeCellFn_eq_tabDet, hcycD0 iFin]
    have hlen4 : 4 ≤ (bc.Γ1 iFin).length := by
      have h := congrArg List.length (bc.peel0.hΓ_eq iFin)
      simp only [List.length_map, List.length_pmap] at h
      rw [← h]; exact (bc.G.sph ⟨0, by decide⟩).Γ_len iFin
    have hga := bc.hΓ_all iFin
    exact traceCycleDet_chord_congr bc.φ_ref bc.rb.hvalid bc.hsurfCells_len
      hcs_edges hcs_ports hcell_edges hcell_edisj bc.rb.hcells_node_port bc.rb.hcells_shared
      ((bc.G.sph ⟨0, by decide⟩).D_cyc iFin) (hD_cov0 iFin)
      hga.2.2.1 hlen4 hga.2.2.2.2.2.2.1 hga.2.2.2.2.1
      (fun k hk a ha b hb hab => (hch.hne k hk a ha b hb hab).1)
  have hG2 : (List.range (3 * I.n + 2)).map (x.cycΓ 1) = cyc.Γ2 := by
    rw [hΓ2_f, ← hD2, List.map_map]
    apply List.map_congr_left
    intro i hi_mem
    have hi : i < 3 * I.n + 2 := List.mem_range.mp hi_mem
    let iFin : Fin (3 * I.n + 2) := ⟨i, hi⟩
    simp only [Function.comp_apply, LpRunCycIn.cycΓ]
    have htr_lhs : traceCycleDet (x.cycD 1 i)
        (fun v => decide (x.isNode.getD v 0 ≠ 0))
        (fun e => x.edgeCell.getD e 0) (chordLookup10 x.chTab) =
      traceCycleDet (x.cycD 1 i)
        (fun v => decide ((lcNodeMaskDet rb.M_ref I.S.graph.n).getD v 0 ≠ 0))
        (fun e => (lcEdgeCellTabDet rb.surfCells I.S.graph.m).getD e 0)
        (chordLookup10 surfCh) := rfl
    rw [htr_lhs, lcRun_isNode_eq, ← lcEdgeCellFn_eq_tabDet, hcycD1 iFin]
    have hlen4 : 4 ≤ (bc.Γ2 iFin).length := by
      have h := congrArg List.length (bc.peel1.hΓ_eq iFin)
      simp only [List.length_map, List.length_pmap] at h
      rw [← h]; exact (bc.G.sph ⟨1, by decide⟩).Γ_len iFin
    have hga := bc.hΓ_all iFin
    exact traceCycleDet_chord_congr bc.φ_ref bc.rb.hvalid bc.hsurfCells_len
      hcs_edges hcs_ports hcell_edges hcell_edisj bc.rb.hcells_node_port bc.rb.hcells_shared
      ((bc.G.sph ⟨1, by decide⟩).D_cyc iFin) (hD_cov1 iFin)
      hga.2.2.2.1 hlen4 hga.2.2.2.2.2.2.2 hga.2.2.2.2.2.1
      (fun k hk a ha b hb hab => (hch.hne k hk a ha b hb hab).1)
  exact ⟨hok, hD1, hD2, hG1, hG2⟩

/-! ## 3. Input Header Reads for `bandPlanarPictureRun` -/

/-- Exact offsets and entries of `I.enc` read by `bandPlanarPictureRun` to recover `I.s`, `I.K`,
`I.S.graph.n`, and `I.S.graph.m` directly from `Assn.list inPtr I.enc`. -/
theorem lpRunMain_enc_reads (I : Lemma107PlanarInput) :
    let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
    let cylOff := partStart I.parts 0
    let h0Off := partStart cylPs 0
    let gOff := partStart cylPs 1
    1 < I.enc.length ∧
    I.enc.getD 1 0 = cylOff ∧
    cylOff + 2 < I.enc.length ∧
    I.enc.getD (cylOff + 1) 0 = h0Off ∧
    I.enc.getD (cylOff + 2) 0 = gOff ∧
    cylOff + h0Off + 1 < I.enc.length ∧
    I.enc.getD (cylOff + h0Off) 0 = I.s ∧
    I.enc.getD (cylOff + h0Off + 1) 0 = I.K ∧
    cylOff + gOff + 1 < I.enc.length ∧
    I.enc.getD (cylOff + gOff) 0 = I.S.graph.n ∧
    I.enc.getD (cylOff + gOff + 1) 0 = I.S.graph.m := by
  intro cylPs cylOff h0Off gOff
  have hB := planarInputBounds I
  have hparts_len : I.parts.length = 7 := hB.hparts_len
  have hcyl_len : cylPs.length = 9 + 3 * I.s + 2 * I.K + I.R.cells.length := by
    simp [cylPs, cylParts]; wr_omega
  have hpart0 : I.parts.getD 0 [] = encParts cylPs := by
    simp [Lemma107PlanarInput.parts, cylPs, encodeCylinder]
  have hcyl_add : cylOff + (encParts cylPs).length ≤ I.enc.length := by
    have h := partStart_add_le I.parts (i := 0) (by wr_omega)
    rw [hpart0] at h
    exact h
  have hget_in_cyl : ∀ k < (encParts cylPs).length,
      I.enc.getD (cylOff + k) 0 = (encParts cylPs).getD k 0 := fun k hk => by
    have h := encParts_getD_part I.parts (i := 0) (j := k) (by wr_omega) (by rw [hpart0]; exact hk)
    rw [hpart0] at h
    exact h
  have h0_part : cylPs.getD 0 [] = [I.s, I.K, I.R.cells.length] := by simp [cylPs, cylParts]
  have h1_part : cylPs.getD 1 [] = I.S.graph.encode := by simp [cylPs, cylParts]
  have h0_add : h0Off + 3 ≤ (encParts cylPs).length := by
    have h := partStart_add_le cylPs (i := 0) (by wr_omega)
    rw [h0_part] at h; simpa using h
  have h1_add : gOff + I.S.graph.encode.length ≤ (encParts cylPs).length := by
    have h := partStart_add_le cylPs (i := 1) (by wr_omega)
    rw [h1_part] at h; exact h
  have hG_ge2 : 2 ≤ I.S.graph.encode.length := by
    simp [Graph.encode, encPairs]
  have h1_I : I.enc.getD 1 0 = cylOff := encParts_getD_start I.parts (i := 0) (by wr_omega)
  have h1_c : (encParts cylPs).getD 1 0 = h0Off := encParts_getD_start cylPs (i := 0) (by wr_omega)
  have h2_c : (encParts cylPs).getD 2 0 = gOff := encParts_getD_start cylPs (i := 1) (by wr_omega)
  have hget_h0 : ∀ j < 3, (encParts cylPs).getD (h0Off + j) 0 =
      ([I.s, I.K, I.R.cells.length] : List ℕ).getD j 0 := fun j hj => by
    have h := encParts_getD_part cylPs (i := 0) (j := j) (by wr_omega) (by rw [h0_part]; simpa using hj)
    rw [h0_part] at h; exact h
  have hget_g : ∀ j < 2, (encParts cylPs).getD (gOff + j) 0 = I.S.graph.encode.getD j 0 := fun j hj => by
    have h := encParts_getD_part cylPs (i := 1) (j := j) (by wr_omega) (by rw [h1_part]; wr_omega)
    rw [h1_part] at h; exact h
  refine ⟨by have := hB.hE_pos; wr_omega, h1_I, by wr_omega,
    (hget_in_cyl 1 (by wr_omega)).trans h1_c,
    (hget_in_cyl 2 (by wr_omega)).trans h2_c,
    by wr_omega, ?_, ?_, by wr_omega, ?_, ?_⟩
  · rw [show cylOff + h0Off = cylOff + (h0Off + 0) by wr_omega, hget_in_cyl _ (by wr_omega),
      hget_h0 0 (by wr_omega)]; rfl
  · rw [Nat.add_assoc, hget_in_cyl _ (by wr_omega), hget_h0 1 (by wr_omega)]; rfl
  · rw [show cylOff + gOff = cylOff + (gOff + 0) by wr_omega, hget_in_cyl _ (by wr_omega),
      hget_g 0 (by wr_omega)]; simp [Graph.encode, encPairs]
  · rw [Nat.add_assoc, hget_in_cyl _ (by wr_omega), hget_g 1 (by wr_omega)]; simp [Graph.encode, encPairs, Graph.m]

end

end MinorDecomp
