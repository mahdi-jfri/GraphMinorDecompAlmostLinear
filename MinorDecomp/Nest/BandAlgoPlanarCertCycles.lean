/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarCertBand
public import MinorDecomp.Nest.BandAlgoLetterKindLemmas
import all MinorDecomp.Nest.BandAlgoLayersTraceMath
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 4 Certification for Planar Lemma 10.7 (`BandAlgoPlanarCertCycles`)

Certifies Stage 4 (`planarCyclesDet` in `Nest/BandAlgoPlanarDet.lean`):
1. The `3n + 2` spliced cycles `cyc.D1` and `cyc.D2` match `(bc.G.sph 0).D` and `(bc.G.sph 1).D`
   literally.
2. The `3n + 2` traced flag lists `cyc.Γ1` and `cyc.Γ2` on `rb_det.M_ref` decode via `lcFlagsFin`
   to simple `rb_det.M_ref`-cycles of length `≥ 4`, `OnCycle`- and `SameFaceSide`-equivalent (via
   `bc.φ_ref`) to `bc.Γ1` and `bc.Γ2`, whose node-label list equals `D.verts.filter IsNode`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

/-! ## 1. Transporting `IsCycle`, `OnCycle`, `SameFaceSide`, and `traceCycleDet` across `NodeMapIso` -/

private theorem iso_isCycle {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂)
    {C : List (Fin M₁.F)} (hC : M₁.toMap.IsCycle C) :
    M₂.toMap.IsCycle (C.map φ.e) := by
  refine ⟨by simpa using hC.1, fun i j hij => ?_, fun i j hij => ?_, fun i => ?_⟩
  · have hi : i.1 < C.length := by simpa using i.2
    have hj : j.1 < C.length := by simpa using j.2
    have hij' : (⟨i.1, hi⟩ : Fin C.length) ≠ ⟨j.1, hj⟩ :=
      fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
    simpa [φ.sameVertex_iff] using hC.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij'
  · have hi : i.1 < C.length := by simpa using i.2
    have hj : j.1 < C.length := by simpa using j.2
    have hij' : (⟨i.1, hi⟩ : Fin C.length) ≠ ⟨j.1, hj⟩ :=
      fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
    simpa [φ.sameEdge_iff] using hC.2.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij'
  · have hi : i.1 < C.length := by simpa using i.2
    have hstep := hC.2.2.2 ⟨i.1, hi⟩
    have hi_map : (C.map φ.e)[i] = φ.e (C[i.1]'hi) := by
      change (C.map φ.e)[i.1]'i.2 = φ.e (C[i.1]'hi)
      simp only [List.getElem_map]
    simp only [List.length_map, List.getElem_map]
    rw [hi_map, φ.map_t0]
    exact (φ.sameVertex_iff _ _).mpr hstep

private theorem iso_onCycle_iff {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂)
    (C : List (Fin M₁.F)) (z : Fin M₁.F) :
    M₂.toMap.OnCycle (C.map φ.e) (φ.e z) ↔ M₁.toMap.OnCycle C z := by
  constructor
  · rintro ⟨w, hw, hse⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    exact ⟨c, hc, (φ.sameEdge_iff c z).mp hse⟩
  · rintro ⟨c, hc, hse⟩
    exact ⟨φ.e c, List.mem_map_of_mem hc, (φ.sameEdge_iff c z).mpr hse⟩

private theorem iso_sameFaceSide_iff {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂)
    (C : List (Fin M₁.F)) (a b : Fin M₁.F) :
    M₂.toMap.SameFaceSide (C.map φ.e) (φ.e a) (φ.e b) ↔ M₁.toMap.SameFaceSide C a b := by
  have honC := iso_onCycle_iff φ C
  constructor
  · intro h
    suffices ∀ x y : Fin M₂.F, M₂.toMap.SameFaceSide (C.map φ.e) x y →
        M₁.toMap.SameFaceSide C (φ.e.symm x) (φ.e.symm y) by
      simpa using this (φ.e a) (φ.e b) h
    intro x y hxy
    induction hxy with
    | rel u v huv =>
      apply Relation.EqvGen.rel
      rcases huv with hsf | ⟨ht2, hno⟩
      · left
        rcases hsf with rfl | rfl
        · exact Or.inl (φ.e.injective (by rw [Equiv.apply_symm_apply, ← φ.map_t0, Equiv.apply_symm_apply]))
        · exact Or.inr (φ.e.injective (by rw [Equiv.apply_symm_apply, ← φ.map_t1, Equiv.apply_symm_apply]))
      · refine Or.inr ⟨?_, fun hc => hno (by rw [← Equiv.apply_symm_apply φ.e u]; exact (honC _).mpr hc)⟩
        rw [ht2]
        exact φ.e.injective (by rw [Equiv.apply_symm_apply, ← φ.map_t2, Equiv.apply_symm_apply])
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel u v huv =>
      apply Relation.EqvGen.rel
      rcases huv with hsf | ⟨ht2, hno⟩
      · left
        rcases hsf with rfl | rfl
        · exact Or.inl (φ.map_t0 u).symm
        · exact Or.inr (φ.map_t1 u).symm
      · exact Or.inr ⟨by rw [ht2, ← φ.map_t2], fun hc => hno ((honC u).mp hc)⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Core Stage 4 trace certification for a single cycle `D` on `M_ref` transported to `M_det`. -/
private theorem traceCycleDet_refBand {G : Graph} {M M_det : NodeMap}
    (φ : NodeMapIso M M_det) (hM : M.IsValid)
    {cs cs_det : List Cell}
    (refs : ∀ k : Fin cs.length, CellRefinement M cs[k])
    (hcs_len : cs_det.length = cs.length)
    (hcs_edges : ∀ k : Fin cs.length, (cs_det[k.1]'(hcs_len.symm ▸ k.2)).edges = cs[k].edges)
    (hcell_chords : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ a ∈ cs[k₁].ports, ∀ b ∈ cs[k₁].ports, a ≠ b →
      ∀ a' ∈ cs[k₂].ports, ∀ b' ∈ cs[k₂].ports, a' ≠ b' →
        ¬ M.SameEdge ((refs k₁).chord a b) ((refs k₂).chord a' b'))
    (hcell_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_edisj : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ → ∀ e, e ∈ cs[k₁].edges → e ∉ cs[k₂].edges)
    (hcell_np : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ v ∈ cs[k₁].verts, v ∈ cs[k₂].verts → M.IsNode v)
    {chordFn : ℕ → ℕ → ℕ → ℕ}
    (hchordFn : ∀ k : Fin cs.length, ∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports,
      a ≠ b → chordFn k.1 a b = (φ.e ((refs k).chord a b)).1)
    {D : Cycle} (hD : D.IsCycleIn G)
    (hD_cov : ∀ e ∈ D.edges, ∃ k : Fin cs.length, e ∈ cs[k].edges)
    {Γ : List (Fin M.F)} (hΓ_cyc : M.toMap.IsCycle Γ) (hΓ_len : 4 ≤ Γ.length)
    (hΓ_lab : ∀ c ∈ Γ, (∃ v ∈ D.verts, M.lab c = some v) ∧ ∃ v ∈ D.verts, M.lab (M.t0 c) = some v)
    (hΓ_nodes : ∀ v, (∃ c ∈ Γ, M.lab c = some v) ↔ v ∈ D.verts ∧ M.IsNode v)
    (hΓ_match : PieceChordMatch G M cs refs D Γ) :
    let out := traceCycleDet D (lcIsNodeFn M_det G.n) (lcEdgeCellFn cs_det G.m) chordFn
    let Γ_det := lcFlagsFin M_det out
    Γ_det.map Fin.val = out ∧
    M_det.toMap.IsCycle Γ_det ∧
    4 ≤ Γ_det.length ∧
    (∀ z : Fin M.F, M_det.toMap.OnCycle Γ_det (φ.e z) ↔ M.toMap.OnCycle Γ z) ∧
    (∀ a b : Fin M.F, M_det.toMap.SameFaceSide Γ_det (φ.e a) (φ.e b) ↔ M.toMap.SameFaceSide Γ a b) ∧
    (∀ p : ℕ → Bool, (∀ v ∈ D.verts, p v = true ↔ M_det.IsNode v) →
      (Γ_det.map fun z => M_det.labN z.1 - 1) = D.verts.filter p) := by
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
      have he'_cs : e ∈ cs[k''].edges := by
        rw [← hcs_edges k'']; exact he'
      by_contra hne
      have hne' : k'' ≠ k := fun h => by
        have hv : k'.1 = k.1 := congrArg Fin.val h
        exact hne (Fin.ext hv)
      exact hcell_edisj k'' k hne' e he'_cs he
  obtain ⟨nodeIdxs, hnodeIdxs_def⟩ :
      ∃ l : List (Fin D.verts.length),
        l = (List.finRange D.verts.length).filter (fun idx => decide (M.IsNode D.verts[idx])) :=
    ⟨_, rfl⟩
  have hidxs_eq : traceCycleNodeIdxs D isNode = nodeIdxs.map Fin.val := by
    rw [hnodeIdxs_def]
    unfold traceCycleNodeIdxs
    have hrg : List.range D.verts.length = (List.finRange D.verts.length).map Fin.val := by
      apply List.ext_getElem (by simp); intro j h1 h2; simp
    rw [hrg, List.filter_map]
    congr 1
    apply List.filter_congr
    intro idx _
    simp only [Function.comp_apply]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.getD_eq_getElem _ _ idx.2]
    exact hisNode _ (hD.2.2.2.2.1 _ (List.getElem_mem idx.2))
  have hmap_nodeIdxs : nodeIdxs.map (fun idx : Fin D.verts.length => D.verts[idx]) =
      D.verts.filter (fun v => decide (M.IsNode v)) := by
    rw [hnodeIdxs_def]
    have hv : D.verts = (List.finRange D.verts.length).map (fun idx => D.verts[idx]) := by
      apply List.ext_getElem (by simp); intro j h1 h2; simp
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
      rw [hnodeIdxs_def]
      apply List.Pairwise.filter
      rw [List.pairwise_iff_getElem]; intro a b ha hb hab; simp [hab]
    intro s t hst; exact (List.pairwise_iff_getElem.mp hsort) s.1 t.1 s.2 t.2 hst
  have hidx_isNode : ∀ t : Fin nodeIdxs.length, M.IsNode D.verts[nodeIdxs[t]] := fun t => by
    have hmem : nodeIdxs[t] ∈ (List.finRange D.verts.length).filter (fun idx => decide (M.IsNode D.verts[idx])) := by
      rw [← hnodeIdxs_def]; exact List.getElem_mem t.2
    simpa using (List.mem_filter.mp hmem).2
  have hidx_comp : ∀ q : Fin D.verts.length, M.IsNode D.verts[q] → q ∈ nodeIdxs := fun q hq => by
    rw [hnodeIdxs_def]
    exact List.mem_filter.mpr ⟨List.mem_finRange q, decide_eq_true hq⟩
  let chordRb (k a b : ℕ) : ℕ :=
    if hk : k < cs.length then ((refs ⟨k, hk⟩).chord a b).1 else 0
  have hchordRb : ∀ (k : Fin cs.length), ∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports,
      a ≠ b → chordRb k.1 a b = ((refs k).chord a b).1 := fun k a _ b _ _ => by
    simp [chordRb, k.2]
  obtain ⟨Γ_rb, hΓlen, hΓval, hΓcyc_rb, honC_rb, hsfs_rb⟩ :=
    traceCycleDet_core hM refs hcell_chords hcell_edges hcell_edisj hcell_np hcell_sh
      hD hD_cov (by wr_omega) hΓ_match nodeIdxs hBlen hidx_mono hidx_isNode hidx_comp
      edgeCell chordRb hedgeCell hchordRb
  -- Identify each flag of `Γ_rb` as a chord `(refs k).chord a b`, giving both its `φ.e`-image
  -- matching `out` and its node label `some D.verts[nodeIdxs[t]]`.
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
  have hstep_info : ∀ t : Fin nodeIdxs.length,
      (φ.e (Γ_rb[t.1]'(hΓlen.symm ▸ t.2))).1 =
        chordFn (edgeCell (D.edges.getD (nodeIdxs[t]).1 0))
          (D.verts.getD (nodeIdxs[t]).1 0) (D.verts.getD (nodeIdxs[nxt t]).1 0) ∧
      M.lab (Γ_rb[t.1]'(hΓlen.symm ▸ t.2)) = some D.verts[nodeIdxs[t]] := by
    intro t
    let ia : Fin D.verts.length := nodeIdxs[t]
    let ib : Fin D.verts.length := nodeIdxs[nxt t]
    let va : ℕ := D.verts[ia.1]'ia.2
    let vb : ℕ := D.verts[ib.1]'ib.2
    have he_idx : ia.1 < D.edges.length := hD.2.1.symm ▸ ia.2
    obtain ⟨k, hk⟩ := hD_cov (D.edges[ia.1]'he_idx) (List.getElem_mem he_idx)
    obtain ⟨hva, hvb⟩ := cycle_arc_stays_in_cell hcell_edges hcell_sh hD hD_cov
      (hne_nxt t) (hmid_not t) hk
    have ha : va ∈ cs[k].ports := hcell_np cs[k] (List.getElem_mem k.2) _ hva (hidx_isNode t)
    have hb : vb ∈ cs[k].ports := hcell_np cs[k] (List.getElem_mem k.2) _ hvb (hidx_isNode (nxt t))
    have hab : va ≠ vb := fun heq =>
      hne_nxt t (Fin.ext ((List.Nodup.getElem_inj_iff hD.2.2.1).mp heq))
    have ge : edgeCell (D.edges.getD ia.1 0) = k.1 := by
      rw [List.getD_eq_getElem _ _ he_idx]; exact hedgeCell k _ hk
    have hv1 : D.verts.getD ia.1 0 = va := List.getD_eq_getElem _ _ ia.2
    have hv2 : D.verts.getD ib.1 0 = vb := List.getD_eq_getElem _ _ ib.2
    have hΓt : Γ_rb[t.1]'(hΓlen.symm ▸ t.2) = (refs k).chord va vb := by
      apply Fin.ext
      have hval := hΓval t
      dsimp only at hval
      rw [ge, hv1, hv2, hchordRb k _ ha _ hb hab] at hval
      exact hval
    rw [hΓt, ge, hv1, hv2]
    exact ⟨(hchordFn k _ ha _ hb hab).symm, ((refs k).chord_lab _ ha _ hb hab).1⟩
  -- Compare `Γ_rb.map φ.e` with `out`.
  have hmap_out : (Γ_rb.map φ.e).map Fin.val = traceCycleDet D isNode edgeCell chordFn := by
    apply List.ext_getElem
    · simp [traceCycleDet, hΓlen, hidxs_eq]
    · intro t h1 h2
      have htK : t < nodeIdxs.length := by simpa [hΓlen] using h1
      simp only [List.getElem_map, traceCycleDet, List.getElem_range]
      have gi : (traceCycleNodeIdxs D isNode).getD t 0 = (nodeIdxs[t]'htK).1 := by
        rw [hidxs_eq, List.getD_eq_getElem _ _ (by simp [htK]), List.getElem_map]
      have gj : (traceCycleNodeIdxs D isNode).getD ((t + 1) % (traceCycleNodeIdxs D isNode).length) 0 =
          (nodeIdxs[(t + 1) % nodeIdxs.length]'(Nat.mod_lt _ hKpos)).1 := by
        rw [hidxs_eq, List.length_map, List.getD_eq_getElem _ _ (by simp [Nat.mod_lt _ hKpos]),
          List.getElem_map]
      rw [gi, gj]
      exact (hstep_info ⟨t, htK⟩).1
  have hlc_eq : lcFlagsFin M_det (traceCycleDet D isNode edgeCell chordFn) = Γ_rb.map φ.e := by
    rw [← hmap_out, lcFlagsFin_map_val]
  dsimp only
  rw [hlc_eq]
  refine ⟨hmap_out, iso_isCycle φ hΓcyc_rb, by simp [hΓlen]; wr_omega,
    fun z => (iso_onCycle_iff φ Γ_rb z).trans (honC_rb z),
    fun a b => (iso_sameFaceSide_iff φ Γ_rb a b).trans (hsfs_rb a b), ?_⟩
  intro p hp
  have hpred_eq : D.verts.filter p = D.verts.filter (fun v => decide (M.IsNode v)) := by
    apply List.filter_congr
    intro v hv
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (hp v hv).trans (φ.isNode_iff v)
  rw [hpred_eq, ← hmap_nodeIdxs]
  apply List.ext_getElem
  · simp [hΓlen]
  · intro t h1 h2
    have htK : t < nodeIdxs.length := by simpa [hΓlen] using h1
    simp only [List.getElem_map]
    have hlab_det : M_det.lab (φ.e (Γ_rb[t]'(hΓlen.symm ▸ htK))) = some D.verts[nodeIdxs[t]'htK] := by
      rw [φ.map_lab]; exact (hstep_info ⟨t, htK⟩).2
    have hsucc := (labN_eq_succ_iff M_det (z := φ.e (Γ_rb[t]'(hΓlen.symm ▸ htK)))).mpr hlab_det
    wr_omega

/-! ## 2. Stage 4 Certificate Structure and Certification Theorem -/

private lemma planarCyclesDet_fields (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (rc2 : PlanarRectDet) (rb : PlanarRefBandDet) :
    let cyc := planarCyclesDet I cr rc2 rb
    let G := I.S.graph
    let radX (k : ℕ) : Path := lpRay I (lpBlk I (rc2.selAll.getD k 0))
    let radY (k : ℕ) : Path := lpRay I (lpBlk I (2 * I.r - 1 - rc2.selAll.getD k 0))
    let bx (k : ℕ) : ℕ := cr.bX0.getD (rc2.selAll.getD k 0) 0
    let by_ (k : ℕ) : ℕ := cr.bY0.getD (rc2.selAll.getD k 0) 0
    let isNodeRef := lcIsNodeFn rb.M_ref G.n
    let edgeCellRef := lcEdgeCellFn rb.surfCells G.m
    cyc.D1 = ((List.range (3 * I.n + 2)).map fun i =>
      let kR := 8 * I.n - 3 - i; let kL := 2 + i
      let Ci := lpRing I (cr.g + 1 + i)
      let ciMask := markListMask G.n Ci.verts
      let axR := lastIdxInMask ciMask (radX kR).verts
      let ayR := lastIdxInMask ciMask (radY kR).verts
      let axL := lastIdxInMask ciMask (radX kL).verts
      let ayL := lastIdxInMask ciMask (radY kL).verts
      let uXR := (radX kR).verts.getD axR 0; let uYR := (radY kR).verts.getD ayR 0
      let uXL := (radX kL).verts.getD axL 0; let uYL := (radY kL).verts.getD ayL 0
      spliceCycleDet [lcCycleArcAvoiding Ci uXR uYR [uXL, uYL],
        (lcMidPath (radX kR) axR (bx kR) (rc2.rails_S.getD kR ⟨[], []⟩) (radY kR) ayR (by_ kR)).reverse]) ∧
    cyc.D2 = ((List.range (3 * I.n + 2)).map fun i =>
      let kR := 8 * I.n - 3 - i; let kL := 2 + i
      let Ci := lpRing I (cr.g + 1 + i)
      let ciMask := markListMask G.n Ci.verts
      let axR := lastIdxInMask ciMask (radX kR).verts
      let ayR := lastIdxInMask ciMask (radY kR).verts
      let axL := lastIdxInMask ciMask (radX kL).verts
      let ayL := lastIdxInMask ciMask (radY kL).verts
      let uXR := (radX kR).verts.getD axR 0; let uYR := (radY kR).verts.getD ayR 0
      let uXL := (radX kL).verts.getD axL 0; let uYL := (radY kL).verts.getD ayL 0
      spliceCycleDet [lcCycleArcAvoiding Ci uYL uXL [uXR, uYR],
        lcMidPath (radX kL) axL (bx kL) (rc2.rails_S.getD kL ⟨[], []⟩) (radY kL) ayL (by_ kL)]) ∧
    cyc.Γ1 = (cyc.D1.map fun D => traceCycleDet D isNodeRef edgeCellRef rb.surfChord) ∧
    cyc.Γ2 = (cyc.D2.map fun D => traceCycleDet D isNodeRef edgeCellRef rb.surfChord) :=
  ⟨rfl, rfl, rfl, rfl⟩

public section

/-- Stage 4 certificate on opaque `(rc2, rb_det, bc, cyc)`. -/
structure PlanarCyclesCertAt (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (cc : PlanarCropCert I) (rc2 : PlanarRectDet) (rb_det : PlanarRefBandDet)
    (bc : PlanarBandCertAt I st cc rc2 rb_det) (cyc : PlanarCyclesDet) : Prop where
  hD1_len : cyc.D1.length = 3 * I.n + 2
  hD2_len : cyc.D2.length = 3 * I.n + 2
  hD1_get : ∀ i : Fin (3 * I.n + 2), cyc.D1.getD i.1 ⟨[], []⟩ = (bc.G.sph ⟨0, by decide⟩).D i
  hD2_get : ∀ i : Fin (3 * I.n + 2), cyc.D2.getD i.1 ⟨[], []⟩ = (bc.G.sph ⟨1, by decide⟩).D i
  hΓ1_len : cyc.Γ1.length = 3 * I.n + 2
  hΓ2_len : cyc.Γ2.length = 3 * I.n + 2
  hΓ1_spec : ∀ i : Fin (3 * I.n + 2),
    let Γ := lcFlagsFin rb_det.M_ref (cyc.Γ1.getD i.1 [])
    Γ.map Fin.val = cyc.Γ1.getD i.1 [] ∧
    rb_det.M_ref.IsCycle Γ ∧
    4 ≤ Γ.length ∧
    (∀ z : Fin bc.rb.M_ref.F, rb_det.M_ref.OnCycle Γ (bc.φ_ref.e z) ↔ bc.rb.M_ref.OnCycle (bc.Γ1 i) z) ∧
    (∀ a b : Fin bc.rb.M_ref.F,
      rb_det.M_ref.SameFaceSide Γ (bc.φ_ref.e a) (bc.φ_ref.e b) ↔ bc.rb.M_ref.SameFaceSide (bc.Γ1 i) a b) ∧
    (∀ p : ℕ → Bool, (∀ v ∈ ((bc.G.sph ⟨0, by decide⟩).D i).verts, p v = true ↔ rb_det.M_ref.IsNode v) →
      (Γ.map fun z => rb_det.M_ref.labN z.1 - 1) = ((bc.G.sph ⟨0, by decide⟩).D i).verts.filter p)
  hΓ2_spec : ∀ i : Fin (3 * I.n + 2),
    let Γ := lcFlagsFin rb_det.M_ref (cyc.Γ2.getD i.1 [])
    Γ.map Fin.val = cyc.Γ2.getD i.1 [] ∧
    rb_det.M_ref.IsCycle Γ ∧
    4 ≤ Γ.length ∧
    (∀ z : Fin bc.rb.M_ref.F, rb_det.M_ref.OnCycle Γ (bc.φ_ref.e z) ↔ bc.rb.M_ref.OnCycle (bc.Γ2 i) z) ∧
    (∀ a b : Fin bc.rb.M_ref.F,
      rb_det.M_ref.SameFaceSide Γ (bc.φ_ref.e a) (bc.φ_ref.e b) ↔ bc.rb.M_ref.SameFaceSide (bc.Γ2 i) a b) ∧
    (∀ p : ℕ → Bool, (∀ v ∈ ((bc.G.sph ⟨1, by decide⟩).D i).verts, p v = true ↔ rb_det.M_ref.IsNode v) →
      (Γ.map fun z => rb_det.M_ref.labN z.1 - 1) = ((bc.G.sph ⟨1, by decide⟩).D i).verts.filter p)

/-- Stage 4 certificate specialized to `planarCropDet`, `planarRectDet`, `planarRefBandDet`,
and `planarCyclesDet`. -/
abbrev PlanarCyclesCert (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (cc : PlanarCropCert I) (bc : PlanarBandCert I st cc) :=
  PlanarCyclesCertAt I st cc (planarRectDet I (planarCropDet I) st)
    (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
    bc (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)))

private lemma getD_map_eq {α β : Type*} (f : α → β) (l : List α) (d1 : α) (d2 : β)
    {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i d2 = f (l.getD i d1) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

private lemma getD_map_range_eq {β : Type*} (f : ℕ → β) (n : ℕ) (d : β)
    {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private theorem planarCyclesDet_cert_aux (I : Lemma107PlanarInput) (cc : PlanarCropCert I)
    (cr : PlanarCropDet) (rc2 : PlanarRectDet) (rb_det : PlanarRefBandDet)
    (hg_eq : cr.g = I.c + Wall.lemma106L I.p + 1)
    (hbX0 : ∀ j : Fin I.r, cr.bX0.getD j.1 0 = cc.bRay (I.blk ⟨j.1, by simp [BandKind.blocks]; wr_omega⟩))
    (hbY0 : ∀ j : Fin I.r, cr.bY0.getD j.1 0 = cc.bRay (I.blk ⟨2 * I.r - 1 - j.1, by simp [BandKind.blocks]; wr_omega⟩))
    {st : PlanarStripOut} (bc : PlanarBandCertAt I st cc rc2 rb_det) :
    PlanarCyclesCertAt I st cc rc2 rb_det bc (planarCyclesDet I cr rc2 rb_det) := by
  let cyc := planarCyclesDet I cr rc2 rb_det
  obtain ⟨hD1_f, hD2_f, hΓ1_f, hΓ2_f⟩ := planarCyclesDet_fields I cr rc2 rb_det
  have hD1_len : cyc.D1.length = 3 * I.n + 2 := by rw [hD1_f, List.length_map, List.length_range]
  have hD2_len : cyc.D2.length = 3 * I.n + 2 := by rw [hD2_f, List.length_map, List.length_range]
  have hΓ1_len : cyc.Γ1.length = 3 * I.n + 2 := by rw [hΓ1_f, List.length_map, hD1_len]
  have hΓ2_len : cyc.Γ2.length = 3 * I.n + 2 := by rw [hΓ2_f, List.length_map, hD2_len]
  have hlpBlk : ∀ (m : ℕ) (hm : m < BandKind.planar.blocks * I.r), lpBlk I m = (I.blk ⟨m, hm⟩).1 := fun m hm => by
    unfold lpBlk; rw [dite_eq_left hm]
  have hlpRay : ∀ (a : Fin I.K), lpRay I a.1 = I.P a := fun a => by
    unfold lpRay; rw [dite_eq_left a.2]
  have hlpRing : ∀ (m : ℕ) (hm : m < I.s), lpRing I m = I.C ⟨m, hm⟩ := fun m hm => by
    unfold lpRing; rw [dite_eq_left hm]
  have hradX_eq : ∀ k : Fin (8 * I.n),
      lpRay I (lpBlk I (rc2.selAll.getD k.1 0)) =
        I.P (I.blk ⟨(bc.sel k).1, by simp [BandKind.blocks]; have := (bc.sel k).2; wr_omega⟩) := fun k => by
    rw [bc.hselAll k, hlpBlk, hlpRay]
  have hradY_eq : ∀ k : Fin (8 * I.n),
      lpRay I (lpBlk I (2 * I.r - 1 - rc2.selAll.getD k.1 0)) =
        I.P (I.blk ⟨2 * I.r - 1 - (bc.sel k).1, by simp [BandKind.blocks]; have := (bc.sel k).2; wr_omega⟩) := fun k => by
    rw [bc.hselAll k, hlpBlk, hlpRay]
  have hbx_eq : ∀ k : Fin (8 * I.n),
      cr.bX0.getD (rc2.selAll.getD k.1 0) 0 =
        cc.bRay (I.blk ⟨(bc.sel k).1, by simp [BandKind.blocks]; have := (bc.sel k).2; wr_omega⟩) := fun k => by
    rw [bc.hselAll k]; exact hbX0 (bc.sel k)
  have hby_eq : ∀ k : Fin (8 * I.n),
      cr.bY0.getD (rc2.selAll.getD k.1 0) 0 =
        cc.bRay (I.blk ⟨2 * I.r - 1 - (bc.sel k).1, by simp [BandKind.blocks]; have := (bc.sel k).2; wr_omega⟩) := fun k => by
    rw [bc.hselAll k]; exact hbY0 (bc.sel k)
  have hD1_get : ∀ i : Fin (3 * I.n + 2), cyc.D1.getD i.1 ⟨[], []⟩ = (bc.G.sph ⟨0, by decide⟩).D i := by
    intro i
    have hkR : 8 * I.n - 3 - i.1 < 8 * I.n := by have := cc.hn; have := i.2; wr_omega
    have hkL : 2 + i.1 < 8 * I.n := by have := cc.hn; have := i.2; wr_omega
    have hCi : lpRing I (cr.g + 1 + i.1) =
        I.C ⟨(I.c + Wall.lemma106L I.p + 1) + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room cc.hn cc.hc_room)⟩ := by
      rw [hg_eq, hlpRing]
    rw [hD1_f, getD_map_range_eq _ _ _ i.2]
    dsimp only
    rw [hCi, hradX_eq ⟨8 * I.n - 3 - i.1, hkR⟩, hradY_eq ⟨8 * I.n - 3 - i.1, hkR⟩,
      hradX_eq ⟨2 + i.1, hkL⟩, hradY_eq ⟨2 + i.1, hkL⟩,
      hbx_eq ⟨8 * I.n - 3 - i.1, hkR⟩, hby_eq ⟨8 * I.n - 3 - i.1, hkR⟩,
      ← bc.hrails_S ⟨8 * I.n - 3 - i.1, hkR⟩]
    exact (bc.hD_det i).1.symm
  have hD2_get : ∀ i : Fin (3 * I.n + 2), cyc.D2.getD i.1 ⟨[], []⟩ = (bc.G.sph ⟨1, by decide⟩).D i := by
    intro i
    have hkR : 8 * I.n - 3 - i.1 < 8 * I.n := by have := cc.hn; have := i.2; wr_omega
    have hkL : 2 + i.1 < 8 * I.n := by have := cc.hn; have := i.2; wr_omega
    have hCi : lpRing I (cr.g + 1 + i.1) =
        I.C ⟨(I.c + Wall.lemma106L I.p + 1) + 1 + i.1, planarMergeRingLt i.2 (bandStep_g_room cc.hn cc.hc_room)⟩ := by
      rw [hg_eq, hlpRing]
    rw [hD2_f, getD_map_range_eq _ _ _ i.2]
    dsimp only
    rw [hCi, hradX_eq ⟨8 * I.n - 3 - i.1, hkR⟩, hradY_eq ⟨8 * I.n - 3 - i.1, hkR⟩,
      hradX_eq ⟨2 + i.1, hkL⟩, hradY_eq ⟨2 + i.1, hkL⟩,
      hbx_eq ⟨2 + i.1, hkL⟩, hby_eq ⟨2 + i.1, hkL⟩,
      ← bc.hrails_S ⟨2 + i.1, hkL⟩]
    exact (bc.hD_det i).2.symm
  have hcs_edges : ∀ k : Fin bc.rb.surfCells.length,
      (rb_det.surfCells[k.1]'(bc.hsurfCells_len.symm ▸ k.2)).edges = bc.rb.surfCells[k].edges := fun k => by
    rw [bc.hsurfCells_get k]
  have hcell_edges : ∀ c ∈ bc.rb.surfCells, ∀ e ∈ c.edges,
      ∃ h : e < I.S.graph.m, (I.S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (I.S.graph.edge ⟨e, h⟩).2 ∈ c.verts :=
    fun c hc e he => let ⟨h, _, h1, h2⟩ := bc.rb.hcells_edges c hc e he; ⟨h, h1, h2⟩
  have hcell_edisj : ∀ k₁ k₂ : Fin bc.rb.surfCells.length, k₁ ≠ k₂ →
      ∀ e, e ∈ bc.rb.surfCells[k₁].edges → e ∉ bc.rb.surfCells[k₂].edges := fun k₁ k₂ hne e he1 he2 => by
    obtain ⟨_, hor, _, _⟩ := bc.rb.hcells_edges _ (List.getElem_mem k₁.2) e he1
    obtain ⟨i₀, _, huniq⟩ := bc.rb.hcells_cov e hor
    exact hne ((huniq k₁ he1).trans (huniq k₂ he2).symm)
  have hΓ1_spec : ∀ i : Fin (3 * I.n + 2),
      let Γ := lcFlagsFin rb_det.M_ref (cyc.Γ1.getD i.1 [])
      Γ.map Fin.val = cyc.Γ1.getD i.1 [] ∧
      rb_det.M_ref.IsCycle Γ ∧
      4 ≤ Γ.length ∧
      (∀ z : Fin bc.rb.M_ref.F, rb_det.M_ref.OnCycle Γ (bc.φ_ref.e z) ↔ bc.rb.M_ref.OnCycle (bc.Γ1 i) z) ∧
      (∀ a b : Fin bc.rb.M_ref.F,
        rb_det.M_ref.SameFaceSide Γ (bc.φ_ref.e a) (bc.φ_ref.e b) ↔ bc.rb.M_ref.SameFaceSide (bc.Γ1 i) a b) ∧
      (∀ p : ℕ → Bool, (∀ v ∈ ((bc.G.sph ⟨0, by decide⟩).D i).verts, p v = true ↔ rb_det.M_ref.IsNode v) →
        (Γ.map fun z => rb_det.M_ref.labN z.1 - 1) = ((bc.G.sph ⟨0, by decide⟩).D i).verts.filter p) := by
    intro i
    have hiD : i.1 < cyc.D1.length := hD1_len.symm ▸ i.2
    have hΓ_get : cyc.Γ1.getD i.1 [] = traceCycleDet ((bc.G.sph ⟨0, by decide⟩).D i)
        (lcIsNodeFn rb_det.M_ref I.S.graph.n) (lcEdgeCellFn rb_det.surfCells I.S.graph.m) rb_det.surfChord := by
      rw [hΓ1_f, getD_map_eq _ _ ⟨[], []⟩ _ hiD, hD1_get i]
    have hD_cov : ∀ e ∈ ((bc.G.sph ⟨0, by decide⟩).D i).edges,
        ∃ k : Fin bc.rb.surfCells.length, e ∈ bc.rb.surfCells[k].edges := fun e he => by
      obtain ⟨j, hj⟩ := (bc.G.sph ⟨0, by decide⟩).D_cov i e he
      obtain ⟨_, _, hc_eq, _, _, _⟩ := bc.peel0.hcells_get j
      rw [hc_eq] at hj
      exact ⟨_, hj⟩
    have hlen4 : 4 ≤ (bc.Γ1 i).length := by
      have h := congrArg List.length (bc.peel0.hΓ_eq i)
      simp only [List.length_map, List.length_pmap] at h
      rw [← h]; exact (bc.G.sph ⟨0, by decide⟩).Γ_len i
    have hga := bc.hΓ_all i
    dsimp only
    rw [hΓ_get]
    exact traceCycleDet_refBand bc.φ_ref bc.rb.hvalid bc.rb.surfRefs bc.hsurfCells_len hcs_edges
      bc.rb.hchords_disj hcell_edges hcell_edisj bc.rb.hcells_node_port bc.rb.hcells_shared
      bc.hsurfChord ((bc.G.sph ⟨0, by decide⟩).D_cyc i) hD_cov
      hga.2.2.1 hlen4 hga.2.2.2.2.2.2.1 hga.2.2.2.2.1 hga.1
  have hΓ2_spec : ∀ i : Fin (3 * I.n + 2),
      let Γ := lcFlagsFin rb_det.M_ref (cyc.Γ2.getD i.1 [])
      Γ.map Fin.val = cyc.Γ2.getD i.1 [] ∧
      rb_det.M_ref.IsCycle Γ ∧
      4 ≤ Γ.length ∧
      (∀ z : Fin bc.rb.M_ref.F, rb_det.M_ref.OnCycle Γ (bc.φ_ref.e z) ↔ bc.rb.M_ref.OnCycle (bc.Γ2 i) z) ∧
      (∀ a b : Fin bc.rb.M_ref.F,
        rb_det.M_ref.SameFaceSide Γ (bc.φ_ref.e a) (bc.φ_ref.e b) ↔ bc.rb.M_ref.SameFaceSide (bc.Γ2 i) a b) ∧
      (∀ p : ℕ → Bool, (∀ v ∈ ((bc.G.sph ⟨1, by decide⟩).D i).verts, p v = true ↔ rb_det.M_ref.IsNode v) →
        (Γ.map fun z => rb_det.M_ref.labN z.1 - 1) = ((bc.G.sph ⟨1, by decide⟩).D i).verts.filter p) := by
    intro i
    have hiD : i.1 < cyc.D2.length := hD2_len.symm ▸ i.2
    have hΓ_get : cyc.Γ2.getD i.1 [] = traceCycleDet ((bc.G.sph ⟨1, by decide⟩).D i)
        (lcIsNodeFn rb_det.M_ref I.S.graph.n) (lcEdgeCellFn rb_det.surfCells I.S.graph.m) rb_det.surfChord := by
      rw [hΓ2_f, getD_map_eq _ _ ⟨[], []⟩ _ hiD, hD2_get i]
    have hD_cov : ∀ e ∈ ((bc.G.sph ⟨1, by decide⟩).D i).edges,
        ∃ k : Fin bc.rb.surfCells.length, e ∈ bc.rb.surfCells[k].edges := fun e he => by
      obtain ⟨j, hj⟩ := (bc.G.sph ⟨1, by decide⟩).D_cov i e he
      obtain ⟨_, _, hc_eq, _, _, _⟩ := bc.peel1.hcells_get j
      rw [hc_eq] at hj
      exact ⟨_, hj⟩
    have hlen4 : 4 ≤ (bc.Γ2 i).length := by
      have h := congrArg List.length (bc.peel1.hΓ_eq i)
      simp only [List.length_map, List.length_pmap] at h
      rw [← h]; exact (bc.G.sph ⟨1, by decide⟩).Γ_len i
    have hga := bc.hΓ_all i
    dsimp only
    rw [hΓ_get]
    exact traceCycleDet_refBand bc.φ_ref bc.rb.hvalid bc.rb.surfRefs bc.hsurfCells_len hcs_edges
      bc.rb.hchords_disj hcell_edges hcell_edisj bc.rb.hcells_node_port bc.rb.hcells_shared
      bc.hsurfChord ((bc.G.sph ⟨1, by decide⟩).D_cyc i) hD_cov
      hga.2.2.2.1 hlen4 hga.2.2.2.2.2.2.2 hga.2.2.2.2.2.1 hga.2.1
  exact {
    hD1_len := hD1_len, hD2_len := hD2_len, hD1_get := hD1_get, hD2_get := hD2_get
    hΓ1_len := hΓ1_len, hΓ2_len := hΓ2_len, hΓ1_spec := hΓ1_spec, hΓ2_spec := hΓ2_spec }

/-- **Stage 4 certification theorem:** given a Stage 3 certificate `bc`, certifies all `3n + 2`
spliced level cycles and traced flag lists of `planarCyclesDet`. -/
theorem planarCyclesDet_cert (I : Lemma107PlanarInput) (cc : PlanarCropCert I)
    {st : PlanarStripOut} (bc : PlanarBandCert I st cc) :
    PlanarCyclesCert I st cc bc :=
  planarCyclesDet_cert_aux I cc (planarCropDet I) (planarRectDet I (planarCropDet I) st)
    (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
    cc.hg_eq cc.hbX0_getD cc.hbY0_getD bc

end

end MinorDecomp
