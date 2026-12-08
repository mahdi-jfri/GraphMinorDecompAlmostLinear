/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarCertStrip
public import MinorDecomp.Nest.BandAlgoPlanarRunRectEq
public import MinorDecomp.Nest.BandAlgoStripRectRunSpec
import all MinorDecomp.Nest.BandAlgoPlanarCertStrip
import MinorDecomp.Nest.BandAlgoLetterCrossRunRectFacts
import MinorDecomp.Nest.BandAlgoLetterHandleCertLevels
import all MinorDecomp.Nest.BandAlgoLetterHandleStrip
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Strip Facts for Stage (b) (`BandAlgoPlanarRunRectFacts`)

Derives all pure mathematical hypotheses required by `bandStripRect` (`BandStripFacts`),
`lpRunRectEq_of_rendition`, and `lpRunRect_masks_len` directly from the Stage 1 restriction
certificate `cc : PlanarCropCert I` and the Stage 2a strip postcondition
`hst : PlanarStripPost … st` (`Nest/BandAlgoPlanarDet.lean`).

Main results:
- `lpRunRectInput I st`: packages the planar Stage (a) restriction tables and Stage 2a strip output
  (with drawing-order boundary `YQd := st.YQ`) as a `BandStripRectInput`.
- `LpRunRectStripFacts I st`: bundles the fifteen `BandStripFacts` fields for `lpRunRectInput I st`
  together with `S_st.IsValid` and `4 ≤ S_st.sites.length`.
- `lpRunRectStripFacts_of_post`: proves `LpRunRectStripFacts I st` from `PlanarCropCert I` and
  `PlanarStripPost`, discharging `hQ_miss` from the `Q_orig` `Z`-avoidance and `IsPathIn` conjunct
  of `StripCutsSinglePost`.
- `LpRunRectStripFacts.toBandStripFacts`, `lpRunRectEq_of_facts`, and
  `lpRunRect_masks_len_of_facts`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Package the planar Stage (a) restriction tables and Stage 2a strip output as a
`BandStripRectInput`, passing `st.YQ` directly as the drawing-order boundary `YQd`. -/
noncomputable def lpRunRectInput (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    BandStripRectInput where
  n := I.n
  G := I.S.graph
  Sg := (planarCropDet I).S_g
  keptV := (planarCropDet I).keptV
  keptE := (planarCropDet I).keptE
  P_crop := (planarCropDet I).P_crop
  M_Z := st.M_Z
  sp := lpRunRectStripPart st
  YQd := st.YQ

/-- Bundled pure hypotheses on the planar Stage (b) strip input, matching every field of
`BandStripFacts` together with validity and `≥ 4` society vertices on the strip society `S_st`. -/
structure LpRunRectStripFacts (I : Lemma107PlanarInput) (st : PlanarStripOut) : Prop where
  hn : 1 ≤ I.n
  hS : (planarCropDet I).S_g.IsValid
  strip :
    let cr := planarCropDet I
    let Z : Finset ℕ := (Finset.range cr.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
    ∃ sd : DrawnIsolatedStrip cr.S_g Z (8 * I.n) (by wr_omega),
      (∀ k : Fin (8 * I.n), sd.rails k = stripRail cr.S_g.graph Z
        (canonicalLiftTx cr.S_g.graph Z st.Q_orig) st.XQ k.1) ∧
      sd.X' = st.XQ ∧
      sd.Y' = st.YQ ∧
      (∀ v, v ∈ sd.V_st ↔ v < cr.S_g.graph.n ∧ st.M_V.getD v 0 ≠ 0) ∧
      (∀ e, e ∈ sd.E_st ↔ e < cr.S_g.graph.m ∧ st.M_E.getD e 0 ≠ 0) ∧
      (∀ k : Fin (8 * I.n),
        (sd.rails k).IsPathIn cr.S_g.graph {v | v < cr.S_g.graph.n} {e | e < cr.S_g.graph.m}) ∧
      (∀ k : Fin (8 * I.n), ∀ v ∈ (sd.rails k).inner, v ∉ cr.S_g.sites) ∧
      (∀ a b : Fin (8 * I.n), a ≠ b →
        Disjoint {v | v ∈ (sd.rails a).verts} {v | v ∈ (sd.rails b).verts})
  hR : st.R_st.IsRendition
    (stripRenumberedSociety (planarCropDet I).S_g.graph st.M_V st.M_E st.XQ st.YQ)
  hR_ord : st.R_st.IsOrdinary
  hQ_len : st.Q_orig.paths.length = 8 * I.n
  hQ : ∀ P ∈ st.Q_orig.paths,
    P.edges.length + 1 = P.verts.length ∧ 1 < P.verts.length ∧
    (∀ v ∈ P.verts, v < (planarCropDet I).S_g.graph.n) ∧
    (∀ e ∈ P.edges, e < (planarCropDet I).S_g.graph.m)
  hQ_miss :
    let cr := planarCropDet I
    let Z : Finset ℕ := (Finset.range cr.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
    ∀ P ∈ st.Q_orig.paths, ∀ e ∈ P.edges, edgeMissesZ cr.S_g.graph Z e = true
  hP_crop : ∀ P ∈ (planarCropDet I).P_crop.paths,
    0 < P.verts.length ∧ P.first < (planarCropDet I).S_g.graph.n
  hMZ_len : st.M_Z.length = (planarCropDet I).S_g.graph.n
  hMV_len : st.M_V.length = (planarCropDet I).S_g.graph.n
  hME_len : st.M_E.length = (planarCropDet I).S_g.graph.m
  hkeptV_len : (planarCropDet I).S_g.graph.n ≤ (planarCropDet I).keptV.length
  hkeptE_len : (planarCropDet I).S_g.graph.m ≤ (planarCropDet I).keptE.length
  hkeptV_lt : ∀ u < (planarCropDet I).S_g.graph.n,
    (planarCropDet I).keptV.getD u 0 < I.S.graph.n
  hkeptE_lt : ∀ i < (planarCropDet I).S_g.graph.m,
    (planarCropDet I).keptE.getD i 0 < I.S.graph.m
  hS_st_valid :
    (stripRenumberedSociety (planarCropDet I).S_g.graph st.M_V st.M_E st.XQ st.YQ).IsValid
  hΩ_len4 :
    4 ≤ (stripRenumberedSociety (planarCropDet I).S_g.graph st.M_V st.M_E st.XQ st.YQ).sites.length

end

/-! ## Private Helpers -/

private theorem lpRunCrop_keptV_len (I : Lemma107PlanarInput) :
    (planarCropDet I).S_g.graph.n = (planarCropDet I).keptV.length := rfl

private theorem lpRunCrop_keptE_len (I : Lemma107PlanarInput) :
    (planarCropDet I).S_g.graph.m = (planarCropDet I).keptE.length := by
  dsimp only [planarCropDet, compactSocietyDet, compactGraphDet, Graph.m]
  exact List.length_map _

private theorem lpDrawnStrip_pack {S₁ S₂ : Society} {Z₁ Z₂ : Finset ℕ} {n : ℕ} (_hn1 : 1 ≤ n)
    {hn2 : 2 ≤ 8 * n} (hS : S₁ = S₂) (hZ : Z₁ = Z₂)
    (sd : DrawnIsolatedStrip S₁ Z₁ (8 * n) hn2)
    (Q_orig : Transaction) (XQ YQ M_V M_E : List ℕ)
    (hrails : ∀ k : Fin (8 * n), sd.rails k = stripRail S₁.graph Z₁
      (canonicalLiftTx S₁.graph Z₁ Q_orig) XQ k.1)
    (hX : sd.X' = XQ) (hY : sd.Y' = YQ)
    (hV : ∀ v, v ∈ sd.V_st ↔ v < S₁.graph.n ∧ M_V.getD v 0 ≠ 0)
    (hE : ∀ e, e ∈ sd.E_st ↔ e < S₁.graph.m ∧ M_E.getD e 0 ≠ 0)
    (hpaths : ∀ k : Fin (8 * n),
      (sd.rails k).IsPathIn S₁.graph {v | v < S₁.graph.n} {e | e < S₁.graph.m})
    (hproper : ∀ k : Fin (8 * n), ∀ v ∈ (sd.rails k).inner, v ∉ S₁.sites)
    (hdisj : ∀ a b : Fin (8 * n), a ≠ b →
      Disjoint {v | v ∈ (sd.rails a).verts} {v | v ∈ (sd.rails b).verts}) :
    ∃ sd₂ : DrawnIsolatedStrip S₂ Z₂ (8 * n) (by wr_omega),
      (∀ k : Fin (8 * n), sd₂.rails k = stripRail S₂.graph Z₂
        (canonicalLiftTx S₂.graph Z₂ Q_orig) XQ k.1) ∧
      sd₂.X' = XQ ∧ sd₂.Y' = YQ ∧
      (∀ v, v ∈ sd₂.V_st ↔ v < S₂.graph.n ∧ M_V.getD v 0 ≠ 0) ∧
      (∀ e, e ∈ sd₂.E_st ↔ e < S₂.graph.m ∧ M_E.getD e 0 ≠ 0) ∧
      (∀ k : Fin (8 * n),
        (sd₂.rails k).IsPathIn S₂.graph {v | v < S₂.graph.n} {e | e < S₂.graph.m}) ∧
      (∀ k : Fin (8 * n), ∀ v ∈ (sd₂.rails k).inner, v ∉ S₂.sites) ∧
      (∀ a b : Fin (8 * n), a ≠ b →
        Disjoint {v | v ∈ (sd₂.rails a).verts} {v | v ∈ (sd₂.rails b).verts}) := by
  subst hS hZ
  exact ⟨sd, hrails, hX, hY, hV, hE, hpaths, hproper, hdisj⟩

private theorem lpOrientRail_eq_stripRail (G : Graph) (Z : Finset ℕ)
    (Q_orig : Transaction) (XQ : List ℕ) {k : ℕ} (hk : k < Q_orig.paths.length) :
    (let P := Q_orig.paths.getD k ⟨[], []⟩
     let P_fix : Path := ⟨P.verts, P.edges.map fun e => (delEdgeOrig G Z).getD (delEdgeNewId G Z e) 0⟩
     if P_fix.first ∈ XQ then P_fix else P_fix.reverse) =
      stripRail G Z (canonicalLiftTx G Z Q_orig) XQ k := by
  dsimp only [stripRail, canonicalLiftTx]
  have hk' : k < (Q_orig.paths.map (canonicalLiftPath G Z)).length := by simpa using hk
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk', List.getElem_map]
  have hfirst1 : (⟨(Q_orig.paths[k]'hk).verts, (Q_orig.paths[k]'hk).edges.map fun e =>
      (delEdgeOrig G Z).getD (delEdgeNewId G Z e) 0⟩ : Path).first = (Q_orig.paths[k]'hk).first := rfl
  have hfirst2 : (canonicalLiftPath G Z (Q_orig.paths[k]'hk)).first = (Q_orig.paths[k]'hk).first := rfl
  simp only [hfirst1, hfirst2]
  by_cases hmem : (Q_orig.paths[k]'hk).first ∈ XQ
  · simp only [hmem, ↓reduceIte, canonicalLiftPath, List.map_map, Function.comp_def]
  · simp only [hmem, ↓reduceIte, canonicalLiftPath, Path.reverse, List.map_reverse, List.map_map,
      Function.comp_def]

public section

/-- Derive all Stage (b) pure strip facts `LpRunRectStripFacts I st` from the Stage 1 restriction
certificate `cc` and the Stage 2a strip postcondition `hst`. -/
theorem lpRunRectStripFacts_of_post {I : Lemma107PlanarInput} (cc : PlanarCropCert I)
    {rem : ℕ} {st : PlanarStripOut}
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) st) :
    LpRunRectStripFacts I st := by
  classical
  let cr := planarCropDet I
  have hn1 : 1 ≤ I.n := by have := cc.hn; wr_omega
  obtain ⟨_, sd, _, _, _, hpaths, _, _, _, _, hrails_g, _, _, _, _,
    hX, hY, hV_iff, hE_eq, _, hproper, hdisj⟩ := planarStrip_of_post cc hst
  have hSg_eq : cc.rc.S_g = cr.S_g := cc.hS_g_eq.symm
  have hS_g_val : cr.S_g.IsValid := cc.hS_g_eq.symm ▸ cc.rc.hS_g
  have hZ_eq : stripZ cc.rc.S_g st.M_Z =
      (Finset.range cr.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0 := by
    dsimp only [stripZ]; rw [cc.hS_g_eq]
  obtain ⟨hpost, hMV_len, hME_len, _, _, hR_rend, hR_ord, _, _⟩ := hst
  obtain ⟨hMZ_len, _, _, _, hQorig_len, _, hQorig_props, _, _, _, _, _, hPl, _, _, _⟩ := hpost.holds
  change st.M_Z.length = cc.rc.S_g.graph.n at hMZ_len
  change st.M_V.length = cc.rc.S_g.graph.n at hMV_len
  change st.M_E.length = cc.rc.S_g.graph.m at hME_len
  change st.Q_orig.paths.length = 8 * I.n at hQorig_len
  -- Path equality: `sd.rails k = stripRail ...` via `hrails_g` and `lpOrientRail_eq_stripRail`.
  have hrails_strip : ∀ k : Fin (8 * I.n),
      sd.rails k = stripRail cc.rc.S_g.graph (stripZ cc.rc.S_g st.M_Z)
        (canonicalLiftTx cc.rc.S_g.graph (stripZ cc.rc.S_g st.M_Z) st.Q_orig) st.XQ k.1 := by
    intro k
    rw [hrails_g k]
    have hrg : (planarRectDet I cr st).rails_g.getD k.1 ⟨[], []⟩ =
        (let P := st.Q_orig.paths.getD k.1 ⟨[], []⟩
         let P_fix : Path := ⟨P.verts, P.edges.map fun e =>
           (delEdgeOrig cr.S_g.graph (stripZ cr.S_g st.M_Z)).getD
             (delEdgeNewId cr.S_g.graph (stripZ cr.S_g st.M_Z) e) 0⟩
         if P_fix.first ∈ st.XQ then P_fix else P_fix.reverse) := by
      change ((List.range (8 * I.n)).map _).getD k.1 (⟨[], []⟩ : Path) = _
      rw [List.getD_eq_getElem _ _ (by simp [k.2]), List.getElem_map, List.getElem_range]
    rw [hrg, ← hSg_eq]
    exact lpOrientRail_eq_stripRail cc.rc.S_g.graph (stripZ cc.rc.S_g st.M_Z)
      st.Q_orig st.XQ (by rw [hQorig_len]; exact k.2)
  have hE_iff : ∀ e, e ∈ sd.E_st ↔ e < cc.rc.S_g.graph.m ∧ st.M_E.getD e 0 ≠ 0 := by
    intro e; rw [hE_eq]; rfl
  have hstrip := lpDrawnStrip_pack hn1 hSg_eq hZ_eq sd st.Q_orig st.XQ st.YQ
    st.M_V st.M_E hrails_strip hX hY hV_iff hE_iff hpaths hproper hdisj
  -- `hQ_miss` from the `Q_orig` `Z`-avoidance + `IsPathIn` conjunct of `StripCutsSinglePost`.
  have hQ_miss :
      let Z : Finset ℕ := (Finset.range cr.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
      ∀ P ∈ st.Q_orig.paths, ∀ e ∈ P.edges, edgeMissesZ cr.S_g.graph Z e = true := by
    have h1 := lcRunStrip_hQ_miss_of_isPathIn (G := cc.rc.S_g.graph)
      (Z := (Finset.range cc.rc.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0)
      (Q_orig := st.Q_orig)
      (fun P hP => ⟨fun v hv => ((hQorig_props P hP).2.1 v hv).2, (hQorig_props P hP).2.2.2⟩)
    exact cc.hS_g_eq.symm ▸ h1
  -- `hQ` from `hQorig_props` and `IsPlanarWithSegments` (disjoint boundaries give
  -- `1 < P.verts.length`).
  have hQ_all : ∀ P ∈ st.Q_orig.paths,
      P.edges.length + 1 = P.verts.length ∧ 1 < P.verts.length ∧
      (∀ v ∈ P.verts, v < cr.S_g.graph.n) ∧ (∀ e ∈ P.edges, e < cr.S_g.graph.m) := by
    intro P hP
    obtain ⟨hne, hvs, hes, hpath⟩ := hQorig_props P hP
    let Z : Finset ℕ := (Finset.range cc.rc.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
    let q := canonicalLiftPath cc.rc.S_g.graph Z P
    have hq_mem : q ∈ (canonicalLiftTx cc.rc.S_g.graph Z st.Q_orig).paths :=
      List.mem_map.mpr ⟨P, hP, rfl⟩
    obtain ⟨hTx, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hPl
    obtain ⟨A, B, _, _, hAB_disj, hAB_ends⟩ := hTx.2.2
    have hq_ends := hAB_ends q hq_mem
    have hP_v2 : 1 < P.verts.length := by
      by_contra hle
      have hlen1 : P.verts.length = 1 := by
        have hpos : 0 < P.verts.length := List.length_pos_iff.mpr hne
        wr_omega
      have hfl : q.first = q.last := by
        change P.first = P.last
        cases hv : P.verts with
        | nil => exact absurd hv hne
        | cons a tl =>
          cases tl with
          | nil => simp [Path.first, Path.last, hv]
          | cons _ _ => simp [hv] at hlen1
      rcases hq_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.disjoint_left.mp hAB_disj h1 (hfl ▸ h2)
      · exact Set.disjoint_left.mp hAB_disj h2 (hfl ▸ h1)
    exact ⟨hpath.2.2.1, hP_v2, fun v hv => cc.hS_g_eq.symm ▸ (hvs v hv).1,
      fun e he => cc.hS_g_eq.symm ▸ hes e he⟩
  -- `P_crop` facts from `cc.hP_crop_eq` and `cc.hOT`.
  have hP_crop : ∀ P ∈ cr.P_crop.paths, 0 < P.verts.length ∧ P.first < cr.S_g.graph.n := by
    intro P hP
    rw [show cr.P_crop = _ from cc.hP_crop_eq] at hP
    obtain ⟨hpath, _⟩ := cc.hOT.1.1.1 P hP
    obtain ⟨hne, _, _, hv, _⟩ := hpath
    have hpos : 0 < P.verts.length := List.length_pos_iff.mpr hne
    have hfirst_mem : P.first ∈ P.verts := by
      cases hvs : P.verts with
      | nil => exact absurd hvs hne
      | cons a _ => simp [Path.first, hvs]
    exact ⟨hpos, cc.hS_g_eq.symm ▸ hv P.first hfirst_mem⟩
  -- Strip society validity and `4 ≤ S_st.sites.length`.
  have hS_st_valid :
      (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).IsValid := by
    rw [← hSg_eq]
    let embS := stripRenumberedEmbed hV_iff hE_iff sd.hE_ends
      (fun v hv => sd.hsites_in v (List.mem_append.mp hv))
    have hXY_nd : (sd.X' ++ sd.Y').Nodup :=
      List.nodup_append.mpr ⟨sd.hX'_nd, sd.hY'_nd, fun a ha b hb hab =>
        Set.disjoint_left.mp sd.hXY'_disj ha (hab ▸ hb)⟩
    rw [← hX, ← hY]
    refine ⟨?_, List.Nodup.of_map embS.vEmb (by rw [embS.hsites]; exact hXY_nd), fun u hu => ?_⟩
    · intro e he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hi' : i < (maskOrigE cc.rc.S_g.graph st.M_E).length := by
        rw [← maskSubGraph_m cc.rc.S_g.graph st.M_V st.M_E]; exact hi
      obtain ⟨hlt, hMe⟩ := maskOrigE_getD_lt_and_pred hi'
      obtain ⟨_, h1, h2⟩ := sd.hE_ends _ ((hE_iff _).mpr ⟨hlt, hMe⟩)
      have hsub :
          (stripRenumberedSociety cc.rc.S_g.graph st.M_V st.M_E sd.X' sd.Y').graph.edges[i]'hi =
          (subNewId (markPred st.M_V)
              (cc.rc.S_g.graph.edges.getD ((maskOrigE cc.rc.S_g.graph st.M_E).getD i 0) (0, 0)).1,
           subNewId (markPred st.M_V)
              (cc.rc.S_g.graph.edges.getD ((maskOrigE cc.rc.S_g.graph st.M_E).getD i 0) (0, 0)).2) := by
        change (maskSubGraph cc.rc.S_g.graph st.M_V st.M_E).edges[i]'hi = _
        simp only [maskSubGraph, List.getElem_map, List.getD_eq_getElem _ _ hi']
      rw [hsub, List.getD_eq_getElem _ _ hlt]
      exact ⟨subNewId_lt ((hV_iff _).mp h1).1 (decide_eq_true ((hV_iff _).mp h1).2),
             subNewId_lt ((hV_iff _).mp h2).1 (decide_eq_true ((hV_iff _).mp h2).2)⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      have hvv := (hV_iff v).mp (sd.hsites_in v (List.mem_append.mp hv))
      exact subNewId_lt hvv.1 (decide_eq_true hvv.2)
  have hΩ_len4 :
      4 ≤ (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).sites.length := by
    have hXlen : 8 * I.n ≤ sd.X'.length := by
      have := sd.hX'_sub.length_le; simpa using this
    have hYlen : 8 * I.n ≤ sd.Y'.length := by
      have := sd.hY'_sub.length_le; simpa using this
    simp only [stripRenumberedSociety, List.length_map, List.length_append, ← hX, ← hY]
    wr_omega
  exact {
    hn := hn1
    hS := hS_g_val
    strip := hstrip
    hR := cc.hS_g_eq.symm ▸ hR_rend
    hR_ord := hR_ord
    hQ_len := hQorig_len
    hQ := hQ_all
    hQ_miss := hQ_miss
    hP_crop := hP_crop
    hMZ_len := cc.hS_g_eq.symm ▸ hMZ_len
    hMV_len := cc.hS_g_eq.symm ▸ hMV_len
    hME_len := cc.hS_g_eq.symm ▸ hME_len
    hkeptV_len := (lpRunCrop_keptV_len I).le
    hkeptE_len := (lpRunCrop_keptE_len I).le
    hkeptV_lt := fun u hu => by
      have hu' : u < cc.rc.S_g.graph.n := cc.hS_g_eq ▸ hu
      rw [cc.hkeptV_getD u hu']; exact cc.rc.emb.hv_lt u hu'
    hkeptE_lt := fun i hi => by
      have hi' : i < cc.rc.S_g.graph.m := cc.hS_g_eq ▸ hi
      rw [cc.hkeptE_getD i hi']; exact cc.rc.emb.he_lt i hi'
    hS_st_valid := hS_st_valid
    hΩ_len4 := hΩ_len4
  }

/-- Convert `LpRunRectStripFacts I st` to `BandStripFacts (lpRunRectInput I st)`. -/
theorem LpRunRectStripFacts.toBandStripFacts {I : Lemma107PlanarInput} {st : PlanarStripOut}
    (hF : LpRunRectStripFacts I st) :
    BandStripFacts (lpRunRectInput I st) where
  hn := hF.hn
  hS := hF.hS
  strip :=
    let ⟨sd, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hF.strip
    ⟨sd, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
  hR := hF.hR
  hR_ord := hF.hR_ord
  hQ_len := hF.hQ_len
  hQ := hF.hQ
  hQ_miss := hF.hQ_miss
  hP_crop := hF.hP_crop
  hMZ_len := hF.hMZ_len
  hMV_len := hF.hMV_len
  hME_len := hF.hME_len
  hkeptV_len := hF.hkeptV_len
  hkeptE_len := hF.hkeptE_len
  hkeptV_lt := hF.hkeptV_lt
  hkeptE_lt := hF.hkeptE_lt

/-- Full field-by-field equality `LpRunRectEq` between `planarRectDet I (planarCropDet I) st` and
`(lpRunRectInput I st).rect` from `LpRunRectStripFacts`. -/
theorem lpRunRectEq_of_facts (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (hF : LpRunRectStripFacts I st) :
    LpRunRectEq I (planarRectDet I (planarCropDet I) st) (lpRunRectInput I st).rect :=
  lpRunRectEq_of_rendition I (planarCropDet I) st
    hF.hS_st_valid hF.hR (fun c hc => hF.hR_ord c hc) hF.hΩ_len4

/-- Exact Stage (b) mask lengths from `LpRunRectStripFacts`. -/
theorem lpRunRect_masks_len_of_facts (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (hF : LpRunRectStripFacts I st) :
    (planarRectDet I (planarCropDet I) st).rectVMask.length = I.S.graph.n ∧
    (planarRectDet I (planarCropDet I) st).rectEMask.length = I.S.graph.m :=
  lpRunRect_masks_len I (planarCropDet I) st
    hF.hS_st_valid hF.hR (fun c hc => hF.hR_ord c hc) hF.hΩ_len4

end

end MinorDecomp
