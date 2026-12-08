/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossCertStrip
import all MinorDecomp.Nest.BandAlgoLetterCrossCertStrip
public import MinorDecomp.Nest.BandAlgoLetterCrossRunRectDesc
public import MinorDecomp.Nest.BandAlgoLetterCrossRunRectEq
import MinorDecomp.Nest.BandAlgoLetterHandleCertLevels
import all MinorDecomp.Nest.BandAlgoLetterHandleStrip
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap Strip Facts for Stage (b) (`BandAlgoLetterCrossRunRectFacts`)

Derives all pure mathematical hypotheses required by `bandStripRect` (`BandStripFacts`),
`lcRunRectEq_of_rendition`, and `lcRunRect_masks_len` directly from the Stage 1 restriction
certificate `cc : LetterCrossCropCert` and the Stage 2a strip postcondition
`hValid : LetterCrossStripValid` (`Nest/BandAlgoLetterCrossCertStrip.lean`).

Main results:
- `LcRunStripFacts idx st`: bundles the fifteen `BandStripFacts` fields for the crosscap input
  `(idx.n, idx.S.graph, cr.S_g, cr.keptV, cr.keptE, cr.P_crop, st.M_Z, lcRunStripPart st, st.YQ.reverse)`
  together with `S_st.IsValid` and `4 ≤ S_st.sites.length`.
- `lcRunStripFacts_of_valid`: proves `LcRunStripFacts idx st` from `LetterCrossCropCert` and
  `LetterCrossStripValid`.
- `lcRunRectEq_of_facts` and `lcRunRect_masks_len_of_facts`: deduce the full
  `letterCrossRectDet = letterStripRectDet` equality and exact mask lengths from `LcRunStripFacts`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Bundled pure hypotheses on the crosscap Stage (b) strip input, matching every field of
`BandStripFacts` together with validity and `≥ 4` society vertices on the strip society `S_st`. -/
structure LcRunStripFacts (idx : Lemma107Idx) (st : LetterCrossStripOut) : Prop where
  hn : 1 ≤ idx.n
  hS : (letterCrossCropDet idx).S_g.IsValid
  strip :
    let cr := letterCrossCropDet idx
    let Z : Finset ℕ := (Finset.range cr.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
    ∃ sd : DrawnIsolatedStrip cr.S_g Z (8 * idx.n) (by wr_omega),
      (∀ k : Fin (8 * idx.n), sd.rails k = stripRail cr.S_g.graph Z
        (canonicalLiftTx cr.S_g.graph Z st.Q_orig) st.XQ k.1) ∧
      sd.X' = st.XQ ∧
      sd.Y' = st.YQ.reverse ∧
      (∀ v, v ∈ sd.V_st ↔ v < cr.S_g.graph.n ∧ st.M_V.getD v 0 ≠ 0) ∧
      (∀ e, e ∈ sd.E_st ↔ e < cr.S_g.graph.m ∧ st.M_E.getD e 0 ≠ 0) ∧
      (∀ k : Fin (8 * idx.n),
        (sd.rails k).IsPathIn cr.S_g.graph {v | v < cr.S_g.graph.n} {e | e < cr.S_g.graph.m}) ∧
      (∀ k : Fin (8 * idx.n), ∀ v ∈ (sd.rails k).inner, v ∉ cr.S_g.sites) ∧
      (∀ a b : Fin (8 * idx.n), a ≠ b →
        Disjoint {v | v ∈ (sd.rails a).verts} {v | v ∈ (sd.rails b).verts})
  hR : st.R_st.IsRendition
    (stripRenumberedSociety (letterCrossCropDet idx).S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse)
  hR_ord : st.R_st.IsOrdinary
  hQ_len : st.Q_orig.paths.length = 8 * idx.n
  hQ : ∀ P ∈ st.Q_orig.paths,
    P.edges.length + 1 = P.verts.length ∧ 1 < P.verts.length ∧
    (∀ v ∈ P.verts, v < (letterCrossCropDet idx).S_g.graph.n) ∧
    (∀ e ∈ P.edges, e < (letterCrossCropDet idx).S_g.graph.m)
  hQ_miss :
    let cr := letterCrossCropDet idx
    let Z : Finset ℕ := (Finset.range cr.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
    ∀ P ∈ st.Q_orig.paths, ∀ e ∈ P.edges, edgeMissesZ cr.S_g.graph Z e = true
  hP_crop : ∀ P ∈ (letterCrossCropDet idx).P_crop.paths,
    0 < P.verts.length ∧ P.first < (letterCrossCropDet idx).S_g.graph.n
  hMZ_len : st.M_Z.length = (letterCrossCropDet idx).S_g.graph.n
  hMV_len : st.M_V.length = (letterCrossCropDet idx).S_g.graph.n
  hME_len : st.M_E.length = (letterCrossCropDet idx).S_g.graph.m
  hkeptV_len : (letterCrossCropDet idx).S_g.graph.n ≤ (letterCrossCropDet idx).keptV.length
  hkeptE_len : (letterCrossCropDet idx).S_g.graph.m ≤ (letterCrossCropDet idx).keptE.length
  hkeptV_lt : ∀ u < (letterCrossCropDet idx).S_g.graph.n,
    (letterCrossCropDet idx).keptV.getD u 0 < idx.S.graph.n
  hkeptE_lt : ∀ i < (letterCrossCropDet idx).S_g.graph.m,
    (letterCrossCropDet idx).keptE.getD i 0 < idx.S.graph.m
  hS_st_valid :
    (stripRenumberedSociety (letterCrossCropDet idx).S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).IsValid
  hΩ_len4 :
    4 ≤ (stripRenumberedSociety (letterCrossCropDet idx).S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites.length

end

/-! ## Private Helpers -/

private theorem lt_m_of_delEdgeNewId_lt {G : Graph} {Z : Finset ℕ} {e : ℕ}
    (h : delEdgeNewId G Z e < (deleteVertsGraph G Z).m) : e < G.m := by
  by_contra hge
  push Not at hge
  rw [← delEdgeOrig_length] at h
  have hsub : delEdgeOrig G Z <+: (List.range e).filter (edgeMissesZ G Z) := by
    unfold delEdgeOrig
    have he : e = G.m + (e - G.m) := by wr_omega
    conv_rhs => rw [he, List.range_add]
    rw [List.filter_append]
    exact List.prefix_append _ _
  have hle : (delEdgeOrig G Z).length ≤ delEdgeNewId G Z e := hsub.length_le
  wr_omega

private theorem lcRunCrop_keptV_len (idx : Lemma107Idx) :
    (letterCrossCropDet idx).S_g.graph.n = (letterCrossCropDet idx).keptV.length := rfl

private theorem lcRunCrop_keptE_len (idx : Lemma107Idx) :
    (letterCrossCropDet idx).S_g.graph.m = (letterCrossCropDet idx).keptE.length := by
  dsimp only [letterCrossCropDet, compactSocietyDet, compactGraphDet, Graph.m]
  exact List.length_map _

private theorem drawnStrip_pack {S₁ S₂ : Society} {Z₁ Z₂ : Finset ℕ} {n : ℕ} (_hn1 : 1 ≤ n)
    {hn2 : 2 ≤ 8 * n} (hS : S₁ = S₂) (hZ : Z₁ = Z₂)
    (sd : DrawnIsolatedStrip S₁ Z₁ (8 * n) hn2)
    (Q_orig : Transaction) (XQ YQ M_V M_E : List ℕ)
    (hrails : ∀ k : Fin (8 * n), sd.rails k = stripRail S₁.graph Z₁
      (canonicalLiftTx S₁.graph Z₁ Q_orig) XQ k.1)
    (hX : sd.X' = XQ) (hY : sd.Y' = YQ.reverse)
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
      sd₂.X' = XQ ∧ sd₂.Y' = YQ.reverse ∧
      (∀ v, v ∈ sd₂.V_st ↔ v < S₂.graph.n ∧ M_V.getD v 0 ≠ 0) ∧
      (∀ e, e ∈ sd₂.E_st ↔ e < S₂.graph.m ∧ M_E.getD e 0 ≠ 0) ∧
      (∀ k : Fin (8 * n),
        (sd₂.rails k).IsPathIn S₂.graph {v | v < S₂.graph.n} {e | e < S₂.graph.m}) ∧
      (∀ k : Fin (8 * n), ∀ v ∈ (sd₂.rails k).inner, v ∉ S₂.sites) ∧
      (∀ a b : Fin (8 * n), a ≠ b →
        Disjoint {v | v ∈ (sd₂.rails a).verts} {v | v ∈ (sd₂.rails b).verts}) := by
  subst hS hZ
  exact ⟨sd, hrails, hX, hY, hV, hE, hpaths, hproper, hdisj⟩

public section

/-- Build `LetterCrossStripValid` directly from `stripCutsCrosscapSpec`'s postcondition (for any
`rem`) and the eight pure facts unpacked from `flatBlockHitOut`. -/
theorem lcRunStripValid_of_hitOut (idx : Lemma107Idx)
    (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (rem : ℕ)
    (M_Z : List ℕ) (Q_orig : Transaction) (XQ YQ M_V M_E : List ℕ) (R_st : Rendition)
    (hpost : StripCutsCrosscapPost (letterCrossStripInput idx hn hs hc_room hK cc rem)
      M_Z Q_orig XQ YQ)
    (hMV_len : M_V.length = cc.rc.S_g.graph.n)
    (hME_len : M_E.length = cc.rc.S_g.graph.m)
    (hMV_iff :
      let Z : Finset ℕ := (Finset.range cc.rc.S_g.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
      let SZ := deleteVertsSociety cc.rc.S_g Z
      let Q := canonicalLiftTx cc.rc.S_g.graph Z Q_orig
      ∀ v < cc.rc.S_g.graph.n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q XQ YQ.reverse).verts)
    (hME_iff :
      let Z : Finset ℕ := (Finset.range cc.rc.S_g.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
      let SZ := deleteVertsSociety cc.rc.S_g Z
      let Q := canonicalLiftTx cc.rc.S_g.graph Z Q_orig
      ∀ e < cc.rc.S_g.graph.m, M_E.getD e 0 ≠ 0 ↔
        ∃ (_ : edgeMissesZ cc.rc.S_g.graph Z e = true),
          delEdgeNewId cc.rc.S_g.graph Z e ∈ (stripSubgraph SZ Q XQ YQ.reverse).edges)
    (hR_rend : R_st.IsRendition
      (stripRenumberedSociety cc.rc.S_g.graph M_V M_E XQ YQ.reverse))
    (hR_ord : R_st.IsOrdinary)
    (hR_lift_rend :
      let Z : Finset ℕ := (Finset.range cc.rc.S_g.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
      let SZ := deleteVertsSociety cc.rc.S_g Z
      let Q := canonicalLiftTx cc.rc.S_g.graph Z Q_orig
      let origV := subOrigV cc.rc.S_g.graph.n (markPred M_V)
      let origE := maskOrigE cc.rc.S_g.graph M_E
      (liftRendition origV origE R_st).IsRenditionOn cc.rc.S_g.graph
        (stripSubgraph SZ Q XQ YQ.reverse).verts
        {e | e < cc.rc.S_g.graph.m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ.reverse))
    (hR_lift_ord :
      let origV := subOrigV cc.rc.S_g.graph.n (markPred M_V)
      let origE := maskOrigE cc.rc.S_g.graph M_E
      (liftRendition origV origE R_st).IsOrdinary) :
    LetterCrossStripValid idx hn hs hc_room hK cc
      ⟨M_Z, Q_orig, XQ, YQ, M_V, M_E, R_st⟩ where
  post := ⟨hpost.holds⟩
  hMV_len := hMV_len
  hME_len := hME_len
  hMV_iff := hMV_iff
  hME_iff := hME_iff
  hR_rend := hR_rend
  hR_ord := hR_ord
  hR_lift_rend := hR_lift_rend
  hR_lift_ord := hR_lift_ord

/-- If every path in `Q_orig` is a path in `G` whose vertices avoid `Z`, then every edge of
`Q_orig` satisfies `edgeMissesZ G Z e = true`. -/
theorem lcRunStrip_hQ_miss_of_isPathIn {G : Graph} {Z : Finset ℕ} {Q_orig : Transaction}
    (h : ∀ P ∈ Q_orig.paths, (∀ v ∈ P.verts, v ∉ Z) ∧
      P.IsPathIn G {v | v < G.n} {e | e < G.m}) :
    ∀ P ∈ Q_orig.paths, ∀ e ∈ P.edges, edgeMissesZ G Z e = true := by
  intro P hP e he
  obtain ⟨hmissV, _, _, hlen, _, hedges⟩ := h P hP
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨he_lt, _, hjoins⟩ := hedges ⟨i, hi⟩
  have hv1 : P.verts.getD i 0 ∉ Z := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hmissV _ (List.getElem_mem _)
  have hv2 : P.verts.getD (i + 1) 0 ∉ Z := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hmissV _ (List.getElem_mem _)
  have hget : G.edges.getD (P.edges[i]'hi) (0, 0) = G.edge ⟨P.edges[i]'hi, he_lt⟩ :=
    List.getD_eq_getElem G.edges (0, 0) he_lt
  rw [edgeMissesZ, decide_eq_true_eq, hget]
  rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨he_lt, h1 ▸ hv1, h2 ▸ hv2⟩
  · exact ⟨he_lt, h1 ▸ hv2, h2 ▸ hv1⟩

/-- Derive all Stage (b) pure strip facts `LcRunStripFacts idx st` from the Stage 1 restriction
certificate `cc` and the Stage 2a strip postcondition `hValid`. -/
theorem lcRunStripFacts_of_valid (idx : Lemma107Idx)
    (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (hValid : LetterCrossStripValid idx hn hs hc_room hK cc st) :
    LcRunStripFacts idx st := by
  classical
  let cr := letterCrossCropDet idx
  have hn1 : 1 ≤ idx.n := by wr_omega
  obtain ⟨sc⟩ := letterCrossStrip_cert idx hn hs hc_room hK cc st hValid
  have hSg_eq : sc.ext.rc.S_g = cr.S_g := by rw [sc.hrc, cc.hS_g_eq]
  have hS_g_val : cr.S_g.IsValid := cc.hS_g_eq.symm ▸ cc.rc.hS_g
  have hZ_eq : sc.ext.Z_g =
      (Finset.range cr.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0 := by
    rw [sc.hZg, cc.hS_g_eq]
  -- Path equality: `sc.ext.st.rails k = stripRail ...` via `lcRunRectEq_fields` and
  -- `letterStripRectDet_rails_g`.
  have hrails_strip : ∀ k : Fin (8 * idx.n),
      sc.ext.st.rails k = stripRail sc.ext.rc.S_g.graph sc.ext.Z_g
        (canonicalLiftTx sc.ext.rc.S_g.graph sc.ext.Z_g st.Q_orig) st.XQ k.1 := by
    intro k
    rw [sc.hrails_g k, (lcRunRectEq_fields idx cr st).2.2.1, letterStripRectDet_rails_g,
      List.getD_eq_getElem _ _ (by simp [k.2]), List.getElem_map, List.getElem_range]
    rw [hSg_eq, hZ_eq]; rfl
  have hstrip := drawnStrip_pack hn1 hSg_eq hZ_eq sc.ext.st st.Q_orig st.XQ st.YQ
    st.M_V st.M_E hrails_strip sc.hX' sc.hY'
    (fun v => by rw [sc.hV_st v, sc.hrc])
    (fun e => by rw [sc.hE_st, sc.hrc]; rfl)
    sc.ext.hst_paths sc.ext.hst_proper sc.ext.hst_disj
  -- Extract `Q_orig` path facts from `hValid.post.holds`.
  obtain ⟨hMZ_len, _, _, _, hQorig_len, _, hQ_len, _, _, _, _, hQ_cr, _, _, _, hQorig_path⟩ :=
    hValid.post.holds
  have hQ_miss :
      let Z : Finset ℕ := (Finset.range cr.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
      ∀ P ∈ st.Q_orig.paths, ∀ e ∈ P.edges, edgeMissesZ cr.S_g.graph Z e = true := by
    have h1 := lcRunStrip_hQ_miss_of_isPathIn (G := cc.rc.S_g.graph)
      (Z := (Finset.range cc.rc.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0)
      (Q_orig := st.Q_orig)
      (fun P hP => ⟨fun v hv => ((hQorig_path P hP).1 v hv).2, (hQorig_path P hP).2⟩)
    exact cc.hS_g_eq.symm ▸ h1
  change st.M_Z.length = cc.rc.S_g.graph.n at hMZ_len
  change st.Q_orig.paths.length = 8 * idx.n at hQorig_len
  change Wall.IsCrosscapWithSegments
    (deleteVertsSociety cc.rc.S_g ((Finset.range cc.rc.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0))
    (canonicalLiftTx cc.rc.S_g.graph ((Finset.range cc.rc.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0) st.Q_orig)
    st.XQ st.YQ at hQ_cr
  have hQ_all : ∀ P ∈ st.Q_orig.paths,
      P.edges.length + 1 = P.verts.length ∧ 1 < P.verts.length ∧
      (∀ v ∈ P.verts, v < cr.S_g.graph.n) ∧ (∀ e ∈ P.edges, e < cr.S_g.graph.m) := by
    intro P hP
    let Z : Finset ℕ := (Finset.range cc.rc.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety cc.rc.S_g Z
    let q := canonicalLiftPath cc.rc.S_g.graph Z P
    have hq_mem : q ∈ (canonicalLiftTx cc.rc.S_g.graph Z st.Q_orig).paths :=
      List.mem_map.mpr ⟨P, hP, rfl⟩
    obtain ⟨hTx, _, _, _, hXY_disj, _, _, _, _, _, _, _, _⟩ := hQ_cr
    obtain ⟨hq_path, hq_inner⟩ := hTx.1 q hq_mem
    obtain ⟨hq_ne, hq_nd, hq_elen, hq_v, hq_e⟩ := hq_path
    obtain ⟨A, B, hA, hB, hAB_disj, hAB_ends⟩ := hTx.2.2
    have hq_ends := hAB_ends q hq_mem
    have hq_v2 : 1 < q.verts.length := by
      by_contra hle
      have hlen1 : q.verts.length = 1 := by
        have hpos : 0 < q.verts.length := List.length_pos_iff.mpr hq_ne
        wr_omega
      have hfl : q.first = q.last := by
        cases hv : q.verts with
        | nil => exact absurd hv hq_ne
        | cons a tl =>
          cases tl with
          | nil => simp [Path.first, Path.last, hv]
          | cons _ _ => simp [hv] at hlen1
      rcases hq_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.disjoint_left.mp hAB_disj h1 (hfl ▸ h2)
      · exact Set.disjoint_left.mp hAB_disj h2 (hfl ▸ h1)
    have hP_elen : P.edges.length + 1 = P.verts.length := by
      simpa [q, canonicalLiftPath] using hq_elen
    have hP_v2 : 1 < P.verts.length := hq_v2
    have hP_v : ∀ v ∈ P.verts, v < cr.S_g.graph.n := fun v hv => by
      rw [cc.hS_g_eq]
      exact hq_v v hv
    have hP_e : ∀ e ∈ P.edges, e < cr.S_g.graph.m := fun e he => by
      rw [cc.hS_g_eq]
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hiq : i < q.edges.length := by simp [q, canonicalLiftPath, hi]
      obtain ⟨hdel_lt, _, _⟩ := hq_e ⟨i, hiq⟩
      have hget : q.edges[i]'hiq = delEdgeNewId cc.rc.S_g.graph Z (P.edges[i]'hi) := by
        simp [q, canonicalLiftPath]
      rw [Fin.getElem_fin, hget] at hdel_lt
      exact lt_m_of_delEdgeNewId_lt hdel_lt
    exact ⟨hP_elen, hP_v2, hP_v, hP_e⟩
  -- `P_crop` facts from `cc.hP_crop_eq` and `cc.lcr.hOT`.
  have hP_crop : ∀ P ∈ cr.P_crop.paths, 0 < P.verts.length ∧ P.first < cr.S_g.graph.n := by
    intro P hP
    rw [show cr.P_crop = _ from cc.hP_crop_eq] at hP
    obtain ⟨hpath, _⟩ := cc.lcr.hOT.1.1.1 P hP
    obtain ⟨hne, _, _, hv, _⟩ := hpath
    have hpos : 0 < P.verts.length := List.length_pos_iff.mpr hne
    have hfirst_mem : P.first ∈ P.verts := by
      cases hvs : P.verts with
      | nil => exact absurd hvs hne
      | cons a _ => simp [Path.first, hvs]
    exact ⟨hpos, cc.hS_g_eq.symm ▸ hv P.first hfirst_mem⟩
  -- Strip society validity and `4 ≤ S_st.sites.length`.
  have hV_st' : ∀ v, v ∈ sc.ext.st.V_st ↔ v < sc.ext.rc.S_g.graph.n ∧ st.M_V.getD v 0 ≠ 0 :=
    fun v => by rw [sc.hV_st v, sc.hrc]
  have hE_st' : ∀ e, e ∈ sc.ext.st.E_st ↔ e < sc.ext.rc.S_g.graph.m ∧ st.M_E.getD e 0 ≠ 0 :=
    fun e => by rw [sc.hE_st, sc.hrc]; rfl
  have hS_st_valid :
      (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).IsValid := by
    rw [← hSg_eq]
    let embS := stripRenumberedEmbed hV_st' hE_st' sc.ext.st.hE_ends
      (fun v hv => sc.ext.st.hsites_in v (List.mem_append.mp hv))
    have hXY_nd : (sc.ext.st.X' ++ sc.ext.st.Y').Nodup :=
      List.nodup_append.mpr ⟨sc.ext.st.hX'_nd, sc.ext.st.hY'_nd, fun a ha b hb hab =>
        Set.disjoint_left.mp sc.ext.st.hXY'_disj ha (hab ▸ hb)⟩
    rw [← sc.hX', ← sc.hY']
    refine ⟨?_, List.Nodup.of_map embS.vEmb (by rw [embS.hsites]; exact hXY_nd), fun u hu => ?_⟩
    · intro e he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hi' : i < (maskOrigE sc.ext.rc.S_g.graph st.M_E).length := by
        rw [← maskSubGraph_m sc.ext.rc.S_g.graph st.M_V st.M_E]; exact hi
      obtain ⟨hlt, hMe⟩ := maskOrigE_getD_lt_and_pred hi'
      obtain ⟨_, h1, h2⟩ := sc.ext.st.hE_ends _ ((hE_st' _).mpr ⟨hlt, hMe⟩)
      have hsub :
          (stripRenumberedSociety sc.ext.rc.S_g.graph st.M_V st.M_E sc.ext.st.X' sc.ext.st.Y').graph.edges[i]'hi =
          (subNewId (markPred st.M_V)
              (sc.ext.rc.S_g.graph.edges.getD ((maskOrigE sc.ext.rc.S_g.graph st.M_E).getD i 0) (0, 0)).1,
           subNewId (markPred st.M_V)
              (sc.ext.rc.S_g.graph.edges.getD ((maskOrigE sc.ext.rc.S_g.graph st.M_E).getD i 0) (0, 0)).2) := by
        change (maskSubGraph sc.ext.rc.S_g.graph st.M_V st.M_E).edges[i]'hi = _
        simp only [maskSubGraph, List.getElem_map, List.getD_eq_getElem _ _ hi']
      rw [hsub, List.getD_eq_getElem _ _ hlt]
      exact ⟨subNewId_lt ((hV_st' _).mp h1).1 (decide_eq_true ((hV_st' _).mp h1).2),
             subNewId_lt ((hV_st' _).mp h2).1 (decide_eq_true ((hV_st' _).mp h2).2)⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      have hvv := (hV_st' v).mp (sc.ext.st.hsites_in v (List.mem_append.mp hv))
      exact subNewId_lt hvv.1 (decide_eq_true hvv.2)
  have hΩ_len4 :
      4 ≤ (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites.length := by
    have hXlen : 8 * idx.n ≤ sc.ext.st.X'.length := by
      have := sc.ext.st.hX'_sub.length_le; simpa using this
    have hYlen : 8 * idx.n ≤ sc.ext.st.Y'.length := by
      have := sc.ext.st.hY'_sub.length_le; simpa using this
    simp only [stripRenumberedSociety, List.length_map, List.length_append, ← sc.hX', ← sc.hY']
    wr_omega
  exact {
    hn := hn1
    hS := hS_g_val
    strip := hstrip
    hR := cc.hS_g_eq.symm ▸ hValid.hR_rend
    hR_ord := hValid.hR_ord
    hQ_len := hQorig_len
    hQ := hQ_all
    hQ_miss := hQ_miss
    hP_crop := hP_crop
    hMZ_len := cc.hS_g_eq.symm ▸ hMZ_len
    hMV_len := cc.hS_g_eq.symm ▸ hValid.hMV_len
    hME_len := cc.hS_g_eq.symm ▸ hValid.hME_len
    hkeptV_len := (lcRunCrop_keptV_len idx).le
    hkeptE_len := (lcRunCrop_keptE_len idx).le
    hkeptV_lt := fun u hu => by
      have hu' : u < cc.rc.S_g.graph.n := cc.hS_g_eq ▸ hu
      rw [cc.hkeptV_getD u hu']; exact cc.rc.emb.hv_lt u hu'
    hkeptE_lt := fun i hi => by
      have hi' : i < cc.rc.S_g.graph.m := cc.hS_g_eq ▸ hi
      rw [cc.hkeptE_getD i hi']; exact cc.rc.emb.he_lt i hi'
    hS_st_valid := hS_st_valid
    hΩ_len4 := hΩ_len4
  }

/-- Full equality `letterCrossRectDet = letterStripRectDet … st.YQ.reverse` from `LcRunStripFacts`. -/
theorem lcRunRectEq_of_facts (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hF : LcRunStripFacts idx st) :
    letterCrossRectDet idx (letterCrossCropDet idx) st =
      letterStripRectDet idx.n idx.S.graph (letterCrossCropDet idx).S_g
        (letterCrossCropDet idx).keptV (letterCrossCropDet idx).keptE
        (letterCrossCropDet idx).P_crop st.M_Z (lcRunStripPart st) st.YQ.reverse :=
  lcRunRectEq_of_rendition idx (letterCrossCropDet idx) st
    hF.hS_st_valid hF.hR (fun c hc => hF.hR_ord c hc) hF.hΩ_len4

/-- Exact Stage (b) mask lengths from `LcRunStripFacts`. -/
theorem lcRunRect_masks_len_of_facts (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hF : LcRunStripFacts idx st) :
    (letterCrossRectDet idx (letterCrossCropDet idx) st).rectVMask.length = idx.S.graph.n ∧
    (letterCrossRectDet idx (letterCrossCropDet idx) st).rectEMask.length = idx.S.graph.m :=
  lcRunRect_masks_len idx (letterCrossCropDet idx) st
    hF.hS_st_valid hF.hR (fun c hc => hF.hR_ord c hc) hF.hΩ_len4

end

end MinorDecomp
