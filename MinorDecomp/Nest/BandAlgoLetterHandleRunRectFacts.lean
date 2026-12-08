/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertStrip
public import MinorDecomp.Nest.BandAlgoLetterHandleCertFront
public import MinorDecomp.Nest.BandAlgoStripRectRunSpec
import all MinorDecomp.Nest.BandAlgoLetterHandleCertStrip
import MinorDecomp.Nest.BandAlgoLetterHandleRunStripAux
import MinorDecomp.Nest.BandAlgoLetterCrossRunRectFacts
import MinorDecomp.Wram.FastArithHook

/-!
# Handle Strip Facts for Stage (b) (`BandAlgoLetterHandleRunRectFacts`)

Derives all pure mathematical hypotheses required by `bandStripRect` (`BandStripFacts`) for both
handle strip families `φ : Fin 2` directly from `LetterHandleStripHyp`
(`Nest/BandAlgoLetterHandleCertStrip.lean`):

- `lhRunRectInput idx st φ`: packages the Stage (a) restriction tables and family `φ`'s strip output
  `(st.part φ)` (with drawing-order boundary `YQd := (st.part φ).YQ`) as a `BandStripRectInput`.
- `lhRunRect_bandStripFacts`: proves `BandStripFacts (lhRunRectInput idx st φ)` for each `φ : Fin 2`
  from `LetterHandleStripHyp`, discharging `hQ` and `hQ_miss` from the `Q₁_orig`/`Q₂_orig`
  `Z`-avoidance and `IsPathIn` conjuncts of `StripCutsTwoPost`.
- `lhRunRect_stripBounds`: proves the encoding length bound
  `(st.part φ).Q_orig.encode.length ≤ ((letterHandleCropDet idx).P_crop φ).encode.length`
  and boundary length bounds `(st.part φ).XQ.length ≤ rc.S_g.sites.length`,
  `(st.part φ).YQ.length ≤ rc.S_g.sites.length`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Package the handle Stage (a) restriction tables and family `φ`'s strip output as a
`BandStripRectInput`, passing `(st.part φ).YQ` directly as the drawing-order boundary `YQd`. -/
noncomputable def lhRunRectInput (idx : Lemma107Idx) (st : LetterHandleStripOut) (φ : Fin 2) :
    BandStripRectInput where
  n := idx.n
  G := idx.S.graph
  Sg := (letterHandleCropDet idx).ring.S_g
  keptV := (letterHandleCropDet idx).ring.keptV
  keptE := (letterHandleCropDet idx).ring.keptE
  P_crop := (letterHandleCropDet idx).P_crop φ
  M_Z := st.M_Z
  sp := st.part φ
  YQd := (st.part φ).YQ

end

/-! ## Private Helpers -/

private theorem lhDrawnStrip_pack {S₁ S₂ : Society} {Z₁ Z₂ : Finset ℕ} {n : ℕ} (hn1 : 1 ≤ n)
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
    ∃ sd₂ : DrawnIsolatedStrip S₂ Z₂ (8 * n) (bandStrip_two_le hn1),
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

private theorem lhQ_all_of_props {S : Society} {Z : Finset ℕ} {Q_orig : Transaction} {XQ YQ : List ℕ}
    (hQprops : ∀ q ∈ Q_orig.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < S.graph.n ∧ v ∉ Z) ∧
      (∀ e ∈ q.edges, e < S.graph.m) ∧
      q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hPl : IsPlanarWithSegments (deleteVertsSociety S Z) (canonicalLiftTx S.graph Z Q_orig) XQ YQ) :
    ∀ P ∈ Q_orig.paths, P.edges.length + 1 = P.verts.length ∧ 1 < P.verts.length ∧
      (∀ v ∈ P.verts, v < S.graph.n) ∧ (∀ e ∈ P.edges, e < S.graph.m) := by
  intro P hP
  obtain ⟨hne, hvs, hes, hpath⟩ := hQprops P hP
  let q := canonicalLiftPath S.graph Z P
  have hq_mem : q ∈ (canonicalLiftTx S.graph Z Q_orig).paths :=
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
  exact ⟨hpath.2.2.1, hP_v2, fun v hv => (hvs v hv).1, hes⟩

public section

/-- Derive `BandStripFacts (lhRunRectInput idx st φ)` for both families `φ : Fin 2` from
`LetterHandleStripHyp`. -/
theorem lhRunRect_bandStripFacts {idx : Lemma107Idx} {st : LetterHandleStripOut}
    {H : LetterHandlePre idx} (cc : LetterHandleCropCert H) {M_CI0 : List ℕ} {rem : ℕ}
    (hst : LetterHandleStripHyp (letterHandleStripInput cc M_CI0 rem) st) :
    ∀ φ : Fin 2, BandStripFacts (lhRunRectInput idx st φ) := by
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hst
  have hn1 : 1 ≤ idx.n := by have := H.hn; wr_omega
  have hSg_eq : run.rc.S_g = (letterHandleCropDet idx).ring.S_g := hrun.hS_g.symm
  have hZ_eq : run.Z_g = (lhRunRectInput idx st 0).Z := by
    rw [hrun.hZ]; dsimp only [stripZ, BandStripRectInput.Z, lhRunRectInput]; rw [hSg_eq]
  have hS_val : (letterHandleCropDet idx).ring.S_g.IsValid := hSg_eq ▸ run.rc.hS_g
  have hlens := lhRunStrip_ring_lens idx
  obtain ⟨hMZ_len, _, _, _, hQ1_len, hQ2_len, _, _, hQ1_props, hQ2_props, _, _, _, _,
    _, _, _, _, _, _, hPl1, _, _, hPl2, _, _, _⟩ := hst.post.holds
  intro φ
  have hZ_eq_φ : run.Z_g = (lhRunRectInput idx st φ).Z := hZ_eq
  have hE_iff : ∀ e, e ∈ (run.st φ).E_st ↔
      e < run.rc.S_g.graph.m ∧ (st.part φ).M_E.getD e 0 ≠ 0 := by
    intro e; rw [hrun.hE φ]; rfl
  have hstrip_ex := lhDrawnStrip_pack hn1 hSg_eq hZ_eq_φ (run.st φ)
    (st.part φ).Q_orig (st.part φ).XQ (st.part φ).YQ (st.part φ).M_V (st.part φ).M_E
    (fun k => by convert hrun.hrails φ k using 1; rw [hrun.hZ])
    (hrun.hX' φ) (hrun.hY' φ) (hrun.hV φ) hE_iff
    (run.hst_paths φ) (run.hst_proper φ) (run.hst_disj φ)
  have hP_crop : ∀ P ∈ ((letterHandleCropDet idx).P_crop φ).paths,
      0 < P.verts.length ∧ P.first < (letterHandleCropDet idx).ring.S_g.graph.n := by
    intro P hP
    rw [hrun.hP_crop φ] at hP
    obtain ⟨hpath, _⟩ := (cc.lcr.hOT φ).1.1.1 P hP
    obtain ⟨hne, _, _, hv, _⟩ := hpath
    have hpos : 0 < P.verts.length := List.length_pos_iff.mpr hne
    have hfirst_mem : P.first ∈ P.verts := by
      cases hvs : P.verts with
      | nil => exact absurd hvs hne
      | cons a _ => simp [Path.first, hvs]
    have hlt : P.first < cc.ring.rc.S_g.graph.n := hv P.first hfirst_mem
    rw [← hrun.hrc, hSg_eq] at hlt
    exact ⟨hpos, hlt⟩
  have hQ_len_φ : (st.part φ).Q_orig.paths.length = 8 * idx.n := by
    fin_cases φ
    · exact hQ1_len
    · exact hQ2_len
  have hQ_all_φ : ∀ P ∈ (st.part φ).Q_orig.paths,
      P.edges.length + 1 = P.verts.length ∧ 1 < P.verts.length ∧
      (∀ v ∈ P.verts, v < (letterHandleCropDet idx).ring.S_g.graph.n) ∧
      (∀ e ∈ P.edges, e < (letterHandleCropDet idx).ring.S_g.graph.m) := by
    have hSg_cc : cc.ring.rc.S_g = (letterHandleCropDet idx).ring.S_g := by
      rw [← hrun.hrc, hSg_eq]
    fin_cases φ
    · exact hSg_cc ▸ lhQ_all_of_props hQ1_props hPl1
    · exact hSg_cc ▸ lhQ_all_of_props hQ2_props hPl2
  have hQ_miss_φ : ∀ P ∈ (st.part φ).Q_orig.paths, ∀ e ∈ P.edges,
      edgeMissesZ (letterHandleCropDet idx).ring.S_g.graph
        ((Finset.range (letterHandleCropDet idx).ring.S_g.graph.n).filter
          fun v => st.M_Z.getD v 0 ≠ 0) e = true := by
    have hSg_cc : cc.ring.rc.S_g = (letterHandleCropDet idx).ring.S_g := by
      rw [← hrun.hrc, hSg_eq]
    fin_cases φ
    · have h1 := lcRunStrip_hQ_miss_of_isPathIn (G := cc.ring.rc.S_g.graph)
        (Z := (Finset.range cc.ring.rc.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0)
        (Q_orig := st.st₁.Q_orig)
        (fun P hP => ⟨fun v hv => ((hQ1_props P hP).2.1 v hv).2, (hQ1_props P hP).2.2.2⟩)
      exact hSg_cc ▸ h1
    · have h2 := lcRunStrip_hQ_miss_of_isPathIn (G := cc.ring.rc.S_g.graph)
        (Z := (Finset.range cc.ring.rc.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0)
        (Q_orig := st.st₂.Q_orig)
        (fun P hP => ⟨fun v hv => ((hQ2_props P hP).2.1 v hv).2, (hQ2_props P hP).2.2.2⟩)
      exact hSg_cc ▸ h2
  have hSg_cc : cc.ring.rc.S_g = (letterHandleCropDet idx).ring.S_g := by
    rw [← hrun.hrc, hSg_eq]
  exact {
    hn := hn1
    hS := hS_val
    strip := let ⟨sd, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hstrip_ex; ⟨sd, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
    hR := by dsimp only [lhRunRectInput]; rw [← hSg_eq]; exact hrun.hsub φ
    hR_ord := hrun.hsub_ord φ
    hQ_len := hQ_len_φ
    hQ := hQ_all_φ
    hQ_miss := hQ_miss_φ
    hP_crop := hP_crop
    hMZ_len := by dsimp only [lhRunRectInput]; rw [← hSg_cc]; exact hMZ_len
    hMV_len := by dsimp only [lhRunRectInput]; rw [← hSg_cc]; exact (hst.hit φ).hM_V_len
    hME_len := by dsimp only [lhRunRectInput]; rw [← hSg_cc]; exact (hst.hit φ).hM_E_len
    hkeptV_len := hlens.1.symm.le
    hkeptE_len := hlens.2.1.symm.le
    hkeptV_lt := fun u hu => by
      have hu' : u < run.rc.S_g.graph.n := hSg_eq.symm ▸ hu
      dsimp only [lhRunRectInput]; rw [hrun.hkeptV u hu']; exact run.rc.emb.hv_lt u hu'
    hkeptE_lt := fun i hi => by
      have hi' : i < run.rc.S_g.graph.m := hSg_eq.symm ▸ hi
      dsimp only [lhRunRectInput]; rw [hrun.hkeptE i hi']; exact run.rc.emb.he_lt i hi'
  }

/-- Encoding and boundary length bounds for both families from `LetterHandleStripHyp`. -/
theorem lhRunRect_stripBounds {idx : Lemma107Idx} {st : LetterHandleStripOut}
    {H : LetterHandlePre idx} (cc : LetterHandleCropCert H) {M_CI0 : List ℕ} {rem : ℕ}
    (hst : LetterHandleStripHyp (letterHandleStripInput cc M_CI0 rem) st) :
    let cr := letterHandleCropDet idx
    (∀ φ : Fin 2, (st.part φ).Q_orig.encode.length ≤ (cr.P_crop φ).encode.length) ∧
    (∀ φ : Fin 2, (st.part φ).XQ.length ≤ cr.ring.S_g.sites.length ∧
      (st.part φ).YQ.length ≤ cr.ring.S_g.sites.length) := by
  obtain ⟨_, _, _, _, _, _, hQ1_enc, hQ2_enc, _⟩ := hst.post.holds
  have hBF := lhRunRect_bandStripFacts cc hst
  refine ⟨fun φ => ?_, fun φ => ?_⟩
  · fin_cases φ
    · change st.st₁.Q_orig.encode.length ≤ ((letterHandleCropDet idx).P_crop 0).encode.length
      rw [cc.hP_crop_eq 0]; exact hQ1_enc
    · change st.st₂.Q_orig.encode.length ≤ ((letterHandleCropDet idx).P_crop 1).encode.length
      rw [cc.hP_crop_eq 1]; exact hQ2_enc
  · obtain ⟨sd, hsd⟩ := (hBF φ).strip
    constructor
    · change (lhRunRectInput idx st φ).sp.XQ.length ≤ (lhRunRectInput idx st φ).Sg.sites.length
      obtain ⟨r, hr⟩ := sd.hX'_seg
      rw [← hsd.hX]
      simpa [List.length_rotate] using hr.length_le
    · change (lhRunRectInput idx st φ).YQd.length ≤ (lhRunRectInput idx st φ).Sg.sites.length
      rw [← hsd.hY]
      rcases sd.hY'_seg with ⟨r, hr⟩ | ⟨r, hr⟩
      · simpa [List.length_rotate] using hr.length_le
      · simpa [List.length_rotate, List.length_reverse] using hr.length_le

end

end MinorDecomp
