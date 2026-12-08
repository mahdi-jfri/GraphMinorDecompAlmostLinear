/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarCertCrop
public import MinorDecomp.Nest.BandAlgoLetterHandleCertStrip
import all MinorDecomp.Nest.CropFamily
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Strip Certification for Planar Lemma 10.7 (`BandAlgoPlanarCertStrip`)

From a Stage 1 certificate `cc : PlanarCropCert I` and a strip output `st : PlanarStripOut`
meeting `PlanarStripPost (planarStripInput cc rem) st`, builds `(sel, st_drawn)` via
`drawnIsolatedStrip_of_hit` and `matchSurvivingStripPaths`, matching every strip hypothesis of
`PlanarGiven.ofChoices_detSkel` and aligning `rails_g`, `rails_S`, `selAll`, and `zMask` with
`planarRectDet I (planarCropDet I) st`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-- The `StripCutsSingleInput` built from a Stage 1 certificate `cc : PlanarCropCert I`. -/
noncomputable def planarStripInput {I : Lemma107PlanarInput} (cc : PlanarCropCert I)
    (guards : Transaction) (M_CI0 : List ℕ) (rem : ℕ) : StripCutsSingleInput where
  S := cc.rc.S_g
  R := cc.rc.R_g
  T := cc.rc.T_g
  hR := cc.rc.hR_g
  arcChoice := cc.rc.arcChoice_g
  p := I.p
  nTarget := 8 * I.n
  C := fun j : Fin (Wall.lemma106L I.p) =>
    cc.rc.C_sub ⟨I.c + 1 + j.1, by have := j.2; dsimp; wr_omega⟩
  hN := cc.hN_off
  P := planarCropTx cc.rc cc.bRay
  X := planarCropBankXSub cc.hn cc.hr cc.rc cc.bRay
  Y := planarCropBankYSub cc.hn cc.hr cc.rc cc.bRay
  D := OrthTransData.build cc.rc.T_g cc.rc.hS_g cc.rc.hR_g cc.rc.hCyl_g cc.rc.arcChoice_g
    _ _ cc.hOT
  guards := guards
  M_CI0 := M_CI0
  rem := rem

theorem planarStripInput_S {I : Lemma107PlanarInput} (cc : PlanarCropCert I)
    (guards : Transaction) (M_CI0 : List ℕ) (rem : ℕ) :
    (planarStripInput cc guards M_CI0 rem).S = cc.rc.S_g := by rfl

/-- Extract the unconditional fields (`rails_g`, `rails_S`, `selAll`, `zMask`) of `planarRectDet`. -/
private lemma planarRectDet_basic (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut) :
    let Sg := cr.S_g
    let Z_g := stripZ Sg st.M_Z
    let dOrig := delEdgeOrig Sg.graph Z_g
    let orientRail (P : Path) : Path :=
      let P_fix : Path := ⟨P.verts, P.edges.map fun e => dOrig.getD (delEdgeNewId Sg.graph Z_g e) 0⟩
      if P_fix.first ∈ st.XQ then P_fix else P_fix.reverse
    let rails_g := (List.range (8 * I.n)).map fun k => orientRail (st.Q_orig.paths.getD k ⟨[], []⟩)
    (planarRectDet I cr st).rails_g = rails_g ∧
    (planarRectDet I cr st).rails_S = (rails_g.map fun P =>
      ⟨P.verts.map (fun u => cr.keptV.getD u 0), P.edges.map (fun e => cr.keptE.getD e 0)⟩) ∧
    (planarRectDet I cr st).selAll = (rails_g.map fun P => (cr.P_crop.paths.map Path.first).idxOf P.first) ∧
    (planarRectDet I cr st).zMask = markListMask I.S.graph.n
      ((ascCompactList Sg.graph.n st.M_Z).map fun u => cr.keptV.getD u 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The `orientRail` function in `planarRectDet` equals `stripRail` on `canonicalLiftTx`. -/
private theorem orientRail_eq_stripRail (G : Graph) (Z : Finset ℕ)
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

/-- Align `rails_g`, `rails_S`, `selAll`, and `zMask` of `planarRectDet` with `st_drawn` and `sel`. -/
private theorem planarStrip_det_align {I : Lemma107PlanarInput} (cc : PlanarCropCert I)
    {st : PlanarStripOut} (hQorig_len : st.Q_orig.paths.length = 8 * I.n)
    (sel : Fin (8 * I.n) → Fin I.r)
    (st_drawn : DrawnIsolatedStrip cc.rc.S_g (stripZ cc.rc.S_g st.M_Z) (8 * I.n) (bandStep_8n_ge2 cc.hn))
    (hrail : ∀ k : Fin (8 * I.n), st_drawn.rails k =
      stripRail cc.rc.S_g.graph (stripZ cc.rc.S_g st.M_Z)
        (canonicalLiftTx cc.rc.S_g.graph (stripZ cc.rc.S_g st.M_Z) st.Q_orig) st.XQ k.1)
    (hpaths : ∀ k : Fin (8 * I.n),
      (st_drawn.rails k).IsPathIn cc.rc.S_g.graph {v | v < cc.rc.S_g.graph.n} {e | e < cc.rc.S_g.graph.m})
    (hPlen : (planarCropDet I).P_crop.paths.length = I.r)
    (hfirst : ∀ k : Fin (8 * I.n),
      (st_drawn.rails k).first = ((planarCropDet I).P_crop.paths[(sel k).1]'(hPlen.symm ▸ (sel k).2)).first) :
    let cr := planarCropDet I
    let rc2 := planarRectDet I cr st
    let Z_g := stripZ cc.rc.S_g st.M_Z
    (∀ k : Fin (8 * I.n), st_drawn.rails k = rc2.rails_g.getD k.1 ⟨[], []⟩) ∧
    (∀ k : Fin (8 * I.n), cc.rc.emb.pushPath (st_drawn.rails k) = rc2.rails_S.getD k.1 ⟨[], []⟩) ∧
    (∀ k : Fin (8 * I.n), rc2.selAll.getD k.1 0 = (sel k).1) ∧
    rc2.zMask.length = I.S.graph.n ∧
    (∀ v < I.S.graph.n, rc2.zMask.getD v 0 ≠ 0 ↔ v ∈ Z_g.image cc.rc.emb.vEmb) := by
  intro cr rc2 Z_g
  obtain ⟨hrc_rg, hrc_rS, hrc_sel, hrc_zm⟩ := planarRectDet_basic I cr st
  have hrc_rg' : rc2.rails_g = _ := hrc_rg
  have hrc_rS' : rc2.rails_S = _ := hrc_rS
  have hrc_sel' : rc2.selAll = _ := hrc_sel
  have hrc_zm' : rc2.zMask = _ := hrc_zm
  have hrails_g : ∀ k : Fin (8 * I.n), st_drawn.rails k = rc2.rails_g.getD k.1 ⟨[], []⟩ := fun k => by
    rw [hrail k]
    have hlt : k.1 < rc2.rails_g.length := by rw [hrc_rg']; simp [k.2]
    rw [List.getD_eq_getElem _ _ hlt]
    have hget : rc2.rails_g[k.1]'hlt =
        (let P := st.Q_orig.paths.getD k.1 ⟨[], []⟩
         let P_fix : Path := ⟨P.verts, P.edges.map fun e =>
           (delEdgeOrig cr.S_g.graph (stripZ cr.S_g st.M_Z)).getD (delEdgeNewId cr.S_g.graph (stripZ cr.S_g st.M_Z) e) 0⟩
         if P_fix.first ∈ st.XQ then P_fix else P_fix.reverse) := by
      simp only [hrc_rg', List.getElem_map, List.getElem_range]
    rw [hget]
    have hSg : cr.S_g = cc.rc.S_g := cc.hS_g_eq
    have hkQ : k.1 < st.Q_orig.paths.length := hQorig_len.symm ▸ k.2
    rw [hSg]
    exact (orientRail_eq_stripRail cc.rc.S_g.graph Z_g st.Q_orig st.XQ hkQ).symm
  have hrails_S : ∀ k : Fin (8 * I.n),
      cc.rc.emb.pushPath (st_drawn.rails k) = rc2.rails_S.getD k.1 ⟨[], []⟩ := fun k => by
    have hlt : k.1 < rc2.rails_S.length := by rw [hrc_rS']; simp [k.2]
    have hltg : k.1 < rc2.rails_g.length := by rw [hrc_rg']; simp [k.2]
    have hget : rc2.rails_S.getD k.1 ⟨[], []⟩ =
        ⟨(rc2.rails_g.getD k.1 ⟨[], []⟩).verts.map (fun u => cr.keptV.getD u 0),
         (rc2.rails_g.getD k.1 ⟨[], []⟩).edges.map (fun e => cr.keptE.getD e 0)⟩ := by
      rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hltg]
      simp only [hrc_rS', hrc_rg', List.getElem_map, List.getElem_range]
    rw [hget, ← hrails_g k]
    unfold SocietyEmbed.pushPath
    congr 1
    · apply List.map_congr_left; intro u hu
      exact (cc.hkeptV_getD u ((hpaths k).2.2.2.1 u hu)).symm
    · apply List.map_congr_left; intro e he
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he
      exact (cc.hkeptE_getD _ ((hpaths k).2.2.2.2 ⟨t, ht⟩).1).symm
  have hselAll : ∀ k : Fin (8 * I.n), rc2.selAll.getD k.1 0 = (sel k).1 := fun k => by
    have hlt : k.1 < rc2.selAll.length := by rw [hrc_sel']; simp [k.2]
    have hltg : k.1 < rc2.rails_g.length := by rw [hrc_rg']; simp [k.2]
    have hget : rc2.selAll.getD k.1 0 =
        (cr.P_crop.paths.map Path.first).idxOf (rc2.rails_g.getD k.1 ⟨[], []⟩).first := by
      rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hltg]
      simp only [hrc_sel', hrc_rg', List.getElem_map, List.getElem_range]
    rw [hget, ← hrails_g k]
    have hfirst_eq : (st_drawn.rails k).first =
        (cr.P_crop.paths.map Path.first)[(sel k).1]'(by rw [List.length_map, hPlen]; exact (sel k).2) := by
      rw [List.getElem_map]; exact hfirst k
    have hnd_first : (cr.P_crop.paths.map Path.first).Nodup := by
      have hXnd : (planarCropBankXSub cc.hn cc.hr cc.rc cc.bRay).Nodup :=
        isSegmentList_nodup cc.rc.hS_g.2.1 cc.hOT.1.2.2.1
      have hsub := cc.hP_Xsub.nodup hXnd
      have hof : (List.ofFn fun i : Fin (planarCropTx cc.rc cc.bRay).paths.length =>
          (planarCropTx cc.rc cc.bRay).paths[i].first) =
          (planarCropTx cc.rc cc.bRay).paths.map Path.first := by
        apply List.ext_getElem (by simp); intro i hi _; simp
      have hP : cr.P_crop = planarCropTx cc.rc cc.bRay := cc.hP_crop_eq
      rw [hP, ← hof]
      exact hsub
    rw [hfirst_eq, List.Nodup.idxOf_getElem hnd_first]
  have hzMask_len : rc2.zMask.length = I.S.graph.n := by
    rw [hrc_zm']; exact markListMask_length I.S.graph.n _
  have hzMask_iff : ∀ v < I.S.graph.n, rc2.zMask.getD v 0 ≠ 0 ↔ v ∈ Z_g.image cc.rc.emb.vEmb := by
    intro v hv
    rw [hrc_zm', markListMask_getD_ne_zero I.S.graph.n _ hv, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [cc.hS_g_eq] at hu
      have hu_lt : u < cc.rc.S_g.graph.n := ((mem_ascCompactList _ _ _).mp hu).1
      have hu_nz : st.M_Z.getD u 0 ≠ 0 := ((mem_ascCompactList _ _ _).mp hu).2
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hu_nz⟩, (cc.hkeptV_getD u hu_lt).symm⟩
    · rintro ⟨u, huZ, rfl⟩
      have hu_lt := Finset.mem_range.mp (Finset.mem_filter.mp huZ).1
      have hu_nz := (Finset.mem_filter.mp huZ).2
      refine ⟨u, ?_, cc.hkeptV_getD u hu_lt⟩
      rw [cc.hS_g_eq]
      exact (mem_ascCompactList _ _ _).mpr ⟨hu_lt, hu_nz⟩
  exact ⟨hrails_g, hrails_S, hselAll, hzMask_len, hzMask_iff⟩

/-- Generic strip-post extraction on an abstract `x : StripCutsSingleInput`, mirroring
`letterHandleStripPost_of_hit` so the kernel never reduces `planarStripInput` inside the proof. -/
private theorem planarStrip_of_hit_aux (x : StripCutsSingleInput) (hS : x.S.IsValid)
    (hOT : IsOrthogonalPlanarTransaction x.T x.hR x.arcChoice (by simp [lemma106L]) x.hN x.P x.X x.Y)
    (hP_last : ∀ i : Fin x.P.paths.length, x.P.paths[i].last ∈ x.Y)
    (hP_Xsub : (List.ofFn fun i : Fin x.P.paths.length => x.P.paths[i].first).Sublist x.X)
    {st : PlanarStripOut} (hst : PlanarStripPost x st) (hn : 2 ≤ x.nTarget) :
    let Z_g := stripZ x.S st.M_Z
    let r_pen : Fin (lemma106L x.p) := ⟨x.p + 17, by simp [lemma106L]⟩
    ∃ (sel0 : Fin x.nTarget → Fin x.P.paths.length)
      (st_drawn : DrawnIsolatedStrip x.S Z_g x.nTarget hn),
      Z_g.card ≤ lemma106A x.p ∧
      (∀ z ∈ Z_g, z < x.S.graph.n ∧ z ∉ x.S.sites ∧ z ∉ (x.C r_pen).verts ∧
        z ∉ (x.T.outerSubgraph x.arcChoice
          (x.T.fullTrace x.hR (x.hN.grounded r_pen) (x.hN.avoids_center r_pen))).verts) ∧
      StrictMono sel0 ∧
      st.Q_orig.paths.length = x.nTarget ∧
      (∀ k : Fin x.nTarget, st_drawn.rails k = stripRail x.S.graph Z_g
        (canonicalLiftTx x.S.graph Z_g st.Q_orig) st.XQ k.1) ∧
      (∀ k : Fin x.nTarget,
        (st_drawn.rails k).IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m}) ∧
      (∀ k : Fin x.nTarget,
        (st_drawn.rails k).verts = x.P.paths[sel0 k].verts ∧
        (st_drawn.rails k).first = x.P.paths[sel0 k].first ∧
        (st_drawn.rails k).last = x.P.paths[sel0 k].last) ∧
      st_drawn.X'.Sublist x.X ∧ st_drawn.Y'.Sublist x.Y ∧
      (∀ gd ∈ x.guards.paths, Disjoint {v | v ∈ gd.verts} st_drawn.V_st) ∧
      st_drawn.X' = st.XQ ∧ st_drawn.Y' = st.YQ ∧
      (∀ v, v ∈ st_drawn.V_st ↔ v < x.S.graph.n ∧ st.M_V.getD v 0 ≠ 0) ∧
      st_drawn.E_st = {e | e < x.S.graph.m ∧ st.M_E.getD e 0 ≠ 0} ∧
      st_drawn.R_st = liftRendition (subOrigV x.S.graph.n (markPred st.M_V))
        (maskOrigE x.S.graph st.M_E) st.R_st ∧
      (∀ k : Fin x.nTarget, ∀ v ∈ (st_drawn.rails k).inner, v ∉ x.S.sites) ∧
      (∀ a b : Fin x.nTarget, a ≠ b →
        Disjoint {v | v ∈ (st_drawn.rails a).verts} {v | v ∈ (st_drawn.rails b).verts}) := by
  classical
  intro Z_g r_pen
  obtain ⟨hpost, -, -, hMV_iff, hME_iff, -, -, hRrend, hRord⟩ := hst
  obtain ⟨-, -, hZcard, hZmiss, hQorig_len, -, -, hQlen, hQorig, hXQ, hYQ, htrim,
    hPl, hIso, hFlat, hgd_disj⟩ := hpost.holds
  have hZ : ∀ z ∈ Z_g, z < x.S.graph.n ∧ z ∉ x.S.sites := fun z hz =>
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp hz).1, (hZmiss z hz).1⟩
  obtain ⟨st_drawn, hrail, hX, hY, hV, hE, hR, hpaths, hverts⟩ :=
    drawnIsolatedStrip_of_hit hS Z_g hZ hn hQlen hPl hIso hFlat htrim hME_iff hRrend hRord
  have horig : ∀ i : Fin x.nTarget, ∃ p₀ ∈ x.P.paths,
      (st_drawn.rails i).verts = p₀.verts ∨ (st_drawn.rails i).verts = p₀.verts.reverse := by
    intro i
    have hiQ : i.1 < (canonicalLiftTx x.S.graph Z_g st.Q_orig).paths.length :=
      lt_of_lt_of_eq i.2 hQlen.symm
    obtain ⟨p₀, hp₀, hv0⟩ := hQorig _ (List.getElem_mem hiQ)
    refine ⟨p₀, hp₀, ?_⟩
    rcases hverts i with h1 | h1 <;> rcases hv0 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
    · exact Or.inr (h1.trans (congrArg List.reverse h2))
    · exact Or.inl (h1.trans ((congrArg List.reverse h2).trans (List.reverse_reverse _)))
  obtain ⟨sel0, hmono0, hends0⟩ := matchSurvivingStripPaths hn
    (isSegmentList_nodup hS.2.1 hOT.1.2.2.1) hOT.1.2.2.2.2.1
    (fun i => (hOT.1.1.1 _ (List.getElem_mem i.2)).1.1) hP_last hP_Xsub st_drawn
    (hX ▸ hXQ) horig
  have hV_iff : ∀ v, v ∈ st_drawn.V_st ↔ v < x.S.graph.n ∧ st.M_V.getD v 0 ≠ 0 := fun v => by
    constructor
    · intro hv
      have hlt : v < x.S.graph.n := (st_drawn.hV_sub hv).1
      exact ⟨hlt, (hMV_iff v hlt).mpr (hV ▸ hv)⟩
    · rintro ⟨hlt, hm⟩
      exact hV.symm ▸ (hMV_iff v hlt).mp hm
  have hproper : ∀ k : Fin x.nTarget, ∀ v ∈ (st_drawn.rails k).inner, v ∉ x.S.sites := by
    intro k v hv
    have hpi : (st_drawn.rails k).inner = x.P.paths[sel0 k].inner := by
      unfold Path.inner; rw [(hends0 k).1]
    rw [hpi] at hv
    exact (hOT.1.1.1 _ (List.getElem_mem (sel0 k).2)).2 v hv
  have hdisj : ∀ a b : Fin x.nTarget, a ≠ b →
      Disjoint {v | v ∈ (st_drawn.rails a).verts} {v | v ∈ (st_drawn.rails b).verts} := by
    intro a b hab
    rw [Set.disjoint_left]; intro v hva hvb
    rw [(hends0 a).1] at hva; rw [(hends0 b).1] at hvb
    exact hOT.1.1.2.1 (sel0 a) (sel0 b) (fun h => hab (hmono0.injective h)) v hva hvb
  exact ⟨sel0, st_drawn, hZcard, fun z hz => ⟨(hZ z hz).1, hZmiss z hz⟩,
    hmono0, hQorig_len, hrail, hpaths, hends0, hX ▸ hXQ, hY ▸ hYQ,
    fun gd hgd => hV ▸ hgd_disj gd hgd, hX, hY, hV_iff, hE, hR, hproper, hdisj⟩

set_option maxHeartbeats 200000 in
/-- **Strip certification from `PlanarStripPost`:** given a Stage 1 certificate `cc` and a strip
output `st` satisfying `PlanarStripPost (planarStripInput cc rem) st`, builds `(sel, st_drawn)`
meeting every strip hypothesis of `PlanarGiven.ofChoices_detSkel` and matching `rails_g`,
`rails_S`, `selAll`, and `zMask` of `planarRectDet I (planarCropDet I) st`. -/
theorem planarStrip_of_post {I : Lemma107PlanarInput} (cc : PlanarCropCert I)
    {rem : ℕ} {st : PlanarStripOut}
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) st) :
    let cr := planarCropDet I
    let rc2 := planarRectDet I cr st
    let Z_g := stripZ cc.rc.S_g st.M_Z
    ∃ (sel : Fin (8 * I.n) → Fin I.r)
      (st_drawn : DrawnIsolatedStrip cc.rc.S_g Z_g (8 * I.n) (bandStep_8n_ge2 cc.hn)),
      Z_g.card ≤ Wall.lemma106A I.p ∧
      (∀ z ∈ Z_g, z < cc.rc.S_g.graph.n ∧ z ∉ cc.rc.S_g.sites ∧
        z ∉ (cc.rc.C_sub ⟨I.c + 1 + (I.p + 17), by simp [Wall.lemma106L]; wr_omega⟩).verts ∧
        z ∉ (cc.rc.T_g.outerSubgraph cc.rc.arcChoice_g
          (cc.rc.T_g.fullTrace cc.rc.hR_g
            (cc.rc.hN_g.grounded ⟨I.c + 1 + (I.p + 17), by simp [Wall.lemma106L]; wr_omega⟩)
            (cc.rc.hN_g.avoids_center ⟨I.c + 1 + (I.p + 17), by simp [Wall.lemma106L]; wr_omega⟩))).verts) ∧
      StrictMono sel ∧
      (∀ k : Fin (8 * I.n),
        (st_drawn.rails k).IsPathIn cc.rc.S_g.graph {v | v < cc.rc.S_g.graph.n} {e | e < cc.rc.S_g.graph.m}) ∧
      (∀ k : Fin (8 * I.n),
        let q := letterPath I.L I.r 0 (sel k).1
        let bX := cc.bRay (I.blk ⟨(sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
        let bY := cc.bRay (I.blk ⟨2 * I.r - 1 - (sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
        let P_sub_k := pullPath cc.rc.vInv cc.rc.eInv (q.subpath bX (q.verts.length - 1 - bY))
        (st_drawn.rails k).verts = P_sub_k.verts ∧
        (st_drawn.rails k).first = P_sub_k.first ∧
        (st_drawn.rails k).last = P_sub_k.last) ∧
      st_drawn.X'.Sublist ((planarCropBankX (lemma107Planar_r_pos cc.hn cc.hr) I.P I.blk cc.rc.Ω_g cc.bRay).map cc.rc.vInv) ∧
      st_drawn.Y'.Sublist ((planarCropBankY (lemma107Planar_r_pos cc.hn cc.hr) I.P I.blk cc.rc.Ω_g cc.bRay).map cc.rc.vInv) ∧
      (∀ j : Fin I.Gd.length, ∀ a b : Fin I.K,
        (I.Gd[j]).first = (I.P a).first → (I.Gd[j]).last = (I.P b).first →
        ∀ u ∈ (pullPath cc.rc.vInv cc.rc.eInv
          ((I.Gd[j]).subpath (cc.bRay a) ((I.Gd[j]).verts.length - 1 - cc.bRay b))).verts,
          u ∉ st_drawn.V_st) ∧
      (∀ k : Fin (8 * I.n), st_drawn.rails k = rc2.rails_g.getD k.1 ⟨[], []⟩) ∧
      (∀ k : Fin (8 * I.n), cc.rc.emb.pushPath (st_drawn.rails k) = rc2.rails_S.getD k.1 ⟨[], []⟩) ∧
      (∀ k : Fin (8 * I.n), rc2.selAll.getD k.1 0 = (sel k).1) ∧
      rc2.zMask.length = I.S.graph.n ∧
      (∀ v < I.S.graph.n, rc2.zMask.getD v 0 ≠ 0 ↔ v ∈ Z_g.image cc.rc.emb.vEmb) ∧
      st_drawn.X' = st.XQ ∧ st_drawn.Y' = st.YQ ∧
      (∀ v, v ∈ st_drawn.V_st ↔ v < cc.rc.S_g.graph.n ∧ st.M_V.getD v 0 ≠ 0) ∧
      st_drawn.E_st = {e | e < cc.rc.S_g.graph.m ∧ st.M_E.getD e 0 ≠ 0} ∧
      st_drawn.R_st = liftRendition (subOrigV cc.rc.S_g.graph.n (markPred st.M_V))
        (maskOrigE cc.rc.S_g.graph st.M_E) st.R_st ∧
      (∀ k : Fin (8 * I.n), ∀ v ∈ (st_drawn.rails k).inner, v ∉ cc.rc.S_g.sites) ∧
      (∀ a b : Fin (8 * I.n), a ≠ b →
        Disjoint {v | v ∈ (st_drawn.rails a).verts} {v | v ∈ (st_drawn.rails b).verts}) := by
  intro cr rc2 Z_g
  obtain ⟨sel0, st_drawn, hZcard, hZmiss, hmono0, hQorig_len, hrail, hpaths, hends0,
    hXsub, hYsub, hgd_disj, hX, hY, hV_iff, hE, hR, hproper, hdisj⟩ :=
    planarStrip_of_hit_aux (planarStripInput cc cr.Gd_crop cr.mCI0 rem) cc.rc.hS_g cc.hOT
      cc.hP_last cc.hP_Xsub hst (bandStep_8n_ge2 cc.hn)
  have hPlen_tx : (planarCropTx cc.rc cc.bRay).paths.length = I.r := by simp [planarCropTx]
  have hPlen : cr.P_crop.paths.length = I.r := by
    change (planarCropDet I).P_crop.paths.length = I.r
    rw [cc.hP_crop_eq]; exact hPlen_tx
  let sel : Fin (8 * I.n) → Fin I.r := fun k => ⟨(sel0 k).1, hPlen_tx ▸ (sel0 k).2⟩
  have hP_get : ∀ i : Fin I.r,
      (planarCropTx cc.rc cc.bRay).paths[i.1]'(hPlen_tx.symm ▸ i.2) =
        pullPath cc.rc.vInv cc.rc.eInv ((letterPath I.L I.r 0 i.1).subpath
          (cc.bRay (I.blk ⟨i.1, by simp [BandKind.blocks]; wr_omega⟩))
          ((letterPath I.L I.r 0 i.1).verts.length - 1 -
            cc.bRay (I.blk ⟨2 * I.r - 1 - i.1, by simp [BandKind.blocks]; wr_omega⟩))) := fun i => by
    simp [planarCropTx]
  have hst_orig : ∀ k : Fin (8 * I.n),
      let q := letterPath I.L I.r 0 (sel k).1
      let bX := cc.bRay (I.blk ⟨(sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
      let bY := cc.bRay (I.blk ⟨2 * I.r - 1 - (sel k).1, by simp [BandKind.blocks]; have := (sel k).2; wr_omega⟩)
      let P_sub_k := pullPath cc.rc.vInv cc.rc.eInv (q.subpath bX (q.verts.length - 1 - bY))
      (st_drawn.rails k).verts = P_sub_k.verts ∧
      (st_drawn.rails k).first = P_sub_k.first ∧
      (st_drawn.rails k).last = P_sub_k.last := fun k => by
    have he : (st_drawn.rails k).verts = (planarCropTx cc.rc cc.bRay).paths[sel0 k].verts ∧
        (st_drawn.rails k).first = (planarCropTx cc.rc cc.bRay).paths[sel0 k].first ∧
        (st_drawn.rails k).last = (planarCropTx cc.rc cc.bRay).paths[sel0 k].last := hends0 k
    have hp := hP_get (sel k)
    have hpeq : (planarCropTx cc.rc cc.bRay).paths[sel0 k] =
        (planarCropTx cc.rc cc.bRay).paths[(sel k).1]'(hPlen_tx.symm ▸ (sel k).2) := rfl
    rw [hpeq, hp] at he
    exact he
  have hfirst_cr : ∀ k : Fin (8 * I.n),
      (st_drawn.rails k).first = ((planarCropDet I).P_crop.paths[(sel k).1]'(hPlen.symm ▸ (sel k).2)).first := by
    intro k
    have h1 := (hends0 k).2.1
    have h2 : (planarCropDet I).P_crop.paths[(sel k).1]'(hPlen.symm ▸ (sel k).2) =
        (planarCropTx cc.rc cc.bRay).paths[sel0 k] := by
      simp only [cc.hP_crop_eq]; rfl
    rw [h2]; exact h1
  obtain ⟨hrails_g, hrails_S, hselAll, hzMask_len, hzMask_iff⟩ :=
    planarStrip_det_align cc hQorig_len sel st_drawn hrail hpaths hPlen hfirst_cr
  refine ⟨sel, st_drawn, hZcard, hZmiss, fun a b hab => hmono0 hab, hpaths, hst_orig,
    hXsub, hYsub, ?_,
    hrails_g, hrails_S, hselAll, hzMask_len, hzMask_iff, hX, hY, hV_iff, hE, hR, hproper, hdisj⟩
  intro j a b hfa hlb u hu huV
  have hmem_gd : cr.Gd_crop.paths[j.1]'(cc.hGd_crop_len.symm ▸ j.2) ∈ cr.Gd_crop.paths :=
    List.getElem_mem _
  have hdisj := hgd_disj _ hmem_gd
  rw [cc.hGd_crop_get j a b hfa hlb] at hdisj
  exact Set.disjoint_left.mp hdisj hu huV

end

end MinorDecomp
