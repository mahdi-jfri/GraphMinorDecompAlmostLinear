/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresFacts
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresPost
public import MinorDecomp.Nest.BandAlgoPlanarCertBand
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) of the Planar Picture Program: the Easy Facts (`BandAlgoPlanarRunSpheresBridge`)

The run calls stage (e) with the facts `LpRunSpheresRunPre C_strip I st surfCh`. Here we prove
three of the facts of `BandAlgoPlanarRunSpheresFacts` from them.

1. `lpRunSpheresOuterFact_holds`: the outer face of the refined band is a face of its map. The
   band certificate `planarRefBandDet_cert` writes the outer face as the image of a flag under
   an isomorphism of maps, so it is a flag.
2. `lpRunSpheresEndsFact_holds`: the ends `x1`, `xR`, `yR`, `y1` of the two openings are
   vertices. They are the ends of two paths of the strip, pushed into the graph of the input, and
   the strip post says that the paths are paths of the restricted graph.
3. `lpRunSpheresBandFact_holds`: the facts of the band outputs. They are lengths of masks, the
   ends of the edges, the number of cycles, the gap radial paths and the length of the selector.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall

/-! ## 1. The outer face -/

/-- The outer face of a band that has a certificate is a flag of its map. -/
private theorem outer_lt_of_cert {I : Lemma107PlanarInput} {st : PlanarStripOut}
    {cc : PlanarCropCert I} {rc2 : PlanarRectDet} {rb_det : PlanarRefBandDet}
    (bc : PlanarBandCertAt I st cc rc2 rb_det) : rb_det.outer_ref < rb_det.M_ref.F := by
  rw [← bc.houter_ref]
  exact (bc.φ_ref.e _).2

/-- **Fact 1.** The outer face of the refined band is a face of its map. -/
public theorem lpRunSpheresOuterFact_holds (C_strip : ℕ → ℕ) :
    LpRunSpheresOuterFact C_strip := by
  intro I st surfCh hpre
  obtain ⟨cc, srem, hst⟩ := hpre.hst
  obtain ⟨bc⟩ := planarRefBandDet_cert I hpre.hpre cc hst
  exact outer_lt_of_cert bc

/-! ## 2. The ends of the openings -/

/-- The last element of `a :: l` is in `a :: l`. -/
private theorem getLastD_mem_cons' (a : ℕ) (l : List ℕ) : l.getLastD a ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.getLastD_cons]
    exact List.mem_cons_of_mem a (ih b)

/-- The two ends of a nonempty path of the restricted graph, pushed into the graph of the input, are
vertices of that graph. -/
private theorem pushPath_ends_lt {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) {P : Path} (hne : P.verts ≠ [])
    (hlt : ∀ v ∈ P.verts, v < S_c.graph.n) :
    (emb.pushPath P).first < G.n ∧ (emb.pushPath P).last < G.n := by
  obtain ⟨v, vs, hv⟩ := List.exists_cons_of_ne_nil hne
  have hmem : ∀ u ∈ (emb.pushPath P).verts, u < G.n := by
    intro u hu
    simp only [SocietyEmbed.pushPath, List.mem_map] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    exact emb.hv_lt w (hlt w hw)
  have hcons : (emb.pushPath P).verts = emb.vEmb v :: vs.map emb.vEmb := by
    simp [SocietyEmbed.pushPath, hv]
  refine ⟨?_, ?_⟩
  · apply hmem
    simp only [Path.first, hcons, List.headD_cons]
    exact List.mem_cons_self
  · apply hmem
    simp only [Path.last, hcons, List.getLastD_cons]
    exact getLastD_mem_cons' _ _

/-- The ends of the openings are the ends of the paths `1` and `8n - 2` of the strip. -/
private theorem planarRect_ends (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut) :
    (planarRectDet I cr st).x1 = ((planarRectDet I cr st).rails_S.getD 1 ⟨[], []⟩).first ∧
    (planarRectDet I cr st).xR =
      ((planarRectDet I cr st).rails_S.getD (8 * I.n - 2) ⟨[], []⟩).first ∧
    (planarRectDet I cr st).yR =
      ((planarRectDet I cr st).rails_S.getD (8 * I.n - 2) ⟨[], []⟩).last ∧
    (planarRectDet I cr st).y1 = ((planarRectDet I cr st).rails_S.getD 1 ⟨[], []⟩).last :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Fact 5.** The ends of the two openings are vertices of the graph of the input. -/
public theorem lpRunSpheresEndsFact_holds (C_strip : ℕ → ℕ) :
    LpRunSpheresEndsFact C_strip := by
  intro I st surfCh hpre
  obtain ⟨cc, srem, hst⟩ := hpre.hst
  obtain ⟨_, st_drawn, _, _, _, hst_paths, _, _, _, _, _, hrails_S, _⟩ :=
    planarStrip_of_post cc hst
  have h8 := bandStep_8n_ge2 cc.hn
  -- The path `k`, pushed into the graph of the input, has both ends below `I.S.graph.n`.
  have hrail : ∀ k : Fin (8 * I.n),
      ((planarRectDet I (planarCropDet I) st).rails_S.getD k.1 ⟨[], []⟩).first < I.S.graph.n ∧
      ((planarRectDet I (planarCropDet I) st).rails_S.getD k.1 ⟨[], []⟩).last <
        I.S.graph.n := by
    intro k
    rw [← hrails_S k]
    exact pushPath_ends_lt cc.rc.emb (hst_paths k).1 (hst_paths k).2.2.2.1
  obtain ⟨hx1, hxR, hyR, hy1⟩ := planarRect_ends I (planarCropDet I) st
  have h1 := hrail ⟨1, by wr_omega⟩
  have hR := hrail ⟨8 * I.n - 2, by wr_omega⟩
  exact ⟨hx1 ▸ h1.1, hxR ▸ hR.1, hyR ▸ hR.2, hy1 ▸ h1.2⟩

/-! ## 3. The band outputs -/

/-- The selector list has one entry for each path of the strip. -/
private theorem planarRect_selAll_length (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut) : (planarRectDet I cr st).selAll.length = 8 * I.n := by
  unfold planarRectDet
  simp

/-- The facts of the cuts of one opening: the gap radial paths are radial paths of the input, and
their vertices are below the length of the three masks. -/
private theorem lpRunCuts_ok {I : Lemma107PlanarInput} (o : ℕ) (ho : o < 2)
    (hnG : (I.parts.getD (5 + o) []).length = I.nG ⟨o, ho⟩)
    (hgap : ∀ i (h : i < I.nG ⟨o, ho⟩),
      (I.parts.getD (5 + o) []).getD i 0 = (I.gap ⟨o, ho⟩ ⟨i, h⟩).1)
    (hP : ∀ a : Fin I.K, ∀ v ∈ (I.P a).verts, v < I.S.graph.n)
    (l1 l2 l3 : List ℕ) :
    (⟨I, o, markListMask I.S.graph.n l1, markListMask I.S.graph.n l2,
      markListMask I.S.graph.n l3⟩ : LpRunCutsIn).Ok := by
  refine ⟨ho, fun k hk => ?_, fun k hk v hv => ?_⟩
  · simp only [LpRunCutsIn.nG] at hk
    rw [hnG] at hk
    simp only [LpRunCutsIn.step, LpRunCutIn.gIdx]
    rw [hgap k hk]
    exact (I.gap ⟨o, ho⟩ ⟨k, hk⟩).2
  · simp only [LpRunCutsIn.nG] at hk
    rw [hnG] at hk
    simp only [LpRunCutsIn.step, LpRunCutIn.ray, LpRunCutIn.gIdx] at hv
    rw [hgap k hk] at hv
    unfold lpRunRay at hv
    rw [dite_eq_left (I.gap ⟨o, ho⟩ ⟨k, hk⟩).2] at hv
    have hvn := hP _ v hv
    simp only [markListMask_length]
    exact ⟨hvn, hvn, hvn⟩

/-- **Fact 4.** The facts of the band outputs. -/
public theorem lpRunSpheresBandFact_holds (C_strip : ℕ → ℕ) :
    LpRunSpheresBandFact C_strip := by
  intro I st surfCh hpre
  obtain ⟨cc, srem, hst⟩ := hpre.hst
  have ⟨_, hn10, hS_valid, _, _, _, _, hP, _⟩ := hpre.hpre
  have hP_verts : ∀ a : Fin I.K, ∀ v ∈ (I.P a).verts, v < I.S.graph.n := fun a v hv =>
    (hP.1 a).1.1.2.2.2.1 v hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hzMask_len, _⟩ := planarStrip_of_post cc hst
  obtain ⟨bc⟩ := planarRefBandDet_cert I hpre.hpre cc hst
  obtain ⟨hD1, hD2, _, _⟩ := lpRunCyc_lengths I (planarCropDet I)
    (planarRectDet I (planarCropDet I) st)
    (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))
  obtain ⟨hnG0, hnG1⟩ := lpRunIn_parts_nG I
  refine ⟨⟨fun e => hS_valid.1 _ (List.getElem_mem _), cc.hvMask_len, hzMask_len,
    bc.rcert.hrectVMask_len, cc.heMask_len, bc.rcert.hrectEMask_len⟩, ?_, ?_,
    lpRunCuts_ok 0 (by decide) hnG0 (lpRunIn_gap0 I) hP_verts _ _ _,
    lpRunCuts_ok 1 (by decide) hnG1 (lpRunIn_gap1 I) hP_verts _ _ _, ?_⟩
  · simp only [lpRunBandData, LpRunBandIn.top, List.length_map, hD1]
    wr_omega
  · simp only [lpRunBandData, LpRunBandIn.top, List.length_map, hD2]
    wr_omega
  · simp only [lpRunBandData, planarRect_selAll_length]
    wr_omega

end MinorDecomp
