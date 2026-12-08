/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossCertCrop
public import MinorDecomp.Nest.BandAlgoLetterHandleStrip
import all MinorDecomp.Nest.BandAlgoLetterHandleStrip
import all MinorDecomp.Wall.StripCutsTrim
public import MinorDecomp.Wall.StripCutsCrosscapAlgo
import all MinorDecomp.Nest.CropFamily
import all MinorDecomp.Nest.Lemma107LetterCrop
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 2a Certification for Crosscap Lemma 10.7 (`BandAlgoLetterCrossCertStrip`)

Builds the `StripCutsCrosscapInput` instance for the Stage 1 restricted society, proves its
`StripCutsCrosscapPre` precondition, and certifies Stage 2a (`letterCrossStrip_cert`) using
`BandAlgoLetterHandleStrip.drawnIsolatedStrip_of_hit` and `StripBanksTrimmed`: from the
postcondition of `stripCutsCrosscapSpec`, `flatBlockHitOut`, and `StripBanksTrimmed`, constructs
`ext : LetterCrossExtract` whose strip, paths, selection indices, and lifted deletions match
`letterCrossRectDet`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

public section

/-- The `StripCutsCrosscapInput` built from a certified Stage 1 restriction `cc`. -/
noncomputable def letterCrossStripInput (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (rem : ℕ) : StripCutsCrosscapInput where
  S := cc.rc.S_g
  R := cc.rc.R_g
  T := cc.rc.T_g
  hR := cc.rc.hR_g
  arcChoice := cc.rc.arcChoice_g
  p := idx.p
  nTarget := 8 * idx.n
  C := letterBandRings hn hc_room cc.rc
  hN := letterBandRings_isNest hn hc_room cc.rc
  P := letterCropTx cc.rc (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩) cc.bX0 cc.bY0
  X := cc.lcr.X_g.map cc.rc.vInv
  Y := cc.lcr.Y_g.map cc.rc.vInv
  guards := ⟨[]⟩
  M_CI0 := (letterCrossCropDet idx).mCI0
  rem := rem

/-- The Stage 1 restricted input satisfies `StripCutsCrosscapPre`. -/
theorem letterCrossStripInput_pre (idx : Lemma107Idx)
    (hpre : Lemma107Pre wallBandStepD idx)
    (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (rem : ℕ) :
    StripCutsCrosscapPre (letterCrossStripInput idx hn hs hc_room hK cc rem) := by
  obtain ⟨hp5, _, hS, hnoKp, _, _, _, _, _, hr, _, _, _, _⟩ := hpre
  refine ⟨⟨cc.rc.hS_g, cc.rc.hCyl_g, hp5, bandStep_8n_ge2 hn, cc.lcr.hOT, ?_, ?_,
    fun _ h => by simp [letterCrossStripInput] at h,
    fun i => by simp [letterCrossStripInput] at i; exact i.elim0,
    fun _ h => by simp [letterCrossStripInput] at h,
    fun _ h => by simp [letterCrossStripInput] at h,
    cc.hmCI0_len, fun u hu => ?_⟩⟩
  · dsimp only [letterCrossStripInput]
    rw [letterCropTx_length]
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L idx.p
    have hmul : 8 * Wall.lemma106A idx.p * idx.n ≤ wallBandStepD idx.p * idx.n :=
      Nat.mul_le_mul_right idx.n h1
    rw [Nat.mul_left_comm, ← Nat.mul_assoc]
    wr_omega
  · intro hm
    exact hnoKp (societyEmbed_hasMinor cc.rc.emb (completeGraph_eq_wall idx.p ▸ hm))
  · exact (cc.hmCI0_iff u hu).trans Iff.rfl

/-- Decoded strip postcondition supplied by `stripCutsCrosscapSpec` together with
`flatBlockHitOut` on `letterCrossStripInput`. -/
structure LetterCrossStripValid (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut) : Prop where
  post : StripCutsCrosscapPost (letterCrossStripInput idx hn hs hc_room hK cc 0)
    st.M_Z st.Q_orig st.XQ st.YQ
  hMV_len : st.M_V.length = cc.rc.S_g.graph.n
  hME_len : st.M_E.length = cc.rc.S_g.graph.m
  hMV_iff :
    let Z : Finset ℕ := (Finset.range cc.rc.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety cc.rc.S_g Z
    let Q := canonicalLiftTx cc.rc.S_g.graph Z st.Q_orig
    ∀ v < cc.rc.S_g.graph.n,
      st.M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q st.XQ st.YQ.reverse).verts
  hME_iff :
    let Z : Finset ℕ := (Finset.range cc.rc.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety cc.rc.S_g Z
    let Q := canonicalLiftTx cc.rc.S_g.graph Z st.Q_orig
    ∀ e < cc.rc.S_g.graph.m,
      st.M_E.getD e 0 ≠ 0 ↔
        ∃ (_ : edgeMissesZ cc.rc.S_g.graph Z e = true),
          delEdgeNewId cc.rc.S_g.graph Z e ∈ (stripSubgraph SZ Q st.XQ st.YQ.reverse).edges
  hR_rend : st.R_st.IsRendition
    (stripRenumberedSociety cc.rc.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse)
  hR_ord : st.R_st.IsOrdinary
  hR_lift_rend :
    let Z : Finset ℕ := (Finset.range cc.rc.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety cc.rc.S_g Z
    let Q := canonicalLiftTx cc.rc.S_g.graph Z st.Q_orig
    let origV := subOrigV cc.rc.S_g.graph.n (markPred st.M_V)
    let origE := maskOrigE cc.rc.S_g.graph st.M_E
    (liftRendition origV origE st.R_st).IsRenditionOn cc.rc.S_g.graph
      (stripSubgraph SZ Q st.XQ st.YQ.reverse).verts
      {e | e < cc.rc.S_g.graph.m ∧ st.M_E.getD e 0 ≠ 0} (st.XQ ++ st.YQ.reverse)
  hR_lift_ord :
    let origV := subOrigV cc.rc.S_g.graph.n (markPred st.M_V)
    let origE := maskOrigE cc.rc.S_g.graph st.M_E
    (liftRendition origV origE st.R_st).IsOrdinary

/-- Certified Stage 2a bundle tying `letterCrossRectDet`'s decoded strip, oriented paths,
selection indices, and lifted deletions to `LetterCrossExtract`. -/
structure LetterCrossStripCert (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut) where
  ext : LetterCrossExtract idx.T idx.hR idx.arcChoice hn hs idx.hN hc_room
    (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩)
    (fun j => idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
    (fun j => idx.P (letterBlkY (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
    Fin.elim0 (fun k => idx.P (idx.gap k))
  hrc : ext.rc = cc.rc
  hbX0 : ext.bX0 = cc.bX0
  hbY0 : ext.bY0 = cc.bY0
  hXg : ext.X_g = cc.lcr.X_g
  hYg : ext.Y_g = cc.lcr.Y_g
  hZg : ext.Z_g = (Finset.range cc.rc.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
  hX' : ext.st.X' = st.XQ
  hY' : ext.st.Y' = st.YQ.reverse
  hV_st : ∀ v, v ∈ ext.st.V_st ↔ v < cc.rc.S_g.graph.n ∧ st.M_V.getD v 0 ≠ 0
  hE_st : ext.st.E_st = {e | e < cc.rc.S_g.graph.m ∧ st.M_E.getD e 0 ≠ 0}
  hR_st : ext.st.R_st =
    liftRendition (subOrigV cc.rc.S_g.graph.n (markPred st.M_V))
      (maskOrigE cc.rc.S_g.graph st.M_E) st.R_st
  hrails_g_len : (letterCrossRectDet idx (letterCrossCropDet idx) st).rails_g.length = 8 * idx.n
  hrails_g : ∀ k : Fin (8 * idx.n),
    ext.st.rails k = (letterCrossRectDet idx (letterCrossCropDet idx) st).rails_g.getD k.1 ⟨[], []⟩
  hselAll : (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll =
    List.ofFn fun k : Fin (8 * idx.n) => (ext.sel k).1
  hZl_nd : (letterCrossRectDet idx (letterCrossCropDet idx) st).Zl.Nodup
  hZl_set : (letterCrossRectDet idx (letterCrossCropDet idx) st).Zl.toFinset =
    ext.Z_g.image cc.rc.emb.vEmb

private lemma letterCrossRectDet_prefix (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (st : LetterCrossStripOut) :
    let Sg := cr.S_g
    let Z_g : Finset ℕ := (Finset.range Sg.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
    let dOrig := delEdgeOrig Sg.graph Z_g
    let orientRail (P : Path) : Path :=
      let P_fix : Path := ⟨P.verts, P.edges.map fun e => dOrig.getD (delEdgeNewId Sg.graph Z_g e) 0⟩
      if P_fix.first ∈ st.XQ then P_fix else P_fix.reverse
    let rails_g := (List.range (8 * idx.n)).map fun k => orientRail (st.Q_orig.paths.getD k ⟨[], []⟩)
    (letterCrossRectDet idx cr st).rails_g = rails_g ∧
    (letterCrossRectDet idx cr st).selAll =
      rails_g.map (fun P => (cr.P_crop.paths.map Path.first).idxOf P.first) ∧
    (letterCrossRectDet idx cr st).Zl =
      (ascCompactList Sg.graph.n st.M_Z).map (fun u => cr.keptV.getD u 0) := by
  unfold letterCrossRectDet
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
/-- **Bullet 2 (`letterCrossStrip_cert`):** builds `LetterCrossExtract` directly on
`drawnIsolatedStrip_of_hit` using `StripBanksTrimmed`, matching `letterCrossRectDet`'s
`rails_g`, `selAll`, and `Zl`. -/
theorem letterCrossStrip_cert (idx : Lemma107Idx)
    (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (hValid : LetterCrossStripValid idx hn hs hc_room hK cc st) :
    Nonempty (LetterCrossStripCert idx hn hs hc_room hK cc st) := by
  classical
  let cr := letterCrossCropDet idx
  let Sg := cc.rc.S_g
  let P_crop := letterCropTx cc.rc (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩) cc.bX0 cc.bY0
  let X_sub := cc.lcr.X_g.map cc.rc.vInv
  let Y_sub := cc.lcr.Y_g.map cc.rc.vInv
  let Z_g : Finset ℕ := (Finset.range Sg.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
  let SZ := deleteVertsSociety Sg Z_g
  let Q := canonicalLiftTx Sg.graph Z_g st.Q_orig
  obtain ⟨hMZ_len, hMZ_set, hZ_card, hZ_miss, hQorig_len, _, hQ_len, hQ_orig,
    hXQ_sub, hYQ_sub, hEnds, hQ_cr, hQ_iso, hQ_flat, _⟩ := hValid.post.holds
  dsimp only [letterCrossStripInput] at hMZ_len hMZ_set hZ_card hZ_miss hQorig_len hQ_len hQ_orig hXQ_sub hYQ_sub hEnds hQ_cr hQ_iso hQ_flat
  change st.Q_orig.paths.length = 8 * idx.n at hQorig_len
  change Q.paths.length = 8 * idx.n at hQ_len
  change Wall.IsCrosscapWithSegments SZ Q st.XQ st.YQ at hQ_cr
  change Wall.IsIsolatedTransaction SZ Q st.XQ st.YQ at hQ_iso
  change Wall.IsFlatTransaction SZ Q st.XQ st.YQ.reverse at hQ_flat
  have hQ_cr' := hQ_cr
  obtain ⟨hTx, hQlen_ge, hsegX, hsegY, hXY_disj, -, xs, ys, hxs_len, hys_len, hends,
    hxs_sub, hys_sub⟩ := hQ_cr
  have h8n_ge2 : 2 ≤ 8 * idx.n := bandStep_8n_ge2 hn
  have hndX : st.XQ.Nodup := Wall.isSegmentList_nodup cc.rc.hS_g.2.1 hsegX
  have hndY : st.YQ.Nodup := Wall.isSegmentList_nodup cc.rc.hS_g.2.1 hsegY
  have hxs_mem : ∀ k : Fin (8 * idx.n), xs[k.1]'(by wr_omega) ∈ st.XQ := fun k =>
    hxs_sub.subset (List.getElem_mem _)
  have hys_mem : ∀ k : Fin (8 * idx.n), ys[k.1]'(by wr_omega) ∈ st.YQ := fun k =>
    hys_sub.subset (List.getElem_mem _)
  -- Flip society vertices to `S'` so the crosscap strip becomes planar and
  -- `drawnIsolatedStrip_of_hit` applies.
  have hXsub_S : ∀ v ∈ st.XQ, v ∈ Sg.sites := Wall.isSegmentList_subset hsegX
  have hYsub_S : ∀ v ∈ st.YQ, v ∈ Sg.sites := Wall.isSegmentList_subset hsegY
  let S' := letterFlipSociety Sg st.XQ st.YQ
  have hmemS' := letterFlipSites_mem hXsub_S hYsub_S
  have hS'_val : S'.IsValid :=
    ⟨cc.rc.hS_g.1, letterFlipSites_nodup cc.rc.hS_g.2.1 hndX hndY hXY_disj,
      fun v hv => cc.rc.hS_g.2.2 v ((hmemS' v).1 hv)⟩
  have hPl' : Wall.IsPlanarWithSegments (Wall.deleteVertsSociety S' Z_g) Q st.XQ st.YQ.reverse := by
    refine ⟨⟨fun P hP => ⟨(hTx.1 P hP).1, fun v hv hvs => (hTx.1 P hP).2 v hv ((hmemS' v).1 hvs)⟩,
        hTx.2.1, {v | v ∈ st.XQ}, {v | v ∈ st.YQ.reverse},
        Wall.isSegmentList_to_isSegment ⟨0, by rw [List.rotate_zero]; exact List.prefix_append _ _⟩,
        Wall.isSegmentList_to_isSegment ⟨st.XQ.length, by
          change st.YQ.reverse <+: (st.XQ ++ _).rotate st.XQ.length
          rw [List.rotate_append_length_eq, List.append_assoc]; exact List.prefix_append _ _⟩,
        Set.disjoint_left.mpr fun v hx hy => Set.disjoint_left.mp hXY_disj hx (List.mem_reverse.mp hy),
        fun P hP => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP
          have hi8 : i < 8 * idx.n := by wr_omega
          rcases hends ⟨i, hi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1 ▸ hxs_mem ⟨i, hi8⟩, h2 ▸ List.mem_reverse.mpr (hys_mem ⟨i, hi8⟩)⟩
          · exact Or.inr ⟨h1 ▸ List.mem_reverse.mpr (hys_mem ⟨i, hi8⟩), h2 ▸ hxs_mem ⟨i, hi8⟩⟩⟩,
      hQlen_ge,
      ⟨0, by rw [List.rotate_zero]; exact List.prefix_append _ _⟩,
      ⟨st.XQ.length, by
        change st.YQ.reverse <+: (st.XQ ++ _).rotate st.XQ.length
        rw [List.rotate_append_length_eq, List.append_assoc]; exact List.prefix_append _ _⟩,
      Set.disjoint_left.mpr fun v hx hy => Set.disjoint_left.mp hXY_disj hx (List.mem_reverse.mp hy),
      Or.inl ⟨0, by
        change (st.XQ ++ st.YQ.reverse).Sublist ((st.XQ ++ (st.YQ.reverse ++ _)).rotate 0)
        rw [List.rotate_zero, ← List.append_assoc]; exact List.sublist_append_left _ _⟩,
      xs, ys, hxs_len, hys_len, hends, hxs_sub, List.reverse_sublist.mpr hys_sub⟩
  have hsub_rev : stripSubgraph SZ Q st.XQ st.YQ.reverse = stripSubgraph SZ Q st.XQ st.YQ :=
    letter_stripSubgraph_congr (S := SZ) (S' := SZ) rfl (fun _ => Iff.rfl) Q
      (fun _ => Iff.rfl) (fun _ => List.mem_reverse)
  have hsub_S' : Wall.stripSubgraph (Wall.deleteVertsSociety S' Z_g) Q st.XQ st.YQ.reverse =
      stripSubgraph SZ Q st.XQ st.YQ.reverse :=
    letter_stripSubgraph_congr (S := SZ) (S' := Wall.deleteVertsSociety S' Z_g) rfl hmemS' Q
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have hIso' : Wall.IsIsolatedTransaction (Wall.deleteVertsSociety S' Z_g) Q st.XQ st.YQ.reverse := by
    unfold Wall.IsIsolatedTransaction; rw [hsub_S', hsub_rev]; exact hQ_iso
  have hFlat' : Wall.IsFlatTransaction (Wall.deleteVertsSociety S' Z_g) Q st.XQ st.YQ.reverse := by
    unfold Wall.IsFlatTransaction
    rw [letter_stripSociety_congr (S := SZ) (S' := Wall.deleteVertsSociety S' Z_g) rfl Q hsub_S']
    exact hQ_flat
  obtain ⟨st_p, hst_rails, hst_X', hst_Y', hst_V, hst_E, hst_R, hst_paths, hst_verts⟩ :=
    drawnIsolatedStrip_of_hit hS'_val Z_g
      (fun z hz => ⟨Finset.mem_range.mp (Finset.mem_filter.mp hz).1,
        fun h => (hZ_miss z hz).1 ((hmemS' z).1 h)⟩)
      h8n_ge2 hQ_len hPl' hIso' hFlat' hEnds
      (fun e he => by rw [hsub_S']; exact hValid.hME_iff e he)
      (by rw [hsub_S']; exact hValid.hR_lift_rend)
      hValid.hR_lift_ord
  -- Unflip `st_p` back to `Sg` (keeping the exact same paths, boundaries, subgraph, and rendition).
  let st_drawn : DrawnIsolatedStrip Sg Z_g (8 * idx.n) h8n_ge2 := {
    rails := st_p.rails, X' := st_p.X', Y' := st_p.Y'
    V_st := st_p.V_st, E_st := st_p.E_st, R_st := st_p.R_st
    hX'_seg := hst_X'.symm ▸ hsegX
    hY'_seg := Or.inr (by rw [hst_Y', List.reverse_reverse]; exact hsegY)
    hXY'_disj := st_p.hXY'_disj, hX'_nd := st_p.hX'_nd, hY'_nd := st_p.hY'_nd
    hX'_sub := st_p.hX'_sub, hY'_sub := st_p.hY'_sub
    hX'_ends := st_p.hX'_ends, hY'_ends := st_p.hY'_ends
    hV_sub := st_p.hV_sub, hE_sub := st_p.hE_sub, hE_ends := st_p.hE_ends
    hrails_V := st_p.hrails_V, hrails_E := st_p.hrails_E, hsites_in := st_p.hsites_in
    hsites_only := fun v hv hvS => st_p.hsites_only v hv ((hmemS' v).2 hvS)
    hisolated := st_p.hisolated, hR_rend := st_p.hR_rend, hR_ord := st_p.hR_ord
  }
  -- Match surviving paths to `P_crop` via `matchSurvivingStripPaths`.
  have hXsub_nd : X_sub.Nodup := Wall.isSegmentList_nodup cc.rc.hS_g.2.1 cc.lcr.hOT.1.2.2.1
  have horig_st : ∀ k : Fin (8 * idx.n), ∃ p₀ ∈ P_crop.paths,
      (st_drawn.rails k).verts = p₀.verts ∨ (st_drawn.rails k).verts = p₀.verts.reverse := fun k => by
    obtain ⟨p₀, hp₀, hv0⟩ := hQ_orig _ (List.getElem_mem (show k.1 < Q.paths.length by wr_omega))
    refine ⟨p₀, hp₀, ?_⟩
    rcases hst_verts k with h1 | h1 <;> rcases hv0 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
    · exact Or.inr (h1.trans (congrArg List.reverse h2))
    · exact Or.inl (h1.trans ((congrArg List.reverse h2).trans (List.reverse_reverse _)))
  obtain ⟨sel, hsel_mono, hsel_ends⟩ := matchSurvivingStripPaths h8n_ge2 hXsub_nd
    cc.lcr.hOT.1.2.2.2.2.1 (fun i => (cc.lcr.hOT.1.1.1 _ (List.getElem_mem i.2)).1.1)
    cc.lcr.hP_last cc.lcr.hP_Xsub st_drawn (hst_X'.symm ▸ hXQ_sub) horig_st
  have hstripPost : LetterCrossStripPost cc.rc.T_g cc.rc.hR_g cc.rc.arcChoice_g h8n_ge2
      (letterBandRings_isNest hn hc_room cc.rc) P_crop X_sub Y_sub Z_g sel st_drawn := {
    card := hZ_card
    miss := fun z hz => ⟨Finset.mem_range.mp (Finset.mem_filter.mp hz).1, hZ_miss z hz⟩
    mono := hsel_mono
    paths := hst_paths
    orig := hsel_ends
    X'_sub := hst_X'.symm ▸ hXQ_sub
    Y'_sub := hst_Y'.symm ▸ List.reverse_sublist.mpr hYQ_sub
  }
  let ext := LetterCrossExtract.ofStrip cc.lcr cc.hM_out_node cc.hrings hstripPost
  -- Match `letterCrossRectDet`'s `rails_g`, `selAll`, and `Zl`!
  obtain ⟨hpref_rails, hpref_sel, hpref_Zl⟩ := letterCrossRectDet_prefix idx cr st
  let dOrig := delEdgeOrig Sg.graph Z_g
  let orientRail (P : Path) : Path :=
    let P_fix : Path := ⟨P.verts, P.edges.map fun e => dOrig.getD (delEdgeNewId Sg.graph Z_g e) 0⟩
    if P_fix.first ∈ st.XQ then P_fix else P_fix.reverse
  have hSg : cr.S_g = Sg := cc.hS_g_eq
  have hrc2_rails_g : (letterCrossRectDet idx cr st).rails_g =
      (List.range (8 * idx.n)).map fun k => orientRail (st.Q_orig.paths.getD k ⟨[], []⟩) := by
    rw [hpref_rails]; simp only [hSg]; rfl
  have hrails_g_len : (letterCrossRectDet idx cr st).rails_g.length = 8 * idx.n := by
    rw [hrc2_rails_g]; simp
  have hrails_g_eq : ∀ k : Fin (8 * idx.n),
      ext.st.rails k = (letterCrossRectDet idx cr st).rails_g.getD k.1 ⟨[], []⟩ := fun k => by
    rw [hrc2_rails_g, List.getD_eq_getElem _ _ (by simp [k.2]), List.getElem_map, List.getElem_range]
    change st_p.rails k = orientRail (st.Q_orig.paths.getD k.1 ⟨[], []⟩)
    rw [hst_rails k]
    have hk : k.1 < st.Q_orig.paths.length := by wr_omega
    have hQget : Q.paths.getD k.1 ⟨[], []⟩ = canonicalLiftPath Sg.graph Z_g (st.Q_orig.paths.getD k.1 ⟨[], []⟩) := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hk]
      simp [Q, canonicalLiftTx]
    change stripRail Sg.graph Z_g Q st.XQ k.1 = orientRail (st.Q_orig.paths.getD k.1 ⟨[], []⟩)
    unfold stripRail
    rw [hQget]
    generalize st.Q_orig.paths.getD k.1 ⟨[], []⟩ = P
    dsimp only [orientRail, canonicalLiftPath]
    by_cases hmem : P.first ∈ st.XQ
    · have h1 : (Path.mk P.verts (P.edges.map (delEdgeNewId Sg.graph Z_g))).first ∈ st.XQ := hmem
      have h2 : (Path.mk P.verts (P.edges.map fun e => dOrig.getD (delEdgeNewId Sg.graph Z_g e) 0)).first ∈ st.XQ := hmem
      simp only [h1, h2, ↓reduceIte, List.map_map, Function.comp_def, dOrig]
    · have h1 : (Path.mk P.verts (P.edges.map (delEdgeNewId Sg.graph Z_g))).first ∉ st.XQ := hmem
      have h2 : (Path.mk P.verts (P.edges.map fun e => dOrig.getD (delEdgeNewId Sg.graph Z_g e) 0)).first ∉ st.XQ := hmem
      simp only [h1, h2, ↓reduceIte, Path.reverse, List.map_reverse, List.map_map, Function.comp_def, dOrig]
  have hrc2_selAll : (letterCrossRectDet idx cr st).selAll =
      List.ofFn fun k : Fin (8 * idx.n) => (ext.sel k).1 := by
    rw [hpref_sel, ← hpref_rails, cc.hP_crop_eq]
    apply List.ext_getElem (by simp [hrails_g_len])
    intro k h1' _
    have hk : k < 8 * idx.n := by simpa [hrails_g_len] using h1'
    simp only [List.getElem_map, List.getElem_ofFn]
    have hrk : (letterCrossRectDet idx cr st).rails_g[k]'(by wr_omega) = ext.st.rails ⟨k, hk⟩ := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega), ← hrails_g_eq ⟨k, hk⟩]
    rw [hrk]
    have hfst : (ext.st.rails ⟨k, hk⟩).first = P_crop.paths[sel ⟨k, hk⟩].first := (hsel_ends ⟨k, hk⟩).2.1
    rw [hfst]
    have hnd_fst : (P_crop.paths.map Path.first).Nodup := by
      have heq : P_crop.paths.map Path.first = List.ofFn fun i : Fin P_crop.paths.length => P_crop.paths[i].first := by
        apply List.ext_getElem (by simp); intro i _ _; simp
      rw [heq]; exact cc.lcr.hP_Xsub.nodup hXsub_nd
    have hidx_eq : (P_crop.paths.map Path.first)[(sel ⟨k, hk⟩).1]'(by rw [List.length_map]; exact (sel ⟨k, hk⟩).2) =
        P_crop.paths[sel ⟨k, hk⟩].first := by
      simp
    rw [← hidx_eq, List.Nodup.idxOf_getElem hnd_fst]
    rfl
  have hrc2_Zl_eq : (letterCrossRectDet idx cr st).Zl =
      (ascCompactList Sg.graph.n st.M_Z).map fun u => cr.keptV.getD u 0 := by
    rw [hpref_Zl, cc.hS_g_eq]
  have hZ_asc : ascCompactList Sg.graph.n st.M_Z = Z_g.sort (· ≤ ·) := by
    have hiff : ∀ u < Sg.graph.n, st.M_Z.getD u 0 ≠ 0 ↔ u ∈ (Z_g : Set ℕ) := fun u hu => by
      simp [Z_g, hu]
    have := ascCompactList_eq_finset_sort Sg.graph.n st.M_Z (Z_g : Set ℕ) hiff
    rw [this]; congr 1; ext u; simp [Z_g]
  have hZl_map : (letterCrossRectDet idx cr st).Zl = (Z_g.sort (· ≤ ·)).map cc.rc.emb.vEmb := by
    rw [hrc2_Zl_eq, hZ_asc]
    apply List.map_congr_left; intro u hu
    have hu' : u ∈ Z_g := (Finset.mem_sort _).mp hu
    exact cc.hkeptV_getD u (Finset.mem_range.mp (Finset.mem_filter.mp hu').1)
  have hZl_nd : (letterCrossRectDet idx cr st).Zl.Nodup := by
    rw [hZl_map]
    exact (Z_g.sort_nodup _).map_on fun a ha b hb h =>
      cc.rc.emb.hv_inj (Finset.mem_range.mp (Finset.mem_filter.mp ((Finset.mem_sort _).mp ha)).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp ((Finset.mem_sort _).mp hb)).1) h
  have hZl_set : (letterCrossRectDet idx cr st).Zl.toFinset = Z_g.image cc.rc.emb.vEmb := by
    rw [hZl_map]; ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort, Finset.mem_image]
  have hV_st_iff : ∀ v, v ∈ ext.st.V_st ↔ v < Sg.graph.n ∧ st.M_V.getD v 0 ≠ 0 := fun v => by
    change v ∈ st_p.V_st ↔ _
    rw [hst_V, hsub_S']
    constructor
    · intro hv
      have hlt : v < Sg.graph.n := (st_p.hV_sub (hst_V ▸ hsub_S' ▸ hv)).1
      exact ⟨hlt, (hValid.hMV_iff v hlt).mpr hv⟩
    · rintro ⟨hlt, hne⟩; exact (hValid.hMV_iff v hlt).mp hne
  exact ⟨{
    ext := ext
    hrc := rfl, hbX0 := rfl, hbY0 := rfl, hXg := rfl, hYg := rfl
    hZg := rfl, hX' := hst_X', hY' := hst_Y'
    hV_st := hV_st_iff
    hE_st := hst_E
    hR_st := hst_R
    hrails_g_len := hrails_g_len
    hrails_g := hrails_g_eq
    hselAll := hrc2_selAll
    hZl_nd := hZl_nd
    hZl_set := hZl_set
  }⟩

end

end MinorDecomp
