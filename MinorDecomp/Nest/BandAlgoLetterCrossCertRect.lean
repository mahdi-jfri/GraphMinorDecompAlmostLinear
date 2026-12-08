/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossCertRectPre
import all MinorDecomp.Nest.BandAlgoLetterCrossDet
import all MinorDecomp.Nest.BandAlgoLetterHandleStrip
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 2b Certification for Crosscap Lemma 10.7 (`BandAlgoLetterCrossCertRect`)

Certifies `letterCrossRectDet` (Stage 2b) by instantiating the kind-independent rectangle
certificate `stripRectDet_cert` on the Stage 2a strip `sc.ext.st`, lifting the resulting
rectangle from the restricted society `S_g` to `S` via `sc.ext.rc.emb`, and invoking
`letterCross_rectPrep_of_rect` (`Lemma107LetterCrossPrep`) to obtain `prep : LetterCrossPrep`
whose rectangle, corners, interior boundary segments, cells, and vertex/edge masks match
`letterCrossRectDet` verbatim.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

set_option maxHeartbeats 800000 in
/-- **Stage 2b rectangle certificate (`letterCrossRect_cert`):** certifies `letterCrossRectDet`
using the kind-independent rectangle certificate `stripRectDet_cert`, lifting from `S_g` to `S`
via `sc.ext.rc.emb`, and constructing `prep : LetterCrossPrep` via `letterCross_rectPrep_of_rect`. -/
theorem letterCrossRect_cert (idx : Lemma107Idx) (hℓ : idx.ℓ = .crosscap)
    (hpre : Lemma107Pre wallBandStepD idx)
    (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (hValid : LetterCrossStripValid idx hn hs hc_room hK cc st)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st) :
    Nonempty (LetterCrossRectCert idx hn hs hc_room hK cc st sc) := by
  classical
  obtain ⟨_, _, _, _, hCyl, _, hc, hP, _, _, _, hlink0, hgap, hgap_ge⟩ := hpre
  let blk : Fin ((BandKind.letter .crosscap).blocks * idx.r) → Fin idx.K :=
    fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩
  have hblk : StrictMono blk := fun _ _ hab => hab
  have hlink : IsRayLinkage idx.S idx.P (bandRayPairs (.letter .crosscap) idx.r blk) idx.L
      (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, hc⟩) := by
    rw [hℓ] at hlink0; rwa [surfaceWordPairs_crosscap_eq hK] at hlink0
  have hL_len : idx.L.length = ((BandKind.letter .crosscap).pairs idx.r).length := by
    have h1 := hlink.2.1.1; rw [bandRayPairs] at h1; simpa using h1
  have hin : ∀ k i, (blk i).1 < (idx.gap k).1 := fun k i => by
    have h1 := hgap_ge k; rw [hℓ] at h1
    have hi : i.1 < 2 * idx.r := by simpa [letterCross_blocks] using i.2
    simp [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps] at h1
    change i.1 < (idx.gap k).1; wr_omega
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  -- 1. Transport `sc.ext.rc` to `cc.rc` via `sc.hrc`.
  have hSg_eq : sc.ext.rc.S_g = cc.rc.S_g := congrArg RingCropData.S_g sc.hrc
  have hvEmb_eq : ∀ u, sc.ext.rc.emb.vEmb u = cc.rc.emb.vEmb u := fun u => by
    have h : ∀ (r₁ r₂ : RingCropData idx.T idx.hR idx.arcChoice idx.hN
        ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt hn hc_room⟩),
        r₁ = r₂ → r₁.emb.vEmb u = r₂.emb.vEmb u := fun _ _ heq => by subst heq; rfl
    exact h _ _ sc.hrc
  have heEmb_eq : ∀ i, sc.ext.rc.emb.eEmb i = cc.rc.emb.eEmb i := fun i => by
    have h : ∀ (r₁ r₂ : RingCropData idx.T idx.hR idx.arcChoice idx.hN
        ⟨idx.c + Wall.lemma106L idx.p + 1, bandStep_g_lt hn hc_room⟩),
        r₁ = r₂ → r₁.emb.eEmb i = r₂.emb.eEmb i := fun _ _ heq => by subst heq; rfl
    exact h _ _ sc.hrc
  have hkeptV : ∀ u < sc.ext.rc.S_g.graph.n, cr.keptV.getD u 0 = sc.ext.rc.emb.vEmb u := fun u hu =>
    (cc.hkeptV_getD u (hSg_eq ▸ hu)).trans (hvEmb_eq u).symm
  have hkeptE : ∀ i < sc.ext.rc.S_g.graph.m, cr.keptE.getD i 0 = sc.ext.rc.emb.eEmb i := fun i hi =>
    (cc.hkeptE_getD i (hSg_eq ▸ hi)).trans (heEmb_eq i).symm
  have hV_st : ∀ v, v ∈ sc.ext.st.V_st ↔ v < sc.ext.rc.S_g.graph.n ∧ st.M_V.getD v 0 ≠ 0 := fun v => by
    rw [sc.hV_st v, hSg_eq]
  have hE_st : ∀ e, e ∈ sc.ext.st.E_st ↔ e < sc.ext.rc.S_g.graph.m ∧ st.M_E.getD e 0 ≠ 0 := fun e => by
    rw [sc.hE_st, hSg_eq]; rfl
  have hR_rend : st.R_st.IsRendition
      (stripRenumberedSociety sc.ext.rc.S_g.graph st.M_V st.M_E sc.ext.st.X' sc.ext.st.Y') := by
    rw [sc.hX', sc.hY', hSg_eq]; exact hValid.hR_rend
  -- 2. Apply kind-independent `stripRectDet_cert` on `sc.ext.st`.
  have h8n4 : 4 ≤ 8 * idx.n := bandStep_8n_ge4 hn
  obtain ⟨rect, hM_r, hf_r, hcells_r, hx1_r, hxR_r, hyR_r, hy1_r, hinX_r, hinY_r, hinR_r, hinL_r,
      hV_r, hE_r⟩ :=
    stripRectDet_cert sc.ext.rc.hS_g h8n4 sc.ext.st sc.ext.hst_paths sc.ext.hst_proper sc.ext.hst_disj
      hV_st hE_st hR_rend hValid.hR_ord
  -- 3. Build `prep : LetterCrossPrep` with `prep.rect = rect` via `letterCross_rectPrep_of_rect`.
  obtain ⟨prep, hprep_rect⟩ := letterCross_rectPrep_of_rect idx.T idx.hR hCyl idx.arcChoice
    hn hs idx.hN hc_room
    (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩)
    (fun j => idx.P (letterBlkX blk j)) (fun j => idx.P (letterBlkY blk j))
    Fin.elim0 (fun k => idx.P (idx.gap k))
    (fun _ => hP.1 _) (fun _ => hP.1 _)
    (letterCross_all_disj hP hblk hgap hin)
    idx.L (fun t : Fin (letterCrossSel blk).length => idx.P (letterCrossSel blk)[t])
    (letterCross_L_path hL_len hlink) (letterCross_P_in_crop hL_len hlink hblk)
    (letterCross_P_disj hlink) sc.ext rect
  -- 4. Prove `hftr` and `hrim` for `letterCrossRectDet_eq_lift` via `stripTracedRimDet_closed`.
  have hOut : st.R_st.outer < st.R_st.map.F := hR_rend.outer_appears.1
  let S_st := stripRenumberedSociety sc.ext.rc.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse
  have hS_st_eq : stripRenumberedSociety sc.ext.rc.S_g.graph st.M_V st.M_E sc.ext.st.X' sc.ext.st.Y' = S_st := by
    rw [sc.hX', sc.hY']
  have hcr_Sg : cr.S_g = sc.ext.rc.S_g := cc.hS_g_eq.trans hSg_eq.symm
  have hS_st_val : S_st.IsValid := by
    let embS := stripRenumberedEmbed hV_st hE_st sc.ext.st.hE_ends
      (fun v hv => sc.ext.st.hsites_in v (List.mem_append.mp hv))
    have hXY_nd : (sc.ext.st.X' ++ sc.ext.st.Y').Nodup :=
      List.nodup_append.mpr ⟨sc.ext.st.hX'_nd, sc.ext.st.hY'_nd, fun a ha b hb hab =>
        Set.disjoint_left.mp sc.ext.st.hXY'_disj ha (hab ▸ hb)⟩
    rw [← hS_st_eq]
    refine ⟨?_, List.Nodup.of_map embS.vEmb (by rw [embS.hsites]; exact hXY_nd), fun u hu => ?_⟩
    · intro e he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hi' : i < (maskOrigE sc.ext.rc.S_g.graph st.M_E).length := by
        rw [← maskSubGraph_m sc.ext.rc.S_g.graph st.M_V st.M_E]; exact hi
      obtain ⟨hlt, hMe⟩ := maskOrigE_getD_lt_and_pred hi'
      obtain ⟨_, h1, h2⟩ := sc.ext.st.hE_ends _ ((hE_st _).mpr ⟨hlt, hMe⟩)
      have hsub : (stripRenumberedSociety sc.ext.rc.S_g.graph st.M_V st.M_E sc.ext.st.X' sc.ext.st.Y').graph.edges[i]'hi =
          (subNewId (markPred st.M_V) (sc.ext.rc.S_g.graph.edges.getD ((maskOrigE sc.ext.rc.S_g.graph st.M_E).getD i 0) (0, 0)).1,
           subNewId (markPred st.M_V) (sc.ext.rc.S_g.graph.edges.getD ((maskOrigE sc.ext.rc.S_g.graph st.M_E).getD i 0) (0, 0)).2) := by
        change (maskSubGraph sc.ext.rc.S_g.graph st.M_V st.M_E).edges[i]'hi = _
        simp only [maskSubGraph, List.getElem_map, List.getD_eq_getElem _ _ hi']
      rw [hsub, List.getD_eq_getElem _ _ hlt]
      exact ⟨subNewId_lt ((hV_st _).mp h1).1 (decide_eq_true ((hV_st _).mp h1).2),
             subNewId_lt ((hV_st _).mp h2).1 (decide_eq_true ((hV_st _).mp h2).2)⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      have hvv := (hV_st v).mp (sc.ext.st.hsites_in v (List.mem_append.mp hv))
      exact subNewId_lt hvv.1 (decide_eq_true hvv.2)
  have hS_st_len4 : 4 ≤ S_st.sites.length := by
    have hXlen : 8 * idx.n ≤ sc.ext.st.X'.length := by have := sc.ext.st.hX'_sub.length_le; simpa using this
    have hYlen : 8 * idx.n ≤ sc.ext.st.Y'.length := by have := sc.ext.st.hY'_sub.length_le; simpa using this
    simp only [S_st, stripRenumberedSociety, List.length_map, List.length_append, ← sc.hX', ← sc.hY']; wr_omega
  obtain ⟨_, hftr, rim, _, _, _, hMrim_eq, hr_rim_val, _, _⟩ :=
    stripTracedRimDet_closed hS_st_val (hS_st_eq ▸ hR_rend) hValid.hR_ord hS_st_len4
  -- 5. Connect `rc2` to `out` via `letterCrossRectDet_eq_lift`, then replace `keptV`/`keptE` by `emb.vEmb`/`emb.eEmb`.
  have hlift_all := letterCrossRectDet_eq_lift idx cr st hOut
    (stripTracedMapDet st.R_st (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩ S_st.sites))
    rim.M_rim
    (by dsimp only [S_st]; simp only [hcr_Sg])
    hftr
    (by dsimp only [S_st] at hMrim_eq ⊢; simp only [hcr_Sg]; exact hMrim_eq)
    (by rw [← hr_rim_val]; exact rim.r_rim.2)
  have hout_eq :
      stripRectDet cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse st.R_st
        (rc2.rails_g.getD 1 (Path.mk [] [])) (rc2.rails_g.getD (8 * idx.n - 2) (Path.mk [] [])) =
      stripRectDet sc.ext.rc.S_g.graph st.M_V st.M_E sc.ext.st.X' sc.ext.st.Y' st.R_st
        (sc.ext.st.rails ⟨1, by wr_omega⟩) (sc.ext.st.rails ⟨8 * idx.n - 2, by wr_omega⟩) := by
    rw [hcr_Sg, sc.hX', sc.hY', sc.hrails_g ⟨1, by wr_omega⟩, sc.hrails_g ⟨8 * idx.n - 2, by wr_omega⟩]
  dsimp only at hlift_all
  rw [hout_eq] at hlift_all
  obtain ⟨hl_M, hl_f, hl_cells, hl_VM, hl_EM, hl_inR, hl_inL, hl_inX, hl_inY, hl_railsS⟩ := hlift_all
  have hV_rect_lt : ∀ v ∈ rect.V_rect, v < sc.ext.rc.S_g.graph.n := fun v hv =>
    (sc.ext.st.hV_sub (rect.hV_sub_st hv)).1
  have hE_rect_lt : ∀ e ∈ rect.E_rect, e < sc.ext.rc.S_g.graph.m := fun e he =>
    (sc.ext.st.hE_sub (rect.hE_sub_st he)).1
  have hM_rect_eq : rc2.M_rect = relabelNodeMap rect.M_rect sc.ext.rc.emb.vEmb := by
    rw [hl_M, ← hM_r]
    exact relabelNodeMap_congr rect.M_rect fun v hv => hkeptV v (hV_rect_lt v ((hV_r v).mpr (Or.inl hv)))
  have hf_rect_eq : rc2.f_rect = rect.f_rect.1 := hl_f.trans hf_r.symm
  have hcells_eq : rc2.rectCells = rect.rectCells.map (liftCell sc.ext.rc.emb.vEmb sc.ext.rc.emb.eEmb) := by
    rw [hl_cells, ← hcells_r]
    apply List.map_congr_left; intro c hc
    unfold liftCell
    have hports : ∀ v ∈ c.ports, v < sc.ext.rc.S_g.graph.n := fun v hv =>
      hV_rect_lt v ((hV_r v).mpr (Or.inr ⟨c, hc, (rect.hcells_props c hc).2.1 v hv⟩))
    have hverts : ∀ v ∈ c.verts, v < sc.ext.rc.S_g.graph.n := fun v hv =>
      hV_rect_lt v ((hV_r v).mpr (Or.inr ⟨c, hc, hv⟩))
    have hedges : ∀ e ∈ c.edges, e < sc.ext.rc.S_g.graph.m := fun e he =>
      hE_rect_lt e ((hE_r e).mpr ⟨c, hc, he⟩)
    congr 1
    · exact List.map_congr_left fun v hv => hkeptV v (hports v hv)
    · exact List.map_congr_left fun v hv => hkeptV v (hverts v hv)
    · exact List.map_congr_left fun e he => hkeptE e (hedges e he)
  have hVM_len : rc2.rectVMask.length = idx.S.graph.n := by
    rw [hl_VM]; exact markListMask_length _ _
  have hVM_iff : ∀ v < idx.S.graph.n, rc2.rectVMask.getD v 0 ≠ 0 ↔ v ∈ sc.ext.rc.emb.vEmb '' rect.V_rect := fun v hv => by
    rw [hl_VM, markListMask_getD_ne_zero _ _ hv, List.mem_append, mem_lcNodeList_iff,
        hM_rect_eq, relabelNodeMap_isNode_iff, hcells_eq, List.mem_flatMap]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨c', hc', hvc'⟩)
      · exact ⟨u, (hV_r u).mpr (Or.inl hu), rfl⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvc'
        exact ⟨u, (hV_r u).mpr (Or.inr ⟨c, hc, hu⟩), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rcases (hV_r u).mp hu with hnode | ⟨c, hc, huc⟩
      · exact Or.inl ⟨u, hnode, rfl⟩
      · exact Or.inr ⟨liftCell sc.ext.rc.emb.vEmb sc.ext.rc.emb.eEmb c, List.mem_map_of_mem hc, List.mem_map_of_mem huc⟩
  have hEM_len : rc2.rectEMask.length = idx.S.graph.m := by
    rw [hl_EM]; exact markListMask_length _ _
  have hEM_iff : ∀ e < idx.S.graph.m, rc2.rectEMask.getD e 0 ≠ 0 ↔ e ∈ sc.ext.rc.emb.eEmb '' rect.E_rect := fun e he => by
    rw [hl_EM, markListMask_getD_ne_zero _ _ he, hcells_eq, List.mem_flatMap]
    constructor
    · rintro ⟨c', hc', hec'⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hec'
      exact ⟨j, (hE_r j).mpr ⟨c, hc, hj⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨c, hc, hjc⟩ := (hE_r j).mp hj
      exact ⟨liftCell sc.ext.rc.emb.vEmb sc.ext.rc.emb.eEmb c, List.mem_map_of_mem hc, List.mem_map_of_mem hjc⟩
  have hrails_S_len : rc2.rails_S.length = 8 * idx.n := by
    rw [hl_railsS, List.length_map, sc.hrails_g_len]
  have hrails_S : ∀ k : Fin (8 * idx.n), rc2.rails_S.getD k.1 ⟨[], []⟩ = sc.ext.rc.emb.pushPath (sc.ext.st.rails k) := fun k => by
    rw [hl_railsS, List.getD_eq_getElem _ _ (by rw [List.length_map, sc.hrails_g_len]; exact k.2),
        List.getElem_map]
    have hgk : rc2.rails_g[k.1]'(by rw [sc.hrails_g_len]; exact k.2) = sc.ext.st.rails k := by
      rw [← List.getD_eq_getElem _ _ (by rw [sc.hrails_g_len]; exact k.2), ← sc.hrails_g k]
    rw [hgk]
    unfold SocietyEmbed.pushPath
    congr 1
    · exact List.map_congr_left fun u hu => hkeptV u ((sc.ext.hst_paths k).2.2.2.1 u hu)
    · exact List.map_congr_left fun e he => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
        exact hkeptE _ ((sc.ext.hst_paths k).2.2.2.2 ⟨i, hi⟩).1
  have hrc2_corners :
      rc2.x1 = (rc2.rails_S.getD 1 ⟨[], []⟩).first ∧
      rc2.xR = (rc2.rails_S.getD (8 * idx.n - 2) ⟨[], []⟩).first ∧
      rc2.yR = (rc2.rails_S.getD (8 * idx.n - 2) ⟨[], []⟩).last ∧
      rc2.y1 = (rc2.rails_S.getD 1 ⟨[], []⟩).last := by
    unfold rc2 letterCrossRectDet; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hpush_first : ∀ k : Fin (8 * idx.n),
      (sc.ext.rc.emb.pushPath (sc.ext.st.rails k)).first = sc.ext.rc.emb.vEmb (sc.ext.st.rails k).first := fun k => by
    cases hv : (sc.ext.st.rails k).verts with
    | nil => exact ((sc.ext.hst_paths k).1 hv).elim
    | cons _ _ => simp [SocietyEmbed.pushPath, Path.first, hv]
  have hpush_last : ∀ k : Fin (8 * idx.n),
      (sc.ext.rc.emb.pushPath (sc.ext.st.rails k)).last = sc.ext.rc.emb.vEmb (sc.ext.st.rails k).last := fun k => by
    have hne := (sc.ext.hst_paths k).1
    have hpos : 0 < (sc.ext.st.rails k).verts.length := List.length_pos_of_ne_nil hne
    unfold SocietyEmbed.pushPath Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by simp; wr_omega),
        List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by wr_omega : (sc.ext.st.rails k).verts.length - 1 < (sc.ext.st.rails k).verts.length)]
    simp
  have hx1_eq : rc2.x1 = sc.ext.rc.emb.vEmb rect.x1 := by
    rw [hrc2_corners.1, hrails_S ⟨1, by wr_omega⟩, hpush_first ⟨1, by wr_omega⟩, rect.hx1]
  have hxR_eq : rc2.xR = sc.ext.rc.emb.vEmb rect.xR := by
    rw [hrc2_corners.2.1, hrails_S ⟨8 * idx.n - 2, by wr_omega⟩, hpush_first ⟨8 * idx.n - 2, by wr_omega⟩, rect.hxR]
  have hyR_eq : rc2.yR = sc.ext.rc.emb.vEmb rect.yR := by
    rw [hrc2_corners.2.2.1, hrails_S ⟨8 * idx.n - 2, by wr_omega⟩, hpush_last ⟨8 * idx.n - 2, by wr_omega⟩, rect.hyR]
  have hy1_eq : rc2.y1 = sc.ext.rc.emb.vEmb rect.y1 := by
    rw [hrc2_corners.2.2.2, hrails_S ⟨1, by wr_omega⟩, hpush_last ⟨1, by wr_omega⟩, rect.hy1]
  have hinX_eq : rc2.inX = rect.inX.map sc.ext.rc.emb.vEmb := by
    rw [hl_inX, ← hinX_r]
    exact List.map_congr_left fun u hu => hkeptV u (sc.ext.rc.hS_g.2.2 u (Wall.isSegmentList_subset sc.ext.st.hX'_seg u (rect.hX_sub u hu)))
  have hinY_eq : rc2.inY = rect.inY.map sc.ext.rc.emb.vEmb := by
    rw [hl_inY, ← hinY_r]
    exact List.map_congr_left fun u hu => hkeptV u (sc.ext.rc.hS_g.2.2 u
      (sc.ext.st.hY'_seg.elim (fun h => Wall.isSegmentList_subset h u (rect.hY_sub u hu))
        (fun h => Wall.isSegmentList_subset h u (List.mem_reverse.mpr (rect.hY_sub u hu)))))
  have hinR_eq : rc2.inR = rect.inR.map sc.ext.rc.emb.vEmb := by
    rw [hl_inR, ← hinR_r]
    exact List.map_congr_left fun u hu => hkeptV u ((sc.ext.hst_paths ⟨8 * idx.n - 2, by wr_omega⟩).2.2.2.1 u
      ((Path.mem_inner_iff (sc.ext.hst_paths ⟨8 * idx.n - 2, by wr_omega⟩).2.1 (sc.ext.hst_paths ⟨8 * idx.n - 2, by wr_omega⟩).1 u).mp (rect.hR_sub u hu)).1)
  have hinL_eq : rc2.inL = rect.inL.map sc.ext.rc.emb.vEmb := by
    rw [hl_inL, ← hinL_r]
    exact List.map_congr_left fun u hu => hkeptV u ((sc.ext.hst_paths ⟨1, by wr_omega⟩).2.2.2.1 u
      ((Path.mem_inner_iff (sc.ext.hst_paths ⟨1, by wr_omega⟩).2.1 (sc.ext.hst_paths ⟨1, by wr_omega⟩).1 u).mp (rect.hL_sub u hu)).1)
  exact ⟨{
    prep := prep
    hM_rect := hprep_rect.symm ▸ hM_rect_eq
    hf_rect := hprep_rect.symm ▸ hf_rect_eq
    hrectCells := hprep_rect.symm ▸ hcells_eq
    hrectVMask_len := hVM_len
    hrectVMask_iff := hprep_rect.symm ▸ hVM_iff
    hrectEMask_len := hEM_len
    hrectEMask_iff := hprep_rect.symm ▸ hEM_iff
    hx1 := hprep_rect.symm ▸ hx1_eq
    hxR := hprep_rect.symm ▸ hxR_eq
    hyR := hprep_rect.symm ▸ hyR_eq
    hy1 := hprep_rect.symm ▸ hy1_eq
    hinX := hprep_rect.symm ▸ hinX_eq
    hinY := hprep_rect.symm ▸ hinY_eq
    hinR := hprep_rect.symm ▸ hinR_eq
    hinL := hprep_rect.symm ▸ hinL_eq
    hrails_S_len := hrails_S_len
    hrails_S := hrails_S
  }⟩

end

end MinorDecomp
