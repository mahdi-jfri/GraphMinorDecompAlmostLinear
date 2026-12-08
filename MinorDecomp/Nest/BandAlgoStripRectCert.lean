/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleStrip
public import MinorDecomp.Nest.BandAlgoStripRectRim
import all MinorDecomp.Nest.BandAlgoLetterHandleStrip
import all MinorDecomp.Nest.BandAlgoRectCutMath
import all MinorDecomp.Nest.StripRect
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Kind-Independent Rectangle Certification (`BandAlgoStripRectCert`)

Certifies the deterministic rectangle-cut pipeline (`"bandRefineCells"`, `"bandTraceRail"` twice,
and `"bandCutRect"`) for any `DrawnIsolatedStrip` and renumbered vortex-free disk rendition `R_sub`
on `stripRenumberedSociety`, independent of band kind:

- `stripRectDet_cert`: combines `stripTracedRimDet_closed`, `tracePathDet_spec`, and
  `concretePeelMap_spec` inside `StripRect`'s rectangle cutter to produce
  `rect : RetainedRectData S Z m hm st` whose `M_rect`, `f_rect`, `rectCells`, `V_rect`, `E_rect`,
  corners `(x1, xR, yR, y1)`, and interior boundary segments `(inX, inR, inY, inL)` all equal the
  computed objects verbatim.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

private lemma cutDrawnStripToRect_assemble_fields {S : Society} {Z : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
    {st : DrawnIsolatedStrip S Z m (by wr_omega)} (ctx : CutStripCtx S Z m hm st) :
    ∃ rect : RetainedRectData S Z m hm st,
      rect.M_rect = { toMap := ctx.M_sp.toMap, lab := fun z => (ctx.M_sp.lab z).map ctx.embS.vEmb } ∧
      rect.f_rect.1 = ctx.f_sp.1 ∧ rect.rectCells = ctx.rectCells ∧
      rect.inX = ctx.inX ∧ rect.inY = ctx.inY ∧ rect.inR = ctx.inR ∧ rect.inL = ctx.inL ∧
      rect.V_rect = ctx.V_rect ∧ rect.E_rect = ctx.E_rect :=
  ⟨cutDrawnStripToRect_assemble ctx (cutDrawnStripToRect_interior ctx) (cutDrawnStripToRect_outer ctx),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
/-- Core rectangle assembly given any abstract `(S_sub, embS, R_sub, rim, trR_data, trL_data)`. -/
private theorem stripRectDet_build_rect {S : Society} (hS : S.IsValid) {Z : Finset ℕ} {m : ℕ}
    (hm : 4 ≤ m) (st : DrawnIsolatedStrip S Z m (by wr_omega))
    (hrails_path : ∀ k : Fin m, (st.rails k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hrails_proper : ∀ k : Fin m, ∀ v ∈ (st.rails k).inner, v ∉ S.sites)
    (hrails_disj : ∀ a b : Fin m, a ≠ b →
      Disjoint {v | v ∈ (st.rails a).verts} {v | v ∈ (st.rails b).verts})
    (S_sub : Society) (embS : SocietyEmbed S_sub S.graph st.V_st st.E_st (st.X' ++ st.Y'))
    (vInv eInv : ℕ → ℕ) (R_sub : Rendition)
    (hS_sub : S_sub.IsValid)
    (hvL : ∀ u < S_sub.graph.n, vInv (embS.vEmb u) = u)
    (hvR : ∀ v ∈ st.V_st, embS.vEmb (vInv v) = v ∧ vInv v < S_sub.graph.n)
    (heR : ∀ e ∈ st.E_st, embS.eEmb (eInv e) = e ∧ eInv e < S_sub.graph.m)
    (hR_sub : R_sub.IsRendition S_sub) (hR_sub_ord : ∀ c ∈ R_sub.cells, c.ports.length ≤ 3)
    (rim : StripTracedRimData S_sub R_sub)
    (trR_data : TracedRailData rim.T_st (pullPath vInv eInv (st.rails ⟨m - 2, by wr_omega⟩)))
    (trL_data : TracedRailData rim.T_st (pullPath vInv eInv (st.rails ⟨1, by wr_omega⟩)).reverse) :
    let Γ_s := stripRectCycle hm st rim trR_data.Φ trL_data.Φ
    let side_s := stripRectSeed hm st rim
    let side_s_mask := lcSideMaskDet rim.M_rim.toMap Γ_s side_s
    let otn_s := oldToNewTable rim.M_rim.toMap side_s_mask
    let kept_s := keptFlagsBySide rim.M_rim.toMap side_s_mask
    let C_s := alignCycleBySideDet rim.M_rim.toMap Γ_s side_s_mask
    let i1 := st.X'.idxOf (st.rails ⟨1, by wr_omega⟩).first
    let iR := st.X'.idxOf (st.rails ⟨m - 2, by wr_omega⟩).first
    let jR := st.Y'.idxOf (st.rails ⟨m - 2, by wr_omega⟩).last
    let j1 := st.Y'.idxOf (st.rails ⟨1, by wr_omega⟩).last
    let cellFaceFn (k : ℕ) : ℕ :=
      if hk : k < R_sub.cells.length then
        (rim.embR (rim.T_st.shrunkFace (fun _ => false) ⟨k + 1, by rw [rim.hR_rim_len]; wr_omega⟩)).1
      else 0
    ∃ rect : RetainedRectData S Z m hm st,
      rect.M_rect = rectPeelMapDet rim.M_rim Γ_s side_s_mask embS.vEmb ∧
      rect.f_rect.1 = kept_s.idxOf (rim.M_rim.t2 (C_s.getD 0 side_s)) ∧
      rect.rectCells = rectKeptCellsDet R_sub.cells cellFaceFn side_s_mask otn_s embS.vEmb embS.eEmb ∧
      rect.x1 = (st.rails ⟨1, by wr_omega⟩).first ∧
      rect.xR = (st.rails ⟨m - 2, by wr_omega⟩).first ∧
      rect.yR = (st.rails ⟨m - 2, by wr_omega⟩).last ∧
      rect.y1 = (st.rails ⟨1, by wr_omega⟩).last ∧
      rect.inX = (st.X'.drop (i1 + 1)).take (iR - i1 - 1) ∧
      rect.inY = (st.Y'.drop (jR + 1)).take (j1 - jR - 1) ∧
      rect.inR = trR_data.nds.tail.dropLast.map embS.vEmb ∧
      rect.inL = trL_data.nds.tail.dropLast.map embS.vEmb ∧
      (∀ v, v ∈ rect.V_rect ↔ rect.M_rect.IsNode v ∨ ∃ c ∈ rect.rectCells, v ∈ c.verts) ∧
      (∀ e, e ∈ rect.E_rect ↔ ∃ c ∈ rect.rectCells, e ∈ c.edges) := by
  classical
  intro Γ_s side_s side_s_mask otn_s kept_s C_s i1 iR jR j1 cellFaceFn
  let bdry_sub_s := stripRectBdrySub hm st embS.vEmb vInv trR_data.nds trL_data.nds
  have hS_sites_len : S_sub.sites.length = st.X'.length + st.Y'.length := by
    have := congrArg List.length embS.hsites; simpa using this
  have hpull_path : ∀ k : Fin m, (pullPath vInv eInv (st.rails k)).IsPathIn S_sub.graph {v | v < S_sub.graph.n} {e | e < S_sub.graph.m} := fun k => by
    have hp := hrails_path k
    exact pullPath_isPathIn embS hS_sub hvR heR ⟨hp.1, hp.2.1, hp.2.2.1, fun v hv => st.hrails_V k v hv, fun i => by
      obtain ⟨hlt, _, hJ⟩ := hp.2.2.2.2 i
      exact ⟨hlt, st.hrails_E k _ (List.getElem_mem i.2), hJ⟩⟩
  have hpull_len2 : ∀ k : Fin m, 2 ≤ (pullPath vInv eInv (st.rails k)).verts.length := fun k => by
    have hne : (st.rails k).first ≠ (st.rails k).last := fun heq =>
      Set.disjoint_left.mp st.hXY'_disj (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k, rfl⟩))
        (heq ▸ st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)))
    have hge2 : 2 ≤ (st.rails k).verts.length := by
      by_contra hlt
      cases hv : (st.rails k).verts with
      | nil => exact (hrails_path k).1 hv
      | cons a tl => cases tl with
        | nil => exact hne (by simp [Path.first, Path.last, hv])
        | cons _ _ => simp [hv] at hlt
    simpa [pullPath] using hge2
  have hsite_node : ∀ u ∈ S_sub.sites, rim.R_rim.map.IsNode u := fun u hu => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨_, r0, _, pos0, _, _, hlab0⟩ := rim.hR_rim.outer_appears
    exact ⟨rim.R_rim.map.faceStep^[pos0 ⟨k, hk⟩] r0, hlab0 ⟨k, hk⟩⟩
  have hpull_first_site : ∀ k : Fin m, (pullPath vInv eInv (st.rails k)).first ∈ S_sub.sites := fun k => by
    rw [pullPath_first_eq vInv eInv (hrails_path k).1]
    have hv := List.mem_append_left st.Y' (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k, rfl⟩))
    rw [← embS.hsites, List.mem_map] at hv; obtain ⟨u, hu, heq⟩ := hv; rwa [← heq, hvL u (hS_sub.2.2 u hu)]
  have hL_path := Path.reverse_isPathIn (hpull_path ⟨1, by wr_omega⟩)
  have hsp_exists : ∀ (hΓ : rim.M_rim.IsCycle Γ_s), Γ_s.map rim.M_rim.lab = bdry_sub_s.map some →
      ∃ (M_sp : NodeMap) (f_sp : Fin M_sp.F),
        StripSplitSpec rim.M_rim Γ_s side_s bdry_sub_s M_sp f_sp ∧
        (rim.M_rim.IsCycle Γ_s ∧ Γ_s.map rim.M_rim.lab = bdry_sub_s.map some) := fun hΓ hlab => by
    obtain ⟨M_sp, f_sp, hsp⟩ := splitSide_exists rim.hMr_val (rim.hMr_chi.trans rim.T_st.sphere) hΓ side_s bdry_sub_s hlab
    exact ⟨M_sp, f_sp, hsp, hΓ, hlab⟩
  obtain ⟨ctx0, _, _, _, hinR0, hinL0, hΓ_cyc, hΓ_lab⟩ :=
    cutDrawnStripToRect_buildCtx_of_choices hS hm st hrails_path hrails_proper hrails_disj
      S_sub embS vInv eInv R_sub hS_sub hvL hvR heR hR_sub hR_sub_ord rim trR_data trL_data hsp_exists
  obtain ⟨rect0, _, _, _, _, _, hrect0_inR, hrect0_inL, _, _⟩ := cutDrawnStripToRect_assemble_fields ctx0
  let inX_s := (List.range (iR - i1 - 1)).map fun d => st.X'.getD (i1 + 1 + d) 0
  let inY_s := (List.range (j1 - jR - 1)).map fun d => st.Y'.getD (jR + 1 + d) 0
  let inR_s := trR_data.nds.tail.dropLast.map embS.vEmb
  let inL_s := trL_data.nds.tail.dropLast.map embS.vEmb
  let bdry_s := [(st.rails ⟨1, by wr_omega⟩).first] ++ inX_s ++ [(st.rails ⟨m - 2, by wr_omega⟩).first] ++
    inR_s ++ [(st.rails ⟨m - 2, by wr_omega⟩).last] ++ inY_s ++ [(st.rails ⟨1, by wr_omega⟩).last] ++ inL_s
  have hi_mono : ∀ a b : Fin m, a < b → st.X'.idxOf (st.rails a).first < st.X'.idxOf (st.rails b).first := fun a b hab => by
    simpa using Wall.sublist_idxOf_lt st.hX'_sub st.hX'_nd (i := a.1) (j := b.1) (by simp) (by simp) hab
  have hj_anti : ∀ a b : Fin m, a < b → st.Y'.idxOf (st.rails b).last < st.Y'.idxOf (st.rails a).last := fun a b hab => by
    have h := Wall.sublist_idxOf_lt st.hY'_sub st.hY'_nd (i := m - 1 - b.1) (j := m - 1 - a.1)
      (by simp; wr_omega) (by simp; wr_omega) (by wr_omega)
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn] at h
    simpa [show m - 1 - (m - 1 - b.1) = b.1 by wr_omega, show m - 1 - (m - 1 - a.1) = a.1 by wr_omega] using h
  have hi1R : i1 < iR := hi_mono ⟨1, by wr_omega⟩ ⟨m - 2, by wr_omega⟩ (Fin.mk_lt_mk.mpr (by wr_omega))
  have hjR1 : jR < j1 := hj_anti ⟨1, by wr_omega⟩ ⟨m - 2, by wr_omega⟩ (Fin.mk_lt_mk.mpr (by wr_omega))
  have hiR_lt : iR < st.X'.length := List.idxOf_lt_length_iff.mpr (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨⟨m - 2, by wr_omega⟩, rfl⟩))
  have hj1_lt : j1 < st.Y'.length := List.idxOf_lt_length_iff.mpr (st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨⟨1, by wr_omega⟩, rfl⟩)))
  have hctx_inX_eq : rect0.inX = inX_s := by
    have hsl := rect0.hX_slice; rw [rect0.hx1, rect0.hxR] at hsl
    have hss := subSlice_eq_endpoints_range st.X' i1 iR hi1R hiR_lt
    rw [List.getElem_idxOf (by wr_omega : i1 < st.X'.length), List.getElem_idxOf hiR_lt] at hss
    have hmid := hsl.symm.trans hss
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hmid
    exact List.append_cancel_right hmid
  have hctx_inY_eq : rect0.inY = inY_s := by
    have hsl := rect0.hY_slice; rw [rect0.hyR, rect0.hy1] at hsl
    have hss := subSlice_eq_endpoints_range st.Y' jR j1 hjR1 hj1_lt
    rw [List.getElem_idxOf (by wr_omega : jR < st.Y'.length), List.getElem_idxOf hj1_lt] at hss
    have hmid := hsl.symm.trans hss
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hmid
    exact List.append_cancel_right hmid
  have hbdry_V : ∀ v ∈ bdry_s, v ∈ st.V_st := fun v hv => by
    simp only [bdry_s, List.mem_append, List.mem_singleton] at hv
    rcases hv with ((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h
    · exact st.hsites_in _ (Or.inl (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨⟨1, by wr_omega⟩, rfl⟩)))
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      rw [List.getD_eq_getElem _ _ (by have := List.mem_range.mp hd; wr_omega)]
      exact st.hsites_in _ (Or.inl (List.getElem_mem _))
    · exact st.hsites_in _ (Or.inl (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨⟨m - 2, by wr_omega⟩, rfl⟩)))
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact (embS.hv_img _).mpr ⟨u, (hpull_path ⟨m - 2, by wr_omega⟩).2.2.2.1 u ((trR_data.hnds_iff u).mp (List.mem_of_mem_tail (List.mem_of_mem_dropLast hu))).1, rfl⟩
    · exact st.hsites_in _ (Or.inr (st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨⟨m - 2, by wr_omega⟩, rfl⟩))))
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      rw [List.getD_eq_getElem _ _ (by have := List.mem_range.mp hd; wr_omega)]
      exact st.hsites_in _ (Or.inr (List.getElem_mem _))
    · exact st.hsites_in _ (Or.inr (st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨⟨1, by wr_omega⟩, rfl⟩))))
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact (embS.hv_img _).mpr ⟨u, hL_path.2.2.2.1 u ((trL_data.hnds_iff u).mp (List.mem_of_mem_tail (List.mem_of_mem_dropLast hu))).1, rfl⟩
  have hbdry_nd : bdry_s.Nodup := by
    have hnd0 := rect0.hnd_bdry
    rwa [rect0.hx1, rect0.hxR, rect0.hyR, rect0.hy1, hctx_inX_eq, hctx_inY_eq,
      hrect0_inR, hrect0_inL, hinR0, hinL0] at hnd0
  have hbdry_sub_nd : bdry_sub_s.Nodup :=
    hbdry_nd.map_on fun a ha b hb hab => by
      rw [← (hvR a (hbdry_V a ha)).1, hab, (hvR b (hbdry_V b hb)).1]
  have hbdry_4 : 4 ≤ bdry_sub_s.length := by simp [bdry_sub_s, stripRectBdrySub]; wr_omega
  have hside_s_iff : ∀ z : Fin rim.M_rim.F, side_s_mask.getD z.1 0 = 1 ↔ rim.M_rim.toMap.SameFaceSide Γ_s side_s z :=
    lcSideMaskDet_getD_eq_one rim.M_rim.toMap Γ_s side_s
  obtain ⟨f_sp, splitIn, hf_sp_idx, hsplitIn_otn, hMsp_val, hMsp_chi, hfsp_simple, hMsp_labs,
      hMsp_node_iff, hMsp_app, hMsp_ne_bdry, hMsp_sf⟩ :=
    concretePeel_stripSplitSpec rim.hMr_val (rim.hMr_chi.trans rim.T_st.sphere) hΓ_cyc side_s
      side_s_mask hside_s_iff hbdry_sub_nd hbdry_4 hΓ_lab
  let M_sp := concretePeelMap rim.M_rim (rim.M_rim.toMap.alignCycleToSide Γ_s side_s)
    (keptFlagsBySide rim.M_rim.toMap side_s_mask)
  let M_rect_s : NodeMap := { toMap := M_sp.toMap, lab := fun z => (M_sp.lab z).map embS.vEmb }
  have hMsp_node_lt : ∀ u, M_sp.IsNode u → u < S_sub.graph.n := fun u hu => by
    obtain ⟨z, _, hlab⟩ := (hMsp_node_iff u).mp hu
    exact rim.hR_rim.node_lt ((rim.T_st.isNode_iff u).mp ((rim.hMr_node u).mp ⟨z, hlab⟩))
  have hMrect_val : M_rect_s.IsValid := by
    refine ⟨hMsp_val.1, fun z => ⟨congrArg (Option.map embS.vEmb) (hMsp_val.2.1 z).1,
        congrArg (Option.map embS.vEmb) (hMsp_val.2.1 z).2⟩,
      fun a b v ha hb => ?_⟩
    simp only [M_rect_s, Option.map_eq_some_iff] at ha hb
    obtain ⟨ua, hua, rfl⟩ := ha; obtain ⟨ub, hub, heq⟩ := hb
    exact hMsp_val.2.2 a b ua hua ((embS.hv_inj (hMsp_node_lt ua ⟨a, hua⟩) (hMsp_node_lt ub ⟨b, hub⟩) heq.symm) ▸ hub)
  let cellFaceR : Fin R_sub.cells.length → Fin rim.M_rim.F := fun i =>
    rim.embR (rim.T_st.shrunkFace (fun _ => false) ⟨i.1 + 1, by rw [rim.hR_rim_len]; wr_omega⟩)
  let keepCell : Fin R_sub.cells.length → Prop := fun i =>
    onChosenSide rim.M_rim.toMap Γ_s side_s (cellFaceR i)
  let keptIdxs := (List.finRange R_sub.cells.length).filter fun i => decide (keepCell i)
  let mkRectCell (i : Fin R_sub.cells.length) : Cell :=
    if hk : keepCell i then
      { ports := R_sub.cells[i].ports.map embS.vEmb
        verts := R_sub.cells[i].verts.map embS.vEmb
        edges := R_sub.cells[i].edges.map embS.eEmb
        face := (splitIn (cellFaceR i) (Or.inl hk)).1 }
    else ⟨[], [], [], 0⟩
  let rectCells_s := keptIdxs.map mkRectCell
  let V_rect_s : Set ℕ := {v | M_rect_s.IsNode v ∨ ∃ c ∈ rectCells_s, v ∈ c.verts}
  let E_rect_s : Set ℕ := {e | ∃ c ∈ rectCells_s, e ∈ c.edges}
  have hcell_ne_out : ∀ i : Fin R_sub.cells.length,
      ¬ rim.T_st.map.SameFace rim.T_st.outerFlag (rim.T_st.shrunkFace (fun _ => false) ⟨i.1 + 1, by rw [rim.hR_rim_len]; wr_omega⟩) := fun i => by
    have hne : i.1 + 1 ≠ rim.R_rim.center := by rw [rim.hR_rim_c0]; wr_omega
    dsimp only [TracedMap.shrunkFace]; rw [dite_eq_right hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact fun h => (rim.T_st.cell_ne_outer ⟨i.1 + 1, by rw [rim.hR_rim_len]; wr_omega⟩ hne).1 h.symm
  have hcell_app_rim : ∀ i : Fin R_sub.cells.length, rim.M_rim.AppearsAround (cellFaceR i) R_sub.cells[i].ports := fun i => by
    have hne : i.1 + 1 ≠ rim.R_rim.center := by rw [rim.hR_rim_c0]; wr_omega
    have hi_lt : i.1 + 1 < rim.R_rim.cells.length := by rw [rim.hR_rim_len]; wr_omega
    have hT_app : rim.T_st.map.AppearsAround (rim.T_st.shrunkFace (fun _ => false) ⟨i.1 + 1, hi_lt⟩) R_sub.cells[i].ports := by
      rw [← (rim.hR_rim_cells i hi_lt).1]
      exact NodeMap.appearsAround_of_ports_le_three rim.T_st.valid (rim.hR_rim_cyl.2 ⟨i.1 + 1, hi_lt⟩ hne)
        (rim.hR_rim.cell_props (List.getElem_mem hi_lt)).1 fun p hp => by
          obtain ⟨z, hzf, hlz⟩ := TracedMap.port_in_shrunkFace rim.hR_rim_cyl rim.T_st (fun _ => false) ⟨i.1 + 1, hi_lt⟩ hp
          exact ⟨z, hzf.symm, hlz⟩
    exact (rim.hMr_unt _ (hcell_ne_out i)).2.2.2 _ hT_app
  have hΓ_len_pos : 0 < Γ_s.length := hΓ_cyc.1
  have hbdry_len : bdry_s.length = Γ_s.length := by
    have := congrArg List.length hΓ_lab; simpa [bdry_sub_s, stripRectBdrySub, bdry_s, inX_s, inY_s, inR_s, inL_s] using this.symm
  have hΓ_labs_both : ∀ q : Fin Γ_s.length,
      rim.M_rim.lab Γ_s[q] = some (bdry_sub_s[q.1]'(by simp only [bdry_sub_s, stripRectBdrySub, List.length_map]; rw [show _ = bdry_s.length from rfl, hbdry_len]; exact q.2)) ∧
      rim.M_rim.lab (rim.M_rim.t0 Γ_s[q]) = some (bdry_sub_s[(q.1 + 1) % Γ_s.length]'(by
        simp only [bdry_sub_s, stripRectBdrySub, List.length_map]; rw [show _ = bdry_s.length from rfl, hbdry_len]; exact Nat.mod_lt _ hΓ_len_pos)) := fun q => by
    have hget_at : ∀ t (ht : t < Γ_s.length), rim.M_rim.lab (Γ_s[t]'ht) =
        some (bdry_sub_s[t]'(by simp only [bdry_sub_s, stripRectBdrySub, List.length_map]; rw [show _ = bdry_s.length from rfl, hbdry_len]; exact ht)) := fun t ht => by
      have hget : (Γ_s.map rim.M_rim.lab)[t]'(by simp [ht]) = (bdry_sub_s.map some)[t]'(by
          simp only [List.length_map, bdry_sub_s, stripRectBdrySub]; rw [show _ = bdry_s.length from rfl, hbdry_len]; exact ht) := by
        simp [hΓ_lab]
      simpa [List.getElem_map] using hget
    exact ⟨hget_at q.1 q.2, (rim.hMr_val.lab_eq_of_sameVertex (hΓ_cyc.2.2.2 q)).trans (hget_at _ (Nat.mod_lt _ hΓ_len_pos))⟩
  have hS_sites_getX : ∀ idx (hidx : idx < st.X'.length), S_sub.sites[idx]'(by wr_omega) = vInv (st.X'[idx]'hidx) := fun idx hidx => by
    have hget : (S_sub.sites.map embS.vEmb)[idx]'(by simp; wr_omega) = (st.X' ++ st.Y')[idx]'(by simp; wr_omega) := by
      simp [embS.hsites]
    simp only [List.getElem_map, List.getElem_append_left hidx] at hget
    rw [← hget, hvL _ (hS_sub.2.2 _ (List.getElem_mem _))]
  have hnode_s_off := node_sameSide_off_bdry rim.hMr_val (fun q =>
    ⟨⟨by simp only [bdry_sub_s, stripRectBdrySub, List.length_map]; rw [show _ = bdry_s.length from rfl, hbdry_len]; exact q.2, (hΓ_labs_both q).1⟩,
     ⟨by simp only [bdry_sub_s, stripRectBdrySub, List.length_map]; rw [show _ = bdry_s.length from rfl, hbdry_len]; exact Nat.mod_lt _ hΓ_len_pos, (hΓ_labs_both q).2⟩⟩)
  have hz_rim0_mem : rim.M_rim.faceStep^[i1] rim.r_rim ∈ Γ_s :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨0, List.mem_range.mpr (by wr_omega), by simp; rfl⟩)))
  have hrim_not_side : ¬ onChosenSide rim.M_rim.toMap Γ_s side_s rim.r_rim := fun h => by
    have htwo := rim.M_rim.toMap.cycle_two_sides rim.hMr_val.1 (rim.hMr_chi.trans rim.T_st.sphere) hΓ_cyc
    have hsf : rim.M_rim.SameFaceSide Γ_s (rim.M_rim.faceStep^[i1] rim.r_rim) rim.r_rim :=
      (Map.sameFace_iff_eqvGen.mp (rim.M_rim.toMap.sameFace_faceStep_iterate rim.r_rim i1).symm).mono fun _ _ f => Or.inl f
    exact htwo.2.1 _ hz_rim0_mem (Relation.EqvGen.trans _ _ _ hsf h)
  have hMrect_labs : M_rect_s.faceLabs f_sp = bdry_s.map some := by
    have h1 : M_rect_s.faceLabs f_sp = (M_sp.faceLabs f_sp).map (Option.map embS.vEmb) := by
      simp [NodeMap.faceLabs, M_rect_s, List.map_map]
    rw [h1, hMsp_labs, List.map_map]
    apply List.ext_getElem (by simp [bdry_sub_s, stripRectBdrySub, bdry_s, inX_s, inY_s, inR_s, inL_s]; rfl)
    intro q hq1 _
    simp only [bdry_sub_s, stripRectBdrySub, List.getElem_map, Function.comp_apply, Option.map_some]
    exact congrArg some (hvR _ (hbdry_V _ (List.getElem_mem _))).1
  have hMrect_node_iff : ∀ v, M_rect_s.IsNode v ↔ ∃ u, M_sp.IsNode u ∧ embS.vEmb u = v := fun v => by
    constructor
    · rintro ⟨z, hz⟩; simp only [M_rect_s, Option.map_eq_some_iff] at hz
      obtain ⟨u, hu, rfl⟩ := hz; exact ⟨u, ⟨z, hu⟩, rfl⟩
    · rintro ⟨u, ⟨z, hz⟩, rfl⟩; exact ⟨z, by simp [M_rect_s, hz]⟩
  have hinX_eq_drop : inX_s = (st.X'.drop (i1 + 1)).take (iR - i1 - 1) := by
    apply List.ext_getElem (by simp [inX_s]; wr_omega)
    intro d hd1 _; have hd : d < iR - i1 - 1 := by simpa [inX_s] using hd1
    simp only [inX_s, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem _ _ (by wr_omega : i1 + 1 + d < st.X'.length)]
  have hinY_eq_drop : inY_s = (st.Y'.drop (jR + 1)).take (j1 - jR - 1) := by
    apply List.ext_getElem (by simp [inY_s]; wr_omega)
    intro d hd1 _; have hd : d < j1 - jR - 1 := by simpa [inY_s] using hd1
    simp only [inY_s, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem _ _ (by wr_omega : jR + 1 + d < st.Y'.length)]
  let ctx : CutStripCtx S Z m hm st := {
    hS := hS, hrails_path := hrails_path, hrails_proper := hrails_proper, hrails_disj := hrails_disj
    S_sub := S_sub, embS := embS, vInv := vInv, eInv := eInv, R_sub := R_sub
    hS_sub := hS_sub, hvL := hvL, hvR := hvR, heR := heR, hR_sub := hR_sub, hR_sub_ord := hR_sub_ord
    R_rim := rim.R_rim, hR_rim := rim.hR_rim, hR_rim_cyl := rim.hR_rim_cyl, T_st := rim.T_st
    M_rim := rim.M_rim, embR := rim.embR, r_rim := rim.r_rim
    hR_rim_c0 := rim.hR_rim_c0, hR_rim_len := rim.hR_rim_len, hM1_node := rim.hM1_node
    hMr_val := rim.hMr_val, hMr_chi2 := rim.hMr_chi.trans rim.T_st.sphere, hMr_node := rim.hMr_node
    hMr_lab := rim.hMr_lab, hMr_t0 := rim.hMr_t0, hMr_se := rim.hMr_se
    hMr_unt := fun f hf => ⟨(rim.hMr_unt f hf).1, (rim.hMr_unt f hf).2.2.1⟩
    hr_lab := rim.hr_lab, hr_new := rim.hr_new
    hpull_path := hpull_path
    hpull_first := fun k => pullPath_first_eq vInv eInv (hrails_path k).1
    hpull_last := fun k => pullPath_last_eq vInv eInv (hrails_path k).1
    hpull_len2 := hpull_len2, hsite_node := hsite_node, hpull_first_site := hpull_first_site
    hx1_mem := st.hX'_sub.subset (List.mem_ofFn.mpr ⟨⟨1, by wr_omega⟩, rfl⟩)
    hxR_mem := st.hX'_sub.subset (List.mem_ofFn.mpr ⟨⟨m - 2, by wr_omega⟩, rfl⟩)
    hyR_mem := st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨⟨m - 2, by wr_omega⟩, rfl⟩))
    hy1_mem := st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨⟨1, by wr_omega⟩, rfl⟩))
    hi_mono := hi_mono, hj_anti := hj_anti, hi1R := hi1R, hiR_lt := hiR_lt, hjR1 := hjR1, hj1_lt := hj1_lt
    hS_sites_len := hS_sites_len, hS_sites_getX := hS_sites_getX
    ΦR := trR_data.Φ, ndsR := trR_data.nds, hndsR_len := trR_data.hnds_len, hndsR_iff := trR_data.hnds_iff
    hΦR_spec := fun k => ⟨(trR_data.hΦ_spec k).1, (trR_data.hΦ_spec k).2.1⟩
    ΦL := trL_data.Φ, ndsL := trL_data.nds, hndsL_len := trL_data.hnds_len, hndsL_iff := trL_data.hnds_iff
    hΦL_spec := fun k => ⟨(trL_data.hΦ_spec k).1, (trL_data.hΦ_spec k).2.1⟩
    inX := inX_s, inY := inY_s, inR := inR_s, inL := inL_s, bdry := bdry_s, bdry_sub := bdry_sub_s
    rimX := (List.range (iR - i1)).map fun d => rim.M_rim.faceStep^[i1 + d] rim.r_rim
    rimY := (List.range (j1 - jR)).map fun d => rim.M_rim.faceStep^[st.X'.length + jR + d] rim.r_rim
    Γ_rect := Γ_s
    hinX_def := rfl, hinY_def := rfl, hbdry_def := rfl, hbdry_sub_def := rfl
    hrimX_def := rfl, hrimY_def := rfl, hΓ_def := rfl
    hX_slice := hctx_inX_eq ▸ rect0.hx1 ▸ rect0.hxR ▸ rect0.hX_slice
    hY_slice := hctx_inY_eq ▸ rect0.hyR ▸ rect0.hy1 ▸ rect0.hY_slice
    hinX_sub := fun v hv => rect0.hX_sub v (hctx_inX_eq.symm ▸ hv)
    hinY_sub := fun v hv => rect0.hY_sub v (hctx_inY_eq.symm ▸ hv)
    hinR_sub_inner := fun v hv => rect0.hR_sub v (by rw [hrect0_inR, hinR0]; exact hv)
    hinL_sub_inner := fun v hv => rect0.hL_sub v (by rw [hrect0_inL, hinL0]; exact hv)
    hbdry_nd := hbdry_nd, hbdry_sub_V := hbdry_V
    hΓ_len_pos := hΓ_len_pos, hbdry_len := hbdry_len, hΓ_labs := hΓ_labs_both, hΓ_cyc := hΓ_cyc
    z_rim0 := rim.M_rim.faceStep^[i1] rim.r_rim, hz_rim0_def := rfl, hz_rim0_mem := hz_rim0_mem
    side := side_s, hside_def := rfl, hrim_not_side := hrim_not_side
    M_sp := M_sp, f_sp := f_sp, splitIn := splitIn
    hMsp_val := hMsp_val, hMsp_chi := hMsp_chi, hfsp_simple := hfsp_simple
    hMsp_node_iff := hMsp_node_iff, hMsp_app := hMsp_app, hMsp_ne_bdry := hMsp_ne_bdry
    hMsp_sf := hMsp_sf, hMsp_node_lt := hMsp_node_lt
    hMrect_val := hMrect_val, hMrect_chi := hMsp_chi
    hMrect_ori := Map.isOrientable_of_eulerChar_eq_two hMrect_val.1 hMsp_chi
    hMrect_labs := hMrect_labs, hMrect_node_iff := hMrect_node_iff
    cellFaceR := cellFaceR, hcellFaceR_def := fun _ => rfl
    hcell_ne_out := hcell_ne_out, hcell_app_rim := hcell_app_rim
    keptIdxs := keptIdxs, hkept_nd := (List.nodup_finRange _).filter _, hkept_mem := fun i => by simp [keptIdxs]; rfl
    mkRectCell := mkRectCell, hmkRectCell_eq := fun i hki => by dsimp only [mkRectCell]; rw [dite_eq_left hki]
    rectCells := rectCells_s, hrectCells_def := rfl
    V_rect := V_rect_s, E_rect := E_rect_s, hV_rect_def := rfl, hE_rect_def := rfl
    hV_sub_st := fun v hv => by
      rcases hv with hnode | ⟨c, hc, hvc⟩
      · obtain ⟨u, hu, rfl⟩ := (hMrect_node_iff v).mp hnode
        exact (embS.hv_img _).mpr ⟨u, hMsp_node_lt u hu, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
        have hki : keepCell i := by simpa [keptIdxs] using hi
        simp only [mkRectCell, hki, ↓reduceDIte, List.mem_map] at hvc
        obtain ⟨u, hu, rfl⟩ := hvc
        exact (embS.hv_img _).mpr ⟨u, (hR_sub.cell_props (List.getElem_mem i.2)).2.2.1 u hu, rfl⟩
    hE_sub_st := fun e ⟨c, hc, hec⟩ => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hki : keepCell i := by simpa [keptIdxs] using hi
      simp only [mkRectCell, hki, ↓reduceDIte, List.mem_map] at hec
      obtain ⟨j, hj, rfl⟩ := hec
      exact (embS.he_img _).mpr ⟨j, (hR_sub.edge_ends_in_cell (List.getElem_mem i.2) hj).1, rfl⟩
    hnode_sameSide_off_bdry := hnode_s_off
    hrail_uniform_side := fun k hk1 hkR => by
      have hinner : ∀ w ∈ (pullPath vInv eInv (st.rails k)).verts,
          w ≠ (pullPath vInv eInv (st.rails k)).first → w ≠ (pullPath vInv eInv (st.rails k)).last → w ∉ bdry_sub_s := by
        intro w hw hwf hwl hwb
        obtain ⟨v, hv_bd, hveq⟩ := List.mem_map.mp hwb
        have hw_eq : embS.vEmb w = v := by
          have hv_st := hbdry_V v hv_bd
          have := hvL w ((hpull_path k).2.2.2.1 w hw); rw [← (hvR v hv_st).1, hveq]
        have hv_k : v ∈ (st.rails k).verts := by
          obtain ⟨v0, hv0, hv0eq⟩ := List.mem_map.mp hw
          have hv0_eq : v0 = v := by rw [← (hvR v0 (st.hrails_V k v0 hv0)).1, hv0eq, hw_eq]
          exact hv0_eq ▸ hv0
        have hv_k_in : v ∈ (st.rails k).inner :=
          (Path.mem_inner_iff (hrails_path k).2.1 (hrails_path k).1 v).mpr ⟨hv_k,
            fun h => hwf (by rw [pullPath_first_eq vInv eInv (hrails_path k).1, ← h, hveq]),
            fun h => hwl (by rw [pullPath_last_eq vInv eInv (hrails_path k).1, ← h, hveq])⟩
        have hnot_site := hrails_proper k v hv_k_in
        simp only [List.mem_append, List.mem_singleton] at hv_bd
        rcases hv_bd with ((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h
        · exact Set.disjoint_left.mp (hrails_disj k ⟨1, by wr_omega⟩ hk1) hv_k (by
            cases hvs : (st.rails ⟨1, by wr_omega⟩).verts with
            | nil => exact ((hrails_path ⟨1, by wr_omega⟩).1 hvs).elim | cons _ _ => simp [Path.first, hvs])
        · exact hnot_site (Wall.isSegmentList_subset st.hX'_seg v (rect0.hX_sub v (hctx_inX_eq.symm ▸ h)))
        · exact Set.disjoint_left.mp (hrails_disj k ⟨m - 2, by wr_omega⟩ hkR) hv_k (by
            cases hvs : (st.rails ⟨m - 2, by wr_omega⟩).verts with
            | nil => exact ((hrails_path ⟨m - 2, by wr_omega⟩).1 hvs).elim | cons _ _ => simp [Path.first, hvs])
        · exact Set.disjoint_left.mp (hrails_disj k ⟨m - 2, by wr_omega⟩ hkR) hv_k
            ((Path.mem_inner_iff (hrails_path ⟨m - 2, by wr_omega⟩).2.1 (hrails_path ⟨m - 2, by wr_omega⟩).1 v).mp
              (rect0.hR_sub v (by rw [hrect0_inR, hinR0]; exact h))).1
        · exact Set.disjoint_left.mp (hrails_disj k ⟨m - 2, by wr_omega⟩ hkR) hv_k (by
            have hne := (hrails_path ⟨m - 2, by wr_omega⟩).1
            rw [Path.last, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
            exact List.getLast_mem hne)
        · exact hnot_site (st.hY'_seg.elim (fun hs => Wall.isSegmentList_subset hs v (rect0.hY_sub v (hctx_inY_eq.symm ▸ h)))
            (fun hs => Wall.isSegmentList_subset hs v (List.mem_reverse.mpr (rect0.hY_sub v (hctx_inY_eq.symm ▸ h)))))
        · exact Set.disjoint_left.mp (hrails_disj k ⟨1, by wr_omega⟩ hk1) hv_k (by
            have hne := (hrails_path ⟨1, by wr_omega⟩).1
            rw [Path.last, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
            exact List.getLast_mem hne)
        · exact Set.disjoint_left.mp (hrails_disj k ⟨1, by wr_omega⟩ hk1) hv_k
            ((Path.mem_inner_iff (hrails_path ⟨1, by wr_omega⟩).2.1 (hrails_path ⟨1, by wr_omega⟩).1 v).mp
              (rect0.hL_sub v (by rw [hrect0_inL, hinL0]; exact h))).1
      exact ⟨hinner, fun targetSide hstart =>
        rail_cells_uniform_side hR_sub cellFaceR hcell_app_rim hnode_s_off (hpull_path k) (hpull_len2 k)
          (fun w hw => let ⟨hm, hf, hl⟩ := (Path.mem_inner_iff (hpull_path k).2.1 (hpull_path k).1 w).mp hw; hinner w hm hf hl)
          targetSide hstart⟩
  }
  obtain ⟨rect, hrect_M, hrect_f, hrect_cells, hrect_inX, hrect_inY, hrect_inR, hrect_inL, hrect_V, hrect_E⟩ :=
    cutDrawnStripToRect_assemble_fields ctx
  have halign_s : C_s = rim.M_rim.toMap.alignCycleToSide Γ_s side_s := alignCycleBySideDet_eq hside_s_iff
  have hrectCells_s_eq : rectCells_s = rectKeptCellsDet R_sub.cells cellFaceFn side_s_mask otn_s embS.vEmb embS.eEmb := by
    unfold rectCells_s keptIdxs rectKeptCellsDet
    have hrange : List.range R_sub.cells.length = (List.finRange R_sub.cells.length).map Fin.val :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [hrange, List.filter_map, List.map_map]
    have hcf : ∀ i : Fin R_sub.cells.length, cellFaceFn i.1 = (cellFaceR i).1 := fun i => by
      simp only [cellFaceFn, dite_eq_left i.2]; rfl
    have hfilt : (List.finRange R_sub.cells.length).filter (fun i => decide (keepCell i)) =
        (List.finRange R_sub.cells.length).filter (fun i => decide (side_s_mask.getD (cellFaceFn i.1) 0 = 1)) := by
      apply List.filter_congr; intro i _
      rw [hcf i, decide_eq_decide, hside_s_iff (cellFaceR i)]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [hfilt]
    apply List.map_congr_left; intro i hi
    have hki : keepCell i := by
      have h1 := of_decide_eq_true (List.mem_filter.mp hi).2
      rw [hcf i, hside_s_iff (cellFaceR i)] at h1; exact h1.symm
    simp only [mkRectCell, hki, ↓reduceDIte, Function.comp_apply, List.getD_eq_getElem _ _ i.2, Fin.getElem_fin]
    congr 1
    rw [hcf i, hsplitIn_otn (cellFaceR i) hki]
  refine ⟨rect, ?_, ?_, hrect_cells.trans hrectCells_s_eq,
    rect.hx1, rect.hxR, rect.hyR, rect.hy1,
    hrect_inX.trans hinX_eq_drop, hrect_inY.trans hinY_eq_drop, hrect_inR, hrect_inL,
    fun v => by rw [hrect_V, hrect_M, hrect_cells]; rfl,
    fun e => by rw [hrect_E, hrect_cells]; rfl⟩
  · exact hrect_M.trans (by show M_rect_s = _; unfold M_rect_s M_sp rectPeelMapDet relabelNodeMap; dsimp only; rw [show alignCycleBySideDet rim.M_rim.toMap Γ_s side_s_mask = rim.M_rim.toMap.alignCycleToSide Γ_s side_s from halign_s])
  · exact hrect_f.trans (by rw [halign_s]; exact hf_sp_idx)

/-- Output of the kind-independent deterministic rectangle cutter (`"bandRefineCells"`,
`"bandTraceRail"` twice, and `"bandCutRect"`). -/
structure StripRectDetOut where
  M_rect : NodeMap
  f_rect : ℕ
  rectCells : List Cell
  x1 : ℕ
  xR : ℕ
  yR : ℕ
  y1 : ℕ
  inX : List ℕ
  inY : List ℕ
  inR : List ℕ
  inL : List ℕ

/-- Inner peel step of `stripRectDet`, separated to keep `M_rim` out of nested `let` chains. -/
@[expose] noncomputable def stripRectPeelDet (cells_st : List Cell) (faceAs_st : List ℕ)
    (M_rim : NodeMap) (r_rim : Fin M_rim.F) (lenX i1 iR jR j1 : ℕ)
    (trR trL : List ℕ × List ℕ) (embV embE : ℕ → ℕ) :
    NodeMap × ℕ × List Cell × List ℕ × List ℕ :=
  let Γ_rect := rectBoundaryCycleDet M_rim r_rim lenX i1 iR jR j1
    (lcFlagsFin M_rim trR.1) (lcFlagsFin M_rim trL.1)
  let f_side := rectInteriorSeedDet M_rim r_rim i1
  let side_rect := lcSideMaskDet M_rim.toMap Γ_rect f_side
  let M_rect := rectPeelMapDet M_rim Γ_rect side_rect embV
  let otn_rect := oldToNewTable M_rim.toMap side_rect
  let kept_rect := keptFlagsBySide M_rim.toMap side_rect
  let C_rect := alignCycleBySideDet M_rim.toMap Γ_rect side_rect
  let f_rect := kept_rect.idxOf (M_rim.t2 (C_rect.getD 0 f_side))
  let rectCells := rectKeptCellsDet cells_st (fun k => faceAs_st.getD (k + 1) 0)
    side_rect otn_rect embV embE
  (M_rect, f_rect, rectCells, trR.2.tail.dropLast.map embV, trL.2.tail.dropLast.map embV)

/-- Kind-independent deterministic rectangle cut: runs `findRimCornersDet`, `stripTracedMapDet`,
`tracePathDet` (on the right path and reversed left path), `NodeMap.rimFold`, and
`stripRectPeelDet` (`rectBoundaryCycleDet`, `rectPeelMapDet`, `rectKeptCellsDet`). -/
@[expose] noncomputable def stripRectDet (G : Graph) (M_V M_E X' Y' : List ℕ)
    (R_sub : Rendition) (railL railR : Path) : StripRectDetOut :=
  let S_sub := stripRenumberedSociety G M_V M_E X' Y'
  let origV := subOrigV G.n (markPred M_V)
  let origE := maskOrigE G M_E
  let vInv (v : ℕ) : ℕ := (ascInvTable G.n origV).getD v 0
  let eInv (e : ℕ) : ℕ := (ascInvTable G.m origE).getD e 0
  let embV (u : ℕ) : ℕ := origV.getD u 0
  let embE (i : ℕ) : ℕ := origE.getD i 0
  let i1 := X'.idxOf railL.first
  let iR := X'.idxOf railR.first
  let jR := Y'.idxOf railR.last
  let j1 := Y'.idxOf railL.last
  let fallback : StripRectDetOut :=
    { M_rect := R_sub.map, f_rect := 0, rectCells := []
      x1 := railL.first, xR := railR.first, yR := railR.last, y1 := railL.last
      inX := (X'.drop (i1 + 1)).take (iR - i1 - 1)
      inY := (Y'.drop (jR + 1)).take (j1 - jR - 1)
      inR := [], inL := [] }
  if hOut : R_sub.outer < R_sub.map.F then
    let cs₁ := findRimCornersDet R_sub.map ⟨R_sub.outer, hOut⟩ S_sub.sites
    let M₁ := R_sub.map.rimFold cs₁
    let M_tr := stripTracedMapDet R_sub cs₁
    let f_tr := R_sub.map.F + 2
    if hftr : f_tr < M_tr.F then
      let f_dummy := if hd : R_sub.map.F + 2 < M₁.F then (M₁.t2 ⟨R_sub.map.F + 2, hd⟩).1 else 0
      let cells_tr := { ports := [], verts := [], edges := [], face := f_dummy } :: R_sub.cells
      let isNode_tr := lcIsNodeFn M_tr S_sub.graph.n
      let edgeCell_tr := lcEdgeCellFn R_sub.cells S_sub.graph.m
      let chordOf_tr (k a b : ℕ) : ℕ := lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b
      let trR := tracePathDet (pullPath vInv eInv railR) isNode_tr edgeCell_tr chordOf_tr
      let trL := tracePathDet (pullPath vInv eInv railL).reverse isNode_tr edgeCell_tr chordOf_tr
      let M_rim := M_tr.rimFold (findRimCornersDet M_tr ⟨f_tr, hftr⟩ S_sub.sites)
      if hrim : M_tr.F + 2 < M_rim.F then
        let res := stripRectPeelDet R_sub.cells (lcRefineFaceAs M₁.F M_tr cells_tr 0)
          M_rim ⟨M_tr.F + 2, hrim⟩ X'.length i1 iR jR j1 trR trL embV embE
        { fallback with
          M_rect := res.1, f_rect := res.2.1, rectCells := res.2.2.1
          inR := res.2.2.2.1, inL := res.2.2.2.2 }
      else fallback
    else fallback
  else fallback

set_option maxHeartbeats 600000 in
/-- **Kind-independent rectangle certificate (`stripRectDet_cert`):** for any `DrawnIsolatedStrip`
`st` and renumbered vortex-free disk rendition `R_sub` on `stripRenumberedSociety`, the
deterministic pipeline `stripRectDet` (`stripTracedMapDet`, `tracePathDet` twice, `stripRectPeelDet`
via `rectBoundaryCycleDet`, `rectPeelMapDet`, and `rectKeptCellsDet`) produces a
`RetainedRectData S Z m hm st` whose `M_rect`, `f_rect`, `rectCells`, `V_rect`, `E_rect`, corners
`(x1, xR, yR, y1)`, and interior sides `(inX, inR, inY, inL)` all match `stripRectDet` verbatim. -/
theorem stripRectDet_cert {S : Society} (hS : S.IsValid) {Z : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    (st : DrawnIsolatedStrip S Z m (by wr_omega))
    (hrails_path : ∀ k : Fin m, (st.rails k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hrails_proper : ∀ k : Fin m, ∀ v ∈ (st.rails k).inner, v ∉ S.sites)
    (hrails_disj : ∀ a b : Fin m, a ≠ b →
      Disjoint {v | v ∈ (st.rails a).verts} {v | v ∈ (st.rails b).verts})
    {M_V M_E : List ℕ}
    (hV : ∀ v, v ∈ st.V_st ↔ v < S.graph.n ∧ M_V.getD v 0 ≠ 0)
    (hE : ∀ e, e ∈ st.E_st ↔ e < S.graph.m ∧ M_E.getD e 0 ≠ 0)
    {R_sub : Rendition}
    (hR_sub : R_sub.IsRendition (stripRenumberedSociety S.graph M_V M_E st.X' st.Y'))
    (hR_sub_ord : ∀ c ∈ R_sub.cells, c.ports.length ≤ 3) :
    let out := stripRectDet S.graph M_V M_E st.X' st.Y' R_sub
      (st.rails ⟨1, by wr_omega⟩) (st.rails ⟨m - 2, by wr_omega⟩)
    ∃ rect : RetainedRectData S Z m hm st,
      rect.M_rect = out.M_rect ∧
      rect.f_rect.1 = out.f_rect ∧
      rect.rectCells = out.rectCells ∧
      rect.x1 = out.x1 ∧
      rect.xR = out.xR ∧
      rect.yR = out.yR ∧
      rect.y1 = out.y1 ∧
      rect.inX = out.inX ∧
      rect.inY = out.inY ∧
      rect.inR = out.inR ∧
      rect.inL = out.inL ∧
      (∀ v, v ∈ rect.V_rect ↔ rect.M_rect.IsNode v ∨ ∃ c ∈ rect.rectCells, v ∈ c.verts) ∧
      (∀ e, e ∈ rect.E_rect ↔ ∃ c ∈ rect.rectCells, e ∈ c.edges) := by
  classical
  intro out
  let S_sub := stripRenumberedSociety S.graph M_V M_E st.X' st.Y'
  let origV := subOrigV S.graph.n (markPred M_V)
  let origE := maskOrigE S.graph M_E
  let vInv (v : ℕ) : ℕ := (ascInvTable S.graph.n origV).getD v 0
  let eInv (e : ℕ) : ℕ := (ascInvTable S.graph.m origE).getD e 0
  let embV (u : ℕ) : ℕ := origV.getD u 0
  let embE (i : ℕ) : ℕ := origE.getD i 0
  have hOut : R_sub.outer < R_sub.map.F := hR_sub.outer_appears.1
  let cs₁ := findRimCornersDet R_sub.map ⟨R_sub.outer, hOut⟩ S_sub.sites
  let M₁ := R_sub.map.rimFold cs₁
  let M_tr := stripTracedMapDet R_sub cs₁
  let f_tr := R_sub.map.F + 2
  let f_dummy := if hd : R_sub.map.F + 2 < M₁.F then (M₁.t2 ⟨R_sub.map.F + 2, hd⟩).1 else 0
  let cells_tr := { ports := [], verts := [], edges := [], face := f_dummy } :: R_sub.cells
  let isNode_tr := lcIsNodeFn M_tr S_sub.graph.n
  let edgeCell_tr := lcEdgeCellFn R_sub.cells S_sub.graph.m
  let chordOf_tr (k a b : ℕ) : ℕ := lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b
  let faceAs_st := lcRefineFaceAs M₁.F M_tr cells_tr 0
  let trR := tracePathDet (pullPath vInv eInv (st.rails ⟨m - 2, by wr_omega⟩)) isNode_tr edgeCell_tr chordOf_tr
  let trL := tracePathDet (pullPath vInv eInv (st.rails ⟨1, by wr_omega⟩)).reverse isNode_tr edgeCell_tr chordOf_tr
  let i1 := st.X'.idxOf (st.rails ⟨1, by wr_omega⟩).first
  let iR := st.X'.idxOf (st.rails ⟨m - 2, by wr_omega⟩).first
  let jR := st.Y'.idxOf (st.rails ⟨m - 2, by wr_omega⟩).last
  let j1 := st.Y'.idxOf (st.rails ⟨1, by wr_omega⟩).last
  -- 1. Build `embS` via `stripRenumberedEmbed` and verify `S_sub.IsValid`, `hvL`, `hvR`, `heR`.
  let embS : SocietyEmbed S_sub S.graph st.V_st st.E_st (st.X' ++ st.Y') :=
    stripRenumberedEmbed hV hE st.hE_ends (fun v hv => st.hsites_in v (List.mem_append.mp hv))
  have hXY_nd : (st.X' ++ st.Y').Nodup :=
    List.nodup_append.mpr ⟨st.hX'_nd, st.hY'_nd, fun a ha b hb hab =>
      Set.disjoint_left.mp st.hXY'_disj ha (hab ▸ hb)⟩
  have hS_sub : S_sub.IsValid := by
    refine ⟨?_, List.Nodup.of_map embS.vEmb (by rw [embS.hsites]; exact hXY_nd), fun u hu => ?_⟩
    · intro e he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hi' : i < origE.length := by rw [← maskSubGraph_m S.graph M_V M_E]; exact hi
      obtain ⟨hlt, hMe⟩ := maskOrigE_getD_lt_and_pred hi'
      obtain ⟨_, h1, h2⟩ := st.hE_ends _ ((hE _).mpr ⟨hlt, hMe⟩)
      have hsub : S_sub.graph.edges[i]'hi =
          (subNewId (markPred M_V) (S.graph.edges.getD (origE.getD i 0) (0, 0)).1,
           subNewId (markPred M_V) (S.graph.edges.getD (origE.getD i 0) (0, 0)).2) := by
        change (maskSubGraph S.graph M_V M_E).edges[i]'hi = _
        simp only [maskSubGraph, List.getElem_map, List.getD_eq_getElem _ _ hi']; rfl
      rw [hsub, List.getD_eq_getElem _ _ hlt]
      exact ⟨subNewId_lt ((hV _).mp h1).1 (decide_eq_true ((hV _).mp h1).2),
             subNewId_lt ((hV _).mp h2).1 (decide_eq_true ((hV _).mp h2).2)⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      have hvv := (hV v).mp (st.hsites_in v (List.mem_append.mp hv))
      exact subNewId_lt hvv.1 (decide_eq_true hvv.2)
  have horigV_nd : origV.Nodup := List.nodup_range.filter _
  have horigE_nd : origE.Nodup := maskOrigE_nodup S.graph M_E
  have hvL : ∀ u < S_sub.graph.n, vInv (embS.vEmb u) = u := fun u hu => by
    have hlt : origV.getD u 0 < S.graph.n := embS.hv_lt u hu
    have hu' : u < origV.length := hu
    change (ascInvTable S.graph.n origV).getD (origV.getD u 0) 0 = u
    rw [ascInvTable_getD _ _ hlt, List.getD_eq_getElem origV 0 hu', List.Nodup.idxOf_getElem horigV_nd]
  have hvR : ∀ v ∈ st.V_st, embS.vEmb (vInv v) = v ∧ vInv v < S_sub.graph.n := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := (embS.hv_img v).mp hv; rw [hvL u hu]; exact ⟨rfl, hu⟩
  have heL : ∀ i < S_sub.graph.m, eInv (embS.eEmb i) = i := fun i hi => by
    have hlt : origE.getD i 0 < S.graph.m := embS.he_lt i hi
    have hi' : i < origE.length := by rw [← maskSubGraph_m S.graph M_V M_E]; exact hi
    change (ascInvTable S.graph.m origE).getD (origE.getD i 0) 0 = i
    rw [ascInvTable_getD _ _ hlt, List.getD_eq_getElem origE 0 hi', List.Nodup.idxOf_getElem horigE_nd]
  have heR : ∀ e ∈ st.E_st, embS.eEmb (eInv e) = e ∧ eInv e < S_sub.graph.m := fun e he => by
    obtain ⟨i, hi, rfl⟩ := (embS.he_img e).mp he; rw [heL i hi]; exact ⟨rfl, hi⟩
  have hΩ_len4 : 4 ≤ S_sub.sites.length := by
    have hXlen : m ≤ st.X'.length := by have := st.hX'_sub.length_le; simpa using this
    have hYlen : m ≤ st.Y'.length := by have := st.hY'_sub.length_le; simpa using this
    have hlen : S_sub.sites.length = (st.X' ++ st.Y').length := by
      have := congrArg List.length embS.hsites; simpa using this
    simp only [List.length_append] at hlen; wr_omega
  -- 2. Closed-form deterministic traced boundary cycle `rim`.
  obtain ⟨hf1_lt, hftr, rim, _, hT_map, _, hMrim_eq, hr_rim_val, hembR_val, hT_meta⟩ :=
    stripTracedRimDet_closed hS_sub hR_sub hR_sub_ord hΩ_len4
  have hhrim : M_tr.F + 2 < (M_tr.rimFold (findRimCornersDet M_tr ⟨f_tr, hftr⟩ S_sub.sites)).F := by
    rw [← hMrim_eq, ← hr_rim_val]; exact rim.r_rim.2
  -- 3. Deterministic traced right/left paths `trR_data`, `trL_data`.
  have hpull_path : ∀ k : Fin m, (pullPath vInv eInv (st.rails k)).IsPathIn S_sub.graph {v | v < S_sub.graph.n} {e | e < S_sub.graph.m} := fun k => by
    have hp := hrails_path k
    exact pullPath_isPathIn embS hS_sub hvR heR ⟨hp.1, hp.2.1, hp.2.2.1, fun v hv => st.hrails_V k v hv, fun i => by
      obtain ⟨hlt, _, hJ⟩ := hp.2.2.2.2 i
      exact ⟨hlt, st.hrails_E k _ (List.getElem_mem i.2), hJ⟩⟩
  have hpull_len2 : ∀ k : Fin m, 2 ≤ (pullPath vInv eInv (st.rails k)).verts.length := fun k => by
    have hne : (st.rails k).first ≠ (st.rails k).last := fun heq =>
      Set.disjoint_left.mp st.hXY'_disj (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k, rfl⟩))
        (heq ▸ st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)))
    have hge2 : 2 ≤ (st.rails k).verts.length := by
      by_contra hlt
      cases hv : (st.rails k).verts with
      | nil => exact (hrails_path k).1 hv
      | cons a tl => cases tl with
        | nil => exact hne (by simp [Path.first, Path.last, hv])
        | cons _ _ => simp [hv] at hlt
    simpa [pullPath] using hge2
  have hsite_node : ∀ u ∈ S_sub.sites, rim.R_rim.map.IsNode u := fun u hu => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨_, r0, _, pos0, _, _, hlab0⟩ := rim.hR_rim.outer_appears
    exact ⟨rim.R_rim.map.faceStep^[pos0 ⟨k, hk⟩] r0, hlab0 ⟨k, hk⟩⟩
  have hmem_site : ∀ v ∈ st.X' ++ st.Y', vInv v ∈ S_sub.sites := fun v hv => by
    rw [← embS.hsites, List.mem_map] at hv; obtain ⟨u, hu, rfl⟩ := hv; rwa [hvL u (hS_sub.2.2 u hu)]
  have hpull_first_site : ∀ k : Fin m, (pullPath vInv eInv (st.rails k)).first ∈ S_sub.sites := fun k =>
    (pullPath_first_eq vInv eInv (hrails_path k).1).symm ▸
      hmem_site _ (List.mem_append_left _ (st.hX'_sub.subset (List.mem_ofFn.mpr ⟨k, rfl⟩)))
  have hpull_last_site : ∀ k : Fin m, (pullPath vInv eInv (st.rails k)).last ∈ S_sub.sites := fun k =>
    (pullPath_last_eq vInv eInv (hrails_path k).1).symm ▸
      hmem_site _ (List.mem_append_right _ (st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩))))
  have hisNode_spec : ∀ v < S_sub.graph.n, isNode_tr v = true ↔ rim.R_rim.map.IsNode v := fun v hv => by
    dsimp only [isNode_tr, M_tr, cs₁]; rw [← hT_map]
    exact (lcIsNodeFn_spec rim.T_st.map S_sub.graph.n hv).trans (rim.T_st.isNode_iff v)
  have hedgeCell_spec : ∀ e < S_sub.graph.m,
      ∃ h : edgeCell_tr e + 1 < rim.R_rim.cells.length, e ∈ (rim.R_rim.cells[edgeCell_tr e + 1]'h).edges := fun e he => by
    have hlt := lcEdgeCellFn_rendition hR_sub he
    have hci_lt : edgeCell_tr e < R_sub.cells.length := by
      rw [show edgeCell_tr e = (Rendition.cellOfEdge hR_sub he).1 from hlt]; exact (Rendition.cellOfEdge hR_sub he).2
    refine ⟨by rw [rim.hR_rim_len]; wr_omega, ?_⟩
    rw [(rim.hR_rim_cells ⟨edgeCell_tr e, hci_lt⟩ (by rw [rim.hR_rim_len]; wr_omega)).2.2]
    have hce : (⟨edgeCell_tr e, hci_lt⟩ : Fin R_sub.cells.length) = Rendition.cellOfEdge hR_sub he := Fin.ext hlt
    rw [congrArg (fun j : Fin R_sub.cells.length => R_sub.cells[j]) hce]
    exact Rendition.cellOfEdge_mem hR_sub he
  have hchord_spec : ∀ (i : Fin rim.R_rim.cells.length) (hi : i.1 ≠ rim.R_rim.center) (u v : ℕ),
      u ∈ rim.R_rim.cells[i].ports → v ∈ rim.R_rim.cells[i].ports → u ≠ v →
      (fun k a b => chordOf_tr (k - 1) a b) i.1 u v = ((rim.T_st.cellData i hi).chord u v).1 := by
    intro i hi u v hu hv huv
    have hne0 : i.1 ≠ 0 := by rw [← rim.hR_rim_c0]; exact hi
    have hi1 : i.1 - 1 < R_sub.cells.length := by have hlen := rim.hR_rim_len; have hi2 := i.2; wr_omega
    have hi_eq : (i.1 - 1) + 1 = i.1 := by wr_omega
    have hifin : (⟨(i.1 - 1) + 1, by rw [hi_eq]; exact i.2⟩ : Fin rim.R_rim.cells.length) = i := Fin.ext hi_eq
    have hp_eq : rim.R_rim.cells[i].ports = (R_sub.cells[i.1 - 1]'hi1).ports := by
      simpa only [Fin.getElem_fin, hi_eq] using (rim.hR_rim_cells ⟨i.1 - 1, hi1⟩ (by rw [hi_eq]; exact i.2)).1
    have hch := (hT_meta ⟨i.1 - 1, hi1⟩ (by rw [hi_eq]; exact i.2) (by rw [hi_eq]; exact hi)).2
      u (hp_eq ▸ hu) v (hp_eq ▸ hv) huv
    have hcells_tr_eq : cells_tr = { ports := [], verts := [], edges := [], face := (M₁.t2 ⟨R_sub.map.F + 2, hf1_lt⟩).1 } :: R_sub.cells := by
      simp only [cells_tr, f_dummy]; rw [dite_eq_left hf1_lt]
    have hcd_eq : ∀ (j : Fin rim.R_rim.cells.length) (hj : j.1 ≠ rim.R_rim.center), j = i →
        ((rim.T_st.cellData j hj).chord u v).1 = ((rim.T_st.cellData i hi).chord u v).1 := fun j hj h => by subst h; rfl
    rw [← hcd_eq ⟨(i.1 - 1) + 1, by rw [hi_eq]; exact i.2⟩ (by dsimp; rw [hi_eq]; exact hi) hifin, hch]
    simp only [chordOf_tr, hcells_tr_eq]; rfl
  have htr_fn_eq : ∀ P, tracePathDet P isNode_tr (fun e => edgeCell_tr e + 1) (fun k a b => chordOf_tr (k - 1) a b) =
      tracePathDet P isNode_tr edgeCell_tr chordOf_tr := fun P => by
    unfold tracePathDet; simp only [Nat.add_sub_cancel]
  have hR_rim_c_empty : (rim.R_rim.cells[rim.R_rim.center]'rim.hR_rim_cyl.1).edges = [] := by
    have h0 : rim.R_rim.cells[rim.R_rim.center]'rim.hR_rim_cyl.1 =
        rim.R_rim.cells[0]'(by rw [rim.hR_rim_len]; wr_omega) := by congr 1; exact rim.hR_rim_c0
    rw [h0]; exact (rim.hR_rim_0 _).2
  obtain ⟨trR_data, hΦR_map, hndsR_eq⟩ := tracedRailData_of_tracePathDet
    (chordOf := fun k a b => chordOf_tr (k - 1) a b)
    rim.T_st rim.hR_rim rim.hR_rim_cyl (hpull_path ⟨m - 2, by wr_omega⟩)
    (hpull_len2 ⟨m - 2, by wr_omega⟩) (hsite_node _ (hpull_first_site ⟨m - 2, by wr_omega⟩))
    (hsite_node _ (hpull_last_site ⟨m - 2, by wr_omega⟩))
    (fun _ _ h => List.not_mem_nil (hR_rim_c_empty ▸ h))
    hisNode_spec hedgeCell_spec hchord_spec (htr_fn_eq _)
  obtain ⟨trL_data, hΦL_map, hndsL_eq⟩ := tracedRailData_of_tracePathDet
    (chordOf := fun k a b => chordOf_tr (k - 1) a b)
    rim.T_st rim.hR_rim rim.hR_rim_cyl (Path.reverse_isPathIn (hpull_path ⟨1, by wr_omega⟩))
    (by simpa [Path.reverse] using hpull_len2 ⟨1, by wr_omega⟩)
    (by rw [Path.reverse_first (hpull_path ⟨1, by wr_omega⟩).1]; exact hsite_node _ (hpull_last_site ⟨1, by wr_omega⟩))
    (by rw [Path.reverse_last (hpull_path ⟨1, by wr_omega⟩).1]; exact hsite_node _ (hpull_first_site ⟨1, by wr_omega⟩))
    (fun _ _ h => List.not_mem_nil (hR_rim_c_empty ▸ h))
    hisNode_spec hedgeCell_spec hchord_spec (htr_fn_eq _)
  -- 4. Call `stripRectDet_build_rect` and match `out = stripRectDet ...`.
  obtain ⟨rect, hrect_M, hrect_f, hrect_cells, hx1, hxR, hyR, hy1, hinX, hinY, hinR, hinL, hV_r, hE_r⟩ :=
    stripRectDet_build_rect hS hm st hrails_path hrails_proper hrails_disj
      S_sub embS vInv eInv R_sub hS_sub hvL hvR heR hR_sub hR_sub_ord rim trR_data trL_data
  have hembV_eq : embS.vEmb = embV := rfl
  have hembE_eq : embS.eEmb = embE := rfl
  rw [hembV_eq] at hrect_M hrect_cells hinR hinL
  rw [hembE_eq] at hrect_cells
  let M_rim_det := M_tr.rimFold (findRimCornersDet M_tr ⟨f_tr, hftr⟩ S_sub.sites)
  let r_rim_det : Fin M_rim_det.F := ⟨M_tr.F + 2, hhrim⟩
  have hout_eq :
      out = { M_rect := (stripRectPeelDet R_sub.cells faceAs_st M_rim_det r_rim_det st.X'.length i1 iR jR j1 trR trL embV embE).1
              f_rect := (stripRectPeelDet R_sub.cells faceAs_st M_rim_det r_rim_det st.X'.length i1 iR jR j1 trR trL embV embE).2.1
              rectCells := (stripRectPeelDet R_sub.cells faceAs_st M_rim_det r_rim_det st.X'.length i1 iR jR j1 trR trL embV embE).2.2.1
              x1 := (st.rails ⟨1, by wr_omega⟩).first, xR := (st.rails ⟨m - 2, by wr_omega⟩).first
              yR := (st.rails ⟨m - 2, by wr_omega⟩).last, y1 := (st.rails ⟨1, by wr_omega⟩).last
              inX := (st.X'.drop (i1 + 1)).take (iR - i1 - 1)
              inY := (st.Y'.drop (jR + 1)).take (j1 - jR - 1)
              inR := (stripRectPeelDet R_sub.cells faceAs_st M_rim_det r_rim_det st.X'.length i1 iR jR j1 trR trL embV embE).2.2.2.1
              inL := (stripRectPeelDet R_sub.cells faceAs_st M_rim_det r_rim_det st.X'.length i1 iR jR j1 trR trL embV embE).2.2.2.2 } := by
    unfold out stripRectDet
    rw [dite_eq_left hOut, dite_eq_left hftr, dite_eq_left hhrim]
  have hΦ_emb : ∀ (Φ : List (Fin rim.T_st.map.F)) (zs : List ℕ), Φ.map Fin.val = zs →
      Φ.map rim.embR = lcFlagsFin rim.M_rim zs := fun Φ zs hmap => by
    have hlt : ∀ z ∈ zs, z < rim.M_rim.F := fun z hz => by
      rw [← hmap, List.mem_map] at hz; obtain ⟨x, _, rfl⟩ := hz; exact (hembR_val x) ▸ (rim.embR x).2
    have hlc := lcFlagsFin_of_lt rim.M_rim zs hlt
    apply List.ext_getElem
    · have := congrArg List.length hlc; simp only [List.length_map] at this; rw [List.length_map, this, ← hmap, List.length_map]
    · intro k h1 h2
      have hk : k < zs.length := by rw [← hmap, List.length_map]; exact (List.length_map _ ▸ h1)
      apply Fin.ext
      have hget := congrArg (fun l : List ℕ => l.getD k 0) hlc
      rw [List.getD_eq_getElem _ _ (by simp [h2]), List.getElem_map, List.getD_eq_getElem _ _ hk] at hget
      have hmk := congrArg (fun l : List ℕ => l.getD k 0) hmap
      rw [List.getD_eq_getElem _ _ (by simp; exact List.length_map _ ▸ h1), List.getElem_map, List.getD_eq_getElem _ _ hk] at hmk
      rw [hget, List.getElem_map, hembR_val, hmk]
  have hΓ_s_eq : stripRectCycle hm st rim trR_data.Φ trL_data.Φ =
      rectBoundaryCycleDet rim.M_rim rim.r_rim st.X'.length i1 iR jR j1
        (lcFlagsFin rim.M_rim trR.1) (lcFlagsFin rim.M_rim trL.1) := by
    unfold stripRectCycle rectBoundaryCycleDet
    rw [hΦ_emb trR_data.Φ trR.1 hΦR_map, hΦ_emb trL_data.Φ trL.1 hΦL_map]
  have hcellFace_eq : ∀ k < R_sub.cells.length,
      (if hk : k < R_sub.cells.length then
        (rim.embR (rim.T_st.shrunkFace (fun _ => false) ⟨k + 1, by rw [rim.hR_rim_len]; wr_omega⟩)).1 else 0) =
      faceAs_st.getD (k + 1) 0 := fun k hk => by
    rw [dite_eq_left hk, hembR_val]
    have hi : k + 1 < rim.R_rim.cells.length := by rw [rim.hR_rim_len]; wr_omega
    have hne : k + 1 ≠ rim.R_rim.center := by rw [rim.hR_rim_c0]; wr_omega
    have h1 : (rim.T_st.shrunkFace (fun _ => false) ⟨k + 1, hi⟩).1 = (rim.T_st.cellData ⟨k + 1, hi⟩ hne).faceA.1 := by
      dsimp only [TracedMap.shrunkFace]; rw [dite_eq_right hne]; rfl
    rw [h1, (hT_meta ⟨k, hk⟩ hi hne).1]
    simp only [faceAs_st, cells_tr, f_dummy]; rw [dite_eq_left hf1_lt]
  have hcells_congr : ∀ side otn,
      rectKeptCellsDet R_sub.cells (fun k =>
        if hk : k < R_sub.cells.length then
          (rim.embR (rim.T_st.shrunkFace (fun _ => false) ⟨k + 1, by rw [rim.hR_rim_len]; wr_omega⟩)).1 else 0)
        side otn embV embE =
      rectKeptCellsDet R_sub.cells (fun k => faceAs_st.getD (k + 1) 0) side otn embV embE := fun side otn => by
    unfold rectKeptCellsDet
    have hfilt : (List.range R_sub.cells.length).filter (fun k =>
        decide (side.getD (if hk : k < R_sub.cells.length then
          (rim.embR (rim.T_st.shrunkFace (fun _ => false) ⟨k + 1, by rw [rim.hR_rim_len]; wr_omega⟩)).1 else 0) 0 = 1)) =
        (List.range R_sub.cells.length).filter (fun k => decide (side.getD (faceAs_st.getD (k + 1) 0) 0 = 1)) :=
      List.filter_congr fun k hk => by rw [hcellFace_eq k (List.mem_range.mp hk)]
    rw [hfilt]; apply List.map_congr_left; intro k hk
    have hkl : k < R_sub.cells.length := List.mem_range.mp (List.mem_filter.mp hk).1
    simp only [hcellFace_eq k hkl]
  have hpeel_eq : stripRectPeelDet R_sub.cells faceAs_st rim.M_rim rim.r_rim st.X'.length i1 iR jR j1 trR trL embV embE =
      stripRectPeelDet R_sub.cells faceAs_st M_rim_det r_rim_det st.X'.length i1 iR jR j1 trR trL embV embE := by
    have htr : ∀ (M0 : NodeMap) (r0 : Fin M0.F), M0 = M_rim_det → r0.1 = r_rim_det.1 →
        stripRectPeelDet R_sub.cells faceAs_st M0 r0 st.X'.length i1 iR jR j1 trR trL embV embE =
        stripRectPeelDet R_sub.cells faceAs_st M_rim_det r_rim_det st.X'.length i1 iR jR j1 trR trL embV embE := by
      intro M0 r0 hM0 hr0; subst hM0; have : r0 = r_rim_det := Fin.ext hr0; subst this; rfl
    exact htr rim.M_rim rim.r_rim hMrim_eq hr_rim_val
  rw [hout_eq]
  refine ⟨rect, ?_, ?_, ?_, hx1, hxR, hyR, hy1, hinX, hinY,
    hinR.trans (by rw [hndsR_eq]; rfl), hinL.trans (by rw [hndsL_eq]; rfl), hV_r, hE_r⟩
  · rw [hrect_M, ← hpeel_eq]; unfold stripRectPeelDet; dsimp only; rw [← hΓ_s_eq]; rfl
  · rw [hrect_f, ← hpeel_eq]; unfold stripRectPeelDet; dsimp only; rw [← hΓ_s_eq]; rfl
  · rw [hrect_cells, hcells_congr, ← hpeel_eq]; unfold stripRectPeelDet; dsimp only; rw [← hΓ_s_eq]; rfl

end

end MinorDecomp
