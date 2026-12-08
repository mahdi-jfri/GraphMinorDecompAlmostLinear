/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectCert
import all MinorDecomp.Nest.BandAlgoLetterHandleStrip
import all MinorDecomp.Nest.BandAlgoRectCutMath
import all MinorDecomp.Nest.StripRect
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The boundary of the rectangle of a strip is a cycle (`bandRect_cycle`)

The rectangle of a strip is cut out of the map `M_rim` with two boundary cycles along a list of
flags `rectBoundaryCycleDet`: the boundary cycle from path `1` to path `8n - 2` on the boundary `X`,
the trace of path `8n - 2`, the boundary cycle back on the boundary `Y`, and the trace of path `1`.
The program `bandRectCutMain` asks that this list be a cycle of the map.

The proof of `stripRectDet_cert` builds a rectangle from the same objects, and
along the way it shows that the list is a cycle. We need this fact on its own. We repeat the first
steps of that proof here: the traced map with its boundary cycles (`stripTracedRimDet_closed`) and
the two traced paths (`tracedRailData_of_tracePathDet`). Then we argue by contradiction. If the list
were not a cycle, the hypothesis of `cutDrawnStripToRect_of_choices` on the split map would be
empty, so that theorem would give a rectangle for a map with one flag. The map of a rectangle is
closed, and a map with one flag is not, since `τ₀` would fix that flag.

We also record what the proof finds on the way: the strip society is valid with at least four
society vertices, each path pulled to the strip society is a path between two society vertices with
at least two vertices, and each trace has one more node than flags, at least one flag, flags of the
traced map, and nodes that are vertices of the strip society.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-- A map with one flag, whose three involutions fix that flag. -/
private def bandRectOneFlag : NodeMap := ⟨⟨1, id, id, id⟩, fun _ => none⟩

/-- The map with one flag is not closed, since `τ₀` fixes its flag. -/
private theorem bandRectOneFlag_not_closed (lab : Fin bandRectOneFlag.F → Option ℕ) :
    ¬ ({ toMap := bandRectOneFlag.toMap, lab := lab } : NodeMap).IsValid := by
  intro h
  exact (h.1.2.2.1 ⟨0, Nat.zero_lt_one⟩).1 rfl

set_option maxHeartbeats 1600000 in
/-- **The boundary of the rectangle is a cycle.** Take a drawn strip `st` with at least four paths
in a valid society, whose paths are paths with no society vertex inside and no common vertex, and an
vortex-free drawing `R_sub` of the renumbered strip society. Build the traced map `M_tr`, trace the
paths `m - 2` and `1` in it, and add the boundary cycle. Then the boundary list
`rectBoundaryCycleDet` of the rectangle is a cycle of the map `M_rim` with the boundary cycle. Each
trace has one more node than flags and at least one flag. Its flags are flags of `M_tr`, and its
nodes are vertices of the strip society. On the way we find that the strip society is valid with at
least four society vertices, and that each path, pulled to the strip society, is a path with at
least two vertices from a society vertex to a society vertex. -/
theorem bandRect_cycle {S : Society} (hS : S.IsValid) {Z : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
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
    let S_sub := stripRenumberedSociety S.graph M_V M_E st.X' st.Y'
    let origV := subOrigV S.graph.n (markPred M_V)
    let origE := maskOrigE S.graph M_E
    let vInv (v : ℕ) : ℕ := (ascInvTable S.graph.n origV).getD v 0
    let eInv (e : ℕ) : ℕ := (ascInvTable S.graph.m origE).getD e 0
    let cs₁ := findRimCornersDet R_sub.map ⟨R_sub.outer, hR_sub.outer_appears.1⟩ S_sub.sites
    let M₁ := R_sub.map.rimFold cs₁
    let M_tr := stripTracedMapDet R_sub cs₁
    let f_dummy := if hd : R_sub.map.F + 2 < M₁.F then (M₁.t2 ⟨R_sub.map.F + 2, hd⟩).1 else 0
    let cells_tr := { ports := [], verts := [], edges := [], face := f_dummy } :: R_sub.cells
    let isNode_tr := lcIsNodeFn M_tr S_sub.graph.n
    let edgeCell_tr := lcEdgeCellFn R_sub.cells S_sub.graph.m
    let chordOf_tr (k a b : ℕ) : ℕ := lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b
    let trR := tracePathDet (pullPath vInv eInv (st.rails ⟨m - 2, by wr_omega⟩)) isNode_tr edgeCell_tr chordOf_tr
    let trL := tracePathDet (pullPath vInv eInv (st.rails ⟨1, by wr_omega⟩)).reverse isNode_tr edgeCell_tr chordOf_tr
    let i1 := st.X'.idxOf (st.rails ⟨1, by wr_omega⟩).first
    let iR := st.X'.idxOf (st.rails ⟨m - 2, by wr_omega⟩).first
    let jR := st.Y'.idxOf (st.rails ⟨m - 2, by wr_omega⟩).last
    let j1 := st.Y'.idxOf (st.rails ⟨1, by wr_omega⟩).last
    ∃ (hftr : R_sub.map.F + 2 < M_tr.F),
      let M_rim := M_tr.rimFold (findRimCornersDet M_tr ⟨R_sub.map.F + 2, hftr⟩ S_sub.sites)
      ∃ (hrim : M_tr.F + 2 < M_rim.F),
        M_rim.toMap.IsCycle (rectBoundaryCycleDet M_rim ⟨M_tr.F + 2, hrim⟩ st.X'.length i1 iR jR j1
          (lcFlagsFin M_rim trR.1) (lcFlagsFin M_rim trL.1)) ∧
        trR.2.length = trR.1.length + 1 ∧ 0 < trR.1.length ∧ (∀ z ∈ trR.1, z < M_tr.F) ∧
        (∀ v ∈ trR.2, v < S_sub.graph.n) ∧
        trL.2.length = trL.1.length + 1 ∧ 0 < trL.1.length ∧ (∀ z ∈ trL.1, z < M_tr.F) ∧
        (∀ v ∈ trL.2, v < S_sub.graph.n) ∧
        S_sub.IsValid ∧ 4 ≤ S_sub.sites.length ∧
        ∀ k : Fin m, (pullPath vInv eInv (st.rails k)).IsPathIn S_sub.graph
            {v | v < S_sub.graph.n} {e | e < S_sub.graph.m} ∧
          2 ≤ (pullPath vInv eInv (st.rails k)).verts.length ∧
          (pullPath vInv eInv (st.rails k)).first ∈ S_sub.sites ∧
          (pullPath vInv eInv (st.rails k)).last ∈ S_sub.sites := by
  classical
  intro S_sub origV origE vInv eInv cs₁ M₁ M_tr f_dummy cells_tr isNode_tr edgeCell_tr chordOf_tr
    trR trL i1 iR jR j1
  have hOut : R_sub.outer < R_sub.map.F := hR_sub.outer_appears.1
  let f_tr := R_sub.map.F + 2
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
  -- 4. The boundary list is a cycle, by contradiction.
  have hT_F : rim.T_st.map.F = M_tr.F := by rw [hT_map]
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
  let M_rim_det := M_tr.rimFold (findRimCornersDet M_tr ⟨f_tr, hftr⟩ S_sub.sites)
  have htr : ∀ (M0 : NodeMap) (r0 : Fin M0.F), M0 = M_rim_det → r0.1 = M_tr.F + 2 →
      (M0.toMap.IsCycle (rectBoundaryCycleDet M0 r0 st.X'.length i1 iR jR j1
        (lcFlagsFin M0 trR.1) (lcFlagsFin M0 trL.1)) ↔
      M_rim_det.toMap.IsCycle (rectBoundaryCycleDet M_rim_det ⟨M_tr.F + 2, hhrim⟩ st.X'.length
        i1 iR jR j1 (lcFlagsFin M_rim_det trR.1) (lcFlagsFin M_rim_det trL.1))) := by
    intro M0 r0 hM0 hr0; subst hM0
    have : r0 = ⟨M_tr.F + 2, hhrim⟩ := Fin.ext hr0
    subst this; rfl
  have hcyc : M_rim_det.toMap.IsCycle (rectBoundaryCycleDet M_rim_det ⟨M_tr.F + 2, hhrim⟩
      st.X'.length i1 iR jR j1 (lcFlagsFin M_rim_det trR.1) (lcFlagsFin M_rim_det trL.1)) := by
    by_contra hnot
    have hnot' : ¬ rim.M_rim.toMap.IsCycle (stripRectCycle hm st rim trR_data.Φ trL_data.Φ) := by
      rw [hΓ_s_eq, htr rim.M_rim rim.r_rim hMrim_eq hr_rim_val]; exact hnot
    obtain ⟨rect, hrect, -, -⟩ := cutDrawnStripToRect_of_choices hS hm st hrails_path
      hrails_proper hrails_disj S_sub embS vInv eInv R_sub hS_sub hvL hvR heR hR_sub hR_sub_ord
      rim trR_data trL_data bandRectOneFlag ⟨0, Nat.zero_lt_one⟩ (fun hc => absurd hc hnot')
    have hval := rect.hvalid
    rw [hrect] at hval
    exact bandRectOneFlag_not_closed _ hval
  dsimp only [M_rim_det, f_tr] at hcyc
  -- 5. The facts of the traces.
  have hR_nds := trR_data.hnds_len
  have hL_nds := trL_data.hnds_len
  have hR_len : trR_data.Φ.length = trR.1.length := by rw [← hΦR_map, List.length_map]
  have hL_len : trL_data.Φ.length = trL.1.length := by rw [← hΦL_map, List.length_map]
  have hflag : ∀ (Φ : List (Fin rim.T_st.map.F)) (zs : List ℕ), Φ.map Fin.val = zs →
      ∀ z ∈ zs, z < M_tr.F := fun Φ zs hmap z hz => by
    rw [← hmap, List.mem_map] at hz; obtain ⟨y, _, rfl⟩ := hz; exact hT_F ▸ y.2
  have hnode : ∀ {P : Path} (tr : TracedRailData rim.T_st P),
      P.IsPathIn S_sub.graph {v | v < S_sub.graph.n} {e | e < S_sub.graph.m} →
      ∀ v ∈ tr.nds, v < S_sub.graph.n := by
    intro P tr hP v hv
    exact hP.2.2.2.1 v ((tr.hnds_iff v).mp hv).1
  refine ⟨hftr, hhrim, hcyc, ?_, ?_, hflag _ _ hΦR_map, ?_, ?_, ?_, hflag _ _ hΦL_map, ?_,
    hS_sub, hΩ_len4, fun k => ⟨hpull_path k, hpull_len2 k, hpull_first_site k,
      hpull_last_site k⟩⟩
  · rw [← hndsR_eq, hR_nds, hR_len]
  · rw [← hR_len]; exact trR_data.hΦ_pos
  · rw [← hndsR_eq]; exact hnode trR_data (hpull_path ⟨m - 2, by wr_omega⟩)
  · rw [← hndsL_eq, hL_nds, hL_len]
  · rw [← hL_len]; exact trL_data.hΦ_pos
  · rw [← hndsL_eq]; exact hnode trL_data (Path.reverse_isPathIn (hpull_path ⟨1, by wr_omega⟩))

end

end MinorDecomp
