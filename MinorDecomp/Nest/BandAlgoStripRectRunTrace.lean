/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunMath
public import MinorDecomp.Nest.BandAlgoStripRectRim
public import MinorDecomp.Nest.BandAlgoLetterKindLemmas
public import MinorDecomp.Nest.BandAlgoGlueChordsPieceRun
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The tracer of the program reads tables (`bandRect_trace_eq`)

The rectangle of a strip (`letterStripRectDet`) traces two paths in the traced map `M_tr` with
three functions: which vertices are nodes (`lcIsNodeFn`), the cell of each edge in the drawing
(`lcEdgeCellFn`), and the chord between two terminals of a cell (`lcRefineChordFn`, at the cell one
place later, since the dummy cell is in front). The program reads three tables instead: the mask
of the nodes, the cell of each edge among the cells with the dummy cell in front, and the chord
table with ten words for each cell (`chordLookup10`).

Here we show that both tracers give the same result (`bandRect_trace_eq`). The node mask is the
node function (`lcIsNodeTabEq`). The cell of an edge with the dummy cell in front is one more
than without it, since the dummy cell has no edges. Each read of the tracer is on two distinct
terminals of a cell other than the dummy cell (`bandRect_trace_query`), and there the chord table
gives the chord (`bandRect_chordLookup10_eq`): the chord from a terminal starts at a flag with the
label of that terminal (`CellRefinement.chord_lab`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

set_option maxHeartbeats 1600000 in
/-- **The tracer of the program gives the trace of the rectangle.** Let `R_sub` be an ordinary
rendition of a valid society with at least four society vertices, and `P` a path of the society with
at least two vertices, from a society vertex to a society vertex. In the traced map of `R_sub`, the
tracer that reads the node mask, the table of the cells of the edges, and the chord table gives the
same trace of `P` as the tracer of `letterStripRectDet`. -/
theorem bandRect_trace_eq {S_sub : Society} (hS_sub : S_sub.IsValid) {R_sub : Rendition}
    (hR_sub : R_sub.IsRendition S_sub) (hR_sub_ord : ∀ c ∈ R_sub.cells, c.ports.length ≤ 3)
    (hΩ_len4 : 4 ≤ S_sub.sites.length) {P : Path}
    (hP : P.IsPathIn S_sub.graph {v | v < S_sub.graph.n} {e | e < S_sub.graph.m})
    (hP_len : 2 ≤ P.verts.length) (hfirst : P.first ∈ S_sub.sites)
    (hlast : P.last ∈ S_sub.sites) :
    let cs₁ := findRimCornersDet R_sub.map ⟨R_sub.outer, hR_sub.outer_appears.1⟩ S_sub.sites
    let M₁ := R_sub.map.rimFold cs₁
    let M_tr := stripTracedMapDet R_sub cs₁
    let f_dummy := if hd : R_sub.map.F + 2 < M₁.F then (M₁.t2 ⟨R_sub.map.F + 2, hd⟩).1 else 0
    let cells_tr := { ports := [], verts := [], edges := [], face := f_dummy } :: R_sub.cells
    tracePathDet P (fun v => decide ((lcNodeMaskDet M_tr S_sub.graph.n).getD v 0 ≠ 0))
        (fun e => (lcEdgeCellTabDet cells_tr S_sub.graph.m).getD e 0)
        (chordLookup10 (lcRefineChordTabDet M₁.F M_tr cells_tr cells_tr.length)) =
      tracePathDet P (lcIsNodeFn M_tr S_sub.graph.n) (lcEdgeCellFn R_sub.cells S_sub.graph.m)
        (fun k a b => lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b) := by
  intro cs₁ M₁ M_tr f_dummy cells_tr
  obtain ⟨hf1_lt, _, rim, hcells, hT_map, _, _, _, _, hT_meta⟩ :=
    stripTracedRimDet_closed hS_sub hR_sub hR_sub_ord hΩ_len4
  have hcells_tr : cells_tr =
      { ports := [], verts := [], edges := [], face := (M₁.t2 ⟨R_sub.map.F + 2, hf1_lt⟩).1 } ::
        R_sub.cells := by
    simp only [cells_tr, f_dummy]; rw [dite_eq_left hf1_lt]
  have hRc : rim.R_rim.cells = cells_tr := hcells.trans hcells_tr.symm
  have hlen_tr : cells_tr.length = R_sub.cells.length + 1 := rfl
  -- The node mask is the node function.
  have hisN : (fun v => decide ((lcNodeMaskDet M_tr S_sub.graph.n).getD v 0 ≠ 0)) =
      lcIsNodeFn M_tr S_sub.graph.n := funext fun v => lcIsNodeTabEq M_tr S_sub.graph.n v
  rw [hisN]
  -- Move the shift by one from the chord to the cell of the edge.
  have hshift : tracePathDet P (lcIsNodeFn M_tr S_sub.graph.n)
      (lcEdgeCellFn R_sub.cells S_sub.graph.m)
      (fun k a b => lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b) =
      tracePathDet P (lcIsNodeFn M_tr S_sub.graph.n)
        (fun e => lcEdgeCellFn R_sub.cells S_sub.graph.m e + 1)
        (lcRefineChordFn M₁.F M_tr cells_tr 0) := by
    unfold tracePathDet; rfl
  rw [hshift]
  -- The facts that the tracer needs.
  have hisNode_spec : ∀ v < S_sub.graph.n,
      lcIsNodeFn M_tr S_sub.graph.n v = true ↔ rim.R_rim.map.IsNode v := fun v hv => by
    dsimp only [M_tr, cs₁]; rw [← hT_map]
    exact (lcIsNodeFn_spec rim.T_st.map S_sub.graph.n hv).trans (rim.T_st.isNode_iff v)
  have hsite_node : ∀ u ∈ S_sub.sites, rim.R_rim.map.IsNode u := fun u hu => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨_, r0, _, pos0, _, _, hlab0⟩ := rim.hR_rim.outer_appears
    exact ⟨rim.R_rim.map.faceStep^[pos0 ⟨k, hk⟩] r0, hlab0 ⟨k, hk⟩⟩
  have hR_rim_c_empty : (rim.R_rim.cells[rim.R_rim.center]'rim.hR_rim_cyl.1).edges = [] := by
    have h0 : rim.R_rim.cells[rim.R_rim.center]'rim.hR_rim_cyl.1 =
        rim.R_rim.cells[0]'(by rw [rim.hR_rim_len]; wr_omega) := by congr 1; exact rim.hR_rim_c0
    rw [h0]; exact (rim.hR_rim_0 _).2
  -- The cell of an edge with the dummy cell in front is one more than without it.
  have hec : ∀ e < S_sub.graph.m, lcEdgeCellFn rim.R_rim.cells S_sub.graph.m e =
      lcEdgeCellFn R_sub.cells S_sub.graph.m e + 1 := fun e he => by
    have hlt := lcEdgeCellFn_rendition hR_sub he
    have hci_lt : lcEdgeCellFn R_sub.cells S_sub.graph.m e < R_sub.cells.length := by
      rw [hlt]; exact (Rendition.cellOfEdge hR_sub he).2
    have hi1 : lcEdgeCellFn R_sub.cells S_sub.graph.m e + 1 < rim.R_rim.cells.length := by
      rw [rim.hR_rim_len]; wr_omega
    have hmem : e ∈ (rim.R_rim.cells[lcEdgeCellFn R_sub.cells S_sub.graph.m e + 1]'hi1).edges := by
      rw [(rim.hR_rim_cells ⟨_, hci_lt⟩ hi1).2.2]
      have hce : (⟨lcEdgeCellFn R_sub.cells S_sub.graph.m e, hci_lt⟩ : Fin R_sub.cells.length) =
          Rendition.cellOfEdge hR_sub he := Fin.ext hlt
      rw [congrArg (fun j : Fin R_sub.cells.length => R_sub.cells[j]) hce]
      exact Rendition.cellOfEdge_mem hR_sub he
    rw [lcEdgeCellFn_rendition rim.hR_rim he]
    exact (congrArg Fin.val (Rendition.cellOfEdge_unique rim.hR_rim he (i := ⟨_, hi1⟩) hmem)).symm
  have hedgeCell : ∀ e < S_sub.graph.m, ∃ h : (lcEdgeCellTabDet cells_tr S_sub.graph.m).getD e 0 <
      rim.R_rim.cells.length,
      e ∈ (rim.R_rim.cells[(lcEdgeCellTabDet cells_tr S_sub.graph.m).getD e 0]'h).edges := by
    intro e he
    have h1 : (lcEdgeCellTabDet cells_tr S_sub.graph.m).getD e 0 =
        (Rendition.cellOfEdge rim.hR_rim he).1 := by
      rw [lcEdgeCellTabEq, ← hRc]; exact lcEdgeCellFn_rendition rim.hR_rim he
    have hgen : ∀ (i : ℕ) (hi : i < rim.R_rim.cells.length),
        i = (Rendition.cellOfEdge rim.hR_rim he).1 → e ∈ (rim.R_rim.cells[i]'hi).edges := by
      rintro i hi rfl; exact Rendition.cellOfEdge_mem rim.hR_rim he
    exact ⟨h1 ▸ (Rendition.cellOfEdge rim.hR_rim he).2, hgen _ _ h1⟩
  have hfirst_node := hsite_node _ hfirst
  have hlast_node := hsite_node _ hlast
  have hm_pos : 0 < S_sub.graph.m := by
    have hE := hP.2.2.1
    have he0 : 0 < P.edges.length := by wr_omega
    obtain ⟨hlt, -⟩ := hP.2.2.2.2 ⟨0, he0⟩
    exact lt_of_le_of_lt (Nat.zero_le _) hlt
  -- Compare the reads.
  refine (bandRect_tracePathDet_congr P (lcIsNodeFn M_tr S_sub.graph.n) _ _ _ _ ?_).symm
  intro k hk ns
  obtain ⟨hc, hne, hu, hv, huv⟩ := bandRect_trace_query rim.T_st rim.hR_rim rim.hR_rim_cyl hP hP_len
    hfirst_node hlast_node (fun _ _ h => List.not_mem_nil (hR_rim_c_empty ▸ h)) hisNode_spec
    hedgeCell k hk
  wr_set e := P.edges.getD (ns.getD k 0) 0 with he_def
  wr_set u := P.verts.getD (ns.getD k 0) 0
  wr_set v := P.verts.getD (ns.getD (k + 1) 0) 0
  have he_lt : e < S_sub.graph.m := by
    by_cases hin : ns.getD k 0 < P.edges.length
    · rw [he_def, List.getD_eq_getElem _ _ hin]
      exact (hP.2.2.2.2 ⟨_, hin⟩).1
    · rw [he_def, List.getD_eq_default _ _ (by wr_omega)]; exact hm_pos
  wr_set c := (lcEdgeCellTabDet cells_tr S_sub.graph.m).getD e 0 with hc_def
  have hc_eq : c = lcEdgeCellFn R_sub.cells S_sub.graph.m e + 1 := by
    rw [hc_def, lcEdgeCellTabEq, ← hRc]; exact hec e he_lt
  rw [← hc_eq]
  have hc_lt : c < cells_tr.length := hRc ▸ hc
  have hc0 : c ≠ 0 := by rw [← rim.hR_rim_c0]; exact hne
  have hget : rim.R_rim.cells[c]'hc = cells_tr.getD c emptyCell := by
    rw [List.getD_eq_getElem _ _ hc_lt]; congr 1
  rw [hget] at hu hv
  -- The cell `c` is cell `c - 1` of the drawing.
  have hi : c - 1 < R_sub.cells.length := by wr_omega
  have hc1 : c - 1 + 1 = c := by wr_omega
  have hports : (cells_tr.getD c emptyCell).ports = (R_sub.cells[c - 1]'hi).ports := by
    rw [List.getD_eq_getElem _ _ hc_lt]
    have hgen : ∀ (j : ℕ) (hj : j < cells_tr.length), j = c - 1 + 1 →
        cells_tr[j]'hj = R_sub.cells[c - 1]'hi := by
      rintro j hj rfl; exact List.getElem_cons_succ ..
    rw [hgen c hc_lt hc1.symm]
  have hnd : (cells_tr.getD c emptyCell).ports.Nodup := by
    rw [hports]; exact (hR_sub.2.2.2.2.1 _ (List.getElem_mem hi)).1
  have hlab : ∀ a ∈ (cells_tr.getD c emptyCell).ports, ∀ b ∈ (cells_tr.getD c emptyCell).ports,
      a ≠ b → M_tr.labN (lcRefineChordFn M₁.F M_tr cells_tr 0 c a b) = a + 1 := by
    intro a ha b hb hab
    rw [hports] at ha hb
    have hi' : c - 1 + 1 < rim.R_rim.cells.length := by rw [hc1]; exact hc
    have hne' : c - 1 + 1 ≠ rim.R_rim.center := by rw [hc1]; exact hne
    obtain ⟨-, hch⟩ := hT_meta ⟨c - 1, hi⟩ hi' hne'
    have hports' : rim.R_rim.cells[(⟨c - 1 + 1, hi'⟩ : Fin rim.R_rim.cells.length)].ports =
        (R_sub.cells[c - 1]'hi).ports := (rim.hR_rim_cells ⟨c - 1, hi⟩ hi').1
    have hl := ((rim.T_st.cellData ⟨c - 1 + 1, hi'⟩ hne').chord_lab a (hports' ▸ ha) b
      (hports' ▸ hb) hab).1
    have h2 := bandRect_labN_of_lab hl
    rw [hch a ha b hb hab, hcells_tr.symm, hc1] at h2
    have hT' : rim.T_st.map = M_tr := hT_map
    rw [hT'] at h2; exact h2
  have hd : ({ ports := [], verts := [], edges := [], face := f_dummy } : Cell).ports = [] := rfl
  rw [hlen_tr, bandRect_chordTab_dummy M₁.F M_tr hd R_sub.cells]
  exact (bandRect_chordLookup10_eq M₁.F M_tr cells_tr 0 hc_lt hc0 hnd hlab hu hv huv).symm

end

end MinorDecomp
