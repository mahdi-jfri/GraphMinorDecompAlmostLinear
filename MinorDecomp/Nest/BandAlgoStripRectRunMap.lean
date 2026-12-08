/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunMapFacts
public import MinorDecomp.Nest.BandAlgoGlueMap
public import MinorDecomp.Nest.BandAlgoGlueCells
public import MinorDecomp.Surface.PasteScan
public import MinorDecomp.Surface.PasteMaps
import MinorDecomp.Nest.BandAlgoLetterHandleRunCropMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The map phase of the rectangle of a strip: `bandStripRectMap`

The second part of `bandStripRect` builds the traced map of the drawing `R_st` of the strip. It
unpacks the map of `R_st` into tables with room for the boundary cycle, finds the corners of the
society vertices on the outer face (`pcDict`, `pcCorners`, the first match, so `findRimCornersDet`),
folds the boundary cycle in (`pcRimFold`), reads the cells, puts the dummy cell in front of them
(its face is across the first boundary cycle flag), and refines the cells (`bandRefineMap`). The
refined map is the traced map `MtrG` (`refine_M`).

The words from `b` are in slots of `S = 8 * x.unit` words, as in `bandStripRectDecode`. The phase
reads the society vertices in slot `24` and uses slots `25` to `42`. Its post keeps the dictionary
of the society vertices (slot `29`), the flat lists of the cells of `R_st` (slots `34` to `39`), and
owns the tables of the refinement, with their descriptor at slot `40`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Build the traced map of the drawing at `pR` in the slots of `S` words from `b`. Return its
number of flags. -/
wram_def bandStripRectMap (unpack dict corners rimFold readCells refine : ℕ)
    (pR, nS, nSt, mSt, b, S) {
  F := mem[pR]
  outer := mem[pR + 1 + 4 * F]
  nc := mem[pR + 2 + 4 * F]
  r := unpack(pR, b + 25 * S, b + 26 * S, b + 27 * S, b + 28 * S)
  r := dict(b + 24 * S, nS, b + 29 * S)
  r := corners(b + 25 * S, b + 26 * S, b + 28 * S, outer, F, b + 29 * S, nSt + 2, nS,
    b + 30 * S, b + 31 * S)
  F1 := rimFold(b + 25 * S, b + 26 * S, b + 27 * S, b + 28 * S, F, b + 31 * S, nS)
  r := readCells(pR, 3 + 4 * F, nc, b + 32 * S + 1, b + 33 * S + 1, b + 34 * S,
    b + 35 * S + 1, b + 36 * S, b + 37 * S, b + 38 * S, b + 39 * S + 1)
  fd := mem[b + 27 * S + F + 2]
  mem[b + 32 * S] := fd
  mem[b + 33 * S] := 0
  mem[b + 35 * S] := 0
  mem[b + 39 * S] := 0
  F2 := refine(b + 25 * S, b + 26 * S, b + 27 * S, b + 28 * S, F1, nc + 1, b + 32 * S,
    b + 33 * S, b + 34 * S, b + 35 * S, b + 38 * S, b + 39 * S, nSt, mSt, b + 40 * S)
  return F2
}

/-- The cost of `bandStripRectMap`: linear in the unit. -/
def bandStripRectMapCost (x : BandStripRectInput) : ℕ := 8000 * x.unit

/-- **The spec of `bandStripRectMap`.** The pre owns the drawing, the society vertices in slot `24`,
and the `18` free slots from slot `25`. The post owns the dictionary of the society vertices in slot
`29`, the flat lists of the cells of the drawing (padded to `S` words) and their offsets in slots
`34` to `39`, and the tables of the refinement of the boundary cycle map with the dummy cell in
front of the cells, with their descriptor at slot `40`. The value is the number of flags of the
traced map. -/
def bandStripRectMapSpec (w : ℕ) : Spec BandStripRectInput where
  pre := fun x args =>
    let S := 8 * x.unit
    ⨆ (pR : ℕ) (b : ℕ),
      ⌜args = [pR, x.Sst.sites.length, x.Sst.graph.n, x.Sst.graph.m, b, S] ∧
        BandStripFacts x ∧ pR + x.sp.R_st.encode.length < 2 ^ w ∧ b + 43 * S < 2 ^ w⌝ *
      Assn.list pR x.sp.R_st.encode * Assn.list (b + 24 * S) x.Sst.sites *
      Assn.free (b + 25 * S) (18 * S)
  post := fun x args ret =>
    let S := 8 * x.unit
    let ps := x.sp.R_st.cells.map Cell.ports
    let vs := x.sp.R_st.cells.map Cell.verts
    let es := x.sp.R_st.cells.map Cell.edges
    ⨆ (pR : ℕ) (b : ℕ) (g : x.Guards) (po : LhRunRefOnePtrs),
      ⌜args = [pR, x.Sst.sites.length, x.Sst.graph.n, x.Sst.graph.m, b, S] ∧
        ret = (x.MtrG g.hOut).F ∧ po.pDesc = b + 40 * S ∧
        po.Fits x.Sst.graph (x.sp.R_st.map.rimFold (x.cs1G g.hOut)) (BandStripRectInput.cellsTrG g) w⌝ *
      Assn.list pR x.sp.R_st.encode * Assn.list (b + 24 * S) x.Sst.sites *
      Assn.list (b + 29 * S) (tab (x.Sst.graph.n + 2) (surfDictKey x.Sst.sites)) *
      Assn.list (b + 34 * S) (ps.flatten ++ List.replicate (S - ps.flatten.length) 0) *
      Assn.list (b + 35 * S + 1) (csrListOffs ps) *
      Assn.list (b + 36 * S) (vs.flatten ++ List.replicate (S - vs.flatten.length) 0) *
      Assn.list (b + 37 * S) (csrListOffs vs) *
      Assn.list (b + 38 * S) (es.flatten ++ List.replicate (S - es.flatten.length) 0) *
      Assn.list (b + 39 * S + 1) (csrListOffs es) *
      lhRunRefOneTabs x.Sst.graph (x.sp.R_st.map.rimFold (x.cs1G g.hOut)) (BandStripRectInput.cellsTrG g) po

end

/-- A list with a head: the head, and the rest one word later. -/
theorem bandRect_list_cons_split (p a : ℕ) (l : List ℕ) :
    Assn.list p (a :: l) = Assn.list p [a] * Assn.list (p + 1) l := by
  rw [show a :: l = [a] ++ l from rfl, Assn.list_append]
  rfl

open BandStripRectInput in
set_option maxHeartbeats 4000000 in
public theorem bandStripRectMap_meets {w : ℕ} {p : Program}
    {fn unpack dict corners rimFold readCells refine : ℕ}
    (hp : p.procs[fn]? = some (bandStripRectMap unpack dict corners rimFold readCells refine))
    (hU : Meets w p unpack ((lcUnpackMapSpec w).withCost fun x _ => lcUnpackMapCost x.1.F))
    (hDi : Meets w p dict ((pcDictSpec w).withCost fun x _ => 26 * x.2.2.1 + 12))
    (hC : Meets w p corners ((pcCornersSpec w).withCost fun x _ =>
      pcCornersCost x.2.2.2.1.length x.1.F))
    (hRF : Meets w p rimFold ((pcRimFoldSpec w).withCost fun x _ => 260 * x.2.2.length + 20))
    (hRC : Meets w p readCells ((lcReadCellsSpec w).withCost fun x _ =>
      lcReadCellsCost x.cells.length (x.cells.flatMap Cell.encode).length))
    (hRM : Meets w p refine ((bandRefineMapSpec w).withCost fun x _ => bandRefineMapCost x)) :
    Meets w p fn ((bandStripRectMapSpec w).withCost fun x _ => bandStripRectMapCost x) := by
  sep_enter x with h hpR hb
  dsimp only [bandStripRectMapCost] at *
  wr_set S := 8 * x.unit with hS
  have cf := cutFacts_of h
  have g := cf.g
  have hR := h.hR
  have hRw := R_words (x := x)
  have hRl := bandRect_rend_encode_length x.sp.R_st
  have hU0 := unit_eq (x := x)
  have hsl := Sst_sites_length (x := x)
  have hnSt := Sst_n_le (x := x)
  have hmSt := Sst_m_le (x := x)
  have h0 : 0 < x.sp.R_st.encode.length := by wr_omega
  sep_step
  rw [bandRect_rend_get_zero _ h0] at hF
  subst hF
  have h1 : 1 + 4 * x.sp.R_st.map.F < x.sp.R_st.encode.length := by wr_omega
  have h2 : 2 + 4 * x.sp.R_st.map.F < x.sp.R_st.encode.length := by wr_omega
  sep_step
  sep_step
  rw [bandRect_rend_get_outer _ (by wr_omega)] at houter
  rw [bandRect_rend_get_nc _ (by wr_omega)] at hnc
  subst houter hnc
  -- The slots.
  have hsplit : Assn.free (b + 25 * S) (18 * S) =
      Assn.free (b + 25 * S) S * Assn.free (b + 26 * S) S * Assn.free (b + 27 * S) S *
      Assn.free (b + 28 * S) S * Assn.free (b + 29 * S) S * Assn.free (b + 30 * S) S *
      Assn.free (b + 31 * S) S * Assn.free (b + 32 * S) S * Assn.free (b + 33 * S) S *
      Assn.free (b + 34 * S) S * Assn.free (b + 35 * S) S * Assn.free (b + 36 * S) S *
      Assn.free (b + 37 * S) S * Assn.free (b + 38 * S) S * Assn.free (b + 39 * S) S *
      Assn.free (b + 40 * S) (3 * S) := by
    conv_lhs => rw [bandRect_free_slots, bandRect_free_slots, bandRect_free_slots,
      bandRect_free_slots, bandRect_free_slots, bandRect_free_slots, bandRect_free_slots,
      bandRect_free_slots, bandRect_free_slots, bandRect_free_slots, bandRect_free_slots,
      bandRect_free_slots, bandRect_free_slots, bandRect_free_slots, bandRect_free_slots]
    simp only [Nat.reduceAdd, mul_assoc]
  sep_apply hsplit
  have hF4 : x.sp.R_st.map.F + 4 * x.Sst.sites.length ≤ S := by wr_omega
  -- Unpack the map of the drawing.
  sep_apply (bandRect_rend_list_split pR x.sp.R_st)
  have hlM := glueNodeMap_encode_length x.sp.R_st.map
  sep_step from (x.sp.R_st.map, S)
  sep_apply (bandRect_rend_list_split pR x.sp.R_st).symm
  -- The dictionary of the society vertices.
  have hnd : ((x.Sst.sites.drop 0).take x.Sst.sites.length).Nodup := by
    simpa using cf.hSst.2.1
  have hsz : ∀ v ∈ (x.Sst.sites.drop 0).take x.Sst.sites.length, v + 2 ≤ x.Sst.graph.n + 2 := by
    intro v hv
    simp only [List.drop_zero, List.take_length] at hv
    have := cf.hSst.2.2 v hv
    wr_omega
  sep_apply (bandRect_free_take (b + 29 * S) S (x.Sst.graph.n + 2) (by wr_omega))
  sep_step from (x.Sst.sites, 0, x.Sst.sites.length, x.Sst.graph.n + 2)
  obtain rfl : base = b + 24 * S := by wr_omega
  rw [show (x.Sst.sites.drop 0).take x.Sst.sites.length = x.Sst.sites by simp]
  -- The corners of the society vertices.
  have hcl : x.sp.R_st.map.IsClosed := hR.1.1
  have happ : x.sp.R_st.map.AppearsAround ⟨x.sp.R_st.outer, g.hOut⟩ x.Sst.sites := hR.2.2.2.1.2
  have hsz2 : ∀ v ∈ x.Sst.sites, v + 2 ≤ x.Sst.graph.n + 2 := fun v hv => by
    have := cf.hSst.2.2 v hv
    wr_omega
  have hnd2 : x.Sst.sites.Nodup := cf.hSst.2.1
  have hpos : 0 < x.Sst.sites.length := by have := cf.hsites4; wr_omega
  sep_apply (bandRect_free_take (b + 30 * S) S (4 * x.Sst.sites.length + 8 * x.sp.R_st.map.F)
    (by wr_omega))
  sep_apply (bandRect_free_take (b + 31 * S) S x.Sst.sites.length (by wr_omega))
  sep_step from (⟨x.sp.R_st.map, S, ⟨x.sp.R_st.outer, g.hOut⟩, x.Sst.sites, x.Sst.graph.n + 2⟩ :
    (M : NodeMap) × ℕ × Fin M.F × List ℕ × ℕ)
  have hcsl : csL.length = x.Sst.sites.length := by
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h_3
    simp
  obtain rfl : csL = x.cs1G g.hOut := NodeMap.IsFirstRimCorners.eq_findRimCornersDet hcl h_4
  -- Fold the boundary cycle in.
  sep_step from (x.sp.R_st.map, S, x.cs1G g.hOut)
  have hM1F := rim_F h g
  -- Read the cells, one place after the dummy cell.
  have hnc1 : x.sp.R_st.cells.length + 2 ≤ S := by wr_omega
  sep_apply (bandRect_free_take (b + 32 * S) S 1 (by wr_omega))
  sep_apply (bandRect_free_take (b + 32 * S + 1) (S - 1) x.sp.R_st.cells.length (by wr_omega))
  sep_apply (bandRect_free_take (b + 33 * S) S 1 (by wr_omega))
  sep_apply (bandRect_free_take (b + 33 * S + 1) (S - 1) x.sp.R_st.cells.length (by wr_omega))
  sep_apply (bandRect_free_take (b + 35 * S) S 1 (by wr_omega))
  sep_apply (bandRect_free_take (b + 35 * S + 1) (S - 1) (x.sp.R_st.cells.length + 1) (by wr_omega))
  sep_apply (bandRect_free_take (b + 37 * S) S (x.sp.R_st.cells.length + 1) (by wr_omega))
  sep_apply (bandRect_free_take (b + 39 * S) S 1 (by wr_omega))
  sep_apply (bandRect_free_take (b + 39 * S + 1) (S - 1) (x.sp.R_st.cells.length + 1) (by wr_omega))
  have hpre := bandRect_rend_cells_prefix x.sp.R_st
  sep_step from (⟨x.sp.R_st.encode, 3 + 4 * x.sp.R_st.map.F, x.sp.R_st.cells, S⟩ : ReadCellsInput)
  -- The dummy cell: its face is across the first boundary cycle flag.
  have hf1 := g.hf1
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  have hfd' : fd = ((x.sp.R_st.map.rimFold (x.cs1G g.hOut)).t2
      ⟨x.sp.R_st.map.F + 2, g.hf1⟩).1 := by
    rw [hfd]; simp [tab, Map.t2N, g.hf1]
  -- The arrays of the cells with the dummy cell in front.
  have hS1 : (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F ≤ S := by wr_omega
  sep_apply (show Assn.list (b + 32 * S) ((List.replicate 1 0).set 0 fd) *
      Assn.list (b + 32 * S + 1) (x.sp.R_st.cells.map Cell.face) =
      Assn.list (b + 32 * S) ((BandStripRectInput.cellsTrG g).map Cell.face) by
    rw [show (BandStripRectInput.cellsTrG g).map Cell.face =
      fd :: x.sp.R_st.cells.map Cell.face by rw [hfd']; rfl, bandRect_list_cons_split]
    rfl)
  sep_apply (show Assn.list (b + 33 * S) ((List.replicate 1 0).set 0 0) *
      Assn.list (b + 33 * S + 1) (x.sp.R_st.cells.map fun c => c.ports.length) =
      Assn.list (b + 33 * S) ((BandStripRectInput.cellsTrG g).map fun c => c.ports.length) by
    rw [show ((BandStripRectInput.cellsTrG g).map fun c => c.ports.length) =
      0 :: x.sp.R_st.cells.map fun c => c.ports.length from rfl, bandRect_list_cons_split]
    rfl)
  sep_apply (show Assn.list (b + 35 * S) ((List.replicate 1 0).set 0 0) *
      Assn.list (b + 35 * S + 1) (csrListOffs (x.sp.R_st.cells.map Cell.ports)) =
      Assn.list (b + 35 * S) (csrListOffs ((BandStripRectInput.cellsTrG g).map Cell.ports)) by
    rw [show csrListOffs ((BandStripRectInput.cellsTrG g).map Cell.ports) =
      0 :: csrListOffs (x.sp.R_st.cells.map Cell.ports) from bandRect_csrListOffs_nil_cons _,
      bandRect_list_cons_split]
    rfl)
  sep_apply (show Assn.list (b + 39 * S) ((List.replicate 1 0).set 0 0) *
      Assn.list (b + 39 * S + 1) (csrListOffs (x.sp.R_st.cells.map Cell.edges)) =
      Assn.list (b + 39 * S) (csrListOffs ((BandStripRectInput.cellsTrG g).map Cell.edges)) by
    rw [show csrListOffs ((BandStripRectInput.cellsTrG g).map Cell.edges) =
      0 :: csrListOffs (x.sp.R_st.cells.map Cell.edges) from bandRect_csrListOffs_nil_cons _,
      bandRect_list_cons_split]
    rfl)
  sep_apply (Assn.list_append (b + 34 * S) (x.sp.R_st.cells.map Cell.ports).flatten
    (List.replicate (S - (x.sp.R_st.cells.map Cell.ports).flatten.length) 0))
  sep_apply (show Assn.list (b + 34 * S) (x.sp.R_st.cells.map Cell.ports).flatten =
    Assn.list (b + 34 * S) ((BandStripRectInput.cellsTrG g).map Cell.ports).flatten from rfl)
  sep_apply (Assn.list_append (b + 38 * S) (x.sp.R_st.cells.map Cell.edges).flatten
    (List.replicate (S - (x.sp.R_st.cells.map Cell.edges).flatten.length) 0))
  sep_apply (show Assn.list (b + 38 * S) (x.sp.R_st.cells.map Cell.edges).flatten =
    Assn.list (b + 38 * S) ((BandStripRectInput.cellsTrG g).map Cell.edges).flatten from rfl)
  -- The plain tables of the boundary cycle map.
  sep_apply (lhRun_tab_t0_merge (b + 25 * S) (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).toMap hS1).symm
  sep_apply (lhRun_tab_t1_merge (b + 26 * S) (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).toMap hS1).symm
  sep_apply (lhRun_tab_t2_merge (b + 27 * S) (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).toMap hS1).symm
  sep_apply (lhRun_tab_lab_merge (b + 28 * S) (x.sp.R_st.map.rimFold (x.cs1G g.hOut)) hS1).symm
  -- Refine the cells.
  have hfacts := refine_facts h g
  have hsp : bandRefineMapSpace ⟨x.Sst.graph, x.sp.R_st.map.rimFold (x.cs1G g.hOut),
      BandStripRectInput.cellsTrG g⟩ ≤ 3 * S := by
    show 4 * (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F + 66 * (x.sp.R_st.cells.length + 1) +
      x.Sst.graph.n + x.Sst.graph.m + 11 ≤ 3 * S
    wr_omega
  sep_apply (bandRect_free_take (b + 40 * S) (3 * S) (bandRefineMapSpace ⟨x.Sst.graph,
    x.sp.R_st.map.rimFold (x.cs1G g.hOut), BandStripRectInput.cellsTrG g⟩) hsp)
  have hcl1 : (BandStripRectInput.cellsTrG g).length = x.sp.R_st.cells.length + 1 := rfl
  have hcp : ((BandStripRectInput.cellsTrG g).map Cell.ports).flatten.length =
      (x.sp.R_st.cells.map Cell.ports).flatten.length := rfl
  have hce : ((BandStripRectInput.cellsTrG g).map Cell.edges).flatten.length =
      (x.sp.R_st.cells.map Cell.edges).flatten.length := rfl
  have hpF : (x.sp.R_st.cells.map Cell.ports).flatten.length ≤ S := by wr_omega
  have heF : (x.sp.R_st.cells.map Cell.edges).flatten.length ≤ S := by wr_omega
  sep_step from (⟨x.Sst.graph, x.sp.R_st.map.rimFold (x.cs1G g.hOut),
    BandStripRectInput.cellsTrG g⟩ : BandRefineMapInput)
  rw [refine_M g] at hF2
  -- Put the arrays of the cells of `R_st` back.
  sep_apply (show Assn.list (b + 34 * S) ((BandStripRectInput.cellsTrG g).map Cell.ports).flatten =
    Assn.list (b + 34 * S) (x.sp.R_st.cells.map Cell.ports).flatten from rfl)
  sep_apply (Assn.list_append (b + 34 * S) (x.sp.R_st.cells.map Cell.ports).flatten
    (List.replicate (S - (x.sp.R_st.cells.map Cell.ports).flatten.length) 0)).symm
  sep_apply (show Assn.list (b + 38 * S) ((BandStripRectInput.cellsTrG g).map Cell.edges).flatten =
    Assn.list (b + 38 * S) (x.sp.R_st.cells.map Cell.edges).flatten from rfl)
  sep_apply (Assn.list_append (b + 38 * S) (x.sp.R_st.cells.map Cell.edges).flatten
    (List.replicate (S - (x.sp.R_st.cells.map Cell.edges).flatten.length) 0)).symm
  sep_apply (show Assn.list (b + 35 * S) (csrListOffs ((BandStripRectInput.cellsTrG g).map
      Cell.ports)) = Assn.list (b + 35 * S) [0] *
      Assn.list (b + 35 * S + 1) (csrListOffs (x.sp.R_st.cells.map Cell.ports)) by
    rw [show csrListOffs ((BandStripRectInput.cellsTrG g).map Cell.ports) =
      0 :: csrListOffs (x.sp.R_st.cells.map Cell.ports) from bandRect_csrListOffs_nil_cons _,
      bandRect_list_cons_split])
  sep_apply (show Assn.list (b + 39 * S) (csrListOffs ((BandStripRectInput.cellsTrG g).map
      Cell.edges)) = Assn.list (b + 39 * S) [0] *
      Assn.list (b + 39 * S + 1) (csrListOffs (x.sp.R_st.cells.map Cell.edges)) by
    rw [show csrListOffs ((BandStripRectInput.cellsTrG g).map Cell.edges) =
      0 :: csrListOffs (x.sp.R_st.cells.map Cell.edges) from bandRect_csrListOffs_nil_cons _,
      bandRect_list_cons_split])
  have hcenc := bandRect_cells_encode_length x.sp.R_st.cells
  dsimp only [lcUnpackMapCost, pcCornersCost, lcReadCellsCost, bandRefineMapCost]
  have : ∀ a n, Affine (Assn.block a n) := fun a n => ⟨Assn.noDebt_block a n⟩
  sep_run

end MinorDecomp
