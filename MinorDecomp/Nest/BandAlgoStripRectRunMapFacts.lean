/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunSizes
public import MinorDecomp.Nest.BandAlgoStripRectRunHelp
public import MinorDecomp.Nest.BandAlgoRefineMapRun
public import MinorDecomp.Society.LiftAlgoBridge
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Facts for the map phase of the rectangle of a strip

The map phase of `bandStripRect` reads the drawing `R_st` of the strip, folds the boundary cycle of
the society vertices into its outer face, puts the dummy cell in front of its cells, and refines the
cells (`bandRefineMap`). Here are the facts it needs.

* The words of a drawing: the number of flags comes first, the outer flag and the number of cells
  follow the map, and the cells follow them (`bandRect_rend_get_zero`, `bandRect_rend_get_outer`,
  `bandRect_rend_get_nc`, `bandRect_rend_cells_prefix`). A cell takes four words more than its
  lists (`bandRect_cells_encode_length`).
* The strip society has as many vertices and edges as the masks mark (`Sst_n`, `Sst_m`).
* The boundary cycle map and the cells with the dummy cell in front satisfy the facts of
  `bandRefineMap` (`refine_facts`), and the refined map is the traced map `MtrG` (`refine_M`), with
  the faces `faceAsG` (`refine_faceAs`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ### The words of a drawing -/

/-- A cell takes its three lists, their three lengths, and its face. -/
theorem bandRect_cell_encode_length (c : Cell) :
    c.encode.length = c.ports.length + c.verts.length + c.edges.length + 4 := by
  simp only [Cell.encode, encList, List.length_append, List.length_cons, List.length_nil]
  wr_omega

/-- The cells take their flat lists and four words for each cell. -/
theorem bandRect_cells_encode_length (cs : List Cell) :
    (cs.flatMap Cell.encode).length = (cs.map Cell.ports).flatten.length +
      (cs.map Cell.verts).flatten.length + (cs.map Cell.edges).flatten.length + 4 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, bandRect_cell_encode_length, ih,
      List.map_cons, List.flatten_cons, List.length_cons]
    ring

/-- The words of a drawing: its map, the outer flag, the number of cells, the cells, and the
center. -/
theorem bandRect_rend_encode_eq (R : Rendition) :
    R.encode = R.map.encode ++
      (R.outer :: R.cells.length :: (R.cells.flatMap Cell.encode ++ [R.center])) := by
  simp only [Rendition.encode, List.append_assoc, List.cons_append]

/-- The first word of a drawing is its number of flags. -/
theorem bandRect_rend_get_zero (R : Rendition) (h : 0 < R.encode.length) :
    R.encode[0] = R.map.F := by
  have hl := glueNodeMap_encode_length R.map
  have h0 := glueNodeMap_encode_getD_zero R.map
  simp only [bandRect_rend_encode_eq] at h ⊢
  rw [List.getElem_append_left (by wr_omega), ← h0, List.getD_eq_getElem _ _ (by wr_omega)]

/-- The outer flag comes right after the map. -/
theorem bandRect_rend_get_outer (R : Rendition) (h : 4 * R.map.F + 1 < R.encode.length) :
    R.encode[4 * R.map.F + 1] = R.outer := by
  have hl := glueNodeMap_encode_length R.map
  simp only [bandRect_rend_encode_eq] at h ⊢
  rw [List.getElem_append_right (by wr_omega)]
  simp [hl]

/-- The number of cells comes after the outer flag. -/
theorem bandRect_rend_get_nc (R : Rendition) (h : 4 * R.map.F + 2 < R.encode.length) :
    R.encode[4 * R.map.F + 2] = R.cells.length := by
  have hl := glueNodeMap_encode_length R.map
  simp only [bandRect_rend_encode_eq] at h ⊢
  rw [List.getElem_append_right (by wr_omega)]
  simp only [hl, show 4 * R.map.F + 2 - (1 + 4 * R.map.F) = 1 by wr_omega]
  rfl

/-- The cells start at word `3 + 4 F`. -/
theorem bandRect_rend_cells_prefix (R : Rendition) :
    R.cells.flatMap Cell.encode <+: R.encode.drop (3 + 4 * R.map.F) := by
  have hl := glueNodeMap_encode_length R.map
  rw [bandRect_rend_encode_eq, show 3 + 4 * R.map.F = R.map.encode.length + 2 by wr_omega,
    List.drop_append, List.drop_eq_nil_of_le (by wr_omega), List.nil_append,
    Nat.add_sub_cancel_left]
  exact List.prefix_append _ _

/-- The words of a drawing: four words, the map tables, and the cells. -/
theorem bandRect_rend_encode_length (R : Rendition) :
    R.encode.length = 4 + 4 * R.map.F + (R.cells.flatMap Cell.encode).length :=
  rendition_encode_length_eq R

/-- The words of a drawing: the map, and the words from the outer flag on. -/
theorem bandRect_rend_list_split (p : ℕ) (R : Rendition) :
    Assn.list p R.encode = Assn.list p R.map.encode *
      Assn.list (p + (1 + 4 * R.map.F))
        (R.outer :: R.cells.length :: (R.cells.flatMap Cell.encode ++ [R.center])) := by
  rw [bandRect_rend_encode_eq, Assn.list_append, glueNodeMap_encode_length]

end

public section

namespace BandStripRectInput

variable {x : BandStripRectInput}

/-! ### The strip society -/

/-- The strip society has the vertices marked in `M_V`. -/
theorem Sst_n : x.Sst.graph.n = (ascCompactList x.Sg.graph.n x.sp.M_V).length := by
  simp only [Sst, stripRenumberedSociety, maskSubGraph, subOrigV, ascCompactList]
  congr 1

/-- The strip society has the edges marked in `M_E`. -/
theorem Sst_m : x.Sst.graph.m = (ascCompactList x.Sg.graph.m x.sp.M_E).length := by
  simp only [Sst, stripRenumberedSociety, maskSubGraph_m, maskOrigE_eq_ascCompact]

/-- The strip society has a society vertex for each place of the two boundaries. -/
theorem Sst_sites_length : x.Sst.sites.length = x.sp.XQ.length + x.YQd.length := by
  simp [Sst, stripRenumberedSociety]

/-- The strip society has at most the vertices of `Sg`. -/
theorem Sst_n_le : x.Sst.graph.n ≤ x.Sg.graph.n := by
  rw [Sst_n]; exact bandRect_ascCompactList_length_le _ _

/-- The strip society has at most the edges of `Sg`. -/
theorem Sst_m_le : x.Sst.graph.m ≤ x.Sg.graph.m := by
  rw [Sst_m]; exact bandRect_ascCompactList_length_le _ _

/-! ### The sizes of the drawing -/

/-- The unit holds the words of the drawing past its center, the boundaries, and the sizes of `Sg`.
-/
theorem unit_eq : x.unit = x.Sg.graph.n + x.Sg.graph.m + x.sp.XQ.length + x.YQd.length +
    x.sp.Q_orig.encode.length + (x.sp.R_st.encode.length - 1) + x.G.n + x.G.m + x.n + 16 := rfl

/-- The words of the drawing past the center: three words, the map tables, the four words of each
cell, and the flat lists of the cells. -/
theorem R_words : x.sp.R_st.encode.length - 1 = 3 + 4 * x.sp.R_st.map.F +
    4 * x.sp.R_st.cells.length + (x.sp.R_st.cells.map Cell.ports).flatten.length +
    (x.sp.R_st.cells.map Cell.verts).flatten.length +
    (x.sp.R_st.cells.map Cell.edges).flatten.length := by
  rw [bandRect_rend_encode_length, bandRect_cells_encode_length]
  wr_omega

/-! ### The refined map -/

/-- **The facts of `bandRefineMap` for the boundary cycle map.** The boundary cycle map is valid,
the cells with the dummy cell in front have distinct terminals, at most three of them, around their
faces, on distinct faces, and their terminals are vertices of the strip society. All of it comes
from the boundary cycle drawing of `bandRect_rimRend`. -/
theorem refine_facts (h : BandStripFacts x) (g : x.Guards) :
    BandRefineMapFacts ⟨x.Sst.graph, x.sp.R_st.map.rimFold (x.cs1G g.hOut), cellsTrG g⟩ := by
  have cf := cutFacts_of h
  obtain ⟨_, hrend, -, -⟩ := bandRect_rimRend cf.hSst h.hR h.hR_ord cf.hsites4
  obtain ⟨hval, -, -, -, hcells, -, hdisj, -⟩ := hrend
  refine ⟨hval, fun c hc => ?_, hdisj, fun c hc a ha => ?_⟩
  · obtain ⟨hnd, -, -, happ⟩ := hcells c hc
    refine ⟨hnd, ?_, happ⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp
    · exact h.hR_ord c hc'
  · obtain ⟨-, hpv, hvn, -⟩ := hcells c hc
    exact hvn a (hpv a ha)

/-- The boundary cycle map has four more flags for each society vertex. -/
theorem rim_F (h : BandStripFacts x) (g : x.Guards) :
    (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F = x.sp.R_st.map.F + 4 * x.Sst.sites.length := by
  have cf := cutFacts_of h
  obtain ⟨_, -, -, hF⟩ := bandRect_rimRend cf.hSst h.hR h.hR_ord cf.hsites4
  exact hF

/-- **The refined map is the traced map.** The dummy cell has no terminals, so refining the cells
with the dummy cell as the center or with no center gives the same map. -/
theorem refine_M (g : x.Guards) :
    (letterRefineDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)) (cellsTrG g)).M = x.MtrG g.hOut := by
  unfold letterRefineDet MtrG stripTracedMapDet
  dsimp only
  rw [dite_eq_left g.hf1, cellsTrG, List.length_cons, bandRect_refineOrdCellsDet_dummy _ rfl]

/-- The faces `A` of the refined cells are `faceAsG`. -/
theorem refine_faceAs (g : x.Guards) :
    (letterRefineDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)) (cellsTrG g)).faceAs = faceAsG g := by
  show lcRefineFaceAs (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F
    (letterRefineDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)) (cellsTrG g)).M (cellsTrG g)
    (cellsTrG g).length = _
  rw [refine_M g]
  unfold faceAsG cellsTrG
  rw [List.length_cons, bandRect_faceAs_dummy _ _ rfl]

end BandStripRectInput

end

end MinorDecomp
