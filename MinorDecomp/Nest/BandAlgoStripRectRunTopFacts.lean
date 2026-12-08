/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunDesc
public import MinorDecomp.Nest.BandAlgoStripRectRunCut
public import MinorDecomp.Nest.BandAlgoStripRectRunDecode
import Mathlib.Algebra.Order.BigOperators.Group.List
import MinorDecomp.Wram.FastArithHook

/-!
# Facts for the top level of `bandStripRect`

The top level of `bandStripRect` runs its phases in slots of `S = 8 · unit` words and then gives
the tables of `x.rect` at the places `bandStripRectPtrs`. Here are the facts it needs.

* The tables that the phases leave are the tables of `x.rect` (`tabs_eq`), by the fields of
  `x.rect` in the main case (`rect_main`).
* Each table fits in its slot, so it ends below `2 ^ w` (`rect_fits`). The kept cells have at most
  the words of the cells of the drawing (`bandRect_kept_flat_le`).
* The cost of the decoding is linear in the size of the input (`decode_cost_le`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

public section

/-- Reading a list at each place below its length gives the list. -/
theorem bandRect_map_range_getD {α β : Type*} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  apply List.ext_getElem (by simp)
  intro i h1 _
  have hi : i < l.length := by simpa using h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]

/-- The kept cells are at most the cells. -/
theorem bandRect_kept_length_le (cells : List Cell) (cf : ℕ → ℕ) (side otn : List ℕ)
    (f g : ℕ → ℕ) : (rectKeptCellsDet cells cf side otn f g).length ≤ cells.length := by
  unfold rectKeptCellsDet
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_range])

/-- **The kept cells have at most the words of the cells**, for one kind of words: the terminals,
the vertices, or the edges. Moving a cell keeps the number of its words of each kind. -/
theorem bandRect_kept_flat_le (cells : List Cell) (cf : ℕ → ℕ) (side otn : List ℕ)
    (f g : ℕ → ℕ) (pr : Cell → List ℕ)
    (hlen : ∀ c : Cell, ∀ k : ℕ,
      (pr ⟨c.ports.map f, c.verts.map f, c.edges.map g, k⟩).length = (pr c).length) :
    ((rectKeptCellsDet cells cf side otn f g).map pr).flatten.length ≤
      (cells.map pr).flatten.length := by
  unfold rectKeptCellsDet
  simp only [List.length_flatten, List.map_map]
  have e : ((List.range cells.length).map fun i =>
      (pr (cells.getD i { ports := [], verts := [], edges := [], face := 0 })).length) =
      cells.map fun c => (pr c).length :=
    bandRect_map_range_getD cells _ fun c => (pr c).length
  calc _ = (((List.range cells.length).filter fun i => decide (side.getD (cf i) 0 = 1)).map
          fun i =>
            (pr (cells.getD i { ports := [], verts := [], edges := [], face := 0 })).length).sum :=
        by
          congr 1
          apply List.map_congr_left
          intro i _
          exact hlen _ _
    _ ≤ ((List.range cells.length).map fun i =>
          (pr (cells.getD i { ports := [], verts := [], edges := [], face := 0 })).length).sum :=
        ((List.filter_sublist).map _).sum_le_sum fun _ _ => Nat.zero_le _
    _ = _ := by rw [e]; rfl

namespace BandStripRectInput

variable {x : BandStripRectInput}

/-- **The cost of the decoding is linear in the size of the input.** The sizes it reads are terms
of the unit, but the restricted paths, which are terms of the size. -/
theorem decode_cost_le (h : BandStripFacts x) :
    bandStripRectDecodeCost x ≤ 5760 * x.unit + 100 * bandStripRectSize x + 1880 := by
  have hU := unit_eq (x := x)
  have hP : x.P_crop.paths.length + 1 ≤ x.P_crop.encode.length := by
    have := paths_length_le_encode x.P_crop.paths
    simp only [Transaction.encode, List.length_cons]
    wr_omega
  have hQ := h.hQ_len
  have hη : (Transaction.mk x.sp.Q_orig.paths).encode.length = x.sp.Q_orig.encode.length := rfl
  unfold bandStripRectDecodeCost lcDecodeStripCost decIn cropMapIdxSliceCost bandStripRectSize
  dsimp only
  wr_omega

/-- **The tables of the rectangle**, as the phases of `bandStripRect` leave them, in the main
case: the fields of `x.rect` that the cut and the filter compute are given by `rect_main`. -/
theorem tabs_eq (g : x.Guards) (hp b S : ℕ) :
    lhRunRectTabs x.G x.rect (bandStripRectPtrs hp b S) =
      Assn.list hp ((bandStripRectPtrs hp b S).desc x.rect) *
      Assn.list b x.rect.Zl * Assn.list (b + S) (markListMask x.G.n x.rect.Zl) *
      Assn.list (b + 2 * S) x.rect.selAll *
      Assn.list (b + 3 * S) (Transaction.mk x.rect.rails_S).encode *
      Assn.list (b + 72 * S) (mapT0Table (MrectG g).toMap) *
      Assn.list (b + 73 * S) (mapT1Table (MrectG g).toMap) *
      Assn.list (b + 74 * S) (mapT2Table (MrectG g).toMap) *
      Assn.list (b + 79 * S) (nodeMapLabEnc (MrectG g)) *
      Assn.list (b + 81 * S) ((rectCellsG g).map Cell.face) *
      Assn.list (b + 82 * S) ((rectCellsG g).map fun c => c.ports.length) *
      Assn.list (b + 83 * S) ((rectCellsG g).map Cell.ports).flatten *
      Assn.list (b + 84 * S) (csrListOffs ((rectCellsG g).map Cell.ports)) *
      Assn.list (b + 85 * S) ((rectCellsG g).map Cell.verts).flatten *
      Assn.list (b + 86 * S) (csrListOffs ((rectCellsG g).map Cell.verts)) *
      Assn.list (b + 87 * S) ((rectCellsG g).map Cell.edges).flatten *
      Assn.list (b + 88 * S) (csrListOffs ((rectCellsG g).map Cell.edges)) *
      Assn.list (b + 89 * S)
        (markListMask x.G.n (lcNodeList (MrectG g) ++ (rectCellsG g).flatMap Cell.verts)) *
      Assn.list (b + 90 * S) (markListMask x.G.m ((rectCellsG g).flatMap Cell.edges)) *
      Assn.list (b + 4 * S) x.rect.inX *
      Assn.list (b + 91 * S) ((trRG g).2.tail.dropLast.map x.embVf) *
      Assn.list (b + 5 * S) x.rect.inY *
      Assn.list (b + 92 * S) ((trLG g).2.tail.dropLast.map x.embVf) := by
  obtain ⟨hM, -, hc, hV, hE, hR, hL⟩ := x.rect_main g
  simp only [lhRunRectTabs, hM, hc, hV, hE, hR, hL]
  rfl

/-- **Each table of the rectangle fits in its slot**, so it ends below `2 ^ w`. Each has at most
`S` words: the sizes of `G`, of `Sg`, of the boundaries and of the drawing are terms of the unit,
the traced paths are bounded by `gamma_le`, and `M_rect` by the cut. -/
theorem rect_fits {w : ℕ} (h : BandStripFacts x) (g : x.Guards) {hp b : ℕ}
    (hMS : (MrectG g).F ≤ 8 * x.unit) (hb : hp + 38 ≤ b)
    (hw : b + 93 * (8 * x.unit) < 2 ^ w) :
    (bandStripRectPtrs hp b (8 * x.unit)).Fits x.G x.rect w := by
  obtain ⟨hM, -, hc, hV, hE, hR, hL⟩ := x.rect_main g
  have cf := cutFacts_of h
  obtain ⟨hlR2, hlR1, -, -⟩ := cf.trR g
  obtain ⟨hlL2, hlL1, -, -⟩ := cf.trL g
  obtain ⟨hi, hiX, hj, hjY⟩ := banks_of h
  have hgam := gamma_le h g
  have hU := unit_eq (x := x)
  have hRw := R_words (x := x)
  have hZ : x.rect.Zl.length ≤ x.Sg.graph.n := by
    rw [rect_Zl, List.length_map]; exact bandRect_ascCompactList_length_le _ _
  have hsel : x.rect.selAll.length = 8 * x.n := by
    rw [rect_selAll, List.length_map, rect_rails_g, railsG_length]
  have hrs := rails_S_encode_length h
  have hX : x.rect.inX.length ≤ x.sp.XQ.length := by
    rw [rect_inX, List.length_map, List.length_take, List.length_drop]; wr_omega
  have hY : x.rect.inY.length ≤ x.YQd.length := by
    rw [rect_inY, List.length_map, List.length_take, List.length_drop]; wr_omega
  have hO : (rectCellsG g).length ≤ x.sp.R_st.cells.length := bandRect_kept_length_le _ _ _ _ _ _
  have hOp : ((rectCellsG g).map Cell.ports).flatten.length ≤
      (x.sp.R_st.cells.map Cell.ports).flatten.length :=
    bandRect_kept_flat_le _ _ _ _ _ _ _ fun c _ => List.length_map _
  have hOv : ((rectCellsG g).map Cell.verts).flatten.length ≤
      (x.sp.R_st.cells.map Cell.verts).flatten.length :=
    bandRect_kept_flat_le _ _ _ _ _ _ _ fun c _ => List.length_map _
  have hOe : ((rectCellsG g).map Cell.edges).flatten.length ≤
      (x.sp.R_st.cells.map Cell.edges).flatten.length :=
    bandRect_kept_flat_le _ _ _ _ _ _ _ fun c _ => List.length_map _
  simp only [LhRunRectPtrs.Fits, bandStripRectPtrs, hM, hc, hV, hE, hR, hL, markListMask_length,
    List.length_map, List.length_dropLast, List.length_tail]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> wr_omega

end BandStripRectInput

end

end MinorDecomp
