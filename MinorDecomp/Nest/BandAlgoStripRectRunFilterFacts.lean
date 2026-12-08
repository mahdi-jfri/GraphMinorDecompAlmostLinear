/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunCutLem
public import MinorDecomp.Nest.BandAlgoPlanarCertBand
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Facts for the filter of the cells of the rectangle of a strip

The last phase of `bandStripRect` keeps the cells of the drawing whose face is on the side of the
rectangle (`lcFilterRectCells`). It reads the faces `A` of the refined cells, the side and the new
numbers of the flags, and the tables `embV`, `embE` of the decode phase. Here are the facts it
needs.

* The face `A` of each refined cell is a flag of the traced map (`bandRect_faceAs_lt`): it is the
  first new flag of the cell, or the next one, or the face of a cell with no new flags. So it is a
  flag of the boundary cycle map `MrimH` too (`faceAs_lt`).
* The boundary cycle map has four more flags for each society vertex than the traced map
  (`MrimH_F`), so the side and the new numbers of the flags fit in a slot.
* The tables `embV`, `embE` agree with the maps `embVf`, `embEf` on the vertices and edges of the
  strip society, so the kept cells and the inner nodes of the paths that the filter writes are
  those of `x.rect` (`rectCells_eq`, `inner_eq`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-! ### The faces of the refined cells -/

/-- The first new flag of a cell grows with the cell. -/
theorem bandRect_cellBase_mono (F0 : ℕ) (cells : List Cell) (center : ℕ) {k j : ℕ}
    (hkj : k ≤ j) : lcRefineCellBase F0 cells center k ≤ lcRefineCellBase F0 cells center j := by
  induction j with
  | zero => rw [Nat.le_zero.mp hkj]
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hkj) with h | h
    · refine le_trans (ih (Nat.lt_succ_iff.mp h)) ?_
      rw [lcRefineCellBase_succ]
      dsimp only
      split_ifs <;> wr_omega
    · rw [h]

/-- Refining all cells, with no center, refines the cells in their order. -/
theorem bandRect_refineOrdCellsDet_all (M : NodeMap) (cs : List Cell) :
    refineOrdCellsDet M cs cs.length = refineCellsListDet M cs := by
  have e : ((List.finRange cs.length).filter fun i => decide (i.1 ≠ cs.length)).map
      (fun i => cs[i]) = cs := by
    rw [List.filter_eq_self.mpr (fun i _ => by simp [i.2.ne])]
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp
  unfold refineOrdCellsDet
  dsimp only
  rw [e]

/-- **The face `A` of each refined cell is a flag of the refined map.** A cell with two terminals
gets four new flags and a cell with three terminals twelve, from its first new flag on; its face `A`
is the first or the third of them. Any other cell keeps its face, a flag of `M`. -/
theorem bandRect_faceAs_lt {M : NodeMap} (hM : M.IsValid) (cs : List Cell)
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M.F) (hj : cs[j].face < M.F),
        ¬ M.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩) :
    ∀ k < cs.length, (lcRefineFaceAs M.F (refineOrdCellsDet M cs cs.length) cs cs.length).getD k 0
      < (refineOrdCellsDet M cs cs.length).F := by
  intro k hk
  have hF : (refineOrdCellsDet M cs cs.length).F = lcRefineCellBase M.F cs cs.length cs.length := by
    rw [bandRect_refineOrdCellsDet_all, lcRefineCellBase_self_eq hM cs hcs hdist _ le_rfl,
      List.take_length]
  have hmono := bandRect_cellBase_mono M.F cs cs.length (show k + 1 ≤ cs.length by wr_omega)
  have hsucc := lcRefineCellBase_succ M.F cs cs.length k
  have h0 := bandRect_cellBase_mono M.F cs cs.length (Nat.zero_le cs.length)
  rw [lcRefineCellBase_zero] at h0
  simp only [Nat.ne_of_lt hk, ↓reduceIte] at hsucc
  rw [hF]
  unfold lcRefineFaceAs
  rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
  simp only [Nat.ne_of_lt hk, ↓reduceIte]
  unfold lcCellRefMeta
  split_ifs at hsucc ⊢ with h2 h3
  · dsimp only
    wr_omega
  · dsimp only
    wr_omega
  · obtain ⟨-, -, hf, -⟩ := hcs (cs.getD k emptyCell)
      (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)
    try dsimp only
    wr_omega

namespace BandStripRectInput

variable {x : BandStripRectInput}

/-- There is a face `A` for each cell of the drawing, and one for the dummy cell. -/
theorem faceAs_length (g : x.Guards) : (faceAsG g).length = x.sp.R_st.cells.length + 1 := by
  simp [faceAsG, lcRefineFaceAs, cellsTrG]

/-- **The face `A` of each cell of the drawing is a flag of the boundary cycle map.** It is a flag
of the traced map (`bandRect_faceAs_lt`), and the boundary cycle map has more flags. -/
theorem faceAs_lt (h : BandStripFacts x) (g : x.Guards) :
    ∀ i < x.sp.R_st.cells.length, (faceAsG g).getD (i + 1) 0 < (x.MrimH g.hOut g.hftr).F := by
  intro i hi
  have hr := refine_facts h g
  have hlt := bandRect_faceAs_lt hr.hM (cellsTrG g) hr.hcells hr.hdisj (i + 1)
    (by simp [cellsTrG, hi])
  have hfa : lcRefineFaceAs (x.sp.R_st.map.rimFold (x.cs1G g.hOut)).F
      (refineOrdCellsDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)) (cellsTrG g)
        (cellsTrG g).length) (cellsTrG g) (cellsTrG g).length = faceAsG g := refine_faceAs g
  have hM : refineOrdCellsDet (x.sp.R_st.map.rimFold (x.cs1G g.hOut)) (cellsTrG g)
      (cellsTrG g).length = x.MtrG g.hOut := refine_M g
  rw [hfa, hM] at hlt
  have := g.hrim
  wr_omega

/-- **The boundary cycle map has four more flags for each society vertex** than the traced map: the
corners `csTrH` are boundary cycle corners (`findRimCornersDet_isRimCorners`), and the boundary
cycle fold adds four flags for each corner (`rimFold_spec_ext`). -/
theorem MrimH_F (h : BandStripFacts x) (g : x.Guards) :
    (x.MrimH g.hOut g.hftr).F = (x.MtrG g.hOut).F + 4 * x.Sst.sites.length := by
  have cf := cutFacts_of h
  obtain ⟨hval, -, happ, -, -⟩ := mtr_facts h g
  have hrc := findRimCornersDet_isRimCorners hval.1 cf.hSst.2.1
    (by have := cf.hsites4; wr_omega) happ
  unfold MrimH csTrH
  exact (rimFold_spec_ext hval cf.hsites4 cf.hSst.2.1 hrc).1

/-- The side of the rectangle has a word for each flag of the boundary cycle map. -/
theorem sideG_length (g : x.Guards) : (sideG g).length = (x.MrimH g.hOut g.hftr).F := by
  simp [sideG, lcSideMaskDet]

/-- The new numbers of the flags have a word for each flag of the boundary cycle map. -/
theorem otnG_length (g : x.Guards) : (otnG g).length = (x.MrimH g.hOut g.hftr).F :=
  oldToNewPrefix_length _ _ _

/-! ### The tables `embV` and `embE` -/

/-- The table `embE` has a word for each edge of the strip society. -/
theorem origE_length : x.origE.length = x.Sst.graph.m :=
  (maskSubGraph_m _ _ _).symm

/-- On the edges of the strip society, the table `embE` is the map `embEf`. -/
theorem embE_getD {i : ℕ} (hi : i < x.Sst.graph.m) :
    (x.origE.map (x.keptE.getD · 0)).getD i 0 = x.embEf i := by
  have hi' : i < x.origE.length := by rw [origE_length]; exact hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, embEf,
    List.getD_eq_getElem _ _ hi']

/-- The cells of the drawing have their vertices and edges in the strip society. -/
theorem cells_in (h : BandStripFacts x) :
    ∀ c ∈ x.sp.R_st.cells, (∀ v ∈ c.ports, v < x.Sst.graph.n) ∧
      (∀ v ∈ c.verts, v < x.Sst.graph.n) ∧ ∀ e ∈ c.edges, e < x.Sst.graph.m := by
  intro c hc
  have hR : x.sp.R_st.IsRendition x.Sst := h.hR
  obtain ⟨-, hpv, hvn, -⟩ := hR.2.2.2.2.1 c hc
  refine ⟨fun v hv => hvn v (hpv v hv), hvn, fun e he => ?_⟩
  obtain ⟨he', -⟩ := hR.2.2.2.2.2.2.2.1 c hc e he
  exact he'

/-- Keeping cells and moving them by two maps gives the same cells as moving them by two other
maps that agree with them on the vertices and edges of the cells. -/
theorem bandRect_rectKeptCells_congr (cells : List Cell) (cf : ℕ → ℕ) (side otn : List ℕ)
    {f f' g g' : ℕ → ℕ}
    (hV : ∀ c ∈ cells, (∀ v ∈ c.ports, f v = f' v) ∧ (∀ v ∈ c.verts, f v = f' v) ∧
      ∀ e ∈ c.edges, g e = g' e) :
    rectKeptCellsDet cells cf side otn f g = rectKeptCellsDet cells cf side otn f' g' := by
  unfold rectKeptCellsDet
  apply List.map_congr_left
  intro i hi
  have hi' : i < cells.length := List.mem_range.mp (List.mem_filter.mp hi).1
  rw [List.getD_eq_getElem _ _ hi']
  obtain ⟨hp, hv, he⟩ := hV _ (List.getElem_mem hi')
  simp only [List.map_congr_left hp, List.map_congr_left hv, List.map_congr_left he]

/-- **The kept cells that the filter writes are the cells of `x.rect`**: the tables `embV`,
`embE` agree with `embVf`, `embEf` on the cells of the drawing. -/
theorem rectCells_eq (h : BandStripFacts x) (g : x.Guards) :
    rectKeptCellsDet x.sp.R_st.cells (fun k => (faceAsG g).getD (k + 1) 0) (sideG g) (otnG g)
      (fun u => (x.origV.map (x.keptV.getD · 0)).getD u 0)
      (fun i => (x.origE.map (x.keptE.getD · 0)).getD i 0) = rectCellsG g := by
  unfold rectCellsG
  apply bandRect_rectKeptCells_congr
  intro c hc
  obtain ⟨hp, hv, he⟩ := cells_in h c hc
  exact ⟨fun v hv' => embV_getD (hp v hv'), fun v hv' => embV_getD (hv v hv'),
    fun e he' => embE_getD (he e he')⟩

/-- The inner nodes of a list of nodes of the strip society, moved by the table `embV`, are moved
by `embVf`. -/
theorem inner_eq {l : List ℕ} (hl : ∀ v ∈ l, v < x.Sst.graph.n) :
    l.tail.dropLast.map (fun u => (x.origV.map (x.keptV.getD · 0)).getD u 0) =
      l.tail.dropLast.map x.embVf := by
  apply List.map_congr_left
  intro v hv
  exact embV_getD (hl v (List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)))

end BandStripRectInput

end

end MinorDecomp
