/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunRails
public import MinorDecomp.Nest.BandAlgoStripRectRunFilterFacts
public import MinorDecomp.Nest.BandAlgoGlueRefineFilter
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The filter phase of the rectangle of a strip: `bandStripRectFilter`

The last part of `bandStripRect` keeps the cells of the drawing whose face is on the side of the
rectangle, and writes them as the cells of `x.rect`, with the masks of the vertices and edges of
the rectangle and the inner nodes of its two paths (`lcFilterRectCells`). It reads the faces `A`
of the refined cells (through the descriptor of slot `40`), the side and the new numbers of the
flags from the cut (slots `67` and `71`), the tables `embV` and `embE` (slots `14` and `15`), the
flat lists of the cells (slots `34` to `39`), the labels of `M_rect` (slot `79`), and the nodes
of the two traced paths (slots `48` and `49`).

The filter writes its arrays with room to spare. The post gives each array alone, and the room
after it is dropped. The phase uses slots `81` to `92`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

public section

/-- A list with free words after it: the list alone, and the free words. -/
theorem bandRect_list_pad (p : ℕ) (A : List ℕ) (k : ℕ) :
    Assn.list p (A ++ List.replicate k 0) = Assn.list p A * Assn.free (p + A.length) k := by
  rw [Assn.list_append]
  rfl

end

/-! ### The program -/

@[expose] public section

/-- Keep the cells of the rectangle, in the slots of `S` words from `b`. -/
wram_def bandStripRectFilter (filter : ℕ) (nG, mG, FR, b, S) {
  nc1 := mem[b + 40 * S + 1]
  pFA := mem[b + 40 * S + 6]
  nR := mem[b + 51 * S]
  nL := mem[b + 51 * S + 1]
  kc := filter(nc1 - 1, pFA, b + 67 * S, b + 71 * S, b + 14 * S, b + 15 * S, b + 34 * S,
    b + 35 * S + 1, b + 36 * S, b + 37 * S, b + 38 * S, b + 39 * S + 1, b + 79 * S, FR, nG, mG,
    b + 48 * S, nR, b + 49 * S, nL, b + 81 * S, b + 82 * S, b + 83 * S, b + 84 * S, b + 85 * S,
    b + 86 * S, b + 87 * S, b + 88 * S, b + 89 * S, b + 90 * S, b + 91 * S, b + 92 * S)
  return kc
}

/-- The cost of the filter phase: linear in the unit. -/
def bandStripRectFilterCost (x : BandStripRectInput) : ℕ := 40000 * x.unit

/-- **The spec of the filter phase.** The pre owns what the filter reads, and slots `81` to `92`.
The post gives the arrays of the cells of `x.rect` in the main case (`rectCellsG`), the masks of
its vertices and edges, and the inner nodes of its two paths, each in its own slot. It keeps the
numbers of nodes of the paths (slot `51`) and the labels of `M_rect` (slot `79`). -/
def bandStripRectFilterSpec (w : ℕ) : Spec BandStripRectInput where
  pre := fun x args =>
    let S := 8 * x.unit
    let ps := x.sp.R_st.cells.map Cell.ports
    let vs := x.sp.R_st.cells.map Cell.verts
    let es := x.sp.R_st.cells.map Cell.edges
    ⨆ (b : ℕ) (g : x.Guards) (po : LhRunRefOnePtrs),
      ⌜args = [x.G.n, x.G.m, (BandStripRectInput.MrectG g).F, b, S] ∧ BandStripFacts x ∧
        po.pDesc = b + 40 * S ∧
        po.Fits x.Sst.graph (x.sp.R_st.map.rimFold (x.cs1G g.hOut))
          (BandStripRectInput.cellsTrG g) w ∧
        (BandStripRectInput.MrectG g).F ≤ S ∧ b + 93 * S < 2 ^ w⌝ *
      Assn.list (b + 14 * S) (x.origV.map (x.keptV.getD · 0)) *
      Assn.list (b + 15 * S) (x.origE.map (x.keptE.getD · 0)) *
      Assn.list (b + 34 * S) (ps.flatten ++ List.replicate (S - ps.flatten.length) 0) *
      Assn.list (b + 35 * S + 1) (csrListOffs ps) *
      Assn.list (b + 36 * S) (vs.flatten ++ List.replicate (S - vs.flatten.length) 0) *
      Assn.list (b + 37 * S) (csrListOffs vs) *
      Assn.list (b + 38 * S) (es.flatten ++ List.replicate (S - es.flatten.length) 0) *
      Assn.list (b + 39 * S + 1) (csrListOffs es) *
      Assn.list (b + 40 * S) (bandStripRectRailsDesc x g po) *
      Assn.list po.pFA (BandStripRectInput.faceAsG g) *
      Assn.list (b + 48 * S) (BandStripRectInput.trRG g).2 *
      Assn.list (b + 49 * S) (BandStripRectInput.trLG g).2 *
      Assn.list (b + 51 * S) [(BandStripRectInput.trRG g).2.length,
        (BandStripRectInput.trLG g).2.length, (x.MtrG g.hOut).F] *
      Assn.list (b + 67 * S) (BandStripRectInput.sideG g) *
      Assn.list (b + 71 * S) (BandStripRectInput.otnG g) *
      Assn.list (b + 79 * S) (tab S (BandStripRectInput.MrectG g).labN) *
      Assn.free (b + 81 * S) (12 * S)
  post := fun x args ret =>
    let S := 8 * x.unit
    ⨆ (b : ℕ) (g : x.Guards),
      let O := BandStripRectInput.rectCellsG g
      let ops := O.map Cell.ports
      let ovs := O.map Cell.verts
      let oes := O.map Cell.edges
      ⌜args = [x.G.n, x.G.m, (BandStripRectInput.MrectG g).F, b, S] ∧ ret = O.length⌝ *
      Assn.list (b + 51 * S) [(BandStripRectInput.trRG g).2.length,
        (BandStripRectInput.trLG g).2.length, (x.MtrG g.hOut).F] *
      Assn.list (b + 79 * S) (tab S (BandStripRectInput.MrectG g).labN) *
      Assn.list (b + 81 * S) (O.map Cell.face) *
      Assn.list (b + 82 * S) (O.map fun c => c.ports.length) *
      Assn.list (b + 83 * S) ops.flatten * Assn.list (b + 84 * S) (csrListOffs ops) *
      Assn.list (b + 85 * S) ovs.flatten * Assn.list (b + 86 * S) (csrListOffs ovs) *
      Assn.list (b + 87 * S) oes.flatten * Assn.list (b + 88 * S) (csrListOffs oes) *
      Assn.list (b + 89 * S)
        (markListMask x.G.n (lcNodeList (BandStripRectInput.MrectG g) ++ O.flatMap Cell.verts)) *
      Assn.list (b + 90 * S) (markListMask x.G.m (O.flatMap Cell.edges)) *
      Assn.list (b + 91 * S) ((BandStripRectInput.trRG g).2.tail.dropLast.map x.embVf) *
      Assn.list (b + 92 * S) ((BandStripRectInput.trLG g).2.tail.dropLast.map x.embVf)

end

/-! ### The proof -/

-- The proof below never unfolds the tables of the strip. Lean would try to unfold them when it
-- compares two facts that differ, which is slow, so they are irreducible here.
attribute [local irreducible] BandStripRectInput.Sst BandStripRectInput.MtrG
  BandStripRectInput.MrimH BandStripRectInput.csTrH BandStripRectInput.cs1G BandStripRectInput.trRG
  BandStripRectInput.trLG BandStripRectInput.i1 BandStripRectInput.iR BandStripRectInput.jR
  BandStripRectInput.j1 BandStripRectInput.unit BandStripRectInput.origV BandStripRectInput.cellsTrG
  BandStripRectInput.sideG BandStripRectInput.keptG BandStripRectInput.CG BandStripRectInput.ΓG
  BandStripRectInput.otnG BandStripRectInput.MrectG BandStripRectInput.fSideG
  BandStripRectInput.rRimG BandStripRectInput.pullR BandStripRectInput.pullL
  BandStripRectInput.railsG BandStripRectInput.rail1 BandStripRectInput.railR
  BandStripRectInput.faceAsG BandStripRectInput.rectCellsG BandStripRectInput.origE
  letterStripRectDet

open BandStripRectInput in
set_option maxHeartbeats 16000000 in
public theorem bandStripRectFilter_meets {w : ℕ} {p : Program} {fn filter : ℕ}
    (hp : p.procs[fn]? = some (bandStripRectFilter filter))
    (hF : Meets w p filter ((lcFilterRectCellsSpec w).withCost fun x _ =>
      lcFilterRectCellsCost x)) :
    Meets w p fn ((bandStripRectFilterSpec w).withCost fun x _ => bandStripRectFilterCost x) := by
  sep_enter x with g h hpo hfits hMS hb
  dsimp only [bandStripRectFilterCost] at *
  wr_set S := 8 * x.unit with hS
  have cf := cutFacts_of h
  have hU0 := unit_eq (x := x)
  have hRw := R_words (x := x)
  have hsl := Sst_sites_length (x := x)
  have hSn := Sst_n_le (x := x)
  have hSm := Sst_m_le (x := x)
  obtain ⟨hlR2, hlR1, hRF, hRn⟩ := cf.trR g
  obtain ⟨hlL2, hlL1, hLF, hLn⟩ := cf.trL g
  have hf := hfits
  simp only [LhRunRefOnePtrs.Fits, refine_M g] at hf
  obtain ⟨hfD, -, -, -, -, hfFA, -, -, -, -⟩ := hf
  -- Read the descriptor and the numbers of the paths phase.
  sep_apply (show Assn.list (b + 40 * S) (bandStripRectRailsDesc x g po) =
    Assn.list (b + 40 * S) [(x.MtrG g.hOut).F, (cellsTrG g).length, po.pT0, po.pT1, po.pT2,
      po.pLb, po.pFA, po.pFB, po.pCh, po.pIsNode, po.pEdgeCell] from rfl)
  sep_step
  sep_step
  sep_step
  sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hnc1 hpFA hnR hnL
  subst hnc1 hpFA hnR hnL
  have hcl : (cellsTrG g).length = x.sp.R_st.cells.length + 1 := by simp [cellsTrG]
  -- The facts of the filter.
  have hfaL := faceAs_length g
  have hfaB : ∀ i < x.sp.R_st.cells.length,
      (faceAsG g).getD (i + 1) 0 < (sideG g).length ∧
        (faceAsG g).getD (i + 1) 0 < (otnG g).length := fun i hi => by
    rw [sideG_length, otnG_length]
    have := faceAs_lt h g i hi
    exact ⟨this, this⟩
  have hvL : (x.origV.map (x.keptV.getD · 0)).length = x.Sst.graph.n := by
    rw [List.length_map, origV_length]
  have heL : (x.origE.map (x.keptE.getD · 0)).length = x.Sst.graph.m := by
    rw [List.length_map, origE_length]
  have hcB : ∀ c ∈ x.sp.R_st.cells,
      (∀ v ∈ c.ports, v < (x.origV.map (x.keptV.getD · 0)).length) ∧
      (∀ v ∈ c.verts, v < (x.origV.map (x.keptV.getD · 0)).length) ∧
      (∀ e ∈ c.edges, e < (x.origE.map (x.keptE.getD · 0)).length) := by
    rw [hvL, heL]; exact cells_in h
  have hRlt : ∀ v ∈ (trRG g).2.tail.dropLast, v < (x.origV.map (x.keptV.getD · 0)).length :=
    fun v hv => by rw [hvL]; exact hRn v (List.mem_of_mem_tail (List.mem_of_mem_dropLast hv))
  have hLlt : ∀ v ∈ (trLG g).2.tail.dropLast, v < (x.origV.map (x.keptV.getD · 0)).length :=
    fun v hv => by rw [hvL]; exact hLn v (List.mem_of_mem_tail (List.mem_of_mem_dropLast hv))
  have hpsl : (x.sp.R_st.cells.map Cell.ports).flatten.length ≤ S := by wr_omega
  have hvsl : (x.sp.R_st.cells.map Cell.verts).flatten.length ≤ S := by wr_omega
  have hesl : (x.sp.R_st.cells.map Cell.edges).flatten.length ≤ S := by wr_omega
  have hnc : x.sp.R_st.cells.length + 1 ≤ S := by wr_omega
  have hnc' : x.sp.R_st.cells.length ≤ S := Nat.le_of_succ_le hnc
  -- The bounds of the call.
  have hγ := gamma_le h g
  have hrim := rim_le h g
  have hMF := MrimH_F h g
  have hsdL : b + 67 * S + (sideG g).length < 2 ^ w := by rw [sideG_length]; wr_omega
  have hotL : b + 71 * S + (otnG g).length < 2 ^ w := by rw [otnG_length]; wr_omega
  have htR : b + 48 * S + (trRG g).2.length < 2 ^ w := by wr_omega
  have htL : b + 49 * S + (trLG g).2.length < 2 ^ w := by wr_omega
  have hiR : b + 91 * S + ((trRG g).2.length - 2) < 2 ^ w := by wr_omega
  have hiL : b + 92 * S + ((trLG g).2.length - 2) < 2 ^ w := by wr_omega
  have hGn : x.G.n ≤ S := by wr_omega
  have hGm : x.G.m ≤ S := by wr_omega
  have hRS : (trRG g).2.length - 2 ≤ S := by wr_omega
  have hLS : (trLG g).2.length - 2 ≤ S := by wr_omega
  -- Split slots `81` to `92`, each into the part that the filter writes and the rest.
  have hsplit : Assn.free (b + 81 * S) (12 * S) =
      Assn.free (b + 81 * S) S * Assn.free (b + 82 * S) S * Assn.free (b + 83 * S) S *
      Assn.free (b + 84 * S) S * Assn.free (b + 85 * S) S * Assn.free (b + 86 * S) S *
      Assn.free (b + 87 * S) S * Assn.free (b + 88 * S) S * Assn.free (b + 89 * S) S *
      Assn.free (b + 90 * S) S * Assn.free (b + 91 * S) S * Assn.free (b + 92 * S) S := by
    conv_lhs => rw [bandRect_free_slots, bandRect_free_slots, bandRect_free_slots,
      bandRect_free_slots, bandRect_free_slots, bandRect_free_slots, bandRect_free_slots,
      bandRect_free_slots, bandRect_free_slots, bandRect_free_slots, bandRect_free_slots]
    simp only [Nat.reduceAdd, one_mul, mul_assoc]
  have hcut : Assn.free (b + 81 * S) (12 * S) =
      (Assn.free (b + 81 * S) x.sp.R_st.cells.length *
        Assn.free (b + 81 * S + x.sp.R_st.cells.length) (S - x.sp.R_st.cells.length)) *
      (Assn.free (b + 82 * S) x.sp.R_st.cells.length *
        Assn.free (b + 82 * S + x.sp.R_st.cells.length) (S - x.sp.R_st.cells.length)) *
      Assn.free (b + 83 * S) S *
      (Assn.free (b + 84 * S) (x.sp.R_st.cells.length + 1) *
        Assn.free (b + 84 * S + (x.sp.R_st.cells.length + 1)) (S - (x.sp.R_st.cells.length + 1))) *
      Assn.free (b + 85 * S) S *
      (Assn.free (b + 86 * S) (x.sp.R_st.cells.length + 1) *
        Assn.free (b + 86 * S + (x.sp.R_st.cells.length + 1)) (S - (x.sp.R_st.cells.length + 1))) *
      Assn.free (b + 87 * S) S *
      (Assn.free (b + 88 * S) (x.sp.R_st.cells.length + 1) *
        Assn.free (b + 88 * S + (x.sp.R_st.cells.length + 1)) (S - (x.sp.R_st.cells.length + 1))) *
      (Assn.free (b + 89 * S) x.G.n * Assn.free (b + 89 * S + x.G.n) (S - x.G.n)) *
      (Assn.free (b + 90 * S) x.G.m * Assn.free (b + 90 * S + x.G.m) (S - x.G.m)) *
      (Assn.free (b + 91 * S) ((trRG g).2.length - 2) *
        Assn.free (b + 91 * S + ((trRG g).2.length - 2)) (S - ((trRG g).2.length - 2))) *
      (Assn.free (b + 92 * S) ((trLG g).2.length - 2) *
        Assn.free (b + 92 * S + ((trLG g).2.length - 2)) (S - ((trLG g).2.length - 2))) := by
    rw [hsplit, bandRect_free_take (b + 81 * S) S _ hnc', bandRect_free_take (b + 82 * S) S _ hnc',
      bandRect_free_take (b + 84 * S) S _ hnc, bandRect_free_take (b + 86 * S) S _ hnc,
      bandRect_free_take (b + 88 * S) S _ hnc, bandRect_free_take (b + 89 * S) S _ hGn,
      bandRect_free_take (b + 90 * S) S _ hGm, bandRect_free_take (b + 91 * S) S _ hRS,
      bandRect_free_take (b + 92 * S) S _ hLS]
  clear hsplit
  sep_apply hcut
  clear hcut
  sep_step from (⟨⟨x.sp.R_st.cells, faceAsG g, sideG g, otnG g, x.origV.map (x.keptV.getD · 0),
    x.origE.map (x.keptE.getD · 0), S⟩, MrectG g, S, x.G.n, x.G.m, (trRG g).2, (trLG g).2⟩ :
    FilterRectInput)
  -- The kept cells are the cells of `x.rect`; drop the room after each array.
  rw [rectCells_eq h g, inner_eq hRn, inner_eq hLn]
  rw [rectCells_eq h g] at hkc
  subst hkc
  sep_apply (bandRect_list_pad (b + 81 * S) ((rectCellsG g).map Cell.face)
    (x.sp.R_st.cells.length - (rectCellsG g).length))
  sep_apply (bandRect_list_pad (b + 82 * S) ((rectCellsG g).map fun c => c.ports.length)
    (x.sp.R_st.cells.length - (rectCellsG g).length))
  sep_apply (bandRect_list_pad (b + 83 * S) ((rectCellsG g).map Cell.ports).flatten
    (S - ((rectCellsG g).map Cell.ports).flatten.length))
  sep_apply (bandRect_list_pad (b + 84 * S) (csrListOffs ((rectCellsG g).map Cell.ports))
    (x.sp.R_st.cells.length - (rectCellsG g).length))
  sep_apply (bandRect_list_pad (b + 85 * S) ((rectCellsG g).map Cell.verts).flatten
    (S - ((rectCellsG g).map Cell.verts).flatten.length))
  sep_apply (bandRect_list_pad (b + 86 * S) (csrListOffs ((rectCellsG g).map Cell.verts))
    (x.sp.R_st.cells.length - (rectCellsG g).length))
  sep_apply (bandRect_list_pad (b + 87 * S) ((rectCellsG g).map Cell.edges).flatten
    (S - ((rectCellsG g).map Cell.edges).flatten.length))
  sep_apply (bandRect_list_pad (b + 88 * S) (csrListOffs ((rectCellsG g).map Cell.edges))
    (x.sp.R_st.cells.length - (rectCellsG g).length))
  have : ∀ a n, Affine (Assn.block a n) := fun a n => ⟨Assn.noDebt_block a n⟩
  dsimp only [lcFilterRectCellsCost, lcFilterRectCellsCoreCost, lcNodeMaskCost]
  sep_run

end MinorDecomp
