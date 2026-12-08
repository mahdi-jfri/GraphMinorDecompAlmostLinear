/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunMapFacts
public import MinorDecomp.Nest.BandAlgoStripRectRunLen
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The unit of the slots of `bandStripRect`

`bandStripRect` works in slots of `S = 8 · unit` words (`BandStripRectInput.unit`). Its first
step computes the unit from the input. The two sizes of `Sg` are the first two words of its
graph. The words of the drawing past its first word are found by walking its cells
(`bandRectCellsLen`). The words of the paths `Q_orig`, the lengths of the boundaries, `n`, and the
sizes of `G` are given.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

public section

/-- The words of a drawing from its first cell on: the cells, then the center. -/
theorem bandRect_rend_drop_cells (R : Rendition) :
    R.encode.drop (4 * R.map.F + 3) = R.cells.flatMap Cell.encode ++ [R.center] := by
  rw [bandRect_rend_encode_eq,
    show 4 * R.map.F + 3 = R.map.encode.length + 2 by rw [glueNodeMap_encode_length]; wr_omega,
    List.drop_append, List.drop_of_length_le (by wr_omega), List.nil_append,
    show R.map.encode.length + 2 - R.map.encode.length = 2 by wr_omega]
  rfl

/-- The words of a transaction: its first word, then the words of all its paths. -/
theorem bandRect_tx_encode_length (Ps : List Path) :
    (Transaction.mk Ps).encode.length = 1 + ((Ps.take Ps.length).flatMap Path.encode).length := by
  rw [List.take_length]
  simp only [Transaction.encode, List.length_cons]
  wr_omega

end

/-! ### The program -/

@[expose] public section

/-- Compute the unit of the slots, from the graph of `Sg` at `pSgG`, the drawing at `pR`, and the
sizes given. -/
wram_def bandStripRectUnit (cellsLen : ℕ) (pSgG, pR, q, nX, nY, nn, nG, mG) {
  sn := mem[pSgG]
  sm := mem[pSgG + 1]
  F := mem[pR]
  nc := mem[pR + 4 * F + 2]
  e := cellsLen(pR, 4 * F + 3, nc)
  u := sn + sm + nX + nY + q + e + nG + mG + nn + 16
  return u
}

/-- The cost of `bandStripRectUnit`: linear in the unit. -/
def bandStripRectUnitCost (x : BandStripRectInput) : ℕ := 20 * x.unit + 60

/-- **The spec of `bandStripRectUnit`.** The pre owns the graph of `Sg` and the drawing. The
value is the unit. -/
def bandStripRectUnitSpec (w : ℕ) : Spec BandStripRectInput where
  pre := fun x args =>
    ⨆ (pSgG : ℕ) (pR : ℕ),
      ⌜args = [pSgG, pR, x.sp.Q_orig.encode.length, x.sp.XQ.length, x.YQd.length, x.n, x.G.n,
          x.G.m] ∧
        pSgG + x.Sg.graph.encode.length < 2 ^ w ∧ pR + x.sp.R_st.encode.length < 2 ^ w ∧
        4 * x.unit < 2 ^ w⌝ *
      Assn.list pSgG x.Sg.graph.encode * Assn.list pR x.sp.R_st.encode
  post := fun x args ret =>
    ⨆ (pSgG : ℕ) (pR : ℕ),
      ⌜args = [pSgG, pR, x.sp.Q_orig.encode.length, x.sp.XQ.length, x.YQd.length, x.n, x.G.n,
          x.G.m] ∧ ret = x.unit⌝ *
      Assn.list pSgG x.Sg.graph.encode * Assn.list pR x.sp.R_st.encode

end

/-! ### The proof -/

open BandStripRectInput in
set_option maxHeartbeats 1600000 in
public theorem bandStripRectUnit_meets {w : ℕ} {p : Program} {fn cellsLen : ℕ}
    (hp : p.procs[fn]? = some (bandStripRectUnit cellsLen))
    (hCL : Meets w p cellsLen ((bandRectCellsLenSpec w).withCost fun x _ =>
      60 * x.2.2.length + 20)) :
    Meets w p fn ((bandStripRectUnitSpec w).withCost fun x _ => bandStripRectUnitCost x) := by
  sep_enter x with hpS hpR hu
  dsimp only [bandStripRectUnitCost] at *
  have hU0 := unit_eq (x := x)
  have hRw := R_words (x := x)
  have hRl := bandRect_rend_encode_length x.sp.R_st
  have hGl : x.Sg.graph.encode.length = x.Sg.graph.edges.length * 2 + 2 := by
    simp [Graph.encode, encPairs]
  have hm : x.Sg.graph.edges.length = x.Sg.graph.m := rfl
  sep_step
  sep_step
  simp only [Graph.encode, encPairs, List.getElem_cons_succ, List.getElem_cons_zero] at hsn hsm
  subst hsn hsm
  have h0 : 0 < x.sp.R_st.encode.length := by wr_omega
  sep_step
  rw [bandRect_rend_get_zero _ h0] at hF
  subst hF
  sep_step
  rw [bandRect_rend_get_nc _ (by wr_omega)] at hnc
  subst hnc
  have hpre : x.sp.R_st.cells.flatMap Cell.encode <+:
      x.sp.R_st.encode.drop (4 * x.sp.R_st.map.F + 3) := by
    rw [bandRect_rend_drop_cells]
    exact List.prefix_append _ _
  sep_step from (x.sp.R_st.encode, 4 * x.sp.R_st.map.F + 3, x.sp.R_st.cells)
  have hcl := bandRect_cells_encode_length x.sp.R_st.cells
  sep_run

end MinorDecomp
