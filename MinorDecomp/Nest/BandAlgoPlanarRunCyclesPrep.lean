/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueMap
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereArcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Three Lookup Tables of Stage (d) (`lpRunCyclesPrep`)

Before the loop over the levels, stage (d) builds three tables:

1. the node mask of the refined map, from its label table (`lcNodeMask`);
2. the edge-cell table of the surface cells, from the edges of the cells (`lcEdgeCellTab`);
3. the start of each path in the words of the paths (`lhRunTxOffs`).

The traces read the first two, and `lpRunCyclesRail` reads the third.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Build the node mask, the edge-cell table and the path starts. -/
wram_def lpRunCyclesPrep (maskP cellP offsP : ℕ)
    (pLb, F, n, pEF, pEO, nCells, m, pTx, cnt, pNode, pEC, pOffs) {
  z0 := maskP(pLb, F, n, pNode)
  z1 := cellP(pEF, pEO, nCells, pEC, m)
  z2 := offsP(pTx, cnt, pOffs)
  return 0
}

/-- Input of `lpRunCyclesPrep`: the map, the cells, the numbers of vertices and edges, and the
paths. -/
structure LpRunCycPrepIn where
  M : NodeMap
  cells : List Cell
  n : ℕ
  m : ℕ
  rails : List Path

/-- Spec of `lpRunCyclesPrep`. -/
def lpRunCyclesPrepSpec (w : ℕ) : Spec LpRunCycPrepIn where
  pre := fun x args =>
    let es := x.cells.map Cell.edges
    ⨆ (pLb : ℕ) (pEF : ℕ) (pEO : ℕ) (pTx : ℕ) (pNode : ℕ) (pEC : ℕ) (pOffs : ℕ),
      ⌜args = [pLb, x.M.F, x.n, pEF, pEO, x.cells.length, x.m, pTx, x.rails.length, pNode,
          pEC, pOffs] ∧
        pLb + x.M.F < 2 ^ w ∧ pEF + es.flatten.length < 2 ^ w ∧
        pEO + x.cells.length + 1 < 2 ^ w ∧ pTx + (Transaction.mk x.rails).encode.length < 2 ^ w ∧
        pNode + x.n < 2 ^ w ∧ pEC + x.m < 2 ^ w ∧ pOffs + x.rails.length < 2 ^ w ∧
        x.cells.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pLb (nodeMapLabEnc x.M) * Assn.list pEF es.flatten *
      Assn.list pEO (csrListOffs es) * Assn.list pTx (Transaction.mk x.rails).encode *
      Assn.free pNode x.n * Assn.free pEC x.m * Assn.free pOffs x.rails.length
  post := fun x args ret =>
    let es := x.cells.map Cell.edges
    ⨆ (pLb : ℕ) (pEF : ℕ) (pEO : ℕ) (pTx : ℕ) (pNode : ℕ) (pEC : ℕ) (pOffs : ℕ),
      ⌜args = [pLb, x.M.F, x.n, pEF, pEO, x.cells.length, x.m, pTx, x.rails.length, pNode,
          pEC, pOffs] ∧ ret = 0⌝ *
      Assn.list pLb (nodeMapLabEnc x.M) * Assn.list pEF es.flatten *
      Assn.list pEO (csrListOffs es) * Assn.list pTx (Transaction.mk x.rails).encode *
      Assn.list pNode (lcNodeMaskDet x.M x.n) * Assn.list pEC (lcEdgeCellTabDet x.cells x.m) *
      Assn.list pOffs (lhRunTxOffsList x.rails)

/-- Time of `lpRunCyclesPrep`. -/
def lpRunCyclesPrepCost (x : LpRunCycPrepIn) : ℕ :=
  60 * x.M.F + 70 * (x.cells.map Cell.edges).flatten.length + 130 * x.cells.length +
    80 * x.rails.length + 200

end

public theorem lpRunCyclesPrep_meets {w : ℕ} {p : Program} {fn maskP cellP offsP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesPrep maskP cellP offsP))
    (hmask : Meets w p maskP ((lcNodeMaskSpec w).withCost fun x _ => lcNodeMaskCost x.1.F))
    (hcell : Meets w p cellP ((lcEdgeCellTabSpec w).withCost fun x _ =>
      lcEdgeCellTabCost (x.1.map Cell.edges).flatten.length x.1.length))
    (hoffs : Meets w p offsP ((lhRunTxOffsSpec w).withCost fun paths _ =>
      lhRunTxOffsCost paths.length)) :
    Meets w p fn ((lpRunCyclesPrepSpec w).withCost fun x _ => lpRunCyclesPrepCost x) := by
  sep_enter x with hpL hpF hpO hpT hpN hpC hpS hnc hw2
  dsimp only [lpRunCyclesPrepCost, lcNodeMaskCost, lcEdgeCellTabCost, lhRunTxOffsCost] at *
  sep_apply (show Assn.list pLb (nodeMapLabEnc x.M) = Assn.list pLb (tab x.M.F x.M.labN) from rfl)
  sep_step from (x.M, x.M.F, x.n)
  sep_step from (x.cells, x.m)
  sep_step from x.rails
  sep_apply (show Assn.list pLb (tab x.M.F x.M.labN) = Assn.list pLb (nodeMapLabEnc x.M) from rfl)
  sep_run

end MinorDecomp
