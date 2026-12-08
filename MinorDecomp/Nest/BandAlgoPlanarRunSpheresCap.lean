/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresSpec
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Slot Size of Stage (e) (`lpRunSpheresCap`)

Stage (e) keeps the tables of the two spheres and of the host in slots of `S` words. Each slot
must hold the largest table put there: twice the flags of the refined band, ten words for each
cell, the flat lists of the cells and of the traces, the two lists of an opening, and the levels
(`lpRunSpheresCapOf`). The peeled maps have at most the flags of the refined band, so these
bounds also cover the tables of the peeled maps. `lpRunSpheresCap` reads the eleven numbers from
the descriptors of stages (b), (c), (d) and returns `S`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Read the slot size of stage (e) from the descriptors. -/
wram_def lpRunSpheresCap (nI, pRD, pFD, pYD) {
  nR := mem[pRD + 35]
  nL := mem[pRD + 37]
  F := mem[pFD + 17]
  nc := mem[pFD + 21]
  fP := mem[pFD + 22]
  fV := mem[pFD + 23]
  fE := mem[pFD + 24]
  g1 := mem[pFD + 25]
  g2 := mem[pFD + 26]
  t1 := mem[pYD + 16]
  t2 := mem[pYD + 17]
  return 4 * F + 14 * nc + fP + fV + fE + 3 * (t1 + t2) + nR + nL + g1 + g2 + 3 * nI + 30
}

/-- Spec of `lpRunSpheresCap`. -/
noncomputable def lpRunSpheresCapSpec (w : ℕ) :
    Spec (LpRunSphStIn × LpRunRectPtrs × LpRunRefBandPtrs × LpRunCyclesPtrs) where
  pre := fun (z, ptRect, ptRef, ptCyc) args =>
    ⌜args = [z.I.n, ptRect.pDesc, ptRef.pDesc, ptCyc.pDesc] ∧
      LpRunSphStFits z w ptRect ptRef ptCyc ∧ lpRunSpheresCapOf z.I z.st < 2 ^ w⌝ *
    lpRunSphStTabs z ptRect ptRef ptCyc
  post := fun (z, ptRect, ptRef, ptCyc) args ret =>
    ⌜args = [z.I.n, ptRect.pDesc, ptRef.pDesc, ptCyc.pDesc] ∧
      ret = lpRunSpheresCapOf z.I z.st⌝ *
    lpRunSphStTabs z ptRect ptRef ptCyc

/-- Time of `lpRunSpheresCap`. -/
def lpRunSpheresCapCost : ℕ := 200

end

/-- The eleven numbers that `lpRunSpheresCap` reads from the descriptors. -/
public theorem lpRunSpheresCap_vals (z : LpRunSphStIn) (ptRect : LpRunRectPtrs)
    (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs) :
    (lpRunRectDesc z.I z.st ptRect).getD 35 0 = z.rc2.inR.length ∧
      (lpRunRectDesc z.I z.st ptRect).getD 37 0 = z.rc2.inL.length ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD 17 0 = z.rb.M_ref.F ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD 21 0 = z.rb.surfCells.length ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD 22 0 =
        (z.rb.surfCells.map Cell.ports).flatten.length ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD 23 0 =
        (z.rb.surfCells.map Cell.verts).flatten.length ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD 24 0 =
        (z.rb.surfCells.map Cell.edges).flatten.length ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD 25 0 = z.rb.inG1.length ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD 26 0 = z.rb.inG2.length ∧
      (lpRunCyclesDesc z.I z.st ptCyc).getD 16 0 = z.cyc.Γ1.flatten.length ∧
      (lpRunCyclesDesc z.I z.st ptCyc).getD 17 0 = z.cyc.Γ2.flatten.length := by
  simp only [lpRunRectDesc, lpRunRefBandDesc, lpRunCyclesDesc, List.getD_cons_succ,
    List.getD_cons_zero, LpRunSphStIn.rc2, LpRunSphStIn.rb, LpRunSphStIn.cyc, lpRunRB, and_self]

set_option maxHeartbeats 1000000 in
public theorem lpRunSpheresCap_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpRunSpheresCap) :
    Meets w p fn ((lpRunSpheresCapSpec w).withCost fun _ _ => lpRunSpheresCapCost) := by
  sep_enter ⟨z, ptRect, ptRef, ptCyc⟩ with hfit hcap
  obtain ⟨v35, v37, v17, v21, v22, v23, v24, v25, v26, y16, y17⟩ :=
    lpRunSpheresCap_vals z ptRect ptRef ptCyc
  have hRL : (lpRunRectDesc z.I z.st ptRect).length = 38 := by simp [lpRunRectDesc]
  have hFL : (lpRunRefBandDesc z.I z.st ptRef).length = 28 := by simp [lpRunRefBandDesc]
  have hYL : (lpRunCyclesDesc z.I z.st ptCyc).length = 18 := by simp [lpRunCyclesDesc]
  have hpR : ptRect.pDesc + 38 < 2 ^ w := hfit.1.1
  have hpF : ptRef.pDesc + 28 < 2 ^ w := hfit.2.1.1
  have hpY : ptCyc.pDesc + 18 < 2 ^ w := hfit.2.2.1.1
  clear hfit
  dsimp only [lpRunSpheresCapCost]
  sep_apply (lpRunSphSt_split z 0 (by wr_omega) ptRect ptRef ptCyc)
  generalize hRD : lpRunRectDesc z.I z.st ptRect = RD at *
  generalize hFD : lpRunRefBandDesc z.I z.st ptRef = FD at *
  generalize hYD : lpRunCyclesDesc z.I z.st ptCyc = YD at *
  sep_step; rw [← List.getD_eq_getElem _ 0, v35]
  sep_step; rw [← List.getD_eq_getElem _ 0, v37]
  sep_step; rw [← List.getD_eq_getElem _ 0, v17]
  sep_step; rw [← List.getD_eq_getElem _ 0, v21]
  sep_step; rw [← List.getD_eq_getElem _ 0, v22]
  sep_step; rw [← List.getD_eq_getElem _ 0, v23]
  sep_step; rw [← List.getD_eq_getElem _ 0, v24]
  sep_step; rw [← List.getD_eq_getElem _ 0, v25]
  sep_step; rw [← List.getD_eq_getElem _ 0, v26]
  sep_step; rw [← List.getD_eq_getElem _ 0, y16]
  sep_step; rw [← List.getD_eq_getElem _ 0, y17]
  have hC : 4 * z.rb.M_ref.F + 14 * z.rb.surfCells.length +
      (List.map Cell.ports z.rb.surfCells).flatten.length +
      (List.map Cell.verts z.rb.surfCells).flatten.length +
      (List.map Cell.edges z.rb.surfCells).flatten.length +
      3 * (z.cyc.Γ1.flatten.length + z.cyc.Γ2.flatten.length) + z.rc2.inR.length +
      z.rc2.inL.length + z.rb.inG1.length + z.rb.inG2.length + 3 * z.I.n + 30 =
      lpRunSpheresCapOf z.I z.st := rfl
  sep_step
  subst hRD hFD hYD
  rw [lpRunSphSt_split z 0 (by wr_omega)]
  sep_entail

end MinorDecomp
