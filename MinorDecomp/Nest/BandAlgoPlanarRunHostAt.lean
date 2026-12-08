/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresSt
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Host Peel from the Tables of Stages (c) and (d) (`lpRunHostAt`)

`lpRunHostAt` reads the 18 pointers and numbers that `lpRunHost` needs from the descriptors of
stages (c) and (d), and calls it. The host uses `34 S` words from `bh`: the `29` slots of
`lpRunHost`, then `5 S` words for the words of the host at `bh + 29 S`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The data of the host peel of stage (e). -/
noncomputable abbrev LpRunSphStIn.host (z : LpRunSphStIn) : LpRunHostIn :=
  ⟨z.I, z.rc2, z.rb, z.cyc, z.hout, z.S⟩

/-- Peel the host from the descriptors of stages (c) and (d). -/
wram_def lpRunHostAt (hostP : ℕ) (nI, S, pFD, pYD, bh, pTop0, pTop1) {
  pT0 := mem[pFD + 0]
  pT1 := mem[pFD + 1]
  pT2 := mem[pFD + 2]
  pLab := mem[pFD + 3]
  pPF := mem[pFD + 6]
  pPO := mem[pFD + 7]
  pVF := mem[pFD + 8]
  pVO := mem[pFD + 9]
  pEF := mem[pFD + 10]
  pEO := mem[pFD + 11]
  pFA := mem[pFD + 12]
  F := mem[pFD + 17]
  outerRef := mem[pFD + 18]
  nc := mem[pFD + 21]
  pG1F := mem[pYD + 8]
  pG1O := mem[pYD + 9]
  pG2F := mem[pYD + 10]
  pG2O := mem[pYD + 11]
  len := hostP(bh, S, pT0, pT1, pT2, pLab, pFA, pPF, pPO, pVF, pVO, pEF, pEO, pG1F, pG1O, pG2F,
    pG2O, pTop0, pTop1, F, nI, outerRef, nc, bh + 29 * S)
  return len
}

/-- Spec of `lpRunHostAt`. -/
noncomputable def lpRunHostAtSpec (w : ℕ) :
    Spec (LpRunSphStIn × LpRunRectPtrs × LpRunRefBandPtrs × LpRunCyclesPtrs) where
  pre := fun (z, ptRect, ptRef, ptCyc) args =>
    ⨆ (bh : ℕ) (pTop0 : ℕ) (pTop1 : ℕ),
      ⌜args = [z.I.n, z.S, ptRef.pDesc, ptCyc.pDesc, bh, pTop0, pTop1] ∧ z.host.Ok ∧
        LpRunSphStFits z w ptRect ptRef ptCyc ∧
        pTop0 + z.host.sh.sph0.topList.length < 2 ^ w ∧
        pTop1 + z.host.sh.sph1.topList.length < 2 ^ w ∧ bh + 34 * z.S < 2 ^ w ∧ 40 < 2 ^ w⌝ *
      lpRunSphStTabs z ptRect ptRef ptCyc *
      Assn.list pTop0 z.host.sh.sph0.topList * Assn.list pTop1 z.host.sh.sph1.topList *
      Assn.free bh (34 * z.S)
  post := fun (z, ptRect, ptRef, ptCyc) args ret =>
    ⨆ (bh : ℕ) (pTop0 : ℕ) (pTop1 : ℕ),
      ⌜args = [z.I.n, z.S, ptRef.pDesc, ptCyc.pDesc, bh, pTop0, pTop1] ∧
        ret = z.host.sh.host.encode.length ∧ z.host.sh.rev0 = false ∧
        z.host.sh.rev1 = false⌝ *
      lpRunSphStTabs z ptRect ptRef ptCyc *
      Assn.list pTop0 z.host.sh.sph0.topList * Assn.list pTop1 z.host.sh.sph1.topList *
      Assn.list (bh + 29 * z.S) z.host.sh.host.encode *
      Assn.list (bh + 27 * z.S) [z.host.sh.hole0, z.host.sh.hole1]

/-- Time of `lpRunHostAt`. -/
noncomputable def lpRunHostAtCost (z : LpRunSphStIn) : ℕ := lpRunHostCost z.host + 200

/-- The tables of stages (b), (c), (d) other than the descriptors and the tables that the host
peel reads. -/
noncomputable def lpRunHostStRest (z : LpRunSphStIn) (ptRect : LpRunRectPtrs)
    (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs) : Assn :=
  lpRunRectRestS z.I z.st ptRect * Assn.list ptRect.pInR z.rc2.inR *
  Assn.list ptRect.pInL z.rc2.inL *
  Assn.list ptRef.pSurfFace (z.rb.surfCells.map Cell.face) *
  Assn.list ptRef.pSurfNp (z.rb.surfCells.map fun c => c.ports.length) *
  Assn.list ptRef.pSurfFB z.rb.surfFaceBs * Assn.list ptRef.pSurfCh z.surfCh *
  Assn.list ptRef.pInG1 z.rb.inG1 * Assn.list ptRef.pInG2 z.rb.inG2 *
  lpRunSphDTabs z.cyc.D1 ptCyc.pD1VF ptCyc.pD1VO ptCyc.pD1EF ptCyc.pD1EO *
  lpRunSphDTabs z.cyc.D2 ptCyc.pD2VF ptCyc.pD2VO ptCyc.pD2EF ptCyc.pD2EO

/-- The tables that the host peel reads, at the pointers in the descriptors `FD`, `YD`. -/
noncomputable def lpRunHostAtTabs (z : LpRunSphStIn) (FD YD : List ℕ) : Assn :=
  lpRunHostRefTabs z.rb (FD.getD 0 0) (FD.getD 1 0) (FD.getD 2 0) (FD.getD 3 0) (FD.getD 12 0)
    (FD.getD 6 0) (FD.getD 7 0) (FD.getD 8 0) (FD.getD 9 0) (FD.getD 10 0) (FD.getD 11 0) *
  Assn.list (YD.getD 8 0) z.cyc.Γ1.flatten * Assn.list (YD.getD 9 0) (csrListOffs z.cyc.Γ1) *
  Assn.list (YD.getD 10 0) z.cyc.Γ2.flatten * Assn.list (YD.getD 11 0) (csrListOffs z.cyc.Γ2)

end

/-- The tables of stages (b), (c), (d) as the three descriptors, the tables of the host peel, and
the rest. -/
public theorem lpRunHostSt_split (z : LpRunSphStIn) (ptRect : LpRunRectPtrs)
    (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs) :
    lpRunSphStTabs z ptRect ptRef ptCyc =
      Assn.list ptRect.pDesc (lpRunRectDesc z.I z.st ptRect) *
      Assn.list ptRef.pDesc (lpRunRefBandDesc z.I z.st ptRef) *
      Assn.list ptCyc.pDesc (lpRunCyclesDesc z.I z.st ptCyc) *
      lpRunHostAtTabs z (lpRunRefBandDesc z.I z.st ptRef) (lpRunCyclesDesc z.I z.st ptCyc) *
      lpRunHostStRest z ptRect ptRef ptCyc := by
  unfold lpRunSphStTabs
  rw [lpRunRect_split_S]
  unfold lpRunHostStRest lpRunHostAtTabs lpRunHostRefTabs lpRunSphDTabs lpRunRefBandTabs
    lpRunCyclesTabs
  simp only [lpRunRefBandDesc, lpRunCyclesDesc, List.getD_cons_succ, List.getD_cons_zero,
    LpRunSphStIn.rc2, LpRunSphStIn.rb, LpRunSphStIn.cyc, lpRunRB]
  generalize planarCropDet z.I = cr
  generalize planarRectDet z.I cr z.st = rc2
  generalize planarRefBandDet cr rc2 = rb
  generalize planarCyclesDet z.I cr rc2 rb = cyc
  apply le_antisymm <;> sep_entail

/-- The numbers and the fit of the tables that the host peel reads. -/
public theorem lpRunHostAt_facts (z : LpRunSphStIn) (w : ℕ) (ptRect : LpRunRectPtrs)
    (ptRef : LpRunRefBandPtrs) (ptCyc : LpRunCyclesPtrs)
    (hf : LpRunSphStFits z w ptRect ptRef ptCyc) :
    (lpRunRefBandDesc z.I z.st ptRef).getD 17 0 = z.rb.M_ref.F ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD 18 0 = z.rb.outer_ref ∧
      (lpRunRefBandDesc z.I z.st ptRef).getD 21 0 = z.rb.surfCells.length ∧
      LpRunHostRefFits z.rb w ((lpRunRefBandDesc z.I z.st ptRef).getD 0 0)
        ((lpRunRefBandDesc z.I z.st ptRef).getD 1 0) ((lpRunRefBandDesc z.I z.st ptRef).getD 2 0)
        ((lpRunRefBandDesc z.I z.st ptRef).getD 3 0)
        ((lpRunRefBandDesc z.I z.st ptRef).getD 12 0)
        ((lpRunRefBandDesc z.I z.st ptRef).getD 6 0) ((lpRunRefBandDesc z.I z.st ptRef).getD 7 0)
        ((lpRunRefBandDesc z.I z.st ptRef).getD 8 0) ((lpRunRefBandDesc z.I z.st ptRef).getD 9 0)
        ((lpRunRefBandDesc z.I z.st ptRef).getD 10 0)
        ((lpRunRefBandDesc z.I z.st ptRef).getD 11 0) ∧
      (lpRunCyclesDesc z.I z.st ptCyc).getD 8 0 + z.cyc.Γ1.flatten.length < 2 ^ w ∧
      (lpRunCyclesDesc z.I z.st ptCyc).getD 9 0 + z.cyc.Γ1.length + 1 < 2 ^ w ∧
      (lpRunCyclesDesc z.I z.st ptCyc).getD 10 0 + z.cyc.Γ2.flatten.length < 2 ^ w ∧
      (lpRunCyclesDesc z.I z.st ptCyc).getD 11 0 + z.cyc.Γ2.length + 1 < 2 ^ w := by
  obtain ⟨hfr, hff, hfy, hch⟩ := hf
  unfold LpRunRefBandPtrs.Fits at hff
  unfold LpRunCyclesPtrs.Fits at hfy
  obtain ⟨hl1, hl2, hl3, hl4⟩ := lpRunCyc_lengths z.I (planarCropDet z.I)
    (planarRectDet z.I (planarCropDet z.I) z.st)
    (planarRefBandDet (planarCropDet z.I) (planarRectDet z.I (planarCropDet z.I) z.st))
  unfold LpRunHostRefFits
  simp only [lpRunRefBandDesc, lpRunCyclesDesc, List.getD_cons_succ, List.getD_cons_zero,
    LpRunSphStIn.rc2, LpRunSphStIn.rb, LpRunSphStIn.cyc, lpRunRB, true_and] at hff hfy ⊢
  wr_omega

private theorem lpRunHostAt_free (bh S : ℕ) :
    Assn.free bh (34 * S) = Assn.free bh (29 * S) * Assn.free (bh + 29 * S) (5 * S) := by
  rw [show 34 * S = 29 * S + 5 * S by wr_omega, Assn.free_add']

set_option maxHeartbeats 2000000 in
public theorem lpRunHostAt_meets {w : ℕ} {p : Program} {fn hostP : ℕ}
    (hp : p.procs[fn]? = some (lpRunHostAt hostP))
    (hho : Meets w p hostP ((lpRunHostSpec w).withCost fun x _ => lpRunHostCost x)) :
    Meets w p fn ((lpRunHostAtSpec w).withCost fun x _ => lpRunHostAtCost x.1) := by
  sep_enter ⟨z, ptRect, ptRef, ptCyc⟩ with hok hfit hT0 hT1 hb hw
  obtain ⟨v17, v18, v21, hRF, hG1F, hG1O, hG2F, hG2O⟩ :=
    lpRunHostAt_facts z w ptRect ptRef ptCyc hfit
  have hFL : (lpRunRefBandDesc z.I z.st ptRef).length = 28 := by simp [lpRunRefBandDesc]
  have hYL : (lpRunCyclesDesc z.I z.st ptCyc).length = 18 := by simp [lpRunCyclesDesc]
  have hpF : ptRef.pDesc + 28 < 2 ^ w := hfit.2.1.1
  have hpY : ptCyc.pDesc + 18 < 2 ^ w := hfit.2.2.1.1
  clear hfit
  dsimp only [lpRunHostAtCost]
  sep_apply (lpRunHostSt_split z ptRect ptRef ptCyc)
  sep_apply (lpRunHostAt_free bh z.S)
  unfold lpRunHostAtTabs
  generalize hRD : lpRunRectDesc z.I z.st ptRect = RD at *
  generalize hFD : lpRunRefBandDesc z.I z.st ptRef = FD at *
  generalize hYD : lpRunCyclesDesc z.I z.st ptCyc = YD at *
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0, v17]
  sep_step; rw [← List.getD_eq_getElem _ 0, v18]
  sep_step; rw [← List.getD_eq_getElem _ 0, v21]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step from z.host
  sep_step
  subst hRD hFD hYD
  rw [lpRunHostSt_split z ptRect ptRef ptCyc]
  unfold lpRunHostAtTabs
  sep_entail

end MinorDecomp
