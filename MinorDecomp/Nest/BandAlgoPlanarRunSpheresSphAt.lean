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
# One Opening Sphere from the Tables of Stages (b) to (d) (`lpRunSpheresSphAt`)

`lpRunSpheresSphAt` reads the 31 pointers and numbers that `lpRunSpheresSph` needs for opening `o`
from the descriptors of stages (b), (c), (d), and calls it. Opening `0` uses the ends `xR`, `yR`,
the inner list `inR` of the rectangle and `inG1`, the cycles `D1` and the traces `Γ1`, with the top
trace of `Γ2` as the cut; opening `1` uses `y1`, `x1`, `inL`, `inG2`, `D2`, `Γ2`, and the top trace
of `Γ1`. In the descriptors the entries of opening `1` sit right after those of opening `0` (or
right before them), so each read is at an offset linear in `o`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Build the sphere of opening `o` from the descriptors of stages (b), (c), (d). -/
wram_def lpRunSpheresSphAt (sphP : ℕ)
    (o, nI, gn, gm, S, pRD, pFD, pYD, b) {
  pInV := b + 31 * S
  pInE := pInV + (3 * nI + 2) * gn
  pCV := pInE + (3 * nI + 2) * gm
  pCE := pCV + (3 * nI + 2) * gn
  pScr := pCE + (3 * nI + 2) * gm
  cS := mem[pRD + 31 + 2 * o]
  cE := mem[pRD + 32 - 2 * o]
  pSide := mem[pRD + 19 + 2 * o]
  nSide := mem[pRD + 35 + 2 * o]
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
  pFB := mem[pFD + 13]
  pCh := mem[pFD + 14]
  pGap := mem[pFD + 15 + o]
  F := mem[pFD + 17]
  outerRef := mem[pFD + 18]
  fOpen := mem[pFD + 19 + o]
  nc := mem[pFD + 21]
  nGap := mem[pFD + 25 + o]
  pDVF := mem[pYD + 4 * o]
  pDVO := mem[pYD + 4 * o + 1]
  pDEF := mem[pYD + 4 * o + 2]
  pDEO := mem[pYD + 4 * o + 3]
  pGF := mem[pYD + 8 + 2 * o]
  pGO := mem[pYD + 9 + 2 * o]
  pOF := mem[pYD + 10 - 2 * o]
  pOO := mem[pYD + 11 - 2 * o]
  gL := mem[pYD + 16 + o]
  F2 := sphP(b, S, cS, cE, pSide, nSide, pGap, nGap, pT0, pT1, pT2, pLab, pFA, pFB, pPF, pPO,
    pVF, pVO, pEF, pEO, pCh, pGF, pGO, pOF, pOO, pDVF, pDVO, pDEF, pDEO, F, outerRef, fOpen, nc,
    gL, nI, gn, gm, pInV, pInE, pCV, pCE, pScr)
  return F2
}

/-- Spec of `lpRunSpheresSphAt`. -/
noncomputable def lpRunSpheresSphAtSpec (w : ℕ) :
    Spec (LpRunSphStIn × ℕ × LpRunRectPtrs × LpRunRefBandPtrs × LpRunCyclesPtrs) where
  pre := fun (z, o, ptRect, ptRef, ptCyc) args =>
    ⨆ (b : ℕ),
      ⌜args = [o, z.I.n, z.I.S.graph.n, z.I.S.graph.m, z.S, ptRect.pDesc, ptRef.pDesc,
          ptCyc.pDesc, b] ∧ o < 2 ∧ (z.sph o).Ok ∧ LpRunSphStFits z w ptRect ptRef ptCyc ∧
        (z.sph o).cStart < 2 ^ w ∧ (z.sph o).cEnd < 2 ^ w ∧
        b + lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m < 2 ^ w ∧ 40 < 2 ^ w⌝ *
      lpRunSphStTabs z ptRect ptRef ptCyc *
      Assn.free b (lpRunSphSpace z.S z.I.n z.I.S.graph.n z.I.S.graph.m)
  post := fun (z, o, ptRect, ptRef, ptCyc) args ret =>
    ⨆ (b : ℕ),
      ⌜args = [o, z.I.n, z.I.S.graph.n, z.I.S.graph.m, z.S, ptRect.pDesc, ptRef.pDesc,
          ptCyc.pDesc, b] ∧ ret = (z.sph o).pl.sp.M.F⌝ *
      lpRunSphStTabs z ptRect ptRef ptCyc *
      lpRunSphTabs (z.sph o).pl.sp ((z.sph o).ptrsAt b) (z.sph o).pl.ch *
      lpRunSphMapTabs (z.sph o).pl.sp.M (b + 9 * z.S) (b + 10 * z.S) (b + 11 * z.S)
        (b + 12 * z.S) *
      Assn.list (b + 14 * z.S) [(z.sph o).pl.sp.M.F, (z.sph o).pl.sp.fOpen,
        (z.sph o).pl.sp.fOut, (z.sph o).pl.sp.cells.length] *
      Assn.list (b + 26 * z.S) (z.sph o).pl.sp.topList

/-- Time of `lpRunSpheresSphAt`. -/
def lpRunSpheresSphAtCost (S n : ℕ) : ℕ := lpRunSpheresSphCost S n + 400

end

/-- The words of one sphere as its slots, the masks of all levels, and the scratch words. -/
private theorem lpRunSphAt_free (b S nI gn gm : ℕ) :
    Assn.free b (lpRunSphSpace S nI gn gm) = Assn.free b (31 * S) *
      Assn.free (b + 31 * S) ((3 * nI + 2) * gn) *
      Assn.free (b + 31 * S + (3 * nI + 2) * gn) ((3 * nI + 2) * gm) *
      Assn.free (b + 31 * S + (3 * nI + 2) * gn + (3 * nI + 2) * gm) ((3 * nI + 2) * gn) *
      Assn.free (b + 31 * S + (3 * nI + 2) * gn + (3 * nI + 2) * gm + (3 * nI + 2) * gn)
        ((3 * nI + 2) * gm) *
      Assn.free (b + 31 * S + (3 * nI + 2) * gn + (3 * nI + 2) * gm + (3 * nI + 2) * gn +
        (3 * nI + 2) * gm) ((3 * nI + 2) * (5 * S)) := by
  unfold lpRunSphSpace
  rw [Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  simp only [Nat.add_assoc]

/-- A load from a list at index `i` gives the entry `j = i` of the list. -/
private theorem lpRunSphAt_ld {L : List ℕ} {i j r v : ℕ} (hi : i < L.length) (h : r = L[i])
    (hij : i = j) (hv : L.getD j 0 = v) : r = v := by
  subst hij; rw [h, ← hv, List.getD_eq_getElem _ _ hi]

set_option maxHeartbeats 2000000 in
public theorem lpRunSpheresSphAt_meets {w : ℕ} {p : Program} {fn sphP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresSphAt sphP))
    (hsp : Meets w p sphP ((lpRunSpheresSphSpec w).withCost fun x _ =>
      lpRunSpheresSphCost x.pl.S x.pl.n)) :
    Meets w p fn ((lpRunSpheresSphAtSpec w).withCost fun x _ =>
      lpRunSpheresSphAtCost x.1.S x.1.I.n) := by
  sep_enter ⟨z, o, ptRect, ptRef, ptCyc⟩ with ho hok hfit hcs hce hb hw
  have hfi := lpRunSphAt_fits z o ho w ptRect ptRef ptCyc hfit hcs hce
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := lpRunSphAt_vals z o ho ptRect ptRef ptCyc
  obtain ⟨hn, hgn, hgm, hS⟩ := z.sph_dims o
  have hRL : (lpRunRectDesc z.I z.st ptRect).length = 38 := by simp [lpRunRectDesc]
  have hFL : (lpRunRefBandDesc z.I z.st ptRef).length = 28 := by simp [lpRunRefBandDesc]
  have hYL : (lpRunCyclesDesc z.I z.st ptCyc).length = 18 := by simp [lpRunCyclesDesc]
  have hpR : ptRect.pDesc + 38 < 2 ^ w := hfit.1.1
  have hpF : ptRef.pDesc + 28 < 2 ^ w := hfit.2.1.1
  have hpY : ptCyc.pDesc + 18 < 2 ^ w := hfit.2.2.1.1
  clear hfit
  dsimp only [lpRunSpheresSphAtCost]
  sep_apply (lpRunSphSt_split z o ho ptRect ptRef ptCyc)
  sep_apply (lpRunSphAt_free b z.S z.I.n z.I.S.graph.n z.I.S.graph.m)
  unfold lpRunSphAtTabs
  unfold LpRunSphAtFits at hfi
  unfold lpRunSphSpace at hb
  rw [← hn, ← hgn, ← hgm, ← hS] at hb ⊢
  generalize hx : z.sph o = x at *
  generalize hRD : lpRunRectDesc z.I z.st ptRect = RD at *
  generalize hFD : lpRunRefBandDesc z.I z.st ptRef = FD at *
  generalize hYD : lpRunCyclesDesc z.I z.st ptCyc = YD at *
  have h3n : 3 * x.pl.n + 2 < 2 ^ w := by have := hok.hSL; wr_omega
  iterate 5 sep_step
  subst hpInV hpInE hpCV hpCE hpScr
  sep_step; obtain rfl := lpRunSphAt_ld (by wr_omega) hcS (by wr_omega) v1; clear hcS
  sep_step; obtain rfl := lpRunSphAt_ld (by wr_omega) hcE (by wr_omega) v2; clear hcE
  sep_step
  obtain rfl := lpRunSphAt_ld (j := 19 + 2 * o) (by wr_omega) hpSide (by wr_omega) rfl; clear hpSide
  sep_step; obtain rfl := lpRunSphAt_ld (by wr_omega) hnSide (by wr_omega) v3; clear hnSide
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
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; rw [← List.getD_eq_getElem _ 0]
  sep_step; obtain rfl := lpRunSphAt_ld (j := 15 + o) (by wr_omega) hpGap (by wr_omega) rfl; clear hpGap
  sep_step; rw [← List.getD_eq_getElem _ 0, v4]
  sep_step; rw [← List.getD_eq_getElem _ 0, v5]
  sep_step; obtain rfl := lpRunSphAt_ld (by wr_omega) hfOpen (by wr_omega) v6; clear hfOpen
  sep_step; rw [← List.getD_eq_getElem _ 0, v7]
  sep_step; obtain rfl := lpRunSphAt_ld (by wr_omega) hnGap (by wr_omega) v8; clear hnGap
  sep_step; obtain rfl := lpRunSphAt_ld (j := 4 * o) (by wr_omega) hpDVF (by wr_omega) rfl; clear hpDVF
  sep_step
  obtain rfl := lpRunSphAt_ld (j := 4 * o + 1) (by wr_omega) hpDVO (by wr_omega) rfl; clear hpDVO
  sep_step
  obtain rfl := lpRunSphAt_ld (j := 4 * o + 2) (by wr_omega) hpDEF (by wr_omega) rfl; clear hpDEF
  sep_step
  obtain rfl := lpRunSphAt_ld (j := 4 * o + 3) (by wr_omega) hpDEO (by wr_omega) rfl; clear hpDEO
  sep_step; obtain rfl := lpRunSphAt_ld (j := 8 + 2 * o) (by wr_omega) hpGF (by wr_omega) rfl; clear hpGF
  sep_step; obtain rfl := lpRunSphAt_ld (j := 9 + 2 * o) (by wr_omega) hpGO (by wr_omega) rfl; clear hpGO
  sep_step; obtain rfl := lpRunSphAt_ld (j := 10 - 2 * o) (by wr_omega) hpOF (by wr_omega) rfl; clear hpOF
  sep_step; obtain rfl := lpRunSphAt_ld (j := 11 - 2 * o) (by wr_omega) hpOO (by wr_omega) rfl; clear hpOO
  sep_step; obtain rfl := lpRunSphAt_ld (by wr_omega) hgL (by wr_omega) v9; clear hgL
  sep_step from x
  sep_step
  · subst hx; rfl
  · subst hx hRD hFD hYD
    rw [lpRunSphSt_split z o ho]
    unfold lpRunSphAtTabs
    sep_entail

end MinorDecomp
