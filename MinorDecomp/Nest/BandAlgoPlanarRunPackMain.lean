/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunPack
public import MinorDecomp.Nest.BandAlgoPlanarRunPackMainFacts
import MinorDecomp.Nest.BandAlgoPlanarRunMainCyclesFacts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (f) Wrapper for the Planar Picture Program (`BandAlgoPlanarRunPackMain`)

Bridges `lpRunPack` (`BandAlgoPlanarRunPack.lean`, 9 arguments) to the Stage (f) specification
`lpRunMainPackSpec w` (`BandAlgoPlanarRunMainSpecs.lean`, 8 arguments) consumed by
`bandPlanarPictureRun`:

- `lpRunPackMain`: reads `(I.S.graph.n, I.S.graph.m)` from the input cylinder encoding at `inPtr`,
  calls `lpRunPack` with `q := hp + 2`, reads `outPtr := mem[hp]`, and returns `outPtr + len`.
- `lpRunPackMain_meets`: proves that `lpRunPackMain` meets
  `(lpRunMainPackSpec w).withCost fun x _ => lpRunPackMainCost x.1 x.2.1` given `lpRunPack` by
  its block-preserving specification `lpRunPackBlockSpec w`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Stage (f) entry for `bandPlanarPictureRun`: reads `(I.S.graph.n, I.S.graph.m)` from `inPtr`,
calls `lpRunPack` with `q := hp + 2`, and returns the next free heap pointer `outPtr + len`. -/
wram_def lpRunPackMain (packP : ℕ) (p, nI, inPtr, pCD, pRD, pYD, pSD, hp) {
  cylOff := mem[inPtr + 1]
  gOffIdx := cylOff + 2
  gOff := mem[inPtr + gOffIdx]
  gnIdx := cylOff + gOff
  gn := mem[inPtr + gnIdx]
  gmIdx := gnIdx + 1
  gm := mem[inPtr + gmIdx]
  len := packP(nI, gn, gm, pCD, pRD, pYD, pSD, hp, hp + 2)
  outPtr := mem[hp]
  ret := outPtr + len
  return ret
}

end

private lemma lpPackMain_free_split (hp sp rem : ℕ) :
    Assn.free hp (2 + sp + rem) =
      Assn.free hp 2 * Assn.free (hp + 2) sp * Assn.free (hp + (2 + sp)) rem := by
  rw [Assn.free_add' hp (2 + sp) rem, Assn.free_add' hp 2 sp]

private lemma lpPackMain_list2 (hp a b : ℕ) :
    Assn.list hp [a, b] = (hp ↦ a) * (hp + 1 ↦ b) := by
  simp [Assn.list]

section MainPackProof

attribute [local irreducible] planarPictureDet planarCropDet planarRectDet planarRefBandDet
  planarCyclesDet planarSpheresHostDet planarPictureWordsDet
  lpRunCropTabs lpRunRectTabs lpRunCyclesTabs lpRunSpheresTabs
  lpRunPackSpace lpRunPackCost lpRunPackMainSpace lpRunPackMainCost
  Lemma107PlanarInput.enc cylParts encParts
  LpRunCropPtrs.Fits LpRunRectPtrs.Fits LpRunCyclesPtrs.Fits LpRunSpheresPtrs.Fits
  LpRunPackBounds LpSphChordOk Lemma107PlanarInput.Pre PlanarStripPost

/-- **Stage (f) entry verification:** `lpRunPackMain` meets
`(lpRunMainPackSpec w).withCost fun x _ => lpRunPackMainCost x.1 x.2.1` given `lpRunPack` by its
block-preserving specification `lpRunPackBlockSpec w`. -/
public theorem lpRunPackMain_meets {w : ℕ} {p : Program} {fn packP : ℕ}
    (hproc : p.procs[fn]? = some (lpRunPackMain packP))
    (hPack : Meets w p packP ((lpRunPackBlockSpec w).withCost fun x _ => lpRunPackCost x.1 x.2.1)) :
    Meets w p fn ((lpRunMainPackSpec w).withCost fun x _ => lpRunPackMainCost x.1 x.2.1) := by
  sep_enter ⟨I, st, inPtr, ptCrop, ptRect, ptCyc, ptSph, ch0, ch1, rem⟩ with
    hpre hst hch0 hch1 hinFit hfc hfr hfy hfs hhpFit
  obtain ⟨h1lt, h1eq, h2lt, _, h2eq, _, _, _, hg1lt, hgneq, hgmeq⟩ := lpRunMain_enc_reads I
  wr_set cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
  wr_set cylOff := partStart I.parts 0
  wr_set gOff := partStart cylPs 1
  have hFacts : LpRunPackFacts I st := lpRunPackFacts_of_pre hpre hst
  have hBounds : LpRunPackBounds I st w := lpRunPackBounds_of_pre hpre hst hinFit hhpFit
  have hsp_def : lpRunPackMainSpace I st = 2 + lpRunPackSpace I st := by
    unfold lpRunPackMainSpace; rfl
  have hcost_def : lpRunPackMainCost I st = lpRunPackCost I st + 200 := by
    unfold lpRunPackMainCost; rfl
  rw [hsp_def] at hhpFit ⊢
  rw [hcost_def]
  sep_apply (lpPackMain_free_split hp (lpRunPackSpace I st) rem)
  have hhp2 : hp + 2 < 2 ^ w := by wr_omega
  have hqsp : hp + 2 + lpRunPackSpace I st < 2 ^ w := by wr_omega
  have hread1 : inPtr + 1 < 2 ^ w := by wr_omega
  have hc2 : cylOff + 2 < 2 ^ w := by wr_omega
  have hread2 : inPtr + (cylOff + 2) < 2 ^ w := by wr_omega
  have hcg : cylOff + gOff < 2 ^ w := by wr_omega
  have hread3 : inPtr + (cylOff + gOff) < 2 ^ w := by wr_omega
  have hcg1 : cylOff + gOff + 1 < 2 ^ w := by wr_omega
  have hread4 : inPtr + (cylOff + gOff + 1) < 2 ^ w := by wr_omega
  -- Read cylOff, gOff, gn = I.S.graph.n, gm = I.S.graph.m from I.enc
  sep_step
  have hcyl_val : I.enc[1]'h1lt = cylOff := by
    rw [← List.getD_eq_getElem I.enc 0 h1lt]; exact h1eq
  rw [hcyl_val] at hcylOff_1; subst cylOff_1
  sep_step
  sep_step
  have hgOff_val : I.enc[cylOff + 2]'h2lt = gOff := by
    rw [← List.getD_eq_getElem I.enc 0 h2lt]; exact h2eq
  rw [hgOff_val] at hgOff_1; subst gOff_1
  sep_step
  sep_step
  have hgn_val : I.enc[cylOff + gOff]'(by wr_omega) = I.S.graph.n := by
    rw [← List.getD_eq_getElem I.enc 0 (by wr_omega)]; exact hgneq
  rw [hgn_val] at hgn; subst gn
  sep_step
  subst gmIdx
  sep_step
  have hgm_val : I.enc[cylOff + gOff + 1]'hg1lt = I.S.graph.m := by
    rw [← List.getD_eq_getElem I.enc 0 hg1lt]; exact hgmeq
  rw [hgm_val] at hgm; subst gm
  -- Call lpRunPack with q := hp + 2
  sep_step from (I, st, ptCrop, ptRect, ptCyc, ptSph, ch0, ch1)
  have hlen_eq : len = (planarPictureWordsDet I st).length := by assumption
  have hout_lo : hp + 2 ≤ outPtr := by assumption
  have hout_hi : outPtr + (planarPictureWordsDet I st).length = hp + 2 + lpRunPackSpace I st := by
    assumption
  have hout_ret_fit : outPtr + len < 2 ^ w := by wr_omega
  sep_apply (lpPackMain_list2 hp outPtr (planarPictureWordsDet I st).length)
  -- Read outPtr := mem[hp], compute ret := outPtr + len, and return ret
  sep_step
  sep_step
  refine SE.ret (v := outPtr + len) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Outcome.value, Spec.withCost, lpRunMainPackSpec]
  have hret_eq : outPtr + len = hp + (2 + lpRunPackSpace I st) := by wr_omega
  have hblk0 : Assn.block (outPtr + (planarPictureWordsDet I st).length)
      ((outPtr + len) - (outPtr + (planarPictureWordsDet I st).length)) = 1 := by
    rw [show (outPtr + len) - (outPtr + (planarPictureWordsDet I st).length) = 0 by wr_omega]
    exact Assn.block_zero _
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of hp (Assn.le_iSup_of outPtr
      (Assn.le_iSup_of (planarPictureWordsDet I st) le_rfl))) le_rfl)
  rw [hsp_def, hblk0, hret_eq]
  sep_entail

end MainPackProof

end MinorDecomp
