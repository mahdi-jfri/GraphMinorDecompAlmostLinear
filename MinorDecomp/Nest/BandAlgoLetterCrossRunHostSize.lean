/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDefs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Constant-Time Stride Reader (`lcRunHostReadSize`)

Reads `lcRunHostSize idx st` in `O(1)` time from `idx.n` and the Stage (a)–(c) descriptors
`(pCrDesc, pRcDesc, pRfDesc)` without needing `cylLen` or `linkLen`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Constant time bound of `lcRunHostReadSize`. -/
def lcRunHostReadSizeCost : ℕ := 240

/-- Read `lcRunHostSize idx st` in `O(1)` time from `n` and `(pCrDesc, pRcDesc, pRfDesc)`. -/
wram_def lcRunHostReadSize (n, pCrDesc, pRcDesc, pRfDesc) {
  a := n
  t := mem[pCrDesc + 33]; a := a + t
  t := mem[pRfDesc + 14]; a := a + t
  t := mem[pRfDesc + 15]; a := a + t
  t := mem[pCrDesc + 35]; a := a + t
  t := mem[pRcDesc + 26]; a := a + t
  t := mem[pCrDesc + 43]; a := a + t
  t := mem[pCrDesc + 44]; a := a + t
  t := mem[pCrDesc + 45]; a := a + t
  t := mem[pRcDesc + 27]; a := a + t
  t := mem[pRcDesc + 28]; a := a + t
  t := mem[pRcDesc + 29]; a := a + t
  t := mem[pRcDesc + 34]; a := a + t
  t := mem[pRcDesc + 36]; a := a + t
  t := mem[pRcDesc + 35]; a := a + t
  t := mem[pRcDesc + 37]; a := a + t
  a := a + 1
  return a
}

/-- Specification of `lcRunHostReadSize`. -/
noncomputable def lcRunHostReadSizeSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunCropPtrs × LcRunRectPtrs × LcRunRefinePtrs) where
  pre := fun (idx, st, ptCr, ptRc, ptRf) args =>
    ⌜args = [idx.n, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc] ∧
      ptCr.pDesc + 46 < 2 ^ w ∧ ptRc.pDesc + 38 < 2 ^ w ∧ ptRf.pDesc + 16 < 2 ^ w ∧
      lcRunHostSize idx st < 2 ^ w⌝ *
    Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
    Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
    Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf)
  post := fun (idx, st, ptCr, ptRc, ptRf) args ret =>
    ⌜args = [idx.n, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc] ∧
      ret = lcRunHostSize idx st⌝ *
    Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
    Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
    Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf)

end

private def lcRunHostReadSizeAuxSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, pCr, pRc, pRf, dCr, dRc, dRf, S) args =>
    ⌜args = [n, pCr, pRc, pRf] ∧
      dCr.length = 46 ∧ dRc.length = 38 ∧ dRf.length = 16 ∧
      pCr + 46 < 2 ^ w ∧ pRc + 38 < 2 ^ w ∧ pRf + 16 < 2 ^ w ∧ S < 2 ^ w ∧
      S = n +
        dCr[33]! + dRf[14]! + dRf[15]! +
        dCr[35]! + dRc[26]! +
        dCr[43]! + dCr[44]! + dCr[45]! +
        dRc[27]! + dRc[28]! + dRc[29]! +
        dRc[34]! + dRc[36]! + dRc[35]! + dRc[37]! + 1⌝ *
    Assn.list pCr dCr * Assn.list pRc dRc * Assn.list pRf dRf
  post := fun (n, pCr, pRc, pRf, dCr, dRc, dRf, S) args ret =>
    ⌜args = [n, pCr, pRc, pRf] ∧ ret = S⌝ *
    Assn.list pCr dCr * Assn.list pRc dRc * Assn.list pRf dRf

private theorem lcRunHostReadSizeAux_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcRunHostReadSize) :
    Meets w p fn ((lcRunHostReadSizeAuxSpec w).withCost fun _ _ => lcRunHostReadSizeCost) := by
  sep_enter ⟨n, pCr, pRc, pRf, dCr, dRc, dRf, S⟩ with
    hCrL hRcL hRfL hCr hRc hRf hSw hS
  dsimp only [lcRunHostReadSizeCost]
  have gCr : ∀ i (hi : i < dCr.length), dCr[i]! = dCr[i] := fun i hi => getElem!_pos dCr i hi
  have gRc : ∀ i (hi : i < dRc.length), dRc[i]! = dRc[i] := fun i hi => getElem!_pos dRc i hi
  have gRf : ∀ i (hi : i < dRf.length), dRf[i]! = dRf[i] := fun i hi => getElem!_pos dRf i hi
  rw [gCr 33 (by wr_omega), gRf 14 (by wr_omega), gRf 15 (by wr_omega),
      gCr 35 (by wr_omega), gRc 26 (by wr_omega),
      gCr 43 (by wr_omega), gCr 44 (by wr_omega), gCr 45 (by wr_omega),
      gRc 27 (by wr_omega), gRc 28 (by wr_omega), gRc 29 (by wr_omega),
      gRc 34 (by wr_omega), gRc 36 (by wr_omega), gRc 35 (by wr_omega), gRc 37 (by wr_omega)] at hS
  sep_run

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet in
/-- Correctness and constant time bound of `lcRunHostReadSize`. -/
public theorem lcRunHostReadSize_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcRunHostReadSize) :
    Meets w p fn ((lcRunHostReadSizeSpec w).withCost fun _ _ => lcRunHostReadSizeCost) := by
  obtain ⟨body, hproc, ht⟩ := lcRunHostReadSizeAux_meets (w := w) hp
  refine ⟨body, hproc, fun ⟨idx, st, ptCr, ptRc, ptRf⟩ args => ?_⟩
  have h := ht (idx.n, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc,
    lcRunCropDesc idx ptCr, lcRunRectDesc idx st ptRc, lcRunRefineDesc idx st ptRf,
    lcRunHostSize idx st) args
  refine h.conseq (fun ρ => ?_) (fun o ρ => ?_)
  · dsimp only [Spec.withCost, lcRunHostReadSizeSpec, lcRunHostReadSizeAuxSpec]
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [mul_assoc]
    refine Assn.mul_le_mul_of_le le_rfl (Assn.pure_mul_le.mpr fun ⟨hargs, hCr, hRc, hRf, hSw⟩ =>
      Assn.le_pure_mul ⟨hargs, rfl, rfl, rfl, hCr, hRc, hRf, hSw, rfl⟩ le_rfl)
  · dsimp only [Spec.withCost, lcRunHostReadSizeSpec, lcRunHostReadSizeAuxSpec]
    exact Assn.le_mul_gc _

end MinorDecomp
