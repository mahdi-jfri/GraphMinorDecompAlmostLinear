/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereMainFacts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Constant-Time Size Reader (`BandAlgoLetterCrossRunSphereTopInit`)

Implements and verifies `lcRunSphereTopInit`: a 0-call constant-time (`lcRunSphereTopInitCost = 320`)
Word-RAM helper that reads `cylLen = idx.cylEnc.length` directly from the `encParts` header at
`pCyl` (`kParts := mem[pCyl]; cylLen := mem[pCyl + 1 + kParts]`) and sums `cylLen + n + 1` with
the 17 Stage (a)–(c) descriptor sizes, returning `lcRunSphereSize idx st`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Read `lcRunSphereSize idx st` in `O(1)` time from `(n, pCyl, pCrDesc, pRcDesc, pRfDesc)`. -/
wram_def lcRunSphereTopInit (n, pCyl, pCrDesc, pRcDesc, pRfDesc) {
  kParts := mem[pCyl]
  cylLen := mem[pCyl + 1 + kParts]
  a := cylLen + n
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
  t := mem[pRcDesc + 23]; a := a + t
  t := mem[pRcDesc + 34]; a := a + t
  t := mem[pRcDesc + 36]; a := a + t
  t := mem[pRcDesc + 35]; a := a + t
  t := mem[pRcDesc + 37]; a := a + t
  t := mem[pRcDesc + 22]; a := a + t
  a := a + 1
  return a
}

/-- Specification of `lcRunSphereTopInit`. -/
noncomputable def lcRunSphereTopInitSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunInputPtrs ×
      LcRunCropPtrs × LcRunRectPtrs × LcRunRefinePtrs) where
  pre := fun (idx, st, ptIn, ptCr, ptRc, ptRf) args =>
    ⌜args = [idx.n, ptIn.cylPtr, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc] ∧
      Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .crosscap ∧ LcRunValidStrip idx st ∧
      ptIn.Fits idx w ∧
      ptCr.pDesc + 46 < 2 ^ w ∧ ptRc.pDesc + 38 < 2 ^ w ∧ ptRf.pDesc + 16 < 2 ^ w ∧
      lcRunSphereSize idx st < 2 ^ w⌝ *
    Assn.list ptIn.cylPtr idx.cylEnc *
    Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
    Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
    Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf)
  post := fun (idx, st, ptIn, ptCr, ptRc, ptRf) args ret =>
    ⌜args = [idx.n, ptIn.cylPtr, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc] ∧
      ret = lcRunSphereSize idx st⌝ *
    Assn.list ptIn.cylPtr idx.cylEnc *
    Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
    Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
    Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf)

end

private def lcRunSphereTopInitAuxSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, pCyl, pCr, pRc, pRf, cylEnc, kParts, dCr, dRc, dRf, S) args =>
    ⌜args = [n, pCyl, pCr, pRc, pRf] ∧
      0 < cylEnc.length ∧ 1 + kParts < cylEnc.length ∧
      cylEnc[0]! = kParts ∧ cylEnc[1 + kParts]! = cylEnc.length ∧
      pCyl + cylEnc.length < 2 ^ w ∧
      dCr.length = 46 ∧ dRc.length = 38 ∧ dRf.length = 16 ∧
      pCr + 46 < 2 ^ w ∧ pRc + 38 < 2 ^ w ∧ pRf + 16 < 2 ^ w ∧ S < 2 ^ w ∧
      S = cylEnc.length + n +
        dCr[33]! + dRf[14]! + dRf[15]! +
        dCr[35]! + dRc[26]! +
        dCr[43]! + dCr[44]! + dCr[45]! +
        dRc[27]! + dRc[28]! + dRc[29]! +
        dRc[23]! +
        dRc[34]! + dRc[36]! + dRc[35]! + dRc[37]! +
        dRc[22]! + 1⌝ *
    Assn.list pCyl cylEnc * Assn.list pCr dCr * Assn.list pRc dRc * Assn.list pRf dRf
  post := fun (n, pCyl, pCr, pRc, pRf, cylEnc, _kParts, dCr, dRc, dRf, S) args ret =>
    ⌜args = [n, pCyl, pCr, pRc, pRf] ∧ ret = S⌝ *
    Assn.list pCyl cylEnc * Assn.list pCr dCr * Assn.list pRc dRc * Assn.list pRf dRf

private theorem lcRunSphereTopInitAux_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcRunSphereTopInit) :
    Meets w p fn ((lcRunSphereTopInitAuxSpec w).withCost fun _ _ => lcRunSphereTopInitCost) := by
  sep_enter ⟨n, pCyl, pCr, pRc, pRf, cylEnc, kParts, dCr, dRc, dRf, S⟩ with
    hCyl0 hKpLt hC0 hCEnd hCylW hCrL hRcL hRfL hCrW hRcW hRfW hSw hS
  dsimp only [lcRunSphereTopInitCost]
  have gCyl : ∀ i (hi : i < cylEnc.length), cylEnc[i]! = cylEnc[i] :=
    fun i hi => getElem!_pos cylEnc i hi
  have gCr : ∀ i (hi : i < dCr.length), dCr[i]! = dCr[i] := fun i hi => getElem!_pos dCr i hi
  have gRc : ∀ i (hi : i < dRc.length), dRc[i]! = dRc[i] := fun i hi => getElem!_pos dRc i hi
  have gRf : ∀ i (hi : i < dRf.length), dRf[i]! = dRf[i] := fun i hi => getElem!_pos dRf i hi
  rw [gCyl 0 hCyl0] at hC0
  rw [gCyl (1 + kParts) hKpLt] at hCEnd
  rw [gCr 33 (by wr_omega), gRf 14 (by wr_omega), gRf 15 (by wr_omega),
      gCr 35 (by wr_omega), gRc 26 (by wr_omega),
      gCr 43 (by wr_omega), gCr 44 (by wr_omega), gCr 45 (by wr_omega),
      gRc 27 (by wr_omega), gRc 28 (by wr_omega), gRc 29 (by wr_omega),
      gRc 23 (by wr_omega),
      gRc 34 (by wr_omega), gRc 36 (by wr_omega), gRc 35 (by wr_omega), gRc 37 (by wr_omega),
      gRc 22 (by wr_omega)] at hS
  sep_step -- kParts := mem[pCyl]
  sep_step -- cylLen := mem[pCyl + 1 + kParts]
  have hcl : cylLen = cylEnc.length := by
    have hidx : cylEnc[0] + 1 = 1 + kParts := by wr_omega
    rw [hcylLen]
    simpa [hidx] using hCEnd
  rw [← hcl] at hS
  sep_run

/-- `lcRunSphereTopInit` meets `lcRunSphereTopInitSpec w` in constant time `320`. -/
public theorem lcRunSphereTopInit_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcRunSphereTopInit) :
    Meets w p fn ((lcRunSphereTopInitSpec w).withCost fun _ _ => lcRunSphereTopInitCost) := by
  obtain ⟨body, hproc, ht⟩ := lcRunSphereTopInitAux_meets hp
  refine ⟨body, hproc, fun ⟨idx, st, ptIn, ptCr, ptRc, ptRf⟩ args => ?_⟩
  let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  have h := ht (idx.n, ptIn.cylPtr, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc,
    idx.cylEnc, ls.length,
    lcRunCropDesc idx ptCr, lcRunRectDesc idx st ptRc, lcRunRefineDesc idx st ptRf,
    lcRunSphereSize idx st) args
  refine h.conseq (fun ρ => ?_) (fun o _ => ?_)
  · dsimp only [Spec.withCost, lcRunSphereTopInitSpec, lcRunSphereTopInitAuxSpec]
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [mul_assoc]
    refine Assn.mul_le_mul_of_le le_rfl
      (Assn.pure_mul_le.mpr fun ⟨hargs, hpre, hℓ, hval, hIn, hCrW, hRcW, hRfW, hSw⟩ => ?_)
    obtain ⟨h0pos, h1lt, h0eq, hend, _, _, _⟩ := lcRunSph_header_facts idx hℓ hpre hval
    have hc0 : idx.cylEnc[0]! = ls.length := by rw [getElem!_pos idx.cylEnc 0 h0pos]; exact h0eq
    have hcEnd : idx.cylEnc[1 + ls.length]! = idx.cylEnc.length := by
      rw [getElem!_pos idx.cylEnc (1 + ls.length) h1lt]; exact hend
    exact Assn.le_pure_mul ⟨hargs, h0pos, h1lt, hc0, hcEnd, hIn.1,
      by simp [lcRunCropDesc], by simp [lcRunRectDesc], by simp [lcRunRefineDesc],
      hCrW, hRcW, hRfW, hSw,
      by simp [lcRunCropDesc, lcRunRectDesc, lcRunRefineDesc, lcRunSphereSize]⟩ le_rfl
  · dsimp only [Spec.withCost, lcRunSphereTopInitSpec, lcRunSphereTopInitAuxSpec]
    exact Assn.le_mul_gc _

end MinorDecomp
