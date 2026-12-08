/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueMap
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereHelpers
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Global Auxiliary Table Preparation (`BandAlgoLetterCrossRunSpherePrep`)

Builds the six read-only global lookup tables reused across Stage (d) (`lcRunSphere`) from the
Stage (a)–(c) descriptors in linear time using six verified calls:

1. `omMask = markListMask nG Ω_g` via `lcSetSlice`.
2. `isNodeA = lcNodeMaskDet M_A nG` via `lcNodeMask`.
3. `edgeCellA = lcEdgeCellTabDet outerCells mG` via `lcEdgeCellTab`.
4. `isNodeR = lcNodeMaskDet M_R nG` via `lcNodeMask`.
5. `edgeCellR = lcEdgeCellTabDet rectCells mG` via `lcEdgeCellTab`.
6. `railOffs = lcRunTxPathOffs rails_S` via `lcRunRailOffs`.

All six tables are placed contiguously at `pBuf` (total size `3 * nG + 2 * mG + rails_S.length`)
while preserving every Stage (a)–(c) input table untouched.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Input Structure, Layout, Procedure, and Spec -/

@[expose] public section

/-- Plain data input for `lcRunSpherePrep`, parameterized over raw lists and maps so symbolic
execution never unfolds `letterCross*Det`. -/
structure LcRunSpherePrepInput where
  nG : ℕ
  mG : ℕ
  Ω_g : List ℕ
  M_A : NodeMap
  M_R : NodeMap
  outerCells : List Cell
  rectCells : List Cell
  rails_S : List Path
  dCrop : List ℕ
  dRect : List ℕ
  dRef : List ℕ

/-- Contiguous memory footprint (words from `pBuf`) of `lcRunSpherePrep`. -/
def lcRunSpherePrepSpace (nG mG nRails : ℕ) : ℕ :=
  3 * nG + 2 * mG + nRails

/-- Explicit linear time bound of `lcRunSpherePrep`. -/
def lcRunSpherePrepCost (x : LcRunSpherePrepInput) : ℕ :=
  55 * x.Ω_g.length +
  lcNodeMaskCost x.M_A.F +
  lcEdgeCellTabCost (x.outerCells.map Cell.edges).flatten.length x.outerCells.length +
  lcNodeMaskCost x.M_R.F +
  lcEdgeCellTabCost (x.rectCells.map Cell.edges).flatten.length x.rectCells.length +
  lcRunRailOffsCost x.rails_S.length + 260

/-- Stage (d) auxiliary-table builder: reads pointers and sizes from the three Stage (a)–(c)
descriptors and populates `(omMask, isNodeA, edgeCellA, isNodeR, edgeCellR, railOffs)`
contiguously from `pBuf`. -/
wram_def lcRunSpherePrep (setSliceP nodeMaskP edgeCellP railOffsP : ℕ)
    (pCropDesc, pRectDesc, pRefDesc, nG, mG, nRails, pBuf) {
  pOmG := mem[pCropDesc]
  omLen := mem[pCropDesc + 33]
  pOutEF := mem[pCropDesc + 13]
  pOutEO := mem[pCropDesc + 14]
  nOut := mem[pCropDesc + 35]
  pRailsS := mem[pRectDesc + 3]
  pRectEF := mem[pRectDesc + 14]
  pRectEO := mem[pRectDesc + 15]
  nRect := mem[pRectDesc + 26]
  pALb := mem[pRefDesc + 3]
  pRLb := mem[pRefDesc + 10]
  FA := mem[pRefDesc + 14]
  FR := mem[pRefDesc + 15]
  pOmMask := pBuf
  pIsNodeA := pOmMask + nG
  pEdgeCellA := pIsNodeA + nG
  pIsNodeR := pEdgeCellA + mG
  pEdgeCellR := pIsNodeR + nG
  pRailOffs := pEdgeCellR + mG
  r := setSliceP(pOmG, 0, omLen, pOmMask, nG, 1)
  r := nodeMaskP(pALb, FA, nG, pIsNodeA)
  r := edgeCellP(pOutEF, pOutEO, nOut, pEdgeCellA, mG)
  r := nodeMaskP(pRLb, FR, nG, pIsNodeR)
  r := edgeCellP(pRectEF, pRectEO, nRect, pEdgeCellR, mG)
  r := railOffsP(pRailsS, nRails, pRailOffs)
  return 0
}

/-- Output ownership of the six contiguous Stage (d) auxiliary tables at `pBuf`. -/
def lcRunSpherePrepOut (x : LcRunSpherePrepInput) (pBuf : ℕ) : Assn :=
  Assn.list pBuf (markListMask x.nG x.Ω_g) *
  Assn.list (pBuf + x.nG) (lcNodeMaskDet x.M_A x.nG) *
  Assn.list (pBuf + 2 * x.nG) (lcEdgeCellTabDet x.outerCells x.mG) *
  Assn.list (pBuf + 2 * x.nG + x.mG) (lcNodeMaskDet x.M_R x.nG) *
  Assn.list (pBuf + 3 * x.nG + x.mG) (lcEdgeCellTabDet x.rectCells x.mG) *
  Assn.list (pBuf + 3 * x.nG + 2 * x.mG) (lcRunTxPathOffs x.rails_S)

/-- Specification of `lcRunSpherePrep`. -/
def lcRunSpherePrepSpec (w : ℕ) : Spec LcRunSpherePrepInput where
  pre := fun x args =>
    let eOut := x.outerCells.map Cell.edges
    let eRect := x.rectCells.map Cell.edges
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (pRefDesc : ℕ) (pBuf : ℕ)
      (pOmG : ℕ) (pOutEF : ℕ) (pOutEO : ℕ)
      (pRailsS : ℕ) (pRectEF : ℕ) (pRectEO : ℕ)
      (pALb : ℕ) (pRLb : ℕ),
      ⌜args = [pCropDesc, pRectDesc, pRefDesc, x.nG, x.mG, x.rails_S.length, pBuf] ∧
        x.dCrop.length = 46 ∧ x.dRect.length = 38 ∧ x.dRef.length = 16 ∧
        x.dCrop[0]! = pOmG ∧ x.dCrop[33]! = x.Ω_g.length ∧
        x.dCrop[13]! = pOutEF ∧ x.dCrop[14]! = pOutEO ∧ x.dCrop[35]! = x.outerCells.length ∧
        x.dRect[3]! = pRailsS ∧ x.dRect[14]! = pRectEF ∧ x.dRect[15]! = pRectEO ∧
        x.dRect[26]! = x.rectCells.length ∧
        x.dRef[3]! = pALb ∧ x.dRef[10]! = pRLb ∧
        x.dRef[14]! = x.M_A.F ∧ x.dRef[15]! = x.M_R.F ∧
        pCropDesc + 46 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧ pRefDesc + 16 < 2 ^ w ∧
        pOmG + x.Ω_g.length < 2 ^ w ∧
        pOutEF + eOut.flatten.length < 2 ^ w ∧ pOutEO + x.outerCells.length + 1 < 2 ^ w ∧
        x.outerCells.length < 2 ^ w ∧
        pRailsS + (Transaction.mk x.rails_S).encode.length < 2 ^ w ∧
        pRectEF + eRect.flatten.length < 2 ^ w ∧ pRectEO + x.rectCells.length + 1 < 2 ^ w ∧
        x.rectCells.length < 2 ^ w ∧
        pALb + x.M_A.F < 2 ^ w ∧ pRLb + x.M_R.F < 2 ^ w ∧
        pBuf + lcRunSpherePrepSpace x.nG x.mG x.rails_S.length < 2 ^ w ∧
        2 < 2 ^ w⌝ *
      Assn.list pCropDesc x.dCrop * Assn.list pRectDesc x.dRect * Assn.list pRefDesc x.dRef *
      Assn.list pOmG x.Ω_g *
      Assn.list pOutEF eOut.flatten * Assn.list pOutEO (csrListOffs eOut) *
      Assn.list pRailsS (Transaction.mk x.rails_S).encode *
      Assn.list pRectEF eRect.flatten * Assn.list pRectEO (csrListOffs eRect) *
      Assn.list pALb (nodeMapLabEnc x.M_A) * Assn.list pRLb (nodeMapLabEnc x.M_R) *
      Assn.free pBuf (lcRunSpherePrepSpace x.nG x.mG x.rails_S.length)
  post := fun x args ret =>
    let eOut := x.outerCells.map Cell.edges
    let eRect := x.rectCells.map Cell.edges
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (pRefDesc : ℕ) (pBuf : ℕ)
      (pOmG : ℕ) (pOutEF : ℕ) (pOutEO : ℕ)
      (pRailsS : ℕ) (pRectEF : ℕ) (pRectEO : ℕ)
      (pALb : ℕ) (pRLb : ℕ),
      ⌜args = [pCropDesc, pRectDesc, pRefDesc, x.nG, x.mG, x.rails_S.length, pBuf] ∧ ret = 0 ∧
        x.dCrop[0]! = pOmG ∧ x.dCrop[13]! = pOutEF ∧ x.dCrop[14]! = pOutEO ∧
        x.dRect[3]! = pRailsS ∧ x.dRect[14]! = pRectEF ∧ x.dRect[15]! = pRectEO ∧
        x.dRef[3]! = pALb ∧ x.dRef[10]! = pRLb⌝ *
      Assn.list pCropDesc x.dCrop * Assn.list pRectDesc x.dRect * Assn.list pRefDesc x.dRef *
      Assn.list pOmG x.Ω_g *
      Assn.list pOutEF eOut.flatten * Assn.list pOutEO (csrListOffs eOut) *
      Assn.list pRailsS (Transaction.mk x.rails_S).encode *
      Assn.list pRectEF eRect.flatten * Assn.list pRectEO (csrListOffs eRect) *
      Assn.list pALb (nodeMapLabEnc x.M_A) * Assn.list pRLb (nodeMapLabEnc x.M_R) *
      lcRunSpherePrepOut x pBuf

end

/-! ## 2. Proof of `lcRunSpherePrep_meets` -/

private lemma nodeMapLabEnc_eq_tab (M : NodeMap) :
    nodeMapLabEnc M = tab M.F M.labN := by
  refine List.ext_getElem (by simp [nodeMapLabEnc]) fun i hi _ => ?_
  have hiF : i < M.F := by simp [nodeMapLabEnc] at hi; exact hi
  simp [nodeMapLabEnc, tab, NodeMap.labN, hiF]

private lemma lcSetFold_getElem_one (xs mask0 : List ℕ) {i : ℕ} (hi : i < mask0.length) :
    (lcSetFold xs 1 mask0)[i]'(by rw [lcSetFold_length]; exact hi) =
      if i ∈ xs then 1 else mask0[i]'hi := by
  induction xs generalizing mask0 with
  | nil => simp [lcSetFold]
  | cons x rest ih =>
    have hlen : (if x < mask0.length then mask0.set x 1 else mask0).length = mask0.length := by
      split_ifs <;> simp
    have hstep : lcSetFold (x :: rest) 1 mask0 =
        lcSetFold rest 1 (if x < mask0.length then mask0.set x 1 else mask0) := rfl
    simp only [hstep]
    rw [ih _ (by wr_omega)]
    by_cases hmem : i ∈ rest
    · simp [hmem]
    · simp only [hmem, ↓reduceIte, List.mem_cons, or_false]
      by_cases hx : x < mask0.length
      · simp only [hx, ↓reduceIte]
        by_cases hix : i = x
        · subst hix; simp
        · simp [List.getElem_set_ne (Ne.symm hix), hix]
      · simp only [hx, ↓reduceIte]
        have hix : i ≠ x := by wr_omega
        simp [hix]

private lemma lcSetFold_eq_markListMask (n : ℕ) (xs : List ℕ) :
    lcSetFold xs 1 (List.replicate n 0) = markListMask n xs := by
  refine List.ext_getElem (by simp [lcSetFold_length, markListMask]) fun i hi _ => ?_
  have hin : i < n := by simp [lcSetFold_length] at hi; exact hi
  rw [lcSetFold_getElem_one xs (List.replicate n 0) (by simp; exact hin)]
  simp [markListMask]

private lemma free_split6 (p n m k : ℕ) :
    Assn.free p (lcRunSpherePrepSpace n m k) =
      Assn.free p n *
      Assn.free (p + n) n *
      Assn.free (p + 2 * n) m *
      Assn.free (p + 2 * n + m) n *
      Assn.free (p + 3 * n + m) m *
      Assn.free (p + 3 * n + 2 * m) k := by
  have hpeel : ∀ q a b, Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := fun q a b => by
    unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]
  have h1 : lcRunSpherePrepSpace n m k = n + (n + (m + (n + (m + k)))) := by
    unfold lcRunSpherePrepSpace; wr_omega
  rw [h1, hpeel, hpeel, hpeel, hpeel, hpeel]
  simp only [show p + n + n = p + 2 * n by wr_omega,
    show p + 2 * n + m + n = p + 3 * n + m by wr_omega,
    show p + 3 * n + m + m = p + 3 * n + 2 * m by wr_omega, mul_assoc]

set_option maxHeartbeats 600000 in
public theorem lcRunSpherePrep_meets {w : ℕ} {p : Program}
    {fn setSliceP nodeMaskP edgeCellP railOffsP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSpherePrep setSliceP nodeMaskP edgeCellP railOffsP))
    (hSS : Meets w p setSliceP ((lcSetSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30))
    (hNM : Meets w p nodeMaskP ((lcNodeMaskSpec w).withCost fun x _ => lcNodeMaskCost x.1.F))
    (hEC : Meets w p edgeCellP ((lcEdgeCellTabSpec w).withCost fun x _ =>
      lcEdgeCellTabCost (x.1.map Cell.edges).flatten.length x.1.length))
    (hRO : Meets w p railOffsP ((lcRunRailOffsSpec w).withCost fun Ps _ =>
      lcRunRailOffsCost Ps.length)) :
    Meets w p fn ((lcRunSpherePrepSpec w).withCost fun x _ => lcRunSpherePrepCost x) := by
  sep_enter x with hCrL hRcL hRfL
    hCr0 hCr33 hCr13 hCr14 hCr35
    hRc3 hRc14 hRc15 hRc26
    hRf3 hRf10 hRf14 hRf15
    hpCr hpRc hpRf hpOm hpOEF hpOEO hOlt hpRl hpREF hpREO hRlt hpAL hpRL hpBuf hw2
  dsimp only [lcRunSpherePrepCost]
  dsimp only [lcRunSpherePrepSpace] at hpBuf
  have gCr : ∀ i (hi : i < x.dCrop.length), x.dCrop[i]! = x.dCrop[i] := fun i hi => getElem!_pos _ i hi
  have gRc : ∀ i (hi : i < x.dRect.length), x.dRect[i]! = x.dRect[i] := fun i hi => getElem!_pos _ i hi
  have gRf : ∀ i (hi : i < x.dRef.length), x.dRef[i]! = x.dRef[i] := fun i hi => getElem!_pos _ i hi
  rw [gCr 0 (by wr_omega)] at hCr0; rw [gCr 33 (by wr_omega)] at hCr33
  rw [gCr 13 (by wr_omega)] at hCr13; rw [gCr 14 (by wr_omega)] at hCr14; rw [gCr 35 (by wr_omega)] at hCr35
  rw [gRc 3 (by wr_omega)] at hRc3; rw [gRc 14 (by wr_omega)] at hRc14
  rw [gRc 15 (by wr_omega)] at hRc15; rw [gRc 26 (by wr_omega)] at hRc26
  rw [gRf 3 (by wr_omega)] at hRf3; rw [gRf 10 (by wr_omega)] at hRf10
  rw [gRf 14 (by wr_omega)] at hRf14; rw [gRf 15 (by wr_omega)] at hRf15
  -- Read all 13 descriptor slots and compute the 6 output buffer addresses
  sep_step; rw [hCr0] at hpOmG_1; subst pOmG_1
  sep_step; rw [hCr33] at homLen; subst omLen
  sep_step; rw [hCr13] at hpOutEF_1; subst pOutEF_1
  sep_step; rw [hCr14] at hpOutEO_1; subst pOutEO_1
  sep_step; rw [hCr35] at hnOut; subst nOut
  sep_step; rw [hRc3] at hpRailsS_1; subst pRailsS_1
  sep_step; rw [hRc14] at hpRectEF_1; subst pRectEF_1
  sep_step; rw [hRc15] at hpRectEO_1; subst pRectEO_1
  sep_step; rw [hRc26] at hnRect; subst nRect
  sep_step; rw [hRf3] at hpALb_1; subst pALb_1
  sep_step; rw [hRf10] at hpRLb_1; subst pRLb_1
  sep_step; rw [hRf14] at hFA; subst FA
  sep_step; rw [hRf15] at hFR; subst FR
  sep_step
  sep_step; subst pIsNodeA
  sep_step; rw [show pBuf + x.nG + x.nG = pBuf + 2 * x.nG by wr_omega] at hpEdgeCellA; subst pEdgeCellA
  sep_step; subst pIsNodeR
  sep_step; rw [show pBuf + 2 * x.nG + x.mG + x.nG = pBuf + 3 * x.nG + x.mG by wr_omega] at hpEdgeCellR
  subst pEdgeCellR
  sep_step; rw [show pBuf + 3 * x.nG + x.mG + x.mG = pBuf + 3 * x.nG + 2 * x.mG by wr_omega] at hpRailOffs
  subst pRailOffs
  -- Split `Assn.free pBuf` into the 6 contiguous output buffers
  sep_apply free_split6 pBuf x.nG x.mG x.rails_S.length
  -- Call 1: lcSetSlice -> omMask
  sep_apply (show Assn.free pBuf x.nG = Assn.list pBuf (List.replicate x.nG 0) from rfl)
  sep_step from (x.Ω_g, 0, x.Ω_g.length, List.replicate x.nG 0, 1)
  have hOmEq : lcSetFold ((x.Ω_g.drop 0).take x.Ω_g.length) 1 (List.replicate x.nG 0) =
      markListMask x.nG x.Ω_g := by simp [lcSetFold_eq_markListMask]
  sep_apply (show Assn.list pBuf (lcSetFold ((x.Ω_g.drop 0).take x.Ω_g.length) 1 (List.replicate x.nG 0)) =
    Assn.list pBuf (markListMask x.nG x.Ω_g) by rw [hOmEq])
  -- Call 2: lcNodeMask -> isNodeA
  sep_apply (show Assn.list pALb (nodeMapLabEnc x.M_A) = Assn.list pALb (tab x.M_A.F x.M_A.labN) by
    rw [nodeMapLabEnc_eq_tab])
  sep_step from (x.M_A, x.M_A.F, x.nG)
  sep_apply (show Assn.list pALb (tab x.M_A.F x.M_A.labN) = Assn.list pALb (nodeMapLabEnc x.M_A) by
    rw [nodeMapLabEnc_eq_tab])
  -- Call 3: lcEdgeCellTab -> edgeCellA
  sep_step from (x.outerCells, x.mG)
  -- Call 4: lcNodeMask -> isNodeR
  sep_apply (show Assn.list pRLb (nodeMapLabEnc x.M_R) = Assn.list pRLb (tab x.M_R.F x.M_R.labN) by
    rw [nodeMapLabEnc_eq_tab])
  sep_step from (x.M_R, x.M_R.F, x.nG)
  sep_apply (show Assn.list pRLb (tab x.M_R.F x.M_R.labN) = Assn.list pRLb (nodeMapLabEnc x.M_R) by
    rw [nodeMapLabEnc_eq_tab])
  -- Call 5: lcEdgeCellTab -> edgeCellR
  sep_step from (x.rectCells, x.mG)
  -- Call 6: lcRunRailOffs -> railOffs
  sep_step from x.rails_S
  -- Return 0
  sep_step
  unfold lcRunSpherePrepOut
  sep_entail

end MinorDecomp
