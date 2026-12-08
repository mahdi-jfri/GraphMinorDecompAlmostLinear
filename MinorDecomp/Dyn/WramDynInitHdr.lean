module

public import MinorDecomp.Dyn.WramDynInitCalc

import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Initial `DynHdr` Builder for `dynInit`

Provides `mkInitDynHdr` and the three deterministic, parameter-free Word-RAM procedures that
populate the 36-word `DynHdr` record:
* `dynMax`: returns `max a b`.
* `dynWriteHdrScalars`: computes all 15 scalar parameters, writes slots `0..14` into `b[0..15)`,
  and returns `scrSize = dynInitScrSize M k n`.
* `dynWriteHdrPtrs1`: computes and writes the first 11 array pointers (slots `15..25`).
* `dynWriteHdrPtrs2`: computes and writes the remaining 10 pointers/metadata (slots `26..35`) and
  returns `v = h.pScr + h.scrSize`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 4: Initial `DynHdr` Builder (`dynWriteInitHdr`) -/

section InitHdrBuilder

/-- Exact initial `DynHdr` laid out at `b` with all 17 fixed arrays packed back-to-back starting
at `hpComp1`. -/
def mkInitDynHdr (M k numColors Q n pWitAcc hpComp1 : ℕ) : DynHdr :=
  let ell := dynEllAut k
  let B := dynBagCap k
  let cCl := leanSmallClosureC k
  let cap := dynCap M k n
  let m0 := max n 1
  let shrinkT := leanShrinkThreshLin M k n
  let heightL := leanHeightLimitLin M k n
  let heightC := leanHeightStepCLin M k n
  let Scl := dynScl k
  let Swit := dynSwit k Q
  let σ := treeAlphabetSize ell (2 ^ numColors) 1
  let witCtxLen := 8 + n + σ * 2 * Q * Q
  let scrSize := dynInitScrSize M k n
  let pPar := hpComp1
  let pLeft := pPar + cap
  let pRight := pLeft + cap
  let pBagLen := pRight + cap
  let pBag := pBagLen + cap
  let pEdges := pBag + cap * B
  let pDep := pEdges + cap * (B * B)
  let pHeight := pDep + cap
  let pSize := pHeight + cap
  let pCmp := pSize + cap
  let pTop := pCmp + cap
  let pClState := pTop + n
  let pWitState := pClState + cap * Scl
  let pClCtx := pWitState + cap * Swit
  let pWitCtx := pClCtx + 2
  let pFree := pWitCtx + witCtxLen
  let pScr := pFree + cap
  { n := n, k := k, numColors := numColors, ell_aut := ell, B := B, cCl := cCl,
    cap := cap, mLive := m0, root := 0, shrinkT := shrinkT, heightL := heightL,
    heightC := heightC, Scl := Scl, Swit := Swit, Q := Q,
    pPar := pPar, pLeft := pLeft, pRight := pRight, pBagLen := pBagLen,
    pBag := pBag, pEdges := pEdges, pDep := pDep, pHeight := pHeight,
    pSize := pSize, pCmp := pCmp, pTop := pTop, pClState := pClState,
    pWitState := pWitState, pClCtx := pClCtx, pWitCtx := pWitCtx,
    pWitAcc := pWitAcc, pFree := pFree, nFree := cap - m0,
    pScr := pScr, scrSize := scrSize, M := M }

lemma mkInitDynHdr_paramsMatch (M k numColors Q n pWitAcc hpComp1 : ℕ) :
    (mkInitDynHdr M k numColors Q n pWitAcc hpComp1).ParamsMatch M k numColors Q n := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma mkInitDynHdr_end {M k numColors : ℕ} {φ : MSO2Formula numColors} {n pWitAcc hpComp1 : ℕ} :
    let h := mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pWitAcc hpComp1
    h.pScr + h.scrSize = hpComp1 + dynInitArraysWords M k numColors φ n := by
  dsimp only [mkInitDynHdr, dynInitArraysWords]
  wr_omega

/-- Computes all 15 scalar parameters of `mkInitDynHdr`, writes slots `0..14` into `b[0..15)`,
and returns `scrSize = dynInitScrSize M k n`. -/
wram_def dynMax (a, b) {
  if a < b {
    return b
  }
  return a
}

def dynMaxSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (a, b) args => ⌜args = [a, b] ∧ a < 2 ^ ws ∧ b < 2 ^ ws ∧ 1 < 2 ^ ws⌝
  post := fun (a, b) args o => ⌜args = [a, b] ∧ o = max a b⌝

theorem dynMax_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dynMax) :
    Meets ws prog f ((dynMaxSpec ws).withCost fun _ _ => 20) := by
  sep_enter ⟨a, b⟩ with ha hb h1
  sep_words
  sep_step
  · sep_step
  · sep_step; sep_step

wram_def dynWriteHdrScalars (powP log2P findSeqP potCP shrinkScrP refFacP maxP : ℕ)
    (b, n, k, numColors, mFac, qQ) {
  vEllW := 18 * k + 17
  vEll := vEllW + 1
  vBCap := vEll + 1
  vB2 := vBCap * vBCap
  vCCl := 8 * (vB2 * vB2)
  vGVal := powP(53 * (vEllW + 4), vEllW + 1)
  vShrinkT := 36 * mFac * vGVal * (n + 1) + 4
  vPotC := potCP(mFac, k, vCCl)
  vLgN := log2P(vShrinkT)
  vHcRaw := 20 * vPotC * (vLgN + 1)
  vHeightC := maxP(2, vHcRaw)
  vASeq := findSeqP(vHeightC, vShrinkT)
  vH1 := powP(vHeightC, vASeq + 1)
  vHeightL := maxP(vH1, vHeightC + 1)
  vMCl := vCCl + vEll + 1
  vECl := 2 + vMCl + vMCl * vMCl
  vPwCl := powP(2, vMCl * vMCl)
  vScl := 1 + ((vCCl + 1) * vPwCl) * vECl
  vPCol := powP(vBCap, vBCap)
  vSwit := vPCol * (1 + qQ)
  vPB3 := powP(2, vBCap + 3)
  vB5 := vB2 * vB2 * vBCap
  vCap := (vPB3 * (4 * mFac * vB5 + 4) + 16) * vShrinkT
  vM0 := maxP(n, 1)
  vShScr := shrinkScrP(mFac, k, n, vCCl, vEll, vBCap, vCap)
  vRefFac := refFacP(mFac, k, vCCl, vEll, vBCap)
  vRefScr := vRefFac * (vCap + n + 1)
  vScrSize := n + vCap + vShScr + vRefScr
  mem[b] := n
  mem[b + 1] := k
  mem[b + 2] := numColors
  mem[b + 3] := vEll
  mem[b + 4] := vBCap
  mem[b + 5] := vCCl
  mem[b + 6] := vCap
  mem[b + 7] := vM0
  mem[b + 8] := 0
  mem[b + 9] := vShrinkT
  mem[b + 10] := vHeightL
  mem[b + 11] := vHeightC
  mem[b + 12] := vScl
  mem[b + 13] := vSwit
  mem[b + 14] := qQ
  return vScrSize
}

/-- Writes slots `15..25` (`pPar..pTop`) of `DynHdr` starting at `hpComp1` from the scalar slots
`0..14` already written at `b`. -/
wram_def dynWriteHdrPtrs1 (b, hpComp1) {
  bCap := mem[b + 4]
  capV := mem[b + 6]
  pPar := hpComp1
  pLeft := pPar + capV
  pRight := pLeft + capV
  pBagLen := pRight + capV
  pBag := pBagLen + capV
  pEdges := pBag + capV * bCap
  pDep := pEdges + capV * (bCap * bCap)
  pHeight := pDep + capV
  pSize := pHeight + capV
  pCmp := pSize + capV
  pTop := pCmp + capV
  mem[b + 15] := pPar
  mem[b + 16] := pLeft
  mem[b + 17] := pRight
  mem[b + 18] := pBagLen
  mem[b + 19] := pBag
  mem[b + 20] := pEdges
  mem[b + 21] := pDep
  mem[b + 22] := pHeight
  mem[b + 23] := pSize
  mem[b + 24] := pCmp
  mem[b + 25] := pTop
  return pTop
}

/-- Writes slots `26..35` (`pClState..M`) of `DynHdr` from `b[0..26)` and returns the end pointer
`v = pScr + scrSize`. -/
wram_def dynWriteHdrPtrs2 (powP : ℕ) (b, mFac, pWitAcc, scrSize) {
  nV := mem[b]
  numC := mem[b + 2]
  bCap := mem[b + 4]
  capV := mem[b + 6]
  m0V := mem[b + 7]
  sclV := mem[b + 12]
  switV := mem[b + 13]
  qQ := mem[b + 14]
  pTop := mem[b + 25]
  pow2C := powP(2, numC)
  pow3B := powP(3, bCap)
  sig := pow3B + 1 + bCap * pow2C + bCap * bCap
  witCtxLen := 8 + nV + ((sig * 2) * qQ) * qQ
  pClState := pTop + nV
  pWitState := pClState + capV * sclV
  pClCtx := pWitState + capV * switV
  pWitCtx := pClCtx + 2
  pFree := pWitCtx + witCtxLen
  pScr := pFree + capV
  mem[b + 26] := pClState
  mem[b + 27] := pWitState
  mem[b + 28] := pClCtx
  mem[b + 29] := pWitCtx
  mem[b + 30] := pWitAcc
  mem[b + 31] := pFree
  mem[b + 32] := capV - m0V
  mem[b + 33] := pScr
  mem[b + 34] := scrSize
  mem[b + 35] := mFac
  return pScr + scrSize
}

/-- Input bundle for `dynWriteHdrScalars`. -/
structure DynHdrScalarsIn where
  M : ℕ
  k : ℕ
  numColors : ℕ
  Q : ℕ
  n : ℕ

def dynWriteHdrScalarsSpec (ws : ℕ) : Spec DynHdrScalarsIn where
  pre := fun d args =>
    ⨆ b : ℕ,
      let B := dynBagCap d.k
      let cCl := leanSmallClosureC d.k
      ⌜args = [b, d.n, d.k, d.numColors, d.M, d.Q] ∧
        1 ≤ d.M ∧
        b + 36 < 2 ^ ws ∧
        dynInitScrSize d.M d.k d.n + dynCap d.M d.k d.n + dynScl d.k + dynSwit d.k d.Q +
          leanHeightLimitLin d.M d.k d.n + leanHeightStepCLin d.M d.k d.n +
          leanRefinePotConst d.M d.k cCl * 20 + B * B + 256 < 2 ^ ws⌝ *
      Assn.block b 15
  post := fun d args o =>
    ⨆ b : ℕ,
      let h := mkInitDynHdr d.M d.k d.numColors d.Q d.n 0 0
      ⌜args = [b, d.n, d.k, d.numColors, d.M, d.Q] ∧
        o = dynInitScrSize d.M d.k d.n⌝ *
      Assn.list b [h.n, h.k, h.numColors, h.ell_aut, h.B, h.cCl, h.cap, h.mLive, h.root,
        h.shrinkT, h.heightL, h.heightC, h.Scl, h.Swit, h.Q]

def dynWriteHdrScalarsCost (Kpow Klog Kseq Kpot Ksh : ℕ) (Kref : ℕ → ℕ) (d : DynHdrScalarsIn) : ℕ :=
  let ell := dynEllAut d.k
  let B := dynBagCap d.k
  let cCl := leanSmallClosureC d.k
  let Mcl := clMaxVerts cCl ell
  let N := leanShrinkThreshLin d.M d.k d.n
  let hC := leanHeightStepCLin d.M d.k d.n
  let aSeq := heightSeqLen hC N
  Kpow * ((leanDynWidth d.k + 1) + (aSeq + 1) + (Mcl * Mcl) + B + (B + 3) + 5) +
    Klog * (Nat.log 2 N + 1) +
    Kseq * (aSeq + 1) +
    Kpot * (leanDynWidth d.k + d.k + Nat.log 2 (d.M * (leanDynWidth d.k + 3 + 2 * cCl)) +
      Nat.log 2 (2 * (leanDynWidth d.k + 3 + 2 * cCl) + 2) + 10) +
    Ksh + Kref d.k + 400

private lemma hdr_se_hide_Q {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Qpost : Outcome → Regs → Assn, Qpost = Q → SE w p names l c Hs s Qpost) :
    SE w p names l c Hs s Q :=
  h Q rfl

private lemma hdr_se_block_head {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a n : ℕ} {rest : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ xs : List ℕ, xs.length = n → SE w p names l c (Assn.list a xs :: rest) s Q) :
    SE w p names l c (Assn.block a n :: rest) s Q := by
  rw [Assn.block]
  exact SE.norm_iSup (pre := []) fun xs =>
    SE.norm_mul (pre := []) (SE.norm_pure (pre := []) (h xs))

private lemma hdr_se_block_snd {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {H0 : Assn} {a n : ℕ} {rest : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ xs : List ℕ, xs.length = n → SE w p names l c (H0 :: Assn.list a xs :: rest) s Q) :
    SE w p names l c (H0 :: Assn.block a n :: rest) s Q := by
  rw [Assn.block]
  exact SE.norm_iSup (pre := [H0]) fun xs =>
    SE.norm_mul (pre := [H0]) (SE.norm_pure (pre := [H0]) (h xs))

private lemma list_set15 {xs : List ℕ} (h : xs.length = 15)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : ℕ) :
    ((((((((((((((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7 v7).set 8 v8).set 9 v9).set 10 v10).set 11 v11).set 12 v12).set 13 v13).set 14 v14 =
    [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14] := by
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | _; · rfl
  · simp at h

private lemma list_set11 {xs : List ℕ} (h : xs.length = 11)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ℕ) :
    ((((((((((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7 v7).set 8 v8).set 9 v9).set 10 v10 =
    [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] := by
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | _; · rfl
  · simp at h

private lemma list_set10 {xs : List ℕ} (h : xs.length = 10)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ℕ) :
    (((((((((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7 v7).set 8 v8).set 9 v9 =
    [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] := by
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | ⟨_, xs⟩; · simp at h
  rcases xs with _ | _; · rfl
  · simp at h

/-- Pure scalar bounds needed by `dynWriteHdrScalars_meets`, extracted so `sep_step` never unfolds
exponential definitions. -/
private lemma dynWriteHdrScalars_bounds {M k Q n ws : ℕ} (hM : 1 ≤ M)
    (hws : dynInitScrSize M k n + dynCap M k n + dynScl k + dynSwit k Q +
      leanHeightLimitLin M k n + leanHeightStepCLin M k n +
      leanRefinePotConst M k (leanSmallClosureC k) * 20 + dynBagCap k * dynBagCap k + 256 < 2 ^ ws) :
    let ellW := leanDynWidth k
    let ell := dynEllAut k
    let B := dynBagCap k
    let cCl := leanSmallClosureC k
    let gVal := gFun ellW (ellW + 1)
    let shrinkT := leanShrinkThreshLin M k n
    let potC := leanRefinePotConst M k cCl
    let lgN := Nat.log 2 shrinkT
    let hC := leanHeightStepCLin M k n
    let aSeq := heightSeqLen hC shrinkT
    let hL := leanHeightLimitLin M k n
    let Mcl := clMaxVerts cCl ell
    let Ecl := clEntryWords cCl ell
    let Scl := dynScl k
    let Swit := dynSwit k Q
    let cap := dynCap M k n
    let shScr := dynShrinkScrWords M k n
    let refFac := refRefineScrFactor M k
    let refScr := refRefineScrWords M k n
    let scrSize := dynInitScrSize M k n
    (ellW = 18 * k + 17 ∧ ell = ellW + 1 ∧ B = ell + 1 ∧ cCl = 8 * ((B * B) * (B * B)) ∧
     gVal = (53 * (ellW + 4)) ^ (ellW + 1) ∧ shrinkT = 36 * M * gVal * (n + 1) + 4 ∧
     hC = max 2 (20 * potC * (lgN + 1)) ∧ hL = max (hC ^ (aSeq + 1)) (hC + 1) ∧
     Mcl = cCl + ell + 1 ∧ Ecl = 2 + Mcl + Mcl * Mcl ∧
     Scl = 1 + ((cCl + 1) * 2 ^ (Mcl * Mcl)) * Ecl ∧
     Swit = B ^ B * (1 + Q) ∧
     cap = (2 ^ (B + 3) * (4 * M * (B * B * (B * B) * B) + 4) + 16) * shrinkT ∧
     refScr = refFac * (cap + n + 1) ∧ scrSize = n + cap + shScr + refScr) ∧
    (4 ≤ shrinkT ∧ shrinkT ≤ cap ∧ gVal ≤ shrinkT ∧ 53 * (ellW + 4) ≤ gVal ∧
     cCl ≤ Mcl ∧ Mcl * Mcl ≤ Ecl ∧ Ecl ≤ Scl ∧ 2 ^ (Mcl * Mcl) ≤ Scl ∧
     B ^ B ≤ Swit ∧ 2 ^ (B + 3) * (4 * M * (B * B * (B * B) * B) + 4) + 16 ≤ cap ∧
     2 ≤ hC ∧ 20 * potC * (lgN + 1) ≤ hC ∧ hC ^ (aSeq + 1) ≤ hL ∧ aSeq + 1 ≤ hC ^ (aSeq + 1) ∧
     shScr ≤ scrSize ∧ refScr ≤ scrSize ∧ refFac ≤ refScr ∧
     scrSize + cap + Scl + Swit + hL + hC + potC * 20 + B * B + 256 < 2 ^ ws) := by
  intro ellW ell B cCl gVal shrinkT potC lgN hC aSeq hL Mcl Ecl Scl Swit cap shScr refFac refScr scrSize
  have hcCl_eq : cCl = 8 * ((B * B) * (B * B)) := by
    unfold cCl leanSmallClosureC B dynBagCap dynEllAut
    change 8 * (ellW + 2) ^ 4 = 8 * (((ellW + 1 + 1) * (ellW + 1 + 1)) * ((ellW + 1 + 1) * (ellW + 1 + 1)))
    ring
  have hScl_eq : Scl = 1 + ((cCl + 1) * 2 ^ (Mcl * Mcl)) * Ecl := by
    change 1 + ((cCl + 1) * 2 ^ (Mcl ^ 2)) * Ecl = _; rw [Nat.pow_two]
  have hshT_ge4 : 4 ≤ shrinkT := leanShrinkThreshLin_pos M k n
  have hshT_le_cap : shrinkT ≤ cap := dynShrinkThreshLin_le_dynCap M k n
  have hg_le_shT : gVal ≤ shrinkT := by
    have h1 : gVal ≤ (36 * M) * gVal := Nat.le_mul_of_pos_left gVal (by wr_omega)
    have h2 : 36 * M * gVal ≤ 36 * M * gVal * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    have h3 : shrinkT = 36 * M * gVal * (n + 1) + 4 := rfl
    wr_omega
  have h53_le_g : 53 * (ellW + 4) ≤ gVal := by
    change 53 * (ellW + 4) ≤ (53 * (ellW + 4)) ^ (ellW + 1)
    calc 53 * (ellW + 4) = (53 * (ellW + 4)) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (53 * (ellW + 4)) ^ (ellW + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hcCl_le_Mcl : cCl ≤ Mcl := by unfold Mcl clMaxVerts; wr_omega
  have hMcl_le_Ecl : Mcl * Mcl ≤ Ecl := by change Mcl * Mcl ≤ 2 + Mcl + Mcl * Mcl; wr_omega
  have hEcl_le_Scl : Ecl ≤ Scl := by
    have h1 : 1 ≤ clMaxStates cCl ell := clMaxStates_pos cCl ell
    have h2 : Ecl ≤ clMaxStates cCl ell * Ecl := Nat.le_mul_of_pos_left _ h1
    change Ecl ≤ 1 + clMaxStates cCl ell * Ecl; wr_omega
  have hpowCl_le_Scl : 2 ^ (Mcl * Mcl) ≤ Scl := by
    have hE : 1 ≤ Ecl := clEntryWords_pos cCl ell
    have h1 : 2 ^ (Mcl * Mcl) ≤ (cCl + 1) * 2 ^ (Mcl * Mcl) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : (cCl + 1) * 2 ^ (Mcl * Mcl) ≤ ((cCl + 1) * 2 ^ (Mcl * Mcl)) * Ecl := Nat.le_mul_of_pos_right _ hE
    rw [hScl_eq]; wr_omega
  have hpowB_le_Swit : B ^ B ≤ Swit := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hcap_eq : cap = (2 ^ (B + 3) * (4 * M * (B * B * (B * B) * B) + 4) + 16) * shrinkT := by
    change dynCap M k n = _; unfold dynCap; dsimp only; ring
  have hpowB3_le_cap : 2 ^ (B + 3) * (4 * M * (B * B * (B * B) * B) + 4) + 16 ≤ cap := by
    rw [hcap_eq]
    exact Nat.le_mul_of_pos_right _ (by wr_omega)
  have hhC_ge2 : 2 ≤ hC := le_max_left 2 _
  have h20pot_le_hC : 20 * potC * (lgN + 1) ≤ hC := le_max_right 2 _
  have hh1_le_hL : hC ^ (aSeq + 1) ≤ hL := le_max_left _ _
  have haSeq_le : aSeq + 1 ≤ hC ^ (aSeq + 1) :=
    le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hhC_ge2 _)
  have hshScr_le : shScr ≤ scrSize := dynShrinkScrWords_le_dynInitScrSize M k n
  have hrefScr_le : refScr ≤ scrSize := by unfold scrSize dynInitScrSize; wr_omega
  have hrefFac_le : refFac ≤ refScr := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine ⟨⟨rfl, rfl, rfl, hcCl_eq, rfl, rfl, rfl, rfl, rfl, rfl, hScl_eq, rfl, hcap_eq, rfl, rfl⟩,
    ⟨hshT_ge4, hshT_le_cap, hg_le_shT, h53_le_g, hcCl_le_Mcl, hMcl_le_Ecl, hEcl_le_Scl,
     hpowCl_le_Scl, hpowB_le_Swit, hpowB3_le_cap, hhC_ge2, h20pot_le_hC, hh1_le_hL, haSeq_le,
     hshScr_le, hrefScr_le, hrefFac_le, hws⟩⟩

private structure HdrScalarsKeep (M k Q n ellW ell B cCl shrinkT potC lgN hC aSeq hL Mcl
    Scl Swit cap shScr refFac scrSize : ℕ) : Prop where
  hellW : ellW = leanDynWidth k
  hell : ell = dynEllAut k
  hB : B = dynBagCap k
  hcCl : cCl = leanSmallClosureC k
  hshT : shrinkT = leanShrinkThreshLin M k n
  hpotC : potC = leanRefinePotConst M k cCl
  hlgN : lgN = Nat.log 2 shrinkT
  hhC : hC = leanHeightStepCLin M k n
  haSeq : aSeq = heightSeqLen hC shrinkT
  hhL : hL = leanHeightLimitLin M k n
  hMcl : Mcl = clMaxVerts cCl ell
  hScl : Scl = dynScl k
  hSwit : Swit = dynSwit k Q
  hcap : cap = dynCap M k n
  hshScr : shScr = dynShrinkScrWords M k n
  hrefFac : refFac = refRefineScrFactor M k
  hscrSize : scrSize = dynInitScrSize M k n

set_option maxHeartbeats 1200000 in
theorem dynWriteHdrScalars_meets {ws : ℕ} {prog : Program}
    {f powP log2P findSeqP potCP shrinkScrP refFacP maxP : ℕ}
    {Kpow Klog Kseq Kpot Ksh : ℕ} {Kref : ℕ → ℕ}
    (hp : prog.procs[f]? = some (dynWriteHdrScalars powP log2P findSeqP potCP shrinkScrP refFacP maxP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, e) _ => Kpow * (e + 1)))
    (hlog : Meets ws prog log2P ((dynLog2Spec ws).withCost fun x _ => Klog * (Nat.log 2 x + 1)))
    (hseq : Meets ws prog findSeqP ((dynFindSeqLenSpec ws).withCost fun (c, N) _ => Kseq * (heightSeqLen c N + 1)))
    (hpot : Meets ws prog potCP ((dynComputePotConstSpec ws).withCost fun (M, k, cCl) _ =>
      Kpot * (leanDynWidth k + k + Nat.log 2 (M * (leanDynWidth k + 3 + 2 * cCl)) +
        Nat.log 2 (2 * (leanDynWidth k + 3 + 2 * cCl) + 2) + 10)))
    (hsh : Meets ws prog shrinkScrP ((dynComputeShrinkScrSpec ws).withCost fun _ _ => Ksh))
    (href : Meets ws prog refFacP ((dynComputeRefScrFacSpec ws).withCost fun (_, k) _ => Kref k))
    (hmax : Meets ws prog maxP ((dynMaxSpec ws).withCost fun _ _ => 20)) :
    Meets ws prog f ((dynWriteHdrScalarsSpec ws).withCost fun d _ =>
      dynWriteHdrScalarsCost Kpow Klog Kseq Kpot Ksh Kref d) := by
  sep_enter d with hM hb_ws hws
  sep_words
  rcases d with ⟨M, k, numColors, Q, n⟩
  dsimp only at hM hb_ws hws hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5 hwords_6 ⊢
  obtain ⟨⟨hellW, hell, hB, hcCl_eq, hgVal_eq, hshT_eq, hhC_eq, hhL_eq, hMcl_eq, hEcl_eq,
      hScl_eq, hSwit_eq, hcap_eq, hrefScr_eq, hscr_eq⟩,
    ⟨hshT_ge4, hshT_le_cap, hg_le_shT, h53_le_g, hcCl_le_Mcl, hMcl_le_Ecl, hEcl_le_Scl,
      hpowCl_le_Scl, hpowB_le_Swit, hpowB3_le_cap, hhC_ge2, h20pot_le_hC, hh1_le_hL, haSeq_le,
      hshScr_le, hrefScr_le, hrefFac_le, hws'⟩⟩ := dynWriteHdrScalars_bounds hM hws
  clear hws
  wr_set ellW := leanDynWidth k with h_ellW
  wr_set ell := dynEllAut k with h_ell
  wr_set B := dynBagCap k with h_B
  wr_set cCl := leanSmallClosureC k with h_cCl
  wr_set gVal := gFun ellW (ellW + 1) with h_gVal
  wr_set shrinkT := leanShrinkThreshLin M k n with h_shT
  wr_set potC := leanRefinePotConst M k cCl with h_potC
  wr_set lgN := Nat.log 2 shrinkT with h_lgN
  wr_set hC := leanHeightStepCLin M k n with h_hC
  wr_set aSeq := heightSeqLen hC shrinkT with h_aSeq
  wr_set hL := leanHeightLimitLin M k n with h_hL
  wr_set Mcl := clMaxVerts cCl ell with h_Mcl
  wr_set Ecl := clEntryWords cCl ell with h_Ecl
  wr_set Scl := dynScl k with h_Scl
  wr_set Swit := dynSwit k Q with h_Swit
  wr_set cap := dynCap M k n with h_cap
  wr_set shScr := dynShrinkScrWords M k n with h_shScr
  wr_set refFac := refRefineScrFactor M k with h_refFac
  wr_set refScr := refRefineScrWords M k n with h_refScr
  wr_set scrSize := dynInitScrSize M k n with h_scrSize
  have hB_le_B2 : B ≤ B * B := Nat.le_mul_self B
  have hlgN_le : lgN ≤ shrinkT := Nat.log_le_self 2 shrinkT
  have haSeq_le_cap : aSeq + 1 ≤ cap := by
    by_cases ha1 : aSeq ≤ 1
    · wr_omega
    · obtain ⟨_, _, hmin⟩ := heightSeqLen_spec (c := hC) (N := shrinkT) hhC_ge2
      have hlt : hC ^ triNum (aSeq - 1) < shrinkT :=
        hmin (aSeq - 1) (by wr_omega) (show aSeq - 1 < heightSeqLen hC shrinkT by change aSeq - 1 < aSeq; wr_omega)
      have htri : aSeq - 1 ≤ triNum (aSeq - 1) := by
        rcases Nat.eq_zero_or_pos (aSeq - 1) with h0 | hp
        · rw [h0]; simp [triNum]
        · have h2 := two_mul_triNum (aSeq - 1)
          have h1 : (aSeq - 1) * 2 ≤ (aSeq - 1) * (aSeq - 1 + 1) :=
            Nat.mul_le_mul_left (aSeq - 1) (by wr_omega)
          wr_omega
      have h1 : aSeq - 1 < 2 ^ (aSeq - 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (aSeq - 1) ≤ hC ^ triNum (aSeq - 1) :=
        le_trans (Nat.pow_le_pow_left hhC_ge2 _) (Nat.pow_le_pow_right (by wr_omega) htri)
      have hcap16 : 16 * shrinkT ≤ cap := by
        rw [hcap_eq]
        exact Nat.mul_le_mul_right shrinkT (by wr_omega)
      wr_omega
  have h36Mg_le : 36 * M * gVal ≤ shrinkT := by
    rw [hshT_eq]; have := Nat.le_mul_of_pos_right (36 * M * gVal) (show 0 < n + 1 by wr_omega); wr_omega
  have h36M_le : 36 * M ≤ 36 * M * gVal := Nat.le_mul_of_pos_right _ (gFun_pos _ _)
  have hcCl1_pw_le : (cCl + 1) * 2 ^ (Mcl * Mcl) ≤ Scl := by
    rw [hScl_eq]
    have hEpos : 0 < Ecl := by rw [hEcl_eq]; wr_omega
    have := Nat.le_mul_of_pos_right ((cCl + 1) * 2 ^ (Mcl * Mcl)) hEpos; wr_omega
  have h4MB_le : 4 * M * (B * B * (B * B) * B) + 4 ≤
      2 ^ (B + 3) * (4 * M * (B * B * (B * B) * B) + 4) :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hB5_pos : 1 ≤ B * B * (B * B) * B := by
    have hBp : 1 ≤ B := by unfold B dynBagCap; wr_omega
    have hB2 : 1 ≤ B * B := Nat.mul_pos hBp hBp
    exact Nat.mul_pos (Nat.mul_pos hB2 hB2) hBp
  have h4M_le : 4 * M ≤ 4 * M * (B * B * (B * B) * B) := Nat.le_mul_of_pos_right _ hB5_pos
  have hB5_le : B * B * (B * B) * B ≤ 4 * M * (B * B * (B * B) * B) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have hB4_le : B * B * (B * B) ≤ B * B * (B * B) * B := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hpowCl_ws : 2 ^ (Mcl * Mcl) + Mcl * Mcl + 16 < 2 ^ ws := by
    have hlt : Mcl * Mcl < 2 ^ (Mcl * Mcl) := Nat.lt_two_pow_self
    have h1 : 1 ≤ cCl := by
      rw [hcCl_eq]; have hBp : 1 ≤ B := by unfold B dynBagCap; wr_omega
      have hB2 : 1 ≤ B * B := Nat.mul_pos hBp hBp
      have hB4 : 1 ≤ (B * B) * (B * B) := Nat.mul_pos hB2 hB2
      wr_omega
    have h2 : 2 * 2 ^ (Mcl * Mcl) ≤ (cCl + 1) * 2 ^ (Mcl * Mcl) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  have hpowB3_le : 2 ^ (B + 3) ≤ cap := by
    have h1 : 2 ^ (B + 3) ≤ 2 ^ (B + 3) * (4 * M * (B * B * (B * B) * B) + 4) :=
      Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  have h1Q_le_Swit : 1 + Q ≤ Swit := by
    rw [hSwit_eq]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by unfold B dynBagCap; wr_omega))
  have hkeep : HdrScalarsKeep M k Q n ellW ell B cCl shrinkT potC lgN hC aSeq hL Mcl
      Scl Swit cap shScr refFac scrSize :=
    ⟨h_ellW, h_ell, h_B, h_cCl, h_shT, h_potC, h_lgN, h_hC, h_aSeq, h_hL, h_Mcl,
     h_Scl, h_Swit, h_cap, h_shScr, h_refFac, h_scrSize⟩
  clear_value ellW ell B cCl gVal shrinkT potC lgN hC aSeq hL Mcl Ecl Scl Swit cap shScr refFac refScr scrSize
  clear h_ellW h_ell h_B h_cCl h_gVal h_shT h_potC h_lgN h_hC h_aSeq h_hL
    h_Mcl h_Ecl h_Scl h_Swit h_cap h_shScr h_refFac h_refScr h_scrSize
  refine hdr_se_hide_Q fun Qpost hQpost => ?_
  sep_step; rw [← hellW] at hvEllW; subst vEllW
  sep_step; rw [← hell]
  sep_step; rw [← hB]
  sep_step
  sep_step; rw [← hcCl_eq] at hvCCl; subst vCCl
  sep_step from (53 * (ellW + 4), ellW + 1)
  rw [← hgVal_eq] at hvGVal; subst vGVal
  sep_step
  rw [← hshT_eq] at hvShrinkT; subst vShrinkT
  have hpot_ws : leanRefinePotConst M k cCl + 64 < 2 ^ ws := by
    rw [← hkeep.hpotC]; wr_omega
  sep_step from (M, k, cCl)
  rw [← hkeep.hpotC]
  sep_step from shrinkT
  rw [← hkeep.hlgN]
  sep_step
  sep_step from (2, 20 * potC * (lgN + 1))
  rw [← hhC_eq] at hvHeightC; subst vHeightC
  sep_step from (hC, shrinkT)
  rw [← hkeep.haSeq]
  sep_step from (hC, aSeq + 1)
  subst vH1
  sep_step from (hC ^ (aSeq + 1), hC + 1)
  rw [← hhL_eq] at hvHeightL; subst vHeightL
  sep_step; rw [← hMcl_eq] at hvMCl; subst vMCl
  sep_step; rw [← hEcl_eq] at hvECl; subst vECl
  sep_step from (2, Mcl * Mcl)
  subst vPwCl
  sep_step
  rw [← hScl_eq] at hvScl; subst vScl
  sep_step from (B, B)
  sep_step
  rw [← hSwit_eq] at hvSwit; subst vSwit
  sep_step from (2, B + 3)
  subst vPB3
  sep_step
  subst vB5
  sep_step
  rw [← hcap_eq] at hvCap; subst vCap
  sep_step from (n, 1)
  have hc_sh := hkeep.hcCl
  have he_sh := hkeep.hell
  have hB_sh := hkeep.hB
  have hcap_sh := hkeep.hcap
  have hsh_ws : dynShrinkScrWords M k n + 64 < 2 ^ ws := by rw [← hkeep.hshScr]; wr_omega
  have href_ws : refRefineScrFactor M k + 64 < 2 ^ ws := by rw [← hkeep.hrefFac]; wr_omega
  sep_step from (M, k, n)
  rw [← hkeep.hshScr]
  sep_step from (M, k)
  rw [← hkeep.hrefFac]
  clear hc_sh he_sh hB_sh hcap_sh hsh_ws href_ws
  sep_step
  rw [← hrefScr_eq] at hvRefScr; subst vRefScr
  sep_step
  rw [← hscr_eq] at hvScrSize; subst vScrSize
  refine hdr_se_block_head fun xs hxs => ?_
  clear hellW hell hB hcCl_eq hgVal_eq hshT_eq hhC_eq hhL_eq hMcl_eq hEcl_eq hScl_eq hSwit_eq
    hcap_eq hrefScr_eq hscr_eq hshT_ge4 hshT_le_cap hg_le_shT h53_le_g hcCl_le_Mcl hMcl_le_Ecl
    hEcl_le_Scl hpowCl_le_Scl hpowB_le_Swit hpowB3_le_cap hhC_ge2 h20pot_le_hC hh1_le_hL haSeq_le
    hshScr_le hrefScr_le hrefFac_le hB_le_B2 hlgN_le haSeq_le_cap h36Mg_le h36M_le hcCl1_pw_le
    h4MB_le hB5_pos h4M_le hB5_le hB4_le hpowCl_ws hpowB3_le h1Q_le_Swit hpot_ws hws'
    hpow hlog hseq hpot hsh href hmax hM
    hwords hwords_1 hwords_3 hwords_4 hwords_5 hwords_6
  iterate 15 sep_step
  rw [list_set15 hxs]
  subst hQpost
  have hret_eq : scrSize = dynInitScrSize M k n := hkeep.hscrSize
  sep_step
  · rw [hkeep.hell, hkeep.hB, hkeep.hcCl, hkeep.hcap, hkeep.hshT, hkeep.hhL, hkeep.hhC,
      hkeep.hScl, hkeep.hSwit]; rfl
  · rw [hkeep.hellW, hkeep.hlgN, hkeep.haSeq, hkeep.hMcl, hkeep.hB, hkeep.hcCl, hkeep.hell,
      hkeep.hshT, hkeep.hhC]
    unfold dynWriteHdrScalarsCost; dsimp only
    have hpow_sum : ∀ K a1 a2 a3 a4 a5 : ℕ,
        K * (a1 + 1) + K * (a2 + 1) + K * (a3 + 1) + K * (a4 + 1) + K * (a5 + 1) =
        K * (a1 + a2 + a3 + a4 + a5 + 5) := fun K a1 a2 a3 a4 a5 => by ring
    have := hpow_sum Kpow (leanDynWidth k + 1) (heightSeqLen (leanHeightStepCLin M k n) (leanShrinkThreshLin M k n) + 1)
      (clMaxVerts (leanSmallClosureC k) (dynEllAut k) * clMaxVerts (leanSmallClosureC k) (dynEllAut k))
      (dynBagCap k) (dynBagCap k + 3)
    wr_omega

/-- Input bundle for `dynWriteHdrPtrs`. -/
structure DynHdrPtrsIn where
  M : ℕ
  k : ℕ
  numColors : ℕ
  Q : ℕ
  n : ℕ
  pWitAcc : ℕ
  hpComp1 : ℕ

def dynWriteHdrPtrs1Spec (ws : ℕ) : Spec DynHdrPtrsIn where
  pre := fun d args =>
    ⨆ b : ℕ,
      let h := mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1
      ⌜args = [b, d.hpComp1] ∧
        1 ≤ d.M ∧
        b + 36 < 2 ^ ws ∧
        h.pTop + 64 < 2 ^ ws⌝ *
      Assn.list b [h.n, h.k, h.numColors, h.ell_aut, h.B, h.cCl, h.cap, h.mLive, h.root,
        h.shrinkT, h.heightL, h.heightC, h.Scl, h.Swit, h.Q] *
      Assn.block (b + 15) 11
  post := fun d args o =>
    ⨆ b : ℕ,
      let h := mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1
      ⌜args = [b, d.hpComp1] ∧ o = h.pTop⌝ *
      Assn.list b [h.n, h.k, h.numColors, h.ell_aut, h.B, h.cCl, h.cap, h.mLive, h.root,
        h.shrinkT, h.heightL, h.heightC, h.Scl, h.Swit, h.Q,
        h.pPar, h.pLeft, h.pRight, h.pBagLen, h.pBag, h.pEdges,
        h.pDep, h.pHeight, h.pSize, h.pCmp, h.pTop]

set_option maxHeartbeats 800000 in
theorem dynWriteHdrPtrs1_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dynWriteHdrPtrs1) :
    Meets ws prog f ((dynWriteHdrPtrs1Spec ws).withCost fun _ _ => 140) := by
  sep_enter d with hM hb_ws hws
  sep_words
  rcases d with ⟨M, k, numColors, Q, n, pWitAcc, hpComp1⟩
  dsimp only at hM hb_ws hws hwords hwords_1 hwords_2 hwords_3 hwords_4 ⊢
  wr_set h := mkInitDynHdr M k numColors Q n pWitAcc hpComp1
  wr_set B := h.B
  wr_set cap := h.cap
  have hp_eqs :
      h.pPar = hpComp1 ∧ h.pLeft = h.pPar + cap ∧ h.pRight = h.pLeft + cap ∧
      h.pBagLen = h.pRight + cap ∧ h.pBag = h.pBagLen + cap ∧ h.pEdges = h.pBag + cap * B ∧
      h.pDep = h.pEdges + cap * (B * B) ∧ h.pHeight = h.pDep + cap ∧ h.pSize = h.pHeight + cap ∧
      h.pCmp = h.pSize + cap ∧ h.pTop = h.pCmp + cap :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpTop_eq : h.pTop =
      hpComp1 + cap + cap + cap + cap + cap * B + cap * (B * B) + cap + cap + cap + cap := rfl
  have hws_p : hpComp1 + cap + cap + cap + cap + cap * B + cap * (B * B) + cap + cap + cap + cap + 64 < 2 ^ ws := by
    rw [← hpTop_eq]; exact hws
  have hcap_pos : 4 ≤ cap := dynCap_pos M k n
  have hB2_le : B * B ≤ cap * (B * B) := Nat.le_mul_of_pos_left _ (by wr_omega)
  clear hws hwords hwords_1
  clear_value h B cap
  refine hdr_se_hide_Q fun Qpost hQpost => ?_
  sep_step -- bCap
  sep_step -- capV
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbCap hcapV
  subst bCap capV
  sep_step; rw [← hp_eqs.1]
  sep_step; rw [← hp_eqs.2.1] at hpLeft; subst pLeft
  sep_step; rw [← hp_eqs.2.2.1] at hpRight; subst pRight
  sep_step; rw [← hp_eqs.2.2.2.1] at hpBagLen; subst pBagLen
  sep_step; rw [← hp_eqs.2.2.2.2.1] at hpBag; subst pBag
  sep_step; rw [← hp_eqs.2.2.2.2.2.1] at hpEdges; subst pEdges
  sep_step; rw [← hp_eqs.2.2.2.2.2.2.1] at hpDep; subst pDep
  sep_step; rw [← hp_eqs.2.2.2.2.2.2.2.1] at hpHeight; subst pHeight
  sep_step; rw [← hp_eqs.2.2.2.2.2.2.2.2.1] at hpSize; subst pSize
  sep_step; rw [← hp_eqs.2.2.2.2.2.2.2.2.2.1] at hpCmp; subst pCmp
  sep_step; rw [← hp_eqs.2.2.2.2.2.2.2.2.2.2] at hpTop; subst pTop
  clear hp_eqs hws_p hpTop_eq hcap_pos hB2_le
  refine hdr_se_block_snd fun xs hxs => ?_
  iterate 11 sep_step
  rw [list_set11 hxs]
  subst hQpost
  sep_apply (show Assn.list b [h.n, h.k, h.numColors, h.ell_aut, B, h.cCl, cap, h.mLive, h.root,
        h.shrinkT, h.heightL, h.heightC, h.Scl, h.Swit, h.Q] *
      Assn.list (b + 15) [h.pPar, h.pLeft, h.pRight, h.pBagLen, h.pBag, h.pEdges,
        h.pDep, h.pHeight, h.pSize, h.pCmp, h.pTop] =
      Assn.list b [h.n, h.k, h.numColors, h.ell_aut, B, h.cCl, cap, h.mLive, h.root,
        h.shrinkT, h.heightL, h.heightC, h.Scl, h.Swit, h.Q,
        h.pPar, h.pLeft, h.pRight, h.pBagLen, h.pBag, h.pEdges,
        h.pDep, h.pHeight, h.pSize, h.pCmp, h.pTop] by
    exact (Assn.list_append (a := b)
      (l₁ := [h.n, h.k, h.numColors, h.ell_aut, B, h.cCl, cap, h.mLive, h.root,
        h.shrinkT, h.heightL, h.heightC, h.Scl, h.Swit, h.Q])
      (l₂ := [h.pPar, h.pLeft, h.pRight, h.pBagLen, h.pBag, h.pEdges,
        h.pDep, h.pHeight, h.pSize, h.pCmp, h.pTop])).symm)
  sep_step

def dynWriteHdrPtrs2Spec (ws : ℕ) : Spec DynHdrPtrsIn where
  pre := fun d args =>
    ⨆ b : ℕ,
      let h := mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1
      let σ := treeAlphabetSize (dynEllAut d.k) (2 ^ d.numColors) 1
      ⌜args = [b, d.M, d.pWitAcc, dynInitScrSize d.M d.k d.n] ∧
        1 ≤ d.M ∧ 1 ≤ d.Q ∧
        b + 36 < 2 ^ ws ∧
        d.pWitAcc < 2 ^ ws ∧
        h.pScr + h.scrSize + 2 ^ d.numColors + 3 ^ (dynBagCap d.k) + σ * 2 * d.Q * d.Q + 64 < 2 ^ ws⌝ *
      Assn.list b [h.n, h.k, h.numColors, h.ell_aut, h.B, h.cCl, h.cap, h.mLive, h.root,
        h.shrinkT, h.heightL, h.heightC, h.Scl, h.Swit, h.Q,
        h.pPar, h.pLeft, h.pRight, h.pBagLen, h.pBag, h.pEdges,
        h.pDep, h.pHeight, h.pSize, h.pCmp, h.pTop] *
      Assn.block (b + 26) 10
  post := fun d args o =>
    ⨆ b : ℕ,
      let h := mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1
      ⌜args = [b, d.M, d.pWitAcc, dynInitScrSize d.M d.k d.n] ∧
        o = h.pScr + h.scrSize⌝ *
      Assn.list b h.toList

set_option maxHeartbeats 800000 in
theorem dynWriteHdrPtrs2_meets {ws : ℕ} {prog : Program} {f powP : ℕ} {Kpow : ℕ}
    (hp : prog.procs[f]? = some (dynWriteHdrPtrs2 powP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, e) _ => Kpow * (e + 1))) :
    Meets ws prog f ((dynWriteHdrPtrs2Spec ws).withCost fun d _ =>
      Kpow * (d.numColors + dynBagCap d.k + 2) + 220) := by
  sep_enter d with hM hQ hb_ws hpAcc_ws hws
  sep_words
  rcases d with ⟨M, k, numColors, Q, n, pWitAcc, hpComp1⟩
  dsimp only at hM hQ hb_ws hpAcc_ws hws hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5 hwords_6 ⊢
  wr_set h := mkInitDynHdr M k numColors Q n pWitAcc hpComp1
  wr_set ell := dynEllAut k
  wr_set B := dynBagCap k
  wr_set σ := treeAlphabetSize ell (2 ^ numColors) 1
  wr_set cap := h.cap
  wr_set m0 := h.mLive
  wr_set Scl := h.Scl
  wr_set Swit := h.Swit
  wr_set scrSize := h.scrSize
  have hsig_eq : 3 ^ B + 1 + B * 2 ^ numColors + B * B = σ := by
    unfold σ treeAlphabetSize B dynBagCap ell; simp
  have hsig_le : σ ≤ σ * 2 * Q * Q := by
    have h1 : 1 ≤ 2 * Q * Q := by wr_nlinarith
    calc σ = σ * 1 := (Nat.mul_one σ).symm
      _ ≤ σ * (2 * Q * Q) := Nat.mul_le_mul_left σ h1
      _ = σ * 2 * Q * Q := by ring
  have hm0_le : m0 ≤ cap := by
    have h1 := emptyHeapAT_m_lt_shrinkT hM k n
    have h2 := dynShrinkThreshLin_le_dynCap M k n
    change max n 1 ≤ dynCap M k n; wr_omega
  have hpEnd_eq : h.pScr + h.scrSize =
      h.pTop + n + cap * Scl + cap * Swit + 2 + (8 + n + ((σ * 2) * Q) * Q) + cap + scrSize := by
    dsimp only [h, mkInitDynHdr, cap, Scl, Swit, scrSize, B, σ, ell]
  have hws_lin : h.pTop + n + cap * Scl + cap * Swit + 2 + (8 + n + ((σ * 2) * Q) * Q) + cap + scrSize +
      2 ^ numColors + 3 ^ B + σ * 2 * Q * Q + 64 < 2 ^ ws := by
    rw [← hpEnd_eq]; exact hws
  have h26_eq : [h.n, h.k, h.numColors, h.ell_aut, h.B, h.cCl, h.cap, h.mLive, h.root,
      h.shrinkT, h.heightL, h.heightC, h.Scl, h.Swit, h.Q,
      h.pPar, h.pLeft, h.pRight, h.pBagLen, h.pBag, h.pEdges,
      h.pDep, h.pHeight, h.pSize, h.pCmp, h.pTop] =
      [n, k, numColors, ell, B, h.cCl, cap, m0, 0, h.shrinkT, h.heightL, h.heightC, Scl, Swit, Q,
       h.pPar, h.pLeft, h.pRight, h.pBagLen, h.pBag, h.pEdges,
       h.pDep, h.pHeight, h.pSize, h.pCmp, h.pTop] := rfl
  have htoList_eq : h.toList =
      [n, k, numColors, ell, B, h.cCl, cap, m0, 0, h.shrinkT, h.heightL, h.heightC, Scl, Swit, Q,
       h.pPar, h.pLeft, h.pRight, h.pBagLen, h.pBag, h.pEdges,
       h.pDep, h.pHeight, h.pSize, h.pCmp, h.pTop] ++
      [h.pClState, h.pWitState, h.pClCtx, h.pWitCtx, pWitAcc, h.pFree, cap - m0, h.pScr,
       scrSize, M] := rfl
  have hp_eqs :
      h.pClState = h.pTop + n ∧
      h.pWitState = h.pClState + cap * Scl ∧
      h.pClCtx = h.pWitState + cap * Swit ∧
      h.pWitCtx = h.pClCtx + 2 ∧
      h.pFree = h.pWitCtx + (8 + n + ((σ * 2) * Q) * Q) ∧
      h.pScr = h.pFree + cap := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
    dsimp only [h, mkInitDynHdr, B, ell, σ]
  have hscr_h : h.scrSize = scrSize := rfl
  have hscr_def : dynInitScrSize M k n = scrSize := rfl
  have hB_def : dynBagCap k = B := rfl
  rw [h26_eq, hscr_def]
  wr_set p2C := 2 ^ numColors
  wr_set p3B := 3 ^ B
  have hp2C_eq : 2 ^ numColors = p2C := rfl
  have hp3B_eq : 3 ^ B = p3B := rfl
  have hsig_p : p3B + 1 + B * p2C + B * B = σ := hsig_eq
  have hws_p : h.pTop + n + cap * Scl + cap * Swit + 2 + (8 + n + ((σ * 2) * Q) * Q) + cap + scrSize +
      p2C + p3B + σ * 2 * Q * Q + 64 < 2 ^ ws := hws_lin
  have hnumC_lt_p2C : numColors < p2C := Nat.lt_two_pow_self
  have hB_lt_p3B : B < p3B :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) B)
  have hp2C_le_sig : p2C ≤ σ := by
    have hBpos : 1 ≤ B := by unfold B dynBagCap; wr_omega
    have h1 : p2C ≤ B * p2C := Nat.le_mul_of_pos_left _ hBpos
    wr_omega
  have hp2C_ws : p2C + numColors + 16 < 2 ^ ws := by
    have h1 : p2C ≤ σ * 2 * Q * Q := le_trans hp2C_le_sig hsig_le
    wr_omega
  have hp3B_ws : p3B + B + 16 < 2 ^ ws := by
    have h1 : p3B ≤ σ := by wr_omega
    have h2 : p3B ≤ σ * 2 * Q * Q := le_trans h1 hsig_le
    wr_omega
  have hsig2_le : σ * 2 ≤ σ * 2 * Q * Q := by
    have : 1 ≤ Q * Q := Nat.mul_pos hQ hQ
    calc σ * 2 = σ * 2 * 1 := (Nat.mul_one _).symm
      _ ≤ σ * 2 * (Q * Q) := Nat.mul_le_mul_left _ this
      _ = σ * 2 * Q * Q := by ring
  have hsig2Q_le : σ * 2 * Q ≤ σ * 2 * Q * Q := Nat.le_mul_of_pos_right _ hQ
  have hkeep := RefKeep.intro (And.intro hB_def (And.intro hp2C_eq hp3B_eq))
  clear hws hws_lin hsig_eq hB_def hp2C_eq hp3B_eq hscr_def hwords hwords_1 hwords_6
  clear_value h ell B σ cap m0 Scl Swit scrSize p2C p3B
  refine hdr_se_hide_Q fun Qpost hQpost => ?_
  sep_step -- nV
  sep_step -- numC
  sep_step -- bCap
  sep_step -- capV
  sep_step -- m0V
  sep_step -- sclV
  sep_step -- switV
  sep_step -- qQ
  sep_step -- pTop
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hnV hnumC hbCap hcapV hm0V hsclV hswitV hqQ hpTop
  subst nV numC bCap capV m0V sclV switV qQ pTop
  have hp2C_ws' : 2 ^ numColors + numColors + 16 < 2 ^ ws := by
    rw [hkeep.get.2.1]; exact hp2C_ws
  have hp3B_ws' : 3 ^ B + B + 16 < 2 ^ ws := by
    rw [hkeep.get.2.2]; exact hp3B_ws
  sep_step from (2, numColors) -- pow2C
  rw [hkeep.get.2.1]
  sep_step from (3, B) -- pow3B
  rw [hkeep.get.2.2]
  sep_step -- sig
  rw [hsig_p] at hsig; subst sig
  sep_step -- witCtxLen
  subst witCtxLen
  sep_step; rw [← hp_eqs.1] at hpClState; subst pClState
  sep_step; rw [← hp_eqs.2.1] at hpWitState; subst pWitState
  sep_step; rw [← hp_eqs.2.2.1] at hpClCtx; subst pClCtx
  sep_step; rw [← hp_eqs.2.2.2.1] at hpWitCtx; subst pWitCtx
  sep_step; rw [← hp_eqs.2.2.2.2.1] at hpFree; subst pFree
  sep_step; rw [← hp_eqs.2.2.2.2.2] at hpScr; subst pScr
  have hret_ws : h.pScr + scrSize < 2 ^ ws := by rw [← hscr_h, hpEnd_eq]; wr_omega
  clear hp_eqs hws_p hpEnd_eq hsig_p hsig_le hsig2_le hsig2Q_le hp2C_le_sig hp2C_ws hp3B_ws
    hnumC_lt_p2C hB_lt_p3B h26_eq
  refine hdr_se_block_snd fun xs hxs => ?_
  clear hM hQ hpAcc_ws hm0_le hscr_h hp2C_ws' hp3B_ws' hpow hwords_2 hwords_3 hwords_4 hwords_5
  iterate 10 sep_step
  rw [list_set10 hxs]
  subst hQpost
  sep_apply (show Assn.list b [n, k, numColors, ell, B, h.cCl, cap, m0, 0, h.shrinkT, h.heightL, h.heightC, Scl, Swit, Q,
        h.pPar, h.pLeft, h.pRight, h.pBagLen, h.pBag, h.pEdges,
        h.pDep, h.pHeight, h.pSize, h.pCmp, h.pTop] *
      Assn.list (b + 26) [h.pClState, h.pWitState, h.pClCtx, h.pWitCtx, pWitAcc, h.pFree, cap - m0, h.pScr,
        scrSize, M] = Assn.list b h.toList by
    rw [htoList_eq, Assn.list_append]; rfl)
  sep_step

end InitHdrBuilder

end MinorDecomp.Dyn
