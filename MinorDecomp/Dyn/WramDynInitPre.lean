module

public import MinorDecomp.Dyn.WramDynInitReb
public import MinorDecomp.Dyn.WramFormulaCompile
public import MinorDecomp.Dyn.DynMSO2Rep
public import MinorDecomp.Dyn.DynMSO2Consts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Dynamic Treewidth Initialization (`dynInit`)

Implements and verifies `dynInit`, the parameter-free deterministic Word-RAM initialization
procedure for the dynamic MSO₂ data structure (`Dyn/Contract.lean`).

Given `[n, maxOps, k, numColors, phiAddr, φ.encode.length, hp]`, `dynInit`:
1. Stores the handle `b := hp + 1` at `mem[hp]`.
2. Evaluates `M := Mfun k` (e.g. `dynLinearFactor C C' k`) via `evalMP(k)`.
3. Compiles `φ` at `ell = dynEllAut k` via `compileWitnessDTA`, laying out `acceptTableList` and
   `encodeWitDelta` inside `[b + 40, hpComp1)`.
4. Populates the 36-word `DynHdr` at `b` (`dynWriteHdrScalars`, `dynWriteHdrPtrs1`,
   `dynWriteHdrPtrs2`), packing all 16 fixed arrays and the scratch arena contiguously from
   `hpComp1` to `v = b + dynInitSpace M k numColors φ n`.
5. Initializes the closure and witness contexts (`dynInitCtxs`), the empty binary heap tree,
   stats, and free stack (`dynInitEmptyArrays`), and runs both bottom-up automaton rebuilds
   (`dynInitRunRebuilds`), preserving the zeroed `2 * (n + cap)` scratch prefix.
6. Returns `v` with `DynTDCoreValid`, `DynTDCoreHeap`, `DynHdr.PackedAt b (v - b)`,
   `dynRepGaps b (v - b) h`, and `Assn.free v r`, ready for `dynRep_intro` (`DynMSO2Rep.lean`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Uniform Linear Word-Size Bound (`dynWsNeed`) -/

section DynWsNeed

/-- Uniform linear-in-`(n + 1)` word-size headroom covering `dynInit`, all steady-state dynamic
operations (`dynAddEdge`, `dynDelEdge`, `dynFlipColor`, `dynQuery`), and the slow-path refinement
and shrinking drivers (`refRefine`, `dynShrink`). -/
def dynWsNeed (M k numColors : ℕ) (φ : MSO2Formula numColors) (n : ℕ) : ℕ :=
  dynInitSpace M k numColors φ n +
    dynInitWsExtra M k numColors φ n 0 +
    refRefineWordBound M k n

theorem dynInitSpace_le_dynWsNeed (M k numColors : ℕ) (φ : MSO2Formula numColors) (n : ℕ) :
    dynInitSpace M k numColors φ n ≤ dynWsNeed M k numColors φ n := by
  unfold dynWsNeed; wr_omega

theorem dynOpsWsBound_le_dynWsNeed (M k numColors : ℕ) (φ : MSO2Formula numColors) (n : ℕ) :
    dynOpsWsBound M k numColors φ n ≤ dynWsNeed M k numColors φ n := by
  unfold dynWsNeed dynInitWsExtra; dsimp only; wr_omega

end DynWsNeed

/-! ## Section 2: Procedure, Specification, and Layout Packing -/

section DynInitProc

/-- Writes the full 36-word `DynHdr` at `b` by running `hdrScP`, `hdrP1P`, and `hdrP2P`,
returning `vEnd = h.pScr + h.scrSize`. -/
wram_def dynInitWriteHdr (hdrScP hdrP1P hdrP2P : ℕ) (b, n, k, numColors, mFac, vQ, vPAcc, hpComp1) {
  vScrSize := hdrScP(b, n, k, numColors, mFac, vQ)
  vTmp := hdrP1P(b, hpComp1)
  vEnd := hdrP2P(b, mFac, vPAcc, vScrSize)
  return vEnd
}

/-- Runs the three array/context/rebuild initialization stages (`initCtxP`, `initArrP`, `initRebP`)
on an already-populated `DynHdr` at `b`. -/
wram_def dynInitFinalize (initCtxP initArrP initRebP : ℕ) (b, qInit, pDelta) {
  vTmp := initCtxP(b, qInit, pDelta)
  vTmp := initArrP(b)
  vTmp := initRebP(b)
  return 0
}

/-- Top-level deterministic Word-RAM initialization procedure for the dynamic MSO₂ structure. -/
wram_def dynInit (evalMP compileP writeHdrP finalizeP : ℕ)
    (n, maxOps, k, numColors, phiAddr, codeLen, hp) {
  b := hp + 1
  mem[hp] := b
  mFac := evalMP(k)
  ell := 18 * k + 18
  hpComp1 := compileP(phiAddr, codeLen, b + 36, ell, numColors, b + 40)
  vQ := mem[b + 36]
  vQInit := mem[b + 37]
  vPAcc := mem[b + 38]
  vPDelta := mem[b + 39]
  vEnd := writeHdrP(b, n, k, numColors, mFac, vQ, vPAcc, hpComp1)
  vTmp := finalizeP(b, vQInit, vPDelta)
  return vEnd
}

/-- Input bundle for `dynInitOpsSpec`. -/
structure DynInitOpsIn where
  numColors : ℕ
  k : ℕ
  φ : MSO2Formula numColors
  n : ℕ
  maxOps : ℕ
  S : ℕ
  r : ℕ

/-- Specification of `dynInit` matching `Contract.lean`'s `dynInitSpec` pre shape and producing all
components of `dynRep` (`DynMSO2Rep.lean`). -/
noncomputable def dynInitOpsSpec (ws : ℕ) (Mfun B_M : ℕ → ℕ) : Spec DynInitOpsIn where
  pre := fun d args =>
    ⨆ (phiAddr : ℕ) (hp : ℕ),
      ⌜args = [d.n, d.maxOps, d.k, d.numColors, phiAddr, d.φ.encode.length, hp] ∧
        1 ≤ Mfun d.k ∧
        dynWsNeed (Mfun d.k) d.k d.numColors d.φ d.n + B_M d.k ≤ d.S ∧
        phiAddr + d.φ.encode.length < 2 ^ ws ∧
        hp + (1 + d.S) + d.r < 2 ^ ws⌝ *
      Assn.list phiAddr d.φ.encode *
      Assn.free hp (1 + d.S + d.r)
  post := fun d args v =>
    ⨆ (phiAddr : ℕ) (hp : ℕ) (h : DynHdr) (a : DynTDArrays),
      let b := hp + 1
      let M := Mfun d.k
      ⌜args = [d.n, d.maxOps, d.k, d.numColors, phiAddr, d.φ.encode.length, hp] ∧
        v ≤ b + dynInitSpace M d.k d.numColors d.φ d.n ∧
        b ≤ v ∧ v ≤ b + d.S ∧
        b + dynWsNeed M d.k d.numColors d.φ d.n < 2 ^ ws ∧
        h.PackedAt b (v - b) ∧
        DynTDCoreValid M d.k d.φ h a (ColoredGraph.empty d.numColors d.n) (emptyHeapAT d.n) Fin.val ∧
        max d.n 1 < leanShrinkThreshLin M d.k d.n ∧
        (emptyHeapAT d.n).tree.height (emptyHeapAT d.n).tree.root < leanHeightLimitLin M d.k d.n ∧
        h.scrSize = dynInitScrSize M d.k d.n ∧
        h.pScr + h.scrSize = v⌝ *
      Assn.list phiAddr d.φ.encode *
      (hp ↦ b) *
      DynTDCoreHeap b h a (ColoredGraph.empty d.numColors d.n) d.φ *
      Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
      Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
      dynRepGaps b (v - b) h *
      Assn.free v d.r

/-- Named step-cost bound for `dynInit` (linear in `n + 1` for fixed `M, k, numColors, φ`). -/
def dynInitCost (T_M Tfill Tcopy : ℕ → ℕ)
    (Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit : ℕ) (Kref : ℕ → ℕ)
    (M k numColors : ℕ) (φ : MSO2Formula numColors) (n : ℕ) : ℕ :=
  let ell := dynEllAut k
  let B := dynBagCap k
  let cCl := leanSmallClosureC k
  let cap := dynCap M k n
  let Q := (witnessDTA ell numColors φ).numStates
  let σ := treeAlphabetSize ell (2 ^ numColors) 1
  let m := max n 1
  T_M k +
    compileWitTimeNeed Tfill Tcopy ell numColors φ +
    dynWriteHdrScalarsCost Kpow Klog Kseq Kpot Ksh Kref ⟨M, k, numColors, Q, n⟩ +
    140 +
    (Kpow * (numColors + B + 2) + 220) +
    (Kpow * (2 * B + numColors + 3) + 17 * (σ * 2 * Q * Q) + 250) +
    (Ktree * (cap * B + n + 1) + Kstats * (cap + 1) + 54 * cap + 250) +
    (45 * m + Kcl * (m * (clEvalCost cCl ell + ell + 2) + 1) +
      Kwit * (m * (witEvalCost ell Q + ell + 2) + 1) + 250) +
    320

/-- `mkInitDynHdr` satisfies `DynHdr.PackedAt b (v - b)` for `v = h.pScr + h.scrSize`. -/
theorem mkInitDynHdr_packedAt {M k numColors Q n b pWitAcc hpComp1 : ℕ}
    (hM : 1 ≤ M)
    (hlo : b + 40 ≤ pWitAcc)
    (hhi : pWitAcc + Q ≤ hpComp1) :
    let h := mkInitDynHdr M k numColors Q n pWitAcc hpComp1
    h.PackedAt b (h.pScr + h.scrSize - b) := by
  intro h
  have hzero : dynScrZeroWords h ≤ h.scrSize := by
    change 2 * (n + dynCap M k n) ≤ dynInitScrSize M k n
    exact dynScrZero_le_dynInitScrSize hM k n
  have hpar_le : b ≤ h.pScr + h.scrSize := by
    have : hpComp1 ≤ h.pScr + h.scrSize := by
      dsimp only [h, mkInitDynHdr]; wr_omega
    wr_omega
  refine ⟨by change b + 36 ≤ pWitAcc; wr_omega, by change pWitAcc + Q ≤ hpComp1; exact hhi,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, hzero, by wr_omega⟩
  dsimp only [h, mkInitDynHdr, dynWitCtxWords]

end DynInitProc

/-! ## Section 3: Opaque Heap-Splitting and Word-Size Lemmas for `dynInit_meets` -/

section DynInitHelpers

private lemma free_le_block_init (p n : ℕ) : Assn.free p n ≤ Assn.block p n := by
  unfold Assn.free Assn.block
  exact le_trans (by simp [List.length_replicate])
    (le_iSup (fun l : List ℕ => ⌜l.length = n⌝ * Assn.list p l) (List.replicate n 0))

private lemma free_split_both (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

theorem dynInit_free_split {M k numColors n S r hp : ℕ} (φ : MSO2Formula numColors)
    (hS : dynInitSpace M k numColors φ n ≤ S) :
    let b := hp + 1
    let ell := dynEllAut k
    let wComp := compileWitHeapNeed ell numColors φ
    let hpComp1 := b + 40 + wComp
    let vEnd := b + dynInitSpace M k numColors φ n
    Assn.free hp (1 + S + r) ≤
      (hp ↦ 0) *
      Assn.block b 15 * Assn.block (b + 15) 11 * Assn.block (b + 26) 10 *
      Assn.block (b + 36) 4 *
      Assn.free (b + 40) (wComp + 0) *
      Assn.free hpComp1 (dynInitArraysWords M k numColors φ n) *
      Assn.free vEnd r * Assn.free (vEnd + r) (S - dynInitSpace M k numColors φ n) := by
  dsimp only
  wr_set b := hp + 1
  wr_set ell := dynEllAut k
  wr_set wComp := compileWitHeapNeed ell numColors φ
  wr_set wArr := dynInitArraysWords M k numColors φ n
  have hsp : dynInitSpace M k numColors φ n = 36 + 4 + wComp + wArr := rfl
  have htot : 1 + S + r =
      ((((((((1 + 15) + 11) + 10) + 4) + (wComp + 0)) + wArr) + r) +
        (S - dynInitSpace M k numColors φ n)) := by wr_omega
  rw [htot]
  simp only [free_split_both]
  have h0 : Assn.free hp 1 = (hp ↦ 0) := by simp [Assn.free, Assn.list]
  have ha1 : hp + 1 = b := rfl
  have ha2 : hp + (1 + 15) = b + 15 := by wr_omega
  have ha3 : hp + (1 + 15 + 11) = b + 26 := by wr_omega
  have ha4 : hp + (1 + 15 + 11 + 10) = b + 36 := by wr_omega
  have ha5 : hp + (1 + 15 + 11 + 10 + 4) = b + 40 := by wr_omega
  have ha6 : hp + (1 + 15 + 11 + 10 + 4 + (wComp + 0)) = b + 40 + wComp := by wr_omega
  have ha7 : hp + (1 + 15 + 11 + 10 + 4 + (wComp + 0) + wArr) =
      b + dynInitSpace M k numColors φ n := by wr_omega
  have ha8 : hp + (1 + 15 + 11 + 10 + 4 + (wComp + 0) + wArr + r) =
      b + dynInitSpace M k numColors φ n + r := by wr_omega
  rw [h0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (free_le_block_init _ _))
    (free_le_block_init _ _)) (free_le_block_init _ _)) (free_le_block_init _ _))
    le_rfl) le_rfl) le_rfl) le_rfl

/-- Bundle of the 11 zeroed arrays consumed by `dynInitEmptyArrays`. -/
def initArrZeroBundle (h : DynHdr) (n : ℕ) : Assn :=
  Assn.list h.pPar (List.replicate h.cap 0) *
  Assn.list h.pLeft (List.replicate h.cap 0) *
  Assn.list h.pRight (List.replicate h.cap 0) *
  Assn.list h.pBagLen (List.replicate h.cap 0) *
  Assn.list h.pBag (List.replicate (h.cap * h.B) 0) *
  Assn.list h.pDep (List.replicate h.cap 0) *
  Assn.list h.pHeight (List.replicate h.cap 0) *
  Assn.list h.pSize (List.replicate h.cap 0) *
  Assn.list h.pCmp (List.replicate h.cap 0) *
  Assn.list h.pTop (List.replicate n 0) *
  Assn.list h.pFree (List.replicate h.cap 0)

/-- Bundle of the 3 zeroed edge/state arrays untouched until `dynInitRunRebuilds`. -/
def initEdgStZeroBundle (h : DynHdr) (k : ℕ) : Assn :=
  Assn.list h.pEdges (List.replicate (h.cap * (dynBagCap k * dynBagCap k)) 0) *
  Assn.list h.pClState (List.replicate (h.cap * h.Scl) 0) *
  Assn.list h.pWitState (List.replicate (h.cap * h.Swit) 0)

private theorem dynInit_arrays_reassoc
    (aPar aLeft aRight aBL aBag aEdg aDep aH aS aC aTop aClSt aWitSt aClCtx aWitCtx aFree aScrZ aScrR : Assn) :
    aPar * aLeft * aRight * aBL * aBag * aEdg * aDep * aH * aS * aC * aTop *
      aClSt * aWitSt * aClCtx * aWitCtx * aFree * aScrZ * aScrR =
    (aPar * aLeft * aRight * aBL * aBag * aDep * aH * aS * aC * aTop * aFree) *
      (aEdg * aClSt * aWitSt) * aClCtx * aWitCtx * aScrZ * aScrR := by
  ac_rfl

/-- Splits the contiguous zeroed array allocation `[hpComp1, h.pScr + h.scrSize)` into the three
phased bundles (`initArrZeroBundle`, `initEdgStZeroBundle`, contexts) plus the zeroed scratch
prefix and uninitialized scratch tail. -/
theorem dynInit_arrays_split {M k numColors n pWitAcc hpComp1 : ℕ}
    (φ : MSO2Formula numColors) (hM : 1 ≤ M) (h : DynHdr)
    (hh_eq : h = mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pWitAcc hpComp1) :
    let ell := dynEllAut k
    let A := witnessDTA ell numColors φ
    let σ := treeAlphabetSize ell (2 ^ numColors) 1
    let Q := A.numStates
    Assn.free hpComp1 (dynInitArraysWords M k numColors φ n) ≤
      initArrZeroBundle h n *
      initEdgStZeroBundle h k *
      Assn.list h.pClCtx (List.replicate 2 0) *
      Assn.list h.pWitCtx (List.replicate (8 + n + σ * 2 * Q * Q) 0) *
      Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
      Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) := by
  intro ell A σ Q
  wr_set wCtx := 8 + n + σ * 2 * Q * Q
  have hzero_le : dynScrZeroWords h ≤ h.scrSize := by
    rw [hh_eq]
    change 2 * (n + dynCap M k n) ≤ dynInitScrSize M k n
    exact dynScrZero_le_dynInitScrSize hM k n
  have hscr_sum : h.scrSize = dynScrZeroWords h + (h.scrSize - dynScrZeroWords h) := by wr_omega
  have hlen : dynInitArraysWords M k numColors φ n =
      h.cap + h.cap + h.cap + h.cap + h.cap * h.B + h.cap * (dynBagCap k * dynBagCap k) +
      h.cap + h.cap + h.cap + h.cap + n + h.cap * h.Scl + h.cap * h.Swit + 2 +
      wCtx + h.cap + dynScrZeroWords h + (h.scrSize - dynScrZeroWords h) := by
    have h1 : dynInitArraysWords M k numColors φ n =
        h.cap + h.cap + h.cap + h.cap + h.cap * h.B + h.cap * (dynBagCap k * dynBagCap k) +
        h.cap + h.cap + h.cap + h.cap + n + h.cap * h.Scl + h.cap * h.Swit + 2 +
        wCtx + h.cap + h.scrSize := by rw [hh_eq]; rfl
    rw [h1, hscr_sum]; wr_omega
  rw [hlen]
  simp only [free_split_both]
  have hp0 : hpComp1 = h.pPar := by rw [hh_eq]; rfl
  have hp1 : h.pPar + h.cap = h.pLeft := by rw [hh_eq]; rfl
  have hp2 : h.pLeft + h.cap = h.pRight := by rw [hh_eq]; rfl
  have hp3 : h.pRight + h.cap = h.pBagLen := by rw [hh_eq]; rfl
  have hp4 : h.pBagLen + h.cap = h.pBag := by rw [hh_eq]; rfl
  have hp5 : h.pBag + h.cap * h.B = h.pEdges := by rw [hh_eq]; rfl
  have hp6 : h.pEdges + h.cap * (dynBagCap k * dynBagCap k) = h.pDep := by rw [hh_eq]; rfl
  have hp7 : h.pDep + h.cap = h.pHeight := by rw [hh_eq]; rfl
  have hp8 : h.pHeight + h.cap = h.pSize := by rw [hh_eq]; rfl
  have hp9 : h.pSize + h.cap = h.pCmp := by rw [hh_eq]; rfl
  have hp10 : h.pCmp + h.cap = h.pTop := by rw [hh_eq]; rfl
  have hp11 : h.pTop + n = h.pClState := by rw [hh_eq]; rfl
  have hp12 : h.pClState + h.cap * h.Scl = h.pWitState := by rw [hh_eq]; rfl
  have hp13 : h.pWitState + h.cap * h.Swit = h.pClCtx := by rw [hh_eq]; rfl
  have hp14 : h.pClCtx + 2 = h.pWitCtx := by rw [hh_eq]; rfl
  have hp15 : h.pWitCtx + wCtx = h.pFree := by rw [hh_eq]; rfl
  have hp16 : h.pFree + h.cap = h.pScr := by rw [hh_eq]; rfl
  simp only [← Nat.add_assoc]
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hp16]
  have hscr_le : Assn.free (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) ≤
      Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) :=
    free_le_block_init _ _
  refine le_trans (Assn.mul_le_mul_of_le le_rfl hscr_le) (le_of_eq ?_)
  dsimp only [initArrZeroBundle, initEdgStZeroBundle, Assn.free]
  exact dynInit_arrays_reassoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem dynInit_arrZero_unfold (h : DynHdr) (n : ℕ) :
    initArrZeroBundle h n =
      Assn.list h.pPar (List.replicate h.cap 0) *
      Assn.list h.pLeft (List.replicate h.cap 0) *
      Assn.list h.pRight (List.replicate h.cap 0) *
      Assn.list h.pBagLen (List.replicate h.cap 0) *
      Assn.list h.pBag (List.replicate (h.cap * h.B) 0) *
      Assn.list h.pDep (List.replicate h.cap 0) *
      Assn.list h.pHeight (List.replicate h.cap 0) *
      Assn.list h.pSize (List.replicate h.cap 0) *
      Assn.list h.pCmp (List.replicate h.cap 0) *
      Assn.list h.pTop (List.replicate n 0) *
      Assn.list h.pFree (List.replicate h.cap 0) := rfl

private theorem dynInit_edgSt_unfold (h : DynHdr) (k : ℕ) :
    initEdgStZeroBundle h k =
      Assn.list h.pEdges (List.replicate (h.cap * (dynBagCap k * dynBagCap k)) 0) *
      Assn.list h.pClState (List.replicate (h.cap * h.Scl) 0) *
      Assn.list h.pWitState (List.replicate (h.cap * h.Swit) 0) := rfl

theorem dynInit_gap1_join {b pAccOut q0 q1 q2 q3 : ℕ} (hlo : b + 40 ≤ pAccOut) :
    Assn.list (b + 36) [q0, q1, q2, q3] * Assn.block (b + 40) (pAccOut - (b + 40)) ≤
      Assn.block (b + 36) (pAccOut - (b + 36)) := by
  have h1 : Assn.list (b + 36) [q0, q1, q2, q3] ≤ Assn.block (b + 36) 4 :=
    Assn.list_le_block rfl
  refine le_trans (Assn.mul_le_mul_of_le h1 le_rfl) (le_of_eq ?_)
  have hadd : b + 40 = (b + 36) + 4 := by wr_omega
  rw [hadd, ← Assn.block_add]
  exact congrArg (Assn.block (b + 36)) (by wr_omega)

theorem dynInit_gap2_le {numColors k M n pAccOut hpComp1 : ℕ}
    {φ : MSO2Formula numColors} (h : DynHdr)
    (hh_eq : h = mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1)
    (hhp : hpComp1 = pAccOut + dtaTableWords (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) 1
      (witnessDTA (dynEllAut k) numColors φ).numStates) :
    let A := witnessDTA (dynEllAut k) numColors φ
    Assn.list (pAccOut + A.numStates) (encodeWitDelta A) ≤
      Assn.block (h.pWitAcc + h.Q) (h.pPar - (h.pWitAcc + h.Q)) := by
  intro A
  have hpAcc_eq : h.pWitAcc = pAccOut := by rw [hh_eq]; rfl
  have hQ_eq : h.Q = A.numStates := by rw [hh_eq]; rfl
  have hpPar_eq : h.pPar = hpComp1 := by rw [hh_eq]; rfl
  have hlen : (encodeWitDelta A).length = h.pPar - (h.pWitAcc + h.Q) := by
    rw [encodeWitDelta_length A, hpPar_eq, hpAcc_eq, hQ_eq, hhp]
    unfold dtaTableWords; dsimp only [A]; simp only [pow_one]; wr_omega
  rw [hpAcc_eq, hQ_eq]
  exact Assn.list_le_block (by rw [← hpAcc_eq, ← hQ_eq]; exact hlen)

private theorem dynInit_core_reassoc
    (aHdr aPar aLeft aRight aBL aBag aEdg aDep aH aS aC aTop aClSt aWitSt aClCtx aWitCtx aAcc aFree
      aScrZ aScrR aG1 aG2 : Assn) :
    aHdr * (aPar * aLeft * aRight * aBL * aBag * aEdg * aDep * aH * aS * aC * aTop *
      aClSt * aWitSt * aClCtx * aWitCtx * aFree) * aAcc * aScrZ * aScrR * aG1 * aG2 =
    (aHdr * aPar * aLeft * aRight * aBL * aBag * aEdg * aDep * aH * aS * aC * aTop *
      aClSt * aWitSt * aClCtx * aWitCtx * aAcc * aFree) * aScrZ * aScrR * (aG1 * aG2) := by
  ac_rfl

/-- Bundle of the 16 finalized mutable/context arrays produced by `dynInitFinalize`. -/
def initFinalizedBundle {numColors : ℕ} (h : DynHdr) (k n : ℕ)
    (φ : MSO2Formula numColors) (hL sL cL clSt witSt : List ℕ) : Assn :=
  Assn.list h.pPar (initParListFull h.cap n) *
  Assn.list h.pLeft (initLeftList h.cap n) *
  Assn.list h.pRight (initRightList h.cap n) *
  Assn.list h.pBagLen (initBLList h.cap n) *
  Assn.list h.pBag (initBagFlat h.cap (dynBagCap k) n) *
  Assn.list h.pEdges (List.replicate (h.cap * (dynBagCap k * dynBagCap k)) 0) *
  Assn.list h.pDep (initDepList h.cap n) *
  Assn.list h.pHeight hL *
  Assn.list h.pSize sL *
  Assn.list h.pCmp cL *
  Assn.list h.pTop (List.range n) *
  Assn.list h.pClState clSt *
  Assn.list h.pWitState witSt *
  Assn.list h.pClCtx [h.cCl, h.ell_aut] *
  Assn.list h.pWitCtx (witCtxList (dynEllAut k) n numColors (ColoredGraph.empty numColors n).colorMask
    (witnessDTA (dynEllAut k) numColors φ)) *
  Assn.list h.pFree (initFreeList h.cap n)

private theorem initFinalizedBundle_eq {numColors : ℕ} (h : DynHdr) (k n : ℕ)
    (φ : MSO2Formula numColors) (hL sL cL clSt witSt : List ℕ) :
    Assn.list h.pPar (initParListFull h.cap n) *
      Assn.list h.pLeft (initLeftList h.cap n) *
      Assn.list h.pRight (initRightList h.cap n) *
      Assn.list h.pBagLen (initBLList h.cap n) *
      Assn.list h.pBag (initBagFlat h.cap (dynBagCap k) n) *
      Assn.list h.pEdges (List.replicate (h.cap * (dynBagCap k * dynBagCap k)) 0) *
      Assn.list h.pDep (initDepList h.cap n) *
      Assn.list h.pHeight hL *
      Assn.list h.pSize sL *
      Assn.list h.pCmp cL *
      Assn.list h.pTop (List.range n) *
      Assn.list h.pClState clSt *
      Assn.list h.pWitState witSt *
      Assn.list h.pClCtx [h.cCl, h.ell_aut] *
      Assn.list h.pWitCtx (witCtxList (dynEllAut k) n numColors (ColoredGraph.empty numColors n).colorMask
        (witnessDTA (dynEllAut k) numColors φ)) *
      Assn.list h.pFree (initFreeList h.cap n) =
    initFinalizedBundle h k n φ hL sL cL clSt witSt := rfl

theorem dynInit_final_join {M k numColors n b pAccOut hpComp1 : ℕ}
    {φ : MSO2Formula numColors}
    {hL sL cL clSt witSt : List ℕ}
    (h : DynHdr)
    (hh_eq : h = mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1)
    (hge : b ≤ h.pScr + h.scrSize) :
    let v := h.pScr + h.scrSize
    let a : DynTDArrays :=
      { par := initParListFull h.cap n
        left := initLeftList h.cap n
        right := initRightList h.cap n
        bagLen := initBLList h.cap n
        bag := initBagFlat h.cap (dynBagCap k) n
        edges := List.replicate (h.cap * (dynBagCap k * dynBagCap k)) 0
        dep := initDepList h.cap n
        height := hL
        size := sL
        cmp := cL
        top := List.range n
        clState := clSt
        witState := witSt
        freeStack := initFreeList h.cap n }
    Assn.list b h.toList *
      initFinalizedBundle h k n φ hL sL cL clSt witSt *
      Assn.list h.pWitAcc (acceptTableList (witnessDTA (dynEllAut k) numColors φ)) *
      Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
      Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
      Assn.block (b + 36) (h.pWitAcc - (b + 36)) *
      Assn.block (h.pWitAcc + h.Q) (h.pPar - (h.pWitAcc + h.Q)) =
    DynTDCoreHeap b h a (ColoredGraph.empty numColors n) φ *
      Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
      Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
      dynRepGaps b (v - b) h := by
  intro v a
  have hk_eq : h.k = k := by rw [hh_eq]; rfl
  have hg3 : Assn.block (h.pScr + h.scrSize) (b + (v - b) - (h.pScr + h.scrSize)) = 1 := by
    have h0 : b + (v - b) - (h.pScr + h.scrSize) = 0 := by wr_omega
    rw [h0]
    unfold Assn.block
    apply le_antisymm
    · refine iSup_le fun l => ?_
      rw [Assn.pure_mul_le]; intro hl
      have : l = [] := List.eq_nil_of_length_eq_zero hl
      subst this; simp [Assn.list]
    · exact le_trans (by simp [Assn.list])
        (le_iSup (fun l : List ℕ => ⌜l.length = 0⌝ * Assn.list (h.pScr + h.scrSize) l) [])
  unfold DynTDCoreHeap dynRepGaps initFinalizedBundle
  rw [hk_eq, hg3, mul_one]
  exact dynInit_core_reassoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Bundled word-size inequalities for every phase of `dynInit_meets`, proved once outside
`sep_step` so exponential constants are never unfolded during symbolic execution. -/
structure DynInitWsFacts (ws M B_Mk k numColors Q n hp S r : ℕ)
    (φ : MSO2Formula numColors) : Prop where
  hb_lt : hp + 1 < 2 ^ ws
  hBM : B_Mk < 2 ^ ws
  hk_18 : 18 * k + 18 < 2 ^ ws
  hb40 : hp + 1 + 40 < 2 ^ ws
  hcomp_ws : hp + 1 + 40 + compileWitHeapNeed (dynEllAut k) numColors φ + 0 +
    compileWitWsNeed (dynEllAut k) numColors φ < 2 ^ ws
  hphi_len : φ.encode.length + 16 < 2 ^ ws
  hhdr_sc : dynInitScrSize M k n + dynCap M k n + dynScl k + dynSwit k Q +
    leanHeightLimitLin M k n + leanHeightStepCLin M k n +
    leanRefinePotConst M k (leanSmallClosureC k) * 20 + dynBagCap k * dynBagCap k + 256 < 2 ^ ws
  hv_ops : hp + 1 + dynInitSpace M k numColors φ n + dynOpsWsBound M k numColors φ n < 2 ^ ws
  hb_wsNeed : hp + 1 + dynWsNeed M k numColors φ n < 2 ^ ws
  hsp_le_S : dynInitSpace M k numColors φ n ≤ S

theorem dynInitWsFacts_of_pre {ws M B_Mk k numColors n hp S r : ℕ}
    {φ : MSO2Formula numColors}
    (hS : dynWsNeed M k numColors φ n + B_Mk ≤ S)
    (hws : hp + (1 + S) + r < 2 ^ ws) :
    DynInitWsFacts ws M B_Mk k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n hp S r φ := by
  have hQ_pos : 1 ≤ (witnessDTA (dynEllAut k) numColors φ).numStates := (witnessDTA _ _ _).init.pos
  have hcap_ge : 4 ≤ dynCap M k n := dynCap_pos M k n
  have hB_ge : 19 ≤ dynBagCap k := dynBagCap_ge_19 k
  have hB2_le : dynBagCap k * dynBagCap k ≤ dynCap M k n * (dynBagCap k * dynBagCap k) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have hScl_le : dynScl k ≤ dynCap M k n * dynScl k := Nat.le_mul_of_pos_left _ (by wr_omega)
  have hSwit_le : dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates ≤
      dynCap M k n * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have hArr_ge :
      dynInitScrSize M k n + dynCap M k n + dynScl k +
        dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates +
        dynBagCap k * dynBagCap k ≤ dynInitArraysWords M k numColors φ n := by
    unfold dynInitArraysWords; dsimp only; wr_omega
  have hsp_eq : dynInitSpace M k numColors φ n =
      36 + 4 + compileWitHeapNeed (dynEllAut k) numColors φ +
      dynInitArraysWords M k numColors φ n := rfl
  have hws_eq : dynWsNeed M k numColors φ n =
      dynInitSpace M k numColors φ n + dynInitWsExtra M k numColors φ n 0 +
      refRefineWordBound M k n := rfl
  have hex_eq : dynInitWsExtra M k numColors φ n 0 =
      compileWitWsNeed (dynEllAut k) numColors φ + 0 + dynOpsWsBound M k numColors φ n +
      leanHeightStepCLin M k n + leanHeightLimitLin M k n +
      leanRefinePotConst M k (leanSmallClosureC k) * 20 + 256 := rfl
  have hphi_le : φ.encode.length + 16 < compileWitWsNeed (dynEllAut k) numColors φ := by
    unfold compileWitWsNeed
    have : 0 ≤ 3 ^ (dynEllAut k + 1) := Nat.zero_le _
    have : 0 ≤ 2 ^ numColors := Nat.zero_le _
    wr_omega
  have h18_lt : 18 * k + 18 < dynBagCap k * dynBagCap k := by
    have : dynBagCap k = 18 * k + 19 := rfl
    wr_nlinarith
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

theorem dynInit_hdrPtrs1_ws {ws M k numColors Q n b pAccOut hpComp1 : ℕ}
    {φ : MSO2Formula numColors}
    (hQ : Q = (witnessDTA (dynEllAut k) numColors φ).numStates)
    (hhp : hpComp1 ≤ b + 40 + compileWitHeapNeed (dynEllAut k) numColors φ)
    (hv_ops : b + dynInitSpace M k numColors φ n + dynOpsWsBound M k numColors φ n < 2 ^ ws) :
    (mkInitDynHdr M k numColors Q n pAccOut hpComp1).pTop + 64 < 2 ^ ws := by
  subst hQ
  have h1 : (mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1).pTop ≤
      (mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1).pScr +
      (mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1).scrSize := by
    dsimp only [mkInitDynHdr]; wr_omega
  have h2 := mkInitDynHdr_end (M := M) (k := k) (numColors := numColors) (φ := φ)
    (n := n) (pWitAcc := pAccOut) (hpComp1 := hpComp1)
  have h3 : 64 ≤ dynOpsWsBound M k numColors φ n := by
    unfold dynOpsWsBound; dsimp only
    have : 0 ≤ 2 ^ numColors := Nat.zero_le _
    have : 0 ≤ 3 ^ dynBagCap k := Nat.zero_le _
    wr_omega
  have h4 : hpComp1 + dynInitArraysWords M k numColors φ n ≤ b + dynInitSpace M k numColors φ n := by
    unfold dynInitSpace; dsimp only; wr_omega
  wr_omega

theorem dynInit_hdrPtrs2_ws {ws M k numColors Q n b pAccOut hpComp1 : ℕ}
    {φ : MSO2Formula numColors}
    (hQ : Q = (witnessDTA (dynEllAut k) numColors φ).numStates)
    (hhp : hpComp1 ≤ b + 40 + compileWitHeapNeed (dynEllAut k) numColors φ)
    (hv_ops : b + dynInitSpace M k numColors φ n + dynOpsWsBound M k numColors φ n < 2 ^ ws) :
    let h := mkInitDynHdr M k numColors Q n pAccOut hpComp1
    let σ := treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1
    h.pScr + h.scrSize + 2 ^ numColors + 3 ^ dynBagCap k + σ * 2 * Q * Q + 64 < 2 ^ ws := by
  subst hQ
  have h2 := mkInitDynHdr_end (M := M) (k := k) (numColors := numColors) (φ := φ)
    (n := n) (pWitAcc := pAccOut) (hpComp1 := hpComp1)
  have h4 : hpComp1 + dynInitArraysWords M k numColors φ n ≤ b + dynInitSpace M k numColors φ n := by
    unfold dynInitSpace; dsimp only; wr_omega
  have h5 : 2 ^ numColors + 3 ^ dynBagCap k +
      treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
        (witnessDTA (dynEllAut k) numColors φ).numStates *
        (witnessDTA (dynEllAut k) numColors φ).numStates + 64 ≤
      dynOpsWsBound M k numColors φ n := by
    unfold dynOpsWsBound; dsimp only; wr_omega
  dsimp only at h2 ⊢
  wr_omega

theorem dynInit_ctxs_ws {ws M k numColors Q n b pAccOut hpComp1 : ℕ}
    {φ : MSO2Formula numColors}
    (hQ : Q = (witnessDTA (dynEllAut k) numColors φ).numStates)
    (hhp : hpComp1 ≤ b + 40 + compileWitHeapNeed (dynEllAut k) numColors φ)
    (hv_ops : b + dynInitSpace M k numColors φ n + dynOpsWsBound M k numColors φ n < 2 ^ ws) :
    let h := mkInitDynHdr M k numColors Q n pAccOut hpComp1
    let σ := treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1
    h.pWitCtx + (8 + n + σ * 2 * Q * Q) + h.Swit + 2 ^ numColors + 3 ^ h.B + σ * 2 * Q * Q + 64 < 2 ^ ws := by
  subst hQ
  have hcap_ge : 4 ≤ dynCap M k n := dynCap_pos M k n
  have hSwit_le : dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates ≤
      dynCap M k n * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have h1 : (mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1).pWitCtx +
      (8 + n + treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
        (witnessDTA (dynEllAut k) numColors φ).numStates *
        (witnessDTA (dynEllAut k) numColors φ).numStates) ≤
      (mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1).pScr +
      (mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1).scrSize := by
    dsimp only [mkInitDynHdr]; wr_omega
  have h2 := mkInitDynHdr_end (M := M) (k := k) (numColors := numColors) (φ := φ)
    (n := n) (pWitAcc := pAccOut) (hpComp1 := hpComp1)
  have h4 : hpComp1 + dynInitArraysWords M k numColors φ n ≤ b + dynInitSpace M k numColors φ n := by
    unfold dynInitSpace; dsimp only; wr_omega
  have h5 : dynCap M k n * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates +
      2 ^ numColors + 3 ^ dynBagCap k +
      treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
        (witnessDTA (dynEllAut k) numColors φ).numStates *
        (witnessDTA (dynEllAut k) numColors φ).numStates + 64 ≤
      dynOpsWsBound M k numColors φ n := by
    unfold dynOpsWsBound; dsimp only; wr_omega
  dsimp only at h2 ⊢
  change _ + _ + dynSwit k _ + _ + 3 ^ dynBagCap k + _ + _ < _
  wr_omega

theorem dynInit_emptyArr_ws {ws M k numColors Q n b pAccOut hpComp1 : ℕ}
    {φ : MSO2Formula numColors}
    (hQ : Q = (witnessDTA (dynEllAut k) numColors φ).numStates)
    (hhp : hpComp1 ≤ b + 40 + compileWitHeapNeed (dynEllAut k) numColors φ)
    (hv_ops : b + dynInitSpace M k numColors φ n + dynOpsWsBound M k numColors φ n < 2 ^ ws) :
    let h := mkInitDynHdr M k numColors Q n pAccOut hpComp1
    2 * h.cap + h.cap * h.B + h.pFree + h.cap + 64 < 2 ^ ws := by
  subst hQ
  have hB_ge : 19 ≤ dynBagCap k := dynBagCap_ge_19 k
  have hcap_B : 2 * dynCap M k n + dynCap M k n * dynBagCap k ≤
      dynCap M k n + dynCap M k n * (dynBagCap k * dynBagCap k) := by
    have h1 : dynCap M k n + dynCap M k n * dynBagCap k ≤
        dynCap M k n * (dynBagCap k * dynBagCap k) := by
      have h2 : 1 + dynBagCap k ≤ dynBagCap k * dynBagCap k := by wr_nlinarith
      calc dynCap M k n + dynCap M k n * dynBagCap k
          = dynCap M k n * (1 + dynBagCap k) := by ring
        _ ≤ dynCap M k n * (dynBagCap k * dynBagCap k) := Nat.mul_le_mul_left _ h2
    wr_omega
  have hcap_eq : (mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1).cap =
      dynCap M k n := rfl
  have h1 : (mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1).pFree +
      dynCap M k n ≤
      (mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1).pScr +
      (mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1).scrSize := by
    dsimp only [mkInitDynHdr]; wr_omega
  have h2 := mkInitDynHdr_end (M := M) (k := k) (numColors := numColors) (φ := φ)
    (n := n) (pWitAcc := pAccOut) (hpComp1 := hpComp1)
  have h4 : hpComp1 + dynInitArraysWords M k numColors φ n ≤ b + dynInitSpace M k numColors φ n := by
    unfold dynInitSpace; dsimp only; wr_omega
  have h5 : dynCap M k n + dynCap M k n * (dynBagCap k * dynBagCap k) + 64 ≤
      dynOpsWsBound M k numColors φ n := by
    unfold dynOpsWsBound; dsimp only
    have : 0 ≤ 2 ^ numColors := Nat.zero_le _
    have : 0 ≤ 3 ^ dynBagCap k := Nat.zero_le _
    wr_omega
  dsimp only at h2 ⊢
  change 2 * dynCap M k n + dynCap M k n * dynBagCap k + _ + dynCap M k n + 64 < _
  wr_omega

theorem dynInit_reb_scr {M k numColors Q n pAccOut hpComp1 : ℕ} :
    let h := mkInitDynHdr M k numColors Q n pAccOut hpComp1
    dynShrinkScrWords M k n ≤ h.scrSize - dynScrZeroWords h := by
  change dynShrinkScrWords M k n ≤ dynInitScrSize M k n - 2 * (n + dynCap M k n)
  exact dynShrinkScrWords_le_dynInitScrSize_sub M k n

theorem dynInit_coreValid_of_out {M k numColors n pAccOut hpComp1 : ℕ}
    {φ : MSO2Formula numColors} {hL sL cL clSt witSt : List ℕ}
    (hM : 1 ≤ M)
    (h : DynHdr)
    (hh_eq : h = mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1)
    (hout : DynInitRebuildsOut k n φ h.cap hL sL cL clSt witSt) :
    let a : DynTDArrays :=
      { par := initParListFull h.cap n
        left := initLeftList h.cap n
        right := initRightList h.cap n
        bagLen := initBLList h.cap n
        bag := initBagFlat h.cap (dynBagCap k) n
        edges := List.replicate (h.cap * (dynBagCap k * dynBagCap k)) 0
        dep := initDepList h.cap n
        height := hL
        size := sL
        cmp := cL
        top := List.range n
        clState := clSt
        witState := witSt
        freeStack := initFreeList h.cap n }
    DynTDCoreValid M k φ h a (ColoredGraph.empty numColors n) (emptyHeapAT n) Fin.val := by
  intro a
  have hpar_m : h.ParamsMatch M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n :=
    hh_eq ▸ mkInitDynHdr_paramsMatch _ _ _ _ _ _ _
  have hmLive : h.mLive = max n 1 := by rw [hh_eq]; rfl
  have hroot : h.root = 0 := by rw [hh_eq]; rfl
  have hnFree : h.nFree = h.cap - max n 1 := by rw [hh_eq]; rfl
  obtain ⟨hH, hS, hC, hClL, hWitL, hStats, hCl, hWit⟩ := hout
  exact emptyHeapAT_coreValid_of_rebuilds hM hpar_m hmLive hroot hnFree
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hH hS hC hClL hWitL hStats hCl hWit

private theorem mkInitDynHdr_scalars_eq (b : ℕ) (d : DynHdrPtrsIn) :
    let dSc : DynHdrScalarsIn := ⟨d.M, d.k, d.numColors, d.Q, d.n⟩
    let h0 := mkInitDynHdr dSc.M dSc.k dSc.numColors dSc.Q dSc.n 0 0
    let h1 := mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1
    Assn.list b [h0.n, h0.k, h0.numColors, h0.ell_aut, h0.B, h0.cCl, h0.cap, h0.mLive, h0.root,
      h0.shrinkT, h0.heightL, h0.heightC, h0.Scl, h0.Swit, h0.Q] =
    Assn.list b [h1.n, h1.k, h1.numColors, h1.ell_aut, h1.B, h1.cCl, h1.cap, h1.mLive, h1.root,
      h1.shrinkT, h1.heightL, h1.heightC, h1.Scl, h1.Swit, h1.Q] := rfl

theorem mkInitDynHdr_fields (M k numColors Q n pAccOut hpComp1 : ℕ) :
    let h := mkInitDynHdr M k numColors Q n pAccOut hpComp1
    h.cap = dynCap M k n ∧ h.B = dynBagCap k ∧ h.mLive = max n 1 ∧
    h.pWitAcc = pAccOut ∧ h.scrSize = dynInitScrSize M k n :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end DynInitHelpers

/-! ## Section 4: Verification (`dynInitFinalize_meets` and `dynInit_meets`) -/

section DynInitMeets

/-- Bundled pure preconditions for `dynInitFinalizeSpec`, keeping `sep_step`'s side-condition
matching O(1) without scanning multiple `< 2 ^ ws` inequalities. -/
structure DynInitFinPre (ws : ℕ) (d : DynInitRebuildsIn) : Prop where
  hM : 1 ≤ d.M
  hpm : d.h.ParamsMatch d.M d.k d.numColors (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates d.n
  hmLive : d.h.mLive = max d.n 1
  hscr : dynShrinkScrWords d.M d.k d.n ≤ d.h.scrSize - dynScrZeroWords d.h
  hctx_ws : d.h.pWitCtx + (8 + d.n + treeAlphabetSize (dynEllAut d.k) (2 ^ d.numColors) 1 * 2 *
      (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates *
      (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates) +
      d.h.Swit + 2 ^ d.numColors + 3 ^ d.h.B +
      treeAlphabetSize (dynEllAut d.k) (2 ^ d.numColors) 1 * 2 *
      (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates *
      (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates + 64 < 2 ^ ws
  harr_ws : 2 * d.h.cap + d.h.cap * d.h.B + d.h.pFree + d.h.cap + 64 < 2 ^ ws
  hreb_ws : d.h.pScr + d.h.scrSize + dynOpsWsBound d.M d.k d.numColors d.φ d.n < 2 ^ ws

def dynInitFinalizeSpec (ws : ℕ) : Spec DynInitRebuildsIn where
  pre := fun d args =>
    ⨆ (b : ℕ) (pDeltaSrc : ℕ),
      let ell := dynEllAut d.k
      let A := witnessDTA ell d.numColors d.φ
      let σ := treeAlphabetSize ell (2 ^ d.numColors) 1
      let Q := A.numStates
      ⌜args = [b, A.init.1, pDeltaSrc] ∧ DynInitFinPre ws d⌝ *
      Assn.list b d.h.toList *
      initArrZeroBundle d.h d.n *
      initEdgStZeroBundle d.h d.k *
      Assn.list d.h.pClCtx (List.replicate 2 0) *
      Assn.list d.h.pWitCtx (List.replicate (8 + d.n + σ * 2 * Q * Q) 0) *
      Assn.list pDeltaSrc (encodeWitDelta A) *
      Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h)
  post := fun d args o =>
    ⨆ (b : ℕ) (pDeltaSrc : ℕ) (hL : List ℕ) (sL : List ℕ) (cL : List ℕ)
      (clSt : List ℕ) (witSt : List ℕ),
      let ell := dynEllAut d.k
      let A := witnessDTA ell d.numColors d.φ
      ⌜args = [b, A.init.1, pDeltaSrc] ∧ o = 0 ∧
        DynInitRebuildsOut d.k d.n d.φ d.h.cap hL sL cL clSt witSt⌝ *
      Assn.list b d.h.toList *
      initFinalizedBundle d.h d.k d.n d.φ hL sL cL clSt witSt *
      Assn.list pDeltaSrc (encodeWitDelta A) *
      Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h)

set_option maxHeartbeats 600000 in
theorem dynInitFinalize_meets {ws : ℕ} {prog : Program}
    {f initCtxP initArrP initRebP : ℕ} {Kpow Ktree Kstats Kcl Kwit : ℕ}
    (hp_proc : prog.procs[f]? = some (dynInitFinalize initCtxP initArrP initRebP))
    (hctx : Meets ws prog initCtxP ((dynInitCtxsSpec ws).withCost fun d _ =>
      let ell := dynEllAut d.k
      let B := dynBagCap d.k
      let Q := (witnessDTA ell d.numColors d.φ).numStates
      let σ := treeAlphabetSize ell (2 ^ d.numColors) 1
      Kpow * (2 * B + d.numColors + 3) + 17 * (σ * 2 * Q * Q) + 250))
    (harr : Meets ws prog initArrP ((dynInitEmptyArraysSpec ws).withCost fun d _ =>
      Ktree * (d.h.cap * d.h.B + d.n + 1) + Kstats * (d.h.cap + 1) + 54 * d.h.cap + 250))
    (hreb : Meets ws prog initRebP ((dynInitRunRebuildsSpec ws).withCost fun d _ =>
      let ell := dynEllAut d.k
      let cCl := leanSmallClosureC d.k
      let Q := (witnessDTA ell d.numColors d.φ).numStates
      let m := max d.n 1
      45 * m + Kcl * (m * (clEvalCost cCl ell + ell + 2) + 1) +
        Kwit * (m * (witEvalCost ell Q + ell + 2) + 1) + 250)) :
    Meets ws prog f ((dynInitFinalizeSpec ws).withCost fun d _ =>
      let ell := dynEllAut d.k
      let B := dynBagCap d.k
      let cCl := leanSmallClosureC d.k
      let Q := (witnessDTA ell d.numColors d.φ).numStates
      let σ := treeAlphabetSize ell (2 ^ d.numColors) 1
      let m := max d.n 1
      (Kpow * (2 * B + d.numColors + 3) + 17 * (σ * 2 * Q * Q) + 250) +
      (Ktree * (d.h.cap * d.h.B + d.n + 1) + Kstats * (d.h.cap + 1) + 54 * d.h.cap + 250) +
      (45 * m + Kcl * (m * (clEvalCost cCl ell + ell + 2) + 1) +
        Kwit * (m * (witEvalCost ell Q + ell + 2) + 1) + 250) + 60) := by
  sep_enter d with hPre
  sep_words
  rcases d with ⟨numColors, M, k, n, φ, h⟩
  dsimp only at hPre ⊢
  obtain ⟨hM, hpm, hmLive, hscr, hctx_ws, harr_ws, hreb_ws⟩ := hPre
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5 hwords_6 hwords_7 hwords_8
  have hB_eq : h.B = dynBagCap k := hpm.2.2.2.2.1
  sep_step from (⟨numColors, M, k, n, φ, h⟩ : DynInitCtxsIn)
  clear hctx hctx_ws
  sep_apply (dynInit_arrZero_unfold h n)
  sep_step from (⟨M, k, numColors, (witnessDTA (dynEllAut k) numColors φ).numStates, n, h⟩ : DynInitEmptyArrIn)
  clear harr harr_ws
  sep_apply (show Assn.list h.pBag (initBagFlat h.cap h.B n) =
      Assn.list h.pBag (initBagFlat h.cap (dynBagCap k) n) by rw [hB_eq])
  sep_apply (dynInit_edgSt_unfold h k)
  sep_step from (⟨numColors, M, k, n, φ, h⟩ : DynInitRebuildsIn) with hout
  clear hreb hscr hreb_ws
  sep_apply (initFinalizedBundle_eq h k n φ hL sL cL clSt witSt)
  sep_step

structure DynInitPhaseKeep {numColors : ℕ} (ws M k n hp S r pAccOut hpComp1 vEnd : ℕ)
    (φ : MSO2Formula numColors) (h : DynHdr) : Prop where
  hh_def : h = mkInitDynHdr M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates n pAccOut hpComp1
  hh_cap : h.cap = dynCap M k n
  hh_B : h.B = dynBagCap k
  hh_pWitAcc : h.pWitAcc = pAccOut
  hscr_eq : h.scrSize = dynInitScrSize M k n
  hh_ge : hp + 1 ≤ h.pScr + h.scrSize
  hh_end : h.pScr + h.scrSize ≤ hp + 1 + dynInitSpace M k numColors φ n
  hpk : h.PackedAt (hp + 1) (vEnd - (hp + 1))
  hgap2 : Assn.list (pAccOut + (witnessDTA (dynEllAut k) numColors φ).numStates)
      (encodeWitDelta (witnessDTA (dynEllAut k) numColors φ)) ≤
    Assn.block (h.pWitAcc + h.Q) (h.pPar - (h.pWitAcc + h.Q))
  hb_wsNeed : hp + 1 + dynWsNeed M k numColors φ n < 2 ^ ws
  hsp_le_S : dynInitSpace M k numColors φ n ≤ S
  hvEnd : vEnd = h.pScr + h.scrSize

/-- Bundled pure preconditions for `dynInitWriteHdrSpec`. -/
structure DynInitWriteHdrPre (ws : ℕ) (b : ℕ) (d : DynHdrPtrsIn) : Prop where
  hM : 1 ≤ d.M
  hQ : 1 ≤ d.Q
  hb_ws : b + 36 < 2 ^ ws
  hpAcc_ws : d.pWitAcc < 2 ^ ws
  hsc_ws : dynInitScrSize d.M d.k d.n + dynCap d.M d.k d.n + dynScl d.k + dynSwit d.k d.Q +
    leanHeightLimitLin d.M d.k d.n + leanHeightStepCLin d.M d.k d.n +
    leanRefinePotConst d.M d.k (leanSmallClosureC d.k) * 20 + dynBagCap d.k * dynBagCap d.k + 256 < 2 ^ ws
  hp1_ws : (mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1).pTop + 64 < 2 ^ ws
  hp2_ws : (mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1).pScr +
    (mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1).scrSize +
    2 ^ d.numColors + 3 ^ dynBagCap d.k +
    treeAlphabetSize (dynEllAut d.k) (2 ^ d.numColors) 1 * 2 * d.Q * d.Q + 64 < 2 ^ ws

def dynInitWriteHdrSpec (ws : ℕ) : Spec DynHdrPtrsIn where
  pre := fun d args =>
    ⨆ b : ℕ,
      ⌜args = [b, d.n, d.k, d.numColors, d.M, d.Q, d.pWitAcc, d.hpComp1] ∧
        DynInitWriteHdrPre ws b d⌝ *
      Assn.block b 15 * Assn.block (b + 15) 11 * Assn.block (b + 26) 10
  post := fun d args o =>
    ⨆ b : ℕ,
      let h := mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1
      ⌜args = [b, d.n, d.k, d.numColors, d.M, d.Q, d.pWitAcc, d.hpComp1] ∧
        o = h.pScr + h.scrSize⌝ *
      Assn.list b h.toList

private structure HdrScPre (ws b : ℕ) (d : DynHdrScalarsIn) : Prop where
  hM : 1 ≤ d.M
  hb : b + 36 < 2 ^ ws
  hsc : dynInitScrSize d.M d.k d.n + dynCap d.M d.k d.n + dynScl d.k + dynSwit d.k d.Q +
    leanHeightLimitLin d.M d.k d.n + leanHeightStepCLin d.M d.k d.n +
    leanRefinePotConst d.M d.k (leanSmallClosureC d.k) * 20 + dynBagCap d.k * dynBagCap d.k + 256 < 2 ^ ws

private structure HdrP1Pre (ws b : ℕ) (d : DynHdrPtrsIn) : Prop where
  hM : 1 ≤ d.M
  hb : b + 36 < 2 ^ ws
  hp1 : (mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1).pTop + 64 < 2 ^ ws

private structure HdrP2Pre (ws b : ℕ) (d : DynHdrPtrsIn) : Prop where
  hM : 1 ≤ d.M
  hQ : 1 ≤ d.Q
  hb : b + 36 < 2 ^ ws
  hpAcc : d.pWitAcc < 2 ^ ws
  hp2 : (mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1).pScr +
    (mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1).scrSize +
    2 ^ d.numColors + 3 ^ dynBagCap d.k +
    treeAlphabetSize (dynEllAut d.k) (2 ^ d.numColors) 1 * 2 * d.Q * d.Q + 64 < 2 ^ ws

structure CompWitPre (ws pF pOut hp : ℕ)
    (d : Σ numColors : ℕ, ℕ × MSO2Formula numColors × ℕ) : Prop where
  hws : hp + compileWitHeapNeed d.2.1 d.1 d.2.2.1 + d.2.2.2 +
    compileWitWsNeed d.2.1 d.1 d.2.2.1 < 2 ^ ws
  hpOut : pOut + 4 < 2 ^ ws
  hlen : d.2.2.1.encode.length + 16 < 2 ^ ws

private lemma wrap_hdrSc {ws : ℕ} {prog : Program} {f : ℕ} {C : DynHdrScalarsIn → ℕ}
    (h : Meets ws prog f ((dynWriteHdrScalarsSpec ws).withCost fun d _ => C d)) :
    Meets ws prog f (({
      pre := fun d args => ⨆ b : ℕ,
        ⌜args = [b, d.n, d.k, d.numColors, d.M, d.Q] ∧ HdrScPre ws b d⌝ * Assn.block b 15,
      post := (dynWriteHdrScalarsSpec ws).post } : Spec DynHdrScalarsIn).withCost fun d _ => C d) := by
  obtain ⟨body, hbody, htri⟩ := h
  refine ⟨body, hbody, fun d args => (htri d args).mono_pre fun ρ => ?_⟩
  simp only [Spec.withCost, dynWriteHdrScalarsSpec]
  refine mul_le_mul' le_rfl (mul_le_mul' (iSup_le fun b => le_trans ?_ (le_iSup _ b)) le_rfl)
  rw [Assn.pure_mul_le]; rintro ⟨hargs, hP⟩
  exact Assn.le_pure_mul ⟨hargs, hP.hM, hP.hb, hP.hsc⟩ le_rfl

private lemma wrap_hdrP1 {ws : ℕ} {prog : Program} {f : ℕ} {C : DynHdrPtrsIn → ℕ}
    (h : Meets ws prog f ((dynWriteHdrPtrs1Spec ws).withCost fun d _ => C d)) :
    Meets ws prog f (({
      pre := fun d args => ⨆ b : ℕ,
        let h0 := mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1
        ⌜args = [b, d.hpComp1] ∧ HdrP1Pre ws b d⌝ *
        Assn.list b [h0.n, h0.k, h0.numColors, h0.ell_aut, h0.B, h0.cCl, h0.cap, h0.mLive, h0.root,
          h0.shrinkT, h0.heightL, h0.heightC, h0.Scl, h0.Swit, h0.Q] *
        Assn.block (b + 15) 11,
      post := (dynWriteHdrPtrs1Spec ws).post } : Spec DynHdrPtrsIn).withCost fun d _ => C d) := by
  obtain ⟨body, hbody, htri⟩ := h
  refine ⟨body, hbody, fun d args => (htri d args).mono_pre fun ρ => ?_⟩
  simp only [Spec.withCost, dynWriteHdrPtrs1Spec]
  refine mul_le_mul' le_rfl (mul_le_mul' (iSup_le fun b => le_trans ?_ (le_iSup _ b)) le_rfl)
  simp only [mul_assoc]; rw [Assn.pure_mul_le]; rintro ⟨hargs, hP⟩
  exact Assn.le_pure_mul ⟨hargs, hP.hM, hP.hb, hP.hp1⟩ le_rfl

private lemma wrap_hdrP2 {ws : ℕ} {prog : Program} {f : ℕ} {C : DynHdrPtrsIn → ℕ}
    (h : Meets ws prog f ((dynWriteHdrPtrs2Spec ws).withCost fun d _ => C d)) :
    Meets ws prog f (({
      pre := fun d args => ⨆ b : ℕ,
        let h0 := mkInitDynHdr d.M d.k d.numColors d.Q d.n d.pWitAcc d.hpComp1
        ⌜args = [b, d.M, d.pWitAcc, dynInitScrSize d.M d.k d.n] ∧ HdrP2Pre ws b d⌝ *
        Assn.list b [h0.n, h0.k, h0.numColors, h0.ell_aut, h0.B, h0.cCl, h0.cap, h0.mLive, h0.root,
          h0.shrinkT, h0.heightL, h0.heightC, h0.Scl, h0.Swit, h0.Q,
          h0.pPar, h0.pLeft, h0.pRight, h0.pBagLen, h0.pBag, h0.pEdges,
          h0.pDep, h0.pHeight, h0.pSize, h0.pCmp, h0.pTop] *
        Assn.block (b + 26) 10,
      post := (dynWriteHdrPtrs2Spec ws).post } : Spec DynHdrPtrsIn).withCost fun d _ => C d) := by
  obtain ⟨body, hbody, htri⟩ := h
  refine ⟨body, hbody, fun d args => (htri d args).mono_pre fun ρ => ?_⟩
  simp only [Spec.withCost, dynWriteHdrPtrs2Spec]
  refine mul_le_mul' le_rfl (mul_le_mul' (iSup_le fun b => le_trans ?_ (le_iSup _ b)) le_rfl)
  simp only [mul_assoc]; rw [Assn.pure_mul_le]; rintro ⟨hargs, hP⟩
  exact Assn.le_pure_mul ⟨hargs, hP.hM, hP.hQ, hP.hb, hP.hpAcc,
    by simpa only [Nat.mul_assoc] using hP.hp2⟩ le_rfl

lemma wrap_compWit {ws : ℕ} {prog : Program} {f : ℕ}
    {C : (Σ numColors : ℕ, ℕ × MSO2Formula numColors × ℕ) → ℕ}
    (h : Meets ws prog f ((compileWitnessDTASpec ws).withCost fun d _ => C d)) :
    Meets ws prog f (({
      pre := fun d args => ⨆ (pF : ℕ) (pOut : ℕ) (hp : ℕ),
        ⌜args = [pF, d.2.2.1.encode.length, pOut, d.2.1, d.1, hp] ∧ CompWitPre ws pF pOut hp d⌝ *
        Assn.list pF d.2.2.1.encode *
        Assn.block pOut 4 *
        Assn.free hp (compileWitHeapNeed d.2.1 d.1 d.2.2.1 + d.2.2.2),
      post := (compileWitnessDTASpec ws).post } :
      Spec (Σ numColors : ℕ, ℕ × MSO2Formula numColors × ℕ)).withCost fun d _ => C d) := by
  obtain ⟨body, hbody, htri⟩ := h
  refine ⟨body, hbody, fun ⟨nc, ℓ, φ, r⟩ args => (htri ⟨nc, ℓ, φ, r⟩ args).mono_pre fun ρ => ?_⟩
  simp only [Spec.withCost, compileWitnessDTASpec]
  refine mul_le_mul' le_rfl (mul_le_mul' (iSup_le fun pF => le_trans ?_ (le_iSup _ pF)) le_rfl)
  refine iSup_le fun pOut => le_trans ?_ (le_iSup _ pOut)
  refine iSup_le fun hp => le_trans ?_ (le_iSup _ hp)
  simp only [mul_assoc]; rw [Assn.pure_mul_le]; rintro ⟨hargs, hP⟩
  exact Assn.le_pure_mul ⟨hargs, hP.hws, hP.hpOut, hP.hlen⟩ le_rfl

set_option maxHeartbeats 400000 in
theorem dynInitWriteHdr_meets {ws : ℕ} {prog : Program}
    {f hdrScP hdrP1P hdrP2P : ℕ}
    {Kpow Klog Kseq Kpot Ksh : ℕ} {Kref : ℕ → ℕ}
    (hp_proc : prog.procs[f]? = some (dynInitWriteHdr hdrScP hdrP1P hdrP2P))
    (hhdrSc : Meets ws prog hdrScP
      ((dynWriteHdrScalarsSpec ws).withCost fun d _ =>
        dynWriteHdrScalarsCost Kpow Klog Kseq Kpot Ksh Kref d))
    (hhdrP1 : Meets ws prog hdrP1P ((dynWriteHdrPtrs1Spec ws).withCost fun _ _ => 140))
    (hhdrP2 : Meets ws prog hdrP2P ((dynWriteHdrPtrs2Spec ws).withCost fun d _ =>
      Kpow * (d.numColors + dynBagCap d.k + 2) + 220)) :
    Meets ws prog f ((dynInitWriteHdrSpec ws).withCost fun d _ =>
      dynWriteHdrScalarsCost Kpow Klog Kseq Kpot Ksh Kref ⟨d.M, d.k, d.numColors, d.Q, d.n⟩ +
        140 + (Kpow * (d.numColors + dynBagCap d.k + 2) + 220) + 60) := by
  have hsc' := wrap_hdrSc hhdrSc
  have hp1' := wrap_hdrP1 hhdrP1
  have hp2' := wrap_hdrP2 hhdrP2
  clear hhdrSc hhdrP1 hhdrP2
  sep_enter d with hPre
  sep_words
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5
  let dSc : DynHdrScalarsIn := ⟨d.M, d.k, d.numColors, d.Q, d.n⟩
  have h1 : HdrScPre ws b dSc := ⟨hPre.hM, hPre.hb_ws, hPre.hsc_ws⟩
  sep_step from dSc
  clear hsc' h1
  sep_apply (mkInitDynHdr_scalars_eq b d)
  have h2 : HdrP1Pre ws b d := ⟨hPre.hM, hPre.hb_ws, hPre.hp1_ws⟩
  sep_step from d
  clear hp1' h2
  have h3 : HdrP2Pre ws b d := ⟨hPre.hM, hPre.hQ, hPre.hb_ws, hPre.hpAcc_ws, hPre.hp2_ws⟩
  sep_step from d
  clear hp2' h3
  sep_step
  dsimp only [dSc]
  push_cast
  wr_linarith only []

theorem dHdr_Q_eq {numColors : ℕ} (M k n pAccOut hpComp1 : ℕ) (φ : MSO2Formula numColors) :
    let dHdr : DynHdrPtrsIn := ⟨M, k, numColors, (witnessDTA (dynEllAut k) numColors φ).numStates,
      n, pAccOut, hpComp1⟩
    (witnessDTA (dynEllAut k) numColors φ).numStates = dHdr.Q := rfl


end DynInitMeets

end MinorDecomp.Dyn
