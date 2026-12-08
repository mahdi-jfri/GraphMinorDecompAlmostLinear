/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoCropProcs
public import MinorDecomp.Nest.BandAlgoGlueOuter
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: hole masks and compacted lists

The band programs (`bandLetterCrossRun`, `bandLetterHandleRun`) build the hole vertex and edge
masks `holeVMask = orMasks n coreVTop voutMask`, `holeEMask = orMasks m coreETop eoutMask` and
their ascending compacted lists `Vh = ascCompactList n holeVMask`,
`Eh = ascCompactList m holeEMask` (`letterCrossOutDet`, `letterCrossDet`, `letterHandleOutDet`,
`letterHandleDet`).

1. `lcOrMasks`: pointwise Boolean OR of two masks of length `N`, writing `orMasks N m1 m2` in
   `O(N + 1)` time.
2. `lcBuildHoleLists`: computes `holeVMask`, `holeEMask`, `Vh`, and `Eh` via `lcOrMasks` and
   `cropAscCompact`, writing `[Vh.length, Eh.length]` to a two-word metadata buffer, in
   `O(n + m + 1)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## 1. `lcOrMasks`: pointwise OR of two masks -/

public section

theorem orMasks_eq_tab (N : ℕ) (m1 m2 : List ℕ) :
    orMasks N m1 m2 =
      tab N (fun i => if (m1.getD i 0 != 0) || (m2.getD i 0 != 0) then 1 else 0) := rfl

end

@[expose] public section

/-- Write `orMasks N m1 m2` to `pOut` from the two masks of length `N` at `pA` and `pB`. -/
wram_def lcOrMasks (pA, pB, N, pOut) {
  for i in 0 .. N {
    a := mem[pA + i]
    b := mem[pB + i]
    if a == 0 {
      if b == 0 {
        mem[pOut + i] := 0
      } else {
        mem[pOut + i] := 1
      }
    } else {
      mem[pOut + i] := 1
    }
  }
  return 0
}

/-- Specification of `lcOrMasks`: reads `m1`, `m2` of length `N` and writes `orMasks N m1 m2`. -/
def lcOrMasksSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (N, m1, m2) args =>
    ⨆ (pA : ℕ) (pB : ℕ) (pOut : ℕ),
      ⌜args = [pA, pB, N, pOut] ∧ m1.length = N ∧ m2.length = N ∧
        pA + N < 2 ^ w ∧ pB + N < 2 ^ w ∧ pOut + N < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pA m1 * Assn.list pB m2 * Assn.free pOut N
  post := fun (N, m1, m2) args ret =>
    ⨆ (pA : ℕ) (pB : ℕ) (pOut : ℕ),
      ⌜args = [pA, pB, N, pOut] ∧ ret = 0⌝ *
      Assn.list pA m1 * Assn.list pB m2 * Assn.list pOut (orMasks N m1 m2)

/-- Cost of `lcOrMasks`: `O(N + 1)`. -/
def lcOrMasksCost (N : ℕ) : ℕ := 60 * N + 25

end

set_option maxHeartbeats 400000 in
public theorem lcOrMasks_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcOrMasks) :
    Meets w p fn ((lcOrMasksSpec w).withCost fun x _ => lcOrMasksCost x.1) := by
  sep_enter ⟨N, m1, m2⟩ with hm1 hm2 hpA hpB hpOut hw1
  dsimp only [lcOrMasksCost]
  let f : ℕ → ℕ := fun i => if (m1.getD i 0 != 0) || (m2.getD i 0 != 0) then 1 else 0
  sep_apply (show Assn.free pOut N = Assn.list pOut (glueTabPref N 0 f) by
    rw [glueTabPref_zero]; rfl)
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pA, pB, N, pOut, i, st.1, st.2], i ≤ N, 45 * (N - i) + 4,
     [Assn.list pA m1, Assn.list pB m2, Assn.list pOut (glueTabPref N i f)]⟩) with ⟨a0, b0⟩
  · have hi : i < N := by wr_omega
    have hL := glueTabPref_length f (le_of_lt hi)
    have h1 : m1[i]'(by wr_omega) = m1.getD i 0 := (List.getD_eq_getElem m1 0 (by wr_omega)).symm
    have h2 : m2[i]'(by wr_omega) = m2.getD i 0 := (List.getD_eq_getElem m2 0 (by wr_omega)).symm
    sep_step
    sep_step
    sep_step
    · sep_step
      · have hfi : 0 = f i := by dsimp only [f]; rw [← h1, ← h2]; simp [hcond, hcond_1]
        sep_step
        rw [glueTabPref_set_of f hi hfi]
      · have hfi : 1 = f i := by dsimp only [f]; rw [← h1, ← h2]; simp [hcond, hcond_1]
        sep_step
        rw [glueTabPref_set_of f hi hfi]
    · have hfi : 1 = f i := by dsimp only [f]; rw [← h1, ← h2]; simp [hcond]
      sep_step
      rw [glueTabPref_set_of f hi hfi]
  · rw [glueTabPref_self N f, ← orMasks_eq_tab]
    sep_run

/-! ## 2. `lcBuildHoleLists`: hole masks and compacted vertex/edge lists -/

@[expose] public section

/-- Build `holeVMask = orMasks n coreV voutV`, `holeEMask = orMasks m coreE voutE`, and their
ascending compacted lists `Vh`, `Eh`. Writes `[Vh.length, Eh.length]` at `pLens` and returns `0`. -/
wram_def lcBuildHoleLists (orMasksP ascCompactP : ℕ)
    (n, m, pCoreV, pVout, pCoreE, pEout, pHoleV, pHoleE, pVh, pVInv, pEh, pEInv, pLens) {
  r := orMasksP(pCoreV, pVout, n, pHoleV)
  r := orMasksP(pCoreE, pEout, m, pHoleE)
  lenV := ascCompactP(pHoleV, n, pVh, pVInv)
  lenE := ascCompactP(pHoleE, m, pEh, pEInv)
  mem[pLens + 0] := lenV
  mem[pLens + 1] := lenE
  return 0
}

/-- Input of `lcBuildHoleLists`: vertex/edge counts and the four source masks. -/
structure HoleListsInput where
  n : ℕ
  m : ℕ
  coreVTop : List ℕ
  voutMask : List ℕ
  coreETop : List ℕ
  eoutMask : List ℕ

/-- Specification of `lcBuildHoleLists`: writes `holeVMask`, `holeEMask`, `Vh`, `Eh`, their
inverse tables, and `[Vh.length, Eh.length]` at `pLens`. -/
def lcBuildHoleListsSpec (w : ℕ) : Spec HoleListsInput where
  pre := fun x args =>
    ⨆ (pCoreV : ℕ) (pVout : ℕ) (pCoreE : ℕ) (pEout : ℕ)
      (pHoleV : ℕ) (pHoleE : ℕ) (pVh : ℕ) (pVInv : ℕ) (pEh : ℕ) (pEInv : ℕ) (pLens : ℕ),
      ⌜args = [x.n, x.m, pCoreV, pVout, pCoreE, pEout, pHoleV, pHoleE, pVh, pVInv, pEh, pEInv,
          pLens] ∧
        x.coreVTop.length = x.n ∧ x.voutMask.length = x.n ∧
        x.coreETop.length = x.m ∧ x.eoutMask.length = x.m ∧
        pCoreV + x.n < 2 ^ w ∧ pVout + x.n < 2 ^ w ∧
        pCoreE + x.m < 2 ^ w ∧ pEout + x.m < 2 ^ w ∧
        pHoleV + x.n < 2 ^ w ∧ pHoleE + x.m < 2 ^ w ∧
        pVh + x.n < 2 ^ w ∧ pVInv + x.n < 2 ^ w ∧
        pEh + x.m < 2 ^ w ∧ pEInv + x.m < 2 ^ w ∧
        pLens + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pCoreV x.coreVTop * Assn.list pVout x.voutMask *
      Assn.list pCoreE x.coreETop * Assn.list pEout x.eoutMask *
      Assn.free pHoleV x.n * Assn.free pHoleE x.m *
      Assn.free pVh x.n * Assn.free pVInv x.n *
      Assn.free pEh x.m * Assn.free pEInv x.m *
      Assn.free pLens 2
  post := fun x args ret =>
    let holeVMask := orMasks x.n x.coreVTop x.voutMask
    let holeEMask := orMasks x.m x.coreETop x.eoutMask
    let Vh := ascCompactList x.n holeVMask
    let Eh := ascCompactList x.m holeEMask
    ⨆ (pCoreV : ℕ) (pVout : ℕ) (pCoreE : ℕ) (pEout : ℕ)
      (pHoleV : ℕ) (pHoleE : ℕ) (pVh : ℕ) (pVInv : ℕ) (pEh : ℕ) (pEInv : ℕ) (pLens : ℕ)
      (vInv : List ℕ) (eInv : List ℕ),
      ⌜args = [x.n, x.m, pCoreV, pVout, pCoreE, pEout, pHoleV, pHoleE, pVh, pVInv, pEh, pEInv,
          pLens] ∧ ret = 0 ∧
        vInv.length = x.n ∧
        (∀ i < x.n, holeVMask.getD i 0 ≠ 0 → vInv.getD i 0 = Vh.idxOf i) ∧
        eInv.length = x.m ∧
        (∀ i < x.m, holeEMask.getD i 0 ≠ 0 → eInv.getD i 0 = Eh.idxOf i)⌝ *
      Assn.list pCoreV x.coreVTop * Assn.list pVout x.voutMask *
      Assn.list pCoreE x.coreETop * Assn.list pEout x.eoutMask *
      Assn.list pHoleV holeVMask * Assn.list pHoleE holeEMask *
      Assn.list pVh Vh * Assn.free (pVh + Vh.length) (x.n - Vh.length) *
      Assn.list pVInv vInv *
      Assn.list pEh Eh * Assn.free (pEh + Eh.length) (x.m - Eh.length) *
      Assn.list pEInv eInv *
      Assn.list pLens [Vh.length, Eh.length]

/-- Cost of `lcBuildHoleLists`: `O(n + m + 1)`. -/
def lcBuildHoleListsCost (n m : ℕ) : ℕ := 210 * n + 210 * m + 250

end

set_option maxHeartbeats 600000 in
public theorem lcBuildHoleLists_meets {w : ℕ} {p : Program} {fn orMasksP ascCompactP : ℕ}
    (hp : p.procs[fn]? = some (lcBuildHoleLists orMasksP ascCompactP))
    (hor : Meets w p orMasksP ((lcOrMasksSpec w).withCost fun x _ => lcOrMasksCost x.1))
    (hcmp : Meets w p ascCompactP ((cropAscCompactSpec w).withCost fun x _ => cropAscCompactCost x.1)) :
    Meets w p fn ((lcBuildHoleListsSpec w).withCost fun x _ => lcBuildHoleListsCost x.n x.m) := by
  sep_enter x with hcvL hvoL hceL heoL hpCV hpVO hpCE hpEO hpHV hpHE hpVh hpVI hpEh hpEI hpL hw1
  rcases x with ⟨n, m, coreV, voutV, coreE, voutE⟩
  dsimp only [lcBuildHoleListsCost] at *
  sep_step from (n, coreV, voutV)
  sep_step from (m, coreE, voutE)
  have hHVlen : (orMasks n coreV voutV).length = n := orMasks_length n coreV voutV
  have hHElen : (orMasks m coreE voutE).length = m := orMasks_length m coreE voutE
  sep_step from (n, orMasks n coreV voutV) with hlenV hVIlen hVIget
  rename' inv => vInv
  sep_step from (m, orMasks m coreE voutE) with hlenE hEIlen hEIget
  rename' inv => eInv
  sep_apply (show Assn.free pLens 2 = Assn.list pLens [0, 0] from rfl)
  sep_step
  sep_step
  dsimp only [List.set]
  sep_step
  · dsimp only [lcOrMasksCost, cropAscCompactCost]; wr_omega

end MinorDecomp
