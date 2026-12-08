/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereLvlSegsB
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Per-Level 4-Segment Path Builder Wrapper (`BandAlgoLetterCrossRunSphereLvlSegs`)

Composes `lcRunSphereLvlSegsA` and `lcRunSphereLvlSegsB` into the 2-call wrapper
`lcRunSphereLvlSegs` (Stage (d), Call 21b): builds `[midA, arcG.reverse, midB, arcW]` in CSR
format inside `pSegBuf` (`18 * S + 15` words) in `O(S + 1)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Program and Specification -/

@[expose] public section

/-- Build `[midA, arcG.reverse, midB, arcW]` in CSR format inside `pSegBuf`, returning
`|midA.edges| + |arcG.edges| + |midB.edges| + |arcW.edges|`
(2 calls: `segsAP`, `segsBP`). -/
wram_def lcRunSphereLvlSegs (segsAP segsBP : ℕ)
    (pCyl, pCropDesc, pRectDesc, pPrepBuf, s, K, r, n, nG, mG, S, i, pCutOut, pSegBuf) {
  t := segsAP(pCyl, pCropDesc, pRectDesc, pPrepBuf, s, K, r, n, nG, mG, S, i, pCutOut, pSegBuf)
  ret := segsBP(pCyl, pCropDesc, pRectDesc, pPrepBuf, s, K, r, n, nG, mG, S, i, pCutOut, pSegBuf)
  return ret
}

/-- Explicit linear cost of `lcRunSphereLvlSegs`: `O(S + 1)`. -/
def lcRunSphereLvlSegsCost (S : ℕ) : ℕ := 3700 * S + 2700

/-- Specification of `lcRunSphereLvlSegs`. -/
def lcRunSphereLvlSegsSpec (w : ℕ) : Spec LcRunLvlSegsInput where
  pre := fun u args =>
    ⨆ (pCyl : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pPrepBuf : ℕ) (pCutOut : ℕ) (pSegBuf : ℕ),
      ⌜args = [pCyl, pCropDesc, pRectDesc, pPrepBuf, u.s, u.K, u.r, u.n, u.nG, u.mG, u.S, u.i,
          pCutOut, pSegBuf] ∧
        LcRunLvlSegsPre w u pCyl pCropDesc pRectDesc pPrepBuf pCutOut pSegBuf⌝ *
      lcRunLvlSegsRO u pCyl pCropDesc pRectDesc pPrepBuf pCutOut *
      Assn.free pSegBuf (lcRunLvlSegsSpace u.S)
  post := fun u args ret =>
    ⨆ (pCyl : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pPrepBuf : ℕ) (pCutOut : ℕ) (pSegBuf : ℕ),
      ⌜args = [pCyl, pCropDesc, pRectDesc, pPrepBuf, u.s, u.K, u.r, u.n, u.nG, u.mG, u.S, u.i,
          pCutOut, pSegBuf] ∧
        ret = (gluePathsToCycle u.segs).edges.length⌝ *
      lcRunLvlSegsRO u pCyl pCropDesc pRectDesc pPrepBuf pCutOut *
      lcRunLvlSegsOut u pSegBuf

end

/-! ## 2. Proof of `lcRunSphereLvlSegs_meets` -/

attribute [local irreducible] lcRunLvlSegsRO lcRunLvlSegsMidOut lcRunLvlSegsOut

public theorem lcRunSphereLvlSegs_meets {w : ℕ} {p : Program}
    {fn segsAP segsBP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereLvlSegs segsAP segsBP))
    (hA : Meets w p segsAP ((lcRunSphereLvlSegsASpec w).withCost fun x _ => lcRunSphereLvlSegsACost x.S))
    (hB : Meets w p segsBP ((lcRunSphereLvlSegsBSpec w).withCost fun x _ => lcRunSphereLvlSegsBCost x.S)) :
    Meets w p fn ((lcRunSphereLvlSegsSpec w).withCost fun u _ => lcRunSphereLvlSegsCost u.S) := by
  sep_enter u with hPre
  dsimp only [lcRunSphereLvlSegsCost]
  sep_step from u
  sep_step from u
  dsimp only [lcRunSphereLvlSegsACost, lcRunSphereLvlSegsBCost]
  sep_step

end MinorDecomp
