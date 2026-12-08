/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunOutFootprint
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostFacts
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Facts for Stage (e) of the Handle Run (`BandAlgoLetterHandleRunHostMainFacts`)

Stage (e) (`lhRunHost`) of the handle letter program runs in space `lhRunHostSpace idx st` and
time `lhRunHostCost idx st`, both linear in `lhRunHostSize idx st`
(`Nest/BandAlgoLetterHandleRunHostSpec.lean`). The run `bandLetterHandleRun` gives the stage
exactly this space (`lhRunMainHostSpec`), so it must show that both budgets fit in its own
budget. This file proves that, as pure lemmas with plain hypotheses.

The size `lhRunHostSize idx st` adds up lengths of the outputs of Stages (a)–(d). The outputs of
Stages (a)–(c) appear in `lhRunSphereSize idx st`, and those of Stage (d) in
`lhRunSphTabsSize idx st` (`lhRunHostSize_le_sph`). The run bounds the first by the Stage (d)
budget `lhRunSphereSpace idx st` (a multiple of it), and the second by the footprint of the
Stage (d) tables (`lhRunSphere_bound`). So `lhRunHostSize idx st` is at most twice the Stage (d)
budget, and `lhRunHost_budget_of_bounds` follows.

- `lhRunHostSize_pos`, `lhRunHostSize_le_sph`: the size is positive, and at most
  `lhRunSphereSize idx st + lhRunSphTabsSize idx st`.
- `lhRunHostSpace_le`, `lhRunHostCost_le`: the space is at most `4000` times the size, and the
  time at most `200000` times the size.
- `lhRunHostCapC_computable`, `lhRunHost_budget_of_bounds`: both budgets are at most
  `lemma107Cost (lhRunHostCapC C_strip) idx`.
- `LhRunHostCtx.pre_of_main`: the pre `LhRunHostCtx.Pre` of the stage spec `lhRunHostSpec`
  (`Nest/BandAlgoLetterHandleRunHostSpec.lean`) follows from the pure part of the pre of
  `lhRunMainHostSpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet

/-- The Stage (e) size is positive, since its last term is `1`. -/
public theorem lhRunHostSize_pos (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    1 ≤ lhRunHostSize idx st := by
  unfold lhRunHostSize
  dsimp only
  wr_omega

/-- **The Stage (e) size splits into Stage (a)–(c) and Stage (d) parts.** Each term of
`lhRunHostSize idx st` is a term of `lhRunSphereSize idx st` (map sizes of the refined maps, the
cells of the annulus and of both rectangles, and the inner lists `inX`, `inY` of both
rectangles) or of `lhRunSphTabsSize idx st` (the sphere map, its cells, the boundaries, the rotated
hole, the chord pieces and the top trace). -/
public theorem lhRunHostSize_le_sph (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    lhRunHostSize idx st ≤ lhRunSphereSize idx st + lhRunSphTabsSize idx st := by
  unfold lhRunHostSize lhRunSphereSize lhRunSphTabsSize
  dsimp only [lhRcD]
  wr_omega

/-- The Stage (e) space is at most `4000` times the size: `16 + 3203 * S ≤ 4000 * S` since
`1 ≤ S` (`lhRunHostSize_pos`). -/
public theorem lhRunHostSpace_le (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    lhRunHostSpace idx st ≤ 4000 * lhRunHostSize idx st := by
  have h1 := lhRunHostSize_pos idx st
  unfold lhRunHostSpace
  wr_omega

/-- The Stage (e) time is at most `200000` times the size. -/
public theorem lhRunHostCost_le (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    lhRunHostCost idx st ≤ 200000 * lhRunHostSize idx st := by
  unfold lhRunHostCost
  wr_omega

/-- Computability of `lhRunHostCapC C_strip` from `Computable C_strip`. -/
public theorem lhRunHostCapC_computable {C_strip : ℕ → ℕ}
    (hCstrip : Computable C_strip) : Computable (lhRunHostCapC C_strip) := by
  unfold lhRunHostCapC
  exact Primrec.nat_mul.to_comp.comp (Computable.const 400000)
    (lhRunSphereCapC_computable hCstrip)

/-- `lemma107Cost` of `lhRunHostCapC C_strip` is `400000` times that of the Stage (d) factor. -/
private theorem lhRunHostCapC_cost (C_strip : ℕ → ℕ) (idx : Lemma107Idx) :
    lemma107Cost (lhRunHostCapC C_strip) idx =
      400000 * lemma107Cost (lhRunSphereCapC C_strip) idx := by
  unfold lemma107Cost lhRunHostCapC
  ring

/-- **Budget of Stage (e).** Assume the Stage (d) tables fit in the Stage (d) budget (`hTabs`,
the footprint given by `lhRunSphere_bound`), and the Stage (d) budget is at most
`lemma107Cost (lhRunSphereCapC C_strip) idx` (`hSph`, given by `lhRunSphere_budget_of_bounds`).
Then the space and the time of Stage (e) are at most `lemma107Cost (lhRunHostCapC C_strip) idx`.

Write `L` for `lemma107Cost (lhRunSphereCapC C_strip) idx`. The Stage (d) budget is a positive
multiple of `lhRunSphereSize idx st`, so `lhRunSphereSize idx st ≤ L`. With `hTabs`, `hSph` and
`lhRunHostSize_le_sph`, the size is at most `2 * L`. Then the space is at most `8000 * L` and the
time at most `400000 * L` (`lhRunHostSpace_le`, `lhRunHostCost_le`). -/
public theorem lhRunHost_budget_of_bounds {C_strip : ℕ → ℕ}
    (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (hTabs : lhRunSphTabsSize idx st ≤ lhRunSphereSpace idx st)
    (hSph : lhRunSphereSpace idx st ≤ lemma107Cost (lhRunSphereCapC C_strip) idx) :
    lhRunHostSpace idx st ≤ lemma107Cost (lhRunHostCapC C_strip) idx ∧
    lhRunHostCost idx st ≤ lemma107Cost (lhRunHostCapC C_strip) idx := by
  have hSz : lhRunSphereSize idx st ≤ lhRunSphereSpace idx st := by
    unfold lhRunSphereSpace
    exact Nat.le_mul_of_pos_left _ (by wr_omega)
  have hS : lhRunHostSize idx st ≤ 2 * lemma107Cost (lhRunSphereCapC C_strip) idx := by
    have := lhRunHostSize_le_sph idx st
    wr_omega
  have hSp := lhRunHostSpace_le idx st
  have hCo := lhRunHostCost_le idx st
  rw [lhRunHostCapC_cost]
  constructor <;> wr_omega

/-- **The facts of Stage (e) from the pre of the run.** The pure part of the pre of
`lhRunMainHostSpec` gives `LhRunHostCtx.Pre`: the stage facts `LhRunHostFacts` come from
`lhRunHostFacts_of_pre` (which uses that the letter is a handle, the pre of Lemma 10.7 and the
post of the strip stage), the pointer fits are hypotheses of the run's pre, and the heap fit
drops the `rem` free words that follow the stage block. -/
public theorem LhRunHostCtx.pre_of_main {w rem : ℕ} (c : LhRunHostCtx)
    (hℓ : c.idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD c.idx)
    (hst : lhRunStripPost c.idx c.st)
    (hCrop : c.ptCrop.Fits c.idx w)
    (hRc0 : c.pr0.Fits c.idx.S.graph (lhRcD c.idx c.st 0) w)
    (hRc1 : c.pr1.Fits c.idx.S.graph (lhRcD c.idx c.st 1) w)
    (hRef : c.ptRef.Fits c.idx (letterHandleCropDet c.idx) (lhRcD c.idx c.st) w)
    (hSp : c.ptSp.Fits c.idx (letterHandleCropDet c.idx) (lhRcD c.idx c.st)
      (letterRefineDet (letterHandleCropDet c.idx).ring.M_out
        (letterHandleCropDet c.idx).ring.outerCells)
      (fun φ => letterRefineDet (lhRcD c.idx c.st φ).M_rect (lhRcD c.idx c.st φ).rectCells) w)
    (hHeap : c.hp + lhRunHostSpace c.idx c.st + rem < 2 ^ w) :
    c.Pre w where
  hFacts := lhRunHostFacts_of_pre c.idx hℓ hpre hst
  hCrop := hCrop
  hRc0 := hRc0
  hRc1 := hRc1
  hRef := hRef
  hSp := hSp
  hHeap := by wr_omega

end MinorDecomp
