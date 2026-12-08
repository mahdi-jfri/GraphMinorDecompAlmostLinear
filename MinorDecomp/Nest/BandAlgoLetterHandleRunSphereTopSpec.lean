/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereMainFacts
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): The Entry `lhRunSphere` and Its Stage Spec

Stage (d) of the handle program builds the pasted sphere, its cells and its level cycles from
the tables of stages (a) to (c). The work is done by eight sub-procedures with published specs
(`BandAlgoLetterHandleRunSphereSpecs.lean`, `…LevelSpecs.lean`, `…Base1.lean`). This file gives
the procedures that call them, and the spec they meet.

## Layout

At entry, `hp` is the start of the free words. The first 199 words hold fixed buffers:
the 66-word descriptor at `hp`, the 32-word summary of the chords at `hp + 66`, the outputs of
the skeleton (4 words at `hp + 98`), of the unpacking (6 words at `hp + 102`), the source cell
descriptors (37 words at `hp + 108`), the output of the cells (4 words at `hp + 145`), the input of
the level loop (33 words at `hp + 149`) and its output (17 words at `hp + 182`). The calls carve
their tables from `hp + 199` on.

## Procedures

To keep each procedure at a few calls, the eight calls are split in two.
- `lhRunSphere` (the entry, called by the run) calls `lhRunBuildChordPieces`,
  `lhRunSphereSkelPaste`, `lhRunSphereUnpack`, `lhRunSphPackSrcs` and then `lhRunSphereBack`.
  Between the calls it reads the arguments of the next call from the buffers.
- `lhRunSphereBack` calls `lhRunSphereCells`, `lhRunSphPackLvlIn`, `lhRunSphereLevels` and
  `lhRunSphereWriteDesc`.

## The spec

`lhRunSphereSpec w` has the same arguments, ghost values (`idx`, `st` and the pointer records of
stages (a) to (c)), tables and postcondition as the run's form `lhRunMainSphereSpec w`
(`BandAlgoLetterHandleRunMainAux.lean`). Its precondition adds one pure fact,
`LhRunSphereNeeds`. It holds what the sub-procedures need beyond the run's precondition: the
precondition bundles of the skeleton, the cells and the level loop for every value the earlier
calls may return, the bounds of the output pointers, and the two size bounds
`lhRunSphTopSpace ≤ lhRunSphereSpace` and `lhRunSphTopCost ≤ lhRunSphereCost`. The inputs of the
sub-procedures are the builders of `BandAlgoLetterHandleRunSphereMainFacts.lean`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. The procedures -/

/-- The entry of stage (d). It builds the chords, the skeleton and the pasted sphere, unpacks
the sphere's map, packs the source cell descriptors, and calls `lhRunSphereBack` for the rest.
It returns the new end of the used words. -/
wram_def lhRunSphere (chordP skelP unpackP packSrcsP backP : ℕ)
    (pVal, n, cylPtr, pCrop, pRect0, pRect1, pRefA, pRefR0, pRefR1, hp) {
  pMeta := hp + 66
  pSkelOut := hp + 98
  pUnpackOut := hp + 102
  hp2 := chordP(cylPtr, pCrop, pRect0, pRect1, pRefA, pRefR0, pRefR1, hp + 199, pMeta)
  flatLen := mem[pMeta + 12]
  pXs := mem[pMeta + 25]
  pCorners := mem[pMeta + 26]
  pOffs := mem[pMeta + 27]
  pFlat := mem[pMeta + 28]
  pPieces := mem[pMeta + 29]
  pOtns := mem[pMeta + 31]
  srcFA := mem[pRefA]
  srcFR0 := mem[pRefR0]
  srcFR1 := mem[pRefR1]
  hp3 := skelP(pCorners, pOffs, pFlat, flatLen, pPieces, pXs, pOtns, srcFA, srcFR0, srcFR1,
    hp2, pSkelOut)
  pSphEnc := mem[pSkelOut]
  F := mem[pSphEnc]
  nV := mem[pCrop + 4]
  hp4 := unpackP(pSphEnc, F, nV, hp3, pUnpackOut)
  d0 := packSrcsP(pCrop, pRect0, pRect1, pRefA, pRefR0, pRefR1, hp + 108)
  hp6 := backP(n, cylPtr, pCrop, pRect0, pRect1, hp, hp4)
  return hp6
}

/-- The second half of stage (d). It collects the cells of the sphere, packs the input of the
level loop, runs the level loop, and writes the 66-word descriptor at `hp`. Here `hp4` is the
end of the tables of the unpacked sphere map. It returns the new end of the used words. -/
wram_def lhRunSphereBack (cellsP packLvlInP levelsP writeDescP : ℕ)
    (n, cylPtr, pCrop, pRect0, pRect1, hp, hp4) {
  pMeta := hp + 66
  pSkelOut := hp + 98
  pUnpackOut := hp + 102
  pSrcs := hp + 108
  pCellsOut := hp + 145
  pLvlIn := hp + 149
  pLvlOut := hp + 182
  pSides := mem[pMeta + 30]
  pLifted := mem[pSkelOut + 3]
  capN := mem[pSrcs + 33]
  capP := mem[pSrcs + 34]
  capV := mem[pSrcs + 35]
  capE := mem[pSrcs + 36]
  mG := mem[pCrop + 5]
  hp5 := cellsP(pSrcs, pSrcs + 11, pSrcs + 22, pSides, pLifted, capN, capP, capV, capE, mG,
    hp4, pCellsOut)
  d1 := packLvlInP(n, cylPtr, pCrop, pRect0, pRect1, pSkelOut, pUnpackOut, pCellsOut, pSrcs,
    hp4, pLvlIn)
  hp6 := levelsP(pLvlIn, hp5, pLvlOut)
  d2 := writeDescP(pMeta, pSkelOut, pUnpackOut, pCellsOut, pSrcs, hp4, pLvlOut, hp)
  return hp6
}

/-! ## 2. Space and cost -/

/-- The words carved by `lhRunSphereSkelPaste` in stage (d). It equals `lhRunSphSkelSpace` of
the input `lhRunSphMain_skelIn` (Lemma `lhRunSphTopSkelSpace_eq`). -/
noncomputable def lhRunSphTopSkelSpace (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let rc := lhRcD idx st
  let sp := lhSpD idx st
  let edges := lhRunSphSkelEdges rc sp
  1 + lhRunSphSkelASpace edges.flatten.length +
    lhRunSphSkelBSpace (lhRunSphSkelMap (lhRunSphSkelCorners rc sp) edges)
      (letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2)
      (lhRfA idx).M.F (lhRfR idx st 0).M.F (lhRfR idx st 1).M.F

/-- The words carved by `lhRunSphereCells` in stage (d). -/
noncomputable def lhRunSphTopCellsSpace (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  lhRunSphCellsSpace (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st)
    (lhRunSphMain_capV idx st) (lhRunSphMain_capE idx st) idx.S.graph.m

/-- The words carved by `lhRunSphereLevels` in stage (d). It equals `lhRunSphLevelsSpace` of the
input `lhRunSphMain_levelsIn` (Lemma `lhRunSphTopLvlSpace_eq`). -/
noncomputable def lhRunSphTopLvlSpace (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let rc := lhRcD idx st
  let cylLen := idx.cylEnc.length
  let rTot := (Transaction.mk (rc 0).rails_S).encode.length +
    (Transaction.mk (rc 1).rails_S).encode.length
  let capD := 12 * cylLen + 4 * rTot + 4
  let N := idx.S.graph.n
  let M := idx.S.graph.m
  let nLv := 3 * idx.n + 2
  let perScr := lhRunSphLevelStepScratch (18 * cylLen) (4 * rTot) (8 * (2 * cylLen + rTot + 1))
    capD cylLen N (lhSpD idx st).A_sph.F
  3 * (nLv * capD) + 3 * (nLv + 1) + nLv * N + 2 * (nLv * M) + N + M + 2 * capD +
    16 * idx.n + nLv * N + 2 + nLv * perScr

/-- All words carved by `lhRunSphere`: the 199 words of fixed buffers and the tables of the
calls. -/
noncomputable def lhRunSphTopSpace (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  199 + lhRunBuildChordPiecesSpace idx st + lhRunSphTopSkelSpace idx st +
    lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n + lhRunSphTopCellsSpace idx st +
    lhRunSphTopLvlSpace idx st

/-- The steps of `lhRunSphere`: the costs of the eight calls, given the inputs of the three calls
whose cost is not a constant, and at most 2000 steps of its own (with `lhRunSphereBack`). -/
noncomputable def lhRunSphTopCost (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (xS : LhRunSphSkelInput) (xC : LhRunSphCellsInput) (xL : LhRunSphLevelsInput) : ℕ :=
  lhRunBuildChordPiecesCost idx st + lhRunSphSkelCost xS +
    lhRunSphUnpackCost (lhSpD idx st).A_sph.F + lhRunSphPackSrcsCost + lhRunSphCellsCost xC +
    lhRunSphPackLvlInCost + lhRunSphLevelsCost xL + lhRunSphWriteDescCost + 2000

/-! ## 3. What the sub-procedures need -/

/-- Pure facts that the sub-procedures of `lhRunSphere` need beyond the precondition of
`lhRunMainSphereSpec`. The fields `skel`, `cells` and `levels` are the precondition bundles of
`lhRunSphereSkelPaste`, `lhRunSphereCells` and `lhRunSphereLevels` for every value that the
earlier calls may return. Here `hp2` is the start of the skeleton's words and `hp3` that of the
unpacked map. The field `fits` bounds the output pointers. The other calls need only facts that
follow from the run's precondition and the earlier posts. -/
structure LhRunSphereNeeds (w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (pRf : LhRunRefinePtrs) : Prop where
  /-- The words carved by `lhRunSphere` fit in the stage budget. -/
  space_le : lhRunSphTopSpace idx st ≤ lhRunSphereSpace idx st
  /-- The steps of `lhRunSphere` fit in the stage budget. The costs do not depend on the
  pointers, so the bound is asked for all of them. -/
  cost_le : ∀ (po : LhRunChordBuildPtrs)
      (hfo : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F) (hp2 hp3 remS remC remL : ℕ),
    lhRunSphTopCost idx st (lhRunSphMain_skelIn idx st po remS)
      (lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 remC)
      (lhRunSphMain_levelsIn idx st ⟨_, hfo⟩ pIn pCr pRc0 pRc1 hp3
        (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n) remL) ≤
      lhRunSphereCost idx st
  /-- The precondition bundle of `lhRunSphereSkelPaste`. -/
  skel : ∀ (po : LhRunChordBuildPtrs) (hp2 pOut rem : ℕ),
    po.Fits (lhRcD idx st) (lhSpD idx st) w → 128 < 2 ^ w → pOut + 4 < 2 ^ w →
    hp2 + lhRunSphTopSkelSpace idx st + rem < 2 ^ w →
    LhRunSphSkelValid w (lhRunSphMain_skelIn idx st po rem) po.pCorners po.pOffs po.pFlat
      po.pPieces po.pXs po.pOtns hp2 pOut
  /-- The precondition bundle of `lhRunSphereCells`. The lifted flag tables lie below the end of
  the skeleton's words, as the post of `lhRunSphereSkelPaste` says. -/
  cells : ∀ (po : LhRunChordBuildPtrs) (hp2 hp4 rem pSrcA pSrcR0 pSrcR1 pOut : ℕ),
    po.Fits (lhRcD idx st) (lhSpD idx st) w → 128 < 2 ^ w →
    hp2 + 1 + lhRunSphSkelASpace (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length +
      16 < 2 ^ w →
    (∀ j < 8, (lhRunSphMain_liftedPtrs idx st hp2).getD j 0 +
      ((lhRunSphPasteSlots (lhSpD idx st)).getD j []).length < 2 ^ w) →
    pSrcA + 11 < 2 ^ w → pSrcR0 + 11 < 2 ^ w → pSrcR1 + 11 < 2 ^ w → pOut + 4 < 2 ^ w →
    hp4 + lhRunSphTopCellsSpace idx st + rem < 2 ^ w →
    LhRunSphCellsValid w (lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 rem)
      pSrcA pSrcR0 pSrcR1 po.pSides
      (hp2 + 1 +
        lhRunSphSkelASpace (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length + 8)
      hp4 pOut
  /-- The precondition bundle of `lhRunSphereLevels`. The unpacked map starts at `hp3`, the
  cells right after it, and the level loop right after the cells. -/
  levels : ∀ (hfo : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F)
      (hp3 pLvlIn pLvlOut rem : ℕ),
    128 < 2 ^ w → pLvlIn + 33 < 2 ^ w → pLvlOut + 17 < 2 ^ w →
    hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n +
      lhRunSphTopCellsSpace idx st + lhRunSphTopLvlSpace idx st + rem < 2 ^ w →
    LhRunSphLevelsValid w
      (lhRunSphMain_levelsIn idx st ⟨_, hfo⟩ pIn pCr pRc0 pRc1 hp3
        (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n) rem)
      pLvlIn
      (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n +
        lhRunSphTopCellsSpace idx st)
      pLvlOut
  /-- The output pointers fit in a word. -/
  fits : ∀ (po : LhRunChordBuildPtrs)
      (hfo : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F)
      (hp hp3 pSphEnc pLifted rem : ℕ) (lvlOut : List ℕ),
    po.Fits (lhRcD idx st) (lhSpD idx st) w → 128 < 2 ^ w → hp + 66 < 2 ^ w →
    hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n +
      lhRunSphTopCellsSpace idx st + lhRunSphTopLvlSpace idx st < 2 ^ w →
    ((lhRunSphMain_writeDescIn idx st po pSphEnc pLifted hp3
        (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n) hp lvlOut).toSpherePtrs
      (lhRunSphLevelsOutPtrs
        (lhRunSphMain_levelsIn idx st ⟨_, hfo⟩ pIn pCr pRc0 pRc1 hp3
          (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n) rem)
        (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n +
          lhRunSphTopCellsSpace idx st))).Fits
      idx (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st) w

/-! ## 4. The stage spec -/

/-- The spec of stage (d). It is `lhRunMainSphereSpec w` with the pure fact `LhRunSphereNeeds`
added to the precondition. -/
noncomputable def lhRunSphereSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterHandleStripOut × LhRunInputPtrs × LhRunCropPtrs ×
      LhRunRectPtrs × LhRunRectPtrs × LhRunRefinePtrs × ℕ) where
  pre := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptRef, rem) args =>
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    ⨆ (hp : ℕ),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
               ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, hp] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧ lhRunStripPost idx st ∧
        ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧
        pr0.Fits idx.S.graph (rc 0) w ∧ pr1.Fits idx.S.graph (rc 1) w ∧
        ptRef.Fits idx cr rc w ∧
        hp + lhRunSphereSpace idx st + rem < 2 ^ w ∧
        LhRunSphereNeeds w idx st ptIn ptCrop pr0 pr1 ptRef⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (rc 0) pr0 *
      lhRunRectTabs idx.S.graph (rc 1) pr1 *
      lhRunRefineTabs idx cr rc ptRef *
      Assn.free hp (lhRunSphereSpace idx st + rem)
  post := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptRef, rem) args ret =>
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    ⨆ (hp : ℕ) (newHp : ℕ) (ptSp : LhRunSpherePtrs),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
               ptRef.ann.pDesc, ptRef.recA.pDesc, ptRef.recB.pDesc, hp] ∧
        ret = newHp ∧ ptSp.pDesc = hp ∧ ptSp.Fits idx cr rc rfA rfR w ∧
        LhRunSphChordOk idx st ∧
        hp ≤ newHp ∧ newHp ≤ hp + lhRunSphereSpace idx st⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (rc 0) pr0 *
      lhRunRectTabs idx.S.graph (rc 1) pr1 *
      lhRunRefineTabs idx cr rc ptRef *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      Assn.free newHp rem * Assn.gc

end

/-! ## 5. The space formulas agree with the callees' -/

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet

/-- `lhRunSphTopSkelSpace` is the space of `lhRunSphereSkelPaste` on its stage (d) input. -/
public theorem lhRunSphTopSkelSpace_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (po : LhRunChordBuildPtrs) (rem : ℕ) :
    lhRunSphSkelSpace (lhRunSphMain_skelIn idx st po rem) = lhRunSphTopSkelSpace idx st := rfl

/-- `lhRunSphTopCellsSpace` is the space of `lhRunSphereCells` on its stage (d) input. -/
public theorem lhRunSphTopCellsSpace_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs) (pRf : LhRunRefinePtrs)
    (po : LhRunChordBuildPtrs) (hp2 rem : ℕ) :
    lhRunSphCellsSpace (lhRunSphCapN (lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 rem))
      (lhRunSphCapP (lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 rem))
      (lhRunSphCapV (lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 rem))
      (lhRunSphCapE (lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 rem))
      (lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 rem).mG =
      lhRunSphTopCellsSpace idx st := rfl

/-- `lhRunSphTopLvlSpace` is the space of `lhRunSphereLevels` on its stage (d) input. -/
public theorem lhRunSphTopLvlSpace_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (hfo : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F) (pIn : LhRunInputPtrs)
    (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs) (hp3 hp4 rem : ℕ) :
    lhRunSphLevelsSpace (lhRunSphMain_levelsIn idx st ⟨_, hfo⟩ pIn pCr pRc0 pRc1 hp3 hp4 rem) =
      lhRunSphTopLvlSpace idx st := rfl

end MinorDecomp
