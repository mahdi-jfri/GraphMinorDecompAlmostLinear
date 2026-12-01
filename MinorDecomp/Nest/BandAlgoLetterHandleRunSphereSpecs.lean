/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereSkel
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereUnpack
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereCellsInit
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelSpecs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordOk
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereFacts

/-!
# Stage (d) (`lhRunSphere`): Sub-Procedures and Their Specifications

This file lists the sub-procedures of Stage (d) (`lhRunSphere`, meeting
`lhRunMainSphereSpec w C_sph` in `Nest/BandAlgoLetterHandleRunMainAux.lean`), with the theorem
that proves each one meets its spec. It defines the `wram_def`s, input and validity records,
specifications, spaces and costs of the sub-procedures not defined elsewhere, and imports the
specs of the level loop from `Nest/BandAlgoLetterHandleRunSphereLevelSpecs.lean`.

## The Call Order of `lhRunSphere`

At entry `lhRunSphere(p, n, cylPtr, pCrop, pRect0, pRect1, pRefA, pRefR0, pRefR1, hp)`:
reserve `hp .. hp + 198` (`199` words: `pDesc := hp` (66), `pMeta := hp + 66` (32),
`pSkelOut := hp + 98` (4), `pUnpackOut := hp + 102` (6), `pSrcsBuf := hp + 108` (37),
`pCellsOut := hp + 145` (4), `pLvlIn := hp + 149` (33), `pLvlOut := hp + 182` (17)),
and start bump allocation at `hp1 := hp + 199`.

### Top-level calls of `lhRunSphere` (in call order):
1. `lhRunBuildChordPieces`: `lhRunBuildChordPieces_meets`
   (`Nest/BandAlgoLetterHandleRunSphereChordPiecesTop.lean`).
   - Spec, space, cost: `lhRunBuildChordPiecesSpec`, `lhRunBuildChordPiecesSpace`,
     `lhRunBuildChordPiecesCost` (`Nest/BandAlgoLetterHandleRunSphereBase1.lean`).
   - Args: `(cylPtr, pCrop, pRect0, pRect1, pRefA, pRefR0, pRefR1, hp1, pMeta) → hp2`.
2. `lhRunSphereSkelPaste`
   - Theorem: `lhRunSphereSkelPaste_meets` (`Nest/BandAlgoLetterHandleRunSphereSkel.lean`).
   - Sub-procedures:
     - `lhRunSphereSkelA` (`lhRunSphereSkelA_meets`, `Nest/BandAlgoLetterHandleRunSphereSkelA.lean`)
     - `lhRunSphereSkelB` (`lhRunSphereSkelB_meets`, `Nest/BandAlgoLetterHandleRunSphereSkelB.lean`)
     - `lhRunWriteRing8Base` (`lhRunWriteRing8Base_meets`, `Nest/BandAlgoLetterHandleRunSphereBase1.lean`)
     - `lhRunPasteRing` (`lhRunPasteRing_meets`, `Nest/BandAlgoLetterHandleRunSpherePaste.lean`)
     - `lhRunPackSphTrack` (`lhRunPackSphTrack_meets`, `Nest/BandAlgoLetterHandleRunSpherePack.lean`)
     - `lhRunComposeMap`, `lhRunSplitMap`, `lhRunCopyArr` (`Nest/BandAlgoLetterHandleRunSpherePrims.lean`)
   - Args: `(pCorners, pOffs, pFlat, flatLen, pPieces, pXs, pOtns, srcFA, srcFR0, srcFR1, hp2, pSkelOut) → hp3`.
3. `lhRunSphereUnpack`
   - Theorem: `lhRunSphereUnpack_meets` (`Nest/BandAlgoLetterHandleRunSphereUnpack.lean`).
   - Args: `(pSphEnc, F, nV, hp3, pUnpackOut) → hp4`.
4. `lhRunSphPackSrcs` (`lhRunSphPackSrcs_meets`, `…RunSpherePackSrcs.lean`).
   - Args: `(pCrop, pRect0, pRect1, pRefA, pRefR0, pRefR1, pSrcsBuf) → 0`.
5. `lhRunSphereCells` (`lhRunSphereCells_meets`, `…RunSphereCells.lean`).
   - Sub-procedures:
     - `lhRunSphCellsInit` (`lhRunSphCellsInit_meets`,
       `Nest/BandAlgoLetterHandleRunSphereCellsInit.lean`)
     - `lhRunSphereCellsOne` (`lhRunSphereCellsOne_meets`,
       `Nest/BandAlgoLetterHandleRunSphereCellsA.lean`)
     - `lhRunSphCellsFinish` (`lhRunSphCellsFinish_meets`, `…CellsFinish.lean`)
   - Args: `(pSrcsBuf, pSrcsBuf + 11, pSrcsBuf + 22, pSides, pLifted, capN, capP, capV, capE, mG, hp4, pCellsOut) → hp5`.
6. `lhRunSphPackLvlIn` (`lhRunSphPackLvlIn_meets`, `…RunSpherePackLvlIn.lean`).
   - Args: `(n, cylPtr, pCrop, pRect0, pRect1, pSkelOut, pUnpackOut, pCellsOut, pSrcsBuf, hp4, pLvlIn) → 0`.
7. `lhRunSphereLevels`: `lhRunSphereLevels_meets` (`Nest/BandAlgoLetterHandleRunSphereLevels.lean`;
   spec `lhRunSphereLevelsSpec`, space `lhRunSphLevelsSpace` and cost `lhRunSphLevelsCost` in
   `Nest/BandAlgoLetterHandleRunSphereLevelSpecs.lean`).
   - Sub-procedures:
     - `lhRunTxOffs` (`lhRunTxOffs_meets`, `Nest/BandAlgoLetterHandleRunSphereArcs.lean`)
     - `lhRunSphLevelStep` (`lhRunSphLevelStep_meets`, `…LevelStep.lean`), calling:
       - `lhRunSphPrepRays` (`lhRunSphPrepRays_meets`, `…LevelPrepRays.lean`), calling
         `lhRunCopyEncPart` (`…LevelPrepA.lean`)
       - `lhRunSphPrepRails` (`lhRunSphPrepRails_meets`, `…LevelPrepRails.lean`), calling
         `lhRunCopyTxPath` (`…LevelPrepA.lean`)
       - `lhRunSphOneCycle` (`lhRunSphOneCycle_meets`, `…LevelOne.lean`), calling
         `lhRunSphContacts` (`…LevelA`), `lhRunSphFourArcs` (`…LevelB`),
         `lhRunSphFourMids` (`…LevelD`), `lhRunSphPackSegs` (`…LevelOne`),
         `lhRunSplice8` (`…LevelC`)
       - `lhRunSphTraceAndMask` (`lhRunSphTraceAndMask_meets`, `…LevelTrace.lean`)
     - `lcCopyRevSlice` (`lcCopyRevSlice_meets`, `Nest/BandAlgoGlueStrip.lean`)
   - Args: `(pLvlIn, hp5, pLvlOut) → hp6`.
8. `lhRunSphereWriteDesc` (`lhRunSphereWriteDesc_meets`, `…RunSphereWriteDesc.lean`).
   - Args: `(pMeta, pSkelOut, pUnpackOut, pCellsOut, pSrcsBuf, hp4, pLvlOut, pDesc) → 0`.

### Pure mathematical facts already proved:
- `LhRunSphereFacts idx st`, `lhRunSphereFacts_of` (`Nest/BandAlgoLetterHandleRunSphereFacts.lean`)
- `lhRunSphPasteFacts_of` (`Nest/BandAlgoLetterHandleRunSphereBase1.lean`)
- `lhRunSphChordOk_of` (`Nest/BandAlgoLetterHandleRunSphereChordOk.lean`, proves `LhRunSphChordOk idx st` unconditionally)
- `lhRunSphOneCycleOut_eq_lhLevelCycleDet` (`Nest/BandAlgoLetterHandleRunSphereLevelOne.lean`)
- `lhRun_cycleMarkArray_eq_lcOnCycleMaskDet`, `lhRun_isFaceSideArray_eq_lcSideMaskDet` (`Nest/BandAlgoLetterHandleRunSphereLevelTrace.lean`)
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunSphPackSrcs`: Pack Source Cell Descriptors & Capacities -/

/-- Constant cost of `lhRunSphPackSrcs`. -/
def lhRunSphPackSrcsCost : ℕ := 700

/-- Pack the three 11-word source cell descriptors `(pSrcA, pSrcR0, pSrcR1)` at
`pSrcsBuf + 0, +11, +22` and `[capN, capP, capV, capE]` at `pSrcsBuf + 33..36`. -/
wram_def lhRunSphPackSrcs (pCrop, pRect0, pRect1, pRefA, pRefR0, pRefR1, pSrcsBuf) {
  ncA := mem[pCrop + 9]; npA := mem[pCrop + 20]; nvA := mem[pCrop + 21]; neA := mem[pCrop + 22]
  mem[pSrcsBuf + 0] := ncA
  t := mem[pCrop + 27]; mem[pSrcsBuf + 1] := t
  t := mem[pRefA + 6]; mem[pSrcsBuf + 2] := t
  t := mem[pRefA + 7]; mem[pSrcsBuf + 3] := t
  t := mem[pRefA + 8]; mem[pSrcsBuf + 4] := t
  t := mem[pCrop + 29]; mem[pSrcsBuf + 5] := t
  t := mem[pCrop + 30]; mem[pSrcsBuf + 6] := t
  t := mem[pCrop + 31]; mem[pSrcsBuf + 7] := t
  t := mem[pCrop + 32]; mem[pSrcsBuf + 8] := t
  t := mem[pCrop + 33]; mem[pSrcsBuf + 9] := t
  t := mem[pCrop + 34]; mem[pSrcsBuf + 10] := t
  nc0 := mem[pRect0 + 4]; np0 := mem[pRect0 + 13]; nv0 := mem[pRect0 + 14]; ne0 := mem[pRect0 + 15]
  mem[pSrcsBuf + 11] := nc0
  t := mem[pRect0 + 24]; mem[pSrcsBuf + 12] := t
  t := mem[pRefR0 + 6]; mem[pSrcsBuf + 13] := t
  t := mem[pRefR0 + 7]; mem[pSrcsBuf + 14] := t
  t := mem[pRefR0 + 8]; mem[pSrcsBuf + 15] := t
  t := mem[pRect0 + 26]; mem[pSrcsBuf + 16] := t
  t := mem[pRect0 + 27]; mem[pSrcsBuf + 17] := t
  t := mem[pRect0 + 28]; mem[pSrcsBuf + 18] := t
  t := mem[pRect0 + 29]; mem[pSrcsBuf + 19] := t
  t := mem[pRect0 + 30]; mem[pSrcsBuf + 20] := t
  t := mem[pRect0 + 31]; mem[pSrcsBuf + 21] := t
  nc1 := mem[pRect1 + 4]; np1 := mem[pRect1 + 13]; nv1 := mem[pRect1 + 14]; ne1 := mem[pRect1 + 15]
  mem[pSrcsBuf + 22] := nc1
  t := mem[pRect1 + 24]; mem[pSrcsBuf + 23] := t
  t := mem[pRefR1 + 6]; mem[pSrcsBuf + 24] := t
  t := mem[pRefR1 + 7]; mem[pSrcsBuf + 25] := t
  t := mem[pRefR1 + 8]; mem[pSrcsBuf + 26] := t
  t := mem[pRect1 + 26]; mem[pSrcsBuf + 27] := t
  t := mem[pRect1 + 27]; mem[pSrcsBuf + 28] := t
  t := mem[pRect1 + 28]; mem[pSrcsBuf + 29] := t
  t := mem[pRect1 + 29]; mem[pSrcsBuf + 30] := t
  t := mem[pRect1 + 30]; mem[pSrcsBuf + 31] := t
  t := mem[pRect1 + 31]; mem[pSrcsBuf + 32] := t
  mem[pSrcsBuf + 33] := 4 * ncA + 2 * nc0 + 2 * nc1
  mem[pSrcsBuf + 34] := 4 * npA + 2 * np0 + 2 * np1
  mem[pSrcsBuf + 35] := 4 * nvA + 2 * nv0 + 2 * nv1
  mem[pSrcsBuf + 36] := 4 * neA + 2 * ne0 + 2 * ne1
  return 0
}

/-- Input index for `lhRunSphPackSrcs`. -/
structure LhRunSphPackSrcsInput where
  idx : Lemma107Idx
  st : LetterHandleStripOut
  pCr : LhRunCropPtrs
  pRc0 : LhRunRectPtrs
  pRc1 : LhRunRectPtrs
  pRf : LhRunRefinePtrs

/-- Source cell-table pointer record extracted from Stages (a)–(c) for annulus `A`. -/
def lhRunSphSrcPtrsA (pCr : LhRunCropPtrs) (pRfA : LhRunRefOnePtrs) : LhRunSphSrcPtrs where
  pFace := pCr.pOCFace; pFA := pRfA.pFA; pFB := pRfA.pFB; pCh := pRfA.pCh
  pPF := pCr.pOCPF; pPO := pCr.pOCPO; pVF := pCr.pOCVF; pVO := pCr.pOCVO
  pEF := pCr.pOCEF; pEO := pCr.pOCEO

/-- Source cell-table pointer record extracted from Stages (b)–(c) for rectangle `φ`. -/
def lhRunSphSrcPtrsR (pRc : LhRunRectPtrs) (pRfR : LhRunRefOnePtrs) : LhRunSphSrcPtrs where
  pFace := pRc.pRCFace; pFA := pRfR.pFA; pFB := pRfR.pFB; pCh := pRfR.pCh
  pPF := pRc.pRCPF; pPO := pRc.pRCPO; pVF := pRc.pRCVF; pVO := pRc.pRCVO
  pEF := pRc.pRCEF; pEO := pRc.pRCEO

/-- Specification of `lhRunSphPackSrcs`. -/
noncomputable def lhRunSphPackSrcsSpec (w : ℕ) : Spec LhRunSphPackSrcsInput where
  pre := fun x args =>
    let cr := letterHandleCropDet x.idx
    let rc := lhRcD x.idx x.st
    let capN := 4 * cr.ring.outerCells.length +
      2 * (rc 0).rectCells.length + 2 * (rc 1).rectCells.length
    let capP := 4 * (cr.ring.outerCells.map Cell.ports).flatten.length +
      2 * ((rc 0).rectCells.map Cell.ports).flatten.length +
      2 * ((rc 1).rectCells.map Cell.ports).flatten.length
    let capV := 4 * (cr.ring.outerCells.map Cell.verts).flatten.length +
      2 * ((rc 0).rectCells.map Cell.verts).flatten.length +
      2 * ((rc 1).rectCells.map Cell.verts).flatten.length
    let capE := 4 * (cr.ring.outerCells.map Cell.edges).flatten.length +
      2 * ((rc 0).rectCells.map Cell.edges).flatten.length +
      2 * ((rc 1).rectCells.map Cell.edges).flatten.length
    ⨆ (pSrcsBuf : ℕ),
      ⌜args = [x.pCr.pDesc, x.pRc0.pDesc, x.pRc1.pDesc,
          x.pRf.ann.pDesc, x.pRf.recA.pDesc, x.pRf.recB.pDesc, pSrcsBuf] ∧
        x.pCr.pDesc + 52 < 2 ^ w ∧ x.pRc0.pDesc + 38 < 2 ^ w ∧ x.pRc1.pDesc + 38 < 2 ^ w ∧
        x.pRf.ann.pDesc + 11 < 2 ^ w ∧ x.pRf.recA.pDesc + 11 < 2 ^ w ∧ x.pRf.recB.pDesc + 11 < 2 ^ w ∧
        pSrcsBuf + 37 < 2 ^ w ∧
        capN < 2 ^ w ∧ capP < 2 ^ w ∧ capV < 2 ^ w ∧ capE < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list x.pCr.pDesc (x.pCr.desc x.idx) *
      Assn.list x.pRc0.pDesc (x.pRc0.desc (rc 0)) *
      Assn.list x.pRc1.pDesc (x.pRc1.desc (rc 1)) *
      Assn.list x.pRf.ann.pDesc (x.pRf.ann.desc cr.ring.M_out cr.ring.outerCells) *
      Assn.list x.pRf.recA.pDesc (x.pRf.recA.desc (rc 0).M_rect (rc 0).rectCells) *
      Assn.list x.pRf.recB.pDesc (x.pRf.recB.desc (rc 1).M_rect (rc 1).rectCells) *
      Assn.free pSrcsBuf 37
  post := fun x args ret =>
    let cr := letterHandleCropDet x.idx
    let rc := lhRcD x.idx x.st
    let capN := 4 * cr.ring.outerCells.length +
      2 * (rc 0).rectCells.length + 2 * (rc 1).rectCells.length
    let capP := 4 * (cr.ring.outerCells.map Cell.ports).flatten.length +
      2 * ((rc 0).rectCells.map Cell.ports).flatten.length +
      2 * ((rc 1).rectCells.map Cell.ports).flatten.length
    let capV := 4 * (cr.ring.outerCells.map Cell.verts).flatten.length +
      2 * ((rc 0).rectCells.map Cell.verts).flatten.length +
      2 * ((rc 1).rectCells.map Cell.verts).flatten.length
    let capE := 4 * (cr.ring.outerCells.map Cell.edges).flatten.length +
      2 * ((rc 0).rectCells.map Cell.edges).flatten.length +
      2 * ((rc 1).rectCells.map Cell.edges).flatten.length
    ⨆ (pSrcsBuf : ℕ),
      ⌜args = [x.pCr.pDesc, x.pRc0.pDesc, x.pRc1.pDesc,
          x.pRf.ann.pDesc, x.pRf.recA.pDesc, x.pRf.recB.pDesc, pSrcsBuf] ∧ ret = 0⌝ *
      Assn.list x.pCr.pDesc (x.pCr.desc x.idx) *
      Assn.list x.pRc0.pDesc (x.pRc0.desc (rc 0)) *
      Assn.list x.pRc1.pDesc (x.pRc1.desc (rc 1)) *
      Assn.list x.pRf.ann.pDesc (x.pRf.ann.desc cr.ring.M_out cr.ring.outerCells) *
      Assn.list x.pRf.recA.pDesc (x.pRf.recA.desc (rc 0).M_rect (rc 0).rectCells) *
      Assn.list x.pRf.recB.pDesc (x.pRf.recB.desc (rc 1).M_rect (rc 1).rectCells) *
      Assn.list pSrcsBuf ((lhRunSphSrcPtrsA x.pCr x.pRf.ann).words cr.ring.outerCells.length) *
      Assn.list (pSrcsBuf + 11) ((lhRunSphSrcPtrsR x.pRc0 x.pRf.recA).words (rc 0).rectCells.length) *
      Assn.list (pSrcsBuf + 22) ((lhRunSphSrcPtrsR x.pRc1 x.pRf.recB).words (rc 1).rectCells.length) *
      Assn.list (pSrcsBuf + 33) [capN, capP, capV, capE]

/-! ## 2. `lhRunSphCellsFinish` and `lhRunSphereCells`: 8-Piece Sphere Cell Collector -/

/-- Input index for `lhRunSphCellsFinish`. -/
structure LhRunSphCellsFinInput where
  O : List (Cell × ℕ × ℕ × List ℕ)
  capN : ℕ
  capP : ℕ
  capV : ℕ
  capE : ℕ
  mG : ℕ
  pSrcs : List ℕ

/-- Cost of `lhRunSphCellsFinish`. -/
def lhRunSphCellsFinCost (O : List (Cell × ℕ × ℕ × List ℕ)) : ℕ :=
  lcEdgeCellTabCost ((O.map Prod.fst).map Cell.edges).flatten.length O.length + 300

/-- Post-loop finalization of `lhRunSphereCells`: writes the 3 CSR offset sentinels, builds
`lcEdgeCellTabDet` at `qEdgeCell`, stores `[nCells, nPorts, nVerts, nEdges]` at `pOut[0..3]`,
and returns `qEdgeCell + mG`. -/
wram_def lhRunSphCellsFinish (edgeCellP : ℕ) (hp, qEdgeCell, mG, pOut) {
  nCells := mem[hp + 8]; nPorts := mem[hp + 9]; nVerts := mem[hp + 10]; nEdges := mem[hp + 11]
  qPO := mem[hp + 18]; qVO := mem[hp + 20]; qEF := mem[hp + 21]; qEO := mem[hp + 22]
  mem[qPO + nCells] := nPorts
  mem[qVO + nCells] := nVerts
  mem[qEO + nCells] := nEdges
  d1 := edgeCellP(qEF, qEO, nCells, qEdgeCell, mG)
  mem[pOut + 0] := nCells; mem[pOut + 1] := nPorts
  mem[pOut + 2] := nVerts; mem[pOut + 3] := nEdges
  return qEdgeCell + mG
}

/-- Specification of `lhRunSphCellsFinish`. -/
def lhRunSphCellsFinishSpec (w : ℕ) : Spec LhRunSphCellsFinInput where
  pre := fun x args =>
    let cs := x.O.map Prod.fst
    ⨆ (hp : ℕ) (pOut : ℕ),
      let q := lhRunSphCellsQPtrs hp x.capN x.capP x.capV x.capE
      let qEC := q.qEO + x.capN + 1
      ⌜args = [hp, qEC, x.mG, pOut] ∧
        x.pSrcs.length = 8 ∧
        x.O.length ≤ x.capN ∧
        (cs.map Cell.ports).flatten.length ≤ x.capP ∧
        (cs.map Cell.verts).flatten.length ≤ x.capV ∧
        (cs.map Cell.edges).flatten.length ≤ x.capE ∧
        (∀ r ∈ x.O, r.2.2.2.length = 10) ∧
        hp + lhRunSphCellsSpace x.capN x.capP x.capV x.capE x.mG < 2 ^ w ∧
        pOut + 4 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list hp x.pSrcs *
      Assn.list (hp + 8) (lhRunSphCurWords x.O) *
      Assn.list (hp + 12) q.words *
      lhRunSphOutAssn x.O x.capN x.capP x.capV x.capE q *
      Assn.free qEC x.mG *
      Assn.free pOut 4
  post := fun x args ret =>
    ⨆ (hp : ℕ) (pOut : ℕ),
      let q := lhRunSphCellsQPtrs hp x.capN x.capP x.capV x.capE
      let qEC := q.qEO + x.capN + 1
      ⌜args = [hp, qEC, x.mG, pOut] ∧
        ret = hp + lhRunSphCellsSpace x.capN x.capP x.capV x.capE x.mG ∧
        lhRunSphCellsKeepAssn x.O x.mG hp x.capN x.capP x.capV x.capE *
          lhRunSphCellsPadAssn x.O hp x.capN x.capP x.capV x.capE ≤ Assn.block hp (ret - hp)⌝ *
      lhRunSphCellsKeepAssn x.O x.mG hp x.capN x.capP x.capV x.capE *
      lhRunSphCellsPadAssn x.O hp x.capN x.capP x.capV x.capE *
      Assn.list pOut (lhRunSphCurWords x.O)

/-- Collect all kept cells across the 8 pieces and build `lcEdgeCellTabDet`, writing
`[nCells, nPorts, nVerts, nEdges]` to `pOut[0..3]` and returning `hp + space`. -/
wram_def lhRunSphereCells (initP cellsOneP finishP : ℕ)
    (pSrcA, pSrcR0, pSrcR1, pSides, pLifted, capN, capP, capV, capE, mG, hp, pOut) {
  qEdgeCell := initP(pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE, hp)
  for i in 0 .. 8 {
    s := mem[hp + i]
    pSide := mem[pSides + i]
    pMp := mem[pLifted + i]
    d0 := cellsOneP(s, pSide, pMp, hp + 8, hp + 12)
  }
  ret := finishP(hp, qEdgeCell, mG, pOut)
  return ret
}

/-- Specification of `lhRunSphereCells`. -/
def lhRunSphereCellsSpec (w : ℕ) : Spec LhRunSphCellsInput where
  pre := fun x args =>
    ⨆ (pSrcA : ℕ) (pSrcR0 : ℕ) (pSrcR1 : ℕ) (pSides : ℕ) (pLifted : ℕ) (hp : ℕ) (pOut : ℕ),
      let capN := lhRunSphCapN x; let capP := lhRunSphCapP x
      let capV := lhRunSphCapV x; let capE := lhRunSphCapE x
      let space := lhRunSphCellsSpace capN capP capV capE x.mG
      ⌜args = [pSrcA, pSrcR0, pSrcR1, pSides, pLifted, capN, capP, capV, capE, x.mG, hp, pOut] ∧
        LhRunSphCellsValid w x pSrcA pSrcR0 pSrcR1 pSides pLifted hp pOut⌝ *
      Assn.list pSrcA (x.ptA.words x.srcA.cells.length) *
      Assn.list pSrcR0 (x.ptR0.words x.srcR0.cells.length) *
      Assn.list pSrcR1 (x.ptR1.words x.srcR1.cells.length) *
      lhRunSphSrcAssn x.srcA x.ptA * lhRunSphSrcAssn x.srcR0 x.ptR0 *
      lhRunSphSrcAssn x.srcR1 x.ptR1 *
      Assn.list pSides x.sidePtrs * lhRunListArrAssn x.sidePtrs x.sides *
      Assn.list pLifted x.mpPtrs * lhRunListArrAssn x.mpPtrs x.mps *
      Assn.free hp (space + x.rem) * Assn.free pOut 4
  post := fun x args ret =>
    ⨆ (pSrcA : ℕ) (pSrcR0 : ℕ) (pSrcR1 : ℕ) (pSides : ℕ) (pLifted : ℕ) (hp : ℕ) (pOut : ℕ),
      let capN := lhRunSphCapN x; let capP := lhRunSphCapP x
      let capV := lhRunSphCapV x; let capE := lhRunSphCapE x
      let space := lhRunSphCellsSpace capN capP capV capE x.mG
      let O := lhRunSphCellsRecs x
      ⌜args = [pSrcA, pSrcR0, pSrcR1, pSides, pLifted, capN, capP, capV, capE, x.mG, hp, pOut] ∧
        ret = hp + space ∧
        lhRunSphCellsKeepAssn O x.mG hp capN capP capV capE *
          lhRunSphCellsPadAssn O hp capN capP capV capE ≤ Assn.block hp (ret - hp)⌝ *
      Assn.list pSrcA (x.ptA.words x.srcA.cells.length) *
      Assn.list pSrcR0 (x.ptR0.words x.srcR0.cells.length) *
      Assn.list pSrcR1 (x.ptR1.words x.srcR1.cells.length) *
      lhRunSphSrcAssn x.srcA x.ptA * lhRunSphSrcAssn x.srcR0 x.ptR0 *
      lhRunSphSrcAssn x.srcR1 x.ptR1 *
      Assn.list pSides x.sidePtrs * lhRunListArrAssn x.sidePtrs x.sides *
      Assn.list pLifted x.mpPtrs * lhRunListArrAssn x.mpPtrs x.mps *
      lhRunSphCellsKeepAssn O x.mG hp capN capP capV capE *
      lhRunSphCellsPadAssn O hp capN capP capV capE *
      Assn.free ret x.rem * Assn.list pOut (lhRunSphCurWords O)

/-! ## 3. `lhRunSphPackLvlIn`: Pack the 33-Word Parameter Block for `lhRunSphereLevels` -/

/-- Constant cost of `lhRunSphPackLvlIn`. -/
def lhRunSphPackLvlInCost : ℕ := 700

/-- Pack the 33-word `pLvlIn` parameter block for `lhRunSphereLevels` from Stages (a)–(d)
descriptors and `hpCells`. -/
wram_def lhRunSphPackLvlIn
    (n, cylPtr, pCrop, pRect0, pRect1, pSkelOut, pUnpackOut, pCellsOut, pSrcsBuf, hpCells, pLvlIn) {
  g := mem[pCrop + 0]; s := mem[pCrop + 1]; K := mem[pCrop + 2]
  pPcropA := mem[pCrop + 41]; r := mem[pPcropA]
  N := mem[pCrop + 4]; M := mem[pCrop + 5]
  pSphEnc := mem[pSkelOut + 0]; F := mem[pSphEnc]; fOpen := mem[pSkelOut + 1]
  nCells := mem[pCellsOut + 0]
  nParts := mem[cylPtr]; cylLen := mem[cylPtr + 1 + nParts]
  r0Len := mem[pRect0 + 1]; r1Len := mem[pRect1 + 1]; rTot := r0Len + r1Len
  capRayBuf := 18 * cylLen; capRailBuf := 4 * rTot
  capMid := 8 * (2 * cylLen + rTot + 1); capD := 12 * cylLen + 4 * rTot + 4
  capN := mem[pSrcsBuf + 33]; capP := mem[pSrcsBuf + 34]
  capV := mem[pSrcsBuf + 35]; capE := mem[pSrcsBuf + 36]
  qFA := hpCells + 23 + 2 * capN
  qCh := qFA + 2 * capN
  qVF := qCh + 10 * capN + capP + capN + 1
  qVO := qVF + capV; qEF := qVO + capN + 1; qEO := qEF + capE; qEdgeCell := qEO + capN + 1
  mem[pLvlIn + 0] := n; mem[pLvlIn + 1] := g; mem[pLvlIn + 2] := s
  mem[pLvlIn + 3] := K; mem[pLvlIn + 4] := r; mem[pLvlIn + 5] := N; mem[pLvlIn + 6] := M
  mem[pLvlIn + 7] := F; mem[pLvlIn + 8] := fOpen; mem[pLvlIn + 9] := nCells
  mem[pLvlIn + 10] := capRayBuf; mem[pLvlIn + 11] := capRailBuf
  mem[pLvlIn + 12] := capMid; mem[pLvlIn + 13] := capD; mem[pLvlIn + 14] := cylLen
  mem[pLvlIn + 15] := cylPtr
  t := mem[pRect0 + 18]; mem[pLvlIn + 16] := t
  t := mem[pRect1 + 18]; mem[pLvlIn + 17] := t
  t := mem[pCrop + 49]; mem[pLvlIn + 18] := t
  t := mem[pRect0 + 19]; mem[pLvlIn + 19] := t
  t := mem[pRect1 + 19]; mem[pLvlIn + 20] := t
  t := mem[pUnpackOut + 0]; mem[pLvlIn + 21] := t
  t := mem[pUnpackOut + 1]; mem[pLvlIn + 22] := t
  t := mem[pUnpackOut + 2]; mem[pLvlIn + 23] := t
  t := mem[pUnpackOut + 3]; mem[pLvlIn + 24] := t
  t := mem[pUnpackOut + 5]; mem[pLvlIn + 25] := t
  mem[pLvlIn + 26] := qEdgeCell
  mem[pLvlIn + 27] := qVF; mem[pLvlIn + 28] := qVO
  mem[pLvlIn + 29] := qEF; mem[pLvlIn + 30] := qEO
  mem[pLvlIn + 31] := qFA; mem[pLvlIn + 32] := qCh
  return 0
}

/-- Input index for `lhRunSphPackLvlIn`. -/
structure LhRunSphPackLvlInInput where
  idx : Lemma107Idx
  st : LetterHandleStripOut
  pIn : LhRunInputPtrs
  pCr : LhRunCropPtrs
  pRc0 : LhRunRectPtrs
  pRc1 : LhRunRectPtrs
  pSphEnc : ℕ
  pLifted : ℕ
  pUnpackOut : ℕ
  pSphT0 : ℕ
  pSphT1 : ℕ
  pSphT2 : ℕ
  pSphLb : ℕ
  pSphLabTab : ℕ
  pSphIsNode : ℕ
  hpCells : ℕ
  capN : ℕ
  capP : ℕ
  capV : ℕ
  capE : ℕ

/-- The 33-word `pLvlIn` list written by `lhRunSphPackLvlIn`. -/
noncomputable def lhRunSphPackLvlInWords (x : LhRunSphPackLvlInInput) : List ℕ :=
  let cr := letterHandleCropDet x.idx
  let rc := lhRcD x.idx x.st
  let sp := lhSpD x.idx x.st
  let cylLen := x.idx.cylEnc.length
  let rTot := (Transaction.mk (rc 0).rails_S).encode.length +
    (Transaction.mk (rc 1).rails_S).encode.length
  let q := lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE
  [x.idx.n, cr.ring.g, x.idx.s, x.idx.K, x.idx.r, x.idx.S.graph.n, x.idx.S.graph.m,
   sp.A_sph.F, sp.fOpen, sp.sphCells.length,
   18 * cylLen, 4 * rTot, 8 * (2 * cylLen + rTot + 1), 12 * cylLen + 4 * rTot + 4, cylLen,
   x.pIn.cylPtr, x.pRc0.pSelAll, x.pRc1.pSelAll, x.pCr.pB0, x.pRc0.pRailsS, x.pRc1.pRailsS,
   x.pSphT0, x.pSphT1, x.pSphT2, x.pSphLb, x.pSphIsNode, q.qEO + x.capN + 1,
   q.qVF, q.qVO, q.qEF, q.qEO, q.qFA, q.qCh]

/-- Specification of `lhRunSphPackLvlIn`. -/
noncomputable def lhRunSphPackLvlInSpec (w : ℕ) : Spec LhRunSphPackLvlInInput where
  pre := fun x args =>
    let cr := letterHandleCropDet x.idx
    let rc := lhRcD x.idx x.st
    let sp := lhSpD x.idx x.st
    let cylLen := x.idx.cylEnc.length
    let rTot := (Transaction.mk (rc 0).rails_S).encode.length +
      (Transaction.mk (rc 1).rails_S).encode.length
    let q := lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE
    ⨆ (pSkelOut : ℕ) (pCellsOut : ℕ) (pSrcsBuf : ℕ) (pLvlIn : ℕ),
      ⌜args = [x.idx.n, x.pIn.cylPtr, x.pCr.pDesc, x.pRc0.pDesc, x.pRc1.pDesc,
          pSkelOut, x.pUnpackOut, pCellsOut, pSrcsBuf, x.hpCells, pLvlIn] ∧
        x.pIn.cylPtr + cylLen < 2 ^ w ∧
        x.pCr.pDesc + 52 < 2 ^ w ∧ x.pRc0.pDesc + 38 < 2 ^ w ∧ x.pRc1.pDesc + 38 < 2 ^ w ∧
        x.pCr.pPcropA + (cr.P_crop 0).encode.length < 2 ^ w ∧
        x.pSphEnc + sp.A_sph.encode.length < 2 ^ w ∧
        pSkelOut + 4 < 2 ^ w ∧ x.pUnpackOut + 6 < 2 ^ w ∧
        pCellsOut + 4 < 2 ^ w ∧ pSrcsBuf + 37 < 2 ^ w ∧ pLvlIn + 33 < 2 ^ w ∧
        18 * cylLen < 2 ^ w ∧ 4 * rTot < 2 ^ w ∧
        8 * (2 * cylLen + rTot + 1) < 2 ^ w ∧ 12 * cylLen + 4 * rTot + 4 < 2 ^ w ∧
        q.qEO + x.capN + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list x.pIn.cylPtr x.idx.cylEnc *
      Assn.list x.pCr.pDesc (x.pCr.desc x.idx) *
      Assn.list x.pCr.pPcropA (cr.P_crop 0).encode *
      Assn.list x.pRc0.pDesc (x.pRc0.desc (rc 0)) *
      Assn.list x.pRc1.pDesc (x.pRc1.desc (rc 1)) *
      Assn.list x.pSphEnc sp.A_sph.encode *
      Assn.list pSkelOut [x.pSphEnc, sp.fOpen, sp.fOut, x.pLifted] *
      Assn.list x.pUnpackOut [x.pSphT0, x.pSphT1, x.pSphT2, x.pSphLb, x.pSphLabTab, x.pSphIsNode] *
      Assn.list pCellsOut [sp.sphCells.length, (sp.sphCells.map Cell.ports).flatten.length,
        (sp.sphCells.map Cell.verts).flatten.length, (sp.sphCells.map Cell.edges).flatten.length] *
      Assn.list (pSrcsBuf + 33) [x.capN, x.capP, x.capV, x.capE] *
      Assn.free pLvlIn 33
  post := fun x args ret =>
    let cr := letterHandleCropDet x.idx
    let rc := lhRcD x.idx x.st
    let sp := lhSpD x.idx x.st
    ⨆ (pSkelOut : ℕ) (pCellsOut : ℕ) (pSrcsBuf : ℕ) (pLvlIn : ℕ),
      ⌜args = [x.idx.n, x.pIn.cylPtr, x.pCr.pDesc, x.pRc0.pDesc, x.pRc1.pDesc,
          pSkelOut, x.pUnpackOut, pCellsOut, pSrcsBuf, x.hpCells, pLvlIn] ∧ ret = 0⌝ *
      Assn.list x.pIn.cylPtr x.idx.cylEnc *
      Assn.list x.pCr.pDesc (x.pCr.desc x.idx) *
      Assn.list x.pCr.pPcropA (cr.P_crop 0).encode *
      Assn.list x.pRc0.pDesc (x.pRc0.desc (rc 0)) *
      Assn.list x.pRc1.pDesc (x.pRc1.desc (rc 1)) *
      Assn.list x.pSphEnc sp.A_sph.encode *
      Assn.list pSkelOut [x.pSphEnc, sp.fOpen, sp.fOut, x.pLifted] *
      Assn.list x.pUnpackOut [x.pSphT0, x.pSphT1, x.pSphT2, x.pSphLb, x.pSphLabTab, x.pSphIsNode] *
      Assn.list pCellsOut [sp.sphCells.length, (sp.sphCells.map Cell.ports).flatten.length,
        (sp.sphCells.map Cell.verts).flatten.length, (sp.sphCells.map Cell.edges).flatten.length] *
      Assn.list (pSrcsBuf + 33) [x.capN, x.capP, x.capV, x.capE] *
      Assn.list pLvlIn (lhRunSphPackLvlInWords x)

/-! ## 4. `lhRunSphereWriteDesc`: Write the 66-Word Stage (d) Descriptor -/

/-- Constant cost of `lhRunSphereWriteDesc`. The program takes 1402 steps: the six copy loops
(51 turns) take 1190, and the rest takes 212. -/
def lhRunSphWriteDescCost : ℕ := 1500

/-- Assemble and write the 66-word Stage (d) descriptor `ptSp.desc idx sp` at `pDesc` (`= hp`). -/
wram_def lhRunSphereWriteDesc
    (pMeta, pSkelOut, pUnpackOut, pCellsOut, pSrcsBuf, hpCells, pLvlOut, pDesc) {
  for i in 0 .. 12 {
    t := mem[pMeta + i]; mem[pDesc + i] := t
  }
  pSphEnc := mem[pSkelOut + 0]; F := mem[pSphEnc]
  fOpen := mem[pSkelOut + 1]; fOut := mem[pSkelOut + 2]
  mem[pDesc + 12] := F; mem[pDesc + 13] := fOpen; mem[pDesc + 14] := fOut
  for i in 0 .. 4 {
    t := mem[pCellsOut + i]; mem[pDesc + 15 + i] := t
  }
  for i in 0 .. 4 {
    t := mem[pLvlOut + i]; mem[pDesc + 19 + i] := t
  }
  for i in 0 .. 12 {
    t := mem[pMeta + 13 + i]; mem[pDesc + 23 + i] := t
  }
  for i in 0 .. 6 {
    t := mem[pUnpackOut + i]; mem[pDesc + 35 + i] := t
  }
  capN := mem[pSrcsBuf + 33]; capP := mem[pSrcsBuf + 34]
  capV := mem[pSrcsBuf + 35]; capE := mem[pSrcsBuf + 36]
  qFace := hpCells + 23; qNp := qFace + capN; qFA := qNp + capN; qFB := qFA + capN
  qCh := qFB + capN; qPF := qCh + 10 * capN; qPO := qPF + capP
  qVF := qPO + capN + 1; qVO := qVF + capV; qEF := qVO + capN + 1; qEO := qEF + capE
  qEdgeCell := qEO + capN + 1
  mem[pDesc + 41] := qFace; mem[pDesc + 42] := qNp
  mem[pDesc + 43] := qPF; mem[pDesc + 44] := qPO
  mem[pDesc + 45] := qVF; mem[pDesc + 46] := qVO
  mem[pDesc + 47] := qEF; mem[pDesc + 48] := qEO
  mem[pDesc + 49] := qFA; mem[pDesc + 50] := qFB
  mem[pDesc + 51] := qCh; mem[pDesc + 52] := qEdgeCell
  for i in 0 .. 13 {
    t := mem[pLvlOut + 4 + i]; mem[pDesc + 53 + i] := t
  }
  return 0
}

/-- Input index for `lhRunSphereWriteDesc`. -/
structure LhRunSphWriteDescInput where
  idx : Lemma107Idx
  st : LetterHandleStripOut
  po : LhRunChordBuildPtrs
  pSphEnc : ℕ
  pLifted : ℕ
  pSphT0 : ℕ
  pSphT1 : ℕ
  pSphT2 : ℕ
  pSphLb : ℕ
  pSphLabTab : ℕ
  pSphIsNode : ℕ
  hpCells : ℕ
  capN : ℕ
  capP : ℕ
  capV : ℕ
  capE : ℕ
  lvlOut : List ℕ
  pDesc : ℕ

/-- The assembled `LhRunSpherePtrs` record whose `desc` is written at `x.pDesc`. -/
def LhRunSphWriteDescInput.toSpherePtrs (x : LhRunSphWriteDescInput)
    (lvlPtrs : LhRunSphLevelsOutPtrs) : LhRunSpherePtrs :=
  let q := lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE
  { pDesc := x.pDesc, pChDesc := x.po.pChDesc
    pXbA := x.po.pXbA, pYbA := x.po.pYbA, pLamA := x.po.pLamA
    pXbB := x.po.pXbB, pYbB := x.po.pYbB, pLamB := x.po.pLamB
    pOmC := x.po.pOmC
    pInG1 := x.po.pInG1, pInG2 := x.po.pInG2, pInG3 := x.po.pInG3, pInG4 := x.po.pInG4
    w1 := x.po.w1, w2 := x.po.w2, w3 := x.po.w3, w4 := x.po.w4
    sA1 := x.po.sA1, sA2 := x.po.sA2, sB1 := x.po.sB1, sB2 := x.po.sB2
    pSphT0 := x.pSphT0, pSphT1 := x.pSphT1, pSphT2 := x.pSphT2
    pSphLb := x.pSphLb, pSphLabTab := x.pSphLabTab, pSphIsNode := x.pSphIsNode
    pSCFace := q.qFace, pSCNp := q.qNp, pSCPF := q.qPF, pSCPO := q.qPO
    pSCVF := q.qVF, pSCVO := q.qVO, pSCEF := q.qEF, pSCEO := q.qEO
    pSCFA := q.qFA, pSCFB := q.qFB, pSCCh := q.qCh, pSphEdgeCell := q.qEO + x.capN + 1
    pDVFlat := lvlPtrs.pDVFlat, pDVOffs := lvlPtrs.pDVOffs
    pDEFlat := lvlPtrs.pDEFlat, pDEOffs := lvlPtrs.pDEOffs
    pGamFlat := lvlPtrs.pGamFlat, pGamOffs := lvlPtrs.pGamOffs
    pInV := lvlPtrs.pInV, pInE := lvlPtrs.pInE, pCoreE := lvlPtrs.pCoreE
    pCoreVTop := lvlPtrs.pCoreVTop, pCoreETop := lvlPtrs.pCoreETop
    pGamTop := lvlPtrs.pGamTop, pDTopV := lvlPtrs.pDTopV }

/-- Specification of `lhRunSphereWriteDesc`. -/
noncomputable def lhRunSphereWriteDescSpec (w : ℕ) :
    Spec (LhRunSphWriteDescInput × LhRunSphLevelsOutPtrs) where
  pre := fun (x, lvlPtrs) args =>
    let rc := lhRcD x.idx x.st
    let sp := lhSpD x.idx x.st
    let top := 3 * x.idx.n + 1
    let q := lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE
    ⨆ (pMeta : ℕ) (pSkelOut : ℕ) (pUnpackOut : ℕ) (pCellsOut : ℕ) (pSrcsBuf : ℕ) (pLvlOut : ℕ),
      ⌜args = [pMeta, pSkelOut, pUnpackOut, pCellsOut, pSrcsBuf, x.hpCells, pLvlOut, x.pDesc] ∧
        x.lvlOut = [(sp.lv.Γ.getD top []).length, (sp.D.getD top ⟨[], []⟩).verts.length,
          (sp.D.map Cycle.verts).flatten.length, sp.lv.Γ.flatten.length,
          lvlPtrs.pDVFlat, lvlPtrs.pDVOffs, lvlPtrs.pDEFlat, lvlPtrs.pDEOffs,
          lvlPtrs.pGamFlat, lvlPtrs.pGamOffs, lvlPtrs.pInV, lvlPtrs.pInE, lvlPtrs.pCoreE,
          lvlPtrs.pCoreVTop, lvlPtrs.pCoreETop, lvlPtrs.pGamTop, lvlPtrs.pDTopV] ∧
        pMeta + 32 < 2 ^ w ∧ pSkelOut + 4 < 2 ^ w ∧ pUnpackOut + 6 < 2 ^ w ∧
        pCellsOut + 4 < 2 ^ w ∧ pSrcsBuf + 37 < 2 ^ w ∧ pLvlOut + 17 < 2 ^ w ∧
        x.pDesc + 66 < 2 ^ w ∧ x.pSphEnc + sp.A_sph.encode.length < 2 ^ w ∧
        q.qEO + x.capN + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pMeta (x.po.metaWords rc sp) *
      Assn.list x.pSphEnc sp.A_sph.encode *
      Assn.list pSkelOut [x.pSphEnc, sp.fOpen, sp.fOut, x.pLifted] *
      Assn.list pUnpackOut [x.pSphT0, x.pSphT1, x.pSphT2, x.pSphLb, x.pSphLabTab, x.pSphIsNode] *
      Assn.list pCellsOut [sp.sphCells.length, (sp.sphCells.map Cell.ports).flatten.length,
        (sp.sphCells.map Cell.verts).flatten.length, (sp.sphCells.map Cell.edges).flatten.length] *
      Assn.list (pSrcsBuf + 33) [x.capN, x.capP, x.capV, x.capE] *
      Assn.list pLvlOut x.lvlOut *
      Assn.free x.pDesc 66
  post := fun (x, lvlPtrs) args ret =>
    let rc := lhRcD x.idx x.st
    let sp := lhSpD x.idx x.st
    ⨆ (pMeta : ℕ) (pSkelOut : ℕ) (pUnpackOut : ℕ) (pCellsOut : ℕ) (pSrcsBuf : ℕ) (pLvlOut : ℕ),
      ⌜args = [pMeta, pSkelOut, pUnpackOut, pCellsOut, pSrcsBuf, x.hpCells, pLvlOut, x.pDesc] ∧
        ret = 0⌝ *
      Assn.list pMeta (x.po.metaWords rc sp) *
      Assn.list x.pSphEnc sp.A_sph.encode *
      Assn.list pSkelOut [x.pSphEnc, sp.fOpen, sp.fOut, x.pLifted] *
      Assn.list pUnpackOut [x.pSphT0, x.pSphT1, x.pSphT2, x.pSphLb, x.pSphLabTab, x.pSphIsNode] *
      Assn.list pCellsOut [sp.sphCells.length, (sp.sphCells.map Cell.ports).flatten.length,
        (sp.sphCells.map Cell.verts).flatten.length, (sp.sphCells.map Cell.edges).flatten.length] *
      Assn.list (pSrcsBuf + 33) [x.capN, x.capP, x.capV, x.capE] *
      Assn.list pLvlOut x.lvlOut *
      Assn.list x.pDesc ((x.toSpherePtrs lvlPtrs).desc x.idx sp)

end

end MinorDecomp
