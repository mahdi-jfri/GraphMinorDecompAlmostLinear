/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereChords
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereMap
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereLvlCut
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereLvlSegs
public import MinorDecomp.Nest.BandAlgoLayersMain
public import MinorDecomp.Nest.BandAlgoLetterCrossRunTabs2
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Sub-Procedures and Their Specifications (`BandAlgoLetterCrossRunSphereSpecs`)

Definitions only (no proofs). This file gives the `wram_def`s, memory layouts, linear costs and
`Spec`s of the sub-procedures 5, 5c and 6 of Stage (d) (`lcRunSphere`, calls 18–21 of the
crosscap band algorithm), so that the top entry `lcRunSphere` can be composed against
`lcRunMainSphereSpec`. The list below names, for each sub-procedure, the theorem that proves it
meets its spec.

## The Stage (d) Sub-Procedures, in Call Order

Pure bridge theorems:
- `lcRunSphereFacts_of_valid` (`MinorDecomp/Nest/BandAlgoLetterCrossRunSphereFacts6.lean`)
- `lcRunSphChordOk_of_valid` (`MinorDecomp/Nest/BandAlgoLetterCrossRunSphereChordOk.lean`)

Top-level Stage (d) calls (18–21 + size read + descriptor write):
1. `lcRunReadStageSize`: `lcRunReadStageSize_meets` in
   `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereFacts6.lean`
   (reads stage size bound `S = lcRunStageSize idx st` from input/crop/rect/refine descriptors).
2. `lcRunSpherePrep` (Call 18a: `lcTxPathOff`, `2 × lcNodeMask`, `2 × lcEdgeCellTab`, `bandCopy`) —
   `lcRunSpherePrep_meets` in `MinorDecomp/Nest/BandAlgoLetterCrossRunSpherePrep.lean`.
3. `lcRunSphereChords` (Call 18b: `lcBuildChordPieces`, copying banks/gaps/4 pieces + metadata) —
   `lcRunSphereChords_meets` in `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereChords.lean`,
   calling:
   - 3a. `lcRunSphereChordsCopy`: `lcRunSphereChordsCopy_meets` in
     `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereChordsCopy.lean`.
   - 3b. `lcRunSphereChordsDescA`: `lcRunSphereChordsDescA_meets` in
     `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereChordsDescA.lean`.
   - 3c. `lcRunSphereChordsDescB`: `lcRunSphereChordsDescB_meets` in
     `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereChordsDescB.lean`.
4. `lcRunSphereMap` (Calls 19–20: cycle-4 skeleton, cycle-4 paste into child sphere `A_sph`,
   4-piece cell collection, sphere `nodeMask` & `edgeCell`): `lcRunSphereMap_meets` in
   `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereMap.lean`, calling:
   - 4a. `lcRunSphereSkel`: `lcRunSphereSkel_meets` in
     `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereSkel.lean`.
   - 4b. `lcRunSpherePaste`: `lcRunSpherePaste_meets` in
     `MinorDecomp/Nest/BandAlgoLetterCrossRunSpherePaste.lean`.
   - 4c. `lcRunSphereCells`: `lcRunSphereCells_meets` in
     `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereCells.lean`
     (internally calls `lcRunSphereCellsStepA` / `lcRunSphereCellsStepR`:
     `lcRunSphereCellsStepA_meets`, `lcRunSphereCellsStepR_meets` in
     `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereCellsStep.lean`).
5. `lcRunSphereLevels` (Call 21: `for i in 0 .. 3*n + 2` level loop + final CSR sentinels &
   totals), defined below: `lcRunSphereLevels_meets` in
   `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereLevels.lean`, calling per level:
   - 5a. `lcRunSphereLvlCut`: `lcRunSphereLvlCut_meets` in
     `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereLvlCut.lean`.
   - 5b. `lcRunSphereLvlSegs`: `lcRunSphereLvlSegs_meets` in
     `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereLvlSegs.lean`
     (internally calls `lcRunSphereLvlSegsA` and `lcRunSphereLvlSegsB`:
     `lcRunSphereLvlSegsA_meets` in `BandAlgoLetterCrossRunSphereLvlSegsA.lean`,
     `lcRunSphereLvlSegsB_meets` in `BandAlgoLetterCrossRunSphereLvlSegsB.lean`).
   - 5c. `lcRunSphereLvlTrace` (with `lcRunBandZeroBlockSpec`), defined below:
     `lcRun_bandZero_block_meets` and `lcRunSphereLvlTrace_meets` in
     `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereLvlTrace.lean`.
6. `lcRunSphereWriteDesc` (writes the 75-word `lcRunSphereDesc` at `hp`), defined below:
   `lcRunSphereWriteDescA_meets`, `lcRunSphereWriteDescB_meets` and `lcRunSphereWriteDesc_meets`
   in `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereDesc.lean`, calling:
   - 6a. `lcRunSphereWriteDescA` (slots `0..39`), defined below.
   - 6b. `lcRunSphereWriteDescB` (slots `40..74`), defined below.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Sub-Procedure 5c: `lcRunSphereLvlTrace` -/

/-- Contiguous reusable per-level scratch block size:
`pSegBuf (18*S+15)` + `pTmpIdxs (8*S)` + `pOnC (84*S+48)` + `pScanTank (168*S+96)` +
`pCoreVScr (nG)` = `278 * S + 159 + nG`. -/
def lcRunLvlReuseSpace (S nG : ℕ) : ℕ := 278 * S + 159 + nG

/-- Block-accepting specification of `bandZero`: turns any `Assn.block buf len` into
`Assn.free buf len` in `30 * len + 20` time. -/
def lcRunBandZeroBlockSpec (w : ℕ) : Spec ℕ where
  pre := fun n args =>
    ⨆ (buf : ℕ), ⌜args = [buf, n] ∧ buf + n < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.block buf n
  post := fun n args ret =>
    ⨆ (buf : ℕ), ⌜args = [buf, n] ∧ ret = 0⌝ * Assn.free buf n

/-- Glue `D_i`, trace `Γ_i`, compute level-`i` masks, copy `coreETop` if `i + 1 = L`, and reset
all reusable scratch at `pReuseScr` back to zeros (5 calls total). -/
wram_def lcRunSphereLvlTrace (glueCycP traceCycP sideMasksP copyP zeroP : ℕ)
    (pPasteBuf, pCellsBuf, pReuseScr, pDVCur, pDECur, pGamCur,
     pInVCur, pInECur, pCoreECur, pCoreVTop, pCoreETop, S, nG, mG, L, i, pOutLens) {
  pSegVF := pReuseScr + 2 * S + 1
  pSegEF := pReuseScr + 10 * S + 5
  pSegVO := pReuseScr + 18 * S + 5
  pSegEO := pReuseScr + 18 * S + 10
  dLen := glueCycP(pSegVF, pSegVO, pSegEF, pSegEO, 4, pDVCur, pDECur)
  pTmpIdxs := pReuseScr + 18 * S + 15
  gLen := traceCycP(pDVCur, pDECur, dLen, pCellsBuf + 4, pCellsBuf + S + 4,
    pCellsBuf + 42 * S + 7, pTmpIdxs, pGamCur)
  Fsph := mem[pPasteBuf + 9]
  fOpen := mem[pPasteBuf + 10]
  kc := mem[pCellsBuf + 0]
  pSphT0 := pPasteBuf + 4 * S + 18
  pSphT1 := pSphT0 + 84 * S + 48
  pSphT2 := pSphT1 + 84 * S + 48
  pSphLb := pSphT2 + 84 * S + 48
  pOnC := pReuseScr + 26 * S + 15
  pScanTank := pReuseScr + 110 * S + 63
  pCoreVScr := pReuseScr + 278 * S + 159
  outCV := pCoreVScr
  if i + 1 == L {
    outCV := pCoreVTop
  }
  r := sideMasksP(pSphT0, pSphT1, pSphT2, pSphLb, Fsph, pGamCur, gLen, fOpen,
    pCellsBuf + 18 * S + 5, pCellsBuf + 22 * S + 5,
    pCellsBuf + 26 * S + 6, pCellsBuf + 30 * S + 6,
    pCellsBuf + 34 * S + 7, kc,
    pDVCur, pDECur, dLen, nG, mG, pOnC, pScanTank,
    pInVCur, pInECur, outCV, pCoreECur)
  if i + 1 == L {
    r := copyP(pCoreECur, pCoreETop, mG)
  }
  r := zeroP(pReuseScr, 278 * S + 159 + nG)
  mem[pOutLens + 0] := dLen
  mem[pOutLens + 1] := gLen
  return 0
}

/-- Input of `lcRunSphereLvlTrace`. -/
structure LcRunLvlTraceInput where
  A_sph : NodeMap
  fOpen : ℕ
  fOut : ℕ
  sphCells : List Cell
  sphFaceAs : List ℕ
  sphChord : List ℕ
  segs : List Path
  oldLens : List ℕ
  nG : ℕ
  mG : ℕ
  S : ℕ
  L : ℕ
  i : ℕ
  dvCap : ℕ
  gamCap : ℕ

/-- Explicit linear cost of `lcRunSphereLvlTrace`: `O(S + 1)`. -/
def lcRunSphereLvlTraceCost (S : ℕ) : ℕ := 65000 * S + 34000

/-- Read-only sphere map and cell tables read by `lcRunSphereLvlTrace`. -/
def lcRunLvlTraceRO (u : LcRunLvlTraceInput) (pPasteBuf pCellsBuf : ℕ) : Assn :=
  let ops := u.sphCells.map Cell.ports
  let ovs := u.sphCells.map Cell.verts
  let oes := u.sphCells.map Cell.edges
  Assn.list (pPasteBuf + lcRunPasteMetaOff) [u.A_sph.F, u.fOpen, u.fOut] *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 0) (mapT0Table u.A_sph.toMap) *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 1) (mapT1Table u.A_sph.toMap) *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 2) (mapT2Table u.A_sph.toMap) *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 3) (nodeMapLabEnc u.A_sph) *
  Assn.list pCellsBuf [u.sphCells.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length] *
  Assn.list (pCellsBuf + 4) (lcNodeMaskDet u.A_sph u.nG) *
  Assn.list (pCellsBuf + u.S + 4) (lcEdgeCellTabDet u.sphCells u.mG) *
  Assn.list (pCellsBuf + 18 * u.S + 5) ovs.flatten *
  Assn.list (pCellsBuf + 22 * u.S + 5) (csrListOffs ovs) *
  Assn.list (pCellsBuf + 26 * u.S + 6) oes.flatten *
  Assn.list (pCellsBuf + 30 * u.S + 6) (csrListOffs oes) *
  Assn.list (pCellsBuf + 34 * u.S + 7) u.sphFaceAs *
  Assn.list (pCellsBuf + 42 * u.S + 7) u.sphChord

/-- Specification of `lcRunSphereLvlTrace`. -/
noncomputable def lcRunSphereLvlTraceSpec (w : ℕ) : Spec LcRunLvlTraceInput where
  pre := fun u args =>
    ⨆ (pPasteBuf : ℕ) (pCellsBuf : ℕ) (pReuseScr : ℕ)
      (pDVCur : ℕ) (pDECur : ℕ) (pGamCur : ℕ)
      (pInVCur : ℕ) (pInECur : ℕ) (pCoreECur : ℕ)
      (pCoreVTop : ℕ) (pCoreETop : ℕ) (pOutLens : ℕ),
      let D := gluePathsToCycle u.segs
      let isNode := fun v => decide ((lcNodeMaskDet u.A_sph u.nG).getD v 0 ≠ 0)
      let edgeCell := fun e => (lcEdgeCellTabDet u.sphCells u.mG).getD e 0
      let gam := traceCycleDet D isNode edgeCell (chordLookup10 u.sphChord)
      let vFlat := u.segs.flatMap Path.verts
      let eFlat := u.segs.flatMap Path.edges
      ⌜args = [pPasteBuf, pCellsBuf, pReuseScr, pDVCur, pDECur, pGamCur,
          pInVCur, pInECur, pCoreECur, pCoreVTop, pCoreETop, u.S, u.nG, u.mG, u.L, u.i, pOutLens] ∧
        u.i < u.L ∧ u.segs.length = 4 ∧
        (∀ P ∈ u.segs, 1 ≤ P.verts.length ∧ P.edges.length = P.verts.length - 1) ∧
        vFlat.length ≤ 8 * u.S + 4 ∧ eFlat.length ≤ 8 * u.S ∧
        D.verts.length ≤ 8 * u.S ∧ D.verts.length ≤ u.dvCap ∧ D.verts.length ≤ u.gamCap ∧
        u.A_sph.IsValid ∧ u.fOpen < u.A_sph.F ∧ u.A_sph.F ≤ 84 * u.S + 48 ∧
        u.sphCells.length ≤ 4 * u.S ∧
        (u.sphCells.map Cell.verts).flatten.length ≤ 4 * u.S ∧
        (u.sphCells.map Cell.edges).flatten.length ≤ 4 * u.S ∧
        u.sphFaceAs.length = u.sphCells.length ∧ (∀ f ∈ u.sphFaceAs, f < u.A_sph.F) ∧
        u.sphChord.length = 10 * u.sphCells.length ∧
        (∀ v ∈ D.verts, v < u.nG) ∧
        (∀ e ∈ D.edges, e < u.mG ∧ 10 * edgeCell e + 10 ≤ u.sphChord.length) ∧
        (∀ z ∈ gam, z < u.A_sph.F) ∧
        u.nG ≤ u.S ∧ u.mG ≤ u.S ∧ u.oldLens.length = 2 ∧
        pPasteBuf + lcRunSpherePasteSpace u.S < 2 ^ w ∧
        pCellsBuf + lcRunSphereCellsSpace u.S < 2 ^ w ∧
        pReuseScr + lcRunLvlReuseSpace u.S u.nG < 2 ^ w ∧
        pDVCur + u.dvCap < 2 ^ w ∧ pDECur + u.dvCap < 2 ^ w ∧ pGamCur + u.gamCap < 2 ^ w ∧
        pInVCur + u.nG < 2 ^ w ∧ pInECur + u.mG < 2 ^ w ∧ pCoreECur + u.mG < 2 ^ w ∧
        pCoreVTop + u.nG < 2 ^ w ∧ pCoreETop + u.mG < 2 ^ w ∧
        pOutLens + 2 < 2 ^ w ∧ u.L < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      lcRunLvlTraceRO u pPasteBuf pCellsBuf *
      Assn.block pReuseScr (2 * u.S + 1) *
      Assn.list (pReuseScr + 2 * u.S + 1) vFlat *
      Assn.block (pReuseScr + 2 * u.S + 1 + vFlat.length) (8 * u.S + 4 - vFlat.length) *
      Assn.list (pReuseScr + 10 * u.S + 5) eFlat *
      Assn.block (pReuseScr + 10 * u.S + 5 + eFlat.length) (8 * u.S - eFlat.length) *
      Assn.list (pReuseScr + 18 * u.S + 5) (glueSegVOffs u.segs) *
      Assn.list (pReuseScr + 18 * u.S + 10) (glueSegEOffs u.segs) *
      Assn.free (pReuseScr + 18 * u.S + 15) (260 * u.S + 144 + u.nG) *
      Assn.free pDVCur u.dvCap * Assn.free pDECur u.dvCap * Assn.free pGamCur u.gamCap *
      Assn.free pInVCur u.nG * Assn.free pInECur u.mG * Assn.free pCoreECur u.mG *
      Assn.free pCoreVTop u.nG * Assn.free pCoreETop u.mG *
      Assn.list pOutLens u.oldLens
  post := fun u args ret =>
    ⨆ (pPasteBuf : ℕ) (pCellsBuf : ℕ) (pReuseScr : ℕ)
      (pDVCur : ℕ) (pDECur : ℕ) (pGamCur : ℕ)
      (pInVCur : ℕ) (pInECur : ℕ) (pCoreECur : ℕ)
      (pCoreVTop : ℕ) (pCoreETop : ℕ) (pOutLens : ℕ),
      let D := gluePathsToCycle u.segs
      let isNode := fun v => decide ((lcNodeMaskDet u.A_sph u.nG).getD v 0 ≠ 0)
      let edgeCell := fun e => (lcEdgeCellTabDet u.sphCells u.mG).getD e 0
      let gam := traceCycleDet D isNode edgeCell (chordLookup10 u.sphChord)
      let Γf := lcFlagsFin u.A_sph gam
      let side := if h : u.fOpen < u.A_sph.F then lcSideMaskDet u.A_sph.toMap Γf ⟨u.fOpen, h⟩ else []
      let onC := cycleMarkArray u.A_sph.toMap Γf
      let inV := bandInsideVertMaskDet u.nG u.A_sph side u.sphCells u.sphFaceAs D
      let inE := bandInsideEdgeMaskDet u.mG side u.sphCells u.sphFaceAs D
      let coreV := bandCoreVertMaskDet u.nG u.A_sph side onC u.sphCells u.sphFaceAs
      let coreE := bandCoreEdgeMaskDet u.mG side u.sphCells u.sphFaceAs
      ⌜args = [pPasteBuf, pCellsBuf, pReuseScr, pDVCur, pDECur, pGamCur,
          pInVCur, pInECur, pCoreECur, pCoreVTop, pCoreETop, u.S, u.nG, u.mG, u.L, u.i, pOutLens] ∧
        ret = 0⌝ *
      lcRunLvlTraceRO u pPasteBuf pCellsBuf *
      Assn.free pReuseScr (lcRunLvlReuseSpace u.S u.nG) *
      Assn.list pDVCur D.verts * Assn.free (pDVCur + D.verts.length) (u.dvCap - D.verts.length) *
      Assn.list pDECur D.edges * Assn.free (pDECur + D.edges.length) (u.dvCap - D.edges.length) *
      Assn.list pGamCur gam * Assn.free (pGamCur + gam.length) (u.gamCap - gam.length) *
      Assn.list pInVCur inV * Assn.list pInECur inE * Assn.list pCoreECur coreE *
      (if u.i + 1 = u.L then Assn.list pCoreVTop coreV * Assn.list pCoreETop coreE
       else Assn.free pCoreVTop u.nG * Assn.free pCoreETop u.mG) *
      Assn.list pOutLens [D.verts.length, gam.length]

/-! ## 2. Sub-Procedure 5: `lcRunSphereLevels` -/

/-- Total workspace size of `lcRunSphereLevels` for `L = 3 * n + 2` levels:
`pCutOut (8)` + `pTotals (3)` + `pOutLens (2)` + `pRMask (nG)` + `pReuseScr (278*S+159+nG)` +
`pDVFlat (8*L*S)` + `pDVOffs (L+1)` + `pDEFlat (8*L*S)` + `pDEOffs (L+1)` +
`pGamFlat (8*L*S)` + `pGamOffs (L+1)` + `pInVAll (L*nG)` + `pInEAll (L*mG)` +
`pCoreEAll (L*mG)` + `pCoreVTop (nG)` + `pCoreETop (mG)`. -/
def lcRunSphereLevelsSpace (L S nG mG : ℕ) : ℕ :=
  278 * S + 172 + 2 * nG + 24 * L * S + 3 * (L + 1) + L * nG + 2 * L * mG + nG + mG

/-- Deterministic pointer layout inside `pLvlBuf`. -/
structure LcRunLevelsPtrs where
  pCutOut : ℕ
  pTotals : ℕ
  pOutLens : ℕ
  pRMask : ℕ
  pReuseScr : ℕ
  pDVFlat : ℕ
  pDVOffs : ℕ
  pDEFlat : ℕ
  pDEOffs : ℕ
  pGamFlat : ℕ
  pGamOffs : ℕ
  pInVAll : ℕ
  pInEAll : ℕ
  pCoreEAll : ℕ
  pCoreVTop : ℕ
  pCoreETop : ℕ

/-- Build the deterministic pointer layout inside `pLvlBuf`. -/
def lcRunLevelsBuildPtrs (pLvlBuf L S nG mG : ℕ) : LcRunLevelsPtrs :=
  let pCutOut := pLvlBuf
  let pTotals := pLvlBuf + 8
  let pOutLens := pLvlBuf + 11
  let pRMask := pLvlBuf + 13
  let pReuseScr := pLvlBuf + 13 + nG
  let pDVFlat := pLvlBuf + 278 * S + 172 + 2 * nG
  let pDVOffs := pDVFlat + 8 * L * S
  let pDEFlat := pDVOffs + L + 1
  let pDEOffs := pDEFlat + 8 * L * S
  let pGamFlat := pDEOffs + L + 1
  let pGamOffs := pGamFlat + 8 * L * S
  let pInVAll := pGamOffs + L + 1
  let pInEAll := pInVAll + L * nG
  let pCoreEAll := pInEAll + L * mG
  let pCoreVTop := pCoreEAll + L * mG
  let pCoreETop := pCoreVTop + nG
  ⟨pCutOut, pTotals, pOutLens, pRMask, pReuseScr,
    pDVFlat, pDVOffs, pDEFlat, pDEOffs, pGamFlat, pGamOffs,
    pInVAll, pInEAll, pCoreEAll, pCoreVTop, pCoreETop⟩

/-- Run all `L = 3 * n + 2` levels of Stage (d) in one `for` loop (`3` calls per iteration),
then write the final CSR sentinels and level totals `[dvTot, deTot, gamTot]` at `pLvlBuf + 8`. -/
wram_def lcRunSphereLevels (lvlCutP lvlSegsP lvlTraceP : ℕ)
    (pCyl, pCropDesc, pRectDesc, pPrepBuf, pPasteBuf, pCellsBuf,
     s, K, r, n, nG, mG, S, pLvlBuf) {
  L := 3 * n + 2
  pCutOut := pLvlBuf
  pTotals := pLvlBuf + 8
  pOutLens := pLvlBuf + 11
  pRMask := pLvlBuf + 13
  pReuseScr := pLvlBuf + 13 + nG
  pDVFlat := pLvlBuf + 278 * S + 172 + 2 * nG
  pDVOffs := pDVFlat + 8 * (L * S)
  pDEFlat := pDVOffs + L + 1
  pDEOffs := pDEFlat + 8 * (L * S)
  pGamFlat := pDEOffs + L + 1
  pGamOffs := pGamFlat + 8 * (L * S)
  pInVAll := pGamOffs + L + 1
  pInEAll := pInVAll + L * nG
  pCoreEAll := pInEAll + L * mG
  pCoreVTop := pCoreEAll + L * mG
  pCoreETop := pCoreVTop + nG
  dvPos := 0
  dePos := 0
  gamPos := 0
  for i in 0 .. L {
    mem[pDVOffs + i] := dvPos
    mem[pDEOffs + i] := dePos
    mem[pGamOffs + i] := gamPos
    t := lvlCutP(pCyl, pCropDesc, pRectDesc, s, r, n, nG, i, pRMask, pCutOut)
    t := lvlSegsP(pCyl, pCropDesc, pRectDesc, pPrepBuf, s, K, r, n, nG, mG, S, i, pCutOut, pReuseScr)
    t := lvlTraceP(pPasteBuf, pCellsBuf, pReuseScr,
      pDVFlat + dvPos, pDEFlat + dePos, pGamFlat + gamPos,
      pInVAll + i * nG, pInEAll + i * mG, pCoreEAll + i * mG,
      pCoreVTop, pCoreETop, S, nG, mG, L, i, pOutLens)
    dLen := mem[pOutLens + 0]
    gLen := mem[pOutLens + 1]
    dvPos := dvPos + dLen
    dePos := dePos + dLen
    gamPos := gamPos + gLen
  }
  mem[pDVOffs + L] := dvPos
  mem[pDEOffs + L] := dePos
  mem[pGamOffs + L] := gamPos
  mem[pTotals + 0] := dvPos
  mem[pTotals + 1] := dePos
  mem[pTotals + 2] := gamPos
  return 0
}

/-- Input of `lcRunSphereLevels`. -/
structure LcRunSphereLevelsInput where
  ls : List (List ℕ)
  dCrop : List ℕ
  dRect : List ℕ
  bX0 : List ℕ
  bY0 : List ℕ
  selAll : List ℕ
  rails_S : List Path
  A_sph : NodeMap
  fOpen : ℕ
  fOut : ℕ
  sphCells : List Cell
  sphFaceAs : List ℕ
  sphChord : List ℕ
  s : ℕ
  K : ℕ
  r : ℕ
  n : ℕ
  g : ℕ
  nG : ℕ
  mG : ℕ
  S : ℕ
  pBX0 : ℕ
  pBY0 : ℕ
  pSelAll : ℕ
  pRailsS : ℕ

/-- Number of levels `L = 3 * n + 2`. -/
def LcRunSphereLevelsInput.L (u : LcRunSphereLevelsInput) : ℕ := 3 * u.n + 2

/-- Per-level `LcRunLvlCutInput` for level `i` and previous cut-buffer content `oldCut`. -/
def LcRunSphereLevelsInput.cutIn (u : LcRunSphereLevelsInput) (i : ℕ) (oldCut : List ℕ) :
    LcRunLvlCutInput :=
  ⟨u.ls, u.dCrop, u.dRect, u.selAll, oldCut, u.s, u.r, u.n, u.g, u.nG, i, u.S, u.pSelAll⟩

/-- Per-level `LcRunLvlSegsInput` for level `i` using the cut output of level `i`. -/
def LcRunSphereLevelsInput.segsIn (u : LcRunSphereLevelsInput) (i : ℕ) : LcRunLvlSegsInput :=
  let c := (u.cutIn i (List.replicate 8 0)).cutOut
  ⟨u.ls, u.dCrop, u.dRect, u.bX0, u.bY0, u.selAll, u.rails_S,
    u.s, u.K, u.r, u.n, u.g, u.nG, u.mG, u.S, i,
    c.getD 0 0, c.getD 1 0, c.getD 2 0, c.getD 3 0,
    c.getD 4 0, c.getD 5 0, c.getD 6 0, c.getD 7 0,
    u.pBX0, u.pBY0, u.pSelAll, u.pRailsS⟩

/-- Level-`i` glued cycle `D_i`. -/
def LcRunSphereLevelsInput.cycleAt (u : LcRunSphereLevelsInput) (i : ℕ) : Cycle :=
  gluePathsToCycle (u.segsIn i).segs

/-- Level-`i` traced flag cycle `Γ_i`. -/
def LcRunSphereLevelsInput.gamAt (u : LcRunSphereLevelsInput) (i : ℕ) : List ℕ :=
  let isNode := fun v => decide ((lcNodeMaskDet u.A_sph u.nG).getD v 0 ≠ 0)
  let edgeCell := fun e => (lcEdgeCellTabDet u.sphCells u.mG).getD e 0
  traceCycleDet (u.cycleAt i) isNode edgeCell (chordLookup10 u.sphChord)

/-- Level-`i` side mask. -/
noncomputable def LcRunSphereLevelsInput.sideAt (u : LcRunSphereLevelsInput) (i : ℕ) : List ℕ :=
  if h : u.fOpen < u.A_sph.F then
    lcSideMaskDet u.A_sph.toMap (lcFlagsFin u.A_sph (u.gamAt i)) ⟨u.fOpen, h⟩
  else []

/-- Level-`i` inside-vertex mask. -/
noncomputable def LcRunSphereLevelsInput.inVAt (u : LcRunSphereLevelsInput) (i : ℕ) : List ℕ :=
  bandInsideVertMaskDet u.nG u.A_sph (u.sideAt i) u.sphCells u.sphFaceAs (u.cycleAt i)

/-- Level-`i` inside-edge mask. -/
noncomputable def LcRunSphereLevelsInput.inEAt (u : LcRunSphereLevelsInput) (i : ℕ) : List ℕ :=
  bandInsideEdgeMaskDet u.mG (u.sideAt i) u.sphCells u.sphFaceAs (u.cycleAt i)

/-- Level-`i` core-vertex mask. -/
noncomputable def LcRunSphereLevelsInput.coreVAt (u : LcRunSphereLevelsInput) (i : ℕ) : List ℕ :=
  bandCoreVertMaskDet u.nG u.A_sph (u.sideAt i)
    (cycleMarkArray u.A_sph.toMap (lcFlagsFin u.A_sph (u.gamAt i))) u.sphCells u.sphFaceAs

/-- Level-`i` core-edge mask. -/
noncomputable def LcRunSphereLevelsInput.coreEAt (u : LcRunSphereLevelsInput) (i : ℕ) : List ℕ :=
  bandCoreEdgeMaskDet u.mG (u.sideAt i) u.sphCells u.sphFaceAs

/-- All `L` cycles `D` produced by `lcRunSphereLevels`. -/
def LcRunSphereLevelsInput.allD (u : LcRunSphereLevelsInput) : List Cycle :=
  (List.range u.L).map u.cycleAt

/-- All `L` traced flag cycles `Γ` produced by `lcRunSphereLevels`. -/
def LcRunSphereLevelsInput.allGam (u : LcRunSphereLevelsInput) : List (List ℕ) :=
  (List.range u.L).map u.gamAt

/-- All `L` inside-vertex masks produced by `lcRunSphereLevels`. -/
noncomputable def LcRunSphereLevelsInput.allInV (u : LcRunSphereLevelsInput) : List (List ℕ) :=
  (List.range u.L).map u.inVAt

/-- All `L` inside-edge masks produced by `lcRunSphereLevels`. -/
noncomputable def LcRunSphereLevelsInput.allInE (u : LcRunSphereLevelsInput) : List (List ℕ) :=
  (List.range u.L).map u.inEAt

/-- All `L` core-edge masks produced by `lcRunSphereLevels`. -/
noncomputable def LcRunSphereLevelsInput.allCoreE (u : LcRunSphereLevelsInput) : List (List ℕ) :=
  (List.range u.L).map u.coreEAt

/-- Explicit linear cost of `lcRunSphereLevels`: `O((n + 1) * (S + 1))`. -/
def lcRunSphereLevelsCost (L S : ℕ) : ℕ := L * (70000 * S + 38000) + 1000

/-- Read-only tables preserved across `lcRunSphereLevels`. -/
def lcRunSphereLevelsRO (u : LcRunSphereLevelsInput)
    (pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf : ℕ) : Assn :=
  let ops := u.sphCells.map Cell.ports
  let ovs := u.sphCells.map Cell.verts
  let oes := u.sphCells.map Cell.edges
  Assn.list pCyl (encParts u.ls) *
  Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect *
  Assn.list u.pBX0 u.bX0 * Assn.list u.pBY0 u.bY0 *
  Assn.list u.pSelAll u.selAll *
  Assn.list u.pRailsS (Transaction.mk u.rails_S).encode *
  Assn.list (pPrepBuf + 3 * u.nG + 2 * u.mG) (lcRunTxPathOffs u.rails_S) *
  Assn.list (pPasteBuf + lcRunPasteMetaOff) [u.A_sph.F, u.fOpen, u.fOut] *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 0) (mapT0Table u.A_sph.toMap) *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 1) (mapT1Table u.A_sph.toMap) *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 2) (mapT2Table u.A_sph.toMap) *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 3) (nodeMapLabEnc u.A_sph) *
  Assn.list pCellsBuf [u.sphCells.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length] *
  Assn.list (pCellsBuf + 4) (lcNodeMaskDet u.A_sph u.nG) *
  Assn.list (pCellsBuf + u.S + 4) (lcEdgeCellTabDet u.sphCells u.mG) *
  Assn.list (pCellsBuf + 18 * u.S + 5) ovs.flatten *
  Assn.list (pCellsBuf + 22 * u.S + 5) (csrListOffs ovs) *
  Assn.list (pCellsBuf + 26 * u.S + 6) oes.flatten *
  Assn.list (pCellsBuf + 30 * u.S + 6) (csrListOffs oes) *
  Assn.list (pCellsBuf + 34 * u.S + 7) u.sphFaceAs *
  Assn.list (pCellsBuf + 42 * u.S + 7) u.sphChord

/-- Output tables delivered inside `pLvlBuf` by `lcRunSphereLevels`. -/
noncomputable def lcRunSphereLevelsOut (u : LcRunSphereLevelsInput) (pLvlBuf : ℕ) : Assn :=
  let pt := lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG
  let dvs := u.allD.map Cycle.verts
  let des := u.allD.map Cycle.edges
  Assn.list pt.pTotals [dvs.flatten.length, des.flatten.length, u.allGam.flatten.length] *
  Assn.list pt.pDVFlat dvs.flatten *
  Assn.list pt.pDVOffs (csrListOffs dvs) *
  Assn.list pt.pDEFlat des.flatten *
  Assn.list pt.pDEOffs (csrListOffs des) *
  Assn.list pt.pGamFlat u.allGam.flatten *
  Assn.list pt.pGamOffs (csrListOffs u.allGam) *
  Assn.list pt.pInVAll u.allInV.flatten *
  Assn.list pt.pInEAll u.allInE.flatten *
  Assn.list pt.pCoreEAll u.allCoreE.flatten *
  Assn.list pt.pCoreVTop (u.coreVAt (u.L - 1)) *
  Assn.list pt.pCoreETop (u.coreEAt (u.L - 1))

/-- Bundled pure preconditions of `lcRunSphereLevels`. -/
def LcRunSphereLevelsPre (w : ℕ) (u : LcRunSphereLevelsInput)
    (pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf pLvlBuf : ℕ) : Prop :=
  let pt := lcRunLevelsBuildPtrs pLvlBuf u.L u.S u.nG u.mG
  let edgeCell := fun e => (lcEdgeCellTabDet u.sphCells u.mG).getD e 0
  10 ≤ u.n ∧ u.nG ≤ u.S ∧ u.mG ≤ u.S ∧
  u.A_sph.IsValid ∧ u.fOpen < u.A_sph.F ∧ u.A_sph.F ≤ 84 * u.S + 48 ∧
  u.sphCells.length ≤ 4 * u.S ∧
  (u.sphCells.map Cell.verts).flatten.length ≤ 4 * u.S ∧
  (u.sphCells.map Cell.edges).flatten.length ≤ 4 * u.S ∧
  u.sphFaceAs.length = u.sphCells.length ∧ (∀ f ∈ u.sphFaceAs, f < u.A_sph.F) ∧
  u.sphChord.length = 10 * u.sphCells.length ∧
  pPasteBuf + lcRunSpherePasteSpace u.S < 2 ^ w ∧
  pCellsBuf + lcRunSphereCellsSpace u.S < 2 ^ w ∧
  pLvlBuf + lcRunSphereLevelsSpace u.L u.S u.nG u.mG < 2 ^ w ∧
  (∀ i < u.L,
    let jA := u.selAll.getD (2 + i) 0
    let jB := u.selAll.getD (8 * u.n - 3 - i) 0
    let ciV := u.ls.getD (9 + u.g + 1 + i) []
    let rMask := markListMask u.nG ciV
    let rXa := u.ls.getD (9 + 2 * u.s + jA) []
    let rYa := u.ls.getD (9 + 2 * u.s + u.r + jA) []
    let rXb := u.ls.getD (9 + 2 * u.s + jB) []
    let rYb := u.ls.getD (9 + 2 * u.s + u.r + jB) []
    (∀ v ∈ rXa, v < u.nG) ∧ (∀ v ∈ rYa, v < u.nG) ∧
    (∀ v ∈ rXb, v < u.nG) ∧ (∀ v ∈ rYb, v < u.nG) ∧
    lastIdxInMask rMask rXa < rXa.length ∧ lastIdxInMask rMask rYa < rYa.length ∧
    lastIdxInMask rMask rXb < rXb.length ∧ lastIdxInMask rMask rYb < rYb.length ∧
    LcRunLvlSegsPre w (u.segsIn i) pCyl pCropDesc pRectDesc pPrepBuf pt.pCutOut pt.pReuseScr ∧
    (∀ P ∈ (u.segsIn i).segs, 1 ≤ P.verts.length ∧ P.edges.length = P.verts.length - 1) ∧
    ((u.segsIn i).segs.flatMap Path.verts).length ≤ 8 * u.S + 4 ∧
    ((u.segsIn i).segs.flatMap Path.edges).length ≤ 8 * u.S ∧
    (u.cycleAt i).verts.length ≤ 8 * u.S ∧
    (∀ v ∈ (u.cycleAt i).verts, v < u.nG) ∧
    (∀ e ∈ (u.cycleAt i).edges, e < u.mG ∧ 10 * edgeCell e + 10 ≤ u.sphChord.length) ∧
    (∀ z ∈ u.gamAt i, z < u.A_sph.F))

/-- Specification of `lcRunSphereLevels`. -/
noncomputable def lcRunSphereLevelsSpec (w : ℕ) : Spec LcRunSphereLevelsInput where
  pre := fun u args =>
    ⨆ (pCyl : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pPrepBuf : ℕ) (pPasteBuf : ℕ) (pCellsBuf : ℕ)
      (pLvlBuf : ℕ),
      ⌜args = [pCyl, pCropDesc, pRectDesc, pPrepBuf, pPasteBuf, pCellsBuf,
          u.s, u.K, u.r, u.n, u.nG, u.mG, u.S, pLvlBuf] ∧
        LcRunSphereLevelsPre w u pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf pLvlBuf⌝ *
      lcRunSphereLevelsRO u pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf *
      Assn.free pLvlBuf (lcRunSphereLevelsSpace u.L u.S u.nG u.mG)
  post := fun u args ret =>
    ⨆ (pCyl : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pPrepBuf : ℕ) (pPasteBuf : ℕ) (pCellsBuf : ℕ)
      (pLvlBuf : ℕ),
      ⌜args = [pCyl, pCropDesc, pRectDesc, pPrepBuf, pPasteBuf, pCellsBuf,
          u.s, u.K, u.r, u.n, u.nG, u.mG, u.S, pLvlBuf] ∧
        ret = 0⌝ *
      lcRunSphereLevelsRO u pCyl pCropDesc pRectDesc pPrepBuf pPasteBuf pCellsBuf *
      lcRunSphereLevelsOut u pLvlBuf

/-! ## 3. Deterministic Stage (d) Layout and Sub-Procedure 6: `lcRunSphereWriteDesc` -/

/-- Total workspace words allocated starting at `hp` for Stage (d) (`lcRunSphere`):
- `hp .. hp + 75`: 75-word descriptor `lcRunSphereDesc`;
- `pPrepBuf`: `3 * nG + 2 * mG + 8 * n` words;
- `pChordsBuf`: `lcRunSphereChordsSpace S = 215 * S + 285` words;
- `pMapBuf`: `lcRunSphereMapSpace S = 3430 * S + 2058` words;
- `pLvlBuf`: `lcRunSphereLevelsSpace (3 * n + 2) S nG mG` words. -/
def lcRunSphereTotalSpace (n nG mG S : ℕ) : ℕ :=
  75 + (3 * nG + 2 * mG + 8 * n) + lcRunSphereChordsSpace S + lcRunSphereMapSpace S +
  lcRunSphereLevelsSpace (3 * n + 2) S nG mG

/-- Base address of `pPrepBuf` inside the Stage (d) workspace. -/
def lcRunSphPrepPtr (hp : ℕ) : ℕ := hp + 75

/-- Base address of `pChordsBuf` inside the Stage (d) workspace. -/
def lcRunSphChordsPtr (hp n nG mG : ℕ) : ℕ := hp + 75 + 3 * nG + 2 * mG + 8 * n

/-- Base address of `pWork` inside `pChordsBuf`. -/
def lcRunSphWorkPtr (hp n nG mG S : ℕ) : ℕ :=
  lcRunSphChordsPtr hp n nG mG + 24 + 14 * S + 137

/-- Base address of `pMapBuf` inside the Stage (d) workspace. -/
def lcRunSphMapPtr (hp n nG mG S : ℕ) : ℕ :=
  lcRunSphChordsPtr hp n nG mG + lcRunSphereChordsSpace S

/-- Base address of `pLvlBuf` inside the Stage (d) workspace. -/
def lcRunSphLvlPtr (hp n nG mG S : ℕ) : ℕ :=
  lcRunSphMapPtr hp n nG mG S + lcRunSphereMapSpace S

/-- Construct the full 43-field `LcRunSpherePtrs` structure deterministically from
`(hp, n, nG, mG, S)` with `pDesc = hp`. -/
def lcRunSphereBuildPtrs (hp n nG mG S : ℕ) : LcRunSpherePtrs :=
  let pWork := lcRunSphWorkPtr hp n nG mG S
  let pB0 := pWork + 33 * S + 15
  let blk := lcRunChordPieceBlockSpace S
  let pMapBuf := lcRunSphMapPtr hp n nG mG S
  let pPasteBuf := pMapBuf + lcRunMapPasteOff S
  let pCellsBuf := pMapBuf + lcRunMapCellsOff S
  let pLvlBuf := lcRunSphLvlPtr hp n nG mG S
  let ptLvl := lcRunLevelsBuildPtrs pLvlBuf (3 * n + 2) S nG mG
  { pDesc := hp
    pXb := pWork + S
    pYb := pWork + 2 * S + 2
    pInG1 := pWork + 3 * S + 4
    pInG2 := pWork + 4 * S + 4
    pOmC := pWork + 5 * S + 4
    pLam := pWork + 6 * S + 4
    pW1Phi := pB0
    pW1Nds := pB0 + 4 * S
    pS1Phi := pB0 + blk
    pS1Nds := pB0 + blk + 4 * S
    pW2Phi := pB0 + 2 * blk
    pW2Nds := pB0 + 2 * blk + 4 * S
    pS2Phi := pB0 + 3 * blk
    pS2Nds := pB0 + 3 * blk + 4 * S
    pSphT0 := pPasteBuf + lcRunPasteSphTabOff S 0
    pSphT1 := pPasteBuf + lcRunPasteSphTabOff S 1
    pSphT2 := pPasteBuf + lcRunPasteSphTabOff S 2
    pSphLb := pPasteBuf + lcRunPasteSphTabOff S 3
    pSphNodeMask := pCellsBuf + 4
    pSphEdgeCell := pCellsBuf + S + 4
    pSphFace := pCellsBuf + 2 * S + 4
    pSphNp := pCellsBuf + 6 * S + 4
    pSphPF := pCellsBuf + 10 * S + 4
    pSphPO := pCellsBuf + 14 * S + 4
    pSphVF := pCellsBuf + 18 * S + 5
    pSphVO := pCellsBuf + 22 * S + 5
    pSphEF := pCellsBuf + 26 * S + 6
    pSphEO := pCellsBuf + 30 * S + 6
    pSphFA := pCellsBuf + 34 * S + 7
    pSphFB := pCellsBuf + 38 * S + 7
    pSphChord := pCellsBuf + 42 * S + 7
    pDVFlat := ptLvl.pDVFlat
    pDVOffs := ptLvl.pDVOffs
    pDEFlat := ptLvl.pDEFlat
    pDEOffs := ptLvl.pDEOffs
    pGamFlat := ptLvl.pGamFlat
    pGamOffs := ptLvl.pGamOffs
    pInVAll := ptLvl.pInVAll
    pInEAll := ptLvl.pInEAll
    pCoreEAll := ptLvl.pCoreEAll
    pCoreVTop := ptLvl.pCoreVTop
    pCoreETop := ptLvl.pCoreETop }

/-- Write slots `0..39` of the 75-word Stage (d) descriptor at `hp` (4 calls to `lcWrite10`). -/
wram_def lcRunSphereWriteDescA (write10 : ℕ) (hp, pWork, pPasteBuf, pCellsBuf, pLvlBuf, n, nG, mG, S) {
  pB0 := pWork + 33 * S + 15
  blk := 37 * S + 18
  pB1 := pB0 + blk
  pB2 := pB1 + blk
  pB3 := pB2 + blk
  t := write10(hp, 0,
    pWork + S, pWork + 2 * S + 2, pWork + 3 * S + 4, pWork + 4 * S + 4,
    pWork + 5 * S + 4, pWork + 6 * S + 4,
    pB0, pB0 + 4 * S, pB1, pB1 + 4 * S)
  tabCap := 84 * S + 48
  pSphT0 := pPasteBuf + 4 * S + 18
  pSphT1 := pSphT0 + tabCap
  pSphT2 := pSphT1 + tabCap
  pSphLb := pSphT2 + tabCap
  t := write10(hp, 10,
    pB2, pB2 + 4 * S, pB3, pB3 + 4 * S,
    pSphT0, pSphT1, pSphT2, pSphLb, pCellsBuf + 4, pCellsBuf + S + 4)
  t := write10(hp, 20,
    pCellsBuf + 2 * S + 4, pCellsBuf + 6 * S + 4, pCellsBuf + 10 * S + 4, pCellsBuf + 14 * S + 4,
    pCellsBuf + 18 * S + 5, pCellsBuf + 22 * S + 5, pCellsBuf + 26 * S + 6, pCellsBuf + 30 * S + 6,
    pCellsBuf + 34 * S + 7, pCellsBuf + 38 * S + 7)
  L := 3 * n + 2
  pDVFlat := pLvlBuf + 278 * S + 172 + 2 * nG
  pDVOffs := pDVFlat + 8 * (L * S)
  pDEFlat := pDVOffs + L + 1
  pDEOffs := pDEFlat + 8 * (L * S)
  pGamFlat := pDEOffs + L + 1
  pGamOffs := pGamFlat + 8 * (L * S)
  pInVAll := pGamOffs + L + 1
  pInEAll := pInVAll + L * nG
  pCoreEAll := pInEAll + L * mG
  t := write10(hp, 30,
    pCellsBuf + 42 * S + 7, pDVFlat, pDVOffs, pDEFlat, pDEOffs,
    pGamFlat, pGamOffs, pInVAll, pInEAll, pCoreEAll)
  return 0
}

/-- Write slots `40..74` of the 75-word Stage (d) descriptor at `hp`
(3 calls to `lcWrite10` + 5 direct stores). -/
wram_def lcRunSphereWriteDescB (write10 : ℕ)
    (hp, pRectDesc, pWork, pPasteBuf, pCellsBuf, pLvlBuf, n, nG, mG, S) {
  L := 3 * n + 2
  pCoreVTop := pLvlBuf + 278 * S + 172 + 2 * nG + 24 * (L * S) + 3 * L + 3 + L * nG + 2 * (L * mG)
  pCoreETop := pCoreVTop + nG
  pBMeta := pWork + 10 * S + 8
  fa := mem[pBMeta + 0]
  lenInG1 := mem[pBMeta + 1]
  lenInG2 := mem[pBMeta + 2]
  fSph := mem[pPasteBuf + 9]
  fOpen := mem[pPasteBuf + 10]
  fOut := mem[pPasteBuf + 11]
  lenInX := mem[pRectDesc + 34]
  lenInR := mem[pRectDesc + 35]
  lenInY := mem[pRectDesc + 36]
  lenInL := mem[pRectDesc + 37]
  lenXb := lenInX + 2
  lenYb := lenInY + 2
  lenOmC := lenXb + lenInG1 + lenYb + lenInG2
  lenLam := lenXb + lenInR + lenYb + lenInL
  t := write10(hp, 40,
    pCoreVTop, pCoreETop, fa, fOpen, fOut, lenXb, lenYb, lenInG1, lenInG2, lenOmC)
  blk := 37 * S + 18
  m0 := pWork + 33 * S + 15 + 37 * S + 12
  w1i1 := mem[m0 + 0]
  w1i2 := mem[m0 + 1]
  w1n := mem[m0 + 5]
  w1p := w1n - 1
  m1 := m0 + blk
  s1i1 := mem[m1 + 0]
  s1i2 := mem[m1 + 1]
  s1n := mem[m1 + 5]
  s1p := s1n - 1
  m2 := m1 + blk
  w2i1 := mem[m2 + 0]
  t := write10(hp, 50, lenLam, w1i1, w1i2, w1p, w1n, s1i1, s1i2, s1p, s1n, w2i1)
  w2i2 := mem[m2 + 1]
  w2n := mem[m2 + 5]
  w2p := w2n - 1
  m3 := m2 + blk
  s2i1 := mem[m3 + 0]
  s2i2 := mem[m3 + 1]
  s2n := mem[m3 + 5]
  s2p := s2n - 1
  kc := mem[pCellsBuf + 0]
  tp := mem[pCellsBuf + 1]
  t := write10(hp, 60, w2i2, w2p, w2n, s2i1, s2i2, s2p, s2n, fSph, kc, tp)
  tv := mem[pCellsBuf + 2]
  te := mem[pCellsBuf + 3]
  dvTot := mem[pLvlBuf + 8]
  deTot := mem[pLvlBuf + 9]
  gamTot := mem[pLvlBuf + 10]
  mem[hp + 70] := tv
  mem[hp + 71] := te
  mem[hp + 72] := dvTot
  mem[hp + 73] := deTot
  mem[hp + 74] := gamTot
  return 0
}

/-- Write the entire 75-word Stage (d) descriptor at `hp` (2 calls: `descAP`, `descBP`). -/
wram_def lcRunSphereWriteDesc (descAP descBP : ℕ) (hp, pRectDesc, n, nG, mG, S) {
  pChordsBuf := hp + 75 + 3 * nG + 2 * mG + 8 * n
  pWork := pChordsBuf + 14 * S + 161
  pMapBuf := pChordsBuf + 215 * S + 285
  pPasteBuf := pMapBuf + 656 * S + 485
  pCellsBuf := pPasteBuf + 2692 * S + 1566
  pLvlBuf := pMapBuf + 3430 * S + 2058
  t := descAP(hp, pWork, pPasteBuf, pCellsBuf, pLvlBuf, n, nG, mG, S)
  t := descBP(hp, pRectDesc, pWork, pPasteBuf, pCellsBuf, pLvlBuf, n, nG, mG, S)
  return 0
}

/-- Constant cost of `lcRunSphereWriteDescA`. -/
def lcRunSphereWriteDescACost : ℕ := 900

/-- Constant cost of `lcRunSphereWriteDescB`. -/
def lcRunSphereWriteDescBCost : ℕ := 1100

/-- Constant cost of `lcRunSphereWriteDesc`. -/
def lcRunSphereWriteDescCost : ℕ := 2200

/-- Input of `lcRunSphereWriteDescA`. -/
structure LcRunSphereDescAInput where
  hp : ℕ
  n : ℕ
  nG : ℕ
  mG : ℕ
  S : ℕ

/-- The first 40 words of the Stage (d) descriptor (`pXb .. pCoreEAll`). -/
def LcRunSphereDescAInput.words (u : LcRunSphereDescAInput) : List ℕ :=
  let pt := lcRunSphereBuildPtrs u.hp u.n u.nG u.mG u.S
  [ pt.pXb, pt.pYb, pt.pInG1, pt.pInG2, pt.pOmC, pt.pLam,
    pt.pW1Phi, pt.pW1Nds, pt.pS1Phi, pt.pS1Nds, pt.pW2Phi, pt.pW2Nds, pt.pS2Phi, pt.pS2Nds,
    pt.pSphT0, pt.pSphT1, pt.pSphT2, pt.pSphLb, pt.pSphNodeMask, pt.pSphEdgeCell,
    pt.pSphFace, pt.pSphNp, pt.pSphPF, pt.pSphPO, pt.pSphVF, pt.pSphVO, pt.pSphEF, pt.pSphEO,
    pt.pSphFA, pt.pSphFB, pt.pSphChord,
    pt.pDVFlat, pt.pDVOffs, pt.pDEFlat, pt.pDEOffs, pt.pGamFlat, pt.pGamOffs,
    pt.pInVAll, pt.pInEAll, pt.pCoreEAll ]

/-- Specification of `lcRunSphereWriteDescA`. -/
def lcRunSphereWriteDescASpec (w : ℕ) : Spec LcRunSphereDescAInput where
  pre := fun u args =>
    let pWork := lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S
    let pMapBuf := lcRunSphMapPtr u.hp u.n u.nG u.mG u.S
    let pPasteBuf := pMapBuf + lcRunMapPasteOff u.S
    let pCellsBuf := pMapBuf + lcRunMapCellsOff u.S
    let pLvlBuf := lcRunSphLvlPtr u.hp u.n u.nG u.mG u.S
    ⌜args = [u.hp, pWork, pPasteBuf, pCellsBuf, pLvlBuf, u.n, u.nG, u.mG, u.S] ∧
      u.hp + lcRunSphereTotalSpace u.n u.nG u.mG u.S < 2 ^ w ∧
      278 < 2 ^ w⌝ *
    Assn.free u.hp 75
  post := fun u args ret =>
    let pWork := lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S
    let pMapBuf := lcRunSphMapPtr u.hp u.n u.nG u.mG u.S
    let pPasteBuf := pMapBuf + lcRunMapPasteOff u.S
    let pCellsBuf := pMapBuf + lcRunMapCellsOff u.S
    let pLvlBuf := lcRunSphLvlPtr u.hp u.n u.nG u.mG u.S
    ⌜args = [u.hp, pWork, pPasteBuf, pCellsBuf, pLvlBuf, u.n, u.nG, u.mG, u.S] ∧
      ret = 0⌝ *
    Assn.list u.hp (u.words ++ List.replicate 35 0)

/-- Input of `lcRunSphereWriteDescB`. -/
structure LcRunSphereDescBInput where
  hp : ℕ
  n : ℕ
  nG : ℕ
  mG : ℕ
  S : ℕ
  pref40 : List ℕ
  dRect : List ℕ
  lenInX : ℕ
  lenInR : ℕ
  lenInY : ℕ
  lenInL : ℕ
  fa : ℕ
  lenInG1 : ℕ
  lenInG2 : ℕ
  fSph : ℕ
  fOpen : ℕ
  fOut : ℕ
  meta0 : List ℕ
  meta1 : List ℕ
  meta2 : List ℕ
  meta3 : List ℕ
  kc : ℕ
  tp : ℕ
  tv : ℕ
  te : ℕ
  dvTot : ℕ
  deTot : ℕ
  gamTot : ℕ

/-- The last 35 words of the Stage (d) descriptor (`pCoreVTop .. gamTot`). -/
def LcRunSphereDescBInput.tail35 (u : LcRunSphereDescBInput) : List ℕ :=
  let pt := lcRunSphereBuildPtrs u.hp u.n u.nG u.mG u.S
  let lenXb := u.lenInX + 2
  let lenYb := u.lenInY + 2
  let lenOmC := lenXb + u.lenInG1 + lenYb + u.lenInG2
  let lenLam := lenXb + u.lenInR + lenYb + u.lenInL
  [ pt.pCoreVTop, pt.pCoreETop, u.fa, u.fOpen, u.fOut,
    lenXb, lenYb, u.lenInG1, u.lenInG2, lenOmC, lenLam,
    u.meta0[0]!, u.meta0[1]!, u.meta0[5]! - 1, u.meta0[5]!,
    u.meta1[0]!, u.meta1[1]!, u.meta1[5]! - 1, u.meta1[5]!,
    u.meta2[0]!, u.meta2[1]!, u.meta2[5]! - 1, u.meta2[5]!,
    u.meta3[0]!, u.meta3[1]!, u.meta3[5]! - 1, u.meta3[5]!,
    u.fSph, u.kc, u.tp, u.tv, u.te, u.dvTot, u.deTot, u.gamTot ]

/-- Read-only metadata blocks read by `lcRunSphereWriteDescB`. -/
def lcRunSphereDescBRO (u : LcRunSphereDescBInput) (pRectDesc : ℕ) : Assn :=
  let pWork := lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S
  let blk := lcRunChordPieceBlockSpace u.S
  let pM0 := pWork + 33 * u.S + 15 + 37 * u.S + 12
  let pMapBuf := lcRunSphMapPtr u.hp u.n u.nG u.mG u.S
  let pPasteBuf := pMapBuf + lcRunMapPasteOff u.S
  let pCellsBuf := pMapBuf + lcRunMapCellsOff u.S
  let pLvlBuf := lcRunSphLvlPtr u.hp u.n u.nG u.mG u.S
  Assn.list pRectDesc u.dRect *
  Assn.list (pWork + 10 * u.S + 8) [u.fa, u.lenInG1, u.lenInG2] *
  Assn.list pM0 u.meta0 *
  Assn.list (pM0 + blk) u.meta1 *
  Assn.list (pM0 + 2 * blk) u.meta2 *
  Assn.list (pM0 + 3 * blk) u.meta3 *
  Assn.list (pPasteBuf + lcRunPasteMetaOff) [u.fSph, u.fOpen, u.fOut] *
  Assn.list pCellsBuf [u.kc, u.tp, u.tv, u.te] *
  Assn.list (pLvlBuf + 8) [u.dvTot, u.deTot, u.gamTot]

/-- Specification of `lcRunSphereWriteDescB`. -/
def lcRunSphereWriteDescBSpec (w : ℕ) : Spec LcRunSphereDescBInput where
  pre := fun u args =>
    ⨆ (pRectDesc : ℕ),
      let pWork := lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S
      let pMapBuf := lcRunSphMapPtr u.hp u.n u.nG u.mG u.S
      let pPasteBuf := pMapBuf + lcRunMapPasteOff u.S
      let pCellsBuf := pMapBuf + lcRunMapCellsOff u.S
      let pLvlBuf := lcRunSphLvlPtr u.hp u.n u.nG u.mG u.S
      ⌜args = [u.hp, pRectDesc, pWork, pPasteBuf, pCellsBuf, pLvlBuf, u.n, u.nG, u.mG, u.S] ∧
        u.pref40.length = 40 ∧ u.dRect.length = 38 ∧
        u.dRect[34]! = u.lenInX ∧ u.dRect[35]! = u.lenInR ∧
        u.dRect[36]! = u.lenInY ∧ u.dRect[37]! = u.lenInL ∧
        u.meta0.length = 6 ∧ u.meta1.length = 6 ∧ u.meta2.length = 6 ∧ u.meta3.length = 6 ∧
        1 ≤ u.meta0[5]! ∧ 1 ≤ u.meta1[5]! ∧ 1 ≤ u.meta2[5]! ∧ 1 ≤ u.meta3[5]! ∧
        u.lenInX + 2 + u.lenInG1 + (u.lenInY + 2) + u.lenInG2 < 2 ^ w ∧
        u.lenInX + 2 + u.lenInR + (u.lenInY + 2) + u.lenInL < 2 ^ w ∧
        pRectDesc + 38 < 2 ^ w ∧
        u.hp + lcRunSphereTotalSpace u.n u.nG u.mG u.S < 2 ^ w ∧
        278 < 2 ^ w⌝ *
      lcRunSphereDescBRO u pRectDesc *
      Assn.list u.hp (u.pref40 ++ List.replicate 35 0)
  post := fun u args ret =>
    ⨆ (pRectDesc : ℕ),
      let pWork := lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S
      let pMapBuf := lcRunSphMapPtr u.hp u.n u.nG u.mG u.S
      let pPasteBuf := pMapBuf + lcRunMapPasteOff u.S
      let pCellsBuf := pMapBuf + lcRunMapCellsOff u.S
      let pLvlBuf := lcRunSphLvlPtr u.hp u.n u.nG u.mG u.S
      ⌜args = [u.hp, pRectDesc, pWork, pPasteBuf, pCellsBuf, pLvlBuf, u.n, u.nG, u.mG, u.S] ∧
        ret = 0⌝ *
      lcRunSphereDescBRO u pRectDesc *
      Assn.list u.hp (u.pref40 ++ u.tail35)

/-- Specification of the composed 2-call `lcRunSphereWriteDesc`. -/
def lcRunSphereWriteDescSpec (w : ℕ) : Spec LcRunSphereDescBInput where
  pre := fun u args =>
    ⨆ (pRectDesc : ℕ),
      ⌜args = [u.hp, pRectDesc, u.n, u.nG, u.mG, u.S] ∧
        u.pref40 = (LcRunSphereDescAInput.mk u.hp u.n u.nG u.mG u.S).words ∧
        u.dRect.length = 38 ∧
        u.dRect[34]! = u.lenInX ∧ u.dRect[35]! = u.lenInR ∧
        u.dRect[36]! = u.lenInY ∧ u.dRect[37]! = u.lenInL ∧
        u.meta0.length = 6 ∧ u.meta1.length = 6 ∧ u.meta2.length = 6 ∧ u.meta3.length = 6 ∧
        1 ≤ u.meta0[5]! ∧ 1 ≤ u.meta1[5]! ∧ 1 ≤ u.meta2[5]! ∧ 1 ≤ u.meta3[5]! ∧
        u.lenInX + 2 + u.lenInG1 + (u.lenInY + 2) + u.lenInG2 < 2 ^ w ∧
        u.lenInX + 2 + u.lenInR + (u.lenInY + 2) + u.lenInL < 2 ^ w ∧
        pRectDesc + 38 < 2 ^ w ∧
        u.hp + lcRunSphereTotalSpace u.n u.nG u.mG u.S < 2 ^ w ∧
        3430 < 2 ^ w⌝ *
      lcRunSphereDescBRO u pRectDesc *
      Assn.free u.hp 75
  post := fun u args ret =>
    ⨆ (pRectDesc : ℕ),
      ⌜args = [u.hp, pRectDesc, u.n, u.nG, u.mG, u.S] ∧ ret = 0⌝ *
      lcRunSphereDescBRO u pRectDesc *
      Assn.list u.hp (u.pref40 ++ u.tail35)

end

end MinorDecomp
