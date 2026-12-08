/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostFacts
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostSize
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostCore
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoEmitNear
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoEmitOut
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoEmitRec
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoEmitRend
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereHelpers
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePaste
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Sub-Procedures and Interface (`BandAlgoLetterCrossRunHostSpecs`)

Definitions only (no proofs). This file imports every sub-procedure specification, the bridge to
the pure facts, and the memory and cost budgets used to compose the top-level Stage (e)
projective-plane host builder `lcRunHost` (`letterCrossHostDet`, calls 22–24 of the crosscap
Lemma 10.7 program). The list below names, for each of the 19 sub-procedures and the 3 shared
helpers, the theorem that proves it meets its spec.

## The Stage (e) Sub-Procedures, in Call Order

Pure bridge theorem:
- `lcRunHostFacts_of_pre` (`MinorDecomp/Nest/BandAlgoLetterCrossRunHostFacts.lean`;
  helper lemmas in `MinorDecomp/Nest/BandAlgoLetterCrossRunHostFactsAux.lean`; shared definitions
  in `MinorDecomp/Nest/BandAlgoLetterCrossRunHostDefs.lean`). Derives `LcRunHostFacts idx st`
  from `Lemma107Pre wallBandStepD idx`, `idx.ℓ = .crosscap`, and `LcRunValidStrip idx st`.

Top-level 6-call sequence for `lcRunHost (p, n, cylPtr, pCrDesc, pRcDesc, pRfDesc, pSpDesc, hp)`:
1. `lcRunHostReadSize (n, pCrDesc, pRcDesc, pRfDesc)`: `lcRunHostReadSize_meets` in
   `MinorDecomp/Nest/BandAlgoLetterCrossRunHostSize.lean`.
   - Spec: `lcRunHostReadSizeSpec w`, cost `lcRunHostReadSizeCost` (`240`).
   - Returns `S = lcRunHostSize idx st` (15 Stage (a)–(c) descriptor summands + `idx.n` + 1;
     `1 ≤ S` and `lcRunHostSize idx st ≤ lcRunSphereSize idx st`).
   - Heap partition carved from `[hp, hp + 3 + 18380 * S)`:
     - `[hp, hp + 3)`: 3-word Stage (e) descriptor `[pHostEnc, hLen, 0]` (`hs.holeIdx.1 = 0`
       by `hFacts.hPaste.2.2.1`);
     - `pHostEnc := hp + 3`, size `2300 * S` (`lcRunHostEncCap`);
     - `pEmitScr := pHostEnc + 2300 * S`, size `280 * S` (`lcRunHostEmitScrSpace`);
     - `pCore := pEmitScr + 280 * S`, size `15800 * S` (`lcRunHostCoreSpace`);
     - `newHp := pCore + 15800 * S = hp + 3 + 18380 * S`.
2. `lcRunHostCore (n, pCrDesc, pRcDesc, pRfDesc, pSpDesc, pCore)`:
   `lcRunHostCore_meets` in `MinorDecomp/Nest/BandAlgoLetterCrossRunHostCore.lean`.
   - Spec: `lcRunHostCoreSpec w`, cost `lcRunHostCoreCost idx st` (`1550000 * S`),
     workspace `lcRunHostCoreSpace idx st` (`15800 * S`).
   - Returns `S` and leaves `lcRunHostCoreLive idx st pCore pHMap * junkCore ≤
     Assn.block pCore (15800 * S)` with `pHMap + res.1.encode.length < 2 ^ w`.
   - Note on `lcRunHostCoreSpec` side condition `idx.S.graph.n + 1 < 2 ^ w`: follows from heap
     disjointness of `Assn.list ptCr.pDesc` (length 46) and `Assn.list ptRc.pZMask` (length
     `idx.S.graph.n`) together with `ptCr.Fits` and `ptRc.Fits`.
   - Internally calls:
     - 2a. `lcRunHostReadSize`: `lcRunHostReadSize_meets`
       (`BandAlgoLetterCrossRunHostSize.lean`).
     - 2b. `lcRunHostDoSkel`: `lcRunHostDoSkel_meets`
       (`BandAlgoLetterCrossRunHostDoSkel.lean`), calling:
       - `lcRunHostSkel`: `lcRunHostSkel_meets`
         (`BandAlgoLetterCrossRunHostSkel.lean`).
         Base/helper callees: `"bl.copyOff"`, `"lcCrossHostLists"`, `lcRunWriteCrossBase`,
         `"bandBuildSkel"`.
     - 2c. `lcRunHostDoPeelA`: `lcRunHostDoPeelA_meets`
       (`BandAlgoLetterCrossRunHostDoPeelA.lean`), calling:
       - `lcRunHostPeelFar`: `lcRunHostPeelFar_meets`
         (`BandAlgoLetterCrossRunHostPeelFar.lean`), calling:
         - `lcRunHostTwoChordCycle`: `lcRunHostTwoChordCycle_meets`
           (`BandAlgoLetterCrossRunHostCycle.lean`).
         Base callees: `"lcPeelCycle"`, `"bp.emitMap"`.
     - 2d. `lcRunHostDoPeelR`: `lcRunHostDoPeelR_meets`
       (`BandAlgoLetterCrossRunHostDoPeelR.lean`), calling `lcRunHostPeelFar` (2c).
     - 2e. `lcRunHostDoPeelN`: `lcRunHostDoPeelN_meets`
       (`BandAlgoLetterCrossRunHostDoPeelN.lean`), calling:
       - `lcRunHostPeelNear`: `lcRunHostPeelNear_meets`
         (`BandAlgoLetterCrossRunHostPeelNear.lean`).
         Base callees: `"bl.copyOff"`, `"lcPeelNearMap"`, `"bp.emitMap"`.
     - 2f. `lcRunHostDoPaste`: `lcRunHostDoPaste_meets`
       (`BandAlgoLetterCrossRunHostDoPaste.lean`, helper `lcRunHostDoPasteAux_meets` in
       `BandAlgoLetterCrossRunHostDoPasteAux.lean`), calling:
       - `lcRunHostPaste`: `lcRunHostPaste_meets`
         (`BandAlgoLetterCrossRunHostPaste.lean`).
         Base/helper callees: `"lcCrossHostFlags"`, `lcRunRange`, `lhRunPasteRing`.
       - `lcRunHostWriteHdr`: `lcRunHostWriteHdr_meets`
         (`BandAlgoLetterCrossRunHostWriteHdr.lean`, leaf).
3. `lcRunHostDoEmitNear (pSpDesc, pCore, S, pEmitScr)`: `lcRunHostDoEmitNear_meets`
   in `MinorDecomp/Nest/BandAlgoLetterCrossRunHostDoEmitNear.lean`.
   - Spec: `lcRunHostDoEmitNearSpec w`, cost `lcRunHostDoEmitNearCost idx st` (`80000 * S`).
   - Internally calls:
     - 3a. `lcRunHostEmitNear`: `lcRunHostEmitNear_meets`
       (`BandAlgoLetterCrossRunHostEmit.lean`).
       Base callees: `"lcFlagLabels"`, `"bl.copyOff"`, `"lcEmitFarCells"`.
4. `lcRunHostDoEmitOut (pCrDesc, pRfDesc, pCore, S, pEmitScr)`:
   `lcRunHostDoEmitOut_meets` in `MinorDecomp/Nest/BandAlgoLetterCrossRunHostDoEmitOut.lean`.
   - Spec: `lcRunHostDoEmitOutSpec w`, cost `lcRunHostDoEmitOutCost idx st` (`10000 * S`).
   - Base callee: `"lcEmitFarCells"`.
5. `lcRunHostDoEmitRec (pRcDesc, pRfDesc, pCore, S, pEmitScr)`:
   `lcRunHostDoEmitRec_meets` in `MinorDecomp/Nest/BandAlgoLetterCrossRunHostDoEmitRec.lean`.
   - Spec: `lcRunHostDoEmitRecSpec w`, cost `lcRunHostDoEmitRecCost idx st` (`10000 * S`).
   - Base callee: `"lcEmitFarCells"`.
6. `lcRunHostDoEmitRend (pCrDesc, pCore, S, pEmitScr, pHostEnc)`:
   `lcRunHostDoEmitRend_meets` in `MinorDecomp/Nest/BandAlgoLetterCrossRunHostDoEmitRend.lean`.
   - Spec: `lcRunHostDoEmitRendSpec w`, cost `lcRunHostDoEmitRendCost idx st` (`180000 * S`).
   - Returns `hLen = hs.H.encode.length` and writes `Assn.list pHostEnc hs.H.encode`.
   - Internally calls:
     - 6a. `lcRunHostEmitRend`: `lcRunHostEmitRend_meets`
       (`BandAlgoLetterCrossRunHostEmit.lean`).
       Base callee: `"lcBuildHostRend"`.

## Shared Helpers & Base-Module Callees for Linking

Shared helpers, which are not procedures of `bandLetterCrossMod`, so the Stage (e) module includes
them:
- `lcRunWriteCrossBase` (`lcRunWriteCrossBase_meets`, `BandAlgoLetterCrossRunSphereHelpers.lean`;
  calls `"lcWrite10"`).
- `lcRunRange` (`lcRunRange_meets`, `BandAlgoLetterCrossRunSphereHelpers.lean`; leaf).
- `lhRunPasteRing` (`lhRunPasteRing_meets`, `BandAlgoLetterHandleRunSpherePaste.lean`;
  calls `"bp.pcPeriod"`, `"lb.simplePaste"`, `"lb.remapFlags"`).

Base library callees that are procedures of `bandLetterCrossMod` (resolved via
`l107CloseRenameOwned`):
- `"bl.copyOff"` (`bandLayersMod`)
- `"bp.emitMap"`, `"bandBuildSkel"`, `"bp.pcPeriod"` (`bandPasteMod`)
- `"lb.simplePaste"`, `"lb.remapFlags"` (`bandLetterBuildMod`)
- `"lcFlagLabels"`, `"lcWrite10"` (`lcGlueBaseMod`)
- `"lcPeelCycle"`, `"lcPeelNearMap"` (`lcGlueChordsMod`)
- `"lcCrossHostLists"`, `"lcCrossHostFlags"`, `"lcEmitFarCells"`, `"lcBuildHostRend"`
  (`lcGlueHostMod`)

## Budget & Footprint Note for `lcRunMainHostSpec`

The 6-call composition uses `lcRunHostTotalSpace idx st = 3 + 18380 * lcRunHostSize idx st`
words of heap (`≤ 18500 * lcRunHostSize idx st`) and at most
`lcRunHostTotalCost idx st = 1850000 * lcRunHostSize idx st` time steps.
Because `lcRunValidStrip idx st` does not bound `st.R_st.map.F` directly, `lcRunHostSize idx st`
cannot be bounded by `lemma107Cost C_host idx` from `LcRunValidStrip` alone; instead, exactly as
Stage (d) (`lcRunSphereSpace`/`lcRunSphereCost`/`lcRunSphereCapC`) and Stage (f)
(`lcRunOutSpace`/`lcRunOutCost`/`lcRunOutCapC`) in `BandAlgoLetterCrossRunMainAux.lean`,
`lcRunHostSize idx st ≤ lcRunSphereSize idx st`, so the Stage (a)–(c) footprint theorem in
`BandAlgoLetterCrossRunMainFootprint.lean` bounds both `lcRunHostTotalSpace` and
`lcRunHostTotalCost` by `1850000 * (700000 * C_strip p + 4100000) * inSz`.
-/

namespace MinorDecomp

@[expose] public section

/-- Encoded host-rendition output buffer capacity: `2300 * lcRunHostSize idx st`. -/
noncomputable def lcRunHostEncCap (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  2300 * lcRunHostSize idx st

/-- Shared emitter scratch workspace size `[pEmitScr, pEmitScr + 280 * S)`:
`topNodes (250*S)` + `sphFaceAs copy (2*S)` + `[cnt, pos] cursor (2)` + padding + `restCells
encoded buffer (20*S)` + padding. -/
noncomputable def lcRunHostEmitScrSpace (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  280 * lcRunHostSize idx st

/-- Total heap footprint carved by the 6-call Stage (e) composition (`3 + 18380 * S`):
3-word descriptor + `lcRunHostEncCap` + `lcRunHostEmitScrSpace` + `lcRunHostCoreSpace`. -/
noncomputable def lcRunHostTotalSpace (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  3 + lcRunHostEncCap idx st + lcRunHostEmitScrSpace idx st + lcRunHostCoreSpace idx st

/-- Total linear time budget of the 6-call Stage (e) composition (`1850000 * S`), dominating
`lcRunHostReadSizeCost + lcRunHostCoreCost + lcRunHostDoEmitNearCost + lcRunHostDoEmitOutCost +
lcRunHostDoEmitRecCost + lcRunHostDoEmitRendCost` plus top-level body overhead. -/
noncomputable def lcRunHostTotalCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  1850000 * lcRunHostSize idx st

end

end MinorDecomp
