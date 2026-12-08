/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDefs
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Top-Level Entry Specification (`BandAlgoLetterHandleRunHostSpec`)

Definitions-only specification file for Stage (e) (`lhRunHost`) of the handle letter Word-RAM
program (`letterHandleDet` in `Nest/BandAlgoLetterHandleDet.lean`).

## Call Order of `lhRunHost` (all five sub-procedures proved)
1. `lhRunHostReadSize` (`lhRunHostReadSize_meets`, `Nest/BandAlgoLetterHandleRunHostSize.lean`):
   reads the Stage (a)–(d) descriptors in `O(1)` time and returns `S := lhRunHostSize idx st`.
2. `lhRunHostDoSkel` (`lhRunHostDoSkel_meets`, `Nest/BandAlgoLetterHandleRunHostDoA.lean`):
   builds `B_host.encode` at `pBuf + 0` and keeps `corners`, `csrListOffs edges`, and
   `edges.flatten` on Slice 1 (`pBuf + 0`, size `560 * S`).
3. `lhRunHostDoPeels` (`lhRunHostDoPeels_meets`, `Nest/BandAlgoLetterHandleRunHostDoPaste.lean`):
   peels `farA`, `farRA`, `farRB`, and `near` on Slices 2–5 (`pBuf + 560 * S`, size `210 * S`),
   storing `[bdryA..bdryN]` at `hp + 3..6` and `[fA..fN]` at `hp + 10..13`.
4. `lhRunHostDoPaste` (`lhRunHostDoPaste_meets`, `Nest/BandAlgoLetterHandleRunHostDoPaste.lean`):
   computes alignment flags `[xA, xRA, xRB, xN]`, initializes `pTrack`, and runs 4-piece cycle
   pasting on Slice 6 (`pBuf + 770 * S`, size `2111 * S`), storing `pHMap` at `hp + 7` and the
   four lift tables `mpA..mpN` at `pBuf + 770 * S + 4`.
5. `lhRunHostDoEmit` (`lhRunHostDoEmit_meets`, `Nest/BandAlgoLetterHandleRunHostDoEmit.lean`):
   emits `topNodes`, `nearCells ++ farACells ++ farRCells 0 ++ farRCells 1`, and `hs.H.encode` at
   `pHEnc := pBuf + 2903 * S` on Slice 7 (`pBuf + 2881 * S`, size `322 * S`), and writes the
   3-word Stage (e) descriptor `[hs.H.encode.length, 0, pHEnc]` at `hp[0..2]`.

The entry `lhRunHost` returns `newHp := hp + lhRunHostSpace idx st` and satisfies
`lhRunHostSpec w` with linear cost `lhRunHostCost idx st` (`lhRunHost_meets` in
`Nest/BandAlgoLetterHandleRunHost.lean`). Pure preconditions `LhRunHostFacts idx st` are proved
in `lhRunHostFacts_of_pre` (`Nest/BandAlgoLetterHandleRunHostFacts.lean`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Stage (e) Space, Cost, and Context -/

/-- Total scratch and output heap space carved by `lhRunHost` from `hp`, linear in
`lhRunHostSize idx st`. -/
noncomputable def lhRunHostSpace (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  16 + 3203 * lhRunHostSize idx st

/-- Linear running-time bound of `lhRunHost` in `lhRunHostSize idx st`. -/
noncomputable def lhRunHostCost (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  150000 * lhRunHostSize idx st

/-- Bundled Stage (a)–(d) pointer records and Stage (e) heap base `hp`. -/
structure LhRunHostCtx where
  idx : Lemma107Idx
  st : LetterHandleStripOut
  ptCrop : LhRunCropPtrs
  pr0 : LhRunRectPtrs
  pr1 : LhRunRectPtrs
  ptRef : LhRunRefinePtrs
  ptSp : LhRunSpherePtrs
  hp : ℕ

noncomputable abbrev LhRunHostCtx.cr (c : LhRunHostCtx) : LetterHandleCropDet :=
  letterHandleCropDet c.idx

noncomputable abbrev LhRunHostCtx.rc (c : LhRunHostCtx) : Fin 2 → LetterCrossRectDet :=
  letterHandleRectDet c.idx c.cr c.st

noncomputable abbrev LhRunHostCtx.rfA (c : LhRunHostCtx) : LetterRefinedDet :=
  letterRefineDet c.cr.ring.M_out c.cr.ring.outerCells

noncomputable abbrev LhRunHostCtx.rfR (c : LhRunHostCtx) (φ : Fin 2) : LetterRefinedDet :=
  letterRefineDet (c.rc φ).M_rect (c.rc φ).rectCells

noncomputable abbrev LhRunHostCtx.sp (c : LhRunHostCtx) : LetterHandleSphereDet :=
  letterHandleSphereDet c.idx c.cr c.rc c.rfA c.rfR

noncomputable abbrev LhRunHostCtx.hs (c : LhRunHostCtx) : LetterHandleHostDet :=
  letterHandleHostDet c.cr c.rc c.rfA c.rfR c.sp

/-- Linear Stage (e) size measure `S := lhRunHostSize c.idx c.st`. -/
noncomputable abbrev LhRunHostCtx.S (c : LhRunHostCtx) : ℕ :=
  lhRunHostSize c.idx c.st

/-- Start of Slice 1 (`c.hp + 16`). -/
abbrev LhRunHostCtx.pBuf (c : LhRunHostCtx) : ℕ :=
  c.hp + 16

/-- Output Stage (e) host pointers (`pDesc = hp`, `pHEnc = hp + 16 + 2903 * S`). -/
noncomputable def LhRunHostCtx.ptHost (c : LhRunHostCtx) : LhRunHostPtrs :=
  ⟨c.hp, c.pBuf + 2903 * c.S⟩

/-- Combined read-only Stage (a)–(d) tables passed into `lhRunHost`. -/
noncomputable def LhRunHostCtx.allTabs (c : LhRunHostCtx) : Assn :=
  lhRunCropTabs c.idx c.ptCrop *
  lhRunRectTabs c.idx.S.graph (c.rc 0) c.pr0 *
  lhRunRectTabs c.idx.S.graph (c.rc 1) c.pr1 *
  lhRunRefineTabs c.idx c.cr c.rc c.ptRef *
  lhRunSphereTabs c.idx c.cr c.rc c.rfA c.rfR c.ptSp

/-- Bundled Stage (e) preconditions on `c : LhRunHostCtx` (pure mathematical facts, Stage (a)–(d)
pointer word-size fits, and Stage (e) heap fit). -/
structure LhRunHostCtx.Pre (c : LhRunHostCtx) (w : ℕ) : Prop where
  hFacts : LhRunHostFacts c.idx c.st
  hCrop : c.ptCrop.Fits c.idx w
  hRc0 : c.pr0.Fits c.idx.S.graph (c.rc 0) w
  hRc1 : c.pr1.Fits c.idx.S.graph (c.rc 1) w
  hRef : c.ptRef.Fits c.idx c.cr c.rc w
  hSp : c.ptSp.Fits c.idx c.cr c.rc c.rfA c.rfR w
  hHeap : c.hp + lhRunHostSpace c.idx c.st < 2 ^ w

/-! ## 2. Top-Level Stage (e) Entry Procedure and Specification -/

/-- Stage (e) top-level entry procedure `lhRunHost` (5 calls): builds the host rendition
`hs := letterHandleHostDet cr rc rfA rfR sp` and its 3-word Stage (e) descriptor at `hp`,
returning `newHp = hp + lhRunHostSpace idx st`. -/
wram_def lhRunHost (readSizeP doSkelP doPeelsP doPasteP doEmitP : ℕ)
    (pParam, nParam, cylPtr, pCropD, pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD, hp) {
  pChD := mem[pSpD + 23]
  S := readSizeP(pCropD, pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD, pChD)
  bLen := doSkelP(pRcAD, pRcBD, pSpD, hp, S)
  d1 := doPeelsP(pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD, hp, S)
  hpOut := doPasteP(pSpD, hp, S)
  hLen := doEmitP(pCropD, pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD, hp, S)
  newHp := (hp + 16) + 3203 * S
  return newHp
}

/-- Specification of Stage (e) (`lhRunHost`) parameterized by `LhRunHostCtx` and the unused
`cylPtr` argument (matching the 11-argument signature of `lhRunMainHostSpec`). -/
noncomputable def lhRunHostSpec (w : ℕ) : Spec (LhRunHostCtx × ℕ) where
  pre := fun (c, cylPtr) args =>
    ⌜args = [c.idx.p, c.idx.n, cylPtr, c.ptCrop.pDesc, c.pr0.pDesc, c.pr1.pDesc,
        c.ptRef.ann.pDesc, c.ptRef.recA.pDesc, c.ptRef.recB.pDesc, c.ptSp.pDesc,
        c.hp] ∧ c.Pre w⌝ *
    c.allTabs *
    Assn.free c.hp (lhRunHostSpace c.idx c.st)
  post := fun (c, cylPtr) args ret =>
    ⌜args = [c.idx.p, c.idx.n, cylPtr, c.ptCrop.pDesc, c.pr0.pDesc, c.pr1.pDesc,
        c.ptRef.ann.pDesc, c.ptRef.recA.pDesc, c.ptRef.recB.pDesc, c.ptSp.pDesc,
        c.hp] ∧
      ret = c.hp + lhRunHostSpace c.idx c.st ∧
      c.ptHost.pDesc = c.hp ∧
      c.ptHost.Fits c.hs w⌝ *
    c.allTabs *
    lhRunHostTabs c.hs c.ptHost *
    Assn.gc

end

end MinorDecomp
