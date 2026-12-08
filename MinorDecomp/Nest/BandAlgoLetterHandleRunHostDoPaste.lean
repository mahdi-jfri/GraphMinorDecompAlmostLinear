/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDoB
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostPaste
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Peels Driver & Slice 6 Paste Wrapper (`BandAlgoLetterHandleRunHostDoPaste`)

Three compact 1–4 call wrappers completing the peeling and pasting phases of Stage (e):

1. `lhRunHostDoPeels` (4 calls: `lhRunHostDoPeelA`, `lhRunHostDoPeelR` × 2, `lhRunHostDoPeelN`):
   runs all four peels on Slices 2–5 (`pBuf + 560 * S`, size `210 * S`), writing
   `bdryA..bdryN` at `hp + 3..6` and `fA..fN` at `hp + 10..13`.
2. `lhRunHostPasteSlice` (1 call to `lhRunHostPaste`): reads `bdryA, bdryRA, bdryRB, fA, fRA,
   fRB, fN` from `hp` and runs `lhRunHostPaste` on Slice 6 (`pBuf + 770 * S`, size `2111 * S`).
3. `lhRunHostDoPaste` (1 call to `lhRunHostPasteSlice`): reads `XbA/XbB` lengths and pointers,
   chord starts `w4Start, sa1Start, sb1Start`, corners `c0, c1, c2, c4`, and `fOutNear` from the
   Stage (d) / Slice 1 / Slice 5 tables, then invokes `lhRunHostPasteSlice`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunHostDoPeels`: Combined Slices 2–5 Peeling Driver -/

/-- Input record for `lhRunHostDoPeels`. -/
structure LhRunHostDoPeelsIn where
  doA : LhRunHostDoPeelAIn
  doRA : LhRunHostDoPeelRIn
  doRB : LhRunHostDoPeelRIn
  doN : LhRunHostDoPeelNIn

/-- Run all four peels (`farA`, `farRA`, `farRB`, `near`) on Slices 2–5 (4 calls). -/
wram_def lhRunHostDoPeels (doPeelAP doPeelRP doPeelNP : ℕ)
    (pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD, hp, S) {
  pBuf := hp + 16
  d := doPeelAP(pRfAD, pSpD, hp, S)
  d := doPeelRP(pRcAD, pRfRAD, pSpD, 2, 30, 24, pBuf + 620 * S, hp + 4, hp + 11, S)
  d := doPeelRP(pRcBD, pRfRBD, pSpD, 5, 42, 36, pBuf + 680 * S, hp + 5, hp + 12, S)
  d := doPeelNP(pSpD, hp, S)
  return 0
}

/-- Linear cost of `lhRunHostDoPeels`. -/
def lhRunHostDoPeelsCost (x : LhRunHostDoPeelsIn) : ℕ :=
  lhRunHostDoPeelACost x.doA + lhRunHostDoPeelRCost x.doRA +
    lhRunHostDoPeelRCost x.doRB + lhRunHostDoPeelNCost x.doN + 200

/-- Deduplicated read-only tables kept intact by `lhRunHostDoPeels`. -/
def LhRunHostDoPeelsIn.roTabs (x : LhRunHostDoPeelsIn) : Assn :=
  Assn.list x.doA.pSpD x.doA.spD * Assn.list x.doA.pack.pChD x.doA.pack.chD *
  x.doA.sl.mapRo * x.doRA.sl.mapRo * x.doRB.sl.mapRo *
  Assn.list x.doRA.pRcD x.doRA.rcD * Assn.list x.doRB.pRcD x.doRB.rcD *
  Assn.list x.doA.pack.pPhi0 x.doA.pack.Φ0 * Assn.list x.doA.pack.pPhi1 x.doA.pack.Φ1 *
  Assn.list x.doA.pack.pPhi2 x.doA.pack.Φ2 * Assn.list x.doA.pack.pPhi3 x.doA.pack.Φ3 *
  Assn.list x.doRA.pack.pPhi0 x.doRA.pack.Φ0 * Assn.list x.doRA.pack.pPhi1 x.doRA.pack.Φ1 *
  Assn.list x.doRB.pack.pPhi0 x.doRB.pack.Φ0 * Assn.list x.doRB.pack.pPhi1 x.doRB.pack.Φ1 *
  Assn.list x.doN.peel.pT0 (mapT0Table x.doN.peel.A_sph.toMap) *
  Assn.list x.doN.peel.pT1 (mapT1Table x.doN.peel.A_sph.toMap) *
  Assn.list x.doN.peel.pT2 (mapT2Table x.doN.peel.A_sph.toMap) *
  Assn.list x.doN.peel.pLab (nodeMapLabEnc x.doN.peel.A_sph) *
  Assn.list x.doN.peel.pGamTop x.doN.peel.Γ_top

/-- Preconditions for `lhRunHostDoPeels`. -/
structure LhRunHostDoPeelsIn.Ok (x : LhRunHostDoPeelsIn) (w : ℕ) : Prop where
  hAOk : x.doA.Ok w
  hRAOk : x.doRA.Ok w
  hRBOk : x.doRB.Ok w
  hNOk : x.doN.Ok w
  hSRA : x.doRA.sl.S = x.doA.sl.S
  hSRB : x.doRB.sl.S = x.doA.sl.S
  hSN : x.doN.S = x.doA.sl.S
  hpSpRA : x.doRA.pSpD = x.doA.pSpD
  hSpRA : x.doRA.spD = x.doA.spD
  hpSpRB : x.doRB.pSpD = x.doA.pSpD
  hSpRB : x.doRB.spD = x.doA.spD
  hpSpN : x.doN.pSpD = x.doA.pSpD
  hSpN : x.doN.spD = x.doA.spD
  hpChRA : x.doRA.pack.pChD = x.doA.pack.pChD
  hChRA : x.doRA.pack.chD = x.doA.pack.chD
  hpChRB : x.doRB.pack.pChD = x.doA.pack.pChD
  hChRB : x.doRB.pack.chD = x.doA.pack.chD
  hpN : x.doN.hp = x.doA.hp
  hoLamA : x.doRA.oLam = 2
  ho0A : x.doRA.pack.o0 = 30
  ho1A : x.doRA.pack.o1 = 24
  hpSliceRA : x.doRA.sl.pSlice = x.doA.hp + 16 + 620 * x.doA.sl.S
  hpBdryRA : x.doRA.sl.peel.pBdry = x.doA.hp + 4
  hpFOutRA : x.doRA.sl.pFOut = x.doA.hp + 11
  hoLamB : x.doRB.oLam = 5
  ho0B : x.doRB.pack.o0 = 42
  ho1B : x.doRB.pack.o1 = 36
  hpSliceRB : x.doRB.sl.pSlice = x.doA.hp + 16 + 680 * x.doA.sl.S
  hpBdryRB : x.doRB.sl.peel.pBdry = x.doA.hp + 5
  hpFOutRB : x.doRB.sl.pFOut = x.doA.hp + 12

/-- Specification of `lhRunHostDoPeels`. -/
def lhRunHostDoPeelsSpec (w : ℕ) : Spec LhRunHostDoPeelsIn where
  pre := fun x args =>
    let hp := x.doA.hp
    let S := x.doA.sl.S
    ⌜args = [x.doRA.pRcD, x.doRB.pRcD, x.doA.sl.pRfD, x.doRA.sl.pRfD, x.doRB.sl.pRfD,
        x.doA.pSpD, hp, S] ∧ x.Ok w⌝ *
    x.roTabs *
    Assn.free (hp + 3) 4 *
    Assn.free (hp + 10) 4 *
    Assn.free (hp + 16 + 560 * S) (210 * S)
  post := fun x args ret =>
    let hp := x.doA.hp
    let S := x.doA.sl.S
    let pBuf := hp + 16
    ⌜args = [x.doRA.pRcD, x.doRB.pRcD, x.doA.sl.pRfD, x.doRA.sl.pRfD, x.doRB.sl.pRfD,
        x.doA.pSpD, hp, S] ∧ ret = 0⌝ *
    x.roTabs *
    x.doA.sl.outTabs * Assn.block (pBuf + 560 * S + 10 * S) (50 * S) *
    x.doRA.sl.outTabs * Assn.block (pBuf + 620 * S + 10 * S) (50 * S) *
    x.doRB.sl.outTabs * Assn.block (pBuf + 680 * S + 10 * S) (50 * S) *
    x.doN.outTabs

/-! ## 2. `lhRunHostPasteSlice`: Slice 6 Paste Wrapper (7 loads + 1 call) -/

/-- Input record for `lhRunHostPasteSlice`. -/
structure LhRunHostPasteSliceIn where
  paste : LhRunHostPasteIn
  hp : ℕ
  S : ℕ

/-- Read `bdryA..bdryRB, fA..fN` from `hp`, compute Slice 1–6 pointers, and call `lhRunHostPaste`
(1 call). -/
wram_def lhRunHostPasteSlice (pasteP : ℕ)
    (pXbA, lenXbA, pXbB, lenXbB, w4Start, sa1Start, sb1Start, c0, c1, c2, c4, fOutNear, hp, S) {
  pBuf := hp + 16
  pSkelScr := pBuf + 260 * S
  bdryA := mem[hp + 3]
  bdryRA := mem[hp + 4]
  bdryRB := mem[hp + 5]
  fA := mem[hp + 10]
  fRA := mem[hp + 11]
  fRB := mem[hp + 12]
  fN := mem[hp + 13]
  hpOut := pasteP(pXbA, lenXbA, pXbB, lenXbB, w4Start, sa1Start, sb1Start,
    c0, c1, c2, c4, pSkelScr + 47, pSkelScr + 34,
    pBuf + 563 * S, pBuf + 564 * S, bdryA, fA, pBuf + 565 * S,
    pBuf + 623 * S, pBuf + 624 * S, bdryRA, fRA, pBuf + 625 * S,
    pBuf + 683 * S, pBuf + 684 * S, bdryRB, fRB, pBuf + 685 * S,
    pBuf + 743 * S, pBuf + 744 * S, pBuf + 745 * S, fN, fOutNear, pBuf + 746 * S,
    pBuf, pBuf + 770 * S, pBuf + 781 * S, hp + 7, pBuf + 780 * S)
  return hpOut
}

/-- Linear cost of `lhRunHostPasteSlice`. -/
def lhRunHostPasteSliceCost (x : LhRunHostPasteSliceIn) : ℕ :=
  lhRunHostPasteCost x.paste + 300

/-- Preconditions for `lhRunHostPasteSlice`. -/
structure LhRunHostPasteSliceIn.Ok (x : LhRunHostPasteSliceIn) (w : ℕ) : Prop where
  hS12 : 12 ≤ x.S
  hPasteOk : x.paste.Ok w
  hTrackLe : x.paste.trackLen ≤ 10 * x.S
  hSpaceEq : lhRunHostPasteSpace x.paste + x.paste.rem = 2100 * x.S
  hpFlat : x.paste.pFlat = x.hp + 16 + 260 * x.S + 47
  hpOffs : x.paste.pOffs = x.hp + 16 + 260 * x.S + 34
  hpAT0 : x.paste.pAT0 = x.hp + 16 + 563 * x.S
  hpAT1 : x.paste.pAT1 = x.hp + 16 + 564 * x.S
  hpEncA : x.paste.pEncA = x.hp + 16 + 565 * x.S
  hpRAT0 : x.paste.pRAT0 = x.hp + 16 + 623 * x.S
  hpRAT1 : x.paste.pRAT1 = x.hp + 16 + 624 * x.S
  hpEncRA : x.paste.pEncRA = x.hp + 16 + 625 * x.S
  hpRBT0 : x.paste.pRBT0 = x.hp + 16 + 683 * x.S
  hpRBT1 : x.paste.pRBT1 = x.hp + 16 + 684 * x.S
  hpEncRB : x.paste.pEncRB = x.hp + 16 + 685 * x.S
  hpNT0 : x.paste.pNT0 = x.hp + 16 + 743 * x.S
  hpNT1 : x.paste.pNT1 = x.hp + 16 + 744 * x.S
  hpNLb : x.paste.pNLb = x.hp + 16 + 745 * x.S
  hpEncN : x.paste.pEncN = x.hp + 16 + 746 * x.S
  hpB : x.paste.pB = x.hp + 16
  hpTrack : x.paste.pTrack = x.hp + 16 + 770 * x.S
  hp0 : x.paste.hp0 = x.hp + 16 + 781 * x.S
  hpOutPtr : x.paste.pOutPtr = x.hp + 7
  hpScr : x.paste.pScr = x.hp + 16 + 780 * x.S
  hSliceW : x.hp + 16 + 2881 * x.S < 2 ^ w

/-- Specification of `lhRunHostPasteSlice`. -/
def lhRunHostPasteSliceSpec (w : ℕ) : Spec LhRunHostPasteSliceIn where
  pre := fun x args =>
    let f := x.paste.flags
    let pBuf := x.hp + 16
    ⌜args = [x.paste.pXbA, f.XbA.length, x.paste.pXbB, f.XbB.length,
        f.w4Start, f.sa1Start, f.sb1Start, f.c0, f.c1, f.c2, f.c4,
        f.fOut_near.1, x.hp, x.S] ∧ x.Ok w⌝ *
    x.paste.flagTabs * x.paste.mapTabs *
    Assn.list (x.hp + 3) [f.farA_bdry.1, f.farRA_bdry.1, f.farRB_bdry.1] *
    Assn.list (x.hp + 10) [f.farA.F, f.farRA.F, f.farRB.F, f.nearM.F] *
    Assn.free (x.hp + 7) 1 *
    Assn.free (pBuf + 770 * x.S) (2111 * x.S)
  post := fun x args ret =>
    let f := x.paste.flags
    let res := letterPasteRingDet x.paste.B x.paste.pcs
    let pBuf := x.hp + 16
    let pTrack := pBuf + 770 * x.S
    ⨆ (pFinal : ℕ) (junk : Assn),
      ⌜args = [x.paste.pXbA, f.XbA.length, x.paste.pXbB, f.XbB.length,
          f.w4Start, f.sa1Start, f.sb1Start, f.c0, f.c1, f.c2, f.c4,
          f.fOut_near.1, x.hp, x.S] ∧
        pBuf + 781 * x.S ≤ ret ∧ ret ≤ pBuf + 781 * x.S + 2100 * x.S ∧
        pFinal + res.1.encode.length ≤ ret ∧
        Assn.list pFinal res.1.encode * junk ≤
          Assn.block (pBuf + 781 * x.S) (ret - (pBuf + 781 * x.S))⌝ *
      x.paste.flagTabs * x.paste.mapTabs *
      Assn.list (x.hp + 3) [f.farA_bdry.1, f.farRA_bdry.1, f.farRB_bdry.1] *
      Assn.list (x.hp + 10) [f.farA.F, f.farRA.F, f.farRB.F, f.nearM.F] *
      Assn.list (x.hp + 7) [pFinal] *
      Assn.block pTrack 4 *
      Assn.list (pTrack + 4) ((List.range f.farA.F).map (res.2.2.getD 0 id)) *
      Assn.list (pTrack + 4 + f.farA.F) ((List.range f.farRA.F).map (res.2.2.getD 1 id)) *
      Assn.list (pTrack + 4 + f.farA.F + f.farRA.F)
        ((List.range f.farRB.F).map (res.2.2.getD 2 id)) *
      Assn.list (pTrack + 4 + f.farA.F + f.farRA.F + f.farRB.F)
        ((List.range f.nearM.F).map (res.2.2.getD 3 id)) *
      Assn.block (pTrack + x.paste.trackLen) (10 * x.S - x.paste.trackLen) *
      Assn.block (pBuf + 780 * x.S) x.S *
      Assn.list pFinal res.1.encode *
      Assn.free ret (pBuf + 781 * x.S + 2100 * x.S - ret) *
      junk

/-! ## 3. `lhRunHostDoPaste`: Top-Level Stage (e) Paste Wrapper -/

/-- Input record for `lhRunHostDoPaste`. -/
structure LhRunHostDoPasteIn where
  sl : LhRunHostPasteSliceIn
  spD : List ℕ
  chD : List ℕ
  w4Nds : List ℕ
  sa1Nds : List ℕ
  sb1Nds : List ℕ
  corners : List ℕ
  otnN : List ℕ
  fOut : ℕ
  pSpD : ℕ
  pChD : ℕ
  pW4N : ℕ
  pSA1N : ℕ
  pSB1N : ℕ

/-- Read `XbA/XbB`, chord starts `w4Start/sa1Start/sb1Start`, corners `c0/c1/c2/c4`, and
`fOutNear`, then run `lhRunHostPasteSlice` (1 call). -/
wram_def lhRunHostDoPaste (pasteSliceP : ℕ) (pSpD, hp, S) {
  pBuf := hp + 16
  lenXbA := mem[pSpD + 0]
  lenXbB := mem[pSpD + 3]
  fOut := mem[pSpD + 14]
  pChD := mem[pSpD + 23]
  pXbA := mem[pSpD + 24]
  pXbB := mem[pSpD + 27]
  pW4N := mem[pChD + 23]
  w4Start := mem[pW4N + 0]
  pSA1N := mem[pChD + 29]
  sa1Start := mem[pSA1N + 0]
  pSB1N := mem[pChD + 41]
  sb1Start := mem[pSB1N + 0]
  pCorners := (pBuf + 260 * S) + 26
  c0 := mem[pCorners + 0]
  c1 := mem[pCorners + 1]
  c2 := mem[pCorners + 2]
  c4 := mem[pCorners + 4]
  pOtnN := pBuf + 742 * S
  fOutNear := mem[pOtnN + fOut]
  hpOut := pasteSliceP(pXbA, lenXbA, pXbB, lenXbB, w4Start, sa1Start, sb1Start,
    c0, c1, c2, c4, fOutNear, hp, S)
  return hpOut
}

/-- Linear cost of `lhRunHostDoPaste`. -/
def lhRunHostDoPasteCost (x : LhRunHostDoPasteIn) : ℕ :=
  lhRunHostPasteSliceCost x.sl + 300

/-- Read-only descriptor/chord/corner/otn tables read by `lhRunHostDoPaste`. -/
def LhRunHostDoPasteIn.headRo (x : LhRunHostDoPasteIn) : Assn :=
  let pBuf := x.sl.hp + 16
  Assn.list x.pSpD x.spD * Assn.list x.pChD x.chD *
  Assn.list x.pW4N x.w4Nds * Assn.list x.pSA1N x.sa1Nds * Assn.list x.pSB1N x.sb1Nds *
  Assn.list (pBuf + 260 * x.sl.S + 26) x.corners *
  Assn.list (pBuf + 742 * x.sl.S) x.otnN

/-- Preconditions for `lhRunHostDoPaste`. -/
structure LhRunHostDoPasteIn.Ok (x : LhRunHostDoPasteIn) (w : ℕ) : Prop where
  hSlOk : x.sl.Ok w
  hSpDL : 28 ≤ x.spD.length
  hSp0 : x.spD.getD 0 0 = x.sl.paste.flags.XbA.length
  hSp3 : x.spD.getD 3 0 = x.sl.paste.flags.XbB.length
  hSp14 : x.spD.getD 14 0 = x.fOut
  hSp23 : x.spD.getD 23 0 = x.pChD
  hSp24 : x.spD.getD 24 0 = x.sl.paste.pXbA
  hSp27 : x.spD.getD 27 0 = x.sl.paste.pXbB
  hChDL : 42 ≤ x.chD.length
  hCh23 : x.chD.getD 23 0 = x.pW4N
  hCh29 : x.chD.getD 29 0 = x.pSA1N
  hCh41 : x.chD.getD 41 0 = x.pSB1N
  hW4Pos : 0 < x.w4Nds.length
  hW40 : x.w4Nds.getD 0 0 = x.sl.paste.flags.w4Start
  hSA1Pos : 0 < x.sa1Nds.length
  hSA10 : x.sa1Nds.getD 0 0 = x.sl.paste.flags.sa1Start
  hSB1Pos : 0 < x.sb1Nds.length
  hSB10 : x.sb1Nds.getD 0 0 = x.sl.paste.flags.sb1Start
  hCorL : 5 ≤ x.corners.length
  hCor0 : x.corners.getD 0 0 = x.sl.paste.flags.c0
  hCor1 : x.corners.getD 1 0 = x.sl.paste.flags.c1
  hCor2 : x.corners.getD 2 0 = x.sl.paste.flags.c2
  hCor4 : x.corners.getD 4 0 = x.sl.paste.flags.c4
  hfOutB : x.fOut < x.otnN.length
  hOtnN : x.otnN.getD x.fOut 0 = x.sl.paste.flags.fOut_near.1
  hpSpDW : x.pSpD + x.spD.length < 2 ^ w
  hpChDW : x.pChD + x.chD.length < 2 ^ w
  hpW4W : x.pW4N + x.w4Nds.length < 2 ^ w
  hpSA1W : x.pSA1N + x.sa1Nds.length < 2 ^ w
  hpSB1W : x.pSB1N + x.sb1Nds.length < 2 ^ w
  hOtnNW : x.sl.hp + 16 + 742 * x.sl.S + x.otnN.length < 2 ^ w

/-- Specification of `lhRunHostDoPaste`. -/
def lhRunHostDoPasteSpec (w : ℕ) : Spec LhRunHostDoPasteIn where
  pre := fun x args =>
    let f := x.sl.paste.flags
    let hp := x.sl.hp
    let S := x.sl.S
    let pBuf := hp + 16
    ⌜args = [x.pSpD, hp, S] ∧ x.Ok w⌝ *
    x.headRo * x.sl.paste.flagTabs * x.sl.paste.mapTabs *
    Assn.list (hp + 3) [f.farA_bdry.1, f.farRA_bdry.1, f.farRB_bdry.1] *
    Assn.list (hp + 10) [f.farA.F, f.farRA.F, f.farRB.F, f.nearM.F] *
    Assn.free (hp + 7) 1 *
    Assn.free (pBuf + 770 * S) (2111 * S)
  post := fun x args ret =>
    let f := x.sl.paste.flags
    let res := letterPasteRingDet x.sl.paste.B x.sl.paste.pcs
    let hp := x.sl.hp
    let S := x.sl.S
    let pBuf := hp + 16
    let pTrack := pBuf + 770 * S
    ⨆ (pFinal : ℕ) (junk : Assn),
      ⌜args = [x.pSpD, hp, S] ∧
        pBuf + 781 * S ≤ ret ∧ ret ≤ pBuf + 781 * S + 2100 * S ∧
        pFinal + res.1.encode.length ≤ ret ∧
        Assn.list pFinal res.1.encode * junk ≤
          Assn.block (pBuf + 781 * S) (ret - (pBuf + 781 * S))⌝ *
      x.headRo * x.sl.paste.flagTabs * x.sl.paste.mapTabs *
      Assn.list (hp + 3) [f.farA_bdry.1, f.farRA_bdry.1, f.farRB_bdry.1] *
      Assn.list (hp + 10) [f.farA.F, f.farRA.F, f.farRB.F, f.nearM.F] *
      Assn.list (hp + 7) [pFinal] *
      Assn.block pTrack 4 *
      Assn.list (pTrack + 4) ((List.range f.farA.F).map (res.2.2.getD 0 id)) *
      Assn.list (pTrack + 4 + f.farA.F) ((List.range f.farRA.F).map (res.2.2.getD 1 id)) *
      Assn.list (pTrack + 4 + f.farA.F + f.farRA.F)
        ((List.range f.farRB.F).map (res.2.2.getD 2 id)) *
      Assn.list (pTrack + 4 + f.farA.F + f.farRA.F + f.farRB.F)
        ((List.range f.nearM.F).map (res.2.2.getD 3 id)) *
      Assn.block (pTrack + x.sl.paste.trackLen) (10 * S - x.sl.paste.trackLen) *
      Assn.block (pBuf + 780 * S) S *
      Assn.list pFinal res.1.encode *
      Assn.free ret (pBuf + 781 * S + 2100 * S - ret) *
      junk

end

/-! ## 4. Proofs -/

private lemma getElem_of_getD {l : List ℕ} {i v : ℕ} (hi : i < l.length) (h : l.getD i 0 = v) :
    l[i]'hi = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

private lemma free_split_le (a m n : ℕ) (h : m ≤ n) :
    Assn.free a n = Assn.free a m * Assn.free (a + m) (n - m) := by
  conv_lhs => rw [show n = m + (n - m) by wr_omega]
  exact lhRunSph_free_peel a m (n - m)

/-! ### Proof of `lhRunHostDoPeels_meets` -/

private def peelsRestA (x : LhRunHostDoPeelsIn) : Assn :=
  x.doRA.sl.mapRo * x.doRB.sl.mapRo *
  Assn.list x.doRA.pRcD x.doRA.rcD * Assn.list x.doRB.pRcD x.doRB.rcD *
  Assn.list x.doRA.pack.pPhi0 x.doRA.pack.Φ0 * Assn.list x.doRA.pack.pPhi1 x.doRA.pack.Φ1 *
  Assn.list x.doRB.pack.pPhi0 x.doRB.pack.Φ0 * Assn.list x.doRB.pack.pPhi1 x.doRB.pack.Φ1 *
  Assn.list x.doN.peel.pT0 (mapT0Table x.doN.peel.A_sph.toMap) *
  Assn.list x.doN.peel.pT1 (mapT1Table x.doN.peel.A_sph.toMap) *
  Assn.list x.doN.peel.pT2 (mapT2Table x.doN.peel.A_sph.toMap) *
  Assn.list x.doN.peel.pLab (nodeMapLabEnc x.doN.peel.A_sph) *
  Assn.list x.doN.peel.pGamTop x.doN.peel.Γ_top

private def peelsRestRA (x : LhRunHostDoPeelsIn) : Assn :=
  x.doA.sl.mapRo * x.doRB.sl.mapRo *
  Assn.list x.doRB.pRcD x.doRB.rcD *
  Assn.list x.doA.pack.pPhi0 x.doA.pack.Φ0 * Assn.list x.doA.pack.pPhi1 x.doA.pack.Φ1 *
  Assn.list x.doA.pack.pPhi2 x.doA.pack.Φ2 * Assn.list x.doA.pack.pPhi3 x.doA.pack.Φ3 *
  Assn.list x.doRB.pack.pPhi0 x.doRB.pack.Φ0 * Assn.list x.doRB.pack.pPhi1 x.doRB.pack.Φ1 *
  Assn.list x.doN.peel.pT0 (mapT0Table x.doN.peel.A_sph.toMap) *
  Assn.list x.doN.peel.pT1 (mapT1Table x.doN.peel.A_sph.toMap) *
  Assn.list x.doN.peel.pT2 (mapT2Table x.doN.peel.A_sph.toMap) *
  Assn.list x.doN.peel.pLab (nodeMapLabEnc x.doN.peel.A_sph) *
  Assn.list x.doN.peel.pGamTop x.doN.peel.Γ_top

private def peelsRestRB (x : LhRunHostDoPeelsIn) : Assn :=
  x.doA.sl.mapRo * x.doRA.sl.mapRo *
  Assn.list x.doRA.pRcD x.doRA.rcD *
  Assn.list x.doA.pack.pPhi0 x.doA.pack.Φ0 * Assn.list x.doA.pack.pPhi1 x.doA.pack.Φ1 *
  Assn.list x.doA.pack.pPhi2 x.doA.pack.Φ2 * Assn.list x.doA.pack.pPhi3 x.doA.pack.Φ3 *
  Assn.list x.doRA.pack.pPhi0 x.doRA.pack.Φ0 * Assn.list x.doRA.pack.pPhi1 x.doRA.pack.Φ1 *
  Assn.list x.doN.peel.pT0 (mapT0Table x.doN.peel.A_sph.toMap) *
  Assn.list x.doN.peel.pT1 (mapT1Table x.doN.peel.A_sph.toMap) *
  Assn.list x.doN.peel.pT2 (mapT2Table x.doN.peel.A_sph.toMap) *
  Assn.list x.doN.peel.pLab (nodeMapLabEnc x.doN.peel.A_sph) *
  Assn.list x.doN.peel.pGamTop x.doN.peel.Γ_top

private def peelsRestN (x : LhRunHostDoPeelsIn) : Assn :=
  Assn.list x.doA.pack.pChD x.doA.pack.chD *
  x.doA.sl.mapRo * x.doRA.sl.mapRo * x.doRB.sl.mapRo *
  Assn.list x.doRA.pRcD x.doRA.rcD * Assn.list x.doRB.pRcD x.doRB.rcD *
  Assn.list x.doA.pack.pPhi0 x.doA.pack.Φ0 * Assn.list x.doA.pack.pPhi1 x.doA.pack.Φ1 *
  Assn.list x.doA.pack.pPhi2 x.doA.pack.Φ2 * Assn.list x.doA.pack.pPhi3 x.doA.pack.Φ3 *
  Assn.list x.doRA.pack.pPhi0 x.doRA.pack.Φ0 * Assn.list x.doRA.pack.pPhi1 x.doRA.pack.Φ1 *
  Assn.list x.doRB.pack.pPhi0 x.doRB.pack.Φ0 * Assn.list x.doRB.pack.pPhi1 x.doRB.pack.Φ1

private lemma peels_roA (x : LhRunHostDoPeelsIn) :
    x.roTabs = x.doA.roTabs * peelsRestA x := by
  dsimp only [LhRunHostDoPeelsIn.roTabs, LhRunHostDoPeelAIn.roTabs, peelsRestA]; ac_rfl

private lemma peels_roRA (x : LhRunHostDoPeelsIn) (w : ℕ) (hOk : x.Ok w) :
    x.roTabs = x.doRA.roTabs * peelsRestRA x := by
  dsimp only [LhRunHostDoPeelsIn.roTabs, LhRunHostDoPeelRIn.roTabs, peelsRestRA]
  rw [hOk.hpSpRA, hOk.hSpRA, hOk.hpChRA, hOk.hChRA]; ac_rfl

private lemma peels_roRB (x : LhRunHostDoPeelsIn) (w : ℕ) (hOk : x.Ok w) :
    x.roTabs = x.doRB.roTabs * peelsRestRB x := by
  dsimp only [LhRunHostDoPeelsIn.roTabs, LhRunHostDoPeelRIn.roTabs, peelsRestRB]
  rw [hOk.hpSpRB, hOk.hSpRB, hOk.hpChRB, hOk.hChRB]; ac_rfl

private lemma peels_roN (x : LhRunHostDoPeelsIn) (w : ℕ) (hOk : x.Ok w) :
    x.roTabs = x.doN.roTabs * peelsRestN x := by
  dsimp only [LhRunHostDoPeelsIn.roTabs, LhRunHostDoPeelNIn.roTabs, peelsRestN]
  rw [hOk.hpSpN, hOk.hSpN]; ac_rfl

private lemma peels_free4 (a : ℕ) :
    Assn.free a 4 =
      Assn.free a 1 * Assn.free (a + 1) 1 * Assn.free (a + 2) 1 * Assn.free (a + 3) 1 := by
  have h4 : (4 : ℕ) = 1 + (1 + (1 + 1)) := rfl
  rw [h4, lhRunSph_free_peel a 1, lhRunSph_free_peel (a + 1) 1,
      lhRunSph_free_peel (a + 1 + 1) 1,
      show a + 1 + 1 = a + 2 by wr_omega, show a + 2 + 1 = a + 3 by wr_omega]
  ac_rfl

private lemma peels_slice_split (pBuf S : ℕ) :
    Assn.free (pBuf + 560 * S) (210 * S) =
      Assn.free (pBuf + 560 * S) (60 * S) * Assn.free (pBuf + 620 * S) (60 * S) *
      Assn.free (pBuf + 680 * S) (60 * S) * Assn.free (pBuf + 740 * S) (30 * S) := by
  have h210 : 210 * S = 60 * S + (60 * S + (60 * S + 30 * S)) := by wr_omega
  rw [h210,
    lhRunSph_free_peel (pBuf + 560 * S) (60 * S),
    lhRunSph_free_peel (pBuf + 560 * S + 60 * S) (60 * S),
    lhRunSph_free_peel (pBuf + 560 * S + 60 * S + 60 * S) (60 * S),
    show pBuf + 560 * S + 60 * S = pBuf + 620 * S by wr_omega,
    show pBuf + 620 * S + 60 * S = pBuf + 680 * S by wr_omega,
    show pBuf + 680 * S + 60 * S = pBuf + 740 * S by wr_omega]
  ac_rfl

private lemma peels_arith {w hp S : ℕ} (hS4 : 4 ≤ S) (hW : hp + 16 + 770 * S < 2 ^ w) :
    680 < 2 ^ w ∧ 620 < 2 ^ w ∧ 42 < 2 ^ w ∧ 36 < 2 ^ w ∧ 30 < 2 ^ w ∧ 24 < 2 ^ w ∧
    16 < 2 ^ w ∧ 12 < 2 ^ w ∧ 11 < 2 ^ w ∧ 5 < 2 ^ w ∧ 4 < 2 ^ w ∧ 2 < 2 ^ w ∧
    620 * S < 2 ^ w ∧ 680 * S < 2 ^ w ∧
    hp + 16 < 2 ^ w ∧ hp + 4 < 2 ^ w ∧ hp + 5 < 2 ^ w ∧ hp + 11 < 2 ^ w ∧ hp + 12 < 2 ^ w ∧
    hp + 16 + 620 * S < 2 ^ w ∧ hp + 16 + 680 * S < 2 ^ w := by
  wr_omega

attribute [local irreducible] LhRunHostDoPeelAIn.roTabs LhRunHostDoPeelRIn.roTabs
  LhRunHostDoPeelNIn.roTabs LhRunHostPeelFarSliceIn.outTabs LhRunHostDoPeelNIn.outTabs
  LhRunHostDoPeelsIn.roTabs peelsRestA peelsRestRA peelsRestRB peelsRestN
  lhRunHostDoPeelACost lhRunHostDoPeelRCost lhRunHostDoPeelNCost

set_option maxHeartbeats 400000 in
/-- Correctness and linear cost of `lhRunHostDoPeels`. -/
public theorem lhRunHostDoPeels_meets {w : ℕ} {p : Program} {fn doPeelAP doPeelRP doPeelNP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostDoPeels doPeelAP doPeelRP doPeelNP))
    (hA : Meets w p doPeelAP ((lhRunHostDoPeelASpec w).withCost fun y _ =>
      lhRunHostDoPeelACost y))
    (hR : Meets w p doPeelRP ((lhRunHostDoPeelRSpec w).withCost fun y _ =>
      lhRunHostDoPeelRCost y))
    (hN : Meets w p doPeelNP ((lhRunHostDoPeelNSpec w).withCost fun y _ =>
      lhRunHostDoPeelNCost y)) :
    Meets w p fn ((lhRunHostDoPeelsSpec w).withCost fun x _ => lhRunHostDoPeelsCost x) := by
  sep_enter x with hOk
  have hAOk := hOk.hAOk; have hRAOk := hOk.hRAOk; have hRBOk := hOk.hRBOk; have hNOk := hOk.hNOk
  have hS4 := hAOk.hSlOk.hS4
  have hW : x.doA.hp + 16 + 770 * x.doA.sl.S < 2 ^ w := by
    have := hNOk.hSliceW; rw [hOk.hpN, hOk.hSN] at this; exact this
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := peels_arith hS4 hW
  dsimp only [lhRunHostDoPeelsCost] at *
  sep_apply (show Assn.free (x.doA.hp + 3) 4 =
      Assn.free (x.doA.hp + 3) 1 * Assn.free x.doRA.sl.peel.pBdry 1 *
      Assn.free x.doRB.sl.peel.pBdry 1 * Assn.free (x.doN.hp + 6) 1 by
    rw [peels_free4, hOk.hpBdryRA, hOk.hpBdryRB, hOk.hpN])
  sep_apply (show Assn.free (x.doA.hp + 10) 4 =
      Assn.free (x.doA.hp + 10) 1 * Assn.free x.doRA.sl.pFOut 1 *
      Assn.free x.doRB.sl.pFOut 1 * Assn.free (x.doN.hp + 13) 1 by
    rw [peels_free4, hOk.hpFOutRA, hOk.hpFOutRB, hOk.hpN])
  sep_apply (show Assn.free (x.doA.hp + 16 + 560 * x.doA.sl.S) (210 * x.doA.sl.S) =
      Assn.free (x.doA.hp + 16 + 560 * x.doA.sl.S) (60 * x.doA.sl.S) *
      Assn.free x.doRA.sl.pSlice (60 * x.doRA.sl.S) *
      Assn.free x.doRB.sl.pSlice (60 * x.doRB.sl.S) *
      Assn.free (x.doN.hp + 16 + 740 * x.doN.S) (30 * x.doN.S) by
    rw [peels_slice_split, hOk.hpSliceRA, hOk.hpSliceRB, hOk.hSRA, hOk.hSRB, hOk.hpN, hOk.hSN])
  -- `pBuf := hp + 16`
  sep_step; subst hpBuf
  -- Unpack argument equalities for Calls 2–4
  have := hOk.hpSpRA; have := hOk.hoLamA; have := hOk.ho0A; have := hOk.ho1A
  have := hOk.hpSliceRA; have := hOk.hpBdryRA; have := hOk.hpFOutRA; have := hOk.hSRA
  have := hOk.hpSpRB; have := hOk.hoLamB; have := hOk.ho0B; have := hOk.ho1B
  have := hOk.hpSliceRB; have := hOk.hpBdryRB; have := hOk.hpFOutRB; have := hOk.hSRB
  have := hOk.hpSpN; have := hOk.hpN; have := hOk.hSN
  -- Call 1: `doPeelAP`
  sep_apply (peels_roA x)
  sep_step from x.doA
  sep_apply (peels_roA x).symm
  -- Call 2: `doPeelRP` (`φ = 0`)
  sep_apply (peels_roRA x w hOk)
  sep_step from x.doRA
  sep_apply (peels_roRA x w hOk).symm
  -- Call 3: `doPeelRP` (`φ = 1`)
  sep_apply (peels_roRB x w hOk)
  sep_step from x.doRB
  sep_apply (peels_roRB x w hOk).symm
  -- Call 4: `doPeelNP`
  sep_apply (peels_roN x w hOk)
  sep_step from x.doN
  sep_apply (peels_roN x w hOk).symm
  -- Rewrite Slice 3/4 block bases back to `pBuf + 620*S`, `pBuf + 680*S`
  rw [hOk.hpSliceRA, hOk.hSRA, hOk.hpSliceRB, hOk.hSRB]
  dsimp only [lhRunHostDoPeelsSpec]
  sep_run

/-! ### Proof of `lhRunHostPasteSlice_meets` -/

private lemma pasteSlice_free_split (pBuf trackLen S : ℕ) (hS12 : 12 ≤ S)
    (hTr : trackLen ≤ 10 * S) :
    Assn.free (pBuf + 770 * S) (2111 * S) =
      Assn.free (pBuf + 770 * S) trackLen *
      Assn.free (pBuf + 770 * S + trackLen) (10 * S - trackLen) *
      Assn.free (pBuf + 780 * S) 12 *
      Assn.free (pBuf + 780 * S + 12) (S - 12) *
      Assn.free (pBuf + 781 * S) (2100 * S) := by
  have h2111 : 2111 * S = 10 * S + (S + 2100 * S) := by wr_omega
  rw [h2111,
    lhRunSph_free_peel (pBuf + 770 * S) (10 * S),
    lhRunSph_free_peel (pBuf + 770 * S + 10 * S) S,
    show pBuf + 770 * S + 10 * S = pBuf + 780 * S by wr_omega,
    show pBuf + 780 * S + S = pBuf + 781 * S by wr_omega,
    free_split_le (pBuf + 770 * S) trackLen (10 * S) hTr,
    free_split_le (pBuf + 780 * S) 12 S hS12]
  ac_rfl

private lemma pasteSlice_scr_merge (pBuf S : ℕ) (hS12 : 12 ≤ S) :
    Assn.block (pBuf + 780 * S) 12 * Assn.free (pBuf + 780 * S + 12) (S - 12) ≤
    Assn.block (pBuf + 780 * S) S := by
  calc _
      ≤ Assn.block (pBuf + 780 * S) 12 * Assn.block (pBuf + 780 * S + 12) (S - 12) := by
        gcongr; exact Assn.free_le_block _ _
    _ = Assn.block (pBuf + 780 * S) S := by
        rw [lhRunSph_block_add_eq rfl, Nat.add_sub_cancel' hS12]

private lemma pasteSlice_arith {w hp S : ℕ} (hS12 : 12 ≤ S)
    (hSliceW : hp + 16 + 2881 * S < 2 ^ w) :
    781 < 2 ^ w ∧ 780 < 2 ^ w ∧ 770 < 2 ^ w ∧ 746 < 2 ^ w ∧ 745 < 2 ^ w ∧ 744 < 2 ^ w ∧
    743 < 2 ^ w ∧ 685 < 2 ^ w ∧ 684 < 2 ^ w ∧ 683 < 2 ^ w ∧ 625 < 2 ^ w ∧ 624 < 2 ^ w ∧
    623 < 2 ^ w ∧ 565 < 2 ^ w ∧ 564 < 2 ^ w ∧ 563 < 2 ^ w ∧ 260 < 2 ^ w ∧
    47 < 2 ^ w ∧ 34 < 2 ^ w ∧ 16 < 2 ^ w ∧ 13 < 2 ^ w ∧ 12 < 2 ^ w ∧ 11 < 2 ^ w ∧
    10 < 2 ^ w ∧ 7 < 2 ^ w ∧ 5 < 2 ^ w ∧ 4 < 2 ^ w ∧ 3 < 2 ^ w ∧
    260 * S < 2 ^ w ∧ 563 * S < 2 ^ w ∧ 564 * S < 2 ^ w ∧ 565 * S < 2 ^ w ∧
    623 * S < 2 ^ w ∧ 624 * S < 2 ^ w ∧ 625 * S < 2 ^ w ∧
    683 * S < 2 ^ w ∧ 684 * S < 2 ^ w ∧ 685 * S < 2 ^ w ∧
    743 * S < 2 ^ w ∧ 744 * S < 2 ^ w ∧ 745 * S < 2 ^ w ∧ 746 * S < 2 ^ w ∧
    770 * S < 2 ^ w ∧ 780 * S < 2 ^ w ∧ 781 * S < 2 ^ w ∧
    hp + 16 < 2 ^ w ∧ hp + 7 < 2 ^ w ∧ hp + 16 + 260 * S < 2 ^ w ∧
    hp + 16 + 260 * S + 34 < 2 ^ w ∧ hp + 16 + 260 * S + 47 < 2 ^ w ∧
    hp + 16 + 563 * S < 2 ^ w ∧ hp + 16 + 564 * S < 2 ^ w ∧ hp + 16 + 565 * S < 2 ^ w ∧
    hp + 16 + 623 * S < 2 ^ w ∧ hp + 16 + 624 * S < 2 ^ w ∧ hp + 16 + 625 * S < 2 ^ w ∧
    hp + 16 + 683 * S < 2 ^ w ∧ hp + 16 + 684 * S < 2 ^ w ∧ hp + 16 + 685 * S < 2 ^ w ∧
    hp + 16 + 743 * S < 2 ^ w ∧ hp + 16 + 744 * S < 2 ^ w ∧ hp + 16 + 745 * S < 2 ^ w ∧
    hp + 16 + 746 * S < 2 ^ w ∧ hp + 16 + 770 * S < 2 ^ w ∧
    hp + 16 + 780 * S < 2 ^ w ∧ hp + 16 + 781 * S < 2 ^ w := by
  wr_omega

attribute [local irreducible] LhRunHostPasteIn.Ok LhRunHostPasteIn.flagTabs
  LhRunHostPasteIn.mapTabs LhRunHostPasteIn.pcs lhRunHostPasteCost letterPasteRingDet

set_option maxHeartbeats 600000 in
/-- Correctness and linear cost of `lhRunHostPasteSlice`. -/
public theorem lhRunHostPasteSlice_meets {w : ℕ} {p : Program} {fn pasteP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostPasteSlice pasteP))
    (hPa : Meets w p pasteP ((lhRunHostPasteSpec w).withCost fun y _ => lhRunHostPasteCost y)) :
    Meets w p fn ((lhRunHostPasteSliceSpec w).withCost fun x _ =>
      lhRunHostPasteSliceCost x) := by
  sep_enter x with hOk
  have hS12 := hOk.hS12; have hPasteOk := hOk.hPasteOk
  have hTrackLe := hOk.hTrackLe; have hSpaceEq := hOk.hSpaceEq
  have hBnds := pasteSlice_arith hS12 hOk.hSliceW
  rcases hBnds with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [lhRunHostPasteSliceCost] at *
  -- Split Slice 6 (`2111 * S`) into `pTrack`, `pScr`, `hp0`
  sep_apply (show Assn.free (x.hp + 7) 1 * Assn.free (x.hp + 16 + 770 * x.S) (2111 * x.S) =
      Assn.free x.paste.pOutPtr 1 *
      Assn.free x.paste.pTrack x.paste.trackLen *
      Assn.free (x.hp + 16 + 770 * x.S + x.paste.trackLen) (10 * x.S - x.paste.trackLen) *
      Assn.free x.paste.pScr 12 *
      Assn.free (x.hp + 16 + 780 * x.S + 12) (x.S - 12) *
      Assn.free x.paste.hp0 (lhRunHostPasteSpace x.paste + x.paste.rem) by
    rw [pasteSlice_free_split _ _ _ hS12 hTrackLe, hSpaceEq,
      hOk.hpOutPtr, hOk.hpTrack, hOk.hpScr, hOk.hp0]; ac_rfl)
  -- `pBuf := hp + 16`, `pSkelScr := pBuf + 260 * S`, load 7 words from `hp + 3..5, 10..13`
  sep_step; subst hpBuf
  sep_step; subst hpSkelScr
  sep_step; simp only [List.getElem_cons_zero] at hbdryA; subst hbdryA
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbdryRA; subst hbdryRA
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbdryRB; subst hbdryRB
  sep_step; simp only [List.getElem_cons_zero] at hfA; subst hfA
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hfRA; subst hfRA
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hfRB; subst hfRB
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hfN; subst hfN
  -- Unpack pointer equalities so `sep_step from x.paste` closes all 20 argument equalities
  have := hOk.hpFlat; have := hOk.hpOffs
  have := hOk.hpAT0; have := hOk.hpAT1; have := hOk.hpEncA
  have := hOk.hpRAT0; have := hOk.hpRAT1; have := hOk.hpEncRA
  have := hOk.hpRBT0; have := hOk.hpRBT1; have := hOk.hpEncRB
  have := hOk.hpNT0; have := hOk.hpNT1; have := hOk.hpNLb; have := hOk.hpEncN
  have := hOk.hpB; have := hOk.hpTrack; have := hOk.hp0
  have := hOk.hpOutPtr; have := hOk.hpScr
  -- Call `pasteP`
  sep_step from x.paste
  have hSpaceLe : lhRunHostPasteSpace x.paste ≤ 2100 * x.S := by wr_omega
  rw [hOk.hpTrack, hOk.hpOutPtr, hOk.hpScr, hOk.hp0] at *
  rw [Nat.add_assoc (x.hp + 16 + 781 * x.S), hSpaceEq]
  sep_apply (Assn.free_le_block (x.hp + 16 + 770 * x.S + x.paste.trackLen)
    (10 * x.S - x.paste.trackLen))
  sep_apply (pasteSlice_scr_merge (x.hp + 16) x.S hS12)
  have hretLe : hpOut ≤ x.hp + 16 + 781 * x.S + 2100 * x.S := by wr_omega
  dsimp only [lhRunHostPasteSliceSpec, Spec.withCost]
  sep_run

/-! ### Proof of `lhRunHostDoPaste_meets` -/

private lemma doPaste_arith {w hp S : ℕ} (hS12 : 12 ≤ S)
    (hSliceW : hp + 16 + 2881 * S < 2 ^ w) :
    742 < 2 ^ w ∧ 260 < 2 ^ w ∧ 41 < 2 ^ w ∧ 29 < 2 ^ w ∧ 27 < 2 ^ w ∧ 26 < 2 ^ w ∧
    24 < 2 ^ w ∧ 23 < 2 ^ w ∧ 16 < 2 ^ w ∧ 14 < 2 ^ w ∧ 4 < 2 ^ w ∧ 3 < 2 ^ w ∧
    2 < 2 ^ w ∧ 1 < 2 ^ w ∧
    260 * S < 2 ^ w ∧ 742 * S < 2 ^ w ∧
    hp + 16 < 2 ^ w ∧ hp + 16 + 260 * S < 2 ^ w ∧
    hp + 16 + 260 * S + 26 < 2 ^ w ∧ hp + 16 + 260 * S + 26 + 4 < 2 ^ w ∧
    hp + 16 + 742 * S < 2 ^ w := by
  wr_omega

attribute [local irreducible] lhRunHostPasteSliceCost

set_option maxHeartbeats 600000 in
/-- Correctness and linear cost of `lhRunHostDoPaste`. -/
public theorem lhRunHostDoPaste_meets {w : ℕ} {p : Program} {fn pasteSliceP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostDoPaste pasteSliceP))
    (hPS : Meets w p pasteSliceP ((lhRunHostPasteSliceSpec w).withCost fun y _ =>
      lhRunHostPasteSliceCost y)) :
    Meets w p fn ((lhRunHostDoPasteSpec w).withCost fun x _ => lhRunHostDoPasteCost x) := by
  sep_enter x with hOk
  have hSlOk := hOk.hSlOk
  have hS12 := hSlOk.hS12
  have hSpDL := hOk.hSpDL; have hChDL := hOk.hChDL
  have hW4Pos := hOk.hW4Pos; have hSA1Pos := hOk.hSA1Pos; have hSB1Pos := hOk.hSB1Pos
  have hCorL := hOk.hCorL; have hfOutB := hOk.hfOutB
  have hpSpDW := hOk.hpSpDW; have hpChDW := hOk.hpChDW
  have hpW4W := hOk.hpW4W; have hpSA1W := hOk.hpSA1W; have hpSB1W := hOk.hpSB1W
  have hOtnNW := hOk.hOtnNW
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    doPaste_arith hS12 hSlOk.hSliceW
  dsimp only [LhRunHostDoPasteIn.headRo, lhRunHostDoPasteCost] at *
  -- `pBuf := hp + 16`, 6 loads from `pSpD`
  sep_step; subst hpBuf
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp0] at hlenXbA; subst hlenXbA
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp3] at hlenXbB; subst hlenXbB
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp14] at hfOut; subst hfOut
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp23] at hpChD; subst hpChD
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp24] at hpXbA; subst hpXbA
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hSp27] at hpXbB; subst hpXbB
  -- 6 loads for chord starts `w4Start, sa1Start, sb1Start`
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hCh23] at hpW4N; subst hpW4N
  sep_step; rw [getElem_of_getD hW4Pos hOk.hW40] at hw4Start; subst hw4Start
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hCh29] at hpSA1N; subst hpSA1N
  sep_step; rw [getElem_of_getD hSA1Pos hOk.hSA10] at hsa1Start; subst hsa1Start
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hCh41] at hpSB1N; subst hpSB1N
  sep_step; rw [getElem_of_getD hSB1Pos hOk.hSB10] at hsb1Start; subst hsb1Start
  -- `pCorners` + 4 corner loads `c0, c1, c2, c4`
  sep_step; subst hpCorners
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hCor0] at hc0; subst hc0
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hCor1] at hc1; subst hc1
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hCor2] at hc2; subst hc2
  sep_step; rw [getElem_of_getD (by wr_omega) hOk.hCor4] at hc4; subst hc4
  -- `pOtnN` + load `fOutNear`
  sep_step; subst hpOtnN
  sep_step; rw [getElem_of_getD hfOutB hOk.hOtnN] at hfOutNear; subst hfOutNear
  -- Call `pasteSliceP`
  sep_step from x.sl
  dsimp only [lhRunHostDoPasteSpec, LhRunHostDoPasteIn.headRo, Spec.withCost]
  sep_run

end MinorDecomp
