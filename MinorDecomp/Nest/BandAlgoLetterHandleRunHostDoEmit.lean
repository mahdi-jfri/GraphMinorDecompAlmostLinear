/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostEmit
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Bridge
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Stage (e) Top-Level Host Emission Wrapper (`BandAlgoLetterHandleRunHostDoEmit`)

Two tiny 2-call procedures completing Stage (e) host rendition emission:

1. `lhRunHostEmitCells` (2 calls: `lhRunHostEmitNearD`, `lhRunHostEmitFar3`): emits all four
   non-hole cell batches (`near`, `farA`, `farRA`, `farRB`) into `(pCells, pCur)` and computes
   `topNodes` at `pTop`.
2. `lhRunHostDoEmit` (2 calls: `lhRunHostEmitCells`, `lcRunHostEmitRend` + 3-word descriptor
   store): computes Slice 7 pointers, emits cells and `hs.H.encode` at `pHEnc`, and writes
   `[hLen, 0, pHEnc]` at `hp[0..2]`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunHostEmitCells`: Combined Near + 3-Batch Far Cell Emitter -/

/-- Input record for `lhRunHostEmitCells`. -/
structure LhRunHostEmitCellsIn where
  nearD : LhRunHostEmitNearDIn
  far3 : LhRunHostEmitFar3In
  pBuf : ℕ
  S : ℕ

/-- Combined non-hole cells `near ++ farA ++ farRA ++ farRB`. -/
def LhRunHostEmitCellsIn.rest (x : LhRunHostEmitCellsIn) : List Cell :=
  x.nearD.near.emN ++ x.far3.emitted

/-- Emit `topNodes` + `nearCells` + `farACells` + `farRCells 0` + `farRCells 1` (2 calls). -/
wram_def lhRunHostEmitCells (emitNearDP emitFar3P : ℕ)
    (pCropD, pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD, pBuf, S,
     pMpA, pMpRA, pMpRB, pMpN, pTop, pCells, pCur) {
  d := emitNearDP(pSpD, pBuf + 740 * S, pBuf + 742 * S, pMpN, pTop, pBuf + 2882 * S,
    pCur, pCells)
  d := emitFar3P(pCropD, pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD,
    pBuf + 560 * S, pBuf + 562 * S, pMpA,
    pBuf + 620 * S, pBuf + 622 * S, pMpRA,
    pBuf + 680 * S, pBuf + 682 * S, pMpRB, pCells, pCur)
  return 0
}

/-- Linear cost of `lhRunHostEmitCells`. -/
def lhRunHostEmitCellsCost (x : LhRunHostEmitCellsIn) : ℕ :=
  lhRunHostEmitNearDCost x.nearD + lhRunHostEmitFar3Cost x.far3 + 120

/-- Preconditions for `lhRunHostEmitCells`. -/
structure LhRunHostEmitCellsIn.Ok (x : LhRunHostEmitCellsIn) (w : ℕ) : Prop where
  hNearOk : x.nearD.Ok w
  hFar3Ok : x.far3.Ok w
  hpSideA : x.far3.bA.pSide = x.pBuf + 560 * x.S
  hpOtnA : x.far3.bA.pOtn = x.pBuf + 562 * x.S
  hpSideRA : x.far3.bRA.pSide = x.pBuf + 620 * x.S
  hpOtnRA : x.far3.bRA.pOtn = x.pBuf + 622 * x.S
  hpSideRB : x.far3.bRB.pSide = x.pBuf + 680 * x.S
  hpOtnRB : x.far3.bRB.pOtn = x.pBuf + 682 * x.S
  hpSideN : x.nearD.pSideN = x.pBuf + 740 * x.S
  hpOtnN : x.nearD.pOtnN = x.pBuf + 742 * x.S
  hpSFBN : x.nearD.pSphFB = x.pBuf + 2882 * x.S
  hpCellsEq : x.far3.bA.pCells = x.nearD.pCells
  hpCurEq : x.far3.bA.pCur = x.nearD.pCur
  hCapN : x.nearD.near.capCells = 20 * x.S
  hPrefA : x.far3.bA.pref = x.nearD.near.emN.flatMap Cell.encode
  hCntA : x.far3.bA.cnt0 = x.nearD.near.emN.length
  hMOutA : x.far3.bA.mOut = 20 * x.S - (x.nearD.near.emN.flatMap Cell.encode).length
  hS0 : 0 < x.S
  hBufW : x.pBuf + 2882 * x.S < 2 ^ w

/-- Specification of `lhRunHostEmitCells`. -/
def lhRunHostEmitCellsSpec (w : ℕ) : Spec LhRunHostEmitCellsIn where
  pre := fun x args =>
    ⌜args = [x.far3.bA.pCellD, x.far3.bRA.pCellD, x.far3.bRB.pCellD,
        x.far3.bA.pRefD, x.far3.bRA.pRefD, x.far3.bRB.pRefD,
        x.nearD.pSpD, x.pBuf, x.S,
        x.far3.bA.pMp, x.far3.bRA.pMp, x.far3.bRB.pMp, x.nearD.pMpN,
        x.nearD.pTop, x.nearD.pCells, x.nearD.pCur] ∧ x.Ok w⌝ *
    Assn.list x.nearD.pSpD x.nearD.spD * x.nearD.roTabs * x.far3.roTabs *
    Assn.free x.nearD.pTop x.nearD.near.Γ_top.length *
    Assn.free x.nearD.pSphFB x.nearD.near.sphCells.length *
    Assn.free x.nearD.pCur 2 *
    Assn.free x.nearD.pCells (20 * x.S)
  post := fun x args ret =>
    let restEnc := x.rest.flatMap Cell.encode
    ⌜args = [x.far3.bA.pCellD, x.far3.bRA.pCellD, x.far3.bRB.pCellD,
        x.far3.bA.pRefD, x.far3.bRA.pRefD, x.far3.bRB.pRefD,
        x.nearD.pSpD, x.pBuf, x.S,
        x.far3.bA.pMp, x.far3.bRA.pMp, x.far3.bRB.pMp, x.nearD.pMpN,
        x.nearD.pTop, x.nearD.pCells, x.nearD.pCur] ∧ ret = 0⌝ *
    Assn.list x.nearD.pSpD x.nearD.spD * x.nearD.roTabs * x.far3.roTabs *
    Assn.list x.nearD.pTop x.nearD.near.topNodes *
    Assn.block x.nearD.pSphFB x.nearD.near.sphCells.length *
    Assn.list x.nearD.pCur [x.rest.length, restEnc.length] *
    Assn.list x.nearD.pCells (restEnc ++ List.replicate (20 * x.S - restEnc.length) 0)

/-! ## 2. `lhRunHostDoEmit`: Stage (e) Top-Level Host Emission Wrapper -/

/-- Input record for `lhRunHostDoEmit`. -/
structure LhRunHostDoEmitIn where
  cells : LhRunHostEmitCellsIn
  H_map : NodeMap
  pHMap : ℕ
  outerOut : ℕ
  bdryN : ℕ
  hp : ℕ

/-- Assembled `LcRunHostEmitRendIn` for `lhRunHostDoEmit`. -/
def LhRunHostDoEmitIn.rendIn (x : LhRunHostDoEmitIn) : LcRunHostEmitRendIn where
  H_map := x.H_map
  mpA := x.cells.far3.bA.mpTab
  mpN := x.cells.nearD.near.mpN
  otnA := x.cells.far3.bA.otn
  outerOut := x.outerOut
  bdryN := x.bdryN
  topNodes := x.cells.nearD.near.topNodes
  rest := x.cells.rest
  capCells := 20 * x.cells.S
  capOut := 300 * x.cells.S

/-- Emitted host rendition. -/
def LhRunHostDoEmitIn.hostRend (x : LhRunHostDoEmitIn) : Rendition :=
  x.rendIn.hostRend

/-- Stage (e) top-level host emission wrapper (2 calls + 3-word descriptor store). -/
wram_def lhRunHostDoEmit (emitCellsP emitRendP : ℕ)
    (pCropD, pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD, hp, S) {
  pBuf := hp + 16
  fA := mem[hp + 10]
  fRA := mem[hp + 11]
  fRB := mem[hp + 12]
  pMpA := (pBuf + 770 * S) + 4
  pMpRA := pMpA + fA
  pMpRB := pMpRA + fRA
  pMpN := pMpRB + fRB
  pTop := pBuf + 2881 * S
  pCells := pBuf + 2883 * S
  pHEnc := pBuf + 2903 * S
  d := emitCellsP(pCropD, pRcAD, pRcBD, pRfAD, pRfRAD, pRfRBD, pSpD, pBuf, S,
    pMpA, pMpRA, pMpRB, pMpN, pTop, pCells, hp + 8)
  bdryN := mem[hp + 6]
  pHMap := mem[hp + 7]
  outerOut := mem[pCropD + 7]
  gamLen := mem[pSpD + 19]
  hLen := emitRendP(pHMap, pMpA, pMpN, pBuf + 562 * S, outerOut, bdryN, pTop, gamLen,
    pCells, hp + 8, pHEnc)
  mem[hp + 0] := hLen
  mem[hp + 1] := 0
  mem[hp + 2] := pHEnc
  return hLen
}

/-- Linear cost of `lhRunHostDoEmit`. -/
def lhRunHostDoEmitCost (x : LhRunHostDoEmitIn) : ℕ :=
  lhRunHostEmitCellsCost x.cells + lcRunHostEmitRendCost x.rendIn + 300

/-- Read-only tables kept intact by `lhRunHostDoEmit`. -/
def LhRunHostDoEmitIn.roTabs (x : LhRunHostDoEmitIn) : Assn :=
  Assn.list x.cells.nearD.pSpD x.cells.nearD.spD *
  Assn.list (x.hp + 6) [x.bdryN, x.pHMap] *
  Assn.list (x.hp + 10) [x.cells.far3.bA.mpTab.length, x.cells.far3.bRA.mpTab.length,
    x.cells.far3.bRB.mpTab.length] *
  x.cells.nearD.roTabs * x.cells.far3.roTabs * Assn.list x.pHMap x.H_map.encode

/-- Preconditions for `lhRunHostDoEmit`. -/
structure LhRunHostDoEmitIn.Ok (x : LhRunHostDoEmitIn) (w : ℕ) : Prop where
  hS0 : 0 < x.cells.S
  hCellsOk : x.cells.Ok w
  hpBuf : x.cells.pBuf = x.hp + 16
  hCropDL : 8 ≤ x.cells.far3.bA.cellD.length
  hCropD7 : x.cells.far3.bA.cellD.getD 7 0 = x.outerOut
  hpMpA : x.cells.far3.bA.pMp = x.hp + 16 + 770 * x.cells.S + 4
  hpMpRA : x.cells.far3.bRA.pMp = x.cells.far3.bA.pMp + x.cells.far3.bA.mpTab.length
  hpMpRB : x.cells.far3.bRB.pMp = x.cells.far3.bRA.pMp + x.cells.far3.bRA.mpTab.length
  hpMpN : x.cells.nearD.pMpN = x.cells.far3.bRB.pMp + x.cells.far3.bRB.mpTab.length
  hpTopN : x.cells.nearD.pTop = x.hp + 16 + 2881 * x.cells.S
  hpCellsN : x.cells.nearD.pCells = x.hp + 16 + 2883 * x.cells.S
  hpCurN : x.cells.nearD.pCur = x.hp + 8
  hgamS : x.cells.nearD.near.Γ_top.length ≤ x.cells.S
  hncS : x.cells.nearD.near.sphCells.length ≤ x.cells.S
  hrestC : (x.cells.rest.flatMap Cell.encode).length ≤ 20 * x.cells.S
  hhostC : x.hostRend.encode.length ≤ 300 * x.cells.S
  houtB : x.outerOut < x.cells.far3.bA.otn.length
  hotnAB : ∀ u ∈ x.cells.far3.bA.otn, u < x.cells.far3.bA.mpTab.length
  hbdryB : x.bdryN < x.cells.nearD.near.mpN.length
  houtW : x.rendIn.outerH < 2 ^ w
  hholW : x.rendIn.holeH < 2 ^ w
  hnrW : x.cells.rest.length + 1 < 2 ^ w
  hpHM : x.pHMap + x.H_map.encode.length < 2 ^ w
  hpHE : x.hp + 16 + 2903 * x.cells.S + 300 * x.cells.S < 2 ^ w

/-- Specification of `lhRunHostDoEmit`. -/
def lhRunHostDoEmitSpec (w : ℕ) : Spec LhRunHostDoEmitIn where
  pre := fun x args =>
    let S := x.cells.S
    let pBuf := x.hp + 16
    ⌜args = [x.cells.far3.bA.pCellD, x.cells.far3.bRA.pCellD, x.cells.far3.bRB.pCellD,
        x.cells.far3.bA.pRefD, x.cells.far3.bRA.pRefD, x.cells.far3.bRB.pRefD,
        x.cells.nearD.pSpD, x.hp, S] ∧ x.Ok w⌝ *
    x.roTabs *
    Assn.free x.hp 3 *
    Assn.free (x.hp + 8) 2 *
    Assn.free (pBuf + 2881 * S) S *
    Assn.free (pBuf + 2882 * S) S *
    Assn.free (pBuf + 2883 * S) (20 * S) *
    Assn.free (pBuf + 2903 * S) (300 * S)
  post := fun x args ret =>
    let S := x.cells.S
    let pBuf := x.hp + 16
    let pHEnc := pBuf + 2903 * S
    let hEnc := x.hostRend.encode
    ⌜args = [x.cells.far3.bA.pCellD, x.cells.far3.bRA.pCellD, x.cells.far3.bRB.pCellD,
        x.cells.far3.bA.pRefD, x.cells.far3.bRA.pRefD, x.cells.far3.bRB.pRefD,
        x.cells.nearD.pSpD, x.hp, S] ∧ ret = hEnc.length⌝ *
    x.roTabs *
    Assn.list x.hp [hEnc.length, 0, pHEnc] *
    Assn.block (x.hp + 8) 2 *
    Assn.block (pBuf + 2881 * S) S *
    Assn.block (pBuf + 2882 * S) S *
    Assn.block (pBuf + 2883 * S) (20 * S) *
    Assn.list pHEnc hEnc *
    Assn.block (pHEnc + hEnc.length) (300 * S - hEnc.length)

end

/-! ## 3. Proofs -/

private def far3RoRest (f : LhRunHostEmitFar3In) : Assn :=
  Assn.list f.bA.pRefD f.bA.refD *
  Assn.list f.bA.pPF (f.bA.cells.map Cell.ports).flatten *
  Assn.list f.bA.pPO (csrListOffs (f.bA.cells.map Cell.ports)) *
  Assn.list f.bA.pVF (f.bA.cells.map Cell.verts).flatten *
  Assn.list f.bA.pVO (csrListOffs (f.bA.cells.map Cell.verts)) *
  Assn.list f.bA.pEF (f.bA.cells.map Cell.edges).flatten *
  Assn.list f.bA.pEO (csrListOffs (f.bA.cells.map Cell.edges)) *
  Assn.list f.bA.pFA f.bA.fAs * Assn.list f.bA.pFB f.bA.fBs *
  Assn.list f.bA.pSide f.bA.side * f.bRA.roTabs * f.bRB.roTabs

private lemma far3_roTabs_split (f : LhRunHostEmitFar3In) :
    f.roTabs =
      Assn.list f.bA.pCellD f.bA.cellD * Assn.list f.bA.pOtn f.bA.otn *
      Assn.list f.bA.pMp f.bA.mpTab * far3RoRest f := by
  dsimp only [LhRunHostEmitFar3In.roTabs, LhRunHostEmitOneIn.roTabs, far3RoRest]
  ac_rfl

private lemma emitCells_rest_eqs (x : LhRunHostEmitCellsIn) (w : ℕ) (hOk : x.Ok w) :
    x.far3.bA.pref ++ x.far3.emitted.flatMap Cell.encode = x.rest.flatMap Cell.encode ∧
    x.far3.bA.mOut - (x.far3.emitted.flatMap Cell.encode).length =
      20 * x.S - (x.rest.flatMap Cell.encode).length ∧
    x.far3.bA.cnt0 + x.far3.emitted.length = x.rest.length ∧
    x.far3.bA.pref.length + (x.far3.emitted.flatMap Cell.encode).length =
      (x.rest.flatMap Cell.encode).length := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hOk.hPrefA]; simp [LhRunHostEmitCellsIn.rest, List.flatMap_append]
  · rw [hOk.hMOutA]; simp only [LhRunHostEmitCellsIn.rest, List.flatMap_append, List.length_append,
      Nat.sub_sub]
  · rw [hOk.hCntA]; simp [LhRunHostEmitCellsIn.rest]
  · rw [hOk.hPrefA]; simp [LhRunHostEmitCellsIn.rest, List.flatMap_append]

private lemma emitCells_arith {w pBuf S : ℕ} (hS0 : 0 < S) (hBufW : pBuf + 2882 * S < 2 ^ w) :
    560 < 2 ^ w ∧ 562 < 2 ^ w ∧ 620 < 2 ^ w ∧ 622 < 2 ^ w ∧
    680 < 2 ^ w ∧ 682 < 2 ^ w ∧ 740 < 2 ^ w ∧ 742 < 2 ^ w ∧ 2882 < 2 ^ w ∧
    560 * S < 2 ^ w ∧ 562 * S < 2 ^ w ∧ 620 * S < 2 ^ w ∧ 622 * S < 2 ^ w ∧
    680 * S < 2 ^ w ∧ 682 * S < 2 ^ w ∧ 740 * S < 2 ^ w ∧ 742 * S < 2 ^ w ∧
    2882 * S < 2 ^ w ∧
    pBuf + 560 * S < 2 ^ w ∧ pBuf + 562 * S < 2 ^ w ∧
    pBuf + 620 * S < 2 ^ w ∧ pBuf + 622 * S < 2 ^ w ∧
    pBuf + 680 * S < 2 ^ w ∧ pBuf + 682 * S < 2 ^ w ∧
    pBuf + 740 * S < 2 ^ w ∧ pBuf + 742 * S < 2 ^ w := by
  have : 2882 ≤ 2882 * S := Nat.le_mul_of_pos_right 2882 hS0
  wr_omega

attribute [local irreducible] LhRunHostEmitOneIn.Ok LhRunHostEmitOneIn.roTabs
  LhRunHostEmitFar3In.Ok LhRunHostEmitFar3In.roTabs LhRunHostEmitNearDIn.roBase
  LhRunHostEmitNearDIn.roTabs far3RoRest LhRunHostEmitCellsIn.rest
  lhRunHostEmitNearDCost lhRunHostEmitFar3Cost

set_option maxHeartbeats 400000 in
/-- Correctness and linear cost of `lhRunHostEmitCells`. -/
public theorem lhRunHostEmitCells_meets {w : ℕ} {p : Program} {fn emitNearDP emitFar3P : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostEmitCells emitNearDP emitFar3P))
    (hN : Meets w p emitNearDP ((lhRunHostEmitNearDSpec w).withCost fun y _ =>
      lhRunHostEmitNearDCost y))
    (hF3 : Meets w p emitFar3P ((lhRunHostEmitFar3Spec w).withCost fun y _ =>
      lhRunHostEmitFar3Cost y)) :
    Meets w p fn ((lhRunHostEmitCellsSpec w).withCost fun x _ => lhRunHostEmitCellsCost x) := by
  sep_enter x with hOk
  have hNearOk := hOk.hNearOk
  have hFar3Ok := hOk.hFar3Ok
  have hpSideA := hOk.hpSideA; have hpOtnA := hOk.hpOtnA
  have hpSideRA := hOk.hpSideRA; have hpOtnRA := hOk.hpOtnRA
  have hpSideRB := hOk.hpSideRB; have hpOtnRB := hOk.hpOtnRB
  have hpSideN := hOk.hpSideN; have hpOtnN := hOk.hpOtnN
  have hpSFBN := hOk.hpSFBN; have hpCellsEq := hOk.hpCellsEq; have hpCurEq := hOk.hpCurEq
  have hCapN := hOk.hCapN; have hPrefA := hOk.hPrefA; have hCntA := hOk.hCntA
  have hMOutA := hOk.hMOutA; have hBufW := hOk.hBufW
  obtain ⟨hRestApp, hRestSub, hRestCnt, hRestLen⟩ := emitCells_rest_eqs x w hOk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    emitCells_arith hOk.hS0 hBufW
  dsimp only [lhRunHostEmitCellsCost] at *
  -- Call 1: `emitNearDP`
  rw [← hCapN]
  sep_step from x.nearD
  rw [hCapN]
  -- Call 2: `emitFar3P`
  rw [← hMOutA, ← hPrefA, ← hCntA, ← hpCellsEq, ← hpCurEq]
  sep_step from x.far3
  -- Finish
  rw [hpCellsEq, hpCurEq, hRestApp, hRestSub, hRestCnt, hRestLen]
  dsimp only [lhRunHostEmitCellsSpec]
  sep_run

private lemma getElem_of_getD {l : List ℕ} {i v : ℕ} (hi : i < l.length) (h : l.getD i 0 = v) :
    l[i]'hi = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

private lemma free_split_le (a m n : ℕ) (h : m ≤ n) :
    Assn.free a n = Assn.free a m * Assn.free (a + m) (n - m) := by
  conv_lhs => rw [show n = m + (n - m) by wr_omega]
  exact lhRunSph_free_peel a m (n - m)

private lemma block_merge_free_le (a m n : ℕ) (h : m ≤ n) :
    Assn.block a m * Assn.free (a + m) (n - m) ≤ Assn.block a n := by
  calc Assn.block a m * Assn.free (a + m) (n - m)
      ≤ Assn.block a m * Assn.block (a + m) (n - m) := by
        gcongr; exact Assn.free_le_block (a + m) (n - m)
    _ = Assn.block a n := by
        rw [lhRunSph_block_add_eq rfl, Nat.add_sub_cancel' h]

private def emitRendDirectSpec (w : ℕ) : Spec LhRunHostDoEmitIn where
  pre := fun x args =>
    let S := x.cells.S
    let pBuf := x.hp + 16
    let pCells := pBuf + 2883 * S
    let pHEnc := pBuf + 2903 * S
    let restEnc := x.cells.rest.flatMap Cell.encode
    ⌜args = [x.pHMap, x.cells.far3.bA.pMp, x.cells.nearD.pMpN, x.cells.far3.bA.pOtn,
        x.outerOut, x.bdryN, pBuf + 2881 * S, x.cells.nearD.near.Γ_top.length,
        pCells, x.hp + 8, pHEnc] ∧ x.Ok w⌝ *
    Assn.list x.pHMap x.H_map.encode *
    Assn.list x.cells.far3.bA.pMp x.cells.far3.bA.mpTab *
    Assn.list x.cells.nearD.pMpN x.cells.nearD.near.mpN *
    Assn.list x.cells.far3.bA.pOtn x.cells.far3.bA.otn *
    Assn.list (pBuf + 2881 * S) x.cells.nearD.near.topNodes *
    Assn.list pCells (restEnc ++ List.replicate (20 * S - restEnc.length) 0) *
    Assn.list (x.hp + 8) [x.cells.rest.length, restEnc.length] *
    Assn.free pHEnc (300 * S)
  post := fun x args ret =>
    let S := x.cells.S
    let pBuf := x.hp + 16
    let pCells := pBuf + 2883 * S
    let pHEnc := pBuf + 2903 * S
    let hEnc := x.hostRend.encode
    ⌜args = [x.pHMap, x.cells.far3.bA.pMp, x.cells.nearD.pMpN, x.cells.far3.bA.pOtn,
        x.outerOut, x.bdryN, pBuf + 2881 * S, x.cells.nearD.near.Γ_top.length,
        pCells, x.hp + 8, pHEnc] ∧ ret = hEnc.length⌝ *
    Assn.list x.pHMap x.H_map.encode *
    Assn.list x.cells.far3.bA.pMp x.cells.far3.bA.mpTab *
    Assn.list x.cells.nearD.pMpN x.cells.nearD.near.mpN *
    Assn.list x.cells.far3.bA.pOtn x.cells.far3.bA.otn *
    Assn.block (pBuf + 2881 * S) x.cells.nearD.near.Γ_top.length *
    Assn.block pCells (20 * S) *
    Assn.block (x.hp + 8) 2 *
    Assn.list pHEnc hEnc *
    Assn.block (pHEnc + hEnc.length) (300 * S - hEnc.length)

private lemma emitRend_direct {w : ℕ} {p : Program} {emitRendP : ℕ}
    (hR : Meets w p emitRendP ((lcRunHostEmitRendSpec w).withCost fun y _ =>
      lcRunHostEmitRendCost y)) :
    Meets w p emitRendP ((emitRendDirectSpec w).withCost fun x _ =>
      lcRunHostEmitRendCost x.rendIn) := by
  refine Meets.weaken hR ?_
  intro x args _ h c _ hpre
  refine ⟨x.rendIn, ?_, ?_⟩
  · dsimp only [Spec.withCost, emitRendDirectSpec, lcRunHostEmitRendSpec,
      LhRunHostDoEmitIn.rendIn, LhRunHostDoEmitIn.hostRend] at hpre ⊢
    rw [mul_comm _ ($ _), Assn.credits_mul_apply] at hpre ⊢
    simp only [mul_assoc] at hpre ⊢
    obtain ⟨⟨hargs, hOk⟩, hmem⟩ := Assn.pure_mul_apply.mp hpre
    have hAOk : x.cells.far3.bA.Ok w := by
      have h3 := hOk.hCellsOk.hFar3Ok; rw [LhRunHostEmitFar3In.Ok] at h3; exact h3.1
    have hpOA : x.cells.far3.bA.pOtn + x.cells.far3.bA.otn.length < 2 ^ w := by
      rw [LhRunHostEmitOneIn.Ok] at hAOk
      exact hAOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpMA : x.cells.far3.bA.pMp + x.cells.far3.bA.mpTab.length < 2 ^ w := by
      rw [LhRunHostEmitOneIn.Ok] at hAOk
      exact hAOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hTopL : x.cells.nearD.near.topNodes.length = x.cells.nearD.near.Γ_top.length := by
      simp [LcRunHostEmitNearIn.topNodes]
    refine (Assn.iSup_apply _ _ _).mpr ⟨x.pHMap,
      (Assn.iSup_apply _ _ _).mpr ⟨x.cells.far3.bA.pMp,
      (Assn.iSup_apply _ _ _).mpr ⟨x.cells.nearD.pMpN,
      (Assn.iSup_apply _ _ _).mpr ⟨x.cells.far3.bA.pOtn,
      (Assn.iSup_apply _ _ _).mpr ⟨x.hp + 16 + 2881 * x.cells.S,
      (Assn.iSup_apply _ _ _).mpr ⟨x.hp + 16 + 2883 * x.cells.S,
      (Assn.iSup_apply _ _ _).mpr ⟨x.hp + 8,
      (Assn.iSup_apply _ _ _).mpr ⟨x.hp + 16 + 2903 * x.cells.S, ?_⟩⟩⟩⟩⟩⟩⟩⟩
    apply Assn.pure_mul_apply.mpr
    refine ⟨⟨by rw [hTopL]; exact hargs, hOk.houtB, hOk.hotnAB, hOk.hbdryB, hOk.hrestC,
      hOk.hhostC, hOk.houtW, hOk.hholW, hOk.hnrW, hOk.hpHM, hpMA, hOk.hCellsOk.hNearOk.hpMN, hpOA,
      by rw [hTopL]; have := hOk.hgamS; have := hOk.hpHE; wr_omega,
      by have := hOk.hpHE; wr_omega,
      by have := hOk.hpHE; wr_omega,
      hOk.hpHE,
      by have := hOk.hCellsOk.hNearOk.hw65; wr_omega⟩, hmem⟩
  · intro v h' c' hpost
    dsimp only [Spec.withCost, lcRunHostEmitRendSpec, emitRendDirectSpec,
      LhRunHostDoEmitIn.rendIn, LhRunHostDoEmitIn.hostRend] at hpre hpost ⊢
    rw [mul_comm _ ($ _), Assn.credits_mul_apply] at hpre
    simp only [mul_assoc] at hpre
    obtain ⟨⟨hargsX, _⟩, _⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨p1, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p2, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p3, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p4, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p5, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p6, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p7, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p8, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    simp only [mul_assoc] at hpost
    obtain ⟨⟨hargsP, hv⟩, hmem⟩ := Assn.pure_mul_apply.mp hpost
    have hTopL : x.cells.nearD.near.topNodes.length = x.cells.nearD.near.Γ_top.length := by
      simp [LcRunHostEmitNearIn.topNodes]
    rw [hTopL] at hargsP hmem
    have heq : [p1, p2, p3, p4, x.outerOut, x.bdryN, p5, x.cells.nearD.near.Γ_top.length,
        p6, p7, p8] =
        [x.pHMap, x.cells.far3.bA.pMp, x.cells.nearD.pMpN, x.cells.far3.bA.pOtn,
          x.outerOut, x.bdryN, x.hp + 16 + 2881 * x.cells.S, x.cells.nearD.near.Γ_top.length,
          x.hp + 16 + 2883 * x.cells.S, x.hp + 8, x.hp + 16 + 2903 * x.cells.S] :=
      hargsP.symm.trans hargsX
    simp only [List.cons.injEq, and_true, true_and] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    apply Assn.le_mul_gc
    simp only [mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨⟨hargsX, hv⟩, hmem⟩

private lemma doEmit_arith {w hp S pMpA pMpRA pMpRB pMpN fA fRA fRB : ℕ}
    (hS0 : 0 < S)
    (hpHEW : hp + 16 + 2903 * S + 300 * S < 2 ^ w)
    (hpMpA : pMpA = hp + 16 + 770 * S + 4)
    (hpMpRA : pMpRA = pMpA + fA)
    (hpMpRB : pMpRB = pMpRA + fRA)
    (hpMpN : pMpN = pMpRB + fRB)
    (hpMpNW : pMpN < 2 ^ w) :
    562 < 2 ^ w ∧ 770 < 2 ^ w ∧ 2881 < 2 ^ w ∧ 2883 < 2 ^ w ∧ 2903 < 2 ^ w ∧
    562 * S < 2 ^ w ∧ 770 * S < 2 ^ w ∧
    2881 * S < 2 ^ w ∧ 2883 * S < 2 ^ w ∧ 2903 * S < 2 ^ w ∧
    hp + 16 < 2 ^ w ∧ hp + 16 + 562 * S < 2 ^ w ∧
    hp + 16 + 770 * S < 2 ^ w ∧ hp + 16 + 770 * S + 4 < 2 ^ w ∧
    pMpA + fA < 2 ^ w ∧ pMpRA + fRA < 2 ^ w ∧ pMpRB + fRB < 2 ^ w ∧
    pMpA < 2 ^ w ∧ pMpRA < 2 ^ w ∧ pMpRB < 2 ^ w ∧ pMpN < 2 ^ w ∧
    hp + 16 + 2881 * S < 2 ^ w ∧ hp + 16 + 2883 * S < 2 ^ w ∧
    hp + 16 + 2903 * S < 2 ^ w := by
  have : 2903 ≤ 2903 * S := Nat.le_mul_of_pos_right 2903 hS0
  wr_omega

attribute [local irreducible] LhRunHostDoEmitIn.rendIn LhRunHostDoEmitIn.hostRend
  lcRunHostEmitRendCost lhRunHostEmitCellsCost

set_option maxHeartbeats 400000 in
/-- Correctness and linear cost of `lhRunHostDoEmit`. -/
public theorem lhRunHostDoEmit_meets {w : ℕ} {p : Program} {fn emitCellsP emitRendP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostDoEmit emitCellsP emitRendP))
    (hC : Meets w p emitCellsP ((lhRunHostEmitCellsSpec w).withCost fun y _ =>
      lhRunHostEmitCellsCost y))
    (hR : Meets w p emitRendP ((lcRunHostEmitRendSpec w).withCost fun y _ =>
      lcRunHostEmitRendCost y)) :
    Meets w p fn ((lhRunHostDoEmitSpec w).withCost fun x _ => lhRunHostDoEmitCost x) := by
  have hRD := emitRend_direct hR
  sep_enter x with hOk
  have hCellsOk := hOk.hCellsOk
  have hNearOk := hCellsOk.hNearOk
  have hCropDL := hOk.hCropDL; have hCropD7 := hOk.hCropD7
  have hSpDL := hNearOk.hSpDL; have hpSpD := hNearOk.hpSpD; have hw65 := hNearOk.hw65
  have hpBufEq := hOk.hpBuf
  have hpOtnA : x.cells.far3.bA.pOtn = x.hp + 16 + 562 * x.cells.S := by
    rw [hCellsOk.hpOtnA, hpBufEq]
  have hpSFBN : x.cells.nearD.pSphFB = x.hp + 16 + 2882 * x.cells.S := by
    rw [hCellsOk.hpSFBN, hpBufEq]
  have hpTopN := hOk.hpTopN; have hpCellsN := hOk.hpCellsN; have hpCurN := hOk.hpCurN
  have hgamS := hOk.hgamS; have hncS := hOk.hncS
  have hpHEW := hOk.hpHE
  have hhLenW : x.hostRend.encode.length < 2 ^ w := by have := hOk.hhostC; wr_omega
  have hCropDW : x.cells.far3.bA.pCellD + x.cells.far3.bA.cellD.length < 2 ^ w := by
    have h3 := hCellsOk.hFar3Ok; rw [LhRunHostEmitFar3In.Ok] at h3
    have hA := h3.1; rw [LhRunHostEmitOneIn.Ok] at hA
    exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBnds := doEmit_arith hOk.hS0 hpHEW hOk.hpMpA hOk.hpMpRA hOk.hpMpRB hOk.hpMpN
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hNearOk.hpMN)
  rcases hBnds with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [LhRunHostDoEmitIn.roTabs, lhRunHostDoEmitCost] at *
  -- Split `hp + 0..2`, `pTop`, `pSphFB`
  sep_apply (show Assn.free x.hp 3 = Assn.list x.hp [0, 0, 0] from rfl)
  sep_apply (free_split_le (x.hp + 16 + 2881 * x.cells.S) x.cells.nearD.near.Γ_top.length
    x.cells.S hgamS)
  sep_apply (free_split_le (x.hp + 16 + 2882 * x.cells.S) x.cells.nearD.near.sphCells.length
    x.cells.S hncS)
  -- `pBuf := hp + 16` and load `fA, fRA, fRB`
  sep_step; subst hpBuf
  sep_step; simp only [List.getElem_cons_zero] at hfA; subst hfA
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hfRA; subst hfRA
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hfRB; subst hfRB
  -- Compute `pMpA, pMpRA, pMpRB, pMpN, pTop, pCells, pHEnc`
  sep_step; rw [← hOk.hpMpA] at hpMpA; subst hpMpA
  sep_step; rw [← hOk.hpMpRA] at hpMpRA; subst hpMpRA
  sep_step; rw [← hOk.hpMpRB] at hpMpRB; subst hpMpRB
  sep_step; rw [← hOk.hpMpN] at hpMpN; subst hpMpN
  sep_step; subst hpTop
  sep_step; subst hpCells
  sep_step; subst hpHEnc
  -- Call 1: `emitCellsP`
  rw [← hpTopN, ← hpSFBN, ← hpCurN, ← hpCellsN]
  sep_step from x.cells
  rw [hpTopN, hpSFBN, hpCurN, hpCellsN]
  -- Load `bdryN, pHMap, outerOut, gamLen`
  sep_step; simp only [List.getElem_cons_zero] at hbdryN; subst hbdryN
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpHMap; subst hpHMap
  sep_apply (far3_roTabs_split x.cells.far3)
  sep_step
  rw [getElem_of_getD (by wr_omega) hCropD7] at houterOut; subst houterOut
  sep_step
  rw [getElem_of_getD (by wr_omega) hNearOk.hSp19] at hgamLen; subst hgamLen
  -- Expose `pMpN` for Call 2 (`pOtnA`, `pMpA` are already exposed)
  sep_apply (show x.cells.nearD.roTabs =
    x.cells.nearD.roBase * Assn.list x.cells.nearD.pMpN x.cells.nearD.near.mpN by
    rw [LhRunHostEmitNearDIn.roTabs])
  -- Call 2: `emitRendP`
  sep_step from x
  subst hhLen
  -- Re-fold `far3.roTabs` and `nearD.roTabs`, merge trailing free halves of `pTop` and `pSphFB`
  sep_apply (far3_roTabs_split x.cells.far3).symm
  sep_apply (show x.cells.nearD.roBase * Assn.list x.cells.nearD.pMpN x.cells.nearD.near.mpN =
    x.cells.nearD.roTabs by rw [LhRunHostEmitNearDIn.roTabs])
  sep_apply (block_merge_free_le (x.hp + 16 + 2881 * x.cells.S)
    x.cells.nearD.near.Γ_top.length x.cells.S hgamS)
  sep_apply (block_merge_free_le (x.hp + 16 + 2882 * x.cells.S)
    x.cells.nearD.near.sphCells.length x.cells.S hncS)
  -- Store 3-word descriptor `[hLen, 0, pHEnc]` at `hp[0..2]`
  sep_step
  sep_step
  sep_step
  dsimp only [lhRunHostDoEmitSpec, LhRunHostDoEmitIn.roTabs]
  sep_run

end MinorDecomp
