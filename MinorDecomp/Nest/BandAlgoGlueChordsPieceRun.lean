/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsRingEdges
public import MinorDecomp.Nest.BandAlgoGlueChordsPaths
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Glue Procedures for Chord Pieces: Piece Descriptor & Runner

1. Table-function bridge lemmas (`lcIsNodeTabEq`, `lcEdgeCellTabEq`) connecting `lcNodeMaskDet`
   and `lcEdgeCellTabDet` to `lcIsNodeFn` and `lcEdgeCellFn`.
2. `PieceBufPtrs`, `lcPieceBufValid`, `lcPieceBufOwnPre`, `lcPieceBufRestPost`, and
   `lcPieceBufOwnPost`: compact descriptor predicates for one chord piece's 14 buffers.
3. `lcRunOnePiece` / `lcRunOnePiece_meets`: unpacks an 8-word map descriptor `pMap` and 14-word
   piece descriptor `pPiece` and invokes `lcTraceAndPeelChord`, returning the glue flag `g`.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std Nest

/-! ## 1. Table-Function Bridge Lemmas & Piece Buffer Descriptor -/

public section

/-- `lcNodeMaskDet M n` has entries in `{0, 1}`, so `decide (· ≠ 0)` equals `lcIsNodeFn M n`. -/
theorem lcIsNodeTabEq (M : NodeMap) (n v : ℕ) :
    decide ((lcNodeMaskDet M n).getD v 0 ≠ 0) = lcIsNodeFn M n v := by
  rw [lcIsNodeFn_eq_maskDet, lcNodeMaskDet_eq_markListMask]
  dsimp only
  by_cases hv : v < n
  · rw [List.getD_eq_getElem _ _ (by simp [markListMask, hv])]
    simp only [markListMask, List.getElem_map, List.getElem_range]
    split_ifs <;> rfl
  · rw [List.getD_eq_default _ _ (by simp [markListMask]; wr_omega)]
    rfl

/-- Reading `lcEdgeCellTabDet cs m` via `getD` is definitionally `lcEdgeCellFn cs m`. -/
theorem lcEdgeCellTabEq (cs : List Cell) (m e : ℕ) :
    (lcEdgeCellTabDet cs m).getD e 0 = lcEdgeCellFn cs m e := rfl

end

@[expose] public section

/-- The 7 table pointers stored inside an 8-word map descriptor `pMap`. -/
structure MapDescPtrs where
  pIN : ℕ
  pEC : ℕ
  pCh : ℕ
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLb : ℕ

/-- The 14 buffer pointers stored in a chord-piece descriptor array `pPiece`. -/
structure PieceBufPtrs where
  pPhi : ℕ
  pNds : ℕ
  pRing : ℕ
  pCyc : ℕ
  pOnC : ℕ
  pTank : ℕ
  pCycA : ℕ
  pKept : ℕ
  pOTN : ℕ
  pNT0 : ℕ
  pNT1 : ℕ
  pNT2 : ℕ
  pNLab : ℕ
  pMeta : ℕ

/-- Pure validity and word-size bounds for one chord piece `x` with descriptor `pPiece` and
buffer pointers `b`. -/
def lcPieceBufValid (w : ℕ) (x : TracePeelChordInput) (pPiece : ℕ) (b : PieceBufPtrs) : Prop :=
  let F := x.M.F
  let tr := tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
    (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)
  let Φ := tr.1
  let nds := tr.2
  let i1 := x.Ω.idxOf (nds.getD 0 0)
  let i2 := x.Ω.idxOf (nds.getLastD 0)
  let cyc := lcChordCycleDet x.M ⟨x.f, x.hf⟩ x.Ω.length i1 i2 Φ
  let cycLen := Φ.length + (i1 + x.Ω.length - i2) % x.Ω.length
  let ch := lcBuildChordPiece x.M x.f x.Ω Φ nds
  (∀ v ∈ x.P.verts, v < x.isNodeTab.length) ∧
  (∀ e ∈ x.P.edges, e < x.edgeCellTab.length ∧
    10 * x.edgeCellTab.getD e 0 + 10 ≤ x.chordTab.length) ∧
  x.M.IsValid ∧ x.M.eulerChar = 2 ∧ x.M.toMap.IsCycle cyc.1 ∧
  0 < x.Ω.length ∧ 0 < nds.length ∧ i1 < x.Ω.length ∧ i2 < x.Ω.length ∧
  (∀ z ∈ Φ, z < F) ∧ ch.bdry < ch.piece.F ∧ ch.piece.F ≤ F ∧
  i1 + x.Ω.length < 2 ^ w ∧ i2 + x.Ω.length < 2 ^ w ∧
  pPiece + 14 < 2 ^ w ∧
  b.pPhi + x.P.verts.length < 2 ^ w ∧ b.pNds + x.P.verts.length < 2 ^ w ∧
  b.pRing + x.Ω.length < 2 ^ w ∧ b.pCyc + cycLen < 2 ^ w ∧
  b.pOnC + F < 2 ^ w ∧ b.pTank + F + F < 2 ^ w ∧ b.pCycA + cycLen < 2 ^ w ∧
  b.pKept + F < 2 ^ w ∧ b.pOTN + F < 2 ^ w ∧
  b.pNT0 + F < 2 ^ w ∧ b.pNT1 + F < 2 ^ w ∧ b.pNT2 + F < 2 ^ w ∧ b.pNLab + F < 2 ^ w ∧
  b.pMeta + 6 < 2 ^ w ∧ x.target + 1 < 2 ^ w ∧ x.useT1 < 2 ^ w

/-- Pre-owned buffers of one chord piece descriptor `pPiece`. -/
def lcPieceBufOwnPre (x : TracePeelChordInput) (pPiece : ℕ) (b : PieceBufPtrs) : Assn :=
  let F := x.M.F
  let tr := tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
    (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)
  let i1 := x.Ω.idxOf (tr.2.getD 0 0)
  let i2 := x.Ω.idxOf (tr.2.getLastD 0)
  let cycLen := tr.1.length + (i1 + x.Ω.length - i2) % x.Ω.length
  Assn.list pPiece [b.pPhi, b.pNds, b.pRing, b.pCyc, b.pOnC, b.pTank, b.pCycA, b.pKept, b.pOTN,
    b.pNT0, b.pNT1, b.pNT2, b.pNLab, b.pMeta] *
  Assn.free b.pPhi x.P.verts.length * Assn.free b.pNds x.P.verts.length *
  Assn.free b.pRing x.Ω.length * Assn.free b.pCyc cycLen * Assn.free b.pOnC F *
  Assn.tank b.pTank (F + F + x.rTank) * Assn.free b.pCycA cycLen * Assn.free b.pKept F *
  Assn.free b.pOTN F * Assn.free b.pNT0 F * Assn.free b.pNT1 F * Assn.free b.pNT2 F *
  Assn.free b.pNLab F * Assn.free b.pMeta 6

/-- Post-owned piece tables, `Φ`, `side`, `otn`, and `pNds` tail (everything except `pPiece`,
`b.pNds`, and `b.pMeta`, which `lcBuildChordPieces` reads afterwards). -/
def lcPieceBufRestPost (x : TracePeelChordInput) (b : PieceBufPtrs) : Assn :=
  let F := x.M.F
  let tr := tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
    (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)
  let ch := lcBuildChordPiece x.M x.f x.Ω tr.1 tr.2
  Assn.list b.pPhi tr.1 * Assn.free (b.pPhi + tr.1.length) (x.P.verts.length - tr.1.length) *
  Assn.free (b.pNds + tr.2.length) (x.P.verts.length - tr.2.length) *
  Assn.list b.pTank ch.side * Assn.block (b.pTank + F) F * Assn.tank (b.pTank + (F + F)) x.rTank *
  Assn.list b.pOTN ch.otn *
  Assn.list b.pNT0 (mapT0Table ch.piece.toMap) * Assn.free (b.pNT0 + ch.piece.F) (F - ch.piece.F) *
  Assn.list b.pNT1 (mapT1Table ch.piece.toMap) * Assn.free (b.pNT1 + ch.piece.F) (F - ch.piece.F) *
  Assn.list b.pNT2 (mapT2Table ch.piece.toMap) * Assn.free (b.pNT2 + ch.piece.F) (F - ch.piece.F) *
  Assn.list b.pNLab (nodeMapLabEnc ch.piece) * Assn.free (b.pNLab + ch.piece.F) (F - ch.piece.F)

/-- Full post-owned buffers of one chord piece descriptor `pPiece`. -/
def lcPieceBufOwnPost (x : TracePeelChordInput) (pPiece : ℕ) (b : PieceBufPtrs) : Assn :=
  let tr := tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
    (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)
  let ch := lcBuildChordPiece x.M x.f x.Ω tr.1 tr.2
  let g := if h : ch.bdry < ch.piece.F then
    lcGlueFlagVal ch.piece ⟨ch.bdry, h⟩ ch.piece.F x.target x.useT1 else 0
  Assn.list pPiece [b.pPhi, b.pNds, b.pRing, b.pCyc, b.pOnC, b.pTank, b.pCycA, b.pKept, b.pOTN,
    b.pNT0, b.pNT1, b.pNT2, b.pNLab, b.pMeta] *
  Assn.list b.pNds tr.2 *
  Assn.list b.pMeta [ch.i1, ch.i2, ch.piece.F, ch.bdry, g, tr.2.length] *
  lcPieceBufRestPost x b

/-! ## 2. `lcRunOnePiece`: descriptor-unpacked wrapper around `lcTraceAndPeelChord` -/

/-- Read the 8-word map descriptor `pMap` and 14-word piece output descriptor `pPiece`, and invoke
`lcTraceAndPeelChord`, returning the glue flag `g`. -/
wram_def lcRunOnePiece (tracePeel : ℕ)
    (pPV, lenPV, pPE, pMap, f, pOm, lenOm, target, useT1, pPiece) {
  pIN := mem[pMap + 0]
  pEC := mem[pMap + 1]
  pCh := mem[pMap + 2]
  pT0 := mem[pMap + 3]
  pT1 := mem[pMap + 4]
  pT2 := mem[pMap + 5]
  pLb := mem[pMap + 6]
  F := mem[pMap + 7]
  pPhi := mem[pPiece + 0]
  pNds := mem[pPiece + 1]
  pRing := mem[pPiece + 2]
  pCyc := mem[pPiece + 3]
  pOnC := mem[pPiece + 4]
  pTank := mem[pPiece + 5]
  pCycA := mem[pPiece + 6]
  pKept := mem[pPiece + 7]
  pOTN := mem[pPiece + 8]
  pNT0 := mem[pPiece + 9]
  pNT1 := mem[pPiece + 10]
  pNT2 := mem[pPiece + 11]
  pNLab := mem[pPiece + 12]
  pMeta := mem[pPiece + 13]
  g := tracePeel(pPV, lenPV, pPE, pIN, pEC, pCh, pT0, pT1, pT2, pLb, F, f, pOm, lenOm,
    target, useT1, pPhi, pNds, pRing, pCyc, pOnC, pTank, pCycA, pKept, pOTN,
    pNT0, pNT1, pNT2, pNLab, pMeta)
  return g
}

/-- Specification of `lcRunOnePiece`: `m` and `b` live in the spec index so `pre` and `post`
pin the exact map-table and piece-buffer pointers across calls. -/
def lcRunOnePieceSpec (w : ℕ) : Spec (TracePeelChordInput × MapDescPtrs × PieceBufPtrs) where
  pre := fun ⟨x, m, b⟩ args =>
    ⨆ (pPV : ℕ) (pPE : ℕ) (pMap : ℕ) (pOm : ℕ) (pPiece : ℕ),
      let F := x.M.F
      ⌜args = [pPV, x.P.verts.length, pPE, pMap, x.f, pOm, x.Ω.length, x.target, x.useT1, pPiece] ∧
        x.P.edges.length + 1 = x.P.verts.length ∧
        lcPieceBufValid w x pPiece b ∧
        pMap + 8 < 2 ^ w ∧
        pPV + x.P.verts.length < 2 ^ w ∧ pPE + x.P.edges.length < 2 ^ w ∧
        m.pIN + x.isNodeTab.length < 2 ^ w ∧ m.pEC + x.edgeCellTab.length < 2 ^ w ∧
        m.pCh + x.chordTab.length < 2 ^ w ∧
        m.pT0 + F < 2 ^ w ∧ m.pT1 + F < 2 ^ w ∧ m.pT2 + F < 2 ^ w ∧ m.pLb + F < 2 ^ w ∧
        pOm + x.Ω.length < 2 ^ w ∧ 14 < 2 ^ w⌝ *
      Assn.list pMap [m.pIN, m.pEC, m.pCh, m.pT0, m.pT1, m.pT2, m.pLb, F] *
      Assn.list pPV x.P.verts * Assn.list pPE x.P.edges *
      Assn.list m.pIN x.isNodeTab * Assn.list m.pEC x.edgeCellTab * Assn.list m.pCh x.chordTab *
      Assn.list m.pT0 (mapT0Table x.M.toMap) * Assn.list m.pT1 (mapT1Table x.M.toMap) *
      Assn.list m.pT2 (mapT2Table x.M.toMap) * Assn.list m.pLb (nodeMapLabEnc x.M) *
      Assn.list pOm x.Ω *
      lcPieceBufOwnPre x pPiece b
  post := fun ⟨x, m, b⟩ args ret =>
    ⨆ (pPV : ℕ) (pPE : ℕ) (pMap : ℕ) (pOm : ℕ) (pPiece : ℕ),
      let F := x.M.F
      let tr := tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)
      let ch := lcBuildChordPiece x.M x.f x.Ω tr.1 tr.2
      let g := if h : ch.bdry < ch.piece.F then
        lcGlueFlagVal ch.piece ⟨ch.bdry, h⟩ ch.piece.F x.target x.useT1 else 0
      ⌜args = [pPV, x.P.verts.length, pPE, pMap, x.f, pOm, x.Ω.length, x.target, x.useT1, pPiece] ∧
        ret = g⌝ *
      Assn.list pMap [m.pIN, m.pEC, m.pCh, m.pT0, m.pT1, m.pT2, m.pLb, F] *
      Assn.list pPV x.P.verts * Assn.list pPE x.P.edges *
      Assn.list m.pIN x.isNodeTab * Assn.list m.pEC x.edgeCellTab * Assn.list m.pCh x.chordTab *
      Assn.list m.pT0 (mapT0Table x.M.toMap) * Assn.list m.pT1 (mapT1Table x.M.toMap) *
      Assn.list m.pT2 (mapT2Table x.M.toMap) * Assn.list m.pLb (nodeMapLabEnc x.M) *
      Assn.list pOm x.Ω *
      lcPieceBufOwnPost x pPiece b

/-- Cost of `lcRunOnePiece`. -/
def lcRunOnePieceCost (x : TracePeelChordInput) : ℕ :=
  lcTraceAndPeelChordCost x + 220

end

set_option maxHeartbeats 2500000 in
public theorem lcRunOnePiece_meets {w : ℕ} {p : Program} {fn tracePeel : ℕ}
    (hp : p.procs[fn]? = some (lcRunOnePiece tracePeel))
    (htp : Meets w p tracePeel ((lcTraceAndPeelChordSpec w).withCost fun x _ =>
      lcTraceAndPeelChordCost x)) :
    Meets w p fn ((lcRunOnePieceSpec w).withCost fun x _ => lcRunOnePieceCost x.1) := by
  sep_enter ⟨x, m, b⟩ with hPE hVal hpMap hpPV hpPE hpIN hpEC hpCh hpT0 hpT1 hpT2 hpLb hpOm hw14
  dsimp only [lcRunOnePieceCost] at *
  rcases hVal with ⟨hVlt, hElt, hMval, hMchi, hCyc, hOmPos, hNdsPos, hi1, hi2, hPhiF, hbdry,
    hF'le, hi1w, hi2w, hpPce, hpPhi, hpNds, hpRg, hpCy, hpOnC, hpTk, hpCA, hpKp, hpOT,
    hpNT0, hpNT1, hpNT2, hpNLb, hpMt, htgt, huse⟩
  sep_apply (show lcPieceBufOwnPre x pPiece b =
    Assn.list pPiece [b.pPhi, b.pNds, b.pRing, b.pCyc, b.pOnC, b.pTank, b.pCycA, b.pKept, b.pOTN,
      b.pNT0, b.pNT1, b.pNT2, b.pNLab, b.pMeta] *
    Assn.free b.pPhi x.P.verts.length * Assn.free b.pNds x.P.verts.length *
    Assn.free b.pRing x.Ω.length * Assn.free b.pCyc ((tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).1.length +
      (x.Ω.idxOf ((tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2.getD 0 0) + x.Ω.length -
      x.Ω.idxOf ((tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2.getLastD 0)) % x.Ω.length) *
    Assn.free b.pOnC x.M.F * Assn.tank b.pTank (x.M.F + x.M.F + x.rTank) *
    Assn.free b.pCycA ((tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).1.length +
      (x.Ω.idxOf ((tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2.getD 0 0) + x.Ω.length -
      x.Ω.idxOf ((tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2.getLastD 0)) % x.Ω.length) *
    Assn.free b.pKept x.M.F * Assn.free b.pOTN x.M.F *
    Assn.free b.pNT0 x.M.F * Assn.free b.pNT1 x.M.F * Assn.free b.pNT2 x.M.F *
    Assn.free b.pNLab x.M.F * Assn.free b.pMeta 6 by rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have h01 : pIN = m.pIN := hpIN_1; subst h01
  have h02 : pEC = m.pEC := hpEC_1; subst h02
  have h03 : pCh = m.pCh := hpCh_1; subst h03
  have h04 : pT0 = m.pT0 := hpT0_1; subst h04
  have h05 : pT1 = m.pT1 := hpT1_1; subst h05
  have h06 : pT2 = m.pT2 := hpT2_1; subst h06
  have h07 : pLb = m.pLb := hpLb_1; subst h07
  have h08 : F = x.M.F := hF; subst h08
  have h09 : pPhi = b.pPhi := hpPhi_1; subst h09
  have h10 : pNds = b.pNds := hpNds_1; subst h10
  have h11 : pRing = b.pRing := hpRing; subst h11
  have h12 : pCyc = b.pCyc := hpCyc; subst h12
  have h13 : pOnC = b.pOnC := hpOnC_1; subst h13
  have h14 : pTank = b.pTank := hpTank; subst h14
  have h15 : pCycA = b.pCycA := hpCycA; subst h15
  have h16 : pKept = b.pKept := hpKept; subst h16
  have h17 : pOTN = b.pOTN := hpOTN; subst h17
  have h18 : pNT0 = b.pNT0 := hpNT0_1; subst h18
  have h19 : pNT1 = b.pNT1 := hpNT1_1; subst h19
  have h20 : pNT2 = b.pNT2 := hpNT2_1; subst h20
  have h21 : pNLab = b.pNLab := hpNLab; subst h21
  have h22 : pMeta = b.pMeta := hpMeta; subst h22
  sep_step from x
  sep_step
  dsimp only [lcPieceBufOwnPost, lcPieceBufRestPost]
  sep_entail

end MinorDecomp
