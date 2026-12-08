/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSpherePaste
public import MinorDecomp.Nest.BandAlgoGluePiece2
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Single-Piece Cell Collector Steps (`BandAlgoLetterCrossRunSphereCellsStep`)

Provides the two single-call cell-collection wrappers used by `lcRunSphereCells`:
- `lcRunSphereCellsStepA`: reads the outer-annulus cell pointers from `(pCropDesc, pRefDesc)` and
  invokes `lcPieceCells` once to append kept cells from `outerCells` into the shared accumulator
  buffers `lcRunCellsAccOwn O S pCellsBuf`;
- `lcRunSphereCellsStepR`: reads the rectangle cell pointers from `(pRectDesc, pRefDesc)` and
  invokes `lcPieceCells` once to append kept cells from `rectCells` into `lcRunCellsAccOwn`.

Each procedure makes one call to `lcPieceCells` in `O(S + 1)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Shared Accumulator Assertion, Programs, and Specifications -/

@[expose] public section

/-- Accumulator ownership inside `pCellsBuf` holding the current prefix `O` of kept cell records
(4-word counter `[kc, tp, tv, te]` plus the 11 padded output arrays of capacity `4 * S`,
`4 * S + 1`, and `40 * S`). -/
def lcRunCellsAccOwn (O : List (Cell × ℕ × ℕ × List ℕ)) (S pCellsBuf : ℕ) : Assn :=
  let ops := O.map (fun r => r.1.ports)
  let ovs := O.map (fun r => r.1.verts)
  let oes := O.map (fun r => r.1.edges)
  let och := (O.map (·.2.2.2)).flatten
  Assn.list pCellsBuf [O.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length] *
  Assn.list (pCellsBuf + 2 * S + 4) ((O.map fun r => r.1.face) ++ List.replicate (4 * S - O.length) 0) *
  Assn.list (pCellsBuf + 6 * S + 4) ((O.map fun r => r.1.ports.length) ++ List.replicate (4 * S - O.length) 0) *
  Assn.list (pCellsBuf + 10 * S + 4) (ops.flatten ++ List.replicate (4 * S - ops.flatten.length) 0) *
  Assn.list (pCellsBuf + 14 * S + 4) (lcOffsPref ops ++ List.replicate (4 * S + 1 - O.length) 0) *
  Assn.list (pCellsBuf + 18 * S + 5) (ovs.flatten ++ List.replicate (4 * S - ovs.flatten.length) 0) *
  Assn.list (pCellsBuf + 22 * S + 5) (lcOffsPref ovs ++ List.replicate (4 * S + 1 - O.length) 0) *
  Assn.list (pCellsBuf + 26 * S + 6) (oes.flatten ++ List.replicate (4 * S - oes.flatten.length) 0) *
  Assn.list (pCellsBuf + 30 * S + 6) (lcOffsPref oes ++ List.replicate (4 * S + 1 - O.length) 0) *
  Assn.list (pCellsBuf + 34 * S + 7) ((O.map (·.2.1)) ++ List.replicate (4 * S - O.length) 0) *
  Assn.list (pCellsBuf + 38 * S + 7) ((O.map (·.2.2.1)) ++ List.replicate (4 * S - O.length) 0) *
  Assn.list (pCellsBuf + 42 * S + 7) (och ++ List.replicate (40 * S - och.length) 0)

/-- Append kept cells from `outerCells` (whose pointers live in `pCropDesc` and `pRefDesc`)
into the accumulator buffers inside `pCellsBuf` (1 call to `pieceCellsP`). -/
wram_def lcRunSphereCellsStepA (pieceCellsP : ℕ)
    (pCropDesc, pRefDesc, pSide, pMp, S, pCellsBuf) {
  nc := mem[pCropDesc + 35]
  pFace := mem[pCropDesc + 7]
  pPF := mem[pCropDesc + 9]
  pPO := mem[pCropDesc + 10]
  pVF := mem[pCropDesc + 11]
  pVO := mem[pCropDesc + 12]
  pEF := mem[pCropDesc + 13]
  pEO := mem[pCropDesc + 14]
  pFA := mem[pRefDesc + 4]
  pFB := mem[pRefDesc + 5]
  pCh := mem[pRefDesc + 6]
  r := pieceCellsP(nc, pFace, pFA, pFB, pSide, pMp, pCh,
    pPF, pPO, pVF, pVO, pEF, pEO, pCellsBuf,
    pCellsBuf + 2 * S + 4, pCellsBuf + 6 * S + 4,
    pCellsBuf + 34 * S + 7, pCellsBuf + 38 * S + 7, pCellsBuf + 42 * S + 7,
    pCellsBuf + 10 * S + 4, pCellsBuf + 14 * S + 4,
    pCellsBuf + 18 * S + 5, pCellsBuf + 22 * S + 5,
    pCellsBuf + 26 * S + 6, pCellsBuf + 30 * S + 6)
  return 0
}

/-- Append kept cells from `rectCells` (whose pointers live in `pRectDesc` and `pRefDesc`)
into the accumulator buffers inside `pCellsBuf` (1 call to `pieceCellsP`). -/
wram_def lcRunSphereCellsStepR (pieceCellsP : ℕ)
    (pRectDesc, pRefDesc, pSide, pMp, S, pCellsBuf) {
  nc := mem[pRectDesc + 26]
  pFace := mem[pRectDesc + 8]
  pPF := mem[pRectDesc + 10]
  pPO := mem[pRectDesc + 11]
  pVF := mem[pRectDesc + 12]
  pVO := mem[pRectDesc + 13]
  pEF := mem[pRectDesc + 14]
  pEO := mem[pRectDesc + 15]
  pFA := mem[pRefDesc + 11]
  pFB := mem[pRefDesc + 12]
  pCh := mem[pRefDesc + 13]
  r := pieceCellsP(nc, pFace, pFA, pFB, pSide, pMp, pCh,
    pPF, pPO, pVF, pVO, pEF, pEO, pCellsBuf,
    pCellsBuf + 2 * S + 4, pCellsBuf + 6 * S + 4,
    pCellsBuf + 34 * S + 7, pCellsBuf + 38 * S + 7, pCellsBuf + 42 * S + 7,
    pCellsBuf + 10 * S + 4, pCellsBuf + 14 * S + 4,
    pCellsBuf + 18 * S + 5, pCellsBuf + 22 * S + 5,
    pCellsBuf + 26 * S + 6, pCellsBuf + 30 * S + 6)
  return 0
}

/-- Input of `lcRunSphereCellsStepA` and `lcRunSphereCellsStepR`. -/
structure LcRunCellsStepInput where
  O0 : List (Cell × ℕ × ℕ × List ℕ)
  cells : List Cell
  fAs : List ℕ
  fBs : List ℕ
  side : List ℕ
  mp : List ℕ
  ch : List ℕ
  dSrc : List ℕ
  dRef : List ℕ
  Fsrc : ℕ
  S : ℕ
  pFace : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pFA : ℕ
  pFB : ℕ
  pCh : ℕ

/-- Explicit linear cost of one cell-collection step: `O(S + 1)`. -/
def lcRunCellsStepCost (S : ℕ) : ℕ := 2300 * S + 900

/-- Read-only tables read by one cell-collection step. -/
def lcRunCellsStepRO (u : LcRunCellsStepInput)
    (pSrcDesc pRefDesc pSide pMp : ℕ) : Assn :=
  let ps := u.cells.map Cell.ports
  let vs := u.cells.map Cell.verts
  let es := u.cells.map Cell.edges
  Assn.list pSrcDesc u.dSrc * Assn.list pRefDesc u.dRef *
  Assn.list u.pFace (u.cells.map Cell.face) * Assn.list u.pFA u.fAs * Assn.list u.pFB u.fBs *
  Assn.list pSide u.side * Assn.list pMp u.mp * Assn.list u.pCh u.ch *
  Assn.list u.pPF ps.flatten * Assn.list u.pPO (csrListOffs ps) *
  Assn.list u.pVF vs.flatten * Assn.list u.pVO (csrListOffs vs) *
  Assn.list u.pEF es.flatten * Assn.list u.pEO (csrListOffs es)

/-- Shared pure precondition of `lcRunSphereCellsStepA` and `lcRunSphereCellsStepR`. -/
def LcRunCellsStepPreCore (w : ℕ) (u : LcRunCellsStepInput)
    (pRefDesc pSide pMp pCellsBuf : ℕ) : Prop :=
  let ps := u.cells.map Cell.ports
  let vs := u.cells.map Cell.verts
  let es := u.cells.map Cell.edges
  let ops0 := u.O0.map (fun r => r.1.ports)
  let ovs0 := u.O0.map (fun r => r.1.verts)
  let oes0 := u.O0.map (fun r => r.1.edges)
  (∀ r ∈ u.O0, r.2.2.2.length = 10) ∧
  u.O0.length + u.cells.length ≤ 4 * u.S ∧
  ops0.flatten.length + ps.flatten.length ≤ 4 * u.S ∧
  ovs0.flatten.length + vs.flatten.length ≤ 4 * u.S ∧
  oes0.flatten.length + es.flatten.length ≤ 4 * u.S ∧
  u.cells.length ≤ u.S ∧ ps.flatten.length ≤ u.S ∧
  vs.flatten.length ≤ u.S ∧ es.flatten.length ≤ u.S ∧
  u.Fsrc ≤ u.S ∧
  u.fAs.length = u.cells.length ∧ u.fBs.length = u.cells.length ∧
  u.ch.length = 10 * u.cells.length ∧
  u.side.length = u.Fsrc ∧ u.mp.length = u.Fsrc ∧
  (∀ i < u.cells.length, u.fAs.getD i 0 < u.Fsrc ∧ u.fBs.getD i 0 < u.Fsrc) ∧
  (∀ i < u.cells.length, ∀ s, 4 ≤ s → s < 10 → u.ch.getD (10 * i + s) 0 < u.Fsrc) ∧
  u.dRef.length = 16 ∧ pRefDesc + 16 < 2 ^ w ∧
  pSide + u.Fsrc < 2 ^ w ∧ pMp + u.Fsrc < 2 ^ w ∧
  pCellsBuf + 82 * u.S + 7 < 2 ^ w ∧
  u.pFace + u.cells.length < 2 ^ w ∧ u.pFA + u.cells.length < 2 ^ w ∧
  u.pFB + u.cells.length < 2 ^ w ∧ u.pCh + 10 * u.cells.length < 2 ^ w ∧
  u.pPF + ps.flatten.length < 2 ^ w ∧ u.pPO + u.cells.length + 1 < 2 ^ w ∧
  u.pVF + vs.flatten.length < 2 ^ w ∧ u.pVO + u.cells.length + 1 < 2 ^ w ∧
  u.pEF + es.flatten.length < 2 ^ w ∧ u.pEO + u.cells.length + 1 < 2 ^ w ∧
  42 < 2 ^ w

/-- Specification of `lcRunSphereCellsStepA` (reads `pCropDesc`, `pRefDesc[4..6]`). -/
def lcRunSphereCellsStepASpec (w : ℕ) : Spec LcRunCellsStepInput where
  pre := fun u args =>
    ⨆ (pCropDesc : ℕ) (pRefDesc : ℕ) (pSide : ℕ) (pMp : ℕ) (pCellsBuf : ℕ),
      ⌜args = [pCropDesc, pRefDesc, pSide, pMp, u.S, pCellsBuf] ∧
        LcRunCellsStepPreCore w u pRefDesc pSide pMp pCellsBuf ∧
        u.dSrc.length = 46 ∧ pCropDesc + 46 < 2 ^ w ∧
        u.dSrc[7]! = u.pFace ∧ u.dSrc[9]! = u.pPF ∧ u.dSrc[10]! = u.pPO ∧
        u.dSrc[11]! = u.pVF ∧ u.dSrc[12]! = u.pVO ∧ u.dSrc[13]! = u.pEF ∧ u.dSrc[14]! = u.pEO ∧
        u.dSrc[35]! = u.cells.length ∧
        u.dRef[4]! = u.pFA ∧ u.dRef[5]! = u.pFB ∧ u.dRef[6]! = u.pCh⌝ *
      lcRunCellsStepRO u pCropDesc pRefDesc pSide pMp *
      lcRunCellsAccOwn u.O0 u.S pCellsBuf
  post := fun u args ret =>
    ⨆ (pCropDesc : ℕ) (pRefDesc : ℕ) (pSide : ℕ) (pMp : ℕ) (pCellsBuf : ℕ),
      ⌜args = [pCropDesc, pRefDesc, pSide, pMp, u.S, pCellsBuf] ∧ ret = 0⌝ *
      lcRunCellsStepRO u pCropDesc pRefDesc pSide pMp *
      lcRunCellsAccOwn
        (lcPieceRecPref u.O0 u.cells u.fAs u.fBs u.side u.mp u.ch u.cells.length) u.S pCellsBuf

/-- Specification of `lcRunSphereCellsStepR` (reads `pRectDesc`, `pRefDesc[11..13]`). -/
def lcRunSphereCellsStepRSpec (w : ℕ) : Spec LcRunCellsStepInput where
  pre := fun u args =>
    ⨆ (pRectDesc : ℕ) (pRefDesc : ℕ) (pSide : ℕ) (pMp : ℕ) (pCellsBuf : ℕ),
      ⌜args = [pRectDesc, pRefDesc, pSide, pMp, u.S, pCellsBuf] ∧
        LcRunCellsStepPreCore w u pRefDesc pSide pMp pCellsBuf ∧
        u.dSrc.length = 38 ∧ pRectDesc + 38 < 2 ^ w ∧
        u.dSrc[8]! = u.pFace ∧ u.dSrc[10]! = u.pPF ∧ u.dSrc[11]! = u.pPO ∧
        u.dSrc[12]! = u.pVF ∧ u.dSrc[13]! = u.pVO ∧ u.dSrc[14]! = u.pEF ∧ u.dSrc[15]! = u.pEO ∧
        u.dSrc[26]! = u.cells.length ∧
        u.dRef[11]! = u.pFA ∧ u.dRef[12]! = u.pFB ∧ u.dRef[13]! = u.pCh⌝ *
      lcRunCellsStepRO u pRectDesc pRefDesc pSide pMp *
      lcRunCellsAccOwn u.O0 u.S pCellsBuf
  post := fun u args ret =>
    ⨆ (pRectDesc : ℕ) (pRefDesc : ℕ) (pSide : ℕ) (pMp : ℕ) (pCellsBuf : ℕ),
      ⌜args = [pRectDesc, pRefDesc, pSide, pMp, u.S, pCellsBuf] ∧ ret = 0⌝ *
      lcRunCellsStepRO u pRectDesc pRefDesc pSide pMp *
      lcRunCellsAccOwn
        (lcPieceRecPref u.O0 u.cells u.fAs u.fBs u.side u.mp u.ch u.cells.length) u.S pCellsBuf

end

/-! ## 2. Proofs of `lcRunSphereCellsStepA_meets` and `lcRunSphereCellsStepR_meets` -/

private lemma acc_unfold (O : List (Cell × ℕ × ℕ × List ℕ)) (S pCellsBuf : ℕ) :
    lcRunCellsAccOwn O S pCellsBuf =
      Assn.list pCellsBuf
        [O.length, (O.map fun r => r.1.ports).flatten.length,
         (O.map fun r => r.1.verts).flatten.length, (O.map fun r => r.1.edges).flatten.length] *
      Assn.list (pCellsBuf + 2 * S + 4) ((O.map fun r => r.1.face) ++ List.replicate (4 * S - O.length) 0) *
      Assn.list (pCellsBuf + 6 * S + 4) ((O.map fun r => r.1.ports.length) ++ List.replicate (4 * S - O.length) 0) *
      Assn.list (pCellsBuf + 10 * S + 4) ((O.map fun r => r.1.ports).flatten ++ List.replicate (4 * S - (O.map fun r => r.1.ports).flatten.length) 0) *
      Assn.list (pCellsBuf + 14 * S + 4) (lcOffsPref (O.map fun r => r.1.ports) ++ List.replicate (4 * S + 1 - O.length) 0) *
      Assn.list (pCellsBuf + 18 * S + 5) ((O.map fun r => r.1.verts).flatten ++ List.replicate (4 * S - (O.map fun r => r.1.verts).flatten.length) 0) *
      Assn.list (pCellsBuf + 22 * S + 5) (lcOffsPref (O.map fun r => r.1.verts) ++ List.replicate (4 * S + 1 - O.length) 0) *
      Assn.list (pCellsBuf + 26 * S + 6) ((O.map fun r => r.1.edges).flatten ++ List.replicate (4 * S - (O.map fun r => r.1.edges).flatten.length) 0) *
      Assn.list (pCellsBuf + 30 * S + 6) (lcOffsPref (O.map fun r => r.1.edges) ++ List.replicate (4 * S + 1 - O.length) 0) *
      Assn.list (pCellsBuf + 34 * S + 7) ((O.map (·.2.1)) ++ List.replicate (4 * S - O.length) 0) *
      Assn.list (pCellsBuf + 38 * S + 7) ((O.map (·.2.2.1)) ++ List.replicate (4 * S - O.length) 0) *
      Assn.list (pCellsBuf + 42 * S + 7) ((O.map (·.2.2.2)).flatten ++ List.replicate (10 * (4 * S) - (O.map (·.2.2.2)).flatten.length) 0) := by
  unfold lcRunCellsAccOwn
  rw [show 10 * (4 * S) = 40 * S by wr_omega]

attribute [local irreducible] lcRunCellsAccOwn lcRunCellsStepRO lcPieceRecPref

set_option maxHeartbeats 800000 in
public theorem lcRunSphereCellsStepA_meets {w : ℕ} {p : Program} {fn pieceCellsP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereCellsStepA pieceCellsP))
    (hPC : Meets w p pieceCellsP ((lcPieceCellsSpec w).withCost fun x _ => lcPieceCellsCost x)) :
    Meets w p fn ((lcRunSphereCellsStepASpec w).withCost fun u _ => lcRunCellsStepCost u.S) := by
  sep_enter u with hCore hSrcL hpSrc hS7 hS9 hS10 hS11 hS12 hS13 hS14 hS35 hR4 hR5 hR6
  dsimp only [lcRunCellsStepCost]
  rcases hCore with ⟨hO10, hOL, hOP, hOV, hOE, hcL, hpL, hvL, heL, hFS,
    hfAL, hfBL, hchL, hsL, hmL, hfBd, hchBd, hRfL, hpRf, hpSi, hpMp, hpCe,
    hbFc, hbFA, hbFB, hbCh, hbPF, hbPO, hbVF, hbVO, hbEF, hbEO, hw10⟩
  have gS : ∀ i (hi : i < u.dSrc.length), u.dSrc[i]! = u.dSrc[i] := fun i hi => getElem!_pos _ i hi
  have gR : ∀ i (hi : i < u.dRef.length), u.dRef[i]! = u.dRef[i] := fun i hi => getElem!_pos _ i hi
  unfold lcRunCellsStepRO
  sep_step; rw [← gS 35 (by wr_omega), hS35] at hnc; subst nc
  sep_step; rw [← gS 7 (by wr_omega), hS7] at hpFace; subst pFace
  sep_step; rw [← gS 9 (by wr_omega), hS9] at hpPF; subst pPF
  sep_step; rw [← gS 10 (by wr_omega), hS10] at hpPO; subst pPO
  sep_step; rw [← gS 11 (by wr_omega), hS11] at hpVF; subst pVF
  sep_step; rw [← gS 12 (by wr_omega), hS12] at hpVO; subst pVO
  sep_step; rw [← gS 13 (by wr_omega), hS13] at hpEF; subst pEF
  sep_step; rw [← gS 14 (by wr_omega), hS14] at hpEO; subst pEO
  sep_step; rw [← gR 4 (by wr_omega), hR4] at hpFA; subst pFA
  sep_step; rw [← gR 5 (by wr_omega), hR5] at hpFB; subst pFB
  sep_step; rw [← gR 6 (by wr_omega), hR6] at hpCh; subst pCh
  clear hSrcL hS7 hS9 hS10 hS11 hS12 hS13 hS14 hS35 hR4 hR5 hR6 gS gR
  have hfBdAll : ∀ i < u.cells.length, u.fAs.getD i 0 < u.side.length ∧ u.fBs.getD i 0 < u.side.length ∧
      u.fAs.getD i 0 < u.mp.length ∧ u.fBs.getD i 0 < u.mp.length := by
    intro i hi; obtain ⟨h1, h2⟩ := hfBd i hi; rw [hsL, hmL]; exact ⟨h1, h2, h1, h2⟩
  have hchBdM : ∀ i < u.cells.length, ∀ s, 4 ≤ s → s < 10 → u.ch.getD (10 * i + s) 0 < u.mp.length := by
    rw [hmL]; exact hchBd
  sep_apply (lcSepBox_eq (Assn.list pCropDesc u.dSrc * Assn.list pRefDesc u.dRef)).symm
  sep_apply acc_unfold u.O0 u.S pCellsBuf
  sep_step from (⟨u.O0, u.cells, u.fAs, u.fBs, u.side, u.mp, u.ch,
    4 * u.S, 4 * u.S, 4 * u.S, 4 * u.S⟩ : PieceCellsInput)
  sep_apply (acc_unfold (lcPieceRecPref u.O0 u.cells u.fAs u.fBs u.side u.mp u.ch u.cells.length)
    u.S pCellsBuf).symm
  sep_apply lcSepBox_eq (Assn.list pCropDesc u.dSrc * Assn.list pRefDesc u.dRef)
  sep_apply (show Assn.list pCropDesc u.dSrc * Assn.list pRefDesc u.dRef *
      Assn.list u.pFace (u.cells.map Cell.face) * Assn.list u.pFA u.fAs * Assn.list u.pFB u.fBs *
      Assn.list pSide u.side * Assn.list pMp u.mp * Assn.list u.pCh u.ch *
      Assn.list u.pPF (u.cells.map Cell.ports).flatten * Assn.list u.pPO (csrListOffs (u.cells.map Cell.ports)) *
      Assn.list u.pVF (u.cells.map Cell.verts).flatten * Assn.list u.pVO (csrListOffs (u.cells.map Cell.verts)) *
      Assn.list u.pEF (u.cells.map Cell.edges).flatten * Assn.list u.pEO (csrListOffs (u.cells.map Cell.edges)) =
      lcRunCellsStepRO u pCropDesc pRefDesc pSide pMp by
    unfold lcRunCellsStepRO; rfl)
  dsimp only [lcPieceCellsCost]
  sep_step

set_option maxHeartbeats 800000 in
public theorem lcRunSphereCellsStepR_meets {w : ℕ} {p : Program} {fn pieceCellsP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereCellsStepR pieceCellsP))
    (hPC : Meets w p pieceCellsP ((lcPieceCellsSpec w).withCost fun x _ => lcPieceCellsCost x)) :
    Meets w p fn ((lcRunSphereCellsStepRSpec w).withCost fun u _ => lcRunCellsStepCost u.S) := by
  sep_enter u with hCore hSrcL hpSrc hS8 hS10 hS11 hS12 hS13 hS14 hS15 hS26 hR11 hR12 hR13
  dsimp only [lcRunCellsStepCost]
  rcases hCore with ⟨hO10, hOL, hOP, hOV, hOE, hcL, hpL, hvL, heL, hFS,
    hfAL, hfBL, hchL, hsL, hmL, hfBd, hchBd, hRfL, hpRf, hpSi, hpMp, hpCe,
    hbFc, hbFA, hbFB, hbCh, hbPF, hbPO, hbVF, hbVO, hbEF, hbEO, hw10⟩
  have gS : ∀ i (hi : i < u.dSrc.length), u.dSrc[i]! = u.dSrc[i] := fun i hi => getElem!_pos _ i hi
  have gR : ∀ i (hi : i < u.dRef.length), u.dRef[i]! = u.dRef[i] := fun i hi => getElem!_pos _ i hi
  unfold lcRunCellsStepRO
  sep_step; rw [← gS 26 (by wr_omega), hS26] at hnc; subst nc
  sep_step; rw [← gS 8 (by wr_omega), hS8] at hpFace; subst pFace
  sep_step; rw [← gS 10 (by wr_omega), hS10] at hpPF; subst pPF
  sep_step; rw [← gS 11 (by wr_omega), hS11] at hpPO; subst pPO
  sep_step; rw [← gS 12 (by wr_omega), hS12] at hpVF; subst pVF
  sep_step; rw [← gS 13 (by wr_omega), hS13] at hpVO; subst pVO
  sep_step; rw [← gS 14 (by wr_omega), hS14] at hpEF; subst pEF
  sep_step; rw [← gS 15 (by wr_omega), hS15] at hpEO; subst pEO
  sep_step; rw [← gR 11 (by wr_omega), hR11] at hpFA; subst pFA
  sep_step; rw [← gR 12 (by wr_omega), hR12] at hpFB; subst pFB
  sep_step; rw [← gR 13 (by wr_omega), hR13] at hpCh; subst pCh
  clear hSrcL hS8 hS10 hS11 hS12 hS13 hS14 hS15 hS26 hR11 hR12 hR13 gS gR
  have hfBdAll : ∀ i < u.cells.length, u.fAs.getD i 0 < u.side.length ∧ u.fBs.getD i 0 < u.side.length ∧
      u.fAs.getD i 0 < u.mp.length ∧ u.fBs.getD i 0 < u.mp.length := by
    intro i hi; obtain ⟨h1, h2⟩ := hfBd i hi; rw [hsL, hmL]; exact ⟨h1, h2, h1, h2⟩
  have hchBdM : ∀ i < u.cells.length, ∀ s, 4 ≤ s → s < 10 → u.ch.getD (10 * i + s) 0 < u.mp.length := by
    rw [hmL]; exact hchBd
  sep_apply (lcSepBox_eq (Assn.list pRectDesc u.dSrc * Assn.list pRefDesc u.dRef)).symm
  sep_apply acc_unfold u.O0 u.S pCellsBuf
  sep_step from (⟨u.O0, u.cells, u.fAs, u.fBs, u.side, u.mp, u.ch,
    4 * u.S, 4 * u.S, 4 * u.S, 4 * u.S⟩ : PieceCellsInput)
  sep_apply (acc_unfold (lcPieceRecPref u.O0 u.cells u.fAs u.fBs u.side u.mp u.ch u.cells.length)
    u.S pCellsBuf).symm
  sep_apply lcSepBox_eq (Assn.list pRectDesc u.dSrc * Assn.list pRefDesc u.dRef)
  sep_apply (show Assn.list pRectDesc u.dSrc * Assn.list pRefDesc u.dRef *
      Assn.list u.pFace (u.cells.map Cell.face) * Assn.list u.pFA u.fAs * Assn.list u.pFB u.fBs *
      Assn.list pSide u.side * Assn.list pMp u.mp * Assn.list u.pCh u.ch *
      Assn.list u.pPF (u.cells.map Cell.ports).flatten * Assn.list u.pPO (csrListOffs (u.cells.map Cell.ports)) *
      Assn.list u.pVF (u.cells.map Cell.verts).flatten * Assn.list u.pVO (csrListOffs (u.cells.map Cell.verts)) *
      Assn.list u.pEF (u.cells.map Cell.edges).flatten * Assn.list u.pEO (csrListOffs (u.cells.map Cell.edges)) =
      lcRunCellsStepRO u pRectDesc pRefDesc pSide pMp by
    unfold lcRunCellsStepRO; rfl)
  dsimp only [lcPieceCellsCost]
  sep_step

end MinorDecomp
