/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePiece2
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Tactic

/-!
# Stage (d), Part 3a: Descriptor Wrapper for `lcPieceCells` (`lhRunSphereCellsOne`)

Unpacks a 11-word source cell-table descriptor `pSrc` and an 11-word output buffer pointer
descriptor `pQ`, then invokes `lcPieceCells` once to append kept cells from one piece onto the
accumulated CSR buffers.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Source cell-table data for one of the three refined sources (`A`, `R0`, `R1`). -/
structure LhRunSphSrcCells where
  cells : List Cell
  fAs : List ℕ
  fBs : List ℕ
  srcCh : List ℕ

/-- Pointer record for one source cell table (10 table pointers). -/
structure LhRunSphSrcPtrs where
  pFace : ℕ
  pFA : ℕ
  pFB : ℕ
  pCh : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ

/-- 11-word descriptor stored at `pSrc` for `lhRunSphereCellsOne`. -/
def LhRunSphSrcPtrs.words (pt : LhRunSphSrcPtrs) (nc : ℕ) : List ℕ :=
  [nc, pt.pFace, pt.pFA, pt.pFB, pt.pCh, pt.pPF, pt.pPO, pt.pVF, pt.pVO, pt.pEF, pt.pEO]

/-- Heap assertion for one source cell table. -/
def lhRunSphSrcAssn (s : LhRunSphSrcCells) (pt : LhRunSphSrcPtrs) : Assn :=
  let ps := s.cells.map Cell.ports
  let vs := s.cells.map Cell.verts
  let es := s.cells.map Cell.edges
  Assn.list pt.pFace (s.cells.map Cell.face) * Assn.list pt.pFA s.fAs * Assn.list pt.pFB s.fBs *
  Assn.list pt.pCh s.srcCh *
  Assn.list pt.pPF ps.flatten * Assn.list pt.pPO (csrListOffs ps) *
  Assn.list pt.pVF vs.flatten * Assn.list pt.pVO (csrListOffs vs) *
  Assn.list pt.pEF es.flatten * Assn.list pt.pEO (csrListOffs es)

/-- Pointer fit predicate for one source cell table. -/
def LhRunSphSrcPtrs.Fits (pt : LhRunSphSrcPtrs) (s : LhRunSphSrcCells) (w : ℕ) : Prop :=
  let nc := s.cells.length
  let ps := s.cells.map Cell.ports
  let vs := s.cells.map Cell.verts
  let es := s.cells.map Cell.edges
  pt.pFace + nc < 2 ^ w ∧ pt.pFA + nc < 2 ^ w ∧ pt.pFB + nc < 2 ^ w ∧
  pt.pCh + 10 * nc < 2 ^ w ∧
  pt.pPF + ps.flatten.length < 2 ^ w ∧ pt.pPO + nc + 1 < 2 ^ w ∧
  pt.pVF + vs.flatten.length < 2 ^ w ∧ pt.pVO + nc + 1 < 2 ^ w ∧
  pt.pEF + es.flatten.length < 2 ^ w ∧ pt.pEO + nc + 1 < 2 ^ w

/-- Pointer record for the 11 output CSR buffers of `lcPieceCells`. -/
structure LhRunSphQPtrs where
  qFace : ℕ
  qNp : ℕ
  qFA : ℕ
  qFB : ℕ
  qCh : ℕ
  qPF : ℕ
  qPO : ℕ
  qVF : ℕ
  qVO : ℕ
  qEF : ℕ
  qEO : ℕ

/-- 11-word descriptor stored at `pQ` for `lhRunSphereCellsOne`. -/
def LhRunSphQPtrs.words (q : LhRunSphQPtrs) : List ℕ :=
  [q.qFace, q.qNp, q.qFA, q.qFB, q.qCh, q.qPF, q.qPO, q.qVF, q.qVO, q.qEF, q.qEO]

/-- Heap assertion for the 11 padded output CSR buffers of `lcPieceCells`. -/
def lhRunSphOutAssn (O : List (Cell × ℕ × ℕ × List ℕ)) (capN capP capV capE : ℕ)
    (q : LhRunSphQPtrs) : Assn :=
  let ops := O.map (fun r => r.1.ports)
  let ovs := O.map (fun r => r.1.verts)
  let oes := O.map (fun r => r.1.edges)
  let och := (O.map (·.2.2.2)).flatten
  Assn.list q.qFace (O.map (fun r => r.1.face) ++ List.replicate (capN - O.length) 0) *
  Assn.list q.qNp (O.map (fun r => r.1.ports.length) ++ List.replicate (capN - O.length) 0) *
  Assn.list q.qFA (O.map (·.2.1) ++ List.replicate (capN - O.length) 0) *
  Assn.list q.qFB (O.map (·.2.2.1) ++ List.replicate (capN - O.length) 0) *
  Assn.list q.qCh (och ++ List.replicate (10 * capN - och.length) 0) *
  Assn.list q.qPF (ops.flatten ++ List.replicate (capP - ops.flatten.length) 0) *
  Assn.list q.qPO (lcOffsPref ops ++ List.replicate (capN + 1 - ops.length) 0) *
  Assn.list q.qVF (ovs.flatten ++ List.replicate (capV - ovs.flatten.length) 0) *
  Assn.list q.qVO (lcOffsPref ovs ++ List.replicate (capN + 1 - ovs.length) 0) *
  Assn.list q.qEF (oes.flatten ++ List.replicate (capE - oes.flatten.length) 0) *
  Assn.list q.qEO (lcOffsPref oes ++ List.replicate (capN + 1 - oes.length) 0)

/-- Pointer fit predicate for the 11 output CSR buffers. -/
def LhRunSphQPtrs.Fits (q : LhRunSphQPtrs) (capN capP capV capE w : ℕ) : Prop :=
  q.qFace + capN < 2 ^ w ∧ q.qNp + capN < 2 ^ w ∧ q.qFA + capN < 2 ^ w ∧
  q.qFB + capN < 2 ^ w ∧ q.qCh + 10 * capN < 2 ^ w ∧
  q.qPF + capP < 2 ^ w ∧ q.qPO + capN + 1 < 2 ^ w ∧
  q.qVF + capV < 2 ^ w ∧ q.qVO + capN + 1 < 2 ^ w ∧
  q.qEF + capE < 2 ^ w ∧ q.qEO + capN + 1 < 2 ^ w

/-- 4-word cursor list `[|O|, |ops.flatten|, |ovs.flatten|, |oes.flatten|]`. -/
def lhRunSphCurWords (O : List (Cell × ℕ × ℕ × List ℕ)) : List ℕ :=
  [O.length,
   (O.map fun r => r.1.ports).flatten.length,
   (O.map fun r => r.1.verts).flatten.length,
   (O.map fun r => r.1.edges).flatten.length]

/-- Input index for `lhRunSphereCellsOne`. -/
structure LhRunSphCellsOneInput where
  src : LhRunSphSrcCells
  ptS : LhRunSphSrcPtrs
  side : List ℕ
  mp : List ℕ
  O0 : List (Cell × ℕ × ℕ × List ℕ)
  capN : ℕ
  capP : ℕ
  capV : ℕ
  capE : ℕ
  q : LhRunSphQPtrs

/-- Cost of `lhRunSphereCellsOne`. -/
def lhRunSphCellsOneCost (s : LhRunSphSrcCells) : ℕ :=
  640 * s.cells.length + 50 * ((s.cells.map Cell.ports).flatten.length +
    (s.cells.map Cell.verts).flatten.length + (s.cells.map Cell.edges).flatten.length) + 900

/-- Precondition bundle for `lhRunSphereCellsOne`. -/
structure LhRunSphCellsOneValid (w : ℕ) (x : LhRunSphCellsOneInput)
    (pSrc pSide pMp pCur pQ : ℕ) : Prop where
  hO0ch : ∀ r ∈ x.O0, r.2.2.2.length = 10
  hfAL : x.src.fAs.length = x.src.cells.length
  hfBL : x.src.fBs.length = x.src.cells.length
  hchL : x.src.srcCh.length = 10 * x.src.cells.length
  hfB : ∀ i < x.src.cells.length,
    x.src.fAs.getD i 0 < x.side.length ∧ x.src.fBs.getD i 0 < x.side.length ∧
    x.src.fAs.getD i 0 < x.mp.length ∧ x.src.fBs.getD i 0 < x.mp.length
  hchB : ∀ i < x.src.cells.length, ∀ s, 4 ≤ s → s < 10 →
    x.src.srcCh.getD (10 * i + s) 0 < x.mp.length
  hcapN : x.O0.length + x.src.cells.length ≤ x.capN
  hcapP : (x.O0.map fun r => r.1.ports).flatten.length +
    (x.src.cells.map Cell.ports).flatten.length ≤ x.capP
  hcapV : (x.O0.map fun r => r.1.verts).flatten.length +
    (x.src.cells.map Cell.verts).flatten.length ≤ x.capV
  hcapE : (x.O0.map fun r => r.1.edges).flatten.length +
    (x.src.cells.map Cell.edges).flatten.length ≤ x.capE
  hSFits : x.ptS.Fits x.src w
  hQFits : x.q.Fits x.capN x.capP x.capV x.capE w
  hpSrc : pSrc + 11 < 2 ^ w
  hpSide : pSide + x.side.length < 2 ^ w
  hpMp : pMp + x.mp.length < 2 ^ w
  hpCur : pCur + 4 < 2 ^ w
  hpQ : pQ + 11 < 2 ^ w
  hw10 : 10 < 2 ^ w

/-- Unpack `pSrc[0..10]` and `pQ[0..10]` and invoke `lcPieceCells`. -/
wram_def lhRunSphereCellsOne (pieceCellsP : ℕ) (pSrc, pSide, pMp, pCur, pQ) {
  nc := mem[pSrc + 0]
  pFace := mem[pSrc + 1]
  pFA := mem[pSrc + 2]
  pFB := mem[pSrc + 3]
  pCh := mem[pSrc + 4]
  pPF := mem[pSrc + 5]
  pPO := mem[pSrc + 6]
  pVF := mem[pSrc + 7]
  pVO := mem[pSrc + 8]
  pEF := mem[pSrc + 9]
  pEO := mem[pSrc + 10]
  qFace := mem[pQ + 0]
  qNp := mem[pQ + 1]
  qFA := mem[pQ + 2]
  qFB := mem[pQ + 3]
  qCh := mem[pQ + 4]
  qPF := mem[pQ + 5]
  qPO := mem[pQ + 6]
  qVF := mem[pQ + 7]
  qVO := mem[pQ + 8]
  qEF := mem[pQ + 9]
  qEO := mem[pQ + 10]
  ret := pieceCellsP(nc, pFace, pFA, pFB, pSide, pMp, pCh, pPF, pPO, pVF, pVO, pEF, pEO,
    pCur, qFace, qNp, qFA, qFB, qCh, qPF, qPO, qVF, qVO, qEF, qEO)
  return ret
}

/-- Specification of `lhRunSphereCellsOne`. -/
def lhRunSphereCellsOneSpec (w : ℕ) : Spec LhRunSphCellsOneInput where
  pre := fun x args =>
    ⨆ (pSrc : ℕ) (pSide : ℕ) (pMp : ℕ) (pCur : ℕ) (pQ : ℕ),
      ⌜args = [pSrc, pSide, pMp, pCur, pQ] ∧
        LhRunSphCellsOneValid w x pSrc pSide pMp pCur pQ⌝ *
      Assn.list pSrc (x.ptS.words x.src.cells.length) *
      Assn.list pQ x.q.words *
      lhRunSphSrcAssn x.src x.ptS *
      Assn.list pSide x.side *
      Assn.list pMp x.mp *
      Assn.list pCur (lhRunSphCurWords x.O0) *
      lhRunSphOutAssn x.O0 x.capN x.capP x.capV x.capE x.q
  post := fun x args ret =>
    ⨆ (pSrc : ℕ) (pSide : ℕ) (pMp : ℕ) (pCur : ℕ) (pQ : ℕ),
      let O := lcPieceRecPref x.O0 x.src.cells x.src.fAs x.src.fBs x.side x.mp x.src.srcCh
        x.src.cells.length
      ⌜args = [pSrc, pSide, pMp, pCur, pQ] ∧ ret = O.length⌝ *
      Assn.list pSrc (x.ptS.words x.src.cells.length) *
      Assn.list pQ x.q.words *
      lhRunSphSrcAssn x.src x.ptS *
      Assn.list pSide x.side *
      Assn.list pMp x.mp *
      Assn.list pCur (lhRunSphCurWords O) *
      lhRunSphOutAssn O x.capN x.capP x.capV x.capE x.q

end

set_option maxHeartbeats 800000 in
/-- Verification of `lhRunSphereCellsOne`. -/
public theorem lhRunSphereCellsOne_meets {w : ℕ} {p : Program} {fn pieceCellsP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphereCellsOne pieceCellsP))
    (hPC : Meets w p pieceCellsP ((lcPieceCellsSpec w).withCost fun x _ => lcPieceCellsCost x)) :
    Meets w p fn ((lhRunSphereCellsOneSpec w).withCost fun x _ =>
      lhRunSphCellsOneCost x.src) := by
  sep_enter x with hVal
  rcases x with ⟨⟨cells, fAs, fBs, srcCh⟩, ptS, side, mp, O0, capN, capP, capV, capE, q⟩
  obtain ⟨hO0ch, hfAL, hfBL, hchL, hfB, hchB, hcapN, hcapP, hcapV, hcapE,
    hSFits, hQFits, hpSrc, hpSide, hpMp, hpCur, hpQ, hw10⟩ := hVal
  dsimp only [lhRunSphCellsOneCost] at *
  dsimp only [LhRunSphSrcPtrs.Fits] at hSFits
  dsimp only [LhRunSphQPtrs.Fits] at hQFits
  obtain ⟨hSF1, hSF2, hSF3, hSF4, hSF5, hSF6, hSF7, hSF8, hSF9, hSF10⟩ := hSFits
  obtain ⟨hQF1, hQF2, hQF3, hQF4, hQF5, hQF6, hQF7, hQF8, hQF9, hQF10, hQF11⟩ := hQFits
  dsimp only [LhRunSphSrcPtrs.words, LhRunSphQPtrs.words, lhRunSphSrcAssn, lhRunSphOutAssn,
    lhRunSphCurWords]
  iterate 22 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst_vars
  sep_step from (⟨O0, cells, fAs, fBs, side, mp, srcCh, capN, capP, capV, capE⟩ : PieceCellsInput)
  sep_step
  dsimp only [lcPieceCellsCost, lhRunSphCellsOneCost, LhRunSphSrcPtrs.words,
    LhRunSphQPtrs.words, lhRunSphSrcAssn, lhRunSphOutAssn, lhRunSphCurWords]
  sep_entail

end MinorDecomp
