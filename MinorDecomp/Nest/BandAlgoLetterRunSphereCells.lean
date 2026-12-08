/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePiece2
public import MinorDecomp.Nest.BandAlgoGlueMap
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Stage (d) Sphere Cell Collector (`BandAlgoLetterRunSphereCells`)

Unified bump-allocated cell collector for Stage (d) of both handle (`nPieces = 8`) and crosscap
(`nPieces = 4`):

- `lhRunSphereCellsOne`: unpacks an 11-word source descriptor and 11-word output buffer table and
  invokes `lcPieceCells` for one piece;
- `lhRunSphCellsInit`: writes the piece source-pointer schedule `hp[0..7]` and output table
  pointers `hp[12..22]`;
- `lhRunSphCellsFinish`: closes the 3 CSR offset sentinels, builds `lcEdgeCellTabDet`, and writes
  `[nCells, nPorts, nVerts, nEdges]` to `pOut[0..3]`;
- `letterSphCells`: parameterized by `nPieces ≤ 8` (`4` for crosscap with `srcR1 = srcR0`, `8` for
  handle), runs `initP`, a `for i in 0 .. nPieces` loop over `cellsOneP`, and `finishP`;
- `lhRunSphereCells`: 8-piece specialization calling `letterSphCells` with `nPieces = 8`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Source/Output Descriptors and Single-Piece Step (`lhRunSphereCellsOne`) -/

/-- Source cell-table data for one refined source (`A`, `R0`, or `R1`). -/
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

def LhRunSphSrcPtrs.words (pt : LhRunSphSrcPtrs) (nc : ℕ) : List ℕ :=
  [nc, pt.pFace, pt.pFA, pt.pFB, pt.pCh, pt.pPF, pt.pPO, pt.pVF, pt.pVO, pt.pEF, pt.pEO]

def lhRunSphSrcAssn (s : LhRunSphSrcCells) (pt : LhRunSphSrcPtrs) : Assn :=
  let ps := s.cells.map Cell.ports
  let vs := s.cells.map Cell.verts
  let es := s.cells.map Cell.edges
  Assn.list pt.pFace (s.cells.map Cell.face) * Assn.list pt.pFA s.fAs * Assn.list pt.pFB s.fBs *
  Assn.list pt.pCh s.srcCh *
  Assn.list pt.pPF ps.flatten * Assn.list pt.pPO (csrListOffs ps) *
  Assn.list pt.pVF vs.flatten * Assn.list pt.pVO (csrListOffs vs) *
  Assn.list pt.pEF es.flatten * Assn.list pt.pEO (csrListOffs es)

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

def LhRunSphQPtrs.words (q : LhRunSphQPtrs) : List ℕ :=
  [q.qFace, q.qNp, q.qFA, q.qFB, q.qCh, q.qPF, q.qPO, q.qVF, q.qVO, q.qEF, q.qEO]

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

def LhRunSphQPtrs.Fits (q : LhRunSphQPtrs) (capN capP capV capE w : ℕ) : Prop :=
  q.qFace + capN < 2 ^ w ∧ q.qNp + capN < 2 ^ w ∧ q.qFA + capN < 2 ^ w ∧
  q.qFB + capN < 2 ^ w ∧ q.qCh + 10 * capN < 2 ^ w ∧
  q.qPF + capP < 2 ^ w ∧ q.qPO + capN + 1 < 2 ^ w ∧
  q.qVF + capV < 2 ^ w ∧ q.qVO + capN + 1 < 2 ^ w ∧
  q.qEF + capE < 2 ^ w ∧ q.qEO + capN + 1 < 2 ^ w

def lhRunSphCurWords (O : List (Cell × ℕ × ℕ × List ℕ)) : List ℕ :=
  [O.length,
   (O.map fun r => r.1.ports).flatten.length,
   (O.map fun r => r.1.verts).flatten.length,
   (O.map fun r => r.1.edges).flatten.length]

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

def lhRunSphCellsOneCost (s : LhRunSphSrcCells) : ℕ :=
  640 * s.cells.length + 50 * ((s.cells.map Cell.ports).flatten.length +
    (s.cells.map Cell.verts).flatten.length + (s.cells.map Cell.edges).flatten.length) + 900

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

wram_def lhRunSphereCellsOne (pieceCellsP : ℕ) (pSrc, pSide, pMp, pCur, pQ) {
  nc := mem[pSrc + 0]; pFace := mem[pSrc + 1]; pFA := mem[pSrc + 2]; pFB := mem[pSrc + 3]
  pCh := mem[pSrc + 4]; pPF := mem[pSrc + 5]; pPO := mem[pSrc + 6]; pVF := mem[pSrc + 7]
  pVO := mem[pSrc + 8]; pEF := mem[pSrc + 9]; pEO := mem[pSrc + 10]
  qFace := mem[pQ + 0]; qNp := mem[pQ + 1]; qFA := mem[pQ + 2]; qFB := mem[pQ + 3]
  qCh := mem[pQ + 4]; qPF := mem[pQ + 5]; qPO := mem[pQ + 6]; qVF := mem[pQ + 7]
  qVO := mem[pQ + 8]; qEF := mem[pQ + 9]; qEO := mem[pQ + 10]
  ret := pieceCellsP(nc, pFace, pFA, pFB, pSide, pMp, pCh, pPF, pPO, pVF, pVO, pEF, pEO,
    pCur, qFace, qNp, qFA, qFB, qCh, qPF, qPO, qVF, qVO, qEF, qEO)
  return ret
}

def lhRunSphereCellsOneSpec (w : ℕ) : Spec LhRunSphCellsOneInput where
  pre := fun x args =>
    ⨆ (pSrc : ℕ) (pSide : ℕ) (pMp : ℕ) (pCur : ℕ) (pQ : ℕ),
      ⌜args = [pSrc, pSide, pMp, pCur, pQ] ∧
        LhRunSphCellsOneValid w x pSrc pSide pMp pCur pQ⌝ *
      Assn.list pSrc (x.ptS.words x.src.cells.length) * Assn.list pQ x.q.words *
      lhRunSphSrcAssn x.src x.ptS * Assn.list pSide x.side * Assn.list pMp x.mp *
      Assn.list pCur (lhRunSphCurWords x.O0) * lhRunSphOutAssn x.O0 x.capN x.capP x.capV x.capE x.q
  post := fun x args ret =>
    ⨆ (pSrc : ℕ) (pSide : ℕ) (pMp : ℕ) (pCur : ℕ) (pQ : ℕ),
      let O := lcPieceRecPref x.O0 x.src.cells x.src.fAs x.src.fBs x.side x.mp x.src.srcCh
        x.src.cells.length
      ⌜args = [pSrc, pSide, pMp, pCur, pQ] ∧ ret = O.length⌝ *
      Assn.list pSrc (x.ptS.words x.src.cells.length) * Assn.list pQ x.q.words *
      lhRunSphSrcAssn x.src x.ptS * Assn.list pSide x.side * Assn.list pMp x.mp *
      Assn.list pCur (lhRunSphCurWords O) * lhRunSphOutAssn O x.capN x.capP x.capV x.capE x.q

/-! ## 2. Multi-Piece Collector Data, Capacities, Layout, and Specs -/

structure LhRunSphCellsInput where
  srcA : LhRunSphSrcCells
  srcR0 : LhRunSphSrcCells
  srcR1 : LhRunSphSrcCells
  ptA : LhRunSphSrcPtrs
  ptR0 : LhRunSphSrcPtrs
  ptR1 : LhRunSphSrcPtrs
  sidePtrs : List ℕ
  mpPtrs : List ℕ
  sides : List (List ℕ)
  mps : List (List ℕ)
  mG : ℕ
  rem : ℕ

/-- Source cell table for piece index `i` (`[A, R1, A, R0, A, R1, A, R0]`; for crosscap set
`srcR1 = srcR0` and `K = 4`). -/
def lhRunSphSrcAt (x : LhRunSphCellsInput) (i : ℕ) : LhRunSphSrcCells :=
  if i % 2 = 0 then x.srcA else if i % 4 = 1 then x.srcR1 else x.srcR0

def lhRunSphPtAt (x : LhRunSphCellsInput) (i : ℕ) : LhRunSphSrcPtrs :=
  if i % 2 = 0 then x.ptA else if i % 4 = 1 then x.ptR1 else x.ptR0

def lhRunSphPtrAt (pSrcA pSrcR0 pSrcR1 i : ℕ) : ℕ :=
  if i % 2 = 0 then pSrcA else if i % 4 = 1 then pSrcR1 else pSrcR0

/-- Accumulated piece-cell records after processing the first `k` pieces. -/
def lhRunSphCellsRecsPref (x : LhRunSphCellsInput) : ℕ → List (Cell × ℕ × ℕ × List ℕ)
  | 0 => []
  | k + 1 =>
    let s := lhRunSphSrcAt x k
    lcPieceRecPref (lhRunSphCellsRecsPref x k) s.cells s.fAs s.fBs
      (x.sides.getD k []) (x.mps.getD k []) s.srcCh s.cells.length

def lhRunSphCellsRecs (x : LhRunSphCellsInput) : List (Cell × ℕ × ℕ × List ℕ) :=
  lhRunSphCellsRecsPref x 8

/-- Capacity upper bounds for a `K`-piece cell collector (`K = 4` for crosscap, `K = 8` for handle). -/
def letterSphCapN (K : ℕ) (x : LhRunSphCellsInput) : ℕ :=
  ((List.range K).map fun i => (lhRunSphSrcAt x i).cells.length).sum

def letterSphCapP (K : ℕ) (x : LhRunSphCellsInput) : ℕ :=
  ((List.range K).map fun i => ((lhRunSphSrcAt x i).cells.map Cell.ports).flatten.length).sum

def letterSphCapV (K : ℕ) (x : LhRunSphCellsInput) : ℕ :=
  ((List.range K).map fun i => ((lhRunSphSrcAt x i).cells.map Cell.verts).flatten.length).sum

def letterSphCapE (K : ℕ) (x : LhRunSphCellsInput) : ℕ :=
  ((List.range K).map fun i => ((lhRunSphSrcAt x i).cells.map Cell.edges).flatten.length).sum

def lhRunSphCapN (x : LhRunSphCellsInput) : ℕ :=
  4 * x.srcA.cells.length + 2 * x.srcR0.cells.length + 2 * x.srcR1.cells.length

def lhRunSphCapP (x : LhRunSphCellsInput) : ℕ :=
  4 * (x.srcA.cells.map Cell.ports).flatten.length +
  2 * (x.srcR0.cells.map Cell.ports).flatten.length +
  2 * (x.srcR1.cells.map Cell.ports).flatten.length

def lhRunSphCapV (x : LhRunSphCellsInput) : ℕ :=
  4 * (x.srcA.cells.map Cell.verts).flatten.length +
  2 * (x.srcR0.cells.map Cell.verts).flatten.length +
  2 * (x.srcR1.cells.map Cell.verts).flatten.length

def lhRunSphCapE (x : LhRunSphCellsInput) : ℕ :=
  4 * (x.srcA.cells.map Cell.edges).flatten.length +
  2 * (x.srcR0.cells.map Cell.edges).flatten.length +
  2 * (x.srcR1.cells.map Cell.edges).flatten.length

def lhRunSphCellsSpace (capN capP capV capE mG : ℕ) : ℕ :=
  26 + 17 * capN + capP + capV + capE + mG

def lhRunSphCellsQPtrs (hp capN capP capV capE : ℕ) : LhRunSphQPtrs where
  qFace := hp + 23
  qNp := hp + 23 + capN
  qFA := hp + 23 + 2 * capN
  qFB := hp + 23 + 3 * capN
  qCh := hp + 23 + 4 * capN
  qPF := hp + 23 + 14 * capN
  qPO := hp + 23 + 14 * capN + capP
  qVF := hp + 24 + 15 * capN + capP
  qVO := hp + 24 + 15 * capN + capP + capV
  qEF := hp + 25 + 16 * capN + capP + capV
  qEO := hp + 25 + 16 * capN + capP + capV + capE

def lhRunSphCellsEdgePtr (hp capN capP capV capE : ℕ) : ℕ :=
  hp + 26 + 17 * capN + capP + capV + capE

def lhRunSphCellsKeepAssn (O : List (Cell × ℕ × ℕ × List ℕ)) (mG hp capN capP capV capE : ℕ) :
    Assn :=
  let q := lhRunSphCellsQPtrs hp capN capP capV capE
  let cells := O.map (·.1)
  let ops := cells.map Cell.ports; let ovs := cells.map Cell.verts; let oes := cells.map Cell.edges
  Assn.list q.qFace (cells.map Cell.face) * Assn.list q.qNp (cells.map fun c => c.ports.length) *
  Assn.list q.qPF ops.flatten * Assn.list q.qPO (csrListOffs ops) *
  Assn.list q.qVF ovs.flatten * Assn.list q.qVO (csrListOffs ovs) *
  Assn.list q.qEF oes.flatten * Assn.list q.qEO (csrListOffs oes) *
  Assn.list q.qFA (O.map (·.2.1)) * Assn.list q.qFB (O.map (·.2.2.1)) *
  Assn.list q.qCh (O.map (·.2.2.2)).flatten *
  Assn.list (lhRunSphCellsEdgePtr hp capN capP capV capE) (lcEdgeCellTabDet cells mG)

def lhRunSphCellsPadAssn (O : List (Cell × ℕ × ℕ × List ℕ)) (hp capN capP capV capE : ℕ) : Assn :=
  let q := lhRunSphCellsQPtrs hp capN capP capV capE
  let ops := O.map fun r => r.1.ports; let ovs := O.map fun r => r.1.verts
  let oes := O.map fun r => r.1.edges; let och := (O.map (·.2.2.2)).flatten
  Assn.block hp 23 *
  Assn.block (q.qFace + O.length) (capN - O.length) *
  Assn.block (q.qNp + O.length) (capN - O.length) *
  Assn.block (q.qFA + O.length) (capN - O.length) *
  Assn.block (q.qFB + O.length) (capN - O.length) *
  Assn.block (q.qCh + och.length) (10 * capN - och.length) *
  Assn.block (q.qPF + ops.flatten.length) (capP - ops.flatten.length) *
  Assn.block (q.qPO + (O.length + 1)) (capN - O.length) *
  Assn.block (q.qVF + ovs.flatten.length) (capV - ovs.flatten.length) *
  Assn.block (q.qVO + (O.length + 1)) (capN - O.length) *
  Assn.block (q.qEF + oes.flatten.length) (capE - oes.flatten.length) *
  Assn.block (q.qEO + (O.length + 1)) (capN - O.length)

def letterSphCellsCost (K : ℕ) (x : LhRunSphCellsInput) : ℕ :=
  800 * letterSphCapN K x +
    120 * (letterSphCapP K x + letterSphCapV K x + letterSphCapE K x) + 11000

def lhRunSphCellsCost (x : LhRunSphCellsInput) : ℕ :=
  800 * lhRunSphCapN x + 120 * (lhRunSphCapP x + lhRunSphCapV x + lhRunSphCapE x) + 12000

/-- Precondition bundle for the generic `K`-piece sphere cell collector (`K ≤ 8`). -/
structure LetterSphCellsValid (w K : ℕ) (x : LhRunSphCellsInput)
    (pSrcA pSrcR0 pSrcR1 pSides pLifted hp pOut : ℕ) : Prop where
  hK8 : K ≤ 8
  hSP : x.sidePtrs.length = K
  hMP : x.mpPtrs.length = K
  hS : x.sides.length = K
  hM : x.mps.length = K
  hfA : ∀ i < K, (lhRunSphSrcAt x i).fAs.length = (lhRunSphSrcAt x i).cells.length ∧
    (lhRunSphSrcAt x i).fBs.length = (lhRunSphSrcAt x i).cells.length ∧
    (lhRunSphSrcAt x i).srcCh.length = 10 * (lhRunSphSrcAt x i).cells.length
  hfB : ∀ i < K, ∀ k < (lhRunSphSrcAt x i).cells.length,
    (lhRunSphSrcAt x i).fAs.getD k 0 < (x.sides.getD i []).length ∧
    (lhRunSphSrcAt x i).fBs.getD k 0 < (x.sides.getD i []).length ∧
    (lhRunSphSrcAt x i).fAs.getD k 0 < (x.mps.getD i []).length ∧
    (lhRunSphSrcAt x i).fBs.getD k 0 < (x.mps.getD i []).length
  hchB : ∀ i < K, ∀ k < (lhRunSphSrcAt x i).cells.length, ∀ s, 4 ≤ s → s < 10 →
    (lhRunSphSrcAt x i).srcCh.getD (10 * k + s) 0 < (x.mps.getD i []).length
  hFitsA : x.ptA.Fits x.srcA w
  hFitsR0 : x.ptR0.Fits x.srcR0 w
  hFitsR1 : x.ptR1.Fits x.srcR1 w
  hpSrcA : pSrcA + 11 < 2 ^ w
  hpSrcR0 : pSrcR0 + 11 < 2 ^ w
  hpSrcR1 : pSrcR1 + 11 < 2 ^ w
  hpSides : pSides + K < 2 ^ w
  hpLifted : pLifted + K < 2 ^ w
  hSideFit : ∀ i < K, x.sidePtrs.getD i 0 + (x.sides.getD i []).length < 2 ^ w
  hMpFit : ∀ i < K, x.mpPtrs.getD i 0 + (x.mps.getD i []).length < 2 ^ w
  hhpFit : hp + lhRunSphCellsSpace (letterSphCapN K x) (letterSphCapP K x)
    (letterSphCapV K x) (letterSphCapE K x) x.mG + x.rem < 2 ^ w
  hpOut : pOut + 4 < 2 ^ w
  hw10 : 10 < 2 ^ w

/-- Precondition bundle for the 8-piece handle cell collector (`lhRunSphereCells`). -/
structure LhRunSphCellsValid (w : ℕ) (x : LhRunSphCellsInput)
    (pSrcA pSrcR0 pSrcR1 pSides pLifted hp pOut : ℕ) : Prop where
  hSP8 : x.sidePtrs.length = 8
  hMP8 : x.mpPtrs.length = 8
  hS8 : x.sides.length = 8
  hM8 : x.mps.length = 8
  hfA : ∀ i < 8, (lhRunSphSrcAt x i).fAs.length = (lhRunSphSrcAt x i).cells.length ∧
    (lhRunSphSrcAt x i).fBs.length = (lhRunSphSrcAt x i).cells.length ∧
    (lhRunSphSrcAt x i).srcCh.length = 10 * (lhRunSphSrcAt x i).cells.length
  hfB : ∀ i < 8, ∀ k < (lhRunSphSrcAt x i).cells.length,
    (lhRunSphSrcAt x i).fAs.getD k 0 < (x.sides.getD i []).length ∧
    (lhRunSphSrcAt x i).fBs.getD k 0 < (x.sides.getD i []).length ∧
    (lhRunSphSrcAt x i).fAs.getD k 0 < (x.mps.getD i []).length ∧
    (lhRunSphSrcAt x i).fBs.getD k 0 < (x.mps.getD i []).length
  hchB : ∀ i < 8, ∀ k < (lhRunSphSrcAt x i).cells.length, ∀ s, 4 ≤ s → s < 10 →
    (lhRunSphSrcAt x i).srcCh.getD (10 * k + s) 0 < (x.mps.getD i []).length
  hFitsA : x.ptA.Fits x.srcA w
  hFitsR0 : x.ptR0.Fits x.srcR0 w
  hFitsR1 : x.ptR1.Fits x.srcR1 w
  hpSrcA : pSrcA + 11 < 2 ^ w
  hpSrcR0 : pSrcR0 + 11 < 2 ^ w
  hpSrcR1 : pSrcR1 + 11 < 2 ^ w
  hpSides : pSides + 8 < 2 ^ w
  hpLifted : pLifted + 8 < 2 ^ w
  hSideFit : ∀ i < 8, x.sidePtrs.getD i 0 + (x.sides.getD i []).length < 2 ^ w
  hMpFit : ∀ i < 8, x.mpPtrs.getD i 0 + (x.mps.getD i []).length < 2 ^ w
  hhpFit : hp + lhRunSphCellsSpace (lhRunSphCapN x) (lhRunSphCapP x)
    (lhRunSphCapV x) (lhRunSphCapE x) x.mG + x.rem < 2 ^ w
  hpOut : pOut + 4 < 2 ^ w
  hw10 : 10 < 2 ^ w

/-! ## 3. Init, Finish, Generic `letterSphCells`, and 8-Piece `lhRunSphereCells` -/

def lhRunSphCellsInitCost : ℕ := 600

wram_def lhRunSphCellsInit (pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE, hp) {
  mem[hp + 0] := pSrcA; mem[hp + 1] := pSrcR1; mem[hp + 2] := pSrcA; mem[hp + 3] := pSrcR0
  mem[hp + 4] := pSrcA; mem[hp + 5] := pSrcR1; mem[hp + 6] := pSrcA; mem[hp + 7] := pSrcR0
  p := hp + 23; mem[hp + 12] := p; p := p + capN; mem[hp + 13] := p
  p := p + capN; mem[hp + 14] := p; p := p + capN; mem[hp + 15] := p
  p := p + capN; mem[hp + 16] := p; p := p + 10 * capN; mem[hp + 17] := p
  p := p + capP; mem[hp + 18] := p; p := p + capN + 1; mem[hp + 19] := p
  p := p + capV; mem[hp + 20] := p; p := p + capN + 1; mem[hp + 21] := p
  p := p + capE; mem[hp + 22] := p
  return p + capN + 1
}

def lhRunSphCellsInitSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE) args =>
    ⨆ (hp : ℕ),
      ⌜args = [pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE, hp] ∧
        pSrcA < 2 ^ w ∧ pSrcR0 < 2 ^ w ∧ pSrcR1 < 2 ^ w ∧
        lhRunSphCellsEdgePtr hp capN capP capV capE < 2 ^ w⌝ *
      Assn.free hp 8 * Assn.free (hp + 12) 11
  post := fun (pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE) args ret =>
    ⨆ (hp : ℕ),
      ⌜args = [pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE, hp] ∧
        ret = lhRunSphCellsEdgePtr hp capN capP capV capE⌝ *
      Assn.list hp [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0] *
      Assn.list (hp + 12) (lhRunSphCellsQPtrs hp capN capP capV capE).words

structure LhRunSphCellsFinInput where
  O : List (Cell × ℕ × ℕ × List ℕ)
  capN : ℕ
  capP : ℕ
  capV : ℕ
  capE : ℕ
  mG : ℕ
  pSrcs : List ℕ

def lhRunSphCellsFinCost (O : List (Cell × ℕ × ℕ × List ℕ)) : ℕ :=
  lcEdgeCellTabCost ((O.map Prod.fst).map Cell.edges).flatten.length O.length + 300

wram_def lhRunSphCellsFinish (edgeCellP : ℕ) (hp, qEdgeCell, mG, pOut) {
  nCells := mem[hp + 8]; nPorts := mem[hp + 9]; nVerts := mem[hp + 10]; nEdges := mem[hp + 11]
  qPO := mem[hp + 18]; qVO := mem[hp + 20]; qEF := mem[hp + 21]; qEO := mem[hp + 22]
  mem[qPO + nCells] := nPorts; mem[qVO + nCells] := nVerts; mem[qEO + nCells] := nEdges
  d1 := edgeCellP(qEF, qEO, nCells, qEdgeCell, mG)
  mem[pOut + 0] := nCells; mem[pOut + 1] := nPorts; mem[pOut + 2] := nVerts; mem[pOut + 3] := nEdges
  return qEdgeCell + mG
}

def lhRunSphCellsFinishSpec (w : ℕ) : Spec LhRunSphCellsFinInput where
  pre := fun x args =>
    let cs := x.O.map Prod.fst
    ⨆ (hp : ℕ) (pOut : ℕ),
      let q := lhRunSphCellsQPtrs hp x.capN x.capP x.capV x.capE
      let qEC := q.qEO + x.capN + 1
      ⌜args = [hp, qEC, x.mG, pOut] ∧ x.pSrcs.length = 8 ∧
        x.O.length ≤ x.capN ∧ (cs.map Cell.ports).flatten.length ≤ x.capP ∧
        (cs.map Cell.verts).flatten.length ≤ x.capV ∧ (cs.map Cell.edges).flatten.length ≤ x.capE ∧
        (∀ r ∈ x.O, r.2.2.2.length = 10) ∧
        hp + lhRunSphCellsSpace x.capN x.capP x.capV x.capE x.mG < 2 ^ w ∧
        pOut + 4 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list hp x.pSrcs * Assn.list (hp + 8) (lhRunSphCurWords x.O) *
      Assn.list (hp + 12) q.words * lhRunSphOutAssn x.O x.capN x.capP x.capV x.capE q *
      Assn.free qEC x.mG * Assn.free pOut 4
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

/-- Unified sphere cell collector for `nPieces ≤ 8` pieces (`4` for crosscap, `8` for handle). -/
wram_def letterSphCells (initP cellsOneP finishP : ℕ)
    (nPieces, pSrcA, pSrcR0, pSrcR1, pSides, pLifted, capN, capP, capV, capE, mG, hp, pOut) {
  qEdgeCell := initP(pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE, hp)
  for i in 0 .. nPieces {
    s := mem[hp + i]
    pSide := mem[pSides + i]
    pMp := mem[pLifted + i]
    d0 := cellsOneP(s, pSide, pMp, hp + 8, hp + 12)
  }
  ret := finishP(hp, qEdgeCell, mG, pOut)
  return ret
}

def letterSphCellsSpec (w : ℕ) : Spec (ℕ × LhRunSphCellsInput) where
  pre := fun (K, x) args =>
    ⨆ (pSrcA : ℕ) (pSrcR0 : ℕ) (pSrcR1 : ℕ) (pSides : ℕ) (pLifted : ℕ) (hp : ℕ) (pOut : ℕ),
      let capN := letterSphCapN K x; let capP := letterSphCapP K x
      let capV := letterSphCapV K x; let capE := letterSphCapE K x
      let space := lhRunSphCellsSpace capN capP capV capE x.mG
      ⌜args = [K, pSrcA, pSrcR0, pSrcR1, pSides, pLifted, capN, capP, capV, capE, x.mG, hp, pOut] ∧
        LetterSphCellsValid w K x pSrcA pSrcR0 pSrcR1 pSides pLifted hp pOut⌝ *
      Assn.list pSrcA (x.ptA.words x.srcA.cells.length) *
      Assn.list pSrcR0 (x.ptR0.words x.srcR0.cells.length) *
      Assn.list pSrcR1 (x.ptR1.words x.srcR1.cells.length) *
      lhRunSphSrcAssn x.srcA x.ptA * lhRunSphSrcAssn x.srcR0 x.ptR0 *
      lhRunSphSrcAssn x.srcR1 x.ptR1 *
      Assn.list pSides x.sidePtrs * lhRunListArrAssn x.sidePtrs x.sides *
      Assn.list pLifted x.mpPtrs * lhRunListArrAssn x.mpPtrs x.mps *
      Assn.free hp (space + x.rem) * Assn.free pOut 4
  post := fun (K, x) args ret =>
    ⨆ (pSrcA : ℕ) (pSrcR0 : ℕ) (pSrcR1 : ℕ) (pSides : ℕ) (pLifted : ℕ) (hp : ℕ) (pOut : ℕ),
      let capN := letterSphCapN K x; let capP := letterSphCapP K x
      let capV := letterSphCapV K x; let capE := letterSphCapE K x
      let space := lhRunSphCellsSpace capN capP capV capE x.mG
      let O := lhRunSphCellsRecsPref x K
      ⌜args = [K, pSrcA, pSrcR0, pSrcR1, pSides, pLifted, capN, capP, capV, capE, x.mG, hp, pOut] ∧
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

/-- 8-piece handle wrapper calling `letterSphCells` with `nPieces = 8`. -/
wram_def lhRunSphereCells (letterCellsP : ℕ)
    (pSrcA, pSrcR0, pSrcR1, pSides, pLifted, capN, capP, capV, capE, mG, hp, pOut) {
  ret := letterCellsP(8, pSrcA, pSrcR0, pSrcR1, pSides, pLifted, capN, capP, capV, capE, mG, hp, pOut)
  return ret
}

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

end

/-! ## 4. Pure Math, Layout, and Block Lemmas -/

public lemma lhRunSphCellsRecsPref_chords (x : LhRunSphCellsInput) (k : ℕ) :
    ∀ r ∈ lhRunSphCellsRecsPref x k, r.2.2.2.length = 10 := by
  induction k with
  | zero => intro r hr; simp [lhRunSphCellsRecsPref] at hr
  | succ k ih =>
    intro r hr
    simp only [lhRunSphCellsRecsPref, lcPieceRecPref, List.mem_append, List.mem_filterMap] at hr
    rcases hr with hr | ⟨j, _, hj⟩
    · exact ih r hr
    · unfold lcPieceCellRec at hj; split_ifs at hj; cases hj; rfl

public lemma lhRunSphCellsRecsPref_len_le (x : LhRunSphCellsInput) (k : ℕ) :
    (lhRunSphCellsRecsPref x k).length ≤
      ((List.range k).map fun i => (lhRunSphSrcAt x i).cells.length).sum := by
  induction k with
  | zero => simp [lhRunSphCellsRecsPref]
  | succ k ih =>
    simp only [lhRunSphCellsRecsPref, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    have h := lcPieceRecPref_length_le (lhRunSphCellsRecsPref x k) (lhRunSphSrcAt x k).cells
      (lhRunSphSrcAt x k).fAs (lhRunSphSrcAt x k).fBs (x.sides.getD k []) (x.mps.getD k [])
      (lhRunSphSrcAt x k).srcCh (lhRunSphSrcAt x k).cells.length
    wr_omega

public lemma lhRunSphCellsRecsPref_flat_le (x : LhRunSphCellsInput) (f : Cell → List ℕ) (k : ℕ) :
    ((lhRunSphCellsRecsPref x k).map fun r => f r.1).flatten.length ≤
      ((List.range k).map fun i => ((lhRunSphSrcAt x i).cells.map f).flatten.length).sum := by
  induction k with
  | zero => simp [lhRunSphCellsRecsPref]
  | succ k ih =>
    simp only [lhRunSphCellsRecsPref, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    have h := lcPieceRecPref_flat_le (lhRunSphCellsRecsPref x k) (lhRunSphSrcAt x k).cells
      (lhRunSphSrcAt x k).fAs (lhRunSphSrcAt x k).fBs (x.sides.getD k []) (x.mps.getD k [])
      (lhRunSphSrcAt x k).srcCh f (lhRunSphSrcAt x k).cells.length le_rfl
    rw [List.take_of_length_le (by simp)] at h
    wr_omega

public lemma lhRunSph_sum_range8_srcAt (fA fR0 fR1 : ℕ) :
    ((List.range 8).map fun i => if i % 2 = 0 then fA else if i % 4 = 1 then fR1 else fR0).sum =
      4 * fA + 2 * fR0 + 2 * fR1 := by
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_singleton,
    List.map_nil, List.sum_append, List.sum_singleton, List.sum_nil]
  norm_num; wr_omega

public lemma letterSph_sum_range4_srcAt (fA fR0 fR1 : ℕ) :
    ((List.range 4).map fun i => if i % 2 = 0 then fA else if i % 4 = 1 then fR1 else fR0).sum =
      2 * fA + fR0 + fR1 := by
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_singleton,
    List.map_nil, List.sum_append, List.sum_singleton, List.sum_nil]
  norm_num; wr_omega

public lemma lhRunSph_sum_range_mono {f : ℕ → ℕ} {a b : ℕ} (h : a ≤ b) :
    ((List.range a).map f).sum ≤ ((List.range b).map f).sum := by
  induction b with
  | zero =>
    have ha : a = 0 := by wr_omega
    subst ha; exact le_rfl
  | succ b ih =>
    by_cases ha : a = b + 1
    · subst ha; exact le_rfl
    · have h1 := ih (by wr_omega)
      simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]; wr_omega

public lemma letterSphCapN_8 (x : LhRunSphCellsInput) : letterSphCapN 8 x = lhRunSphCapN x := by
  have heq : (fun i => (lhRunSphSrcAt x i).cells.length) =
      fun i => if i % 2 = 0 then x.srcA.cells.length else if i % 4 = 1 then x.srcR1.cells.length
        else x.srcR0.cells.length := by funext i; unfold lhRunSphSrcAt; split_ifs <;> rfl
  unfold letterSphCapN lhRunSphCapN; rw [heq]; exact lhRunSph_sum_range8_srcAt _ _ _

public lemma letterSphCapP_8 (x : LhRunSphCellsInput) : letterSphCapP 8 x = lhRunSphCapP x := by
  have heq : (fun i => ((lhRunSphSrcAt x i).cells.map Cell.ports).flatten.length) =
      fun i => if i % 2 = 0 then (x.srcA.cells.map Cell.ports).flatten.length
        else if i % 4 = 1 then (x.srcR1.cells.map Cell.ports).flatten.length
        else (x.srcR0.cells.map Cell.ports).flatten.length := by
    funext i; unfold lhRunSphSrcAt; split_ifs <;> rfl
  unfold letterSphCapP lhRunSphCapP; rw [heq]; exact lhRunSph_sum_range8_srcAt _ _ _

public lemma letterSphCapV_8 (x : LhRunSphCellsInput) : letterSphCapV 8 x = lhRunSphCapV x := by
  have heq : (fun i => ((lhRunSphSrcAt x i).cells.map Cell.verts).flatten.length) =
      fun i => if i % 2 = 0 then (x.srcA.cells.map Cell.verts).flatten.length
        else if i % 4 = 1 then (x.srcR1.cells.map Cell.verts).flatten.length
        else (x.srcR0.cells.map Cell.verts).flatten.length := by
    funext i; unfold lhRunSphSrcAt; split_ifs <;> rfl
  unfold letterSphCapV lhRunSphCapV; rw [heq]; exact lhRunSph_sum_range8_srcAt _ _ _

public lemma letterSphCapE_8 (x : LhRunSphCellsInput) : letterSphCapE 8 x = lhRunSphCapE x := by
  have heq : (fun i => ((lhRunSphSrcAt x i).cells.map Cell.edges).flatten.length) =
      fun i => if i % 2 = 0 then (x.srcA.cells.map Cell.edges).flatten.length
        else if i % 4 = 1 then (x.srcR1.cells.map Cell.edges).flatten.length
        else (x.srcR0.cells.map Cell.edges).flatten.length := by
    funext i; unfold lhRunSphSrcAt; split_ifs <;> rfl
  unfold letterSphCapE lhRunSphCapE; rw [heq]; exact lhRunSph_sum_range8_srcAt _ _ _

public lemma lhRun_pad_set_sentinel (yss : List (List ℕ)) {capN : ℕ} (hle : yss.length ≤ capN) :
    (lcOffsPref yss ++ List.replicate (capN + 1 - yss.length) 0).set yss.length yss.flatten.length =
      csrListOffs yss ++ List.replicate (capN - yss.length) 0 := by
  have h1 : capN + 1 - yss.length = 1 + (capN - yss.length) := by wr_omega
  rw [h1, List.replicate_add, List.replicate_one, List.set_append]
  simp only [lcOffsPref_length, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.cons_append,
    List.nil_append, List.set_cons_zero, csrListOffs_eq_lcOffsPref, List.append_assoc]

private lemma lhRun_edgeCellTabDet_len (cells : List Cell) (mG : ℕ) :
    (lcEdgeCellTabDet cells mG).length = mG := by
  unfold lcEdgeCellTabDet
  suffices ∀ (xs : List ℕ) (acc : List ℕ),
      (xs.foldl (fun a k => (cells.getD k emptyCell).edges.foldl
        (fun b e => if e < b.length then b.set e k else b) a) acc).length = acc.length by
    simpa using this (List.range cells.length) (List.replicate mG 0)
  intro xs; induction xs with
  | nil => intro acc; rfl
  | cons k ks ih => intro acc; simp only [List.foldl_cons]; rw [ih]; exact lcSetFold_length _ k acc

public lemma lhRunSphCells_keep_pad_le (O : List (Cell × ℕ × ℕ × List ℕ))
    (mG hp capN capP capV capE : ℕ)
    (hch : ∀ r ∈ O, r.2.2.2.length = 10) (hN : O.length ≤ capN)
    (hP : (O.map fun r => r.1.ports).flatten.length ≤ capP)
    (hV : (O.map fun r => r.1.verts).flatten.length ≤ capV)
    (hE : (O.map fun r => r.1.edges).flatten.length ≤ capE) :
    lhRunSphCellsKeepAssn O mG hp capN capP capV capE *
      lhRunSphCellsPadAssn O hp capN capP capV capE ≤
      Assn.block hp (lhRunSphCellsSpace capN capP capV capE mG) := by
  unfold lhRunSphCellsKeepAssn lhRunSphCellsPadAssn lhRunSphCellsQPtrs lhRunSphCellsEdgePtr
    lhRunSphCellsSpace
  dsimp only
  wr_set cells := O.map (·.1)
  wr_set ops := cells.map Cell.ports; wr_set ovs := cells.map Cell.verts
  wr_set oes := cells.map Cell.edges; wr_set och := (O.map (·.2.2.2)).flatten
  have hops_eq : ops = O.map fun r => r.1.ports := by simp [ops, cells]
  have hovs_eq : ovs = O.map fun r => r.1.verts := by simp [ovs, cells]
  have hoes_eq : oes = O.map fun r => r.1.edges := by simp [oes, cells]
  have hochL : och.length = 10 * O.length := by
    rw [List.length_flatten, List.map_map]
    have hm : O.map (List.length ∘ fun r => r.2.2.2) = List.replicate O.length 10 := by
      apply List.ext_getElem (by simp); intro i hi _; simp [hch _ (List.getElem_mem _)]
    rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hPair : ∀ (p a b : ℕ) (xs : List ℕ), xs.length = a → a ≤ b →
      Assn.list p xs * Assn.block (p + a) (b - a) ≤ Assn.block p b := fun p a b xs hl hab => by
    have h2 : Assn.block p a * Assn.block (p + a) (b - a) = Assn.block p b := by
      rw [lhRunSph_block_add_eq rfl]; congr 1; wr_omega
    rw [← h2]; exact Assn.mul_le_mul_of_le (Assn.list_le_block hl) le_rfl
  have b1 := hPair (hp + 23) O.length capN (cells.map Cell.face) (by simp [cells]) hN
  have b2 := hPair (hp + 23 + capN) O.length capN (cells.map fun c => c.ports.length) (by simp [cells]) hN
  have b3 := hPair (hp + 23 + 2 * capN) O.length capN (O.map (·.2.1)) (by simp) hN
  have b4 := hPair (hp + 23 + 3 * capN) O.length capN (O.map (·.2.2.1)) (by simp) hN
  have b5 := hPair (hp + 23 + 4 * capN) och.length (10 * capN) och rfl (by wr_omega)
  have b6 := hPair (hp + 23 + 14 * capN) ops.flatten.length capP ops.flatten rfl (by rw [hops_eq]; exact hP)
  have b7 := hPair (hp + 23 + 14 * capN + capP) (O.length + 1) (capN + 1) (csrListOffs ops)
    (by simp [csrListOffs, ops, cells]) (by wr_omega)
  have b8 := hPair (hp + 24 + 15 * capN + capP) ovs.flatten.length capV ovs.flatten rfl
    (by rw [hovs_eq]; exact hV)
  have b9 := hPair (hp + 24 + 15 * capN + capP + capV) (O.length + 1) (capN + 1) (csrListOffs ovs)
    (by simp [csrListOffs, ovs, cells]) (by wr_omega)
  have b10 := hPair (hp + 25 + 16 * capN + capP + capV) oes.flatten.length capE oes.flatten rfl
    (by rw [hoes_eq]; exact hE)
  have b11 := hPair (hp + 25 + 16 * capN + capP + capV + capE) (O.length + 1) (capN + 1)
    (csrListOffs oes) (by simp [csrListOffs, oes, cells]) (by wr_omega)
  have b12 : Assn.list (hp + 26 + 17 * capN + capP + capV + capE) (lcEdgeCellTabDet cells mG) ≤
      Assn.block (hp + 26 + 17 * capN + capP + capV + capE) mG :=
    Assn.list_le_block (lhRun_edgeCellTabDet_len cells mG)
  have hall : Assn.block hp 23 * Assn.block (hp + 23) capN * Assn.block (hp + 23 + capN) capN *
      Assn.block (hp + 23 + 2 * capN) capN * Assn.block (hp + 23 + 3 * capN) capN *
      Assn.block (hp + 23 + 4 * capN) (10 * capN) * Assn.block (hp + 23 + 14 * capN) capP *
      Assn.block (hp + 23 + 14 * capN + capP) (capN + 1) *
      Assn.block (hp + 24 + 15 * capN + capP) capV *
      Assn.block (hp + 24 + 15 * capN + capP + capV) (capN + 1) *
      Assn.block (hp + 25 + 16 * capN + capP + capV) capE *
      Assn.block (hp + 25 + 16 * capN + capP + capV + capE) (capN + 1) *
      Assn.block (hp + 26 + 17 * capN + capP + capV + capE) mG =
      Assn.block hp (26 + 17 * capN + capP + capV + capE + mG) := by
    iterate 12 rw [lhRunSph_block_add_eq (by wr_omega)]
    congr 1; wr_omega
  have hsub : capN + 1 - (O.length + 1) = capN - O.length := by wr_omega
  rw [hsub] at b7 b9 b11
  rw [← hops_eq, ← hovs_eq, ← hoes_eq, ← hall]
  calc _ = Assn.block hp 23 *
        (Assn.list (hp + 23) (cells.map Cell.face) * Assn.block (hp + 23 + O.length) (capN - O.length)) *
        (Assn.list (hp + 23 + capN) (cells.map fun c => c.ports.length) * Assn.block (hp + 23 + capN + O.length) (capN - O.length)) *
        (Assn.list (hp + 23 + 2 * capN) (O.map (·.2.1)) * Assn.block (hp + 23 + 2 * capN + O.length) (capN - O.length)) *
        (Assn.list (hp + 23 + 3 * capN) (O.map (·.2.2.1)) * Assn.block (hp + 23 + 3 * capN + O.length) (capN - O.length)) *
        (Assn.list (hp + 23 + 4 * capN) och * Assn.block (hp + 23 + 4 * capN + och.length) (10 * capN - och.length)) *
        (Assn.list (hp + 23 + 14 * capN) ops.flatten * Assn.block (hp + 23 + 14 * capN + ops.flatten.length) (capP - ops.flatten.length)) *
        (Assn.list (hp + 23 + 14 * capN + capP) (csrListOffs ops) * Assn.block (hp + 23 + 14 * capN + capP + (O.length + 1)) (capN - O.length)) *
        (Assn.list (hp + 24 + 15 * capN + capP) ovs.flatten * Assn.block (hp + 24 + 15 * capN + capP + ovs.flatten.length) (capV - ovs.flatten.length)) *
        (Assn.list (hp + 24 + 15 * capN + capP + capV) (csrListOffs ovs) * Assn.block (hp + 24 + 15 * capN + capP + capV + (O.length + 1)) (capN - O.length)) *
        (Assn.list (hp + 25 + 16 * capN + capP + capV) oes.flatten * Assn.block (hp + 25 + 16 * capN + capP + capV + oes.flatten.length) (capE - oes.flatten.length)) *
        (Assn.list (hp + 25 + 16 * capN + capP + capV + capE) (csrListOffs oes) * Assn.block (hp + 25 + 16 * capN + capP + capV + capE + (O.length + 1)) (capN - O.length)) *
        Assn.list (hp + 26 + 17 * capN + capP + capV + capE) (lcEdgeCellTabDet cells mG) := by ac_rfl
    _ ≤ _ := by gcongr

public lemma lhRunSphOutAssn_nil (hp capN capP capV capE : ℕ) :
    let q := lhRunSphCellsQPtrs hp capN capP capV capE
    Assn.free q.qFace capN * Assn.free q.qNp capN * Assn.free q.qFA capN *
    Assn.free q.qFB capN * Assn.free q.qCh (10 * capN) *
    Assn.free q.qPF capP * Assn.free q.qPO (capN + 1) *
    Assn.free q.qVF capV * Assn.free q.qVO (capN + 1) *
    Assn.free q.qEF capE * Assn.free q.qEO (capN + 1) =
    lhRunSphOutAssn [] capN capP capV capE q := by
  have hnil : lcOffsPref [] = [] := List.eq_nil_of_length_eq_zero (lcOffsPref_length [])
  simp only [lhRunSphOutAssn, List.map_nil, List.flatten_nil, List.length_nil, Nat.sub_zero,
    List.nil_append, hnil, Assn.free]

public lemma lhRunSph_free_split_cells (hp capN capP capV capE mG rem : ℕ) :
    let q := lhRunSphCellsQPtrs hp capN capP capV capE
    let sp := lhRunSphCellsSpace capN capP capV capE mG
    Assn.free hp (sp + rem) =
      Assn.free hp 8 * Assn.free (hp + 8) 4 * Assn.free (hp + 12) 11 *
      lhRunSphOutAssn [] capN capP capV capE q *
      Assn.free (lhRunSphCellsEdgePtr hp capN capP capV capE) mG *
      Assn.free (hp + sp) rem := by
  intro q sp
  rw [← lhRunSphOutAssn_nil hp capN capP capV capE]
  dsimp only [q, sp, lhRunSphCellsQPtrs, lhRunSphCellsEdgePtr, lhRunSphCellsSpace]
  have peel := lhRunSph_free_peel
  calc Assn.free hp (26 + 17 * capN + capP + capV + capE + mG + rem)
      = Assn.free hp (8 + (4 + (11 + (capN + (capN + (capN + (capN + (10 * capN +
          (capP + ((capN + 1) + (capV + ((capN + 1) + (capE + ((capN + 1) +
            (mG + rem))))))))))))))) := by congr 1; wr_omega
    _ = _ := by
      rw [peel hp 8, peel (hp + 8) 4, show hp + 8 + 4 = hp + 12 by wr_omega,
        peel (hp + 12) 11, show hp + 12 + 11 = hp + 23 by wr_omega,
        peel (hp + 23) capN, peel (hp + 23 + capN) capN,
        show hp + 23 + capN + capN = hp + 23 + 2 * capN by wr_omega,
        peel (hp + 23 + 2 * capN) capN, show hp + 23 + 2 * capN + capN = hp + 23 + 3 * capN by wr_omega,
        peel (hp + 23 + 3 * capN) capN, show hp + 23 + 3 * capN + capN = hp + 23 + 4 * capN by wr_omega,
        peel (hp + 23 + 4 * capN) (10 * capN),
        show hp + 23 + 4 * capN + 10 * capN = hp + 23 + 14 * capN by wr_omega,
        peel (hp + 23 + 14 * capN) capP, peel (hp + 23 + 14 * capN + capP) (capN + 1),
        show hp + 23 + 14 * capN + capP + (capN + 1) = hp + 24 + 15 * capN + capP by wr_omega,
        peel (hp + 24 + 15 * capN + capP) capV, peel (hp + 24 + 15 * capN + capP + capV) (capN + 1),
        show hp + 24 + 15 * capN + capP + capV + (capN + 1) = hp + 25 + 16 * capN + capP + capV by wr_omega,
        peel (hp + 25 + 16 * capN + capP + capV) capE,
        peel (hp + 25 + 16 * capN + capP + capV + capE) (capN + 1),
        show hp + 25 + 16 * capN + capP + capV + capE + (capN + 1) =
          hp + 26 + 17 * capN + capP + capV + capE by wr_omega,
        peel (hp + 26 + 17 * capN + capP + capV + capE) mG,
        show hp + 26 + 17 * capN + capP + capV + capE + mG =
          hp + (26 + 17 * capN + capP + capV + capE + mG) by wr_omega]
      ac_rfl

private lemma letterSph_src_cost_sum_K (K : ℕ) (x : LhRunSphCellsInput) :
    ((List.range K).map fun i => lhRunSphCellsOneCost (lhRunSphSrcAt x i)).sum =
      640 * letterSphCapN K x +
        50 * (letterSphCapP K x + letterSphCapV K x + letterSphCapE K x) + 900 * K := by
  induction K with
  | zero => simp [letterSphCapN, letterSphCapP, letterSphCapV, letterSphCapE]
  | succ k ih =>
    simp only [letterSphCapN, letterSphCapP, letterSphCapV, letterSphCapE,
      List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at ih ⊢
    unfold lhRunSphCellsOneCost at ih ⊢
    wr_omega

public lemma lhRunSph_src_cost_sum (x : LhRunSphCellsInput) (k : ℕ) (hk : k ≤ 8) :
    ((List.range (8 - k)).map fun j => lhRunSphCellsOneCost (lhRunSphSrcAt x (k + j))).sum ≤
      640 * lhRunSphCapN x + 50 * (lhRunSphCapP x + lhRunSphCapV x + lhRunSphCapE x) + 7200 := by
  have hle : ((List.range (8 - k)).map fun j => lhRunSphCellsOneCost (lhRunSphSrcAt x (k + j))).sum ≤
      ((List.range 8).map fun i => lhRunSphCellsOneCost (lhRunSphSrcAt x i)).sum := by
    have h1 : List.range 8 = List.range k ++ (List.range (8 - k)).map (k + ·) := by
      apply List.ext_getElem (by simp; wr_omega)
      intro t ht1 ht2
      by_cases htk : t < k
      · rw [List.getElem_append_left (by simp; wr_omega)]; simp
      · rw [List.getElem_append_right (by simp; wr_omega)]; simp; wr_omega
    rw [h1, List.map_append, List.sum_append, List.map_map]; exact Nat.le_add_left _ _
  have h8 := letterSph_src_cost_sum_K 8 x
  rw [letterSphCapN_8, letterSphCapP_8, letterSphCapV_8, letterSphCapE_8] at h8
  wr_omega

/-! ## 5. Verification Proofs (`CellsOne`, `CellsInit`, `CellsFinish`, `letterSphCells`, `lhRunSphereCells`) -/

set_option maxHeartbeats 800000 in
public theorem lhRunSphereCellsOne_meets {w : ℕ} {p : Program} {fn pieceCellsP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphereCellsOne pieceCellsP))
    (hPC : Meets w p pieceCellsP ((lcPieceCellsSpec w).withCost fun x _ => lcPieceCellsCost x)) :
    Meets w p fn ((lhRunSphereCellsOneSpec w).withCost fun x _ =>
      lhRunSphCellsOneCost x.src) := by
  sep_enter x with hVal
  rcases x with ⟨⟨cells, fAs, fBs, srcCh⟩, ptS, side, mp, O0, capN, capP, capV, capE, q⟩
  obtain ⟨hO0ch, hfAL, hfBL, hchL, hfB, hchB, hcapN, hcapP, hcapV, hcapE,
    hSFits, hQFits, hpSrc, hpSide, hpMp, hpCur, hpQ, hw10⟩ := hVal
  dsimp only [lhRunSphCellsOneCost, LhRunSphSrcPtrs.Fits, LhRunSphQPtrs.Fits] at *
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

set_option maxHeartbeats 400000 in
public theorem lhRunSphCellsInit_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hfn : p.procs[fn]? = some lhRunSphCellsInit) :
    Meets w p fn ((lhRunSphCellsInitSpec w).withCost fun _ _ => lhRunSphCellsInitCost) := by
  sep_enter ⟨pSrcA, pSrcR0, pSrcR1, capN, capP, capV, capE⟩ with hA hR0 hR1 hFit
  dsimp only [lhRunSphCellsEdgePtr, lhRunSphCellsInitCost] at *
  sep_apply (show Assn.free hp 8 = Assn.list hp (List.replicate 8 0) by rfl)
  sep_apply (show Assn.free (hp + 12) 11 = Assn.list (hp + 12) (List.replicate 11 0) by rfl)
  generalize hr8 : List.replicate 8 0 = r8
  generalize hr11 : List.replicate 11 0 = r11
  have hr8L : r8.length = 8 := by rw [← hr8]; simp
  have hr11L : r11.length = 11 := by rw [← hr11]; simp
  iterate 30 sep_step
  subst_vars
  have h8 : ((((((((List.replicate 8 0).set 0 pSrcA).set 1 pSrcR1).set 2 pSrcA).set 3 pSrcR0).set 4
      pSrcA).set 5 pSrcR1).set 6 pSrcA).set 7 pSrcR0 =
      [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0] := rfl
  let a0 := hp + 23; let a1 := a0 + capN; let a2 := a1 + capN; let a3 := a2 + capN
  let a4 := a3 + capN; let a5 := a4 + 10 * capN; let a6 := a5 + capP
  let a7 := a6 + capN + 1; let a8 := a7 + capV; let a9 := a8 + capN + 1; let a10 := a9 + capE
  let l10 := (((((((((((List.replicate 11 0).set 0 a0).set 1 a1).set 2 a2).set 3 a3).set 4 a4).set
    5 a5).set 6 a6).set 7 a7).set 8 a8).set 9 a9).set 10 a10
  have h11 : l10 = (lhRunSphCellsQPtrs hp capN capP capV capE).words := by
    change [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] = _
    dsimp only [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, lhRunSphCellsQPtrs, LhRunSphQPtrs.words]
    simp only [List.cons.injEq, and_true, true_and]
    exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega, by wr_omega⟩
  sep_apply (show Assn.list hp _ = Assn.list hp [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0] by rw [h8])
  sep_apply (show Assn.list (hp + 12) l10 = Assn.list (hp + 12) (lhRunSphCellsQPtrs hp capN capP capV capE).words by rw [h11])
  sep_step
  dsimp only [lhRunSphCellsEdgePtr, lhRunSphCellsInitCost] at *; wr_omega

private lemma lhRunSphFin_sentinel (p capN n : ℕ) (yss : List (List ℕ)) (hn : yss.length = n)
    (hle : n ≤ capN) :
    Assn.list p ((lcOffsPref yss ++ List.replicate (capN + 1 - yss.length) 0).set n yss.flatten.length) =
      Assn.list p (csrListOffs yss) * Assn.list (p + (n + 1)) (List.replicate (capN - n) 0) := by
  subst hn; rw [lhRun_pad_set_sentinel yss hle, Assn.list_append]
  congr 2; rw [csrListOffs_eq_lcOffsPref, List.length_append, lcOffsPref_length, List.length_singleton]

private lemma lhRunSphFin_pad (p cap n : ℕ) (xs : List ℕ) (h : xs.length = n) :
    Assn.list p (xs ++ List.replicate (cap - n) 0) ≤ Assn.list p xs * Assn.block (p + n) (cap - n) := by
  rw [Assn.list_append, h]; gcongr; exact Assn.list_le_block List.length_replicate

private lemma lhRunSphFin_close (O : List (Cell × ℕ × ℕ × List ℕ))
    (mG hp capN capP capV capE : ℕ) (pSrcs : List ℕ) {q : LhRunSphQPtrs}
    (hq : q = lhRunSphCellsQPtrs hp capN capP capV capE) (hp8 : pSrcs.length = 8) :
    Assn.list hp pSrcs * Assn.list (hp + 8) (lhRunSphCurWords O) * Assn.list (hp + 12) q.words *
    Assn.list q.qFace (O.map (fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.face) ++ List.replicate (capN - O.length) 0) *
    Assn.list q.qNp (O.map (fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports.length) ++ List.replicate (capN - O.length) 0) *
    Assn.list q.qFA (O.map (fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.1) ++ List.replicate (capN - O.length) 0) *
    Assn.list q.qFB (O.map (fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.2.1) ++ List.replicate (capN - O.length) 0) *
    Assn.list q.qCh ((O.map (fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.2.2)).flatten ++
      List.replicate (10 * capN - (O.map (fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.2.2)).flatten.length) 0) *
    Assn.list q.qPF ((O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports).flatten ++
      List.replicate (capP - (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports).flatten.length) 0) *
    Assn.list q.qPO (csrListOffs (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports)) *
    Assn.list (q.qPO + (O.length + 1)) (List.replicate (capN - O.length) 0) *
    Assn.list q.qVF ((O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts).flatten ++
      List.replicate (capV - (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts).flatten.length) 0) *
    Assn.list q.qVO (csrListOffs (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts)) *
    Assn.list (q.qVO + (O.length + 1)) (List.replicate (capN - O.length) 0) *
    Assn.list q.qEF ((O.map Prod.fst).map Cell.edges).flatten *
    Assn.free (q.qEF + (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).flatten.length)
      (capE - (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).flatten.length) *
    Assn.list q.qEO (csrListOffs ((O.map Prod.fst).map Cell.edges)) *
    Assn.list (q.qEO + (O.length + 1)) (List.replicate (capN - O.length) 0) *
    Assn.list (q.qEO + capN + 1) (lcEdgeCellTabDet (O.map Prod.fst) mG) ≤
    lhRunSphCellsKeepAssn O mG hp capN capP capV capE *
      lhRunSphCellsPadAssn O hp capN capP capV capE * Assn.gc := by
  have hEs : (O.map Prod.fst).map Cell.edges = O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges := by
    rw [List.map_map]; rfl
  have hEptr : q.qEO + capN + 1 = lhRunSphCellsEdgePtr hp capN capP capV capE := by
    subst hq; simp only [lhRunSphCellsQPtrs, lhRunSphCellsEdgePtr]; wr_omega
  have hfst : (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1) = O.map Prod.fst := rfl
  have hhead : Assn.block hp 8 * Assn.block (hp + 8) 4 * Assn.block (hp + 12) 11 = Assn.block hp 23 := by
    rw [lhRunSph_block_add_eq rfl, lhRunSph_block_add_eq (by wr_omega)]
  rw [hEs, hEptr]; unfold lhRunSphCellsKeepAssn lhRunSphCellsPadAssn; dsimp only
  simp only [List.map_map, Function.comp_def, hfst]; rw [← hq]
  sep_apply Assn.list_le_block (a := hp) (n := 8) hp8
  sep_apply Assn.list_le_block (a := hp + 8) (n := 4) (l := lhRunSphCurWords O) rfl
  sep_apply Assn.list_le_block (a := hp + 12) (n := 11) (l := q.words) rfl
  sep_apply hhead
  sep_apply lhRunSphFin_pad q.qFace capN O.length (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.face) (by simp)
  sep_apply lhRunSphFin_pad q.qNp capN O.length (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports.length) (by simp)
  sep_apply lhRunSphFin_pad q.qFA capN O.length (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.1) (by simp)
  sep_apply lhRunSphFin_pad q.qFB capN O.length (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.2.1) (by simp)
  sep_apply lhRunSphFin_pad q.qCh (10 * capN) _ (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.2.2).flatten rfl
  sep_apply lhRunSphFin_pad q.qPF capP _ (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports).flatten rfl
  sep_apply lhRunSphFin_pad q.qVF capV _ (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts).flatten rfl
  sep_apply Assn.list_le_block (a := q.qPO + (O.length + 1)) (n := capN - O.length) List.length_replicate
  sep_apply Assn.list_le_block (a := q.qVO + (O.length + 1)) (n := capN - O.length) List.length_replicate
  sep_apply Assn.list_le_block (a := q.qEO + (O.length + 1)) (n := capN - O.length) List.length_replicate
  sep_apply Assn.free_le_block (q.qEF + (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).flatten.length)
    (capE - (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).flatten.length)
  sep_entail

set_option maxHeartbeats 1000000 in
public theorem lhRunSphCellsFinish_meets {w : ℕ} {p : Program} {fn edgeCellP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphCellsFinish edgeCellP))
    (hEC : Meets w p edgeCellP ((lcEdgeCellTabSpec w).withCost fun x _ =>
      lcEdgeCellTabCost (x.1.map Cell.edges).flatten.length x.1.length)) :
    Meets w p fn ((lhRunSphCellsFinishSpec w).withCost fun x _ => lhRunSphCellsFinCost x.O) := by
  sep_enter x with hp8 hN hP hV hE hch hfit hpOut hw1
  rcases x with ⟨O, capN, capP, capV, capE, mG, pSrcs⟩; dsimp only at *
  have hqPO : (lhRunSphCellsQPtrs hp capN capP capV capE).qPO = hp + 23 + 14 * capN + capP := rfl
  have hqVO : (lhRunSphCellsQPtrs hp capN capP capV capE).qVO = hp + 24 + 15 * capN + capP + capV := rfl
  have hqEF : (lhRunSphCellsQPtrs hp capN capP capV capE).qEF = hp + 25 + 16 * capN + capP + capV := rfl
  have hqEO : (lhRunSphCellsQPtrs hp capN capP capV capE).qEO = hp + 25 + 16 * capN + capP + capV + capE := rfl
  dsimp only [lhRunSphCellsSpace] at hfit
  dsimp only [LhRunSphQPtrs.words, lhRunSphCurWords, lhRunSphOutAssn]
  iterate 8 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *; subst_vars
  have hLP : (lcOffsPref (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports) ++
      List.replicate (capN + 1 - (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports).length) 0).length = capN + 1 := by
    simp [lcOffsPref_length]; wr_omega
  have hLV : (lcOffsPref (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts) ++
      List.replicate (capN + 1 - (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts).length) 0).length = capN + 1 := by
    simp [lcOffsPref_length]; wr_omega
  have hLE : (lcOffsPref (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges) ++
      List.replicate (capN + 1 - (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).length) 0).length = capN + 1 := by
    simp [lcOffsPref_length]; wr_omega
  iterate 3 sep_step
  sep_apply lhRunSphFin_sentinel (lhRunSphCellsQPtrs hp capN capP capV capE).qPO capN O.length
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports) (by simp) hN
  sep_apply lhRunSphFin_sentinel (lhRunSphCellsQPtrs hp capN capP capV capE).qVO capN O.length
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts) (by simp) hN
  sep_apply lhRunSphFin_sentinel (lhRunSphCellsQPtrs hp capN capP capV capE).qEO capN O.length
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges) (by simp) hN
  sep_apply lhRunSph_list_pad_split (lhRunSphCellsQPtrs hp capN capP capV capE).qEF
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).flatten capE
  have hEs : (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges) = (O.map Prod.fst).map Cell.edges := by
    rw [List.map_map]; rfl
  sep_apply (show Assn.list (lhRunSphCellsQPtrs hp capN capP capV capE).qEF
      (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).flatten =
      Assn.list (lhRunSphCellsQPtrs hp capN capP capV capE).qEF ((O.map Prod.fst).map Cell.edges).flatten by rw [hEs])
  sep_apply (show Assn.list (lhRunSphCellsQPtrs hp capN capP capV capE).qEO
      (csrListOffs (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges)) =
      Assn.list (lhRunSphCellsQPtrs hp capN capP capV capE).qEO (csrListOffs ((O.map Prod.fst).map Cell.edges)) by rw [hEs])
  have hcl : (O.map Prod.fst).length = O.length := List.length_map _
  sep_step from ((O.map Prod.fst), mG)
  sep_apply (show Assn.free pOut 4 = Assn.list pOut (List.replicate 4 0) by rfl)
  iterate 4 sep_step
  rw [show ∀ a b c d : ℕ, ((((List.replicate 4 0).set 0 a).set 1 b).set 2 c).set 3 d =
    [a, b, c, d] from fun _ _ _ _ => rfl]
  sep_apply (show Assn.list pOut [_, _, _, _] = Assn.list pOut (lhRunSphCurWords O) from rfl)
  sep_apply (show Assn.list (hp + 8) [_, _, _, _] = Assn.list (hp + 8) (lhRunSphCurWords O) from rfl)
  sep_apply (show Assn.list (hp + 12) [_, _, _, _, _, _, _, _, _, _, _] =
    Assn.list (hp + 12) (lhRunSphCellsQPtrs hp capN capP capV capE).words from rfl)
  sep_apply lhRunSphFin_close O mG hp capN capP capV capE pSrcs rfl hp8
  sep_step
  · dsimp only [lhRunSphCellsFinCost]; simp only [List.length_map]; wr_omega
  · dsimp only [lhRunSphCellsSpace]; wr_omega
  · rw [show (lhRunSphCellsQPtrs hp capN capP capV capE).qEO + capN + 1 + mG - hp =
        lhRunSphCellsSpace capN capP capV capE mG by dsimp only [lhRunSphCellsSpace]; wr_omega]
    rw [List.map_map] at hP hV hE
    exact lhRunSphCells_keep_pad_le O mG hp capN capP capV capE hch hN hP hV hE

private def letterSphCellsSrcOne (pSrc : ℕ) (s : LhRunSphSrcCells) (pt : LhRunSphSrcPtrs) : Assn :=
  Assn.list pSrc (pt.words s.cells.length) * lhRunSphSrcAssn s pt

private def letterSphCellsSrcs (x : LhRunSphCellsInput) (pSrcA pSrcR0 pSrcR1 : ℕ) : Assn :=
  letterSphCellsSrcOne pSrcA x.srcA x.ptA * letterSphCellsSrcOne pSrcR0 x.srcR0 x.ptR0 *
    letterSphCellsSrcOne pSrcR1 x.srcR1 x.ptR1

private def letterSphCellsSrcRest (x : LhRunSphCellsInput) (pSrcA pSrcR0 pSrcR1 i : ℕ) : Assn :=
  if i % 2 = 0 then letterSphCellsSrcOne pSrcR0 x.srcR0 x.ptR0 * letterSphCellsSrcOne pSrcR1 x.srcR1 x.ptR1
  else if i % 4 = 1 then letterSphCellsSrcOne pSrcA x.srcA x.ptA * letterSphCellsSrcOne pSrcR0 x.srcR0 x.ptR0
  else letterSphCellsSrcOne pSrcA x.srcA x.ptA * letterSphCellsSrcOne pSrcR1 x.srcR1 x.ptR1

private lemma letterSphCellsSrcs_split (x : LhRunSphCellsInput) (pSrcA pSrcR0 pSrcR1 i : ℕ) :
    letterSphCellsSrcs x pSrcA pSrcR0 pSrcR1 =
      Assn.list (lhRunSphPtrAt pSrcA pSrcR0 pSrcR1 i) ((lhRunSphPtAt x i).words (lhRunSphSrcAt x i).cells.length) *
        lhRunSphSrcAssn (lhRunSphSrcAt x i) (lhRunSphPtAt x i) *
        letterSphCellsSrcRest x pSrcA pSrcR0 pSrcR1 i := by
  unfold letterSphCellsSrcs letterSphCellsSrcRest lhRunSphPtrAt lhRunSphPtAt lhRunSphSrcAt
  split_ifs <;> (unfold letterSphCellsSrcOne; ac_rfl)

private lemma letterSphPtrAt_eq (pSrcA pSrcR0 pSrcR1 i : ℕ) (hi : i < 8)
    (h : i < [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0].length) :
    [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0][i]'h =
      lhRunSphPtrAt pSrcA pSrcR0 pSrcR1 i := by
  unfold lhRunSphPtrAt; interval_cases i <;> rfl

private def letterSphCellsArrRest (x : LhRunSphCellsInput) (i : ℕ) : Assn :=
  lhRunListArrAssn (x.sidePtrs.take i) (x.sides.take i) *
    lhRunListArrAssn (x.sidePtrs.drop (i + 1)) (x.sides.drop (i + 1)) *
    lhRunListArrAssn (x.mpPtrs.take i) (x.mps.take i) *
    lhRunListArrAssn (x.mpPtrs.drop (i + 1)) (x.mps.drop (i + 1))

private lemma letterSphCellsArrs_split (x : LhRunSphCellsInput) (i K : ℕ) (hi : i < K)
    (hSP : x.sidePtrs.length = K) (hMP : x.mpPtrs.length = K) (hS : x.sides.length = K)
    (hM : x.mps.length = K) :
    lhRunListArrAssn x.sidePtrs x.sides * lhRunListArrAssn x.mpPtrs x.mps =
      Assn.list (x.sidePtrs.getD i 0) (x.sides.getD i []) *
        Assn.list (x.mpPtrs.getD i 0) (x.mps.getD i []) * letterSphCellsArrRest x i := by
  rw [lhRunListArrAssn_split x.sidePtrs x.sides i (by wr_omega) (by wr_omega),
    lhRunListArrAssn_split x.mpPtrs x.mps i (by wr_omega) (by wr_omega),
    ← List.getD_eq_getElem x.sides [] (by wr_omega), ← List.getD_eq_getElem x.mps [] (by wr_omega)]
  unfold letterSphCellsArrRest; ac_rfl

private lemma letterSph_sum_succ_le (x : LhRunSphCellsInput) (g : LhRunSphSrcCells → ℕ)
    (i K : ℕ) (hi : i < K) :
    ((List.range i).map fun j => g (lhRunSphSrcAt x j)).sum + g (lhRunSphSrcAt x i) ≤
      ((List.range K).map fun j => g (lhRunSphSrcAt x j)).sum := by
  have h := lhRunSph_sum_range_mono (f := fun j => g (lhRunSphSrcAt x j)) (show i + 1 ≤ K by wr_omega)
  rw [List.range_succ] at h
  simpa only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] using h

private lemma letterSph_cost_step (x : LhRunSphCellsInput) (i K : ℕ) (hi : i < K) :
    ((List.range (K - i)).map fun j => lhRunSphCellsOneCost (lhRunSphSrcAt x (i + j))).sum =
      lhRunSphCellsOneCost (lhRunSphSrcAt x i) +
        ((List.range (K - (i + 1))).map fun j =>
          lhRunSphCellsOneCost (lhRunSphSrcAt x (i + 1 + j))).sum := by
  rw [show K - i = K - (i + 1) + 1 by wr_omega, List.range_succ_eq_map, List.map_cons,
    List.sum_cons, List.map_map]
  congr 1; apply congrArg List.sum; apply List.map_congr_left
  intro j _; simp only [Function.comp_apply]; rw [show i + (j + 1) = i + 1 + j by wr_omega]

private lemma letterSphCells_oneValid {w K : ℕ} {x : LhRunSphCellsInput}
    {pSrcA pSrcR0 pSrcR1 pSides pLifted hp pOut : ℕ}
    (hV : LetterSphCellsValid w K x pSrcA pSrcR0 pSrcR1 pSides pLifted hp pOut) (i : ℕ)
    (hi : i < K) :
    LhRunSphCellsOneValid w
      ⟨lhRunSphSrcAt x i, lhRunSphPtAt x i, x.sides.getD i [], x.mps.getD i [],
        lhRunSphCellsRecsPref x i, letterSphCapN K x, letterSphCapP K x, letterSphCapV K x,
        letterSphCapE K x, lhRunSphCellsQPtrs hp (letterSphCapN K x) (letterSphCapP K x)
          (letterSphCapV K x) (letterSphCapE K x)⟩
      (lhRunSphPtrAt pSrcA pSrcR0 pSrcR1 i) (x.sidePtrs.getD i 0) (x.mpPtrs.getD i 0)
      (hp + 8) (hp + 12) := by
  obtain ⟨hK8, hSP, hMP, hS, hM, hfA, hfB, hchB, hFitsA, hFitsR0, hFitsR1, hpSrcA, hpSrcR0,
    hpSrcR1, hpSides, hpLifted, hSideFit, hMpFit, hhpFit, hpOut, hw10⟩ := hV
  have hN := letterSph_sum_succ_le x (fun s => s.cells.length) i K hi
  have hP := letterSph_sum_succ_le x (fun s => (s.cells.map Cell.ports).flatten.length) i K hi
  have hVs := letterSph_sum_succ_le x (fun s => (s.cells.map Cell.verts).flatten.length) i K hi
  have hEs := letterSph_sum_succ_le x (fun s => (s.cells.map Cell.edges).flatten.length) i K hi
  have hON := lhRunSphCellsRecsPref_len_le x i
  have hOP := lhRunSphCellsRecsPref_flat_le x Cell.ports i
  have hOV := lhRunSphCellsRecsPref_flat_le x Cell.verts i
  have hOE := lhRunSphCellsRecsPref_flat_le x Cell.edges i
  unfold lhRunSphCellsSpace at hhpFit
  obtain ⟨hfAL, hfBL, hchL⟩ := hfA i hi
  refine ⟨lhRunSphCellsRecsPref_chords x i, hfAL, hfBL, hchL, hfB i hi, hchB i hi,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSideFit i hi, hMpFit i hi, by wr_omega, by wr_omega, hw10⟩
  · dsimp only; unfold letterSphCapN; wr_omega
  · dsimp only; unfold letterSphCapP; wr_omega
  · dsimp only; unfold letterSphCapV; wr_omega
  · dsimp only; unfold letterSphCapE; wr_omega
  · dsimp only; unfold lhRunSphPtAt lhRunSphSrcAt; split_ifs <;> assumption
  · dsimp only [LhRunSphQPtrs.Fits, lhRunSphCellsQPtrs]; wr_omega
  · unfold lhRunSphPtrAt; split_ifs <;> assumption

private lemma letterSphCells_recs_le (K : ℕ) (x : LhRunSphCellsInput) :
    (lhRunSphCellsRecsPref x K).length ≤ letterSphCapN K x ∧
      (((lhRunSphCellsRecsPref x K).map Prod.fst).map Cell.ports).flatten.length ≤ letterSphCapP K x ∧
      (((lhRunSphCellsRecsPref x K).map Prod.fst).map Cell.verts).flatten.length ≤ letterSphCapV K x ∧
      (((lhRunSphCellsRecsPref x K).map Prod.fst).map Cell.edges).flatten.length ≤ letterSphCapE K x := by
  simp only [List.map_map]
  unfold letterSphCapN letterSphCapP letterSphCapV letterSphCapE
  exact ⟨lhRunSphCellsRecsPref_len_le x K,
    by simpa [Function.comp_def] using lhRunSphCellsRecsPref_flat_le x Cell.ports K,
    by simpa [Function.comp_def] using lhRunSphCellsRecsPref_flat_le x Cell.verts K,
    by simpa [Function.comp_def] using lhRunSphCellsRecsPref_flat_le x Cell.edges K⟩

set_option maxHeartbeats 2000000 in
/-- **Unified verification of `letterSphCells`** for any `K ≤ 8` (`K = 4` crosscap, `K = 8` handle). -/
public theorem letterSphCells_meets {w : ℕ} {p : Program} {fn initP cellsOneP finishP : ℕ}
    (hfn : p.procs[fn]? = some (letterSphCells initP cellsOneP finishP))
    (hI : Meets w p initP ((lhRunSphCellsInitSpec w).withCost fun _ _ => lhRunSphCellsInitCost))
    (hO : Meets w p cellsOneP ((lhRunSphereCellsOneSpec w).withCost fun x _ =>
      lhRunSphCellsOneCost x.src))
    (hF : Meets w p finishP ((lhRunSphCellsFinishSpec w).withCost fun x _ =>
      lhRunSphCellsFinCost x.O)) :
    Meets w p fn ((letterSphCellsSpec w).withCost fun y _ => letterSphCellsCost y.1 y.2) := by
  sep_enter ⟨K, x⟩ with hV
  have hV' := hV
  obtain ⟨hK8, hSP, hMP, hS, hM, -, -, -, -, -, -, hpSrcA, hpSrcR0, hpSrcR1, hpSides, hpLifted,
    -, -, hhpFit, hpOut, hw10⟩ := hV'
  have hEP : lhRunSphCellsEdgePtr hp (letterSphCapN K x) (letterSphCapP K x) (letterSphCapV K x)
      (letterSphCapE K x) < 2 ^ w := by
    unfold lhRunSphCellsSpace at hhpFit; unfold lhRunSphCellsEdgePtr; wr_omega
  have hhp23 : hp + 23 < 2 ^ w := by unfold lhRunSphCellsSpace at hhpFit; wr_omega
  sep_apply lhRunSph_free_split_cells hp (letterSphCapN K x) (letterSphCapP K x)
    (letterSphCapV K x) (letterSphCapE K x) x.mG x.rem
  have hSrcsEq : Assn.list pSrcA (x.ptA.words x.srcA.cells.length) *
      Assn.list pSrcR0 (x.ptR0.words x.srcR0.cells.length) *
      Assn.list pSrcR1 (x.ptR1.words x.srcR1.cells.length) * lhRunSphSrcAssn x.srcA x.ptA *
      lhRunSphSrcAssn x.srcR0 x.ptR0 * lhRunSphSrcAssn x.srcR1 x.ptR1 =
      letterSphCellsSrcs x pSrcA pSrcR0 pSrcR1 := by
    unfold letterSphCellsSrcs letterSphCellsSrcOne; ac_rfl
  sep_apply hSrcsEq
  sep_step from (pSrcA, pSrcR0, pSrcR1, letterSphCapN K x, letterSphCapP K x, letterSphCapV K x,
    letterSphCapE K x)
  sep_apply (show Assn.free (hp + 8) 4 = Assn.list (hp + 8) (lhRunSphCurWords (lhRunSphCellsRecsPref x 0)) from rfl)
  sep_apply (show lhRunSphOutAssn [] (letterSphCapN K x) (letterSphCapP K x) (letterSphCapV K x)
      (letterSphCapE K x) (lhRunSphCellsQPtrs hp (letterSphCapN K x) (letterSphCapP K x)
        (letterSphCapV K x) (letterSphCapE K x)) =
      lhRunSphOutAssn (lhRunSphCellsRecsPref x 0) (letterSphCapN K x) (letterSphCapP K x)
        (letterSphCapV K x) (letterSphCapE K x) (lhRunSphCellsQPtrs hp (letterSphCapN K x)
          (letterSphCapP K x) (letterSphCapV K x) (letterSphCapE K x)) from rfl)
  subst hqEdgeCell
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[K, pSrcA, pSrcR0, pSrcR1, pSides, pLifted, letterSphCapN K x, letterSphCapP K x,
      letterSphCapV K x, letterSphCapE K x, x.mG, hp, pOut,
      lhRunSphCellsEdgePtr hp (letterSphCapN K x) (letterSphCapP K x) (letterSphCapV K x)
        (letterSphCapE K x), i, st.1, st.2.1, st.2.2.1, st.2.2.2, 0],
     i ≤ K,
     ((List.range (K - i)).map fun j => lhRunSphCellsOneCost (lhRunSphSrcAt x (i + j))).sum +
       60 * (K - i) + lhRunSphCellsFinCost (lhRunSphCellsRecsPref x K) + 60,
     [letterSphCellsSrcs x pSrcA pSrcR0 pSrcR1, Assn.list pSides x.sidePtrs,
      lhRunListArrAssn x.sidePtrs x.sides, Assn.list pLifted x.mpPtrs,
      lhRunListArrAssn x.mpPtrs x.mps,
      Assn.list (hp + 8) (lhRunSphCurWords (lhRunSphCellsRecsPref x i)),
      lhRunSphOutAssn (lhRunSphCellsRecsPref x i) (letterSphCapN K x) (letterSphCapP K x)
        (letterSphCapV K x) (letterSphCapE K x) (lhRunSphCellsQPtrs hp (letterSphCapN K x)
          (letterSphCapP K x) (letterSphCapV K x) (letterSphCapE K x)),
      Assn.free (lhRunSphCellsEdgePtr hp (letterSphCapN K x) (letterSphCapP K x)
        (letterSphCapV K x) (letterSphCapE K x)) x.mG,
      Assn.free (hp + lhRunSphCellsSpace (letterSphCapN K x) (letterSphCapP K x)
        (letterSphCapV K x) (letterSphCapE K x) x.mG) x.rem,
      Assn.free pOut 4, Assn.list hp [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0],
      Assn.list (hp + 12) (lhRunSphCellsQPtrs hp (letterSphCapN K x) (letterSphCapP K x)
        (letterSphCapV K x) (letterSphCapE K x)).words]⟩) with ⟨s0, ps0, pm0, d00⟩
  · have hiK : i < K := by wr_omega
    have hi8 : i < 8 := by wr_omega
    iterate 3 sep_step
    rw [letterSphPtrAt_eq pSrcA pSrcR0 pSrcR1 i hi8] at hs
    rw [← List.getD_eq_getElem x.sidePtrs 0 (by wr_omega)] at hpSide
    rw [← List.getD_eq_getElem x.mpPtrs 0 (by wr_omega)] at hpMp
    subst hs hpSide hpMp
    sep_apply letterSphCellsSrcs_split x pSrcA pSrcR0 pSrcR1 i
    sep_apply letterSphCellsArrs_split x i K hiK hSP hMP hS hM
    have hOV := letterSphCells_oneValid hV i hiK
    sep_step from (⟨lhRunSphSrcAt x i, lhRunSphPtAt x i, x.sides.getD i [], x.mps.getD i [],
        lhRunSphCellsRecsPref x i, letterSphCapN K x, letterSphCapP K x, letterSphCapV K x,
        letterSphCapE K x, lhRunSphCellsQPtrs hp (letterSphCapN K x) (letterSphCapP K x)
          (letterSphCapV K x) (letterSphCapE K x)⟩ : LhRunSphCellsOneInput)
    rw [letterSphCellsSrcs_split x pSrcA pSrcR0 pSrcR1 i,
      letterSphCellsArrs_split x i K hiK hSP hMP hS hM]
    sep_entail
    rw [letterSph_cost_step x i K hiK]; push_cast; wr_omega
  · have hEP' : lhRunSphCellsEdgePtr hp (letterSphCapN K x) (letterSphCapP K x) (letterSphCapV K x)
        (letterSphCapE K x) = (lhRunSphCellsQPtrs hp (letterSphCapN K x) (letterSphCapP K x)
          (letterSphCapV K x) (letterSphCapE K x)).qEO + letterSphCapN K x + 1 := by
      simp only [lhRunSphCellsEdgePtr, lhRunSphCellsQPtrs]; wr_omega
    rw [hEP']
    obtain ⟨hN, hP, hVs, hE⟩ := letterSphCells_recs_le K x
    have hch := lhRunSphCellsRecsPref_chords x K
    sep_step from (⟨lhRunSphCellsRecsPref x K, letterSphCapN K x, letterSphCapP K x,
      letterSphCapV K x, letterSphCapE K x, x.mG,
      [pSrcA, pSrcR1, pSrcA, pSrcR0, pSrcA, pSrcR1, pSrcA, pSrcR0]⟩ : LhRunSphCellsFinInput)
    sep_apply hSrcsEq.symm
    sep_step
  · have hc := letterSph_src_cost_sum_K K x
    obtain ⟨hN, -, -, hE⟩ := letterSphCells_recs_le K x
    simp only [Nat.sub_zero, Nat.zero_add] at hc ⊢
    dsimp only [lhRunSphCellsFinCost, lcEdgeCellTabCost, lhRunSphCellsInitCost, letterSphCellsCost]
    wr_omega

/-- Verification of the 8-piece handle wrapper `lhRunSphereCells` via `letterSphCells_meets`. -/
public theorem lhRunSphereCells_meets {w : ℕ} {p : Program} {fn letterCellsP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphereCells letterCellsP))
    (hC : Meets w p letterCellsP ((letterSphCellsSpec w).withCost fun y _ =>
      letterSphCellsCost y.1 y.2)) :
    Meets w p fn ((lhRunSphereCellsSpec w).withCost fun x _ => lhRunSphCellsCost x) := by
  sep_enter x with hV
  have hN8 := letterSphCapN_8 x; have hP8 := letterSphCapP_8 x
  have hV8 := letterSphCapV_8 x; have hE8 := letterSphCapE_8 x
  have hVal8 : LetterSphCellsValid w 8 x pSrcA pSrcR0 pSrcR1 pSides pLifted hp pOut :=
    ⟨le_rfl, hV.hSP8, hV.hMP8, hV.hS8, hV.hM8, hV.hfA, hV.hfB, hV.hchB,
     hV.hFitsA, hV.hFitsR0, hV.hFitsR1, hV.hpSrcA, hV.hpSrcR0, hV.hpSrcR1,
     hV.hpSides, hV.hpLifted, hV.hSideFit, hV.hMpFit,
     by rw [hN8, hP8, hV8, hE8]; exact hV.hhpFit, hV.hpOut, hV.hw10⟩
  have hw8 : 8 < 2 ^ w := by have := hV.hw10; wr_omega
  sep_apply (show Assn.free hp (lhRunSphCellsSpace (lhRunSphCapN x) (lhRunSphCapP x)
      (lhRunSphCapV x) (lhRunSphCapE x) x.mG + x.rem) =
    Assn.free hp (lhRunSphCellsSpace (letterSphCapN 8 x) (letterSphCapP 8 x)
      (letterSphCapV 8 x) (letterSphCapE 8 x) x.mG + x.rem) by rw [hN8, hP8, hV8, hE8])
  sep_step from ((8, x) : ℕ × LhRunSphCellsInput)
  sep_step
  · dsimp only [letterSphCellsCost, lhRunSphCellsCost]; rw [hN8, hP8, hV8, hE8]; wr_omega
  · rw [← hN8, ← hP8, ← hV8, ← hE8]; exact hret
  · rw [← hN8, ← hP8, ← hV8, ← hE8, hret]; exact h_1

end MinorDecomp
