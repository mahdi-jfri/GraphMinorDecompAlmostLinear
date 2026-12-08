/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesPair
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesLeafSpecs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePaste
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: The Eight Chord Pieces, Program and Spec (`lhRunChordEight`)

A handle band has eight chord pieces (`letterHandleSphereDet`): the four pieces `W1`, …, `W4`
of the refined annulus, and the pieces `S1 φ`, `S2 φ` of the refined rectangle of family `φ`.
They come in four pairs that share a map, a flag, a face and a direction: `(W1, W2)`,
`(W3, W4)`, `(S1 0, S2 0)` and `(S1 1, S2 1)`. The procedure `lhRunChordEight` reads the flag
`fa` and the lengths of the faces from the summary of the boundaries, the flags `f_rect` and the
corners from the descriptors of the rectangles, and builds the four pairs (`lhRunChordPair`).

It writes the 48 descriptor words of the chords at `pOut`, in the order `W1, W2, W3, W4, S1 0,
S2 0, S1 1, S2 1`. It writes the glue flags and the pointers of the pieces, sides and `otn`
tables at `pOut + 48`, `pOut + 56`, `pOut + 64`, `pOut + 72`, in the order of the cycle
`W1, S1 1, W4, S1 0, W3, S2 1, W2, S2 0` (`letterHandlePieceList`).

The data of the eight chords is `LhRunChordEightData`: the graph, the annulus, the two
rectangles, the boundaries and gaps `sp`, and the eight paths. The spec takes them as variables, so
that the proof never unfolds the run data. The pure facts are `LhRunChordEightData.Ok`: each
chord meets `LhRunChordOneOk`, and its piece is the piece of `sp`.

The proof is `lhRunChordEight_meets` (`Nest/BandAlgoLetterHandleRunSphereChordPiecesEight.lean`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. The chords -/

/-- Pointers that are all `0`, for a chord without its tables. -/
def lhRunRefOnePtrsZero : LhRunRefOnePtrs := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The data of the eight chords of a handle band: the graph, the map and the cells of the
annulus, the two rectangles, the boundaries and gaps `sp`, and the paths of the chords. -/
structure LhRunChordEightData where
  G : Graph
  MA : NodeMap
  cellsA : List Cell
  rc : Fin 2 → LetterCrossRectDet
  sp : LetterHandleSphereDet
  P : ℕ → Path

namespace LhRunChordEightData

/-- Chord `k` without pointers, in the order `W1, W2, W3, W4, S1 0, S2 0, S1 1, S2 1`. The
chords `W` close along the rotated hole `Ωc` from the flag `fa` of the annulus; the chords of
rectangle `φ` close along the gap `Λ φ` from its flag `f_rect`, and glue backwards. -/
def chord (d : LhRunChordEightData) : ℕ → LhRunChordOneIn
  | 0 => ⟨d.G, d.MA, d.cellsA, lhRunRefOnePtrsZero, d.P 0, 0, 0, d.sp.fa, d.sp.Ωc,
      (d.rc 0).xR, false⟩
  | 1 => ⟨d.G, d.MA, d.cellsA, lhRunRefOnePtrsZero, d.P 1, 0, 0, d.sp.fa, d.sp.Ωc,
      (d.rc 1).xR, false⟩
  | 2 => ⟨d.G, d.MA, d.cellsA, lhRunRefOnePtrsZero, d.P 2, 0, 0, d.sp.fa, d.sp.Ωc,
      (d.rc 0).y1, false⟩
  | 3 => ⟨d.G, d.MA, d.cellsA, lhRunRefOnePtrsZero, d.P 3, 0, 0, d.sp.fa, d.sp.Ωc,
      (d.rc 1).y1, false⟩
  | 4 => ⟨d.G, (d.rc 0).M_rect, (d.rc 0).rectCells, lhRunRefOnePtrsZero, d.P 4, 0, 0,
      (d.rc 0).f_rect, d.sp.Λ 0, (d.rc 0).x1, true⟩
  | 5 => ⟨d.G, (d.rc 0).M_rect, (d.rc 0).rectCells, lhRunRefOnePtrsZero, d.P 5, 0, 0,
      (d.rc 0).f_rect, d.sp.Λ 0, (d.rc 0).yR, true⟩
  | 6 => ⟨d.G, (d.rc 1).M_rect, (d.rc 1).rectCells, lhRunRefOnePtrsZero, d.P 6, 0, 0,
      (d.rc 1).f_rect, d.sp.Λ 1, (d.rc 1).x1, true⟩
  | _ => ⟨d.G, (d.rc 1).M_rect, (d.rc 1).rectCells, lhRunRefOnePtrsZero, d.P 7, 0, 0,
      (d.rc 1).f_rect, d.sp.Λ 1, (d.rc 1).yR, true⟩

/-- The pieces of `sp` in the order of `chord`. -/
def pcs (d : LhRunChordEightData) : List LetterCrossChordDet :=
  [d.sp.W1, d.sp.W2, d.sp.W3, d.sp.W4, d.sp.S1 0, d.sp.S2 0, d.sp.S1 1, d.sp.S2 1]

/-- **The pure facts of the eight chords**: each chord meets `LhRunChordOneOk`, and its piece is
the piece of `sp`. -/
def Ok (d : LhRunChordEightData) (w : ℕ) : Prop :=
  ∀ k < 8, LhRunChordOneOk w (d.chord k) ∧ (d.chord k).pc = d.pcs.getD k d.sp.W1

/-- Heap words of chord `k`. -/
def S (d : LhRunChordEightData) (k : ℕ) : ℕ := lhRunChordOneSpace (d.chord k)

/-- Time bound of chord `k`. -/
def C (d : LhRunChordEightData) (k : ℕ) : ℕ := lhRunChordOneCost (d.chord k)

/-- Heap words of the eight chords. -/
def space (d : LhRunChordEightData) : ℕ :=
  (d.S 0 + d.S 1) + (d.S 2 + d.S 3) + (d.S 4 + d.S 5) + (d.S 6 + d.S 7)

/-- Time bound of `lhRunChordEight`. -/
def cost (d : LhRunChordEightData) : ℕ :=
  (d.C 0 + d.C 1 + 100) + (d.C 2 + d.C 3 + 100) + (d.C 4 + d.C 5 + 100) +
    (d.C 6 + d.C 7 + 100) + 400

/-- Where chord `k` starts on the heap, when the first starts at `hp`. -/
def addr (d : LhRunChordEightData) (hp : ℕ) : ℕ → ℕ
  | 0 => hp
  | 1 => hp + d.S 0
  | 2 => hp + (d.S 0 + d.S 1)
  | 3 => hp + (d.S 0 + d.S 1) + d.S 2
  | 4 => hp + (d.S 0 + d.S 1) + (d.S 2 + d.S 3)
  | 5 => hp + (d.S 0 + d.S 1) + (d.S 2 + d.S 3) + d.S 4
  | 6 => hp + (d.S 0 + d.S 1) + (d.S 2 + d.S 3) + (d.S 4 + d.S 5)
  | _ => hp + (d.S 0 + d.S 1) + (d.S 2 + d.S 3) + (d.S 4 + d.S 5) + d.S 6

/-- The pointers of the flag and node lists of chord `k`. -/
def ptr (d : LhRunChordEightData) (hp k : ℕ) : LhRunChordPtrs :=
  lhRunChordOnePtrs (d.chord k) (d.addr hp k)

/-- Where the side list of chord `k` starts (`lhRunChordOneSide`). -/
def side (d : LhRunChordEightData) (hp k : ℕ) : ℕ :=
  lhRunChordOneSide (d.chord k) (d.addr hp k)

/-- The pointers of the eight pieces, in the order of the cycle `W1, S1 1, W4, S1 0, W3, S2 1,
W2, S2 0`. -/
def pieces (d : LhRunChordEightData) (hp : ℕ) : List ℕ :=
  [d.side hp 0 + 3 * (d.chord 0).M.F, d.side hp 6 + 3 * (d.chord 6).M.F,
   d.side hp 3 + 3 * (d.chord 3).M.F, d.side hp 4 + 3 * (d.chord 4).M.F,
   d.side hp 2 + 3 * (d.chord 2).M.F, d.side hp 7 + 3 * (d.chord 7).M.F,
   d.side hp 1 + 3 * (d.chord 1).M.F, d.side hp 5 + 3 * (d.chord 5).M.F]

/-- The pointers of the eight side lists, in the order of the cycle. -/
def sides (d : LhRunChordEightData) (hp : ℕ) : List ℕ :=
  [d.side hp 0, d.side hp 6, d.side hp 3, d.side hp 4,
   d.side hp 2, d.side hp 7, d.side hp 1, d.side hp 5]

/-- The pointers of the eight `otn` tables, in the order of the cycle. -/
def otns (d : LhRunChordEightData) (hp : ℕ) : List ℕ :=
  [d.side hp 0 + 2 * (d.chord 0).M.F, d.side hp 6 + 2 * (d.chord 6).M.F,
   d.side hp 3 + 2 * (d.chord 3).M.F, d.side hp 4 + 2 * (d.chord 4).M.F,
   d.side hp 2 + 2 * (d.chord 2).M.F, d.side hp 7 + 2 * (d.chord 7).M.F,
   d.side hp 1 + 2 * (d.chord 1).M.F, d.side hp 5 + 2 * (d.chord 5).M.F]

/-- The eight pastes of the pieces of `sp` (`letterHandlePastesDet`). -/
noncomputable def pastes (d : LhRunChordEightData) : List (ℕ × NodeMap × ℕ) :=
  letterHandlePastesDet d.rc d.sp.W1 d.sp.W2 d.sp.W3 d.sp.W4 d.sp.S1 d.sp.S2

/-- The pieces of `sp` in the order of the cycle (`letterHandlePieceList`). -/
def ring (d : LhRunChordEightData) : List LetterCrossChordDet :=
  letterHandlePieceList d.sp.W1 d.sp.W2 d.sp.W3 d.sp.W4 d.sp.S1 d.sp.S2

/-- The 48 descriptor words of the chords. -/
def desc (d : LhRunChordEightData) (hp : ℕ) : List ℕ :=
  (d.ptr hp 0).desc d.sp.W1 ++ (d.ptr hp 1).desc d.sp.W2 ++
  (d.ptr hp 2).desc d.sp.W3 ++ (d.ptr hp 3).desc d.sp.W4 ++
  (d.ptr hp 4).desc (d.sp.S1 0) ++ (d.ptr hp 5).desc (d.sp.S2 0) ++
  (d.ptr hp 6).desc (d.sp.S1 1) ++ (d.ptr hp 7).desc (d.sp.S2 1)

/-- The tables of the eight chords on the heap: their flag and node lists, and their pieces,
sides and `otn` tables in the order of the cycle. -/
noncomputable def out (d : LhRunChordEightData) (hp : ℕ) : Assn :=
  lhRunChordTabs d.sp.W1 (d.ptr hp 0) * lhRunChordTabs d.sp.W2 (d.ptr hp 1) *
  lhRunChordTabs d.sp.W3 (d.ptr hp 2) * lhRunChordTabs d.sp.W4 (d.ptr hp 3) *
  lhRunChordTabs (d.sp.S1 0) (d.ptr hp 4) * lhRunChordTabs (d.sp.S2 0) (d.ptr hp 5) *
  lhRunChordTabs (d.sp.S1 1) (d.ptr hp 6) * lhRunChordTabs (d.sp.S2 1) (d.ptr hp 7) *
  lhRunPieceMapsAssn (d.pieces hp) d.pastes *
  lhRunListArrAssn (d.sides hp) (d.ring.map fun pc => pc.side) *
  lhRunListArrAssn (d.otns hp) (d.ring.map fun pc => pc.otn)

end LhRunChordEightData

/-- Each of the eight lists of four paths at the pointers `q` fits in a word. -/
def LhRunPaths4Fits (P0 P1 P2 P3 : Path) (q : List ℕ) (w : ℕ) : Prop :=
  q.getD 0 0 + P0.verts.length < 2 ^ w ∧ q.getD 1 0 + P0.edges.length < 2 ^ w ∧
  q.getD 2 0 + P1.verts.length < 2 ^ w ∧ q.getD 3 0 + P1.edges.length < 2 ^ w ∧
  q.getD 4 0 + P2.verts.length < 2 ^ w ∧ q.getD 5 0 + P2.edges.length < 2 ^ w ∧
  q.getD 6 0 + P3.verts.length < 2 ^ w ∧ q.getD 7 0 + P3.edges.length < 2 ^ w

/-! ## 2. The procedure and its spec -/

/-- Input of `lhRunChordEight`: the data of the chords, the pointers of the rectangles and of
the refined maps, and the pointers `qW`, `qS` of the vertex and edge lists of the paths
`0, …, 3` and `4, …, 7`. -/
structure LhRunChordEightIn where
  d : LhRunChordEightData
  pRc0 : LhRunRectPtrs
  pRc1 : LhRunRectPtrs
  pRf : LhRunRefinePtrs
  qW : List ℕ
  qS : List ℕ

/-- The pair of chords `c`, `c'` with the table pointers `pt` and the path pointers. -/
def lhRunChordPairMk (c c' : LhRunChordOneIn) (pt : LhRunRefOnePtrs) (vA eA vB eB : ℕ) :
    LhRunChordPairIn :=
  ⟨c.G, c.M0, c.cells, pt, c.f, c.Ω, c.rev, c.P, vA, eA, c.corner, c'.P, vB, eB, c'.corner⟩

/-- Pair `j` of `lhRunChordEight`: the chords `2 j` and `2 j + 1`. -/
def LhRunChordEightIn.pairOf (x : LhRunChordEightIn) : ℕ → LhRunChordPairIn
  | 0 => lhRunChordPairMk (x.d.chord 0) (x.d.chord 1) x.pRf.ann
      (x.qW.getD 0 0) (x.qW.getD 1 0) (x.qW.getD 2 0) (x.qW.getD 3 0)
  | 1 => lhRunChordPairMk (x.d.chord 2) (x.d.chord 3) x.pRf.ann
      (x.qW.getD 4 0) (x.qW.getD 5 0) (x.qW.getD 6 0) (x.qW.getD 7 0)
  | 2 => lhRunChordPairMk (x.d.chord 4) (x.d.chord 5) x.pRf.recA
      (x.qS.getD 0 0) (x.qS.getD 1 0) (x.qS.getD 2 0) (x.qS.getD 3 0)
  | _ => lhRunChordPairMk (x.d.chord 6) (x.d.chord 7) x.pRf.recB
      (x.qS.getD 4 0) (x.qS.getD 5 0) (x.qS.getD 6 0) (x.qS.getD 7 0)

/-- **The eight chord pieces.** Fourteen loads, then four calls of `lhRunChordPair`. -/
wram_def lhRunChordEight (pairP : ℕ)
    (pAnnD, pRecAD, pRecBD, pRc0D, pRc1D, pMeta0, pOmC, pLam0, pLam1, pW12, pS12, pOut, hp) {
  fa := mem[pMeta0 + 11]
  nOm := mem[pMeta0 + 6]
  nL0 := mem[pMeta0 + 2]
  nL1 := mem[pMeta0 + 5]
  f0 := mem[pRc0D + 3]
  x1A := mem[pRc0D + 5]
  xRA := mem[pRc0D + 6]
  yRA := mem[pRc0D + 7]
  y1A := mem[pRc0D + 8]
  f1 := mem[pRc1D + 3]
  x1B := mem[pRc1D + 5]
  xRB := mem[pRc1D + 6]
  yRB := mem[pRc1D + 7]
  y1B := mem[pRc1D + 8]
  hp1 := pairP(pAnnD, fa, pOmC, nOm, pW12, xRA, xRB, 0, hp, pOut,
    pOut + 48, pOut + 56, pOut + 64, pOut + 72, pOut + 54, pOut + 62, pOut + 70, pOut + 78)
  hp2 := pairP(pAnnD, fa, pOmC, nOm, pW12 + 6, y1A, y1B, 0, hp1, pOut + 12,
    pOut + 52, pOut + 60, pOut + 68, pOut + 76, pOut + 50, pOut + 58, pOut + 66, pOut + 74)
  hp3 := pairP(pRecAD, f0, pLam0, nL0, pS12, x1A, yRA, 1, hp2, pOut + 24,
    pOut + 51, pOut + 59, pOut + 67, pOut + 75, pOut + 55, pOut + 63, pOut + 71, pOut + 79)
  ret := pairP(pRecBD, f1, pLam1, nL1, pS12 + 6, x1B, yRB, 1, hp3, pOut + 36,
    pOut + 49, pOut + 57, pOut + 65, pOut + 73, pOut + 53, pOut + 61, pOut + 69, pOut + 77)
  return ret
}

/-- The tables that `lhRunChordEight` reads and gives back: the three refined maps, the
descriptors of the rectangles, the summary of the boundaries, the faces, and the paths. -/
noncomputable def lhRunChordEightRO (x : LhRunChordEightIn)
    (pMeta0 pOmC pLam0 pLam1 pW12 pS12 : ℕ) : Assn :=
  lhRunRefOneTabs x.d.G x.d.MA x.d.cellsA x.pRf.ann *
  lhRunRefOneTabs x.d.G (x.d.rc 0).M_rect (x.d.rc 0).rectCells x.pRf.recA *
  lhRunRefOneTabs x.d.G (x.d.rc 1).M_rect (x.d.rc 1).rectCells x.pRf.recB *
  Assn.list x.pRc0.pDesc (x.pRc0.desc (x.d.rc 0)) *
  Assn.list x.pRc1.pDesc (x.pRc1.desc (x.d.rc 1)) *
  Assn.list pMeta0 (lhRunChordMeta0 x.d.sp) *
  Assn.list pOmC x.d.sp.Ωc * Assn.list pLam0 (x.d.sp.Λ 0) * Assn.list pLam1 (x.d.sp.Λ 1) *
  lhRunPaths4Assn (x.d.P 0) (x.d.P 1) (x.d.P 2) (x.d.P 3) x.qW *
  Assn.list pW12 (lhRunPaths4Meta (x.d.P 0) (x.d.P 1) (x.d.P 2) (x.d.P 3) x.qW) *
  lhRunPaths4Assn (x.d.P 4) (x.d.P 5) (x.d.P 6) (x.d.P 7) x.qS *
  Assn.list pS12 (lhRunPaths4Meta (x.d.P 4) (x.d.P 5) (x.d.P 6) (x.d.P 7) x.qS)

/-- Spec of `lhRunChordEight`. -/
def lhRunChordEightSpec (w : ℕ) : Spec LhRunChordEightIn where
  pre := fun x args =>
    ⨆ (pMeta0 : ℕ) (pOmC : ℕ) (pLam0 : ℕ) (pLam1 : ℕ) (pW12 : ℕ) (pS12 : ℕ) (pOut : ℕ)
      (hp : ℕ),
      ⌜args = [x.pRf.ann.pDesc, x.pRf.recA.pDesc, x.pRf.recB.pDesc, x.pRc0.pDesc, x.pRc1.pDesc,
          pMeta0, pOmC, pLam0, pLam1, pW12, pS12, pOut, hp] ∧
        x.d.Ok w ∧
        x.pRf.ann.Fits x.d.G x.d.MA x.d.cellsA w ∧
        x.pRf.recA.Fits x.d.G (x.d.rc 0).M_rect (x.d.rc 0).rectCells w ∧
        x.pRf.recB.Fits x.d.G (x.d.rc 1).M_rect (x.d.rc 1).rectCells w ∧
        x.pRc0.pDesc + 38 < 2 ^ w ∧ x.pRc1.pDesc + 38 < 2 ^ w ∧
        pMeta0 + 12 < 2 ^ w ∧ pOmC + x.d.sp.Ωc.length < 2 ^ w ∧
        pLam0 + (x.d.sp.Λ 0).length < 2 ^ w ∧ pLam1 + (x.d.sp.Λ 1).length < 2 ^ w ∧
        LhRunPaths4Fits (x.d.P 0) (x.d.P 1) (x.d.P 2) (x.d.P 3) x.qW w ∧
        LhRunPaths4Fits (x.d.P 4) (x.d.P 5) (x.d.P 6) (x.d.P 7) x.qS w ∧
        pW12 + 12 < 2 ^ w ∧ pS12 + 12 < 2 ^ w ∧ pOut + 80 < 2 ^ w ∧
        hp + x.d.space < 2 ^ w ∧ 128 < 2 ^ w⌝ *
      lhRunChordEightRO x pMeta0 pOmC pLam0 pLam1 pW12 pS12 *
      Assn.free pOut 80 *
      Assn.free hp x.d.space
  post := fun x args ret =>
    ⨆ (junk : Assn) (pMeta0 : ℕ) (pOmC : ℕ) (pLam0 : ℕ) (pLam1 : ℕ) (pW12 : ℕ) (pS12 : ℕ)
      (pOut : ℕ) (hp : ℕ),
      ⌜args = [x.pRf.ann.pDesc, x.pRf.recA.pDesc, x.pRf.recB.pDesc, x.pRc0.pDesc, x.pRc1.pDesc,
          pMeta0, pOmC, pLam0, pLam1, pW12, pS12, pOut, hp] ∧
        ret = hp + x.d.space ∧ x.d.out hp * junk ≤ Assn.block hp x.d.space⌝ *
      lhRunChordEightRO x pMeta0 pOmC pLam0 pLam1 pW12 pS12 *
      x.d.out hp * junk *
      Assn.list pOut (x.d.desc hp) *
      Assn.list (pOut + 48) (x.d.pastes.map fun pc => pc.2.2) *
      Assn.list (pOut + 56) (x.d.pieces hp) *
      Assn.list (pOut + 64) (x.d.sides hp) *
      Assn.list (pOut + 72) (x.d.otns hp)

end

end MinorDecomp
