/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesEightSpec
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: The Eight Chord Pieces Meet Their Spec (`lhRunChordEight_meets`)

The procedure `lhRunChordEight` (`Nest/BandAlgoLetterHandleRunSphereChordPiecesEightSpec.lean`)
builds the four pairs of chords with four calls of `lhRunChordPair`. Each call leaves the
tables, the descriptor words and the cells of its two chords (`lhRunChordPairPost`). The lemmas
of this file turn the words of the four pairs into the tables of the eight chords
(`LhRunChordEightData.fold`) and their four blocks into one block
(`LhRunChordEightData.out_block`). Only `lhRunChordEight_meets` is used later.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Facts for the proof -/

/-- The four cells that `lhRunChordOne` writes for chord `c` built from `hp`: its glue flag and
the pointers of its piece, side and `otn` table. -/
def lhRunChordOneCells (c : LhRunChordOneIn) (pc : LetterCrossChordDet) (hp a1 a2 a3 a4 : ℕ) :
    Assn :=
  (a1 ↦ lhGlueFlag pc c.corner c.rev) * (a2 ↦ lhRunChordOneSide c hp + 3 * c.M.F) *
  (a3 ↦ lhRunChordOneSide c hp) * (a4 ↦ lhRunChordOneSide c hp + 2 * c.M.F)

/-- The words that `lhRunChordPair` writes for the pair `y` built from `hp`. -/
def lhRunChordPairPost (y : LhRunChordPairIn) (hp pD a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) : Assn :=
  lhRunChordOneOut y.a y.a.pc hp *
  lhRunChordOneOut y.b y.b.pc (hp + lhRunChordOneSpace y.a) *
  Assn.list pD ((lhRunChordOnePtrs y.a hp).desc y.a.pc ++
    (lhRunChordOnePtrs y.b (hp + lhRunChordOneSpace y.a)).desc y.b.pc) *
  lhRunChordOneCells y.a y.a.pc hp a1 a2 a3 a4 *
  lhRunChordOneCells y.b y.b.pc (hp + lhRunChordOneSpace y.a) a5 a6 a7 a8

/-- The words of a pair, as the post of `lhRunChordPairSpec` gives them. -/
theorem lhRunChordPairPost_fold (y : LhRunChordPairIn) (hp pD a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) :
    lhRunChordOneOut y.a y.a.pc hp *
      lhRunChordOneOut y.b y.b.pc (hp + lhRunChordOneSpace y.a) *
      Assn.list pD ((lhRunChordOnePtrs y.a hp).desc y.a.pc ++
        (lhRunChordOnePtrs y.b (hp + lhRunChordOneSpace y.a)).desc y.b.pc) *
      (a1 ↦ lhGlueFlag y.a.pc y.a.corner y.a.rev) *
      (a2 ↦ lhRunChordOneSide y.a hp + 3 * y.a.M.F) *
      (a3 ↦ lhRunChordOneSide y.a hp) * (a4 ↦ lhRunChordOneSide y.a hp + 2 * y.a.M.F) *
      (a5 ↦ lhGlueFlag y.b.pc y.b.corner y.b.rev) *
      (a6 ↦ lhRunChordOneSide y.b (hp + lhRunChordOneSpace y.a) + 3 * y.b.M.F) *
      (a7 ↦ lhRunChordOneSide y.b (hp + lhRunChordOneSpace y.a)) *
      (a8 ↦ lhRunChordOneSide y.b (hp + lhRunChordOneSpace y.a) + 2 * y.b.M.F) =
    lhRunChordPairPost y hp pD a1 a2 a3 a4 a5 a6 a7 a8 := by
  simp only [lhRunChordPairPost, lhRunChordOneCells, mul_assoc]

/-- The words of chords `k` and `k'` of the data `d`, in the form of `lhRunChordPairPost`. -/
def LhRunChordEightData.pairPost (d : LhRunChordEightData)
    (hp k k' pD a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) : Assn :=
  lhRunChordOneOut (d.chord k) (d.chord k).pc (d.addr hp k) *
  lhRunChordOneOut (d.chord k') (d.chord k').pc (d.addr hp k') *
  Assn.list pD ((d.ptr hp k).desc (d.chord k).pc ++ (d.ptr hp k').desc (d.chord k').pc) *
  lhRunChordOneCells (d.chord k) (d.chord k).pc (d.addr hp k) a1 a2 a3 a4 *
  lhRunChordOneCells (d.chord k') (d.chord k').pc (d.addr hp k') a5 a6 a7 a8

section Pairs

variable (x : LhRunChordEightIn) (hp pOut : ℕ)

theorem lhRunChordEight_post0 :
    lhRunChordPairPost (x.pairOf 0) hp pOut (pOut + 48) (pOut + 56) (pOut + 64) (pOut + 72)
      (pOut + 54) (pOut + 62) (pOut + 70) (pOut + 78) =
    x.d.pairPost hp 0 1 pOut (pOut + 48) (pOut + 56) (pOut + 64) (pOut + 72)
      (pOut + 54) (pOut + 62) (pOut + 70) (pOut + 78) := rfl

theorem lhRunChordEight_post1 :
    lhRunChordPairPost (x.pairOf 1) (hp + lhRunChordPairSpace (x.pairOf 0)) (pOut + 12)
      (pOut + 52) (pOut + 60) (pOut + 68) (pOut + 76)
      (pOut + 50) (pOut + 58) (pOut + 66) (pOut + 74) =
    x.d.pairPost hp 2 3 (pOut + 12) (pOut + 52) (pOut + 60) (pOut + 68) (pOut + 76)
      (pOut + 50) (pOut + 58) (pOut + 66) (pOut + 74) := rfl

theorem lhRunChordEight_post2 :
    lhRunChordPairPost (x.pairOf 2)
      (hp + lhRunChordPairSpace (x.pairOf 0) + lhRunChordPairSpace (x.pairOf 1)) (pOut + 24)
      (pOut + 51) (pOut + 59) (pOut + 67) (pOut + 75)
      (pOut + 55) (pOut + 63) (pOut + 71) (pOut + 79) =
    x.d.pairPost hp 4 5 (pOut + 24) (pOut + 51) (pOut + 59) (pOut + 67) (pOut + 75)
      (pOut + 55) (pOut + 63) (pOut + 71) (pOut + 79) := rfl

theorem lhRunChordEight_post3 :
    lhRunChordPairPost (x.pairOf 3)
      (hp + lhRunChordPairSpace (x.pairOf 0) + lhRunChordPairSpace (x.pairOf 1) +
        lhRunChordPairSpace (x.pairOf 2)) (pOut + 36)
      (pOut + 49) (pOut + 57) (pOut + 65) (pOut + 73)
      (pOut + 53) (pOut + 61) (pOut + 69) (pOut + 77) =
    x.d.pairPost hp 6 7 (pOut + 36) (pOut + 49) (pOut + 57) (pOut + 65) (pOut + 73)
      (pOut + 53) (pOut + 61) (pOut + 69) (pOut + 77) := rfl

end Pairs

namespace LhRunChordEightData

variable (d : LhRunChordEightData) (hp pOut : ℕ)

/-- The piece maps of the eight chords, one by one. -/
theorem pieceMaps_eq :
    lhRunPieceMapsAssn (d.pieces hp) d.pastes =
      Assn.list (d.side hp 0 + 3 * (d.chord 0).M.F) d.sp.W1.piece.encode *
      (Assn.list (d.side hp 6 + 3 * (d.chord 6).M.F) (d.sp.S1 1).piece.encode *
      (Assn.list (d.side hp 3 + 3 * (d.chord 3).M.F) d.sp.W4.piece.encode *
      (Assn.list (d.side hp 4 + 3 * (d.chord 4).M.F) (d.sp.S1 0).piece.encode *
      (Assn.list (d.side hp 2 + 3 * (d.chord 2).M.F) d.sp.W3.piece.encode *
      (Assn.list (d.side hp 7 + 3 * (d.chord 7).M.F) (d.sp.S2 1).piece.encode *
      (Assn.list (d.side hp 1 + 3 * (d.chord 1).M.F) d.sp.W2.piece.encode *
      (Assn.list (d.side hp 5 + 3 * (d.chord 5).M.F) (d.sp.S2 0).piece.encode *
        Assn.emp))))))) := rfl

/-- The side lists of the eight chords, one by one. -/
theorem sides_eq :
    lhRunListArrAssn (d.sides hp) (d.ring.map fun pc => pc.side) =
      Assn.list (d.side hp 0) d.sp.W1.side * (Assn.list (d.side hp 6) (d.sp.S1 1).side *
      (Assn.list (d.side hp 3) d.sp.W4.side * (Assn.list (d.side hp 4) (d.sp.S1 0).side *
      (Assn.list (d.side hp 2) d.sp.W3.side * (Assn.list (d.side hp 7) (d.sp.S2 1).side *
      (Assn.list (d.side hp 1) d.sp.W2.side * (Assn.list (d.side hp 5) (d.sp.S2 0).side *
        Assn.emp))))))) := rfl

/-- The `otn` tables of the eight chords, one by one. -/
theorem otns_eq :
    lhRunListArrAssn (d.otns hp) (d.ring.map fun pc => pc.otn) =
      Assn.list (d.side hp 0 + 2 * (d.chord 0).M.F) d.sp.W1.otn *
      (Assn.list (d.side hp 6 + 2 * (d.chord 6).M.F) (d.sp.S1 1).otn *
      (Assn.list (d.side hp 3 + 2 * (d.chord 3).M.F) d.sp.W4.otn *
      (Assn.list (d.side hp 4 + 2 * (d.chord 4).M.F) (d.sp.S1 0).otn *
      (Assn.list (d.side hp 2 + 2 * (d.chord 2).M.F) d.sp.W3.otn *
      (Assn.list (d.side hp 7 + 2 * (d.chord 7).M.F) (d.sp.S2 1).otn *
      (Assn.list (d.side hp 1 + 2 * (d.chord 1).M.F) d.sp.W2.otn *
      (Assn.list (d.side hp 5 + 2 * (d.chord 5).M.F) (d.sp.S2 0).otn *
        Assn.emp))))))) := rfl

/-- The glue flags of the eight pieces, in the order of the cycle. -/
theorem xs_eq :
    d.pastes.map (fun pc => pc.2.2) =
      [lhGlueFlag d.sp.W1 (d.chord 0).corner (d.chord 0).rev,
       lhGlueFlag (d.sp.S1 1) (d.chord 6).corner (d.chord 6).rev,
       lhGlueFlag d.sp.W4 (d.chord 3).corner (d.chord 3).rev,
       lhGlueFlag (d.sp.S1 0) (d.chord 4).corner (d.chord 4).rev,
       lhGlueFlag d.sp.W3 (d.chord 2).corner (d.chord 2).rev,
       lhGlueFlag (d.sp.S2 1) (d.chord 7).corner (d.chord 7).rev,
       lhGlueFlag d.sp.W2 (d.chord 1).corner (d.chord 1).rev,
       lhGlueFlag (d.sp.S2 0) (d.chord 5).corner (d.chord 5).rev] := rfl

/-- The pieces of the chords are the pieces of `sp`. -/
theorem pc_eqs {w : ℕ} (hOk : d.Ok w) :
    (d.chord 0).pc = d.sp.W1 ∧ (d.chord 1).pc = d.sp.W2 ∧ (d.chord 2).pc = d.sp.W3 ∧
    (d.chord 3).pc = d.sp.W4 ∧ (d.chord 4).pc = d.sp.S1 0 ∧ (d.chord 5).pc = d.sp.S2 0 ∧
    (d.chord 6).pc = d.sp.S1 1 ∧ (d.chord 7).pc = d.sp.S2 1 :=
  ⟨(hOk 0 (by decide)).2, (hOk 1 (by decide)).2, (hOk 2 (by decide)).2, (hOk 3 (by decide)).2,
    (hOk 4 (by decide)).2, (hOk 5 (by decide)).2, (hOk 6 (by decide)).2, (hOk 7 (by decide)).2⟩

/-- The tables of the eight chords, as the eight calls of `lhRunChordOne` leave them. -/
theorem outs_eq {w : ℕ} (hOk : d.Ok w) :
    lhRunChordOneOut (d.chord 0) (d.chord 0).pc (d.addr hp 0) *
      lhRunChordOneOut (d.chord 1) (d.chord 1).pc (d.addr hp 1) *
      lhRunChordOneOut (d.chord 2) (d.chord 2).pc (d.addr hp 2) *
      lhRunChordOneOut (d.chord 3) (d.chord 3).pc (d.addr hp 3) *
      lhRunChordOneOut (d.chord 4) (d.chord 4).pc (d.addr hp 4) *
      lhRunChordOneOut (d.chord 5) (d.chord 5).pc (d.addr hp 5) *
      lhRunChordOneOut (d.chord 6) (d.chord 6).pc (d.addr hp 6) *
      lhRunChordOneOut (d.chord 7) (d.chord 7).pc (d.addr hp 7) = d.out hp := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := d.pc_eqs hOk
  rw [h0, h1, h2, h3, h4, h5, h6, h7, out, pieceMaps_eq, sides_eq, otns_eq]
  simp only [lhRunChordOneOut, ptr, side, show Assn.emp = (1 : Assn) from rfl, mul_one]
  ac_rfl

/-- The descriptor words of the four pairs make the 48 words of the chords. -/
theorem desc_eq {w : ℕ} (hOk : d.Ok w) :
    Assn.list pOut ((d.ptr hp 0).desc (d.chord 0).pc ++ (d.ptr hp 1).desc (d.chord 1).pc) *
      Assn.list (pOut + 12)
        ((d.ptr hp 2).desc (d.chord 2).pc ++ (d.ptr hp 3).desc (d.chord 3).pc) *
      Assn.list (pOut + 24)
        ((d.ptr hp 4).desc (d.chord 4).pc ++ (d.ptr hp 5).desc (d.chord 5).pc) *
      Assn.list (pOut + 36)
        ((d.ptr hp 6).desc (d.chord 6).pc ++ (d.ptr hp 7).desc (d.chord 7).pc) =
    Assn.list pOut (d.desc hp) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := d.pc_eqs hOk
  have hl : ∀ (pt : LhRunChordPtrs) (pc : LetterCrossChordDet), (pt.desc pc).length = 6 :=
    fun _ _ => rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7, desc]
  simp only [List.append_assoc, Assn.list_append, hl, Nat.add_assoc,
    Nat.reduceAdd, mul_assoc]

/-- The cells of the eight chords make the four lists of the cycle. -/
theorem cells_eq {w : ℕ} (hOk : d.Ok w) :
    lhRunChordOneCells (d.chord 0) (d.chord 0).pc (d.addr hp 0)
        (pOut + 48) (pOut + 56) (pOut + 64) (pOut + 72) *
      lhRunChordOneCells (d.chord 1) (d.chord 1).pc (d.addr hp 1)
        (pOut + 54) (pOut + 62) (pOut + 70) (pOut + 78) *
      lhRunChordOneCells (d.chord 2) (d.chord 2).pc (d.addr hp 2)
        (pOut + 52) (pOut + 60) (pOut + 68) (pOut + 76) *
      lhRunChordOneCells (d.chord 3) (d.chord 3).pc (d.addr hp 3)
        (pOut + 50) (pOut + 58) (pOut + 66) (pOut + 74) *
      lhRunChordOneCells (d.chord 4) (d.chord 4).pc (d.addr hp 4)
        (pOut + 51) (pOut + 59) (pOut + 67) (pOut + 75) *
      lhRunChordOneCells (d.chord 5) (d.chord 5).pc (d.addr hp 5)
        (pOut + 55) (pOut + 63) (pOut + 71) (pOut + 79) *
      lhRunChordOneCells (d.chord 6) (d.chord 6).pc (d.addr hp 6)
        (pOut + 49) (pOut + 57) (pOut + 65) (pOut + 73) *
      lhRunChordOneCells (d.chord 7) (d.chord 7).pc (d.addr hp 7)
        (pOut + 53) (pOut + 61) (pOut + 69) (pOut + 77) =
    Assn.list (pOut + 48) (d.pastes.map fun pc => pc.2.2) *
      Assn.list (pOut + 56) (d.pieces hp) * Assn.list (pOut + 64) (d.sides hp) *
      Assn.list (pOut + 72) (d.otns hp) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := d.pc_eqs hOk
  rw [h0, h1, h2, h3, h4, h5, h6, h7, xs_eq, pieces, sides, otns]
  simp only [lhRunChordOneCells, side, Assn.list, Nat.add_assoc, Nat.reduceAdd, mul_one]
  ac_rfl

/-- The four blocks of the pairs make the block of the eight chords. -/
theorem block_eq :
    Assn.block hp d.space =
      Assn.block (d.addr hp 0) (d.S 0 + d.S 1) * Assn.block (d.addr hp 2) (d.S 2 + d.S 3) *
      Assn.block (d.addr hp 4) (d.S 4 + d.S 5) * Assn.block (d.addr hp 6) (d.S 6 + d.S 7) := by
  simp only [space, addr]
  rw [Assn.block_add hp (d.S 0 + d.S 1 + (d.S 2 + d.S 3) + (d.S 4 + d.S 5)) (d.S 6 + d.S 7),
    Assn.block_add hp (d.S 0 + d.S 1 + (d.S 2 + d.S 3)) (d.S 4 + d.S 5),
    Assn.block_add hp (d.S 0 + d.S 1) (d.S 2 + d.S 3)]
  simp only [Nat.add_assoc]

/-- The tables of the eight chords and the words the four pairs leave lie in their block. -/
theorem out_block {w : ℕ} (hOk : d.Ok w) (j0 j1 j2 j3 : Assn)
    (h0 : lhRunChordOneOut (d.chord 0) (d.chord 0).pc (d.addr hp 0) *
      lhRunChordOneOut (d.chord 1) (d.chord 1).pc (d.addr hp 1) * j0 ≤
      Assn.block (d.addr hp 0) (d.S 0 + d.S 1))
    (h1 : lhRunChordOneOut (d.chord 2) (d.chord 2).pc (d.addr hp 2) *
      lhRunChordOneOut (d.chord 3) (d.chord 3).pc (d.addr hp 3) * j1 ≤
      Assn.block (d.addr hp 2) (d.S 2 + d.S 3))
    (h2 : lhRunChordOneOut (d.chord 4) (d.chord 4).pc (d.addr hp 4) *
      lhRunChordOneOut (d.chord 5) (d.chord 5).pc (d.addr hp 5) * j2 ≤
      Assn.block (d.addr hp 4) (d.S 4 + d.S 5))
    (h3 : lhRunChordOneOut (d.chord 6) (d.chord 6).pc (d.addr hp 6) *
      lhRunChordOneOut (d.chord 7) (d.chord 7).pc (d.addr hp 7) * j3 ≤
      Assn.block (d.addr hp 6) (d.S 6 + d.S 7)) :
    d.out hp * lhRunChordJunk (j0 * j1 * j2 * j3) ≤ Assn.block hp d.space := by
  rw [← d.outs_eq hp hOk, d.block_eq hp]
  refine le_trans (le_of_eq ?_)
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h0 h1) h2) h3)
  simp only [lhRunChordJunk]
  ac_rfl

/-- The words of the four pairs make the tables, the descriptor words and the four lists of the
cycle. -/
theorem fold {w : ℕ} (hOk : d.Ok w) :
    d.pairPost hp 0 1 pOut (pOut + 48) (pOut + 56) (pOut + 64) (pOut + 72)
        (pOut + 54) (pOut + 62) (pOut + 70) (pOut + 78) *
      d.pairPost hp 2 3 (pOut + 12) (pOut + 52) (pOut + 60) (pOut + 68) (pOut + 76)
        (pOut + 50) (pOut + 58) (pOut + 66) (pOut + 74) *
      d.pairPost hp 4 5 (pOut + 24) (pOut + 51) (pOut + 59) (pOut + 67) (pOut + 75)
        (pOut + 55) (pOut + 63) (pOut + 71) (pOut + 79) *
      d.pairPost hp 6 7 (pOut + 36) (pOut + 49) (pOut + 57) (pOut + 65) (pOut + 73)
        (pOut + 53) (pOut + 61) (pOut + 69) (pOut + 77) =
    d.out hp * Assn.list pOut (d.desc hp) *
      Assn.list (pOut + 48) (d.pastes.map fun pc => pc.2.2) *
      Assn.list (pOut + 56) (d.pieces hp) * Assn.list (pOut + 64) (d.sides hp) *
      Assn.list (pOut + 72) (d.otns hp) := by
  rw [← d.outs_eq hp hOk, ← d.desc_eq hp pOut hOk, mul_assoc _ (Assn.list (pOut + 48) _),
    mul_assoc _ (Assn.list (pOut + 48) _ * _), mul_assoc _ (Assn.list (pOut + 48) _ * _ * _),
    ← d.cells_eq hp pOut hOk]
  simp only [pairPost]
  ac_rfl

end LhRunChordEightData

/-- The tables of the annulus that pairs `0` and `1` read: the refined annulus and the rotated
hole. -/
noncomputable def lhRunChordEightShW (x : LhRunChordEightIn) (pOmC : ℕ) : Assn :=
  lhRunRefOneTabs x.d.G x.d.MA x.d.cellsA x.pRf.ann * Assn.list pOmC x.d.sp.Ωc

/-- The tables of rectangle `0` that pair `2` reads. -/
noncomputable def lhRunChordEightShS0 (x : LhRunChordEightIn) (pLam0 : ℕ) : Assn :=
  lhRunRefOneTabs x.d.G (x.d.rc 0).M_rect (x.d.rc 0).rectCells x.pRf.recA *
    Assn.list pLam0 (x.d.sp.Λ 0)

/-- The tables of rectangle `1` that pair `3` reads. -/
noncomputable def lhRunChordEightShS1 (x : LhRunChordEightIn) (pLam1 : ℕ) : Assn :=
  lhRunRefOneTabs x.d.G (x.d.rc 1).M_rect (x.d.rc 1).rectCells x.pRf.recB *
    Assn.list pLam1 (x.d.sp.Λ 1)

/-- The two paths `k`, `k + 1` at the pointers `q` (from `2 j`), with their six summary words
at `pM`. -/
def lhRunChordEightPP (P : ℕ → Path) (q : List ℕ) (k j pM : ℕ) : Assn :=
  Assn.list pM [q.getD (2 * j) 0, (P k).verts.length, q.getD (2 * j + 1) 0,
    q.getD (2 * j + 2) 0, (P (k + 1)).verts.length, q.getD (2 * j + 3) 0] *
  Assn.list (q.getD (2 * j) 0) (P k).verts * Assn.list (q.getD (2 * j + 1) 0) (P k).edges *
  Assn.list (q.getD (2 * j + 2) 0) (P (k + 1)).verts *
  Assn.list (q.getD (2 * j + 3) 0) (P (k + 1)).edges

/-- The tables that `lhRunChordEight` reads, in boxes: the three lists that the loads read, and
one box for the tables and one for the paths of each pair. -/
theorem lhRunChordEight_ro_box (x : LhRunChordEightIn) (pMeta0 pOmC pLam0 pLam1 pW12 pS12 : ℕ) :
    lhRunChordEightRO x pMeta0 pOmC pLam0 pLam1 pW12 pS12 =
      Assn.list x.pRc0.pDesc (x.pRc0.desc (x.d.rc 0)) *
      Assn.list x.pRc1.pDesc (x.pRc1.desc (x.d.rc 1)) *
      Assn.list pMeta0 (lhRunChordMeta0 x.d.sp) *
      lhRunChordEightShW x pOmC * lhRunChordEightPP x.d.P x.qW 0 0 pW12 *
      lhRunChordEightPP x.d.P x.qW 2 2 (pW12 + 6) *
      lhRunChordEightShS0 x pLam0 * lhRunChordEightPP x.d.P x.qS 4 0 pS12 *
      lhRunChordEightShS1 x pLam1 * lhRunChordEightPP x.d.P x.qS 6 2 (pS12 + 6) := by
  have hm : ∀ (P0 P1 P2 P3 : Path) (q : List ℕ) (p : ℕ),
      Assn.list p (lhRunPaths4Meta P0 P1 P2 P3 q) =
        Assn.list p [q.getD 0 0, P0.verts.length, q.getD 1 0, q.getD 2 0, P1.verts.length,
          q.getD 3 0] *
        Assn.list (p + 6) [q.getD 4 0, P2.verts.length, q.getD 5 0, q.getD 6 0,
          P3.verts.length, q.getD 7 0] := fun P0 P1 P2 P3 q p => by
    rw [show lhRunPaths4Meta P0 P1 P2 P3 q =
        [q.getD 0 0, P0.verts.length, q.getD 1 0, q.getD 2 0, P1.verts.length, q.getD 3 0] ++
        [q.getD 4 0, P2.verts.length, q.getD 5 0, q.getD 6 0, P3.verts.length, q.getD 7 0]
      from rfl, Assn.list_append]
    rfl
  rw [lhRunChordEightRO, hm, hm]
  simp only [lhRunPaths4Assn, lhRunChordEightShW, lhRunChordEightShS0, lhRunChordEightShS1,
    lhRunChordEightPP, Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd]
  ac_rfl

/-- The 80 words at `pOut`: the four descriptors of the pairs and the 32 cells of the glue
flags and of the pointers. -/
theorem lhRunChordEight_out_split (p : ℕ) :
    Assn.free p 80 =
      Assn.free p 12 * Assn.free (p + 12) 12 * Assn.free (p + 24) 12 * Assn.free (p + 36) 12 *
      (p + 48 ↦ 0) * (p + 49 ↦ 0) * (p + 50 ↦ 0) * (p + 51 ↦ 0) *
      (p + 52 ↦ 0) * (p + 53 ↦ 0) * (p + 54 ↦ 0) * (p + 55 ↦ 0) *
      (p + 56 ↦ 0) * (p + 57 ↦ 0) * (p + 58 ↦ 0) * (p + 59 ↦ 0) *
      (p + 60 ↦ 0) * (p + 61 ↦ 0) * (p + 62 ↦ 0) * (p + 63 ↦ 0) *
      (p + 64 ↦ 0) * (p + 65 ↦ 0) * (p + 66 ↦ 0) * (p + 67 ↦ 0) *
      (p + 68 ↦ 0) * (p + 69 ↦ 0) * (p + 70 ↦ 0) * (p + 71 ↦ 0) *
      (p + 72 ↦ 0) * (p + 73 ↦ 0) * (p + 74 ↦ 0) * (p + 75 ↦ 0) *
      (p + 76 ↦ 0) * (p + 77 ↦ 0) * (p + 78 ↦ 0) * (p + 79 ↦ 0) := by
  rw [show (80 : ℕ) = 12 + 12 + 12 + 12 + 32 from rfl, Assn.free_add', Assn.free_add',
    Assn.free_add', Assn.free_add']
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list, mul_one, mul_assoc,
    Nat.add_assoc, Nat.reduceAdd]

/-- The descriptor and the eight cells that one pair writes, in one box. -/
def lhRunChordEightOutBox (pD a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) : Assn :=
  Assn.free pD 12 * (a1 ↦ 0) * (a2 ↦ 0) * (a3 ↦ 0) * (a4 ↦ 0) *
  (a5 ↦ 0) * (a6 ↦ 0) * (a7 ↦ 0) * (a8 ↦ 0)

/-- The 80 words at `pOut`, in one box per pair. -/
theorem lhRunChordEight_out_box (p : ℕ) :
    Assn.free p 80 =
      lhRunChordEightOutBox p (p + 48) (p + 56) (p + 64) (p + 72)
        (p + 54) (p + 62) (p + 70) (p + 78) *
      lhRunChordEightOutBox (p + 12) (p + 52) (p + 60) (p + 68) (p + 76)
        (p + 50) (p + 58) (p + 66) (p + 74) *
      lhRunChordEightOutBox (p + 24) (p + 51) (p + 59) (p + 67) (p + 75)
        (p + 55) (p + 63) (p + 71) (p + 79) *
      lhRunChordEightOutBox (p + 36) (p + 49) (p + 57) (p + 65) (p + 73)
        (p + 53) (p + 61) (p + 69) (p + 77) := by
  rw [lhRunChordEight_out_split]
  unfold lhRunChordEightOutBox
  ac_rfl

/-- The box of one pair is its descriptor and its eight cells. -/
theorem lhRunChordEight_out_open (pD a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) :
    lhRunChordEightOutBox pD a1 a2 a3 a4 a5 a6 a7 a8 =
      Assn.free pD 12 * (a1 ↦ 0) * (a2 ↦ 0) * (a3 ↦ 0) * (a4 ↦ 0) *
      (a5 ↦ 0) * (a6 ↦ 0) * (a7 ↦ 0) * (a8 ↦ 0) := rfl

/-- The heap of `lhRunChordEight`, split into the heaps of the four pairs. -/
theorem lhRunChordEight_free_split (x : LhRunChordEightIn) (hp : ℕ) :
    Assn.free hp x.d.space =
      Assn.free hp (lhRunChordPairSpace (x.pairOf 0)) *
      Assn.free (hp + lhRunChordPairSpace (x.pairOf 0)) (lhRunChordPairSpace (x.pairOf 1)) *
      Assn.free (hp + lhRunChordPairSpace (x.pairOf 0) + lhRunChordPairSpace (x.pairOf 1))
        (lhRunChordPairSpace (x.pairOf 2)) *
      Assn.free (hp + lhRunChordPairSpace (x.pairOf 0) + lhRunChordPairSpace (x.pairOf 1) +
        lhRunChordPairSpace (x.pairOf 2)) (lhRunChordPairSpace (x.pairOf 3)) := by
  rw [show x.d.space = lhRunChordPairSpace (x.pairOf 0) + lhRunChordPairSpace (x.pairOf 1) +
      lhRunChordPairSpace (x.pairOf 2) + lhRunChordPairSpace (x.pairOf 3) from rfl,
    Assn.free_add', Assn.free_add', Assn.free_add']
  simp only [Nat.add_assoc]

/-- The tables that pair `j` reads, in the form of `lhRunChordPairSpec`. -/
theorem lhRunChordEight_in0 (x : LhRunChordEightIn) (pOmC pW12 : ℕ) :
    lhRunChordEightShW x pOmC * lhRunChordEightPP x.d.P x.qW 0 0 pW12 =
    lhRunRefOneTabs (x.pairOf 0).a.G (x.pairOf 0).a.M0 (x.pairOf 0).a.cells (x.pairOf 0).a.pt *
      Assn.list pOmC (x.pairOf 0).a.Ω *
      Assn.list pW12 [(x.pairOf 0).a.pV, (x.pairOf 0).a.P.verts.length, (x.pairOf 0).a.pE,
        (x.pairOf 0).b.pV, (x.pairOf 0).b.P.verts.length, (x.pairOf 0).b.pE] *
      Assn.list (x.pairOf 0).a.pV (x.pairOf 0).a.P.verts *
      Assn.list (x.pairOf 0).a.pE (x.pairOf 0).a.P.edges *
      Assn.list (x.pairOf 0).b.pV (x.pairOf 0).b.P.verts *
      Assn.list (x.pairOf 0).b.pE (x.pairOf 0).b.P.edges := by
  simp only [lhRunChordEightShW, lhRunChordEightPP, mul_assoc]
  rfl

theorem lhRunChordEight_in1 (x : LhRunChordEightIn) (pOmC pW12 : ℕ) :
    lhRunChordEightShW x pOmC * lhRunChordEightPP x.d.P x.qW 2 2 (pW12 + 6) =
    lhRunRefOneTabs (x.pairOf 1).a.G (x.pairOf 1).a.M0 (x.pairOf 1).a.cells (x.pairOf 1).a.pt *
      Assn.list pOmC (x.pairOf 1).a.Ω *
      Assn.list (pW12 + 6) [(x.pairOf 1).a.pV, (x.pairOf 1).a.P.verts.length, (x.pairOf 1).a.pE,
        (x.pairOf 1).b.pV, (x.pairOf 1).b.P.verts.length, (x.pairOf 1).b.pE] *
      Assn.list (x.pairOf 1).a.pV (x.pairOf 1).a.P.verts *
      Assn.list (x.pairOf 1).a.pE (x.pairOf 1).a.P.edges *
      Assn.list (x.pairOf 1).b.pV (x.pairOf 1).b.P.verts *
      Assn.list (x.pairOf 1).b.pE (x.pairOf 1).b.P.edges := by
  simp only [lhRunChordEightShW, lhRunChordEightPP, mul_assoc]
  rfl

theorem lhRunChordEight_in2 (x : LhRunChordEightIn) (pLam0 pS12 : ℕ) :
    lhRunChordEightShS0 x pLam0 * lhRunChordEightPP x.d.P x.qS 4 0 pS12 =
    lhRunRefOneTabs (x.pairOf 2).a.G (x.pairOf 2).a.M0 (x.pairOf 2).a.cells (x.pairOf 2).a.pt *
      Assn.list pLam0 (x.pairOf 2).a.Ω *
      Assn.list pS12 [(x.pairOf 2).a.pV, (x.pairOf 2).a.P.verts.length, (x.pairOf 2).a.pE,
        (x.pairOf 2).b.pV, (x.pairOf 2).b.P.verts.length, (x.pairOf 2).b.pE] *
      Assn.list (x.pairOf 2).a.pV (x.pairOf 2).a.P.verts *
      Assn.list (x.pairOf 2).a.pE (x.pairOf 2).a.P.edges *
      Assn.list (x.pairOf 2).b.pV (x.pairOf 2).b.P.verts *
      Assn.list (x.pairOf 2).b.pE (x.pairOf 2).b.P.edges := by
  simp only [lhRunChordEightShS0, lhRunChordEightPP, mul_assoc]
  rfl

theorem lhRunChordEight_in3 (x : LhRunChordEightIn) (pLam1 pS12 : ℕ) :
    lhRunChordEightShS1 x pLam1 * lhRunChordEightPP x.d.P x.qS 6 2 (pS12 + 6) =
    lhRunRefOneTabs (x.pairOf 3).a.G (x.pairOf 3).a.M0 (x.pairOf 3).a.cells (x.pairOf 3).a.pt *
      Assn.list pLam1 (x.pairOf 3).a.Ω *
      Assn.list (pS12 + 6) [(x.pairOf 3).a.pV, (x.pairOf 3).a.P.verts.length, (x.pairOf 3).a.pE,
        (x.pairOf 3).b.pV, (x.pairOf 3).b.P.verts.length, (x.pairOf 3).b.pE] *
      Assn.list (x.pairOf 3).a.pV (x.pairOf 3).a.P.verts *
      Assn.list (x.pairOf 3).a.pE (x.pairOf 3).a.P.edges *
      Assn.list (x.pairOf 3).b.pV (x.pairOf 3).b.P.verts *
      Assn.list (x.pairOf 3).b.pE (x.pairOf 3).b.P.edges := by
  simp only [lhRunChordEightShS1, lhRunChordEightPP, mul_assoc]
  rfl

set_option maxHeartbeats 2000000 in
/-- **The eight chord pieces meet their spec**, given `lhRunChordPair` by its spec. -/
public theorem lhRunChordEight_meets {w : ℕ} {p : Program} {fn pairP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunChordEight pairP))
    (hPair : Meets w p pairP ((lhRunChordPairSpec w).withCost fun y _ => lhRunChordPairCost y)) :
    Meets w p fn ((lhRunChordEightSpec w).withCost fun x _ => x.d.cost) := by
  sep_enter x with hOk hFA hF0 hF1 hd0 hd1 hpM0 hpOmC hpL0 hpL1 hqW hqS hpW12 hpS12 hpOut hhp hw
  sep_apply lhRunChordEight_ro_box x pMeta0 pOmC pLam0 pLam1 pW12 pS12
  have hm0 : (lhRunChordMeta0 x.d.sp).length = 12 := rfl
  have hl0 : (x.pRc0.desc (x.d.rc 0)).length = 38 := rfl
  have hl1 : (x.pRc1.desc (x.d.rc 1)).length = 38 := rfl
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  obtain rfl : fa = x.d.sp.fa := hfa
  obtain rfl : nOm = x.d.sp.Ωc.length := hnOm
  obtain rfl : nL0 = (x.d.sp.Λ 0).length := hnL0
  obtain rfl : nL1 = (x.d.sp.Λ 1).length := hnL1
  obtain rfl : f0 = (x.d.rc 0).f_rect := hf0
  obtain rfl : x1A = (x.d.rc 0).x1 := hx1A
  obtain rfl : xRA = (x.d.rc 0).xR := hxRA
  obtain rfl : yRA = (x.d.rc 0).yR := hyRA
  obtain rfl : y1A = (x.d.rc 0).y1 := hy1A
  obtain rfl : f1 = (x.d.rc 1).f_rect := hf1
  obtain rfl : x1B = (x.d.rc 1).x1 := hx1B
  obtain rfl : xRB = (x.d.rc 1).xR := hxRB
  obtain rfl : yRB = (x.d.rc 1).yR := hyRB
  obtain rfl : y1B = (x.d.rc 1).y1 := hy1B
  sep_apply lhRunChordEight_free_split x hp
  sep_apply lhRunChordEight_out_box pOut
  have hS : x.d.space = lhRunChordPairSpace (x.pairOf 0) + lhRunChordPairSpace (x.pairOf 1) +
      lhRunChordPairSpace (x.pairOf 2) + lhRunChordPairSpace (x.pairOf 3) := rfl
  rw [hS] at hhp
  obtain ⟨hqW0, hqW1, hqW2, hqW3, hqW4, hqW5, hqW6, hqW7⟩ := hqW
  obtain ⟨hqS0, hqS1, hqS2, hqS3, hqS4, hqS5, hqS6, hqS7⟩ := hqS
  -- pair 0
  have hA : LhRunChordOneOk w (x.pairOf 0).a := (hOk 0 (by decide)).1
  have hB : LhRunChordOneOk w (x.pairOf 0).b := (hOk 1 (by decide)).1
  have hF : (x.pairOf 0).a.pt.Fits (x.pairOf 0).a.G (x.pairOf 0).a.M0 (x.pairOf 0).a.cells w :=
    hFA
  have hO : pOmC + (x.pairOf 0).a.Ω.length < 2 ^ w := hpOmC
  have hVa : (x.pairOf 0).a.pV + (x.pairOf 0).a.P.verts.length < 2 ^ w := hqW0
  have hEa : (x.pairOf 0).a.pE + (x.pairOf 0).a.P.edges.length < 2 ^ w := hqW1
  have hVb : (x.pairOf 0).b.pV + (x.pairOf 0).b.P.verts.length < 2 ^ w := hqW2
  have hEb : (x.pairOf 0).b.pE + (x.pairOf 0).b.P.edges.length < 2 ^ w := hqW3
  have hH : hp + lhRunChordPairSpace (x.pairOf 0) < 2 ^ w := by wr_omega
  sep_apply lhRunChordEight_in0 x pOmC pW12
  sep_apply lhRunChordEight_out_open pOut (pOut + 48) (pOut + 56) (pOut + 64) (pOut + 72)
    (pOut + 54) (pOut + 62) (pOut + 70) (pOut + 78)
  sep_step from (x.pairOf 0)
  subst hhp1
  have hB0 : lhRunChordOneOut (x.d.chord 0) (x.d.chord 0).pc (x.d.addr hp 0) *
      lhRunChordOneOut (x.d.chord 1) (x.d.chord 1).pc (x.d.addr hp 1) * junk ≤
      Assn.block (x.d.addr hp 0) (x.d.S 0 + x.d.S 1) := h_4
  sep_apply (lhRunChordEight_in0 x pOmC pW12).symm
  sep_apply lhRunChordPairPost_fold (x.pairOf 0) hp pOut (pOut + 48) (pOut + 56) (pOut + 64)
    (pOut + 72) (pOut + 54) (pOut + 62) (pOut + 70) (pOut + 78)
  sep_apply lhRunChordEight_post0 x hp pOut
  clear hA hB hF hO hVa hEa hVb hEb hH
  -- pair 1
  have hA : LhRunChordOneOk w (x.pairOf 1).a := (hOk 2 (by decide)).1
  have hB : LhRunChordOneOk w (x.pairOf 1).b := (hOk 3 (by decide)).1
  have hF : (x.pairOf 1).a.pt.Fits (x.pairOf 1).a.G (x.pairOf 1).a.M0 (x.pairOf 1).a.cells w :=
    hFA
  have hO : pOmC + (x.pairOf 1).a.Ω.length < 2 ^ w := hpOmC
  have hVa : (x.pairOf 1).a.pV + (x.pairOf 1).a.P.verts.length < 2 ^ w := hqW4
  have hEa : (x.pairOf 1).a.pE + (x.pairOf 1).a.P.edges.length < 2 ^ w := hqW5
  have hVb : (x.pairOf 1).b.pV + (x.pairOf 1).b.P.verts.length < 2 ^ w := hqW6
  have hEb : (x.pairOf 1).b.pE + (x.pairOf 1).b.P.edges.length < 2 ^ w := hqW7
  have hH : hp + lhRunChordPairSpace (x.pairOf 0) + lhRunChordPairSpace (x.pairOf 1) < 2 ^ w := by
    wr_omega
  sep_apply lhRunChordEight_in1 x pOmC pW12
  sep_apply lhRunChordEight_out_open (pOut + 12) (pOut + 52) (pOut + 60) (pOut + 68) (pOut + 76)
    (pOut + 50) (pOut + 58) (pOut + 66) (pOut + 74)
  sep_step from (x.pairOf 1)
  subst hhp2
  have hB1 : lhRunChordOneOut (x.d.chord 2) (x.d.chord 2).pc (x.d.addr hp 2) *
      lhRunChordOneOut (x.d.chord 3) (x.d.chord 3).pc (x.d.addr hp 3) * junk_1 ≤
      Assn.block (x.d.addr hp 2) (x.d.S 2 + x.d.S 3) := h_11
  sep_apply (lhRunChordEight_in1 x pOmC pW12).symm
  sep_apply lhRunChordPairPost_fold (x.pairOf 1) (hp + lhRunChordPairSpace (x.pairOf 0))
    (pOut + 12) (pOut + 52) (pOut + 60) (pOut + 68) (pOut + 76) (pOut + 50) (pOut + 58)
    (pOut + 66) (pOut + 74)
  sep_apply lhRunChordEight_post1 x hp pOut
  clear hA hB hF hO hVa hEa hVb hEb hH
  -- pair 2
  have hA : LhRunChordOneOk w (x.pairOf 2).a := (hOk 4 (by decide)).1
  have hB : LhRunChordOneOk w (x.pairOf 2).b := (hOk 5 (by decide)).1
  have hF : (x.pairOf 2).a.pt.Fits (x.pairOf 2).a.G (x.pairOf 2).a.M0 (x.pairOf 2).a.cells w :=
    hF0
  have hO : pLam0 + (x.pairOf 2).a.Ω.length < 2 ^ w := hpL0
  have hVa : (x.pairOf 2).a.pV + (x.pairOf 2).a.P.verts.length < 2 ^ w := hqS0
  have hEa : (x.pairOf 2).a.pE + (x.pairOf 2).a.P.edges.length < 2 ^ w := hqS1
  have hVb : (x.pairOf 2).b.pV + (x.pairOf 2).b.P.verts.length < 2 ^ w := hqS2
  have hEb : (x.pairOf 2).b.pE + (x.pairOf 2).b.P.edges.length < 2 ^ w := hqS3
  have hH : hp + lhRunChordPairSpace (x.pairOf 0) + lhRunChordPairSpace (x.pairOf 1) +
      lhRunChordPairSpace (x.pairOf 2) < 2 ^ w := by
    wr_omega
  sep_apply lhRunChordEight_in2 x pLam0 pS12
  sep_apply lhRunChordEight_out_open (pOut + 24) (pOut + 51) (pOut + 59) (pOut + 67) (pOut + 75)
    (pOut + 55) (pOut + 63) (pOut + 71) (pOut + 79)
  sep_step from (x.pairOf 2)
  subst hhp3
  have hB2 : lhRunChordOneOut (x.d.chord 4) (x.d.chord 4).pc (x.d.addr hp 4) *
      lhRunChordOneOut (x.d.chord 5) (x.d.chord 5).pc (x.d.addr hp 5) * junk_2 ≤
      Assn.block (x.d.addr hp 4) (x.d.S 4 + x.d.S 5) := h_18
  sep_apply (lhRunChordEight_in2 x pLam0 pS12).symm
  sep_apply lhRunChordPairPost_fold (x.pairOf 2)
    (hp + lhRunChordPairSpace (x.pairOf 0) + lhRunChordPairSpace (x.pairOf 1))
    (pOut + 24) (pOut + 51) (pOut + 59) (pOut + 67) (pOut + 75) (pOut + 55) (pOut + 63)
    (pOut + 71) (pOut + 79)
  sep_apply lhRunChordEight_post2 x hp pOut
  clear hA hB hF hO hVa hEa hVb hEb hH
  -- pair 3
  have hA : LhRunChordOneOk w (x.pairOf 3).a := (hOk 6 (by decide)).1
  have hB : LhRunChordOneOk w (x.pairOf 3).b := (hOk 7 (by decide)).1
  have hF : (x.pairOf 3).a.pt.Fits (x.pairOf 3).a.G (x.pairOf 3).a.M0 (x.pairOf 3).a.cells w :=
    hF1
  have hO : pLam1 + (x.pairOf 3).a.Ω.length < 2 ^ w := hpL1
  have hVa : (x.pairOf 3).a.pV + (x.pairOf 3).a.P.verts.length < 2 ^ w := hqS4
  have hEa : (x.pairOf 3).a.pE + (x.pairOf 3).a.P.edges.length < 2 ^ w := hqS5
  have hVb : (x.pairOf 3).b.pV + (x.pairOf 3).b.P.verts.length < 2 ^ w := hqS6
  have hEb : (x.pairOf 3).b.pE + (x.pairOf 3).b.P.edges.length < 2 ^ w := hqS7
  sep_apply lhRunChordEight_in3 x pLam1 pS12
  sep_apply lhRunChordEight_out_open (pOut + 36) (pOut + 49) (pOut + 57) (pOut + 65) (pOut + 73)
    (pOut + 53) (pOut + 61) (pOut + 69) (pOut + 77)
  sep_step from (x.pairOf 3)
  have hB3 : lhRunChordOneOut (x.d.chord 6) (x.d.chord 6).pc (x.d.addr hp 6) *
      lhRunChordOneOut (x.d.chord 7) (x.d.chord 7).pc (x.d.addr hp 7) * junk_3 ≤
      Assn.block (x.d.addr hp 6) (x.d.S 6 + x.d.S 7) := h_25
  sep_apply (lhRunChordEight_in3 x pLam1 pS12).symm
  sep_apply lhRunChordPairPost_fold (x.pairOf 3)
    (hp + lhRunChordPairSpace (x.pairOf 0) + lhRunChordPairSpace (x.pairOf 1) +
      lhRunChordPairSpace (x.pairOf 2))
    (pOut + 36) (pOut + 49) (pOut + 57) (pOut + 65) (pOut + 73) (pOut + 53) (pOut + 61)
    (pOut + 69) (pOut + 77)
  sep_apply lhRunChordEight_post3 x hp pOut
  clear hA hB hF hO hVa hEa hVb hEb
  -- the end
  sep_apply x.d.fold hp pOut hOk
  rw [show junk = lhRunChordJunk junk from rfl, show junk_1 = lhRunChordJunk junk_1 from rfl,
    show junk_2 = lhRunChordJunk junk_2 from rfl, show junk_3 = lhRunChordJunk junk_3 from rfl]
  sep_apply (show lhRunChordJunk junk * lhRunChordJunk junk_1 * lhRunChordJunk junk_2 *
    lhRunChordJunk junk_3 = lhRunChordJunk (junk * junk_1 * junk_2 * junk_3) from rfl)
  have hBlk := x.d.out_block hp hOk junk junk_1 junk_2 junk_3 hB0 hB1 hB2 hB3
  sep_apply (lhRunChordEight_ro_box x pMeta0 pOmC pLam0 pLam1 pW12 pS12).symm
  have hC : x.d.cost = lhRunChordPairCost (x.pairOf 0) + lhRunChordPairCost (x.pairOf 1) +
      lhRunChordPairCost (x.pairOf 2) + lhRunChordPairCost (x.pairOf 3) + 400 := rfl
  refine SE.ret (v := hp + x.d.space) (n := 2)
    ((EvalsTo.reg _).congr_val (by simp [argRegs]; wr_omega)) rfl rfl ?_
  sep_exists (lhRunChordJunk (junk * junk_1 * junk_2 * junk_3)), pMeta0, pOmC, pLam0, pLam1,
    pW12, pS12, pOut, hp

end MinorDecomp
