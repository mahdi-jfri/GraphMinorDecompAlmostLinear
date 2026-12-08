/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesTopFits
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: The Tables Left by `lhRunBuildChordPieces`

The spec of `lhRunBuildChordPieces` (`lhRunBuildChordPiecesSpec`) asks that the kept tables, the
skeleton tables and the words that the run leaves behind lie in one block from `hp`. This file
proves it from the blocks of the five calls (`lhRunChordTop_block`). The block from `hp` is cut
in the order in which the program uses it: the 80 words of the descriptors and the four lists of
the cycle, the corners, the offsets, the two summaries of the paths, the boundaries, the paths `W`,
the copied paths, the eight chords and the flat list of the skeleton.

It also gives the forms of the tables of the run that the proof of `lhRunBuildChordPieces_meets`
(`Nest/BandAlgoLetterHandleRunSphereChordPiecesTop.lean`) uses: the kept tables and the skeleton
tables (`lhRunChordTop_skel_in_run`, `lhRunChordTop_skel_tabs`), the last offset
(`lhRunChordTop_offs_24`) and the summary words (`lhRunChordTop_meta_join_run`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet

/-! ## 1. Facts of lists -/

/-- A transaction has more words than paths: the count, then at least two words per path. -/
public theorem lhRunChordTop_encode_len (l : List Path) :
    l.length < (Transaction.mk l).encode.length := by
  simp only [Transaction.encode, List.length_cons]
  suffices h : l.length ≤ (l.flatMap Path.encode).length by wr_omega
  induction l with
  | nil => simp
  | cons P l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Path.encode, encList]
    wr_omega

/-- The offsets of `24` lists are `25` words. -/
public theorem lhRunChordTop_offs_len (E : List (List ℕ)) (hE : E.length = 24) :
    (csrListOffs E).length = 25 := by
  simp [csrListOffs, hE]

/-- The last of the offsets of `24` lists is the length of their flat list. -/
public theorem lhRunChordTop_offs_24 (E : List (List ℕ)) (hE : E.length = 24)
    (h : 24 < (csrListOffs E).length) : (csrListOffs E)[24] = E.flatten.length := by
  simp only [csrListOffs, List.getElem_ofFn]
  rw [List.take_of_length_le (by wr_omega)]

/-! ## 2. The tables of the run -/

/-- The descriptors, the boundaries and the chords of the run are its kept tables and its piece
tables (`lhRunChordTop_skel_in` for the chords of the run). -/
public theorem lhRunChordTop_skel_in_run (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (m : List ℕ) (hp h3 h4 : ℕ) :
    Assn.list hp ((lhRunChordEightD idx st).desc h3) * lhRunChordBanksKeep (lhSpD idx st) m *
      (lhRunChordEightD idx st).out h3 =
    lhRunChordKeepTabs (lhSpD idx st) (lhRunChordTopPo (lhRunChordEightD idx st) m hp h3 h4) *
      lhRunChordTopPieceTabs (lhRunChordEightD idx st) h3 :=
  lhRunChordTop_skel_in (lhRunChordEightD idx st) m hp h3 h4

/-- The skeleton tables of the run: the glue flags, the corners, the offsets, the flat list, the
three lists of pointers of the cycle, and the piece tables. -/
public theorem lhRunChordTop_skel_tabs (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (m : List ℕ) (hp h3 h4 : ℕ) :
    lhRunChordSkelTabs (lhRcD idx st) (lhSpD idx st)
        (lhRunChordTopPo (lhRunChordEightD idx st) m hp h3 h4) =
      Assn.list (hp + 48) ((lhRunChordEightD idx st).pastes.map fun pc => pc.2.2) *
      Assn.list (hp + 80) (lhRunSphSkelCorners (lhRcD idx st) (lhSpD idx st)) *
      Assn.list (hp + 96) (csrListOffs (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st))) *
      Assn.list h4 (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten *
      Assn.list (hp + 56) ((lhRunChordEightD idx st).pieces h3) *
      Assn.list (hp + 64) ((lhRunChordEightD idx st).sides h3) *
      Assn.list (hp + 72) ((lhRunChordEightD idx st).otns h3) *
      lhRunChordTopPieceTabs (lhRunChordEightD idx st) h3 := by
  show lhRunChordSkelTabs (lhRunChordEightD idx st).rc (lhRunChordEightD idx st).sp
    (lhRunChordTopPo (lhRunChordEightD idx st) m hp h3 h4) = _
  unfold lhRunChordSkelTabs lhRunChordTopPieceTabs LhRunChordEightData.pastes
    LhRunChordEightData.ring
  dsimp only [lhRunChordTopPo]
  ac_rfl

/-- The summary words of the run after the stores (`lhRunChordTop_meta_join` for the chords of
the run). -/
public theorem lhRunChordTop_meta_join_run (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (m : List ℕ) (p hp h3 h4 : ℕ)
    (hm : lhRunChordMeta14 (lhRunChordTopPo (lhRunChordEightD idx st) m hp h3 h4) = m)
    (hlen : m.length = 11) :
    Assn.list p (lhRunChordMeta0 (lhSpD idx st)) *
      (p + 12 ↦ (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length) *
      (p + 13 ↦ hp) * Assn.list (p + 14) m * (p + 25 ↦ hp + 48) * (p + 26 ↦ hp + 80) *
      (p + 27 ↦ hp + 96) * (p + 28 ↦ h4) * (p + 29 ↦ hp + 56) * (p + 30 ↦ hp + 64) *
      (p + 31 ↦ hp + 72) =
    Assn.list p ((lhRunChordTopPo (lhRunChordEightD idx st) m hp h3 h4).metaWords (lhRcD idx st)
      (lhSpD idx st)) :=
  lhRunChordTop_meta_join (lhRcD idx st) (lhRunChordEightD idx st) m p hp h3 h4 _ rfl hm hlen

/-! ## 3. The block -/

/-- The words that the run leaves behind, besides its kept and skeleton tables: the words of the
boundaries, the paths `W` with the words of their call, the two summaries of the paths, the copied
paths, and the words of the chords and of the skeleton. -/
@[expose] public noncomputable def lhRunChordTopJunk (x : LhRunBuildChordPiecesInput)
    (q : List ℕ) (hp h2 : ℕ) (j1 j2 j8 jS : Assn) : Assn :=
  j1 * (lhRunPaths4Assn (lhRunChordPathWDet x.idx x.st 0) (lhRunChordPathWDet x.idx x.st 1)
      (lhRunChordPathWDet x.idx x.st 2) (lhRunChordPathWDet x.idx x.st 3) q * j2) *
    Assn.list (hp + 121) (lhRunPaths4Meta (lhRunChordPathWDet x.idx x.st 0)
      (lhRunChordPathWDet x.idx x.st 1) (lhRunChordPathWDet x.idx x.st 2)
      (lhRunChordPathWDet x.idx x.st 3) q) *
    Assn.list (hp + 133) (lhRunSphChordRailsMeta12 (lhRunChordTopRailsIn x) h2) *
    (lhRunSphChordRailsAssn (lhRunChordTopRailsIn x) h2 *
      Assn.free (h2 + lhRunSphChordRailsUsed (lhRunChordTopRailsIn x))
        (lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st) -
          lhRunSphChordRailsUsed (lhRunChordTopRailsIn x))) *
    j8 * jS

/-- The words that the run leaves behind, in one atom. -/
public theorem lhRunChordTop_junk_fold (x : LhRunBuildChordPiecesInput)
    (q : List ℕ) (hp h2 : ℕ) (j1 j2 j8 jS : Assn) :
    j1 * lhRunPaths4Assn (lhRunChordPathWDet x.idx x.st 0) (lhRunChordPathWDet x.idx x.st 1)
        (lhRunChordPathWDet x.idx x.st 2) (lhRunChordPathWDet x.idx x.st 3) q * j2 *
      Assn.list (hp + 121) (lhRunPaths4Meta (lhRunChordPathWDet x.idx x.st 0)
        (lhRunChordPathWDet x.idx x.st 1) (lhRunChordPathWDet x.idx x.st 2)
        (lhRunChordPathWDet x.idx x.st 3) q) *
      Assn.list (hp + 133) (lhRunSphChordRailsMeta12 (lhRunChordTopRailsIn x) h2) *
      lhRunSphChordRailsAssn (lhRunChordTopRailsIn x) h2 *
      Assn.free (h2 + lhRunSphChordRailsUsed (lhRunChordTopRailsIn x))
        (lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st) -
          lhRunSphChordRailsUsed (lhRunChordTopRailsIn x)) * j8 * jS =
    lhRunChordTopJunk x q hp h2 j1 j2 j8 jS := by
  unfold lhRunChordTopJunk
  ac_rfl

/-- A block is its first `n` words and the rest. -/
private theorem block_step (a n k b : ℕ) (hb : b = a + n) :
    Assn.block a (n + k) = Assn.block a n * Assn.block b k := by
  subst hb; exact Assn.block_add a n k

/-- The block from `hp` to `ret`, cut as the run uses it. -/
private theorem block_cut (hp B h2 U h3 E h4 ret : ℕ) (e2 : hp + 145 + B ≤ h2)
    (e3 : h3 = h2 + U) (e4 : h4 = h3 + E) (e5 : h4 ≤ ret) :
    Assn.block hp (ret - hp) =
      Assn.block hp 48 * Assn.block (hp + 48) 8 * Assn.block (hp + 56) 8 *
      Assn.block (hp + 64) 8 * Assn.block (hp + 72) 8 * Assn.block (hp + 80) 16 *
      Assn.block (hp + 96) 25 * Assn.block (hp + 121) 12 * Assn.block (hp + 133) 12 *
      Assn.block (hp + 145) B * Assn.block (hp + 145 + B) (h2 - (hp + 145 + B)) *
      Assn.block h2 U * Assn.block h3 E * Assn.block h4 (ret - h4) := by
  rw [show ret - hp = 48 + (8 + (8 + (8 + (8 + (16 + (25 + (12 + (12 + (B +
      (h2 - (hp + 145 + B) + (U + (E + (ret - h4))))))))))))) by wr_omega,
    block_step hp 48 _ (hp + 48) rfl, block_step (hp + 48) 8 _ (hp + 56) (by wr_omega),
    block_step (hp + 56) 8 _ (hp + 64) (by wr_omega), block_step (hp + 64) 8 _ (hp + 72) (by wr_omega),
    block_step (hp + 72) 8 _ (hp + 80) (by wr_omega), block_step (hp + 80) 16 _ (hp + 96) (by wr_omega),
    block_step (hp + 96) 25 _ (hp + 121) (by wr_omega),
    block_step (hp + 121) 12 _ (hp + 133) (by wr_omega),
    block_step (hp + 133) 12 _ (hp + 145) (by wr_omega),
    block_step (hp + 145) B _ (hp + 145 + B) rfl,
    block_step (hp + 145 + B) _ _ h2 (by wr_omega), block_step h2 U _ h3 e3,
    block_step h3 E _ h4 e4]
  simp only [mul_assoc]

/-- **The kept tables, the skeleton tables and the words left behind lie in the block from `hp`
to `ret`**, given the blocks of the boundaries (`hB`), of the paths `W` (`hW`), of the eight chords
(`h8`) and of the skeleton (`hS`), and where the calls start: the paths `W` after the boundaries,
the paths at `h2`, the chords at `h3` right after the paths, the skeleton at `h4` right after the
chords. -/
public theorem lhRunChordTop_block (x : LhRunBuildChordPiecesInput) (m q : List ℕ)
    (hp B h2 h3 h4 ret : ℕ) (j1 j2 j8 jS : Assn)
    (hB : lhRunChordBanksKeep (lhSpD x.idx x.st) m * j1 ≤ Assn.block (hp + 145) B)
    (hW : lhRunPaths4Assn (lhRunChordPathWDet x.idx x.st 0) (lhRunChordPathWDet x.idx x.st 1)
        (lhRunChordPathWDet x.idx x.st 2) (lhRunChordPathWDet x.idx x.st 3) q * j2 ≤
      Assn.block (hp + 145 + B) (h2 - (hp + 145 + B)))
    (h8 : (lhRunChordEightD x.idx x.st).out h3 * j8 ≤
      Assn.block h3 (lhRunChordEightD x.idx x.st).space)
    (hS : Assn.list h4 (lhRunSphSkelEdges (lhRcD x.idx x.st) (lhSpD x.idx x.st)).flatten * jS ≤
      Assn.block h4 (ret - h4))
    (hE : (lhRunSphSkelEdges (lhRcD x.idx x.st) (lhSpD x.idx x.st)).length = 24)
    (e2 : hp + 145 + B ≤ h2)
    (e3 : h3 = h2 + lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st))
    (e4 : h4 = h3 + (lhRunChordEightD x.idx x.st).space) (e5 : h4 ≤ ret) :
    lhRunChordKeepTabs (lhSpD x.idx x.st)
        (lhRunChordTopPo (lhRunChordEightD x.idx x.st) m hp h3 h4) *
      lhRunChordSkelTabs (lhRcD x.idx x.st) (lhSpD x.idx x.st)
        (lhRunChordTopPo (lhRunChordEightD x.idx x.st) m hp h3 h4) *
      lhRunChordTopJunk x q hp h2 j1 j2 j8 jS ≤
    Assn.block hp (ret - hp) := by
  have hR : lhRunSphChordRailsAssn (lhRunChordTopRailsIn x) h2 *
      Assn.free (h2 + lhRunSphChordRailsUsed (lhRunChordTopRailsIn x))
        (lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st) -
          lhRunSphChordRailsUsed (lhRunChordTopRailsIn x)) ≤
      Assn.block h2 (lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st)) :=
    lhRunSphChordRailsAssn_le_block _ h2 (le_refl _)
  have l1 : Assn.list hp ((lhRunChordEightD x.idx x.st).desc h3) ≤ Assn.block hp 48 :=
    Assn.list_le_block rfl
  have l2 : Assn.list (hp + 48) ((lhRunChordEightD x.idx x.st).pastes.map fun pc => pc.2.2) ≤
      Assn.block (hp + 48) 8 :=
    Assn.list_le_block (by simp [LhRunChordEightData.pastes, letterHandlePastesDet])
  have l3 : Assn.list (hp + 56) ((lhRunChordEightD x.idx x.st).pieces h3) ≤
      Assn.block (hp + 56) 8 := Assn.list_le_block rfl
  have l4 : Assn.list (hp + 64) ((lhRunChordEightD x.idx x.st).sides h3) ≤
      Assn.block (hp + 64) 8 := Assn.list_le_block rfl
  have l5 : Assn.list (hp + 72) ((lhRunChordEightD x.idx x.st).otns h3) ≤
      Assn.block (hp + 72) 8 := Assn.list_le_block rfl
  have l6 : Assn.list (hp + 80) (lhRunSphSkelCorners (lhRcD x.idx x.st) (lhSpD x.idx x.st)) ≤
      Assn.block (hp + 80) 16 := Assn.list_le_block rfl
  have l7 : Assn.list (hp + 96)
      (csrListOffs (lhRunSphSkelEdges (lhRcD x.idx x.st) (lhSpD x.idx x.st))) ≤
      Assn.block (hp + 96) 25 := Assn.list_le_block (lhRunChordTop_offs_len _ hE)
  have l8 : Assn.list (hp + 121) (lhRunPaths4Meta (lhRunChordPathWDet x.idx x.st 0)
      (lhRunChordPathWDet x.idx x.st 1) (lhRunChordPathWDet x.idx x.st 2)
      (lhRunChordPathWDet x.idx x.st 3) q) ≤ Assn.block (hp + 121) 12 := Assn.list_le_block rfl
  have l9 : Assn.list (hp + 133) (lhRunSphChordRailsMeta12 (lhRunChordTopRailsIn x) h2) ≤
      Assn.block (hp + 133) 12 := Assn.list_le_block rfl
  rw [block_cut hp B h2 _ h3 _ h4 ret e2 e3 e4 e5, lhRunChordTop_skel_tabs]
  refine le_trans (le_of_eq ?_) (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le l1 l2) l3) l4) l5) l6) l7) l8) l9) hB) hW)
    hR) h8) hS)
  have hK := lhRunChordTop_skel_in_run x.idx x.st m hp h3 h4
  calc _ = (lhRunChordKeepTabs (lhSpD x.idx x.st)
          (lhRunChordTopPo (lhRunChordEightD x.idx x.st) m hp h3 h4) *
        lhRunChordTopPieceTabs (lhRunChordEightD x.idx x.st) h3) *
        (Assn.list (hp + 48) ((lhRunChordEightD x.idx x.st).pastes.map fun pc => pc.2.2) *
        Assn.list (hp + 80) (lhRunSphSkelCorners (lhRcD x.idx x.st) (lhSpD x.idx x.st)) *
        Assn.list (hp + 96)
          (csrListOffs (lhRunSphSkelEdges (lhRcD x.idx x.st) (lhSpD x.idx x.st))) *
        Assn.list h4 (lhRunSphSkelEdges (lhRcD x.idx x.st) (lhSpD x.idx x.st)).flatten *
        Assn.list (hp + 56) ((lhRunChordEightD x.idx x.st).pieces h3) *
        Assn.list (hp + 64) ((lhRunChordEightD x.idx x.st).sides h3) *
        Assn.list (hp + 72) ((lhRunChordEightD x.idx x.st).otns h3)) *
        lhRunChordTopJunk x q hp h2 j1 j2 j8 jS := by ac_rfl
    _ = _ := by
      rw [← hK]
      unfold lhRunChordTopJunk
      ac_rfl

end MinorDecomp
