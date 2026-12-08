/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: Specs of Two Leaves of `lhRunBuildChordPieces`

The program `lhRunBuildChordPieces` (`Nest/BandAlgoLetterHandleRunSphereChordPiecesTop.lean`)
builds the eight chord pieces of a handle band. This file states the specs of two of its callees,
so that the top is proved from these specs. The procedures are proved against them in
`Nest/BandAlgoLetterHandleRunSphereChordPathsW.lean` (`lhRunSphChordPathsW_meets`) and
`Nest/BandAlgoLetterHandleRunSphereChordSkel.lean` (`lhRunSphChordSkel_meets`).

1. `lhRunSphChordPathsW`, with arguments `cylPtr, pCrD, pRc0D, pRc1D, hp, pOut12`: the four
   paths of the chords `W1, …, W4` (`lhRunChordPathWDet`). Each path runs along a leg of one
   radial path, back along an arc of the cycle of the extra level `3n + 2`, and along a leg of
   another radial path. The procedure writes the vertex and edge lists of the four paths in the heap
   from `hp` (`lhRunPaths4Assn`), and the twelve words `[pV, |verts|, pE]` of the four paths at
   `pOut12` (`lhRunPaths4Meta`).
2. `lhRunSphChordSkel`, with arguments `pChDesc, pMeta0, pMeta14, pRc0D, pRc1D, pCorners, pOffs,
   pFlat`: the 16 corners and the 24 edge lists of the prism over the octagon
   (`lhRunSphSkelCorners`, `lhRunSphSkelEdges`). It reads the boundaries, the gaps and the chords
   that the earlier calls built (`lhRunChordKeepTabs`, found through the summary words
   `lhRunChordMeta0` and `lhRunChordMeta14`) and the two rectangles.

Both specs are stated for the data of the run (`Lemma107Idx`, the strip output), so their
procedures prove the pure facts they need from the facts of the run.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. The four paths of the chords `W1, …, W4` -/

/-- The path of the chord `W (j + 1)` of a handle band, for `j < 4`, as in
`letterHandleSphereDet`. It runs along a leg of one radial path (from its contact with the cycle of
the extra level `3n + 2` to its cut on the hole), back along an arc of that cycle, and along a leg
of another radial path. -/
noncomputable def lhRunChordPathWDet (idx : Lemma107Idx) (st : LetterHandleStripOut) (j : ℕ) :
    Path :=
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx st
  let G := idx.S.graph; let n := idx.n
  let radX := lhRadXDet idx rc; let radY := lhRadYDet idx rc
  let fX (φ : Fin 2) (k : ℕ) : ℕ := bandCutDet (radX φ k) cr.ring.omMask
  let fY (φ : Fin 2) (k : ℕ) : ℕ := bandCutDet (radY φ k) cr.ring.omMask
  let ringAt := lhRingAtDet idx cr
  let ax (i : ℕ) (φ : Fin 2) (k : ℕ) : ℕ :=
    lastIdxInMask (markListMask G.n (ringAt i).verts) (radX φ k).verts
  let ay (i : ℕ) (φ : Fin 2) (k : ℕ) : ℕ :=
    lastIdxInMask (markListMask G.n (ringAt i).verts) (radY φ k).verts
  let ex := 3 * n + 2; let aS := 2 + ex; let bS := 8 * n - 3 - ex
  let arcX := lhLevelArcsDet G.n n radX radY (ringAt ex) ex
  let legX (φ : Fin 2) (k : ℕ) : Path := (radX φ k).subpath (ax ex φ k) (fX φ k)
  let legY (φ : Fin 2) (k : ℕ) : Path := (radY φ k).subpath (ay ex φ k) (fY φ k)
  match j with
  | 0 => ((legX 1 aS).reverse.append arcX.1.reverse).append (legX 0 bS)
  | 1 => ((legY 0 bS).reverse.append arcX.2.1.reverse).append (legX 1 bS)
  | 2 => ((legY 1 bS).reverse.append arcX.2.2.1.reverse).append (legY 0 aS)
  | _ => ((legX 0 aS).reverse.append arcX.2.2.2.reverse).append (legY 1 aS)

/-- The vertex and edge lists of four paths `P0, …, P3`, at the pointers
`q = [pV0, pE0, pV1, pE1, pV2, pE2, pV3, pE3]`. -/
def lhRunPaths4Assn (P0 P1 P2 P3 : Path) (q : List ℕ) : Assn :=
  Assn.list (q.getD 0 0) P0.verts * Assn.list (q.getD 1 0) P0.edges *
  Assn.list (q.getD 2 0) P1.verts * Assn.list (q.getD 3 0) P1.edges *
  Assn.list (q.getD 4 0) P2.verts * Assn.list (q.getD 5 0) P2.edges *
  Assn.list (q.getD 6 0) P3.verts * Assn.list (q.getD 7 0) P3.edges

/-- The twelve words `[pV, |verts|, pE]` of four paths at the pointers `q`
(as in `lhRunPaths4Assn`). -/
def lhRunPaths4Meta (P0 P1 P2 P3 : Path) (q : List ℕ) : List ℕ :=
  [q.getD 0 0, P0.verts.length, q.getD 1 0, q.getD 2 0, P1.verts.length, q.getD 3 0,
   q.getD 4 0, P2.verts.length, q.getD 5 0, q.getD 6 0, P3.verts.length, q.getD 7 0]

/-- The eight lists of `lhRunPaths4Assn P0 P1 P2 P3 q` end at or before `e`. -/
def LhRunPaths4In (P0 P1 P2 P3 : Path) (q : List ℕ) (e : ℕ) : Prop :=
  q.getD 0 0 + P0.verts.length ≤ e ∧ q.getD 1 0 + P0.edges.length ≤ e ∧
  q.getD 2 0 + P1.verts.length ≤ e ∧ q.getD 3 0 + P1.edges.length ≤ e ∧
  q.getD 4 0 + P2.verts.length ≤ e ∧ q.getD 5 0 + P2.edges.length ≤ e ∧
  q.getD 6 0 + P3.verts.length ≤ e ∧ q.getD 7 0 + P3.edges.length ≤ e

/-- Input of `lhRunSphChordPathsW`: the run data and the tables it reads. -/
structure LhRunSphChordPathsWInput where
  idx : Lemma107Idx
  st : LetterHandleStripOut
  pIn : LhRunInputPtrs
  pCr : LhRunCropPtrs
  pRc0 : LhRunRectPtrs
  pRc1 : LhRunRectPtrs

/-- Heap words that `lhRunSphChordPathsW` may use. -/
noncomputable def lhRunSphChordPathsWSpace (idx : Lemma107Idx) : ℕ :=
  10 * (idx.S.graph.n + idx.S.graph.m + idx.cylEnc.length + 1)

/-- Time bound of `lhRunSphChordPathsW`. -/
noncomputable def lhRunSphChordPathsWCost (idx : Lemma107Idx) : ℕ :=
  1000 * (idx.S.graph.n + idx.S.graph.m + idx.cylEnc.length + 1)

/-- **Spec of `lhRunSphChordPathsW`.** It reads the cylinder words, the
restriction tables and the two rectangles, and writes the four paths `lhRunChordPathWDet idx st j`,
`j < 4`, in the heap from `hp`, with their twelve summary words at `pOut12`. Every word it uses
lies in `Assn.block hp (ret - hp)`. -/
def lhRunSphChordPathsWSpec (w : ℕ) : Spec LhRunSphChordPathsWInput where
  pre := fun x args =>
    ⨆ (hp : ℕ) (pOut12 : ℕ),
      let rc := lhRcD x.idx x.st
      ⌜args = [x.pIn.cylPtr, x.pCr.pDesc, x.pRc0.pDesc, x.pRc1.pDesc, hp, pOut12] ∧
        x.idx.ℓ = .handle ∧ Lemma107Pre wallBandStepD x.idx ∧ lhRunStripPost x.idx x.st ∧
        x.pIn.Fits x.idx w ∧ x.pCr.Fits x.idx w ∧
        x.pRc0.Fits x.idx.S.graph (rc 0) w ∧ x.pRc1.Fits x.idx.S.graph (rc 1) w ∧
        hp + lhRunSphChordPathsWSpace x.idx < 2 ^ w ∧ pOut12 + 12 < 2 ^ w ∧ 128 < 2 ^ w⌝ *
      lhRunInputTabs x.idx x.pIn *
      lhRunCropTabs x.idx x.pCr *
      lhRunRectTabs x.idx.S.graph (rc 0) x.pRc0 *
      lhRunRectTabs x.idx.S.graph (rc 1) x.pRc1 *
      Assn.free hp (lhRunSphChordPathsWSpace x.idx) *
      Assn.free pOut12 12
  post := fun x args ret =>
    ⨆ (hp : ℕ) (pOut12 : ℕ) (q : List ℕ) (junk : Assn),
      let rc := lhRcD x.idx x.st
      let space := lhRunSphChordPathsWSpace x.idx
      let P := lhRunChordPathWDet x.idx x.st
      ⌜args = [x.pIn.cylPtr, x.pCr.pDesc, x.pRc0.pDesc, x.pRc1.pDesc, hp, pOut12] ∧
        hp ≤ ret ∧ ret ≤ hp + space ∧ LhRunPaths4In (P 0) (P 1) (P 2) (P 3) q ret ∧
        lhRunPaths4Assn (P 0) (P 1) (P 2) (P 3) q * junk ≤ Assn.block hp (ret - hp)⌝ *
      lhRunInputTabs x.idx x.pIn *
      lhRunCropTabs x.idx x.pCr *
      lhRunRectTabs x.idx.S.graph (rc 0) x.pRc0 *
      lhRunRectTabs x.idx.S.graph (rc 1) x.pRc1 *
      lhRunPaths4Assn (P 0) (P 1) (P 2) (P 3) q *
      junk *
      Assn.free ret (hp + space - ret) *
      Assn.list pOut12 (lhRunPaths4Meta (P 0) (P 1) (P 2) (P 3) q)

/-! ## 2. The corners and edge lists of the prism over the octagon -/

/-- The summary words `0..11` of `lhRunBuildChordPieces`: the lengths of the boundaries, of the
rotated hole and of the gaps, and the flag `fa` (the first twelve words of
`LhRunChordBuildPtrs.metaWords`). -/
def lhRunChordMeta0 (sp : LetterHandleSphereDet) : List ℕ :=
  [(sp.Xb 0).length, (sp.Yb 0).length, (sp.Λ 0).length,
   (sp.Xb 1).length, (sp.Yb 1).length, (sp.Λ 1).length,
   sp.Ωc.length, sp.inG1.length, sp.inG2.length, sp.inG3.length, sp.inG4.length, sp.fa]

/-- The summary words `14..24` of `lhRunBuildChordPieces`: the pointers of the boundaries, of the
rotated hole and of the gaps. -/
def lhRunChordMeta14 (po : LhRunChordBuildPtrs) : List ℕ :=
  [po.pXbA, po.pYbA, po.pLamA, po.pXbB, po.pYbB, po.pLamB,
   po.pOmC, po.pInG1, po.pInG2, po.pInG3, po.pInG4]

/-- Input of `lhRunSphChordSkel`: the run data, the two rectangles, and the pointers of the
chord tables (`po`; the skeleton reads its boundaries, gaps and chords, and writes its corners,
offsets and flat list at `po.pCorners`, `po.pOffs`, `po.pFlat`). -/
structure LhRunSphChordSkelInput where
  idx : Lemma107Idx
  st : LetterHandleStripOut
  pRc0 : LhRunRectPtrs
  pRc1 : LhRunRectPtrs
  po : LhRunChordBuildPtrs

/-- Heap words from `po.pFlat` that `lhRunSphChordSkel` may use (the flat list first). -/
noncomputable def lhRunSphChordSkelSpace (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  2 * ((lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length + idx.S.graph.n + 1)

/-- Time bound of `lhRunSphChordSkel`. -/
noncomputable def lhRunSphChordSkelCost (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  1000 * ((lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length + idx.S.graph.n + 1)

/-- **Spec of `lhRunSphChordSkel`.** From the boundaries, gaps and chords
(`lhRunChordKeepTabs`) and the two rectangles, it writes the 16 corners at `po.pCorners`, the 25
offsets of the 24 edge lists at `po.pOffs`, and their flat list at `po.pFlat`. Every word it uses
from `po.pFlat` on lies in `Assn.block po.pFlat (ret - po.pFlat)`. -/
def lhRunSphChordSkelSpec (w : ℕ) : Spec LhRunSphChordSkelInput where
  pre := fun x args =>
    ⨆ (pMeta0 : ℕ) (pMeta14 : ℕ),
      let rc := lhRcD x.idx x.st
      let sp := lhSpD x.idx x.st
      let space := lhRunSphChordSkelSpace x.idx x.st
      ⌜args = [x.po.pChDesc, pMeta0, pMeta14, x.pRc0.pDesc, x.pRc1.pDesc,
          x.po.pCorners, x.po.pOffs, x.po.pFlat] ∧
        x.idx.ℓ = .handle ∧ Lemma107Pre wallBandStepD x.idx ∧ lhRunStripPost x.idx x.st ∧
        x.pRc0.Fits x.idx.S.graph (rc 0) w ∧ x.pRc1.Fits x.idx.S.graph (rc 1) w ∧
        x.po.Fits rc sp w ∧ x.po.pFlat + space < 2 ^ w ∧
        pMeta0 + 12 < 2 ^ w ∧ pMeta14 + 11 < 2 ^ w ∧ 128 < 2 ^ w⌝ *
      lhRunRectTabs x.idx.S.graph (rc 0) x.pRc0 *
      lhRunRectTabs x.idx.S.graph (rc 1) x.pRc1 *
      lhRunChordKeepTabs sp x.po *
      Assn.list pMeta0 (lhRunChordMeta0 sp) *
      Assn.list pMeta14 (lhRunChordMeta14 x.po) *
      Assn.free x.po.pCorners 16 *
      Assn.free x.po.pOffs 25 *
      Assn.free x.po.pFlat space
  post := fun x args ret =>
    ⨆ (pMeta0 : ℕ) (pMeta14 : ℕ) (junk : Assn),
      let rc := lhRcD x.idx x.st
      let sp := lhSpD x.idx x.st
      let space := lhRunSphChordSkelSpace x.idx x.st
      let edges := lhRunSphSkelEdges rc sp
      ⌜args = [x.po.pChDesc, pMeta0, pMeta14, x.pRc0.pDesc, x.pRc1.pDesc,
          x.po.pCorners, x.po.pOffs, x.po.pFlat] ∧
        x.po.pFlat + edges.flatten.length ≤ ret ∧ ret ≤ x.po.pFlat + space ∧
        Assn.list x.po.pFlat edges.flatten * junk ≤ Assn.block x.po.pFlat (ret - x.po.pFlat)⌝ *
      lhRunRectTabs x.idx.S.graph (rc 0) x.pRc0 *
      lhRunRectTabs x.idx.S.graph (rc 1) x.pRc1 *
      lhRunChordKeepTabs sp x.po *
      Assn.list pMeta0 (lhRunChordMeta0 sp) *
      Assn.list pMeta14 (lhRunChordMeta14 x.po) *
      Assn.list x.po.pCorners (lhRunSphSkelCorners rc sp) *
      Assn.list x.po.pOffs (csrListOffs edges) *
      Assn.list x.po.pFlat edges.flatten *
      junk *
      Assn.free ret (x.po.pFlat + space - ret)

end

end MinorDecomp
