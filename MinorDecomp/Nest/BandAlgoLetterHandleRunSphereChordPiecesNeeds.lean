/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesEightSpec
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordBanks
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordCopyRails
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: The Pure Facts of `lhRunBuildChordPieces`

The program `lhRunBuildChordPieces` (`Nest/BandAlgoLetterHandleRunSphereChordPiecesTop.lean`)
builds the eight chord pieces of a handle band with five calls: the boundaries and gaps
(`lhRunSphChordBanks`), the four paths `W` (`lhRunSphChordPathsW`), the four paths of the extra
level (`lhRunSphChordCopyRails`), the eight chords (`lhRunChordEight`) and the skeleton of the
prism (`lhRunSphChordSkel`). Its proof takes the facts about the run data that these calls need
from one hypothesis, `LhRunChordPiecesNeedsOfPre`, stated here. It says that the pure facts
of the pre of `lhRunBuildChordPiecesSpec` give `LhRunChordPiecesNeeds`.

The data of the chords is `lhRunChordEightD idx st`: the paths `W` of `lhRunChordPathWDet`, and
the paths `3 n + 4` and `5 n - 5` of the two rectangles, the second read backwards (`aS` and `bS`
of `letterHandleSphereDet`, with `ex = 3 n + 2`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The eight paths of the chords of a handle band: the four paths `W` (`lhRunChordPathWDet`),
then the paths `3 n + 4` and `5 n - 5` (read backwards) of rectangle `0`, then those of
rectangle `1`, as `lhRunSphChordCopyRails` copies them. -/
noncomputable def lhRunChordPathsD (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ → Path
  | 0 => lhRunChordPathWDet idx st 0
  | 1 => lhRunChordPathWDet idx st 1
  | 2 => lhRunChordPathWDet idx st 2
  | 3 => lhRunChordPathWDet idx st 3
  | 4 => (lhRcD idx st 0).rails_S.getD (3 * idx.n + 4) ⟨[], []⟩
  | 5 => ((lhRcD idx st 0).rails_S.getD (5 * idx.n - 5) ⟨[], []⟩).reverse
  | 6 => (lhRcD idx st 1).rails_S.getD (3 * idx.n + 4) ⟨[], []⟩
  | _ => ((lhRcD idx st 1).rails_S.getD (5 * idx.n - 5) ⟨[], []⟩).reverse

/-- The data of the eight chords of a handle band (`LhRunChordEightData`). -/
noncomputable def lhRunChordEightD (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    LhRunChordEightData :=
  ⟨idx.S.graph, (letterHandleCropDet idx).ring.M_out, (letterHandleCropDet idx).ring.outerCells,
    lhRcD idx st, lhSpD idx st, lhRunChordPathsD idx st⟩

/-- The input of `lhRunSphChordCopyRails` for a handle band, without room. -/
noncomputable def lhRunChordRails0 (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    LhRunSphChordCopyRailsInput :=
  ⟨(lhRcD idx st 0).rails_S, (lhRcD idx st 1).rails_S, 3 * idx.n + 4, 5 * idx.n - 5, 0⟩

/-- The input of `lhRunSphChordCopyRails` for a handle band, with room for exactly the words of
the four paths. -/
noncomputable def lhRunChordRailsD (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    LhRunSphChordCopyRailsInput :=
  ⟨(lhRcD idx st 0).rails_S, (lhRcD idx st 1).rails_S, 3 * idx.n + 4, 5 * idx.n - 5,
    lhRunSphChordRailsUsed (lhRunChordRails0 idx st)⟩

/-- Room in the block of one chord (`lhRunChordOneSpace`) for its flag and node lists (from
word `13`), and for its piece, side and `otn` table (after the words of the trace). -/
def LhRunChordOneRoom (c : LhRunChordOneIn) : Prop :=
  13 + c.pc.Φ.length ≤ lhRunChordOneSpace c ∧
  13 + c.P.verts.length + c.pc.nds.length ≤ lhRunChordOneSpace c ∧
  13 + lhRunSphTraceChordSpace c.P.verts.length c.Ω.length + 3 * c.M.F + 1 +
    4 * c.pc.piece.F ≤ lhRunChordOneSpace c ∧
  13 + lhRunSphTraceChordSpace c.P.verts.length c.Ω.length + c.pc.side.length ≤
    lhRunChordOneSpace c ∧
  13 + lhRunSphTraceChordSpace c.P.verts.length c.Ω.length + 2 * c.M.F + c.pc.otn.length ≤
    lhRunChordOneSpace c

/-- The boundaries, the rotated hole and the gaps of `sp`, at the eleven pointers `m` (in the order
of `lhRunChordMeta14`). -/
def lhRunChordBanksKeep (sp : LetterHandleSphereDet) (m : List ℕ) : Assn :=
  Assn.list (m.getD 0 0) (sp.Xb 0) * Assn.list (m.getD 1 0) (sp.Yb 0) *
  Assn.list (m.getD 2 0) (sp.Λ 0) *
  Assn.list (m.getD 3 0) (sp.Xb 1) * Assn.list (m.getD 4 0) (sp.Yb 1) *
  Assn.list (m.getD 5 0) (sp.Λ 1) *
  Assn.list (m.getD 6 0) sp.Ωc * Assn.list (m.getD 7 0) sp.inG1 *
  Assn.list (m.getD 8 0) sp.inG2 * Assn.list (m.getD 9 0) sp.inG3 *
  Assn.list (m.getD 10 0) sp.inG4

/-- The four parts of the rotated hole between the boundaries (the facts `hPart1`, …, `hPart4` of
`LhRunSphChordBanksValid`). -/
def LhRunChordBanksParts (rc0 rc1 : LetterCrossRectDet) (Ω_g : List ℕ) : Prop :=
  ([rc0.x1] ++ rc0.inX ++ [rc0.xR]).length ≤ (Ω_g.rotate (Ω_g.idxOf rc0.x1)).idxOf rc1.x1 ∧
  (Ω_g.rotate (Ω_g.idxOf rc0.x1)).idxOf rc1.x1 + ([rc1.x1] ++ rc1.inX ++ [rc1.xR]).length ≤
    (Ω_g.rotate (Ω_g.idxOf rc0.x1)).idxOf rc0.yR ∧
  (Ω_g.rotate (Ω_g.idxOf rc0.x1)).idxOf rc0.yR + ([rc0.yR] ++ rc0.inY ++ [rc0.y1]).length ≤
    (Ω_g.rotate (Ω_g.idxOf rc0.x1)).idxOf rc1.yR ∧
  (Ω_g.rotate (Ω_g.idxOf rc0.x1)).idxOf rc1.yR + ([rc1.yR] ++ rc1.inY ++ [rc1.y1]).length ≤
    Ω_g.length

/-- **The pure facts of `lhRunBuildChordPieces`.** Here `cr`, `rc`, `sp` are the restricted graph,
the two rectangles and the sphere data of the run, and `d := lhRunChordEightD idx st`.

* Boundaries: the hole flag is a flag of the refined annulus, the boundaries split the rotated hole
  into four parts, the corners are nodes, and the summary words and tables of `lhRunSphChordBanks`
  are those of `sp`, with the lengths of its boundaries, hole and gaps.
* Paths: each rectangle has `8 n` paths, `n ≥ 10`, and the four paths of the extra level have one
  edge less than vertices.
* Chords: the eight chords meet `LhRunChordEightData.Ok`, and each has room in its block
  (`LhRunChordOneRoom`).
* Skeleton: the prism has `24` edge lists.
* Space and time: the five calls fit in `lhRunBuildChordPiecesSpace` (with `145` words of
  output) and in `lhRunBuildChordPiecesCost` (with `600` steps of their own). -/
structure LhRunChordPiecesNeeds (w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    Prop where
  n_ge : 10 ≤ idx.n
  hole_lt : (letterHandleCropDet idx).ring.hole_out < (lhRfA idx).M.F
  parts : LhRunChordBanksParts (lhRcD idx st 0) (lhRcD idx st 1)
    (letterHandleCropDet idx).ring.Ω_g
  corners : ∀ φ : Fin 2, (lhRcD idx st φ).x1 < idx.S.graph.n ∧
    (lhRcD idx st φ).xR < idx.S.graph.n ∧ (lhRcD idx st φ).yR < idx.S.graph.n ∧
    (lhRcD idx st φ).y1 < idx.S.graph.n
  meta0 : lhRunSphChordBanksMeta0 (lhRcD idx st 0) (lhRcD idx st 1)
      (letterHandleCropDet idx).ring.Ω_g (lhRfA idx).M
      ⟨(letterHandleCropDet idx).ring.hole_out, hole_lt⟩ =
    lhRunChordMeta0 (lhSpD idx st)
  banks : ∀ h : ℕ,
    lhRunSphChordBanksOutAssn h (lhRcD idx st 0) (lhRcD idx st 1)
        (letterHandleCropDet idx).ring.Ω_g =
      lhRunChordBanksKeep (lhSpD idx st)
        (lhRunSphChordBanksMeta14 h (lhRcD idx st 0) (lhRcD idx st 1)
          (letterHandleCropDet idx).ring.Ω_g.length)
  xb_len : ∀ φ : Fin 2, ((lhSpD idx st).Xb φ).length = (lhRcD idx st φ).inX.length + 2
  yb_len : ∀ φ : Fin 2, ((lhSpD idx st).Yb φ).length = (lhRcD idx st φ).inY.length + 2
  lam_len : ∀ φ : Fin 2, ((lhSpD idx st).Λ φ).length =
    (lhRcD idx st φ).inX.length + 2 + (lhRcD idx st φ).inR.length +
      ((lhRcD idx st φ).inY.length + 2) + (lhRcD idx st φ).inL.length
  om_len : (lhSpD idx st).Ωc.length = (letterHandleCropDet idx).ring.Ω_g.length
  gap_len : (lhSpD idx st).inG1.length ≤ (letterHandleCropDet idx).ring.Ω_g.length ∧
    (lhSpD idx st).inG2.length ≤ (letterHandleCropDet idx).ring.Ω_g.length ∧
    (lhSpD idx st).inG3.length ≤ (letterHandleCropDet idx).ring.Ω_g.length ∧
    (lhSpD idx st).inG4.length ≤ (letterHandleCropDet idx).ring.Ω_g.length
  rails_len : ∀ φ : Fin 2, (lhRcD idx st φ).rails_S.length = 8 * idx.n
  rails_e : ∀ φ : Fin 2,
    ((lhRcD idx st φ).rails_S.getD (3 * idx.n + 4) ⟨[], []⟩).edges.length + 1 =
      ((lhRcD idx st φ).rails_S.getD (3 * idx.n + 4) ⟨[], []⟩).verts.length ∧
    ((lhRcD idx st φ).rails_S.getD (5 * idx.n - 5) ⟨[], []⟩).edges.length + 1 =
      ((lhRcD idx st φ).rails_S.getD (5 * idx.n - 5) ⟨[], []⟩).verts.length
  ok : (lhRunChordEightD idx st).Ok w
  room : ∀ k < 8, LhRunChordOneRoom ((lhRunChordEightD idx st).chord k)
  edges_len : (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).length = 24
  space : 145 + lhRunSphChordBanksSpace (lhRcD idx st 0) (lhRcD idx st 1)
      (letterHandleCropDet idx).ring.Ω_g.length +
    lhRunSphChordPathsWSpace idx + lhRunSphChordRailsUsed (lhRunChordRails0 idx st) +
    (lhRunChordEightD idx st).space + lhRunSphChordSkelSpace idx st ≤
    lhRunBuildChordPiecesSpace idx st
  cost : lhRunSphChordBanksCost (lhRcD idx st 0) (lhRcD idx st 1)
      (letterHandleCropDet idx).ring.Ω_g.length +
    lhRunSphChordPathsWCost idx + lhRunSphChordCopyRailsCost (lhRunChordRailsD idx st) +
    (lhRunChordEightD idx st).cost + lhRunSphChordSkelCost idx st + 600 ≤
    lhRunBuildChordPiecesCost idx st

/-- **The pure part of the pre of `lhRunBuildChordPiecesSpec` gives the facts of
`lhRunBuildChordPieces`.** For every word size `w`, letter step `idx`, strip output `st`, table
pointers and heap words `hp` and `rem`: if the pure facts of the pre of
`lhRunBuildChordPiecesSpec` hold, then `LhRunChordPiecesNeeds w idx st` holds. -/
def LhRunChordPiecesNeedsOfPre : Prop :=
  ∀ (w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (pIn : LhRunInputPtrs)
    (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs) (pRf : LhRunRefinePtrs) (hp rem : ℕ),
    idx.ℓ = .handle → Lemma107Pre wallBandStepD idx → lhRunStripPost idx st →
    pIn.Fits idx w → pCr.Fits idx w →
    pRc0.Fits idx.S.graph (lhRcD idx st 0) w → pRc1.Fits idx.S.graph (lhRcD idx st 1) w →
    pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) w →
    hp + lhRunBuildChordPiecesSpace idx st + rem < 2 ^ w → 128 < 2 ^ w →
    LhRunChordPiecesNeeds w idx st

end

end MinorDecomp
