/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordTrace
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPeel
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: One Chord Piece (`lhRunChordOne`)

The program `lhRunBuildChordPieces` builds eight chord pieces of a handle band. Each piece comes
from a path `P` in a refined map: we trace `P` to get its flags `Φ` and its nodes `nds`, close it
into a cycle along the face `Ω`, and peel the map along this cycle. The procedure
`lhRunChordOne` does this for one path, with two calls:

1. `lhRunSphTraceChord`: trace `P`, find the ends of the chord on `Ω`, build the cycle;
2. `lhRunSphPeelEmitChord`: peel the map along the cycle, find the glue flag of the piece, and
   write the piece.

It then writes the six descriptor words of the chord (`LhRunChordPtrs.desc`) and the four words
that the paste of the piece needs: the glue flag and the pointers of the piece, its side and its
`otn` table.

The input `LhRunChordOneIn` names the refined map by the map `M0` and the cells it refines, as
the tables of Stage (c) do (`lhRunRefOneTabs`). The pure facts that the two calls need are
`LhRunChordOneOk`. The result is the piece `lcBuildChordPiece` of the traced path
(`LhRunChordOneIn.pc`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- One chord of a handle band: the graph, the map `M0` and the cells that Stage (c) refines,
the pointers `pt` of the tables of the refined map, the path `P` of the chord with the pointers
`pV`, `pE` of its vertex and edge lists (the pointers are kept in the input, so that the post
gives back the same tables), the face `f` and its boundary `Ω`, and the corner and direction of
the glue flag of the piece. -/
structure LhRunChordOneIn where
  G : Graph
  M0 : NodeMap
  cells : List Cell
  pt : LhRunRefOnePtrs
  P : Path
  pV : ℕ
  pE : ℕ
  f : ℕ
  Ω : List ℕ
  corner : ℕ
  rev : Bool

namespace LhRunChordOneIn

/-- The refined map. -/
def M (x : LhRunChordOneIn) : NodeMap := (letterRefineDet x.M0 x.cells).M

/-- The node table of the refined map (`lhRunRefOneTabs`). -/
def isNodeTab (x : LhRunChordOneIn) : List ℕ := lcNodeMaskDet x.M x.G.n

/-- The edge-to-cell table of the cells (`lhRunRefOneTabs`). -/
def edgeCellTab (x : LhRunChordOneIn) : List ℕ := lcEdgeCellTabDet x.cells x.G.m

/-- The chord table of the refined map (`lhRunRefOneTabs`). -/
def chordTab (x : LhRunChordOneIn) : List ℕ :=
  lcRefineChordTabDet x.M0.F x.M x.cells x.cells.length

/-- The trace `(Φ, nds)` of the path, read from the three tables. -/
def tr (x : LhRunChordOneIn) : List ℕ × List ℕ :=
  tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
    (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)

/-- The position on `Ω` of the first node of the chord. -/
def i1 (x : LhRunChordOneIn) : ℕ := x.Ω.idxOf (x.tr.2.getD 0 0)

/-- The position on `Ω` of the last node of the chord. -/
def i2 (x : LhRunChordOneIn) : ℕ := x.Ω.idxOf (x.tr.2.getLastD 0)

/-- The length of the cycle that closes the chord along `Ω`. -/
def cycLen (x : LhRunChordOneIn) : ℕ :=
  x.tr.1.length + (x.i1 + x.Ω.length - x.i2) % x.Ω.length

/-- The chord piece. -/
noncomputable def pc (x : LhRunChordOneIn) : LetterCrossChordDet :=
  lcBuildChordPiece x.M x.f x.Ω x.tr.1 x.tr.2

end LhRunChordOneIn

/-- **The pure facts that one chord piece needs**: the facts of the pre of
`lhRunSphTraceChordSpec` and of `lhRunSphPeelEmitChordSpec` for this chord, with the bounds on
the words it writes. -/
def LhRunChordOneOk (w : ℕ) (x : LhRunChordOneIn) : Prop :=
  ∃ hf : x.f < x.M.F,
    let cyc := lcChordCycleDet x.M ⟨x.f, hf⟩ x.Ω.length x.i1 x.i2 x.tr.1
    let pl := lcPeelDet x.M cyc.1 cyc.2
    x.P.edges.length + 1 = x.P.verts.length ∧
    (∀ v ∈ x.P.verts, v < x.isNodeTab.length) ∧
    (∀ e ∈ x.P.edges, e < x.edgeCellTab.length ∧
      10 * x.edgeCellTab.getD e 0 + 10 ≤ x.chordTab.length) ∧
    0 < x.Ω.length ∧ 0 < x.tr.2.length ∧ x.i1 < x.Ω.length ∧ x.i2 < x.Ω.length ∧
    (∀ z ∈ x.tr.1, z < x.M.F) ∧
    x.M.IsValid ∧ x.M.eulerChar = 2 ∧ x.M.toMap.IsCycle cyc.1 ∧
    pl.2.2.2 < pl.1.F ∧ pl.1.F ≤ x.M.F ∧
    x.tr.2.getD 0 0 < 2 ^ w ∧ x.tr.2.getLastD 0 < 2 ^ w ∧
    x.i1 + x.Ω.length < 2 ^ w ∧ x.i2 + x.Ω.length < 2 ^ w ∧
    x.corner + 1 < 2 ^ w ∧ x.M.F + 4 < 2 ^ w

/-- Heap words of `lhRunChordOne`: 13 words for the summaries of its two calls, then the words
of the trace, then the words of the peel. -/
def lhRunChordOneSpace (x : LhRunChordOneIn) : ℕ :=
  13 + lhRunSphTraceChordSpace x.P.verts.length x.Ω.length +
    lhRunSphPeelEmitChordSpace x.M.F x.cycLen

/-- Time bound of `lhRunChordOne`. -/
def lhRunChordOneCost (x : LhRunChordOneIn) : ℕ :=
  lhRunSphTraceChordCost x.P.verts.length x.Ω.length +
    lhRunSphPeelEmitChordCost x.M.F x.cycLen + 400

/-- The pointers of the flag and node lists of the chord built from `hp`. -/
def lhRunChordOnePtrs (x : LhRunChordOneIn) (hp : ℕ) : LhRunChordPtrs :=
  ⟨hp + 13, hp + 13 + x.P.verts.length⟩

/-- Where the peel of the chord built from `hp` starts: its side list is there, its `otn` table
`2 F` words later and its piece `3 F` words later. -/
def lhRunChordOneSide (x : LhRunChordOneIn) (hp : ℕ) : ℕ :=
  hp + 13 + lhRunSphTraceChordSpace x.P.verts.length x.Ω.length

/-- The tables of the chord built from `hp` that the stage keeps: its flags and nodes, its piece,
its side and its `otn` table. -/
def lhRunChordOneOut (x : LhRunChordOneIn) (pc : LetterCrossChordDet) (hp : ℕ) : Assn :=
  lhRunChordTabs pc (lhRunChordOnePtrs x hp) *
  Assn.list (lhRunChordOneSide x hp + 3 * x.M.F) pc.piece.encode *
  Assn.list (lhRunChordOneSide x hp) pc.side *
  Assn.list (lhRunChordOneSide x hp + 2 * x.M.F) pc.otn

/-- A name for the words a procedure leaves behind. -/
def lhRunChordJunk (A : Assn) : Assn := A

/-- **One chord piece.** Read the tables of the refined map from its descriptor `pRfD` and the
path from `pP3`, trace the path and peel the map (two calls), then write the six descriptor words
at `pD6`, and the glue flag, the piece, side and `otn` pointers at `pXsI`, `pPcI`, `pSdI`,
`pOtI`. -/
wram_def lhRunChordOne (traceP peelP : ℕ)
    (pRfD, f, pOm, lenOm, pP3, corner, rev, hp, pD6, pXsI, pPcI, pSdI, pOtI) {
  nF := mem[pRfD + 0]
  pT0 := mem[pRfD + 2]
  pT1 := mem[pRfD + 3]
  pT2 := mem[pRfD + 4]
  pLb := mem[pRfD + 5]
  pCh := mem[pRfD + 8]
  pIsNode := mem[pRfD + 9]
  pEdgeCell := mem[pRfD + 10]
  pPV := mem[pP3 + 0]
  lenV := mem[pP3 + 1]
  pPE := mem[pP3 + 2]
  hpP := traceP(pPV, lenV, pPE, pIsNode, pEdgeCell, pCh, pT0, pT1, pT2, f, pOm, lenOm,
    hp + 13, hp)
  pPhi := mem[hp + 0]
  nPhi := mem[hp + 1]
  pNds := mem[hp + 2]
  nNds := mem[hp + 3]
  i1 := mem[hp + 4]
  i2 := mem[hp + 5]
  pCyc := mem[hp + 6]
  cycLen := mem[hp + 7]
  fSide := mem[hp + 8]
  ret := peelP(pT0, pT1, pT2, pLb, nF, pCyc, cycLen, fSide, corner, rev, hpP, hp + 9)
  mem[pD6 + 0] := i1
  mem[pD6 + 1] := i2
  mem[pD6 + 2] := nPhi
  mem[pD6 + 3] := nNds
  mem[pD6 + 4] := pPhi
  mem[pD6 + 5] := pNds
  pEnc := mem[hp + 9]
  pSide := mem[hp + 10]
  pOtn := mem[hp + 11]
  g := mem[hp + 12]
  mem[pXsI + 0] := g
  mem[pPcI + 0] := pEnc
  mem[pSdI + 0] := pSide
  mem[pOtI + 0] := pOtn
  return ret
}

/-- Spec of `lhRunChordOne`. -/
def lhRunChordOneSpec (w : ℕ) : Spec LhRunChordOneIn where
  pre := fun x args =>
    ⨆ (pOm : ℕ) (pP3 : ℕ) (hp : ℕ) (pD6 : ℕ)
      (pXsI : ℕ) (pPcI : ℕ) (pSdI : ℕ) (pOtI : ℕ),
      ⌜args = [x.pt.pDesc, x.f, pOm, x.Ω.length, pP3, x.corner, x.rev.toNat, hp, pD6,
          pXsI, pPcI, pSdI, pOtI] ∧
        LhRunChordOneOk w x ∧ x.pt.Fits x.G x.M0 x.cells w ∧
        pOm + x.Ω.length < 2 ^ w ∧ pP3 + 3 < 2 ^ w ∧
        x.pV + x.P.verts.length < 2 ^ w ∧ x.pE + x.P.edges.length < 2 ^ w ∧
        hp + lhRunChordOneSpace x < 2 ^ w ∧ pD6 + 6 < 2 ^ w ∧ 128 < 2 ^ w⌝ *
      lhRunRefOneTabs x.G x.M0 x.cells x.pt *
      Assn.list pOm x.Ω *
      Assn.list pP3 [x.pV, x.P.verts.length, x.pE] *
      Assn.list x.pV x.P.verts * Assn.list x.pE x.P.edges *
      Assn.free hp (lhRunChordOneSpace x) *
      Assn.free pD6 6 *
      (pXsI ↦ 0) * (pPcI ↦ 0) * (pSdI ↦ 0) * (pOtI ↦ 0)
  post := fun x args ret =>
    ⨆ (junk : Assn) (pOm : ℕ) (pP3 : ℕ) (hp : ℕ)
      (pD6 : ℕ) (pXsI : ℕ) (pPcI : ℕ) (pSdI : ℕ) (pOtI : ℕ),
      let s := lhRunChordOneSide x hp
      ⌜args = [x.pt.pDesc, x.f, pOm, x.Ω.length, pP3, x.corner, x.rev.toNat, hp, pD6,
          pXsI, pPcI, pSdI, pOtI] ∧
        ret = hp + lhRunChordOneSpace x ∧
        lhRunChordOneOut x x.pc hp * junk ≤ Assn.block hp (lhRunChordOneSpace x)⌝ *
      lhRunRefOneTabs x.G x.M0 x.cells x.pt *
      Assn.list pOm x.Ω *
      Assn.list pP3 [x.pV, x.P.verts.length, x.pE] *
      Assn.list x.pV x.P.verts * Assn.list x.pE x.P.edges *
      lhRunChordOneOut x x.pc hp * junk *
      Assn.list pD6 ((lhRunChordOnePtrs x hp).desc x.pc) *
      (pXsI ↦ lhGlueFlag x.pc x.corner x.rev) * (pPcI ↦ s + 3 * x.M.F) *
      (pSdI ↦ s) * (pOtI ↦ s + 2 * x.M.F)

end

/-! ## Facts about one chord -/

namespace LhRunChordOneIn

/-- With `f` a flag of the refined map, the chord piece is the peel of the cycle that the trace
closes. -/
theorem pc_eq (x : LhRunChordOneIn) (hf : x.f < x.M.F) :
    x.pc =
      let cyc := lcChordCycleDet x.M ⟨x.f, hf⟩ x.Ω.length x.i1 x.i2 x.tr.1
      let pl := lcPeelDet x.M cyc.1 cyc.2
      { Φ := x.tr.1, nds := x.tr.2, i1 := x.i1, i2 := x.i2,
        piece := pl.1, side := pl.2.1, otn := pl.2.2.1, bdry := pl.2.2.2 } := by
  simp only [pc, lcBuildChordPiece, hf, ↓reduceDIte]
  rfl

end LhRunChordOneIn

/-! ## The proof -/

/-- The tables of the refined map, cell by cell. -/
theorem lhRunChordOne_tabs_eq (x : LhRunChordOneIn) (pt : LhRunRefOnePtrs) :
    lhRunRefOneTabs x.G x.M0 x.cells pt =
      Assn.list pt.pDesc [x.M.F, x.cells.length, pt.pT0, pt.pT1, pt.pT2, pt.pLb, pt.pFA, pt.pFB,
        pt.pCh, pt.pIsNode, pt.pEdgeCell] *
      Assn.list pt.pT0 (mapT0Table x.M.toMap) *
      Assn.list pt.pT1 (mapT1Table x.M.toMap) *
      Assn.list pt.pT2 (mapT2Table x.M.toMap) *
      Assn.list pt.pLb (nodeMapLabEnc x.M) *
      Assn.list pt.pFA (letterRefineDet x.M0 x.cells).faceAs *
      Assn.list pt.pFB (letterRefineDet x.M0 x.cells).faceBs *
      Assn.list pt.pCh x.chordTab *
      Assn.list pt.pIsNode x.isNodeTab *
      Assn.list pt.pEdgeCell x.edgeCellTab := rfl

/-- The words of `lhRunChordOne`, in the order it uses them. -/
theorem lhRunChordOne_free_split (hp a b : ℕ) :
    Assn.free hp (13 + a + b) =
      Assn.free hp 9 * Assn.free (hp + 9) 4 * Assn.free (hp + 13) a *
        Assn.free (hp + 13 + a) b := by
  rw [Assn.free_add' hp (13 + a) b, Assn.free_add' hp 13 a,
    show Assn.free hp 13 = Assn.free hp 9 * Assn.free (hp + 9) 4 from Assn.free_add' hp 9 4,
    ← Nat.add_assoc]

/-- The node table has one word per vertex. -/
theorem lhRunChordOne_nodeMask_len (M : NodeMap) (n : ℕ) : (lcNodeMaskDet M n).length = n := by
  have hfold : ∀ (ls : List ℕ) (acc : List ℕ),
      (ls.foldl (fun a z => let c := M.labN z;
        if c = 0 then a else if c - 1 < a.length then a.set (c - 1) 1 else a) acc).length =
        acc.length := by
    intro ls; induction ls with
    | nil => intro a; rfl
    | cons z zs ih =>
      intro a; simp only [List.foldl_cons]; rw [ih]
      split_ifs <;> simp
  simp only [lcNodeMaskDet]; rw [hfold, List.length_replicate]

/-- The edge-to-cell table has one word per edge. -/
theorem lhRunChordOne_edgeCell_len (cells : List Cell) (m : ℕ) :
    (lcEdgeCellTabDet cells m).length = m := by
  have hinner : ∀ (es : List ℕ) (k : ℕ) (a : List ℕ),
      (es.foldl (fun a e => if e < a.length then a.set e k else a) a).length = a.length := by
    intro es k; induction es with
    | nil => intro a; rfl
    | cons e es ih => intro a; simp only [List.foldl_cons]; rw [ih]; split_ifs <;> simp
  have houter : ∀ (ks : List ℕ) (a : List ℕ),
      (ks.foldl (fun a k => (cells.getD k emptyCell).edges.foldl
        (fun a e => if e < a.length then a.set e k else a) a) a).length = a.length := by
    intro ks; induction ks with
    | nil => intro a; rfl
    | cons k ks ih => intro a; simp only [List.foldl_cons]; rw [ih, hinner]
  simp only [lcEdgeCellTabDet]; rw [houter, List.length_replicate]

/-- The trace has at most one node per vertex of the path. -/
theorem LhRunChordOneIn.tr_snd_len (x : LhRunChordOneIn) : x.tr.2.length ≤ x.P.verts.length := by
  simp only [LhRunChordOneIn.tr, tracePathDet, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- The trace has one flag fewer than nodes. -/
theorem LhRunChordOneIn.tr_fst_len (x : LhRunChordOneIn) : x.tr.1.length = x.tr.2.length - 1 := by
  simp [LhRunChordOneIn.tr, tracePathDet]

/-- The cycle of the chord has at most `|P.verts| + |Ω|` flags. -/
theorem LhRunChordOneIn.cycLen_le (x : LhRunChordOneIn) (hΩ : 0 < x.Ω.length) :
    x.cycLen ≤ x.P.verts.length + x.Ω.length := by
  have h1 := x.tr_snd_len
  have h2 := x.tr_fst_len
  have h3 : (x.i1 + x.Ω.length - x.i2) % x.Ω.length < x.Ω.length := Nat.mod_lt _ hΩ
  simp only [LhRunChordOneIn.cycLen]
  wr_omega

/-- The tables of the chord, as the trace and the peel leave them. -/
theorem lhRunChordOne_out_eq (x : LhRunChordOneIn) (hf : x.f < x.M.F) (hp s : ℕ)
    (hs : s = lhRunChordOneSide x hp) :
    let cyc := lcChordCycleDet x.M ⟨x.f, hf⟩ x.Ω.length x.i1 x.i2 x.tr.1
    Assn.list (hp + 13) x.tr.1 * Assn.list (hp + 13 + x.P.verts.length) x.tr.2 *
      Assn.list (s + 3 * x.M.F) (lhPeelToChord x.M cyc.1 cyc.2).piece.encode *
      Assn.list s (lhPeelToChord x.M cyc.1 cyc.2).side *
      Assn.list (s + 2 * x.M.F) (lhPeelToChord x.M cyc.1 cyc.2).otn =
    lhRunChordOneOut x x.pc hp := by
  subst hs; rw [x.pc_eq hf]; rfl

/-- The six descriptor words of the chord. -/
theorem lhRunChordOne_desc_eq (x : LhRunChordOneIn) (hf : x.f < x.M.F) (hp : ℕ) :
    (lhRunChordOnePtrs x hp).desc x.pc =
      [x.i1, x.i2, x.tr.1.length, x.tr.2.length, hp + 13, hp + 13 + x.P.verts.length] := by
  rw [x.pc_eq hf]; rfl

/-- The glue flag of the chord is the glue flag of its peel. -/
theorem lhRunChordOne_glue_eq (x : LhRunChordOneIn) (hf : x.f < x.M.F) :
    let cyc := lcChordCycleDet x.M ⟨x.f, hf⟩ x.Ω.length x.i1 x.i2 x.tr.1
    lhGlueFlag (lhPeelToChord x.M cyc.1 cyc.2) x.corner x.rev = lhGlueFlag x.pc x.corner x.rev := by
  rw [x.pc_eq hf]; rfl

/-- The words that one chord piece uses all lie in its block. -/
theorem lhRunChordOne_block (x : LhRunChordOneIn) (hf : x.f < x.M.F) (hp : ℕ)
    (junkT junkP : Assn)
    (hT : Assn.list (hp + 13) x.tr.1 * Assn.list (hp + 13 + x.P.verts.length) x.tr.2 *
        Assn.list (hp + 13 + 2 * x.P.verts.length + x.Ω.length)
          ((lcChordCycleDet x.M ⟨x.f, hf⟩ x.Ω.length x.i1 x.i2 x.tr.1).1.map Fin.val) * junkT ≤
      Assn.block (hp + 13) (lhRunSphTraceChordSpace x.P.verts.length x.Ω.length))
    (hP : let cyc := lcChordCycleDet x.M ⟨x.f, hf⟩ x.Ω.length x.i1 x.i2 x.tr.1
      let s := lhRunChordOneSide x hp
      Assn.list (s + 3 * x.M.F) (lhPeelToChord x.M cyc.1 cyc.2).piece.encode *
        Assn.list s (lhPeelToChord x.M cyc.1 cyc.2).side *
        Assn.list (s + 2 * x.M.F) (lhPeelToChord x.M cyc.1 cyc.2).otn * junkP ≤
      Assn.block s (lhRunSphPeelEmitChordSpace x.M.F x.cycLen))
    (o9 o4 : List ℕ) (h9 : o9.length = 9) (h4 : o4.length = 4) :
    lhRunChordOneOut x x.pc hp * lhRunChordJunk (junkT * junkP * Assn.list hp o9 *
      Assn.list (hp + 9) o4 * Assn.list (hp + 13 + 2 * x.P.verts.length + x.Ω.length)
          ((lcChordCycleDet x.M ⟨x.f, hf⟩ x.Ω.length x.i1 x.i2 x.tr.1).1.map Fin.val)) ≤
    Assn.block hp (lhRunChordOneSpace x) := by
  rw [← lhRunChordOne_out_eq x hf hp (lhRunChordOneSide x hp) rfl]
  dsimp only at hP ⊢
  have h13 : Assn.list hp o9 * Assn.list (hp + 9) o4 ≤ Assn.block hp 13 := by
    rw [show (13 : ℕ) = 9 + 4 from rfl, Assn.block_add]
    exact Assn.mul_le_mul_of_le (Assn.list_le_block h9) (Assn.list_le_block h4)
  have hb : Assn.block hp (lhRunChordOneSpace x) =
      Assn.block hp 13 *
        Assn.block (hp + 13) (lhRunSphTraceChordSpace x.P.verts.length x.Ω.length) *
        Assn.block (lhRunChordOneSide x hp) (lhRunSphPeelEmitChordSpace x.M.F x.cycLen) := by
    simp only [lhRunChordOneSpace, lhRunChordOneSide]
    rw [Assn.block_add, Assn.block_add, ← Nat.add_assoc]
  rw [hb]
  refine le_trans (le_of_eq ?_) (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h13 hT) hP)
  simp only [lhRunChordJunk]
  ac_rfl

set_option maxHeartbeats 1600000 in
/-- **One chord piece meets its spec**, given the trace and the peel by their specs. -/
public theorem lhRunChordOne_meets {w : ℕ} {p : Program} {fn traceP peelP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunChordOne traceP peelP))
    (hTr : Meets w p traceP ((lhRunSphTraceChordSpec w).withCost fun x _ =>
      lhRunSphTraceChordCost x.P.verts.length x.Ω.length))
    (hPe : Meets w p peelP ((lhRunSphPeelEmitChordSpec w).withCost fun x _ =>
      lhRunSphPeelEmitChordCost x.M.F x.C.length)) :
    Meets w p fn ((lhRunChordOneSpec w).withCost fun x _ => lhRunChordOneCost x) := by
  sep_enter x with hOk hpt hpOm hpP3 hpV hpE hhp hpD6 hw
  obtain ⟨hf, hE, hV, hEc, hΩ, hnds, hi1, hi2, hΦ, hMV, hMe, hCyc, hbd, hpF, hw0, hw1, hwi1,
    hwi2, hwc, hwF⟩ := hOk
  obtain ⟨hpD, hpT0, hpT1, hpT2, hpLb, hpFA, hpFB, hpCh, hpIN, hpEC⟩ := hpt
  sep_apply lhRunChordOne_tabs_eq x x.pt
  dsimp only [lhRunChordOneSpace, lhRunChordOneCost] at *
  sep_apply lhRunChordOne_free_split hp (lhRunSphTraceChordSpace x.P.verts.length x.Ω.length)
    (lhRunSphPeelEmitChordSpace x.M.F x.cycLen)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  obtain rfl : nF = x.M.F := hnF
  obtain rfl : pT0 = x.pt.pT0 := hpT0_1
  obtain rfl : pT1 = x.pt.pT1 := hpT1_1
  obtain rfl : pT2 = x.pt.pT2 := hpT2_1
  obtain rfl : pLb = x.pt.pLb := hpLb_1
  obtain rfl : pCh = x.pt.pCh := hpCh_1
  obtain rfl : pIsNode = x.pt.pIsNode := hpIsNode
  obtain rfl : pEdgeCell = x.pt.pEdgeCell := hpEdgeCell
  obtain rfl : pPV = x.pV := hpPV
  obtain rfl : lenV = x.P.verts.length := hlenV
  obtain rfl : pPE = x.pE := hpPE
  have hpT0' : x.pt.pT0 + x.M.F < 2 ^ w := hpT0
  have hpT1' : x.pt.pT1 + x.M.F < 2 ^ w := hpT1
  have hpT2' : x.pt.pT2 + x.M.F < 2 ^ w := hpT2
  have hpLb' : x.pt.pLb + x.M.F < 2 ^ w := hpLb
  have hlIN : x.isNodeTab.length = x.G.n := by
    simp only [LhRunChordOneIn.isNodeTab]; exact lhRunChordOne_nodeMask_len _ _
  have hlEC : x.edgeCellTab.length = x.G.m := by
    simp only [LhRunChordOneIn.edgeCellTab]; exact lhRunChordOne_edgeCell_len _ _
  have hlCh : x.chordTab.length = 10 * x.cells.length := lcRefineChordTabDet_length _ _ _ _
  have hhpT : hp + 13 + lhRunSphTraceChordSpace x.P.verts.length x.Ω.length < 2 ^ w := by
    wr_omega
  have hnds' : 0 < (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2.length := hnds
  have hi1' : List.idxOf ((tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2.getD 0 0) x.Ω < x.Ω.length := hi1
  have hi2' : List.idxOf ((tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2.getLastD 0) x.Ω < x.Ω.length := hi2
  have hw0' : (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2.getD 0 0 < 2 ^ w := hw0
  have hw1' : (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2.getLastD 0 < 2 ^ w := hw1
  have hwi1' : List.idxOf ((tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2.getD 0 0) x.Ω + x.Ω.length < 2 ^ w := hwi1
  have hwi2' : List.idxOf ((tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2.getLastD 0) x.Ω + x.Ω.length < 2 ^ w := hwi2
  sep_step from (⟨x.P, x.isNodeTab, x.edgeCellTab, x.chordTab, x.M, x.f, hf, x.Ω⟩ :
    LhRunSphTraceChordInput)
  have etr : tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab) = x.tr := rfl
  have ei1 : List.idxOf (x.tr.2.getD 0 0) x.Ω = x.i1 := rfl
  have ei2 : List.idxOf (x.tr.2.getLastD 0) x.Ω = x.i2 := rfl
  rw [etr] at h_1 h_2 ⊢
  rw [ei1, ei2] at h_1 h_2 ⊢
  wr_set cyc := lcChordCycleDet x.M ⟨x.f, hf⟩ x.Ω.length x.i1 x.i2 x.tr.1 with hcyc
  have hcl : cyc.1.length = x.cycLen := h_1
  have hcle := x.cycLen_le hΩ
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  obtain rfl : pPhi = hp + 13 := hpPhi
  obtain rfl : nPhi = x.tr.1.length := hnPhi
  obtain rfl : pNds = hp + 13 + x.P.verts.length := hpNds
  obtain rfl : nNds = x.tr.2.length := hnNds
  obtain rfl : i1 = x.i1 := hi1_1
  obtain rfl : i2 = x.i2 := hi2_1
  obtain rfl : pCyc = hp + 13 + 2 * x.P.verts.length + x.Ω.length := hpCyc
  obtain rfl : cycLen = cyc.1.length := hcycLen
  obtain rfl : fSide = cyc.2.1 := hfSide
  sep_apply (show Assn.free (hp + 13 + lhRunSphTraceChordSpace x.P.verts.length x.Ω.length)
      (lhRunSphPeelEmitChordSpace x.M.F x.cycLen) =
      Assn.free hpP (lhRunSphPeelEmitChordSpace x.M.F cyc.1.length) by rw [hcl, hhpP])
  have hhpPe : hpP + lhRunSphPeelEmitChordSpace x.M.F cyc.1.length < 2 ^ w := by
    rw [hcl, hhpP]; wr_omega
  have hpCycW : hp + 13 + 2 * x.P.verts.length + x.Ω.length + cyc.1.length < 2 ^ w := by
    simp only [lhRunSphTraceChordSpace] at hhpT; wr_omega
  sep_step from (⟨x.M, cyc.1, cyc.2, x.corner, x.rev⟩ : LhRunSphPeelEmitChordInput)
  sep_apply (show Assn.free pD6 6 = Assn.list pD6 [0, 0, 0, 0, 0, 0] from rfl)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  obtain rfl : pEnc = hpP + 3 * x.M.F := hpEnc
  have e3 : pSide = hpP := hpSide
  clear hpSide; subst pSide
  obtain rfl : pOtn = hpP + 2 * x.M.F := hpOtn
  obtain rfl : g = lhGlueFlag (lhPeelToChord x.M cyc.1 cyc.2) x.corner x.rev := hg
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.list pD6
      (((((([0, 0, 0, 0, 0, 0].set 0 x.i1).set 1 x.i2).set 2 x.tr.1.length).set 3
        x.tr.2.length).set 4 (hp + 13)).set 5 (hp + 13 + x.P.verts.length)) =
      Assn.list pD6 ((lhRunChordOnePtrs x hp).desc x.pc) by
    rw [lhRunChordOne_desc_eq x hf]; rfl)
  sep_apply (show (pXsI ↦ lhGlueFlag (lhPeelToChord x.M cyc.1 cyc.2) x.corner x.rev) =
      (pXsI ↦ lhGlueFlag x.pc x.corner x.rev) by rw [lhRunChordOne_glue_eq x hf])
  sep_apply lhRunChordOne_out_eq x hf hp hpP hhpP
  have hsd : hpP = lhRunChordOneSide x hp := hhpP
  have hBlk := lhRunChordOne_block x hf hp junk junk_1 h_2 (by rw [hsd, hcl] at h_3; exact h_3)
    [hp + 13, x.tr.1.length, hp + 13 + x.P.verts.length, x.tr.2.length, x.i1, x.i2,
      hp + 13 + 2 * x.P.verts.length + x.Ω.length, cyc.1.length, ↑cyc.2]
    [hpP + 3 * x.M.F, hpP, hpP + 2 * x.M.F,
      lhGlueFlag (lhPeelToChord x.M cyc.1 cyc.2) x.corner x.rev]
    rfl rfl
  rw [show junk = lhRunChordJunk junk from rfl, show junk_1 = lhRunChordJunk junk_1 from rfl]
  sep_apply (show lhRunChordJunk junk * lhRunChordJunk junk_1 *
      Assn.list hp [hp + 13, x.tr.1.length, hp + 13 + x.P.verts.length, x.tr.2.length, x.i1, x.i2,
        hp + 13 + 2 * x.P.verts.length + x.Ω.length, cyc.1.length, ↑cyc.2] *
      Assn.list (hp + 9) [hpP + 3 * x.M.F, hpP, hpP + 2 * x.M.F,
        lhGlueFlag (lhPeelToChord x.M cyc.1 cyc.2) x.corner x.rev] *
      Assn.list (hp + 13 + 2 * x.P.verts.length + x.Ω.length) (List.map Fin.val cyc.1) =
      lhRunChordJunk (junk * junk_1 *
      Assn.list hp [hp + 13, x.tr.1.length, hp + 13 + x.P.verts.length, x.tr.2.length, x.i1, x.i2,
        hp + 13 + 2 * x.P.verts.length + x.Ω.length, cyc.1.length, ↑cyc.2] *
      Assn.list (hp + 9) [hpP + 3 * x.M.F, hpP, hpP + 2 * x.M.F,
        lhGlueFlag (lhPeelToChord x.M cyc.1 cyc.2) x.corner x.rev] *
      Assn.list (hp + 13 + 2 * x.P.verts.length + x.Ω.length) (List.map Fin.val cyc.1)) from rfl)
  have hretE : ret = hp + lhRunChordOneSpace x := by
    simp only [lhRunChordOneSpace]; rw [hret, hcl, hhpP]; wr_omega
  have hcc : lhRunSphPeelEmitChordCost x.M.F cyc.1.length =
      lhRunSphPeelEmitChordCost x.M.F x.cycLen := by rw [hcl]
  sep_apply (lhRunChordOne_tabs_eq x x.pt).symm
  refine SE.ret (v := hp + lhRunChordOneSpace x) (n := 2)
    ((EvalsTo.reg _).congr_val (by simp [argRegs]; wr_omega)) rfl rfl ?_
  sep_exists (lhRunChordJunk (junk * junk_1 *
      Assn.list hp [hp + 13, x.tr.1.length, hp + 13 + x.P.verts.length, x.tr.2.length, x.i1, x.i2,
        hp + 13 + 2 * x.P.verts.length + x.Ω.length, cyc.1.length, ↑cyc.2] *
      Assn.list (hp + 9) [hpP + 3 * x.M.F, hpP, hpP + 2 * x.M.F,
        lhGlueFlag (lhPeelToChord x.M cyc.1 cyc.2) x.corner x.rev] *
      Assn.list (hp + 13 + 2 * x.P.verts.length + x.Ω.length) (List.map Fin.val cyc.1))),
    pOm, pP3, hp, pD6, pXsI, pPcI, pSdI, pOtI

end MinorDecomp
