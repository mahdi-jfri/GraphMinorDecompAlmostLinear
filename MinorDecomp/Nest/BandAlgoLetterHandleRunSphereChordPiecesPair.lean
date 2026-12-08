/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesOne
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: Two Chord Pieces of One Map (`lhRunChordPair`)

The eight chord pieces of a handle band come in four pairs. The two pieces of a pair live in the
same refined map, close along the same face `Ω` from the same flag `f`, and glue in the same
direction. They differ only in their path and their corner. The procedure `lhRunChordPair` builds
the two pieces of a pair with two calls of `lhRunChordOne`, one after the other on the heap.

The input `LhRunChordPairIn` holds the shared data once. Its two chords are `LhRunChordPairIn.a`
and `LhRunChordPairIn.b`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Two chords of the same map: the shared graph, map, cells, table pointers, flag, face and
direction, and the path (with the pointers of its vertex and edge lists) and corner of each
chord. -/
structure LhRunChordPairIn where
  G : Graph
  M0 : NodeMap
  cells : List Cell
  pt : LhRunRefOnePtrs
  f : ℕ
  Ω : List ℕ
  rev : Bool
  Pa : Path
  pVa : ℕ
  pEa : ℕ
  ca : ℕ
  Pb : Path
  pVb : ℕ
  pEb : ℕ
  cb : ℕ

namespace LhRunChordPairIn

/-- The first chord of the pair. -/
def a (y : LhRunChordPairIn) : LhRunChordOneIn :=
  ⟨y.G, y.M0, y.cells, y.pt, y.Pa, y.pVa, y.pEa, y.f, y.Ω, y.ca, y.rev⟩

/-- The second chord of the pair. -/
def b (y : LhRunChordPairIn) : LhRunChordOneIn :=
  ⟨y.G, y.M0, y.cells, y.pt, y.Pb, y.pVb, y.pEb, y.f, y.Ω, y.cb, y.rev⟩

end LhRunChordPairIn

/-- Heap words of `lhRunChordPair`: the words of the first chord, then those of the second. -/
def lhRunChordPairSpace (y : LhRunChordPairIn) : ℕ :=
  lhRunChordOneSpace y.a + lhRunChordOneSpace y.b

/-- Time bound of `lhRunChordPair`. -/
def lhRunChordPairCost (y : LhRunChordPairIn) : ℕ :=
  lhRunChordOneCost y.a + lhRunChordOneCost y.b + 100

/-- **Two chord pieces of one map.** The path words of the two chords are at `pP6` and
`pP6 + 3`, and their descriptors go to `pD12` and `pD12 + 6`. The second chord starts on the heap
where the first one ends. -/
wram_def lhRunChordPair (oneP : ℕ)
    (pRfD, f, pOm, lenOm, pP6, cA, cB, rev, hp, pD12, pXsA, pPcA, pSdA, pOtA, pXsB, pPcB, pSdB,
      pOtB) {
  hp1 := oneP(pRfD, f, pOm, lenOm, pP6, cA, rev, hp, pD12, pXsA, pPcA, pSdA, pOtA)
  ret := oneP(pRfD, f, pOm, lenOm, pP6 + 3, cB, rev, hp1, pD12 + 6, pXsB, pPcB, pSdB, pOtB)
  return ret
}

/-- Spec of `lhRunChordPair`: the two specs of `lhRunChordOne`, one after the other. -/
def lhRunChordPairSpec (w : ℕ) : Spec LhRunChordPairIn where
  pre := fun y args =>
    ⨆ (pOm : ℕ) (pP6 : ℕ) (hp : ℕ) (pD12 : ℕ) (pXsA : ℕ) (pPcA : ℕ) (pSdA : ℕ) (pOtA : ℕ) (pXsB : ℕ) (pPcB : ℕ)
      (pSdB : ℕ) (pOtB : ℕ),
      ⌜args = [y.a.pt.pDesc, y.a.f, pOm, y.a.Ω.length, pP6, y.a.corner, y.b.corner, y.a.rev.toNat,
          hp, pD12, pXsA, pPcA, pSdA, pOtA, pXsB, pPcB, pSdB, pOtB] ∧
        LhRunChordOneOk w y.a ∧ LhRunChordOneOk w y.b ∧ y.a.pt.Fits y.a.G y.a.M0 y.a.cells w ∧
        pOm + y.a.Ω.length < 2 ^ w ∧ pP6 + 6 < 2 ^ w ∧
        y.a.pV + y.a.P.verts.length < 2 ^ w ∧ y.a.pE + y.a.P.edges.length < 2 ^ w ∧
        y.b.pV + y.b.P.verts.length < 2 ^ w ∧ y.b.pE + y.b.P.edges.length < 2 ^ w ∧
        hp + lhRunChordPairSpace y < 2 ^ w ∧ pD12 + 12 < 2 ^ w ∧ 128 < 2 ^ w⌝ *
      lhRunRefOneTabs y.a.G y.a.M0 y.a.cells y.a.pt *
      Assn.list pOm y.a.Ω *
      Assn.list pP6 [y.a.pV, y.a.P.verts.length, y.a.pE, y.b.pV, y.b.P.verts.length, y.b.pE] *
      Assn.list y.a.pV y.a.P.verts * Assn.list y.a.pE y.a.P.edges *
      Assn.list y.b.pV y.b.P.verts * Assn.list y.b.pE y.b.P.edges *
      Assn.free hp (lhRunChordPairSpace y) *
      Assn.free pD12 12 *
      (pXsA ↦ 0) * (pPcA ↦ 0) * (pSdA ↦ 0) * (pOtA ↦ 0) *
      (pXsB ↦ 0) * (pPcB ↦ 0) * (pSdB ↦ 0) * (pOtB ↦ 0)
  post := fun y args ret =>
    ⨆ (junk : Assn) (pOm : ℕ) (pP6 : ℕ) (hp : ℕ) (pD12 : ℕ) (pXsA : ℕ) (pPcA : ℕ) (pSdA : ℕ) (pOtA : ℕ) (pXsB : ℕ)
      (pPcB : ℕ) (pSdB : ℕ) (pOtB : ℕ),
      let hpB := hp + lhRunChordOneSpace y.a
      let sA := lhRunChordOneSide y.a hp
      let sB := lhRunChordOneSide y.b hpB
      ⌜args = [y.a.pt.pDesc, y.a.f, pOm, y.a.Ω.length, pP6, y.a.corner, y.b.corner, y.a.rev.toNat,
          hp, pD12, pXsA, pPcA, pSdA, pOtA, pXsB, pPcB, pSdB, pOtB] ∧
        ret = hp + lhRunChordPairSpace y ∧
        lhRunChordOneOut y.a y.a.pc hp * lhRunChordOneOut y.b y.b.pc hpB * junk ≤
          Assn.block hp (lhRunChordPairSpace y)⌝ *
      lhRunRefOneTabs y.a.G y.a.M0 y.a.cells y.a.pt *
      Assn.list pOm y.a.Ω *
      Assn.list pP6 [y.a.pV, y.a.P.verts.length, y.a.pE, y.b.pV, y.b.P.verts.length, y.b.pE] *
      Assn.list y.a.pV y.a.P.verts * Assn.list y.a.pE y.a.P.edges *
      Assn.list y.b.pV y.b.P.verts * Assn.list y.b.pE y.b.P.edges *
      lhRunChordOneOut y.a y.a.pc hp * lhRunChordOneOut y.b y.b.pc hpB * junk *
      Assn.list pD12 ((lhRunChordOnePtrs y.a hp).desc y.a.pc ++
        (lhRunChordOnePtrs y.b hpB).desc y.b.pc) *
      (pXsA ↦ lhGlueFlag y.a.pc y.a.corner y.a.rev) * (pPcA ↦ sA + 3 * y.a.M.F) *
      (pSdA ↦ sA) * (pOtA ↦ sA + 2 * y.a.M.F) *
      (pXsB ↦ lhGlueFlag y.b.pc y.b.corner y.b.rev) * (pPcB ↦ sB + 3 * y.b.M.F) *
      (pSdB ↦ sB) * (pOtB ↦ sB + 2 * y.b.M.F)

end

/-! ## The proof -/

/-- The six path words of a pair, split into the three words of each chord. -/
theorem lhRunChordPair_p6_split (p a0 a1 a2 b0 b1 b2 : ℕ) :
    Assn.list p [a0, a1, a2, b0, b1, b2] =
      Assn.list p [a0, a1, a2] * Assn.list (p + 3) [b0, b1, b2] := by
  rw [show [a0, a1, a2, b0, b1, b2] = [a0, a1, a2] ++ [b0, b1, b2] from rfl, Assn.list_append]
  rfl

/-- The two blocks of a pair make one block. -/
theorem lhRunChordPair_block (y : LhRunChordPairIn) (hp : ℕ) (A B JA JB : Assn)
    (hA : A * JA ≤ Assn.block hp (lhRunChordOneSpace y.a))
    (hB : B * JB ≤ Assn.block (hp + lhRunChordOneSpace y.a) (lhRunChordOneSpace y.b)) :
    A * B * lhRunChordJunk (JA * JB) ≤ Assn.block hp (lhRunChordPairSpace y) := by
  rw [lhRunChordPairSpace, Assn.block_add]
  refine le_trans (le_of_eq ?_) (Assn.mul_le_mul_of_le hA hB)
  simp only [lhRunChordJunk]
  ac_rfl

set_option maxHeartbeats 1600000 in
/-- **Two chord pieces of one map meet their spec**, given `lhRunChordOne` by its spec. -/
public theorem lhRunChordPair_meets {w : ℕ} {p : Program} {fn oneP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunChordPair oneP))
    (hOne : Meets w p oneP ((lhRunChordOneSpec w).withCost fun x _ => lhRunChordOneCost x)) :
    Meets w p fn ((lhRunChordPairSpec w).withCost fun y _ => lhRunChordPairCost y) := by
  sep_enter y with hOka hOkb hpt hpOm hpP6 hpVa hpEa hpVb hpEb hhp hpD12 hw
  sep_apply lhRunChordPair_p6_split pP6 y.a.pV y.a.P.verts.length y.a.pE y.b.pV y.b.P.verts.length
    y.b.pE
  sep_apply (show Assn.free hp (lhRunChordPairSpace y) = Assn.free hp (lhRunChordOneSpace y.a) *
      Assn.free (hp + lhRunChordOneSpace y.a) (lhRunChordOneSpace y.b) from Assn.free_add' _ _ _)
  sep_apply (show Assn.free pD12 12 = Assn.free pD12 6 * Assn.free (pD12 + 6) 6 from
    Assn.free_add' pD12 6 6)
  have hhpA : hp + lhRunChordOneSpace y.a < 2 ^ w := by
    simp only [lhRunChordPairSpace] at hhp; wr_omega
  sep_step from y.a
  subst hhp1
  sep_apply (show lhRunRefOneTabs y.a.G y.a.M0 y.a.cells y.a.pt =
      lhRunRefOneTabs y.b.G y.b.M0 y.b.cells y.b.pt from rfl)
  sep_apply (show Assn.list pOm y.a.Ω = Assn.list pOm y.b.Ω from rfl)
  have hptb : y.b.pt.Fits y.b.G y.b.M0 y.b.cells w := hpt
  have hpOmb : pOm + y.b.Ω.length < 2 ^ w := hpOm
  have hhpB : hp + lhRunChordOneSpace y.a + lhRunChordOneSpace y.b < 2 ^ w := by
    simp only [lhRunChordPairSpace] at hhp; wr_omega
  sep_step from y.b
  sep_apply (show lhRunRefOneTabs y.b.G y.b.M0 y.b.cells y.b.pt =
      lhRunRefOneTabs y.a.G y.a.M0 y.a.cells y.a.pt from rfl)
  sep_apply (show Assn.list pOm y.b.Ω = Assn.list pOm y.a.Ω from rfl)
  sep_apply (lhRunChordPair_p6_split pP6 y.a.pV y.a.P.verts.length y.a.pE y.b.pV
    y.b.P.verts.length y.b.pE).symm
  sep_apply (show Assn.list pD12 ((lhRunChordOnePtrs y.a hp).desc y.a.pc) *
      Assn.list (pD12 + 6) ((lhRunChordOnePtrs y.b (hp + lhRunChordOneSpace y.a)).desc y.b.pc) =
      Assn.list pD12 ((lhRunChordOnePtrs y.a hp).desc y.a.pc ++
        (lhRunChordOnePtrs y.b (hp + lhRunChordOneSpace y.a)).desc y.b.pc) by
    rw [Assn.list_append]; rfl)
  rw [show junk = lhRunChordJunk junk from rfl, show junk_1 = lhRunChordJunk junk_1 from rfl]
  sep_apply (show lhRunChordJunk junk * lhRunChordJunk junk_1 =
    lhRunChordJunk (junk * junk_1) from rfl)
  have hBlk := lhRunChordPair_block y hp _ _ junk junk_1 h_1 h_5
  refine SE.ret (v := hp + lhRunChordPairSpace y) (n := 2)
    ((EvalsTo.reg _).congr_val (by simp [argRegs, lhRunChordPairSpace]; wr_omega)) rfl rfl ?_
  sep_exists (lhRunChordJunk (junk * junk_1)), pOm, pP6, hp, pD12,
    pXsA, pPcA, pSdA, pOtA, pXsB, pPcB, pSdB, pOtB
  push_cast [lhRunChordPairCost]
  wr_omega

end MinorDecomp
