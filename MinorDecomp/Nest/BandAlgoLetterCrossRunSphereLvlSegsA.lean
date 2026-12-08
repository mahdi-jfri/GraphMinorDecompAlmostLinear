/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereLvlCut
public import MinorDecomp.Nest.BandAlgoGlueChordsArc
public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereChordsCopy
import MinorDecomp.Nest.BandAlgoGlueChords
import MinorDecomp.Nest.BandAlgoGlueChordsDefs
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Per-Level Segment Builder — First Half (`BandAlgoLetterCrossRunSphereLvlSegsA`)

Defines the shared types and layout for `lcRunSphereLvlSegs` and implements the first half
`lcRunSphereLvlSegsA`: computes `arcG` via `lcCycleArcAvoiding`, `midA` via `lcRunMidPath`,
copies `arcG.reverse` via two calls to `lcCopyRevSlice`, and writes `pSegVO[0..2]` and
`pSegEO[0..2]` (4 calls total, `O(S)` time).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Workspace Layout, Shared Types, Program, and Specification -/

@[expose] public section

/-- Reusable per-level segment buffer size: `pArcGV (S+1)`, `pArcGE (S)`, `pSegVFlat (8*S+4)`,
`pSegEFlat (8*S)`, `pSegVOffs (5)`, `pSegEOffs (5)`. -/
def lcRunLvlSegsSpace (S : ℕ) : ℕ := 18 * S + 15

/-- First half of `lcRunSphereLvlSegs`: builds `midA` and `arcG.reverse` inside `pSegBuf` and
writes the first three vertex/edge CSR offsets `pSegVO[0..2]`, `pSegEO[0..2]`
(4 calls: `lcCycleArcAvoiding`, `lcRunMidPath`, `2 × lcCopyRevSlice`). -/
wram_def lcRunSphereLvlSegsA (arcAvoidP midPathP copyRevP : ℕ)
    (pCyl, pCropDesc, pRectDesc, pPrepBuf, s, K, r, n, nG, mG, S, i, pCutOut, pSegBuf) {
  g := mem[pCropDesc + 26]
  pBX0 := mem[pCropDesc + 20]
  pBY0 := mem[pCropDesc + 21]
  pSelAll := mem[pRectDesc + 2]
  pRailsS := mem[pRectDesc + 3]
  pRailOffs := pPrepBuf + 3 * nG + 2 * mG
  rA := 2 + i
  jA := mem[pSelAll + rA]
  axA := mem[pCutOut + 0]
  ayA := mem[pCutOut + 1]
  uA := mem[pCutOut + 4]
  vA := mem[pCutOut + 5]
  uB := mem[pCutOut + 6]
  vB := mem[pCutOut + 7]
  bxA := mem[pBX0 + jA]
  byA := mem[pBY0 + jA]
  cVIdx := 9 + g + 1 + i
  cEIdx := 9 + s + g + 1 + i
  stCV := mem[pCyl + 1 + cVIdx]
  enCV := mem[pCyl + 2 + cVIdx]
  lenC := enCV - stCV
  stCE := mem[pCyl + 1 + cEIdx]
  pArcGV := pSegBuf
  pArcGE := pSegBuf + S + 1
  pSegVF := pSegBuf + 2 * S + 1
  pSegEF := pSegBuf + 10 * S + 5
  pSegVO := pSegBuf + 18 * S + 5
  pSegEO := pSegBuf + 18 * S + 10
  lG := arcAvoidP(pCyl + stCV, pCyl + stCE, lenC, uB, vA, uA, vB, pArcGV, pArcGE)
  stXaV := mem[pCyl + 1 + (9 + 2 * s + jA)]
  stYaV := mem[pCyl + 1 + (9 + 2 * s + r + jA)]
  stXaE := mem[pCyl + 1 + (9 + 2 * s + K + jA)]
  stYaE := mem[pCyl + 1 + (9 + 2 * s + K + r + jA)]
  offA := mem[pRailOffs + rA]
  vLA := mem[pRailsS + offA]
  eLA := mem[pRailsS + offA + 1 + vLA]
  lA := midPathP(pCyl + stXaV, pCyl + stXaE, axA, bxA,
    pRailsS + offA + 1, pRailsS + offA + 2 + vLA, eLA,
    pCyl + stYaV, pCyl + stYaE, ayA, byA, pSegVF, pSegEF)
  t := copyRevP(pArcGV, 0, lG + 1, pSegVF + lA + 1, 0, 1)
  t := copyRevP(pArcGE, 0, lG, pSegEF + lA, 0, 1)
  mem[pSegVO + 0] := 0
  mem[pSegVO + 1] := lA + 1
  mem[pSegVO + 2] := lA + 1 + lG + 1
  mem[pSegEO + 0] := 0
  mem[pSegEO + 1] := lA
  mem[pSegEO + 2] := lA + lG
  return 0
}

/-- Input of `lcRunSphereLvlSegs` (and its halves `A` and `B`). -/
structure LcRunLvlSegsInput where
  ls : List (List ℕ)
  dCrop : List ℕ
  dRect : List ℕ
  bX0 : List ℕ
  bY0 : List ℕ
  selAll : List ℕ
  rails_S : List Path
  s : ℕ
  K : ℕ
  r : ℕ
  n : ℕ
  g : ℕ
  nG : ℕ
  mG : ℕ
  S : ℕ
  i : ℕ
  axA : ℕ
  ayA : ℕ
  axB : ℕ
  ayB : ℕ
  uA : ℕ
  vA : ℕ
  uB : ℕ
  vB : ℕ
  pBX0 : ℕ
  pBY0 : ℕ
  pSelAll : ℕ
  pRailsS : ℕ

/-- The first two segments `midA` and `arcG` of level `i`. -/
def LcRunLvlSegsInput.midA (u : LcRunLvlSegsInput) : Path :=
  let rA := 2 + u.i
  let jA := u.selAll.getD rA 0
  let radXa : Path := ⟨u.ls.getD (9 + 2 * u.s + jA) [], u.ls.getD (9 + 2 * u.s + u.K + jA) []⟩
  let radYa : Path := ⟨u.ls.getD (9 + 2 * u.s + u.r + jA) [], u.ls.getD (9 + 2 * u.s + u.K + u.r + jA) []⟩
  let railA := u.rails_S.getD rA ⟨[], []⟩
  lcMidPath radXa u.axA (u.bX0.getD jA 0) railA radYa u.ayA (u.bY0.getD jA 0)

def LcRunLvlSegsInput.arcG (u : LcRunLvlSegsInput) : Path :=
  let Ci : Cycle := ⟨u.ls.getD (9 + u.g + 1 + u.i) [], u.ls.getD (9 + u.s + u.g + 1 + u.i) []⟩
  lcCycleArcAvoiding Ci u.uB u.vA [u.uA, u.vB]

def LcRunLvlSegsInput.midB (u : LcRunLvlSegsInput) : Path :=
  let rB := 8 * u.n - 3 - u.i
  let jB := u.selAll.getD rB 0
  let radXb : Path := ⟨u.ls.getD (9 + 2 * u.s + jB) [], u.ls.getD (9 + 2 * u.s + u.K + jB) []⟩
  let radYb : Path := ⟨u.ls.getD (9 + 2 * u.s + u.r + jB) [], u.ls.getD (9 + 2 * u.s + u.K + u.r + jB) []⟩
  let railB := u.rails_S.getD rB ⟨[], []⟩
  lcMidPath radXb u.axB (u.bX0.getD jB 0) railB radYb u.ayB (u.bY0.getD jB 0)

def LcRunLvlSegsInput.arcW (u : LcRunLvlSegsInput) : Path :=
  let Ci : Cycle := ⟨u.ls.getD (9 + u.g + 1 + u.i) [], u.ls.getD (9 + u.s + u.g + 1 + u.i) []⟩
  lcCycleArcAvoiding Ci u.vB u.uA [u.uB, u.vA]

/-- The 4 path segments `[midA, arcG.reverse, midB, arcW]` built by `lcRunSphereLvlSegs`. -/
def LcRunLvlSegsInput.segs (u : LcRunLvlSegsInput) : List Path :=
  [u.midA, u.arcG.reverse, u.midB, u.arcW]

/-- Explicit linear cost of `lcRunSphereLvlSegsA`: `O(S + 1)`. -/
def lcRunSphereLvlSegsACost (S : ℕ) : ℕ := 2000 * S + 1400

/-- Read-only tables read by `lcRunSphereLvlSegs` (and both halves). -/
def lcRunLvlSegsRO (u : LcRunLvlSegsInput)
    (pCyl pCropDesc pRectDesc pPrepBuf pCutOut : ℕ) : Assn :=
  Assn.list pCyl (encParts u.ls) *
  Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect *
  Assn.list u.pBX0 u.bX0 * Assn.list u.pBY0 u.bY0 *
  Assn.list u.pSelAll u.selAll *
  Assn.list u.pRailsS (Transaction.mk u.rails_S).encode *
  Assn.list (pPrepBuf + 3 * u.nG + 2 * u.mG) (lcRunTxPathOffs u.rails_S) *
  Assn.list pCutOut [u.axA, u.ayA, u.axB, u.ayB, u.uA, u.vA, u.uB, u.vB]

/-- Intermediate state of `pSegBuf` between `lcRunSphereLvlSegsA` and `lcRunSphereLvlSegsB`. -/
def lcRunLvlSegsMidOut (u : LcRunLvlSegsInput) (pSegBuf : ℕ) : Assn :=
  let v12 := u.midA.verts ++ u.arcG.reverse.verts
  let e12 := u.midA.edges ++ u.arcG.reverse.edges
  Assn.block pSegBuf (2 * u.S + 1) *
  Assn.list (pSegBuf + 2 * u.S + 1) v12 *
  Assn.free (pSegBuf + 2 * u.S + 1 + v12.length) (8 * u.S + 4 - v12.length) *
  Assn.list (pSegBuf + 10 * u.S + 5) e12 *
  Assn.free (pSegBuf + 10 * u.S + 5 + e12.length) (8 * u.S - e12.length) *
  Assn.list (pSegBuf + 18 * u.S + 5) [0, u.midA.verts.length, v12.length, 0, 0] *
  Assn.list (pSegBuf + 18 * u.S + 10) [0, u.midA.edges.length, e12.length, 0, 0]

/-- Final state of `pSegBuf` after `lcRunSphereLvlSegs`. -/
def lcRunLvlSegsOut (u : LcRunLvlSegsInput) (pSegBuf : ℕ) : Assn :=
  let vFlat := u.segs.flatMap Path.verts
  let eFlat := u.segs.flatMap Path.edges
  Assn.block pSegBuf (2 * u.S + 1) *
  Assn.list (pSegBuf + 2 * u.S + 1) vFlat *
  Assn.block (pSegBuf + 2 * u.S + 1 + vFlat.length) (8 * u.S + 4 - vFlat.length) *
  Assn.list (pSegBuf + 10 * u.S + 5) eFlat *
  Assn.block (pSegBuf + 10 * u.S + 5 + eFlat.length) (8 * u.S - eFlat.length) *
  Assn.list (pSegBuf + 18 * u.S + 5) (glueSegVOffs u.segs) *
  Assn.list (pSegBuf + 18 * u.S + 10) (glueSegEOffs u.segs)

/-- Bundled pure preconditions of `lcRunSphereLvlSegs` (and both halves). -/
def LcRunLvlSegsPre (w : ℕ) (u : LcRunLvlSegsInput)
    (pCyl pCropDesc pRectDesc pPrepBuf pCutOut pSegBuf : ℕ) : Prop :=
  let rA := 2 + u.i
  let rB := 8 * u.n - 3 - u.i
  let jA := u.selAll.getD rA 0
  let jB := u.selAll.getD rB 0
  let Ci : Cycle := ⟨u.ls.getD (9 + u.g + 1 + u.i) [], u.ls.getD (9 + u.s + u.g + 1 + u.i) []⟩
  let radXa : Path := ⟨u.ls.getD (9 + 2 * u.s + jA) [], u.ls.getD (9 + 2 * u.s + u.K + jA) []⟩
  let radYa : Path := ⟨u.ls.getD (9 + 2 * u.s + u.r + jA) [], u.ls.getD (9 + 2 * u.s + u.K + u.r + jA) []⟩
  let radXb : Path := ⟨u.ls.getD (9 + 2 * u.s + jB) [], u.ls.getD (9 + 2 * u.s + u.K + jB) []⟩
  let radYb : Path := ⟨u.ls.getD (9 + 2 * u.s + u.r + jB) [], u.ls.getD (9 + 2 * u.s + u.K + u.r + jB) []⟩
  let railA := u.rails_S.getD rA ⟨[], []⟩
  let railB := u.rails_S.getD rB ⟨[], []⟩
  10 ≤ u.n ∧ u.i < 3 * u.n + 2 ∧ 0 < u.s ∧ 2 * u.r ≤ u.K ∧
  u.g + 1 + u.i < u.s ∧ jA < u.r ∧ jB < u.r ∧
  9 + 2 * u.s + 2 * u.K ≤ u.ls.length ∧
  u.bX0.length = u.r ∧ u.bY0.length = u.r ∧
  u.selAll.length = 8 * u.n ∧ u.rails_S.length = 8 * u.n ∧
  0 < Ci.verts.length ∧ Ci.edges.length = Ci.verts.length ∧ Ci.verts.length ≤ u.S ∧
  u.uA ∈ Ci.verts ∧ u.vA ∈ Ci.verts ∧ u.uB ∈ Ci.verts ∧ u.vB ∈ Ci.verts ∧
  u.uA < 2 ^ w ∧ u.vA < 2 ^ w ∧ u.uB < 2 ^ w ∧ u.vB < 2 ^ w ∧
  u.axA ≤ u.bX0.getD jA 0 ∧ u.bX0.getD jA 0 < radXa.verts.length ∧ u.bX0.getD jA 0 ≤ radXa.edges.length ∧
  u.ayA ≤ u.bY0.getD jA 0 ∧ u.bY0.getD jA 0 < radYa.verts.length ∧ u.bY0.getD jA 0 ≤ radYa.edges.length ∧
  railA.edges.length + 1 = railA.verts.length ∧
  radXa.verts.length ≤ u.S ∧ radXa.edges.length ≤ u.S ∧
  radYa.verts.length ≤ u.S ∧ radYa.edges.length ≤ u.S ∧
  railA.verts.length ≤ u.S ∧ railA.edges.length ≤ u.S ∧
  u.axB ≤ u.bX0.getD jB 0 ∧ u.bX0.getD jB 0 < radXb.verts.length ∧ u.bX0.getD jB 0 ≤ radXb.edges.length ∧
  u.ayB ≤ u.bY0.getD jB 0 ∧ u.bY0.getD jB 0 < radYb.verts.length ∧ u.bY0.getD jB 0 ≤ radYb.edges.length ∧
  railB.edges.length + 1 = railB.verts.length ∧
  radXb.verts.length ≤ u.S ∧ radXb.edges.length ≤ u.S ∧
  radYb.verts.length ≤ u.S ∧ radYb.edges.length ≤ u.S ∧
  railB.verts.length ≤ u.S ∧ railB.edges.length ≤ u.S ∧
  u.dCrop.length = 46 ∧ u.dCrop[20]! = u.pBX0 ∧ u.dCrop[21]! = u.pBY0 ∧ u.dCrop[26]! = u.g ∧
  u.dRect.length = 38 ∧ u.dRect[2]! = u.pSelAll ∧ u.dRect[3]! = u.pRailsS ∧
  pCyl + (encParts u.ls).length < 2 ^ w ∧
  pCropDesc + 46 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧
  pPrepBuf + 3 * u.nG + 2 * u.mG + u.rails_S.length < 2 ^ w ∧
  u.pBX0 + u.r < 2 ^ w ∧ u.pBY0 + u.r < 2 ^ w ∧
  u.pSelAll + u.selAll.length < 2 ^ w ∧
  u.pRailsS + (Transaction.mk u.rails_S).encode.length < 2 ^ w ∧
  pCutOut + 8 < 2 ^ w ∧
  pSegBuf + lcRunLvlSegsSpace u.S < 2 ^ w ∧
  8 * u.n < 2 ^ w ∧ 2 * u.S + 2 < 2 ^ w

/-- Specification of `lcRunSphereLvlSegsA`. -/
def lcRunSphereLvlSegsASpec (w : ℕ) : Spec LcRunLvlSegsInput where
  pre := fun u args =>
    ⨆ (pCyl : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pPrepBuf : ℕ) (pCutOut : ℕ) (pSegBuf : ℕ),
      ⌜args = [pCyl, pCropDesc, pRectDesc, pPrepBuf, u.s, u.K, u.r, u.n, u.nG, u.mG, u.S, u.i,
          pCutOut, pSegBuf] ∧
        LcRunLvlSegsPre w u pCyl pCropDesc pRectDesc pPrepBuf pCutOut pSegBuf⌝ *
      lcRunLvlSegsRO u pCyl pCropDesc pRectDesc pPrepBuf pCutOut *
      Assn.free pSegBuf (lcRunLvlSegsSpace u.S)
  post := fun u args ret =>
    ⨆ (pCyl : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pPrepBuf : ℕ) (pCutOut : ℕ) (pSegBuf : ℕ),
      ⌜args = [pCyl, pCropDesc, pRectDesc, pPrepBuf, u.s, u.K, u.r, u.n, u.nG, u.mG, u.S, u.i,
          pCutOut, pSegBuf] ∧ ret = 0⌝ *
      lcRunLvlSegsRO u pCyl pCropDesc pRectDesc pPrepBuf pCutOut *
      lcRunLvlSegsMidOut u pSegBuf

end

/-! ## 2. Shared Split Helpers -/

public lemma lcRunLvlSegs_free_peel (q a b : ℕ) :
    Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := by
  unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]

public lemma lcRunLvlSegs_block_merge (a n m : ℕ) :
    Assn.block a n * Assn.block (a + n) m ≤ Assn.block a (n + m) :=
  (Assn.block_add a n m).symm.le

public lemma lcRunLvlSegs_free_le_block (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block (a := a) (l := List.replicate n 0) (List.length_replicate)

public lemma lcRunLvlSegs_encParts_split4 (p : ℕ) (ls : List (List ℕ)) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < ls.length) :
    let E := encParts ls
    let s1 := partStart ls i; let P1 := ls.getD i []
    let s2 := partStart ls j; let P2 := ls.getD j []
    let s3 := partStart ls k; let P3 := ls.getD k []
    let s4 := partStart ls l; let P4 := ls.getD l []
    Assn.list p E =
      Assn.list p (E.take s1) *
      Assn.list (p + s1) P1 *
      Assn.list (p + s1 + P1.length) ((E.drop (s1 + P1.length)).take (s2 - (s1 + P1.length))) *
      Assn.list (p + s2) P2 *
      Assn.list (p + s2 + P2.length) ((E.drop (s2 + P2.length)).take (s3 - (s2 + P2.length))) *
      Assn.list (p + s3) P3 *
      Assn.list (p + s3 + P3.length) ((E.drop (s3 + P3.length)).take (s4 - (s3 + P3.length))) *
      Assn.list (p + s4) P4 *
      Assn.list (p + s4 + P4.length) (E.drop (s4 + P4.length)) := by
  intro E s1 P1 s2 P2 s3 P3 s4 P4
  have h12 := lcRun_encParts_split2 p ls hij (by wr_omega)
  have h23 : s2 + P2.length ≤ s3 := by
    have h1 : s2 + P2.length = partStart ls (j + 1) := (partStart_succ ls (by wr_omega)).symm
    rw [h1]; exact partStart_mono ls (by wr_omega)
  have h34le : s3 + P3.length ≤ s4 := by
    have h1 : s3 + P3.length = partStart ls (k + 1) := (partStart_succ ls (by wr_omega)).symm
    rw [h1]; exact partStart_mono ls (by wr_omega)
  have h4E : s4 + P4.length ≤ E.length := partStart_add_le ls hl
  have hSl3 : (E.drop s3).take P3.length = P3 := encParts_drop_take ls (by wr_omega)
  have hSl4 : (E.drop s4).take P4.length = P4 := encParts_drop_take ls hl
  have hTail : E.drop (s2 + P2.length) =
      (E.drop (s2 + P2.length)).take (s3 - (s2 + P2.length)) ++ P3 ++
      (E.drop (s3 + P3.length)).take (s4 - (s3 + P3.length)) ++ P4 ++ E.drop (s4 + P4.length) := by
    have ha := (List.take_append_drop (s3 - (s2 + P2.length)) (E.drop (s2 + P2.length))).symm
    rw [List.drop_drop, show s2 + P2.length + (s3 - (s2 + P2.length)) = s3 by wr_omega] at ha
    have hb := (List.take_append_drop P3.length (E.drop s3)).symm
    rw [hSl3, List.drop_drop] at hb
    have hc := (List.take_append_drop (s4 - (s3 + P3.length)) (E.drop (s3 + P3.length))).symm
    rw [List.drop_drop, show s3 + P3.length + (s4 - (s3 + P3.length)) = s4 by wr_omega] at hc
    have hd := (List.take_append_drop P4.length (E.drop s4)).symm
    rw [hSl4, List.drop_drop] at hd
    calc E.drop (s2 + P2.length)
      _ = (E.drop (s2 + P2.length)).take (s3 - (s2 + P2.length)) ++ E.drop s3 := ha
      _ = (E.drop (s2 + P2.length)).take (s3 - (s2 + P2.length)) ++ (P3 ++ E.drop (s3 + P3.length)) := by
            congr 1
      _ = (E.drop (s2 + P2.length)).take (s3 - (s2 + P2.length)) ++
          (P3 ++ ((E.drop (s3 + P3.length)).take (s4 - (s3 + P3.length)) ++ E.drop s4)) := by
            congr 1; congr 1
      _ = (E.drop (s2 + P2.length)).take (s3 - (s2 + P2.length)) ++
          (P3 ++ ((E.drop (s3 + P3.length)).take (s4 - (s3 + P3.length)) ++
            (P4 ++ E.drop (s4 + P4.length)))) := by
            congr 1; congr 1; congr 1
      _ = _ := by simp [List.append_assoc]
  have hTailA : Assn.list (p + s2 + P2.length) (E.drop (s2 + P2.length)) =
      Assn.list (p + s2 + P2.length) ((E.drop (s2 + P2.length)).take (s3 - (s2 + P2.length))) *
      Assn.list (p + s3) P3 *
      Assn.list (p + s3 + P3.length) ((E.drop (s3 + P3.length)).take (s4 - (s3 + P3.length))) *
      Assn.list (p + s4) P4 *
      Assn.list (p + s4 + P4.length) (E.drop (s4 + P4.length)) := by
    conv_lhs => rw [hTail]
    rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append]
    simp only [List.length_append, List.length_take, List.length_drop]
    rw [show min (s3 - (s2 + P2.length)) (E.length - (s2 + P2.length)) = s3 - (s2 + P2.length) by wr_omega,
      show min (s4 - (s3 + P3.length)) (E.length - (s3 + P3.length)) = s4 - (s3 + P3.length) by wr_omega,
      show p + s2 + P2.length + (s3 - (s2 + P2.length)) = p + s3 by wr_omega,
      show p + s2 + P2.length + (s3 - (s2 + P2.length) + P3.length) = p + s3 + P3.length by wr_omega,
      show p + s2 + P2.length + (s3 - (s2 + P2.length) + P3.length + (s4 - (s3 + P3.length))) = p + s4 by wr_omega,
      show p + s2 + P2.length + (s3 - (s2 + P2.length) + P3.length + (s4 - (s3 + P3.length)) + P4.length) =
        p + s4 + P4.length by wr_omega]
  rw [h12]
  change Assn.list p (E.take s1) * Assn.list (p + s1) P1 *
      Assn.list (p + s1 + P1.length) ((E.drop (s1 + P1.length)).take (s2 - (s1 + P1.length))) *
      Assn.list (p + s2) P2 * Assn.list (p + s2 + P2.length) (E.drop (s2 + P2.length)) = _
  rw [hTailA]
  ac_rfl

public lemma lcRunLvlSegs_tx_split_path (p : ℕ) (Ps : List Path) {k : ℕ} (hk : k < Ps.length) :
    let E := (Transaction.mk Ps).encode
    let off := (lcRunTxPathOffs Ps).getD k 0
    let P := Ps.getD k ⟨[], []⟩
    Assn.list p E =
      Assn.list p (E.take off) *
      Assn.list (p + off) [P.verts.length] *
      Assn.list (p + off + 1) P.verts *
      Assn.list (p + off + 1 + P.verts.length) [P.edges.length] *
      Assn.list (p + off + 2 + P.verts.length) P.edges *
      Assn.list (p + off + 2 + P.verts.length + P.edges.length)
        (E.drop (off + 2 + P.verts.length + P.edges.length)) := by
  intro E off P
  have hoff : off = 1 + ((Ps.take k).flatMap Path.encode).length := by
    have hlt : k < (lcRunTxPathOffs Ps).length := by simp [lcRunTxPathOffs]; wr_omega
    rw [show off = (lcRunTxPathOffs Ps).getD k 0 from rfl, List.getD_eq_getElem _ 0 hlt]
    simp [lcRunTxPathOffs]
  have hP : P = Ps[k]'hk := List.getD_eq_getElem _ _ hk
  have hsp : Ps = Ps.take k ++ [Ps[k]'hk] ++ Ps.drop (k + 1) := by
    have h1 := (List.take_append_drop (k + 1) Ps).symm
    rw [List.take_succ_eq_append_getElem hk] at h1; exact h1
  have hEeq : E = (Ps.length :: (Ps.take k).flatMap Path.encode) ++
      ([P.verts.length] ++ P.verts ++ [P.edges.length] ++ P.edges) ++
      (Ps.drop (k + 1)).flatMap Path.encode := by
    dsimp only [E, Transaction.encode]
    simp only [List.cons_append]
    congr 1
    conv_lhs => rw [hsp]
    simp only [List.flatMap_append, List.flatMap_cons, ← hP, Path.encode, encList,
      List.cons_append, List.nil_append, List.append_assoc]
  have hpreL : (Ps.length :: (Ps.take k).flatMap Path.encode).length = off := by
    simp only [List.length_cons, hoff]; wr_omega
  have htake : E.take off = Ps.length :: (Ps.take k).flatMap Path.encode := by
    rw [hEeq, List.append_assoc, List.take_left' hpreL]
  have hdrop : E.drop (off + 2 + P.verts.length + P.edges.length) =
      (Ps.drop (k + 1)).flatMap Path.encode := by
    have hmidL : ((Ps.length :: (Ps.take k).flatMap Path.encode) ++
        ([P.verts.length] ++ P.verts ++ [P.edges.length] ++ P.edges)).length =
        off + 2 + P.verts.length + P.edges.length := by
      simp only [List.length_append, List.length_singleton, hpreL]; wr_omega
    rw [hEeq, List.drop_left' hmidL]
  rw [htake, hdrop]
  conv_lhs => rw [hEeq]
  rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append]
  simp only [List.length_append, List.length_singleton, hpreL]
  rw [show p + (off + (1 + P.verts.length + 1 + P.edges.length)) =
      p + off + 2 + P.verts.length + P.edges.length by wr_omega,
    show p + off + (1 + P.verts.length) = p + off + 1 + P.verts.length by wr_omega,
    show p + off + (1 + P.verts.length + 1) = p + off + 2 + P.verts.length by wr_omega]
  ac_rfl

public lemma lcRunLvlSegs_encParts_start (ls : List (List ℕ)) {q : ℕ} (hq : q < ls.length) :
    (encParts ls)[1 + q]'(by have := encParts_length ls; wr_omega) = partStart ls q := by
  rw [← List.getD_eq_getElem _ 0, show 1 + q = q + 1 by wr_omega]
  exact encParts_getD_start ls (by wr_omega)

public lemma lcRunLvlSegs_encParts_end (ls : List (List ℕ)) {q : ℕ} (hq : q < ls.length) :
    (encParts ls)[2 + q]'(by have := encParts_length ls; wr_omega) =
      partStart ls q + (ls.getD q []).length := by
  rw [← List.getD_eq_getElem _ 0, show 2 + q = (q + 1) + 1 by wr_omega,
    encParts_getD_start ls (by wr_omega)]
  exact partStart_succ ls hq

public lemma lcRunLvlSegs_tx_off_le (Ps : List Path) {k : ℕ} (hk : k < Ps.length) :
    (lcRunTxPathOffs Ps).getD k 0 + 2 + (Ps.getD k ⟨[], []⟩).verts.length +
      (Ps.getD k ⟨[], []⟩).edges.length ≤ (Transaction.mk Ps).encode.length := by
  obtain ⟨rest, hrest⟩ := glue_path_prefix (Ps := Ps) (k := k) hk
  have hoff : (lcRunTxPathOffs Ps).getD k 0 = 1 + ((Ps.take k).flatMap Path.encode).length := by
    have hlt : k < (lcRunTxPathOffs Ps).length := by simp [lcRunTxPathOffs]; wr_omega
    rw [List.getD_eq_getElem _ 0 hlt]; simp [lcRunTxPathOffs]
  have hdrop := congrArg List.length hrest
  simp only [List.length_drop, Path.encode, encList, List.length_cons, List.length_append] at hdrop
  have hP : Ps.getD k ⟨[], []⟩ = Ps[k]'hk := List.getD_eq_getElem _ _ hk
  rw [← hP] at hdrop; wr_omega

public lemma lcRunLvlSegs_midA_lengths (u : LcRunLvlSegsInput)
    (hRaEL : (u.rails_S.getD (2 + u.i) ⟨[], []⟩).edges.length + 1 =
      (u.rails_S.getD (2 + u.i) ⟨[], []⟩).verts.length)
    (haxA : u.axA ≤ u.bX0.getD (u.selAll.getD (2 + u.i) 0) 0)
    (hbxAV : u.bX0.getD (u.selAll.getD (2 + u.i) 0) 0 <
      (u.ls.getD (9 + 2 * u.s + u.selAll.getD (2 + u.i) 0) []).length)
    (hbxAE : u.bX0.getD (u.selAll.getD (2 + u.i) 0) 0 ≤
      (u.ls.getD (9 + 2 * u.s + u.K + u.selAll.getD (2 + u.i) 0) []).length)
    (hayA : u.ayA ≤ u.bY0.getD (u.selAll.getD (2 + u.i) 0) 0)
    (hbyAV : u.bY0.getD (u.selAll.getD (2 + u.i) 0) 0 <
      (u.ls.getD (9 + 2 * u.s + u.r + u.selAll.getD (2 + u.i) 0) []).length)
    (hbyAE : u.bY0.getD (u.selAll.getD (2 + u.i) 0) 0 ≤
      (u.ls.getD (9 + 2 * u.s + u.K + u.r + u.selAll.getD (2 + u.i) 0) []).length) :
    u.midA.edges.length =
      (u.bX0.getD (u.selAll.getD (2 + u.i) 0) 0 - u.axA) +
      (u.rails_S.getD (2 + u.i) ⟨[], []⟩).edges.length +
      (u.bY0.getD (u.selAll.getD (2 + u.i) 0) 0 - u.ayA) ∧
    u.midA.verts.length = u.midA.edges.length + 1 := by
  constructor
  · simp only [LcRunLvlSegsInput.midA, lcMidPath, Path.append, Path.reverse,
      Path.subpath_edges_length, List.length_append, List.length_reverse]
  · simp only [LcRunLvlSegsInput.midA, lcMidPath, Path.append, Path.reverse,
      Path.subpath_verts_length, Path.subpath_edges_length, List.length_append,
      List.length_reverse, List.length_tail]
    wr_omega

public lemma lcRunLvlSegs_arcG_lengths (u : LcRunLvlSegsInput)
    (huB : u.uB ∈ u.ls.getD (9 + u.g + 1 + u.i) [])
    (hvA : u.vA ∈ u.ls.getD (9 + u.g + 1 + u.i) []) :
    u.arcG.edges.length + 1 = u.arcG.verts.length ∧
    u.arcG.edges.length ≤ (u.ls.getD (9 + u.g + 1 + u.i) []).length :=
  ⟨lcCycleArcAvoiding_edges_add_one, lcCycleArcAvoiding_edges_le huB hvA⟩

/-! ## 3. Proof of `lcRunSphereLvlSegsA_meets` -/

private lemma peel_segbuf (pSegBuf S : ℕ) :
    Assn.free pSegBuf (lcRunLvlSegsSpace S) =
      Assn.free pSegBuf (S + 1) * Assn.free (pSegBuf + S + 1) S *
      Assn.free (pSegBuf + 2 * S + 1) (8 * S + 4) *
      Assn.free (pSegBuf + 10 * S + 5) (8 * S) *
      Assn.free (pSegBuf + 18 * S + 5) 5 *
      Assn.free (pSegBuf + 18 * S + 10) 5 := by
  unfold lcRunLvlSegsSpace
  rw [show 18 * S + 15 = (S + 1) + (S + ((8 * S + 4) + (8 * S + (5 + 5)))) by wr_omega,
    lcRunLvlSegs_free_peel pSegBuf (S + 1),
    show pSegBuf + (S + 1) = pSegBuf + S + 1 by wr_omega,
    lcRunLvlSegs_free_peel (pSegBuf + S + 1) S,
    show pSegBuf + S + 1 + S = pSegBuf + 2 * S + 1 by wr_omega,
    lcRunLvlSegs_free_peel (pSegBuf + 2 * S + 1) (8 * S + 4),
    show pSegBuf + 2 * S + 1 + (8 * S + 4) = pSegBuf + 10 * S + 5 by wr_omega,
    lcRunLvlSegs_free_peel (pSegBuf + 10 * S + 5) (8 * S),
    show pSegBuf + 10 * S + 5 + 8 * S = pSegBuf + 18 * S + 5 by wr_omega,
    lcRunLvlSegs_free_peel (pSegBuf + 18 * S + 5) 5,
    show pSegBuf + 18 * S + 5 + 5 = pSegBuf + 18 * S + 10 by wr_omega]
  ac_rfl

private lemma collapse_arcG_scratch (pSegBuf S cLen : ℕ) (aV aE : List ℕ)
    (haV : aV.length ≤ cLen + 1) (haE : aE.length ≤ cLen) (hcS : cLen ≤ S) :
    Assn.list pSegBuf aV *
      Assn.block (pSegBuf + aV.length) (cLen + 1 - aV.length) *
      Assn.free (pSegBuf + (cLen + 1)) (S + 1 - (cLen + 1)) *
      Assn.list (pSegBuf + S + 1) aE *
      Assn.block (pSegBuf + S + 1 + aE.length) (cLen - aE.length) *
      Assn.free (pSegBuf + S + 1 + cLen) (S - cLen) ≤
      Assn.block pSegBuf (2 * S + 1) := by
  have h1 : Assn.list pSegBuf aV * Assn.block (pSegBuf + aV.length) (cLen + 1 - aV.length) ≤
      Assn.block pSegBuf (cLen + 1) := by
    refine (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl).trans ?_
    have hb := lcRunLvlSegs_block_merge pSegBuf aV.length (cLen + 1 - aV.length)
    rwa [Nat.add_sub_cancel' haV] at hb
  have h2 : Assn.block pSegBuf (cLen + 1) * Assn.free (pSegBuf + (cLen + 1)) (S + 1 - (cLen + 1)) ≤
      Assn.block pSegBuf (S + 1) := by
    refine (Assn.mul_le_mul_of_le le_rfl (lcRunLvlSegs_free_le_block _ _)).trans ?_
    have hb := lcRunLvlSegs_block_merge pSegBuf (cLen + 1) (S + 1 - (cLen + 1))
    rwa [Nat.add_sub_cancel' (by wr_omega)] at hb
  have h3 : Assn.list (pSegBuf + S + 1) aE * Assn.block (pSegBuf + S + 1 + aE.length) (cLen - aE.length) ≤
      Assn.block (pSegBuf + S + 1) cLen := by
    refine (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl).trans ?_
    have hb := lcRunLvlSegs_block_merge (pSegBuf + S + 1) aE.length (cLen - aE.length)
    rwa [Nat.add_sub_cancel' haE] at hb
  have h4 : Assn.block (pSegBuf + S + 1) cLen * Assn.free (pSegBuf + S + 1 + cLen) (S - cLen) ≤
      Assn.block (pSegBuf + S + 1) S := by
    refine (Assn.mul_le_mul_of_le le_rfl (lcRunLvlSegs_free_le_block _ _)).trans ?_
    have hb := lcRunLvlSegs_block_merge (pSegBuf + S + 1) cLen (S - cLen)
    rwa [Nat.add_sub_cancel' hcS] at hb
  have h5 := lcRunLvlSegs_block_merge pSegBuf (S + 1) S
  rw [show pSegBuf + (S + 1) = pSegBuf + S + 1 by wr_omega, show S + 1 + S = 2 * S + 1 by wr_omega] at h5
  exact (by ac_rfl : _ = ((_ * _) * _) * ((_ * _) * _)).trans_le
    ((Assn.mul_le_mul_of_le ((Assn.mul_le_mul_of_le h1 le_rfl).trans h2)
      ((Assn.mul_le_mul_of_le h3 le_rfl).trans h4)).trans h5)

private lemma merge_copyRev_pair (p : ℕ) (xs ys : List ℕ) :
    Assn.list p xs *
      Assn.list (p + xs.length)
        (List.take 0 (List.replicate ys.length 0) ++
          (if 1 = 0 then (ys.drop 0).take ys.length else ((ys.drop 0).take ys.length).reverse) ++
          List.drop (0 + ys.length) (List.replicate ys.length 0)) =
      Assn.list p (xs ++ ys.reverse) := by
  simp only [List.take_zero, List.drop_zero, List.take_length, show (1 : ℕ) ≠ 0 by wr_omega,
    ite_false, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
    List.replicate_zero, List.append_nil]
  rw [Assn.list_append]

private lemma list_set3_of_rep5 (a b c : ℕ) :
    ((((List.replicate 5 0).set 0 a).set 1 b).set 2 c) = [a, b, c, 0, 0] := rfl

private lemma segsA_pre_extract {w : ℕ} {u : LcRunLvlSegsInput}
    {pCyl pCropDesc pRectDesc pPrepBuf pCutOut pSegBuf : ℕ}
    (h : LcRunLvlSegsPre w u pCyl pCropDesc pRectDesc pPrepBuf pCutOut pSegBuf) :
    let rA := 2 + u.i
    let jA := u.selAll.getD rA 0
    let Ci : Cycle := ⟨u.ls.getD (9 + u.g + 1 + u.i) [], u.ls.getD (9 + u.s + u.g + 1 + u.i) []⟩
    let radXa : Path := ⟨u.ls.getD (9 + 2 * u.s + jA) [], u.ls.getD (9 + 2 * u.s + u.K + jA) []⟩
    let radYa : Path := ⟨u.ls.getD (9 + 2 * u.s + u.r + jA) [], u.ls.getD (9 + 2 * u.s + u.K + u.r + jA) []⟩
    let railA := u.rails_S.getD rA ⟨[], []⟩
    10 ≤ u.n ∧ u.i < 3 * u.n + 2 ∧ 0 < u.s ∧ 2 * u.r ≤ u.K ∧
    u.g + 1 + u.i < u.s ∧ jA < u.r ∧
    9 + 2 * u.s + 2 * u.K ≤ u.ls.length ∧
    u.bX0.length = u.r ∧ u.bY0.length = u.r ∧
    u.selAll.length = 8 * u.n ∧ u.rails_S.length = 8 * u.n ∧
    0 < Ci.verts.length ∧ Ci.edges.length = Ci.verts.length ∧ Ci.verts.length ≤ u.S ∧
    u.vA ∈ Ci.verts ∧ u.uB ∈ Ci.verts ∧
    u.uA < 2 ^ w ∧ u.vA < 2 ^ w ∧ u.uB < 2 ^ w ∧ u.vB < 2 ^ w ∧
    u.axA ≤ u.bX0.getD jA 0 ∧ u.bX0.getD jA 0 < radXa.verts.length ∧ u.bX0.getD jA 0 ≤ radXa.edges.length ∧
    u.ayA ≤ u.bY0.getD jA 0 ∧ u.bY0.getD jA 0 < radYa.verts.length ∧ u.bY0.getD jA 0 ≤ radYa.edges.length ∧
    railA.edges.length + 1 = railA.verts.length ∧
    radXa.verts.length ≤ u.S ∧ radXa.edges.length ≤ u.S ∧
    radYa.verts.length ≤ u.S ∧ radYa.edges.length ≤ u.S ∧
    railA.verts.length ≤ u.S ∧ railA.edges.length ≤ u.S ∧
    u.dCrop.length = 46 ∧ u.dCrop[20]! = u.pBX0 ∧ u.dCrop[21]! = u.pBY0 ∧ u.dCrop[26]! = u.g ∧
    u.dRect.length = 38 ∧ u.dRect[2]! = u.pSelAll ∧ u.dRect[3]! = u.pRailsS ∧
    pCyl + (encParts u.ls).length < 2 ^ w ∧
    pCropDesc + 46 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧
    pPrepBuf + 3 * u.nG + 2 * u.mG + u.rails_S.length < 2 ^ w ∧
    u.pBX0 + u.r < 2 ^ w ∧ u.pBY0 + u.r < 2 ^ w ∧
    u.pSelAll + u.selAll.length < 2 ^ w ∧
    u.pRailsS + (Transaction.mk u.rails_S).encode.length < 2 ^ w ∧
    pCutOut + 8 < 2 ^ w ∧
    pSegBuf + (18 * u.S + 15) < 2 ^ w ∧
    8 * u.n < 2 ^ w ∧ 2 * u.S + 2 < 2 ^ w := by
  rcases h with ⟨hn10, hi, hsPos, h2rK, hgLt, hjALt, _, hlsL,
    hbXL, hbYL, hSelL, hRlL, hCiPos, hCiEL, hCiS, _, hvAIn, huBIn, _,
    huAw, hvAw, huBw, hvBw,
    haxA, hbxAV, hbxAE, hayA, hbyAV, hbyAE, hRaEL,
    hXaVS, hXaES, hYaVS, hYaES, hRaVS, hRaES,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    hCrL, hCr20, hCr21, hCr26, hRcL, hRc2, hRc3,
    hpCyl, hpCr, hpRc, hpPrep, hpBX, hpBY, hpSel, hpRlS, hpCut, hpSeg, h8n, h2S2⟩
  exact ⟨hn10, hi, hsPos, h2rK, hgLt, hjALt, hlsL,
    hbXL, hbYL, hSelL, hRlL, hCiPos, hCiEL, hCiS, hvAIn, huBIn,
    huAw, hvAw, huBw, hvBw,
    haxA, hbxAV, hbxAE, hayA, hbyAV, hbyAE, hRaEL,
    hXaVS, hXaES, hYaVS, hYaES, hRaVS, hRaES,
    hCrL, hCr20, hCr21, hCr26, hRcL, hRc2, hRc3,
    hpCyl, hpCr, hpRc, hpPrep, hpBX, hpBY, hpSel, hpRlS, hpCut, hpSeg, h8n, h2S2⟩

attribute [local irreducible] lcRunLvlSegsRO lcRunLvlSegsMidOut lcRunLvlSegsOut
  LcRunLvlSegsInput.midA LcRunLvlSegsInput.arcG lcCycleArcAvoiding lcMidPath

set_option maxHeartbeats 1600000 in
public theorem lcRunSphereLvlSegsA_meets {w : ℕ} {p : Program}
    {fn arcAvoidP midPathP copyRevP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereLvlSegsA arcAvoidP midPathP copyRevP))
    (hAA : Meets w p arcAvoidP ((lcCycleArcAvoidingSpec w).withCost fun x _ =>
      lcCycleArcAvoidingCost x.C.verts.length))
    (hMP : Meets w p midPathP ((lcRunMidPathSpec w).withCost fun x _ => lcRunMidPathCost x))
    (hCR : Meets w p copyRevP ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lcRunSphereLvlSegsASpec w).withCost fun u _ => lcRunSphereLvlSegsACost u.S) := by
  sep_enter u with hPre
  dsimp only [lcRunSphereLvlSegsACost]
  obtain ⟨hn10, hi, hsPos, h2rK, hgLt, hjALt, hlsL,
    hbXL, hbYL, hSelL, hRlL, hCiPos, hCiEL, hCiS, hvAIn, huBIn,
    huAw, hvAw, huBw, hvBw,
    haxA, hbxAV, hbxAE, hayA, hbyAV, hbyAE, hRaEL,
    hXaVS, hXaES, hYaVS, hYaES, hRaVS, hRaES,
    hCrL, hCr20, hCr21, hCr26, hRcL, hRc2, hRc3,
    hpCyl, hpCr, hpRc, hpPrep, hpBX, hpBY, hpSel, hpRlS, hpCut, hpSeg, h8n, h2S2⟩ :=
    segsA_pre_extract hPre
  clear hPre
  obtain ⟨hMidAE, hMidAV⟩ := lcRunLvlSegs_midA_lengths u hRaEL haxA hbxAV hbxAE hayA hbyAV hbyAE
  obtain ⟨harcGEV, harcGE⟩ := lcRunLvlSegs_arcG_lengths u huBIn hvAIn
  have harcGE_S : u.arcG.edges.length ≤ u.S := harcGE.trans hCiS
  have harcGV_S : u.arcG.verts.length ≤ u.S + 1 := by wr_omega
  have hEL : (encParts u.ls).length = 2 + u.ls.length + u.ls.flatten.length := by
    rw [encParts_length, List.length_flatten]; wr_omega
  wr_set rA := 2 + u.i
  wr_set jA := u.selAll.getD rA 0
  wr_set Ci : Cycle := ⟨u.ls.getD (9 + u.g + 1 + u.i) [], u.ls.getD (9 + u.s + u.g + 1 + u.i) []⟩
  wr_set radXa : Path := ⟨u.ls.getD (9 + 2 * u.s + jA) [], u.ls.getD (9 + 2 * u.s + u.K + jA) []⟩
  wr_set radYa : Path := ⟨u.ls.getD (9 + 2 * u.s + u.r + jA) [], u.ls.getD (9 + 2 * u.s + u.K + u.r + jA) []⟩
  wr_set railA := u.rails_S.getD rA ⟨[], []⟩
  wr_set bxA := u.bX0.getD jA 0; wr_set byA := u.bY0.getD jA 0
  have hMidA_eq : u.midA = lcMidPath radXa u.axA bxA railA radYa u.ayA byA := by
    unfold LcRunLvlSegsInput.midA; rfl
  have harcG_eq : u.arcG = lcCycleArcAvoiding Ci u.uB u.vA [u.uA, u.vB] := by
    unfold LcRunLvlSegsInput.arcG; rfl
  have hMidA_le : u.midA.edges.length ≤ 3 * u.S := by wr_omega
  have hMidAV_le : u.midA.verts.length ≤ 3 * u.S + 1 := by wr_omega
  have hUnfRO : lcRunLvlSegsRO u pCyl pCropDesc pRectDesc pPrepBuf pCutOut =
      Assn.list pCyl (encParts u.ls) * Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect *
      Assn.list u.pBX0 u.bX0 * Assn.list u.pBY0 u.bY0 * Assn.list u.pSelAll u.selAll *
      Assn.list u.pRailsS (Transaction.mk u.rails_S).encode *
      Assn.list (pPrepBuf + 3 * u.nG + 2 * u.mG) (lcRunTxPathOffs u.rails_S) *
      Assn.list pCutOut [u.axA, u.ayA, u.axB, u.ayB, u.uA, u.vA, u.uB, u.vB] := by
    unfold lcRunLvlSegsRO; rfl
  sep_apply hUnfRO
  sep_apply peel_segbuf pSegBuf u.S
  have hCr26' : u.dCrop[26]'(by wr_omega) = u.g := by rw [← getElem!_pos u.dCrop 26 (by wr_omega)]; exact hCr26
  have hCr20' : u.dCrop[20]'(by wr_omega) = u.pBX0 := by rw [← getElem!_pos u.dCrop 20 (by wr_omega)]; exact hCr20
  have hCr21' : u.dCrop[21]'(by wr_omega) = u.pBY0 := by rw [← getElem!_pos u.dCrop 21 (by wr_omega)]; exact hCr21
  have hRc2' : u.dRect[2]'(by wr_omega) = u.pSelAll := by rw [← getElem!_pos u.dRect 2 (by wr_omega)]; exact hRc2
  have hRc3' : u.dRect[3]'(by wr_omega) = u.pRailsS := by rw [← getElem!_pos u.dRect 3 (by wr_omega)]; exact hRc3
  sep_step; rw [hCr26'] at hg; subst g
  sep_step; rw [hCr20'] at hpBX0; subst pBX0
  sep_step; rw [hCr21'] at hpBY0; subst pBY0
  sep_step; rw [hRc2'] at hpSelAll; subst pSelAll
  sep_step; rw [hRc3'] at hpRailsS; subst pRailsS
  sep_step; subst pRailOffs
  sep_step; subst rA_1
  sep_step; have hjA_e : jA_1 = jA := by
    rw [hjA_1]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  subst hjA_e
  sep_step; simp only [List.getElem_cons_zero] at haxA_1; subst axA
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hayA_1; subst ayA
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at huA; subst uA
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hvA; subst vA
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at huB; subst uB
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hvB; subst vB
  sep_step; have hbxA_e : bxA_1 = bxA := by rw [hbxA_1]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  subst hbxA_e
  sep_step; have hbyA_e : byA_1 = byA := by rw [hbyA_1]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  subst hbyA_e
  clear hCr26' hCr20' hCr21' hRc2' hRc3'
  have hBox := (lcSepBox_eq (Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect *
    Assn.list u.pBX0 u.bX0 * Assn.list u.pBY0 u.bY0 * Assn.list u.pSelAll u.selAll *
    Assn.list pCutOut [u.axA, u.ayA, u.axB, u.ayB, u.uA, u.vA, u.uB, u.vB])).symm
  sep_apply hBox
  sep_step; subst cVIdx
  sep_step; subst cEIdx
  have hstCV_g := lcRunLvlSegs_encParts_start u.ls (show 9 + u.g + 1 + u.i < u.ls.length by wr_omega)
  have henCV_g := lcRunLvlSegs_encParts_end u.ls (show 9 + u.g + 1 + u.i < u.ls.length by wr_omega)
  have hstCE_g := lcRunLvlSegs_encParts_start u.ls (show 9 + u.s + u.g + 1 + u.i < u.ls.length by wr_omega)
  have hCV_le : partStart u.ls (9 + u.g + 1 + u.i) + Ci.verts.length ≤ (encParts u.ls).length :=
    partStart_add_le u.ls (show 9 + u.g + 1 + u.i < u.ls.length by wr_omega)
  have hCE_le : partStart u.ls (9 + u.s + u.g + 1 + u.i) + Ci.edges.length ≤ (encParts u.ls).length :=
    partStart_add_le u.ls (show 9 + u.s + u.g + 1 + u.i < u.ls.length by wr_omega)
  sep_step; have hstCV' : stCV = partStart u.ls (9 + u.g + 1 + u.i) := by
    rw [hstCV]; convert hstCV_g using 2; wr_omega
  subst hstCV'
  sep_step; have henCV' : enCV = partStart u.ls (9 + u.g + 1 + u.i) + Ci.verts.length := by
    rw [henCV]; convert henCV_g using 2; wr_omega
  subst henCV'
  sep_step; subst lenC
  sep_step; have hstCE' : stCE = partStart u.ls (9 + u.s + u.g + 1 + u.i) := by
    rw [hstCE]; convert hstCE_g using 2; wr_omega
  subst hstCE'
  sep_step
  sep_step; subst pArcGE
  sep_step; subst pSegVF
  sep_step; subst pSegEF
  sep_step; subst pSegVO
  sep_step; subst pSegEO
  -- Call 1: arcG via `lcCycleArcAvoiding`
  have hSpCi := lcRun_encParts_split2 pCyl u.ls
    (show 9 + u.g + 1 + u.i < 9 + u.s + u.g + 1 + u.i by wr_omega)
    (show 9 + u.s + u.g + 1 + u.i < u.ls.length by wr_omega)
  sep_apply hSpCi
  have hPeelGV : Assn.free pSegBuf (u.S + 1) =
      Assn.free pSegBuf (Ci.verts.length + 1) *
      Assn.free (pSegBuf + (Ci.verts.length + 1)) (u.S + 1 - (Ci.verts.length + 1)) := by
    rw [← lcRunLvlSegs_free_peel, Nat.add_sub_cancel' (by wr_omega)]
  have hPeelGE : Assn.free (pSegBuf + u.S + 1) u.S =
      Assn.free (pSegBuf + u.S + 1) Ci.verts.length *
      Assn.free (pSegBuf + u.S + 1 + Ci.verts.length) (u.S - Ci.verts.length) := by
    rw [← lcRunLvlSegs_free_peel, Nat.add_sub_cancel' (by wr_omega)]
  sep_apply hPeelGV
  sep_apply hPeelGE
  sep_step from (⟨Ci, u.uB, u.vA, u.uA, u.vB⟩ : CycleArcInput)
  sep_apply hSpCi.symm
  -- Rewrite `lcCycleArcAvoiding Ci ...` to `u.arcG`
  have hArcGV_rw : Assn.list pSegBuf (lcCycleArcAvoiding Ci u.uB u.vA [u.uA, u.vB]).verts =
      Assn.list pSegBuf u.arcG.verts := by rw [harcG_eq]
  have hArcGE_rw : Assn.list (pSegBuf + u.S + 1) (lcCycleArcAvoiding Ci u.uB u.vA [u.uA, u.vB]).edges =
      Assn.list (pSegBuf + u.S + 1) u.arcG.edges := by rw [harcG_eq]
  have hArcGBV_rw : Assn.block (pSegBuf + (lcCycleArcAvoiding Ci u.uB u.vA [u.uA, u.vB]).verts.length)
      (Ci.verts.length + 1 - (lcCycleArcAvoiding Ci u.uB u.vA [u.uA, u.vB]).verts.length) =
      Assn.block (pSegBuf + u.arcG.verts.length) (Ci.verts.length + 1 - u.arcG.verts.length) := by rw [harcG_eq]
  have hArcGBE_rw : Assn.block (pSegBuf + u.S + 1 + (lcCycleArcAvoiding Ci u.uB u.vA [u.uA, u.vB]).edges.length)
      (Ci.verts.length - (lcCycleArcAvoiding Ci u.uB u.vA [u.uA, u.vB]).edges.length) =
      Assn.block (pSegBuf + u.S + 1 + u.arcG.edges.length) (Ci.verts.length - u.arcG.edges.length) := by rw [harcG_eq]
  rw [← harcG_eq] at hlG
  sep_apply hArcGV_rw; sep_apply hArcGE_rw; sep_apply hArcGBV_rw; sep_apply hArcGBE_rw
  -- Call 2: midA via `lcRunMidPath`
  have hXaV_le : partStart u.ls (9 + 2 * u.s + jA) + radXa.verts.length ≤ (encParts u.ls).length :=
    partStart_add_le u.ls (show 9 + 2 * u.s + jA < u.ls.length by wr_omega)
  have hYaV_le : partStart u.ls (9 + 2 * u.s + u.r + jA) + radYa.verts.length ≤ (encParts u.ls).length :=
    partStart_add_le u.ls (show 9 + 2 * u.s + u.r + jA < u.ls.length by wr_omega)
  have hXaE_le : partStart u.ls (9 + 2 * u.s + u.K + jA) + radXa.edges.length ≤ (encParts u.ls).length :=
    partStart_add_le u.ls (show 9 + 2 * u.s + u.K + jA < u.ls.length by wr_omega)
  have hYaE_le : partStart u.ls (9 + 2 * u.s + u.K + u.r + jA) + radYa.edges.length ≤ (encParts u.ls).length :=
    partStart_add_le u.ls (show 9 + 2 * u.s + u.K + u.r + jA < u.ls.length by wr_omega)
  sep_step; have hstXaV' : stXaV = partStart u.ls (9 + 2 * u.s + jA) := by
    rw [hstXaV]; convert lcRunLvlSegs_encParts_start u.ls (show 9 + 2 * u.s + jA < u.ls.length by wr_omega) using 2; wr_omega
  subst hstXaV'
  sep_step; have hstYaV' : stYaV = partStart u.ls (9 + 2 * u.s + u.r + jA) := by
    rw [hstYaV]; convert lcRunLvlSegs_encParts_start u.ls (show 9 + 2 * u.s + u.r + jA < u.ls.length by wr_omega) using 2; wr_omega
  subst hstYaV'
  sep_step; have hstXaE' : stXaE = partStart u.ls (9 + 2 * u.s + u.K + jA) := by
    rw [hstXaE]; convert lcRunLvlSegs_encParts_start u.ls (show 9 + 2 * u.s + u.K + jA < u.ls.length by wr_omega) using 2; wr_omega
  subst hstXaE'
  sep_step; have hstYaE' : stYaE = partStart u.ls (9 + 2 * u.s + u.K + u.r + jA) := by
    rw [hstYaE]; convert lcRunLvlSegs_encParts_start u.ls (show 9 + 2 * u.s + u.K + u.r + jA < u.ls.length by wr_omega) using 2; wr_omega
  subst hstYaE'
  have hOffsL : (lcRunTxPathOffs u.rails_S).length = 8 * u.n := by simp [lcRunTxPathOffs, hRlL]
  have hTxA := lcRunLvlSegs_tx_split_path u.pRailsS u.rails_S (k := rA) (by wr_omega)
  have hoffA_le := lcRunLvlSegs_tx_off_le u.rails_S (k := rA) (by wr_omega)
  wr_set offAv := (lcRunTxPathOffs u.rails_S).getD rA 0
  sep_step; have hoffA' : offA = offAv := by
    rw [hoffA]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  subst hoffA'
  sep_apply hTxA
  sep_step; subst vLA
  sep_step; subst eLA
  have hSpA := lcRunLvlSegs_encParts_split4 pCyl u.ls
    (show 9 + 2 * u.s + jA < 9 + 2 * u.s + u.r + jA by wr_omega)
    (show 9 + 2 * u.s + u.r + jA < 9 + 2 * u.s + u.K + jA by wr_omega)
    (show 9 + 2 * u.s + u.K + jA < 9 + 2 * u.s + u.K + u.r + jA by wr_omega)
    (show 9 + 2 * u.s + u.K + u.r + jA < u.ls.length by wr_omega)
  sep_apply hSpA
  have hPeelVF1 : Assn.free (pSegBuf + 2 * u.S + 1) (8 * u.S + 4) =
      Assn.free (pSegBuf + 2 * u.S + 1) u.midA.verts.length *
      Assn.free (pSegBuf + 2 * u.S + 1 + u.midA.verts.length) (8 * u.S + 4 - u.midA.verts.length) := by
    rw [← lcRunLvlSegs_free_peel, Nat.add_sub_cancel' (by wr_omega)]
  have hPeelEF1 : Assn.free (pSegBuf + 10 * u.S + 5) (8 * u.S) =
      Assn.free (pSegBuf + 10 * u.S + 5) u.midA.edges.length *
      Assn.free (pSegBuf + 10 * u.S + 5 + u.midA.edges.length) (8 * u.S - u.midA.edges.length) := by
    rw [← lcRunLvlSegs_free_peel, Nat.add_sub_cancel' (by wr_omega)]
  sep_apply hPeelVF1
  sep_apply hPeelEF1
  have hMidA_V_lt : u.pRailsS + offAv + 1 + railA.verts.length < 2 ^ w := by
    change u.pRailsS + offAv + 1 + (u.rails_S.getD rA ⟨[], []⟩).verts.length < 2 ^ w; wr_omega
  have hMidA_E_lt : u.pRailsS + offAv + 2 + (u.rails_S.getD rA ⟨[], []⟩).verts.length + railA.edges.length < 2 ^ w := by
    change u.pRailsS + offAv + 2 + (u.rails_S.getD rA ⟨[], []⟩).verts.length +
      (u.rails_S.getD rA ⟨[], []⟩).edges.length < 2 ^ w; wr_omega
  sep_step from (⟨radXa, u.axA, bxA, railA, radYa, u.ayA, byA, u.midA.verts.length, u.midA.edges.length⟩ : LcRunMidPathInput)
  sep_apply hSpA.symm
  sep_apply hTxA.symm
  have hMidAV_rw : Assn.list (pSegBuf + 2 * u.S + 1) (lcMidPath radXa u.axA bxA railA radYa u.ayA byA).verts =
      Assn.list (pSegBuf + 2 * u.S + 1) u.midA.verts := by rw [hMidA_eq]
  have hMidAE_rw : Assn.list (pSegBuf + 10 * u.S + 5) (lcMidPath radXa u.axA bxA railA radYa u.ayA byA).edges =
      Assn.list (pSegBuf + 10 * u.S + 5) u.midA.edges := by rw [hMidA_eq]
  have hMidABV_rw : Assn.free (pSegBuf + 2 * u.S + 1 + (lcMidPath radXa u.axA bxA railA radYa u.ayA byA).verts.length)
      (u.midA.verts.length - (lcMidPath radXa u.axA bxA railA radYa u.ayA byA).verts.length) = Assn.emp := by
    rw [← hMidA_eq, Nat.sub_self]; rfl
  have hMidABE_rw : Assn.free (pSegBuf + 10 * u.S + 5 + (lcMidPath radXa u.axA bxA railA radYa u.ayA byA).edges.length)
      (u.midA.edges.length - (lcMidPath radXa u.axA bxA railA radYa u.ayA byA).edges.length) = Assn.emp := by
    rw [← hMidA_eq, Nat.sub_self]; rfl
  rw [← hMidA_eq] at hlA
  sep_apply hMidAV_rw; sep_apply hMidAE_rw; sep_apply hMidABV_rw; sep_apply hMidABE_rw
  -- Calls 3–4: copy `arcG.reverse` via `lcCopyRevSlice`
  have hPeelVF2 : Assn.free (pSegBuf + 2 * u.S + 1 + u.midA.verts.length) (8 * u.S + 4 - u.midA.verts.length) =
      Assn.list (pSegBuf + 2 * u.S + 1 + u.midA.verts.length) (List.replicate u.arcG.verts.length 0) *
      Assn.free (pSegBuf + 2 * u.S + 1 + u.midA.verts.length + u.arcG.verts.length)
        (8 * u.S + 4 - u.midA.verts.length - u.arcG.verts.length) := by
    rw [show Assn.list (pSegBuf + 2 * u.S + 1 + u.midA.verts.length) (List.replicate u.arcG.verts.length 0) =
      Assn.free (pSegBuf + 2 * u.S + 1 + u.midA.verts.length) u.arcG.verts.length from rfl,
      ← lcRunLvlSegs_free_peel]
    congr 1; wr_omega
  have hPeelEF2 : Assn.free (pSegBuf + 10 * u.S + 5 + u.midA.edges.length) (8 * u.S - u.midA.edges.length) =
      Assn.list (pSegBuf + 10 * u.S + 5 + u.midA.edges.length) (List.replicate u.arcG.edges.length 0) *
      Assn.free (pSegBuf + 10 * u.S + 5 + u.midA.edges.length + u.arcG.edges.length)
        (8 * u.S - u.midA.edges.length - u.arcG.edges.length) := by
    rw [show Assn.list (pSegBuf + 10 * u.S + 5 + u.midA.edges.length) (List.replicate u.arcG.edges.length 0) =
      Assn.free (pSegBuf + 10 * u.S + 5 + u.midA.edges.length) u.arcG.edges.length from rfl,
      ← lcRunLvlSegs_free_peel]
    congr 1; wr_omega
  sep_apply hPeelVF2
  sep_apply hPeelEF2
  sep_step from (⟨u.arcG.verts, 0, u.arcG.verts.length, List.replicate u.arcG.verts.length 0, 0, 1⟩ : CopyRevSliceInput)
  sep_step from (⟨u.arcG.edges, 0, u.arcG.edges.length, List.replicate u.arcG.edges.length 0, 0, 1⟩ : CopyRevSliceInput)
  -- Collapse `pArcGV, pArcGE`, write `pSegVO[0..2]` & `pSegEO[0..2]`, pack `lcRunLvlSegsMidOut`
  sep_apply collapse_arcG_scratch pSegBuf u.S Ci.verts.length u.arcG.verts u.arcG.edges
    (by dsimp only [Ci]; wr_omega) harcGE hCiS
  sep_apply merge_copyRev_pair (pSegBuf + 2 * u.S + 1) u.midA.verts u.arcG.verts
  sep_apply merge_copyRev_pair (pSegBuf + 10 * u.S + 5) u.midA.edges u.arcG.edges
  sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step
  sep_apply hBox.symm
  sep_apply hUnfRO.symm
  have hPackMid :
      Assn.block pSegBuf (2 * u.S + 1) *
      Assn.list (pSegBuf + 2 * u.S + 1) (u.midA.verts ++ u.arcG.verts.reverse) *
      Assn.free (pSegBuf + 2 * u.S + 1 + u.midA.verts.length + u.arcG.verts.length)
        (8 * u.S + 4 - u.midA.verts.length - u.arcG.verts.length) *
      Assn.list (pSegBuf + 10 * u.S + 5) (u.midA.edges ++ u.arcG.edges.reverse) *
      Assn.free (pSegBuf + 10 * u.S + 5 + u.midA.edges.length + u.arcG.edges.length)
        (8 * u.S - u.midA.edges.length - u.arcG.edges.length) *
      Assn.list (pSegBuf + 18 * u.S + 5)
        ((((List.replicate 5 0).set 0 0).set 1 (u.midA.edges.length + 1)).set 2
          (u.midA.edges.length + 1 + u.arcG.edges.length + 1)) *
      Assn.list (pSegBuf + 18 * u.S + 10)
        ((((List.replicate 5 0).set 0 0).set 1 u.midA.edges.length).set 2
          (u.midA.edges.length + u.arcG.edges.length)) =
      lcRunLvlSegsMidOut u pSegBuf := by
    rw [list_set3_of_rep5, list_set3_of_rep5]
    unfold lcRunLvlSegsMidOut
    simp only [Path.reverse, List.length_append, List.length_reverse]
    rw [hMidAV, show u.midA.edges.length + 1 + u.arcG.edges.length + 1 =
        (u.midA.edges.length + 1) + u.arcG.verts.length by wr_omega,
      show pSegBuf + 2 * u.S + 1 + (u.midA.edges.length + 1) + u.arcG.verts.length =
        pSegBuf + 2 * u.S + 1 + (u.midA.edges.length + 1 + u.arcG.verts.length) by wr_omega,
      show 8 * u.S + 4 - (u.midA.edges.length + 1) - u.arcG.verts.length =
        8 * u.S + 4 - (u.midA.edges.length + 1 + u.arcG.verts.length) by wr_omega,
      show pSegBuf + 10 * u.S + 5 + u.midA.edges.length + u.arcG.edges.length =
        pSegBuf + 10 * u.S + 5 + (u.midA.edges.length + u.arcG.edges.length) by wr_omega,
      show 8 * u.S - u.midA.edges.length - u.arcG.edges.length =
        8 * u.S - (u.midA.edges.length + u.arcG.edges.length) by wr_omega]
  sep_apply hPackMid
  dsimp only [lcCycleArcAvoidingCost, lcRunMidPathCost, lcCopyRevSliceCost]
  sep_step

end MinorDecomp
