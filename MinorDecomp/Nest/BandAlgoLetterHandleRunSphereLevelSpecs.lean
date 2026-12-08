/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelPrepA
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelOne
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelTrace
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Level Sub-Procedure Specifications (`lhRunSphPrepRails`, `lhRunSphPrepRays`, `lhRunSphLevelStep`, `lhRunSphereLevels`)

Definitions-only file publishing the `wram_def`s, input/validity records, specifications, spaces,
and costs for the open level-loop sub-procedures of Stage (d) (`lhRunSphere`), re-exported by
`Nest/BandAlgoLetterHandleRunSphereSpecs.lean`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunSphPrepRails` & `lhRunSphPrepRays`: Per-Level Input Extraction -/

/-- Input index for `lhRunSphPrepRails`. -/
structure LhRunSphPrepRailsInput where
  rails0 : List Path
  rails1 : List Path
  n : ℕ
  i : ℕ
  cap : ℕ

/-- The 4 paths `[rails0[a], rails0[b], rails1[a], rails1[b]]` for level `i`. -/
def lhRunSphPrepRailsList (x : LhRunSphPrepRailsInput) : List Path :=
  let a := 2 + x.i; let b := 8 * x.n - 3 - x.i
  [x.rails0.getD a ⟨[], []⟩, x.rails0.getD b ⟨[], []⟩,
   x.rails1.getD a ⟨[], []⟩, x.rails1.getD b ⟨[], []⟩]

/-- Words consumed inside `pBuf` by the first `k` paths. -/
def lhRunSphPrepRailOff (rails : List Path) (k : ℕ) : ℕ :=
  ((rails.take k).map fun P => P.verts.length + P.edges.length).sum

/-- Deterministic vertex pointers for the 4 copied paths inside `pBuf`. -/
def lhRunSphPrepRailVPtrs (rails : List Path) (pBuf : ℕ) : List ℕ :=
  (List.range 4).map fun k => pBuf + lhRunSphPrepRailOff rails k

/-- Deterministic edge pointers for the 4 copied paths inside `pBuf`. -/
def lhRunSphPrepRailEPtrs (rails : List Path) (pBuf : ℕ) : List ℕ :=
  (List.range 4).map fun k =>
    pBuf + lhRunSphPrepRailOff rails k + (rails.getD k ⟨[], []⟩).verts.length

/-- Linear cost bound for `lhRunSphPrepRails`. -/
def lhRunSphPrepRailsCost (x : LhRunSphPrepRailsInput) : ℕ :=
  130 * ((lhRunSphPrepRailsList x).map fun P => P.edges.length).sum + 1800

/-- Precondition bundle for `lhRunSphPrepRails`. -/
structure LhRunSphPrepRailsValid (w : ℕ) (x : LhRunSphPrepRailsInput)
    (pRails0 pRails1 pTxOff0 pTxOff1 pOut pBuf : ℕ) : Prop where
  ha0 : 2 + x.i < x.rails0.length
  hb0 : 8 * x.n - 3 - x.i < x.rails0.length
  ha1 : 2 + x.i < x.rails1.length
  hb1 : 8 * x.n - 3 - x.i < x.rails1.length
  hEL : ∀ k < 4, ((lhRunSphPrepRailsList x).getD k ⟨[], []⟩).edges.length + 1 =
    ((lhRunSphPrepRailsList x).getD k ⟨[], []⟩).verts.length
  hCap : lhRunSphPrepRailOff (lhRunSphPrepRailsList x) 4 ≤ x.cap
  hpRails0 : pRails0 + (Transaction.mk x.rails0).encode.length < 2 ^ w
  hpRails1 : pRails1 + (Transaction.mk x.rails1).encode.length < 2 ^ w
  hpTxOff0 : pTxOff0 + x.rails0.length < 2 ^ w
  hpTxOff1 : pTxOff1 + x.rails1.length < 2 ^ w
  hpOut : pOut + 12 < 2 ^ w
  hpBuf : pBuf + x.cap < 2 ^ w
  hn : 8 * x.n < 2 ^ w
  hw1 : 1 < 2 ^ w

/-- Copy the 4 paths of level `i` tightly into `pBuf`, writing `[pRailVP, pRailEP, pRailLen]` into
`pOut[0..11]` and returning `pBuf + used`. -/
wram_def lhRunSphPrepRails (copyTxP : ℕ)
    (pRails0, pRails1, pTxOff0, pTxOff1, n, i, pOut, pBuf) {
  a := 2 + i
  b := 8 * n - 3 - i
  pos := pBuf
  l0 := copyTxP(pRails0, pTxOff0, a, pos)
  mem[pOut + 0] := pos; mem[pOut + 4] := pos + l0 + 1; mem[pOut + 8] := l0
  pos := pos + 2 * l0 + 1
  l1 := copyTxP(pRails0, pTxOff0, b, pos)
  mem[pOut + 1] := pos; mem[pOut + 5] := pos + l1 + 1; mem[pOut + 9] := l1
  pos := pos + 2 * l1 + 1
  l2 := copyTxP(pRails1, pTxOff1, a, pos)
  mem[pOut + 2] := pos; mem[pOut + 6] := pos + l2 + 1; mem[pOut + 10] := l2
  pos := pos + 2 * l2 + 1
  l3 := copyTxP(pRails1, pTxOff1, b, pos)
  mem[pOut + 3] := pos; mem[pOut + 7] := pos + l3 + 1; mem[pOut + 11] := l3
  pos := pos + 2 * l3 + 1
  return pos
}

/-- Specification of `lhRunSphPrepRails`. -/
def lhRunSphPrepRailsSpec (w : ℕ) : Spec LhRunSphPrepRailsInput where
  pre := fun x args =>
    ⨆ (pRails0 : ℕ) (pRails1 : ℕ) (pTxOff0 : ℕ) (pTxOff1 : ℕ) (pOut : ℕ) (pBuf : ℕ),
      ⌜args = [pRails0, pRails1, pTxOff0, pTxOff1, x.n, x.i, pOut, pBuf] ∧
        LhRunSphPrepRailsValid w x pRails0 pRails1 pTxOff0 pTxOff1 pOut pBuf⌝ *
      Assn.list pRails0 (Transaction.mk x.rails0).encode *
      Assn.list pRails1 (Transaction.mk x.rails1).encode *
      Assn.list pTxOff0 (lhRunTxOffsList x.rails0) *
      Assn.list pTxOff1 (lhRunTxOffsList x.rails1) *
      Assn.free pOut 12 * Assn.free pBuf x.cap
  post := fun x args ret =>
    ⨆ (pRails0 : ℕ) (pRails1 : ℕ) (pTxOff0 : ℕ) (pTxOff1 : ℕ) (pOut : ℕ) (pBuf : ℕ),
      let rails := lhRunSphPrepRailsList x
      let used := lhRunSphPrepRailOff rails 4
      ⌜args = [pRails0, pRails1, pTxOff0, pTxOff1, x.n, x.i, pOut, pBuf] ∧ ret = pBuf + used⌝ *
      Assn.list pRails0 (Transaction.mk x.rails0).encode *
      Assn.list pRails1 (Transaction.mk x.rails1).encode *
      Assn.list pTxOff0 (lhRunTxOffsList x.rails0) *
      Assn.list pTxOff1 (lhRunTxOffsList x.rails1) *
      Assn.list pOut (lhRunSphPrepRailVPtrs rails pBuf) *
      Assn.list (pOut + 4) (lhRunSphPrepRailEPtrs rails pBuf) *
      Assn.list (pOut + 8) (rails.map fun P => P.edges.length) *
      lhRunListArrAssn (lhRunSphPrepRailVPtrs rails pBuf) (rails.map Path.verts) *
      lhRunListArrAssn (lhRunSphPrepRailEPtrs rails pBuf) (rails.map Path.edges) *
      Assn.free (pBuf + used) (x.cap - used)

/-- Input index for `lhRunSphPrepRays`. -/
structure LhRunSphPrepRaysInput where
  cylPs : List (List ℕ)
  s : ℕ
  K : ℕ
  r : ℕ
  n : ℕ
  g : ℕ
  i : ℕ
  sel0 : List ℕ
  sel1 : List ℕ
  b0 : List ℕ
  cap : ℕ

/-- The 8 global radial path indices `[qX0a, qX0b, qX1a, qX1b, qY0a, qY0b, qY1a, qY1b]` for level
`i`. -/
def lhRunSphPrepRayIdxs (x : LhRunSphPrepRaysInput) : List ℕ :=
  let a := 2 + x.i; let b := 8 * x.n - 3 - x.i
  let s0a := x.sel0.getD a 0; let s0b := x.sel0.getD b 0
  let s1a := x.sel1.getD a 0; let s1b := x.sel1.getD b 0
  [s0a, s0b, x.r + s1a, x.r + s1b,
   3 * x.r - 1 - s0a, 3 * x.r - 1 - s0b, 4 * x.r - 1 - s1a, 4 * x.r - 1 - s1b]

/-- The cycle `C_{g + 1 + i}` extracted from `x.cylPs`. -/
def lhRunSphPrepRing (x : LhRunSphPrepRaysInput) : Cycle :=
  ⟨x.cylPs.getD (9 + x.g + 1 + x.i) [], x.cylPs.getD (9 + x.s + x.g + 1 + x.i) []⟩

/-- The 8 radial paths extracted from `x.cylPs` for level `i`. -/
def lhRunSphPrepRads (x : LhRunSphPrepRaysInput) : List Path :=
  (lhRunSphPrepRayIdxs x).map fun q =>
    ⟨x.cylPs.getD (9 + 2 * x.s + q) [], x.cylPs.getD (9 + 2 * x.s + x.K + q) []⟩

/-- The 8 restriction indices `bVals` extracted from `x.b0` for level `i`. -/
def lhRunSphPrepBVals (x : LhRunSphPrepRaysInput) : List ℕ :=
  (lhRunSphPrepRayIdxs x).map fun q => x.b0.getD q 0

/-- Words consumed in `pBuf` by cycle `Ci` plus the first `k` radial paths. -/
def lhRunSphPrepRayOff (x : LhRunSphPrepRaysInput) (k : ℕ) : ℕ :=
  let Ci := lhRunSphPrepRing x
  Ci.verts.length + Ci.edges.length +
    (((lhRunSphPrepRads x).take k).map fun P => P.verts.length + P.edges.length).sum

/-- Deterministic vertex pointers for the 8 copied radial paths inside `pBuf`. -/
def lhRunSphPrepRadVPtrs (x : LhRunSphPrepRaysInput) (pBuf : ℕ) : List ℕ :=
  (List.range 8).map fun k => pBuf + lhRunSphPrepRayOff x k

/-- Deterministic edge pointers for the 8 copied radial paths inside `pBuf`. -/
def lhRunSphPrepRadEPtrs (x : LhRunSphPrepRaysInput) (pBuf : ℕ) : List ℕ :=
  let rads := lhRunSphPrepRads x
  (List.range 8).map fun k =>
    pBuf + lhRunSphPrepRayOff x k + (rads.getD k ⟨[], []⟩).verts.length

/-- Linear cost bound for `lhRunSphPrepRays`. -/
def lhRunSphPrepRaysCost (x : LhRunSphPrepRaysInput) : ℕ :=
  65 * lhRunSphPrepRayOff x 8 + 4500

/-- Precondition bundle for `lhRunSphPrepRays`. -/
structure LhRunSphPrepRaysValid (w : ℕ) (x : LhRunSphPrepRaysInput)
    (pCyl pSel0 pSel1 pB0 pMeta pBuf : ℕ) : Prop where
  hCiV : 9 + x.g + 1 + x.i < x.cylPs.length
  hCiE : 9 + x.s + x.g + 1 + x.i < x.cylPs.length
  hSel0 : 2 + x.i < x.sel0.length ∧ 8 * x.n - 3 - x.i < x.sel0.length
  hSel1 : 2 + x.i < x.sel1.length ∧ 8 * x.n - 3 - x.i < x.sel1.length
  hSelLt : x.sel0.getD (2 + x.i) 0 < x.r ∧ x.sel0.getD (8 * x.n - 3 - x.i) 0 < x.r ∧
    x.sel1.getD (2 + x.i) 0 < x.r ∧ x.sel1.getD (8 * x.n - 3 - x.i) 0 < x.r
  h4rK : 4 * x.r ≤ x.K
  h4rB0 : 4 * x.r ≤ x.b0.length
  hRayPs : 9 + 2 * x.s + 2 * x.K ≤ x.cylPs.length
  hCap : lhRunSphPrepRayOff x 8 ≤ x.cap
  hpCyl : pCyl + (encParts x.cylPs).length < 2 ^ w
  hpSel0 : pSel0 + x.sel0.length < 2 ^ w
  hpSel1 : pSel1 + x.sel1.length < 2 ^ w
  hpB0 : pB0 + x.b0.length < 2 ^ w
  hpMeta : pMeta + 79 < 2 ^ w
  hpBuf : pBuf + x.cap < 2 ^ w
  hBounds : 8 * x.n < 2 ^ w ∧ 9 + 2 * x.s + 2 * x.K < 2 ^ w ∧ 4 * x.r < 2 ^ w ∧ 1 < 2 ^ w

/-- Copy cycle `Ci` and the 8 radial paths of level `i` from `encParts cylPs` into `pBuf`, writing
metadata into `pMeta[0..34]` (using `pMeta[35..78]` as scratch) and returning `pBuf + used`. -/
wram_def lhRunSphPrepRays (copyPartP : ℕ)
    (pCyl, s, K, r, n, g, i, pSel0, pSel1, pB0, pMeta, pBuf) {
  a := 2 + i; b := 8 * n - 3 - i
  s0a := mem[pSel0 + a]; s0b := mem[pSel0 + b]
  s1a := mem[pSel1 + a]; s1b := mem[pSel1 + b]
  mem[pMeta + 35] := s0a; mem[pMeta + 36] := s0b
  mem[pMeta + 37] := r + s1a; mem[pMeta + 38] := r + s1b
  mem[pMeta + 39] := 3 * r - 1 - s0a; mem[pMeta + 40] := 3 * r - 1 - s0b
  mem[pMeta + 41] := 4 * r - 1 - s1a; mem[pMeta + 42] := 4 * r - 1 - s1b
  pos := pBuf
  lenCV := copyPartP(pCyl, 9 + g + 1 + i, pos, pMeta + 43)
  pCE := pos + lenCV
  lenCE := copyPartP(pCyl, 9 + s + g + 1 + i, pCE, pMeta + 45)
  mem[pMeta + 0] := pos; mem[pMeta + 1] := pCE; mem[pMeta + 2] := lenCV
  pos := pCE + lenCE
  for j in 0 .. 8 {
    q := mem[pMeta + 35 + j]
    bv := mem[pB0 + q]
    mem[pMeta + 27 + j] := bv
    pV := pos
    lV := copyPartP(pCyl, 9 + 2 * s + q, pV, pMeta + 47 + 4 * j)
    pE := pV + lV
    lE := copyPartP(pCyl, 9 + 2 * s + K + q, pE, pMeta + 49 + 4 * j)
    mem[pMeta + 3 + j] := pV; mem[pMeta + 11 + j] := lV; mem[pMeta + 19 + j] := pE
    pos := pE + lE
  }
  return pos
}

/-- Specification of `lhRunSphPrepRays`. -/
def lhRunSphPrepRaysSpec (w : ℕ) : Spec LhRunSphPrepRaysInput where
  pre := fun x args =>
    ⨆ (pCyl : ℕ) (pSel0 : ℕ) (pSel1 : ℕ) (pB0 : ℕ) (pMeta : ℕ) (pBuf : ℕ),
      ⌜args = [pCyl, x.s, x.K, x.r, x.n, x.g, x.i, pSel0, pSel1, pB0, pMeta, pBuf] ∧
        LhRunSphPrepRaysValid w x pCyl pSel0 pSel1 pB0 pMeta pBuf⌝ *
      Assn.list pCyl (encParts x.cylPs) * Assn.list pSel0 x.sel0 *
      Assn.list pSel1 x.sel1 * Assn.list pB0 x.b0 *
      Assn.free pMeta 79 * Assn.free pBuf x.cap
  post := fun x args ret =>
    ⨆ (pCyl : ℕ) (pSel0 : ℕ) (pSel1 : ℕ) (pB0 : ℕ) (pMeta : ℕ) (pBuf : ℕ),
      let Ci := lhRunSphPrepRing x
      let rads := lhRunSphPrepRads x
      let used := lhRunSphPrepRayOff x 8
      ⌜args = [pCyl, x.s, x.K, x.r, x.n, x.g, x.i, pSel0, pSel1, pB0, pMeta, pBuf] ∧
        ret = pBuf + used⌝ *
      Assn.list pCyl (encParts x.cylPs) * Assn.list pSel0 x.sel0 *
      Assn.list pSel1 x.sel1 * Assn.list pB0 x.b0 *
      Assn.list pMeta [pBuf, pBuf + Ci.verts.length, Ci.verts.length] *
      Assn.list (pMeta + 3) (lhRunSphPrepRadVPtrs x pBuf) *
      Assn.list (pMeta + 11) ((rads.map Path.verts).map List.length) *
      Assn.list (pMeta + 19) (lhRunSphPrepRadEPtrs x pBuf) *
      Assn.list (pMeta + 27) (lhRunSphPrepBVals x) *
      Assn.block (pMeta + 35) 44 *
      Assn.list pBuf Ci.verts * Assn.list (pBuf + Ci.verts.length) Ci.edges *
      lhRunListArrAssn (lhRunSphPrepRadVPtrs x pBuf) (rads.map Path.verts) *
      lhRunListArrAssn (lhRunSphPrepRadEPtrs x pBuf) (rads.map Path.edges) *
      Assn.free (pBuf + used) (x.cap - used)

/-! ## 2. `lhRunSphLevelStep` & `lhRunSphereLevels`: All `3n + 2` Levels -/

/-- Pointer record for all read-only tables consumed by `lhRunSphereLevels`. -/
structure LhRunSphLevelsPtrs where
  pCyl : ℕ
  pSel0 : ℕ
  pSel1 : ℕ
  pB0 : ℕ
  pRails0 : ℕ
  pRails1 : ℕ
  pSphT0 : ℕ
  pSphT1 : ℕ
  pSphT2 : ℕ
  pSphLb : ℕ
  pSphIsNode : ℕ
  pSphEdgeCell : ℕ
  pSCVF : ℕ
  pSCVO : ℕ
  pSCEF : ℕ
  pSCEO : ℕ
  pSCFA : ℕ
  pSCCh : ℕ

/-- Input index for `lhRunSphereLevels` (pure lists/maps, independent of `Lemma107Idx`). -/
structure LhRunSphLevelsInput where
  n : ℕ
  g : ℕ
  s : ℕ
  K : ℕ
  r : ℕ
  N : ℕ
  M : ℕ
  cylPs : List (List ℕ)
  sel0 : List ℕ
  sel1 : List ℕ
  b0 : List ℕ
  rails0 : List Path
  rails1 : List Path
  A_sph : NodeMap
  fOpen : Fin A_sph.F
  cells : List Cell
  faceAs : List ℕ
  chordTab : List ℕ
  capRayBuf : ℕ
  capRailBuf : ℕ
  capMid : ℕ
  capD : ℕ
  capCi : ℕ
  pt : LhRunSphLevelsPtrs
  rem : ℕ

/-- The 33-word parameter block stored at `pLvlIn` for `lhRunSphereLevels`. -/
def LhRunSphLevelsInput.words (x : LhRunSphLevelsInput) : List ℕ :=
  [x.n, x.g, x.s, x.K, x.r, x.N, x.M, x.A_sph.F, x.fOpen.1, x.cells.length,
   x.capRayBuf, x.capRailBuf, x.capMid, x.capD, x.capCi,
   x.pt.pCyl, x.pt.pSel0, x.pt.pSel1, x.pt.pB0, x.pt.pRails0, x.pt.pRails1,
   x.pt.pSphT0, x.pt.pSphT1, x.pt.pSphT2, x.pt.pSphLb, x.pt.pSphIsNode, x.pt.pSphEdgeCell,
   x.pt.pSCVF, x.pt.pSCVO, x.pt.pSCEF, x.pt.pSCEO, x.pt.pSCFA, x.pt.pSCCh]

/-- Read-only input heap assertion for `lhRunSphereLevels`. -/
def lhRunSphLevelsInAssn (x : LhRunSphLevelsInput) : Assn :=
  let svs := x.cells.map Cell.verts
  let ses := x.cells.map Cell.edges
  Assn.list x.pt.pCyl (encParts x.cylPs) *
  Assn.list x.pt.pSel0 x.sel0 * Assn.list x.pt.pSel1 x.sel1 * Assn.list x.pt.pB0 x.b0 *
  Assn.list x.pt.pRails0 (Transaction.mk x.rails0).encode *
  Assn.list x.pt.pRails1 (Transaction.mk x.rails1).encode *
  Assn.list x.pt.pSphT0 (mapT0Table x.A_sph.toMap) *
  Assn.list x.pt.pSphT1 (mapT1Table x.A_sph.toMap) *
  Assn.list x.pt.pSphT2 (mapT2Table x.A_sph.toMap) *
  Assn.list x.pt.pSphLb (nodeMapLabEnc x.A_sph) *
  Assn.list x.pt.pSphIsNode (lcNodeMaskDet x.A_sph x.N) *
  Assn.list x.pt.pSphEdgeCell (lcEdgeCellTabDet x.cells x.M) *
  Assn.list x.pt.pSCVF svs.flatten * Assn.list x.pt.pSCVO (csrListOffs svs) *
  Assn.list x.pt.pSCEF ses.flatten * Assn.list x.pt.pSCEO (csrListOffs ses) *
  Assn.list x.pt.pSCFA x.faceAs * Assn.list x.pt.pSCCh x.chordTab

/-- Per-level scratch size consumed by `lhRunSphLevelStep`. -/
def lhRunSphLevelStepScratch (capRayBuf capRailBuf capMid capD capCi N F : ℕ) : ℕ :=
  79 + capRayBuf + 12 + capRailBuf + N + lhRunSphOneCycleScratch capCi capMid + (capD + 3 * F)

/-- Deterministic per-level cycle `D_i` computed by `lhRunSphLevelStep` at level `i`. -/
def lhRunSphLevelsDAt (x : LhRunSphLevelsInput) (i : ℕ) : Cycle :=
  let rIn : LhRunSphPrepRaysInput :=
    ⟨x.cylPs, x.s, x.K, x.r, x.n, x.g, i, x.sel0, x.sel1, x.b0, x.capRayBuf⟩
  let mIn : LhRunSphPrepRailsInput := ⟨x.rails0, x.rails1, x.n, i, x.capRailBuf⟩
  let oIn : LhRunSphOneCycleInput :=
    ⟨lhRunSphPrepRing rIn, x.N, lhRunSphPrepRads rIn, [], [], lhRunSphPrepBVals rIn,
     lhRunSphPrepRailsList mIn, [], [], x.capD, x.capMid⟩
  lhRunSphOneCycleOut oIn

/-- Deterministic trace/mask input at level `i`. -/
def lhRunSphLevelsTrIn (x : LhRunSphLevelsInput) (i : ℕ) : LhRunSphTraceMaskInput where
  M := x.A_sph
  fOpen := x.fOpen
  cells := x.cells
  faceAs := x.faceAs
  isNodeTab := lcNodeMaskDet x.A_sph x.N
  edgeCellTab := lcEdgeCellTabDet x.cells x.M
  chordTab := x.chordTab
  D := lhRunSphLevelsDAt x i
  n := x.N
  m := x.M
  capGam := x.capD

/-- Deterministic `(insideV, insideE, coreV, coreE)` masks for one level `i`. -/
noncomputable def lhRunSphLevelsMasksAt (x : LhRunSphLevelsInput) (i : ℕ) :
    List ℕ × List ℕ × List ℕ × List ℕ :=
  let tr := lhRunSphLevelsTrIn x i
  let gam := lhRunSphTraceRaw tr
  let Γfin := lcFlagsFin tr.M gam
  let side := lcSideMaskDet tr.M.toMap Γfin tr.fOpen
  let onC := lcOnCycleMaskDet tr.M.toMap Γfin
  (bandInsideVertMaskDet tr.n tr.M side tr.cells tr.faceAs tr.D,
   bandInsideEdgeMaskDet tr.m side tr.cells tr.faceAs tr.D,
   bandCoreVertMaskDet tr.n tr.M side onC tr.cells tr.faceAs,
   bandCoreEdgeMaskDet tr.m side tr.cells tr.faceAs)

/-- Deterministic list of all `3n + 2` level cycles `D_i`. -/
def lhRunSphLevelsDs (x : LhRunSphLevelsInput) : List Cycle :=
  (List.range (3 * x.n + 2)).map (lhRunSphLevelsDAt x)

/-- Deterministic list of all `3n + 2` traces `Γ_i`. -/
def lhRunSphLevelsGams (x : LhRunSphLevelsInput) : List (List ℕ) :=
  (List.range (3 * x.n + 2)).map fun i => lhRunSphTraceRaw (lhRunSphLevelsTrIn x i)

/-- Deterministic `insideV` masks across all `3n + 2` levels. -/
noncomputable def lhRunSphLevelsInV (x : LhRunSphLevelsInput) : List (List ℕ) :=
  (List.range (3 * x.n + 2)).map fun i => (lhRunSphLevelsMasksAt x i).1

/-- Deterministic `insideE` masks across all `3n + 2` levels. -/
noncomputable def lhRunSphLevelsInE (x : LhRunSphLevelsInput) : List (List ℕ) :=
  (List.range (3 * x.n + 2)).map fun i => (lhRunSphLevelsMasksAt x i).2.1

/-- Deterministic `coreE` masks across all `3n + 2` levels. -/
noncomputable def lhRunSphLevelsCoreE (x : LhRunSphLevelsInput) : List (List ℕ) :=
  (List.range (3 * x.n + 2)).map fun i => (lhRunSphLevelsMasksAt x i).2.2.2

/-- Deterministic `coreVTop` mask at the top level `3n + 1`. -/
noncomputable def lhRunSphLevelsCoreVTop (x : LhRunSphLevelsInput) : List ℕ :=
  (lhRunSphLevelsMasksAt x (3 * x.n + 1)).2.2.1

/-- Deterministic `coreETop` mask at the top level `3n + 1`. -/
noncomputable def lhRunSphLevelsCoreETop (x : LhRunSphLevelsInput) : List ℕ :=
  (lhRunSphLevelsMasksAt x (3 * x.n + 1)).2.2.2

/-- Total bump space consumed by `lhRunSphereLevels`. -/
def lhRunSphLevelsSpace (x : LhRunSphLevelsInput) : ℕ :=
  let nLv := 3 * x.n + 2
  let capDFlat := nLv * x.capD
  let perScr := lhRunSphLevelStepScratch x.capRayBuf x.capRailBuf x.capMid x.capD x.capCi x.N x.A_sph.F
  3 * capDFlat + 3 * (nLv + 1) + nLv * x.N + 2 * (nLv * x.M) + x.N + x.M + 2 * x.capD +
  16 * x.n + nLv * x.N + 2 + nLv * perScr

/-- Output pointers laid out by `lhRunSphereLevels` starting at `hp`. -/
structure LhRunSphLevelsOutPtrs where
  pDVFlat : ℕ
  pDVOffs : ℕ
  pDEFlat : ℕ
  pDEOffs : ℕ
  pGamFlat : ℕ
  pGamOffs : ℕ
  pInV : ℕ
  pInE : ℕ
  pCoreE : ℕ
  pCoreVTop : ℕ
  pCoreETop : ℕ
  pGamTop : ℕ
  pDTopV : ℕ

/-- Deterministic layout of `LhRunSphLevelsOutPtrs` starting at `hp`. -/
def lhRunSphLevelsOutPtrs (x : LhRunSphLevelsInput) (hp : ℕ) : LhRunSphLevelsOutPtrs :=
  let nLv := 3 * x.n + 2
  let capDFlat := nLv * x.capD
  let pDVFlat := hp
  let pDVOffs := pDVFlat + capDFlat
  let pDEFlat := pDVOffs + (nLv + 1)
  let pDEOffs := pDEFlat + capDFlat
  let pGamFlat := pDEOffs + (nLv + 1)
  let pGamOffs := pGamFlat + capDFlat
  let pInV := pGamOffs + (nLv + 1)
  let pInE := pInV + nLv * x.N
  let pCoreE := pInE + nLv * x.M
  let pCoreVTop := pCoreE + nLv * x.M
  let pCoreETop := pCoreVTop + x.N
  let pGamTop := pCoreETop + x.M
  let pDTopV := pGamTop + x.capD
  ⟨pDVFlat, pDVOffs, pDEFlat, pDEOffs, pGamFlat, pGamOffs,
   pInV, pInE, pCoreE, pCoreVTop, pCoreETop, pGamTop, pDTopV⟩

/-- The 17-word summary written by `lhRunSphereLevels` at `pLvlOut[0..16]`. -/
def lhRunSphLevelsOutWords (x : LhRunSphLevelsInput) (hp : ℕ) : List ℕ :=
  let top := 3 * x.n + 1
  let Ds := lhRunSphLevelsDs x
  let Gams := lhRunSphLevelsGams x
  let pt := lhRunSphLevelsOutPtrs x hp
  [(Gams.getD top []).length, (Ds.getD top ⟨[], []⟩).verts.length,
   (Ds.map Cycle.verts).flatten.length, Gams.flatten.length,
   pt.pDVFlat, pt.pDVOffs, pt.pDEFlat, pt.pDEOffs, pt.pGamFlat, pt.pGamOffs,
   pt.pInV, pt.pInE, pt.pCoreE, pt.pCoreVTop, pt.pCoreETop, pt.pGamTop, pt.pDTopV]

/-- Exact kept output tables of `lhRunSphereLevels` matching `lhRunSphereTabs`. -/
def lhRunSphLevelsKeepAssn (x : LhRunSphLevelsInput) (hp : ℕ) : Assn :=
  let top := 3 * x.n + 1
  let Ds := lhRunSphLevelsDs x
  let Gams := lhRunSphLevelsGams x
  let dvs := Ds.map Cycle.verts
  let des := Ds.map Cycle.edges
  let pt := lhRunSphLevelsOutPtrs x hp
  Assn.list pt.pDVFlat dvs.flatten * Assn.list pt.pDVOffs (csrListOffs dvs) *
  Assn.list pt.pDEFlat des.flatten * Assn.list pt.pDEOffs (csrListOffs des) *
  Assn.list pt.pGamFlat Gams.flatten * Assn.list pt.pGamOffs (csrListOffs Gams) *
  Assn.list pt.pInV (lhRunSphLevelsInV x).flatten *
  Assn.list pt.pInE (lhRunSphLevelsInE x).flatten *
  Assn.list pt.pCoreE (lhRunSphLevelsCoreE x).flatten *
  Assn.list pt.pCoreVTop (lhRunSphLevelsCoreVTop x) *
  Assn.list pt.pCoreETop (lhRunSphLevelsCoreETop x) *
  Assn.list pt.pGamTop (Gams.getD top []) *
  Assn.list pt.pDTopV (Ds.getD top ⟨[], []⟩).verts

/-- Single-level validity predicate for `lhRunSphLevelStep` at level `i`. -/
structure LhRunSphLevelStepValid (w : ℕ) (x : LhRunSphLevelsInput) (i : ℕ)
    (pLvlIn pTxOff0 pTxOff1 pDV pDE pGam pInV pInE pCoreV pCoreE pStepScr pStepOut : ℕ) : Prop where
  hi : i < 3 * x.n + 2
  hRays : LhRunSphPrepRaysValid w
    ⟨x.cylPs, x.s, x.K, x.r, x.n, x.g, i, x.sel0, x.sel1, x.b0, x.capRayBuf⟩
    x.pt.pCyl x.pt.pSel0 x.pt.pSel1 x.pt.pB0 pStepScr (pStepScr + 79)
  hRails : LhRunSphPrepRailsValid w
    ⟨x.rails0, x.rails1, x.n, i, x.capRailBuf⟩
    x.pt.pRails0 x.pt.pRails1 pTxOff0 pTxOff1
    (pStepScr + 79 + x.capRayBuf) (pStepScr + 79 + x.capRayBuf + 12)
  hCiLenLe : (lhRunSphPrepRing
    ⟨x.cylPs, x.s, x.K, x.r, x.n, x.g, i, x.sel0, x.sel1, x.b0, x.capRayBuf⟩).verts.length ≤ x.capCi
  hOne :
    let rIn : LhRunSphPrepRaysInput :=
      ⟨x.cylPs, x.s, x.K, x.r, x.n, x.g, i, x.sel0, x.sel1, x.b0, x.capRayBuf⟩
    let mIn : LhRunSphPrepRailsInput := ⟨x.rails0, x.rails1, x.n, i, x.capRailBuf⟩
    let pRayMeta := pStepScr
    let pRayBuf := pRayMeta + 79
    let pRailOut := pRayBuf + x.capRayBuf
    let pRailBuf := pRailOut + 12
    let pMask := pRailBuf + x.capRailBuf
    let pOneScr := pMask + x.N
    let Ci := lhRunSphPrepRing rIn
    let rads := lhRunSphPrepRads rIn
    let rails := lhRunSphPrepRailsList mIn
    LhRunSphOneCycleValid w
      ⟨Ci, x.N, rads, lhRunSphPrepRadVPtrs rIn pRayBuf, lhRunSphPrepRadEPtrs rIn pRayBuf,
       lhRunSphPrepBVals rIn, rails, lhRunSphPrepRailVPtrs rails pRailBuf,
       lhRunSphPrepRailEPtrs rails pRailBuf, x.capD, x.capMid⟩
      pRayBuf (pRayBuf + Ci.verts.length) pMask (pRayMeta + 3) (pRayMeta + 11) (pRayMeta + 19)
      (pRayMeta + 27) pRailOut (pRailOut + 4) (pRailOut + 8) pDV pDE pOneScr
  hTr :
    let pTrScr := pStepScr + 79 + x.capRayBuf + 12 + x.capRailBuf + x.N +
      lhRunSphOneCycleScratch x.capCi x.capMid
    LhRunSphTraceMaskValid w (lhRunSphLevelsTrIn x i)
      x.pt.pSphT0 x.pt.pSphT1 x.pt.pSphT2 x.pt.pSphLb
      x.pt.pSCVF x.pt.pSCVO x.pt.pSCEF x.pt.pSCEO x.pt.pSCFA
      x.pt.pSphIsNode x.pt.pSphEdgeCell x.pt.pSCCh pDV pDE pGam pInV pInE pCoreV pCoreE pTrScr
  hpLvlIn : pLvlIn + 33 < 2 ^ w
  hpStepScr : pStepScr + lhRunSphLevelStepScratch x.capRayBuf x.capRailBuf x.capMid
    x.capD x.capCi x.N x.A_sph.F < 2 ^ w
  hpStepOut : pStepOut + 2 < 2 ^ w

/-- Linear cost bound for one level `i` in `lhRunSphLevelStep`. -/
def lhRunSphLevelStepCost (x : LhRunSphLevelsInput) (i : ℕ) : ℕ :=
  let rIn : LhRunSphPrepRaysInput :=
    ⟨x.cylPs, x.s, x.K, x.r, x.n, x.g, i, x.sel0, x.sel1, x.b0, x.capRayBuf⟩
  let mIn : LhRunSphPrepRailsInput := ⟨x.rails0, x.rails1, x.n, i, x.capRailBuf⟩
  let oIn : LhRunSphOneCycleInput :=
    ⟨lhRunSphPrepRing rIn, x.N, lhRunSphPrepRads rIn, [], [], lhRunSphPrepBVals rIn,
     lhRunSphPrepRailsList mIn, [], [], x.capD, x.capMid⟩
  lhRunSphPrepRaysCost rIn + lhRunSphPrepRailsCost mIn +
  lhRunSphOneCycleCost oIn + lhRunSphTraceMaskCost (lhRunSphLevelsTrIn x i) + 400

/-- Execute one level `i`: extract cycle `Ci`, 8 radial paths, 4 paths, build cycle `D_i`, trace
`Γ_i` and compute the 4 masks, writing `[D_i.verts.length, Γ_i.length]` at `pStepOut[0..1]`. -/
wram_def lhRunSphLevelStep (prepRaysP prepRailsP oneCycleP traceMaskP : ℕ)
    (pLvlIn, pTxOff0, pTxOff1, i, pDV, pDE, pGam, pInV, pInE, pCoreV, pCoreE, pStepScr, pStepOut) {
  n := mem[pLvlIn + 0]; g := mem[pLvlIn + 1]; s := mem[pLvlIn + 2]
  K := mem[pLvlIn + 3]; r := mem[pLvlIn + 4]; N := mem[pLvlIn + 5]; M := mem[pLvlIn + 6]
  F := mem[pLvlIn + 7]; fOpen := mem[pLvlIn + 8]; nCells := mem[pLvlIn + 9]
  capRayBuf := mem[pLvlIn + 10]; capRailBuf := mem[pLvlIn + 11]
  capMid := mem[pLvlIn + 12]; capCi := mem[pLvlIn + 14]
  pCyl := mem[pLvlIn + 15]; pSel0 := mem[pLvlIn + 16]; pSel1 := mem[pLvlIn + 17]
  pB0 := mem[pLvlIn + 18]; pRails0 := mem[pLvlIn + 19]; pRails1 := mem[pLvlIn + 20]
  pSphT0 := mem[pLvlIn + 21]; pSphT1 := mem[pLvlIn + 22]; pSphT2 := mem[pLvlIn + 23]
  pSphLb := mem[pLvlIn + 24]; pSphIsNode := mem[pLvlIn + 25]; pSphEdgeCell := mem[pLvlIn + 26]
  pSCVF := mem[pLvlIn + 27]; pSCVO := mem[pLvlIn + 28]
  pSCEF := mem[pLvlIn + 29]; pSCEO := mem[pLvlIn + 30]
  pSCFA := mem[pLvlIn + 31]; pSCCh := mem[pLvlIn + 32]
  pRayMeta := pStepScr
  pRayBuf := pRayMeta + 79
  pRailOut := pRayBuf + capRayBuf
  pRailBuf := pRailOut + 12
  pMask := pRailBuf + capRailBuf
  pOneScr := pMask + N
  pTrScr := pOneScr + 70 + 4 * (2 * capCi + 1) + capMid
  d0 := prepRaysP(pCyl, s, K, r, n, g, i, pSel0, pSel1, pB0, pRayMeta, pRayBuf)
  d1 := prepRailsP(pRails0, pRails1, pTxOff0, pTxOff1, n, i, pRailOut, pRailBuf)
  pCV := mem[pRayMeta + 0]; pCE := mem[pRayMeta + 1]; lenC := mem[pRayMeta + 2]
  lenD := oneCycleP(pCV, pCE, lenC, pMask, N,
    pRayMeta + 3, pRayMeta + 11, pRayMeta + 19, pRayMeta + 27,
    pRailOut, pRailOut + 4, pRailOut + 8, pDV, pDE, pOneScr)
  lenG := traceMaskP(pSphT0, pSphT1, pSphT2, pSphLb, F, fOpen,
    pSCVF, pSCVO, pSCEF, pSCEO, pSCFA, nCells,
    pSphIsNode, pSphEdgeCell, pSCCh,
    pDV, pDE, lenD, N, M, pGam, pInV, pInE, pCoreV, pCoreE, pTrScr)
  mem[pStepOut + 0] := lenD
  mem[pStepOut + 1] := lenG
  return 0
}

/-- Specification of `lhRunSphLevelStep`. The two words at `pStepOut` may hold anything at the
start: `lhRunSphereLevels` reuses them at every level. -/
def lhRunSphLevelStepSpec (w : ℕ) : Spec (LhRunSphLevelsInput × ℕ) where
  pre := fun (x, i) args =>
    ⨆ (pLvlIn : ℕ) (pTxOff0 : ℕ) (pTxOff1 : ℕ) (pDV : ℕ) (pDE : ℕ) (pGam : ℕ)
      (pInV : ℕ) (pInE : ℕ) (pCoreV : ℕ) (pCoreE : ℕ) (pStepScr : ℕ) (pStepOut : ℕ),
      ⌜args = [pLvlIn, pTxOff0, pTxOff1, i, pDV, pDE, pGam, pInV, pInE, pCoreV, pCoreE,
          pStepScr, pStepOut] ∧
        LhRunSphLevelStepValid w x i pLvlIn pTxOff0 pTxOff1 pDV pDE pGam pInV pInE
          pCoreV pCoreE pStepScr pStepOut⌝ *
      Assn.list pLvlIn x.words * lhRunSphLevelsInAssn x *
      Assn.list pTxOff0 (lhRunTxOffsList x.rails0) *
      Assn.list pTxOff1 (lhRunTxOffsList x.rails1) *
      Assn.free pDV x.capD * Assn.free pDE x.capD * Assn.free pGam x.capD *
      Assn.free pInV x.N * Assn.free pInE x.M * Assn.free pCoreV x.N * Assn.free pCoreE x.M *
      Assn.free pStepScr (lhRunSphLevelStepScratch x.capRayBuf x.capRailBuf x.capMid
        x.capD x.capCi x.N x.A_sph.F) *
      Assn.block pStepOut 2
  post := fun (x, i) args ret =>
    ⨆ (pLvlIn : ℕ) (pTxOff0 : ℕ) (pTxOff1 : ℕ) (pDV : ℕ) (pDE : ℕ) (pGam : ℕ)
      (pInV : ℕ) (pInE : ℕ) (pCoreV : ℕ) (pCoreE : ℕ) (pStepScr : ℕ) (pStepOut : ℕ),
      let D := lhRunSphLevelsDAt x i
      let Γ := lhRunSphTraceRaw (lhRunSphLevelsTrIn x i)
      let ms := lhRunSphLevelsMasksAt x i
      ⌜args = [pLvlIn, pTxOff0, pTxOff1, i, pDV, pDE, pGam, pInV, pInE, pCoreV, pCoreE,
          pStepScr, pStepOut] ∧ ret = 0 ∧
        D.verts.length = D.edges.length ∧ D.verts.length ≤ x.capD ∧ Γ.length ≤ x.capD⌝ *
      Assn.list pLvlIn x.words * lhRunSphLevelsInAssn x *
      Assn.list pTxOff0 (lhRunTxOffsList x.rails0) *
      Assn.list pTxOff1 (lhRunTxOffsList x.rails1) *
      Assn.list pDV D.verts * Assn.free (pDV + D.verts.length) (x.capD - D.verts.length) *
      Assn.list pDE D.edges * Assn.free (pDE + D.edges.length) (x.capD - D.edges.length) *
      Assn.list pGam Γ * Assn.free (pGam + Γ.length) (x.capD - Γ.length) *
      Assn.list pInV ms.1 * Assn.list pInE ms.2.1 *
      Assn.list pCoreV ms.2.2.1 * Assn.list pCoreE ms.2.2.2 *
      Assn.block pStepScr (lhRunSphLevelStepScratch x.capRayBuf x.capRailBuf x.capMid
        x.capD x.capCi x.N x.A_sph.F) *
      Assn.list pStepOut [D.verts.length, Γ.length]

/-- Precondition bundle for `lhRunSphereLevels`. -/
structure LhRunSphLevelsValid (w : ℕ) (x : LhRunSphLevelsInput) (pLvlIn hp pLvlOut : ℕ) : Prop where
  hR0Len : x.rails0.length = 8 * x.n
  hR1Len : x.rails1.length = 8 * x.n
  hStep : ∀ i < 3 * x.n + 2,
    let nLv := 3 * x.n + 2
    let pt := lhRunSphLevelsOutPtrs x hp
    let pTxOff0 := pt.pDTopV + x.capD
    let pTxOff1 := pTxOff0 + 8 * x.n
    let pCoreVScr := pTxOff1 + 8 * x.n
    let pStepOut := pCoreVScr + nLv * x.N
    let pAllScr := pStepOut + 2
    let perScr := lhRunSphLevelStepScratch x.capRayBuf x.capRailBuf x.capMid
      x.capD x.capCi x.N x.A_sph.F
    let offD := (((lhRunSphLevelsDs x).take i).map fun D => D.verts.length).sum
    let offG := (((lhRunSphLevelsGams x).take i).map List.length).sum
    let pCVSlot := if i = 3 * x.n + 1 then pt.pCoreVTop else pCoreVScr + i * x.N
    LhRunSphLevelStepValid w x i pLvlIn pTxOff0 pTxOff1
      (pt.pDVFlat + offD) (pt.pDEFlat + offD) (pt.pGamFlat + offG)
      (pt.pInV + i * x.N) (pt.pInE + i * x.M) pCVSlot (pt.pCoreE + i * x.M)
      (pAllScr + i * perScr) pStepOut
  hpLvlIn : pLvlIn + 33 < 2 ^ w
  hhpFit : hp + lhRunSphLevelsSpace x + x.rem < 2 ^ w
  hpLvlOut : pLvlOut + 17 < 2 ^ w
  hw8n : 8 * x.n < 2 ^ w

/-- Linear cost bound for `lhRunSphereLevels`. -/
def lhRunSphLevelsCost (x : LhRunSphLevelsInput) : ℕ :=
  2 * lhRunTxOffsCost (8 * x.n) +
  ((List.range (3 * x.n + 2)).map (lhRunSphLevelStepCost x)).sum +
  2 * lcCopyRevSliceCost x.capD + lcCopyRevSliceCost x.M +
  400 * (3 * x.n + 2) + 1200

/-- Build all `3n + 2` level cycles `D_i`, traces `Γ_i`, and masks on the bump heap starting at
`hp`, writing the 17-word summary at `pLvlOut[0..16]` and returning `hp + space`. -/
wram_def lhRunSphereLevels (txOffsP levelStepP copySliceP : ℕ) (pLvlIn, hp, pLvlOut) {
  n := mem[pLvlIn + 0]; N := mem[pLvlIn + 5]; M := mem[pLvlIn + 6]; F := mem[pLvlIn + 7]
  capRayBuf := mem[pLvlIn + 10]; capRailBuf := mem[pLvlIn + 11]
  capMid := mem[pLvlIn + 12]; capD := mem[pLvlIn + 13]; capCi := mem[pLvlIn + 14]
  pRails0 := mem[pLvlIn + 19]; pRails1 := mem[pLvlIn + 20]
  nLv := 3 * n + 2
  capDFlat := nLv * capD
  perScr := 79 + capRayBuf + 12 + capRailBuf + N + (70 + 4 * (2 * capCi + 1) + capMid) + (capD + 3 * F)
  pDVFlat := hp
  pDVOffs := pDVFlat + capDFlat
  pDEFlat := pDVOffs + (nLv + 1)
  pDEOffs := pDEFlat + capDFlat
  pGamFlat := pDEOffs + (nLv + 1)
  pGamOffs := pGamFlat + capDFlat
  pInV := pGamOffs + (nLv + 1)
  pInE := pInV + nLv * N
  pCoreE := pInE + nLv * M
  pCoreVTop := pCoreE + nLv * M
  pCoreETop := pCoreVTop + N
  pGamTop := pCoreETop + M
  pDTopV := pGamTop + capD
  pTxOff0 := pDTopV + capD
  pTxOff1 := pTxOff0 + 8 * n
  pCoreVScr := pTxOff1 + 8 * n
  pStepOut := pCoreVScr + nLv * N
  pAllScr := pStepOut + 2
  hpEnd := pAllScr + nLv * perScr
  u0 := txOffsP(pRails0, 8 * n, pTxOff0)
  u1 := txOffsP(pRails1, 8 * n, pTxOff1)
  offD := 0; offG := 0; offDTop := 0; offGTop := 0; lenDTop := 0; lenGTop := 0
  for i in 0 .. nLv {
    mem[pDVOffs + i] := offD
    mem[pDEOffs + i] := offD
    mem[pGamOffs + i] := offG
    pCVSlot := pCoreVScr + i * N
    if i == nLv - 1 {
      pCVSlot := pCoreVTop
      offDTop := offD
      offGTop := offG
    }
    u2 := levelStepP(pLvlIn, pTxOff0, pTxOff1, i,
      pDVFlat + offD, pDEFlat + offD, pGamFlat + offG,
      pInV + i * N, pInE + i * M, pCVSlot, pCoreE + i * M,
      pAllScr + i * perScr, pStepOut)
    lenD := mem[pStepOut + 0]
    lenG := mem[pStepOut + 1]
    if i == nLv - 1 {
      lenDTop := lenD
      lenGTop := lenG
    }
    offD := offD + lenD
    offG := offG + lenG
  }
  mem[pDVOffs + nLv] := offD
  mem[pDEOffs + nLv] := offD
  mem[pGamOffs + nLv] := offG
  u3 := copySliceP(pGamFlat, offGTop, lenGTop, pGamTop, 0, 0)
  u4 := copySliceP(pDVFlat, offDTop, lenDTop, pDTopV, 0, 0)
  u5 := copySliceP(pCoreE, (nLv - 1) * M, M, pCoreETop, 0, 0)
  mem[pLvlOut + 0] := lenGTop; mem[pLvlOut + 1] := lenDTop
  mem[pLvlOut + 2] := offD; mem[pLvlOut + 3] := offG
  mem[pLvlOut + 4] := pDVFlat; mem[pLvlOut + 5] := pDVOffs
  mem[pLvlOut + 6] := pDEFlat; mem[pLvlOut + 7] := pDEOffs
  mem[pLvlOut + 8] := pGamFlat; mem[pLvlOut + 9] := pGamOffs
  mem[pLvlOut + 10] := pInV; mem[pLvlOut + 11] := pInE; mem[pLvlOut + 12] := pCoreE
  mem[pLvlOut + 13] := pCoreVTop; mem[pLvlOut + 14] := pCoreETop
  mem[pLvlOut + 15] := pGamTop; mem[pLvlOut + 16] := pDTopV
  return hpEnd
}

/-- Specification of `lhRunSphereLevels`. -/
def lhRunSphereLevelsSpec (w : ℕ) : Spec LhRunSphLevelsInput where
  pre := fun x args =>
    ⨆ (pLvlIn : ℕ) (hp : ℕ) (pLvlOut : ℕ),
      let space := lhRunSphLevelsSpace x
      ⌜args = [pLvlIn, hp, pLvlOut] ∧ LhRunSphLevelsValid w x pLvlIn hp pLvlOut⌝ *
      Assn.list pLvlIn x.words * lhRunSphLevelsInAssn x *
      Assn.free hp (space + x.rem) * Assn.free pLvlOut 17
  post := fun x args ret =>
    ⨆ (pLvlIn : ℕ) (hp : ℕ) (pLvlOut : ℕ) (pad : Assn),
      let space := lhRunSphLevelsSpace x
      ⌜args = [pLvlIn, hp, pLvlOut] ∧ ret = hp + space ∧
        lhRunSphLevelsKeepAssn x hp * pad ≤ Assn.block hp (ret - hp) ∧
        Assn.NoDebt pad⌝ *
      Assn.list pLvlIn x.words * lhRunSphLevelsInAssn x *
      lhRunSphLevelsKeepAssn x hp * pad *
      Assn.free ret x.rem *
      Assn.list pLvlOut (lhRunSphLevelsOutWords x hp)

end

end MinorDecomp
