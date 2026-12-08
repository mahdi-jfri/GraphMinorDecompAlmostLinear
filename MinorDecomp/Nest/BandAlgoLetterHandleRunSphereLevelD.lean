/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereArcs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Part 4d: Four Level Mid-Paths (`lhRunSphOneMid` & `lhRunSphFourMids`)

Given the 8 radial paths `[radX 0 a, radX 0 b, radX 1 a, radX 1 b, radY 0 a, radY 0 b, radY 1 a,
radY 1 b]`, their 8 contact indices `idxs`, their 8 crop indices `bVals`, and the 4 paths
`[rail 0 a, rail 0 b, rail 1 a, rail 1 b]`, builds the 4 level mid-paths
`[mid 0 a, mid 0 b, mid 1 a, mid 1 b]` tightly into `pBuf` via `lhRunSphOneMid` (4 calls, no loop),
recording their vertex pointers, edge pointers, and edge lengths in `(pMidVP, pMidEP, pMidLen)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunSphOneMid`: Build One Mid-Path `j ∈ {0, 1, 2, 3}` -/

/-- Input index for `lhRunSphOneMid`. -/
structure LhRunSphOneMidInput where
  radVPtrs : List ℕ
  radEPtrs : List ℕ
  idxs : List ℕ
  bVals : List ℕ
  railVPtrs : List ℕ
  railEPtrs : List ℕ
  railLens : List ℕ
  radX : Path
  radY : Path
  rail : Path
  j : ℕ

/-- Edge length of one mid-path directly from `idxs`, `bVals`, and `rail`. -/
def lhRunSphOneMidLen (x : LhRunSphOneMidInput) : ℕ :=
  (x.bVals.getD x.j 0 - x.idxs.getD x.j 0) + x.rail.edges.length +
  (x.bVals.getD (x.j + 4) 0 - x.idxs.getD (x.j + 4) 0)

/-- Linear cost bound for `lhRunSphOneMid`. -/
def lhRunSphOneMidCost (lenE : ℕ) : ℕ :=
  140 * lenE + 520

/-- Precondition bundle for `lhRunSphOneMid`. -/
structure LhRunSphOneMidValid (w : ℕ) (x : LhRunSphOneMidInput)
    (pRadVP pRadEP pIdx pBVals pRailVP pRailEP pRailLen pos pMidVP pMidEP pMidLen : ℕ) : Prop where
  hj : x.j < 4
  hRVP8 : x.radVPtrs.length = 8
  hREP8 : x.radEPtrs.length = 8
  hI8 : x.idxs.length = 8
  hB8 : x.bVals.length = 8
  hMVP4 : x.railVPtrs.length = 4
  hMEP4 : x.railEPtrs.length = 4
  hML4 : x.railLens.length = 4
  hRLj : x.railLens.getD x.j 0 = x.rail.edges.length
  hABx : x.idxs.getD x.j 0 ≤ x.bVals.getD x.j 0 ∧
    x.bVals.getD x.j 0 < x.radX.verts.length ∧ x.bVals.getD x.j 0 ≤ x.radX.edges.length
  hABy : x.idxs.getD (x.j + 4) 0 ≤ x.bVals.getD (x.j + 4) 0 ∧
    x.bVals.getD (x.j + 4) 0 < x.radY.verts.length ∧ x.bVals.getD (x.j + 4) 0 ≤ x.radY.edges.length
  hRailEL : x.rail.edges.length + 1 = x.rail.verts.length
  hpRadVP : pRadVP + 8 < 2 ^ w
  hpRadEP : pRadEP + 8 < 2 ^ w
  hpIdx : pIdx + 8 < 2 ^ w
  hpBVals : pBVals + 8 < 2 ^ w
  hpRailVP : pRailVP + 4 < 2 ^ w
  hpRailEP : pRailEP + 4 < 2 ^ w
  hpRailLen : pRailLen + 4 < 2 ^ w
  hRadXVF : x.radVPtrs.getD x.j 0 + x.radX.verts.length < 2 ^ w
  hRadXEF : x.radEPtrs.getD x.j 0 + x.radX.edges.length < 2 ^ w
  hRadYVF : x.radVPtrs.getD (x.j + 4) 0 + x.radY.verts.length < 2 ^ w
  hRadYEF : x.radEPtrs.getD (x.j + 4) 0 + x.radY.edges.length < 2 ^ w
  hRailVF : x.railVPtrs.getD x.j 0 + x.rail.verts.length < 2 ^ w
  hRailEF : x.railEPtrs.getD x.j 0 + x.rail.edges.length < 2 ^ w
  hPosFit : pos + (2 * lhRunSphOneMidLen x + 1) < 2 ^ w
  hpMidVP : pMidVP + 4 < 2 ^ w
  hpMidEP : pMidEP + 4 < 2 ^ w
  hpMidLen : pMidLen + 4 < 2 ^ w
  hw1 : 1 < 2 ^ w

/-- Build one mid-path `j` at `pos`, storing `(pos, pos + lenE + 1, lenE)` at slot `j` of
`(pMidVP, pMidEP, pMidLen)`, and returning `pos + 2 * lenE + 1`. -/
wram_def lhRunSphOneMid (midPathP : ℕ)
    (pRadVP, pRadEP, pIdx, pBVals, pRailVP, pRailEP, pRailLen, j, pos, pMidVP, pMidEP, pMidLen) {
  pRXV := mem[pRadVP + j]
  pRXE := mem[pRadEP + j]
  ax := mem[pIdx + j]
  bx := mem[pBVals + j]
  pMV := mem[pRailVP + j]
  pME := mem[pRailEP + j]
  lm := mem[pRailLen + j]
  pRYV := mem[pRadVP + j + 4]
  pRYE := mem[pRadEP + j + 4]
  ay := mem[pIdx + j + 4]
  by_ := mem[pBVals + j + 4]
  lenE := (bx - ax) + lm + (by_ - ay)
  pOutV := pos
  pOutE := pos + lenE + 1
  d := midPathP(pRXV, pRXE, ax, bx, pMV, pME, lm, pRYV, pRYE, ay, by_, pOutV, pOutE)
  mem[pMidVP + j] := pOutV
  mem[pMidEP + j] := pOutE
  mem[pMidLen + j] := lenE
  return pOutE + lenE
}

/-- Specification of `lhRunSphOneMid`. -/
def lhRunSphOneMidSpec (w : ℕ) : Spec LhRunSphOneMidInput where
  pre := fun x args =>
    ⨆ (pRadVP : ℕ) (pRadEP : ℕ) (pIdx : ℕ) (pBVals : ℕ)
      (pRailVP : ℕ) (pRailEP : ℕ) (pRailLen : ℕ)
      (pos : ℕ) (pMidVP : ℕ) (pMidEP : ℕ) (pMidLen : ℕ),
      let lenE := lhRunSphOneMidLen x
      ⌜args = [pRadVP, pRadEP, pIdx, pBVals, pRailVP, pRailEP, pRailLen,
          x.j, pos, pMidVP, pMidEP, pMidLen] ∧
        LhRunSphOneMidValid w x pRadVP pRadEP pIdx pBVals pRailVP pRailEP pRailLen
          pos pMidVP pMidEP pMidLen⌝ *
      Assn.list pRadVP x.radVPtrs * Assn.list pRadEP x.radEPtrs *
      Assn.list pIdx x.idxs * Assn.list pBVals x.bVals *
      Assn.list pRailVP x.railVPtrs * Assn.list pRailEP x.railEPtrs *
      Assn.list pRailLen x.railLens *
      Assn.list (x.radVPtrs.getD x.j 0) x.radX.verts *
      Assn.list (x.radEPtrs.getD x.j 0) x.radX.edges *
      Assn.list (x.radVPtrs.getD (x.j + 4) 0) x.radY.verts *
      Assn.list (x.radEPtrs.getD (x.j + 4) 0) x.radY.edges *
      Assn.list (x.railVPtrs.getD x.j 0) x.rail.verts *
      Assn.list (x.railEPtrs.getD x.j 0) x.rail.edges *
      Assn.free pos (2 * lenE + 1) *
      Assn.free (pMidVP + x.j) 1 * Assn.free (pMidEP + x.j) 1 * Assn.free (pMidLen + x.j) 1
  post := fun x args ret =>
    ⨆ (pRadVP : ℕ) (pRadEP : ℕ) (pIdx : ℕ) (pBVals : ℕ)
      (pRailVP : ℕ) (pRailEP : ℕ) (pRailLen : ℕ)
      (pos : ℕ) (pMidVP : ℕ) (pMidEP : ℕ) (pMidLen : ℕ),
      let lenE := lhRunSphOneMidLen x
      let P := lcMidPath x.radX (x.idxs.getD x.j 0) (x.bVals.getD x.j 0) x.rail
        x.radY (x.idxs.getD (x.j + 4) 0) (x.bVals.getD (x.j + 4) 0)
      ⌜args = [pRadVP, pRadEP, pIdx, pBVals, pRailVP, pRailEP, pRailLen,
          x.j, pos, pMidVP, pMidEP, pMidLen] ∧
        ret = pos + (2 * lenE + 1) ∧ P.edges.length = lenE ∧ P.verts.length = lenE + 1⌝ *
      Assn.list pRadVP x.radVPtrs * Assn.list pRadEP x.radEPtrs *
      Assn.list pIdx x.idxs * Assn.list pBVals x.bVals *
      Assn.list pRailVP x.railVPtrs * Assn.list pRailEP x.railEPtrs *
      Assn.list pRailLen x.railLens *
      Assn.list (x.radVPtrs.getD x.j 0) x.radX.verts *
      Assn.list (x.radEPtrs.getD x.j 0) x.radX.edges *
      Assn.list (x.radVPtrs.getD (x.j + 4) 0) x.radY.verts *
      Assn.list (x.radEPtrs.getD (x.j + 4) 0) x.radY.edges *
      Assn.list (x.railVPtrs.getD x.j 0) x.rail.verts *
      Assn.list (x.railEPtrs.getD x.j 0) x.rail.edges *
      Assn.list pos P.verts * Assn.list (pos + lenE + 1) P.edges *
      Assn.list (pMidVP + x.j) [pos] * Assn.list (pMidEP + x.j) [pos + lenE + 1] *
      Assn.list (pMidLen + x.j) [lenE]

/-! ## 2. `lhRunSphFourMids`: Build All Four Mid-Paths -/

/-- Input index for `lhRunSphFourMids`. -/
structure LhRunSphFourMidsInput where
  rads : List Path
  radVPtrs : List ℕ
  radEPtrs : List ℕ
  idxs : List ℕ
  bVals : List ℕ
  rails : List Path
  railVPtrs : List ℕ
  railEPtrs : List ℕ
  cap : ℕ

/-- The `j`-th mid-path (`j < 4`), pairing `rads[j]` (X radial path), `rails[j]` (path), and
`rads[4 + j]` (Y radial path). -/
def lhRunSphMidAt (x : LhRunSphFourMidsInput) (j : ℕ) : Path :=
  lcMidPath (x.rads.getD j ⟨[], []⟩) (x.idxs.getD j 0) (x.bVals.getD j 0)
    (x.rails.getD j ⟨[], []⟩)
    (x.rads.getD (4 + j) ⟨[], []⟩) (x.idxs.getD (4 + j) 0) (x.bVals.getD (4 + j) 0)

/-- All 4 mid-paths `[mid 0 a, mid 0 b, mid 1 a, mid 1 b]`. -/
def lhRunSphFourMidsOut (x : LhRunSphFourMidsInput) : List Path :=
  (List.range 4).map (lhRunSphMidAt x)

/-- Edge length of the `j`-th mid-path directly from input indices. -/
def lhRunSphMidEdgeLen (x : LhRunSphFourMidsInput) (j : ℕ) : ℕ :=
  (x.bVals.getD j 0 - x.idxs.getD j 0) + (x.rails.getD j ⟨[], []⟩).edges.length +
  (x.bVals.getD (4 + j) 0 - x.idxs.getD (4 + j) 0)

/-- Offset inside `pBuf` where the `j`-th mid-path begins. -/
def lhRunSphMidOff (x : LhRunSphFourMidsInput) (j : ℕ) : ℕ :=
  ((List.range j).map fun k => 2 * lhRunSphMidEdgeLen x k + 1).sum

/-- Deterministic vertex-array pointers for the 4 mid-paths inside `pBuf`. -/
def lhRunSphMidVPtrs (x : LhRunSphFourMidsInput) (pBuf : ℕ) : List ℕ :=
  (List.range 4).map fun j => pBuf + lhRunSphMidOff x j

/-- Deterministic edge-array pointers for the 4 mid-paths inside `pBuf`. -/
def lhRunSphMidEPtrs (x : LhRunSphFourMidsInput) (pBuf : ℕ) : List ℕ :=
  (List.range 4).map fun j => pBuf + lhRunSphMidOff x j + lhRunSphMidEdgeLen x j + 1

/-- Linear cost bound for `lhRunSphFourMids`. -/
def lhRunSphFourMidsCost (x : LhRunSphFourMidsInput) : ℕ :=
  140 * ((List.range 4).map (lhRunSphMidEdgeLen x)).sum + 2600

/-- Precondition bundle for `lhRunSphFourMids`. -/
structure LhRunSphFourMidsValid (w : ℕ) (x : LhRunSphFourMidsInput)
    (pRadVP pRadEP pIdx pBVals pRailVP pRailEP pRailLen pBuf pMidVP pMidEP pMidLen : ℕ) : Prop where
  hR8 : x.rads.length = 8
  hRVP8 : x.radVPtrs.length = 8
  hREP8 : x.radEPtrs.length = 8
  hI8 : x.idxs.length = 8
  hB8 : x.bVals.length = 8
  hM4 : x.rails.length = 4
  hMVP4 : x.railVPtrs.length = 4
  hMEP4 : x.railEPtrs.length = 4
  hAB : ∀ j < 8, x.idxs.getD j 0 ≤ x.bVals.getD j 0 ∧
    x.bVals.getD j 0 < (x.rads.getD j ⟨[], []⟩).verts.length ∧
    x.bVals.getD j 0 ≤ (x.rads.getD j ⟨[], []⟩).edges.length
  hRailEL : ∀ j < 4, (x.rails.getD j ⟨[], []⟩).edges.length + 1 =
    (x.rails.getD j ⟨[], []⟩).verts.length
  hCap : lhRunSphMidOff x 4 ≤ x.cap
  hpRadVP : pRadVP + 8 < 2 ^ w
  hpRadEP : pRadEP + 8 < 2 ^ w
  hpIdx : pIdx + 8 < 2 ^ w
  hpBVals : pBVals + 8 < 2 ^ w
  hpRailVP : pRailVP + 4 < 2 ^ w
  hpRailEP : pRailEP + 4 < 2 ^ w
  hpRailLen : pRailLen + 4 < 2 ^ w
  hRadVFit : ∀ j < 8, x.radVPtrs.getD j 0 + (x.rads.getD j ⟨[], []⟩).verts.length < 2 ^ w
  hRadEFit : ∀ j < 8, x.radEPtrs.getD j 0 + (x.rads.getD j ⟨[], []⟩).edges.length < 2 ^ w
  hRailVFit : ∀ j < 4, x.railVPtrs.getD j 0 + (x.rails.getD j ⟨[], []⟩).verts.length < 2 ^ w
  hRailEFit : ∀ j < 4, x.railEPtrs.getD j 0 + (x.rails.getD j ⟨[], []⟩).edges.length < 2 ^ w
  hpBuf : pBuf + x.cap < 2 ^ w
  hpMidVP : pMidVP + 4 < 2 ^ w
  hpMidEP : pMidEP + 4 < 2 ^ w
  hpMidLen : pMidLen + 4 < 2 ^ w
  hw1 : 1 < 2 ^ w

/-- Build all 4 level mid-paths into `pBuf` via 4 calls to `oneMidP`, returning `pBuf + used`. -/
wram_def lhRunSphFourMids (oneMidP : ℕ)
    (pRadVP, pRadEP, pIdx, pBVals, pRailVP, pRailEP, pRailLen, pBuf, pMidVP, pMidEP, pMidLen) {
  pos := oneMidP(pRadVP, pRadEP, pIdx, pBVals, pRailVP, pRailEP, pRailLen, 0, pBuf, pMidVP, pMidEP, pMidLen)
  pos := oneMidP(pRadVP, pRadEP, pIdx, pBVals, pRailVP, pRailEP, pRailLen, 1, pos, pMidVP, pMidEP, pMidLen)
  pos := oneMidP(pRadVP, pRadEP, pIdx, pBVals, pRailVP, pRailEP, pRailLen, 2, pos, pMidVP, pMidEP, pMidLen)
  pos := oneMidP(pRadVP, pRadEP, pIdx, pBVals, pRailVP, pRailEP, pRailLen, 3, pos, pMidVP, pMidEP, pMidLen)
  return pos
}

/-- Specification of `lhRunSphFourMids`. -/
def lhRunSphFourMidsSpec (w : ℕ) : Spec LhRunSphFourMidsInput where
  pre := fun x args =>
    ⨆ (pRadVP : ℕ) (pRadEP : ℕ) (pIdx : ℕ) (pBVals : ℕ)
      (pRailVP : ℕ) (pRailEP : ℕ) (pRailLen : ℕ)
      (pBuf : ℕ) (pMidVP : ℕ) (pMidEP : ℕ) (pMidLen : ℕ),
      ⌜args = [pRadVP, pRadEP, pIdx, pBVals, pRailVP, pRailEP, pRailLen,
          pBuf, pMidVP, pMidEP, pMidLen] ∧
        LhRunSphFourMidsValid w x pRadVP pRadEP pIdx pBVals pRailVP pRailEP pRailLen
          pBuf pMidVP pMidEP pMidLen⌝ *
      Assn.list pRadVP x.radVPtrs * Assn.list pRadEP x.radEPtrs *
      Assn.list pIdx x.idxs * Assn.list pBVals x.bVals *
      lhRunListArrAssn x.radVPtrs (x.rads.map Path.verts) *
      lhRunListArrAssn x.radEPtrs (x.rads.map Path.edges) *
      Assn.list pRailVP x.railVPtrs * Assn.list pRailEP x.railEPtrs *
      Assn.list pRailLen (x.rails.map fun P => P.edges.length) *
      lhRunListArrAssn x.railVPtrs (x.rails.map Path.verts) *
      lhRunListArrAssn x.railEPtrs (x.rails.map Path.edges) *
      Assn.free pBuf x.cap *
      Assn.free pMidVP 4 * Assn.free pMidEP 4 * Assn.free pMidLen 4
  post := fun x args ret =>
    ⨆ (pRadVP : ℕ) (pRadEP : ℕ) (pIdx : ℕ) (pBVals : ℕ)
      (pRailVP : ℕ) (pRailEP : ℕ) (pRailLen : ℕ)
      (pBuf : ℕ) (pMidVP : ℕ) (pMidEP : ℕ) (pMidLen : ℕ),
      let mids := lhRunSphFourMidsOut x
      let used := lhRunSphMidOff x 4
      ⌜args = [pRadVP, pRadEP, pIdx, pBVals, pRailVP, pRailEP, pRailLen,
          pBuf, pMidVP, pMidEP, pMidLen] ∧
        ret = pBuf + used ∧
        (∀ j < 4, (mids.getD j ⟨[], []⟩).edges.length = lhRunSphMidEdgeLen x j ∧
          (mids.getD j ⟨[], []⟩).edges.length + 1 = (mids.getD j ⟨[], []⟩).verts.length)⌝ *
      Assn.list pRadVP x.radVPtrs * Assn.list pRadEP x.radEPtrs *
      Assn.list pIdx x.idxs * Assn.list pBVals x.bVals *
      lhRunListArrAssn x.radVPtrs (x.rads.map Path.verts) *
      lhRunListArrAssn x.radEPtrs (x.rads.map Path.edges) *
      Assn.list pRailVP x.railVPtrs * Assn.list pRailEP x.railEPtrs *
      Assn.list pRailLen (x.rails.map fun P => P.edges.length) *
      lhRunListArrAssn x.railVPtrs (x.rails.map Path.verts) *
      lhRunListArrAssn x.railEPtrs (x.rails.map Path.edges) *
      lhRunListArrAssn (lhRunSphMidVPtrs x pBuf) (mids.map Path.verts) *
      lhRunListArrAssn (lhRunSphMidEPtrs x pBuf) (mids.map Path.edges) *
      Assn.free (pBuf + used) (x.cap - used) *
      Assn.list pMidVP (lhRunSphMidVPtrs x pBuf) *
      Assn.list pMidEP (lhRunSphMidEPtrs x pBuf) *
      Assn.list pMidLen (mids.map fun P => P.edges.length)

end

/-! ## 3. Pure Helpers, Block Collapse, and Proofs -/

private lemma lhRunSphMidAt_lens (x : LhRunSphFourMidsInput) (j : ℕ)
    (_hABx : x.idxs.getD j 0 ≤ x.bVals.getD j 0 ∧
      x.bVals.getD j 0 < (x.rads.getD j ⟨[], []⟩).verts.length ∧
      x.bVals.getD j 0 ≤ (x.rads.getD j ⟨[], []⟩).edges.length)
    (_hABy : x.idxs.getD (4 + j) 0 ≤ x.bVals.getD (4 + j) 0 ∧
      x.bVals.getD (4 + j) 0 < (x.rads.getD (4 + j) ⟨[], []⟩).verts.length ∧
      x.bVals.getD (4 + j) 0 ≤ (x.rads.getD (4 + j) ⟨[], []⟩).edges.length)
    (hRL : (x.rails.getD j ⟨[], []⟩).edges.length + 1 = (x.rails.getD j ⟨[], []⟩).verts.length) :
    (lhRunSphMidAt x j).edges.length = lhRunSphMidEdgeLen x j ∧
    (lhRunSphMidAt x j).verts.length = lhRunSphMidEdgeLen x j + 1 := by
  simp [lhRunSphMidAt, lhRunSphMidEdgeLen, lcMidPath, Path.append, Path.reverse, Path.subpath] at hRL ⊢
  wr_omega

/-- Collapse all 4 tightly packed mid-path vertex and edge arrays plus trailing free tail into a
single `Assn.block pBuf x.cap`. -/
public lemma lhRunSphFourMids_le_block (x : LhRunSphFourMidsInput) (pBuf : ℕ)
    (hAB : ∀ j < 8, x.idxs.getD j 0 ≤ x.bVals.getD j 0 ∧
      x.bVals.getD j 0 < (x.rads.getD j ⟨[], []⟩).verts.length ∧
      x.bVals.getD j 0 ≤ (x.rads.getD j ⟨[], []⟩).edges.length)
    (hRL : ∀ j < 4, (x.rails.getD j ⟨[], []⟩).edges.length + 1 =
      (x.rails.getD j ⟨[], []⟩).verts.length)
    (hCap : lhRunSphMidOff x 4 ≤ x.cap) :
    lhRunListArrAssn (lhRunSphMidVPtrs x pBuf) ((lhRunSphFourMidsOut x).map Path.verts) *
      lhRunListArrAssn (lhRunSphMidEPtrs x pBuf) ((lhRunSphFourMidsOut x).map Path.edges) *
      Assn.free (pBuf + lhRunSphMidOff x 4) (x.cap - lhRunSphMidOff x 4) ≤
    Assn.block pBuf x.cap := by
  have hL0 := lhRunSphMidAt_lens x 0 (hAB 0 (by wr_omega)) (hAB 4 (by wr_omega)) (hRL 0 (by wr_omega))
  have hL1 := lhRunSphMidAt_lens x 1 (hAB 1 (by wr_omega)) (hAB 5 (by wr_omega)) (hRL 1 (by wr_omega))
  have hL2 := lhRunSphMidAt_lens x 2 (hAB 2 (by wr_omega)) (hAB 6 (by wr_omega)) (hRL 2 (by wr_omega))
  have hL3 := lhRunSphMidAt_lens x 3 (hAB 3 (by wr_omega)) (hAB 7 (by wr_omega)) (hRL 3 (by wr_omega))
  wr_set l0 := lhRunSphMidEdgeLen x 0; wr_set l1 := lhRunSphMidEdgeLen x 1
  wr_set l2 := lhRunSphMidEdgeLen x 2; wr_set l3 := lhRunSphMidEdgeLen x 3
  have hOff1 : lhRunSphMidOff x 1 = 2 * l0 + 1 := by simp [lhRunSphMidOff, l0]
  have hOff2 : lhRunSphMidOff x 2 = (2 * l0 + 1) + (2 * l1 + 1) := by
    simp [lhRunSphMidOff, List.range_succ, l0, l1]
  have hOff3 : lhRunSphMidOff x 3 = (2 * l0 + 1) + (2 * l1 + 1) + (2 * l2 + 1) := by
    simp [lhRunSphMidOff, List.range_succ, l0, l1, l2]; wr_omega
  have hOff4 : lhRunSphMidOff x 4 = (2 * l0 + 1) + (2 * l1 + 1) + (2 * l2 + 1) + (2 * l3 + 1) := by
    simp [lhRunSphMidOff, List.range_succ, l0, l1, l2, l3]; wr_omega
  have h01 : Assn.list pBuf (lhRunSphMidAt x 0).verts *
      Assn.list (pBuf + l0 + 1) (lhRunSphMidAt x 0).edges ≤ Assn.block pBuf (2 * l0 + 1) := by
    calc _ ≤ Assn.block pBuf (l0 + 1) * Assn.block (pBuf + (l0 + 1)) l0 := by
            rw [Nat.add_assoc]; exact mul_le_mul' (Assn.list_le_block hL0.2) (Assn.list_le_block hL0.1)
      _ = Assn.block pBuf (2 * l0 + 1) := by rw [← Assn.block_add]; congr 1; wr_omega
  have h12 : Assn.list (pBuf + lhRunSphMidOff x 1) (lhRunSphMidAt x 1).verts *
      Assn.list (pBuf + lhRunSphMidOff x 1 + l1 + 1) (lhRunSphMidAt x 1).edges ≤
      Assn.block (pBuf + lhRunSphMidOff x 1) (2 * l1 + 1) := by
    calc _ ≤ Assn.block (pBuf + lhRunSphMidOff x 1) (l1 + 1) *
             Assn.block (pBuf + lhRunSphMidOff x 1 + (l1 + 1)) l1 := by
            rw [Nat.add_assoc]; exact mul_le_mul' (Assn.list_le_block hL1.2) (Assn.list_le_block hL1.1)
      _ = Assn.block (pBuf + lhRunSphMidOff x 1) (2 * l1 + 1) := by
            rw [← Assn.block_add]; congr 1; wr_omega
  have h23 : Assn.list (pBuf + lhRunSphMidOff x 2) (lhRunSphMidAt x 2).verts *
      Assn.list (pBuf + lhRunSphMidOff x 2 + l2 + 1) (lhRunSphMidAt x 2).edges ≤
      Assn.block (pBuf + lhRunSphMidOff x 2) (2 * l2 + 1) := by
    calc _ ≤ Assn.block (pBuf + lhRunSphMidOff x 2) (l2 + 1) *
             Assn.block (pBuf + lhRunSphMidOff x 2 + (l2 + 1)) l2 := by
            rw [Nat.add_assoc]; exact mul_le_mul' (Assn.list_le_block hL2.2) (Assn.list_le_block hL2.1)
      _ = Assn.block (pBuf + lhRunSphMidOff x 2) (2 * l2 + 1) := by
            rw [← Assn.block_add]; congr 1; wr_omega
  have h34 : Assn.list (pBuf + lhRunSphMidOff x 3) (lhRunSphMidAt x 3).verts *
      Assn.list (pBuf + lhRunSphMidOff x 3 + l3 + 1) (lhRunSphMidAt x 3).edges ≤
      Assn.block (pBuf + lhRunSphMidOff x 3) (2 * l3 + 1) := by
    calc _ ≤ Assn.block (pBuf + lhRunSphMidOff x 3) (l3 + 1) *
             Assn.block (pBuf + lhRunSphMidOff x 3 + (l3 + 1)) l3 := by
            rw [Nat.add_assoc]; exact mul_le_mul' (Assn.list_le_block hL3.2) (Assn.list_le_block hL3.1)
      _ = Assn.block (pBuf + lhRunSphMidOff x 3) (2 * l3 + 1) := by
            rw [← Assn.block_add]; congr 1; wr_omega
  have hReord :
      lhRunListArrAssn (lhRunSphMidVPtrs x pBuf) ((lhRunSphFourMidsOut x).map Path.verts) *
        lhRunListArrAssn (lhRunSphMidEPtrs x pBuf) ((lhRunSphFourMidsOut x).map Path.edges) =
      (Assn.list pBuf (lhRunSphMidAt x 0).verts *
        Assn.list (pBuf + l0 + 1) (lhRunSphMidAt x 0).edges) *
      (Assn.list (pBuf + lhRunSphMidOff x 1) (lhRunSphMidAt x 1).verts *
        Assn.list (pBuf + lhRunSphMidOff x 1 + l1 + 1) (lhRunSphMidAt x 1).edges) *
      (Assn.list (pBuf + lhRunSphMidOff x 2) (lhRunSphMidAt x 2).verts *
        Assn.list (pBuf + lhRunSphMidOff x 2 + l2 + 1) (lhRunSphMidAt x 2).edges) *
      (Assn.list (pBuf + lhRunSphMidOff x 3) (lhRunSphMidAt x 3).verts *
        Assn.list (pBuf + lhRunSphMidOff x 3 + l3 + 1) (lhRunSphMidAt x 3).edges) := by
    have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
    have h0 : lhRunSphMidOff x 0 = 0 := rfl
    simp only [lhRunSphMidVPtrs, lhRunSphMidEPtrs, lhRunSphFourMidsOut, hr4, List.map,
      lhRunListArrAssn, h0, Nat.add_zero]
    have hemp : Assn.emp = (1 : Assn) := rfl
    simp only [hemp, mul_one]; ac_rfl
  rw [hReord]
  calc _ ≤ (Assn.block pBuf (2 * l0 + 1) *
            Assn.block (pBuf + lhRunSphMidOff x 1) (2 * l1 + 1) *
            Assn.block (pBuf + lhRunSphMidOff x 2) (2 * l2 + 1) *
            Assn.block (pBuf + lhRunSphMidOff x 3) (2 * l3 + 1)) *
           Assn.block (pBuf + lhRunSphMidOff x 4) (x.cap - lhRunSphMidOff x 4) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' h01 h12) h23) h34)
          (Assn.list_le_block (by simp))
    _ = Assn.block pBuf x.cap := by
        rw [hOff1, hOff2, hOff3, hOff4]
        repeat rw [← Assn.block_add]
        congr 1; wr_omega

set_option maxHeartbeats 800000 in
/-- Verification of `lhRunSphOneMid`. -/
public theorem lhRunSphOneMid_meets {w : ℕ} {p : Program} {fn midPathP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphOneMid midPathP))
    (hMid : Meets w p midPathP ((lhRunMidPathSpec w).withCost fun x _ => lhRunMidPathCost x)) :
    Meets w p fn ((lhRunSphOneMidSpec w).withCost fun x _ =>
      lhRunSphOneMidCost (lhRunSphOneMidLen x)) := by
  sep_enter x with hVal
  obtain ⟨hj, hRVP8, hREP8, hI8, hB8, hMVP4, hMEP4, hML4, hRLj, hABx, hABy, hRailEL,
    hpRadVP, hpRadEP, hpIdx, hpBVals, hpRailVP, hpRailEP, hpRailLen,
    hRadXVF, hRadXEF, hRadYVF, hRadYEF, hRailVF, hRailEF, hPosFit,
    hpMidVP, hpMidEP, hpMidLen, hw1⟩ := hVal
  dsimp only [lhRunSphOneMidCost] at *
  wr_set lenE := lhRunSphOneMidLen x
  have hgRVPx : x.radVPtrs[x.j]'(by wr_omega) = x.radVPtrs.getD x.j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hgREPx : x.radEPtrs[x.j]'(by wr_omega) = x.radEPtrs.getD x.j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hgIx : x.idxs[x.j]'(by wr_omega) = x.idxs.getD x.j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hgBx : x.bVals[x.j]'(by wr_omega) = x.bVals.getD x.j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hgMVP : x.railVPtrs[x.j]'(by wr_omega) = x.railVPtrs.getD x.j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hgMEP : x.railEPtrs[x.j]'(by wr_omega) = x.railEPtrs.getD x.j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hgML : x.railLens[x.j]'(by wr_omega) = x.rail.edges.length := by
    rw [← hRLj]; exact (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hgRVPy : x.radVPtrs[x.j + 4]'(by wr_omega) = x.radVPtrs.getD (x.j + 4) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hgREPy : x.radEPtrs[x.j + 4]'(by wr_omega) = x.radEPtrs.getD (x.j + 4) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hgIy : x.idxs[x.j + 4]'(by wr_omega) = x.idxs.getD (x.j + 4) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hgBy : x.bVals[x.j + 4]'(by wr_omega) = x.bVals.getD (x.j + 4) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_apply (show Assn.free pos (2 * lenE + 1) =
      Assn.free pos (lenE + 1) *
      Assn.free (pos + ((x.bVals.getD x.j 0 - x.idxs.getD x.j 0) + x.rail.edges.length +
        (x.bVals.getD (x.j + 4) 0 - x.idxs.getD (x.j + 4) 0)) + 1) lenE by
    rw [show 2 * lenE + 1 = (lenE + 1) + lenE by wr_omega, lhRunSph_free_peel pos (lenE + 1) lenE,
      Nat.add_assoc]; rfl)
  sep_apply (show Assn.free (pMidVP + x.j) 1 = Assn.list (pMidVP + x.j) [0] by rfl)
  sep_apply (show Assn.free (pMidEP + x.j) 1 = Assn.list (pMidEP + x.j) [0] by rfl)
  sep_apply (show Assn.free (pMidLen + x.j) 1 = Assn.list (pMidLen + x.j) [0] by rfl)
  iterate 11 sep_step
  simp only [hgRVPx, hgREPx, hgIx, hgBx, hgMVP, hgMEP, hgML, hgRVPy, hgREPy, hgIy, hgBy] at *
  subst_vars
  have hLenLt : (x.bVals.getD x.j 0 - x.idxs.getD x.j 0) + x.rail.edges.length +
      (x.bVals.getD (x.j + 4) 0 - x.idxs.getD (x.j + 4) 0) < 2 ^ w := by
    dsimp only [lenE, lhRunSphOneMidLen] at *; wr_omega
  have hPosLenLt : pos + ((x.bVals.getD x.j 0 - x.idxs.getD x.j 0) + x.rail.edges.length +
      (x.bVals.getD (x.j + 4) 0 - x.idxs.getD (x.j + 4) 0)) + 1 < 2 ^ w := by
    dsimp only [lenE, lhRunSphOneMidLen] at *; wr_omega
  iterate 3 sep_step
  subst_vars
  rcases hABx with ⟨hABx1, hABx2, hABx3⟩
  rcases hABy with ⟨hABy1, hABy2, hABy3⟩
  let midIn : LhRunMidPathInput :=
    ⟨x.radX, x.idxs.getD x.j 0, x.bVals.getD x.j 0, x.rail,
     x.radY, x.idxs.getD (x.j + 4) 0, x.bVals.getD (x.j + 4) 0, lenE + 1, lenE⟩
  have hMidCapV : pos + midIn.capV < 2 ^ w := by
    dsimp only [midIn, lenE, lhRunSphOneMidLen] at *; wr_omega
  have hMidCapE : pos + ((x.bVals.getD x.j 0 - x.idxs.getD x.j 0) + x.rail.edges.length +
      (x.bVals.getD (x.j + 4) 0 - x.idxs.getD (x.j + 4) 0)) + 1 + midIn.capE < 2 ^ w := by
    dsimp only [midIn, lenE, lhRunSphOneMidLen] at *; wr_omega
  sep_step from midIn
  let Pmid := lcMidPath x.radX (x.idxs.getD x.j 0) (x.bVals.getD x.j 0) x.rail
    x.radY (x.idxs.getD (x.j + 4) 0) (x.bVals.getD (x.j + 4) 0)
  have hPmidEL : Pmid.edges.length = lenE := by dsimp only [Pmid, midIn, lenE, lhRunSphOneMidLen] at *; wr_omega
  have hPmidVL : Pmid.verts.length = lenE + 1 := by dsimp only [Pmid, midIn, lenE, lhRunSphOneMidLen] at *; wr_omega
  sep_apply (show Assn.free (pos + Pmid.verts.length) (lenE + 1 - Pmid.verts.length) = Assn.emp by
    rw [hPmidVL, Nat.sub_self]; rfl)
  sep_apply (show Assn.free (pos + ((x.bVals.getD x.j 0 - x.idxs.getD x.j 0) + x.rail.edges.length +
      (x.bVals.getD (x.j + 4) 0 - x.idxs.getD (x.j + 4) 0)) + 1 + Pmid.edges.length)
      (lenE - Pmid.edges.length) = Assn.emp by
    rw [hPmidEL, Nat.sub_self]; rfl)
  sep_apply (show Assn.list (pos + ((x.bVals.getD x.j 0 - x.idxs.getD x.j 0) + x.rail.edges.length +
      (x.bVals.getD (x.j + 4) 0 - x.idxs.getD (x.j + 4) 0)) + 1) Pmid.edges =
      Assn.list (pos + lenE + 1) Pmid.edges from rfl)
  iterate 3 sep_step
  sep_apply (show Assn.list (pMidVP + x.j) _ = Assn.list (pMidVP + x.j) [pos] by rfl)
  sep_apply (show Assn.list (pMidEP + x.j) _ = Assn.list (pMidEP + x.j) [pos + lenE + 1] by rfl)
  sep_apply (show Assn.list (pMidLen + x.j) _ = Assn.list (pMidLen + x.j) [lenE] by rfl)
  sep_step
  all_goals (dsimp only [lhRunMidPathCost, midIn, lenE, lhRunSphOneMidLen] at *; wr_omega)

private lemma lhRun_free4_split (p : ℕ) :
    Assn.free p 4 = Assn.free (p + 0) 1 * Assn.free (p + 1) 1 * Assn.free (p + 2) 1 * Assn.free (p + 3) 1 := by
  rw [show (4 : ℕ) = 1 + (1 + (1 + 1)) by wr_omega,
    lhRunSph_free_peel p 1, lhRunSph_free_peel (p + 1) 1,
    lhRunSph_free_peel (p + 1 + 1) 1, Nat.add_zero]
  ac_rfl

private lemma lhRun_list4_glue (p a0 a1 a2 a3 : ℕ) :
    Assn.list (p + 0) [a0] * Assn.list (p + 1) [a1] *
      Assn.list (p + 2) [a2] * Assn.list (p + 3) [a3] =
    Assn.list p [a0, a1, a2, a3] := by
  have h1 : Assn.list p [a0, a1, a2, a3] =
      Assn.list p [a0] * Assn.list (p + 1) [a1] * Assn.list (p + 2) [a2] * Assn.list (p + 3) [a3] := by
    rw [show [a0, a1, a2, a3] = [a0] ++ ([a1] ++ ([a2] ++ [a3])) from rfl]
    repeat rw [Assn.list_append]
    simp only [List.length_singleton, Nat.add_assoc]; ac_rfl
  rw [h1, Nat.add_zero]

private lemma lhRun_arr8_expand (ps : List ℕ) (xss : List (List ℕ))
    (hP8 : ps.length = 8) (hX8 : xss.length = 8) :
    lhRunListArrAssn ps xss =
      Assn.list (ps.getD 0 0) (xss.getD 0 []) * Assn.list (ps.getD 1 0) (xss.getD 1 []) *
      Assn.list (ps.getD 2 0) (xss.getD 2 []) * Assn.list (ps.getD 3 0) (xss.getD 3 []) *
      Assn.list (ps.getD 4 0) (xss.getD 4 []) * Assn.list (ps.getD 5 0) (xss.getD 5 []) *
      Assn.list (ps.getD 6 0) (xss.getD 6 []) * Assn.list (ps.getD 7 0) (xss.getD 7 []) := by
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hP8)
  rcases xss with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hX8)
  have hemp : Assn.emp = (1 : Assn) := rfl
  simp only [lhRunListArrAssn, List.getD, hemp, mul_one]; ac_rfl

private lemma lhRun_arr4_expand (ps : List ℕ) (xss : List (List ℕ))
    (hP4 : ps.length = 4) (hX4 : xss.length = 4) :
    lhRunListArrAssn ps xss =
      Assn.list (ps.getD 0 0) (xss.getD 0 []) * Assn.list (ps.getD 1 0) (xss.getD 1 []) *
      Assn.list (ps.getD 2 0) (xss.getD 2 []) * Assn.list (ps.getD 3 0) (xss.getD 3 []) := by
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩ <;> (try simp at hP4)
  rcases xss with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> (try simp at hX4)
  have hemp : Assn.emp = (1 : Assn) := rfl
  simp only [lhRunListArrAssn, List.getD, hemp, mul_one]; ac_rfl

set_option maxHeartbeats 800000 in
/-- Verification of `lhRunSphFourMids`. -/
public theorem lhRunSphFourMids_meets {w : ℕ} {p : Program} {fn oneMidP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphFourMids oneMidP))
    (hOne : Meets w p oneMidP ((lhRunSphOneMidSpec w).withCost fun x _ =>
      lhRunSphOneMidCost (lhRunSphOneMidLen x))) :
    Meets w p fn ((lhRunSphFourMidsSpec w).withCost fun x _ => lhRunSphFourMidsCost x) := by
  sep_enter x with hVal
  obtain ⟨hR8, hRVP8, hREP8, hI8, hB8, hM4, hMVP4, hMEP4, hAB, hRailEL, hCap,
    hpRadVP, hpRadEP, hpIdx, hpBVals, hpRailVP, hpRailEP, hpRailLen,
    hRadVFit, hRadEFit, hRailVFit, hRailEFit, hpBuf, hpMidVP, hpMidEP, hpMidLen, hw1⟩ := hVal
  dsimp only [lhRunSphFourMidsCost] at *
  wr_set l0 := lhRunSphMidEdgeLen x 0; wr_set l1 := lhRunSphMidEdgeLen x 1
  wr_set l2 := lhRunSphMidEdgeLen x 2; wr_set l3 := lhRunSphMidEdgeLen x 3
  have hOff1 : lhRunSphMidOff x 1 = 2 * l0 + 1 := by simp [lhRunSphMidOff, l0]
  have hOff2 : lhRunSphMidOff x 2 = (2 * l0 + 1) + (2 * l1 + 1) := by
    simp [lhRunSphMidOff, List.range_succ, l0, l1]
  have hOff3 : lhRunSphMidOff x 3 = (2 * l0 + 1) + (2 * l1 + 1) + (2 * l2 + 1) := by
    simp [lhRunSphMidOff, List.range_succ, l0, l1, l2]; wr_omega
  have hOff4 : lhRunSphMidOff x 4 = (2 * l0 + 1) + (2 * l1 + 1) + (2 * l2 + 1) + (2 * l3 + 1) := by
    simp [lhRunSphMidOff, List.range_succ, l0, l1, l2, l3]; wr_omega
  have hBufSp : Assn.free pBuf x.cap =
      Assn.free pBuf (2 * l0 + 1) *
      Assn.free (pBuf + lhRunSphMidOff x 1) (2 * l1 + 1) *
      Assn.free (pBuf + lhRunSphMidOff x 2) (2 * l2 + 1) *
      Assn.free (pBuf + lhRunSphMidOff x 3) (2 * l3 + 1) *
      Assn.free (pBuf + lhRunSphMidOff x 4) (x.cap - lhRunSphMidOff x 4) := by
    conv_lhs =>
      rw [show x.cap = (2 * l0 + 1) + ((2 * l1 + 1) + ((2 * l2 + 1) +
        ((2 * l3 + 1) + (x.cap - lhRunSphMidOff x 4)))) by wr_omega]
    rw [lhRunSph_free_peel pBuf (2 * l0 + 1),
      lhRunSph_free_peel (pBuf + (2 * l0 + 1)) (2 * l1 + 1),
      lhRunSph_free_peel (pBuf + (2 * l0 + 1) + (2 * l1 + 1)) (2 * l2 + 1),
      lhRunSph_free_peel (pBuf + (2 * l0 + 1) + (2 * l1 + 1) + (2 * l2 + 1)) (2 * l3 + 1)]
    rw [hOff1, hOff2, hOff3, hOff4]; simp only [Nat.add_assoc]; ac_rfl
  sep_apply hBufSp
  sep_apply lhRun_free4_split pMidVP
  sep_apply lhRun_free4_split pMidEP
  sep_apply lhRun_free4_split pMidLen
  have hRVExp := lhRun_arr8_expand x.radVPtrs (x.rads.map Path.verts) hRVP8 (by simp [hR8])
  have hREExp := lhRun_arr8_expand x.radEPtrs (x.rads.map Path.edges) hREP8 (by simp [hR8])
  have hMVExp := lhRun_arr4_expand x.railVPtrs (x.rails.map Path.verts) hMVP4 (by simp [hM4])
  have hMEExp := lhRun_arr4_expand x.railEPtrs (x.rails.map Path.edges) hMEP4 (by simp [hM4])
  have hgetRV : ∀ j < 8, (x.rads.map Path.verts).getD j [] = (x.rads.getD j ⟨[], []⟩).verts := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by simp [hR8]; wr_omega),
      List.getD_eq_getElem _ _ (by wr_omega : j < x.rads.length), List.getElem_map]
  have hgetRE : ∀ j < 8, (x.rads.map Path.edges).getD j [] = (x.rads.getD j ⟨[], []⟩).edges := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by simp [hR8]; wr_omega),
      List.getD_eq_getElem _ _ (by wr_omega : j < x.rads.length), List.getElem_map]
  have hgetMV : ∀ j < 4, (x.rails.map Path.verts).getD j [] = (x.rails.getD j ⟨[], []⟩).verts := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by simp [hM4]; wr_omega),
      List.getD_eq_getElem _ _ (by wr_omega : j < x.rails.length), List.getElem_map]
  have hgetME : ∀ j < 4, (x.rails.map Path.edges).getD j [] = (x.rails.getD j ⟨[], []⟩).edges := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by simp [hM4]; wr_omega),
      List.getD_eq_getElem _ _ (by wr_omega : j < x.rails.length), List.getElem_map]
  simp only [hgetRV 0 (by wr_omega), hgetRV 1 (by wr_omega), hgetRV 2 (by wr_omega), hgetRV 3 (by wr_omega),
    hgetRV 4 (by wr_omega), hgetRV 5 (by wr_omega), hgetRV 6 (by wr_omega), hgetRV 7 (by wr_omega)] at hRVExp
  simp only [hgetRE 0 (by wr_omega), hgetRE 1 (by wr_omega), hgetRE 2 (by wr_omega), hgetRE 3 (by wr_omega),
    hgetRE 4 (by wr_omega), hgetRE 5 (by wr_omega), hgetRE 6 (by wr_omega), hgetRE 7 (by wr_omega)] at hREExp
  simp only [hgetMV 0 (by wr_omega), hgetMV 1 (by wr_omega), hgetMV 2 (by wr_omega), hgetMV 3 (by wr_omega)] at hMVExp
  simp only [hgetME 0 (by wr_omega), hgetME 1 (by wr_omega), hgetME 2 (by wr_omega), hgetME 3 (by wr_omega)] at hMEExp
  sep_apply hRVExp; sep_apply hREExp; sep_apply hMVExp; sep_apply hMEExp
  let mkIn (j : ℕ) : LhRunSphOneMidInput :=
    ⟨x.radVPtrs, x.radEPtrs, x.idxs, x.bVals, x.railVPtrs, x.railEPtrs,
     x.rails.map fun P => P.edges.length,
     x.rads.getD j ⟨[], []⟩, x.rads.getD (4 + j) ⟨[], []⟩, x.rails.getD j ⟨[], []⟩, j⟩
  have hMkLen : ∀ j < 4, lhRunSphOneMidLen (mkIn j) = lhRunSphMidEdgeLen x j := fun j _ => by
    dsimp only [lhRunSphOneMidLen, lhRunSphMidEdgeLen, mkIn]; rw [Nat.add_comm j 4]
  have hMkVal : ∀ j < 4,
      LhRunSphOneMidValid w (mkIn j) pRadVP pRadEP pIdx pBVals pRailVP pRailEP pRailLen
        (pBuf + lhRunSphMidOff x j) pMidVP pMidEP pMidLen := fun j hj =>
    { hj := hj, hRVP8 := hRVP8, hREP8 := hREP8, hI8 := hI8, hB8 := hB8
      hMVP4 := hMVP4, hMEP4 := hMEP4, hML4 := by simp [mkIn, hM4]
      hRLj := by
        dsimp only [mkIn]
        rw [List.getD_eq_getElem _ _ (by simp [hM4]; wr_omega),
          List.getD_eq_getElem _ _ (by wr_omega : j < x.rails.length), List.getElem_map]
      hABx := hAB j (by wr_omega)
      hABy := by dsimp only [mkIn]; rw [Nat.add_comm j 4]; exact hAB (4 + j) (by wr_omega)
      hRailEL := hRailEL j hj
      hpRadVP := hpRadVP, hpRadEP := hpRadEP, hpIdx := hpIdx, hpBVals := hpBVals
      hpRailVP := hpRailVP, hpRailEP := hpRailEP, hpRailLen := hpRailLen
      hRadXVF := hRadVFit j (by wr_omega), hRadXEF := hRadEFit j (by wr_omega)
      hRadYVF := by dsimp only [mkIn]; rw [Nat.add_comm j 4]; exact hRadVFit (4 + j) (by wr_omega)
      hRadYEF := by dsimp only [mkIn]; rw [Nat.add_comm j 4]; exact hRadEFit (4 + j) (by wr_omega)
      hRailVF := hRailVFit j hj, hRailEF := hRailEFit j hj
      hPosFit := by
        rw [hMkLen j hj]
        rcases j with _ | _ | _ | _ | j <;> (try wr_omega)
        · have h0 : lhRunSphMidOff x 0 = 0 := rfl; rw [h0]; wr_omega
        · change pBuf + lhRunSphMidOff x 1 + (2 * l1 + 1) < 2 ^ w; rw [hOff1]; wr_omega
        · change pBuf + lhRunSphMidOff x 2 + (2 * l2 + 1) < 2 ^ w; rw [hOff2]; wr_omega
        · change pBuf + lhRunSphMidOff x 3 + (2 * l3 + 1) < 2 ^ w; rw [hOff3]; wr_omega
      hpMidVP := hpMidVP, hpMidEP := hpMidEP, hpMidLen := hpMidLen, hw1 := hw1 }
  have hV0 := hMkVal 0 (by wr_omega); have hV1 := hMkVal 1 (by wr_omega)
  have hV2 := hMkVal 2 (by wr_omega); have hV3 := hMkVal 3 (by wr_omega)
  simp only [lhRunSphMidOff, List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero] at hV0
  have hL0eq : lhRunSphOneMidLen (mkIn 0) = l0 := hMkLen 0 (by wr_omega)
  have hL1eq : lhRunSphOneMidLen (mkIn 1) = l1 := hMkLen 1 (by wr_omega)
  have hL2eq : lhRunSphOneMidLen (mkIn 2) = l2 := hMkLen 2 (by wr_omega)
  have hL3eq : lhRunSphOneMidLen (mkIn 3) = l3 := hMkLen 3 (by wr_omega)
  sep_apply (show Assn.free pBuf (2 * l0 + 1) = Assn.free pBuf (2 * lhRunSphOneMidLen (mkIn 0) + 1) by rw [hL0eq])
  sep_step from (mkIn 0)
  rw [hL0eq, show pBuf + (2 * l0 + 1) = pBuf + lhRunSphMidOff x 1 by rw [hOff1]] at hpos
  subst hpos
  sep_apply (show Assn.free (pBuf + lhRunSphMidOff x 1) (2 * l1 + 1) =
      Assn.free (pBuf + lhRunSphMidOff x 1) (2 * lhRunSphOneMidLen (mkIn 1) + 1) by rw [hL1eq])
  sep_step from (mkIn 1)
  rw [hL1eq, show pBuf + lhRunSphMidOff x 1 + (2 * l1 + 1) = pBuf + lhRunSphMidOff x 2 by wr_omega] at hpos
  subst hpos
  sep_apply (show Assn.free (pBuf + lhRunSphMidOff x 2) (2 * l2 + 1) =
      Assn.free (pBuf + lhRunSphMidOff x 2) (2 * lhRunSphOneMidLen (mkIn 2) + 1) by rw [hL2eq])
  sep_step from (mkIn 2)
  rw [hL2eq, show pBuf + lhRunSphMidOff x 2 + (2 * l2 + 1) = pBuf + lhRunSphMidOff x 3 by wr_omega] at hpos
  subst hpos
  sep_apply (show Assn.free (pBuf + lhRunSphMidOff x 3) (2 * l3 + 1) =
      Assn.free (pBuf + lhRunSphMidOff x 3) (2 * lhRunSphOneMidLen (mkIn 3) + 1) by rw [hL3eq])
  sep_step from (mkIn 3)
  rw [hL3eq, show pBuf + lhRunSphMidOff x 3 + (2 * l3 + 1) = pBuf + lhRunSphMidOff x 4 by wr_omega] at hpos
  subst hpos
  sep_apply hRVExp.symm; sep_apply hREExp.symm; sep_apply hMVExp.symm; sep_apply hMEExp.symm
  sep_apply (show Assn.list (pMidEP + 0) [pBuf + lhRunSphOneMidLen (mkIn 0) + 1] =
      Assn.list (pMidEP + 0) [pBuf + l0 + 1] by rw [hL0eq])
  sep_apply (show Assn.list (pMidEP + 1) [pBuf + lhRunSphMidOff x 1 + lhRunSphOneMidLen (mkIn 1) + 1] =
      Assn.list (pMidEP + 1) [pBuf + lhRunSphMidOff x 1 + l1 + 1] by rw [hL1eq])
  sep_apply (show Assn.list (pMidEP + 2) [pBuf + lhRunSphMidOff x 2 + lhRunSphOneMidLen (mkIn 2) + 1] =
      Assn.list (pMidEP + 2) [pBuf + lhRunSphMidOff x 2 + l2 + 1] by rw [hL2eq])
  sep_apply (show Assn.list (pMidEP + 3) [pBuf + lhRunSphMidOff x 3 + lhRunSphOneMidLen (mkIn 3) + 1] =
      Assn.list (pMidEP + 3) [pBuf + lhRunSphMidOff x 3 + l3 + 1] by rw [hL3eq])
  sep_apply (show Assn.list (pMidLen + 0) [lhRunSphOneMidLen (mkIn 0)] = Assn.list (pMidLen + 0) [l0] by rw [hL0eq])
  sep_apply (show Assn.list (pMidLen + 1) [lhRunSphOneMidLen (mkIn 1)] = Assn.list (pMidLen + 1) [l1] by rw [hL1eq])
  sep_apply (show Assn.list (pMidLen + 2) [lhRunSphOneMidLen (mkIn 2)] = Assn.list (pMidLen + 2) [l2] by rw [hL2eq])
  sep_apply (show Assn.list (pMidLen + 3) [lhRunSphOneMidLen (mkIn 3)] = Assn.list (pMidLen + 3) [l3] by rw [hL3eq])
  sep_apply lhRun_list4_glue pMidVP pBuf (pBuf + lhRunSphMidOff x 1) (pBuf + lhRunSphMidOff x 2)
    (pBuf + lhRunSphMidOff x 3)
  sep_apply lhRun_list4_glue pMidEP (pBuf + l0 + 1) (pBuf + lhRunSphMidOff x 1 + l1 + 1)
    (pBuf + lhRunSphMidOff x 2 + l2 + 1) (pBuf + lhRunSphMidOff x 3 + l3 + 1)
  sep_apply lhRun_list4_glue pMidLen l0 l1 l2 l3
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  have hMidVPeq : [pBuf, pBuf + lhRunSphMidOff x 1, pBuf + lhRunSphMidOff x 2,
      pBuf + lhRunSphMidOff x 3] = lhRunSphMidVPtrs x pBuf := by
    simp [lhRunSphMidVPtrs, hr4, lhRunSphMidOff]
  have hMidEPeq : [pBuf + l0 + 1, pBuf + lhRunSphMidOff x 1 + l1 + 1,
      pBuf + lhRunSphMidOff x 2 + l2 + 1, pBuf + lhRunSphMidOff x 3 + l3 + 1] =
      lhRunSphMidEPtrs x pBuf := by
    simp [lhRunSphMidEPtrs, hr4, lhRunSphMidOff, l0, l1, l2, l3]
  have hMidLeq : [l0, l1, l2, l3] = (lhRunSphFourMidsOut x).map fun P => P.edges.length := by
    simp only [lhRunSphFourMidsOut, hr4, List.map, List.cons.injEq, and_true]
    exact ⟨(lhRunSphMidAt_lens x 0 (hAB 0 (by wr_omega)) (hAB 4 (by wr_omega)) (hRailEL 0 (by wr_omega))).1.symm,
      (lhRunSphMidAt_lens x 1 (hAB 1 (by wr_omega)) (hAB 5 (by wr_omega)) (hRailEL 1 (by wr_omega))).1.symm,
      (lhRunSphMidAt_lens x 2 (hAB 2 (by wr_omega)) (hAB 6 (by wr_omega)) (hRailEL 2 (by wr_omega))).1.symm,
      (lhRunSphMidAt_lens x 3 (hAB 3 (by wr_omega)) (hAB 7 (by wr_omega)) (hRailEL 3 (by wr_omega))).1.symm⟩
  have hMidVArr : Assn.list pBuf (lhRunSphMidAt x 0).verts *
      Assn.list (pBuf + lhRunSphMidOff x 1) (lhRunSphMidAt x 1).verts *
      Assn.list (pBuf + lhRunSphMidOff x 2) (lhRunSphMidAt x 2).verts *
      Assn.list (pBuf + lhRunSphMidOff x 3) (lhRunSphMidAt x 3).verts =
      lhRunListArrAssn (lhRunSphMidVPtrs x pBuf) ((lhRunSphFourMidsOut x).map Path.verts) := by
    have hemp : Assn.emp = (1 : Assn) := rfl
    simp only [lhRunSphMidVPtrs, lhRunSphFourMidsOut, hr4, List.map, lhRunListArrAssn,
      lhRunSphMidOff, List.range_zero, List.sum_nil, Nat.add_zero, hemp, mul_one]; ac_rfl
  have hMidEArr : Assn.list (pBuf + lhRunSphOneMidLen (mkIn 0) + 1) (lhRunSphMidAt x 0).edges *
      Assn.list (pBuf + lhRunSphMidOff x 1 + lhRunSphOneMidLen (mkIn 1) + 1) (lhRunSphMidAt x 1).edges *
      Assn.list (pBuf + lhRunSphMidOff x 2 + lhRunSphOneMidLen (mkIn 2) + 1) (lhRunSphMidAt x 2).edges *
      Assn.list (pBuf + lhRunSphMidOff x 3 + lhRunSphOneMidLen (mkIn 3) + 1) (lhRunSphMidAt x 3).edges =
      lhRunListArrAssn (lhRunSphMidEPtrs x pBuf) ((lhRunSphFourMidsOut x).map Path.edges) := by
    have hemp : Assn.emp = (1 : Assn) := rfl
    rw [hL0eq, hL1eq, hL2eq, hL3eq]
    simp only [lhRunSphMidEPtrs, lhRunSphFourMidsOut, hr4, List.map, lhRunListArrAssn,
      lhRunSphMidOff, List.range_zero, List.sum_nil, Nat.add_zero, hemp, mul_one,
      l0, l1, l2, l3]; ac_rfl
  sep_apply (show Assn.list pMidVP _ = Assn.list pMidVP (lhRunSphMidVPtrs x pBuf) by rw [hMidVPeq])
  sep_apply (show Assn.list pMidEP _ = Assn.list pMidEP (lhRunSphMidEPtrs x pBuf) by rw [hMidEPeq])
  sep_apply (show Assn.list pMidLen _ = Assn.list pMidLen ((lhRunSphFourMidsOut x).map fun P => P.edges.length) by
    rw [hMidLeq])
  sep_apply hMidVArr
  sep_apply hMidEArr
  sep_step
  · dsimp only [lhRunSphOneMidCost] at *
    simp only [hr4, List.map, List.sum_cons, List.sum_nil, hL0eq, hL1eq, hL2eq, hL3eq]
    wr_omega
  · intro j hj
    have hL := lhRunSphMidAt_lens x j (hAB j (by wr_omega)) (hAB (4 + j) (by wr_omega)) (hRailEL j hj)
    have hEq : (lhRunSphFourMidsOut x).getD j ⟨[], []⟩ = lhRunSphMidAt x j := by
      rw [List.getD_eq_getElem _ _ (by simp [lhRunSphFourMidsOut]; wr_omega)]
      simp [lhRunSphFourMidsOut]
    rw [hEq]; exact ⟨hL.1, by wr_omega⟩

end MinorDecomp
