/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelA
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelB
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelC
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelD
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Part 4e: Single Level Cycle Construction (`lhRunSphPackSegs` & `lhRunSphOneCycle`)

Composes the four level-cycle sub-procedures (`lhRunSphContacts`, `lhRunSphFourArcs`,
`lhRunSphFourMids`, and `lhRunSplice8`, wired together by `lhRunSphPackSegs`) to build one level
cycle `D_i` (`lhLevelCycleDet`) directly into `(pOutV, pOutE)` while keeping all input tables
intact, returning the reusable `N`-word mask zeroed, and packing the entire scratch region into a
single `Assn.block`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lhRunSphPackSegs`: Populate the 8-Segment Splice Schedule -/

/-- Input index for `lhRunSphPackSegs`. -/
structure LhRunSphPackSegsInput where
  midVPtrs : List ℕ
  midEPtrs : List ℕ
  midLens : List ℕ
  arcLens : List ℕ
  pArcBuf : ℕ
  lenC : ℕ

/-- The 8 segment vertex pointers in `lhLevelCycleDet` order
`[mid0, arc2, mid3, arc1, mid1, arc0, mid2, arc3]`. -/
def lhRunSphSegVPtrs (midVPtrs : List ℕ) (pArcBuf lenC : ℕ) : List ℕ :=
  let s := 2 * lenC + 1
  [midVPtrs.getD 0 0, pArcBuf + 2 * s, midVPtrs.getD 3 0, pArcBuf + s,
   midVPtrs.getD 1 0, pArcBuf, midVPtrs.getD 2 0, pArcBuf + 3 * s]

/-- The 8 segment edge pointers in `lhLevelCycleDet` order. -/
def lhRunSphSegEPtrs (midEPtrs : List ℕ) (pArcBuf lenC : ℕ) : List ℕ :=
  let s := 2 * lenC + 1
  [midEPtrs.getD 0 0, pArcBuf + 2 * s + lenC + 1, midEPtrs.getD 3 0, pArcBuf + s + lenC + 1,
   midEPtrs.getD 1 0, pArcBuf + lenC + 1, midEPtrs.getD 2 0, pArcBuf + 3 * s + lenC + 1]

/-- The 8 segment edge lengths in `lhLevelCycleDet` order. -/
def lhRunSphSegLens (midLens arcLens : List ℕ) : List ℕ :=
  [midLens.getD 0 0, arcLens.getD 2 0, midLens.getD 3 0, arcLens.getD 1 0,
   midLens.getD 1 0, arcLens.getD 0 0, midLens.getD 2 0, arcLens.getD 3 0]

/-- The 8 segment reversal flags `[0, 0, 1, 0, 1, 0, 0, 0]` matching `lhLevelCycleDet`. -/
def lhRunSphSegRevs : List ℕ := [0, 0, 1, 0, 1, 0, 0, 0]

/-- Constant cost of `lhRunSphPackSegs`. -/
def lhRunSphPackSegsCost : ℕ := 900

/-- Pack the 8 segment descriptors for `lhRunSplice8` from `(pMidVP, pMidEP, pMidLen)` and
`(pArcBuf, lenC, pArcLens)`. -/
wram_def lhRunSphPackSegs
    (pMidVP, pMidEP, pMidLen, pArcBuf, lenC, pArcLens, pSegVP, pSegEP, pSegLen, pSegRev) {
  s := 2 * lenC + 1
  mv0 := mem[pMidVP + 0]; mv1 := mem[pMidVP + 1]
  mv2 := mem[pMidVP + 2]; mv3 := mem[pMidVP + 3]
  me0 := mem[pMidEP + 0]; me1 := mem[pMidEP + 1]
  me2 := mem[pMidEP + 2]; me3 := mem[pMidEP + 3]
  ml0 := mem[pMidLen + 0]; ml1 := mem[pMidLen + 1]
  ml2 := mem[pMidLen + 2]; ml3 := mem[pMidLen + 3]
  al0 := mem[pArcLens + 0]; al1 := mem[pArcLens + 1]
  al2 := mem[pArcLens + 2]; al3 := mem[pArcLens + 3]
  av0 := pArcBuf; ae0 := av0 + lenC + 1
  av1 := pArcBuf + s; ae1 := av1 + lenC + 1
  av2 := pArcBuf + 2 * s; ae2 := av2 + lenC + 1
  av3 := pArcBuf + 3 * s; ae3 := av3 + lenC + 1
  mem[pSegVP + 0] := mv0; mem[pSegVP + 1] := av2
  mem[pSegVP + 2] := mv3; mem[pSegVP + 3] := av1
  mem[pSegVP + 4] := mv1; mem[pSegVP + 5] := av0
  mem[pSegVP + 6] := mv2; mem[pSegVP + 7] := av3
  mem[pSegEP + 0] := me0; mem[pSegEP + 1] := ae2
  mem[pSegEP + 2] := me3; mem[pSegEP + 3] := ae1
  mem[pSegEP + 4] := me1; mem[pSegEP + 5] := ae0
  mem[pSegEP + 6] := me2; mem[pSegEP + 7] := ae3
  mem[pSegLen + 0] := ml0; mem[pSegLen + 1] := al2
  mem[pSegLen + 2] := ml3; mem[pSegLen + 3] := al1
  mem[pSegLen + 4] := ml1; mem[pSegLen + 5] := al0
  mem[pSegLen + 6] := ml2; mem[pSegLen + 7] := al3
  mem[pSegRev + 0] := 0; mem[pSegRev + 1] := 0
  mem[pSegRev + 2] := 1; mem[pSegRev + 3] := 0
  mem[pSegRev + 4] := 1; mem[pSegRev + 5] := 0
  mem[pSegRev + 6] := 0; mem[pSegRev + 7] := 0
  return 0
}

/-- Specification of `lhRunSphPackSegs`. -/
def lhRunSphPackSegsSpec (w : ℕ) : Spec LhRunSphPackSegsInput where
  pre := fun x args =>
    ⨆ (pMidVP : ℕ) (pMidEP : ℕ) (pMidLen : ℕ) (pArcLens : ℕ)
      (pSegVP : ℕ) (pSegEP : ℕ) (pSegLen : ℕ) (pSegRev : ℕ),
      ⌜args = [pMidVP, pMidEP, pMidLen, x.pArcBuf, x.lenC, pArcLens,
          pSegVP, pSegEP, pSegLen, pSegRev] ∧
        x.midVPtrs.length = 4 ∧ x.midEPtrs.length = 4 ∧
        x.midLens.length = 4 ∧ x.arcLens.length = 4 ∧
        pMidVP + 4 < 2 ^ w ∧ pMidEP + 4 < 2 ^ w ∧ pMidLen + 4 < 2 ^ w ∧ pArcLens + 4 < 2 ^ w ∧
        pSegVP + 8 < 2 ^ w ∧ pSegEP + 8 < 2 ^ w ∧ pSegLen + 8 < 2 ^ w ∧ pSegRev + 8 < 2 ^ w ∧
        x.pArcBuf + 4 * (2 * x.lenC + 1) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pMidVP x.midVPtrs * Assn.list pMidEP x.midEPtrs *
      Assn.list pMidLen x.midLens * Assn.list pArcLens x.arcLens *
      Assn.free pSegVP 8 * Assn.free pSegEP 8 * Assn.free pSegLen 8 * Assn.free pSegRev 8
  post := fun x args ret =>
    ⨆ (pMidVP : ℕ) (pMidEP : ℕ) (pMidLen : ℕ) (pArcLens : ℕ)
      (pSegVP : ℕ) (pSegEP : ℕ) (pSegLen : ℕ) (pSegRev : ℕ),
      ⌜args = [pMidVP, pMidEP, pMidLen, x.pArcBuf, x.lenC, pArcLens,
          pSegVP, pSegEP, pSegLen, pSegRev] ∧ ret = 0⌝ *
      Assn.list pMidVP x.midVPtrs * Assn.list pMidEP x.midEPtrs *
      Assn.list pMidLen x.midLens * Assn.list pArcLens x.arcLens *
      Assn.list pSegVP (lhRunSphSegVPtrs x.midVPtrs x.pArcBuf x.lenC) *
      Assn.list pSegEP (lhRunSphSegEPtrs x.midEPtrs x.pArcBuf x.lenC) *
      Assn.list pSegLen (lhRunSphSegLens x.midLens x.arcLens) *
      Assn.list pSegRev lhRunSphSegRevs

/-! ## 2. `lhRunSphOneCycle`: Build One Level Cycle `D_i` -/

/-- Input index for `lhRunSphOneCycle`. -/
structure LhRunSphOneCycleInput where
  C : Cycle
  N : ℕ
  rads : List Path
  radVPtrs : List ℕ
  radEPtrs : List ℕ
  bVals : List ℕ
  rails : List Path
  railVPtrs : List ℕ
  railEPtrs : List ℕ
  capD : ℕ
  capMid : ℕ

/-- Contact indices of the 8 radial paths on `ciVerts`. -/
def lhRunSphContactIdxs (N : ℕ) (ciVerts : List ℕ) (radVs : List (List ℕ)) : List ℕ :=
  radVs.map (lastIdxInMask (markListMask N ciVerts))

/-- Contact vertices of the 8 radial paths on `ciVerts`. -/
def lhRunSphContactVerts (N : ℕ) (ciVerts : List ℕ) (radVs : List (List ℕ)) : List ℕ :=
  radVs.map fun vs => vs.getD (lastIdxInMask (markListMask N ciVerts) vs) 0

/-- Construct the `LhRunSphFourMidsInput` induced by `x` and the contacts of `x.C`. -/
def lhRunSphOneMidsIn (x : LhRunSphOneCycleInput) : LhRunSphFourMidsInput where
  rads := x.rads
  radVPtrs := x.radVPtrs
  radEPtrs := x.radEPtrs
  idxs := lhRunSphContactIdxs x.N x.C.verts (x.rads.map Path.verts)
  bVals := x.bVals
  rails := x.rails
  railVPtrs := x.railVPtrs
  railEPtrs := x.railEPtrs
  cap := x.capMid

/-- The 8 unoriented segments `[mid0, arc2, mid3, arc1, mid1, arc0, mid2, arc3]` built by
`lhRunSphOneCycle`. -/
def lhRunSphOneSegs (x : LhRunSphOneCycleInput) : List Path :=
  let conts := lhRunSphContactVerts x.N x.C.verts (x.rads.map Path.verts)
  let ar := lhRunSphFourArcsOut x.C conts
  let mids := lhRunSphFourMidsOut (lhRunSphOneMidsIn x)
  [mids.getD 0 ⟨[], []⟩, ar.2.2.1, mids.getD 3 ⟨[], []⟩, ar.2.1,
   mids.getD 1 ⟨[], []⟩, ar.1, mids.getD 2 ⟨[], []⟩, ar.2.2.2]

/-- The level cycle produced by `lhRunSphOneCycle`, matching `lhLevelCycleDet`. -/
def lhRunSphOneCycleOut (x : LhRunSphOneCycleInput) : Cycle :=
  gluePathsToCycle (List.zipWith lhRunOrientPath (lhRunSphOneSegs x) lhRunSphSegRevs)

/-- Exact scratch words consumed by `lhRunSphOneCycle` at `pScratch`. -/
def lhRunSphOneCycleScratch (lenC capMid : ℕ) : ℕ :=
  70 + 4 * (2 * lenC + 1) + capMid

/-- Linear cost bound for `lhRunSphOneCycle`. -/
def lhRunSphOneCycleCost (x : LhRunSphOneCycleInput) : ℕ :=
  3700 * x.C.verts.length +
  120 * (x.rads.map Path.verts).flatten.length +
  300 * ((List.range 4).map (lhRunSphMidEdgeLen (lhRunSphOneMidsIn x))).sum +
  600 * x.C.verts.length + 14000

/-- Precondition bundle for `lhRunSphOneCycle`. -/
structure LhRunSphOneCycleValid (w : ℕ) (x : LhRunSphOneCycleInput)
    (pCV pCE pMask pRadVP pRadVL pRadEP pBVals pRailVP pRailEP pRailLen
     pOutV pOutE pScratch : ℕ) : Prop where
  hEL : x.C.edges.length = x.C.verts.length
  hCPos : 0 < x.C.verts.length
  hCVLt : ∀ v ∈ x.C.verts, v < x.N
  hR8 : x.rads.length = 8
  hRVP8 : x.radVPtrs.length = 8
  hREP8 : x.radEPtrs.length = 8
  hB8 : x.bVals.length = 8
  hM4 : x.rails.length = 4
  hMVP4 : x.railVPtrs.length = 4
  hMEP4 : x.railEPtrs.length = 4
  hRadPos : ∀ j < 8, 0 < (x.rads.getD j ⟨[], []⟩).verts.length
  hRadLt : ∀ j < 8, ∀ v ∈ (x.rads.getD j ⟨[], []⟩).verts, v < x.N
  hCMem : ∀ j < 8,
    (lhRunSphContactVerts x.N x.C.verts (x.rads.map Path.verts)).getD j 0 ∈ x.C.verts
  hAB : ∀ j < 8,
    (lhRunSphContactIdxs x.N x.C.verts (x.rads.map Path.verts)).getD j 0 ≤ x.bVals.getD j 0 ∧
    x.bVals.getD j 0 < (x.rads.getD j ⟨[], []⟩).verts.length ∧
    x.bVals.getD j 0 ≤ (x.rads.getD j ⟨[], []⟩).edges.length
  hRailEL : ∀ j < 4, (x.rails.getD j ⟨[], []⟩).edges.length + 1 =
    (x.rails.getD j ⟨[], []⟩).verts.length
  hCapMid : lhRunSphMidOff (lhRunSphOneMidsIn x) 4 ≤ x.capMid
  hCapD : ((lhRunSphOneSegs x).map fun P => P.edges.length).sum ≤ x.capD
  hpCV : pCV + x.C.verts.length < 2 ^ w
  hpCE : pCE + x.C.verts.length < 2 ^ w
  hpMask : pMask + x.N < 2 ^ w
  hpRadVP : pRadVP + 8 < 2 ^ w
  hpRadVL : pRadVL + 8 < 2 ^ w
  hpRadEP : pRadEP + 8 < 2 ^ w
  hpBVals : pBVals + 8 < 2 ^ w
  hpRailVP : pRailVP + 4 < 2 ^ w
  hpRailEP : pRailEP + 4 < 2 ^ w
  hpRailLen : pRailLen + 4 < 2 ^ w
  hRadVFit : ∀ j < 8, x.radVPtrs.getD j 0 + (x.rads.getD j ⟨[], []⟩).verts.length < 2 ^ w
  hRadEFit : ∀ j < 8, x.radEPtrs.getD j 0 + (x.rads.getD j ⟨[], []⟩).edges.length < 2 ^ w
  hRailVFit : ∀ j < 4, x.railVPtrs.getD j 0 + (x.rails.getD j ⟨[], []⟩).verts.length < 2 ^ w
  hRailEFit : ∀ j < 4, x.railEPtrs.getD j 0 + (x.rails.getD j ⟨[], []⟩).edges.length < 2 ^ w
  hpOutV : pOutV + x.capD < 2 ^ w
  hpOutE : pOutE + x.capD < 2 ^ w
  hpScratch : pScratch + lhRunSphOneCycleScratch x.C.verts.length x.capMid < 2 ^ w
  hw2L : 2 * x.C.verts.length + 2 < 2 ^ w
  hNlt : x.N < 2 ^ w

/-- Build one level cycle `D_i` into `(pOutV, pOutE)`, returning `D_i.edges.length`. -/
wram_def lhRunSphOneCycle (contactsP fourArcsP fourMidsP packSegsP splice8P : ℕ)
    (pCV, pCE, lenC, pMask, N, pRadVP, pRadVL, pRadEP, pBVals,
     pRailVP, pRailEP, pRailLen, pOutV, pOutE, pScratch) {
  pIdx := pScratch
  pCont := pScratch + 8
  pAv := pScratch + 16
  pArcLens := pScratch + 22
  pMidVP := pScratch + 26
  pMidEP := pScratch + 30
  pMidLen := pScratch + 34
  pSegVP := pScratch + 38
  pSegEP := pScratch + 46
  pSegLen := pScratch + 54
  pSegRev := pScratch + 62
  pArcBuf := pScratch + 70
  pMidBuf := pArcBuf + 4 * (2 * lenC + 1)
  d0 := contactsP(pCV, lenC, pMask, N, pRadVP, pRadVL, pIdx, pCont)
  d1 := fourArcsP(pCV, pCE, lenC, pCont, pAv, pArcBuf, pArcLens)
  d2 := fourMidsP(pRadVP, pRadEP, pIdx, pBVals, pRailVP, pRailEP, pRailLen,
    pMidBuf, pMidVP, pMidEP, pMidLen)
  d3 := packSegsP(pMidVP, pMidEP, pMidLen, pArcBuf, lenC, pArcLens,
    pSegVP, pSegEP, pSegLen, pSegRev)
  lenD := splice8P(pSegVP, pSegEP, pSegLen, pSegRev, pOutV, pOutE)
  return lenD
}

/-- Specification of `lhRunSphOneCycle`. -/
def lhRunSphOneCycleSpec (w : ℕ) : Spec LhRunSphOneCycleInput where
  pre := fun x args =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pMask : ℕ) (pRadVP : ℕ) (pRadVL : ℕ) (pRadEP : ℕ)
      (pBVals : ℕ) (pRailVP : ℕ) (pRailEP : ℕ) (pRailLen : ℕ)
      (pOutV : ℕ) (pOutE : ℕ) (pScratch : ℕ),
      ⌜args = [pCV, pCE, x.C.verts.length, pMask, x.N, pRadVP, pRadVL, pRadEP, pBVals,
          pRailVP, pRailEP, pRailLen, pOutV, pOutE, pScratch] ∧
        LhRunSphOneCycleValid w x pCV pCE pMask pRadVP pRadVL pRadEP pBVals
          pRailVP pRailEP pRailLen pOutV pOutE pScratch⌝ *
      Assn.list pCV x.C.verts * Assn.list pCE x.C.edges *
      Assn.free pMask x.N *
      Assn.list pRadVP x.radVPtrs *
      Assn.list pRadVL ((x.rads.map Path.verts).map List.length) *
      Assn.list pRadEP x.radEPtrs *
      Assn.list pBVals x.bVals *
      lhRunListArrAssn x.radVPtrs (x.rads.map Path.verts) *
      lhRunListArrAssn x.radEPtrs (x.rads.map Path.edges) *
      Assn.list pRailVP x.railVPtrs *
      Assn.list pRailEP x.railEPtrs *
      Assn.list pRailLen (x.rails.map fun P => P.edges.length) *
      lhRunListArrAssn x.railVPtrs (x.rails.map Path.verts) *
      lhRunListArrAssn x.railEPtrs (x.rails.map Path.edges) *
      Assn.free pOutV x.capD * Assn.free pOutE x.capD *
      Assn.free pScratch (lhRunSphOneCycleScratch x.C.verts.length x.capMid)
  post := fun x args ret =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pMask : ℕ) (pRadVP : ℕ) (pRadVL : ℕ) (pRadEP : ℕ)
      (pBVals : ℕ) (pRailVP : ℕ) (pRailEP : ℕ) (pRailLen : ℕ)
      (pOutV : ℕ) (pOutE : ℕ) (pScratch : ℕ),
      let D := lhRunSphOneCycleOut x
      ⌜args = [pCV, pCE, x.C.verts.length, pMask, x.N, pRadVP, pRadVL, pRadEP, pBVals,
          pRailVP, pRailEP, pRailLen, pOutV, pOutE, pScratch] ∧
        ret = D.edges.length ∧ D.verts.length = D.edges.length ∧ D.verts.length ≤ x.capD⌝ *
      Assn.list pCV x.C.verts * Assn.list pCE x.C.edges *
      Assn.free pMask x.N *
      Assn.list pRadVP x.radVPtrs *
      Assn.list pRadVL ((x.rads.map Path.verts).map List.length) *
      Assn.list pRadEP x.radEPtrs *
      Assn.list pBVals x.bVals *
      lhRunListArrAssn x.radVPtrs (x.rads.map Path.verts) *
      lhRunListArrAssn x.radEPtrs (x.rads.map Path.edges) *
      Assn.list pRailVP x.railVPtrs *
      Assn.list pRailEP x.railEPtrs *
      Assn.list pRailLen (x.rails.map fun P => P.edges.length) *
      lhRunListArrAssn x.railVPtrs (x.rails.map Path.verts) *
      lhRunListArrAssn x.railEPtrs (x.rails.map Path.edges) *
      Assn.list pOutV D.verts * Assn.free (pOutV + D.verts.length) (x.capD - D.verts.length) *
      Assn.list pOutE D.edges * Assn.free (pOutE + D.edges.length) (x.capD - D.edges.length) *
      Assn.block pScratch (lhRunSphOneCycleScratch x.C.verts.length x.capMid)

end

/-! ## 3. Pure Bridge to `lhLevelCycleDet` and Proof of `lhRunSphPackSegs` -/

/-- When `x.rads`, `x.bVals`, `x.rails` are populated with the 8 radial paths, 8 restriction
indices, and 4 paths of level `i`, `lhRunSphOneCycleOut x` equals `lhLevelCycleDet` verbatim. -/
public theorem lhRunSphOneCycleOut_eq_lhLevelCycleDet (N n : ℕ)
    (radX radY : Fin 2 → ℕ → Path) (bx by_ : Fin 2 → ℕ → ℕ) (rail : Fin 2 → ℕ → Path)
    (Ci : Cycle) (i : ℕ) (radVPtrs radEPtrs railVPtrs railEPtrs : List ℕ) (capD capMid : ℕ) :
    let a := 2 + i; let b := 8 * n - 3 - i
    let x : LhRunSphOneCycleInput :=
      { C := Ci, N := N
        rads := [radX 0 a, radX 0 b, radX 1 a, radX 1 b,
                 radY 0 a, radY 0 b, radY 1 a, radY 1 b]
        radVPtrs := radVPtrs, radEPtrs := radEPtrs
        bVals := [bx 0 a, bx 0 b, bx 1 a, bx 1 b, by_ 0 a, by_ 0 b, by_ 1 a, by_ 1 b]
        rails := [rail 0 a, rail 0 b, rail 1 a, rail 1 b]
        railVPtrs := railVPtrs, railEPtrs := railEPtrs, capD := capD, capMid := capMid }
    lhRunSphOneCycleOut x = lhLevelCycleDet N n radX radY bx by_ rail Ci i := by
  rfl

set_option maxHeartbeats 800000 in
/-- Verification of `lhRunSphPackSegs`. -/
public theorem lhRunSphPackSegs_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hfn : p.procs[fn]? = some lhRunSphPackSegs) :
    Meets w p fn ((lhRunSphPackSegsSpec w).withCost fun _ _ => lhRunSphPackSegsCost) := by
  sep_enter x with hMV4 hME4 hML4 hAL4 hpMV hpME hpML hpAL hpSV hpSE hpSL hpSR hpBuf hw1
  rcases x with ⟨midVPtrs, midEPtrs, midLens, arcLens, pArcBuf, lenC⟩
  dsimp only [lhRunSphPackSegsCost] at *
  sep_apply (show Assn.free pSegVP 8 = Assn.list pSegVP (List.replicate 8 0) by rfl)
  sep_apply (show Assn.free pSegEP 8 = Assn.list pSegEP (List.replicate 8 0) by rfl)
  sep_apply (show Assn.free pSegLen 8 = Assn.list pSegLen (List.replicate 8 0) by rfl)
  sep_apply (show Assn.free pSegRev 8 = Assn.list pSegRev (List.replicate 8 0) by rfl)
  iterate 57 sep_step
  subst_vars
  have hg4 : ∀ (xs : List ℕ) (h4 : xs.length = 4) (j : ℕ) (hj : j < 4),
      xs[j]'(by wr_omega) = xs.getD j 0 := fun xs h4 j hj =>
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hSV : ((((((((List.replicate 8 0).set 0 (midVPtrs[0]'(by wr_omega))).set 1
      (pArcBuf + 2 * (2 * lenC + 1))).set 2 (midVPtrs[3]'(by wr_omega))).set 3
      (pArcBuf + (2 * lenC + 1))).set 4 (midVPtrs[1]'(by wr_omega))).set 5 pArcBuf).set 6
      (midVPtrs[2]'(by wr_omega))).set 7 (pArcBuf + 3 * (2 * lenC + 1)) =
      lhRunSphSegVPtrs midVPtrs pArcBuf lenC := by
    simp only [hg4 midVPtrs hMV4 0 (by wr_omega), hg4 midVPtrs hMV4 1 (by wr_omega),
      hg4 midVPtrs hMV4 2 (by wr_omega), hg4 midVPtrs hMV4 3 (by wr_omega)]
    rfl
  have hSE : ((((((((List.replicate 8 0).set 0 (midEPtrs[0]'(by wr_omega))).set 1
      (pArcBuf + 2 * (2 * lenC + 1) + lenC + 1)).set 2 (midEPtrs[3]'(by wr_omega))).set 3
      (pArcBuf + (2 * lenC + 1) + lenC + 1)).set 4 (midEPtrs[1]'(by wr_omega))).set 5
      (pArcBuf + lenC + 1)).set 6 (midEPtrs[2]'(by wr_omega))).set 7
      (pArcBuf + 3 * (2 * lenC + 1) + lenC + 1) =
      lhRunSphSegEPtrs midEPtrs pArcBuf lenC := by
    simp only [hg4 midEPtrs hME4 0 (by wr_omega), hg4 midEPtrs hME4 1 (by wr_omega),
      hg4 midEPtrs hME4 2 (by wr_omega), hg4 midEPtrs hME4 3 (by wr_omega)]
    rfl
  have hSL : ((((((((List.replicate 8 0).set 0 (midLens[0]'(by wr_omega))).set 1
      (arcLens[2]'(by wr_omega))).set 2 (midLens[3]'(by wr_omega))).set 3
      (arcLens[1]'(by wr_omega))).set 4 (midLens[1]'(by wr_omega))).set 5
      (arcLens[0]'(by wr_omega))).set 6 (midLens[2]'(by wr_omega))).set 7
      (arcLens[3]'(by wr_omega)) = lhRunSphSegLens midLens arcLens := by
    simp only [hg4 midLens hML4 0 (by wr_omega), hg4 midLens hML4 1 (by wr_omega),
      hg4 midLens hML4 2 (by wr_omega), hg4 midLens hML4 3 (by wr_omega),
      hg4 arcLens hAL4 0 (by wr_omega), hg4 arcLens hAL4 1 (by wr_omega),
      hg4 arcLens hAL4 2 (by wr_omega), hg4 arcLens hAL4 3 (by wr_omega)]
    rfl
  have hSR : ((((((((List.replicate 8 0).set 0 0).set 1 0).set 2 1).set 3 0).set 4 1).set 5 0).set 6
      0).set 7 0 = lhRunSphSegRevs := rfl
  sep_apply (show Assn.list pSegVP _ = Assn.list pSegVP (lhRunSphSegVPtrs midVPtrs pArcBuf lenC) by
    rw [hSV])
  sep_apply (show Assn.list pSegEP _ = Assn.list pSegEP (lhRunSphSegEPtrs midEPtrs pArcBuf lenC) by
    rw [hSE])
  sep_apply (show Assn.list pSegLen _ = Assn.list pSegLen (lhRunSphSegLens midLens arcLens) by
    rw [hSL])
  sep_apply (show Assn.list pSegRev _ = Assn.list pSegRev lhRunSphSegRevs by rw [hSR])
  sep_step

/-! ## 4. Helpers and Proof of `lhRunSphOneCycle` -/

private lemma lhRunSph_free_split_one (pScratch lenC capMid : ℕ) :
    Assn.free pScratch (lhRunSphOneCycleScratch lenC capMid) =
      Assn.free pScratch 8 * Assn.free (pScratch + 8) 8 *
      Assn.free (pScratch + 16) 6 * Assn.free (pScratch + 22) 4 *
      Assn.free (pScratch + 26) 4 * Assn.free (pScratch + 30) 4 *
      Assn.free (pScratch + 34) 4 * Assn.free (pScratch + 38) 8 *
      Assn.free (pScratch + 46) 8 * Assn.free (pScratch + 54) 8 *
      Assn.free (pScratch + 62) 8 *
      Assn.free (pScratch + 70) (4 * (2 * lenC + 1)) *
      Assn.free (pScratch + 70 + 4 * (2 * lenC + 1)) capMid := by
  symm
  unfold lhRunSphOneCycleScratch
  have h1 : ∀ a b c : ℕ, Assn.free a b * Assn.free (a + b) c = Assn.free a (b + c) :=
    fun a b c => (lhRunSph_free_peel a b c).symm
  rw [show pScratch + 70 + 4 * (2 * lenC + 1) = (pScratch + 70) + 4 * (2 * lenC + 1) from rfl]
  simp only [mul_assoc]
  rw [h1 (pScratch + 70) (4 * (2 * lenC + 1)) capMid,
    show pScratch + 70 = pScratch + 62 + 8 by wr_omega, h1,
    show pScratch + 62 = pScratch + 54 + 8 by wr_omega, h1,
    show pScratch + 54 = pScratch + 46 + 8 by wr_omega, h1,
    show pScratch + 46 = pScratch + 38 + 8 by wr_omega, h1,
    show pScratch + 38 = pScratch + 34 + 4 by wr_omega, h1,
    show pScratch + 34 = pScratch + 30 + 4 by wr_omega, h1,
    show pScratch + 30 = pScratch + 26 + 4 by wr_omega, h1,
    show pScratch + 26 = pScratch + 22 + 4 by wr_omega, h1,
    show pScratch + 22 = pScratch + 16 + 6 by wr_omega, h1,
    show pScratch + 16 = pScratch + 8 + 8 by wr_omega, h1,
    h1 pScratch 8]
  congr 1; wr_omega

private lemma lhRunSph_block_glue_one (pScratch lenC capMid : ℕ) :
    Assn.block pScratch 8 * Assn.block (pScratch + 8) 8 *
      Assn.block (pScratch + 16) 6 * Assn.block (pScratch + 22) 4 *
      Assn.block (pScratch + 26) 4 * Assn.block (pScratch + 30) 4 *
      Assn.block (pScratch + 34) 4 * Assn.block (pScratch + 38) 8 *
      Assn.block (pScratch + 46) 8 * Assn.block (pScratch + 54) 8 *
      Assn.block (pScratch + 62) 8 *
      Assn.block (pScratch + 70) (4 * (2 * lenC + 1)) *
      Assn.block (pScratch + 70 + 4 * (2 * lenC + 1)) capMid =
    Assn.block pScratch (lhRunSphOneCycleScratch lenC capMid) := by
  unfold lhRunSphOneCycleScratch
  have h1 : ∀ a b c : ℕ, Assn.block a b * Assn.block (a + b) c = Assn.block a (b + c) :=
    fun a b c => (Assn.block_add a b c).symm
  rw [show pScratch + 70 + 4 * (2 * lenC + 1) = (pScratch + 70) + 4 * (2 * lenC + 1) from rfl]
  simp only [mul_assoc]
  rw [h1 (pScratch + 70) (4 * (2 * lenC + 1)) capMid,
    show pScratch + 70 = pScratch + 62 + 8 by wr_omega, h1,
    show pScratch + 62 = pScratch + 54 + 8 by wr_omega, h1,
    show pScratch + 54 = pScratch + 46 + 8 by wr_omega, h1,
    show pScratch + 46 = pScratch + 38 + 8 by wr_omega, h1,
    show pScratch + 38 = pScratch + 34 + 4 by wr_omega, h1,
    show pScratch + 34 = pScratch + 30 + 4 by wr_omega, h1,
    show pScratch + 30 = pScratch + 26 + 4 by wr_omega, h1,
    show pScratch + 26 = pScratch + 22 + 4 by wr_omega, h1,
    show pScratch + 22 = pScratch + 16 + 6 by wr_omega, h1,
    show pScratch + 16 = pScratch + 8 + 8 by wr_omega, h1,
    h1 pScratch 8]
  congr 1; wr_omega

private lemma lhRunSph_reorder8 (midVPtrs midEPtrs : List ℕ) (mids : List Path)
    (pArcBuf lenC : ℕ) (ar : Path × Path × Path × Path)
    (hMV4 : midVPtrs.length = 4) (hME4 : midEPtrs.length = 4) (hM4 : mids.length = 4) :
    let segs := [mids.getD 0 ⟨[], []⟩, ar.2.2.1, mids.getD 3 ⟨[], []⟩, ar.2.1,
                 mids.getD 1 ⟨[], []⟩, ar.1, mids.getD 2 ⟨[], []⟩, ar.2.2.2]
    let s := 2 * lenC + 1
    let arcPad :=
      Assn.block (pArcBuf + ar.1.verts.length) (lenC + 1 - ar.1.verts.length) *
      Assn.block (pArcBuf + lenC + 1 + ar.1.edges.length) (lenC - ar.1.edges.length) *
      Assn.block (pArcBuf + s + ar.2.1.verts.length) (lenC + 1 - ar.2.1.verts.length) *
      Assn.block (pArcBuf + s + lenC + 1 + ar.2.1.edges.length) (lenC - ar.2.1.edges.length) *
      Assn.block (pArcBuf + 2 * s + ar.2.2.1.verts.length) (lenC + 1 - ar.2.2.1.verts.length) *
      Assn.block (pArcBuf + 2 * s + lenC + 1 + ar.2.2.1.edges.length) (lenC - ar.2.2.1.edges.length) *
      Assn.block (pArcBuf + 3 * s + ar.2.2.2.verts.length) (lenC + 1 - ar.2.2.2.verts.length) *
      Assn.block (pArcBuf + 3 * s + lenC + 1 + ar.2.2.2.edges.length) (lenC - ar.2.2.2.edges.length)
    lhRunSphFourArcsAssn pArcBuf lenC ar *
      lhRunListArrAssn midVPtrs (mids.map Path.verts) *
      lhRunListArrAssn midEPtrs (mids.map Path.edges) =
    lhRunListArrAssn (lhRunSphSegVPtrs midVPtrs pArcBuf lenC) (segs.map Path.verts) *
      lhRunListArrAssn (lhRunSphSegEPtrs midEPtrs pArcBuf lenC) (segs.map Path.edges) *
      arcPad := by
  rcases midVPtrs with _ | ⟨mv0, _ | ⟨mv1, _ | ⟨mv2, _ | ⟨mv3, _ | _⟩⟩⟩⟩ <;> (try simp at hMV4)
  rcases midEPtrs with _ | ⟨me0, _ | ⟨me1, _ | ⟨me2, _ | ⟨me3, _ | _⟩⟩⟩⟩ <;> (try simp at hME4)
  rcases mids with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | _⟩⟩⟩⟩ <;> (try simp at hM4)
  have hemp : Assn.emp = (1 : Assn) := rfl
  dsimp only [lhRunSphFourArcsAssn, lhRunSphArcSlotAssn, lhRunSphSegVPtrs, lhRunSphSegEPtrs,
    lhRunListArrAssn, List.map, List.getD]
  simp only [hemp, mul_one]
  ac_rfl

private lemma lhRunSphOneCycle_pack_scratch (pScratch L capMid : ℕ)
    (l0 l1 l3 l4 l5 l6 l7 l8 l9 l10 : List ℕ)
    (h0 : l0.length = 8) (h1 : l1.length = 8) (h3 : l3.length = 4)
    (h4 : l4.length = 4) (h5 : l5.length = 4) (h6 : l6.length = 4)
    (h7 : l7.length = 8) (h8 : l8.length = 8) (h9 : l9.length = 8) (h10 : l10.length = 8) :
    Assn.list pScratch l0 * Assn.list (pScratch + 8) l1 * Assn.block (pScratch + 16) 6 *
      Assn.list (pScratch + 22) l3 * Assn.list (pScratch + 26) l4 * Assn.list (pScratch + 30) l5 *
      Assn.list (pScratch + 34) l6 * Assn.list (pScratch + 38) l7 * Assn.list (pScratch + 46) l8 *
      Assn.list (pScratch + 54) l9 * Assn.list (pScratch + 62) l10 *
      Assn.block (pScratch + 70) (4 * (2 * L + 1)) *
      Assn.block (pScratch + 70 + 4 * (2 * L + 1)) capMid ≤
    Assn.block pScratch (70 + 4 * (2 * L + 1) + capMid) := by
  calc _ ≤ Assn.block pScratch 8 * Assn.block (pScratch + 8) 8 * Assn.block (pScratch + 16) 6 *
            Assn.block (pScratch + 22) 4 * Assn.block (pScratch + 26) 4 * Assn.block (pScratch + 30) 4 *
            Assn.block (pScratch + 34) 4 * Assn.block (pScratch + 38) 8 * Assn.block (pScratch + 46) 8 *
            Assn.block (pScratch + 54) 8 * Assn.block (pScratch + 62) 8 *
            Assn.block (pScratch + 70) (4 * (2 * L + 1)) *
            Assn.block (pScratch + 70 + 4 * (2 * L + 1)) capMid :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
          (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
            (mul_le_mul' (Assn.list_le_block h0) (Assn.list_le_block h1)) le_rfl)
            (Assn.list_le_block h3)) (Assn.list_le_block h4)) (Assn.list_le_block h5))
            (Assn.list_le_block h6)) (Assn.list_le_block h7)) (Assn.list_le_block h8))
            (Assn.list_le_block h9)) (Assn.list_le_block h10)) le_rfl) le_rfl
    _ = Assn.block pScratch (70 + 4 * (2 * L + 1) + capMid) :=
        lhRunSph_block_glue_one pScratch L capMid

section OneCycleProof

attribute [local irreducible] lcCycleArcAvoiding lcMidPath gluePathsToCycle
  lhRunSphFourArcsOut lhRunSphFourMidsOut

set_option maxHeartbeats 1200000 in
/-- Verification of `lhRunSphOneCycle`. -/
public theorem lhRunSphOneCycle_meets {w : ℕ} {p : Program}
    {fn contactsP fourArcsP fourMidsP packSegsP splice8P : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphOneCycle contactsP fourArcsP fourMidsP packSegsP splice8P))
    (hCont : Meets w p contactsP ((lhRunSphContactsSpec w).withCost fun x _ =>
      lhRunSphContactsCost x.ciVerts.length x.radVs.flatten.length))
    (hArcs : Meets w p fourArcsP ((lhRunSphFourArcsSpec w).withCost fun x _ =>
      lhRunSphFourArcsCost x.C.verts.length))
    (hMids : Meets w p fourMidsP ((lhRunSphFourMidsSpec w).withCost fun x _ =>
      lhRunSphFourMidsCost x))
    (hPack : Meets w p packSegsP ((lhRunSphPackSegsSpec w).withCost fun _ _ =>
      lhRunSphPackSegsCost))
    (hSpl : Meets w p splice8P ((lhRunSplice8Spec w).withCost fun x _ =>
      lhRunSplice8Cost (x.segs.map fun P => P.edges.length).sum)) :
    Meets w p fn ((lhRunSphOneCycleSpec w).withCost fun x _ => lhRunSphOneCycleCost x) := by
  sep_enter x with hVal
  obtain ⟨hEL, hCPos, hCVLt, hR8, hRVP8, hREP8, hB8, hM4, hMVP4, hMEP4,
    hRadPos, hRadLt, hCMem, hAB, hRailEL, hCapMid, hCapD,
    hpCV, hpCE, hpMask, hpRadVP, hpRadVL, hpRadEP, hpBVals, hpRailVP, hpRailEP, hpRailLen,
    hRadVFit, hRadEFit, hRailVFit, hRailEFit, hpOutV, hpOutE, hpScratch, hw2L, hNlt⟩ := hVal
  dsimp only [lhRunSphOneCycleCost, lhRunSphOneCycleScratch] at *
  wr_set L := x.C.verts.length
  wr_set s := 2 * L + 1
  sep_apply (show Assn.free pScratch (70 + 4 * (2 * L + 1) + x.capMid) =
      Assn.free pScratch (lhRunSphOneCycleScratch L x.capMid) from rfl)
  sep_apply lhRunSph_free_split_one pScratch L x.capMid
  sep_apply (show Assn.free pMask x.N = Assn.list pMask (List.replicate x.N 0) by rfl)
  iterate 13 sep_step
  subst_vars
  -- Call 1: contactsP
  let contIn : LhRunSphContactsInput := ⟨x.C.verts, x.N, x.rads.map Path.verts, x.radVPtrs⟩
  have hRadGet : ∀ j < 8, (x.rads.map Path.verts).getD j [] = (x.rads.getD j ⟨[], []⟩).verts :=
    fun j hj => by
      rw [List.getD_eq_getElem _ _ (by simp [hR8]; wr_omega),
        List.getD_eq_getElem _ _ (by wr_omega : j < x.rads.length), List.getElem_map]
  have hContVal : LhRunSphContactsValid w contIn pCV pMask pRadVP pRadVL pScratch (pScratch + 8) :=
    { hR8 := by simp [contIn, hR8]
      hRP8 := hRVP8
      hCiLt := hCVLt
      hRPos := fun j hj => by dsimp only [contIn]; rw [hRadGet j hj]; exact hRadPos j hj
      hRadLt := fun j hj v hv => by
        dsimp only [contIn] at hv; rw [hRadGet j hj] at hv; exact hRadLt j hj v hv
      hpCV := hpCV, hpMask := hpMask, hpRadVP := hpRadVP, hpRadVL := hpRadVL
      hRadFit := fun j hj => by dsimp only [contIn]; rw [hRadGet j hj]; exact hRadVFit j hj
      hpOutIdx := by wr_omega, hpOutVert := by wr_omega, hw2 := by wr_omega }
  sep_step from contIn
  -- Call 2: fourArcsP
  let conts := lhRunSphContactVerts x.N x.C.verts (x.rads.map Path.verts)
  let arcsIn : LhRunSphFourArcsInput := ⟨x.C, conts⟩
  have hArcsVal : LhRunSphFourArcsValid w arcsIn pCV pCE (pScratch + 8) (pScratch + 16)
      (pScratch + 70) (pScratch + 22) :=
    { hEL := hEL, hPos := hCPos
      hC8 := by simp [arcsIn, conts, lhRunSphContactVerts, hR8]
      hCMem := hCMem
      hCLt := fun j hj => lt_trans (hCVLt _ (hCMem j hj)) hNlt
      hpCV := hpCV, hpCE := hpCE, hpCont := by wr_omega, hpAv := by wr_omega
      hpArcBuf := by dsimp only [arcsIn, L] at *; wr_omega
      hpLens := by wr_omega, hw2L := hw2L }
  sep_step from arcsIn
  let ar := lhRunSphFourArcsOut x.C conts
  have hAr1V : ar.1.edges.length + 1 = ar.1.verts.length := by assumption
  have hAr1E : ar.1.edges.length ≤ L := by assumption
  have hAr2V : ar.2.1.edges.length + 1 = ar.2.1.verts.length := by assumption
  have hAr2E : ar.2.1.edges.length ≤ L := by assumption
  have hAr3V : ar.2.2.1.edges.length + 1 = ar.2.2.1.verts.length := by assumption
  have hAr3E : ar.2.2.1.edges.length ≤ L := by assumption
  have hAr4V : ar.2.2.2.edges.length + 1 = ar.2.2.2.verts.length := by assumption
  have hAr4E : ar.2.2.2.edges.length ≤ L := by assumption
  -- Call 3: fourMidsP
  let midsIn := lhRunSphOneMidsIn x
  have hMidsVal : LhRunSphFourMidsValid w midsIn pRadVP pRadEP pScratch pBVals
      pRailVP pRailEP pRailLen (pScratch + 70 + 4 * s) (pScratch + 26)
      (pScratch + 30) (pScratch + 34) :=
    { hR8 := hR8, hRVP8 := hRVP8, hREP8 := hREP8
      hI8 := by simp [midsIn, lhRunSphOneMidsIn, lhRunSphContactIdxs, hR8]
      hB8 := hB8, hM4 := hM4, hMVP4 := hMVP4, hMEP4 := hMEP4
      hAB := hAB, hRailEL := hRailEL, hCap := hCapMid
      hpRadVP := hpRadVP, hpRadEP := hpRadEP, hpIdx := by wr_omega, hpBVals := hpBVals
      hpRailVP := hpRailVP, hpRailEP := hpRailEP, hpRailLen := hpRailLen
      hRadVFit := hRadVFit, hRadEFit := hRadEFit, hRailVFit := hRailVFit, hRailEFit := hRailEFit
      hpBuf := by dsimp only [midsIn, lhRunSphOneMidsIn, s, L] at *; wr_omega
      hpMidVP := by wr_omega, hpMidEP := by wr_omega, hpMidLen := by wr_omega
      hw1 := by wr_omega }
  sep_apply (show Assn.free (pScratch + 70 + 4 * (2 * L + 1)) x.capMid =
      Assn.free (pScratch + 70 + 4 * (2 * L + 1)) midsIn.cap from rfl)
  sep_apply (show
      lhRunListArrAssn contIn.radVPtrs contIn.radVs *
      lhRunListArrAssn x.radEPtrs (x.rads.map Path.edges) *
      lhRunListArrAssn x.railVPtrs (x.rails.map Path.verts) *
      lhRunListArrAssn x.railEPtrs (x.rails.map Path.edges) =
      lhRunListArrAssn midsIn.radVPtrs (midsIn.rads.map Path.verts) *
      lhRunListArrAssn midsIn.radEPtrs (midsIn.rads.map Path.edges) *
      lhRunListArrAssn midsIn.railVPtrs (midsIn.rails.map Path.verts) *
      lhRunListArrAssn midsIn.railEPtrs (midsIn.rails.map Path.edges) from rfl)
  sep_step from midsIn
  -- Call 4: packSegsP
  let mids := lhRunSphFourMidsOut midsIn
  let pMidBuf := pScratch + 70 + 4 * s
  let midVPtrs := lhRunSphMidVPtrs midsIn pMidBuf
  let midEPtrs := lhRunSphMidEPtrs midsIn pMidBuf
  let midLens := mids.map fun P => P.edges.length
  let arcLens := [ar.1.edges.length, ar.2.1.edges.length, ar.2.2.1.edges.length, ar.2.2.2.edges.length]
  let packIn : LhRunSphPackSegsInput := ⟨midVPtrs, midEPtrs, midLens, arcLens, pScratch + 70, L⟩
  have hMV4 : midVPtrs.length = 4 := by simp [midVPtrs, lhRunSphMidVPtrs]
  have hME4 : midEPtrs.length = 4 := by simp [midEPtrs, lhRunSphMidEPtrs]
  have hML4 : midLens.length = 4 := by dsimp only [midLens, mids]; unfold lhRunSphFourMidsOut; simp
  have hAL4 : arcLens.length = 4 := rfl
  sep_step from packIn
  -- Call 5: splice8P
  let segs := lhRunSphOneSegs x
  let segVPtrs := lhRunSphSegVPtrs midVPtrs (pScratch + 70) L
  let segEPtrs := lhRunSphSegEPtrs midEPtrs (pScratch + 70) L
  have hSegLenEq : lhRunSphSegLens midLens arcLens = segs.map fun P => P.edges.length := by
    dsimp only [lhRunSphSegLens, segs, lhRunSphOneSegs, midLens, arcLens, mids, midsIn, ar, conts]
    have h4 : (lhRunSphFourMidsOut (lhRunSphOneMidsIn x)).length = 4 := by
      unfold lhRunSphFourMidsOut; simp
    rcases hml : lhRunSphFourMidsOut (lhRunSphOneMidsIn x) with
      _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | _⟩⟩⟩⟩ <;> (try simp [hml] at h4)
    rfl
  sep_apply (show Assn.list (pScratch + 54) (lhRunSphSegLens midLens arcLens) =
      Assn.list (pScratch + 54) (segs.map fun P => P.edges.length) by rw [hSegLenEq])
  let splIn : LhRunSplice8Input := ⟨segs, lhRunSphSegRevs, segVPtrs, segEPtrs, x.capD⟩
  have hReord :
      lhRunSphFourArcsAssn (pScratch + 70) L ar *
      lhRunListArrAssn midVPtrs (mids.map Path.verts) *
      lhRunListArrAssn midEPtrs (mids.map Path.edges) =
      lhRunListArrAssn splIn.segVPtrs (splIn.segs.map Path.verts) *
      lhRunListArrAssn splIn.segEPtrs (splIn.segs.map Path.edges) *
      (Assn.block (pScratch + 70 + ar.1.verts.length) (L + 1 - ar.1.verts.length) *
       Assn.block (pScratch + 70 + L + 1 + ar.1.edges.length) (L - ar.1.edges.length) *
       Assn.block (pScratch + 70 + s + ar.2.1.verts.length) (L + 1 - ar.2.1.verts.length) *
       Assn.block (pScratch + 70 + s + L + 1 + ar.2.1.edges.length) (L - ar.2.1.edges.length) *
       Assn.block (pScratch + 70 + 2 * s + ar.2.2.1.verts.length) (L + 1 - ar.2.2.1.verts.length) *
       Assn.block (pScratch + 70 + 2 * s + L + 1 + ar.2.2.1.edges.length) (L - ar.2.2.1.edges.length) *
       Assn.block (pScratch + 70 + 3 * s + ar.2.2.2.verts.length) (L + 1 - ar.2.2.2.verts.length) *
       Assn.block (pScratch + 70 + 3 * s + L + 1 + ar.2.2.2.edges.length) (L - ar.2.2.2.edges.length)) :=
    lhRunSph_reorder8 midVPtrs midEPtrs mids (pScratch + 70) L ar
      hMV4 hME4 (by dsimp only [mids]; unfold lhRunSphFourMidsOut; simp)
  sep_apply hReord
  have hSplVal : LhRunSplice8Valid w splIn (pScratch + 38) (pScratch + 46) (pScratch + 54)
      (pScratch + 62) pOutV pOutE := by
    have hMLens : ∀ k < 4, (mids.getD k ⟨[], []⟩).edges.length = lhRunSphMidEdgeLen midsIn k ∧
        (mids.getD k ⟨[], []⟩).edges.length + 1 = (mids.getD k ⟨[], []⟩).verts.length := by
      assumption
    have hOffLe : ∀ k ≤ 4, lhRunSphMidOff midsIn k ≤ x.capMid := fun k hk => by
      have h1 : ∀ a b, a ≤ b → lhRunSphMidOff midsIn a ≤ lhRunSphMidOff midsIn b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ih => simp only [lhRunSphMidOff, List.range_succ, List.map_append,
            List.map_singleton, List.sum_append, List.sum_singleton] at ih ⊢; wr_omega
      exact le_trans (h1 k 4 hk) hCapMid
    have hMidFit : ∀ k < 4,
        midVPtrs.getD k 0 + (mids.getD k ⟨[], []⟩).verts.length < 2 ^ w ∧
        midEPtrs.getD k 0 + (mids.getD k ⟨[], []⟩).edges.length < 2 ^ w := by
      intro k hk
      have hL := hMLens k hk
      have hVPk : midVPtrs.getD k 0 = pMidBuf + lhRunSphMidOff midsIn k := by
        rw [List.getD_eq_getElem _ _ (by simp [midVPtrs, lhRunSphMidVPtrs]; wr_omega)]
        simp [midVPtrs, lhRunSphMidVPtrs]
      have hEPk : midEPtrs.getD k 0 =
          pMidBuf + lhRunSphMidOff midsIn k + lhRunSphMidEdgeLen midsIn k + 1 := by
        rw [List.getD_eq_getElem _ _ (by simp [midEPtrs, lhRunSphMidEPtrs]; wr_omega)]
        simp [midEPtrs, lhRunSphMidEPtrs]
      have hO1 := hOffLe (k + 1) (by wr_omega)
      have hSucc : lhRunSphMidOff midsIn (k + 1) =
          lhRunSphMidOff midsIn k + (2 * lhRunSphMidEdgeLen midsIn k + 1) := by
        simp [lhRunSphMidOff, List.range_succ]
      dsimp only [pMidBuf, s, L] at *; wr_omega
    refine
      { hS8 := rfl, hR8 := rfl, hVP8 := rfl, hEP8 := rfl
        hRev01 := fun j hj => by
          rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> (try wr_omega) <;>
            simp [splIn, lhRunSphSegRevs]
        hSegEL := fun j hj => by
          rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;>
            (try wr_omega) <;> dsimp only [splIn, segs, lhRunSphOneSegs, List.getD]
          · exact (hMLens 0 (by wr_omega)).2
          · exact hAr3V
          · exact (hMLens 3 (by wr_omega)).2
          · exact hAr2V
          · exact (hMLens 1 (by wr_omega)).2
          · exact hAr1V
          · exact (hMLens 2 (by wr_omega)).2
          · exact hAr4V
        hTotLe := hCapD
        hpSegVP := by wr_omega, hpSegEP := by wr_omega, hpSegLen := by wr_omega, hpSegRev := by wr_omega
        hVFit := fun j hj => by
          rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;>
            (try wr_omega) <;> dsimp only [splIn, segs, lhRunSphOneSegs, segVPtrs, lhRunSphSegVPtrs, List.getD]
          · exact (hMidFit 0 (by wr_omega)).1
          · exact show pScratch + 70 + 2 * (2 * L + 1) + ar.2.2.1.verts.length < 2 ^ w by wr_omega
          · exact (hMidFit 3 (by wr_omega)).1
          · exact show pScratch + 70 + (2 * L + 1) + ar.2.1.verts.length < 2 ^ w by wr_omega
          · exact (hMidFit 1 (by wr_omega)).1
          · exact show pScratch + 70 + ar.1.verts.length < 2 ^ w by wr_omega
          · exact (hMidFit 2 (by wr_omega)).1
          · exact show pScratch + 70 + 3 * (2 * L + 1) + ar.2.2.2.verts.length < 2 ^ w by wr_omega
        hEFit := fun j hj => by
          rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;>
            (try wr_omega) <;> dsimp only [splIn, segs, lhRunSphOneSegs, segEPtrs, lhRunSphSegEPtrs, List.getD]
          · exact (hMidFit 0 (by wr_omega)).2
          · exact show pScratch + 70 + 2 * (2 * L + 1) + L + 1 + ar.2.2.1.edges.length < 2 ^ w by wr_omega
          · exact (hMidFit 3 (by wr_omega)).2
          · exact show pScratch + 70 + (2 * L + 1) + L + 1 + ar.2.1.edges.length < 2 ^ w by wr_omega
          · exact (hMidFit 1 (by wr_omega)).2
          · exact show pScratch + 70 + L + 1 + ar.1.edges.length < 2 ^ w by wr_omega
          · exact (hMidFit 2 (by wr_omega)).2
          · exact show pScratch + 70 + 3 * (2 * L + 1) + L + 1 + ar.2.2.2.edges.length < 2 ^ w by wr_omega
        hpOutV := hpOutV, hpOutE := hpOutE, hw1 := by wr_omega }
  sep_step from splIn
  -- Restore arcs + mids and pack entire scratch into Assn.block
  sep_apply hReord.symm
  sep_apply lhRunSphFourArcsAssn_le_block (pScratch + 70) L ar
    ⟨by wr_omega, hAr1E⟩ ⟨by wr_omega, hAr2E⟩
    ⟨by wr_omega, hAr3E⟩ ⟨by wr_omega, hAr4E⟩
  sep_apply lhRunSphFourMids_le_block midsIn pMidBuf hAB hRailEL hCapMid
  sep_apply (show Assn.block pMidBuf midsIn.cap =
      Assn.block (pScratch + 70 + 4 * (2 * L + 1)) x.capMid from rfl)
  sep_apply (show Assn.list pMask (List.replicate x.N 0) = Assn.free pMask x.N by rfl)
  sep_apply lhRunSphOneCycle_pack_scratch pScratch L x.capMid
    (lhRunSphContactIdxs x.N x.C.verts (x.rads.map Path.verts)) conts arcLens
    midVPtrs midEPtrs midLens segVPtrs segEPtrs (segs.map fun P => P.edges.length) lhRunSphSegRevs
    (by simp [lhRunSphContactIdxs, hR8]) (by simp [conts, lhRunSphContactVerts, hR8]) rfl
    hMV4 hME4 hML4 rfl rfl (by simp [segs, lhRunSphOneSegs]) rfl
  sep_apply (show Assn.block pScratch (70 + 4 * (2 * L + 1) + x.capMid) =
      Assn.block pScratch (lhRunSphOneCycleScratch x.C.verts.length x.capMid) from rfl)
  have hSegSum : (segs.map fun P => P.edges.length).sum =
      ((List.range 4).map (lhRunSphMidEdgeLen midsIn)).sum +
      ar.1.edges.length + ar.2.1.edges.length + ar.2.2.1.edges.length + ar.2.2.2.edges.length := by
    have hML : ∀ j < 4, (mids.getD j ⟨[], []⟩).edges.length = lhRunSphMidEdgeLen midsIn j ∧
        (mids.getD j ⟨[], []⟩).edges.length + 1 = (mids.getD j ⟨[], []⟩).verts.length := by
      assumption
    have hm0 := (hML 0 (by wr_omega)).1
    have hm1 := (hML 1 (by wr_omega)).1
    have hm2 := (hML 2 (by wr_omega)).1
    have hm3 := (hML 3 (by wr_omega)).1
    have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
    simp only [segs, lhRunSphOneSegs, List.map, List.sum_cons, List.sum_nil, hr4]
    dsimp only [mids, midsIn, ar, conts] at hm0 hm1 hm2 hm3 ⊢
    wr_omega
  have hOutSplit :
      Assn.list pOutV
        ((gluePathsToCycle (List.zipWith lhRunOrientPath segs lhRunSphSegRevs)).verts ++
          List.replicate (x.capD -
            (gluePathsToCycle (List.zipWith lhRunOrientPath segs lhRunSphSegRevs)).verts.length) 0) *
      Assn.list pOutE
        ((gluePathsToCycle (List.zipWith lhRunOrientPath segs lhRunSphSegRevs)).edges ++
          List.replicate (x.capD -
            (gluePathsToCycle (List.zipWith lhRunOrientPath segs lhRunSphSegRevs)).edges.length) 0) =
      Assn.list pOutV (lhRunSphOneCycleOut x).verts *
      Assn.free (pOutV + (lhRunSphOneCycleOut x).verts.length)
        (x.capD - (lhRunSphOneCycleOut x).verts.length) *
      Assn.list pOutE (lhRunSphOneCycleOut x).edges *
      Assn.free (pOutE + (lhRunSphOneCycleOut x).edges.length)
        (x.capD - (lhRunSphOneCycleOut x).edges.length) := by
    rw [Assn.list_append, Assn.list_append]
    change Assn.list pOutV (lhRunSphOneCycleOut x).verts *
        Assn.free (pOutV + (lhRunSphOneCycleOut x).verts.length)
          (x.capD - (lhRunSphOneCycleOut x).verts.length) *
      (Assn.list pOutE (lhRunSphOneCycleOut x).edges *
        Assn.free (pOutE + (lhRunSphOneCycleOut x).edges.length)
          (x.capD - (lhRunSphOneCycleOut x).edges.length)) =
      Assn.list pOutV (lhRunSphOneCycleOut x).verts *
      Assn.free (pOutV + (lhRunSphOneCycleOut x).verts.length)
        (x.capD - (lhRunSphOneCycleOut x).verts.length) *
      Assn.list pOutE (lhRunSphOneCycleOut x).edges *
      Assn.free (pOutE + (lhRunSphOneCycleOut x).edges.length)
        (x.capD - (lhRunSphOneCycleOut x).edges.length)
    ac_rfl
  sep_apply hOutSplit
  have hArrNorm :
      lhRunListArrAssn midsIn.radVPtrs (midsIn.rads.map Path.verts) *
      lhRunListArrAssn midsIn.radEPtrs (midsIn.rads.map Path.edges) *
      lhRunListArrAssn midsIn.railVPtrs (midsIn.rails.map Path.verts) *
      lhRunListArrAssn midsIn.railEPtrs (midsIn.rails.map Path.edges) =
      lhRunListArrAssn x.radVPtrs (x.rads.map Path.verts) *
      lhRunListArrAssn x.radEPtrs (x.rads.map Path.edges) *
      lhRunListArrAssn x.railVPtrs (x.rails.map Path.verts) *
      lhRunListArrAssn x.railEPtrs (x.rails.map Path.edges) := rfl
  sep_apply hArrNorm
  have hEq : (lhRunSphOneCycleOut x).verts.length = (lhRunSphOneCycleOut x).edges.length := by
    assumption
  have hLenD : lenD = (lhRunSphOneCycleOut x).edges.length := by assumption
  have hOutCap : (lhRunSphOneCycleOut x).verts.length ≤ x.capD := by
    have hLe : (lhRunSphOneCycleOut x).edges.length ≤ x.capD :=
      ‹(gluePathsToCycle (List.zipWith lhRunOrientPath splIn.segs splIn.revs)).edges.length ≤ splIn.cap›
    wr_omega
  sep_step
  dsimp only [lhRunSphContactsCost, lhRunSphFourArcsCost, lhRunSphFourMidsCost,
    lhRunSphPackSegsCost, lhRunSplice8Cost, lhRunSphOneCycleCost,
    contIn, splIn, arcsIn, midsIn, L] at hSegSum hAr1E hAr2E hAr3E hAr4E ⊢
  rw [hSegSum]
  wr_omega

end OneCycleProof

end MinorDecomp
