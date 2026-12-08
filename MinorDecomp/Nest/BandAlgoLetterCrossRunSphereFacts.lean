/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunTabs2
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereHelpers
public import MinorDecomp.Nest.BandAlgoGlueChordsMid
public import MinorDecomp.Nest.BandAlgoGlueChordsPaths
public import MinorDecomp.Nest.BandAlgoGlueChordsRingEdges
public import MinorDecomp.Nest.BandAlgoLetterBuildPaste
public import MinorDecomp.Nest.BandAlgoLayersMain
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Pure Facts Interface and Uniform Stage Size (`BandAlgoLetterCrossRunSphereFacts`)

Defines the uniform linear stage-size measure `lcRunStageSize idx st`, a constant-time Word-RAM
reader `lcRunReadStageSize` that computes it from the Stage (a)–(c) descriptors, and the bundled
pure mathematical preconditions `LcRunSphereFacts idx st` required by Stage (d)'s calls 18–21
(derived from `Lemma107Pre wallBandStepD idx`, `idx.ℓ = .crosscap`, and `LcRunValidStrip idx st`
in `BandAlgoLetterCrossRunSphereFacts2.lean`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Uniform Linear Stage Size (`lcRunStageSize` and `lcRunReadStageSize`) -/

@[expose] public section

/-- Uniform linear size measure of Stages (d)–(f): the sum of all Stage (a)–(c) input/table
sizes, each readable in `O(1)` time from `idx` arguments and the Stage (a)–(c) descriptors. -/
noncomputable def lcRunStageSize (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  idx.cylEnc.length + idx.linkEnc.length + idx.n +
  cr.Ω_g.length + rf.M_A.F + rf.M_R.F +
  cr.outerCells.length + rc2.rectCells.length +
  (cr.outerCells.map Cell.ports).flatten.length +
  (cr.outerCells.map Cell.verts).flatten.length +
  (cr.outerCells.map Cell.edges).flatten.length +
  (rc2.rectCells.map Cell.ports).flatten.length +
  (rc2.rectCells.map Cell.verts).flatten.length +
  (rc2.rectCells.map Cell.edges).flatten.length +
  (Transaction.mk rc2.rails_S).encode.length +
  rc2.inX.length + rc2.inY.length + rc2.inR.length + rc2.inL.length +
  rc2.Zl.length + 1

/-- Read `lcRunStageSize idx st` in `O(1)` time from `n, cylLen, linkLen` and the three Stage
(a)–(c) descriptors `(pCrDesc, pRcDesc, pRfDesc)`. -/
wram_def lcRunReadStageSize (n, cylLen, linkLen, pCrDesc, pRcDesc, pRfDesc) {
  a := cylLen + linkLen
  a := a + n
  t := mem[pCrDesc + 33]; a := a + t
  t := mem[pRfDesc + 14]; a := a + t
  t := mem[pRfDesc + 15]; a := a + t
  t := mem[pCrDesc + 35]; a := a + t
  t := mem[pRcDesc + 26]; a := a + t
  t := mem[pCrDesc + 43]; a := a + t
  t := mem[pCrDesc + 44]; a := a + t
  t := mem[pCrDesc + 45]; a := a + t
  t := mem[pRcDesc + 27]; a := a + t
  t := mem[pRcDesc + 28]; a := a + t
  t := mem[pRcDesc + 29]; a := a + t
  t := mem[pRcDesc + 23]; a := a + t
  t := mem[pRcDesc + 34]; a := a + t
  t := mem[pRcDesc + 36]; a := a + t
  t := mem[pRcDesc + 35]; a := a + t
  t := mem[pRcDesc + 37]; a := a + t
  t := mem[pRcDesc + 22]; a := a + t
  a := a + 1
  return a
}

/-- Specification of `lcRunReadStageSize`. -/
noncomputable def lcRunReadStageSizeSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunCropPtrs × LcRunRectPtrs × LcRunRefinePtrs) where
  pre := fun (idx, st, ptCr, ptRc, ptRf) args =>
    ⌜args = [idx.n, idx.cylEnc.length, idx.linkEnc.length, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc] ∧
      ptCr.pDesc + 46 < 2 ^ w ∧ ptRc.pDesc + 38 < 2 ^ w ∧ ptRf.pDesc + 16 < 2 ^ w ∧
      lcRunStageSize idx st < 2 ^ w⌝ *
    Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
    Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
    Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf)
  post := fun (idx, st, ptCr, ptRc, ptRf) args ret =>
    ⌜args = [idx.n, idx.cylEnc.length, idx.linkEnc.length, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc] ∧
      ret = lcRunStageSize idx st⌝ *
    Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
    Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
    Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf)

/-- Constant time bound of `lcRunReadStageSize`. -/
def lcRunReadStageSizeCost : ℕ := 260

end

private def lcRunReadStageSizeAuxSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, cylL, linkL, pCr, pRc, pRf, dCr, dRc, dRf, S) args =>
    ⌜args = [n, cylL, linkL, pCr, pRc, pRf] ∧
      dCr.length = 46 ∧ dRc.length = 38 ∧ dRf.length = 16 ∧
      pCr + 46 < 2 ^ w ∧ pRc + 38 < 2 ^ w ∧ pRf + 16 < 2 ^ w ∧ S < 2 ^ w ∧
      S = cylL + linkL + n +
        dCr[33]! + dRf[14]! + dRf[15]! +
        dCr[35]! + dRc[26]! +
        dCr[43]! + dCr[44]! + dCr[45]! +
        dRc[27]! + dRc[28]! + dRc[29]! +
        dRc[23]! +
        dRc[34]! + dRc[36]! + dRc[35]! + dRc[37]! +
        dRc[22]! + 1⌝ *
    Assn.list pCr dCr * Assn.list pRc dRc * Assn.list pRf dRf
  post := fun (n, cylL, linkL, pCr, pRc, pRf, dCr, dRc, dRf, S) args ret =>
    ⌜args = [n, cylL, linkL, pCr, pRc, pRf] ∧ ret = S⌝ *
    Assn.list pCr dCr * Assn.list pRc dRc * Assn.list pRf dRf

private theorem lcRunReadStageSizeAux_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcRunReadStageSize) :
    Meets w p fn ((lcRunReadStageSizeAuxSpec w).withCost fun _ _ => lcRunReadStageSizeCost) := by
  sep_enter ⟨n, cylL, linkL, pCr, pRc, pRf, dCr, dRc, dRf, S⟩ with
    hCrL hRcL hRfL hCr hRc hRf hSw hS
  dsimp only [lcRunReadStageSizeCost]
  have gCr : ∀ i (hi : i < dCr.length), dCr[i]! = dCr[i] := fun i hi => getElem!_pos dCr i hi
  have gRc : ∀ i (hi : i < dRc.length), dRc[i]! = dRc[i] := fun i hi => getElem!_pos dRc i hi
  have gRf : ∀ i (hi : i < dRf.length), dRf[i]! = dRf[i] := fun i hi => getElem!_pos dRf i hi
  rw [gCr 33 (by wr_omega), gRf 14 (by wr_omega), gRf 15 (by wr_omega),
      gCr 35 (by wr_omega), gRc 26 (by wr_omega),
      gCr 43 (by wr_omega), gCr 44 (by wr_omega), gCr 45 (by wr_omega),
      gRc 27 (by wr_omega), gRc 28 (by wr_omega), gRc 29 (by wr_omega),
      gRc 23 (by wr_omega),
      gRc 34 (by wr_omega), gRc 36 (by wr_omega), gRc 35 (by wr_omega), gRc 37 (by wr_omega),
      gRc 22 (by wr_omega)] at hS
  sep_run

public theorem lcRunReadStageSize_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcRunReadStageSize) :
    Meets w p fn ((lcRunReadStageSizeSpec w).withCost fun _ _ => lcRunReadStageSizeCost) := by
  obtain ⟨body, hproc, ht⟩ := lcRunReadStageSizeAux_meets hp
  refine ⟨body, hproc, fun ⟨idx, st, ptCr, ptRc, ptRf⟩ args => ?_⟩
  have h := ht (idx.n, idx.cylEnc.length, idx.linkEnc.length, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc,
    lcRunCropDesc idx ptCr, lcRunRectDesc idx st ptRc, lcRunRefineDesc idx st ptRf,
    lcRunStageSize idx st) args
  refine h.conseq (fun ρ => ?_) (fun o _ => ?_)
  · simp only [Spec.withCost, lcRunReadStageSizeSpec, lcRunReadStageSizeAuxSpec,
      lcRunCropDesc, lcRunRectDesc, lcRunRefineDesc, lcRunStageSize]
    sep_entail
  · simp only [Spec.withCost, lcRunReadStageSizeSpec, lcRunReadStageSizeAuxSpec]
    sep_entail

/-! ## 2. Stage (d) Pure Facts Structures (`LcRunSphereFacts`) -/

@[expose] public section

/-- Parameterized witness for the 4 sequential `NodeMap.pasteN` steps of Stage (d) (call 20). -/
structure LcRunSpherePasteWitnessOf (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (rf : LetterCrossRefineDet) (sp : LetterCrossSphereDet) (S_sz : ℕ) : Prop where
  paste_exists :
    let rIn : CrossRing4ListsInput :=
      ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
        sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 0⟩
    let corners := lcCrossRing4Corners rIn
    let edges := lcCrossRing4Edges rIn
    let B4 := mkBandSkelDet letterRing4BaseMap letterRing4BaseVCls corners edges (by simp [edges, lcCrossRing4Edges])
    let g0 := if h : sp.W1.bdry < sp.W1.piece.F then
      lcGlueFlagVal sp.W1.piece ⟨sp.W1.bdry, h⟩ sp.W1.piece.F rc2.xR 0 else 0
    let g1 := if h : sp.S1.bdry < sp.S1.piece.F then
      lcGlueFlagVal sp.S1.piece ⟨sp.S1.bdry, h⟩ sp.S1.piece.F rc2.y1 0 else 0
    let g2 := if h : sp.W2.bdry < sp.W2.piece.F then
      lcGlueFlagVal sp.W2.piece ⟨sp.W2.bdry, h⟩ sp.W2.piece.F rc2.x1 1 else 0
    let g3 := if h : sp.S2.bdry < sp.S2.piece.F then
      lcGlueFlagVal sp.S2.piece ⟨sp.S2.bdry, h⟩ sp.S2.piece.F rc2.yR 1 else 0
    ∃ (P1 : NodeMap) (l1 r1 : ℕ → ℕ) (P2 : NodeMap) (l2 r2 : ℕ → ℕ)
      (P3 : NodeMap) (l3 r3 : ℕ → ℕ) (A_sph : NodeMap) (l4 r4 : ℕ → ℕ),
      -- Step 1: B4 + W1.piece at (2, g0)
      (∃ (hx1 : 2 < B4.F) (hx2 : g0 < sp.W1.piece.F)
         (h1 : B4.IsClosed) (h2 : sp.W1.piece.IsClosed)
         (hL : B4.faceLength ⟨2, hx1⟩ = sp.W1.piece.faceLength ⟨g0, hx2⟩)
         (hS2 : sp.W1.piece.IsSimpleFace ⟨g0, hx2⟩),
         B4.IsSimpleFace ⟨2, hx1⟩ ∧
         P1 = B4.pasteN sp.W1.piece ⟨2, hx1⟩ ⟨g0, hx2⟩ h1 h2 hL hS2 ∧
         l1 = B4.pasteInLN ⟨2, hx1⟩ ∧ r1 = B4.pasteInRN sp.W1.piece ⟨2, hx1⟩ ⟨g0, hx2⟩) ∧
      -- Step 2: P1 + S1.piece at (l1 6, g1)
      (∃ (hx1 : l1 6 < P1.F) (hx2 : g1 < sp.S1.piece.F)
         (h1 : P1.IsClosed) (h2 : sp.S1.piece.IsClosed)
         (hL : P1.faceLength ⟨l1 6, hx1⟩ = sp.S1.piece.faceLength ⟨g1, hx2⟩)
         (hS2 : sp.S1.piece.IsSimpleFace ⟨g1, hx2⟩),
         P1.IsSimpleFace ⟨l1 6, hx1⟩ ∧
         P2 = P1.pasteN sp.S1.piece ⟨l1 6, hx1⟩ ⟨g1, hx2⟩ h1 h2 hL hS2 ∧
         l2 = P1.pasteInLN ⟨l1 6, hx1⟩ ∧ r2 = P1.pasteInRN sp.S1.piece ⟨l1 6, hx1⟩ ⟨g1, hx2⟩) ∧
      -- Step 3: P2 + W2.piece at (l2 (l1 10), g2)
      (∃ (hx1 : l2 (l1 10) < P2.F) (hx2 : g2 < sp.W2.piece.F)
         (h1 : P2.IsClosed) (h2 : sp.W2.piece.IsClosed)
         (hL : P2.faceLength ⟨l2 (l1 10), hx1⟩ = sp.W2.piece.faceLength ⟨g2, hx2⟩)
         (hS2 : sp.W2.piece.IsSimpleFace ⟨g2, hx2⟩),
         P2.IsSimpleFace ⟨l2 (l1 10), hx1⟩ ∧
         P3 = P2.pasteN sp.W2.piece ⟨l2 (l1 10), hx1⟩ ⟨g2, hx2⟩ h1 h2 hL hS2 ∧
         l3 = P2.pasteInLN ⟨l2 (l1 10), hx1⟩ ∧
         r3 = P2.pasteInRN sp.W2.piece ⟨l2 (l1 10), hx1⟩ ⟨g2, hx2⟩) ∧
      -- Step 4: P3 + S2.piece at (l3 (l2 (l1 14)), g3)
      (∃ (hx1 : l3 (l2 (l1 14)) < P3.F) (hx2 : g3 < sp.S2.piece.F)
         (h1 : P3.IsClosed) (h2 : sp.S2.piece.IsClosed)
         (hL : P3.faceLength ⟨l3 (l2 (l1 14)), hx1⟩ = sp.S2.piece.faceLength ⟨g3, hx2⟩)
         (hS2 : sp.S2.piece.IsSimpleFace ⟨g3, hx2⟩),
         P3.IsSimpleFace ⟨l3 (l2 (l1 14)), hx1⟩ ∧
         A_sph = P3.pasteN sp.S2.piece ⟨l3 (l2 (l1 14)), hx1⟩ ⟨g3, hx2⟩ h1 h2 hL hS2 ∧
         l4 = P3.pasteInLN ⟨l3 (l2 (l1 14)), hx1⟩ ∧
         r4 = P3.pasteInRN sp.S2.piece ⟨l3 (l2 (l1 14)), hx1⟩ ⟨g3, hx2⟩) ∧
      -- Tracking and kept-cell outputs match `letterCrossSphereDet` and `lcRunSphChordTabOf`
      (let mp0 := sp.W1.otn.map fun y => l4 (l3 (l2 (r1 y)))
       let mp1 := sp.S1.otn.map fun y => l4 (l3 (r2 y))
       let mp2 := sp.W2.otn.map fun y => l4 (r3 y)
       let mp3 := sp.S2.otn.map fun y => r4 y
       let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
       let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
       let o1 := lcPieceRecPref [] cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side mp0 chA cr.outerCells.length
       let o2 := lcPieceRecPref o1 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side mp1 chR rc2.rectCells.length
       let o3 := lcPieceRecPref o2 cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side mp2 chA cr.outerCells.length
       let o4 := lcPieceRecPref o3 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side mp3 chR rc2.rectCells.length
       sp.A_sph = A_sph ∧
       sp.fOpen = l4 (l3 (l2 (l1 0))) ∧
       sp.fOut = l4 (l3 (l2 (l1 16))) ∧
       o4.map (·.1) = sp.sphCells ∧
       o4.map (·.2.1) = sp.sphFaceAs ∧
       o4.map (·.2.2.1) = sp.sphFaceBs ∧
       (o4.map (·.2.2.2)).flatten = lcRunSphChordTabOf cr rc2 rf sp ∧
       B4.F ≤ 100 * S_sz ∧ P1.F ≤ 110 * S_sz ∧ P2.F ≤ 115 * S_sz ∧
       P3.F ≤ 118 * S_sz ∧ A_sph.F ≤ 120 * S_sz)

/-- Witness for the 4 sequential `NodeMap.pasteN` steps of Stage (d) (call 20): relates the
deterministic `lcPasteNDet` outputs of `letterCrossSphereDet` to valid `NodeMap.pasteN` steps
with exact `IsClosed`, `faceLength`, `IsSimpleFace`, and `pasteInLN`/`pasteInRN` equalities. -/
abbrev LcRunSpherePasteWitness (idx : Lemma107Idx) (st : LetterCrossStripOut) : Prop :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  LcRunSpherePasteWitnessOf cr rc2 rf (letterCrossSphereDet idx cr rc2 rf) (lcRunStageSize idx st)

/-- FVar-parameterized per-level pure facts for Call 21 (`i < 3 * idx.n + 2`). -/
structure LcRunSphereLevelFactsOf (idx : Lemma107Idx)
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet)
    (sp : LetterCrossSphereDet) (chTab : List ℕ) (S_sz : ℕ) (i : ℕ) : Prop where
  hi_lt : i < 3 * idx.n + 2
  hRing_lt : cr.g + 1 + i < idx.s
  hContacts :
    let G := idx.S.graph
    let rA := 2 + i; let rB := 8 * idx.n - 3 - i
    let Ci := idx.C ⟨cr.g + 1 + i, hRing_lt⟩
    let rMask := markListMask G.n Ci.verts
    let jA := rc2.selAll.getD rA 0; let jB := rc2.selAll.getD rB 0
    let radXA := if h : jA < idx.K then idx.P ⟨jA, h⟩ else ⟨[], []⟩
    let radYA := if h : idx.r + jA < idx.K then idx.P ⟨idx.r + jA, h⟩ else ⟨[], []⟩
    let radXB := if h : jB < idx.K then idx.P ⟨jB, h⟩ else ⟨[], []⟩
    let radYB := if h : idx.r + jB < idx.K then idx.P ⟨idx.r + jB, h⟩ else ⟨[], []⟩
    let axA := lastIdxInMask rMask radXA.verts; let ayA := lastIdxInMask rMask radYA.verts
    let axB := lastIdxInMask rMask radXB.verts; let ayB := lastIdxInMask rMask radYB.verts
    let bxA := cr.bX0.getD jA 0; let byA := cr.bY0.getD jA 0
    let bxB := cr.bX0.getD jB 0; let byB := cr.bY0.getD jB 0
    axA ≤ bxA ∧ bxA < radXA.verts.length ∧ bxA ≤ radXA.edges.length ∧
    ayA ≤ byA ∧ byA < radYA.verts.length ∧ byA ≤ radYA.edges.length ∧
    axB ≤ bxB ∧ bxB < radXB.verts.length ∧ bxB ≤ radXB.edges.length ∧
    ayB ≤ byB ∧ byB < radYB.verts.length ∧ byB ≤ radYB.edges.length ∧
    radXA.verts.getD axA 0 ∈ Ci.verts ∧ radYA.verts.getD ayA 0 ∈ Ci.verts ∧
    radXB.verts.getD axB 0 ∈ Ci.verts ∧ radYB.verts.getD ayB 0 ∈ Ci.verts ∧
    (let railA := rc2.rails_S.getD rA ⟨[], []⟩
     let railB := rc2.rails_S.getD rB ⟨[], []⟩
     let arcG := lcCycleArcAvoiding Ci (radXB.verts.getD axB 0) (radYA.verts.getD ayA 0)
       [radXA.verts.getD axA 0, radYB.verts.getD ayB 0]
     let arcW := lcCycleArcAvoiding Ci (radYB.verts.getD ayB 0) (radXA.verts.getD axA 0)
       [radXB.verts.getD axB 0, radYA.verts.getD ayA 0]
     let midA := lcMidPath radXA axA bxA railA radYA ayA byA
     let midB := lcMidPath radXB axB bxB railB radYB ayB byB
     let segs := [midA, arcG.reverse, midB, arcW]
     (∀ P ∈ segs, 1 ≤ P.verts.length ∧ P.edges.length = P.verts.length - 1) ∧
     sp.D.getD i ⟨[], []⟩ = gluePathsToCycle segs)
  hCycle :
    let G := idx.S.graph
    let D := sp.D.getD i ⟨[], []⟩
    let Γ := sp.Γ.getD i []
    let isNode := lcNodeMaskDet sp.A_sph G.n
    let edgeCell := lcEdgeCellTabDet sp.sphCells G.m
    D.edges.length = D.verts.length ∧
    D.verts.length ≤ 10 * S_sz ∧
    (∀ v ∈ D.verts, v < G.n) ∧
    (∀ e ∈ D.edges, e < G.m ∧ 10 * edgeCell.getD e 0 + 10 ≤ chTab.length) ∧
    traceCycleDet D (fun v => decide (isNode.getD v 0 ≠ 0))
      (fun e => edgeCell.getD e 0) (chordLookup10 chTab) = Γ ∧
    (∀ z ∈ Γ, z < sp.A_sph.F) ∧
    (∀ (hfO : sp.fOpen < sp.A_sph.F) (side : List ℕ),
      IsFaceSideArray sp.A_sph.F (mapT0Table sp.A_sph.toMap) (mapT1Table sp.A_sph.toMap)
        (mapT2Table sp.A_sph.toMap) (cycleMarkArray sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ))
        sp.fOpen side →
      side = lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ) ⟨sp.fOpen, hfO⟩)

/-- FVar-parameterized bundled pure facts for Stage (d) (`lcRunSphere`, calls 18–21). -/
structure LcRunSphereFactsOf (idx : Lemma107Idx)
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet)
    (sp : LetterCrossSphereDet) (chTab : List ℕ) (S_sz : ℕ) : Prop where
  hn10 : 10 ≤ idx.n
  hs : 0 < idx.s
  hr_pos : 0 < idx.r
  h2r_K : 2 * idx.r ≤ idx.K
  hg_room : cr.g + 3 * idx.n + 3 < idx.s
  hCylBounds :
    idx.T.map.F ≤ idx.cylEnc.length ∧ idx.R.encode.length ≤ idx.cylEnc.length ∧
    idx.S.graph.n ≤ idx.cylEnc.length ∧ idx.S.graph.m ≤ idx.cylEnc.length ∧
    idx.R.cells.length ≤ idx.cylEnc.length ∧ idx.s ≤ idx.cylEnc.length ∧
    idx.K ≤ idx.cylEnc.length ∧ idx.r ≤ idx.cylEnc.length
  hRings : ∀ i, i ≤ 3 * idx.n + 2 →
    ∃ hlt : cr.g + 1 + i < idx.s,
    let Ci := idx.C ⟨cr.g + 1 + i, hlt⟩
    Ci.edges.length = Ci.verts.length ∧ 0 < Ci.verts.length ∧
    (∀ v ∈ Ci.verts, v < idx.S.graph.n) ∧ (∀ e ∈ Ci.edges, e < idx.S.graph.m) ∧
    Ci.verts.length ≤ idx.cylEnc.length
  hRays : ∀ k : Fin idx.K,
    (idx.P k).edges.length + 1 = (idx.P k).verts.length ∧
    (∀ v ∈ (idx.P k).verts, v < idx.S.graph.n) ∧ (∀ e ∈ (idx.P k).edges, e < idx.S.graph.m) ∧
    (idx.P k).verts.length ≤ idx.cylEnc.length
  hSelAll :
    rc2.selAll.length = 8 * idx.n ∧ ∀ k < 8 * idx.n, rc2.selAll.getD k 0 < idx.r
  hRailsS :
    rc2.rails_S.length = 8 * idx.n ∧
    ∀ k < 8 * idx.n,
      let R := rc2.rails_S.getD k ⟨[], []⟩
      R.edges.length + 1 = R.verts.length ∧
      (∀ v ∈ R.verts, v < idx.S.graph.n) ∧ (∀ e ∈ R.edges, e < idx.S.graph.m) ∧
      R.verts.length ≤ (Transaction.mk rc2.rails_S).encode.length
  hOmG_lt : ∀ v ∈ cr.Ω_g, v < idx.S.graph.n
  hB0_len : cr.bX0.length = idx.r ∧ cr.bY0.length = idx.r
  hMA_val :
    rf.M_A.IsValid ∧ rf.M_A.eulerChar = 2 ∧ cr.hole_out < rf.M_A.F
  hMR_val :
    rf.M_R.IsValid ∧ rf.M_R.eulerChar = 2 ∧ rc2.f_rect < rf.M_R.F
  hOuterCells :
    let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
    rf.faceAs_A.length = cr.outerCells.length ∧ rf.faceBs_A.length = cr.outerCells.length ∧
    (∀ i < cr.outerCells.length, rf.faceAs_A.getD i 0 < rf.M_A.F ∧ rf.faceBs_A.getD i 0 < rf.M_A.F) ∧
    (∀ c ∈ cr.outerCells, ∀ e ∈ c.edges, e < idx.S.graph.m) ∧
    (∀ i < cr.outerCells.length, ∀ s, 4 ≤ s → s < 10 → chA.getD (10 * i + s) 0 < rf.M_A.F)
  hRectCells :
    let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
    rf.faceAs_R.length = rc2.rectCells.length ∧ rf.faceBs_R.length = rc2.rectCells.length ∧
    (∀ i < rc2.rectCells.length, rf.faceAs_R.getD i 0 < rf.M_R.F ∧ rf.faceBs_R.getD i 0 < rf.M_R.F) ∧
    (∀ c ∈ rc2.rectCells, ∀ e ∈ c.edges, e < idx.S.graph.m) ∧
    (∀ i < rc2.rectCells.length, ∀ s, 4 ≤ s → s < 10 → chR.getD (10 * i + s) 0 < rf.M_R.F)
  hBanks :
    let L_Ω := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)
    let a0 := L_Ω.idxOf rc2.x1; let b0 := L_Ω.idxOf rc2.y1
    a0 + (rc2.inX.length + 2) ≤ b0 ∧ b0 + (rc2.inY.length + 2) ≤ cr.Ω_g.length ∧
    cr.x0 < idx.S.graph.n ∧ rc2.x1 < idx.S.graph.n ∧ rc2.xR < idx.S.graph.n ∧
    rc2.y1 < idx.S.graph.n ∧ rc2.yR < idx.S.graph.n ∧
    sp.Xb = [rc2.x1] ++ rc2.inX ++ [rc2.xR] ∧
    sp.Yb = [rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR] ∧
    sp.inG1 = (L_Ω.drop (a0 + sp.Xb.length)).take (b0 - (a0 + sp.Xb.length)) ∧
    sp.inG2 = (L_Ω.drop (b0 + sp.Yb.length)) ++ (L_Ω.take a0) ∧
    sp.Ωc = sp.Xb ++ sp.inG1 ++ sp.Yb ++ sp.inG2 ∧
    sp.Λ = sp.Xb ++ rc2.inR ++ sp.Yb.reverse ++ rc2.inL ∧
    sp.fa = (rf.M_A.faceStep^[cr.Ω_g.idxOf rc2.x1] ⟨cr.hole_out, hMA_val.2.2⟩).1 ∧
    sp.fa < rf.M_A.F
  hChordsEx :
    let G := idx.S.graph
    let ex := 3 * idx.n + 2; let aS := 2 + ex; let bS := 8 * idx.n - 3 - ex
    let Ci := idx.C ⟨cr.g + 1 + ex, by dsimp only [ex]; wr_omega⟩
    let rMask := markListMask G.n Ci.verts
    let omMask := markListMask G.n cr.Ω_g
    let jA := rc2.selAll.getD aS 0; let jB := rc2.selAll.getD bS 0
    let radXa := if h : jA < idx.K then idx.P ⟨jA, h⟩ else ⟨[], []⟩
    let radYa := if h : idx.r + jA < idx.K then idx.P ⟨idx.r + jA, h⟩ else ⟨[], []⟩
    let radXb := if h : jB < idx.K then idx.P ⟨jB, h⟩ else ⟨[], []⟩
    let radYb := if h : idx.r + jB < idx.K then idx.P ⟨idx.r + jB, h⟩ else ⟨[], []⟩
    let axA := lastIdxInMask rMask radXa.verts; let ayA := lastIdxInMask rMask radYa.verts
    let axB := lastIdxInMask rMask radXb.verts; let ayB := lastIdxInMask rMask radYb.verts
    let fXA := bandCutDet radXa omMask; let fYA := bandCutDet radYa omMask
    let fXB := bandCutDet radXb omMask; let fYB := bandCutDet radYb omMask
    let uA := radXa.verts.getD axA 0; let vA := radYa.verts.getD ayA 0
    let uB := radXb.verts.getD axB 0; let vB := radYb.verts.getD ayB 0
    let arcG := lcCycleArcAvoiding Ci uB vA [uA, vB]
    let arcW := lcCycleArcAvoiding Ci vB uA [uB, vA]
    let pathW1 := lcChordPathDet radYa ayA fYA arcG radXb axB fXB
    let pathW2 := lcChordPathDet radXa axA fXA arcW radYb ayB fYB
    let railA := rc2.rails_S.getD aS ⟨[], []⟩
    let railB := rc2.rails_S.getD bS ⟨[], []⟩
    let inA := lcNodeMaskDet rf.M_A G.n; let ecA := lcEdgeCellTabDet cr.outerCells G.m
    let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
    let inR := lcNodeMaskDet rf.M_R G.n; let ecR := lcEdgeCellTabDet rc2.rectCells G.m
    let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
    let trW1 := tracePathDet pathW1 (fun v => decide (inA.getD v 0 ≠ 0)) (fun e => ecA.getD e 0) (chordLookup10 chA)
    let trS1 := tracePathDet railA (fun v => decide (inR.getD v 0 ≠ 0)) (fun e => ecR.getD e 0) (chordLookup10 chR)
    let trW2 := tracePathDet pathW2 (fun v => decide (inA.getD v 0 ≠ 0)) (fun e => ecA.getD e 0) (chordLookup10 chA)
    let trS2 := tracePathDet railB.reverse (fun v => decide (inR.getD v 0 ≠ 0)) (fun e => ecR.getD e 0) (chordLookup10 chR)
    axA ≤ fXA ∧ fXA < radXa.verts.length ∧ fXA ≤ radXa.edges.length ∧
    ayA ≤ fYA ∧ fYA < radYa.verts.length ∧ fYA ≤ radYa.edges.length ∧
    axB ≤ fXB ∧ fXB < radXb.verts.length ∧ fXB ≤ radXb.edges.length ∧
    ayB ≤ fYB ∧ fYB < radYb.verts.length ∧ fYB ≤ radYb.edges.length ∧
    uA ∈ Ci.verts ∧ vA ∈ Ci.verts ∧ uB ∈ Ci.verts ∧ vB ∈ Ci.verts ∧
    pathW1.verts.length ≤ 4 * S_sz ∧ pathW1.edges.length ≤ 4 * S_sz ∧
    pathW2.verts.length ≤ 4 * S_sz ∧ pathW2.edges.length ≤ 4 * S_sz ∧
    (∀ e ∈ pathW1.edges, e < G.m ∧ 10 * ecA.getD e 0 + 10 ≤ chA.length) ∧
    (∀ e ∈ railA.edges, e < G.m ∧ 10 * ecR.getD e 0 + 10 ≤ chR.length) ∧
    (∀ e ∈ pathW2.edges, e < G.m ∧ 10 * ecA.getD e 0 + 10 ≤ chA.length) ∧
    (∀ e ∈ railB.reverse.edges, e < G.m ∧ 10 * ecR.getD e 0 + 10 ≤ chR.length) ∧
    sp.W1 = lcBuildChordPiece rf.M_A sp.fa sp.Ωc trW1.1 trW1.2 ∧
    sp.S1 = lcBuildChordPiece rf.M_R rc2.f_rect sp.Λ trS1.1 trS1.2 ∧
    sp.W2 = lcBuildChordPiece rf.M_A sp.fa sp.Ωc trW2.1 trW2.2 ∧
    sp.S2 = lcBuildChordPiece rf.M_R rc2.f_rect sp.Λ trS2.1 trS2.2 ∧
    rf.M_A.toMap.IsCycle (lcChordCycleDet rf.M_A ⟨sp.fa, hBanks.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ sp.Ωc.length sp.W1.i1 sp.W1.i2 sp.W1.Φ).1 ∧
    rf.M_R.toMap.IsCycle (lcChordCycleDet rf.M_R ⟨rc2.f_rect, hMR_val.2.2⟩ sp.Λ.length sp.S1.i1 sp.S1.i2 sp.S1.Φ).1 ∧
    rf.M_A.toMap.IsCycle (lcChordCycleDet rf.M_A ⟨sp.fa, hBanks.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ sp.Ωc.length sp.W2.i1 sp.W2.i2 sp.W2.Φ).1 ∧
    rf.M_R.toMap.IsCycle (lcChordCycleDet rf.M_R ⟨rc2.f_rect, hMR_val.2.2⟩ sp.Λ.length sp.S2.i1 sp.S2.i2 sp.S2.Φ).1 ∧
    0 < sp.Ωc.length ∧ 0 < sp.Λ.length ∧
    sp.W1.i1 < sp.Ωc.length ∧ sp.W1.i2 < sp.Ωc.length ∧
    sp.S1.i1 < sp.Λ.length ∧ sp.S1.i2 < sp.Λ.length ∧
    sp.W2.i1 < sp.Ωc.length ∧ sp.W2.i2 < sp.Ωc.length ∧
    sp.S2.i1 < sp.Λ.length ∧ sp.S2.i2 < sp.Λ.length ∧
    (∀ z ∈ sp.W1.Φ, z < rf.M_A.F) ∧ (∀ z ∈ sp.S1.Φ, z < rf.M_R.F) ∧
    (∀ z ∈ sp.W2.Φ, z < rf.M_A.F) ∧ (∀ z ∈ sp.S2.Φ, z < rf.M_R.F) ∧
    sp.W1.bdry < sp.W1.piece.F ∧ sp.W1.piece.F ≤ rf.M_A.F ∧
    sp.S1.bdry < sp.S1.piece.F ∧ sp.S1.piece.F ≤ rf.M_R.F ∧
    sp.W2.bdry < sp.W2.piece.F ∧ sp.W2.piece.F ≤ rf.M_A.F ∧
    sp.S2.bdry < sp.S2.piece.F ∧ sp.S2.piece.F ≤ rf.M_R.F ∧
    sp.W1.otn.length = rf.M_A.F ∧ (∀ z ∈ sp.W1.otn, z < sp.W1.piece.F) ∧ sp.W1.side.length = rf.M_A.F ∧
    sp.S1.otn.length = rf.M_R.F ∧ (∀ z ∈ sp.S1.otn, z < sp.S1.piece.F) ∧ sp.S1.side.length = rf.M_R.F ∧
    sp.W2.otn.length = rf.M_A.F ∧ (∀ z ∈ sp.W2.otn, z < sp.W2.piece.F) ∧ sp.W2.side.length = rf.M_A.F ∧
    sp.S2.otn.length = rf.M_R.F ∧ (∀ z ∈ sp.S2.otn, z < sp.S2.piece.F) ∧ sp.S2.side.length = rf.M_R.F ∧
    2 ≤ sp.W1.nds.length ∧ 2 ≤ sp.S1.nds.length ∧ 2 ≤ sp.W2.nds.length ∧ 2 ≤ sp.S2.nds.length ∧
    sp.W2.nds.getD 0 0 ∈ sp.Xb ∧ sp.S1.nds.getD 0 0 ∈ sp.Xb ∧
    sp.W1.nds.getLastD 0 ∈ sp.Xb ∧ sp.S2.nds.getLastD 0 ∈ sp.Xb ∧
    sp.W1.nds.getD 0 0 ∈ sp.Yb ∧ sp.S1.nds.getLastD 0 ∈ sp.Yb ∧
    sp.W2.nds.getLastD 0 ∈ sp.Yb ∧ sp.S2.nds.getD 0 0 ∈ sp.Yb ∧
    (let rIn : CrossRing4ListsInput :=
       ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
         sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * S_sz⟩
     (lcCrossRing4Edges rIn).flatten.length ≤ 20 * S_sz ∧
     (∀ c ∈ lcCrossRing4Corners rIn, c < G.n) ∧
     (∀ u ∈ (lcCrossRing4Edges rIn).flatten, u < G.n))
  hPaste : LcRunSpherePasteWitnessOf cr rc2 rf sp S_sz
  hSphMap :
    sp.A_sph.IsValid ∧ sp.A_sph.eulerChar = 2 ∧
    sp.fOpen < sp.A_sph.F ∧ sp.fOut < sp.A_sph.F ∧
    sp.sphFaceAs.length = sp.sphCells.length ∧ sp.sphFaceBs.length = sp.sphCells.length ∧
    (∀ u ∈ sp.sphFaceAs, u < sp.A_sph.F) ∧ (∀ u ∈ sp.sphFaceBs, u < sp.A_sph.F) ∧
    (∀ c ∈ sp.sphCells, ∀ e ∈ c.edges, e < idx.S.graph.m) ∧
    sp.D.length = 3 * idx.n + 2 ∧ sp.Γ.length = 3 * idx.n + 2 ∧
    sp.insideV.length = 3 * idx.n + 2 ∧ sp.insideE.length = 3 * idx.n + 2 ∧
    sp.coreE.length = 3 * idx.n + 2 ∧
    sp.coreVTop.length = idx.S.graph.n ∧ sp.coreETop.length = idx.S.graph.m
  hLevels : ∀ i < 3 * idx.n + 2, LcRunSphereLevelFactsOf idx cr rc2 rf sp chTab S_sz i

/-- Complete bundled pure facts for Stage (d) (`lcRunSphere`, calls 18–21). -/
abbrev LcRunSphereFacts (idx : Lemma107Idx) (st : LetterCrossStripOut) : Prop :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  LcRunSphereFactsOf idx cr rc2 rf (letterCrossSphereDet idx cr rc2 rf)
    (lcRunSphChordTab idx st) (lcRunStageSize idx st)

end

end MinorDecomp
