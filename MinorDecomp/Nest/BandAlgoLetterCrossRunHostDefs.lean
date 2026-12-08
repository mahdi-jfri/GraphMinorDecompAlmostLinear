/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunTabs2
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePaste
public import MinorDecomp.Nest.BandAlgoGlueHostLists
public import MinorDecomp.Nest.BandAlgoGlueHostRend
public import MinorDecomp.Nest.BandAlgoPasteSkelMath
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Intermediate Definitions and Pure Facts Interface (`BandAlgoLetterCrossRunHostDefs`)

Defines the Stage (e) deterministic intermediate objects matching `letterCrossHostDet`
(`lcRunHostListsIn`, `lcRunHostB`, `lcRunHostTcA`, `lcRunHostTcR`, `lcRunHostFarA`,
`lcRunHostFarR`, `lcRunHostNear`, `lcRunHostXFlags`, `lcRunHostPcs`, `lcRunHostTopNodes`,
`lcRunHostRestCells`) and the bundled pure mathematical preconditions and linear size bounds
`LcRunHostFacts` (proved from `Lemma107Pre`, `idx.ℓ = .crosscap`, and `LcRunValidStrip` in
`BandAlgoLetterCrossRunHostFacts.lean`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Uniform linear stride size for Stage (e) (`lcRunHost`), readable in `O(1)` time from `idx.n`
and the Stage (a)–(c) descriptors `(pCrDesc, pRcDesc, pRfDesc)` alone (without `cylLen` or
`linkLen`). -/
noncomputable def lcRunHostSize (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  idx.n +
  cr.Ω_g.length + rf.M_A.F + rf.M_R.F +
  cr.outerCells.length + rc2.rectCells.length +
  (cr.outerCells.map Cell.ports).flatten.length +
  (cr.outerCells.map Cell.verts).flatten.length +
  (cr.outerCells.map Cell.edges).flatten.length +
  (rc2.rectCells.map Cell.ports).flatten.length +
  (rc2.rectCells.map Cell.verts).flatten.length +
  (rc2.rectCells.map Cell.edges).flatten.length +
  rc2.inX.length + rc2.inY.length + rc2.inR.length + rc2.inL.length + 1

/-- Input to `lcCrossHostLists` for Stage (e), parameterized by flat-buffer capacity `cap`. -/
noncomputable def lcRunHostListsIn (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (cap : ℕ) : CrossHostListsInput :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  ⟨rc2.inX, rc2.inY, sp.Xb, [rc2.yR] ++ rc2.inY ++ [rc2.y1],
    sp.W1.nds, sp.W2.nds, sp.S1.nds, sp.S2.nds, cap⟩

/-- Crosscap host skeleton `B_host` of `letterCrossHostDet`. -/
noncomputable def lcRunHostB (idx : Lemma107Idx) (st : LetterCrossStripOut) : NodeMap :=
  let x := lcRunHostListsIn idx st 0
  let cs := lcCrossHostCorners x
  let es := lcCrossHostEdgeLists x
  mkBandSkelDet crosscapBaseMap crosscapBaseVCls cs es (by simp [es, lcCrossHostEdgeLists])

/-- Two-chord far cycle and side flag for `farA` (annulus). -/
noncomputable def lcRunHostTcA (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hfa : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).fa <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F) :
    List (Fin (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F) ×
    Fin (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  lcTwoChordCycleDet rf.M_A ⟨sp.fa, hfa⟩ sp.Ωc.length
    sp.W1.i1 sp.W1.i2 sp.W2.i1 sp.W2.i2 sp.W1.Φ sp.W2.Φ

/-- Two-chord far cycle and side flag for `farR` (rectangle). -/
noncomputable def lcRunHostTcR (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hfr : (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F) :
    List (Fin (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F) ×
    Fin (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  lcTwoChordCycleDet rf.M_R ⟨rc2.f_rect, hfr⟩ sp.Λ.length
    sp.S2.i1 sp.S2.i2 sp.S1.i1 sp.S1.i2 sp.S2.Φ sp.S1.Φ

/-- Deterministic peel tuple `farA_pl` of `letterCrossHostDet`. -/
noncomputable def lcRunHostFarA (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    NodeMap × List ℕ × List ℕ × ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  if hfa : sp.fa < rf.M_A.F then
    let tc := lcTwoChordCycleDet rf.M_A ⟨sp.fa, hfa⟩ sp.Ωc.length
      sp.W1.i1 sp.W1.i2 sp.W2.i1 sp.W2.i2 sp.W1.Φ sp.W2.Φ
    lcPeelDet rf.M_A tc.1 tc.2
  else (rf.M_A, [], [], 0)

/-- Deterministic peel tuple `farR_pl` of `letterCrossHostDet`. -/
noncomputable def lcRunHostFarR (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    NodeMap × List ℕ × List ℕ × ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  if hfr : rc2.f_rect < rf.M_R.F then
    let tc := lcTwoChordCycleDet rf.M_R ⟨rc2.f_rect, hfr⟩ sp.Λ.length
      sp.S2.i1 sp.S2.i2 sp.S1.i1 sp.S1.i2 sp.S2.Φ sp.S1.Φ
    lcPeelDet rf.M_R tc.1 tc.2
  else (rf.M_R, [], [], 0)

/-- Deterministic peel tuple `near_pl` of `letterCrossHostDet`. -/
noncomputable def lcRunHostNear (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    NodeMap × List ℕ × List ℕ × ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let top := sp.Γ.length - 1
  if hft : sp.fOut < sp.A_sph.F then
    lcPeelDet sp.A_sph (lcFlagsFin sp.A_sph (sp.Γ.getD top [])) ⟨sp.fOut, hft⟩
  else (sp.A_sph, [], [], 0)

/-- The three paste alignment flags `(xA, xR, xN)` of `letterCrossHostDet`. -/
noncomputable def lcRunHostXFlags (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ × ℕ × ℕ :=
  let x := lcRunHostListsIn idx st 0
  let cs := lcCrossHostCorners x
  let es := lcCrossHostEdgeLists x
  let c0 := cs.getD 0 0; let c1 := cs.getD 1 0; let c3 := cs.getD 3 0
  let sR := es.getD 4 []
  let farA_pl := lcRunHostFarA idx st
  let farR_pl := lcRunHostFarR idx st
  let near_pl := lcRunHostNear idx st
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let rA := (lcBankSeg sp.Xb (sp.W2.nds.getD 0 0) c0).length
  let rR := (lcBankSeg sp.Xb (sp.S1.nds.getD 0 0) c0).length
  let xA := if h : farA_pl.2.2.2 < farA_pl.1.F then
    (farA_pl.1.faceStep^[rA] ⟨farA_pl.2.2.2, h⟩).1 else 0
  let xR := if h : farR_pl.2.2.2 < farR_pl.1.F then
    (farR_pl.1.faceStep^[rR] ⟨farR_pl.2.2.2, h⟩).1 else 0
  let fOut_near := near_pl.2.2.1.getD sp.fOut 0
  let xN := if h : fOut_near < near_pl.1.F then
    lcAlignFlag near_pl.1 ⟨fOut_near, h⟩ c1 ((sR ++ [c3]).headD 0) else 0
  (xA, xR, xN)

/-- The 3-piece paste list `[(0, farA, xA), (2, farR, xR), (16, nearM, xN)]` for
`lhRunPasteRing`. -/
noncomputable def lcRunHostPcs (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    List (ℕ × NodeMap × ℕ) :=
  let (xA, xR, xN) := lcRunHostXFlags idx st
  [(0, (lcRunHostFarA idx st).1, xA),
   (2, (lcRunHostFarR idx st).1, xR),
   (16, (lcRunHostNear idx st).1, xN)]

/-- Top-cycle node labels from a sphere map `A` and raw cycle flags `Γ`. -/
def lcRunHostTopNodesOf (A : NodeMap) (Γ : List ℕ) : List ℕ :=
  (lcFlagsFin A Γ).map fun z => A.labN z.1 - 1

/-- Top-cycle node labels `topNodes` for the vortex hole cell of `letterCrossHostDet`. -/
noncomputable def lcRunHostTopNodes (idx : Lemma107Idx) (st : LetterCrossStripOut) : List ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  lcRunHostTopNodesOf sp.A_sph (sp.Γ.getD (3 * idx.n + 1) [])

/-- Non-hole cells `nearCells ++ farACells ++ farRCells` of `letterCrossHostDet`. -/
noncomputable def lcRunHostRestCells (idx : Lemma107Idx) (st : LetterCrossStripOut) : List Cell :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let farA_pl := lcRunHostFarA idx st
  let farR_pl := lcRunHostFarR idx st
  let near_pl := lcRunHostNear idx st
  let res := letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)
  let mpA := res.2.2.getD 0 id
  let mpR := res.2.2.getD 1 id
  let mpN := res.2.2.getD 2 id
  lhFarCells sp.sphCells sp.sphFaceAs sp.sphFaceAs near_pl.2.1 near_pl.2.2.1 mpN ++
  lhFarCells cr.outerCells rf.faceAs_A rf.faceBs_A farA_pl.2.1 farA_pl.2.2.1 mpA ++
  lhFarCells rc2.rectCells rf.faceAs_R rf.faceBs_R farR_pl.2.1 farR_pl.2.2.1 mpR

/-- Pure mathematical preconditions and linear size bounds for Stage (e) (`lcRunHost`). -/
structure LcRunHostFacts (idx : Lemma107Idx) (st : LetterCrossStripOut) : Prop where
  hLists :
    let G := idx.S.graph
    let S := lcRunHostSize idx st
    let x := lcRunHostListsIn idx st (40 * S)
    let w1S := x.w1Nds.getD 0 0; let w1E := x.w1Nds.getLastD 0
    let w2S := x.w2Nds.getD 0 0; let w2E := x.w2Nds.getLastD 0
    let s1S := x.s1Nds.getD 0 0; let s1E := x.s1Nds.getLastD 0
    let s2S := x.s2Nds.getD 0 0; let s2E := x.s2Nds.getLastD 0
    let iX0 := max (x.inX.idxOf w2S) (x.inX.idxOf s1S)
    let iX1 := min (x.inX.idxOf w1E) (x.inX.idxOf s2E)
    let iY0 := max (x.inY.idxOf w2E) (x.inY.idxOf s2S)
    let iY1 := min (x.inY.idxOf w1S) (x.inY.idxOf s1E)
    let c0 := x.inX.getD iX0 0; let c1 := x.inX.getD iX1 0
    let c2 := x.inY.getD iY1 0; let c3 := x.inY.getD iY0 0
    let cs := lcCrossHostCorners x
    let es := lcCrossHostEdgeLists x
    0 < x.w1Nds.length ∧ 0 < x.w2Nds.length ∧ 0 < x.s1Nds.length ∧ 0 < x.s2Nds.length ∧
    iX0 < x.inX.length ∧ iX1 < x.inX.length ∧ iY0 < x.inY.length ∧ iY1 < x.inY.length ∧
    x.Xb.idxOf c0 < x.Xb.length ∧ x.Xb.idxOf c1 < x.Xb.length ∧
    x.Xb.idxOf w1E < x.Xb.length ∧ x.Xb.idxOf w2S < x.Xb.length ∧
    x.Xb.idxOf s1S < x.Xb.length ∧ x.Xb.idxOf s2E < x.Xb.length ∧
    x.Yb_cap.idxOf c2 < x.Yb_cap.length ∧ x.Yb_cap.idxOf c3 < x.Yb_cap.length ∧
    x.Yb_cap.idxOf w1S < x.Yb_cap.length ∧ x.Yb_cap.idxOf w2E < x.Yb_cap.length ∧
    x.Yb_cap.idxOf s1E < x.Yb_cap.length ∧ x.Yb_cap.idxOf s2S < x.Yb_cap.length ∧
    es.flatten.length + 1 ≤ 40 * S ∧
    (∀ c ∈ cs, c < G.n) ∧ (∀ u ∈ es.flatten, u < G.n) ∧
    (lcRunHostB idx st).F ≤ 184 * S
  hFarA :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let farA_pl := lcRunHostFarA idx st
    ∃ hfa : sp.fa < rf.M_A.F,
      rf.M_A.IsValid ∧ rf.M_A.eulerChar = 2 ∧
      0 < sp.Ωc.length ∧
      sp.W1.i1 < sp.Ωc.length ∧ sp.W1.i2 < sp.Ωc.length ∧
      sp.W2.i1 < sp.Ωc.length ∧ sp.W2.i2 < sp.Ωc.length ∧
      (∀ z ∈ sp.W1.Φ, z < rf.M_A.F) ∧ (∀ z ∈ sp.W2.Φ, z < rf.M_A.F) ∧
      rf.M_A.toMap.IsCycle (lcRunHostTcA idx st hfa).1 ∧
      (lcRunHostTcA idx st hfa).1.length ≤ 4 * S ∧
      farA_pl.1.F ≤ rf.M_A.F ∧
      farA_pl.2.2.2 < farA_pl.1.F ∧
      farA_pl.2.1.length = rf.M_A.F ∧
      farA_pl.2.2.1.length = rf.M_A.F ∧
      (∀ u ∈ farA_pl.2.2.1, u < farA_pl.1.F) ∧
      cr.outer_out < rf.M_A.F ∧
      rf.faceAs_A.length = cr.outerCells.length ∧
      rf.faceBs_A.length = cr.outerCells.length ∧
      (∀ u ∈ rf.faceAs_A, u < rf.M_A.F) ∧ (∀ u ∈ rf.faceBs_A, u < rf.M_A.F)
  hFarR :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let farR_pl := lcRunHostFarR idx st
    ∃ hfr : rc2.f_rect < rf.M_R.F,
      rf.M_R.IsValid ∧ rf.M_R.eulerChar = 2 ∧
      0 < sp.Λ.length ∧
      sp.S2.i1 < sp.Λ.length ∧ sp.S2.i2 < sp.Λ.length ∧
      sp.S1.i1 < sp.Λ.length ∧ sp.S1.i2 < sp.Λ.length ∧
      (∀ z ∈ sp.S2.Φ, z < rf.M_R.F) ∧ (∀ z ∈ sp.S1.Φ, z < rf.M_R.F) ∧
      rf.M_R.toMap.IsCycle (lcRunHostTcR idx st hfr).1 ∧
      (lcRunHostTcR idx st hfr).1.length ≤ 18 * S ∧
      farR_pl.1.F ≤ rf.M_R.F ∧
      farR_pl.2.2.2 < farR_pl.1.F ∧
      farR_pl.2.1.length = rf.M_R.F ∧
      farR_pl.2.2.1.length = rf.M_R.F ∧
      (∀ u ∈ farR_pl.2.2.1, u < farR_pl.1.F) ∧
      rf.faceAs_R.length = rc2.rectCells.length ∧
      rf.faceBs_R.length = rc2.rectCells.length ∧
      (∀ u ∈ rf.faceAs_R, u < rf.M_R.F) ∧ (∀ u ∈ rf.faceBs_R, u < rf.M_R.F)
  hNear :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let near_pl := lcRunHostNear idx st
    let Γ_top := sp.Γ.getD (3 * idx.n + 1) []
    sp.fOut < sp.A_sph.F ∧
      sp.A_sph.IsValid ∧ sp.A_sph.eulerChar = 2 ∧
      sp.A_sph.F ≤ 250 * S ∧
      sp.Γ.length = 3 * idx.n + 2 ∧
      (∀ z ∈ Γ_top, z < sp.A_sph.F) ∧
      sp.A_sph.toMap.IsCycle (lcFlagsFin sp.A_sph Γ_top) ∧
      Γ_top.length ≤ 250 * S ∧
      near_pl.1.F ≤ sp.A_sph.F ∧
      near_pl.2.2.1.getD sp.fOut 0 < near_pl.1.F ∧
      near_pl.2.2.2 < near_pl.1.F ∧
      near_pl.2.1.length = sp.A_sph.F ∧
      near_pl.2.2.1.length = sp.A_sph.F ∧
      (∀ u ∈ near_pl.2.2.1, u < near_pl.1.F) ∧
      sp.sphFaceAs.length = sp.sphCells.length ∧
      (∀ u ∈ sp.sphFaceAs, u < sp.A_sph.F)
  hPaste :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let hs := letterCrossHostDet cr rc2 rf sp
    let B := lcRunHostB idx st
    let pcs := lcRunHostPcs idx st
    let res := letterPasteRingDet B pcs
    let farA_pl := lcRunHostFarA idx st
    let near_pl := lcRunHostNear idx st
    let outer_H := (res.2.2.getD 0 id) (farA_pl.2.2.1.getD cr.outer_out 0)
    let hole_H := (res.2.2.getD 2 id) near_pl.2.2.2
    let holeCell : Cell := ⟨lcRunHostTopNodes idx st, lcRunHostTopNodes idx st, [], hole_H⟩
    LhRunPasteRingValid B pcs ∧
    hs.H = (lhHostRend res.1 outer_H holeCell (lcRunHostRestCells idx st)).H ∧
    hs.holeIdx.1 = 0 ∧
    outer_H < res.1.F ∧ hole_H < res.1.F
  hSizes :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let hs := letterCrossHostDet cr rc2 rf sp
    let S := lcRunHostSize idx st
    sp.Xb.length ≤ 3 * S ∧ ([rc2.yR] ++ rc2.inY ++ [rc2.y1]).length ≤ 3 * S ∧
    sp.Ωc.length ≤ S ∧ sp.Λ.length ≤ 8 * S ∧
    sp.W1.Φ.length ≤ S ∧ sp.W2.Φ.length ≤ S ∧
    sp.S1.Φ.length ≤ S ∧ sp.S2.Φ.length ≤ S ∧
    sp.W1.nds.length ≤ 2 * S ∧ sp.W2.nds.length ≤ 2 * S ∧
    sp.S1.nds.length ≤ 2 * S ∧ sp.S2.nds.length ≤ 2 * S ∧
    sp.sphCells.length ≤ 2 * S ∧
    (sp.sphCells.map Cell.ports).flatten.length +
      (sp.sphCells.map Cell.verts).flatten.length +
      (sp.sphCells.map Cell.edges).flatten.length ≤ 2 * S ∧
    ((lcRunHostRestCells idx st).flatMap Cell.encode).length ≤ 20 * S ∧
    hs.H.encode.length ≤ 2300 * S
  hExtra :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    rc2.yR < idx.S.graph.n ∧ rc2.y1 < idx.S.graph.n ∧
    sp.W2.nds.getD 0 0 < idx.S.graph.n ∧ sp.S1.nds.getD 0 0 < idx.S.graph.n

end

end MinorDecomp
