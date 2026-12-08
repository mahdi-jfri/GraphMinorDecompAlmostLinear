/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs2
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePaste
public import MinorDecomp.Nest.BandAlgoGlueHandle
public import MinorDecomp.Nest.BandAlgoGlueHandle2Far
public import MinorDecomp.Nest.BandAlgoGlueHostRend
public import MinorDecomp.Nest.BandAlgoPasteSkelMath
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Intermediate Definitions and Pure Facts Interface (`BandAlgoLetterHandleRunHostDefs`)

Defines the Stage (e) deterministic intermediate objects matching `letterHandleHostDet`
(`lhRunHostSize`, `lhRunHostEnds`, `lhRunHostListsIn`, `lhRunHostCorners`, `lhRunHostIdxs`,
`lhRunHostEdgeLists`, `lhRunHostB`, `lhRunHostFarAChs`, `lhRunHostFarRChs`, `lhRunHostFarA`,
`lhRunHostFarR`, `lhRunHostNear`, `lhRunHostXFlags`, `lhRunHostPcs`, `lhRunHostTopNodes`,
`lhRunHostRestCells`) and the bundled pure mathematical preconditions `LhRunHostFacts` (proved
from `idx.ℓ = .handle`, `Lemma107Pre wallBandStepD idx`, and `lhRunStripPost idx st` in
`BandAlgoLetterHandleRunHostFacts.lean`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Uniform Linear Stage (e) Size Measure -/

/-- Exact linear size measure for Stage (e) (`lhRunHost`), equal to the sum of all Stage (a)–(d)
scalar lengths read directly from the descriptors plus `1`. Every buffer capacity and running time
of Stage (e) is bounded by a numeral constant multiple of `lhRunHostSize idx st`. -/
noncomputable def lhRunHostSize (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let top := 3 * idx.n + 1
  let cellFlat (cs : List Cell) : ℕ :=
    cs.length + (cs.map Cell.ports).flatten.length +
    (cs.map Cell.verts).flatten.length + (cs.map Cell.edges).flatten.length
  let chTot (pc : LetterCrossChordDet) : ℕ := pc.Φ.length + pc.nds.length
  rfA.M.F + (rfR 0).M.F + (rfR 1).M.F + sp.A_sph.F +
  (sp.Xb 0).length + (sp.Yb 0).length + (sp.Λ 0).length +
  (sp.Xb 1).length + (sp.Yb 1).length + (sp.Λ 1).length + sp.Ωc.length +
  (rc 0).inX.length + (rc 1).inX.length + (rc 0).inY.length + (rc 1).inY.length +
  chTot sp.W1 + chTot sp.W2 + chTot sp.W3 + chTot sp.W4 +
  chTot (sp.S1 0) + chTot (sp.S2 0) + chTot (sp.S1 1) + chTot (sp.S2 1) +
  cellFlat cr.ring.outerCells + cellFlat (rc 0).rectCells + cellFlat (rc 1).rectCells +
  cellFlat sp.sphCells + (sp.lv.Γ.getD top []).length + 1

/-! ## 2. Host Skeleton Inputs and Deterministic Objects -/

/-- The 16 chord endpoints `[lhStart, lhEnd]` for `W1, W2, W3, W4, S1 0, S2 0, S1 1, S2 1`. -/
def lhRunHostEnds (sp : LetterHandleSphereDet) : List ℕ :=
  [lhStart sp.W1, lhEnd sp.W1, lhStart sp.W2, lhEnd sp.W2,
   lhStart sp.W3, lhEnd sp.W3, lhStart sp.W4, lhEnd sp.W4,
   lhStart (sp.S1 0), lhEnd (sp.S1 0), lhStart (sp.S2 0), lhEnd (sp.S2 0),
   lhStart (sp.S1 1), lhEnd (sp.S1 1), lhStart (sp.S2 1), lhEnd (sp.S2 1)]

/-- Input to `lhHostLists` for Stage (e). -/
noncomputable def lhRunHostListsIn (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    LhHostListsInput :=
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  ⟨(rc 0).inX, (rc 1).inX, (rc 0).inY, (rc 1).inY, lhRunHostEnds sp⟩

/-- The 8 boundary indices `[iXA0, iXA1, iXB0, iXB1, iYA0, iYA1, iYB0, iYB1]` of
`letterHandleHostDet`. -/
noncomputable def lhRunHostIdxs (idx : Lemma107Idx) (st : LetterHandleStripOut) : List ℕ :=
  lhHostIdxs (lhRunHostListsIn idx st)

/-- The 8 host corners `[c0, c1, c2, c3, c4, c5, c6, c7]` of `letterHandleHostDet`. -/
noncomputable def lhRunHostCorners (idx : Lemma107Idx) (st : LetterHandleStripOut) : List ℕ :=
  lhHostCorners (lhRunHostListsIn idx st)

/-- The 12 edge-subdivision lists of `handleBandSkelDet` in `letterHandleHostDet`. -/
noncomputable def lhRunHostEdgeLists (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    List (List ℕ) :=
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let idxs := lhRunHostIdxs idx st
  let cs := lhRunHostCorners idx st
  let iXA0 := idxs.getD 0 0; let iXA1 := idxs.getD 1 0
  let iXB0 := idxs.getD 2 0; let iXB1 := idxs.getD 3 0
  let iYA0 := idxs.getD 4 0; let iYA1 := idxs.getD 5 0
  let iYB0 := idxs.getD 6 0; let iYB1 := idxs.getD 7 0
  let c0 := cs.getD 0 0; let c1 := cs.getD 1 0; let c2 := cs.getD 2 0; let c3 := cs.getD 3 0
  let c4 := cs.getD 4 0; let c5 := cs.getD 5 0; let c6 := cs.getD 6 0; let c7 := cs.getD 7 0
  let inner (l : List ℕ) (i j : ℕ) : List ℕ := (l.drop (i + 1)).take (j - i - 1)
  [inner (rc 0).inX iXA0 iXA1,
   lcHostSide (sp.Xb 0) c1 sp.W1.nds (sp.Xb 1) c2,
   inner (rc 1).inX iXB0 iXB1,
   lcHostSide (sp.Xb 1) c3 sp.W2.nds (sp.Yb 0) c4,
   inner (rc 0).inY iYA0 iYA1,
   lcHostSide (sp.Yb 0) c5 sp.W3.nds (sp.Yb 1) c6,
   inner (rc 1).inY iYB0 iYB1,
   lcHostSide (sp.Yb 1) c7 sp.W4.nds (sp.Xb 0) c0,
   lcHostSide (sp.Xb 0) c1 (sp.S2 0).nds (sp.Yb 0) c4,
   lcHostSide (sp.Yb 0) c5 (sp.S1 0).nds (sp.Xb 0) c0,
   lcHostSide (sp.Xb 1) c3 (sp.S2 1).nds (sp.Yb 1) c6,
   lcHostSide (sp.Yb 1) c7 (sp.S1 1).nds (sp.Xb 1) c2]

/-- Handle host skeleton `B_host` of `letterHandleHostDet`. -/
noncomputable def lhRunHostB (idx : Lemma107Idx) (st : LetterHandleStripOut) : NodeMap :=
  mkBandSkelDet handleBaseMap handleBaseVCls
    (lhRunHostCorners idx st) (lhRunHostEdgeLists idx st)
    (by simp [lhRunHostEdgeLists])

/-- The 4-chord list for `farA` in `letterHandleHostDet`. -/
def lhRunHostFarAChs (sp : LetterHandleSphereDet) : List (ℕ × ℕ × List ℕ) :=
  [(sp.W1.i1, sp.W1.i2, sp.W1.Φ), (sp.W2.i1, sp.W2.i2, sp.W2.Φ),
   (sp.W3.i1, sp.W3.i2, sp.W3.Φ), (sp.W4.i1, sp.W4.i2, sp.W4.Φ)]

/-- The 2-chord list for `farR φ` in `letterHandleHostDet`. -/
def lhRunHostFarRChs (sp : LetterHandleSphereDet) (φ : Fin 2) : List (ℕ × ℕ × List ℕ) :=
  [((sp.S2 φ).i1, (sp.S2 φ).i2, (sp.S2 φ).Φ), ((sp.S1 φ).i1, (sp.S1 φ).i2, (sp.S1 φ).Φ)]

/-- Deterministic peel tuple `farA_pl` of `letterHandleHostDet`. -/
noncomputable def lhRunHostFarA (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    NodeMap × List ℕ × List ℕ × ℕ :=
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  if hfa : sp.fa < rfA.M.F then
    let tc := lhFarCycleDet rfA.M ⟨sp.fa, hfa⟩ sp.Ωc.length (lhRunHostFarAChs sp)
    lcPeelDet rfA.M tc.1 tc.2
  else (rfA.M, [], [], 0)

/-- Deterministic peel tuple `farR_pl φ` of `letterHandleHostDet`. -/
noncomputable def lhRunHostFarR (idx : Lemma107Idx) (st : LetterHandleStripOut) (φ : Fin 2) :
    NodeMap × List ℕ × List ℕ × ℕ :=
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (ψ : Fin 2) := letterRefineDet (rc ψ).M_rect (rc ψ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  if hfr : (rc φ).f_rect < (rfR φ).M.F then
    let tc := lhFarCycleDet (rfR φ).M ⟨(rc φ).f_rect, hfr⟩ (sp.Λ φ).length
      (lhRunHostFarRChs sp φ)
    lcPeelDet (rfR φ).M tc.1 tc.2
  else ((rfR φ).M, [], [], 0)

/-- Deterministic peel tuple `near_pl` of `letterHandleHostDet`. -/
noncomputable def lhRunHostNear (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    NodeMap × List ℕ × List ℕ × ℕ :=
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let top := sp.lv.Γ.length - 1
  if hft : sp.fOut < sp.A_sph.F then
    lcPeelDet sp.A_sph (lcFlagsFin sp.A_sph (sp.lv.Γ.getD top [])) ⟨sp.fOut, hft⟩
  else (sp.A_sph, [], [], 0)

/-- The four paste alignment flags `(xA, xRA, xRB, xN)` of `letterHandleHostDet`. -/
noncomputable def lhRunHostXFlags (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    ℕ × ℕ × ℕ × ℕ :=
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let cs := lhRunHostCorners idx st
  let es := lhRunHostEdgeLists idx st
  let c0 := cs.getD 0 0; let c1 := cs.getD 1 0; let c2 := cs.getD 2 0; let c4 := cs.getD 4 0
  let sR1 := es.getD 8 []
  let farA := lhRunHostFarA idx st
  let farRA := lhRunHostFarR idx st 0
  let farRB := lhRunHostFarR idx st 1
  let nearP := lhRunHostNear idx st
  let rot (pl : NodeMap × List ℕ × List ℕ × ℕ) (k : ℕ) : ℕ :=
    if h : pl.2.2.2 < pl.1.F then (pl.1.faceStep^[k] ⟨pl.2.2.2, h⟩).1 else 0
  let xA := rot farA (letterSeg (sp.Xb 0) (lhStart sp.W4) c0).length
  let xRA := rot farRA (letterSeg (sp.Xb 0) (lhStart (sp.S1 0)) c0).length
  let xRB := rot farRB (letterSeg (sp.Xb 1) (lhStart (sp.S1 1)) c2).length
  let fOut_near := nearP.2.2.1.getD sp.fOut 0
  let xN := if h : fOut_near < nearP.1.F then
    lcAlignFlag nearP.1 ⟨fOut_near, h⟩ c1 ((sR1 ++ [c4]).headD 0) else 0
  (xA, xRA, xRB, xN)

/-- The 4-piece paste list `[(0, farA, xA), (2, farRA, xRA), (10, farRB, xRB), (32, nearM, xN)]`
for `lhRunPasteRing`. -/
noncomputable def lhRunHostPcs (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    List (ℕ × NodeMap × ℕ) :=
  let (xA, xRA, xRB, xN) := lhRunHostXFlags idx st
  [(0, (lhRunHostFarA idx st).1, xA),
   (2, (lhRunHostFarR idx st 0).1, xRA),
   (10, (lhRunHostFarR idx st 1).1, xRB),
   (32, (lhRunHostNear idx st).1, xN)]

/-- Top-cycle node labels from a sphere map `A` and raw cycle flags `Γ`. -/
def lhRunHostTopNodesOf (A : NodeMap) (Γ : List ℕ) : List ℕ :=
  (lcFlagsFin A Γ).map fun z => A.labN z.1 - 1

/-- Top-cycle node labels `topNodes` for the vortex hole cell of `letterHandleHostDet`. -/
noncomputable def lhRunHostTopNodes (idx : Lemma107Idx) (st : LetterHandleStripOut) : List ℕ :=
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  lhRunHostTopNodesOf sp.A_sph (sp.lv.Γ.getD (3 * idx.n + 1) [])

/-- Non-hole cells `nearCells ++ farACells ++ farRCells 0 ++ farRCells 1` of
`letterHandleHostDet`. -/
noncomputable def lhRunHostRestCells (idx : Lemma107Idx) (st : LetterHandleStripOut) : List Cell :=
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let farA := lhRunHostFarA idx st
  let farRA := lhRunHostFarR idx st 0
  let farRB := lhRunHostFarR idx st 1
  let nearP := lhRunHostNear idx st
  let res := letterPasteRingDet (lhRunHostB idx st) (lhRunHostPcs idx st)
  let mpA := res.2.2.getD 0 id
  let mpRA := res.2.2.getD 1 id
  let mpRB := res.2.2.getD 2 id
  let mpN := res.2.2.getD 3 id
  lhFarCells sp.sphCells sp.sphFaceAs sp.sphFaceAs nearP.2.1 nearP.2.2.1 mpN ++
  lhFarCells cr.ring.outerCells rfA.faceAs rfA.faceBs farA.2.1 farA.2.2.1 mpA ++
  lhFarCells (rc 0).rectCells (rfR 0).faceAs (rfR 0).faceBs farRA.2.1 farRA.2.2.1 mpRA ++
  lhFarCells (rc 1).rectCells (rfR 1).faceAs (rfR 1).faceBs farRB.2.1 farRB.2.2.1 mpRB

/-! ## 3. Bundled Pure Mathematical Preconditions for Stage (e) -/

/-- All pure mathematical preconditions required by Stage (e) (`lhRunHost`), proved once from
`idx.ℓ = .handle`, `Lemma107Pre wallBandStepD idx`, and `lhRunStripPost idx st` in
`BandAlgoLetterHandleRunHostFacts.lean`. -/
structure LhRunHostFacts (idx : Lemma107Idx) (st : LetterHandleStripOut) : Prop where
  hLists :
    let cr := letterHandleCropDet idx
    let rc := letterHandleRectDet idx cr st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let idxs := lhRunHostIdxs idx st
    let cs := lhRunHostCorners idx st
    let es := lhRunHostEdgeLists idx st
    let c0 := cs.getD 0 0; let c1 := cs.getD 1 0; let c2 := cs.getD 2 0; let c3 := cs.getD 3 0
    let c4 := cs.getD 4 0; let c5 := cs.getD 5 0; let c6 := cs.getD 6 0; let c7 := cs.getD 7 0
    0 < sp.W1.nds.length ∧ 0 < sp.W2.nds.length ∧
    0 < sp.W3.nds.length ∧ 0 < sp.W4.nds.length ∧
    0 < (sp.S1 0).nds.length ∧ 0 < (sp.S2 0).nds.length ∧
    0 < (sp.S1 1).nds.length ∧ 0 < (sp.S2 1).nds.length ∧
    idxs.getD 0 0 < (rc 0).inX.length ∧ idxs.getD 1 0 < (rc 0).inX.length ∧
    idxs.getD 2 0 < (rc 1).inX.length ∧ idxs.getD 3 0 < (rc 1).inX.length ∧
    idxs.getD 4 0 < (rc 0).inY.length ∧ idxs.getD 5 0 < (rc 0).inY.length ∧
    idxs.getD 6 0 < (rc 1).inY.length ∧ idxs.getD 7 0 < (rc 1).inY.length ∧
    (sp.Xb 0).idxOf c0 < (sp.Xb 0).length ∧ (sp.Xb 0).idxOf c1 < (sp.Xb 0).length ∧
    (sp.Xb 1).idxOf c2 < (sp.Xb 1).length ∧ (sp.Xb 1).idxOf c3 < (sp.Xb 1).length ∧
    (sp.Yb 0).idxOf c4 < (sp.Yb 0).length ∧ (sp.Yb 0).idxOf c5 < (sp.Yb 0).length ∧
    (sp.Yb 1).idxOf c6 < (sp.Yb 1).length ∧ (sp.Yb 1).idxOf c7 < (sp.Yb 1).length ∧
    (sp.Xb 0).idxOf (lhEnd sp.W1) < (sp.Xb 0).length ∧
    (sp.Xb 1).idxOf (lhStart sp.W1) < (sp.Xb 1).length ∧
    (sp.Xb 1).idxOf (lhEnd sp.W2) < (sp.Xb 1).length ∧
    (sp.Yb 0).idxOf (lhStart sp.W2) < (sp.Yb 0).length ∧
    (sp.Yb 0).idxOf (lhEnd sp.W3) < (sp.Yb 0).length ∧
    (sp.Yb 1).idxOf (lhStart sp.W3) < (sp.Yb 1).length ∧
    (sp.Yb 1).idxOf (lhEnd sp.W4) < (sp.Yb 1).length ∧
    (sp.Xb 0).idxOf (lhStart sp.W4) < (sp.Xb 0).length ∧
    (sp.Xb 0).idxOf (lhEnd (sp.S2 0)) < (sp.Xb 0).length ∧
    (sp.Yb 0).idxOf (lhStart (sp.S2 0)) < (sp.Yb 0).length ∧
    (sp.Yb 0).idxOf (lhEnd (sp.S1 0)) < (sp.Yb 0).length ∧
    (sp.Xb 0).idxOf (lhStart (sp.S1 0)) < (sp.Xb 0).length ∧
    (sp.Xb 1).idxOf (lhEnd (sp.S2 1)) < (sp.Xb 1).length ∧
    (sp.Yb 1).idxOf (lhStart (sp.S2 1)) < (sp.Yb 1).length ∧
    (sp.Yb 1).idxOf (lhEnd (sp.S1 1)) < (sp.Yb 1).length ∧
    (sp.Xb 1).idxOf (lhStart (sp.S1 1)) < (sp.Xb 1).length ∧
    (∀ c ∈ cs, c < idx.S.graph.n) ∧ (∀ u ∈ es.flatten, u < idx.S.graph.n)
  hFarA :
    let cr := letterHandleCropDet idx
    let rc := letterHandleRectDet idx cr st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let farA := lhRunHostFarA idx st
    ∃ hfa : sp.fa < rfA.M.F,
      let tc := lhFarCycleDet rfA.M ⟨sp.fa, hfa⟩ sp.Ωc.length (lhRunHostFarAChs sp)
      rfA.M.IsValid ∧ rfA.M.eulerChar = 2 ∧
      0 < sp.Ωc.length ∧
      (∀ c ∈ lhRunHostFarAChs sp, c.1 < sp.Ωc.length ∧ c.2.1 < sp.Ωc.length ∧
        ∀ z ∈ c.2.2, z < rfA.M.F) ∧
      rfA.M.toMap.IsCycle tc.1 ∧
      farA.1.F ≤ rfA.M.F ∧ farA.2.2.2 < farA.1.F ∧
      farA.2.1.length = rfA.M.F ∧ farA.2.2.1.length = rfA.M.F ∧
      (∀ u ∈ farA.2.2.1, u < farA.1.F) ∧
      cr.ring.outer_out < rfA.M.F ∧
      rfA.faceAs.length = cr.ring.outerCells.length ∧
      rfA.faceBs.length = cr.ring.outerCells.length ∧
      (∀ u ∈ rfA.faceAs, u < rfA.M.F) ∧ (∀ u ∈ rfA.faceBs, u < rfA.M.F)
  hFarR : ∀ φ : Fin 2,
    let cr := letterHandleCropDet idx
    let rc := letterHandleRectDet idx cr st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (ψ : Fin 2) := letterRefineDet (rc ψ).M_rect (rc ψ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let farR := lhRunHostFarR idx st φ
    ∃ hfr : (rc φ).f_rect < (rfR φ).M.F,
      let tc := lhFarCycleDet (rfR φ).M ⟨(rc φ).f_rect, hfr⟩ (sp.Λ φ).length
        (lhRunHostFarRChs sp φ)
      (rfR φ).M.IsValid ∧ (rfR φ).M.eulerChar = 2 ∧
      0 < (sp.Λ φ).length ∧
      (∀ c ∈ lhRunHostFarRChs sp φ, c.1 < (sp.Λ φ).length ∧ c.2.1 < (sp.Λ φ).length ∧
        ∀ z ∈ c.2.2, z < (rfR φ).M.F) ∧
      (rfR φ).M.toMap.IsCycle tc.1 ∧
      farR.1.F ≤ (rfR φ).M.F ∧ farR.2.2.2 < farR.1.F ∧
      farR.2.1.length = (rfR φ).M.F ∧ farR.2.2.1.length = (rfR φ).M.F ∧
      (∀ u ∈ farR.2.2.1, u < farR.1.F) ∧
      (rfR φ).faceAs.length = (rc φ).rectCells.length ∧
      (rfR φ).faceBs.length = (rc φ).rectCells.length ∧
      (∀ u ∈ (rfR φ).faceAs, u < (rfR φ).M.F) ∧ (∀ u ∈ (rfR φ).faceBs, u < (rfR φ).M.F)
  hNear :
    let cr := letterHandleCropDet idx
    let rc := letterHandleRectDet idx cr st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let nearP := lhRunHostNear idx st
    let Γ_top := sp.lv.Γ.getD (3 * idx.n + 1) []
    sp.fOut < sp.A_sph.F ∧
    sp.A_sph.IsValid ∧ sp.A_sph.eulerChar = 2 ∧
    sp.lv.Γ.length = 3 * idx.n + 2 ∧
    (∀ z ∈ Γ_top, z < sp.A_sph.F) ∧
    sp.A_sph.toMap.IsCycle (lcFlagsFin sp.A_sph Γ_top) ∧
    nearP.1.F ≤ sp.A_sph.F ∧
    nearP.2.2.1.getD sp.fOut 0 < nearP.1.F ∧
    nearP.2.2.2 < nearP.1.F ∧
    nearP.2.1.length = sp.A_sph.F ∧ nearP.2.2.1.length = sp.A_sph.F ∧
    (∀ u ∈ nearP.2.2.1, u < nearP.1.F) ∧
    sp.sphFaceAs.length = sp.sphCells.length ∧
    (∀ u ∈ sp.sphFaceAs, u < sp.A_sph.F)
  hPaste :
    let cr := letterHandleCropDet idx
    let rc := letterHandleRectDet idx cr st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let hs := letterHandleHostDet cr rc rfA rfR sp
    let B := lhRunHostB idx st
    let pcs := lhRunHostPcs idx st
    let res := letterPasteRingDet B pcs
    let farA := lhRunHostFarA idx st
    let nearP := lhRunHostNear idx st
    let outer_H := (res.2.2.getD 0 id) (farA.2.2.1.getD cr.ring.outer_out 0)
    let hole_H := (res.2.2.getD 3 id) nearP.2.2.2
    let holeCell : Cell := ⟨lhRunHostTopNodes idx st, lhRunHostTopNodes idx st, [], hole_H⟩
    LhRunPasteRingValid B pcs ∧
    hs.H = (lhHostRend res.1 outer_H holeCell (lhRunHostRestCells idx st)).H ∧
    hs.holeIdx.1 = 0 ∧
    outer_H < res.1.F ∧ hole_H < res.1.F
  hStarts :
    let cr := letterHandleCropDet idx
    let rc := letterHandleRectDet idx cr st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    lhStart sp.W4 < idx.S.graph.n ∧
    lhStart (sp.S1 0) < idx.S.graph.n ∧
    lhStart (sp.S1 1) < idx.S.graph.n

end

end MinorDecomp
