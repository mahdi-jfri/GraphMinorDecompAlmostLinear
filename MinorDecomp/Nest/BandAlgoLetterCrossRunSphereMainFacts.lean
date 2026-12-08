/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunMainAux
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereSpecs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts6
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereChordOk
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Pure Main Facts, Input Constructors, and Space/Cost Bounds (`BandAlgoLetterCrossRunSphereMainFacts`)

Pure mathematical facts bridging `lcRunMainSphereSpec`'s preconditions to Stage (d) (`lcRunSphere`,
calls 18–21 of the crosscap band algorithm):

1. **Input constructors**: `lcRunSphPrepIn`, `lcRunSphChordsIn`, `lcRunSphMapIn`,
   `lcRunSphLevelsIn`, and `lcRunSphDescBIn` building the sub-procedure input records from
   `(idx, st, ptCrop, ptRect, ptRef, hp)` with uniform stage size `S = lcRunSphereSize idx st`.
2. **Stage facts, header reads, and `LcRunSphChordOk`**: derives `LcRunSphereFacts idx st`,
   `LcRunSphChordOk idx st`, cylinder/crop header values (`s, K, r, nG, mG, cylLen`), and
   `S`-tightened bounds (replacing `lcRunStageSize` by `lcRunSphereSize`, which omits
   `idx.linkEnc.length`).
3. **Space and cost bounds**: `lcRunSph_space_le` (`lcRunSphereTotalSpace ≤ lcRunSphereSpace`)
   and `lcRunSph_cost_le` (total Stage (d) cost `≤ lcRunSphereCost`).
4. **Precondition bridges for Prep and Chords**: `lcRunSph_prep_pre` and `lcRunSph_chords_pre`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Sub-Procedure Input Constructors -/

@[expose] public section

/-- Time cost of the constant-time Stage (d) size-reader `lcRunSphereTopInit`. -/
def lcRunSphereTopInitCost : ℕ := 320

/-- `LcRunSpherePrepInput` built from the Stage (a)–(c) deterministic outputs and pointers. -/
noncomputable def lcRunSphPrepIn (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs) :
    LcRunSpherePrepInput :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  { nG := idx.S.graph.n
    mG := idx.S.graph.m
    Ω_g := cr.Ω_g
    M_A := rf.M_A
    M_R := rf.M_R
    outerCells := cr.outerCells
    rectCells := rc2.rectCells
    rails_S := rc2.rails_S
    dCrop := lcRunCropDesc idx ptCrop
    dRect := lcRunRectDesc idx st ptRect
    dRef := lcRunRefineDesc idx st ptRef }

/-- `BuildChordPiecesInput` for Call 18 (`lcRunSphereChords`) with uniform stage size
`S = lcRunSphereSize idx st`. -/
noncomputable def lcRunSphBuildChordsIn (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hHole : (letterCrossCropDet idx).hole_out <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F)
    (hfRect : (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F) :
    BuildChordPiecesInput :=
  let G := idx.S.graph
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let S := lcRunSphereSize idx st
  let ex := 3 * idx.n + 2
  let aS := 2 + ex
  let bS := 8 * idx.n - 3 - ex
  let jA := rc2.selAll.getD aS 0
  let jB := rc2.selAll.getD bS 0
  let Ci := if h : cr.g + 1 + ex < idx.s then idx.C ⟨cr.g + 1 + ex, h⟩ else ⟨[], []⟩
  let radXa := if h : jA < idx.K then idx.P ⟨jA, h⟩ else ⟨[], []⟩
  let radYa := if h : idx.r + jA < idx.K then idx.P ⟨idx.r + jA, h⟩ else ⟨[], []⟩
  let radXb := if h : jB < idx.K then idx.P ⟨jB, h⟩ else ⟨[], []⟩
  let radYb := if h : idx.r + jB < idx.K then idx.P ⟨idx.r + jB, h⟩ else ⟨[], []⟩
  { banks := {
      Ω_g := cr.Ω_g, x0 := cr.x0, x1 := rc2.x1, xR := rc2.xR, y1 := rc2.y1, yR := rc2.yR
      inX := rc2.inX, inY := rc2.inY, inR := rc2.inR, inL := rc2.inL
      M_A := rf.M_A, hole_out := cr.hole_out, hHole := hHole }
    paths := {
      nG := G.n, Ci := Ci, omMask := markListMask G.n cr.Ω_g
      radXa := radXa, radYa := radYa, radXb := radXb, radYb := radYb
      capW1V := 4 * S, capW1E := 4 * S, capW2V := 4 * S, capW2E := 4 * S }
    railA := rc2.rails_S.getD aS ⟨[], []⟩
    railB := rc2.rails_S.getD bS ⟨[], []⟩
    M_R := rf.M_R, f_rect := rc2.f_rect, hfRect := hfRect
    isNodeA := lcNodeMaskDet rf.M_A G.n
    edgeCellA := lcEdgeCellTabDet cr.outerCells G.m
    chordTabA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
    isNodeR := lcNodeMaskDet rf.M_R G.n
    edgeCellR := lcEdgeCellTabDet rc2.rectCells G.m
    chordTabR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
    rTankW1 := 0, rTankS1 := 0, rTankW2 := 0, rTankS2 := 0
    capFlat := 20 * S }

/-- `LcRunSphereChordsInput` built from `(idx, st, ptCrop, ptRect, ptRef)`. -/
noncomputable def lcRunSphChordsIn (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs)
    (hHole : (letterCrossCropDet idx).hole_out <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F)
    (hfRect : (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F) :
    LcRunSphereChordsInput :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  { x := lcRunSphBuildChordsIn idx st hHole hfRect
    ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    rails_S := rc2.rails_S
    selAll := rc2.selAll
    dCrop := lcRunCropDesc idx ptCrop
    dRect := lcRunRectDesc idx st ptRect
    dRef := lcRunRefineDesc idx st ptRef
    s := idx.s, K := idx.K, r := idx.r, g := cr.g, n := idx.n
    nG := idx.S.graph.n, mG := idx.S.graph.m
    S := lcRunSphereSize idx st }

/-- `LcRunSphereMapInput` built from `(idx, st, ptCrop, ptRect, ptRef)` and the chord-pieces
output of `lcRunSphBuildChordsIn`. -/
noncomputable def lcRunSphMapIn (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs)
    (hHole : (letterCrossCropDet idx).hole_out <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F)
    (hfRect : (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F) :
    LcRunSphereMapInput :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let x := lcRunSphBuildChordsIn idx st hHole hfRect
  let dA := twoPiecesADerived (buildChordPiecesTwoA x)
  let dR := twoPiecesRDerived (buildChordPiecesTwoR x)
  let inW1 := dA.2.2.2.2.1
  let inW2 := dA.2.2.2.2.2
  let inS1 := dR.2.1
  let inS2 := dR.2.2
  let rOut := buildChordPiecesRingOut x
  let rIn := runRing4Input rOut
  let sp := letterCrossSphereDet idx cr rc2 rf
  { corners := lcCrossRing4Corners rIn
    edges := lcCrossRing4Edges rIn
    M0 := sp.W1.piece, M1 := sp.S1.piece, M2 := sp.W2.piece, M3 := sp.S2.piece
    meta0 := lcPieceMeta inW1, meta1 := lcPieceMeta inS1
    meta2 := lcPieceMeta inW2, meta3 := lcPieceMeta inS2
    g0 := rOut.g0, g1 := rOut.g1, g2 := rOut.g2, g3 := rOut.g3
    otn0 := sp.W1.otn, otn1 := sp.S1.otn, otn2 := sp.W2.otn, otn3 := sp.S2.otn
    side0 := sp.W1.side, side1 := sp.S1.side, side2 := sp.W2.side, side3 := sp.S2.side
    outerCells := cr.outerCells, rectCells := rc2.rectCells
    fAsA := rf.faceAs_A, fBsA := rf.faceBs_A
    chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
    fAsR := rf.faceAs_R, fBsR := rf.faceBs_R
    chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
    dCrop := lcRunCropDesc idx ptCrop
    dRect := lcRunRectDesc idx st ptRect
    dRef := lcRunRefineDesc idx st ptRef
    FA := rf.M_A.F, FR := rf.M_R.F
    nG := idx.S.graph.n, mG := idx.S.graph.m
    S := lcRunSphereSize idx st
    pFaceA := ptCrop.pOutFace, pPFA := ptCrop.pOutPF, pPOA := ptCrop.pOutPO
    pVFA := ptCrop.pOutVF, pVOA := ptCrop.pOutVO, pEFA := ptCrop.pOutEF, pEOA := ptCrop.pOutEO
    pFAA := ptRef.pFaceAsA, pFBA := ptRef.pFaceBsA, pChA := ptRef.pChordA
    pFaceR := ptRect.pRectFace, pPFR := ptRect.pRectPF, pPOR := ptRect.pRectPO
    pVFR := ptRect.pRectVF, pVOR := ptRect.pRectVO, pEFR := ptRect.pRectEF, pEOR := ptRect.pRectEO
    pFAR := ptRef.pFaceAsR, pFBR := ptRef.pFaceBsR, pChR := ptRef.pChordR }

/-- `LcRunSphereLevelsInput` built from `(idx, st, ptCrop, ptRect)`. -/
noncomputable def lcRunSphLevelsIn (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) : LcRunSphereLevelsInput :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  { ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    dCrop := lcRunCropDesc idx ptCrop
    dRect := lcRunRectDesc idx st ptRect
    bX0 := cr.bX0, bY0 := cr.bY0, selAll := rc2.selAll, rails_S := rc2.rails_S
    A_sph := sp.A_sph, fOpen := sp.fOpen, fOut := sp.fOut
    sphCells := sp.sphCells, sphFaceAs := sp.sphFaceAs
    sphChord := lcRunSphChordTab idx st
    s := idx.s, K := idx.K, r := idx.r, g := cr.g, n := idx.n
    nG := idx.S.graph.n, mG := idx.S.graph.m
    S := lcRunSphereSize idx st
    pBX0 := ptCrop.pBX0, pBY0 := ptCrop.pBY0
    pSelAll := ptRect.pSelAll, pRailsS := ptRect.pRailsS }

/-- `LcRunSphereDescBInput` built from `(idx, st, ptRect, hp)` and the chord-piece metadata. -/
noncomputable def lcRunSphDescBIn (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptRect : LcRunRectPtrs) (hp : ℕ)
    (hHole : (letterCrossCropDet idx).hole_out <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F)
    (hfRect : (letterCrossRectDet idx (letterCrossCropDet idx) st).f_rect <
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F) :
    LcRunSphereDescBInput :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let x := lcRunSphBuildChordsIn idx st hHole hfRect
  let dA := twoPiecesADerived (buildChordPiecesTwoA x)
  let dR := twoPiecesRDerived (buildChordPiecesTwoR x)
  let S := lcRunSphereSize idx st
  { hp := hp, n := idx.n, nG := idx.S.graph.n, mG := idx.S.graph.m, S := S
    pref40 := (LcRunSphereDescAInput.mk hp idx.n idx.S.graph.n idx.S.graph.m S).words
    dRect := lcRunRectDesc idx st ptRect
    lenInX := rc2.inX.length, lenInR := rc2.inR.length
    lenInY := rc2.inY.length, lenInL := rc2.inL.length
    fa := sp.fa, lenInG1 := sp.inG1.length, lenInG2 := sp.inG2.length
    fSph := sp.A_sph.F, fOpen := sp.fOpen, fOut := sp.fOut
    meta0 := lcPieceMeta dA.2.2.2.2.1, meta1 := lcPieceMeta dR.2.1
    meta2 := lcPieceMeta dA.2.2.2.2.2, meta3 := lcPieceMeta dR.2.2
    kc := sp.sphCells.length
    tp := (sp.sphCells.map Cell.ports).flatten.length
    tv := (sp.sphCells.map Cell.verts).flatten.length
    te := (sp.sphCells.map Cell.edges).flatten.length
    dvTot := (sp.D.map Cycle.verts).flatten.length
    deTot := (sp.D.map Cycle.edges).flatten.length
    gamTot := sp.Γ.flatten.length }

end

/-! ## 2. Cylinder/Crop Header Reads and `LcRunSphereSize` Tight Bounds -/

section HeaderAndSize

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet lcRunRing4B4 lcCrossRing4Edges lcCrossRing4Corners

public section

/-- Pure cylinder and restriction-transaction header facts read at the start of `lcRunSphere`:
`idx.cylEnc[0] = kParts`, `idx.cylEnc[1 + kParts] = idx.cylEnc.length`,
part 0 gives `(idx.s, idx.K)`, part 1 gives `(idx.S.graph.n, idx.S.graph.m)`, and
word 0 of `cr.P_crop.encode` gives `idx.r`. -/
theorem lcRunSph_header_facts (idx : Lemma107Idx) (_hℓ : idx.ℓ = .crosscap)
    (_hpre : Lemma107Pre wallBandStepD idx) {st : LetterCrossStripOut}
    (hval : LcRunValidStrip idx st) :
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let cr := letterCrossCropDet idx
    0 < idx.cylEnc.length ∧
    1 + ls.length < idx.cylEnc.length ∧
    idx.cylEnc[0]'(by unfold Lemma107Idx.cylEnc encodeCylinder encParts; simp) = ls.length ∧
    idx.cylEnc[1 + ls.length]'(by
      unfold Lemma107Idx.cylEnc encodeCylinder; rw [encParts_length]; dsimp only [ls]; wr_omega) =
      idx.cylEnc.length ∧
    (∃ s0 s1,
      ∃ (h1 : 1 < idx.cylEnc.length) (h2 : 2 < idx.cylEnc.length)
        (hs0 : s0 + 1 < idx.cylEnc.length) (hs1 : s1 + 1 < idx.cylEnc.length),
      idx.cylEnc[1]'h1 = s0 ∧
      idx.cylEnc[2]'h2 = s1 ∧
      idx.cylEnc[s0]'(by wr_omega) = idx.s ∧
      idx.cylEnc[s0 + 1]'hs0 = idx.K ∧
      idx.cylEnc[s1]'(by wr_omega) = idx.S.graph.n ∧
      idx.cylEnc[s1 + 1]'hs1 = idx.S.graph.m) ∧
    0 < cr.P_crop.encode.length ∧
    cr.P_crop.encode[0]'(by simp [Transaction.encode]) = idx.r := by
  obtain ⟨hn, hs, hc_room, hK, cc, -⟩ := hval
  dsimp only
  wr_set ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hEnc : idx.cylEnc = encParts ls := rfl
  have hls_len : 9 ≤ ls.length := by
    simp only [ls, cylParts, List.length_append, List.length_cons, List.length_nil]; wr_omega
  have hLen : idx.cylEnc.length = ls.length + 2 + (ls.map List.length).sum := by
    rw [hEnc, encParts_length]
  have h0 : idx.cylEnc[0]'(by wr_omega) = ls.length := by
    have := encParts_getD_zero ls
    rw [List.getD_eq_getElem _ _ (by rw [encParts_length]; wr_omega)] at this
    exact this
  have hEnd : idx.cylEnc[1 + ls.length]'(by wr_omega) = idx.cylEnc.length := by
    have h1 := encParts_getD_start ls (i := ls.length) le_rfl
    rw [List.getD_eq_getElem _ _ (by rw [encParts_length]; wr_omega), partStart_length] at h1
    simpa [hEnc, Nat.add_comm] using h1
  have hS0 : idx.cylEnc[1]'(by wr_omega) = partStart ls 0 := by
    have h1 := encParts_getD_start ls (i := 0) (Nat.zero_le _)
    rw [List.getD_eq_getElem _ _ (by rw [encParts_length]; wr_omega)] at h1
    exact h1
  have hS1 : idx.cylEnc[2]'(by wr_omega) = partStart ls 1 := by
    have h1 := encParts_getD_start ls (i := 1) (by wr_omega)
    rw [List.getD_eq_getElem _ _ (by rw [encParts_length]; wr_omega)] at h1
    exact h1
  have hls0 : ls.getD 0 [] = [idx.s, idx.K, idx.R.cells.length] := by simp [ls, cylParts]
  have hls0' : ls[0]?.getD [] = [idx.s, idx.K, idx.R.cells.length] := by
    simpa [List.getD_eq_getElem?_getD] using hls0
  have hp0_lt : partStart ls 0 + 3 ≤ idx.cylEnc.length := by
    have h := partStart_add_le ls (i := 0) (by wr_omega)
    rw [hls0] at h; simpa [hEnc] using h
  have hp0_0 : idx.cylEnc[partStart ls 0]'(by wr_omega) = idx.s := by
    have h := encParts_getD_part ls (i := 0) (j := 0) (by wr_omega) (by rw [hls0]; simp)
    rw [List.getD_eq_getElem _ _ (by rw [← hEnc]; wr_omega)] at h
    simpa [hEnc, hls0'] using h
  have hp0_1 : idx.cylEnc[partStart ls 0 + 1]'(by wr_omega) = idx.K := by
    have h := encParts_getD_part ls (i := 0) (j := 1) (by wr_omega) (by rw [hls0]; simp)
    rw [List.getD_eq_getElem _ _ (by rw [← hEnc]; wr_omega)] at h
    simpa [hEnc, hls0'] using h
  obtain ⟨sG, h2lt, hGlt, hsG, hgn, hgm⟩ := lcRunMain_cyl_gn_gm idx
  have hsG_eq : sG = partStart ls 1 := by rw [← hsG, hS1]
  have hp1_lt : partStart ls 1 + 1 < idx.cylEnc.length := hsG_eq ▸ hGlt
  have hPcrop_len : (letterCrossCropDet idx).P_crop.paths.length = idx.r := by
    rw [cc.hP_crop_eq]; exact letterCropTx_length ..
  have h1ls : 1 + ls.length < idx.cylEnc.length := by wr_omega
  refine ⟨by wr_omega, h1ls, h0, hEnd,
    ⟨partStart ls 0, partStart ls 1, by wr_omega, by wr_omega, by wr_omega, hp1_lt,
      hS0, hS1, hp0_0, hp0_1, by simpa [hsG_eq] using hgn, by simpa [hsG_eq] using hgm⟩,
    by simp [Transaction.encode], ?_⟩
  simp only [Transaction.encode, List.getElem_cons_zero, hPcrop_len]

/-- Elementary inequalities relating `lcRunSphereSize idx st` to all Stage (a)–(c) sizes and
showing `lcRunSphereSize idx st ≤ lcRunStageSize idx st`. -/
theorem lcRunSph_S_basic (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hF : LcRunSphereFacts idx st) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let S := lcRunSphereSize idx st
    11 ≤ S ∧ S ≤ lcRunStageSize idx st ∧
    idx.cylEnc.length ≤ S ∧ idx.n ≤ S ∧
    idx.S.graph.n ≤ S ∧ idx.S.graph.m ≤ S ∧
    cr.Ω_g.length ≤ S ∧ rf.M_A.F ≤ S ∧ rf.M_R.F ≤ S ∧
    cr.outerCells.length ≤ S ∧ rc2.rectCells.length ≤ S ∧
    (cr.outerCells.map Cell.ports).flatten.length ≤ S ∧
    (cr.outerCells.map Cell.verts).flatten.length ≤ S ∧
    (cr.outerCells.map Cell.edges).flatten.length ≤ S ∧
    (rc2.rectCells.map Cell.ports).flatten.length ≤ S ∧
    (rc2.rectCells.map Cell.verts).flatten.length ≤ S ∧
    (rc2.rectCells.map Cell.edges).flatten.length ≤ S ∧
    (Transaction.mk rc2.rails_S).encode.length ≤ S ∧
    rc2.inX.length ≤ S ∧ rc2.inY.length ≤ S ∧ rc2.inR.length ≤ S ∧ rc2.inL.length ≤ S ∧
    rc2.Zl.length ≤ S := by
  have hn10 := hF.hn10
  have hCB := hF.hCylBounds
  unfold lcRunSphereSize lcRunStageSize
  dsimp only
  wr_omega

/-- Helper: `(lcCycleArcAvoiding C u v avoid).edges.length ≤ C.verts.length` when
`C.edges.length = C.verts.length`. -/
private lemma lcRunSph_arcAvoiding_len_le (C : Cycle) (u v : ℕ) (avoid : List ℕ) :
    (lcCycleArcAvoiding C u v avoid).edges.length ≤ C.verts.length ∧
    (lcCycleArcAvoiding C u v avoid).verts.length ≤ C.verts.length + 1 ∧
    (lcCycleArcAvoiding C u v avoid).verts.length ≤ (lcCycleArcAvoiding C u v avoid).edges.length + 1 := by
  unfold lcCycleArcAvoiding
  dsimp only
  have hiu : C.verts.idxOf u ≤ C.verts.length := List.idxOf_le_length
  have hiv : C.verts.idxOf v ≤ C.verts.length := List.idxOf_le_length
  split_ifs <;> simp only [List.length_reverse, List.length_map, List.length_range] <;> wr_omega

/-- Helper: `(lcChordPathDet r1 a1 f1 arc r2 a2 f2).verts.length` and `.edges.length` bound. -/
private lemma lcChordPathDet_len_le (r1 : Path) (a1 f1 : ℕ) (arc : Path) (r2 : Path) (a2 f2 : ℕ)
    (hf1 : f1 < r1.verts.length) (hf2 : f2 < r2.verts.length)
    (hr1e : r1.edges.length + 1 = r1.verts.length)
    (hr2e : r2.edges.length + 1 = r2.verts.length)
    (harc : arc.verts.length ≤ arc.edges.length + 1) :
    (lcChordPathDet r1 a1 f1 arc r2 a2 f2).verts.length ≤
      r1.verts.length + arc.edges.length + r2.verts.length + 1 ∧
    (lcChordPathDet r1 a1 f1 arc r2 a2 f2).edges.length ≤
      r1.verts.length + arc.edges.length + r2.verts.length := by
  unfold lcChordPathDet
  simp only [Path.append, Path.reverse, Path.subpath, List.length_append, List.length_reverse,
    List.length_tail, List.length_map, List.length_range]
  wr_omega

/-- Bundled `S`-tight bounds (with `S = lcRunSphereSize idx st`, omitting `idx.linkEnc.length`)
for Stage (d) chord paths, cycle-4 edges, `B4.F`, and `A_sph.F`. -/
structure LcRunSphSBoundsOf (idx : Lemma107Idx)
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet)
    (sp : LetterCrossSphereDet) (S : ℕ) (hg_room : cr.g + 3 * idx.n + 3 < idx.s) : Prop where
  hW1V :
    let ex := 3 * idx.n + 2; let aS := 2 + ex; let bS := 8 * idx.n - 3 - ex
    let Ci := idx.C ⟨cr.g + 1 + ex, by dsimp only [ex]; wr_omega⟩
    let rMask := markListMask idx.S.graph.n Ci.verts
    let omMask := markListMask idx.S.graph.n cr.Ω_g
    let jA := rc2.selAll.getD aS 0; let jB := rc2.selAll.getD bS 0
    let radXa := if h : jA < idx.K then idx.P ⟨jA, h⟩ else ⟨[], []⟩
    let radYa := if h : idx.r + jA < idx.K then idx.P ⟨idx.r + jA, h⟩ else ⟨[], []⟩
    let radXb := if h : jB < idx.K then idx.P ⟨jB, h⟩ else ⟨[], []⟩
    let radYb := if h : idx.r + jB < idx.K then idx.P ⟨idx.r + jB, h⟩ else ⟨[], []⟩
    let axA := lastIdxInMask rMask radXa.verts; let ayA := lastIdxInMask rMask radYa.verts
    let axB := lastIdxInMask rMask radXb.verts; let ayB := lastIdxInMask rMask radYb.verts
    let fYA := bandCutDet radYa omMask; let fXB := bandCutDet radXb omMask
    let uA := radXa.verts.getD axA 0; let vA := radYa.verts.getD ayA 0
    let uB := radXb.verts.getD axB 0; let vB := radYb.verts.getD ayB 0
    let arcG := lcCycleArcAvoiding Ci uB vA [uA, vB]
    let pathW1 := lcChordPathDet radYa ayA fYA arcG radXb axB fXB
    pathW1.verts.length ≤ 4 * S ∧ pathW1.edges.length ≤ 4 * S
  hW2V :
    let ex := 3 * idx.n + 2; let aS := 2 + ex; let bS := 8 * idx.n - 3 - ex
    let Ci := idx.C ⟨cr.g + 1 + ex, by dsimp only [ex]; wr_omega⟩
    let rMask := markListMask idx.S.graph.n Ci.verts
    let omMask := markListMask idx.S.graph.n cr.Ω_g
    let jA := rc2.selAll.getD aS 0; let jB := rc2.selAll.getD bS 0
    let radXa := if h : jA < idx.K then idx.P ⟨jA, h⟩ else ⟨[], []⟩
    let radYa := if h : idx.r + jA < idx.K then idx.P ⟨idx.r + jA, h⟩ else ⟨[], []⟩
    let radXb := if h : jB < idx.K then idx.P ⟨jB, h⟩ else ⟨[], []⟩
    let radYb := if h : idx.r + jB < idx.K then idx.P ⟨idx.r + jB, h⟩ else ⟨[], []⟩
    let axA := lastIdxInMask rMask radXa.verts; let ayA := lastIdxInMask rMask radYa.verts
    let axB := lastIdxInMask rMask radXb.verts; let ayB := lastIdxInMask rMask radYb.verts
    let fXA := bandCutDet radXa omMask; let fYB := bandCutDet radYb omMask
    let uA := radXa.verts.getD axA 0; let vA := radYa.verts.getD ayA 0
    let uB := radXb.verts.getD axB 0; let vB := radYb.verts.getD ayB 0
    let arcW := lcCycleArcAvoiding Ci vB uA [uB, vA]
    let pathW2 := lcChordPathDet radXa axA fXA arcW radYb ayB fYB
    pathW2.verts.length ≤ 4 * S ∧ pathW2.edges.length ≤ 4 * S
  hFlatLe :
    let rIn : CrossRing4ListsInput :=
      ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
        sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * S⟩
    (lcCrossRing4Edges rIn).flatten.length ≤ 20 * S
  hW1nds : sp.W1.nds.length ≤ 4 * S
  hS1nds : sp.S1.nds.length ≤ S
  hW2nds : sp.W2.nds.length ≤ 4 * S
  hS2nds : sp.S2.nds.length ≤ S
  hAsphF : sp.A_sph.F ≤ 84 * S + 48
  hB4F :
    let rIn : CrossRing4ListsInput :=
      ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
        sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * S⟩
    (lcRunRing4B4 (lcCrossRing4Corners rIn) (lcCrossRing4Edges rIn)
      (by unfold lcCrossRing4Edges; simp)).F ≤ 80 * S + 48

/-- Plain-FVar helper proving `LcRunSphSBoundsOf` for any `S` dominating the Stage (a)–(c) sizes. -/
private theorem lcRunSph_ring4_and_paths_le_S_fvar (idx : Lemma107Idx)
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet)
    (sp : LetterCrossSphereDet) (chTab : List ℕ) (S_big S : ℕ)
    (hF : LcRunSphereFactsOf idx cr rc2 rf sp chTab S_big)
    (_hS11 : 11 ≤ S)
    (hScyl : idx.cylEnc.length ≤ S)
    (hSMA : rf.M_A.F ≤ S) (hSMR : rf.M_R.F ≤ S)
    (hSrails : (Transaction.mk rc2.rails_S).encode.length ≤ S)
    (hSumR : rc2.inX.length + rc2.inY.length + rc2.inR.length + rc2.inL.length +
      cr.Ω_g.length + 11 ≤ S) :
    LcRunSphSBoundsOf idx cr rc2 rf sp S hF.hg_room := by
  have hn10 := hF.hn10
  have h2r := hF.h2r_K
  have hgr := hF.hg_room
  have hsel := hF.hSelAll
  have hch := hF.hChordsEx
  have hbk := hF.hBanks
  wr_set ex := 3 * idx.n + 2
  wr_set aS := 2 + ex
  wr_set bS := 8 * idx.n - 3 - ex
  have hjA : rc2.selAll.getD aS 0 < idx.r := hsel.2 aS (by wr_omega)
  have hjB : rc2.selAll.getD bS 0 < idx.r := hsel.2 bS (by wr_omega)
  obtain ⟨hlt, _, _, _, _, hCiLe⟩ := hF.hRings ex le_rfl
  have hrXa := hF.hRays ⟨rc2.selAll.getD aS 0, by wr_omega⟩
  have hrYa := hF.hRays ⟨idx.r + rc2.selAll.getD aS 0, by wr_omega⟩
  have hrXb := hF.hRays ⟨rc2.selAll.getD bS 0, by wr_omega⟩
  have hrYb := hF.hRays ⟨idx.r + rc2.selAll.getD bS 0, by wr_omega⟩
  wr_set Ci := idx.C ⟨cr.g + 1 + ex, hlt⟩
  wr_set rMask := markListMask idx.S.graph.n Ci.verts
  wr_set omMask := markListMask idx.S.graph.n cr.Ω_g
  wr_set radXa : Path := if h : rc2.selAll.getD aS 0 < idx.K then idx.P ⟨rc2.selAll.getD aS 0, h⟩ else ⟨[], []⟩
  wr_set radYa : Path := if h : idx.r + rc2.selAll.getD aS 0 < idx.K then idx.P ⟨idx.r + rc2.selAll.getD aS 0, h⟩ else ⟨[], []⟩
  wr_set radXb : Path := if h : rc2.selAll.getD bS 0 < idx.K then idx.P ⟨rc2.selAll.getD bS 0, h⟩ else ⟨[], []⟩
  wr_set radYb : Path := if h : idx.r + rc2.selAll.getD bS 0 < idx.K then idx.P ⟨idx.r + rc2.selAll.getD bS 0, h⟩ else ⟨[], []⟩
  have hXaEq : radXa = idx.P ⟨rc2.selAll.getD aS 0, by wr_omega⟩ :=
    dite_eq_left_of_eq_true (eq_true (by wr_omega))
  have hYaEq : radYa = idx.P ⟨idx.r + rc2.selAll.getD aS 0, by wr_omega⟩ :=
    dite_eq_left_of_eq_true (eq_true (by wr_omega))
  have hXbEq : radXb = idx.P ⟨rc2.selAll.getD bS 0, by wr_omega⟩ :=
    dite_eq_left_of_eq_true (eq_true (by wr_omega))
  have hYbEq : radYb = idx.P ⟨idx.r + rc2.selAll.getD bS 0, by wr_omega⟩ :=
    dite_eq_left_of_eq_true (eq_true (by wr_omega))
  wr_set axA := lastIdxInMask rMask radXa.verts; wr_set ayA := lastIdxInMask rMask radYa.verts
  wr_set axB := lastIdxInMask rMask radXb.verts; wr_set ayB := lastIdxInMask rMask radYb.verts
  wr_set fXA := bandCutDet radXa omMask; wr_set fYA := bandCutDet radYa omMask
  wr_set fXB := bandCutDet radXb omMask; wr_set fYB := bandCutDet radYb omMask
  wr_set uA := radXa.verts.getD axA 0; wr_set vA := radYa.verts.getD ayA 0
  wr_set uB := radXb.verts.getD axB 0; wr_set vB := radYb.verts.getD ayB 0
  wr_set arcG := lcCycleArcAvoiding Ci uB vA [uA, vB]
  wr_set arcW := lcCycleArcAvoiding Ci vB uA [uB, vA]
  wr_set pathW1 := lcChordPathDet radYa ayA fYA arcG radXb axB fXB
  wr_set pathW2 := lcChordPathDet radXa axA fXA arcW radYb ayB fYB
  have harcG := lcRunSph_arcAvoiding_len_le Ci uB vA [uA, vB]
  have harcW := lcRunSph_arcAvoiding_len_le Ci vB uA [uB, vA]
  have hW1len : pathW1.verts.length ≤ 4 * S ∧ pathW1.edges.length ≤ 4 * S := by
    have h1 := lcChordPathDet_len_le radYa ayA fYA arcG radXb axB fXB
      hch.2.2.2.2.1 hch.2.2.2.2.2.2.2.1 (hYaEq ▸ hrYa.1) (hXbEq ▸ hrXb.1) harcG.2.2
    have hYaL : radYa.verts.length ≤ idx.cylEnc.length := hYaEq ▸ hrYa.2.2.2
    have hXbL : radXb.verts.length ≤ idx.cylEnc.length := hXbEq ▸ hrXb.2.2.2
    dsimp only [pathW1, arcG] at *; wr_omega
  have hW2len : pathW2.verts.length ≤ 4 * S ∧ pathW2.edges.length ≤ 4 * S := by
    have h1 := lcChordPathDet_len_le radXa axA fXA arcW radYb ayB fYB
      hch.2.1 hch.2.2.2.2.2.2.2.2.2.2.1 (hXaEq ▸ hrXa.1) (hYbEq ▸ hrYb.1) harcW.2.2
    have hXaL : radXa.verts.length ≤ idx.cylEnc.length := hXaEq ▸ hrXa.2.2.2
    have hYbL : radYb.verts.length ≤ idx.cylEnc.length := hYbEq ▸ hrYb.2.2.2
    dsimp only [pathW2, arcW] at *; wr_omega
  have hPieceNds : ∀ (M : NodeMap) (f0 : ℕ) (Ω Φ nds : List ℕ),
      (lcBuildChordPiece M f0 Ω Φ nds).nds = nds := by
    intro M f0 Ω Φ nds; unfold lcBuildChordPiece; split_ifs <;> rfl
  have hTrNds : ∀ (P : Path) (isN : ℕ → Bool) (ec : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ),
      (tracePathDet P isN ec ch).2.length ≤ P.verts.length := fun P isN ec ch => by
    simp only [tracePathDet, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have hChEq := hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW1nds : sp.W1.nds.length ≤ 4 * S := by
    rw [hChEq.1, hPieceNds]; exact (hTrNds _ _ _ _).trans hW1len.1
  have hS1nds : sp.S1.nds.length ≤ S := by
    rw [hChEq.2.1, hPieceNds]
    exact (hTrNds _ _ _ _).trans ((hF.hRailsS.2 aS (by wr_omega)).2.2.2.trans hSrails)
  have hW2nds : sp.W2.nds.length ≤ 4 * S := by
    rw [hChEq.2.2.1, hPieceNds]; exact (hTrNds _ _ _ _).trans hW2len.1
  have hS2nds : sp.S2.nds.length ≤ S := by
    rw [hChEq.2.2.2.1, hPieceNds]
    have hR := (hF.hRailsS.2 bS (by wr_omega)).2.2.2.trans hSrails
    exact (hTrNds _ _ _ _).trans (by simpa [Path.reverse] using hR)
  have hXbL : sp.Xb.length = rc2.inX.length + 2 := by rw [hbk.2.2.2.2.2.2.2.1]; simp
  have hYbL : sp.Yb.length = rc2.inY.length + 2 := by rw [hbk.2.2.2.2.2.2.2.2.1]; simp
  have hG1L : sp.inG1.length ≤ cr.Ω_g.length := by
    rw [hbk.2.2.2.2.2.2.2.2.2.1]; simp [List.length_take, List.length_drop, List.length_rotate]
  have hG2L : sp.inG2.length ≤ cr.Ω_g.length := by
    have ha0 := hbk.1; have hb0 := hbk.2.1
    rw [hbk.2.2.2.2.2.2.2.2.2.2.1]
    simp only [List.length_append, List.length_drop, List.length_take, List.length_rotate]
    wr_omega
  wr_set rIn : CrossRing4ListsInput :=
    ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
      sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * S⟩
  have hFlatLe : (lcCrossRing4Edges rIn).flatten.length ≤ 20 * S := by
    simp only [lcCrossRing4Edges, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append, List.length_reverse]
    have s1 := lcRun_slice_length_le sp.Yb (min (sp.Yb.idxOf (sp.W1.nds.getD 0 0)) (sp.Yb.idxOf (sp.S1.nds.getLastD 0)) + 1) (sp.Yb.idxOf (sp.W1.nds.getD 0 0) + 1)
    have s2 := lcRun_tail_dropLast_length_le sp.W1.nds
    have s3 := lcRun_slice_length_le sp.Xb (sp.Xb.idxOf (sp.W1.nds.getLastD 0)) (max (sp.Xb.idxOf (sp.W1.nds.getLastD 0)) (sp.Xb.idxOf (sp.S2.nds.getLastD 0)))
    have s4 := lcRun_slice_length_le sp.Xb (min (sp.Xb.idxOf (sp.W2.nds.getD 0 0)) (sp.Xb.idxOf (sp.S1.nds.getD 0 0)) + 1) (sp.Xb.idxOf (sp.S1.nds.getD 0 0) + 1)
    have s5 := lcRun_tail_dropLast_length_le sp.S1.nds
    have s6 := lcRun_slice_length_le sp.Yb (min (sp.Yb.idxOf (sp.W1.nds.getD 0 0)) (sp.Yb.idxOf (sp.S1.nds.getLastD 0)) + 1) (sp.Yb.idxOf (sp.S1.nds.getLastD 0) + 1)
    have s7 := lcRun_slice_length_le sp.Xb (min (sp.Xb.idxOf (sp.W2.nds.getD 0 0)) (sp.Xb.idxOf (sp.S1.nds.getD 0 0)) + 1) (sp.Xb.idxOf (sp.W2.nds.getD 0 0) + 1)
    have s8 := lcRun_tail_dropLast_length_le sp.W2.nds
    have s9 := lcRun_slice_length_le sp.Yb (sp.Yb.idxOf (sp.W2.nds.getLastD 0)) (max (sp.Yb.idxOf (sp.W2.nds.getLastD 0)) (sp.Yb.idxOf (sp.S2.nds.getD 0 0)))
    have s10 := lcRun_slice_length_le sp.Xb (sp.Xb.idxOf (sp.S2.nds.getLastD 0)) (max (sp.Xb.idxOf (sp.W1.nds.getLastD 0)) (sp.Xb.idxOf (sp.S2.nds.getLastD 0)))
    have s11 := lcRun_tail_dropLast_length_le sp.S2.nds
    have s12 := lcRun_slice_length_le sp.Yb (sp.Yb.idxOf (sp.S2.nds.getD 0 0)) (max (sp.Yb.idxOf (sp.W2.nds.getLastD 0)) (sp.Yb.idxOf (sp.S2.nds.getD 0 0)))
    have s13 := lcRun_slice_length_le sp.Xb (max (sp.Xb.idxOf (sp.W1.nds.getLastD 0)) (sp.Xb.idxOf (sp.S2.nds.getLastD 0)) + 1) (sp.Xb.length - 1)
    have s14 := lcRun_slice_length_le sp.Yb 1 (min (sp.Yb.idxOf (sp.W1.nds.getD 0 0)) (sp.Yb.idxOf (sp.S1.nds.getLastD 0)))
    have s15 := lcRun_slice_length_le sp.Xb 1 (min (sp.Xb.idxOf (sp.W2.nds.getD 0 0)) (sp.Xb.idxOf (sp.S1.nds.getD 0 0)))
    have s16 := lcRun_slice_length_le sp.Yb (max (sp.Yb.idxOf (sp.W2.nds.getLastD 0)) (sp.Yb.idxOf (sp.S2.nds.getD 0 0)) + 1) (sp.Yb.length - 1)
    dsimp only [rIn] at *
    wr_omega
  have hB4F : (lcRunRing4B4 (lcCrossRing4Corners rIn) (lcCrossRing4Edges rIn)
      (by simp [lcCrossRing4Edges])).F ≤ 80 * S + 48 := by
    unfold lcRunRing4B4
    rw [lcRun_mkBandSkelDet_F]
    have hbase : letterRing4BaseMap.F = 48 := rfl
    wr_omega
  have hAsphF : sp.A_sph.F ≤ 84 * S + 48 := by
    obtain ⟨P1, l1, r1, P2, l2, r2, P3, l3, r3, As, l4, r4,
      ⟨hx1, hx2, h1, h2, hL1, hS1, _, hP1, _, _⟩,
      ⟨hx3, hx4, h3, h4, hL2, hS2, _, hP2, _, _⟩,
      ⟨hx5, hx6, h5, h6, hL3, hS3, _, hP3, _, _⟩,
      ⟨hx7, hx8, h7, h8, hL4, hS4, _, hAs, _, _⟩, hrest⟩ := hF.hPaste.paste_exists
    have hF1 : P1.F ≤ (mkBandSkelDet letterRing4BaseMap letterRing4BaseVCls
        (lcCrossRing4Corners ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2,
          rc2.inR, rc2.inL, sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 0⟩)
        (lcCrossRing4Edges ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2,
          rc2.inR, rc2.inL, sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 0⟩)
        (by unfold lcCrossRing4Edges; simp)).F + sp.W1.piece.F := by
      rw [hP1]; exact lcRun_pasteN_F_le h1 h2 hL1 hS1
    have hF2 : P2.F ≤ P1.F + sp.S1.piece.F := by rw [hP2]; exact lcRun_pasteN_F_le h3 h4 hL2 hS2
    have hF3 : P3.F ≤ P2.F + sp.W2.piece.F := by rw [hP3]; exact lcRun_pasteN_F_le h5 h6 hL3 hS3
    have hF4 : As.F ≤ P3.F + sp.S2.piece.F := by rw [hAs]; exact lcRun_pasteN_F_le h7 h8 hL4 hS4
    have hB4eq : (mkBandSkelDet letterRing4BaseMap letterRing4BaseVCls
        (lcCrossRing4Corners ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2,
          rc2.inR, rc2.inL, sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 0⟩)
        (lcCrossRing4Edges ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2,
          rc2.inR, rc2.inL, sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 0⟩)
        (by unfold lcCrossRing4Edges; simp)).F =
        (lcRunRing4B4 (lcCrossRing4Corners rIn) (lcCrossRing4Edges rIn)
          (by unfold lcCrossRing4Edges; simp)).F := by
      unfold lcRunRing4B4
      rw [lcRun_mkBandSkelDet_F, lcRun_mkBandSkelDet_F]
      congr 2; unfold lcCrossRing4Edges; rfl
    have hPcs := hChEq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hrest.1]
    have hW1F : sp.W1.piece.F ≤ rf.M_A.F := hPcs.2.1
    have hS1F : sp.S1.piece.F ≤ rf.M_R.F := hPcs.2.2.2.1
    have hW2F : sp.W2.piece.F ≤ rf.M_A.F := hPcs.2.2.2.2.2.1
    have hS2F : sp.S2.piece.F ≤ rf.M_R.F := hPcs.2.2.2.2.2.2.2.1
    wr_omega
  exact ⟨hW1len, hW2len, hFlatLe, hW1nds, hS1nds, hW2nds, hS2nds, hAsphF, hB4F⟩

/-- Specialization of `lcRunSph_ring4_and_paths_le_S_fvar` to `S = lcRunSphereSize idx st`. -/
theorem lcRunSph_ring4_and_paths_le_S (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hF : LcRunSphereFacts idx st) :
    LcRunSphSBoundsOf idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)))
      (lcRunSphereSize idx st) hF.hg_room := by
  have hS := lcRunSph_S_basic idx st hF
  have hn10 := hF.hn10
  have hSumR : (letterCrossRectDet idx (letterCrossCropDet idx) st).inX.length +
      (letterCrossRectDet idx (letterCrossCropDet idx) st).inY.length +
      (letterCrossRectDet idx (letterCrossCropDet idx) st).inR.length +
      (letterCrossRectDet idx (letterCrossCropDet idx) st).inL.length +
      (letterCrossCropDet idx).Ω_g.length + 11 ≤ lcRunSphereSize idx st := by
    unfold lcRunSphereSize; dsimp only; wr_omega
  exact lcRunSph_ring4_and_paths_le_S_fvar idx
    (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st))
    (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)))
    (lcRunSphChordTab idx st) (lcRunStageSize idx st) (lcRunSphereSize idx st) hF
    hS.1 hS.2.2.1 hS.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.1
    hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSumR

/-! ## 3. Space and Cost Bounds for Stage (d) -/

/-- `lcRunSphereTotalSpace` fits comfortably inside `lcRunSphereSpace idx st`. -/
theorem lcRunSph_space_le (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hF : LcRunSphereFacts idx st) :
    lcRunSphereTotalSpace idx.n idx.S.graph.n idx.S.graph.m (lcRunSphereSize idx st) ≤
      lcRunSphereSpace idx st := by
  have hS := lcRunSph_S_basic idx st hF
  wr_set S := lcRunSphereSize idx st
  wr_set nG := idx.S.graph.n
  wr_set mG := idx.S.graph.m
  have hLnG : (3 * idx.n + 2) * nG ≤ (3 * idx.n + 2) * S := Nat.mul_le_mul_left _ hS.2.2.2.2.1
  have hLmG : (3 * idx.n + 2) * mG ≤ (3 * idx.n + 2) * S := Nat.mul_le_mul_left _ hS.2.2.2.2.2.1
  have hLS : (3 * idx.n + 2) * S = 3 * (idx.n * S) + 2 * S := by ring
  have hSpEq : lcRunSphereSpace idx st = 2000 * (idx.n * S) + 8000 * S := by
    unfold lcRunSphereSpace; change (2000 * idx.n + 8000) * S = _; ring
  unfold lcRunSphereTotalSpace lcRunSphereChordsSpace lcRunSphereChordsCopySpace
    lcRunChordsWorkSpace lcRunSphereMapSpace lcRunSphereLevelsSpace
  rw [hSpEq]
  have h24 : 24 * (3 * idx.n + 2) * S = 72 * (idx.n * S) + 48 * S := by ring
  have h2m : 2 * (3 * idx.n + 2) * mG = 2 * ((3 * idx.n + 2) * mG) := by ring
  wr_omega

/-- Combined Stage (d) time cost (init + prep + chords + map + levels + desc + wrapper overhead)
fits comfortably inside `lcRunSphereCost idx st`. -/
theorem lcRunSph_cost_le (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs)
    (hF : LcRunSphereFacts idx st) :
    let S := lcRunSphereSize idx st
    lcRunSphereTopInitCost +
    lcRunSpherePrepCost (lcRunSphPrepIn idx st ptCrop ptRect ptRef) +
    lcRunSphereChordsCost (lcRunSphChordsIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2) +
    lcRunSphereMapCost S +
    lcRunSphereLevelsCost (3 * idx.n + 2) S +
    lcRunSphereWriteDescCost + 1000 ≤
      lcRunSphereCost idx st := by
  have hS := lcRunSph_S_basic idx st hF
  have hR4 := lcRunSph_ring4_and_paths_le_S idx st hF
  wr_set S := lcRunSphereSize idx st
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  -- 1. Prep cost ≤ 2000 * S
  have hPrep : lcRunSpherePrepCost (lcRunSphPrepIn idx st ptCrop ptRect ptRef) ≤ 2000 * S := by
    have hrL : rc2.rails_S.length = 8 * idx.n := hF.hRailsS.1
    unfold lcRunSpherePrepCost lcRunSphPrepIn lcNodeMaskCost lcEdgeCellTabCost lcRunRailOffsCost
    dsimp only
    rw [hrL]; wr_omega
  -- 2. Chords cost ≤ 100000 * S
  have hChords : lcRunSphereChordsCost
      (lcRunSphChordsIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2) ≤
      100000 * S := by
    wr_set x := lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2
    have hCiV : x.paths.Ci.verts.length ≤ S := by
      obtain ⟨hlt, _, _, _, _, hle⟩ := hF.hRings (3 * idx.n + 2) le_rfl
      dsimp only [x, lcRunSphBuildChordsIn]; simp only [hlt, ↓reduceDIte]; exact hle.trans hS.2.2.1
    have hSel := hF.hSelAll; have h2r := hF.h2r_K; have hn10 := hF.hn10
    have hrXa : x.paths.radXa.verts.length ≤ S := by
      have hj := hSel.2 (2 + (3 * idx.n + 2)) (by wr_omega)
      have hlt : (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.getD
          (2 + (3 * idx.n + 2)) 0 < idx.K := by wr_omega
      dsimp only [x, lcRunSphBuildChordsIn]; simp only [hlt, ↓reduceDIte]
      exact (hF.hRays _).2.2.2.trans hS.2.2.1
    have hrYa : x.paths.radYa.verts.length ≤ S := by
      have hj := hSel.2 (2 + (3 * idx.n + 2)) (by wr_omega)
      have hlt : idx.r + (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.getD
          (2 + (3 * idx.n + 2)) 0 < idx.K := by wr_omega
      dsimp only [x, lcRunSphBuildChordsIn]; simp only [hlt, ↓reduceDIte]
      exact (hF.hRays _).2.2.2.trans hS.2.2.1
    have hrXb : x.paths.radXb.verts.length ≤ S := by
      have hj := hSel.2 (8 * idx.n - 3 - (3 * idx.n + 2)) (by wr_omega)
      have hlt : (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.getD
          (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.K := by wr_omega
      dsimp only [x, lcRunSphBuildChordsIn]; simp only [hlt, ↓reduceDIte]
      exact (hF.hRays _).2.2.2.trans hS.2.2.1
    have hrYb : x.paths.radYb.verts.length ≤ S := by
      have hj := hSel.2 (8 * idx.n - 3 - (3 * idx.n + 2)) (by wr_omega)
      have hlt : idx.r + (letterCrossRectDet idx (letterCrossCropDet idx) st).selAll.getD
          (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.K := by wr_omega
      dsimp only [x, lcRunSphBuildChordsIn]; simp only [hlt, ↓reduceDIte]
      exact (hF.hRays _).2.2.2.trans hS.2.2.1
    have hRaV : x.railA.verts.length ≤ S :=
      (hF.hRailsS.2 (2 + (3 * idx.n + 2)) (by wr_omega)).2.2.2.trans (by wr_omega)
    have hRbV : x.railB.verts.length ≤ S :=
      (hF.hRailsS.2 (8 * idx.n - 3 - (3 * idx.n + 2)) (by wr_omega)).2.2.2.trans (by wr_omega)
    have hOmCL : (twoPiecesADerived (buildChordPiecesTwoA x)).1.length ≤ 4 * S + 4 := by
      dsimp only [twoPiecesADerived, buildChordPiecesTwoA, x, lcRunSphBuildChordsIn]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse,
        List.length_take, List.length_drop, List.length_rotate]
      wr_omega
    have hLamL : (twoPiecesRDerived (buildChordPiecesTwoR x)).1.length ≤ 4 * S + 4 := by
      dsimp only [twoPiecesRDerived, buildChordPiecesTwoR, x, lcRunSphBuildChordsIn]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]
      wr_omega
    have hOneCost : ∀ (u : TracePeelChordInput),
        u.M.F ≤ S → u.P.verts.length ≤ 4 * S → u.Ω.length ≤ 4 * S + 4 →
        lcRunOnePieceCost u ≤ 10000 * S := fun u hMF hPV hOm => by
      unfold lcRunOnePieceCost lcTraceAndPeelChordCost rectTraceRailCost
        peelMapSideCost peelMapScanCost peelMapBuildCost
        markCycleFlagsCost traceSideScanCost alignCycleBySideCost
        collectKeptFlagsCost copyPeeledTablesCost rewirePeelT1Cost lcGlueFlagCost
      wr_omega
    have hW1V : (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.1.P.verts.length ≤ 4 * S := by
      have hlt : (letterCrossCropDet idx).g + 1 + (3 * idx.n + 2) < idx.s := by
        have := hF.hg_room; wr_omega
      dsimp only [twoPiecesADerived, buildChordPiecesTwoA, x, lcRunSphBuildChordsIn]
      simp only [hlt, ↓reduceDIte]
      exact hR4.hW1V.1
    have hW2V : (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.2.P.verts.length ≤ 4 * S := by
      have hlt : (letterCrossCropDet idx).g + 1 + (3 * idx.n + 2) < idx.s := by
        have := hF.hg_room; wr_omega
      dsimp only [twoPiecesADerived, buildChordPiecesTwoA, x, lcRunSphBuildChordsIn]
      simp only [hlt, ↓reduceDIte]
      exact hR4.hW2V.1
    have h1 := hOneCost _ hS.2.2.2.2.2.2.2.1 hW1V hOmCL
    have h2 := hOneCost _ hS.2.2.2.2.2.2.2.1 hW2V hOmCL
    have h3 := hOneCost (twoPiecesRDerived (buildChordPiecesTwoR x)).2.1
      hS.2.2.2.2.2.2.2.2.1 (by dsimp [twoPiecesRDerived, buildChordPiecesTwoR]; wr_omega) hLamL
    have h4 := hOneCost (twoPiecesRDerived (buildChordPiecesTwoR x)).2.2
      hS.2.2.2.2.2.2.2.2.1 (by simp [twoPiecesRDerived, Path.reverse]; wr_omega) hLamL
    have hRO : lcRunRing4OutCost (buildChordPiecesRingOut x) ≤ 25000 * S := by
      unfold lcRunRing4OutCost lcCrossRing4ListsCost
      have hnd1 : (runRing4Input (buildChordPiecesRingOut x)).ndsW1.length ≤ 4 * S := by
        simpa [runRing4Input, buildChordPiecesRingOut] using
          (lcPieceNds_length_le (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.1).trans hW1V
      have hnd2 : (runRing4Input (buildChordPiecesRingOut x)).ndsW2.length ≤ 4 * S := by
        simpa [runRing4Input, buildChordPiecesRingOut] using
          (lcPieceNds_length_le (twoPiecesADerived (buildChordPiecesTwoA x)).2.2.2.2.2).trans hW2V
      have hnd3 : (runRing4Input (buildChordPiecesRingOut x)).ndsS1.length ≤ S := by
        have h := lcPieceNds_length_le (twoPiecesRDerived (buildChordPiecesTwoR x)).2.1
        have hP : (twoPiecesRDerived (buildChordPiecesTwoR x)).2.1.P.verts.length = x.railA.verts.length := rfl
        rw [hP] at h
        simpa [runRing4Input] using h.trans hRaV
      have hnd4 : (runRing4Input (buildChordPiecesRingOut x)).ndsS2.length ≤ S := by
        have h := lcPieceNds_length_le (twoPiecesRDerived (buildChordPiecesTwoR x)).2.2
        have hP : (twoPiecesRDerived (buildChordPiecesTwoR x)).2.2.P.verts.length = x.railB.verts.length := by
          simp [twoPiecesRDerived, Path.reverse]
        rw [hP] at h
        simpa [runRing4Input] using h.trans hRbV
      have hXbL : (runRing4Input (buildChordPiecesRingOut x)).Xb.length = rc2.inX.length + 2 := by
        simp [runRing4Input, x, lcRunSphBuildChordsIn, cr, rc2]
      have hYbL : (runRing4Input (buildChordPiecesRingOut x)).Yb.length = rc2.inY.length + 2 := by
        simp [runRing4Input, x, lcRunSphBuildChordsIn, cr, rc2]
      have hG1L : (runRing4Input (buildChordPiecesRingOut x)).inG1.length ≤ cr.Ω_g.length := by
        simp [runRing4Input, x, lcRunSphBuildChordsIn, cr,
          List.length_take, List.length_drop, List.length_rotate]
      have hG2L : (runRing4Input (buildChordPiecesRingOut x)).inG2.length ≤ 2 * cr.Ω_g.length := by
        simp [runRing4Input, x, lcRunSphBuildChordsIn, cr,
          List.length_take, List.length_drop, List.length_rotate]; wr_omega
      have hInRL : (runRing4Input (buildChordPiecesRingOut x)).inR.length = rc2.inR.length := rfl
      have hInLL : (runRing4Input (buildChordPiecesRingOut x)).inL.length = rc2.inL.length := rfl
      have hinX : rc2.inX.length ≤ S := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hinY : rc2.inY.length ≤ S := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hinR : rc2.inR.length ≤ S := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hinL : rc2.inL.length ≤ S := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have homG : cr.Ω_g.length ≤ S := hS.2.2.2.2.2.2.1
      wr_omega
    have hx_om : x.banks.Ω_g.length ≤ S := hS.2.2.2.2.2.2.1
    have hx_inX : x.banks.inX.length ≤ S := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hx_inY : x.banks.inY.length ≤ S := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hx_inR : x.banks.inR.length ≤ S := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hx_inL : x.banks.inL.length ≤ S := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hx_MA : x.banks.M_A.F ≤ S := hS.2.2.2.2.2.2.2.1
    have hx_MR : x.M_R.F ≤ S := hS.2.2.2.2.2.2.2.2.1
    change lcRunSphereChordsCopyCost S + lcRunSphereChordsDescACost + lcRunSphereChordsDescBCost +
      lcBuildChordPiecesCost x + 4 * x.banks.M_A.F + 4 * x.M_R.F + 300 ≤ 100000 * S
    unfold lcRunSphereChordsCopyCost lcRunSphereChordsDescACost lcRunSphereChordsDescBCost
      lcBuildChordPiecesCost lcBuildChordPiecesACost lcBuildChordPiecesBCost
      lcRunCrossBanksCost lcCrossBanksCost lcRunCrossPathsCost lcCrossChordPathsCost
      lcRevRailBCost lcRunTwoPiecesACost lcRunTwoPiecesRCost
    dsimp only
    wr_omega
  -- 3. Combine all 6 stages
  have hLv : lcRunSphereLevelsCost (3 * idx.n + 2) S ≤ 330000 * (idx.n * S) + 220000 * S := by
    unfold lcRunSphereLevelsCost
    have hmul : (3 * idx.n + 2) * (70000 * S + 38000) =
        210000 * (idx.n * S) + 140000 * S + 114000 * idx.n + 76000 := by ring
    have hnS : idx.n ≤ idx.n * S := Nat.le_mul_of_pos_right idx.n (by wr_omega)
    wr_omega
  have hCostEq : lcRunSphereCost idx st = 500000 * (idx.n * S) + 2000000 * S := by
    unfold lcRunSphereCost; change (500000 * idx.n + 2000000) * S = _; ring
  unfold lcRunSphereTopInitCost lcRunSphereMapCost lcRunSphereWriteDescCost
  rw [hCostEq]; wr_omega

/-! ## 4. Precondition Bridges for Prep (`lcRunSpherePrep`) and Chords (`lcRunSphereChords`) -/

/-- All pure preconditions of `lcRunSpherePrepSpec` from Stage (d)'s preconditions. -/
theorem lcRunSph_prep_pre {w : ℕ} (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs)
    (hp rem : ℕ)
    (hF : LcRunSphereFacts idx st)
    (hCropFit : ptCrop.Fits idx w) (hRectFit : ptRect.Fits idx st w)
    (hRefFit : ptRef.Fits idx st w)
    (hhpFit : hp + lcRunSphereSpace idx st + rem < 2 ^ w) :
    let x := lcRunSphPrepIn idx st ptCrop ptRect ptRef
    let eOut := x.outerCells.map Cell.edges
    let eRect := x.rectCells.map Cell.edges
    x.dCrop.length = 46 ∧ x.dRect.length = 38 ∧ x.dRef.length = 16 ∧
    x.dCrop[0]! = ptCrop.pOmG ∧ x.dCrop[33]! = x.Ω_g.length ∧
    x.dCrop[13]! = ptCrop.pOutEF ∧ x.dCrop[14]! = ptCrop.pOutEO ∧ x.dCrop[35]! = x.outerCells.length ∧
    x.dRect[3]! = ptRect.pRailsS ∧ x.dRect[14]! = ptRect.pRectEF ∧ x.dRect[15]! = ptRect.pRectEO ∧
    x.dRect[26]! = x.rectCells.length ∧
    x.dRef[3]! = ptRef.pALb ∧ x.dRef[10]! = ptRef.pRLb ∧
    x.dRef[14]! = x.M_A.F ∧ x.dRef[15]! = x.M_R.F ∧
    ptCrop.pDesc + 46 < 2 ^ w ∧ ptRect.pDesc + 38 < 2 ^ w ∧ ptRef.pDesc + 16 < 2 ^ w ∧
    ptCrop.pOmG + x.Ω_g.length < 2 ^ w ∧
    ptCrop.pOutEF + eOut.flatten.length < 2 ^ w ∧ ptCrop.pOutEO + x.outerCells.length + 1 < 2 ^ w ∧
    x.outerCells.length < 2 ^ w ∧
    ptRect.pRailsS + (Transaction.mk x.rails_S).encode.length < 2 ^ w ∧
    ptRect.pRectEF + eRect.flatten.length < 2 ^ w ∧ ptRect.pRectEO + x.rectCells.length + 1 < 2 ^ w ∧
    x.rectCells.length < 2 ^ w ∧
    ptRef.pALb + x.M_A.F < 2 ^ w ∧ ptRef.pRLb + x.M_R.F < 2 ^ w ∧
    lcRunSphPrepPtr hp + lcRunSpherePrepSpace x.nG x.mG x.rails_S.length < 2 ^ w ∧
    2 < 2 ^ w := by
  have hSp := lcRunSph_space_le idx st hF
  have hS := lcRunSph_S_basic idx st hF
  have hrL := hF.hRailsS.1
  have hPrepFit : lcRunSphPrepPtr hp + lcRunSpherePrepSpace idx.S.graph.n idx.S.graph.m
      (letterCrossRectDet idx (letterCrossCropDet idx) st).rails_S.length < 2 ^ w := by
    unfold lcRunSphPrepPtr lcRunSpherePrepSpace
    unfold lcRunSphereTotalSpace at hSp
    rw [hrL]; wr_omega
  unfold lcRunSphPrepIn lcRunCropDesc lcRunRectDesc lcRunRefineDesc
  dsimp only [LcRunCropPtrs.Fits, LcRunRectPtrs.Fits, LcRunRefinePtrs.Fits] at hCropFit hRectFit hRefFit ⊢
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hCropFit.1, hRectFit.1, hRefFit.1, hCropFit.2.1,
    hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hCropFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by wr_omega, hRectFit.2.2.2.2.1,
    hRectFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRectFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by wr_omega, hRefFit.2.2.2.2.1, hRefFit.2.2.2.2.2.2.2.2.2.2.2.1, hPrepFit, by wr_omega⟩

end

end HeaderAndSize

end MinorDecomp
