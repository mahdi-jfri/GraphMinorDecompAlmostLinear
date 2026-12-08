/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesRun
import MinorDecomp.Wram.FastArithHook

/-!
# The Data of Stage (d) in the Tables of Stages (a)–(c) (`BandAlgoPlanarRunCyclesSplit`)

Stage (d) reads a few tables of the earlier stages and two parts of the input words. This file
gives:

- `lpRunCycData I st surfCh`: the plain data `LpRunCycIn` of stage (d), from the input, the
  restricted graph, the rectangle cut and the refined band;
- split lemmas that pull the tables that stage (d) reads out of `lpRunCropTabs`, `lpRunRectTabs`,
  `lpRunRefBandTabs` and the input words, with the other tables kept in one opaque part each.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The plain data of stage (d): the cylinder parts and the block radial paths of the input,
`selAll` and the paths of the rectangle cut, `bX0` and `bY0` of the restricted graph, the node mask
and the edge-cell table of the refined band, and the chord table `surfCh`. -/
noncomputable def lpRunCycData (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ) :
    LpRunCycIn :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  ⟨I.n, I.r, I.s, I.K, cr.g, I.S.graph.n, I.enc.length, cylParts I.T I.hR I.arcChoice I.hN I.P,
    List.ofFn (fun j => (I.blk j).1), rc2.selAll, cr.bX0, cr.bY0, rc2.rails_S,
    lcNodeMaskDet rb.M_ref I.S.graph.n, lcEdgeCellTabDet rb.surfCells I.S.graph.m, surfCh⟩

/-- The restriction tables that stage (d) does not read. -/
@[irreducible] noncomputable def lpRunCycCropRest (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    Assn :=

  let cr := planarCropDet I
  let r0 := I.c + 1
  let r0Verts := (if h : r0 < I.s then (I.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  Assn.list pt.pOmG cr.Ω_g *
  Assn.list pt.pVMask cr.vMask_g *
  Assn.list pt.pEMask cr.eMask_g *
  Assn.list pt.pOutT0 (mapT0Table cr.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table cr.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table cr.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc cr.M_out) *
  Assn.list pt.pOutFace (cr.outerCells.map Cell.face) *
  Assn.list pt.pOutNp (cr.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOutPF ops.flatten *
  Assn.list pt.pOutPO (csrListOffs ops) *
  Assn.list pt.pOutVF ovs.flatten *
  Assn.list pt.pOutVO (csrListOffs ovs) *
  Assn.list pt.pOutEF oes.flatten *
  Assn.list pt.pOutEO (csrListOffs oes) *
  Assn.list pt.pSgG cr.S_g.graph.encode *
  Assn.list pt.pSgSites cr.S_g.sites *
  Assn.list pt.pR0Verts r0Verts *
  Assn.list pt.pKeptV cr.keptV *
  Assn.list pt.pKeptE cr.keptE *
  Assn.list pt.pBRay cr.bRay *
  Assn.list pt.pXsub cr.X_sub *
  Assn.list pt.pYsub cr.Y_sub *
  Assn.list pt.pPcrop cr.P_crop.encode *
  Assn.list pt.pGdcrop cr.Gd_crop.encode *
  Assn.list pt.pMCI0 cr.mCI0

/-- The rectangle tables that stage (d) does not read. -/
@[irreducible] noncomputable def lpRunCycRectRest (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) : Assn :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  Assn.list pt.pZl rc2.Zl *
  Assn.list pt.pZMask rc2.zMask *
  Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect) *
  Assn.list pt.pRectFace (rc2.rectCells.map Cell.face) *
  Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRectPF rps.flatten *
  Assn.list pt.pRectPO (csrListOffs rps) *
  Assn.list pt.pRectVF rvs.flatten *
  Assn.list pt.pRectVO (csrListOffs rvs) *
  Assn.list pt.pRectEF res.flatten *
  Assn.list pt.pRectEO (csrListOffs res) *
  Assn.list pt.pRectVMask rc2.rectVMask *
  Assn.list pt.pRectEMask rc2.rectEMask *
  Assn.list pt.pInX rc2.inX *
  Assn.list pt.pInR rc2.inR *
  Assn.list pt.pInY rc2.inY *
  Assn.list pt.pInL rc2.inL

/-- The refined band tables that stage (d) does not read. -/
@[irreducible] noncomputable def lpRunCycRefRest (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRefBandPtrs) : Assn :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  let sps := rb.surfCells.map Cell.ports
  let svs := rb.surfCells.map Cell.verts
  Assn.list pt.pRefT0 (mapT0Table rb.M_ref.toMap) *
  Assn.list pt.pRefT1 (mapT1Table rb.M_ref.toMap) *
  Assn.list pt.pRefT2 (mapT2Table rb.M_ref.toMap) *
  Assn.list pt.pSurfFace (rb.surfCells.map Cell.face) *
  Assn.list pt.pSurfNp (rb.surfCells.map fun c => c.ports.length) *
  Assn.list pt.pSurfPF sps.flatten *
  Assn.list pt.pSurfPO (csrListOffs sps) *
  Assn.list pt.pSurfVF svs.flatten *
  Assn.list pt.pSurfVO (csrListOffs svs) *
  Assn.list pt.pSurfFA rb.surfFaceAs *
  Assn.list pt.pSurfFB rb.surfFaceBs *
  Assn.list pt.pInG1 rb.inG1 *
  Assn.list pt.pInG2 rb.inG2

/-- The first words of the input: the number of parts and the starts of the parts. -/
noncomputable def lpRunCycInHead (I : Lemma107PlanarInput) : List ℕ :=
  I.enc.take (partStart I.parts 0)

/-- The input words other than the head, the cylinder and the block radial paths. -/
@[irreducible] noncomputable def lpRunCycInRest (I : Lemma107PlanarInput) (p : ℕ) : Assn :=
  let s1 := partStart I.parts 0
  let l1 := (I.parts.getD 0 []).length
  let s2 := partStart I.parts 4
  let l2 := (I.parts.getD 4 []).length
  Assn.list (p + s1 + l1) ((I.enc.drop (s1 + l1)).take (s2 - (s1 + l1))) *
  Assn.list (p + s2 + l2) (I.enc.drop (s2 + l2))

end

public section

theorem lpRunCyc_crop_split (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    lpRunCropTabs I pt = Assn.list pt.pDesc (lpRunCropDesc I pt) *
      Assn.list pt.pBX0 (planarCropDet I).bX0 * Assn.list pt.pBY0 (planarCropDet I).bY0 *
      lpRunCycCropRest I pt := by
  unfold lpRunCropTabs lpRunCycCropRest
  generalize planarCropDet I = cr
  dsimp only
  ac_rfl

theorem lpRunCyc_rect_split (I : Lemma107PlanarInput) (st : PlanarStripOut) (pt : LpRunRectPtrs) :
    lpRunRectTabs I st pt = Assn.list pt.pDesc (lpRunRectDesc I st pt) *
      Assn.list pt.pSelAll (planarRectDet I (planarCropDet I) st).selAll *
      Assn.list pt.pRailsS (Transaction.mk (planarRectDet I (planarCropDet I) st).rails_S).encode *
      lpRunCycRectRest I st pt := by
  unfold lpRunRectTabs lpRunCycRectRest
  generalize planarCropDet I = cr
  dsimp only
  generalize planarRectDet I cr st = rc2
  ac_rfl

theorem lpRunCyc_ref_split (I : Lemma107PlanarInput) (st : PlanarStripOut) (pt : LpRunRefBandPtrs)
    (surfCh : List ℕ) :
    lpRunRefBandTabs I st pt surfCh =
      Assn.list pt.pDesc (lpRunRefBandDesc I st pt) *
      Assn.list pt.pRefLb (nodeMapLabEnc
        (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)).M_ref) *
      Assn.list pt.pSurfEF
        ((planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)).surfCells.map
          Cell.edges).flatten *
      Assn.list pt.pSurfEO (csrListOffs
        ((planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)).surfCells.map
          Cell.edges)) *
      Assn.list pt.pSurfCh surfCh * lpRunCycRefRest I st pt := by
  unfold lpRunRefBandTabs lpRunCycRefRest
  generalize planarCropDet I = cr
  dsimp only
  generalize planarRectDet I cr st = rc2
  generalize planarRefBandDet cr rc2 = rb
  ac_rfl

/-- Part `0` of the input is the cylinder and part `4` the block radial paths. -/
theorem lpRunCyc_parts (I : Lemma107PlanarInput) :
    I.parts.getD 0 [] = encParts (cylParts I.T I.hR I.arcChoice I.hN I.P) ∧
      I.parts.getD 4 [] = List.ofFn (fun j => (I.blk j).1) := by
  simp [Lemma107PlanarInput.parts, encodeCylinder]

theorem lpRunCyc_parts_length (I : Lemma107PlanarInput) : I.parts.length = 7 := by
  simp [Lemma107PlanarInput.parts, BandKind.openings]

theorem lpRunCyc_input_split (I : Lemma107PlanarInput) (p : ℕ) :
    Assn.list p I.enc = Assn.list p (lpRunCycInHead I) *
      Assn.list (p + partStart I.parts 0) (encParts (cylParts I.T I.hR I.arcChoice I.hN I.P)) *
      Assn.list (p + partStart I.parts 4) (List.ofFn (fun j => (I.blk j).1)) *
      lpRunCycInRest I p := by
  have h := lp_encParts_focus2 p I.parts (i := 0) (j := 4) (by wr_omega)
    (by rw [lpRunCyc_parts_length]; wr_omega)
  obtain ⟨h0, h4⟩ := lpRunCyc_parts I
  dsimp only at h
  rw [h0, h4] at h
  unfold lpRunCycInRest lpRunCycInHead
  dsimp only
  rw [h0, h4]
  unfold Lemma107PlanarInput.enc
  rw [h]
  ac_rfl

/-- The head holds the starts of parts `0` and `4`. -/
theorem lpRunCycInHead_getD (I : Lemma107PlanarInput) :
    (lpRunCycInHead I).length = 9 ∧ (lpRunCycInHead I).getD 1 0 = partStart I.parts 0 ∧
      (lpRunCycInHead I).getD 5 0 = partStart I.parts 4 := by
  have hL := lpRunCyc_parts_length I
  have hs : partStart I.parts 0 = 9 := by simp [partStart, hL]
  have hE : 9 ≤ I.enc.length := by
    rw [show I.enc = encParts I.parts from rfl, encParts_length, hL]; wr_omega
  refine ⟨by simp [lpRunCycInHead, hs]; wr_omega, ?_, ?_⟩
  · have h := encParts_getD_start I.parts (i := 0) (by wr_omega)
    rw [lpRunCycInHead, hs]
    rw [hs] at h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take] at h ⊢
    simpa [Lemma107PlanarInput.enc] using h
  · have h := encParts_getD_start I.parts (i := 4) (by wr_omega)
    rw [lpRunCycInHead, hs]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take] at h ⊢
    simpa [Lemma107PlanarInput.enc] using h

end

end MinorDecomp
