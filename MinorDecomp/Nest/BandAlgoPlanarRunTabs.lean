/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunBase
public import MinorDecomp.Nest.BandAlgoGlueRefine
public import MinorDecomp.Nest.BandAlgoGluePlanarRef
public import MinorDecomp.Nest.L107ChildPeelLabN
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Table Layouts for Stages (a)–(e) of the Planar Picture Program (`BandAlgoPlanarRunTabs`)

Defines the pointer records, flat descriptors, separation-logic table assertions, and word-size fit
predicates for Stages (a)–(e) of the deterministic planar Lemma 10.7 pipeline (`planarPictureDet`,
`Nest/BandAlgoPlanarDet.lean`):

- **Stage (a) (`lpCropStage`, calls 1–10):** `LpRunCropPtrs`, `lpRunCropDesc`, `lpRunCropTabs`
  (tables of `planarCropDet I`).
- **Stage (b) (`lpRectStage`, calls 12–16):** `LpRunRectPtrs`, `lpRunRectDesc`, `lpRunRectTabs`
  (tables of `planarRectDet I cr st`).
- **Stage (c) (`lpRefBandStage`, calls 17–19):** `LpRunRefBandPtrs`, `lpRunRefBandDesc`,
  `lpRunRefBandTabs` (tables of `planarRefBandDet cr rc2`, with 10-word chord table `surfCh`).
- **Stage (d) (`lpCyclesStage`, call 20):** `LpRunCyclesPtrs`, `lpRunCyclesDesc`, `lpRunCyclesTabs`
  (CSR arrays of `planarCyclesDet I cr rc2 rb`).
- **Stage (e) (`lpSpheresHostStage`, calls 21–27):** `LpRunSphPtrs`, `LpRunSpheresPtrs`,
  `lpRunSpheresDesc`, `lpRunSpheresTabs` (both opening spheres, two-hole host rendition words,
  and all masks, cuts, joins, enters, and `sel` of `planarPictureDet I st`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Stage (a): Restriction Tables (`lpRunCropTabs`) -/

/-- Pointers to the descriptor and 28 immutable output tables of Stage (a) (`lpCropStage`). -/
structure LpRunCropPtrs where
  pDesc : ℕ
  pOmG : ℕ
  pVMask : ℕ
  pEMask : ℕ
  pOutT0 : ℕ
  pOutT1 : ℕ
  pOutT2 : ℕ
  pOutLb : ℕ
  pOutFace : ℕ
  pOutNp : ℕ
  pOutPF : ℕ
  pOutPO : ℕ
  pOutVF : ℕ
  pOutVO : ℕ
  pOutEF : ℕ
  pOutEO : ℕ
  pSgG : ℕ
  pSgSites : ℕ
  pR0Verts : ℕ
  pKeptV : ℕ
  pKeptE : ℕ
  pBRay : ℕ
  pBX0 : ℕ
  pBY0 : ℕ
  pXsub : ℕ
  pYsub : ℕ
  pPcrop : ℕ
  pGdcrop : ℕ
  pMCI0 : ℕ

/-- 49-word descriptor written at `pt.pDesc` by Stage (a):
- slots `0..27`: the 28 table pointers in field order (`pOmG` .. `pMCI0`);
- slots `28..34`: scalars `g, x0, xLast, yFirst, yLast, outer_out, hole_out`;
- slots `35..48`: lengths `|Ω_g|, M_out.F, |outerCells|, |S_g.graph.encode|, S_g.graph.n,
  S_g.graph.m, |r0Verts|, |X_sub|, |Y_sub|, |P_crop.encode|, |Gd_crop.encode|,
  |outerCells.ports.flatten|, |outerCells.verts.flatten|, |outerCells.edges.flatten|`. -/
noncomputable def lpRunCropDesc (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) : List ℕ :=
  let cr := planarCropDet I
  let r0 := I.c + 1
  let r0Len := if h : r0 < I.s then (I.C ⟨r0, h⟩).verts.length else 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  [ pt.pOmG, pt.pVMask, pt.pEMask,
    pt.pOutT0, pt.pOutT1, pt.pOutT2, pt.pOutLb,
    pt.pOutFace, pt.pOutNp, pt.pOutPF, pt.pOutPO, pt.pOutVF, pt.pOutVO, pt.pOutEF, pt.pOutEO,
    pt.pSgG, pt.pSgSites, pt.pR0Verts,
    pt.pKeptV, pt.pKeptE, pt.pBRay, pt.pBX0, pt.pBY0, pt.pXsub, pt.pYsub,
    pt.pPcrop, pt.pGdcrop, pt.pMCI0,
    cr.g, cr.x0, cr.xLast, cr.yFirst, cr.yLast, cr.outer_out, cr.hole_out,
    cr.Ω_g.length, cr.M_out.F, cr.outerCells.length, cr.S_g.graph.encode.length,
    cr.S_g.graph.n, cr.S_g.graph.m, r0Len, cr.X_sub.length, cr.Y_sub.length,
    cr.P_crop.encode.length, cr.Gd_crop.encode.length,
    ops.flatten.length, ovs.flatten.length, oes.flatten.length ]

/-- Stage (a) output memory ownership: descriptor plus all 28 tables of `planarCropDet I`. -/
noncomputable def lpRunCropTabs (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) : Assn :=
  let cr := planarCropDet I
  let r0 := I.c + 1
  let r0Verts := (if h : r0 < I.s then (I.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  Assn.list pt.pDesc (lpRunCropDesc I pt) *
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
  Assn.list pt.pBX0 cr.bX0 *
  Assn.list pt.pBY0 cr.bY0 *
  Assn.list pt.pXsub cr.X_sub *
  Assn.list pt.pYsub cr.Y_sub *
  Assn.list pt.pPcrop cr.P_crop.encode *
  Assn.list pt.pGdcrop cr.Gd_crop.encode *
  Assn.list pt.pMCI0 cr.mCI0

/-- Word-size fit condition for every Stage (a) table. -/
def LpRunCropPtrs.Fits (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) (w : ℕ) : Prop :=
  let cr := planarCropDet I
  let r0 := I.c + 1
  let r0Len := if h : r0 < I.s then (I.C ⟨r0, h⟩).verts.length else 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  pt.pDesc + 49 < 2 ^ w ∧
  pt.pOmG + cr.Ω_g.length < 2 ^ w ∧
  pt.pVMask + I.S.graph.n < 2 ^ w ∧
  pt.pEMask + I.S.graph.m < 2 ^ w ∧
  pt.pOutT0 + cr.M_out.F < 2 ^ w ∧ pt.pOutT1 + cr.M_out.F < 2 ^ w ∧
  pt.pOutT2 + cr.M_out.F < 2 ^ w ∧ pt.pOutLb + cr.M_out.F < 2 ^ w ∧
  pt.pOutFace + cr.outerCells.length < 2 ^ w ∧ pt.pOutNp + cr.outerCells.length < 2 ^ w ∧
  pt.pOutPF + ops.flatten.length < 2 ^ w ∧ pt.pOutPO + cr.outerCells.length + 1 < 2 ^ w ∧
  pt.pOutVF + ovs.flatten.length < 2 ^ w ∧ pt.pOutVO + cr.outerCells.length + 1 < 2 ^ w ∧
  pt.pOutEF + oes.flatten.length < 2 ^ w ∧ pt.pOutEO + cr.outerCells.length + 1 < 2 ^ w ∧
  pt.pSgG + cr.S_g.graph.encode.length < 2 ^ w ∧
  pt.pSgSites + cr.S_g.sites.length < 2 ^ w ∧
  pt.pR0Verts + r0Len < 2 ^ w ∧
  pt.pKeptV + cr.keptV.length < 2 ^ w ∧ pt.pKeptE + cr.keptE.length < 2 ^ w ∧
  pt.pBRay + I.K < 2 ^ w ∧ pt.pBX0 + I.r < 2 ^ w ∧ pt.pBY0 + I.r < 2 ^ w ∧
  pt.pXsub + cr.X_sub.length < 2 ^ w ∧ pt.pYsub + cr.Y_sub.length < 2 ^ w ∧
  pt.pPcrop + cr.P_crop.encode.length < 2 ^ w ∧
  pt.pGdcrop + cr.Gd_crop.encode.length < 2 ^ w ∧
  pt.pMCI0 + cr.mCI0.length < 2 ^ w

/-! ## 2. Stage (b): Rectangle Cut Tables (`lpRunRectTabs`) -/

/-- Pointers to the descriptor and 22 immutable output tables of Stage (b) (`lpRectStage`). -/
structure LpRunRectPtrs where
  pDesc : ℕ
  pZl : ℕ
  pZMask : ℕ
  pSelAll : ℕ
  pRailsS : ℕ
  pRectT0 : ℕ
  pRectT1 : ℕ
  pRectT2 : ℕ
  pRectLb : ℕ
  pRectFace : ℕ
  pRectNp : ℕ
  pRectPF : ℕ
  pRectPO : ℕ
  pRectVF : ℕ
  pRectVO : ℕ
  pRectEF : ℕ
  pRectEO : ℕ
  pRectVMask : ℕ
  pRectEMask : ℕ
  pInX : ℕ
  pInR : ℕ
  pInY : ℕ
  pInL : ℕ

/-- 38-word descriptor written at `pt.pDesc` by Stage (b). -/
noncomputable def lpRunRectDesc (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) : List ℕ :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  [ pt.pZl, pt.pZMask, pt.pSelAll, pt.pRailsS,
    pt.pRectT0, pt.pRectT1, pt.pRectT2, pt.pRectLb,
    pt.pRectFace, pt.pRectNp, pt.pRectPF, pt.pRectPO,
    pt.pRectVF, pt.pRectVO, pt.pRectEF, pt.pRectEO,
    pt.pRectVMask, pt.pRectEMask, pt.pInX, pt.pInR, pt.pInY, pt.pInL,
    rc2.Zl.length, (Transaction.mk rc2.rails_S).encode.length,
    rc2.M_rect.F, rc2.f_rect, rc2.rectCells.length,
    rps.flatten.length, rvs.flatten.length, res.flatten.length,
    rc2.x1, rc2.xR, rc2.yR, rc2.y1,
    rc2.inX.length, rc2.inR.length, rc2.inY.length, rc2.inL.length ]

/-- Stage (b) output memory ownership: descriptor plus all 22 tables of `planarRectDet`. -/
noncomputable def lpRunRectTabs (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) : Assn :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  Assn.list pt.pDesc (lpRunRectDesc I st pt) *
  Assn.list pt.pZl rc2.Zl *
  Assn.list pt.pZMask rc2.zMask *
  Assn.list pt.pSelAll rc2.selAll *
  Assn.list pt.pRailsS (Transaction.mk rc2.rails_S).encode *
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

/-- Word-size fit condition for every Stage (b) table. -/
def LpRunRectPtrs.Fits (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) (w : ℕ) : Prop :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  pt.pDesc + 38 < 2 ^ w ∧
  pt.pZl + rc2.Zl.length < 2 ^ w ∧
  pt.pZMask + I.S.graph.n < 2 ^ w ∧
  pt.pSelAll + rc2.selAll.length < 2 ^ w ∧
  pt.pRailsS + (Transaction.mk rc2.rails_S).encode.length < 2 ^ w ∧
  pt.pRectT0 + rc2.M_rect.F < 2 ^ w ∧ pt.pRectT1 + rc2.M_rect.F < 2 ^ w ∧
  pt.pRectT2 + rc2.M_rect.F < 2 ^ w ∧ pt.pRectLb + rc2.M_rect.F < 2 ^ w ∧
  pt.pRectFace + rc2.rectCells.length < 2 ^ w ∧ pt.pRectNp + rc2.rectCells.length < 2 ^ w ∧
  pt.pRectPF + rps.flatten.length < 2 ^ w ∧ pt.pRectPO + rc2.rectCells.length + 1 < 2 ^ w ∧
  pt.pRectVF + rvs.flatten.length < 2 ^ w ∧ pt.pRectVO + rc2.rectCells.length + 1 < 2 ^ w ∧
  pt.pRectEF + res.flatten.length < 2 ^ w ∧ pt.pRectEO + rc2.rectCells.length + 1 < 2 ^ w ∧
  pt.pRectVMask + I.S.graph.n < 2 ^ w ∧ pt.pRectEMask + I.S.graph.m < 2 ^ w ∧
  pt.pInX + rc2.inX.length < 2 ^ w ∧ pt.pInR + rc2.inR.length < 2 ^ w ∧
  pt.pInY + rc2.inY.length < 2 ^ w ∧ pt.pInL + rc2.inL.length < 2 ^ w

/-! ## 3. Stage (c): Refined Band Surface Tables (`lpRunRefBandTabs`) -/

/-- Pointers to the descriptor and 17 immutable output tables of Stage (c) (`lpRefBandStage`). -/
structure LpRunRefBandPtrs where
  pDesc : ℕ
  pRefT0 : ℕ
  pRefT1 : ℕ
  pRefT2 : ℕ
  pRefLb : ℕ
  pSurfFace : ℕ
  pSurfNp : ℕ
  pSurfPF : ℕ
  pSurfPO : ℕ
  pSurfVF : ℕ
  pSurfVO : ℕ
  pSurfEF : ℕ
  pSurfEO : ℕ
  pSurfFA : ℕ
  pSurfFB : ℕ
  pSurfCh : ℕ
  pInG1 : ℕ
  pInG2 : ℕ

/-- 28-word descriptor written at `pt.pDesc` by Stage (c). -/
noncomputable def lpRunRefBandDesc (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRefBandPtrs) : List ℕ :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  let sps := rb.surfCells.map Cell.ports
  let svs := rb.surfCells.map Cell.verts
  let ses := rb.surfCells.map Cell.edges
  [ pt.pRefT0, pt.pRefT1, pt.pRefT2, pt.pRefLb,
    pt.pSurfFace, pt.pSurfNp, pt.pSurfPF, pt.pSurfPO,
    pt.pSurfVF, pt.pSurfVO, pt.pSurfEF, pt.pSurfEO,
    pt.pSurfFA, pt.pSurfFB, pt.pSurfCh, pt.pInG1, pt.pInG2,
    rb.M_ref.F, rb.outer_ref, rb.f_open1, rb.f_open2,
    rb.surfCells.length, sps.flatten.length, svs.flatten.length, ses.flatten.length,
    rb.inG1.length, rb.inG2.length, rb.shift ]

/-- Agreement of a 10-word-per-cell chord table `surfCh` with `rb.surfChord`.

1. `hlen`: ten words for each cell.
2. `hne`: both lookups give the chord for two distinct terminals.
3. `hlp`: the lookup `lpChordLookup10` gives `rb.surfChord k a b` for all terminals `a`, `b`, also
   for `a = b`.
4. `hslice`: the six chord words of each cell are flags of `rb.M_ref`, also the words that no
   lookup reads. -/
structure LpSurfChordOk (rb : PlanarRefBandDet) (surfCh : List ℕ) : Prop where
  hlen : surfCh.length = 10 * rb.surfCells.length
  hne : ∀ k < rb.surfCells.length,
    let c := rb.surfCells.getD k emptyCell
    ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
      chordLookup10 surfCh k a b = rb.surfChord k a b ∧
      lpChordLookup10 surfCh k a b = rb.surfChord k a b
  hlp : ∀ k < rb.surfCells.length,
    let c := rb.surfCells.getD k emptyCell
    ∀ a ∈ c.ports, ∀ b ∈ c.ports, lpChordLookup10 surfCh k a b = rb.surfChord k a b
  hslice : ∀ k < rb.surfCells.length, ∀ z ∈ (surfCh.drop (10 * k + 4)).take 6, z < rb.M_ref.F

/-- Stage (c) output memory ownership: descriptor plus all 17 tables of `planarRefBandDet`,
parameterized by the 10-word chord table `surfCh`. -/
noncomputable def lpRunRefBandTabs (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRefBandPtrs) (surfCh : List ℕ) : Assn :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  let sps := rb.surfCells.map Cell.ports
  let svs := rb.surfCells.map Cell.verts
  let ses := rb.surfCells.map Cell.edges
  Assn.list pt.pDesc (lpRunRefBandDesc I st pt) *
  Assn.list pt.pRefT0 (mapT0Table rb.M_ref.toMap) *
  Assn.list pt.pRefT1 (mapT1Table rb.M_ref.toMap) *
  Assn.list pt.pRefT2 (mapT2Table rb.M_ref.toMap) *
  Assn.list pt.pRefLb (nodeMapLabEnc rb.M_ref) *
  Assn.list pt.pSurfFace (rb.surfCells.map Cell.face) *
  Assn.list pt.pSurfNp (rb.surfCells.map fun c => c.ports.length) *
  Assn.list pt.pSurfPF sps.flatten *
  Assn.list pt.pSurfPO (csrListOffs sps) *
  Assn.list pt.pSurfVF svs.flatten *
  Assn.list pt.pSurfVO (csrListOffs svs) *
  Assn.list pt.pSurfEF ses.flatten *
  Assn.list pt.pSurfEO (csrListOffs ses) *
  Assn.list pt.pSurfFA rb.surfFaceAs *
  Assn.list pt.pSurfFB rb.surfFaceBs *
  Assn.list pt.pSurfCh surfCh *
  Assn.list pt.pInG1 rb.inG1 *
  Assn.list pt.pInG2 rb.inG2

/-- Word-size fit condition for every Stage (c) table. -/
def LpRunRefBandPtrs.Fits (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRefBandPtrs) (w : ℕ) : Prop :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  let sps := rb.surfCells.map Cell.ports
  let svs := rb.surfCells.map Cell.verts
  let ses := rb.surfCells.map Cell.edges
  pt.pDesc + 28 < 2 ^ w ∧
  pt.pRefT0 + rb.M_ref.F < 2 ^ w ∧ pt.pRefT1 + rb.M_ref.F < 2 ^ w ∧
  pt.pRefT2 + rb.M_ref.F < 2 ^ w ∧ pt.pRefLb + rb.M_ref.F < 2 ^ w ∧
  pt.pSurfFace + rb.surfCells.length < 2 ^ w ∧ pt.pSurfNp + rb.surfCells.length < 2 ^ w ∧
  pt.pSurfPF + sps.flatten.length < 2 ^ w ∧ pt.pSurfPO + rb.surfCells.length + 1 < 2 ^ w ∧
  pt.pSurfVF + svs.flatten.length < 2 ^ w ∧ pt.pSurfVO + rb.surfCells.length + 1 < 2 ^ w ∧
  pt.pSurfEF + ses.flatten.length < 2 ^ w ∧ pt.pSurfEO + rb.surfCells.length + 1 < 2 ^ w ∧
  pt.pSurfFA + rb.surfCells.length < 2 ^ w ∧ pt.pSurfFB + rb.surfCells.length < 2 ^ w ∧
  pt.pSurfCh + 10 * rb.surfCells.length < 2 ^ w ∧
  pt.pInG1 + rb.inG1.length < 2 ^ w ∧ pt.pInG2 + rb.inG2.length < 2 ^ w

/-! ## 4. Stage (d): Level Cycles and Traces (`lpRunCyclesTabs`) -/

/-- Pointers to the descriptor and 12 CSR tables of Stage (d) (`lpCyclesStage`). -/
structure LpRunCyclesPtrs where
  pDesc : ℕ
  pD1VF : ℕ
  pD1VO : ℕ
  pD1EF : ℕ
  pD1EO : ℕ
  pD2VF : ℕ
  pD2VO : ℕ
  pD2EF : ℕ
  pD2EO : ℕ
  pG1F : ℕ
  pG1O : ℕ
  pG2F : ℕ
  pG2O : ℕ

/-- 18-word descriptor written at `pt.pDesc` by Stage (d). -/
noncomputable def lpRunCyclesDesc (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunCyclesPtrs) : List ℕ :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  let cyc := planarCyclesDet I cr rc2 rb
  [ pt.pD1VF, pt.pD1VO, pt.pD1EF, pt.pD1EO,
    pt.pD2VF, pt.pD2VO, pt.pD2EF, pt.pD2EO,
    pt.pG1F, pt.pG1O, pt.pG2F, pt.pG2O,
    (cyc.D1.map Cycle.verts).flatten.length, (cyc.D1.map Cycle.edges).flatten.length,
    (cyc.D2.map Cycle.verts).flatten.length, (cyc.D2.map Cycle.edges).flatten.length,
    cyc.Γ1.flatten.length, cyc.Γ2.flatten.length ]

/-- Stage (d) output memory ownership: descriptor plus CSR arrays of `D1, D2, Γ1, Γ2`. -/
noncomputable def lpRunCyclesTabs (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunCyclesPtrs) : Assn :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  let cyc := planarCyclesDet I cr rc2 rb
  let d1v := cyc.D1.map Cycle.verts; let d1e := cyc.D1.map Cycle.edges
  let d2v := cyc.D2.map Cycle.verts; let d2e := cyc.D2.map Cycle.edges
  Assn.list pt.pDesc (lpRunCyclesDesc I st pt) *
  Assn.list pt.pD1VF d1v.flatten * Assn.list pt.pD1VO (csrListOffs d1v) *
  Assn.list pt.pD1EF d1e.flatten * Assn.list pt.pD1EO (csrListOffs d1e) *
  Assn.list pt.pD2VF d2v.flatten * Assn.list pt.pD2VO (csrListOffs d2v) *
  Assn.list pt.pD2EF d2e.flatten * Assn.list pt.pD2EO (csrListOffs d2e) *
  Assn.list pt.pG1F cyc.Γ1.flatten * Assn.list pt.pG1O (csrListOffs cyc.Γ1) *
  Assn.list pt.pG2F cyc.Γ2.flatten * Assn.list pt.pG2O (csrListOffs cyc.Γ2)

/-- Word-size fit condition for every Stage (d) table. -/
def LpRunCyclesPtrs.Fits (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunCyclesPtrs) (w : ℕ) : Prop :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  let cyc := planarCyclesDet I cr rc2 rb
  let nLev := 3 * I.n + 2
  pt.pDesc + 18 < 2 ^ w ∧
  pt.pD1VF + (cyc.D1.map Cycle.verts).flatten.length < 2 ^ w ∧ pt.pD1VO + nLev + 1 < 2 ^ w ∧
  pt.pD1EF + (cyc.D1.map Cycle.edges).flatten.length < 2 ^ w ∧ pt.pD1EO + nLev + 1 < 2 ^ w ∧
  pt.pD2VF + (cyc.D2.map Cycle.verts).flatten.length < 2 ^ w ∧ pt.pD2VO + nLev + 1 < 2 ^ w ∧
  pt.pD2EF + (cyc.D2.map Cycle.edges).flatten.length < 2 ^ w ∧ pt.pD2EO + nLev + 1 < 2 ^ w ∧
  pt.pG1F + cyc.Γ1.flatten.length < 2 ^ w ∧ pt.pG1O + nLev + 1 < 2 ^ w ∧
  pt.pG2F + cyc.Γ2.flatten.length < 2 ^ w ∧ pt.pG2O + nLev + 1 < 2 ^ w

/-! ## 5. Stage (e): Two Opening Spheres, Host Rendition, and Band Outputs (`lpRunSpheresTabs`) -/

/-- Pointers for one peeled opening sphere `sp : PlanarSphereDet`. -/
structure LpRunSphPtrs where
  pMEnc : ℕ
  pPorts : ℕ
  pFace : ℕ
  pNp : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pFA : ℕ
  pFB : ℕ
  pCh : ℕ
  pGamF : ℕ
  pGamO : ℕ
  pInVF : ℕ
  pInEF : ℕ
  pCoreV : ℕ
  pCoreE : ℕ

/-- Agreement of a 10-word chord table `chTab` with `sp.chord` on every cell's terminal pairs. -/
def LpSphChordOk (sp : PlanarSphereDet) (chTab : List ℕ) : Prop :=
  chTab.length = 10 * sp.cells.length ∧
  ∀ k < sp.cells.length,
    let c := sp.cells.getD k emptyCell
    ∀ a ∈ c.ports, ∀ b ∈ c.ports, lpChordLookup10 chTab k a b = sp.chord k a b

/-- Memory ownership of one opening sphere `sp` with its 10-word chord table `chTab`. -/
def lpRunSphTabs (sp : PlanarSphereDet) (pt : LpRunSphPtrs) (chTab : List ℕ) : Assn :=
  let ps := sp.cells.map Cell.ports
  let vs := sp.cells.map Cell.verts
  let es := sp.cells.map Cell.edges
  Assn.list pt.pMEnc sp.M.encode *
  Assn.list pt.pPorts sp.ports *
  Assn.list pt.pFace (sp.cells.map Cell.face) *
  Assn.list pt.pNp (sp.cells.map fun c => c.ports.length) *
  Assn.list pt.pPF ps.flatten * Assn.list pt.pPO (csrListOffs ps) *
  Assn.list pt.pVF vs.flatten * Assn.list pt.pVO (csrListOffs vs) *
  Assn.list pt.pEF es.flatten * Assn.list pt.pEO (csrListOffs es) *
  Assn.list pt.pFA sp.faceAs * Assn.list pt.pFB sp.faceBs *
  Assn.list pt.pCh chTab *
  Assn.list pt.pGamF sp.Γ.flatten * Assn.list pt.pGamO (csrListOffs sp.Γ) *
  Assn.list pt.pInVF sp.insideV.flatten * Assn.list pt.pInEF sp.insideE.flatten *
  Assn.list pt.pCoreV sp.coreV * Assn.list pt.pCoreE sp.coreE

/-- Word-size fit condition for one opening sphere. -/
def LpRunSphPtrs.Fits (G : Graph) (n : ℕ) (sp : PlanarSphereDet) (pt : LpRunSphPtrs)
    (w : ℕ) : Prop :=
  let ps := sp.cells.map Cell.ports
  let vs := sp.cells.map Cell.verts
  let es := sp.cells.map Cell.edges
  let nLev := 3 * n + 2
  pt.pMEnc + sp.M.encode.length < 2 ^ w ∧
  pt.pPorts + sp.ports.length < 2 ^ w ∧
  pt.pFace + sp.cells.length < 2 ^ w ∧ pt.pNp + sp.cells.length < 2 ^ w ∧
  pt.pPF + ps.flatten.length < 2 ^ w ∧ pt.pPO + sp.cells.length + 1 < 2 ^ w ∧
  pt.pVF + vs.flatten.length < 2 ^ w ∧ pt.pVO + sp.cells.length + 1 < 2 ^ w ∧
  pt.pEF + es.flatten.length < 2 ^ w ∧ pt.pEO + sp.cells.length + 1 < 2 ^ w ∧
  pt.pFA + sp.cells.length < 2 ^ w ∧ pt.pFB + sp.cells.length < 2 ^ w ∧
  pt.pCh + 10 * sp.cells.length < 2 ^ w ∧
  pt.pGamF + sp.Γ.flatten.length < 2 ^ w ∧ pt.pGamO + nLev + 1 < 2 ^ w ∧
  pt.pInVF + nLev * G.n < 2 ^ w ∧ pt.pInEF + nLev * G.m < 2 ^ w ∧
  pt.pCoreV + G.n < 2 ^ w ∧ pt.pCoreE + G.m < 2 ^ w

/-- Pointers to the descriptor and all Stage (e) outputs (`planarPictureDet` parts). -/
structure LpRunSpheresPtrs where
  pDesc : ℕ
  sph0 : LpRunSphPtrs
  sph1 : LpRunSphPtrs
  pHostEnc : ℕ
  pVoutMask : ℕ
  pEoutMask : ℕ
  pCut0 : ℕ
  pCut1 : ℕ
  pJoin0 : ℕ
  pJoin1 : ℕ
  pEnter0 : ℕ
  pEnter1 : ℕ
  pSel : ℕ

/-- 25-word descriptor slice for one opening sphere. -/
def lpRunSphDesc (sp : PlanarSphereDet) (pt : LpRunSphPtrs) : List ℕ :=
  [ pt.pMEnc, pt.pPorts, pt.pFace, pt.pNp, pt.pPF, pt.pPO, pt.pVF, pt.pVO, pt.pEF, pt.pEO,
    pt.pFA, pt.pFB, pt.pCh, pt.pGamF, pt.pGamO, pt.pInVF, pt.pInEF, pt.pCoreV, pt.pCoreE,
    sp.M.encode.length, sp.fOpen, sp.fOut, sp.cells.length, sp.ports.length, sp.Γ.flatten.length ]

/-- 67-word descriptor written at `pt.pDesc` by Stage (e):
- slots `0..24`: `lpRunSphDesc sph0 pt.sph0`
- slots `25..49`: `lpRunSphDesc sph1 pt.sph1`
- slots `50..59`: `pHostEnc, pVoutMask, pEoutMask, pCut0, pCut1, pJoin0, pJoin1, pEnter0, pEnter1, pSel`
- slots `60..66`: `host.encode.length, hole0, hole1, rev0.toNat, rev1.toNat, nG 0, nG 1`. -/
noncomputable def lpRunSpheresDesc (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunSpheresPtrs) : List ℕ :=
  let pic := planarPictureDet I st
  lpRunSphDesc pic.sh.sph0 pt.sph0 ++
  lpRunSphDesc pic.sh.sph1 pt.sph1 ++
  [ pt.pHostEnc, pt.pVoutMask, pt.pEoutMask,
    pt.pCut0, pt.pCut1, pt.pJoin0, pt.pJoin1, pt.pEnter0, pt.pEnter1, pt.pSel,
    pic.sh.host.encode.length, pic.sh.hole0, pic.sh.hole1,
    pic.sh.rev0.toNat, pic.sh.rev1.toNat,
    I.nG ⟨0, by decide⟩, I.nG ⟨1, by decide⟩ ]

/-- Stage (e) output memory ownership: descriptor, both opening spheres, encoded host rendition,
and all band output masks/arrays. -/
noncomputable def lpRunSpheresTabs (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunSpheresPtrs) (ch0 ch1 : List ℕ) : Assn :=
  let pic := planarPictureDet I st
  Assn.list pt.pDesc (lpRunSpheresDesc I st pt) *
  lpRunSphTabs pic.sh.sph0 pt.sph0 ch0 *
  lpRunSphTabs pic.sh.sph1 pt.sph1 ch1 *
  Assn.list pt.pHostEnc pic.sh.host.encode *
  Assn.list pt.pVoutMask pic.voutMask *
  Assn.list pt.pEoutMask pic.eoutMask *
  Assn.list pt.pCut0 pic.cut0 * Assn.list pt.pCut1 pic.cut1 *
  Assn.list pt.pJoin0 pic.join0 * Assn.list pt.pJoin1 pic.join1 *
  Assn.list pt.pEnter0 pic.enter0 * Assn.list pt.pEnter1 pic.enter1 *
  Assn.list pt.pSel pic.sel

/-- Word-size fit condition for every Stage (e) table. -/
def LpRunSpheresPtrs.Fits (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunSpheresPtrs) (w : ℕ) : Prop :=
  let pic := planarPictureDet I st
  pt.pDesc + 67 < 2 ^ w ∧
  pt.sph0.Fits I.S.graph I.n pic.sh.sph0 w ∧
  pt.sph1.Fits I.S.graph I.n pic.sh.sph1 w ∧
  pt.pHostEnc + pic.sh.host.encode.length < 2 ^ w ∧
  pt.pVoutMask + I.S.graph.n < 2 ^ w ∧ pt.pEoutMask + I.S.graph.m < 2 ^ w ∧
  pt.pCut0 + pic.cut0.length < 2 ^ w ∧ pt.pCut1 + pic.cut1.length < 2 ^ w ∧
  pt.pJoin0 + pic.join0.length < 2 ^ w ∧ pt.pJoin1 + pic.join1.length < 2 ^ w ∧
  pt.pEnter0 + pic.enter0.length < 2 ^ w ∧ pt.pEnter1 + pic.enter1.length < 2 ^ w ∧
  pt.pSel + pic.sel.length < 2 ^ w

end

end MinorDecomp
