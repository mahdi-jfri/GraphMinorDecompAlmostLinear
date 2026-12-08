/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandStep
public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandFacts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Stage (c) Part A1 (`BandAlgoPlanarRunRefBandA1`)

Defines the shared Stage (c) input/validity structures and verifies `lpRunRefBandA1`,
which refines `(M_out, outerCells)` and `(M_rect, rectCells)` via `refAnnP` and `refRectP`
and saves `hpR` at `hp + 46`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Stage (c) skeleton-builder input parameterized by `(cr, rc2, rb)`. -/
def lpRunRefBandSkelInputAt (cr : PlanarCropDet) (rc2 : PlanarRectDet) (rb : PlanarRefBandDet) :
    LpRunRefBandSkelInput :=
  { Ω := cr.Ω_g, M_A := rb.M_A, holeOut := cr.hole_out
    x1 := rc2.x1, xR := rc2.xR, yR := rc2.yR, y1 := rc2.y1
    inX := rc2.inX, inY := rc2.inY, inR := rc2.inR, inL := rc2.inL }

/-- Stage (c) double-paste input parameterized by `(cr, rc2, rb)`. -/
noncomputable def lpRunRefBandPasteInputAt (cr : PlanarCropDet) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) : LpRunRefBandPasteInput :=
  let x1_face :=
    if h : cr.hole_out < rb.M_A.F then (rb.M_A.faceStep^[rb.shift] ⟨cr.hole_out, h⟩).1 else 0
  let p1 := lcPasteNDet rb.M_A rb.B x1_face 0
  let p2 := lcPasteNDet p1.1 rb.M_R (p1.2.2 2) rc2.f_rect
  { M_A := rb.M_A, B := rb.B, M_R := rb.M_R
    x1_face := x1_face, f_rect := rc2.f_rect, outer_out := cr.outer_out
    omLen := cr.Ω_g.length
    lenR := 4 + rc2.inX.length + rc2.inR.length + rc2.inY.length + rc2.inL.length
    p1 := p1, p2 := p2 }

/-- Free heap words from `hp + 28` used by `lpRunRefBandA`. -/
noncomputable def lpRunRefBandSpaceA (G : Graph) (cr : PlanarCropDet) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (xP : LpRunRefBandPasteInput) : ℕ :=
  19 +
  bandRefineMapSpace ⟨G, cr.M_out, cr.outerCells⟩ +
  bandRefineMapSpace ⟨G, rc2.M_rect, rc2.rectCells⟩ +
  lpRunRefBandSkelSpace (lpRunRefBandSkelInputAt cr rc2 rb) +
  lpRunRefBandPasteSpace xP

/-- Free heap words for the 11 surface-cell output arrays written by `lpRunRefBandB`. -/
def lpRunRefBandSpaceB (cr : PlanarCropDet) (rc2 : PlanarRectDet) : ℕ :=
  let nS := cr.outerCells.length + rc2.rectCells.length
  let pLen := (cr.outerCells.map Cell.ports).flatten.length +
    (rc2.rectCells.map Cell.ports).flatten.length
  let vLen := (cr.outerCells.map Cell.verts).flatten.length +
    (rc2.rectCells.map Cell.verts).flatten.length
  let eLen := (cr.outerCells.map Cell.edges).flatten.length +
    (rc2.rectCells.map Cell.edges).flatten.length
  17 * nS + 3 + pLen + vLen + eLen

/-- Total free heap words from `hp` needed for Stage (c) parameterized by `(G, cr, rc2, rb, xP)`. -/
noncomputable def lpRunRefBandSpaceAt (G : Graph) (cr : PlanarCropDet) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (xP : LpRunRefBandPasteInput) : ℕ :=
  28 + lpRunRefBandSpaceA G cr rc2 rb xP + lpRunRefBandSpaceB cr rc2

/-- Map and cell tables of `lpRunCropTabs` (everything except `pDesc` and `Ω_g`). -/
def lpRunRefBandCropRef (cr : PlanarCropDet) (pt : LpRunCropPtrs) : Assn :=
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  Assn.list pt.pOutT0 (mapT0Table cr.M_out.toMap) * Assn.list pt.pOutT1 (mapT1Table cr.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table cr.M_out.toMap) * Assn.list pt.pOutLb (nodeMapLabEnc cr.M_out) *
  Assn.list pt.pOutFace (cr.outerCells.map Cell.face) *
  Assn.list pt.pOutNp (cr.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOutPF ops.flatten * Assn.list pt.pOutPO (csrListOffs ops) *
  Assn.list pt.pOutVF ovs.flatten * Assn.list pt.pOutVO (csrListOffs ovs) *
  Assn.list pt.pOutEF oes.flatten * Assn.list pt.pOutEO (csrListOffs oes)

/-- Slice of `lpRunCropTabs` read by Stage (c). -/
def lpRunRefBandCropUsed (cr : PlanarCropDet) (pt : LpRunCropPtrs) (cropD : List ℕ) : Assn :=
  Assn.list pt.pDesc cropD * Assn.list pt.pOmG cr.Ω_g * lpRunRefBandCropRef cr pt

/-- Four interior boundary-side arrays of `lpRunRectTabs`. -/
def lpRunRefBandRectSides (rc2 : PlanarRectDet) (pt : LpRunRectPtrs) : Assn :=
  Assn.list pt.pInX rc2.inX * Assn.list pt.pInR rc2.inR *
  Assn.list pt.pInY rc2.inY * Assn.list pt.pInL rc2.inL

/-- Map and cell tables of `lpRunRectTabs` (everything except `pDesc` and the 4 sides). -/
def lpRunRefBandRectRef (rc2 : PlanarRectDet) (pt : LpRunRectPtrs) : Assn :=
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect) *
  Assn.list pt.pRectFace (rc2.rectCells.map Cell.face) *
  Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRectPF rps.flatten * Assn.list pt.pRectPO (csrListOffs rps) *
  Assn.list pt.pRectVF rvs.flatten * Assn.list pt.pRectVO (csrListOffs rvs) *
  Assn.list pt.pRectEF res.flatten * Assn.list pt.pRectEO (csrListOffs res)

/-- Slice of `lpRunRectTabs` read by Stage (c). -/
def lpRunRefBandRectUsed (rc2 : PlanarRectDet) (pt : LpRunRectPtrs) (rectD : List ℕ) : Assn :=
  Assn.list pt.pDesc rectD * lpRunRefBandRectSides rc2 pt * lpRunRefBandRectRef rc2 pt

/-- Opaque input record shared by `lpRunRefBandA1`, `lpRunRefBandA2`, `lpRunRefBandA`,
`lpRunRefBandB`, and `lpRunRefBand`. -/
structure LpRunRefBandCoreIn where
  G : Graph
  cr : PlanarCropDet
  rc2 : PlanarRectDet
  rb : PlanarRefBandDet
  xP : LpRunRefBandPasteInput
  ptCrop : LpRunCropPtrs
  ptRect : LpRunRectPtrs
  hp : ℕ
  cropD : List ℕ
  rectD : List ℕ

/-- Bundled validity hypotheses for `LpRunRefBandCoreIn`. -/
structure LpRunRefBandCoreValid (c : LpRunRefBandCoreIn) (w : ℕ) : Prop where
  hrb : c.rb = planarRefBandDet c.cr c.rc2
  hxP : c.xP = lpRunRefBandPasteInputAt c.cr c.rc2 c.rb
  hF : LpRunRefBandFactsAt c.G c.cr c.rc2
  hcSlots : c.cropD.length = 49 ∧
    c.cropD.getD 0 0 = c.ptCrop.pOmG ∧
    c.cropD.getD 3 0 = c.ptCrop.pOutT0 ∧ c.cropD.getD 4 0 = c.ptCrop.pOutT1 ∧
    c.cropD.getD 5 0 = c.ptCrop.pOutT2 ∧ c.cropD.getD 6 0 = c.ptCrop.pOutLb ∧
    c.cropD.getD 7 0 = c.ptCrop.pOutFace ∧ c.cropD.getD 8 0 = c.ptCrop.pOutNp ∧
    c.cropD.getD 9 0 = c.ptCrop.pOutPF ∧ c.cropD.getD 10 0 = c.ptCrop.pOutPO ∧
    c.cropD.getD 11 0 = c.ptCrop.pOutVF ∧ c.cropD.getD 12 0 = c.ptCrop.pOutVO ∧
    c.cropD.getD 13 0 = c.ptCrop.pOutEF ∧ c.cropD.getD 14 0 = c.ptCrop.pOutEO ∧
    c.cropD.getD 33 0 = c.cr.outer_out ∧ c.cropD.getD 34 0 = c.cr.hole_out ∧
    c.cropD.getD 35 0 = c.cr.Ω_g.length ∧ c.cropD.getD 36 0 = c.cr.M_out.F ∧
    c.cropD.getD 37 0 = c.cr.outerCells.length ∧
    c.cropD.getD 46 0 = (c.cr.outerCells.map Cell.ports).flatten.length ∧
    c.cropD.getD 47 0 = (c.cr.outerCells.map Cell.verts).flatten.length ∧
    c.cropD.getD 48 0 = (c.cr.outerCells.map Cell.edges).flatten.length
  hrSlots : c.rectD.length = 38 ∧
    c.rectD.getD 4 0 = c.ptRect.pRectT0 ∧ c.rectD.getD 5 0 = c.ptRect.pRectT1 ∧
    c.rectD.getD 6 0 = c.ptRect.pRectT2 ∧ c.rectD.getD 7 0 = c.ptRect.pRectLb ∧
    c.rectD.getD 8 0 = c.ptRect.pRectFace ∧ c.rectD.getD 9 0 = c.ptRect.pRectNp ∧
    c.rectD.getD 10 0 = c.ptRect.pRectPF ∧ c.rectD.getD 11 0 = c.ptRect.pRectPO ∧
    c.rectD.getD 12 0 = c.ptRect.pRectVF ∧ c.rectD.getD 13 0 = c.ptRect.pRectVO ∧
    c.rectD.getD 14 0 = c.ptRect.pRectEF ∧ c.rectD.getD 15 0 = c.ptRect.pRectEO ∧
    c.rectD.getD 18 0 = c.ptRect.pInX ∧ c.rectD.getD 19 0 = c.ptRect.pInR ∧
    c.rectD.getD 20 0 = c.ptRect.pInY ∧ c.rectD.getD 21 0 = c.ptRect.pInL ∧
    c.rectD.getD 24 0 = c.rc2.M_rect.F ∧ c.rectD.getD 25 0 = c.rc2.f_rect ∧
    c.rectD.getD 26 0 = c.rc2.rectCells.length ∧
    c.rectD.getD 27 0 = (c.rc2.rectCells.map Cell.ports).flatten.length ∧
    c.rectD.getD 28 0 = (c.rc2.rectCells.map Cell.verts).flatten.length ∧
    c.rectD.getD 29 0 = (c.rc2.rectCells.map Cell.edges).flatten.length ∧
    c.rectD.getD 30 0 = c.rc2.x1 ∧ c.rectD.getD 31 0 = c.rc2.xR ∧
    c.rectD.getD 32 0 = c.rc2.yR ∧ c.rectD.getD 33 0 = c.rc2.y1 ∧
    c.rectD.getD 34 0 = c.rc2.inX.length ∧ c.rectD.getD 35 0 = c.rc2.inR.length ∧
    c.rectD.getD 36 0 = c.rc2.inY.length ∧ c.rectD.getD 37 0 = c.rc2.inL.length
  hcFit : c.ptCrop.pDesc + 49 < 2 ^ w ∧ c.ptCrop.pOmG + c.cr.Ω_g.length < 2 ^ w ∧
    c.ptCrop.pOutT0 + c.cr.M_out.F < 2 ^ w ∧ c.ptCrop.pOutT1 + c.cr.M_out.F < 2 ^ w ∧
    c.ptCrop.pOutT2 + c.cr.M_out.F < 2 ^ w ∧ c.ptCrop.pOutLb + c.cr.M_out.F < 2 ^ w ∧
    c.ptCrop.pOutFace + c.cr.outerCells.length < 2 ^ w ∧
    c.ptCrop.pOutNp + c.cr.outerCells.length < 2 ^ w ∧
    c.ptCrop.pOutPF + (c.cr.outerCells.map Cell.ports).flatten.length < 2 ^ w ∧
    c.ptCrop.pOutPO + c.cr.outerCells.length + 1 < 2 ^ w ∧
    c.ptCrop.pOutVF + (c.cr.outerCells.map Cell.verts).flatten.length < 2 ^ w ∧
    c.ptCrop.pOutVO + c.cr.outerCells.length + 1 < 2 ^ w ∧
    c.ptCrop.pOutEF + (c.cr.outerCells.map Cell.edges).flatten.length < 2 ^ w ∧
    c.ptCrop.pOutEO + c.cr.outerCells.length + 1 < 2 ^ w
  hrFit : c.ptRect.pDesc + 38 < 2 ^ w ∧
    c.ptRect.pRectT0 + c.rc2.M_rect.F < 2 ^ w ∧ c.ptRect.pRectT1 + c.rc2.M_rect.F < 2 ^ w ∧
    c.ptRect.pRectT2 + c.rc2.M_rect.F < 2 ^ w ∧ c.ptRect.pRectLb + c.rc2.M_rect.F < 2 ^ w ∧
    c.ptRect.pRectFace + c.rc2.rectCells.length < 2 ^ w ∧
    c.ptRect.pRectNp + c.rc2.rectCells.length < 2 ^ w ∧
    c.ptRect.pRectPF + (c.rc2.rectCells.map Cell.ports).flatten.length < 2 ^ w ∧
    c.ptRect.pRectPO + c.rc2.rectCells.length + 1 < 2 ^ w ∧
    c.ptRect.pRectVF + (c.rc2.rectCells.map Cell.verts).flatten.length < 2 ^ w ∧
    c.ptRect.pRectVO + c.rc2.rectCells.length + 1 < 2 ^ w ∧
    c.ptRect.pRectEF + (c.rc2.rectCells.map Cell.edges).flatten.length < 2 ^ w ∧
    c.ptRect.pRectEO + c.rc2.rectCells.length + 1 < 2 ^ w ∧
    c.ptRect.pInX + c.rc2.inX.length < 2 ^ w ∧ c.ptRect.pInR + c.rc2.inR.length < 2 ^ w ∧
    c.ptRect.pInY + c.rc2.inY.length < 2 ^ w ∧ c.ptRect.pInL + c.rc2.inL.length < 2 ^ w
  hSpaceW : c.hp + lpRunRefBandSpaceAt c.G c.cr c.rc2 c.rb c.xP < 2 ^ w

/-- 11-word annulus refined-map descriptor written at `c.hp + 47`. -/
def lpRunRefBandAnnDesc (c : LpRunRefBandCoreIn) (poA : LhRunRefOnePtrs) : List ℕ :=
  [c.rb.M_A.F, c.cr.outerCells.length, poA.pT0, poA.pT1, poA.pT2, poA.pLb,
    poA.pFA, poA.pFB, poA.pCh, poA.pIsNode, poA.pEdgeCell]

/-- 11-word rectangle refined-map descriptor written at `c.hp + 47 + sA`. -/
def lpRunRefBandRectRefDesc (c : LpRunRefBandCoreIn) (poR : LhRunRefOnePtrs) : List ℕ :=
  [c.rb.M_R.F, c.rc2.rectCells.length, poR.pT0, poR.pT1, poR.pT2, poR.pLb,
    poR.pFA, poR.pFB, poR.pCh, poR.pIsNode, poR.pEdgeCell]

/-- Refined-map tables (`M_A` and `M_R`) passed from `lpRunRefBandA1` to `lpRunRefBandA2`. -/
def lpRunRefBandA1Maps (c : LpRunRefBandCoreIn) (poA poR : LhRunRefOnePtrs) : Assn :=
  Assn.list poA.pT0 (mapT0Table c.rb.M_A.toMap) * Assn.list poA.pT1 (mapT1Table c.rb.M_A.toMap) *
  Assn.list poA.pT2 (mapT2Table c.rb.M_A.toMap) * Assn.list poA.pLb (nodeMapLabEnc c.rb.M_A) *
  Assn.list poR.pT0 (mapT0Table c.rb.M_R.toMap) * Assn.list poR.pT1 (mapT1Table c.rb.M_R.toMap) *
  Assn.list poR.pT2 (mapT2Table c.rb.M_R.toMap) * Assn.list poR.pLb (nodeMapLabEnc c.rb.M_R)

/-- Refined cell-face and chord tables produced by `lpRunRefBandA1` and framed across
`lpRunRefBandA2` into `lpRunRefBandB`. -/
def lpRunRefBandA1Cells (c : LpRunRefBandCoreIn) (poA poR : LhRunRefOnePtrs) : Assn :=
  let nA := c.cr.outerCells.length
  let nR := c.rc2.rectCells.length
  Assn.list poA.pFA c.rb.faceAs_A * Assn.list poA.pFB c.rb.faceBs_A *
  Assn.list poA.pCh (lcRefineChordTabDet c.cr.M_out.F c.rb.M_A c.cr.outerCells nA) *
  Assn.list poR.pFA c.rb.faceAs_R * Assn.list poR.pFB c.rb.faceBs_R *
  Assn.list poR.pCh (lcRefineChordTabDet c.rc2.M_rect.F c.rb.M_R c.rc2.rectCells nR)

/-- Word-size bounds on the pointers produced by `lpRunRefBandA1`. -/
def lpRunRefBandA1Ok (c : LpRunRefBandCoreIn) (poA poR : LhRunRefOnePtrs) (w : ℕ) : Prop :=
  let nA := c.cr.outerCells.length
  let nR := c.rc2.rectCells.length
  poA.pT0 + c.rb.M_A.F < 2 ^ w ∧ poA.pT1 + c.rb.M_A.F < 2 ^ w ∧
  poA.pT2 + c.rb.M_A.F < 2 ^ w ∧ poA.pLb + c.rb.M_A.F < 2 ^ w ∧
  poA.pFA + nA < 2 ^ w ∧ poA.pFB + nA < 2 ^ w ∧ poA.pCh + 10 * nA < 2 ^ w ∧
  poR.pT0 + c.rb.M_R.F < 2 ^ w ∧ poR.pT1 + c.rb.M_R.F < 2 ^ w ∧
  poR.pT2 + c.rb.M_R.F < 2 ^ w ∧ poR.pLb + c.rb.M_R.F < 2 ^ w ∧
  poR.pFA + nR < 2 ^ w ∧ poR.pFB + nR < 2 ^ w ∧ poR.pCh + 10 * nR < 2 ^ w

/-- Explicit linear time bound of `lpRunRefBandA1`. -/
def lpRunRefBandA1Cost (G : Graph) (cr : PlanarCropDet) (rc2 : PlanarRectDet) : ℕ :=
  lpRunRefBandRefAnnCost ⟨G, cr.M_out, cr.outerCells⟩ +
  lpRunRefBandRefRectCost ⟨G, rc2.M_rect, rc2.rectCells⟩ + 80

/-- Stage (c) part A1: runs `refAnnP`, saves `hpR` at `hp + 46`, runs `refRectP`, returns `hpSkel`. -/
wram_def lpRunRefBandA1 (refAnnP refRectP : ℕ) (gn, gm, pCropDesc, pRectDesc, hp) {
  pSave := hp + 46
  hpA := hp + 47
  hpR := refAnnP(gn, gm, pCropDesc, hpA)
  mem[pSave] := hpR
  hpSkel := refRectP(gn, gm, pRectDesc, hpR)
  return hpSkel
}

/-- Specification of `lpRunRefBandA1`. -/
def lpRunRefBandA1Spec (w : ℕ) : Spec LpRunRefBandCoreIn where
  pre := fun c args =>
    let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
    let sR := bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩
    ⌜args = [c.G.n, c.G.m, c.ptCrop.pDesc, c.ptRect.pDesc, c.hp] ∧
      LpRunRefBandCoreValid c w⌝ *
    Assn.list c.ptCrop.pDesc c.cropD * lpRunRefBandCropRef c.cr c.ptCrop *
    Assn.list c.ptRect.pDesc c.rectD * lpRunRefBandRectRef c.rc2 c.ptRect *
    Assn.free (c.hp + 46) (1 + sA + sR)
  post := fun c args ret =>
    let sA := bandRefineMapSpace ⟨c.G, c.cr.M_out, c.cr.outerCells⟩
    let sR := bandRefineMapSpace ⟨c.G, c.rc2.M_rect, c.rc2.rectCells⟩
    ⨆ (poA : LhRunRefOnePtrs) (poR : LhRunRefOnePtrs),
      ⌜args = [c.G.n, c.G.m, c.ptCrop.pDesc, c.ptRect.pDesc, c.hp] ∧
        ret = c.hp + 47 + sA + sR ∧
        lpRunRefBandA1Ok c poA poR w⌝ *
      Assn.list c.ptCrop.pDesc c.cropD * lpRunRefBandCropRef c.cr c.ptCrop *
      Assn.list c.ptRect.pDesc c.rectD * lpRunRefBandRectRef c.rc2 c.ptRect *
      ((c.hp + 46) ↦ (c.hp + 47 + sA)) *
      Assn.list (c.hp + 47) (lpRunRefBandAnnDesc c poA) *
      Assn.list (c.hp + 47 + sA) (lpRunRefBandRectRefDesc c poR) *
      lpRunRefBandA1Maps c poA poR *
      lpRunRefBandA1Cells c poA poR

/-- Extract the 14 deterministic field equalities of `xP` without unfolding `planarRefBandDet`. -/
theorem lpRunRefBand_paste_fields {cr : PlanarCropDet} {rc2 : PlanarRectDet}
    {rb : PlanarRefBandDet} {xP : LpRunRefBandPasteInput}
    (hrb : rb = planarRefBandDet cr rc2) (hxP : xP = lpRunRefBandPasteInputAt cr rc2 rb) :
    xP.M_A = rb.M_A ∧ xP.B = rb.B ∧ xP.M_R = rb.M_R ∧
    xP.f_rect = rc2.f_rect ∧ xP.outer_out = cr.outer_out ∧ xP.omLen = cr.Ω_g.length ∧
    xP.lenR = 4 + rc2.inX.length + rc2.inR.length + rc2.inY.length + rc2.inL.length ∧
    xP.M_ref = rb.M_ref ∧ xP.outer_ref = rb.outer_ref ∧
    xP.f_open1 = rb.f_open1 ∧ xP.f_open2 = rb.f_open2 ∧
    rb.surfFaceAs = rb.faceAs_A.map xP.mapAFn ++ rb.faceAs_R.map xP.mapRFn ∧
    rb.surfFaceBs = rb.faceBs_A.map xP.mapAFn ++ rb.faceBs_R.map xP.mapRFn ∧
    (∀ k a b, rb.surfChord k a b =
      if k < cr.outerCells.length then xP.mapAFn (rb.chordA k a b)
      else xP.mapRFn (rb.chordR (k - cr.outerCells.length) a b)) := by
  have hDet := lpRunRefBand_det_fields cr rc2
  rw [← hrb] at hDet
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMref, houter, hopen1, hopen2, _, hsfa, hsfb, hsch⟩ :=
    hDet
  subst hxP
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hMref.symm, houter.symm, hopen1.symm, hopen2.symm,
    hsfa, hsfb, fun k a b => congrFun (congrFun (congrFun hsch k) a) b⟩

end

private lemma refBandA1_unfold_refOne (G : Graph) (M0 : NodeMap) (cells : List Cell)
    (pt : LhRunRefOnePtrs) :
    lhRunRefOneTabs G M0 cells pt ≤
      Assn.list pt.pDesc (pt.desc M0 cells) *
      Assn.list pt.pT0 (mapT0Table (letterRefineDet M0 cells).M.toMap) *
      Assn.list pt.pT1 (mapT1Table (letterRefineDet M0 cells).M.toMap) *
      Assn.list pt.pT2 (mapT2Table (letterRefineDet M0 cells).M.toMap) *
      Assn.list pt.pLb (nodeMapLabEnc (letterRefineDet M0 cells).M) *
      Assn.list pt.pFA (letterRefineDet M0 cells).faceAs *
      Assn.list pt.pFB (letterRefineDet M0 cells).faceBs *
      Assn.list pt.pCh (lcRefineChordTabDet M0.F (letterRefineDet M0 cells).M cells cells.length) *
      Assn.gc := by
  unfold lhRunRefOneTabs; sep_entail

private lemma refBandA1_free_split (hp sA sR : ℕ) :
    Assn.free (hp + 46) (1 + sA + sR) =
      ((hp + 46) ↦ 0) * Assn.free (hp + 47) sA * Assn.free (hp + 47 + sA) sR := by
  have hjoin : ∀ a m n, Assn.free a m * Assn.free (a + m) n = Assn.free a (m + n) :=
    fun a m n => (Assn.free_add' a m n).symm
  have h1 : ((hp + 46) ↦ 0) = Assn.free (hp + 46) 1 := by simp [Assn.free, Assn.list]
  rw [h1, show hp + 47 + sA = hp + 46 + (1 + sA) by wr_omega,
    show hp + 47 = hp + 46 + 1 by wr_omega, hjoin, hjoin]

/-- Verification of `lpRunRefBandA1`. -/
public theorem lpRunRefBandA1_meets {w : ℕ} {p : Program} {fn refAnnP refRectP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandA1 refAnnP refRectP))
    (hRefAnn : Meets w p refAnnP ((lpRunRefBandRefAnnSpec w).withCost fun x _ =>
      lpRunRefBandRefAnnCost x.1))
    (hRefRect : Meets w p refRectP ((lpRunRefBandRefRectSpec w).withCost fun x _ =>
      lpRunRefBandRefRectCost x.1)) :
    Meets w p fn ((lpRunRefBandA1Spec w).withCost fun c _ =>
      lpRunRefBandA1Cost c.G c.cr c.rc2) := by
  sep_enter c with hV
  rcases c with ⟨G, cr, rc2, rb, xP, ptCrop, ptRect, hp_1, cropD, rectD⟩
  obtain ⟨hrb, _, hF, hcSlots, hrSlots, hcFit, hrFit, hSpaceW⟩ := hV
  dsimp only at *
  have hRefAnnF := hF.hRefAnn
  have hRefRectF := hF.hRefRect
  wr_set nA := cr.outerCells.length
  wr_set nR := rc2.rectCells.length
  wr_set xA : BandRefineMapInput := ⟨G, cr.M_out, cr.outerCells⟩
  wr_set xR : BandRefineMapInput := ⟨G, rc2.M_rect, rc2.rectCells⟩
  wr_set sA := bandRefineMapSpace xA
  wr_set sR := bandRefineMapSpace xR
  have hSpAt : lpRunRefBandSpaceAt G cr rc2 rb xP =
      28 + (19 + sA + sR + lpRunRefBandSkelSpace (lpRunRefBandSkelInputAt cr rc2 rb) +
        lpRunRefBandPasteSpace xP) + lpRunRefBandSpaceB cr rc2 := rfl
  have hsA_val : sA = 4 * cr.M_out.F + 66 * nA + G.n + G.m + 11 := rfl
  have hsR_val : sR = 4 * rc2.M_rect.F + 66 * nR + G.n + G.m + 11 := rfl
  have hSp1 : hp_1 + 47 + sA + sR < 2 ^ w := by rw [hSpAt] at hSpaceW; wr_omega
  clear hSpaceW hSpAt hF
  dsimp only [lpRunRefBandA1Cost]
  sep_apply (refBandA1_free_split hp_1 sA sR)
  sep_step; sep_step
  -- 1. `refAnnP`
  obtain ⟨hcDL, _, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, _, _, hc13, hc14,
    _, _, _, hc36, hc37, _, _, _⟩ := hcSlots
  obtain ⟨hcDescW, _, hcT0W, hcT1W, hcT2W, hcLbW, hcFaceW, hcNpW, hcPFW, hcPOW,
    _, _, hcEFW, hcEOW⟩ := hcFit
  have hUnfC : lpRunRefBandCropRef cr ptCrop =
      Assn.list ptCrop.pOutT0 (mapT0Table cr.M_out.toMap) *
      Assn.list ptCrop.pOutT1 (mapT1Table cr.M_out.toMap) *
      Assn.list ptCrop.pOutT2 (mapT2Table cr.M_out.toMap) *
      Assn.list ptCrop.pOutLb (nodeMapLabEnc cr.M_out) *
      Assn.list ptCrop.pOutFace (cr.outerCells.map Cell.face) *
      Assn.list ptCrop.pOutNp (cr.outerCells.map (fun c => c.ports.length)) *
      Assn.list ptCrop.pOutPF (cr.outerCells.map Cell.ports).flatten *
      Assn.list ptCrop.pOutPO (csrListOffs (cr.outerCells.map Cell.ports)) *
      Assn.list ptCrop.pOutVF (cr.outerCells.map Cell.verts).flatten *
      Assn.list ptCrop.pOutVO (csrListOffs (cr.outerCells.map Cell.verts)) *
      Assn.list ptCrop.pOutEF (cr.outerCells.map Cell.edges).flatten *
      Assn.list ptCrop.pOutEO (csrListOffs (cr.outerCells.map Cell.edges)) := rfl
  sep_apply hUnfC
  simp only [← hc3, ← hc4, ← hc5, ← hc6, ← hc7, ← hc8, ← hc9, ← hc10, ← hc13, ← hc14]
    at hcT0W hcT1W hcT2W hcLbW hcFaceW hcNpW hcPFW hcPOW hcEFW hcEOW ⊢
  sep_step from (xA, cropD) with hpoADesc hpoAFits
  try subst hpR
  rw [hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc13, hc14]
  obtain ⟨_, hpoAT0W, hpoAT1W, hpoAT2W, hpoALbW, hpoAFAW, hpoAFBW, hpoAChW, _, _⟩ := hpoAFits
  have hMA_rf : (letterRefineDet cr.M_out cr.outerCells).M = rb.M_A := by
    have hD := lpRunRefBand_det_fields cr rc2; rw [← hrb] at hD; exact hD.1.symm
  rw [hMA_rf] at hpoAT0W hpoAT1W hpoAT2W hpoALbW
  clear hMA_rf hcDL hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc13 hc14 hc36 hc37
    hcDescW hcT0W hcT1W hcT2W hcLbW hcFaceW hcNpW hcPFW hcPOW hcEFW hcEOW hRefAnnF
  -- Save `hpR` at `hp_1 + 46`
  sep_step
  -- 2. `refRectP`
  obtain ⟨hrDL, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, _, _, hr14, hr15,
    _, _, _, _, hr24, _, hr26, _, _, _, _, _, _, _, _, _, _, _⟩ := hrSlots
  obtain ⟨hrDescW, hrT0W, hrT1W, hrT2W, hrLbW, hrFaceW, hrNpW, hrPFW, hrPOW,
    _, _, hrEFW, hrEOW, _, _, _, _⟩ := hrFit
  have hUnfR : lpRunRefBandRectRef rc2 ptRect =
      Assn.list ptRect.pRectT0 (mapT0Table rc2.M_rect.toMap) *
      Assn.list ptRect.pRectT1 (mapT1Table rc2.M_rect.toMap) *
      Assn.list ptRect.pRectT2 (mapT2Table rc2.M_rect.toMap) *
      Assn.list ptRect.pRectLb (nodeMapLabEnc rc2.M_rect) *
      Assn.list ptRect.pRectFace (rc2.rectCells.map Cell.face) *
      Assn.list ptRect.pRectNp (rc2.rectCells.map (fun c => c.ports.length)) *
      Assn.list ptRect.pRectPF (rc2.rectCells.map Cell.ports).flatten *
      Assn.list ptRect.pRectPO (csrListOffs (rc2.rectCells.map Cell.ports)) *
      Assn.list ptRect.pRectVF (rc2.rectCells.map Cell.verts).flatten *
      Assn.list ptRect.pRectVO (csrListOffs (rc2.rectCells.map Cell.verts)) *
      Assn.list ptRect.pRectEF (rc2.rectCells.map Cell.edges).flatten *
      Assn.list ptRect.pRectEO (csrListOffs (rc2.rectCells.map Cell.edges)) := rfl
  sep_apply hUnfR
  simp only [← hr4, ← hr5, ← hr6, ← hr7, ← hr8, ← hr9, ← hr10, ← hr11, ← hr14, ← hr15]
    at hrT0W hrT1W hrT2W hrLbW hrFaceW hrNpW hrPFW hrPOW hrEFW hrEOW ⊢
  sep_step from (xR, rectD) with hpoRDesc hpoRFits
  try subst hpSkel
  rw [hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr14, hr15]
  obtain ⟨_, hpoRT0W, hpoRT1W, hpoRT2W, hpoRLbW, hpoRFAW, hpoRFBW, hpoRChW, _, _⟩ := hpoRFits
  clear hrDL hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr14 hr15 hr24 hr26
    hrDescW hrT0W hrT1W hrT2W hrLbW hrFaceW hrNpW hrPFW hrPOW hrEFW hrEOW hRefRectF
  have hDet := lpRunRefBand_det_fields cr rc2
  rw [← hrb] at hDet
  obtain ⟨hM_A_f, hFA_f, hFB_f, _, hM_R_f, hFR_f, hFBR_f, _, _, _, _, _,
    _, _, _, _, _, _, _, _⟩ := hDet
  sep_apply (refBandA1_unfold_refOne xA.G xA.M xA.cells po)
  sep_apply (refBandA1_unfold_refOne xR.G xR.M xR.cells po_1)
  dsimp only [xA, xR]
  have hMA_rf : (letterRefineDet cr.M_out cr.outerCells).M = rb.M_A := hM_A_f.symm
  have hFAA_rf : (letterRefineDet cr.M_out cr.outerCells).faceAs = rb.faceAs_A := by
    rw [hFA_f, ← hMA_rf]; rfl
  have hFBA_rf : (letterRefineDet cr.M_out cr.outerCells).faceBs = rb.faceBs_A := by
    rw [hFB_f, ← hMA_rf]; rfl
  have hMR_rf : (letterRefineDet rc2.M_rect rc2.rectCells).M = rb.M_R := hM_R_f.symm
  have hFAR_rf : (letterRefineDet rc2.M_rect rc2.rectCells).faceAs = rb.faceAs_R := by
    rw [hFR_f, ← hMR_rf]; rfl
  have hFBR_rf : (letterRefineDet rc2.M_rect rc2.rectCells).faceBs = rb.faceBs_R := by
    rw [hFBR_f, ← hMR_rf]; rfl
  rw [hMR_rf] at hpoRT0W hpoRT1W hpoRT2W hpoRLbW
  rw [hpoADesc, hpoRDesc, hMA_rf, hFAA_rf, hFBA_rf, hMR_rf, hFAR_rf, hFBR_rf]
  have hpoAD_eq : po.desc cr.M_out cr.outerCells =
      [rb.M_A.F, nA, po.pT0, po.pT1, po.pT2, po.pLb, po.pFA, po.pFB, po.pCh, po.pIsNode,
        po.pEdgeCell] := by
    unfold LhRunRefOnePtrs.desc; dsimp only; rw [hMA_rf]
  have hpoRD_eq : po_1.desc rc2.M_rect rc2.rectCells =
      [rb.M_R.F, nR, po_1.pT0, po_1.pT1, po_1.pT2, po_1.pLb, po_1.pFA, po_1.pFB, po_1.pCh,
        po_1.pIsNode, po_1.pEdgeCell] := by
    unfold LhRunRefOnePtrs.desc; dsimp only; rw [hMR_rf]
  rw [hpoAD_eq, hpoRD_eq]
  dsimp only [xA, xR]
  have hOk : lpRunRefBandA1Ok ⟨G, cr, rc2, rb, xP, ptCrop, ptRect, hp_1, cropD, rectD⟩ po po_1 w :=
    ⟨hpoAT0W, hpoAT1W, hpoAT2W, hpoALbW, hpoAFAW, hpoAFBW, hpoAChW,
      hpoRT0W, hpoRT1W, hpoRT2W, hpoRLbW, hpoRFAW, hpoRFBW, hpoRChW⟩
  refine SE.ret ((EvalsTo.reg 8).congr_val (v := hp_1 + 47 + sA + sR) rfl) rfl rfl ?_
  dsimp only [Spec.withCost, lpRunRefBandA1Spec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup_of_le po (le_iSup_of_le po_1 le_rfl)) le_rfl)
  dsimp only [List.foldr, sA, sR, xA, xR, lpRunRefBandCropRef, lpRunRefBandRectRef,
    lpRunRefBandAnnDesc, lpRunRefBandRectRefDesc, lpRunRefBandA1Maps, lpRunRefBandA1Cells]
  sep_entail
  dsimp [Expr.size]; wr_omega

end MinorDecomp
