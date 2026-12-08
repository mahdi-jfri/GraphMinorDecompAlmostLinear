/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoRefineMapRun
public import MinorDecomp.Nest.BandAlgoLetterCrossRunRefineDesc
public import MinorDecomp.Nest.BandAlgoLetterCrossRunRefineFacts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (c) of the Crosscap Lemma 10.7 Program (`lcRunRefine`)

Wraps the generic single-map refinement procedure `bandRefineMap` (`Nest/BandAlgoRefineMapRun.lean`)
for the crosscap letter pipeline:

- `lcRunRefAnnInput idx` and `lcRunRefRectInput idx st`: package the restricted outer annulus
  `(cr.M_out, cr.outerCells)` and cut rectangle `(rc2.M_rect, rc2.rectCells)` as
  `BandRefineMapInput` records.
- `LcRunRefineMapFacts.toBandRefineMapFacts`: converts `LcRunRefineMapFacts` (proved from
  `Lemma107Pre`, `LetterCrossCropCert`, and `LetterCrossStripValid` in
  `Nest/BandAlgoLetterCrossRunRefineFacts.lean`) directly to `BandRefineMapFacts`.
- `lcRunRefine`: reads the annulus and rectangle table pointers from `pCropDesc` and `pRectDesc`,
  calls `bandRefineMap` twice at `hp + 16` and `hp + 16 + bandRefineMapSpace (lcRunRefAnnInput idx)`,
  assembles the 16-word `lcRunRefineDesc` at `hp` via `lcRunRefineDescBuild`, and returns `hp`.
- `lcRunRefineSpec` and `lcRunRefine_meets`: proves full correctness and explicit linear cost
  `lcRunRefineCost idx st`, delivering `lcRunRefineTabs idx st ptRef` with `ptRef.Fits idx st w`
  while preserving `lcRunCropTabs` and `lcRunRectTabs`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Package the restricted outer annulus `(cr.M_out, cr.outerCells)` as a `BandRefineMapInput`. -/
noncomputable def lcRunRefAnnInput (idx : Lemma107Idx) : BandRefineMapInput where
  G := idx.S.graph
  M := (letterCrossCropDet idx).M_out
  cells := (letterCrossCropDet idx).outerCells

/-- Package the cut rectangle `(rc2.M_rect, rc2.rectCells)` as a `BandRefineMapInput`. -/
noncomputable def lcRunRefRectInput (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    BandRefineMapInput where
  G := idx.S.graph
  M := (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect
  cells := (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells

/-- Free heap space (words from `hp`) used by `lcRunRefine`: 16 words for `lcRunRefineDesc` at `hp`
followed by one `bandRefineMapSpace` block for the annulus and one for the rectangle. -/
noncomputable def lcRunRefineSpace (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  16 + bandRefineMapSpace (lcRunRefAnnInput idx) + bandRefineMapSpace (lcRunRefRectInput idx st)

/-- Explicit linear time bound of `lcRunRefine`. -/
noncomputable def lcRunRefineCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  bandRefineMapCost (lcRunRefAnnInput idx) + bandRefineMapCost (lcRunRefRectInput idx st) +
    lcRunRefineDescBuildCost + 400

/-- Stage (c) wrapper procedure: reads annulus pointers from `pCropDesc`, calls `refineMapP`
(`bandRefineMap`) at `hp + 16`, reads rectangle pointers from `pRectDesc`, calls `refineMapP`
after the annulus block, builds the 16-word `lcRunRefineDesc` at `hp` via `descBuildP`
(`lcRunRefineDescBuild`), and returns `hp`. -/
wram_def lcRunRefine (refineMapP descBuildP : ℕ) (gn, gm, pCropDesc, pRectDesc, hp) {
  hpA := hp + 16
  F := mem[pCropDesc + 34]
  nc := mem[pCropDesc + 35]
  t0 := mem[pCropDesc + 3]
  t1 := mem[pCropDesc + 4]
  t2 := mem[pCropDesc + 5]
  lb := mem[pCropDesc + 6]
  fc := mem[pCropDesc + 7]
  np := mem[pCropDesc + 8]
  pf := mem[pCropDesc + 9]
  pof := mem[pCropDesc + 10]
  ef := mem[pCropDesc + 13]
  eo := mem[pCropDesc + 14]
  r := refineMapP(t0, t1, t2, lb, F, nc, fc, np, pf, pof, ef, eo, gn, gm, hpA)
  hpR := hpA + 4 * F + 33 * nc + 33 * nc + gn + gm + 11
  F := mem[pRectDesc + 24]
  nc := mem[pRectDesc + 26]
  t0 := mem[pRectDesc + 4]
  t1 := mem[pRectDesc + 5]
  t2 := mem[pRectDesc + 6]
  lb := mem[pRectDesc + 7]
  fc := mem[pRectDesc + 8]
  np := mem[pRectDesc + 9]
  pf := mem[pRectDesc + 10]
  pof := mem[pRectDesc + 11]
  ef := mem[pRectDesc + 14]
  eo := mem[pRectDesc + 15]
  r := refineMapP(t0, t1, t2, lb, F, nc, fc, np, pf, pof, ef, eo, gn, gm, hpR)
  u := descBuildP(hpA, hpR, hp)
  return hp
}

/-- Specification of `lcRunRefine`: reads `lcRunCropTabs` and `lcRunRectTabs`, keeps them intact,
and produces `lcRunRefineTabs` with its 16-word descriptor at `hp` and `ptRef.Fits idx st w`. -/
def lcRunRefineSpec (w : ℕ) : Spec (Lemma107Idx × LetterCrossStripOut) where
  pre := fun (idx, st) args =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    ⨆ (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (hp : ℕ),
      ⌜args = [idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, ptRect.pDesc, hp] ∧
        LcRunRefineMapFacts idx.S.graph cr.M_out cr.outerCells ∧
        LcRunRefineMapFacts idx.S.graph rc2.M_rect rc2.rectCells ∧
        ptCrop.Fits idx w ∧ ptRect.Fits idx st w ∧
        hp + lcRunRefineSpace idx st < 2 ^ w⌝ *
      lcRunCropTabs idx ptCrop *
      lcRunRectTabs idx st ptRect *
      Assn.free hp (lcRunRefineSpace idx st)
  post := fun (idx, st) args ret =>
    ⨆ (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (hp : ℕ) (ptRef : LcRunRefinePtrs),
      ⌜args = [idx.S.graph.n, idx.S.graph.m, ptCrop.pDesc, ptRect.pDesc, hp] ∧
        ret = hp ∧ ptRef.pDesc = hp ∧ ptRef.Fits idx st w⌝ *
      lcRunCropTabs idx ptCrop *
      lcRunRectTabs idx st ptRect *
      lcRunRefineTabs idx st ptRef

end

/-! ## Private Helpers -/

@[irreducible] private noncomputable def lhRefOneTabsTail (G : Graph) (M : NodeMap)
    (cells : List Cell) (po : LhRunRefOnePtrs) : Assn :=
  let rf := letterRefineDet M cells
  Assn.list po.pT0 (mapT0Table rf.M.toMap) *
  Assn.list po.pT1 (mapT1Table rf.M.toMap) *
  Assn.list po.pT2 (mapT2Table rf.M.toMap) *
  Assn.list po.pLb (nodeMapLabEnc rf.M) *
  Assn.list po.pFA rf.faceAs *
  Assn.list po.pFB rf.faceBs *
  Assn.list po.pCh (lcRefineChordTabDet M.F rf.M cells cells.length) *
  Assn.list po.pIsNode (lcNodeMaskDet rf.M G.n) *
  Assn.list po.pEdgeCell (lcEdgeCellTabDet cells G.m)

private theorem lhRefOneTabs_split_desc (G : Graph) (M : NodeMap) (cells : List Cell)
    (po : LhRunRefOnePtrs) :
    lhRunRefOneTabs G M cells po =
      Assn.list po.pDesc (po.desc M cells) * lhRefOneTabsTail G M cells po := by
  unfold lhRunRefOneTabs lhRefOneTabsTail
  simp only [mul_assoc]

private theorem list46_ref_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
     a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37, a38, a39, a40, a41, a42, a43, a44, a45]
    ∃ (_ : L.length = 46),
      L[3]'(by wr_omega) = a3 ∧ L[4]'(by wr_omega) = a4 ∧ L[5]'(by wr_omega) = a5 ∧
      L[6]'(by wr_omega) = a6 ∧ L[7]'(by wr_omega) = a7 ∧ L[8]'(by wr_omega) = a8 ∧
      L[9]'(by wr_omega) = a9 ∧ L[10]'(by wr_omega) = a10 ∧ L[13]'(by wr_omega) = a13 ∧
      L[14]'(by wr_omega) = a14 ∧ L[34]'(by wr_omega) = a34 ∧ L[35]'(by wr_omega) = a35 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lcRunCropDesc_ref_slots (idx : Lemma107Idx) (pt : LcRunCropPtrs) :
    ∃ (D : List ℕ) (_ : D.length = 46),
      D = lcRunCropDesc idx pt ∧
      D[3]'(by wr_omega) = pt.pOutT0 ∧ D[4]'(by wr_omega) = pt.pOutT1 ∧
      D[5]'(by wr_omega) = pt.pOutT2 ∧ D[6]'(by wr_omega) = pt.pOutLb ∧
      D[7]'(by wr_omega) = pt.pOutFace ∧ D[8]'(by wr_omega) = pt.pOutNp ∧
      D[9]'(by wr_omega) = pt.pOutPF ∧ D[10]'(by wr_omega) = pt.pOutPO ∧
      D[13]'(by wr_omega) = pt.pOutEF ∧ D[14]'(by wr_omega) = pt.pOutEO ∧
      D[34]'(by wr_omega) = (letterCrossCropDet idx).M_out.F ∧
      D[35]'(by wr_omega) = (letterCrossCropDet idx).outerCells.length := by
  obtain ⟨hL, h3, h4, h5, h6, h7, h8, h9, h10, h13, h14, h34, h35⟩ :=
    list46_ref_slots pt.pOmG pt.pVMask pt.pEMask
      pt.pOutT0 pt.pOutT1 pt.pOutT2 pt.pOutLb
      pt.pOutFace pt.pOutNp pt.pOutPF pt.pOutPO pt.pOutVF pt.pOutVO pt.pOutEF pt.pOutEO
      pt.pSgG pt.pSgSites pt.pR0Verts
      pt.pKeptV pt.pKeptE pt.pBX0 pt.pBY0 pt.pXsub pt.pYsub pt.pPcrop pt.pMCI0
      (letterCrossCropDet idx).g (letterCrossCropDet idx).x0 (letterCrossCropDet idx).xLast
      (letterCrossCropDet idx).yFirst (letterCrossCropDet idx).yLast
      (letterCrossCropDet idx).outer_out (letterCrossCropDet idx).hole_out
      (letterCrossCropDet idx).Ω_g.length (letterCrossCropDet idx).M_out.F
      (letterCrossCropDet idx).outerCells.length (letterCrossCropDet idx).S_g.graph.encode.length
      (letterCrossCropDet idx).S_g.graph.n (letterCrossCropDet idx).S_g.graph.m
      (if h : idx.c + 1 < idx.s then (idx.C ⟨idx.c + 1, h⟩).verts.length else 0)
      (letterCrossCropDet idx).X_sub.length (letterCrossCropDet idx).Y_sub.length
      (letterCrossCropDet idx).P_crop.encode.length
      ((letterCrossCropDet idx).outerCells.map Cell.ports).flatten.length
      ((letterCrossCropDet idx).outerCells.map Cell.verts).flatten.length
      ((letterCrossCropDet idx).outerCells.map Cell.edges).flatten.length
  exact ⟨lcRunCropDesc idx pt, hL, rfl, h3, h4, h5, h6, h7, h8, h9, h10, h13, h14, h34, h35⟩

private theorem list38_ref_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
     a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37]
    ∃ (_ : L.length = 38),
      L[4]'(by wr_omega) = a4 ∧ L[5]'(by wr_omega) = a5 ∧ L[6]'(by wr_omega) = a6 ∧
      L[7]'(by wr_omega) = a7 ∧ L[8]'(by wr_omega) = a8 ∧ L[9]'(by wr_omega) = a9 ∧
      L[10]'(by wr_omega) = a10 ∧ L[11]'(by wr_omega) = a11 ∧ L[14]'(by wr_omega) = a14 ∧
      L[15]'(by wr_omega) = a15 ∧ L[24]'(by wr_omega) = a24 ∧ L[26]'(by wr_omega) = a26 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lcRunRectDesc_ref_slots (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) :
    let rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st
    ∃ (D : List ℕ) (_ : D.length = 38),
      D = lcRunRectDesc idx st pt ∧
      D[4]'(by wr_omega) = pt.pRectT0 ∧ D[5]'(by wr_omega) = pt.pRectT1 ∧
      D[6]'(by wr_omega) = pt.pRectT2 ∧ D[7]'(by wr_omega) = pt.pRectLb ∧
      D[8]'(by wr_omega) = pt.pRectFace ∧ D[9]'(by wr_omega) = pt.pRectNp ∧
      D[10]'(by wr_omega) = pt.pRectPF ∧ D[11]'(by wr_omega) = pt.pRectPO ∧
      D[14]'(by wr_omega) = pt.pRectEF ∧ D[15]'(by wr_omega) = pt.pRectEO ∧
      D[24]'(by wr_omega) = rc2.M_rect.F ∧ D[26]'(by wr_omega) = rc2.rectCells.length := by
  intro rc2
  obtain ⟨hL, h4, h5, h6, h7, h8, h9, h10, h11, h14, h15, h24, h26⟩ :=
    list38_ref_slots pt.pZl pt.pZMask pt.pSelAll pt.pRailsS
      pt.pRectT0 pt.pRectT1 pt.pRectT2 pt.pRectLb
      pt.pRectFace pt.pRectNp pt.pRectPF pt.pRectPO
      pt.pRectVF pt.pRectVO pt.pRectEF pt.pRectEO
      pt.pRectVMask pt.pRectEMask pt.pInX pt.pInR pt.pInY pt.pInL
      rc2.Zl.length (Transaction.mk rc2.rails_S).encode.length
      rc2.M_rect.F rc2.f_rect rc2.rectCells.length
      (rc2.rectCells.map Cell.ports).flatten.length
      (rc2.rectCells.map Cell.verts).flatten.length
      (rc2.rectCells.map Cell.edges).flatten.length
      rc2.x1 rc2.xR rc2.yR rc2.y1
      rc2.inX.length rc2.inR.length rc2.inY.length rc2.inL.length
  exact ⟨lcRunRectDesc idx st pt, hL, rfl, h4, h5, h6, h7, h8, h9, h10, h11, h14, h15, h24, h26⟩

/-- Symbolic execution of `lcRunRefine`'s body with `xA xR : BandRefineMapInput`, `DA DR`, and
the untouched frames `FA FR` kept as opaque free variables so `sep_step` never unfolds
`letterCrossCropDet` or `letterCrossRectDet`. -/
private theorem lcRunRefine_body {w : ℕ} {p : Program} {refineMapP descBuildP : ℕ}
    (hRM : Meets w p refineMapP ((bandRefineMapSpec w).withCost fun x _ => bandRefineMapCost x))
    (hDB : Meets w p descBuildP
      ((lcRunRefineDescBuildSpec w).withCost fun _ _ => lcRunRefineDescBuildCost))
    (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (xA xR : BandRefineMapInput)
    (pCropDesc pRectDesc hp : ℕ)
    (aT0 aT1 aT2 aLb aFa aNp aPF aPO aEF aEO : ℕ)
    (rT0 rT1 rT2 rLb rFa rNp rPF rPO rEF rEO : ℕ)
    (DA DR : List ℕ) (hDAL : DA.length = 46) (hDRL : DR.length = 38)
    (ha3 : DA[3]'(by wr_omega) = aT0) (ha4 : DA[4]'(by wr_omega) = aT1)
    (ha5 : DA[5]'(by wr_omega) = aT2) (ha6 : DA[6]'(by wr_omega) = aLb)
    (ha7 : DA[7]'(by wr_omega) = aFa) (ha8 : DA[8]'(by wr_omega) = aNp)
    (ha9 : DA[9]'(by wr_omega) = aPF) (ha10 : DA[10]'(by wr_omega) = aPO)
    (ha13 : DA[13]'(by wr_omega) = aEF) (ha14 : DA[14]'(by wr_omega) = aEO)
    (ha34 : DA[34]'(by wr_omega) = xA.M.F) (ha35 : DA[35]'(by wr_omega) = xA.cells.length)
    (hr4 : DR[4]'(by wr_omega) = rT0) (hr5 : DR[5]'(by wr_omega) = rT1)
    (hr6 : DR[6]'(by wr_omega) = rT2) (hr7 : DR[7]'(by wr_omega) = rLb)
    (hr8 : DR[8]'(by wr_omega) = rFa) (hr9 : DR[9]'(by wr_omega) = rNp)
    (hr10 : DR[10]'(by wr_omega) = rPF) (hr11 : DR[11]'(by wr_omega) = rPO)
    (hr14 : DR[14]'(by wr_omega) = rEF) (hr15 : DR[15]'(by wr_omega) = rEO)
    (hr24 : DR[24]'(by wr_omega) = xR.M.F) (hr26 : DR[26]'(by wr_omega) = xR.cells.length)
    (hFA : BandRefineMapFacts xA) (hFR : BandRefineMapFacts xR)
    (_hCD : pCropDesc + 46 < 2 ^ w) (_hRD : pRectDesc + 38 < 2 ^ w)
    (_haT0 : aT0 + xA.M.F < 2 ^ w) (_haT1 : aT1 + xA.M.F < 2 ^ w)
    (_haT2 : aT2 + xA.M.F < 2 ^ w) (_haLb : aLb + xA.M.F < 2 ^ w)
    (_haFa : aFa + xA.cells.length < 2 ^ w) (_haNp : aNp + xA.cells.length < 2 ^ w)
    (_haPF : aPF + (xA.cells.map Cell.ports).flatten.length < 2 ^ w)
    (_haPO : aPO + xA.cells.length + 1 < 2 ^ w)
    (_haEF : aEF + (xA.cells.map Cell.edges).flatten.length < 2 ^ w)
    (_haEO : aEO + xA.cells.length + 1 < 2 ^ w)
    (_hrT0 : rT0 + xR.M.F < 2 ^ w) (_hrT1 : rT1 + xR.M.F < 2 ^ w)
    (_hrT2 : rT2 + xR.M.F < 2 ^ w) (_hrLb : rLb + xR.M.F < 2 ^ w)
    (_hrFa : rFa + xR.cells.length < 2 ^ w) (_hrNp : rNp + xR.cells.length < 2 ^ w)
    (_hrPF : rPF + (xR.cells.map Cell.ports).flatten.length < 2 ^ w)
    (_hrPO : rPO + xR.cells.length + 1 < 2 ^ w)
    (_hrEF : rEF + (xR.cells.map Cell.edges).flatten.length < 2 ^ w)
    (_hrEO : rEO + xR.cells.length + 1 < 2 ^ w)
    (hHpFit : hp + (16 + bandRefineMapSpace xA + bandRefineMapSpace xR) < 2 ^ w)
    (hxA_eq : xA = lcRunRefAnnInput idx) (hxR_eq : xR = lcRunRefRectInput idx st)
    (FA FR : Assn) (Q : Outcome → Regs → Assn)
    (hQ : ∀ (poA poR : LhRunRefOnePtrs) (regs : Regs),
      poA.Fits idx.S.graph (letterCrossCropDet idx).M_out (letterCrossCropDet idx).outerCells w →
      poR.Fits idx.S.graph (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect
        (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells w →
      Assn.list pCropDesc DA *
      Assn.list aT0 (mapT0Table xA.M.toMap) * Assn.list aT1 (mapT1Table xA.M.toMap) *
      Assn.list aT2 (mapT2Table xA.M.toMap) * Assn.list aLb (nodeMapLabEnc xA.M) *
      Assn.list aFa (xA.cells.map Cell.face) *
      Assn.list aNp (xA.cells.map fun c => c.ports.length) *
      Assn.list aPF (xA.cells.map Cell.ports).flatten *
      Assn.list aPO (csrListOffs (xA.cells.map Cell.ports)) *
      Assn.list aEF (xA.cells.map Cell.edges).flatten *
      Assn.list aEO (csrListOffs (xA.cells.map Cell.edges)) * FA *
      Assn.list pRectDesc DR *
      Assn.list rT0 (mapT0Table xR.M.toMap) * Assn.list rT1 (mapT1Table xR.M.toMap) *
      Assn.list rT2 (mapT2Table xR.M.toMap) * Assn.list rLb (nodeMapLabEnc xR.M) *
      Assn.list rFa (xR.cells.map Cell.face) *
      Assn.list rNp (xR.cells.map fun c => c.ports.length) *
      Assn.list rPF (xR.cells.map Cell.ports).flatten *
      Assn.list rPO (csrListOffs (xR.cells.map Cell.ports)) *
      Assn.list rEF (xR.cells.map Cell.edges).flatten *
      Assn.list rEO (csrListOffs (xR.cells.map Cell.edges)) * FR *
      lcRunRefineTabs idx st (lcRunRefinePtrsOfLh hp poA poR) * Assn.gc ≤
      Q (Outcome.returned hp) regs * Assn.gc) :
    let names := ["gn", "gm", "pCropDesc", "pRectDesc", "hp",
      "hpA", "F", "nc", "t0", "t1", "t2", "lb", "fc", "np", "pf", "pof", "ef", "eo",
      "r", "hpR", "u"]
    let args := [xA.G.n, xA.G.m, pCropDesc, pRectDesc, hp,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let Hs : List Assn :=
      [Assn.list pCropDesc DA,
       Assn.list aT0 (mapT0Table xA.M.toMap), Assn.list aT1 (mapT1Table xA.M.toMap),
       Assn.list aT2 (mapT2Table xA.M.toMap), Assn.list aLb (nodeMapLabEnc xA.M),
       Assn.list aFa (xA.cells.map Cell.face),
       Assn.list aNp (xA.cells.map fun c => c.ports.length),
       Assn.list aPF (xA.cells.map Cell.ports).flatten,
       Assn.list aPO (csrListOffs (xA.cells.map Cell.ports)),
       Assn.list aEF (xA.cells.map Cell.edges).flatten,
       Assn.list aEO (csrListOffs (xA.cells.map Cell.edges)), FA,
       Assn.list pRectDesc DR,
       Assn.list rT0 (mapT0Table xR.M.toMap), Assn.list rT1 (mapT1Table xR.M.toMap),
       Assn.list rT2 (mapT2Table xR.M.toMap), Assn.list rLb (nodeMapLabEnc xR.M),
       Assn.list rFa (xR.cells.map Cell.face),
       Assn.list rNp (xR.cells.map fun c => c.ports.length),
       Assn.list rPF (xR.cells.map Cell.ports).flatten,
       Assn.list rPO (csrListOffs (xR.cells.map Cell.ports)),
       Assn.list rEF (xR.cells.map Cell.edges).flatten,
       Assn.list rEO (csrListOffs (xR.cells.map Cell.edges)), FR,
       Assn.free (hp + 16) (bandRefineMapSpace xA),
       Assn.free (hp + 16 + bandRefineMapSpace xA) (bandRefineMapSpace xR),
       Assn.free hp 16]
    SE w p names args (↑(bandRefineMapCost xA + bandRefineMapCost xR +
      lcRunRefineDescBuildCost + 400)) Hs (lcRunRefine refineMapP descBuildP) Q := by
  have hxG : xA.G = xR.G := by rw [hxA_eq, hxR_eq]; rfl
  have hspA : bandRefineMapSpace xA = 4 * xA.M.F + 66 * xA.cells.length + xA.G.n + xA.G.m + 11 :=
    rfl
  have hHpA_fit : hp + 16 + bandRefineMapSpace xA < 2 ^ w := by wr_omega
  have hHpR_fit : hp + 16 + bandRefineMapSpace xA + bandRefineMapSpace xR < 2 ^ w := by wr_omega
  have hw16 : 16 < 2 ^ w := by wr_omega
  dsimp only [lcRunRefine]
  -- `hpA := hp + 16`, then read 12 annulus slots from `DA`.
  sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha13, ha14, ha34, ha35]
  -- First call to `bandRefineMap` on `xA`.
  sep_step from xA with hpoADesc hpoAFit
  -- Compute `hpR` and read 12 rectangle slots from `DR`.
  sep_step
  have hhpR_eq : hpR = hp + 16 + bandRefineMapSpace xA := by wr_omega
  rw [hhpR_eq]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr14, hr15, hr24, hr26]
  rw [hxG]
  -- Second call to `bandRefineMap` on `xR`.
  sep_step from xR with hpoRDesc hpoRFit
  -- Rewrite `xA`/`xR` outputs to crosscap annulus/rectangle, split the two 11-word descriptors.
  have hxA_G : xA.G = idx.S.graph := by rw [hxA_eq]; rfl
  have hxA_M : xA.M = (letterCrossCropDet idx).M_out := by rw [hxA_eq]; rfl
  have hxA_C : xA.cells = (letterCrossCropDet idx).outerCells := by rw [hxA_eq]; rfl
  have hxR_G : xR.G = idx.S.graph := by rw [hxR_eq]; rfl
  have hxR_M : xR.M = (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect := by
    rw [hxR_eq]; rfl
  have hxR_C : xR.cells = (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells := by
    rw [hxR_eq]; rfl
  rw [hxA_G, hxA_M, hxA_C] at hpoAFit
  rw [hxR_G, hxR_M, hxR_C] at hpoRFit
  sep_apply (show lhRunRefOneTabs xA.G xA.M xA.cells po =
      lhRunRefOneTabs idx.S.graph (letterCrossCropDet idx).M_out
        (letterCrossCropDet idx).outerCells po by rw [hxA_G, hxA_M, hxA_C])
  sep_apply (show lhRunRefOneTabs xR.G xR.M xR.cells po_1 =
      lhRunRefOneTabs idx.S.graph (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect
        (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells po_1 by
    rw [hxR_G, hxR_M, hxR_C])
  sep_apply (lhRefOneTabs_split_desc idx.S.graph (letterCrossCropDet idx).M_out
    (letterCrossCropDet idx).outerCells po)
  sep_apply (lhRefOneTabs_split_desc idx.S.graph
    (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect
    (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells po_1)
  have hpoADescFit : po.pDesc + 11 < 2 ^ w := hpoAFit.1
  have hpoRDescFit : po_1.pDesc + 11 < 2 ^ w := hpoRFit.1
  have hHp16 : hp + 16 < 2 ^ w := by wr_omega
  -- Call `descBuildP` (`lcRunRefineDescBuild`).
  sep_step from (idx, st, po, po_1)
  -- Recombine the two `lhRunRefOneTabs` and convert to `lcRunRefineTabs` + `Assn.gc`.
  sep_apply (lhRefOneTabs_split_desc idx.S.graph (letterCrossCropDet idx).M_out
    (letterCrossCropDet idx).outerCells po).symm
  sep_apply (lhRefOneTabs_split_desc idx.S.graph
    (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect
    (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells po_1).symm
  sep_apply (lcRunRefineTabs_of_lh idx st po po_1 hp)
  -- Return `hp`.
  sep_step
  refine le_trans ?_ (hQ po po_1 _ hpoAFit hpoRFit)
  sep_entail

public section

/-- Convert `LcRunRefineMapFacts G M cells` to `BandRefineMapFacts ⟨G, M, cells⟩`. -/
theorem LcRunRefineMapFacts.toBandRefineMapFacts {G : Graph} {M : NodeMap} {cells : List Cell}
    (hF : LcRunRefineMapFacts G M cells) :
    BandRefineMapFacts ⟨G, M, cells⟩ where
  hM := hF.hM
  hcells := hF.hcells
  hdisj := hF.hdisj
  hports := hF.hports

/-- **Verification of `lcRunRefine`:** calls `bandRefineMap` on the outer annulus and rectangle
and assembles the 16-word Stage (c) descriptor via `lcRunRefineDescBuild` in explicit linear time
`lcRunRefineCost idx st`. -/
theorem lcRunRefine_meets {w : ℕ} {p : Program} {fn refineMapP descBuildP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunRefine refineMapP descBuildP))
    (hRM : Meets w p refineMapP ((bandRefineMapSpec w).withCost fun x _ => bandRefineMapCost x))
    (hDB : Meets w p descBuildP
      ((lcRunRefineDescBuildSpec w).withCost fun _ _ => lcRunRefineDescBuildCost)) :
    Meets w p fn ((lcRunRefineSpec w).withCost fun x _ => lcRunRefineCost x.1 x.2) := by
  sep_enter ⟨idx, st⟩ with hFA hFR hCropFit hRectFit hHpFit
  dsimp only [lcRunRefineCost, lcRunRefineSpace] at hHpFit ⊢
  obtain ⟨hCD, _, _, _, haT0, haT1, haT2, haLb, haFa, haNp, haPF, haPO, _, _, haEF, haEO, _⟩ :=
    hCropFit
  obtain ⟨hRD, _, _, _, _, hrT0, hrT1, hrT2, hrLb, hrFa, hrNp, hrPF, hrPO, _, _, hrEF, hrEO, _⟩ :=
    hRectFit
  obtain ⟨DA, hDAL, hDA, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha13, ha14, ha34, ha35⟩ :=
    lcRunCropDesc_ref_slots idx ptCrop
  obtain ⟨DR, hDRL, hDR, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr14, hr15, hr24, hr26⟩ :=
    lcRunRectDesc_ref_slots idx st ptRect
  sep_apply (lcRunCropTabs_split_refine idx ptCrop)
  sep_apply (lcRunRectTabs_split_refine idx st ptRect)
  sep_apply (show Assn.list ptCrop.pDesc (lcRunCropDesc idx ptCrop) = Assn.list ptCrop.pDesc DA by
    rw [← hDA])
  sep_apply (show Assn.list ptRect.pDesc (lcRunRectDesc idx st ptRect) = Assn.list ptRect.pDesc DR by
    rw [← hDR])
  sep_apply (show Assn.free hp
      (16 + bandRefineMapSpace (lcRunRefAnnInput idx) +
        bandRefineMapSpace (lcRunRefRectInput idx st)) =
      Assn.free (hp + 16) (bandRefineMapSpace (lcRunRefAnnInput idx)) *
      Assn.free (hp + 16 + bandRefineMapSpace (lcRunRefAnnInput idx))
        (bandRefineMapSpace (lcRunRefRectInput idx st)) *
      Assn.free hp 16 by
    rw [Assn.free_add', Assn.free_add']; ac_rfl)
  have hHpFit' : hp + (16 + bandRefineMapSpace (lcRunRefAnnInput idx) +
      bandRefineMapSpace (lcRunRefRectInput idx st)) < 2 ^ w := hHpFit
  refine lcRunRefine_body hRM hDB idx st (lcRunRefAnnInput idx) (lcRunRefRectInput idx st)
    ptCrop.pDesc ptRect.pDesc hp
    ptCrop.pOutT0 ptCrop.pOutT1 ptCrop.pOutT2 ptCrop.pOutLb
    ptCrop.pOutFace ptCrop.pOutNp ptCrop.pOutPF ptCrop.pOutPO ptCrop.pOutEF ptCrop.pOutEO
    ptRect.pRectT0 ptRect.pRectT1 ptRect.pRectT2 ptRect.pRectLb
    ptRect.pRectFace ptRect.pRectNp ptRect.pRectPF ptRect.pRectPO ptRect.pRectEF ptRect.pRectEO
    DA DR hDAL hDRL ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10 ha13 ha14 ha34 ha35
    hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr14 hr15 hr24 hr26
    hFA.toBandRefineMapFacts hFR.toBandRefineMapFacts hCD hRD
    haT0 haT1 haT2 haLb haFa haNp haPF haPO haEF haEO
    hrT0 hrT1 hrT2 hrLb hrFa hrNp hrPF hrPO hrEF hrEO
    hHpFit' rfl rfl (lcRunCropTabsRestRefine idx ptCrop) (lcRunRectTabsRestRefine idx st ptRect)
    _ ?_
  intro poA poR regs hpoAFit hpoRFit
  have hRefFit : (lcRunRefinePtrsOfLh hp poA poR).Fits idx st w :=
    lcRunRefinePtrs_fits_of_lh idx st poA poR hp w hpoAFit hpoRFit (by wr_omega)
  dsimp only [Spec.withCost, lcRunRefineSpec]
  sep_exists ptCrop, ptRect, hp, (lcRunRefinePtrsOfLh hp poA poR)
  rw [hDA, hDR, lcRunCropTabs_split_refine idx ptCrop, lcRunRectTabs_split_refine idx st ptRect]
  dsimp only [lcRunRefAnnInput, lcRunRefRectInput]
  sep_entail

end

end MinorDecomp
