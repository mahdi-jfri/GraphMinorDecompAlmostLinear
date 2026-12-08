/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunTabs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs
public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Bridging `lhRunRefOneTabs` to `lcRunRefineTabs` (`BandAlgoLetterCrossRunRefineDesc`)

Compares the generic single-map refinement output layout `lhRunRefOneTabs`
(`BandAlgoLetterHandleRunTabs.lean`) produced by `bandRefineMap` on `(M_out, outerCells)` and
`(M_rect, rectCells)` with the crosscap Stage (c) layout `lcRunRefineTabs`
(`BandAlgoLetterCrossRunTabs.lean`):

- All 14 data tables (`pAT0..pChordA` and `pRT0..pChordR`) are definitionally identical in content
  and format, so they pass through zero-copy (`lcRunRefinePtrsOfLh`, `lcRunRefineTabs_of_lh`),
  while the extra `pIsNode` and `pEdgeCell` tables and the two 11-word descriptors drop to
  `Assn.gc`.
- `lcRunRefineDescBuild` assembles the 16-word `lcRunRefineDesc` at `pLcDesc` from the two
  11-word descriptors `poA.desc` and `poR.desc` in constant time (`≤ 900` steps) using two calls
  to `layerCopyOff` and two word copies.
- `lcRunRefinePtrs_fits_of_lh` derives `LcRunRefinePtrs.Fits` directly from `poA.Fits`,
  `poR.Fits`, and `pLcDesc + 16 < 2 ^ w`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Build `LcRunRefinePtrs` from the two generic `LhRunRefOnePtrs` records (annulus and
rectangle) by passing all 14 data-table pointers through unchanged and using `pLcDesc` as the
crosscap Stage (c) descriptor pointer. -/
def lcRunRefinePtrsOfLh (pLcDesc : ℕ) (poA poR : LhRunRefOnePtrs) : LcRunRefinePtrs where
  pDesc := pLcDesc
  pAT0 := poA.pT0
  pAT1 := poA.pT1
  pAT2 := poA.pT2
  pALb := poA.pLb
  pFaceAsA := poA.pFA
  pFaceBsA := poA.pFB
  pChordA := poA.pCh
  pRT0 := poR.pT0
  pRT1 := poR.pT1
  pRT2 := poR.pT2
  pRLb := poR.pLb
  pFaceAsR := poR.pFA
  pFaceBsR := poR.pFB
  pChordR := poR.pCh

/-- Assemble the 16-word `lcRunRefineDesc` at `pLcDesc` from the two 11-word descriptors
`poA.desc` (at `pLhDescA`) and `poR.desc` (at `pLhDescR`) in constant time (`O(1)`). -/
wram_def lcRunRefineDescBuild (copyOff : ℕ) (pLhDescA, pLhDescR, pLcDesc) {
  r := copyOff(pLhDescA, 2, pLcDesc, 0, 7)
  r := copyOff(pLhDescR, 2, pLcDesc, 7, 7)
  fa := mem[pLhDescA + 0]
  mem[pLcDesc + 14] := fa
  fr := mem[pLhDescR + 0]
  mem[pLcDesc + 15] := fr
  return 0
}

/-- Constant time bound of `lcRunRefineDescBuild`. -/
def lcRunRefineDescBuildCost : ℕ := 900

/-- Specification of `lcRunRefineDescBuild`: reads `poA.desc` and `poR.desc` and writes
`lcRunRefineDesc idx st (lcRunRefinePtrsOfLh pLcDesc poA poR)` into 16 free words at `pLcDesc`. -/
def lcRunRefineDescBuildSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LhRunRefOnePtrs × LhRunRefOnePtrs) where
  pre := fun (idx, st, poA, poR) args =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    ⨆ (pLcDesc : ℕ),
      ⌜args = [poA.pDesc, poR.pDesc, pLcDesc] ∧
        poA.pDesc + 11 < 2 ^ w ∧ poR.pDesc + 11 < 2 ^ w ∧ pLcDesc + 16 < 2 ^ w⌝ *
      Assn.list poA.pDesc (poA.desc cr.M_out cr.outerCells) *
      Assn.list poR.pDesc (poR.desc rc2.M_rect rc2.rectCells) *
      Assn.free pLcDesc 16
  post := fun (idx, st, poA, poR) args ret =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    ⨆ (pLcDesc : ℕ),
      ⌜args = [poA.pDesc, poR.pDesc, pLcDesc] ∧ ret = 0⌝ *
      Assn.list poA.pDesc (poA.desc cr.M_out cr.outerCells) *
      Assn.list poR.pDesc (poR.desc rc2.M_rect rc2.rectCells) *
      Assn.list pLcDesc (lcRunRefineDesc idx st (lcRunRefinePtrsOfLh pLcDesc poA poR))

end

/-! ## Pure Descriptor Lemma and Verification -/

private theorem lcRunRefineDesc_build16
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : ℕ) :
    let SA := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
    let SR := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
    let d0 := List.replicate 16 0
    let d1 := d0.take 0 ++ (SA.drop 2).take 7 ++ d0.drop (0 + 7)
    let d2 := d1.take 7 ++ (SR.drop 2).take 7 ++ d1.drop (7 + 7)
    (d2.set 14 a0).set 15 r0 =
      [a2, a3, a4, a5, a6, a7, a8, r2, r3, r4, r5, r6, r7, r8, a0, r0] := rfl

public section

/-- **Verification of `lcRunRefineDescBuild`:** assembles the 16-word Stage (c) descriptor from
the two 11-word `bandRefineMap` descriptors in constant time `900`. -/
theorem lcRunRefineDescBuild_meets {w : ℕ} {p : Program} {fn copyOff : ℕ}
    (hp : p.procs[fn]? = some (lcRunRefineDescBuild copyOff))
    (hCopy : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lcRunRefineDescBuildSpec w).withCost fun _ _ => lcRunRefineDescBuildCost) := by
  sep_enter ⟨idx, st, poA, poR⟩ with hpA hpR hpLc
  dsimp only [lcRunRefineDescBuildCost]
  wr_set cr := letterCrossCropDet idx with hcr
  wr_set rc2 := letterCrossRectDet idx cr st with hrc2
  wr_set SA := poA.desc cr.M_out cr.outerCells with hSA
  wr_set SR := poR.desc rc2.M_rect rc2.rectCells with hSR
  have hSAL : SA.length = 11 := rfl
  have hSRL : SR.length = 11 := rfl
  let d0 : List ℕ := List.replicate 16 0
  let d1 : List ℕ := d0.take 0 ++ (SA.drop 2).take 7 ++ d0.drop (0 + 7)
  let d2 : List ℕ := d1.take 7 ++ (SR.drop 2).take 7 ++ d1.drop (7 + 7)
  have hd0L : d0.length = 16 := rfl
  have hd1L : d1.length = 16 := by simp [d1, d0, hSAL]
  have hd2L : d2.length = 16 := by simp [d2, hd1L, hSRL]
  have hSA0 : SA[0]'(by wr_omega) = (letterRefineDet cr.M_out cr.outerCells).M.F := rfl
  have hSR0 : SR[0]'(by wr_omega) = (letterRefineDet rc2.M_rect rc2.rectCells).M.F := rfl
  have hFinal : (d2.set 14 (letterRefineDet cr.M_out cr.outerCells).M.F).set 15
      (letterRefineDet rc2.M_rect rc2.rectCells).M.F =
      lcRunRefineDesc idx st (lcRunRefinePtrsOfLh pLcDesc poA poR) := by
    dsimp only [d2, d1, d0, SA, SR, LhRunRefOnePtrs.desc, lcRunRefineDesc, lcRunRefinePtrsOfLh,
      letterCrossRefineDet, letterRefineDet, hcr, hrc2]
    exact lcRunRefineDesc_build16 ..
  sep_apply (show Assn.free pLcDesc 16 = Assn.list pLcDesc d0 from rfl)
  sep_step from (SA, 2, 7, d0, 0)
  sep_step from (SR, 2, 7, d1, 7)
  sep_step; sep_step; sep_step; sep_step
  rw [hSA0, hSR0,
    show ((d1.take 7 ++ (SR.drop 2).take 7 ++ d1.drop (7 + 7)).set 14
      (letterRefineDet cr.M_out cr.outerCells).M.F).set 15
      (letterRefineDet rc2.M_rect rc2.rectCells).M.F =
      (d2.set 14 (letterRefineDet cr.M_out cr.outerCells).M.F).set 15
      (letterRefineDet rc2.M_rect rc2.rectCells).M.F from rfl, hFinal]
  sep_run

/-- Zero-copy conversion from the two `lhRunRefOneTabs` outputs plus the assembled 16-word
`lcRunRefineDesc` at `pLcDesc` to `lcRunRefineTabs` (discarding the old 11-word descriptors,
`pIsNode`, and `pEdgeCell` into `Assn.gc`). -/
theorem lcRunRefineTabs_of_lh (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (poA poR : LhRunRefOnePtrs) (pLcDesc : ℕ) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    Assn.list pLcDesc (lcRunRefineDesc idx st (lcRunRefinePtrsOfLh pLcDesc poA poR)) *
      lhRunRefOneTabs idx.S.graph cr.M_out cr.outerCells poA *
      lhRunRefOneTabs idx.S.graph rc2.M_rect rc2.rectCells poR ≤
      lcRunRefineTabs idx st (lcRunRefinePtrsOfLh pLcDesc poA poR) * Assn.gc := by
  intro cr rc2
  dsimp only [lhRunRefOneTabs, lcRunRefineTabs, lcRunRefinePtrsOfLh,
    letterCrossRefineDet, letterRefineDet]
  sep_entail

/-- Word-size fit of `lcRunRefinePtrsOfLh pLcDesc poA poR` from `poA.Fits`, `poR.Fits`, and
`pLcDesc + 16 < 2 ^ w`. -/
theorem lcRunRefinePtrs_fits_of_lh (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (poA poR : LhRunRefOnePtrs) (pLcDesc w : ℕ)
    (hFitA : poA.Fits idx.S.graph (letterCrossCropDet idx).M_out (letterCrossCropDet idx).outerCells w)
    (hFitR : poR.Fits idx.S.graph
      (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect
      (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells w)
    (hpLc : pLcDesc + 16 < 2 ^ w) :
    (lcRunRefinePtrsOfLh pLcDesc poA poR).Fits idx st w := by
  rcases hFitA with ⟨_, hA1, hA2, hA3, hA4, hA5, hA6, hA7, _, _⟩
  rcases hFitR with ⟨_, hR1, hR2, hR3, hR4, hR5, hR6, hR7, _, _⟩
  exact ⟨hpLc, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hR1, hR2, hR3, hR4, hR5, hR6, hR7⟩

/-- Opaque remainder of `lcRunCropTabs` untouched by Stage (c) (`lcRunRefine`). -/
noncomputable def lcRunCropTabsRestRefine (idx : Lemma107Idx) (pt : LcRunCropPtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let r0 := idx.c + 1
  let r0Verts := (if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
  let ovs := cr.outerCells.map Cell.verts
  Assn.list pt.pOmG cr.Ω_g *
  Assn.list pt.pVMask cr.vMask_g *
  Assn.list pt.pEMask cr.eMask_g *
  Assn.list pt.pOutVF ovs.flatten *
  Assn.list pt.pOutVO (csrListOffs ovs) *
  Assn.list pt.pSgG cr.S_g.graph.encode *
  Assn.list pt.pSgSites cr.S_g.sites *
  Assn.list pt.pR0Verts r0Verts *
  Assn.list pt.pKeptV cr.keptV *
  Assn.list pt.pKeptE cr.keptE *
  Assn.list pt.pBX0 cr.bX0 *
  Assn.list pt.pBY0 cr.bY0 *
  Assn.list pt.pXsub cr.X_sub *
  Assn.list pt.pYsub cr.Y_sub *
  Assn.list pt.pPcrop cr.P_crop.encode *
  Assn.list pt.pMCI0 cr.mCI0

/-- Split `lcRunCropTabs` into the descriptor plus the 10 annulus map/cell tables read by
`bandRefineMap` and the opaque frame `lcRunCropTabsRestRefine`. -/
theorem lcRunCropTabs_split_refine (idx : Lemma107Idx) (pt : LcRunCropPtrs) :
    let cr := letterCrossCropDet idx
    let ops := cr.outerCells.map Cell.ports
    let oes := cr.outerCells.map Cell.edges
    lcRunCropTabs idx pt =
      Assn.list pt.pDesc (lcRunCropDesc idx pt) *
      Assn.list pt.pOutT0 (mapT0Table cr.M_out.toMap) *
      Assn.list pt.pOutT1 (mapT1Table cr.M_out.toMap) *
      Assn.list pt.pOutT2 (mapT2Table cr.M_out.toMap) *
      Assn.list pt.pOutLb (nodeMapLabEnc cr.M_out) *
      Assn.list pt.pOutFace (cr.outerCells.map Cell.face) *
      Assn.list pt.pOutNp (cr.outerCells.map fun c => c.ports.length) *
      Assn.list pt.pOutPF ops.flatten *
      Assn.list pt.pOutPO (csrListOffs ops) *
      Assn.list pt.pOutEF oes.flatten *
      Assn.list pt.pOutEO (csrListOffs oes) *
      lcRunCropTabsRestRefine idx pt := by
  apply le_antisymm <;> (dsimp only [lcRunCropTabs, lcRunCropTabsRestRefine]; sep_entail)

/-- Opaque remainder of `lcRunRectTabs` untouched by Stage (c) (`lcRunRefine`). -/
noncomputable def lcRunRectTabsRestRefine (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rvs := rc2.rectCells.map Cell.verts
  Assn.list pt.pZl rc2.Zl *
  Assn.list pt.pZMask (markListMask idx.S.graph.n rc2.Zl) *
  Assn.list pt.pSelAll rc2.selAll *
  Assn.list pt.pRailsS (Transaction.mk rc2.rails_S).encode *
  Assn.list pt.pRectVF rvs.flatten *
  Assn.list pt.pRectVO (csrListOffs rvs) *
  Assn.list pt.pRectVMask rc2.rectVMask *
  Assn.list pt.pRectEMask rc2.rectEMask *
  Assn.list pt.pInX rc2.inX *
  Assn.list pt.pInR rc2.inR *
  Assn.list pt.pInY rc2.inY *
  Assn.list pt.pInL rc2.inL

/-- Split `lcRunRectTabs` into the descriptor plus the 10 rectangle map/cell tables read by
`bandRefineMap` and the opaque frame `lcRunRectTabsRestRefine`. -/
theorem lcRunRectTabs_split_refine (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rps := rc2.rectCells.map Cell.ports
    let res := rc2.rectCells.map Cell.edges
    lcRunRectTabs idx st pt =
      Assn.list pt.pDesc (lcRunRectDesc idx st pt) *
      Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap) *
      Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap) *
      Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap) *
      Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect) *
      Assn.list pt.pRectFace (rc2.rectCells.map Cell.face) *
      Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length) *
      Assn.list pt.pRectPF rps.flatten *
      Assn.list pt.pRectPO (csrListOffs rps) *
      Assn.list pt.pRectEF res.flatten *
      Assn.list pt.pRectEO (csrListOffs res) *
      lcRunRectTabsRestRefine idx st pt := by
  apply le_antisymm <;> (dsimp only [lcRunRectTabs, lcRunRectTabsRestRefine]; sep_entail)

end

end MinorDecomp
