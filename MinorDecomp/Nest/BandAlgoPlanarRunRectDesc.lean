/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunTabs
public import MinorDecomp.Nest.BandAlgoPlanarRunStrip
public import MinorDecomp.Nest.BandAlgoPlanarRunRectEq
public import MinorDecomp.Nest.BandAlgoRunRect
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Bridging `lhRunRectTabs` to `lpRunRectTabs` (`BandAlgoPlanarRunRectDesc`)

Connects the shared Stage (b) rectangle runner (`BandAlgoRunRect.lean`) to the planar Stage (b)
layout `lpRunRectTabs` (`BandAlgoPlanarRunTabs.lean`):

- All 22 data tables pass through zero-copy under `LpRunRectEq` (`lpRunRectPtrsOfLh`,
  `lpRunRectTabs_of_lh`, `lpRunRectPtrs_fits_of_lh`).
- The 38-word descriptor permutation reuses `bandRectDescPerm` directly (`lpRunRectDescPerm`,
  `lpRunRectDescPerm_meets`).
- `lpRunRect_cropTabs_split` and `lpRunRect_sites_len` interface with Stage (a).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Build `LpRunRectPtrs` from `LhRunRectPtrs` by passing all 22 data-table pointers (including
`pZMask`) through unchanged and using `pLpDesc` as the planar descriptor pointer. -/
def lpRunRectPtrsOfLh (pLpDesc : ℕ) (po : LhRunRectPtrs) : LpRunRectPtrs where
  pDesc := pLpDesc
  pZl := po.pZl
  pZMask := po.pZMask
  pSelAll := po.pSelAll
  pRailsS := po.pRailsS
  pRectT0 := po.pRectT0
  pRectT1 := po.pRectT1
  pRectT2 := po.pRectT2
  pRectLb := po.pRectLb
  pRectFace := po.pRCFace
  pRectNp := po.pRCNp
  pRectPF := po.pRCPF
  pRectPO := po.pRCPO
  pRectVF := po.pRCVF
  pRectVO := po.pRCVO
  pRectEF := po.pRCEF
  pRectEO := po.pRCEO
  pRectVMask := po.pRVMask
  pRectEMask := po.pREMask
  pInX := po.pInX
  pInR := po.pInR
  pInY := po.pInY
  pInL := po.pInL

/-- Permute the 38-word `LhRunRectPtrs.desc` into `lpRunRectDesc` via the shared
`bandRectDescPerm`. -/
abbrev lpRunRectDescPerm (copyOff : ℕ) : Stmt := bandRectDescPerm copyOff

/-- Constant time bound of `lpRunRectDescPerm`. -/
def lpRunRectDescPermCost : ℕ := 2000

/-- Specification of `lpRunRectDescPerm` (the shared `bandRectDescPermSpec`). -/
abbrev lpRunRectDescPermSpec (w : ℕ) : Spec (List ℕ) := bandRectDescPermSpec w

/-- **Verification of `lpRunRectDescPerm`:** directly from `bandRectDescPerm_meets`. -/
theorem lpRunRectDescPerm_meets {w : ℕ} {p : Program} {fn copyOff : ℕ}
    (hp : p.procs[fn]? = some (lpRunRectDescPerm copyOff))
    (hCopy : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lpRunRectDescPermSpec w).withCost fun _ _ => lpRunRectDescPermCost) :=
  bandRectDescPerm_meets hp hCopy

/-- Zero-copy conversion from `lhRunRectTabs` plus the permuted descriptor at `pLpDesc` to
`lpRunRectTabs` (discarding the old `LhRunRectPtrs` descriptor into `Assn.gc`). -/
theorem lpRunRectTabs_of_lh (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (S : LetterCrossRectDet) (po : LhRunRectPtrs) (pLpDesc : ℕ)
    (hEq : LpRunRectEq I (planarRectDet I (planarCropDet I) st) S) :
    Assn.list pLpDesc (bandRectDescPermList (po.desc S)) *
      lhRunRectTabs I.S.graph S po ≤
      lpRunRectTabs I st (lpRunRectPtrsOfLh pLpDesc po) * Assn.gc := by
  dsimp only [lhRunRectTabs, lpRunRectTabs, lpRunRectPtrsOfLh, bandRectDescPermList,
    LhRunRectPtrs.desc, lpRunRectDesc]
  rw [hEq.hZl, hEq.hzMask, hEq.hselAll, hEq.hrails_S, hEq.hM_rect, hEq.hf_rect, hEq.hrectCells,
    hEq.hrectVMask, hEq.hrectEMask, hEq.hx1, hEq.hxR, hEq.hyR, hEq.hy1,
    hEq.hinX, hEq.hinR, hEq.hinY, hEq.hinL]
  sep_entail

/-- Word-size fit of `lpRunRectPtrsOfLh pLpDesc po` from `po.Fits I.S.graph S w`, `LpRunRectEq`,
`pLpDesc + 38 < 2 ^ w`, and the exact mask lengths. -/
theorem lpRunRectPtrs_fits_of_lh (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (S : LetterCrossRectDet) (po : LhRunRectPtrs) (pLpDesc w : ℕ)
    (hEq : LpRunRectEq I (planarRectDet I (planarCropDet I) st) S)
    (hFit : po.Fits I.S.graph S w)
    (hpLp : pLpDesc + 38 < 2 ^ w)
    (hVlen : (planarRectDet I (planarCropDet I) st).rectVMask.length = I.S.graph.n)
    (hElen : (planarRectDet I (planarCropDet I) st).rectEMask.length = I.S.graph.m) :
    (lpRunRectPtrsOfLh pLpDesc po).Fits I st w := by
  rcases hFit with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22⟩
  dsimp only [LpRunRectPtrs.Fits, lpRunRectPtrsOfLh]
  rw [hEq.hZl, hEq.hselAll, hEq.hrails_S, hEq.hM_rect, hEq.hrectCells,
    hEq.hinX, hEq.hinR, hEq.hinY, hEq.hinL]
  rw [← hEq.hrectVMask, hVlen] at h17
  rw [← hEq.hrectEMask, hElen] at h18
  exact ⟨hpLp, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22⟩

/-- The compacted restricted society `S_g` has the same number of society vertices as `Ω_g` (stored
at slot 35 of `lpRunCropDesc`). -/
theorem lpRunRect_sites_len (I : Lemma107PlanarInput) :
    (planarCropDet I).S_g.sites.length = (planarCropDet I).Ω_g.length := by
  dsimp only [planarCropDet, compactSocietyDet]
  exact List.length_map _

/-- Opaque remainder of `lpRunCropTabs` untouched by Stage (b) (`lpRunRect`). -/
noncomputable def lpRunRectCropTabsRest (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) : Assn :=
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
  Assn.list pt.pSgSites cr.S_g.sites *
  Assn.list pt.pR0Verts r0Verts *
  Assn.list pt.pBRay cr.bRay *
  Assn.list pt.pBX0 cr.bX0 *
  Assn.list pt.pBY0 cr.bY0 *
  Assn.list pt.pXsub cr.X_sub *
  Assn.list pt.pYsub cr.Y_sub *
  Assn.list pt.pGdcrop cr.Gd_crop.encode *
  Assn.list pt.pMCI0 cr.mCI0

/-- Split `lpRunCropTabs` into the 5 tables read by Stage (b) (`pDesc`, `pSgG`, `pKeptV`,
`pKeptE`, `pPcrop`) and the opaque frame `lpRunRectCropTabsRest`. -/
theorem lpRunRect_cropTabs_split (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    let cr := planarCropDet I
    lpRunCropTabs I pt =
      Assn.list pt.pDesc (lpRunCropDesc I pt) *
      Assn.list pt.pSgG cr.S_g.graph.encode *
      Assn.list pt.pKeptV cr.keptV *
      Assn.list pt.pKeptE cr.keptE *
      Assn.list pt.pPcrop cr.P_crop.encode *
      lpRunRectCropTabsRest I pt := by
  apply le_antisymm <;> (dsimp only [lpRunCropTabs, lpRunRectCropTabsRest]; sep_entail)

end

end MinorDecomp
