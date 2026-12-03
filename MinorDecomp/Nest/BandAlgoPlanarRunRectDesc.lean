/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunTabs
public import MinorDecomp.Nest.BandAlgoPlanarRunStrip
public import MinorDecomp.Nest.BandAlgoPlanarRunRectEq
public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs
public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Bridging `lhRunRectTabs` to `lpRunRectTabs` (`BandAlgoPlanarRunRectDesc`)

Compares the generic rectangle output layout `lhRunRectTabs` (`BandAlgoLetterHandleRunTabs.lean`)
produced by `bandStripRect` with the planar Stage (b) layout `lpRunRectTabs`
(`BandAlgoPlanarRunTabs.lean`):

- All 22 data tables (`pZl`, `pZMask`, `pSelAll`, `pRailsS`, `pRectT0..Lb`, `pRectFace..EO`,
  `pRectVMask`, `pRectEMask`, `pInX..L`) are identical in content and format under `LpRunRectEq`
  (including `pZMask`, which already holds `markListMask I.S.graph.n rc.Zl = rc2.zMask` in
  `lhRunRectTabs`), so they pass through zero-copy (`lpRunRectPtrsOfLh`, `lpRunRectTabs_of_lh`).
- Only the 38-word descriptor permutes its four contiguous blocks (`[0..4]`, `[5..12]`, `[13..15]`,
  `[16..37]`). `lpRunRectDescPerm` performs this 38-word permutation in constant time (`≤ 2000`
  steps) using four calls to `layerCopyOff`.
- `lpRunRectPtrs_fits_of_lh` transfers `LhRunRectPtrs.Fits` to `LpRunRectPtrs.Fits`.
- `lpRunRect_cropTabs_split` and `lpRunRect_hitMem_split` expose the exact tables read by
  `lpRunRect` / `bandStripRect` while framing all untouched tables opaquely.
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

/-- Permute the 38-word `LhRunRectPtrs.desc` at `pLhDesc` into the 38-word `lpRunRectDesc` at
`pLpDesc` in four contiguous `layerCopyOff` calls (`O(1)` time). -/
wram_def lpRunRectDescPerm (copyOff : ℕ) (pLhDesc, pLpDesc) {
  r := copyOff(pLhDesc, 16, pLpDesc, 0, 22)
  r := copyOff(pLhDesc, 0, pLpDesc, 22, 5)
  r := copyOff(pLhDesc, 13, pLpDesc, 27, 3)
  r := copyOff(pLhDesc, 5, pLpDesc, 30, 8)
  return 0
}

/-- Constant time bound of `lpRunRectDescPerm`. -/
def lpRunRectDescPermCost : ℕ := 2000

/-- Specification of `lpRunRectDescPerm`: reads `po.desc S` at `po.pDesc` under
`LpRunRectEq I (planarRectDet I (planarCropDet I) st) S` and writes
`lpRunRectDesc I st (lpRunRectPtrsOfLh pLpDesc po)` into 38 free words at `pLpDesc`. -/
def lpRunRectDescPermSpec (w : ℕ) :
    Spec (Lemma107PlanarInput × PlanarStripOut × LetterCrossRectDet × LhRunRectPtrs) where
  pre := fun (I, st, S, po) args =>
    ⨆ (pLpDesc : ℕ),
      ⌜args = [po.pDesc, pLpDesc] ∧
        LpRunRectEq I (planarRectDet I (planarCropDet I) st) S ∧
        po.pDesc + 38 < 2 ^ w ∧ pLpDesc + 38 < 2 ^ w⌝ *
      Assn.list po.pDesc (po.desc S) * Assn.free pLpDesc 38
  post := fun (I, st, S, po) args ret =>
    ⨆ (pLpDesc : ℕ),
      ⌜args = [po.pDesc, pLpDesc] ∧ ret = 0⌝ *
      Assn.list po.pDesc (po.desc S) *
      Assn.list pLpDesc (lpRunRectDesc I st (lpRunRectPtrsOfLh pLpDesc po))

end

/-! ## Pure Permutation Lemma and Verification -/

private theorem lpRunRectDesc_perm38 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
      a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33,
      a34, a35, a36, a37]
    let d0 := List.replicate 38 0
    let d1 := d0.take 0 ++ (L.drop 16).take 22 ++ d0.drop (0 + 22)
    let d2 := d1.take 22 ++ (L.drop 0).take 5 ++ d1.drop (22 + 5)
    let d3 := d2.take 27 ++ (L.drop 13).take 3 ++ d2.drop (27 + 3)
    let d4 := d3.take 30 ++ (L.drop 5).take 8 ++ d3.drop (30 + 8)
    d4 = [a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32,
      a33, a34, a35, a36, a37, a0, a1, a2, a3, a4, a13, a14, a15, a5, a6, a7, a8, a9, a10,
      a11, a12] := rfl

public section

/-- **Verification of `lpRunRectDescPerm`:** permutes the 38-word rectangle descriptor in constant
time `2000`. -/
theorem lpRunRectDescPerm_meets {w : ℕ} {p : Program} {fn copyOff : ℕ}
    (hp : p.procs[fn]? = some (lpRunRectDescPerm copyOff))
    (hCopy : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lpRunRectDescPermSpec w).withCost fun _ _ => lpRunRectDescPermCost) := by
  sep_enter ⟨I, st, S, po⟩ with hEq hpLh hpLp
  dsimp only [lpRunRectDescPermCost]
  wr_set D := po.desc S with hD
  have hDL : D.length = 38 := rfl
  let d0 : List ℕ := List.replicate 38 0
  let d1 : List ℕ := d0.take 0 ++ (D.drop 16).take 22 ++ d0.drop (0 + 22)
  let d2 : List ℕ := d1.take 22 ++ (D.drop 0).take 5 ++ d1.drop (22 + 5)
  let d3 : List ℕ := d2.take 27 ++ (D.drop 13).take 3 ++ d2.drop (27 + 3)
  let d4 : List ℕ := d3.take 30 ++ (D.drop 5).take 8 ++ d3.drop (30 + 8)
  have hd0L : d0.length = 38 := rfl
  have hd1L : d1.length = 38 := by simp [d1, d0, hDL]
  have hd2L : d2.length = 38 := by simp [d2, hd1L, hDL]
  have hd3L : d3.length = 38 := by simp [d3, hd2L, hDL]
  have hFinal : d4 = lpRunRectDesc I st (lpRunRectPtrsOfLh pLpDesc po) := by
    dsimp only [d4, d3, d2, d1, d0, D, LhRunRectPtrs.desc, lpRunRectDesc, lpRunRectPtrsOfLh]
    rw [hEq.hZl, hEq.hrails_S, hEq.hM_rect, hEq.hf_rect, hEq.hrectCells,
      hEq.hx1, hEq.hxR, hEq.hyR, hEq.hy1, hEq.hinX, hEq.hinR, hEq.hinY, hEq.hinL]
    exact lpRunRectDesc_perm38 ..
  sep_apply (show Assn.free pLpDesc 38 = Assn.list pLpDesc d0 from rfl)
  sep_step from (D, 16, 22, d0, 0)
  sep_step from (D, 0, 5, d1, 22)
  sep_step from (D, 13, 3, d2, 27)
  sep_step from (D, 5, 8, d3, 30)
  rw [show d3.take 30 ++ (D.drop 5).take 8 ++ d3.drop (30 + 8) = d4 from rfl, hFinal]
  sep_run

/-- Zero-copy conversion from `lhRunRectTabs` plus the permuted `lpRunRectDesc` at `pLpDesc` to
`lpRunRectTabs` (discarding the old `LhRunRectPtrs` descriptor into `Assn.gc`). -/
theorem lpRunRectTabs_of_lh (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (S : LetterCrossRectDet) (po : LhRunRectPtrs) (pLpDesc : ℕ)
    (hEq : LpRunRectEq I (planarRectDet I (planarCropDet I) st) S) :
    Assn.list pLpDesc (lpRunRectDesc I st (lpRunRectPtrsOfLh pLpDesc po)) *
      lhRunRectTabs I.S.graph S po ≤
      lpRunRectTabs I st (lpRunRectPtrsOfLh pLpDesc po) * Assn.gc := by
  dsimp only [lhRunRectTabs, lpRunRectTabs, lpRunRectPtrsOfLh]
  rw [hEq.hZl, hEq.hzMask, hEq.hselAll, hEq.hrails_S, hEq.hM_rect, hEq.hrectCells,
    hEq.hrectVMask, hEq.hrectEMask, hEq.hinX, hEq.hinR, hEq.hinY, hEq.hinL]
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

/-- Opaque remainder of `lpRunStripHitMem` untouched by `bandStripRect`. -/
def lpRunRectHitMemRest (outBuf newHp : ℕ) (S : Society) (st : PlanarStripOut) : Assn :=
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let origV := subOrigV n (markPred st.M_V)
  let origE := maskOrigE S.graph st.M_E
  (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
  (outBuf + 6 ↦ st.R_st.encode.length) * (outBuf + 7 ↦ newHp) *
  Assn.block (outBuf + 8 + st.XQ.length) (sLen - st.XQ.length) *
  Assn.block (outBuf + 8 + sLen + st.YQ.length) (sLen - st.YQ.length) *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
  Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
  Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length)

/-- Split `lpRunStripHitMem` into the three header cells and five strip tables read by
`lpRunRect` / `bandStripRect` plus the opaque frame `lpRunRectHitMemRest`. -/
theorem lpRunRect_hitMem_split (outBuf newHp : ℕ) (S : Society) (st : PlanarStripOut)
    (rPtr : ℕ) :
    let n := S.graph.n
    let sLen := S.sites.length
    lpRunStripHitMem outBuf newHp S st rPtr =
      (outBuf ↦ st.XQ.length) * (outBuf + 1 ↦ st.YQ.length) * (outBuf + 5 ↦ rPtr) *
      Assn.list (outBuf + 8) st.XQ *
      Assn.list (outBuf + 8 + sLen) st.YQ *
      Assn.list (outBuf + 8 + 2 * sLen) st.M_V *
      Assn.list (outBuf + 8 + 2 * sLen + n) st.M_E *
      Assn.list rPtr st.R_st.encode *
      lpRunRectHitMemRest outBuf newHp S st := by
  apply le_antisymm <;> (dsimp only [lpRunStripHitMem, lpRunRectHitMemRest]; sep_entail)

end

end MinorDecomp
