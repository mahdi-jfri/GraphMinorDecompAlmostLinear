/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunTabs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs
public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
public import MinorDecomp.Wall.FlatTransAlgoStripTestProg
import MinorDecomp.Nest.BandAlgoLetterCrossRunRectEq
import MinorDecomp.Nest.BandAlgoStripRectRim
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Bridging `lhRunRectTabs` to `lcRunRectTabs` (`BandAlgoLetterCrossRunRectDesc`)

Compares the generic rectangle output layout `lhRunRectTabs` (`BandAlgoLetterHandleRunTabs.lean`)
produced by `bandStripRect` with the crosscap Stage (b) layout `lcRunRectTabs`
(`BandAlgoLetterCrossRunTabs.lean`):

- All 22 data tables (`pZl`, `pZMask`, `pSelAll`, `pRailsS`, `pRectT0..Lb`, `pRectFace..EO`,
  `pRectVMask`, `pRectEMask`, `pInX..L`) are identical in content and format, so they pass through
  zero-copy (`lcRunRectPtrsOfLh`, `lcRunRectTabs_of_lh`).
- Only the 38-word descriptor permutes its four contiguous blocks (`[0..4]`, `[5..12]`, `[13..15]`,
  `[16..37]`). `lcRunRectDescPerm` performs this 38-word permutation in constant time (`≤ 2000`
  steps) using four calls to `layerCopyOff`.
- `lcRunRect_masks_len` proves `rc2.rectVMask.length = idx.S.graph.n` and
  `rc2.rectEMask.length = idx.S.graph.m` under the rendition hypotheses, yielding
  `LcRunRectPtrs.Fits` directly from `LhRunRectPtrs.Fits` (`lcRunRectPtrs_fits_of_lh`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Build `LcRunRectPtrs` from `LhRunRectPtrs` by passing all 22 data-table pointers through
unchanged and using `pLcDesc` as the crosscap descriptor pointer. -/
def lcRunRectPtrsOfLh (pLcDesc : ℕ) (po : LhRunRectPtrs) : LcRunRectPtrs where
  pDesc := pLcDesc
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

/-- Permute the 38-word `LhRunRectPtrs.desc` at `pLhDesc` into the 38-word `lcRunRectDesc` at
`pLcDesc` in four contiguous `layerCopyOff` calls (`O(1)` time). -/
wram_def lcRunRectDescPerm (copyOff : ℕ) (pLhDesc, pLcDesc) {
  r := copyOff(pLhDesc, 16, pLcDesc, 0, 22)
  r := copyOff(pLhDesc, 0, pLcDesc, 22, 5)
  r := copyOff(pLhDesc, 13, pLcDesc, 27, 3)
  r := copyOff(pLhDesc, 5, pLcDesc, 30, 8)
  return 0
}

/-- Constant time bound of `lcRunRectDescPerm`. -/
def lcRunRectDescPermCost : ℕ := 2000

/-- Specification of `lcRunRectDescPerm`: reads `po.desc rc2` at `pLhDesc` and writes
`lcRunRectDesc idx st (lcRunRectPtrsOfLh pLcDesc po)` into 38 free words at `pLcDesc`. -/
def lcRunRectDescPermSpec (w : ℕ) : Spec (Lemma107Idx × LetterCrossStripOut × LhRunRectPtrs) where
  pre := fun (idx, st, po) args =>
    let rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st
    ⨆ (pLcDesc : ℕ),
      ⌜args = [po.pDesc, pLcDesc] ∧
        po.pDesc + 38 < 2 ^ w ∧ pLcDesc + 38 < 2 ^ w⌝ *
      Assn.list po.pDesc (po.desc rc2) * Assn.free pLcDesc 38
  post := fun (idx, st, po) args ret =>
    let rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st
    ⨆ (pLcDesc : ℕ),
      ⌜args = [po.pDesc, pLcDesc] ∧ ret = 0⌝ *
      Assn.list po.pDesc (po.desc rc2) *
      Assn.list pLcDesc (lcRunRectDesc idx st (lcRunRectPtrsOfLh pLcDesc po))

end

/-! ## Pure Permutation Lemma and Verification -/

private theorem lcRunRectDesc_perm38 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 : ℕ) :
    let S := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
      a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33,
      a34, a35, a36, a37]
    let d0 := List.replicate 38 0
    let d1 := d0.take 0 ++ (S.drop 16).take 22 ++ d0.drop (0 + 22)
    let d2 := d1.take 22 ++ (S.drop 0).take 5 ++ d1.drop (22 + 5)
    let d3 := d2.take 27 ++ (S.drop 13).take 3 ++ d2.drop (27 + 3)
    let d4 := d3.take 30 ++ (S.drop 5).take 8 ++ d3.drop (30 + 8)
    d4 = [a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32,
      a33, a34, a35, a36, a37, a0, a1, a2, a3, a4, a13, a14, a15, a5, a6, a7, a8, a9, a10,
      a11, a12] := rfl

public section

/-- **Verification of `lcRunRectDescPerm`:** permutes the 38-word rectangle descriptor in constant
time `2000`. -/
theorem lcRunRectDescPerm_meets {w : ℕ} {p : Program} {fn copyOff : ℕ}
    (hp : p.procs[fn]? = some (lcRunRectDescPerm copyOff))
    (hCopy : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lcRunRectDescPermSpec w).withCost fun _ _ => lcRunRectDescPermCost) := by
  sep_enter ⟨idx, st, po⟩ with hpLh hpLc
  dsimp only [lcRunRectDescPermCost]
  wr_set rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st with hrc2
  wr_set S := po.desc rc2 with hS
  have hSL : S.length = 38 := rfl
  let d0 : List ℕ := List.replicate 38 0
  let d1 : List ℕ := d0.take 0 ++ (S.drop 16).take 22 ++ d0.drop (0 + 22)
  let d2 : List ℕ := d1.take 22 ++ (S.drop 0).take 5 ++ d1.drop (22 + 5)
  let d3 : List ℕ := d2.take 27 ++ (S.drop 13).take 3 ++ d2.drop (27 + 3)
  let d4 : List ℕ := d3.take 30 ++ (S.drop 5).take 8 ++ d3.drop (30 + 8)
  have hd0L : d0.length = 38 := rfl
  have hd1L : d1.length = 38 := by simp [d1, d0, hSL]
  have hd2L : d2.length = 38 := by simp [d2, hd1L, hSL]
  have hd3L : d3.length = 38 := by simp [d3, hd2L, hSL]
  have hFinal : d4 = lcRunRectDesc idx st (lcRunRectPtrsOfLh pLcDesc po) := by
    dsimp only [d4, d3, d2, d1, d0, S, LhRunRectPtrs.desc, lcRunRectDesc, lcRunRectPtrsOfLh, hrc2]
    exact lcRunRectDesc_perm38 ..
  sep_apply (show Assn.free pLcDesc 38 = Assn.list pLcDesc d0 from rfl)
  sep_step from (S, 16, 22, d0, 0)
  sep_step from (S, 0, 5, d1, 22)
  sep_step from (S, 13, 3, d2, 27)
  sep_step from (S, 5, 8, d3, 30)
  rw [show d3.take 30 ++ (S.drop 5).take 8 ++ d3.drop (30 + 8) = d4 from rfl, hFinal]
  sep_run

/-- Zero-copy conversion from `lhRunRectTabs` plus the permuted `lcRunRectDesc` at `pLcDesc` to
`lcRunRectTabs` (discarding the old `LhRunRectPtrs` descriptor into `Assn.gc`). -/
theorem lcRunRectTabs_of_lh (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (po : LhRunRectPtrs) (pLcDesc : ℕ) :
    let rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st
    Assn.list pLcDesc (lcRunRectDesc idx st (lcRunRectPtrsOfLh pLcDesc po)) *
      lhRunRectTabs idx.S.graph rc2 po ≤
      lcRunRectTabs idx st (lcRunRectPtrsOfLh pLcDesc po) * Assn.gc := by
  intro rc2
  dsimp only [lhRunRectTabs, lcRunRectTabs, lcRunRectPtrsOfLh]
  sep_entail

/-- Under the strip rendition hypotheses, the Stage (b) vertex and edge masks have exact lengths
`idx.S.graph.n` and `idx.S.graph.m`. -/
theorem lcRunRect_masks_len (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (st : LetterCrossStripOut)
    (hS_st : (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).IsValid)
    (hR_st : st.R_st.IsRendition
      (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse))
    (hR_ord : ∀ c ∈ st.R_st.cells, c.ports.length ≤ 3)
    (hΩ_len4 : 4 ≤
      (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites.length) :
    (letterCrossRectDet idx cr st).rectVMask.length = idx.S.graph.n ∧
    (letterCrossRectDet idx cr st).rectEMask.length = idx.S.graph.m := by
  obtain ⟨_, hftr, rim, _, _, _, hMrim_eq, hr_rim_val, _, _⟩ :=
    stripTracedRimDet_closed hS_st hR_st hR_ord hΩ_len4
  have hOut : st.R_st.outer < st.R_st.map.F := hR_st.outer_appears.1
  have hrim :
      (stripTracedMapDet st.R_st
        (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩
          (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites)).F + 2 <
      ((stripTracedMapDet st.R_st
        (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩
          (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites)).rimFold
        (findRimCornersDet
          (stripTracedMapDet st.R_st
            (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩
              (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites))
          ⟨st.R_st.map.F + 2, hftr⟩
          (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites)).F := by
    rw [← hMrim_eq, ← hr_rim_val]; exact rim.r_rim.2
  dsimp only [letterCrossRectDet]
  rw [dite_eq_left hOut, dite_eq_left hftr, dite_eq_left hrim]
  dsimp only [lcRectPeelStage]
  exact ⟨markListMask_length idx.S.graph.n _, markListMask_length idx.S.graph.m _⟩

/-- Word-size fit of `lcRunRectPtrsOfLh pLcDesc po` from `po.Fits`, `pLcDesc + 38 < 2 ^ w`, and
the exact mask lengths. -/
theorem lcRunRectPtrs_fits_of_lh (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (po : LhRunRectPtrs) (pLcDesc w : ℕ)
    (hFit : po.Fits idx.S.graph (letterCrossRectDet idx (letterCrossCropDet idx) st) w)
    (hpLc : pLcDesc + 38 < 2 ^ w)
    (hVlen : (letterCrossRectDet idx (letterCrossCropDet idx) st).rectVMask.length = idx.S.graph.n)
    (hElen : (letterCrossRectDet idx (letterCrossCropDet idx) st).rectEMask.length = idx.S.graph.m) :
    (lcRunRectPtrsOfLh pLcDesc po).Fits idx st w := by
  rcases hFit with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22⟩
  dsimp only [LcRunRectPtrs.Fits, lcRunRectPtrsOfLh]
  rw [hVlen] at h17
  rw [hElen] at h18
  exact ⟨hpLc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22⟩

/-- Opaque remainder of `lcRunCropTabs` untouched by Stage (b) (`lcRunRect`). -/
noncomputable def lcRunCropTabsRestRect (idx : Lemma107Idx) (pt : LcRunCropPtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let r0 := idx.c + 1
  let r0Verts := (if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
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
  Assn.list pt.pBX0 cr.bX0 *
  Assn.list pt.pBY0 cr.bY0 *
  Assn.list pt.pXsub cr.X_sub *
  Assn.list pt.pYsub cr.Y_sub *
  Assn.list pt.pMCI0 cr.mCI0

/-- The compacted restricted society `S_g` has the same number of society vertices as `Ω_g` (stored
at slot 33 of `lcRunCropDesc`). -/
theorem lcRunCrop_sites_len (idx : Lemma107Idx) :
    (letterCrossCropDet idx).S_g.sites.length = (letterCrossCropDet idx).Ω_g.length := by
  dsimp only [letterCrossCropDet, compactSocietyDet]
  exact List.length_map _

/-- Split `lcRunCropTabs` into the 5 tables read by Stage (b) (`pDesc`, `pSgG`, `pKeptV`,
`pKeptE`, `pPcrop`) and the opaque frame `lcRunCropTabsRestRect`. -/
theorem lcRunCropTabs_split_rect (idx : Lemma107Idx) (pt : LcRunCropPtrs) :
    let cr := letterCrossCropDet idx
    lcRunCropTabs idx pt =
      Assn.list pt.pDesc (lcRunCropDesc idx pt) *
      Assn.list pt.pSgG cr.S_g.graph.encode *
      Assn.list pt.pKeptV cr.keptV *
      Assn.list pt.pKeptE cr.keptE *
      Assn.list pt.pPcrop cr.P_crop.encode *
      lcRunCropTabsRestRect idx pt := by
  apply le_antisymm <;> (dsimp only [lcRunCropTabs, lcRunCropTabsRestRect]; sep_entail)

/-- Memory footprint of `flatBlockHitOut` after unpacking `(M_V, M_E, R_st, rPtr)` for the
crosscap strip output `st : LetterCrossStripOut` (with `st.YQ.reverse` stored at `outBuf + 8 + sLen`). -/
@[expose] def lcRunStripHitMem (outBuf newHp : ℕ) (S : Society) (st : LetterCrossStripOut)
    (rPtr : ℕ) : Assn :=
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let origV := subOrigV n (markPred st.M_V)
  let origE := maskOrigE S.graph st.M_E
  (outBuf ↦ st.XQ.length) * (outBuf + 1 ↦ st.YQ.reverse.length) *
  (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
  (outBuf + 5 ↦ rPtr) * (outBuf + 6 ↦ st.R_st.encode.length) * (outBuf + 7 ↦ newHp) *
  Assn.list (outBuf + 8) st.XQ * Assn.block (outBuf + 8 + st.XQ.length) (sLen - st.XQ.length) *
  Assn.list (outBuf + 8 + sLen) st.YQ.reverse *
  Assn.block (outBuf + 8 + sLen + st.YQ.reverse.length) (sLen - st.YQ.reverse.length) *
  Assn.list (outBuf + 8 + 2 * sLen) st.M_V *
  Assn.list (outBuf + 8 + 2 * sLen + n) st.M_E *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
  Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
  Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length) *
  Assn.list rPtr st.R_st.encode

/-- Unpack `flatBlockHitOut` from `stripCutsCrosscapSpec.post` into its eight pure facts
(matching `LetterCrossStripValid`) and `lcRunStripHitMem`. -/
theorem lcRunHitOut_unpack (outBuf newHp : ℕ) (S : Society) (Z : Finset ℕ) (Q : Transaction)
    (M_Z : List ℕ) (Q_orig : Transaction) (XQ YQ : List ℕ) :
    flatBlockHitOut outBuf newHp S Z Q XQ YQ.reverse =
      ⨆ (M_V : List ℕ) (M_E : List ℕ) (R_st : Rendition) (rPtr : ℕ),
        let n := S.graph.n
        let m := S.graph.m
        let SZ := deleteVertsSociety S Z
        let S_st := stripRenumberedSociety S.graph M_V M_E XQ YQ.reverse
        let origV := subOrigV n (markPred M_V)
        let origE := maskOrigE S.graph M_E
        ⌜M_V.length = n ∧ M_E.length = m ∧
          (∀ v < n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q XQ YQ.reverse).verts) ∧
          (∀ e < m, M_E.getD e 0 ≠ 0 ↔
            ∃ (_ : edgeMissesZ S.graph Z e = true),
              delEdgeNewId S.graph Z e ∈ (stripSubgraph SZ Q XQ YQ.reverse).edges) ∧
          R_st.IsRendition S_st ∧ R_st.IsOrdinary ∧
          (liftRendition origV origE R_st).IsRenditionOn S.graph
            (stripSubgraph SZ Q XQ YQ.reverse).verts
            {e | e < m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ.reverse) ∧
          (liftRendition origV origE R_st).IsOrdinary⌝ *
        lcRunStripHitMem outBuf newHp S ⟨M_Z, Q_orig, XQ, YQ, M_V, M_E, R_st⟩ rPtr := by
  unfold flatBlockHitOut lcRunStripHitMem
  simp only [mul_assoc]

/-- Opaque remainder of `lcRunStripHitMem` untouched by `bandStripRect`. -/
def lcRunStripHitMemRest (outBuf newHp : ℕ) (S : Society) (st : LetterCrossStripOut) : Assn :=
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let origV := subOrigV n (markPred st.M_V)
  let origE := maskOrigE S.graph st.M_E
  (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
  (outBuf + 6 ↦ st.R_st.encode.length) * (outBuf + 7 ↦ newHp) *
  Assn.block (outBuf + 8 + st.XQ.length) (sLen - st.XQ.length) *
  Assn.block (outBuf + 8 + sLen + st.YQ.reverse.length) (sLen - st.YQ.reverse.length) *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV *
  Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE *
  Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length)

/-- Split `lcRunStripHitMem` into the three header cells and five strip tables read by
`lcRunRect` / `bandStripRect` plus the opaque frame `lcRunStripHitMemRest`. -/
theorem lcRunStripHitMem_split (outBuf newHp : ℕ) (S : Society) (st : LetterCrossStripOut)
    (rPtr : ℕ) :
    let n := S.graph.n
    let sLen := S.sites.length
    lcRunStripHitMem outBuf newHp S st rPtr =
      (outBuf ↦ st.XQ.length) * (outBuf + 1 ↦ st.YQ.reverse.length) * (outBuf + 5 ↦ rPtr) *
      Assn.list (outBuf + 8) st.XQ *
      Assn.list (outBuf + 8 + sLen) st.YQ.reverse *
      Assn.list (outBuf + 8 + 2 * sLen) st.M_V *
      Assn.list (outBuf + 8 + 2 * sLen + n) st.M_E *
      Assn.list rPtr st.R_st.encode *
      lcRunStripHitMemRest outBuf newHp S st := by
  apply le_antisymm <;> (dsimp only [lcRunStripHitMem, lcRunStripHitMemRest]; sep_entail)

end

end MinorDecomp
