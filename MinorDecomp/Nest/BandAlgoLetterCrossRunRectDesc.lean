/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunTabs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs
public import MinorDecomp.Nest.BandAlgoRunRect
public import MinorDecomp.Wall.FlatTransAlgoStripTestProg
import MinorDecomp.Nest.BandAlgoLetterCrossRunRectEq
import MinorDecomp.Nest.BandAlgoStripRectRim
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Bridging `lhRunRectTabs` to `lcRunRectTabs` (`BandAlgoLetterCrossRunRectDesc`)

Connects the shared Stage (b) rectangle runner (`BandAlgoRunRect.lean`) to the crosscap Stage (b)
layout `lcRunRectTabs` (`BandAlgoLetterCrossRunTabs.lean`):

- All 22 data tables pass through zero-copy (`lcRunRectPtrsOfLh`, `lcRunRectTabs_of_lh`,
  `lcRunRectPtrs_fits_of_lh`).
- The 38-word descriptor permutation reuses `bandRectDescPerm` directly (`lcRunRectDescPerm`,
  `lcRunRectDescPerm_meets`).
- `lcRunRect_masks_len` proves exact mask lengths under the strip rendition hypotheses.
- `lcRunCropTabs_split_rect`, `lcRunStripHitMem`, and `lcRunHitOut_unpack` interface with Stage (a)
  and Stage 2a.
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

/-- Permute the 38-word `LhRunRectPtrs.desc` into `lcRunRectDesc` via the shared
`bandRectDescPerm`. -/
abbrev lcRunRectDescPerm (copyOff : ℕ) : Stmt := bandRectDescPerm copyOff

/-- Constant time bound of `lcRunRectDescPerm`. -/
def lcRunRectDescPermCost : ℕ := 2000

/-- Specification of `lcRunRectDescPerm` (the shared `bandRectDescPermSpec`). -/
abbrev lcRunRectDescPermSpec (w : ℕ) : Spec (List ℕ) := bandRectDescPermSpec w

/-- **Verification of `lcRunRectDescPerm`:** directly from `bandRectDescPerm_meets`. -/
theorem lcRunRectDescPerm_meets {w : ℕ} {p : Program} {fn copyOff : ℕ}
    (hp : p.procs[fn]? = some (lcRunRectDescPerm copyOff))
    (hCopy : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lcRunRectDescPermSpec w).withCost fun _ _ => lcRunRectDescPermCost) :=
  bandRectDescPerm_meets hp hCopy

/-- Zero-copy conversion from `lhRunRectTabs` plus the permuted descriptor at `pLcDesc` to
`lcRunRectTabs` (discarding the old `LhRunRectPtrs` descriptor into `Assn.gc`). -/
theorem lcRunRectTabs_of_lh (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (po : LhRunRectPtrs) (pLcDesc : ℕ) :
    let rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st
    Assn.list pLcDesc (bandRectDescPermList (po.desc rc2)) *
      lhRunRectTabs idx.S.graph rc2 po ≤
      lcRunRectTabs idx st (lcRunRectPtrsOfLh pLcDesc po) * Assn.gc := by
  intro rc2
  dsimp only [lhRunRectTabs, lcRunRectTabs, lcRunRectPtrsOfLh, bandRectDescPermList,
    LhRunRectPtrs.desc, lcRunRectDesc]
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
def lcRunStripHitMem (outBuf newHp : ℕ) (S : Society) (st : LetterCrossStripOut)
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

end

end MinorDecomp
