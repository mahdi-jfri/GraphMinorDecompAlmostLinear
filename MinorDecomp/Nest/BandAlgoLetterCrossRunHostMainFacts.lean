/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunMainAux
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostSpecs
import MinorDecomp.Nest.BandAlgoLetterCrossRunOutFootprint
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropA
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Pure Facts, Budget Bounds, and Separation-Logic Table Splits (`BandAlgoLetterCrossRunHostMainFacts`)

Provides the pure mathematical facts, linear budget summaries, and separation-logic table-split
lemmas bridging `lcRunMainHostSpec` (`BandAlgoLetterCrossRunMainAux.lean`) to the Stage (e)
sub-procedures (`BandAlgoLetterCrossRunHostSpecs.lean`):

- `lcRunHostMain_gn_lt`: proves `idx.S.graph.n + 1 < 2 ^ w` purely from `ptIn.Fits idx w`.
- `lcRunHostMain_pre_facts`: derives `LcRunHostFacts idx st`, `1 ≤ lcRunHostSize idx st`,
  all word-size bounds (`lcRunHostSize idx st < 2 ^ w`, `idx.S.graph.n + 1 < 2 ^ w`,
  `3 * idx.n + 2 < 2 ^ w`, `24 < 2 ^ w`, `4 < 2 ^ w`), all heap pointer bounds for the
  partition `[hp, hp + 3 + 18380 * S)`, and the total time budget inequality.
- Separation-logic splits for `lcRunHostReadSize`, `lcRunHostCore`, `lcRunHostEmitAll`,
  and the heap/emitter-scratch regions.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Read-Only Input Subset for `lcRunHostEmitAll` -/

@[expose] public section

/-- Read-only Stage (a)–(d) input tables owned by `lcRunHostEmitAll` (the union of the tables
read by `lcRunHostDoEmitNear`, `lcRunHostDoEmitOut`, `lcRunHostDoEmitRec`, and
`lcRunHostDoEmitRend`). -/
noncomputable def lcRunHostEmitInTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs)
    (ptSp : LcRunSpherePtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let resE := rc2.rectCells.map Cell.edges
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
  Assn.list ptCr.pOutPF ops.flatten * Assn.list ptCr.pOutPO (csrListOffs ops) *
  Assn.list ptCr.pOutVF ovs.flatten * Assn.list ptCr.pOutVO (csrListOffs ovs) *
  Assn.list ptCr.pOutEF oes.flatten * Assn.list ptCr.pOutEO (csrListOffs oes) *
  Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
  Assn.list ptRc.pRectPF rps.flatten * Assn.list ptRc.pRectPO (csrListOffs rps) *
  Assn.list ptRc.pRectVF rvs.flatten * Assn.list ptRc.pRectVO (csrListOffs rvs) *
  Assn.list ptRc.pRectEF resE.flatten * Assn.list ptRc.pRectEO (csrListOffs resE) *
  Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
  Assn.list ptRf.pFaceAsA rf.faceAs_A * Assn.list ptRf.pFaceBsA rf.faceBs_A *
  Assn.list ptRf.pFaceAsR rf.faceAs_R * Assn.list ptRf.pFaceBsR rf.faceBs_R *
  Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
  Assn.list ptSp.pSphLb (nodeMapLabEnc sp.A_sph) *
  Assn.list ptSp.pSphPF sps.flatten * Assn.list ptSp.pSphPO (csrListOffs sps) *
  Assn.list ptSp.pSphVF svs.flatten * Assn.list ptSp.pSphVO (csrListOffs svs) *
  Assn.list ptSp.pSphEF ses.flatten * Assn.list ptSp.pSphEO (csrListOffs ses) *
  Assn.list ptSp.pSphFA sp.sphFaceAs

/-- Exact time budget of `lcRunHostEmitAll` (the 4-call sequence `DoEmitNear`, `DoEmitOut`,
`DoEmitRec`, `DoEmitRend`): `290000 * lcRunHostSize idx st`. -/
noncomputable def lcRunHostEmitAllCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  290000 * lcRunHostSize idx st

end

/-! ## 2. Pure Mathematical Facts and Budget Bounds -/

section PureFacts

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet lcRunCropDesc lcRunRectDesc lcRunRefineDesc
  lcRunSphereDesc lcRunHostDesc

public section

/-- Pure bound `idx.S.graph.n + 1 < 2 ^ w` from `ptIn.Fits idx w`: `idx.R.encode` sits at part 3
of `idx.cylEnc = encParts ls` after a header of at least 10 words, and `idx.S.graph.n ≤
idx.R.encode.length`. -/
theorem lcRunHostMain_gn_lt (idx : Lemma107Idx) (ptIn : LcRunInputPtrs) (w : ℕ)
    (hInF : ptIn.Fits idx w) : idx.S.graph.n + 1 < 2 ^ w := by
  let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hlen_ls : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := lcRun_cylParts_len idx
  have h3_lt : 3 < ls.length := by wr_omega
  have hpart3 : partStart ls 3 + (ls.getD 3 []).length ≤ (encParts ls).length :=
    partStart_add_le ls h3_lt
  have hps3 : ls.length + 1 ≤ partStart ls 3 := by
    unfold partStart; wr_omega
  have hget3 : ls.getD 3 [] = idx.R.encode := by
    simp [ls, cylParts]
  have hnR : idx.S.graph.n ≤ idx.R.encode.length := lcRun_n_le_rend idx.hR
  have hcyl : ptIn.cylPtr + (encParts ls).length < 2 ^ w := hInF.1
  rw [hget3] at hpart3
  wr_omega

/-- Bundled pure facts derived from the precondition of `lcRunMainHostSpec`:
`LcRunHostFacts idx st`, positive stride `1 ≤ S`, space/cost equalities against
`BandAlgoLetterCrossRunHostSpecs`, all word-size bounds, pointer fit inequalities for the
partition `(pHostEnc, pEmitScr, pCore, newHp)`, and the top-level time-budget inequalities. -/
theorem lcRunHostMain_pre_facts (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptIn : LcRunInputPtrs) (ptCr : LcRunCropPtrs) (ptSp : LcRunSpherePtrs) (hp rem w : ℕ)
    (hpre : Lemma107Pre wallBandStepD idx) (hℓ : idx.ℓ = .crosscap)
    (hVal : LcRunValidStrip idx st)
    (hInF : ptIn.Fits idx w) (hCrF : ptCr.Fits idx w)
    (hSpF : ptSp.Fits idx st w)
    (hhp : hp + lcRunHostSpace idx st + rem < 2 ^ w) :
    let S := lcRunHostSize idx st
    let pHostEnc := hp + 3
    let pEmitScr := pHostEnc + 2300 * S
    let pCore := pEmitScr + 280 * S
    let newHp := pCore + 15800 * S
    LcRunHostFacts idx st ∧
    1 ≤ S ∧
    lcRunHostSpace idx st = 3 + 18380 * S ∧
    lcRunHostTotalSpace idx st = lcRunHostSpace idx st ∧
    lcRunHostTotalCost idx st = lcRunHostCost idx st ∧
    S < 2 ^ w ∧
    idx.S.graph.n + 1 < 2 ^ w ∧
    3 * idx.n + 2 < 2 ^ w ∧
    24 < 2 ^ w ∧ 4 < 2 ^ w ∧
    hp + 3 < 2 ^ w ∧
    pHostEnc + 2300 * S < 2 ^ w ∧
    pEmitScr + 280 * S < 2 ^ w ∧
    pCore + lcRunHostCoreSpace idx st < 2 ^ w ∧
    pCore + 38 + 15694 * S < 2 ^ w ∧
    newHp = hp + lcRunHostSpace idx st ∧
    lcRunHostDoEmitNearCost idx st + lcRunHostDoEmitOutCost idx st +
      lcRunHostDoEmitRecCost idx st + lcRunHostDoEmitRendCost idx st + 400 ≤
      lcRunHostEmitAllCost idx st ∧
    lcRunHostReadSizeCost + lcRunHostCoreCost idx st +
      lcRunHostEmitAllCost idx st + 400 ≤ lcRunHostCost idx st := by
  have hFacts : LcRunHostFacts idx st := lcRunHostFacts_of_pre idx st hpre hℓ hVal
  have hSpos : 1 ≤ lcRunHostSize idx st := by unfold lcRunHostSize; dsimp only; wr_omega
  have hgn : idx.S.graph.n + 1 < 2 ^ w := lcRunHostMain_gn_lt idx ptIn w hInF
  have hCr46 : ptCr.pDesc + 46 < 2 ^ w := hCrF.1
  have h3n2 : 3 * idx.n + 2 < 2 ^ w := by
    have hDVO : ptSp.pDVOffs + (3 * idx.n + 2) + 1 < 2 ^ w :=
      hSpF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    wr_omega
  have hSpEq : lcRunHostSpace idx st = 3 + 18380 * lcRunHostSize idx st := rfl
  have hTotSp : lcRunHostTotalSpace idx st = lcRunHostSpace idx st := by
    unfold lcRunHostTotalSpace lcRunHostEncCap lcRunHostEmitScrSpace lcRunHostCoreSpace
      lcRunHostSpace
    wr_omega
  have hTotCo : lcRunHostTotalCost idx st = lcRunHostCost idx st := rfl
  have hCoreSp : lcRunHostCoreSpace idx st = 15800 * lcRunHostSize idx st := rfl
  have hEmitCost :
      lcRunHostDoEmitNearCost idx st + lcRunHostDoEmitOutCost idx st +
      lcRunHostDoEmitRecCost idx st + lcRunHostDoEmitRendCost idx st + 400 ≤
      lcRunHostEmitAllCost idx st := by
    unfold lcRunHostDoEmitNearCost lcRunHostDoEmitOutCost lcRunHostDoEmitRecCost
      lcRunHostDoEmitRendCost lcRunHostEmitAllCost
    wr_omega
  have hTopCost :
      lcRunHostReadSizeCost + lcRunHostCoreCost idx st +
      lcRunHostEmitAllCost idx st + 400 ≤ lcRunHostCost idx st := by
    unfold lcRunHostReadSizeCost lcRunHostCoreCost lcRunHostEmitAllCost lcRunHostCost
    wr_omega
  refine ⟨hFacts, hSpos, hSpEq, hTotSp, hTotCo, ?_, hgn, h3n2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hEmitCost, hTopCost⟩ <;> wr_omega

end

end PureFacts

/-! ## 3. Heap Partitions and Separation-Logic Table Splits -/

section HeapSplits

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet lcRunCropDesc lcRunRectDesc lcRunRefineDesc
  lcRunSphereDesc lcRunHostDesc lcRunHostB lcRunHostFarA lcRunHostFarR lcRunHostNear
  lcRunHostPcs lcRunHostTopNodes lcRunHostRestCells lcRunHostSize
  lcNodeMaskDet lcEdgeCellTabDet lcRunSphChordTab csrListOffs mapT0Table mapT1Table
  mapT2Table nodeMapLabEnc markListMask lcRefineChordTabDet

public section

/-- Split `Assn.free pEmitScr (280 * S)` into the 4 emitter slices used by `lcRunHostDoEmitNear`
plus the two untouched padding slices. -/
theorem lcRunHostMain_emitScr_split (pEmitScr S : ℕ) (hS : 1 ≤ S) :
    Assn.free pEmitScr (280 * S) =
      Assn.free pEmitScr (250 * S) *
      Assn.free (pEmitScr + 250 * S) (2 * S) *
      Assn.free (pEmitScr + 252 * S) 2 *
      Assn.free (pEmitScr + 252 * S + 2) (2 * S - 2) *
      Assn.free (pEmitScr + 254 * S) (20 * S) *
      Assn.free (pEmitScr + 274 * S) (6 * S) := by
  have hsum : 280 * S = 250 * S + (2 * S + (2 + ((2 * S - 2) + (20 * S + 6 * S)))) := by wr_omega
  have ha1 : pEmitScr + 250 * S + 2 * S = pEmitScr + 252 * S := by wr_omega
  have ha2 : pEmitScr + 252 * S + 2 + (2 * S - 2) = pEmitScr + 254 * S := by wr_omega
  have ha3 : pEmitScr + 254 * S + 20 * S = pEmitScr + 274 * S := by wr_omega
  rw [hsum, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
    ha1, ha2, ha3]
  ac_rfl

/-- Merge the 6 post-`DoEmitRend` slices of `[pEmitScr, pEmitScr + 280 * S)` back into a single
`Assn.block pEmitScr (280 * S)`. -/
theorem lcRunHostMain_emitScr_join (pEmitScr S gtLen : ℕ) (hS : 1 ≤ S) (hgt : gtLen ≤ 250 * S) :
    Assn.block pEmitScr gtLen *
    Assn.free (pEmitScr + gtLen) (250 * S - gtLen) *
    Assn.block (pEmitScr + 250 * S) (2 * S) *
    Assn.block (pEmitScr + 252 * S) 2 *
    Assn.free (pEmitScr + 252 * S + 2) (2 * S - 2) *
    Assn.block (pEmitScr + 254 * S) (20 * S) *
    Assn.free (pEmitScr + 274 * S) (6 * S) ≤
    Assn.block pEmitScr (280 * S) := by
  have hfb : ∀ a n, Assn.free a n ≤ Assn.block a n := fun a n =>
    Assn.list_le_block (a := a) (l := List.replicate n 0) List.length_replicate
  have h1 : Assn.block pEmitScr gtLen * Assn.free (pEmitScr + gtLen) (250 * S - gtLen) ≤
      Assn.block pEmitScr (250 * S) := by
    calc Assn.block pEmitScr gtLen * Assn.free (pEmitScr + gtLen) (250 * S - gtLen)
        ≤ Assn.block pEmitScr gtLen * Assn.block (pEmitScr + gtLen) (250 * S - gtLen) :=
          Assn.mul_le_mul_of_le le_rfl (hfb _ _)
      _ = Assn.block pEmitScr (gtLen + (250 * S - gtLen)) := (Assn.block_add _ _ _).symm
      _ = Assn.block pEmitScr (250 * S) := by rw [Nat.add_sub_of_le hgt]
  have h2 : Assn.block (pEmitScr + 252 * S) 2 * Assn.free (pEmitScr + 252 * S + 2) (2 * S - 2) ≤
      Assn.block (pEmitScr + 252 * S) (2 * S) := by
    calc Assn.block (pEmitScr + 252 * S) 2 * Assn.free (pEmitScr + 252 * S + 2) (2 * S - 2)
        ≤ Assn.block (pEmitScr + 252 * S) 2 * Assn.block (pEmitScr + 252 * S + 2) (2 * S - 2) :=
          Assn.mul_le_mul_of_le le_rfl (hfb _ _)
      _ = Assn.block (pEmitScr + 252 * S) (2 + (2 * S - 2)) := (Assn.block_add _ _ _).symm
      _ = Assn.block (pEmitScr + 252 * S) (2 * S) := by rw [Nat.add_sub_of_le (by wr_omega)]
  have h3 : Assn.block pEmitScr (250 * S) * Assn.block (pEmitScr + 250 * S) (2 * S) =
      Assn.block pEmitScr (252 * S) := by
    rw [← Assn.block_add, show 250 * S + 2 * S = 252 * S by wr_omega]
  have h4 : Assn.block pEmitScr (252 * S) * Assn.block (pEmitScr + 252 * S) (2 * S) =
      Assn.block pEmitScr (254 * S) := by
    rw [← Assn.block_add, show 252 * S + 2 * S = 254 * S by wr_omega]
  have h5 : Assn.block pEmitScr (254 * S) * Assn.block (pEmitScr + 254 * S) (20 * S) =
      Assn.block pEmitScr (274 * S) := by
    rw [← Assn.block_add, show 254 * S + 20 * S = 274 * S by wr_omega]
  have h6 : Assn.block pEmitScr (274 * S) * Assn.block (pEmitScr + 274 * S) (6 * S) =
      Assn.block pEmitScr (280 * S) := by
    rw [← Assn.block_add, show 274 * S + 6 * S = 280 * S by wr_omega]
  have hre :
      Assn.block pEmitScr gtLen * Assn.free (pEmitScr + gtLen) (250 * S - gtLen) *
      Assn.block (pEmitScr + 250 * S) (2 * S) * Assn.block (pEmitScr + 252 * S) 2 *
      Assn.free (pEmitScr + 252 * S + 2) (2 * S - 2) *
      Assn.block (pEmitScr + 254 * S) (20 * S) * Assn.free (pEmitScr + 274 * S) (6 * S) =
      (((Assn.block pEmitScr gtLen * Assn.free (pEmitScr + gtLen) (250 * S - gtLen)) *
        Assn.block (pEmitScr + 250 * S) (2 * S)) *
       (Assn.block (pEmitScr + 252 * S) 2 * Assn.free (pEmitScr + 252 * S + 2) (2 * S - 2))) *
      Assn.block (pEmitScr + 254 * S) (20 * S) * Assn.free (pEmitScr + 274 * S) (6 * S) := by
    ac_rfl
  rw [hre]
  calc _ ≤ ((Assn.block pEmitScr (250 * S) * Assn.block (pEmitScr + 250 * S) (2 * S)) *
            Assn.block (pEmitScr + 252 * S) (2 * S)) *
           Assn.block (pEmitScr + 254 * S) (20 * S) * Assn.block (pEmitScr + 274 * S) (6 * S) :=
          Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 le_rfl) h2) le_rfl)
            (hfb _ _)
    _ = Assn.block pEmitScr (280 * S) := by rw [h3, h4, h5, h6]

/-- Split the 3 descriptors required by `lcRunHostReadSize` out of
`lcRunCropTabs * lcRunRectTabs * lcRunRefineTabs`. -/
theorem lcRunHostMain_tabs_split_readSize (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs) :
    ∃ R : Assn,
      lcRunCropTabs idx ptCr * lcRunRectTabs idx st ptRc * lcRunRefineTabs idx st ptRf =
        Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
        Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
        Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) * R := by
  have hCr : ∃ r1, lcRunCropTabs idx ptCr = Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) * r1 :=
    ⟨lcRunCropTabsTail idx ptCr, lcRunMain_cropTabs_split_desc idx ptCr⟩
  have hRc : ∃ r2, lcRunRectTabs idx st ptRc = Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) * r2 :=
    ⟨lcRunRectTabsTail idx st ptRc, lcRunMain_rectTabs_split_desc idx st ptRc⟩
  have hRf : ∃ r3, lcRunRefineTabs idx st ptRf = Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) * r3 := by
    unfold lcRunRefineTabs; dsimp only; simp only [mul_assoc]; exact ⟨_, rfl⟩
  obtain ⟨r1, h1⟩ := hCr; obtain ⟨r2, h2⟩ := hRc; obtain ⟨r3, h3⟩ := hRf
  refine ⟨r1 * r2 * r3, ?_⟩
  rw [h1, h2, h3]; ac_rfl

private theorem lcRunHostMain_rect_split_core (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) :
    let rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st
    ∃ R : Assn,
      lcRunRectTabs idx st pt =
        Assn.list pt.pDesc (lcRunRectDesc idx st pt) *
        Assn.list pt.pInX rc2.inX * Assn.list pt.pInY rc2.inY * R := by
  unfold lcRunRectTabs; dsimp only
  wr_set rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st
  wr_set rps := rc2.rectCells.map Cell.ports
  wr_set rvs := rc2.rectCells.map Cell.verts
  wr_set res := rc2.rectCells.map Cell.edges
  refine ⟨Assn.list pt.pZl rc2.Zl * Assn.list pt.pZMask (markListMask idx.S.graph.n rc2.Zl) *
    Assn.list pt.pSelAll rc2.selAll * Assn.list pt.pRailsS (Transaction.mk rc2.rails_S).encode *
    Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap) *
    Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap) *
    Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap) *
    Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect) *
    Assn.list pt.pRectFace (rc2.rectCells.map Cell.face) *
    Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length) *
    Assn.list pt.pRectPF rps.flatten * Assn.list pt.pRectPO (csrListOffs rps) *
    Assn.list pt.pRectVF rvs.flatten * Assn.list pt.pRectVO (csrListOffs rvs) *
    Assn.list pt.pRectEF res.flatten * Assn.list pt.pRectEO (csrListOffs res) *
    Assn.list pt.pRectVMask rc2.rectVMask * Assn.list pt.pRectEMask rc2.rectEMask *
    Assn.list pt.pInR rc2.inR * Assn.list pt.pInL rc2.inL, by ac_rfl⟩

private theorem lcRunHostMain_ref_split_core (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRefinePtrs) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    ∃ R : Assn,
      lcRunRefineTabs idx st pt =
        Assn.list pt.pDesc (lcRunRefineDesc idx st pt) *
        Assn.list pt.pAT0 (mapT0Table rf.M_A.toMap) *
        Assn.list pt.pAT1 (mapT1Table rf.M_A.toMap) *
        Assn.list pt.pAT2 (mapT2Table rf.M_A.toMap) *
        Assn.list pt.pALb (nodeMapLabEnc rf.M_A) *
        Assn.list pt.pRT0 (mapT0Table rf.M_R.toMap) *
        Assn.list pt.pRT1 (mapT1Table rf.M_R.toMap) *
        Assn.list pt.pRT2 (mapT2Table rf.M_R.toMap) *
        Assn.list pt.pRLb (nodeMapLabEnc rf.M_R) * R := by
  unfold lcRunRefineTabs; dsimp only
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  refine ⟨Assn.list pt.pFaceAsA rf.faceAs_A * Assn.list pt.pFaceBsA rf.faceBs_A *
    Assn.list pt.pChordA (lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length) *
    Assn.list pt.pFaceAsR rf.faceAs_R * Assn.list pt.pFaceBsR rf.faceBs_R *
    Assn.list pt.pChordR (lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length),
    by ac_rfl⟩

private theorem lcRunHostMain_sph_split_core (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    ∃ R : Assn,
      lcRunSphereTabs idx st pt =
        Assn.list pt.pDesc (lcRunSphereDesc idx st pt) *
        Assn.list pt.pXb sp.Xb *
        Assn.list pt.pW1Phi sp.W1.Φ * Assn.list pt.pW1Nds sp.W1.nds *
        Assn.list pt.pS1Phi sp.S1.Φ * Assn.list pt.pS1Nds sp.S1.nds *
        Assn.list pt.pW2Phi sp.W2.Φ * Assn.list pt.pW2Nds sp.W2.nds *
        Assn.list pt.pS2Phi sp.S2.Φ * Assn.list pt.pS2Nds sp.S2.nds *
        Assn.list pt.pSphT0 (mapT0Table sp.A_sph.toMap) *
        Assn.list pt.pSphT1 (mapT1Table sp.A_sph.toMap) *
        Assn.list pt.pSphT2 (mapT2Table sp.A_sph.toMap) *
        Assn.list pt.pSphLb (nodeMapLabEnc sp.A_sph) *
        Assn.list pt.pGamFlat sp.Γ.flatten *
        Assn.list pt.pGamOffs (csrListOffs sp.Γ) * R := by
  unfold lcRunSphereTabs; dsimp only
  wr_set G := idx.S.graph
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set sps := sp.sphCells.map Cell.ports
  wr_set svs := sp.sphCells.map Cell.verts
  wr_set ses := sp.sphCells.map Cell.edges
  wr_set dvs := sp.D.map Cycle.verts
  wr_set des := sp.D.map Cycle.edges
  refine ⟨Assn.list pt.pYb sp.Yb * Assn.list pt.pInG1 sp.inG1 * Assn.list pt.pInG2 sp.inG2 *
    Assn.list pt.pOmC sp.Ωc * Assn.list pt.pLam sp.Λ *
    Assn.list pt.pSphNodeMask (lcNodeMaskDet sp.A_sph G.n) *
    Assn.list pt.pSphEdgeCell (lcEdgeCellTabDet sp.sphCells G.m) *
    Assn.list pt.pSphFace (sp.sphCells.map Cell.face) *
    Assn.list pt.pSphNp (sp.sphCells.map fun c => c.ports.length) *
    Assn.list pt.pSphPF sps.flatten * Assn.list pt.pSphPO (csrListOffs sps) *
    Assn.list pt.pSphVF svs.flatten * Assn.list pt.pSphVO (csrListOffs svs) *
    Assn.list pt.pSphEF ses.flatten * Assn.list pt.pSphEO (csrListOffs ses) *
    Assn.list pt.pSphFA sp.sphFaceAs * Assn.list pt.pSphFB sp.sphFaceBs *
    Assn.list pt.pSphChord (lcRunSphChordTab idx st) *
    Assn.list pt.pDVFlat dvs.flatten * Assn.list pt.pDVOffs (csrListOffs dvs) *
    Assn.list pt.pDEFlat des.flatten * Assn.list pt.pDEOffs (csrListOffs des) *
    Assn.list pt.pInVAll sp.insideV.flatten * Assn.list pt.pInEAll sp.insideE.flatten *
    Assn.list pt.pCoreEAll sp.coreE.flatten *
    Assn.list pt.pCoreVTop sp.coreVTop * Assn.list pt.pCoreETop sp.coreETop, by ac_rfl⟩

/-- Split `lcRunHostCoreInTabs` out of `lcRunCropTabs * lcRunRectTabs * lcRunRefineTabs *
lcRunSphereTabs`. -/
theorem lcRunHostMain_tabs_split_core (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs)
    (ptSp : LcRunSpherePtrs) :
    ∃ R : Assn,
      lcRunCropTabs idx ptCr * lcRunRectTabs idx st ptRc *
        lcRunRefineTabs idx st ptRf * lcRunSphereTabs idx st ptSp =
        lcRunHostCoreInTabs idx st ptCr ptRc ptRf ptSp * R := by
  have h1 := lcRunMain_cropTabs_split_desc idx ptCr
  obtain ⟨r2, h2⟩ := lcRunHostMain_rect_split_core idx st ptRc
  obtain ⟨r3, h3⟩ := lcRunHostMain_ref_split_core idx st ptRf
  obtain ⟨r4, h4⟩ := lcRunHostMain_sph_split_core idx st ptSp
  refine ⟨lcRunCropTabsTail idx ptCr * r2 * r3 * r4, ?_⟩
  rw [h1, h2, h3, h4]
  unfold lcRunHostCoreInTabs; dsimp only; ac_rfl

private theorem lcRunHostMain_crop_split_emit (idx : Lemma107Idx) (pt : LcRunCropPtrs) :
    let cr := letterCrossCropDet idx
    let ops := cr.outerCells.map Cell.ports
    let ovs := cr.outerCells.map Cell.verts
    let oes := cr.outerCells.map Cell.edges
    ∃ R : Assn,
      lcRunCropTabs idx pt =
        Assn.list pt.pDesc (lcRunCropDesc idx pt) *
        Assn.list pt.pOutPF ops.flatten * Assn.list pt.pOutPO (csrListOffs ops) *
        Assn.list pt.pOutVF ovs.flatten * Assn.list pt.pOutVO (csrListOffs ovs) *
        Assn.list pt.pOutEF oes.flatten * Assn.list pt.pOutEO (csrListOffs oes) * R := by
  unfold lcRunCropTabs; dsimp only
  wr_set cr := letterCrossCropDet idx
  wr_set r0 := idx.c + 1
  wr_set r0Verts := (if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
  refine ⟨Assn.list pt.pOmG cr.Ω_g * Assn.list pt.pVMask cr.vMask_g * Assn.list pt.pEMask cr.eMask_g *
    Assn.list pt.pOutT0 (mapT0Table cr.M_out.toMap) *
    Assn.list pt.pOutT1 (mapT1Table cr.M_out.toMap) *
    Assn.list pt.pOutT2 (mapT2Table cr.M_out.toMap) *
    Assn.list pt.pOutLb (nodeMapLabEnc cr.M_out) *
    Assn.list pt.pOutFace (cr.outerCells.map Cell.face) *
    Assn.list pt.pOutNp (cr.outerCells.map fun c => c.ports.length) *
    Assn.list pt.pSgG cr.S_g.graph.encode * Assn.list pt.pSgSites cr.S_g.sites *
    Assn.list pt.pR0Verts r0Verts * Assn.list pt.pKeptV cr.keptV * Assn.list pt.pKeptE cr.keptE *
    Assn.list pt.pBX0 cr.bX0 * Assn.list pt.pBY0 cr.bY0 *
    Assn.list pt.pXsub cr.X_sub * Assn.list pt.pYsub cr.Y_sub *
    Assn.list pt.pPcrop cr.P_crop.encode * Assn.list pt.pMCI0 cr.mCI0, by ac_rfl⟩

private theorem lcRunHostMain_rect_split_emit (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) :
    let rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st
    let rps := rc2.rectCells.map Cell.ports
    let rvs := rc2.rectCells.map Cell.verts
    let res := rc2.rectCells.map Cell.edges
    ∃ R : Assn,
      lcRunRectTabs idx st pt =
        Assn.list pt.pDesc (lcRunRectDesc idx st pt) *
        Assn.list pt.pRectPF rps.flatten * Assn.list pt.pRectPO (csrListOffs rps) *
        Assn.list pt.pRectVF rvs.flatten * Assn.list pt.pRectVO (csrListOffs rvs) *
        Assn.list pt.pRectEF res.flatten * Assn.list pt.pRectEO (csrListOffs res) * R := by
  unfold lcRunRectTabs; dsimp only
  wr_set rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st
  refine ⟨Assn.list pt.pZl rc2.Zl * Assn.list pt.pZMask (markListMask idx.S.graph.n rc2.Zl) *
    Assn.list pt.pSelAll rc2.selAll * Assn.list pt.pRailsS (Transaction.mk rc2.rails_S).encode *
    Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap) *
    Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap) *
    Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap) *
    Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect) *
    Assn.list pt.pRectFace (rc2.rectCells.map Cell.face) *
    Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length) *
    Assn.list pt.pRectVMask rc2.rectVMask * Assn.list pt.pRectEMask rc2.rectEMask *
    Assn.list pt.pInX rc2.inX * Assn.list pt.pInR rc2.inR *
    Assn.list pt.pInY rc2.inY * Assn.list pt.pInL rc2.inL, by ac_rfl⟩

private theorem lcRunHostMain_ref_split_emit (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRefinePtrs) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    ∃ R : Assn,
      lcRunRefineTabs idx st pt =
        Assn.list pt.pDesc (lcRunRefineDesc idx st pt) *
        Assn.list pt.pFaceAsA rf.faceAs_A * Assn.list pt.pFaceBsA rf.faceBs_A *
        Assn.list pt.pFaceAsR rf.faceAs_R * Assn.list pt.pFaceBsR rf.faceBs_R * R := by
  unfold lcRunRefineTabs; dsimp only
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  refine ⟨Assn.list pt.pAT0 (mapT0Table rf.M_A.toMap) *
    Assn.list pt.pAT1 (mapT1Table rf.M_A.toMap) *
    Assn.list pt.pAT2 (mapT2Table rf.M_A.toMap) *
    Assn.list pt.pALb (nodeMapLabEnc rf.M_A) *
    Assn.list pt.pChordA (lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length) *
    Assn.list pt.pRT0 (mapT0Table rf.M_R.toMap) *
    Assn.list pt.pRT1 (mapT1Table rf.M_R.toMap) *
    Assn.list pt.pRT2 (mapT2Table rf.M_R.toMap) *
    Assn.list pt.pRLb (nodeMapLabEnc rf.M_R) *
    Assn.list pt.pChordR (lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length),
    by ac_rfl⟩

private theorem lcRunHostMain_sph_split_emit (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let sps := sp.sphCells.map Cell.ports
    let svs := sp.sphCells.map Cell.verts
    let ses := sp.sphCells.map Cell.edges
    ∃ R : Assn,
      lcRunSphereTabs idx st pt =
        Assn.list pt.pDesc (lcRunSphereDesc idx st pt) *
        Assn.list pt.pSphLb (nodeMapLabEnc sp.A_sph) *
        Assn.list pt.pSphPF sps.flatten * Assn.list pt.pSphPO (csrListOffs sps) *
        Assn.list pt.pSphVF svs.flatten * Assn.list pt.pSphVO (csrListOffs svs) *
        Assn.list pt.pSphEF ses.flatten * Assn.list pt.pSphEO (csrListOffs ses) *
        Assn.list pt.pSphFA sp.sphFaceAs * R := by
  unfold lcRunSphereTabs; dsimp only
  wr_set G := idx.S.graph
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set dvs := sp.D.map Cycle.verts
  wr_set des := sp.D.map Cycle.edges
  refine ⟨Assn.list pt.pXb sp.Xb * Assn.list pt.pYb sp.Yb *
    Assn.list pt.pInG1 sp.inG1 * Assn.list pt.pInG2 sp.inG2 *
    Assn.list pt.pOmC sp.Ωc * Assn.list pt.pLam sp.Λ *
    Assn.list pt.pW1Phi sp.W1.Φ * Assn.list pt.pW1Nds sp.W1.nds *
    Assn.list pt.pS1Phi sp.S1.Φ * Assn.list pt.pS1Nds sp.S1.nds *
    Assn.list pt.pW2Phi sp.W2.Φ * Assn.list pt.pW2Nds sp.W2.nds *
    Assn.list pt.pS2Phi sp.S2.Φ * Assn.list pt.pS2Nds sp.S2.nds *
    Assn.list pt.pSphT0 (mapT0Table sp.A_sph.toMap) *
    Assn.list pt.pSphT1 (mapT1Table sp.A_sph.toMap) *
    Assn.list pt.pSphT2 (mapT2Table sp.A_sph.toMap) *
    Assn.list pt.pSphNodeMask (lcNodeMaskDet sp.A_sph G.n) *
    Assn.list pt.pSphEdgeCell (lcEdgeCellTabDet sp.sphCells G.m) *
    Assn.list pt.pSphFace (sp.sphCells.map Cell.face) *
    Assn.list pt.pSphNp (sp.sphCells.map fun c => c.ports.length) *
    Assn.list pt.pSphFB sp.sphFaceBs *
    Assn.list pt.pSphChord (lcRunSphChordTab idx st) *
    Assn.list pt.pDVFlat dvs.flatten * Assn.list pt.pDVOffs (csrListOffs dvs) *
    Assn.list pt.pDEFlat des.flatten * Assn.list pt.pDEOffs (csrListOffs des) *
    Assn.list pt.pGamFlat sp.Γ.flatten * Assn.list pt.pGamOffs (csrListOffs sp.Γ) *
    Assn.list pt.pInVAll sp.insideV.flatten * Assn.list pt.pInEAll sp.insideE.flatten *
    Assn.list pt.pCoreEAll sp.coreE.flatten *
    Assn.list pt.pCoreVTop sp.coreVTop * Assn.list pt.pCoreETop sp.coreETop, by ac_rfl⟩

/-- Split `lcRunHostEmitInTabs` out of `lcRunCropTabs * lcRunRectTabs * lcRunRefineTabs *
lcRunSphereTabs`. -/
theorem lcRunHostMain_tabs_split_emit (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs)
    (ptSp : LcRunSpherePtrs) :
    ∃ R : Assn,
      lcRunCropTabs idx ptCr * lcRunRectTabs idx st ptRc *
        lcRunRefineTabs idx st ptRf * lcRunSphereTabs idx st ptSp =
        lcRunHostEmitInTabs idx st ptCr ptRc ptRf ptSp * R := by
  obtain ⟨r1, h1⟩ := lcRunHostMain_crop_split_emit idx ptCr
  obtain ⟨r2, h2⟩ := lcRunHostMain_rect_split_emit idx st ptRc
  obtain ⟨r3, h3⟩ := lcRunHostMain_ref_split_emit idx st ptRf
  obtain ⟨r4, h4⟩ := lcRunHostMain_sph_split_emit idx st ptSp
  refine ⟨r1 * r2 * r3 * r4, ?_⟩
  rw [h1, h2, h3, h4]
  unfold lcRunHostEmitInTabs; dsimp only; ac_rfl

end

end HeapSplits

end MinorDecomp
