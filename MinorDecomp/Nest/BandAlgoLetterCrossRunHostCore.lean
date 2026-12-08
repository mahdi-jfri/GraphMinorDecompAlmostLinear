/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDefs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostSize
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoSkel
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoPeelA
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoPeelR
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoPeelN
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoPaste
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Core Pipeline (`lcRunHostCore`)

Six-call composition of the Stage (e) host map builder:
1. `lcRunHostReadSize`: compute `S = lcRunHostSize idx st`.
2. `lcRunHostDoSkel`: build the crosscap base skeleton `B_host` and corner/edge lists.
3. `lcRunHostDoPeelA`: peel the annulus far side `rf.M_A`.
4. `lcRunHostDoPeelR`: peel the rectangle far side `rf.M_R`.
5. `lcRunHostDoPeelN`: peel the near sphere map `sp.A_sph` along `Γ_top`.
6. `lcRunHostDoPaste`: compute alignment flags, paste the three pieces onto `B_host`, and write
   the 13-word summary header at `hp`.

Returns `S` and leaves `lcRunHostCoreLive * junkCore ≤ Assn.block hp (15800 * S)` so the outer
Stage (e) emitter can fold the entire core workspace into a contiguous `Assn.block`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Workspace size of `lcRunHostCore`: `15800 * lcRunHostSize idx st`. -/
noncomputable def lcRunHostCoreSpace (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  15800 * lcRunHostSize idx st

/-- Linear cost of `lcRunHostCore`: `1550000 * lcRunHostSize idx st`. -/
noncomputable def lcRunHostCoreCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  1550000 * lcRunHostSize idx st

/-- Six-call Stage (e) core pipeline: reads `S`, builds `B_host`, peels `farA`, `farR`, `nearM`,
and pastes the three pieces onto `B_host`, returning `S`. -/
wram_def lcRunHostCore (readHostSizeP doSkelP doPeelAP doPeelRP doPeelNP doPasteP : ℕ)
    (n, pCrDesc, pRcDesc, pRfDesc, pSpDesc, hp) {
  S := readHostSizeP(n, pCrDesc, pRcDesc, pRfDesc)
  d0 := doSkelP(pRcDesc, pSpDesc, S, hp)
  fAF := doPeelAP(pRfDesc, pSpDesc, S, hp)
  fRF := doPeelRP(pRcDesc, pRfDesc, pSpDesc, S, hp)
  fNF := doPeelNP(n, pSpDesc, S, hp)
  hpOut := doPasteP(pSpDesc, S, hp, fAF, fRF, fNF)
  return S
}

/-- The 12 live arrays produced by `lcRunHostCore` inside `[hp, hp + 15800 * S)` and read by
Stage (e)'s host-rendition emitters. -/
noncomputable def lcRunHostCoreLive (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hp pHMap : ℕ) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let S := lcRunHostSize idx st
  let B := lcRunHostB idx st
  let farA := lcRunHostFarA idx st
  let farR := lcRunHostFarR idx st
  let near := lcRunHostNear idx st
  let gt := sp.Γ.getD (3 * idx.n + 1) []
  let res := letterPasteRingDet B (lcRunHostPcs idx st)
  Assn.list hp [pHMap,
    hp + 38 + 6268 * S + 3,
    hp + 38 + 6268 * S + 3 + farA.1.F,
    hp + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
    near.2.2.2, hp + 38 + 1757 * S, gt.length,
    hp + 38 + 2007 * S, hp + 38 + 2507 * S,
    hp + 38 + 1577 * S, hp + 38 + 1579 * S,
    hp + 38 + 1627 * S, hp + 38 + 1629 * S] *
  Assn.list pHMap res.1.encode *
  Assn.list (hp + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
  Assn.list (hp + 38 + 6268 * S + 3 + farA.1.F)
    ((List.range farR.1.F).map (res.2.2.getD 1 id)) *
  Assn.list (hp + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
    ((List.range near.1.F).map (res.2.2.getD 2 id)) *
  Assn.list (hp + 38 + 1757 * S) gt *
  Assn.list (hp + 38 + 2007 * S) near.2.1 *
  Assn.list (hp + 38 + 2507 * S) near.2.2.1 *
  Assn.list (hp + 38 + 1577 * S) farA.2.1 *
  Assn.list (hp + 38 + 1579 * S) farA.2.2.1 *
  Assn.list (hp + 38 + 1627 * S) farR.2.1 *
  Assn.list (hp + 38 + 1629 * S) farR.2.2.1

/-- Read-only Stage (a)–(d) input tables owned by `lcRunHostCore`. -/
noncomputable def lcRunHostCoreInTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs)
    (ptSp : LcRunSpherePtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
  Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
  Assn.list ptRc.pInX rc2.inX * Assn.list ptRc.pInY rc2.inY *
  Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
  Assn.list ptRf.pAT0 (mapT0Table rf.M_A.toMap) *
  Assn.list ptRf.pAT1 (mapT1Table rf.M_A.toMap) *
  Assn.list ptRf.pAT2 (mapT2Table rf.M_A.toMap) *
  Assn.list ptRf.pALb (nodeMapLabEnc rf.M_A) *
  Assn.list ptRf.pRT0 (mapT0Table rf.M_R.toMap) *
  Assn.list ptRf.pRT1 (mapT1Table rf.M_R.toMap) *
  Assn.list ptRf.pRT2 (mapT2Table rf.M_R.toMap) *
  Assn.list ptRf.pRLb (nodeMapLabEnc rf.M_R) *
  Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
  Assn.list ptSp.pXb sp.Xb *
  Assn.list ptSp.pW1Phi sp.W1.Φ * Assn.list ptSp.pW1Nds sp.W1.nds *
  Assn.list ptSp.pS1Phi sp.S1.Φ * Assn.list ptSp.pS1Nds sp.S1.nds *
  Assn.list ptSp.pW2Phi sp.W2.Φ * Assn.list ptSp.pW2Nds sp.W2.nds *
  Assn.list ptSp.pS2Phi sp.S2.Φ * Assn.list ptSp.pS2Nds sp.S2.nds *
  Assn.list ptSp.pSphT0 (mapT0Table sp.A_sph.toMap) *
  Assn.list ptSp.pSphT1 (mapT1Table sp.A_sph.toMap) *
  Assn.list ptSp.pSphT2 (mapT2Table sp.A_sph.toMap) *
  Assn.list ptSp.pSphLb (nodeMapLabEnc sp.A_sph) *
  Assn.list ptSp.pGamFlat sp.Γ.flatten *
  Assn.list ptSp.pGamOffs (csrListOffs sp.Γ)

/-- Specification of `lcRunHostCore`. -/
noncomputable def lcRunHostCoreSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunCropPtrs × LcRunRectPtrs ×
      LcRunRefinePtrs × LcRunSpherePtrs) where
  pre := fun (idx, st, ptCr, ptRc, ptRf, ptSp) args =>
    ⨆ (hp : ℕ),
      ⌜args = [idx.n, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc, ptSp.pDesc, hp] ∧
        LcRunHostFacts idx st ∧
        ptCr.Fits idx w ∧ ptRc.Fits idx st w ∧ ptRf.Fits idx st w ∧ ptSp.Fits idx st w ∧
        hp + lcRunHostCoreSpace idx st < 2 ^ w ∧
        idx.S.graph.n + 1 < 2 ^ w ∧ 3 * idx.n + 2 < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      lcRunHostCoreInTabs idx st ptCr ptRc ptRf ptSp *
      Assn.free hp (lcRunHostCoreSpace idx st)
  post := fun (idx, st, ptCr, ptRc, ptRf, ptSp) args ret =>
    let B := lcRunHostB idx st
    let res := letterPasteRingDet B (lcRunHostPcs idx st)
    let S := lcRunHostSize idx st
    ⨆ (hp : ℕ) (pHMap : ℕ) (junkCore : Assn),
      ⌜args = [idx.n, ptCr.pDesc, ptRc.pDesc, ptRf.pDesc, ptSp.pDesc, hp] ∧
        ret = S ∧
        pHMap + res.1.encode.length < 2 ^ w ∧
        lcRunHostCoreLive idx st hp pHMap * junkCore ≤
          Assn.block hp (lcRunHostCoreSpace idx st)⌝ *
      lcRunHostCoreInTabs idx st ptCr ptRc ptRf ptSp *
      lcRunHostCoreLive idx st hp pHMap *
      junkCore

end

/-! ## Private Helpers & Proof -/

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet lcRunCropDesc lcRunRectDesc lcRunRefineDesc
  lcRunSphereDesc lcRunHostListsIn lcCrossHostCorners lcCrossHostEdgeLists lcRunHostB
  lcRunHostFarA lcRunHostFarR lcRunHostNear lcRunHostPcs lcRunHostCoreSpace
  lcRunHostCoreCost lcRunHostDoSkelCost lcRunHostDoPeelACost lcRunHostDoPeelRCost
  lcRunHostDoPeelNCost lcRunHostDoPasteCost

private theorem free_le_block_hc (p n : ℕ) : Assn.free p n ≤ Assn.block p n :=
  Assn.list_le_block (a := p) (l := List.replicate n 0) List.length_replicate

private theorem block_merge_hc (p a b : ℕ) {q : ℕ} (hq : q = p + a) :
    Assn.block p a * Assn.block q b = Assn.block p (a + b) := by
  subst hq; exact (Assn.block_add p a b).symm

private theorem free_split_core_hc (hp S : ℕ) (hS : 1 ≤ S) :
    Assn.free hp (15800 * S) =
      Assn.free hp 13 * Assn.free (hp + 13) 4 * Assn.free (hp + 17) 7 *
      Assn.free (hp + 24) 1 * Assn.free (hp + 25) 1 * Assn.free (hp + 26) 2 *
      Assn.free (hp + 28) 1 * Assn.free (hp + 29) 9 *
      Assn.free (hp + 38) (1577 * S) *
      Assn.free (hp + 38 + 1577 * S) (50 * S) *
      Assn.free (hp + 38 + 1627 * S) (130 * S) *
      Assn.free (hp + 38 + 1757 * S) (4511 * S) *
      Assn.free (hp + 38 + 6268 * S) (9426 * S) *
      Assn.free (hp + 38 + 15694 * S) (106 * S - 38) := by
  have h1 : 15800 * S = 13 + (4 + (7 + (1 + (1 + (2 + (1 + (9 +
      (1577 * S + (50 * S + (130 * S + (4511 * S + (9426 * S + (106 * S - 38))))))))))))) := by
    wr_omega
  conv_lhs => rw [h1]
  repeat rw [Assn.free_add]
  have e1 : hp + 13 + 4 = hp + 17 := by wr_omega
  have e2 : hp + 17 + 7 = hp + 24 := by wr_omega
  have e3 : hp + 24 + 1 = hp + 25 := by wr_omega
  have e4 : hp + 25 + 1 = hp + 26 := by wr_omega
  have e5 : hp + 26 + 2 = hp + 28 := by wr_omega
  have e6 : hp + 28 + 1 = hp + 29 := by wr_omega
  have e7 : hp + 29 + 9 = hp + 38 := by wr_omega
  have e8 : hp + 38 + 1577 * S + 50 * S = hp + 38 + 1627 * S := by wr_omega
  have e9 : hp + 38 + 1627 * S + 130 * S = hp + 38 + 1757 * S := by wr_omega
  have e10 : hp + 38 + 1757 * S + 4511 * S = hp + 38 + 6268 * S := by wr_omega
  have e11 : hp + 38 + 6268 * S + 9426 * S = hp + 38 + 15694 * S := by wr_omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  simp only [Assn.free]; ac_rfl

private theorem header_pack_hc (hp : ℕ) (lHdr lCs lOffs lBA lBR lBN : List ℕ)
    (hH : lHdr.length = 13) (hC : lCs.length = 4) (hO : lOffs.length = 7)
    (hA : lBA.length = 1) (hR : lBR.length = 1) (hN : lBN.length = 2) :
    Assn.list hp lHdr * Assn.list (hp + 13) lCs * Assn.list (hp + 17) lOffs *
    Assn.list (hp + 24) lBA * Assn.list (hp + 25) lBR * Assn.list (hp + 26) lBN *
    Assn.block (hp + 28) 10 ≤ Assn.block hp 38 := by
  calc _ ≤ Assn.block hp 13 * Assn.block (hp + 13) 4 * Assn.block (hp + 17) 7 *
        Assn.block (hp + 24) 1 * Assn.block (hp + 25) 1 * Assn.block (hp + 26) 2 *
        Assn.block (hp + 28) 10 := by
        gcongr
        · exact Assn.list_le_block hH
        · exact Assn.list_le_block hC
        · exact Assn.list_le_block hO
        · exact Assn.list_le_block hA
        · exact Assn.list_le_block hR
        · exact Assn.list_le_block hN
    _ = Assn.block hp 38 := by
        rw [block_merge_hc hp 13 4 rfl,
          block_merge_hc hp (13 + 4) 7 rfl,
          block_merge_hc hp (13 + 4 + 7) 1 rfl,
          block_merge_hc hp (13 + 4 + 7 + 1) 1 rfl,
          block_merge_hc hp (13 + 4 + 7 + 1 + 1) 2 rfl,
          block_merge_hc hp (13 + 4 + 7 + 1 + 1 + 2) 10 rfl]

private theorem skel_pack_hc (hp S bLen : ℕ) (lFl lB : List ℕ)
    (hFl : lFl.length = 40 * S) (hB : lB.length = bLen) (hBL : bLen ≤ 737 * S) :
    Assn.list (hp + 38) lFl * Assn.list (hp + 38 + 40 * S) lB *
    Assn.block (hp + 38 + 40 * S + bLen) (1537 * S - bLen) ≤
    Assn.block (hp + 38) (1577 * S) := by
  calc _ ≤ Assn.block (hp + 38) (40 * S) * Assn.block (hp + 38 + 40 * S) bLen *
        Assn.block (hp + 38 + 40 * S + bLen) (1537 * S - bLen) := by
        gcongr
        · exact Assn.list_le_block hFl
        · exact Assn.list_le_block hB
    _ = Assn.block (hp + 38) (1577 * S) := by
        rw [mul_assoc,
          block_merge_hc (hp + 38 + 40 * S) bLen (1537 * S - bLen) rfl,
          show bLen + (1537 * S - bLen) = 1537 * S by wr_omega,
          block_merge_hc (hp + 38) (40 * S) (1537 * S) rfl]
        congr 1; wr_omega

private theorem core_all_pack_hc (hp S : ℕ) (hS : 1 ≤ S)
    (aHdr aHMap aMpA aMpR aMpN aGt aSN aON aSA aOA aSR aOR : Assn)
    (jHdr jSk jA jR jN jP : Assn)
    (hHdr : aHdr * jHdr ≤ Assn.block hp 38)
    (hSk : jSk ≤ Assn.block (hp + 38) (1577 * S))
    (hA : aSA * aOA * jA ≤ Assn.block (hp + 38 + 1577 * S) (50 * S))
    (hR : aSR * aOR * jR ≤ Assn.block (hp + 38 + 1627 * S) (130 * S))
    (hN : aGt * aSN * aON * jN ≤ Assn.block (hp + 38 + 1757 * S) (4511 * S))
    (hP : aHMap * aMpA * aMpR * aMpN * jP ≤ Assn.block (hp + 38 + 6268 * S) (9426 * S)) :
    (aHdr * aHMap * aMpA * aMpR * aMpN * aGt * aSN * aON * aSA * aOA * aSR * aOR) *
    (jHdr * jSk * jA * jR * jN * jP * Assn.block (hp + 38 + 15694 * S) (106 * S - 38)) ≤
    Assn.block hp (15800 * S) := by
  have hRe :
      (aHdr * aHMap * aMpA * aMpR * aMpN * aGt * aSN * aON * aSA * aOA * aSR * aOR) *
      (jHdr * jSk * jA * jR * jN * jP * Assn.block (hp + 38 + 15694 * S) (106 * S - 38)) =
      (aHdr * jHdr) * jSk * (aSA * aOA * jA) * (aSR * aOR * jR) *
      (aGt * aSN * aON * jN) * (aHMap * aMpA * aMpR * aMpN * jP) *
      Assn.block (hp + 38 + 15694 * S) (106 * S - 38) := by ac_rfl
  rw [hRe]
  calc _ ≤ Assn.block hp 38 * Assn.block (hp + 38) (1577 * S) *
        Assn.block (hp + 38 + 1577 * S) (50 * S) *
        Assn.block (hp + 38 + 1627 * S) (130 * S) *
        Assn.block (hp + 38 + 1757 * S) (4511 * S) *
        Assn.block (hp + 38 + 6268 * S) (9426 * S) *
        Assn.block (hp + 38 + 15694 * S) (106 * S - 38) := by gcongr
    _ = Assn.block hp (15800 * S) := by
        rw [block_merge_hc hp 38 (1577 * S) rfl,
          block_merge_hc hp (38 + 1577 * S) (50 * S) (by wr_omega),
          block_merge_hc hp (38 + 1577 * S + 50 * S) (130 * S) (by wr_omega),
          block_merge_hc hp (38 + 1577 * S + 50 * S + 130 * S) (4511 * S) (by wr_omega),
          block_merge_hc hp (38 + 1577 * S + 50 * S + 130 * S + 4511 * S) (9426 * S) (by wr_omega),
          block_merge_hc hp (38 + 1577 * S + 50 * S + 130 * S + 4511 * S + 9426 * S)
            (106 * S - 38) (by wr_omega)]
        congr 1; wr_omega

private theorem lcRunHostSize_pos_hc (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    1 ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lcRunHostCoreSpace_eq (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    lcRunHostCoreSpace idx st = 15800 * lcRunHostSize idx st := by
  unfold lcRunHostCoreSpace; rfl

private theorem lcRunHostCoreCost_eq (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    lcRunHostCoreCost idx st = 1550000 * lcRunHostSize idx st := by
  unfold lcRunHostCoreCost; rfl

private theorem lcRunHostCore_cost_le (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    lcRunHostReadSizeCost + lcRunHostDoSkelCost idx st + lcRunHostDoPeelACost idx st +
      lcRunHostDoPeelRCost idx st + lcRunHostDoPeelNCost idx st + lcRunHostDoPasteCost idx st +
      200 ≤ lcRunHostCoreCost idx st := by
  have hS := lcRunHostSize_pos_hc idx st
  unfold lcRunHostReadSizeCost lcRunHostDoSkelCost lcRunHostDoPeelACost lcRunHostDoPeelRCost
    lcRunHostDoPeelNCost lcRunHostDoPasteCost lcRunHostCoreCost
  wr_omega

private theorem lcRunHostListsIn_cs_len (idx : Lemma107Idx) (st : LetterCrossStripOut) (c : ℕ) :
    (lcCrossHostCorners (lcRunHostListsIn idx st c)).length = 4 := by
  unfold lcCrossHostCorners; rfl

private theorem lcRunHostListsIn_offs_len (idx : Lemma107Idx) (st : LetterCrossStripOut) (c : ℕ) :
    (csrListOffs (lcCrossHostEdgeLists (lcRunHostListsIn idx st c))).length = 7 := by
  unfold lcCrossHostEdgeLists; simp [csrListOffs]

private theorem lcRunHostCoreInTabs_unfold (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCr : LcRunCropPtrs) (ptRc : LcRunRectPtrs) (ptRf : LcRunRefinePtrs)
    (ptSp : LcRunSpherePtrs) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    lcRunHostCoreInTabs idx st ptCr ptRc ptRf ptSp =
      Assn.list ptCr.pDesc (lcRunCropDesc idx ptCr) *
      Assn.list ptRc.pDesc (lcRunRectDesc idx st ptRc) *
      Assn.list ptRc.pInX rc2.inX * Assn.list ptRc.pInY rc2.inY *
      Assn.list ptRf.pDesc (lcRunRefineDesc idx st ptRf) *
      Assn.list ptRf.pAT0 (mapT0Table rf.M_A.toMap) *
      Assn.list ptRf.pAT1 (mapT1Table rf.M_A.toMap) *
      Assn.list ptRf.pAT2 (mapT2Table rf.M_A.toMap) *
      Assn.list ptRf.pALb (nodeMapLabEnc rf.M_A) *
      Assn.list ptRf.pRT0 (mapT0Table rf.M_R.toMap) *
      Assn.list ptRf.pRT1 (mapT1Table rf.M_R.toMap) *
      Assn.list ptRf.pRT2 (mapT2Table rf.M_R.toMap) *
      Assn.list ptRf.pRLb (nodeMapLabEnc rf.M_R) *
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptSp.pXb sp.Xb *
      Assn.list ptSp.pW1Phi sp.W1.Φ * Assn.list ptSp.pW1Nds sp.W1.nds *
      Assn.list ptSp.pS1Phi sp.S1.Φ * Assn.list ptSp.pS1Nds sp.S1.nds *
      Assn.list ptSp.pW2Phi sp.W2.Φ * Assn.list ptSp.pW2Nds sp.W2.nds *
      Assn.list ptSp.pS2Phi sp.S2.Φ * Assn.list ptSp.pS2Nds sp.S2.nds *
      Assn.list ptSp.pSphT0 (mapT0Table sp.A_sph.toMap) *
      Assn.list ptSp.pSphT1 (mapT1Table sp.A_sph.toMap) *
      Assn.list ptSp.pSphT2 (mapT2Table sp.A_sph.toMap) *
      Assn.list ptSp.pSphLb (nodeMapLabEnc sp.A_sph) *
      Assn.list ptSp.pGamFlat sp.Γ.flatten *
      Assn.list ptSp.pGamOffs (csrListOffs sp.Γ) := rfl

private theorem lcRunHostCoreLive_unfold (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hp pHMap : ℕ) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let B := lcRunHostB idx st
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let near := lcRunHostNear idx st
    let gt := sp.Γ.getD (3 * idx.n + 1) []
    let res := letterPasteRingDet B (lcRunHostPcs idx st)
    lcRunHostCoreLive idx st hp pHMap =
      Assn.list hp [pHMap,
        hp + 38 + 6268 * S + 3,
        hp + 38 + 6268 * S + 3 + farA.1.F,
        hp + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
        near.2.2.2, hp + 38 + 1757 * S, gt.length,
        hp + 38 + 2007 * S, hp + 38 + 2507 * S,
        hp + 38 + 1577 * S, hp + 38 + 1579 * S,
        hp + 38 + 1627 * S, hp + 38 + 1629 * S] *
      Assn.list pHMap res.1.encode *
      Assn.list (hp + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
      Assn.list (hp + 38 + 6268 * S + 3 + farA.1.F)
        ((List.range farR.1.F).map (res.2.2.getD 1 id)) *
      Assn.list (hp + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
        ((List.range near.1.F).map (res.2.2.getD 2 id)) *
      Assn.list (hp + 38 + 1757 * S) gt *
      Assn.list (hp + 38 + 2007 * S) near.2.1 *
      Assn.list (hp + 38 + 2507 * S) near.2.2.1 *
      Assn.list (hp + 38 + 1577 * S) farA.2.1 *
      Assn.list (hp + 38 + 1579 * S) farA.2.2.1 *
      Assn.list (hp + 38 + 1627 * S) farR.2.1 *
      Assn.list (hp + 38 + 1629 * S) farR.2.2.1 := rfl

attribute [local irreducible] lcRunHostSize letterPasteRingDet lcRunHostCoreInTabs lcRunHostCoreLive

set_option maxHeartbeats 800000 in
/-- Correctness and linear cost of `lcRunHostCore`. -/
public theorem lcRunHostCore_meets {w : ℕ} {p : Program}
    {fn readHostSizeP doSkelP doPeelAP doPeelRP doPeelNP doPasteP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostCore readHostSizeP doSkelP doPeelAP doPeelRP
      doPeelNP doPasteP))
    (hRSS : Meets w p readHostSizeP ((lcRunHostReadSizeSpec w).withCost fun _ _ =>
      lcRunHostReadSizeCost))
    (hSkel : Meets w p doSkelP ((lcRunHostDoSkelSpec w).withCost fun x _ =>
      lcRunHostDoSkelCost x.1 x.2.1))
    (hPA : Meets w p doPeelAP ((lcRunHostDoPeelASpec w).withCost fun x _ =>
      lcRunHostDoPeelACost x.1 x.2.1))
    (hPR : Meets w p doPeelRP ((lcRunHostDoPeelRSpec w).withCost fun x _ =>
      lcRunHostDoPeelRCost x.1 x.2.1))
    (hPN : Meets w p doPeelNP ((lcRunHostDoPeelNSpec w).withCost fun x _ =>
      lcRunHostDoPeelNCost x.1 x.2.1))
    (hPaste : Meets w p doPasteP ((lcRunHostDoPasteSpec w).withCost fun x _ =>
      lcRunHostDoPasteCost x.1 x.2.1)) :
    Meets w p fn ((lcRunHostCoreSpec w).withCost fun x _ => lcRunHostCoreCost x.1 x.2.1) := by
  sep_enter ⟨idx, st, ptCr, ptRc, ptRf, ptSp⟩ with hFacts hCrF hRcF hRfF hSpF hhpW hGnW hnW hw24
  obtain ⟨hyR, hy1, hw2G, hs1G⟩ := hFacts.hExtra
  have hSpEq := lcRunHostCoreSpace_eq idx st
  have hCoEq := lcRunHostCoreCost_eq idx st
  have hS_pos : 1 ≤ lcRunHostSize idx st := lcRunHostSize_pos_hc idx st
  have hCrD : ptCr.pDesc + 46 < 2 ^ w := hCrF.1
  have hRcD : ptRc.pDesc + 38 < 2 ^ w := hRcF.1
  have hRfD : ptRf.pDesc + 16 < 2 ^ w := hRfF.1
  have hSW : lcRunHostSize idx st < 2 ^ w := by wr_omega
  have hhp1 : hp + 38 + 1577 * lcRunHostSize idx st < 2 ^ w := by wr_omega
  have hhp2 : hp + 38 + 1627 * lcRunHostSize idx st < 2 ^ w := by wr_omega
  have hhp3 : hp + 38 + 1757 * lcRunHostSize idx st < 2 ^ w := by wr_omega
  have hhp4 : hp + 38 + 6268 * lcRunHostSize idx st < 2 ^ w := by wr_omega
  have hhp5 : hp + 38 + 15694 * lcRunHostSize idx st < 2 ^ w := by wr_omega
  have hw4 : 4 < 2 ^ w := by wr_omega
  have hw16 : 16 < 2 ^ w := by wr_omega
  have hEsLe : (lcCrossHostEdgeLists (lcRunHostListsIn idx st (40 * lcRunHostSize idx st))).flatten.length + 1 ≤
      40 * lcRunHostSize idx st := hFacts.hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  sep_apply (lcRunHostCoreInTabs_unfold idx st ptCr ptRc ptRf ptSp)
  sep_apply (show Assn.free hp (lcRunHostCoreSpace idx st) =
      Assn.free hp (15800 * lcRunHostSize idx st) by rw [hSpEq])
  sep_apply (free_split_core_hc hp (lcRunHostSize idx st) hS_pos)
  sep_step from (idx, st, ptCr, ptRc, ptRf)
  sep_step from (idx, st, ptRc, ptSp)
  have hBL : (lcRunHostB idx st).encode.length ≤ 737 * lcRunHostSize idx st := by assumption
  sep_step from (idx, st, ptRf, ptSp)
  have hJunkALe :
      Assn.list (hp + 38 + 1577 * lcRunHostSize idx st) (lcRunHostFarA idx st).2.1 *
      Assn.list (hp + 38 + 1579 * lcRunHostSize idx st) (lcRunHostFarA idx st).2.2.1 *
      Assn.list (hp + 38 + 1580 * lcRunHostSize idx st)
        (tab (lcRunHostFarA idx st).1.F (lcRunHostFarA idx st).1.t0N) *
      Assn.list (hp + 38 + 1581 * lcRunHostSize idx st)
        (tab (lcRunHostFarA idx st).1.F (lcRunHostFarA idx st).1.t1N) *
      Assn.list (hp + 38 + 1582 * lcRunHostSize idx st) (lcRunHostFarA idx st).1.encode * junkA ≤
        Assn.block (hp + 38 + 1577 * lcRunHostSize idx st) (50 * lcRunHostSize idx st) := by
    assumption
  sep_step from (idx, st, ptRc, ptRf, ptSp)
  have hJunkRLe :
      Assn.list (hp + 38 + 1627 * lcRunHostSize idx st) (lcRunHostFarR idx st).2.1 *
      Assn.list (hp + 38 + 1629 * lcRunHostSize idx st) (lcRunHostFarR idx st).2.2.1 *
      Assn.list (hp + 38 + 1630 * lcRunHostSize idx st)
        (tab (lcRunHostFarR idx st).1.F (lcRunHostFarR idx st).1.t0N) *
      Assn.list (hp + 38 + 1631 * lcRunHostSize idx st)
        (tab (lcRunHostFarR idx st).1.F (lcRunHostFarR idx st).1.t1N) *
      Assn.list (hp + 38 + 1632 * lcRunHostSize idx st) (lcRunHostFarR idx st).1.encode * junkR ≤
        Assn.block (hp + 38 + 1627 * lcRunHostSize idx st) (130 * lcRunHostSize idx st) := by
    assumption
  sep_step from (idx, st, ptSp)
  have hJunkNLe :
      Assn.list (hp + 38 + 1757 * lcRunHostSize idx st)
        ((letterCrossSphereDet idx (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)
          (letterCrossRefineDet (letterCrossCropDet idx)
            (letterCrossRectDet idx (letterCrossCropDet idx) st))).Γ.getD (3 * idx.n + 1) []) *
      Assn.list (hp + 38 + 2007 * lcRunHostSize idx st) (lcRunHostNear idx st).2.1 *
      Assn.list (hp + 38 + 2507 * lcRunHostSize idx st) (lcRunHostNear idx st).2.2.1 *
      Assn.list (hp + 38 + 2757 * lcRunHostSize idx st)
        (tab (lcRunHostNear idx st).1.F (lcRunHostNear idx st).1.t0N) *
      Assn.list (hp + 38 + 3007 * lcRunHostSize idx st)
        (tab (lcRunHostNear idx st).1.F (lcRunHostNear idx st).1.t1N) *
      Assn.list (hp + 38 + 3257 * lcRunHostSize idx st)
        (tab (lcRunHostNear idx st).1.F (lcRunHostNear idx st).1.labN) *
      Assn.list (hp + 38 + 3507 * lcRunHostSize idx st) (lcRunHostNear idx st).1.encode * junkN ≤
        Assn.block (hp + 38 + 1757 * lcRunHostSize idx st) (4511 * lcRunHostSize idx st) := by
    assumption
  sep_step from (idx, st, ptSp)
  have hpHMapW :
      pHMap + (letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).1.encode.length < 2 ^ w := by
    assumption
  have hJunkPLe :
      Assn.list pHMap (letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).1.encode *
      Assn.list (hp + 38 + 6268 * lcRunHostSize idx st + 3)
        ((List.range (lcRunHostFarA idx st).1.F).map
          ((letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).2.2.getD 0 id)) *
      Assn.list (hp + 38 + 6268 * lcRunHostSize idx st + 3 + (lcRunHostFarA idx st).1.F)
        ((List.range (lcRunHostFarR idx st).1.F).map
          ((letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).2.2.getD 1 id)) *
      Assn.list (hp + 38 + 6268 * lcRunHostSize idx st + 3 +
          (lcRunHostFarA idx st).1.F + (lcRunHostFarR idx st).1.F)
        ((List.range (lcRunHostNear idx st).1.F).map
          ((letterPasteRingDet (lcRunHostB idx st) (lcRunHostPcs idx st)).2.2.getD 2 id)) * junkP ≤
        Assn.block (hp + 38 + 6268 * lcRunHostSize idx st) (9426 * lcRunHostSize idx st) := by
    assumption
  clear hFacts hyR hy1 hw2G hs1G hCrF hRcF hRfF hSpF hhpW hGnW hnW hw24 hCrD hRcD hRfD
    hSW hhp1 hhp2 hhp3 hhp4 hhp5 hw4 hw16
  sep_apply (free_le_block_hc (hp + 38 + 15694 * lcRunHostSize idx st)
    (106 * lcRunHostSize idx st - 38))
  wr_set S := lcRunHostSize idx st
  wr_set B := lcRunHostB idx st
  wr_set farA := lcRunHostFarA idx st
  wr_set farR := lcRunHostFarR idx st
  wr_set near := lcRunHostNear idx st
  wr_set lx := lcRunHostListsIn idx st (40 * S)
  wr_set cs := lcCrossHostCorners lx
  wr_set es := lcCrossHostEdgeLists lx
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set gt := sp.Γ.getD (3 * idx.n + 1) []
  wr_set res := letterPasteRingDet B (lcRunHostPcs idx st)
  have hFlLen : (es.flatten ++ List.replicate (40 * S - es.flatten.length) 0).length = 40 * S := by
    rw [List.length_append, List.length_replicate]; wr_omega
  have hHdrLe := header_pack_hc hp
    [pHMap, hp + 38 + 6268 * S + 3, hp + 38 + 6268 * S + 3 + farA.1.F,
      hp + 38 + 6268 * S + 3 + farA.1.F + farR.1.F, near.2.2.2, hp + 38 + 1757 * S, gt.length,
      hp + 38 + 2007 * S, hp + 38 + 2507 * S, hp + 38 + 1577 * S, hp + 38 + 1579 * S,
      hp + 38 + 1627 * S, hp + 38 + 1629 * S]
    cs (csrListOffs es) [farA.2.2.2] [farR.2.2.2] [near.2.2.2, gt.length]
    rfl (lcRunHostListsIn_cs_len idx st (40 * S))
    (lcRunHostListsIn_offs_len idx st (40 * S)) rfl rfl rfl
  have hSkLe := skel_pack_hc hp S B.encode.length
    (es.flatten ++ List.replicate (40 * S - es.flatten.length) 0) B.encode hFlLen rfl hBL
  have hHdrLe' :
      Assn.list hp [pHMap, hp + 38 + 6268 * S + 3, hp + 38 + 6268 * S + 3 + farA.1.F,
        hp + 38 + 6268 * S + 3 + farA.1.F + farR.1.F, near.2.2.2, hp + 38 + 1757 * S, gt.length,
        hp + 38 + 2007 * S, hp + 38 + 2507 * S, hp + 38 + 1577 * S, hp + 38 + 1579 * S,
        hp + 38 + 1627 * S, hp + 38 + 1629 * S] *
      (Assn.list (hp + 13) cs * Assn.list (hp + 17) (csrListOffs es) *
       Assn.list (hp + 24) [farA.2.2.2] * Assn.list (hp + 25) [farR.2.2.2] *
       Assn.list (hp + 26) [near.2.2.2, gt.length] * Assn.block (hp + 28) 10) ≤
      Assn.block hp 38 := by
    simpa only [mul_assoc] using hHdrLe
  have hALe' :
      Assn.list (hp + 38 + 1577 * S) farA.2.1 * Assn.list (hp + 38 + 1579 * S) farA.2.2.1 *
      (Assn.list (hp + 38 + 1580 * S) (tab farA.1.F farA.1.t0N) *
       Assn.list (hp + 38 + 1581 * S) (tab farA.1.F farA.1.t1N) *
       Assn.list (hp + 38 + 1582 * S) farA.1.encode * junkA) ≤
      Assn.block (hp + 38 + 1577 * S) (50 * S) := by
    simpa only [mul_assoc] using hJunkALe
  have hRLe' :
      Assn.list (hp + 38 + 1627 * S) farR.2.1 * Assn.list (hp + 38 + 1629 * S) farR.2.2.1 *
      (Assn.list (hp + 38 + 1630 * S) (tab farR.1.F farR.1.t0N) *
       Assn.list (hp + 38 + 1631 * S) (tab farR.1.F farR.1.t1N) *
       Assn.list (hp + 38 + 1632 * S) farR.1.encode * junkR) ≤
      Assn.block (hp + 38 + 1627 * S) (130 * S) := by
    simpa only [mul_assoc] using hJunkRLe
  have hNLe' :
      Assn.list (hp + 38 + 1757 * S) gt *
      Assn.list (hp + 38 + 2007 * S) near.2.1 *
      Assn.list (hp + 38 + 2507 * S) near.2.2.1 *
      (Assn.list (hp + 38 + 2757 * S) (tab near.1.F near.1.t0N) *
       Assn.list (hp + 38 + 3007 * S) (tab near.1.F near.1.t1N) *
       Assn.list (hp + 38 + 3257 * S) (tab near.1.F near.1.labN) *
       Assn.list (hp + 38 + 3507 * S) near.1.encode * junkN) ≤
      Assn.block (hp + 38 + 1757 * S) (4511 * S) := by
    simpa only [mul_assoc] using hJunkNLe
  obtain ⟨junkCore, hjCoreEq, hjCoreLe⟩ : ∃ J : Assn,
      ((Assn.list (hp + 13) cs * Assn.list (hp + 17) (csrListOffs es) *
        Assn.list (hp + 24) [farA.2.2.2] * Assn.list (hp + 25) [farR.2.2.2] *
        Assn.list (hp + 26) [near.2.2.2, gt.length] * Assn.block (hp + 28) 10) *
       (Assn.list (hp + 38) (es.flatten ++ List.replicate (40 * S - es.flatten.length) 0) *
        Assn.list (hp + 38 + 40 * S) B.encode *
        Assn.block (hp + 38 + 40 * S + B.encode.length) (1537 * S - B.encode.length)) *
       (Assn.list (hp + 38 + 1580 * S) (tab farA.1.F farA.1.t0N) *
        Assn.list (hp + 38 + 1581 * S) (tab farA.1.F farA.1.t1N) *
        Assn.list (hp + 38 + 1582 * S) farA.1.encode * junkA) *
       (Assn.list (hp + 38 + 1630 * S) (tab farR.1.F farR.1.t0N) *
        Assn.list (hp + 38 + 1631 * S) (tab farR.1.F farR.1.t1N) *
        Assn.list (hp + 38 + 1632 * S) farR.1.encode * junkR) *
       (Assn.list (hp + 38 + 2757 * S) (tab near.1.F near.1.t0N) *
        Assn.list (hp + 38 + 3007 * S) (tab near.1.F near.1.t1N) *
        Assn.list (hp + 38 + 3257 * S) (tab near.1.F near.1.labN) *
        Assn.list (hp + 38 + 3507 * S) near.1.encode * junkN) *
       junkP *
       Assn.block (hp + 38 + 15694 * S) (106 * S - 38)) = J ∧
      lcRunHostCoreLive idx st hp pHMap * J ≤ Assn.block hp (lcRunHostCoreSpace idx st) := by
    refine ⟨_, rfl, ?_⟩
    rw [hSpEq, lcRunHostCoreLive_unfold]
    exact core_all_pack_hc hp S hS_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hHdrLe' hSkLe hALe' hRLe' hNLe' hJunkPLe
  sep_apply (lcRunHostCoreInTabs_unfold idx st ptCr ptRc ptRf ptSp).symm
  sep_apply (lcRunHostCoreLive_unfold idx st hp pHMap).symm
  have hCost := lcRunHostCore_cost_le idx st
  refine SE.ret (v := S) (n := 2) ((EvalsTo.reg 6).congr_val rfl) rfl rfl ?_
  dsimp only [lcRunHostCoreSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (le_iSup_of_le hp (le_iSup_of_le pHMap (le_iSup_of_le junkCore le_rfl)))
    le_rfl)
  refine le_trans (Assn.mul_le_mul_of_le (Assn.noDebt_credits (by wr_omega)) le_rfl) ?_
  refine le_trans (le_of_eq (mul_comm _ _)) ?_
  refine Assn.mul_le_mul_of_le ?_ le_rfl
  simp only [mul_assoc]
  refine Assn.le_pure_mul (And.intro trivial (And.intro rfl (And.intro hpHMapW hjCoreLe))) ?_
  rw [← hjCoreEq]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  exact le_of_eq (by ac_rfl)

end MinorDecomp
