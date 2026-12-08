/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropS3C2
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a): Complete Restricting Procedure (`BandAlgoLetterHandleRunCrop`)

Composes the six sub-stages (`lhRunCropStage1`, `lhRunCropStage2`, `lhRunCropStage3A`,
`lhRunCropStage3B`, `lhRunCropStage3C1`, `lhRunCropStage3C2`) into the single Stage (a)
procedure `lhRunCrop`, proving `lhRunCrop_meets` against `lhRunCropSpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Procedure, Budgets, and Specification -/

@[expose] public section

/-- Stage (a) (`lhRunCrop`): computes all `letterHandleCropDet idx` tables into fresh bump memory
starting at `hp` (with `pt.pDesc = hp`), leaves the cylinder and linkage arrays untouched, and
returns the new bump pointer `hp3c`. -/
wram_def lhRunCrop (stage1 stage2 stage3A stage3B stage3C1 stage3C2 : ℕ)
    (p, c, r, pCyl, pLink, linkLen, hp) {
  pHdr := hp + 52
  pS1 := hp + 71
  hp1 := stage1(p, c, pCyl, hp)
  hp2 := stage2(pCyl, r, pHdr, pS1, hp1)
  hp3a := stage3A(pCyl, r, pHdr, pS1, hp1, hp2)
  hp3b := stage3B(pHdr, pS1, hp2, hp3a)
  hp3c := stage3C1(pCyl, r, pLink, linkLen, pHdr, hp1, hp2, hp3b)
  r6 := stage3C2(p, c, hp, pHdr, hp1, hp2, hp3a, hp3b)
  return hp3c
}

/-- Specification of Stage (a) (`lhRunCrop`). -/
noncomputable def lhRunCropSpec (w : ℕ) : Spec (Lemma107Idx × ℕ) where
  pre := fun ⟨idx, rem⟩ args =>
    let cylLen := idx.cylEnc.length
    let linkLen := idx.linkEnc.length
    ⨆ (pCyl : ℕ) (pLink : ℕ) (hp : ℕ),
      ⌜args = [idx.p, idx.c, idx.r, pCyl, pLink, linkLen, hp] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧
        pCyl + cylLen < 2 ^ w ∧ pLink + linkLen < 2 ^ w ∧
        hp + lhRunCropSpace cylLen linkLen + rem < 2 ^ w ∧
        2 * cylLen + 100 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pLink idx.linkEnc *
      Assn.free hp (lhRunCropSpace cylLen linkLen + rem)
  post := fun ⟨idx, rem⟩ args ret =>
    let cylLen := idx.cylEnc.length
    let linkLen := idx.linkEnc.length
    ⨆ (pCyl : ℕ) (pLink : ℕ) (hp : ℕ) (pt : LhRunCropPtrs) (junk : Assn),
      ⌜args = [idx.p, idx.c, idx.r, pCyl, pLink, linkLen, hp] ∧
        pt.pDesc = hp ∧
        hp + 52 ≤ ret ∧ ret ≤ hp + lhRunCropSpace cylLen linkLen ∧
        pt.Fits idx w ∧
        (lhRunCropTabs idx pt * junk ≤ Assn.block hp (ret - hp))⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pLink idx.linkEnc *
      lhRunCropTabs idx pt *
      junk *
      Assn.free ret (hp + lhRunCropSpace cylLen linkLen + rem - ret)

end

/-! ## 2. Private Table Partition Helpers -/

private noncomputable def lhRunCropS1MapRest (idx : Lemma107Idx) (s1 : LhRunCropS1Ptrs) : Assn :=
  Assn.list s1.pIsNode (lcNodeMaskDet idx.T.map idx.S.graph.n) *
  lhRunCropS1BTabs idx ⟨s1.pPF, s1.pPO, s1.pVF, s1.pVO, s1.pEF, s1.pEO,
    s1.pEdgeCell, s1.pChordTab, s1.pShrunk⟩

private lemma lhRun_crop_s1_split_map (idx : Lemma107Idx) (s1 : LhRunCropS1Ptrs) :
    lhRunCropS1Tabs idx s1 = lhRunCropS3AMapTabs idx s1 * lhRunCropS1MapRest idx s1 := by
  dsimp only [lhRunCropS1Tabs, lhRunCropS1ATabs, lhRunCropS3AMapTabs, lhRunCropS1MapRest]
  ac_rfl

private noncomputable def lhRunCropS1CellRest (idx : Lemma107Idx) (s1 : LhRunCropS1Ptrs) : Assn :=
  let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  let cTab := lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
  lhRunCropS1ATabs idx ⟨s1.pLbt, s1.pT0, s1.pT1, s1.pT2, s1.pLabT, s1.pIsNode⟩ *
  Assn.list s1.pEdgeCell (lcEdgeCellTabDet idx.R.cells idx.S.graph.m) *
  Assn.list s1.pChordTab cTab

private lemma lhRun_crop_s1_split_cell (idx : Lemma107Idx) (s1 : LhRunCropS1Ptrs) :
    lhRunCropS1Tabs idx s1 = lhRunCropS3BCellTabs idx s1 * lhRunCropS1CellRest idx s1 := by
  dsimp only [lhRunCropS1Tabs, lhRunCropS1BTabs, lhRunCropS3BCellTabs, lhRunCropS1CellRest]
  ac_rfl

private noncomputable def lhRunCropS2S3ARest (idx : Lemma107Idx) (s2 : LhRunCropS2Ptrs) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  Assn.list s2.pOmMask rc.omMask * Assn.list s2.pB0 rc.b0

private lemma lhRun_crop_s2_split_s3a (idx : Lemma107Idx) (s2 : LhRunCropS2Ptrs) :
    lhRunCropS2Tabs idx s2 = lhRunCropS3AS2Tabs idx s2 * lhRunCropS2S3ARest idx s2 := by
  dsimp only [lhRunCropS2Tabs, lhRunCropS3AS2Tabs, lhRunCropS2S3ARest]
  generalize (letterHandleCropDet idx).ring = rc; ac_rfl

private noncomputable def lhRunCropS2S3C1Rest (idx : Lemma107Idx) (s2 : LhRunCropS2Ptrs) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  Assn.list s2.pOmMask rc.omMask *
  Assn.list s2.pGamG rc.Γ_gFlags *
  Assn.list s2.pVMask rc.vMask_g *
  Assn.list s2.pEMask rc.eMask_g *
  Assn.list s2.pMCI0Old rc.mCI0Old

private lemma lhRun_crop_s2_split_s3c1 (idx : Lemma107Idx) (s2 : LhRunCropS2Ptrs) :
    let rc := (letterHandleCropDet idx).ring
    let pts := (List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0
    lhRunCropS2Tabs idx s2 =
      (Assn.list s2.pPts pts * Assn.list s2.pB0 rc.b0 * Assn.list s2.pOmG rc.Ω_g) *
      lhRunCropS2S3C1Rest idx s2 := by
  dsimp only [lhRunCropS2Tabs, lhRunCropS2S3C1Rest]
  generalize (letterHandleCropDet idx).ring = rc; ac_rfl

private noncomputable def lhRunCropS3AS3BRest (idx : Lemma107Idx) (s3a : LhRunCropS3APtrs)
    (vInv eInv : List ℕ) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  Assn.list s3a.pOutT0 (mapT0Table rc.M_out.toMap) *
  Assn.list s3a.pOutT1 (mapT1Table rc.M_out.toMap) *
  Assn.list s3a.pOutT2 (mapT2Table rc.M_out.toMap) *
  Assn.list s3a.pOutLb (nodeMapLabEnc rc.M_out) *
  Assn.list s3a.pSgG rc.S_g.graph.encode *
  Assn.list s3a.pSgSites rc.S_g.sites *
  Assn.list s3a.pXSubA (cr.X_sub 0) *
  Assn.list s3a.pYSubA (cr.Y_sub 0) *
  Assn.list s3a.pMCI0 rc.mCI0 *
  Assn.list s3a.pKeptV rc.keptV *
  Assn.list s3a.pKeptE rc.keptE *
  Assn.list s3a.pVInv vInv *
  Assn.list s3a.pEInv eInv *
  Assn.list s3a.pMeta [rc.M_out.F, rc.keptV.length, rc.keptE.length, 2 + 2 * rc.keptE.length] *
  Assn.list s3a.pOutHdr [rc.outer_out, rc.hole_out] *
  Assn.list s3a.pLensA [(cr.X_sub 0).length, (cr.Y_sub 0).length]

private lemma lhRun_crop_s3a_split_s3b (idx : Lemma107Idx) (s3a : LhRunCropS3APtrs)
    (side vInv eInv : List ℕ) :
    lhRunCropS3ATabs idx s3a side vInv eInv =
      (Assn.list s3a.pSideOut side * Assn.list s3a.pOTN (oldToNewTable idx.T.map.toMap side)) *
      lhRunCropS3AS3BRest idx s3a vInv eInv := by
  dsimp only [lhRunCropS3ATabs, lhRunCropS3A1MidTabs, lhRunCropS3AS3BRest]
  generalize letterHandleCropDet idx = cr; generalize cr.ring = rc; ac_rfl

private noncomputable def lhRunCropS3AS3C1Rest (idx : Lemma107Idx) (s3a : LhRunCropS3APtrs)
    (side : List ℕ) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  Assn.list s3a.pSideOut side *
  Assn.list s3a.pOTN (oldToNewTable idx.T.map.toMap side) *
  Assn.list s3a.pOutT0 (mapT0Table rc.M_out.toMap) *
  Assn.list s3a.pOutT1 (mapT1Table rc.M_out.toMap) *
  Assn.list s3a.pOutT2 (mapT2Table rc.M_out.toMap) *
  Assn.list s3a.pOutLb (nodeMapLabEnc rc.M_out) *
  Assn.list s3a.pSgG rc.S_g.graph.encode *
  Assn.list s3a.pSgSites rc.S_g.sites *
  Assn.list s3a.pXSubA (cr.X_sub 0) *
  Assn.list s3a.pYSubA (cr.Y_sub 0) *
  Assn.list s3a.pMCI0 rc.mCI0 *
  Assn.list s3a.pKeptV rc.keptV *
  Assn.list s3a.pKeptE rc.keptE *
  Assn.list s3a.pMeta [rc.M_out.F, rc.keptV.length, rc.keptE.length, 2 + 2 * rc.keptE.length] *
  Assn.list s3a.pOutHdr [rc.outer_out, rc.hole_out] *
  Assn.list s3a.pLensA [(cr.X_sub 0).length, (cr.Y_sub 0).length]

private lemma lhRun_crop_s3a_split_s3c1 (idx : Lemma107Idx) (s3a : LhRunCropS3APtrs)
    (side vInv eInv : List ℕ) :
    lhRunCropS3ATabs idx s3a side vInv eInv =
      (Assn.list s3a.pVInv vInv * Assn.list s3a.pEInv eInv) *
      lhRunCropS3AS3C1Rest idx s3a side := by
  dsimp only [lhRunCropS3ATabs, lhRunCropS3A1MidTabs, lhRunCropS3AS3C1Rest]
  generalize letterHandleCropDet idx = cr; generalize cr.ring = rc; ac_rfl

private noncomputable def lhRunCropS2Live (idx : Lemma107Idx) (s2 : LhRunCropS2Ptrs) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  Assn.list s2.pOmG rc.Ω_g *
  Assn.list s2.pOmMask rc.omMask *
  Assn.list s2.pB0 rc.b0 *
  Assn.list s2.pVMask rc.vMask_g *
  Assn.list s2.pEMask rc.eMask_g

private noncomputable def lhRunCropS2Dead (idx : Lemma107Idx) (s2 : LhRunCropS2Ptrs) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  let pts := (List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0
  Assn.list s2.pPts pts *
  Assn.list s2.pGamG rc.Γ_gFlags *
  Assn.list s2.pMCI0Old rc.mCI0Old

private lemma lhRun_crop_s2_live_dead (idx : Lemma107Idx) (s2 : LhRunCropS2Ptrs) :
    lhRunCropS2Tabs idx s2 = lhRunCropS2Live idx s2 * lhRunCropS2Dead idx s2 := by
  dsimp only [lhRunCropS2Tabs, lhRunCropS2Live, lhRunCropS2Dead]
  generalize (letterHandleCropDet idx).ring = rc; ac_rfl

private noncomputable def lhRunCropS3ALiveA (idx : Lemma107Idx) (s3a : LhRunCropS3APtrs) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  Assn.list s3a.pOutT0 (mapT0Table rc.M_out.toMap) *
  Assn.list s3a.pOutT1 (mapT1Table rc.M_out.toMap) *
  Assn.list s3a.pOutT2 (mapT2Table rc.M_out.toMap) *
  Assn.list s3a.pOutLb (nodeMapLabEnc rc.M_out)

private noncomputable def lhRunCropS3ALiveB (idx : Lemma107Idx) (s3a : LhRunCropS3APtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  Assn.list s3a.pSgG rc.S_g.graph.encode *
  Assn.list s3a.pSgSites rc.S_g.sites *
  Assn.list s3a.pXSubA (cr.X_sub 0) *
  Assn.list s3a.pYSubA (cr.Y_sub 0)

private noncomputable def lhRunCropS3ALiveC (idx : Lemma107Idx) (s3a : LhRunCropS3APtrs) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  Assn.list s3a.pMCI0 rc.mCI0 *
  Assn.list s3a.pKeptV rc.keptV *
  Assn.list s3a.pKeptE rc.keptE

private noncomputable def lhRunCropS3ADeadNoScalars (idx : Lemma107Idx) (s3a : LhRunCropS3APtrs)
    (side vInv eInv : List ℕ) : Assn :=
  Assn.list s3a.pSideOut side *
  Assn.list s3a.pOTN (oldToNewTable idx.T.map.toMap side) *
  Assn.list s3a.pVInv vInv *
  Assn.list s3a.pEInv eInv

private noncomputable def lhRunCropS3AScalars (idx : Lemma107Idx) (s3a : LhRunCropS3APtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  Assn.list s3a.pMeta [rc.M_out.F, rc.keptV.length, rc.keptE.length, 2 + 2 * rc.keptE.length] *
  Assn.list s3a.pOutHdr [rc.outer_out, rc.hole_out] *
  Assn.list s3a.pLensA [(cr.X_sub 0).length, (cr.Y_sub 0).length]

private lemma lhRun_crop_s3a_live_dead (idx : Lemma107Idx) (s3a : LhRunCropS3APtrs)
    (side vInv eInv : List ℕ) :
    lhRunCropS3ATabs idx s3a side vInv eInv =
      (lhRunCropS3ALiveA idx s3a * lhRunCropS3ALiveB idx s3a * lhRunCropS3ALiveC idx s3a) *
      (lhRunCropS3ADeadNoScalars idx s3a side vInv eInv * lhRunCropS3AScalars idx s3a) := by
  dsimp only [lhRunCropS3ATabs, lhRunCropS3A1MidTabs, lhRunCropS3ALiveA, lhRunCropS3ALiveB,
    lhRunCropS3ALiveC, lhRunCropS3ADeadNoScalars, lhRunCropS3AScalars]
  generalize letterHandleCropDet idx = cr; generalize cr.ring = rc; ac_rfl

private noncomputable def lhRunCropS3BLive (idx : Lemma107Idx) (s3b : LhRunCropS3BPtrs) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  let O := rc.outerCells
  let ops := O.map Cell.ports
  let ovs := O.map Cell.verts
  let oes := O.map Cell.edges
  Assn.list s3b.pOCFace (O.map Cell.face) *
  Assn.list s3b.pOCNp (O.map fun c => c.ports.length) *
  Assn.list s3b.pOCPF ops.flatten *
  Assn.list s3b.pOCPO (csrListOffs ops) *
  Assn.list s3b.pOCVF ovs.flatten *
  Assn.list s3b.pOCVO (csrListOffs ovs) *
  Assn.list s3b.pOCEF oes.flatten *
  Assn.list s3b.pOCEO (csrListOffs oes)

private noncomputable def lhRunCropS3BDead (idx : Lemma107Idx) (s3b : LhRunCropS3BPtrs) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  let O := rc.outerCells
  let ops := O.map Cell.ports
  let ovs := O.map Cell.verts
  let oes := O.map Cell.edges
  Assn.list s3b.pOCHdr [O.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length]

private lemma lhRun_crop_s3b_live_dead (idx : Lemma107Idx) (s3b : LhRunCropS3BPtrs) :
    lhRunCropS3BTabs idx s3b = lhRunCropS3BLive idx s3b * lhRunCropS3BDead idx s3b := by
  dsimp only [lhRunCropS3BTabs, lhRunCropS3BLive, lhRunCropS3BDead]

private noncomputable def lhRunCropS3CLive (idx : Lemma107Idx) (s3c : LhRunCropS3CPtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
  Assn.list s3c.pXSubB (cr.X_sub 1) *
  Assn.list s3c.pYSubB (cr.Y_sub 1) *
  Assn.list s3c.pPcropA (cr.P_crop 0).encode *
  Assn.list s3c.pPcropB (cr.P_crop 1).encode *
  Assn.list s3c.pR0Verts r0Verts

private noncomputable def lhRunCropS3CDead (idx : Lemma107Idx) (s3c : LhRunCropS3CPtrs) : Assn :=
  let cr := letterHandleCropDet idx
  Assn.list s3c.pLensB [(cr.X_sub 1).length, (cr.Y_sub 1).length] *
  Assn.list s3c.pCropLens [(cr.P_crop 0).encode.length, (cr.P_crop 1).encode.length]

private lemma lhRun_crop_s3c_live_dead (idx : Lemma107Idx) (s3c : LhRunCropS3CPtrs) :
    lhRunCropS3CTabs idx s3c = lhRunCropS3CLive idx s3c * lhRunCropS3CDead idx s3c := by
  dsimp only [lhRunCropS3CTabs, lhRunCropS3CLive, lhRunCropS3CDead]
  generalize letterHandleCropDet idx = cr; generalize cr.ring = rc; ac_rfl

private lemma lhRun_crop_scalars_join (idx : Lemma107Idx)
    (s3a : LhRunCropS3APtrs) (s3b : LhRunCropS3BPtrs) (s3c : LhRunCropS3CPtrs) :
    lhRunCropS3AScalars idx s3a * lhRunCropS3BDead idx s3b * lhRunCropS3CDead idx s3c =
    lhRunCropS3C2ScalarTabs idx s3a s3b s3c := by
  dsimp only [lhRunCropS3AScalars, lhRunCropS3BDead, lhRunCropS3CDead, lhRunCropS3C2ScalarTabs]
  generalize letterHandleCropDet idx = cr; generalize cr.ring = rc; ac_rfl

private lemma lhRun_crop_tabs_assemble (idx : Lemma107Idx) (hp : ℕ)
    (s2 : LhRunCropS2Ptrs) (s3a : LhRunCropS3APtrs)
    (s3b : LhRunCropS3BPtrs) (s3c : LhRunCropS3CPtrs) :
    let pt := lhRunCropPtrsOf hp s2 s3a s3b s3c
    Assn.list hp (pt.desc idx) *
      lhRunCropS3ALiveA idx s3a * lhRunCropS3BLive idx s3b *
      lhRunCropS3ALiveB idx s3a * lhRunCropS3CLive idx s3c *
      lhRunCropS3ALiveC idx s3a * lhRunCropS2Live idx s2 =
    lhRunCropTabs idx pt := by
  dsimp only [lhRunCropTabs, lhRunCropPtrsOf, lhRunCropS3ALiveA, lhRunCropS3BLive,
    lhRunCropS3ALiveB, lhRunCropS3CLive, lhRunCropS3ALiveC, lhRunCropS2Live]
  simp only [mul_assoc]

private lemma lhRun_crop_final_reassoc
    (d l2 l3aA l3aB l3aC l3b l3c s1All h2 d2 j2 h3a d3aN d3aS j3a h3b d3b j3b h3c d3c j3c : Assn) :
    (d * l3aA * l3b * l3aB * l3c * l3aC * l2) *
      (s1All * (h2 * d2 * j2) * (h3a * (d3aN * d3aS) * j3a) * (h3b * d3b * j3b) * (h3c * d3c * j3c)) =
    d * s1All * (h2 * (l2 * d2) * j2) *
      (h3a * ((l3aA * l3aB * l3aC) * (d3aN * d3aS)) * j3a) *
      (h3b * (l3b * d3b) * j3b) *
      (h3c * (l3c * d3c) * j3c) := by
  ac_rfl

private lemma lhRun_crop_block_chain (hp hp1 hp2 hp3a hp3b hp3c : ℕ)
    (h1 : hp + 52 ≤ hp1) (h2 : hp1 ≤ hp2) (h3 : hp2 ≤ hp3a)
    (h4 : hp3a ≤ hp3b) (h5 : hp3b ≤ hp3c) :
    Assn.block hp 52 * Assn.block (hp + 52) (hp1 - (hp + 52)) *
      Assn.block hp1 (hp2 - hp1) * Assn.block hp2 (hp3a - hp2) *
      Assn.block hp3a (hp3b - hp3a) * Assn.block hp3b (hp3c - hp3b) =
    Assn.block hp (hp3c - hp) := by
  rw [← Assn.block_add, show 52 + (hp1 - (hp + 52)) = hp1 - hp by wr_omega]
  have e1 : hp1 = hp + (hp1 - hp) := by wr_omega
  conv_lhs => rw [e1, Nat.add_sub_cancel_left]
  rw [← Assn.block_add, show hp1 - hp + (hp2 - (hp + (hp1 - hp))) = hp2 - hp by wr_omega]
  have e2 : hp2 = hp + (hp2 - hp) := by wr_omega
  conv_lhs => rw [e2, Nat.add_sub_cancel_left]
  rw [← Assn.block_add, show hp2 - hp + (hp3a - (hp + (hp2 - hp))) = hp3a - hp by wr_omega]
  have e3 : hp3a = hp + (hp3a - hp) := by wr_omega
  conv_lhs => rw [e3, Nat.add_sub_cancel_left]
  rw [← Assn.block_add, show hp3a - hp + (hp3b - (hp + (hp3a - hp))) = hp3b - hp by wr_omega]
  have e4 : hp3b = hp + (hp3b - hp) := by wr_omega
  conv_lhs => rw [e4, Nat.add_sub_cancel_left]
  rw [← Assn.block_add, show hp3b - hp + (hp3c - (hp + (hp3b - hp))) = hp3c - hp by wr_omega]

private lemma lhRun_crop_pt_fits {idx : Lemma107Idx} {w hp : ℕ}
    {s2 : LhRunCropS2Ptrs} {s3a : LhRunCropS3APtrs}
    {s3b : LhRunCropS3BPtrs} {s3c : LhRunCropS3CPtrs}
    (hpDesc : hp + 52 < 2 ^ w)
    (h2 : s2.Fits idx w) (h3a : s3a.Fits idx w) (h3b : s3b.Fits idx w) (h3c : s3c.Fits idx w) :
    (lhRunCropPtrsOf hp s2 s3a s3b s3c).Fits idx w := by
  dsimp only [LhRunCropS2Ptrs.Fits] at h2
  dsimp only [LhRunCropS3APtrs.Fits] at h3a
  dsimp only [LhRunCropS3BPtrs.Fits] at h3b
  dsimp only [LhRunCropS3CPtrs.Fits] at h3c
  dsimp only [LhRunCropPtrs.Fits, lhRunCropPtrsOf]
  exact ⟨hpDesc, h3a.2.2.1, h3a.2.2.2.1, h3a.2.2.2.2.1, h3a.2.2.2.2.2.1,
    h3b.1, h3b.2.1, h3b.2.2.1, h3b.2.2.2.1, h3b.2.2.2.2.1, h3b.2.2.2.2.2.1,
    h3b.2.2.2.2.2.2.1, h3b.2.2.2.2.2.2.2.1,
    h3a.2.2.2.2.2.2.1, h3a.2.2.2.2.2.2.2.1, h3a.2.2.2.2.2.2.2.2.1, h3a.2.2.2.2.2.2.2.2.2.1,
    h3c.1, h3c.2.1, h3c.2.2.2.1, h3c.2.2.2.2.1, h3c.2.2.2.2.2.1,
    h3a.2.2.2.2.2.2.2.2.2.2.1, h3a.2.2.2.2.2.2.2.2.2.2.2.1, h3a.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.1, h2.1, h2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1⟩

private lemma lhRun_crop_cost_le (cylLen linkLen : ℕ) :
    lhRunCropS1Cost cylLen + lhRunCropS2Cost cylLen + lhRunCropS3ACost cylLen +
      lhRunCropS3BCost cylLen + lhRunCropS3C1Cost cylLen linkLen + lhRunCropS3C2Cost + 200 ≤
    lhRunCropCost cylLen linkLen := by
  dsimp only [lhRunCropS1Cost, lhRunCropS2Cost, lhRunCropS3ACost, lhRunCropS3BCost,
    lhRunCropS3C1Cost, lhRunCropS3C2Cost, lhRunCropCost]
  wr_omega

/-! ## 3. Verification -/

set_option maxHeartbeats 600000 in
public theorem lhRunCrop_meets {w : ℕ} {p : Program}
    {fn stage1 stage2 stage3A stage3B stage3C1 stage3C2 : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCrop stage1 stage2 stage3A stage3B stage3C1 stage3C2))
    (h1 : Meets w p stage1 ((lhRunCropStage1Spec w).withCost fun x _ =>
      lhRunCropS1Cost x.1.idx.cylEnc.length))
    (h2 : Meets w p stage2 ((lhRunCropStage2Spec w).withCost fun x _ =>
      lhRunCropS2Cost x.idx.cylEnc.length))
    (h3A : Meets w p stage3A ((lhRunCropStage3ASpec w).withCost fun x _ =>
      lhRunCropS3ACost x.idx.cylEnc.length))
    (h3B : Meets w p stage3B ((lhRunCropStage3BSpec w).withCost fun x _ =>
      lhRunCropS3BCost x.idx.cylEnc.length))
    (h3C1 : Meets w p stage3C1 ((lhRunCropStage3C1Spec w).withCost fun x _ =>
      lhRunCropS3C1Cost x.idx.cylEnc.length x.idx.linkEnc.length))
    (h3C2 : Meets w p stage3C2 ((lhRunCropStage3C2Spec w).withCost fun _ _ =>
      lhRunCropS3C2Cost)) :
    Meets w p fn ((lhRunCropSpec w).withCost fun x _ =>
      lhRunCropCost x.1.cylEnc.length x.1.linkEnc.length) := by
  sep_enter x with hPre hℓ hpCyl hpLink hSpFit h2cyl
  rcases x with ⟨idx, rem⟩
  dsimp only [lhRunCropSpec, Spec.withCost, lhRunCropSpace, lhRunCropCost] at *
  have hf : LhRunCropFacts idx := lhRunCropFacts_of idx hℓ hPre
  generalize hcylLen : idx.cylEnc.length = cylLen at *
  generalize hlinkLen : idx.linkEnc.length = linkLen at *
  -- Compute pHdr and pS1
  have hpHdr_f : hp + 52 < 2 ^ w := by wr_omega
  have hpS1_f : hp + 71 < 2 ^ w := by wr_omega
  sep_step
  sep_step
  -- Call Stage 1
  let rem1 := 168 * cylLen + 4 * linkLen + 190 + rem
  have hFree1 : 200 * cylLen + 4 * linkLen + 300 + rem = lhRunCropS1Space cylLen + rem1 := by
    dsimp only [lhRunCropS1Space, rem1]; wr_omega
  sep_apply (show Assn.free hp (200 * cylLen + 4 * linkLen + 300 + rem) =
    Assn.free hp (lhRunCropS1Space cylLen + rem1) by rw [hFree1])
  have h1' := lhRun_meets_fix h1 (⟨idx, hf⟩, rem1)
  dsimp only [lhRunCropStage1Spec, Spec.withCost] at h1'
  rw [hcylLen] at h1'
  clear h1
  have hSp1 : hp + lhRunCropS1Space cylLen + rem1 < 2 ^ w := by
    dsimp only [lhRunCropS1Space, rem1]; wr_omega
  sep_step from ()
  clear h1' hSp1
  have hhp1_lo : hp + 86 ≤ hp1 := by assumption
  have hhp1_hi : hp1 ≤ hp + lhRunCropS1Space cylLen := by assumption
  have hS1Fits : s1.Fits idx w := by assumption
  have hBlk1 : Assn.list (hp + 52) (lhRunCropHdrList idx hf pCyl) *
      Assn.list (hp + 71) s1.toList * lhRunCropS1Tabs idx s1 * junk1 ≤
      Assn.block (hp + 52) (hp1 - (hp + 52)) := by assumption
  -- Call Stage 2
  let rem2 := hp + (175 * cylLen + 4 * linkLen + 250) + rem - hp1
  have hFree2 : hp + lhRunCropS1Space cylLen + rem1 - hp1 = lhRunCropS2Space cylLen + rem2 := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space, rem1, rem2]; wr_omega
  sep_apply (show Assn.free hp1 (hp + lhRunCropS1Space cylLen + rem1 - hp1) =
    Assn.free hp1 (lhRunCropS2Space cylLen + rem2) by rw [hFree2])
  have h2' := lhRun_meets_fix h2 ⟨idx, hf, s1, rem2⟩
  dsimp only [lhRunCropStage2Spec, Spec.withCost] at h2'
  rw [hcylLen] at h2'
  clear h2
  have hpHdr_19 : hp + 52 + 19 < 2 ^ w := by wr_omega
  have hpS1_15 : hp + 71 + 15 < 2 ^ w := by wr_omega
  have hSp2 : hp1 + lhRunCropS2Space cylLen + rem2 < 2 ^ w := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space, rem2] at *; wr_omega
  sep_step from ()
  clear h2' hSp2
  have hhp2_lo : hp1 + 9 ≤ hp2 := by assumption
  have hhp2_hi : hp2 ≤ hp1 + lhRunCropS2Space cylLen := by assumption
  have hS2Fits : s2.Fits idx w := by assumption
  have hBlk2 : Assn.list hp1 (s2.toList idx) * lhRunCropS2Tabs idx s2 * junk2 ≤
      Assn.block hp1 (hp2 - hp1) := by assumption
  -- Call Stage 3A
  sep_apply (lhRun_crop_s1_split_map idx s1)
  sep_apply (lhRun_crop_s2_split_s3a idx s2)
  let rem3A := hp + (185 * cylLen + 4 * linkLen + 250) + rem - hp2
  have hFree3A : hp1 + lhRunCropS2Space cylLen + rem2 - hp2 = lhRunCropS3ASpace cylLen + rem3A := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space, lhRunCropS3ASpace, rem2, rem3A] at *; wr_omega
  sep_apply (show Assn.free hp2 (hp1 + lhRunCropS2Space cylLen + rem2 - hp2) =
    Assn.free hp2 (lhRunCropS3ASpace cylLen + rem3A) by rw [hFree3A])
  have h3A' := lhRun_meets_fix h3A ⟨idx, hf, s1, s2, rem3A⟩
  dsimp only [lhRunCropStage3ASpec, Spec.withCost] at h3A'
  rw [hcylLen] at h3A'
  clear h3A
  have hpS2_9 : hp1 + 9 < 2 ^ w := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space] at *; wr_omega
  have hSp3A : hp2 + lhRunCropS3ASpace cylLen + rem3A < 2 ^ w := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space, lhRunCropS3ASpace, rem3A] at *; wr_omega
  sep_step from ()
  clear h3A' hSp3A
  sep_apply (lhRun_crop_s1_split_map idx s1).symm
  sep_apply (lhRun_crop_s2_split_s3a idx s2).symm
  have hhp3a_lo : hp2 + 18 ≤ hp3a := by assumption
  have hhp3a_hi : hp3a ≤ hp2 + lhRunCropS3ASpace cylLen := by assumption
  have hS3AFits : s3a.Fits idx w := by assumption
  have hSideL : side.length = idx.T.map.F := by assumption
  have hSideIff : ∀ z : Fin idx.T.map.F,
      side.getD z.1 0 = 1 ↔ (letterHandleCropDet idx).ring.sideOut_g.getD z.1 0 = 1 := by assumption
  have hvInvL : vInv.length = idx.S.graph.n := by assumption
  have heInvL : eInv.length = idx.S.graph.m := by assumption
  have hvInvOk : ∀ v < idx.S.graph.n, (letterHandleCropDet idx).ring.vMask_g.getD v 0 ≠ 0 →
      vInv.getD v 0 = (letterHandleCropDet idx).ring.keptV.idxOf v := by assumption
  have heInvOk : ∀ e < idx.S.graph.m, (letterHandleCropDet idx).ring.eMask_g.getD e 0 ≠ 0 →
      eInv.getD e 0 = (letterHandleCropDet idx).ring.keptE.idxOf e := by assumption
  have hBlk3A : Assn.list hp2 s3a.toList * lhRunCropS3ATabs idx s3a side vInv eInv * junk3a ≤
      Assn.block hp2 (hp3a - hp2) := by assumption
  -- Call Stage 3B
  sep_apply (lhRun_crop_s1_split_cell idx s1)
  sep_apply (lhRun_crop_s3a_split_s3b idx s3a side vInv eInv)
  let rem3B := hp + (190 * cylLen + 4 * linkLen + 270) + rem - hp3a
  have hFree3B : hp2 + lhRunCropS3ASpace cylLen + rem3A - hp3a = lhRunCropS3BSpace cylLen + rem3B := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space, lhRunCropS3ASpace, lhRunCropS3BSpace,
      rem3A, rem3B] at *; wr_omega
  sep_apply (show Assn.free hp3a (hp2 + lhRunCropS3ASpace cylLen + rem3A - hp3a) =
    Assn.free hp3a (lhRunCropS3BSpace cylLen + rem3B) by rw [hFree3B])
  have h3B' := lhRun_meets_fix h3B ⟨idx, hf, pCyl, s1, s3a, side, rem3B⟩
  dsimp only [lhRunCropStage3BSpec, Spec.withCost] at h3B'
  rw [hcylLen] at h3B'
  clear h3B
  have hpS3A_18 : hp2 + 18 < 2 ^ w := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space, lhRunCropS3ASpace] at *; wr_omega
  have hSp3B : hp3a + lhRunCropS3BSpace cylLen + rem3B < 2 ^ w := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space, lhRunCropS3ASpace, lhRunCropS3BSpace,
      rem3B] at *; wr_omega
  sep_step from ()
  clear h3B' hSp3B
  sep_apply (lhRun_crop_s1_split_cell idx s1).symm
  sep_apply (lhRun_crop_s3a_split_s3b idx s3a side vInv eInv).symm
  have hhp3b_lo : hp3a + 9 ≤ hp3b := by assumption
  have hhp3b_hi : hp3b ≤ hp3a + lhRunCropS3BSpace cylLen := by assumption
  have hS3BFits : s3b.Fits idx w := by assumption
  have hBlk3B : Assn.list hp3a s3b.toList * lhRunCropS3BTabs idx s3b * junk3b ≤
      Assn.block hp3a (hp3b - hp3a) := by assumption
  -- Call Stage 3C1
  sep_apply (lhRun_crop_s2_split_s3c1 idx s2)
  sep_apply (lhRun_crop_s3a_split_s3c1 idx s3a side vInv eInv)
  let rem3C := hp + (190 * cylLen + 2 * linkLen + 260) + rem - hp3b
  have hFree3C : hp3a + lhRunCropS3BSpace cylLen + rem3B - hp3b =
      lhRunCropS3CSpace cylLen linkLen + rem3C := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space, lhRunCropS3ASpace, lhRunCropS3BSpace,
      lhRunCropS3CSpace, rem3B, rem3C] at *; wr_omega
  sep_apply (show Assn.free hp3b (hp3a + lhRunCropS3BSpace cylLen + rem3B - hp3b) =
    Assn.free hp3b (lhRunCropS3CSpace cylLen linkLen + rem3C) by rw [hFree3C])
  have h3C1' := lhRun_meets_fix h3C1 ⟨idx, hf, s2, s3a, vInv, eInv, rem3C⟩
  dsimp only [lhRunCropStage3C1Spec, Spec.withCost] at h3C1'
  rw [hcylLen, hlinkLen] at h3C1'
  clear h3C1
  have hSp3C : hp3b + lhRunCropS3CSpace cylLen linkLen + rem3C < 2 ^ w := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space, lhRunCropS3ASpace, lhRunCropS3BSpace,
      lhRunCropS3CSpace, rem3C] at *; wr_omega
  sep_step from ()
  clear h3C1' hSp3C
  sep_apply (lhRun_crop_s2_split_s3c1 idx s2).symm
  sep_apply (lhRun_crop_s3a_split_s3c1 idx s3a side vInv eInv).symm
  have hhp3c_lo : hp3b + 7 ≤ hp3c := by assumption
  have hhp3c_hi : hp3c ≤ hp3b + lhRunCropS3CSpace cylLen linkLen := by assumption
  have hS3CFits : s3c.Fits idx w := by assumption
  have hBlk3C : Assn.list hp3b s3c.toList * lhRunCropS3CTabs idx s3c * junk3c ≤
      Assn.block hp3b (hp3c - hp3b) := by assumption
  -- Split out scalar arrays and call Stage 3C2
  sep_apply (lhRun_crop_s2_live_dead idx s2)
  sep_apply (lhRun_crop_s3a_live_dead idx s3a side vInv eInv)
  sep_apply (lhRun_crop_s3b_live_dead idx s3b)
  sep_apply (lhRun_crop_s3c_live_dead idx s3c)
  sep_apply (lhRun_crop_scalars_join idx s3a s3b s3c)
  have h3C2' := lhRun_meets_fix h3C2 ⟨idx, hf, pCyl, s2, s3a, s3b, s3c⟩
  dsimp only [lhRunCropStage3C2Spec, Spec.withCost] at h3C2'
  rw [hcylLen] at h3C2'
  clear h3C2
  have hpS3B_9 : hp3a + 9 < 2 ^ w := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space, lhRunCropS3ASpace, lhRunCropS3BSpace] at *; wr_omega
  have hpS3C_7 : hp3b + 7 < 2 ^ w := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space, lhRunCropS3ASpace, lhRunCropS3BSpace,
      lhRunCropS3CSpace] at *; wr_omega
  sep_step from ()
  clear h3C2'
  sep_apply (lhRun_crop_scalars_join idx s3a s3b s3c).symm
  -- Assemble final lhRunCropTabs and junk
  let pt := lhRunCropPtrsOf hp s2 s3a s3b s3c
  sep_apply (lhRun_crop_tabs_assemble idx hp s2 s3a s3b s3c)
  let junk : Assn :=
    (Assn.list (hp + 52) (lhRunCropHdrList idx hf pCyl) *
      Assn.list (hp + 71) s1.toList * lhRunCropS1Tabs idx s1 * junk1) *
    (Assn.list hp1 (s2.toList idx) * lhRunCropS2Dead idx s2 * junk2) *
    (Assn.list hp2 s3a.toList *
      (lhRunCropS3ADeadNoScalars idx s3a side vInv eInv * lhRunCropS3AScalars idx s3a) * junk3a) *
    (Assn.list hp3a s3b.toList * lhRunCropS3BDead idx s3b * junk3b) *
    (Assn.list hp3b s3c.toList * lhRunCropS3CDead idx s3c * junk3c)
  have hjunk_le : lhRunCropTabs idx pt * junk ≤ Assn.block hp (hp3c - hp) := by
    have hDesc : Assn.list hp (pt.desc idx) ≤ Assn.block hp 52 :=
      Assn.list_le_block (by simp [LhRunCropPtrs.desc])
    rw [← lhRun_crop_tabs_assemble idx hp s2 s3a s3b s3c]
    dsimp only [junk]
    rw [lhRun_crop_final_reassoc, ← lhRun_crop_s2_live_dead idx s2,
      ← lhRun_crop_s3a_live_dead idx s3a side vInv eInv,
      ← lhRun_crop_s3b_live_dead idx s3b, ← lhRun_crop_s3c_live_dead idx s3c]
    have hChain := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
      hDesc hBlk1) hBlk2) hBlk3A) hBlk3B) hBlk3C
    rw [lhRun_crop_block_chain hp hp1 hp2 hp3a hp3b hp3c (by wr_omega) (by wr_omega)
      (by wr_omega) (by wr_omega) (by wr_omega)] at hChain
    exact hChain
  have hptFits : pt.Fits idx w := lhRun_crop_pt_fits hpHdr_f hS2Fits hS3AFits hS3BFits hS3CFits
  have hret_hi : hp3c ≤ hp + (200 * cylLen + 4 * linkLen + 300) := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space, lhRunCropS3ASpace, lhRunCropS3BSpace,
      lhRunCropS3CSpace] at *; wr_omega
  have hrem_end : hp3b + lhRunCropS3CSpace cylLen linkLen + rem3C - hp3c =
      hp + (200 * cylLen + 4 * linkLen + 300) + rem - hp3c := by
    dsimp only [lhRunCropS1Space, lhRunCropS2Space, lhRunCropS3ASpace, lhRunCropS3BSpace,
      lhRunCropS3CSpace, rem3C] at *; wr_omega
  have hcost := lhRun_crop_cost_le cylLen linkLen
  dsimp only [lhRunCropCost] at hcost
  rw [hrem_end]
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    Expr.size]
  sep_exists pCyl, pLink, hp, pt, junk
  rw [show junk =
    (Assn.list (hp + 52) (lhRunCropHdrList idx hf pCyl) *
      Assn.list (hp + 71) s1.toList * lhRunCropS1Tabs idx s1 * junk1) *
    (Assn.list hp1 (s2.toList idx) * lhRunCropS2Dead idx s2 * junk2) *
    (Assn.list hp2 s3a.toList *
      (lhRunCropS3ADeadNoScalars idx s3a side vInv eInv * lhRunCropS3AScalars idx s3a) * junk3a) *
    (Assn.list hp3a s3b.toList * lhRunCropS3BDead idx s3b * junk3b) *
    (Assn.list hp3b s3c.toList * lhRunCropS3CDead idx s3c * junk3c) from rfl]
  sep_entail

end MinorDecomp
