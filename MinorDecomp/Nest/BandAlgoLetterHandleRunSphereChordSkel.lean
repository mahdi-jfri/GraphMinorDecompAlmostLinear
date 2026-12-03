/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordSkelMath
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordSkelPrims
public import MinorDecomp.Nest.BandAlgoLetterHandleMod
import WordRAM.Sep.Bridge
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Stage (d), Leaf `lhRunSphChordSkel`: Corners, Offsets, and Flat Edges of the Octagon Prism

Implements and verifies `lhRunSphChordSkel` against the specification
`lhRunSphChordSkelSpec w` with cost `lhRunSphChordSkelCost`
(`MinorDecomp/Nest/BandAlgoLetterHandleRunSphereChordPiecesLeafSpecs.lean`):

1. `lhRunSphChordSkel`: 4-call Word-RAM procedure that packs the 56 descriptor/pointer words into
   `pFlat .. pFlat + 56` (`lhRunSphChordSkelPackBanks`, `lhRunSphChordSkelPackChords`), calls the
   verified cycle-8 builder `lhRing8Lists` (`BandAlgoGlueHandle2.lean`) using
   `pFlat + 56 .. pFlat + 80` for `pIdx24` and `pFlat + 80` as the temporary flat buffer, shifts the
   emitted flat list left by 80 words in place (`lhRunSphChordSkelShift`), and returns
   `pFlat + flatLen + 80` with the trailing 80-word block as `junk`.
2. `lhRunSphChordSkel_meets`: proves `lhRunSphChordSkel` meets `lhRunSphChordSkelSpec w` in time
   `lhRunSphChordSkelCost`.
3. `lhRunSphChordSkelMod` / `lhRunSphChordSkelMod_meets`: deterministic 4-procedure module
   packaging `lhRunSphChordSkel` and its three helpers, calling `"lhRing8Lists"` from
   `bandLetterHandleMod`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Table-Splitting, Fits, Block-Collapse, and Cost Helpers -/

private noncomputable def lhRunSphChordSkelRectRest (G : Graph) (rc : LetterCrossRectDet)
    (pt : LhRunRectPtrs) : Assn :=
  let ops := rc.rectCells.map Cell.ports
  let ovs := rc.rectCells.map Cell.verts
  let oes := rc.rectCells.map Cell.edges
  Assn.list pt.pZl rc.Zl *
  Assn.list pt.pZMask (markListMask G.n rc.Zl) *
  Assn.list pt.pSelAll rc.selAll *
  Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
  Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
  Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRCPF ops.flatten * Assn.list pt.pRCPO (csrListOffs ops) *
  Assn.list pt.pRCVF ovs.flatten * Assn.list pt.pRCVO (csrListOffs ovs) *
  Assn.list pt.pRCEF oes.flatten * Assn.list pt.pRCEO (csrListOffs oes) *
  Assn.list pt.pRVMask rc.rectVMask * Assn.list pt.pREMask rc.rectEMask *
  Assn.list pt.pInX rc.inX * Assn.list pt.pInY rc.inY

private theorem lhRunSphChordSkel_rect_split (G : Graph) (rc : LetterCrossRectDet)
    (pt : LhRunRectPtrs) :
    lhRunRectTabs G rc pt =
      Assn.list pt.pDesc (pt.desc rc) * Assn.list pt.pInR rc.inR * Assn.list pt.pInL rc.inL *
      lhRunSphChordSkelRectRest G rc pt := by
  unfold lhRunRectTabs lhRunSphChordSkelRectRest
  dsimp only
  ac_rfl

private def lhRunSphChordSkelKeepRest (sp : LetterHandleSphereDet)
    (po : LhRunChordBuildPtrs) : Assn :=
  Assn.list po.pLamA (sp.Λ 0) * Assn.list po.pLamB (sp.Λ 1) * Assn.list po.pOmC sp.Ωc *
  Assn.list po.w1.pPhi sp.W1.Φ * Assn.list po.w2.pPhi sp.W2.Φ *
  Assn.list po.w3.pPhi sp.W3.Φ * Assn.list po.w4.pPhi sp.W4.Φ *
  Assn.list po.sA1.pPhi (sp.S1 0).Φ * Assn.list po.sA2.pPhi (sp.S2 0).Φ *
  Assn.list po.sB1.pPhi (sp.S1 1).Φ * Assn.list po.sB2.pPhi (sp.S2 1).Φ

private theorem lhRunSphChordSkel_keep_split (sp : LetterHandleSphereDet)
    (po : LhRunChordBuildPtrs) :
    lhRunChordKeepTabs sp po =
      Assn.list po.pChDesc (po.chDesc sp) *
      Assn.list po.pXbA (sp.Xb 0) * Assn.list po.pXbB (sp.Xb 1) *
      Assn.list po.pYbA (sp.Yb 0) * Assn.list po.pYbB (sp.Yb 1) *
      Assn.list po.pInG1 sp.inG1 * Assn.list po.pInG4 sp.inG4 *
      Assn.list po.pInG3 sp.inG3 * Assn.list po.pInG2 sp.inG2 *
      Assn.list po.w1.pNds sp.W1.nds * Assn.list po.w2.pNds sp.W2.nds *
      Assn.list po.w3.pNds sp.W3.nds * Assn.list po.w4.pNds sp.W4.nds *
      Assn.list po.sA1.pNds (sp.S1 0).nds * Assn.list po.sB1.pNds (sp.S1 1).nds *
      Assn.list po.sA2.pNds (sp.S2 0).nds * Assn.list po.sB2.pNds (sp.S2 1).nds *
      lhRunSphChordSkelKeepRest sp po := by
  unfold lhRunChordKeepTabs lhRunChordTabs lhRunSphChordSkelKeepRest
  ac_rfl

private lemma lhRunSphChordSkel_rect_fits {G : Graph} {rc : LetterCrossRectDet}
    {pt : LhRunRectPtrs} {w : ℕ} (h : pt.Fits G rc w) :
    pt.pDesc + 38 < 2 ^ w ∧ pt.pInR + rc.inR.length < 2 ^ w ∧ pt.pInL + rc.inL.length < 2 ^ w := by
  obtain ⟨hD, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hR, _, hL⟩ := h
  exact ⟨hD, hR, hL⟩

private lemma lhRunSphChordSkel_po_fits {rc : Fin 2 → LetterCrossRectDet}
    {sp : LetterHandleSphereDet} {po : LhRunChordBuildPtrs} {w : ℕ} (h : po.Fits rc sp w) :
    po.pChDesc + 48 < 2 ^ w ∧
    po.pXbA + (sp.Xb 0).length < 2 ^ w ∧ po.pXbB + (sp.Xb 1).length < 2 ^ w ∧
    po.pYbA + (sp.Yb 0).length < 2 ^ w ∧ po.pYbB + (sp.Yb 1).length < 2 ^ w ∧
    po.pInG1 + sp.inG1.length < 2 ^ w ∧ po.pInG2 + sp.inG2.length < 2 ^ w ∧
    po.pInG3 + sp.inG3.length < 2 ^ w ∧ po.pInG4 + sp.inG4.length < 2 ^ w ∧
    po.w1.pNds + sp.W1.nds.length < 2 ^ w ∧ po.w2.pNds + sp.W2.nds.length < 2 ^ w ∧
    po.w3.pNds + sp.W3.nds.length < 2 ^ w ∧ po.w4.pNds + sp.W4.nds.length < 2 ^ w ∧
    po.sA1.pNds + (sp.S1 0).nds.length < 2 ^ w ∧ po.sB1.pNds + (sp.S1 1).nds.length < 2 ^ w ∧
    po.sA2.pNds + (sp.S2 0).nds.length < 2 ^ w ∧ po.sB2.pNds + (sp.S2 1).nds.length < 2 ^ w ∧
    po.pCorners + 16 < 2 ^ w ∧ po.pOffs + 25 < 2 ^ w := by
  obtain ⟨hCh, hXbA, hYbA, _, hXbB, hYbB, _, _, hG1, hG2, hG3, hG4,
    hw1, hw2, hw3, hw4, hsA1, hsA2, hsB1, hsB2, _, hCor, hOff, _⟩ := h
  exact ⟨hCh, hXbA, hXbB, hYbA, hYbB, hG1, hG2, hG3, hG4,
    hw1.2, hw2.2, hw3.2, hw4.2, hsA1.2, hsB1.2, hsA2.2, hsB2.2, hCor, hOff⟩

private lemma block_add_le (a m n : ℕ) :
    Assn.block a m * Assn.block (a + m) n ≤ Assn.block a (m + n) := by
  rw [← Assn.block_add]

private lemma scr80_le_block (a : ℕ) (l0 l1 l2 l3 l4 l5 l6 l7 : List ℕ)
    (h0 : l0.length = 8) (h1 : l1.length = 8) (h2 : l2.length = 8) (h3 : l3.length = 8)
    (h4 : l4.length = 8) (h5 : l5.length = 8) (h6 : l6.length = 8) (h7 : l7.length = 24) :
    Assn.list a l0 * Assn.list (a + 8) l1 * Assn.list (a + 16) l2 * Assn.list (a + 24) l3 *
    Assn.list (a + 32) l4 * Assn.list (a + 40) l5 * Assn.list (a + 48) l6 *
    Assn.list (a + 56) l7 ≤ Assn.block a 80 := by
  have hL : (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7).length = 80 := by
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  have hEq : Assn.list a (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7) =
      Assn.list a l0 * Assn.list (a + 8) l1 * Assn.list (a + 16) l2 * Assn.list (a + 24) l3 *
      Assn.list (a + 32) l4 * Assn.list (a + 40) l5 * Assn.list (a + 48) l6 *
      Assn.list (a + 56) l7 := by
    simp only [Assn.list_append, List.length_append, h0, h1, h2, h3, h4, h5, h6, Nat.add_assoc]
  rw [← hEq]
  exact Assn.list_le_block hL

private lemma flat_junk_le_block (pFlat : ℕ) (flat : List ℕ) :
    Assn.list pFlat flat * Assn.block (pFlat + flat.length) 80 ≤
      Assn.block pFlat (pFlat + flat.length + 80 - pFlat) := by
  rw [show pFlat + flat.length + 80 - pFlat = flat.length + 80 by wr_omega]
  exact le_trans (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl)
    (block_add_le pFlat flat.length 80)

private lemma free_split_skel (pFlat flatLen space : ℕ) (hle : 80 + flatLen ≤ space) :
    Assn.free pFlat space =
      Assn.free pFlat 32 * Assn.free (pFlat + 32) 24 * Assn.free (pFlat + 56) 24 *
      Assn.free (pFlat + 80) flatLen *
      Assn.free (pFlat + flatLen + 80) (pFlat + space - (pFlat + flatLen + 80)) := by
  have h1 : space = 32 + (24 + (24 + (flatLen + (pFlat + space - (pFlat + flatLen + 80))))) := by
    wr_omega
  conv_lhs => rw [h1]
  rw [Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  simp only [mul_assoc]
  have ha1 : pFlat + 32 + 24 = pFlat + 56 := by wr_omega
  have ha2 : pFlat + 32 + 24 + 24 = pFlat + 80 := by wr_omega
  have ha3 : pFlat + 32 + 24 + 24 + flatLen = pFlat + flatLen + 80 := by wr_omega
  rw [ha1, ha2, ha3]

private lemma lhRunSphChordSkel_idx24_len (x : HandleRing8Input) :
    (lhRing8Idx24 x).length = 24 := rfl

private lemma letterHandleCornersDet_len (rc : Fin 2 → LetterCrossRectDet) :
    (letterHandleCornersDet rc).length = 8 := rfl

private lemma lhRunSphChordSkel_corners_pack (rc : Fin 2 → LetterCrossRectDet)
    (pRc0 pRc1 : LhRunRectPtrs) :
    [(pRc0.desc (rc 0)).getD 6 0, (pRc1.desc (rc 1)).getD 5 0,
     (pRc1.desc (rc 1)).getD 8 0, (pRc0.desc (rc 0)).getD 5 0,
     (pRc0.desc (rc 0)).getD 8 0, (pRc1.desc (rc 1)).getD 7 0,
     (pRc1.desc (rc 1)).getD 6 0, (pRc0.desc (rc 0)).getD 7 0] =
      letterHandleCornersDet rc := rfl

private lemma lhRunSphChordSkel_total_cost_le (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (capFlat : ℕ)
    (hBanks : ((lhSpD idx st).Xb 0).length + ((lhSpD idx st).Xb 1).length +
      ((lhSpD idx st).Yb 0).length + ((lhSpD idx st).Yb 1).length ≤ idx.S.graph.n)
    (hGn : 80 ≤ idx.S.graph.n) :
    lhRunSphChordSkelPackBanksCost + lhRunSphChordSkelPackChordsCost +
      lhRing8ListsCost (lhRunSphChordSkelRing8Input idx st capFlat) +
      lhRunSphChordSkelShiftCost (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length +
      500 ≤ lhRunSphChordSkelCost idx st := by
  have hEd := lhRunSphChordSkel_edges_eq idx st capFlat
  unfold lhRunSphChordSkelPackBanksCost lhRunSphChordSkelPackChordsCost
    lhRing8ListsCost lhRing8CornersProcCost lhFindMinMaxCost cropFindIdxCost
    lhRunSphChordSkelShiftCost lhRunSphChordSkelCost
  dsimp only [lhRunSphChordSkelRing8Input] at hEd ⊢
  rw [hEd]
  wr_omega

/-! ## 2. Top-Level Procedure `lhRunSphChordSkel` -/

@[expose] public section

/-- **Stage (d), leaf `lhRunSphChordSkel`:** builds the 16 corners at `pCorners`, the 25 CSR
offsets at `pOffs`, and the flat list of 24 edge interior lists at `pFlat`, using 80 words of
temporary scratch at `pFlat .. pFlat + 80` before shifting the flat list left by 80 words in place.
Returns `pFlat + flatLen + 80`. -/
wram_def lhRunSphChordSkel (packBanksP packChordsP ring8ListsP shiftP : ℕ)
    (pChDesc, pMeta0, pMeta14, pRc0D, pRc1D, pCorners, pOffs, pFlat) {
  u := packBanksP(pMeta0, pMeta14, pRc0D, pRc1D, pFlat)
  u := packChordsP(pChDesc, pFlat + 32)
  flatLen := ring8ListsP(pFlat, pFlat + 8, pFlat + 32, pFlat + 40, pFlat + 48,
    pFlat + 16, pFlat + 24, pFlat + 56, pCorners, pFlat + 80, pOffs)
  u := shiftP(pFlat, flatLen)
  return pFlat + flatLen + 80
}

end

/-! ## 3. Abstract Core Verification `lhRunSphChordSkel_core` -/

private def skelDescAssn (pChDesc pMeta0 pMeta14 pRc0D pRc1D : ℕ)
    (chDesc meta0 meta14 rc0D rc1D : List ℕ) : Assn :=
  Assn.list pChDesc chDesc * Assn.list pMeta0 meta0 * Assn.list pMeta14 meta14 *
  Assn.list pRc0D rc0D * Assn.list pRc1D rc1D

private lemma skelDescAssn_eq (pChDesc pMeta0 pMeta14 pRc0D pRc1D : ℕ)
    (chDesc meta0 meta14 rc0D rc1D : List ℕ) :
    skelDescAssn pChDesc pMeta0 pMeta14 pRc0D pRc1D chDesc meta0 meta14 rc0D rc1D =
      Assn.list pChDesc chDesc * Assn.list pMeta0 meta0 * Assn.list pMeta14 meta14 *
      Assn.list pRc0D rc0D * Assn.list pRc1D rc1D := rfl

private def skelInpDataAssn (inp : Ring8ListsInput) : Assn :=
  Assn.list inp.pXb0 (inp.x.Xb 0) * Assn.list inp.pXb1 (inp.x.Xb 1) *
  Assn.list inp.pYb0 (inp.x.Yb 0) * Assn.list inp.pYb1 (inp.x.Yb 1) *
  Assn.list inp.pW1 inp.x.W1.nds * Assn.list inp.pW2 inp.x.W2.nds *
  Assn.list inp.pW3 inp.x.W3.nds * Assn.list inp.pW4 inp.x.W4.nds *
  Assn.list inp.pS10 (inp.x.S1 0).nds * Assn.list inp.pS11 (inp.x.S1 1).nds *
  Assn.list inp.pS20 (inp.x.S2 0).nds * Assn.list inp.pS21 (inp.x.S2 1).nds *
  Assn.list inp.pIn0 inp.x.inG1 * Assn.list inp.pIn1 (inp.x.rc 1).inL *
  Assn.list inp.pIn2 inp.x.inG4 * Assn.list inp.pIn3 (inp.x.rc 0).inL *
  Assn.list inp.pIn4 inp.x.inG3 * Assn.list inp.pIn5 (inp.x.rc 1).inR *
  Assn.list inp.pIn6 inp.x.inG2 * Assn.list inp.pIn7 (inp.x.rc 0).inR

private lemma skelInpDataAssn_eq (inp : Ring8ListsInput) :
    skelInpDataAssn inp =
      Assn.list inp.pXb0 (inp.x.Xb 0) * Assn.list inp.pXb1 (inp.x.Xb 1) *
      Assn.list inp.pYb0 (inp.x.Yb 0) * Assn.list inp.pYb1 (inp.x.Yb 1) *
      Assn.list inp.pW1 inp.x.W1.nds * Assn.list inp.pW2 inp.x.W2.nds *
      Assn.list inp.pW3 inp.x.W3.nds * Assn.list inp.pW4 inp.x.W4.nds *
      Assn.list inp.pS10 (inp.x.S1 0).nds * Assn.list inp.pS11 (inp.x.S1 1).nds *
      Assn.list inp.pS20 (inp.x.S2 0).nds * Assn.list inp.pS21 (inp.x.S2 1).nds *
      Assn.list inp.pIn0 inp.x.inG1 * Assn.list inp.pIn1 (inp.x.rc 1).inL *
      Assn.list inp.pIn2 inp.x.inG4 * Assn.list inp.pIn3 (inp.x.rc 0).inL *
      Assn.list inp.pIn4 inp.x.inG3 * Assn.list inp.pIn5 (inp.x.rc 1).inR *
      Assn.list inp.pIn6 inp.x.inG2 * Assn.list inp.pIn7 (inp.x.rc 0).inR := rfl

private structure SkelCoreInput where
  inp : Ring8ListsInput
  meta0 : List ℕ
  meta14 : List ℕ
  rc0D : List ℕ
  rc1D : List ℕ
  chDesc : List ℕ
  space : ℕ
  frame : Assn

private def SkelCoreInput.PackEq (c : SkelCoreInput) : Prop :=
  [c.meta14.getD 0 0, c.meta0.getD 0 0, c.meta14.getD 3 0, c.meta0.getD 3 0,
   c.meta14.getD 1 0, c.meta0.getD 1 0, c.meta14.getD 4 0, c.meta0.getD 4 0] =
    [c.inp.pXb0, (c.inp.x.Xb 0).length, c.inp.pXb1, (c.inp.x.Xb 1).length,
     c.inp.pYb0, (c.inp.x.Yb 0).length, c.inp.pYb1, (c.inp.x.Yb 1).length] ∧
  [c.rc0D.getD 6 0, c.rc1D.getD 5 0, c.rc1D.getD 8 0, c.rc0D.getD 5 0,
   c.rc0D.getD 8 0, c.rc1D.getD 7 0, c.rc1D.getD 6 0, c.rc0D.getD 7 0] =
    letterHandleCornersDet c.inp.x.rc ∧
  [c.meta14.getD 7 0, c.rc1D.getD 37 0, c.meta14.getD 10 0, c.rc0D.getD 37 0,
   c.meta14.getD 9 0, c.rc1D.getD 35 0, c.meta14.getD 8 0, c.rc0D.getD 35 0] =
    [c.inp.pIn0, c.inp.pIn1, c.inp.pIn2, c.inp.pIn3,
     c.inp.pIn4, c.inp.pIn5, c.inp.pIn6, c.inp.pIn7] ∧
  [c.meta0.getD 7 0, c.rc1D.getD 12 0, c.meta0.getD 10 0, c.rc0D.getD 12 0,
   c.meta0.getD 9 0, c.rc1D.getD 10 0, c.meta0.getD 8 0, c.rc0D.getD 10 0] =
    [c.inp.x.inG1.length, (c.inp.x.rc 1).inL.length, c.inp.x.inG4.length, (c.inp.x.rc 0).inL.length,
     c.inp.x.inG3.length, (c.inp.x.rc 1).inR.length, c.inp.x.inG2.length,
     (c.inp.x.rc 0).inR.length] ∧
  [c.chDesc.getD 5 0, c.chDesc.getD 11 0, c.chDesc.getD 17 0, c.chDesc.getD 23 0,
   c.chDesc.getD 29 0, c.chDesc.getD 41 0, c.chDesc.getD 35 0, c.chDesc.getD 47 0] =
    [c.inp.pW1, c.inp.pW2, c.inp.pW3, c.inp.pW4,
     c.inp.pS10, c.inp.pS11, c.inp.pS20, c.inp.pS21] ∧
  [c.chDesc.getD 3 0, c.chDesc.getD 9 0, c.chDesc.getD 15 0, c.chDesc.getD 21 0,
   c.chDesc.getD 27 0, c.chDesc.getD 39 0, c.chDesc.getD 33 0, c.chDesc.getD 45 0] =
    [c.inp.x.W1.nds.length, c.inp.x.W2.nds.length, c.inp.x.W3.nds.length, c.inp.x.W4.nds.length,
     (c.inp.x.S1 0).nds.length, (c.inp.x.S1 1).nds.length,
     (c.inp.x.S2 0).nds.length, (c.inp.x.S2 1).nds.length] ∧
  [c.chDesc.getD 2 0, c.chDesc.getD 8 0, c.chDesc.getD 14 0, c.chDesc.getD 20 0,
   c.chDesc.getD 26 0, c.chDesc.getD 38 0, c.chDesc.getD 32 0, c.chDesc.getD 44 0] =
    [c.inp.x.W1.Φ.length, c.inp.x.W2.Φ.length, c.inp.x.W3.Φ.length, c.inp.x.W4.Φ.length,
     (c.inp.x.S1 0).Φ.length, (c.inp.x.S1 1).Φ.length,
     (c.inp.x.S2 0).Φ.length, (c.inp.x.S2 1).Φ.length]

private lemma skel_pack_congr (c : SkelCoreInput) (a : ℕ) (h : c.PackEq) :
    Assn.list a
      [c.meta14.getD 0 0, c.meta0.getD 0 0, c.meta14.getD 3 0, c.meta0.getD 3 0,
       c.meta14.getD 1 0, c.meta0.getD 1 0, c.meta14.getD 4 0, c.meta0.getD 4 0] *
    Assn.list (a + 8)
      [c.rc0D.getD 6 0, c.rc1D.getD 5 0, c.rc1D.getD 8 0, c.rc0D.getD 5 0,
       c.rc0D.getD 8 0, c.rc1D.getD 7 0, c.rc1D.getD 6 0, c.rc0D.getD 7 0] *
    Assn.list (a + 16)
      [c.meta14.getD 7 0, c.rc1D.getD 37 0, c.meta14.getD 10 0, c.rc0D.getD 37 0,
       c.meta14.getD 9 0, c.rc1D.getD 35 0, c.meta14.getD 8 0, c.rc0D.getD 35 0] *
    Assn.list (a + 24)
      [c.meta0.getD 7 0, c.rc1D.getD 12 0, c.meta0.getD 10 0, c.rc0D.getD 12 0,
       c.meta0.getD 9 0, c.rc1D.getD 10 0, c.meta0.getD 8 0, c.rc0D.getD 10 0] *
    Assn.list (a + 32)
      [c.chDesc.getD 5 0, c.chDesc.getD 11 0, c.chDesc.getD 17 0, c.chDesc.getD 23 0,
       c.chDesc.getD 29 0, c.chDesc.getD 41 0, c.chDesc.getD 35 0, c.chDesc.getD 47 0] *
    Assn.list (a + 40)
      [c.chDesc.getD 3 0, c.chDesc.getD 9 0, c.chDesc.getD 15 0, c.chDesc.getD 21 0,
       c.chDesc.getD 27 0, c.chDesc.getD 39 0, c.chDesc.getD 33 0, c.chDesc.getD 45 0] *
    Assn.list (a + 48)
      [c.chDesc.getD 2 0, c.chDesc.getD 8 0, c.chDesc.getD 14 0, c.chDesc.getD 20 0,
       c.chDesc.getD 26 0, c.chDesc.getD 38 0, c.chDesc.getD 32 0, c.chDesc.getD 44 0] =
    Assn.list a
      [c.inp.pXb0, (c.inp.x.Xb 0).length, c.inp.pXb1, (c.inp.x.Xb 1).length,
       c.inp.pYb0, (c.inp.x.Yb 0).length, c.inp.pYb1, (c.inp.x.Yb 1).length] *
    Assn.list (a + 8) (letterHandleCornersDet c.inp.x.rc) *
    Assn.list (a + 16)
      [c.inp.pIn0, c.inp.pIn1, c.inp.pIn2, c.inp.pIn3,
       c.inp.pIn4, c.inp.pIn5, c.inp.pIn6, c.inp.pIn7] *
    Assn.list (a + 24)
      [c.inp.x.inG1.length, (c.inp.x.rc 1).inL.length, c.inp.x.inG4.length, (c.inp.x.rc 0).inL.length,
       c.inp.x.inG3.length, (c.inp.x.rc 1).inR.length, c.inp.x.inG2.length,
       (c.inp.x.rc 0).inR.length] *
    Assn.list (a + 32)
      [c.inp.pW1, c.inp.pW2, c.inp.pW3, c.inp.pW4,
       c.inp.pS10, c.inp.pS11, c.inp.pS20, c.inp.pS21] *
    Assn.list (a + 40)
      [c.inp.x.W1.nds.length, c.inp.x.W2.nds.length, c.inp.x.W3.nds.length, c.inp.x.W4.nds.length,
       (c.inp.x.S1 0).nds.length, (c.inp.x.S1 1).nds.length,
       (c.inp.x.S2 0).nds.length, (c.inp.x.S2 1).nds.length] *
    Assn.list (a + 48)
      [c.inp.x.W1.Φ.length, c.inp.x.W2.Φ.length, c.inp.x.W3.Φ.length, c.inp.x.W4.Φ.length,
       (c.inp.x.S1 0).Φ.length, (c.inp.x.S1 1).Φ.length,
       (c.inp.x.S2 0).Φ.length, (c.inp.x.S2 1).Φ.length] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [h1, h2, h3, h4, h5, h6, h7]

private def SkelCoreInput.Valid (w : ℕ) (c : SkelCoreInput)
    (pChDesc pMeta0 pMeta14 pRc0D pRc1D pCorners pOffs pFlat : ℕ) : Prop :=
  c.meta0.length = 12 ∧ c.meta14.length = 11 ∧
  c.rc0D.length = 38 ∧ c.rc1D.length = 38 ∧ c.chDesc.length = 48 ∧
  c.inp.x.capFlat = (lhRing8Edges c.inp.x).flatten.length ∧
  80 + (lhRing8Edges c.inp.x).flatten.length ≤ c.space ∧
  c.PackEq ∧
  c.inp.x.EndsInBanks ∧
  1 ≤ c.inp.x.W1.nds.length ∧ c.inp.x.W1.Φ.length ≤ c.inp.x.W1.nds.length ∧
  1 ≤ c.inp.x.W2.nds.length ∧ c.inp.x.W2.Φ.length ≤ c.inp.x.W2.nds.length ∧
  1 ≤ c.inp.x.W3.nds.length ∧ c.inp.x.W3.Φ.length ≤ c.inp.x.W3.nds.length ∧
  1 ≤ c.inp.x.W4.nds.length ∧ c.inp.x.W4.Φ.length ≤ c.inp.x.W4.nds.length ∧
  1 ≤ (c.inp.x.S1 0).nds.length ∧ (c.inp.x.S1 0).Φ.length ≤ (c.inp.x.S1 0).nds.length ∧
  1 ≤ (c.inp.x.S1 1).nds.length ∧ (c.inp.x.S1 1).Φ.length ≤ (c.inp.x.S1 1).nds.length ∧
  1 ≤ (c.inp.x.S2 0).nds.length ∧ (c.inp.x.S2 0).Φ.length ≤ (c.inp.x.S2 0).nds.length ∧
  1 ≤ (c.inp.x.S2 1).nds.length ∧ (c.inp.x.S2 1).Φ.length ≤ (c.inp.x.S2 1).nds.length ∧
  pChDesc + 48 < 2 ^ w ∧ pMeta0 + 12 < 2 ^ w ∧ pMeta14 + 11 < 2 ^ w ∧
  pRc0D + 38 < 2 ^ w ∧ pRc1D + 38 < 2 ^ w ∧
  pCorners + 16 < 2 ^ w ∧ pOffs + 25 < 2 ^ w ∧ pFlat + c.space < 2 ^ w ∧ 128 < 2 ^ w ∧
  c.inp.pXb0 + (c.inp.x.Xb 0).length < 2 ^ w ∧ c.inp.pXb1 + (c.inp.x.Xb 1).length < 2 ^ w ∧
  c.inp.pYb0 + (c.inp.x.Yb 0).length < 2 ^ w ∧ c.inp.pYb1 + (c.inp.x.Yb 1).length < 2 ^ w ∧
  c.inp.pW1 + c.inp.x.W1.nds.length < 2 ^ w ∧ c.inp.pW2 + c.inp.x.W2.nds.length < 2 ^ w ∧
  c.inp.pW3 + c.inp.x.W3.nds.length < 2 ^ w ∧ c.inp.pW4 + c.inp.x.W4.nds.length < 2 ^ w ∧
  c.inp.pS10 + (c.inp.x.S1 0).nds.length < 2 ^ w ∧
  c.inp.pS11 + (c.inp.x.S1 1).nds.length < 2 ^ w ∧
  c.inp.pS20 + (c.inp.x.S2 0).nds.length < 2 ^ w ∧
  c.inp.pS21 + (c.inp.x.S2 1).nds.length < 2 ^ w ∧
  c.inp.pIn0 + c.inp.x.inG1.length < 2 ^ w ∧
  c.inp.pIn1 + (c.inp.x.rc 1).inL.length < 2 ^ w ∧
  c.inp.pIn2 + c.inp.x.inG4.length < 2 ^ w ∧
  c.inp.pIn3 + (c.inp.x.rc 0).inL.length < 2 ^ w ∧
  c.inp.pIn4 + c.inp.x.inG3.length < 2 ^ w ∧
  c.inp.pIn5 + (c.inp.x.rc 1).inR.length < 2 ^ w ∧
  c.inp.pIn6 + c.inp.x.inG2.length < 2 ^ w ∧
  c.inp.pIn7 + (c.inp.x.rc 0).inR.length < 2 ^ w

private def skelCoreCost (c : SkelCoreInput) : ℕ :=
  lhRunSphChordSkelPackBanksCost + lhRunSphChordSkelPackChordsCost +
    lhRing8ListsCost c.inp.x + lhRunSphChordSkelShiftCost (lhRing8Edges c.inp.x).flatten.length + 500

private def skelCoreSpec (w : ℕ) : Spec SkelCoreInput where
  pre := fun c args =>
    ⨆ (pChDesc : ℕ) (pMeta0 : ℕ) (pMeta14 : ℕ) (pRc0D : ℕ)
      (pRc1D : ℕ) (pCorners : ℕ) (pOffs : ℕ) (pFlat : ℕ),
      ⌜args = [pChDesc, pMeta0, pMeta14, pRc0D, pRc1D, pCorners, pOffs, pFlat] ∧
        c.Valid w pChDesc pMeta0 pMeta14 pRc0D pRc1D pCorners pOffs pFlat⌝ *
      c.frame *
      skelDescAssn pChDesc pMeta0 pMeta14 pRc0D pRc1D c.chDesc c.meta0 c.meta14 c.rc0D c.rc1D *
      skelInpDataAssn c.inp *
      Assn.free pCorners 16 * Assn.free pOffs 25 * Assn.free pFlat c.space
  post := fun c args ret =>
    ⨆ (pChDesc : ℕ) (pMeta0 : ℕ) (pMeta14 : ℕ) (pRc0D : ℕ)
      (pRc1D : ℕ) (pCorners : ℕ) (pOffs : ℕ) (pFlat : ℕ),
      ⌜args = [pChDesc, pMeta0, pMeta14, pRc0D, pRc1D, pCorners, pOffs, pFlat] ∧
        ret = pFlat + (lhRing8Edges c.inp.x).flatten.length + 80⌝ *
      c.frame *
      skelDescAssn pChDesc pMeta0 pMeta14 pRc0D pRc1D c.chDesc c.meta0 c.meta14 c.rc0D c.rc1D *
      skelInpDataAssn c.inp *
      Assn.list pCorners (lhRing8Corners c.inp.x) *
      Assn.list pOffs (csrListOffs (lhRing8Edges c.inp.x)) *
      Assn.list pFlat (lhRing8Edges c.inp.x).flatten *
      Assn.block (pFlat + (lhRing8Edges c.inp.x).flatten.length) 80 *
      Assn.free (pFlat + (lhRing8Edges c.inp.x).flatten.length + 80)
        (pFlat + c.space - (pFlat + (lhRing8Edges c.inp.x).flatten.length + 80))

set_option maxHeartbeats 1200000 in
attribute [local irreducible] skelDescAssn skelInpDataAssn
  lhRing8Edges lhRing8Corners lhRing8Idx24 lhRing8ListsCost
  HandleRing8Input.EndsInBanks letterHandleCornersDet csrListOffs in
private theorem lhRunSphChordSkel_core {w : ℕ} {p : Program}
    {fn packBanksP packChordsP ring8ListsP shiftP : ℕ}
    (hproc : p.procs[fn]? = some (lhRunSphChordSkel packBanksP packChordsP ring8ListsP shiftP))
    (hpb : Meets w p packBanksP ((lhRunSphChordSkelPackBanksSpec w).withCost fun _ _ =>
      lhRunSphChordSkelPackBanksCost))
    (hpc : Meets w p packChordsP ((lhRunSphChordSkelPackChordsSpec w).withCost fun _ _ =>
      lhRunSphChordSkelPackChordsCost))
    (hr8 : Meets w p ring8ListsP ((lhRing8ListsSpec w).withCost fun inp _ =>
      lhRing8ListsCost inp.x))
    (hsh : Meets w p shiftP ((lhRunSphChordSkelShiftSpec w).withCost fun xs _ =>
      lhRunSphChordSkelShiftCost xs.length)) :
    Meets w p fn ((skelCoreSpec w).withCost fun c _ => skelCoreCost c) := by
  sep_enter c with hValid
  obtain ⟨hlm0, hlm14, hlr0, hlr1, hlch, hCapEq, hSpaceLe, hPack, hEnds,
    hW1n, hW1p, hW2n, hW2p, hW3n, hW3p, hW4n, hW4p,
    hS10n, hS10p, hS11n, hS11p, hS20n, hS20p, hS21n, hS21p,
    hChW, hm0W, hm14W, hr0W, hr1W, hCorW, hOffW, hFlatW, hw128,
    hXb0W, hXb1W, hYb0W, hYb1W, hW1W, hW2W, hW3W, hW4W,
    hS10W, hS11W, hS20W, hS21W, hIn0W, hIn1W, hIn2W, hIn3W,
    hIn4W, hIn5W, hIn6W, hIn7W⟩ := hValid
  wr_set flatLen := (lhRing8Edges c.inp.x).flatten.length
  have hCapLe : flatLen ≤ c.inp.x.capFlat := by rw [hCapEq]
  -- Split free buffer and expose the 5 descriptors for Calls 1 & 2.
  sep_apply (free_split_skel pFlat flatLen c.space hSpaceLe)
  sep_apply (skelDescAssn_eq pChDesc pMeta0 pMeta14 pRc0D pRc1D
    c.chDesc c.meta0 c.meta14 c.rc0D c.rc1D)
  -- Call 1: `lhRunSphChordSkelPackBanks`.
  sep_step from (c.meta0, c.meta14, c.rc0D, c.rc1D)
  -- Call 2: `lhRunSphChordSkelPackChords`.
  sep_step from c.chDesc
  -- Re-fold the 5 descriptors, rewrite packed lists, and expose the 20 data lists for Call 3.
  sep_apply (skelDescAssn_eq pChDesc pMeta0 pMeta14 pRc0D pRc1D
    c.chDesc c.meta0 c.meta14 c.rc0D c.rc1D).symm
  sep_apply (skel_pack_congr c pFlat hPack)
  sep_apply (skelInpDataAssn_eq c.inp)
  -- Call 3: `lhRing8Lists`.
  sep_apply (show Assn.free (pFlat + 80) flatLen = Assn.free (pFlat + 80) c.inp.x.capFlat by
    rw [hCapEq])
  sep_step from c.inp
  have hRetEq : flatLen_1 = flatLen := hflatLen_1
  subst hRetEq
  -- Re-fold the 20 data lists and collapse the 80 scratch words into `Assn.block pFlat 80`.
  sep_apply (skelInpDataAssn_eq c.inp).symm
  have hIdx24Len := lhRunSphChordSkel_idx24_len c.inp.x
  have hCorLen := letterHandleCornersDet_len c.inp.x.rc
  sep_apply (scr80_le_block pFlat _ _ _ _ _ _ _ _ rfl hCorLen rfl rfl rfl rfl rfl hIdx24Len)
  sep_apply (show Assn.list (pFlat + 80)
      ((lhRing8Edges c.inp.x).flatten ++
        List.replicate (c.inp.x.capFlat - (lhRing8Edges c.inp.x).flatten.length) 0) =
      Assn.list (pFlat + 80) (lhRing8Edges c.inp.x).flatten by
    rw [hCapEq, Nat.sub_self, List.replicate_zero, List.append_nil])
  -- Call 4: `lhRunSphChordSkelShift`.
  sep_step from (lhRing8Edges c.inp.x).flatten
  -- Return `pFlat + flatLen + 80`.
  dsimp only [skelCoreCost]
  sep_step

/-! ## 4. Verification Theorem `lhRunSphChordSkel_meets` -/

private lemma lhRunSphChordSkel_heap_eq (G : Graph) (rc : Fin 2 → LetterCrossRectDet)
    (sp : LetterHandleSphereDet) (pRc0 pRc1 : LhRunRectPtrs) (po : LhRunChordBuildPtrs)
    (pMeta0 pMeta14 flatLen : ℕ) :
    let inp : Ring8ListsInput := {
      x := {
        rc := rc
        Xb := sp.Xb
        Yb := sp.Yb
        W1 := sp.W1
        W2 := sp.W2
        W3 := sp.W3
        W4 := sp.W4
        S1 := sp.S1
        S2 := sp.S2
        inG1 := sp.inG1
        inG2 := sp.inG2
        inG3 := sp.inG3
        inG4 := sp.inG4
        capFlat := flatLen
      }
      pXb0 := po.pXbA
      pXb1 := po.pXbB
      pYb0 := po.pYbA
      pYb1 := po.pYbB
      pW1 := po.w1.pNds
      pW2 := po.w2.pNds
      pW3 := po.w3.pNds
      pW4 := po.w4.pNds
      pS10 := po.sA1.pNds
      pS11 := po.sB1.pNds
      pS20 := po.sA2.pNds
      pS21 := po.sB2.pNds
      pIn0 := po.pInG1
      pIn1 := pRc1.pInL
      pIn2 := po.pInG4
      pIn3 := pRc0.pInL
      pIn4 := po.pInG3
      pIn5 := pRc1.pInR
      pIn6 := po.pInG2
      pIn7 := pRc0.pInR
    }
    lhRunRectTabs G (rc 0) pRc0 * lhRunRectTabs G (rc 1) pRc1 *
      lhRunChordKeepTabs sp po *
      Assn.list pMeta0 (lhRunChordMeta0 sp) * Assn.list pMeta14 (lhRunChordMeta14 po) =
    (lhRunSphChordSkelRectRest G (rc 0) pRc0 *
      lhRunSphChordSkelRectRest G (rc 1) pRc1 *
      lhRunSphChordSkelKeepRest sp po) *
    skelDescAssn po.pChDesc pMeta0 pMeta14 pRc0.pDesc pRc1.pDesc
      (po.chDesc sp) (lhRunChordMeta0 sp) (lhRunChordMeta14 po)
      (pRc0.desc (rc 0)) (pRc1.desc (rc 1)) *
    skelInpDataAssn inp := by
  dsimp only
  rw [lhRunSphChordSkel_rect_split, lhRunSphChordSkel_rect_split, lhRunSphChordSkel_keep_split]
  simp only [skelDescAssn, skelInpDataAssn]
  ac_rfl

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet lhRunSphSkelCorners lhRunSphSkelEdges
  lhRunRectTabs lhRunChordKeepTabs lhRunSphChordSkelRectRest lhRunSphChordSkelKeepRest
  skelDescAssn skelInpDataAssn
  LhRunRectPtrs.Fits LhRunChordBuildPtrs.Fits
  Lemma107Pre lhRunStripPost lhRunSphChordSkelSpace lhRunSphChordSkelCost
  lhRing8Edges lhRing8Corners lhRing8Idx24 lhRing8ListsCost
  HandleRing8Input.EndsInBanks letterHandleCornersDet csrListOffs in
/-- **Verification of `lhRunSphChordSkel`:** meets `lhRunSphChordSkelSpec w` in linear time
`lhRunSphChordSkelCost`. -/
public theorem lhRunSphChordSkel_meets {w : ℕ} {p : Program}
    {fn packBanksP packChordsP ring8ListsP shiftP : ℕ}
    (hproc : p.procs[fn]? = some (lhRunSphChordSkel packBanksP packChordsP ring8ListsP shiftP))
    (hpb : Meets w p packBanksP ((lhRunSphChordSkelPackBanksSpec w).withCost fun _ _ =>
      lhRunSphChordSkelPackBanksCost))
    (hpc : Meets w p packChordsP ((lhRunSphChordSkelPackChordsSpec w).withCost fun _ _ =>
      lhRunSphChordSkelPackChordsCost))
    (hr8 : Meets w p ring8ListsP ((lhRing8ListsSpec w).withCost fun inp _ =>
      lhRing8ListsCost inp.x))
    (hsh : Meets w p shiftP ((lhRunSphChordSkelShiftSpec w).withCost fun xs _ =>
      lhRunSphChordSkelShiftCost xs.length)) :
    Meets w p fn ((lhRunSphChordSkelSpec w).withCost fun x _ =>
      lhRunSphChordSkelCost x.idx x.st) := by
  refine (lhRunSphChordSkel_core hproc hpb hpc hr8 hsh).weaken fun y args _ h c _ hpre => ?_
  simp only [Spec.withCost, lhRunSphChordSkelSpec, Assn.iSup_mul, Assn.iSup_apply] at hpre
  obtain ⟨pMeta0, pMeta14, hpre⟩ := hpre
  simp only [mul_assoc] at hpre
  rw [Assn.pure_mul_apply] at hpre
  obtain ⟨⟨hargs, hℓ, hpreIdx, hst, hfRc0, hfRc1, hfPo, hFlatW, hm0W, hm14W, hw128⟩, hheap⟩ := hpre
  wr_set rc := lhRcD y.idx y.st
  wr_set sp := lhSpD y.idx y.st
  wr_set edges := lhRunSphSkelEdges rc sp
  wr_set flatLen := edges.flatten.length
  wr_set space := lhRunSphChordSkelSpace y.idx y.st
  wr_set inp := lhRunSphChordSkelRing8ListsInput y flatLen
  have hF := lhRunSphChordSkelFacts_of y.idx hℓ hpreIdx hst
  have hCorEq : lhRing8Corners inp.x = lhRunSphSkelCorners rc sp :=
    lhRunSphChordSkel_corners_eq y.idx y.st flatLen
  have hEdEq : lhRing8Edges inp.x = edges := lhRunSphChordSkel_edges_eq y.idx y.st flatLen
  have hSpaceLe : 80 + (lhRing8Edges inp.x).flatten.length ≤ space := by
    rw [hEdEq]
    dsimp only [space]
    unfold lhRunSphChordSkelSpace
    exact lhRunSphChordSkel_space_le hF.hGn_ge
  obtain ⟨hr0D, hr0R, hr0L⟩ := lhRunSphChordSkel_rect_fits hfRc0
  obtain ⟨hr1D, hr1R, hr1L⟩ := lhRunSphChordSkel_rect_fits hfRc1
  obtain ⟨hChW, hXbAW, hXbBW, hYbAW, hYbBW, hG1W, hG2W, hG3W, hG4W,
    hw1W, hw2W, hw3W, hw4W, hsA1W, hsB1W, hsA2W, hsB2W, hCorW, hOffW⟩ :=
    lhRunSphChordSkel_po_fits hfPo
  let restAssn : Assn :=
    lhRunSphChordSkelRectRest y.idx.S.graph (rc 0) y.pRc0 *
    lhRunSphChordSkelRectRest y.idx.S.graph (rc 1) y.pRc1 *
    lhRunSphChordSkelKeepRest sp y.po
  let costSmall : ℕ :=
    lhRunSphChordSkelPackBanksCost + lhRunSphChordSkelPackChordsCost +
    lhRing8ListsCost inp.x + lhRunSphChordSkelShiftCost (lhRing8Edges inp.x).flatten.length + 500
  have hCostLe : costSmall ≤ lhRunSphChordSkelCost y.idx y.st := by
    dsimp only [costSmall]
    rw [hEdEq]
    exact lhRunSphChordSkel_total_cost_le y.idx y.st flatLen hF.hBanks_le hF.hGn_ge
  let extraCred : ℤ := (lhRunSphChordSkelCost y.idx y.st : ℤ) - (costSmall : ℤ)
  have hExtraNN : 0 ≤ extraCred := by dsimp only [extraCred]; wr_omega
  let core : SkelCoreInput := {
    inp := inp
    meta0 := lhRunChordMeta0 sp
    meta14 := lhRunChordMeta14 y.po
    rc0D := y.pRc0.desc (rc 0)
    rc1D := y.pRc1.desc (rc 1)
    chDesc := y.po.chDesc sp
    space := space
    frame := restAssn * $ extraCred
  }
  have hCoreCost : skelCoreCost core = costSmall := rfl
  have hCoreValid : core.Valid w y.po.pChDesc pMeta0 pMeta14 y.pRc0.pDesc y.pRc1.pDesc
      y.po.pCorners y.po.pOffs y.po.pFlat := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, hSpaceLe,
      ⟨rfl, lhRunSphChordSkel_corners_pack rc y.pRc0 y.pRc1, rfl, rfl, rfl, rfl, rfl⟩,
      hF.hEnds flatLen,
      hF.hW1_nds, hF.hW1_phi, hF.hW2_nds, hF.hW2_phi,
      hF.hW3_nds, hF.hW3_phi, hF.hW4_nds, hF.hW4_phi,
      hF.hS10_nds, hF.hS10_phi, hF.hS11_nds, hF.hS11_phi,
      hF.hS20_nds, hF.hS20_phi, hF.hS21_nds, hF.hS21_phi,
      hChW, hm0W, hm14W, hr0D, hr1D, hCorW, hOffW, hFlatW, hw128,
      hXbAW, hXbBW, hYbAW, hYbBW, hw1W, hw2W, hw3W, hw4W,
      hsA1W, hsB1W, hsA2W, hsB2W, hG1W, hr1L, hG4W, hr0L, hG3W, hr1R, hG2W, hr0R⟩
    rw [hEdEq]; rfl
  have hHeap :
      lhRunRectTabs y.idx.S.graph (rc 0) y.pRc0 * lhRunRectTabs y.idx.S.graph (rc 1) y.pRc1 *
        lhRunChordKeepTabs sp y.po *
        Assn.list pMeta0 (lhRunChordMeta0 sp) * Assn.list pMeta14 (lhRunChordMeta14 y.po) =
      restAssn *
        skelDescAssn y.po.pChDesc pMeta0 pMeta14 y.pRc0.pDesc y.pRc1.pDesc
          core.chDesc core.meta0 core.meta14 core.rc0D core.rc1D *
        skelInpDataAssn core.inp :=
    lhRunSphChordSkel_heap_eq y.idx.S.graph rc sp y.pRc0 y.pRc1 y.po pMeta0 pMeta14 flatLen
  refine ⟨core, ?_, fun v => ?_⟩
  · simp only [Spec.withCost, skelCoreSpec, Assn.iSup_mul, Assn.iSup_apply]
    refine ⟨y.po.pChDesc, pMeta0, pMeta14, y.pRc0.pDesc, y.pRc1.pDesc,
      y.po.pCorners, y.po.pOffs, y.po.pFlat, ?_⟩
    simp only [mul_assoc]
    rw [Assn.pure_mul_apply]
    refine ⟨⟨hargs, hCoreValid⟩, ?_⟩
    have hPreEq :
        lhRunRectTabs y.idx.S.graph (rc 0) y.pRc0 * lhRunRectTabs y.idx.S.graph (rc 1) y.pRc1 *
          lhRunChordKeepTabs sp y.po *
          Assn.list pMeta0 (lhRunChordMeta0 sp) * Assn.list pMeta14 (lhRunChordMeta14 y.po) *
          Assn.free y.po.pCorners 16 * Assn.free y.po.pOffs 25 * Assn.free y.po.pFlat space *
          $ (lhRunSphChordSkelCost y.idx y.st : ℤ) =
        core.frame *
          skelDescAssn y.po.pChDesc pMeta0 pMeta14 y.pRc0.pDesc y.pRc1.pDesc
            core.chDesc core.meta0 core.meta14 core.rc0D core.rc1D *
          skelInpDataAssn core.inp *
          Assn.free y.po.pCorners 16 * Assn.free y.po.pOffs 25 * Assn.free y.po.pFlat core.space *
          $ (skelCoreCost core : ℤ) := by
      have hCred : ($ (lhRunSphChordSkelCost y.idx y.st : ℤ) : Assn) =
          $ (skelCoreCost core : ℤ) * $ extraCred := by
        rw [hCoreCost]; exact Assn.credits_sub _ _
      rw [hCred, hHeap]
      dsimp only [core]
      ac_rfl
    have hheap' :
        (lhRunRectTabs y.idx.S.graph (rc 0) y.pRc0 * lhRunRectTabs y.idx.S.graph (rc 1) y.pRc1 *
          lhRunChordKeepTabs sp y.po *
          Assn.list pMeta0 (lhRunChordMeta0 sp) * Assn.list pMeta14 (lhRunChordMeta14 y.po) *
          Assn.free y.po.pCorners 16 * Assn.free y.po.pOffs 25 * Assn.free y.po.pFlat space *
          $ (lhRunSphChordSkelCost y.idx y.st : ℤ)) h c := by
      simpa only [mul_assoc] using hheap
    rw [hPreEq] at hheap'
    simpa only [mul_assoc] using hheap'
  · simp only [Spec.withCost, skelCoreSpec, lhRunSphChordSkelSpec]
    refine iSup_le fun a0 => iSup_le fun a1 => iSup_le fun a2 => iSup_le fun a3 =>
      iSup_le fun a4 => iSup_le fun a5 => iSup_le fun a6 => iSup_le fun a7 => ?_
    simp only [mul_assoc]
    rw [Assn.pure_mul_le]
    rintro ⟨hargs', hv⟩
    rw [hargs] at hargs'
    simp only [List.cons.injEq, and_true] at hargs'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hargs'
    rw [hEdEq] at hv ⊢
    rw [hCorEq]
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (le_iSup_of_le pMeta0 (le_iSup_of_le pMeta14
        (le_iSup_of_le (Assn.block (y.po.pFlat + flatLen) 80) le_rfl))) le_rfl)
    have hPostPure :
        args = [y.po.pChDesc, pMeta0, pMeta14, y.pRc0.pDesc, y.pRc1.pDesc,
          y.po.pCorners, y.po.pOffs, y.po.pFlat] ∧
        y.po.pFlat + flatLen ≤ v ∧ v ≤ y.po.pFlat + space ∧
        (Assn.list y.po.pFlat edges.flatten * Assn.block (y.po.pFlat + flatLen) 80 ≤
          Assn.block y.po.pFlat (v - y.po.pFlat)) := by
      refine ⟨hargs, by wr_omega, by rw [hv]; rw [hEdEq] at hSpaceLe; wr_omega, ?_⟩
      rw [hv]
      exact flat_junk_le_block y.po.pFlat edges.flatten
    have hPostHeapEq :
        restAssn *
          skelDescAssn y.po.pChDesc pMeta0 pMeta14 y.pRc0.pDesc y.pRc1.pDesc
            core.chDesc core.meta0 core.meta14 core.rc0D core.rc1D *
          skelInpDataAssn core.inp *
          Assn.list y.po.pCorners (lhRunSphSkelCorners rc sp) *
          Assn.list y.po.pOffs (csrListOffs edges) *
          Assn.list y.po.pFlat edges.flatten *
          Assn.block (y.po.pFlat + flatLen) 80 *
          Assn.free (y.po.pFlat + flatLen + 80) (y.po.pFlat + space - (y.po.pFlat + flatLen + 80)) =
        lhRunRectTabs y.idx.S.graph (rc 0) y.pRc0 * lhRunRectTabs y.idx.S.graph (rc 1) y.pRc1 *
          lhRunChordKeepTabs sp y.po *
          Assn.list pMeta0 (lhRunChordMeta0 sp) * Assn.list pMeta14 (lhRunChordMeta14 y.po) *
          Assn.list y.po.pCorners (lhRunSphSkelCorners rc sp) *
          Assn.list y.po.pOffs (csrListOffs edges) *
          Assn.list y.po.pFlat edges.flatten *
          Assn.block (y.po.pFlat + flatLen) 80 *
          Assn.free v (y.po.pFlat + space - v) := by
      rw [hv, hHeap]
    have hSplit :
        core.frame *
          (skelDescAssn y.po.pChDesc pMeta0 pMeta14 y.pRc0.pDesc y.pRc1.pDesc
            core.chDesc core.meta0 core.meta14 core.rc0D core.rc1D *
          (skelInpDataAssn core.inp *
          (Assn.list y.po.pCorners (lhRunSphSkelCorners rc sp) *
          (Assn.list y.po.pOffs (csrListOffs edges) *
          (Assn.list y.po.pFlat edges.flatten *
          (Assn.block (y.po.pFlat + flatLen) 80 *
          Assn.free (y.po.pFlat + flatLen + 80)
            (y.po.pFlat + core.space - (y.po.pFlat + flatLen + 80)))))))) =
        (lhRunRectTabs y.idx.S.graph (rc 0) y.pRc0 * lhRunRectTabs y.idx.S.graph (rc 1) y.pRc1 *
          lhRunChordKeepTabs sp y.po *
          Assn.list pMeta0 (lhRunChordMeta0 sp) * Assn.list pMeta14 (lhRunChordMeta14 y.po) *
          Assn.list y.po.pCorners (lhRunSphSkelCorners rc sp) *
          Assn.list y.po.pOffs (csrListOffs edges) *
          Assn.list y.po.pFlat edges.flatten *
          Assn.block (y.po.pFlat + flatLen) 80 *
          Assn.free v (y.po.pFlat + space - v)) *
        $ extraCred := by
      rw [← hPostHeapEq]
      dsimp only [core]
      ac_rfl
    rw [hSplit]
    refine Assn.mul_le_mul_of_le ?_ (Assn.credits_le_gc hExtraNN)
    simpa only [mul_assoc] using Assn.le_pure_mul hPostPure le_rfl

/-! ## 5. Deterministic Sub-Module `lhRunSphChordSkelMod` -/

@[expose] public section

/-- Deterministic 4-procedure Word-RAM module packaging `lhRunSphChordSkel` and its three
packing/shift helpers. Its only external callee is `"lhRing8Lists"` (already in `lhGlueMod` of
`bandLetterHandleMod`). -/
def lhRunSphChordSkelMod : Module String :=
  ⟨[("lhRunSphChordSkelPackBanks", fun _ => lhRunSphChordSkelPackBanks),
    ("lhRunSphChordSkelPackChords", fun _ => lhRunSphChordSkelPackChords),
    ("lhRunSphChordSkelShift", fun _ => lhRunSphChordSkelShift),
    ("lhRunSphChordSkel", fun idx => lhRunSphChordSkel
      (idx "lhRunSphChordSkelPackBanks") (idx "lhRunSphChordSkelPackChords")
      (idx "lhRing8Lists") (idx "lhRunSphChordSkelShift"))]⟩

end

/-- Verification of `"lhRing8Lists"` in any placement of `bandLetterHandleMod` (when `1 < 2 ^ w`). -/
public theorem lhRunSphChordSkel_ring8Lists_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hBase : bandLetterHandleMod.Placed p idx) :
    Meets w p (idx "lhRing8Lists") ((lhRing8ListsSpec w).withCost fun inp _ =>
      lhRing8ListsCost inp.x) := by
  have hGL := bandLetterHandleMod_sub_placed hBase (m := lhGlueMod) (by simp [lhFixedMods])
  have hGC := bandLetterHandleMod_sub_placed hBase (m := lcGlueChordsMod) (by simp [lhFixedMods])
  have hBC := bandLetterHandleMod_sub_placed hBase (m := bandCropMod) (by simp [lhFixedMods])
  have hfi := cropFindIdx_meets hw1 (hBC.get (n := "bc.findIdx") (by simp [bandCropMod]; rfl))
  have hmm := lcMinMax_meets (w := w) (hGC.get (n := "lcMinMax") (by simp [lcGlueChordsMod]; rfl))
  have hcr := lcGlueChordsMod_copyRevSlice_meets (w := w) hGC
  have hcs := lcCopySlice_meets (hGC.get (n := "lcCopySlice") (by simp [lcGlueChordsMod]; rfl)) hcr
  have hc3 := lcCopySlice3_meets (hGC.get (n := "lcCopySlice3") (by simp [lcGlueChordsMod]; rfl)) hcs
  have hfm := lhFindMinMax_meets (hGL.get (n := "lhFindMinMax") (by simp [lhGlueMod]; rfl)) hfi hmm
  have hcor := lhRing8CornersProc_meets
    (hGL.get (n := "lhRing8CornersProc") (by simp [lhGlueMod]; rfl)) hfm
  have hinn := lhRing8InnerEdges_meets
    (hGL.get (n := "lhRing8InnerEdges") (by simp [lhGlueMod]; rfl)) hcs
  have hrad := lhRing8RadialEdges_meets
    (hGL.get (n := "lhRing8RadialEdges") (by simp [lhGlueMod]; rfl)) hcs
  have ho03 := lhRing8Outer03_meets
    (hGL.get (n := "lhRing8Outer03") (by simp [lhGlueMod]; rfl)) hc3
  have ho47 := lhRing8Outer47_meets
    (hGL.get (n := "lhRing8Outer47") (by simp [lhGlueMod]; rfl)) hc3
  exact lhRing8Lists_meets
    (hGL.get (n := "lhRing8Lists") (by simp [lhGlueMod]; rfl)) hcor hinn ho03 ho47 hrad

/-- **Module verification of `lhRunSphChordSkelMod`:** in any placement of `lhRunSphChordSkelMod`
whose `"lhRing8Lists"` agrees with a placement of `bandLetterHandleMod`, `"lhRunSphChordSkel"`
meets `lhRunSphChordSkelSpec w` in linear time `lhRunSphChordSkelCost`. -/
public theorem lhRunSphChordSkelMod_meets {w : ℕ} {p : Program} {idx idxBase : String → ℕ}
    (hpl : lhRunSphChordSkelMod.Placed p idx)
    (hBase : bandLetterHandleMod.Placed p idxBase)
    (hExt : idx "lhRing8Lists" = idxBase "lhRing8Lists") :
    Meets w p (idx "lhRunSphChordSkel") ((lhRunSphChordSkelSpec w).withCost fun x _ =>
      lhRunSphChordSkelCost x.idx x.st) := by
  by_cases hw1 : 1 < 2 ^ w
  · have hpb := lhRunSphChordSkelPackBanks_meets (w := w)
      (hpl.get (n := "lhRunSphChordSkelPackBanks") (by simp [lhRunSphChordSkelMod]; rfl))
    have hpc := lhRunSphChordSkelPackChords_meets (w := w)
      (hpl.get (n := "lhRunSphChordSkelPackChords") (by simp [lhRunSphChordSkelMod]; rfl))
    have hsh := lhRunSphChordSkelShift_meets (w := w)
      (hpl.get (n := "lhRunSphChordSkelShift") (by simp [lhRunSphChordSkelMod]; rfl))
    have hr8 : Meets w p (idx "lhRing8Lists") ((lhRing8ListsSpec w).withCost fun inp _ =>
        lhRing8ListsCost inp.x) := by
      rw [hExt]; exact lhRunSphChordSkel_ring8Lists_meets hw1 hBase
    exact lhRunSphChordSkel_meets
      (hpl.get (n := "lhRunSphChordSkel") (by simp [lhRunSphChordSkelMod]; rfl))
      hpb hpc hr8 hsh
  · have hproc := hpl.get (n := "lhRunSphChordSkel") (by simp [lhRunSphChordSkelMod]; rfl)
    sep_enter x with _ _ _ _ _ _ _ _ _ hw128
    wr_omega

end MinorDecomp
