/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropS2
public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropPeel
import MinorDecomp.Nest.BandAlgoSepPack
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Assembly Part 3A1: Peel Band (`BandAlgoLetterHandleRunCropS3A1`)

First half of Stage 3A: allocates buffers from `q0 := hp2 + 18`, splits part 1 of `pCyl` for `G`,
calls `lhRunCropPeelBand`, packages the 15 completed live tables into `lhRunCropS3A1MidTabs` and
their dead/padding tails into `junk3a1`, and leaves the 5 handoff buffers (`pCycA3`, `pKeptF`,
`pOTN`, `pOutLb`, `pOutHdr`) ready for `lhRunCropStage3A2`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Live pointers produced by Stage 3A (18 tables). -/
structure LhRunCropS3APtrs where
  pSideOut : ℕ
  pOTN : ℕ
  pOutT0 : ℕ
  pOutT1 : ℕ
  pOutT2 : ℕ
  pOutLb : ℕ
  pSgG : ℕ
  pSgSites : ℕ
  pXSubA : ℕ
  pYSubA : ℕ
  pMCI0 : ℕ
  pKeptV : ℕ
  pKeptE : ℕ
  pVInv : ℕ
  pEInv : ℕ
  pMeta : ℕ
  pOutHdr : ℕ
  pLensA : ℕ

/-- Deterministic buffer layout of Stage 3A starting at `q0 := hp2 + 18`. -/
def lhRunCropS3APtrsAt (q0 FT gLen n m : ℕ) : LhRunCropS3APtrs :=
  let q1 := q0 + 10 * FT + gLen
  { pSideOut := q0 + FT, pOTN := q0 + 4 * FT + gLen,
    pOutT0 := q0 + 5 * FT + gLen, pOutT1 := q0 + 6 * FT + gLen,
    pOutT2 := q0 + 7 * FT + gLen, pOutLb := q0 + 9 * FT + gLen,
    pSgG := q1 + 2 * n + 2 * m, pSgSites := q1 + 2 * n + 4 * m + 2,
    pXSubA := q1 + 2 * n + 4 * m + 2 + 2 * gLen,
    pYSubA := q1 + 2 * n + 4 * m + 2 + 3 * gLen,
    pMCI0 := q1 + 2 * n + 4 * m + 4 + 4 * gLen,
    pKeptV := q1, pKeptE := q1 + 2 * n,
    pVInv := q1 + n, pEInv := q1 + 2 * n + m,
    pMeta := q1 + 3 * n + 4 * m + 4 + 4 * gLen,
    pOutHdr := q1 + 3 * n + 4 * m + 8 + 4 * gLen,
    pLensA := q1 + 2 * n + 4 * m + 2 + 4 * gLen }

/-- The 18-word handoff list written at `pS3A := hp2`. -/
def LhRunCropS3APtrs.toList (s : LhRunCropS3APtrs) : List ℕ :=
  [s.pSideOut, s.pOTN, s.pOutT0, s.pOutT1, s.pOutT2, s.pOutLb,
   s.pSgG, s.pSgSites, s.pXSubA, s.pYSubA, s.pMCI0, s.pKeptV,
   s.pKeptE, s.pVInv, s.pEInv, s.pMeta, s.pOutHdr, s.pLensA]

/-- Word-fit conditions for `LhRunCropS3APtrs`. -/
def LhRunCropS3APtrs.Fits (s : LhRunCropS3APtrs) (idx : Lemma107Idx) (w : ℕ) : Prop :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let FT := idx.T.map.F
  let n := idx.S.graph.n
  let m := idx.S.graph.m
  s.pSideOut + FT < 2 ^ w ∧ s.pOTN + FT < 2 ^ w ∧
  s.pOutT0 + rc.M_out.F < 2 ^ w ∧ s.pOutT1 + rc.M_out.F < 2 ^ w ∧
  s.pOutT2 + rc.M_out.F < 2 ^ w ∧ s.pOutLb + rc.M_out.F < 2 ^ w ∧
  s.pSgG + rc.S_g.graph.encode.length < 2 ^ w ∧ s.pSgSites + rc.S_g.sites.length < 2 ^ w ∧
  s.pXSubA + (cr.X_sub 0).length < 2 ^ w ∧ s.pYSubA + (cr.Y_sub 0).length < 2 ^ w ∧
  s.pMCI0 + rc.mCI0.length < 2 ^ w ∧ s.pKeptV + rc.keptV.length < 2 ^ w ∧
  s.pKeptE + rc.keptE.length < 2 ^ w ∧
  s.pVInv + n < 2 ^ w ∧ s.pEInv + m < 2 ^ w ∧
  s.pMeta + 4 < 2 ^ w ∧ s.pOutHdr + 2 < 2 ^ w ∧ s.pLensA + 2 < 2 ^ w

/-- The 15 live tables already completed by Stage 3A1 (excluding `pOTN`, `pOutLb`, `pOutHdr`). -/
noncomputable def lhRunCropS3A1MidTabs (idx : Lemma107Idx) (s : LhRunCropS3APtrs)
    (side vInv eInv : List ℕ) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  Assn.list s.pSideOut side *
  Assn.list s.pOutT0 (mapT0Table rc.M_out.toMap) *
  Assn.list s.pOutT1 (mapT1Table rc.M_out.toMap) *
  Assn.list s.pOutT2 (mapT2Table rc.M_out.toMap) *
  Assn.list s.pSgG rc.S_g.graph.encode *
  Assn.list s.pSgSites rc.S_g.sites *
  Assn.list s.pXSubA (cr.X_sub 0) *
  Assn.list s.pYSubA (cr.Y_sub 0) *
  Assn.list s.pMCI0 rc.mCI0 *
  Assn.list s.pKeptV rc.keptV *
  Assn.list s.pKeptE rc.keptE *
  Assn.list s.pVInv vInv *
  Assn.list s.pEInv eInv *
  Assn.list s.pMeta [rc.M_out.F, rc.keptV.length, rc.keptE.length, 2 + 2 * rc.keptE.length] *
  Assn.list s.pLensA [(cr.X_sub 0).length, (cr.Y_sub 0).length]

/-- All 18 live tables produced by full Stage 3A (exact, unpadded). -/
noncomputable def lhRunCropS3ATabs (idx : Lemma107Idx) (s : LhRunCropS3APtrs)
    (side vInv eInv : List ℕ) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  lhRunCropS3A1MidTabs idx s side vInv eInv *
  Assn.list s.pOTN (oldToNewTable idx.T.map.toMap side) *
  Assn.list s.pOutLb (nodeMapLabEnc rc.M_out) *
  Assn.list s.pOutHdr [rc.outer_out, rc.hole_out]

/-- The 5 Stage 1 map tables read by Stage 3A (left unchanged). -/
def lhRunCropS3AMapTabs (idx : Lemma107Idx) (s1 : LhRunCropS1Ptrs) : Assn :=
  Assn.list s1.pLbt (tab idx.T.map.F idx.T.map.labN) *
  Assn.list s1.pT0 (mapT0Table idx.T.map.toMap) *
  Assn.list s1.pT1 (mapT1Table idx.T.map.toMap) *
  Assn.list s1.pT2 (mapT2Table idx.T.map.toMap) *
  Assn.list s1.pLabT (nodeMapLabTable idx.T.map)

/-- The 6 Stage 2 tables read by Stage 3A (left unchanged). -/
noncomputable def lhRunCropS3AS2Tabs (idx : Lemma107Idx) (s2 : LhRunCropS2Ptrs) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  Assn.list s2.pPts ((List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0) *
  Assn.list s2.pGamG rc.Γ_gFlags *
  Assn.list s2.pOmG rc.Ω_g *
  Assn.list s2.pVMask rc.vMask_g *
  Assn.list s2.pEMask rc.eMask_g *
  Assn.list s2.pMCI0Old rc.mCI0Old

/-- Pure postconditions of Stage 3A1 needed by Stage 3A2 and later stages. -/
def LhRunCropS3A1Pure (idx : Lemma107Idx) (side cycA vInv eInv : List ℕ) : Prop :=
  let rc := (letterHandleCropDet idx).ring
  let FT := idx.T.map.F
  let n := idx.S.graph.n
  let m := idx.S.graph.m
  let keptF := keptFlagsBySide idx.T.map.toMap rc.sideOut_g
  rc.M_out.F ≤ FT ∧
  side.length = FT ∧
  (∀ z : Fin FT, side.getD z.1 0 = 1 ↔ rc.sideOut_g.getD z.1 0 = 1) ∧
  cycA.length = rc.Ω_g.length ∧ 0 < cycA.length ∧ cycA.getD 0 0 < FT ∧
  (oldToNewTable idx.T.map.toMap rc.sideOut_g).getD idx.T.outerFlag.1 0 = rc.outer_out ∧
  (oldToNewTable idx.T.map.toMap rc.sideOut_g).getD
    ((mapT2Table idx.T.map.toMap).getD (cycA.getD 0 0) 0) 0 = rc.hole_out ∧
  keptF.length = rc.M_out.F ∧
  nodeMapLabEnc rc.M_out = (keptF.map Fin.val).map (fun z => (tab FT idx.T.map.labN).getD z 0) ∧
  vInv.length = n ∧ eInv.length = m ∧
  (∀ v < n, rc.vMask_g.getD v 0 ≠ 0 → vInv.getD v 0 = rc.keptV.idxOf v) ∧
  (∀ e < m, rc.eMask_g.getD e 0 ≠ 0 → eInv.getD e 0 = rc.keptE.idxOf e)

/-- Input bundle for Stage 3A. -/
structure LhRunCropStage3AIn where
  idx : Lemma107Idx
  facts : LhRunCropFacts idx
  s1 : LhRunCropS1Ptrs
  s2 : LhRunCropS2Ptrs
  rem : ℕ

/-- Scratch space budget for Stage 3A (including the 18-word handoff array at `hp2`). -/
def lhRunCropS3ASpace (cylLen : ℕ) : ℕ := 15 * cylLen + 50

/-- Buffer space used by Stage 3A1 from `q0 := hp2 + 18`. -/
noncomputable def lhRunCropS3A1Used (idx : Lemma107Idx) : ℕ :=
  10 * idx.T.map.F + 3 * idx.S.graph.n + 4 * idx.S.graph.m +
    5 * (letterHandleCropDet idx).ring.Ω_g.length + 10

/-- Cost budget for Stage 3A1. -/
def lhRunCropS3A1Cost (cylLen : ℕ) : ℕ := 2800 * cylLen + 2500

/-- Cost budget for Stage 3A2. -/
def lhRunCropS3A2Cost (cylLen : ℕ) : ℕ := 250 * cylLen + 400

/-- Cost budget for full Stage 3A. -/
def lhRunCropS3ACost (cylLen : ℕ) : ℕ := 3200 * cylLen + 3200

/-- Stage 3A1: runs `lhRunCropPeelBand` on buffers starting at `q0 := hp2 + 18`, returning `fOut`. -/
wram_def lhRunCropStage3A1 (peelBand : ℕ) (pCyl, r, pHdr, pS1, pS2, q0) {
  n := mem[pHdr + 3]
  m := mem[pHdr + 4]
  pG := mem[pHdr + 5]
  FT := mem[pHdr + 10]
  outerFlag := mem[pHdr + 11]
  pT0 := mem[pS1 + 1]
  pT1 := mem[pS1 + 2]
  pT2 := mem[pS1 + 3]
  pLabT := mem[pS1 + 4]
  gLen := mem[pS2 + 0]
  pPts := mem[pS2 + 3]
  pGamG := mem[pS2 + 4]
  pOmG := mem[pS2 + 5]
  pVMask := mem[pS2 + 6]
  pEMask := mem[pS2 + 7]
  pMCI0Old := mem[pS2 + 8]
  pOnC3 := q0
  pTank3 := pOnC3 + FT
  pCycA3 := pTank3 + 2 * FT
  pKeptF := pCycA3 + gLen
  pOTN := pKeptF + FT
  pOutT0 := pOTN + FT
  pOutT1 := pOutT0 + FT
  pOutT2 := pOutT1 + FT
  pOutLbTmp := pOutT2 + FT
  pOutLb := pOutLbTmp + FT
  pKeptV := pOutLb + FT
  pVInv := pKeptV + n
  pKeptE := pVInv + n
  pEInv := pKeptE + m
  pSgG := pEInv + m
  pSgSites := pSgG + 2 + 2 * m
  pRot2 := pSgSites + gLen
  pXSubA := pRot2 + gLen
  pYSubA := pXSubA + gLen
  pLensA := pYSubA + gLen
  pMCI0 := pLensA + 2
  pMeta := pMCI0 + n
  fOut := peelBand(r, n, m, FT, outerFlag, gLen, pPts,
    pT0, pT1, pT2, pLabT, pGamG,
    pOnC3, pTank3, pCycA3, pKeptF, pOTN, pOutT0, pOutT1, pOutT2, pOutLbTmp,
    pG, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pSgG,
    pOmG, pSgSites, pRot2, pXSubA, pYSubA, pLensA, pMCI0Old, pMCI0, pMeta)
  return fOut
}

/-- Specification of `lhRunCropStage3A1`. -/
noncomputable def lhRunCropStage3A1Spec (w : ℕ) : Spec LhRunCropStage3AIn where
  pre := fun x args =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    ⨆ (pCyl : ℕ) (pHdr : ℕ) (pS1 : ℕ) (pS2 : ℕ) (q0 : ℕ),
      ⌜args = [pCyl, idx.r, pHdr, pS1, pS2, q0] ∧
        x.s1.Fits idx w ∧ x.s2.Fits idx w ∧
        pCyl + cylLen < 2 ^ w ∧
        pHdr + 19 < 2 ^ w ∧
        pS1 + 15 < 2 ^ w ∧
        pS2 + 9 < 2 ^ w ∧
        q0 + (lhRunCropS3ASpace cylLen - 18) + x.rem < 2 ^ w ∧
        2 * cylLen + 100 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pS1 x.s1.toList *
      Assn.list pS2 (x.s2.toList idx) *
      Assn.list x.s1.pT0 (mapT0Table idx.T.map.toMap) *
      Assn.list x.s1.pT1 (mapT1Table idx.T.map.toMap) *
      Assn.list x.s1.pT2 (mapT2Table idx.T.map.toMap) *
      Assn.list x.s1.pLabT (nodeMapLabTable idx.T.map) *
      lhRunCropS3AS2Tabs idx x.s2 *
      Assn.free q0 ((lhRunCropS3ASpace cylLen - 18) + x.rem)
  post := fun x args ret =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    let rc := (letterHandleCropDet idx).ring
    let FT := idx.T.map.F
    let n := idx.S.graph.n
    let m := idx.S.graph.m
    let gLen := rc.Ω_g.length
    let keptF := keptFlagsBySide idx.T.map.toMap rc.sideOut_g
    let used := lhRunCropS3A1Used idx
    ⨆ (pCyl : ℕ) (pHdr : ℕ) (pS1 : ℕ) (pS2 : ℕ) (q0 : ℕ)
      (side : List ℕ) (cycA : List ℕ) (vInv : List ℕ) (eInv : List ℕ) (junk3a1 : Assn),
      let s3a := lhRunCropS3APtrsAt q0 FT gLen n m
      ⌜args = [pCyl, idx.r, pHdr, pS1, pS2, q0] ∧
        ret = rc.M_out.F ∧
        used ≤ lhRunCropS3ASpace cylLen - 18 ∧
        s3a.Fits idx w ∧
        LhRunCropS3A1Pure idx side cycA vInv eInv ∧
        (lhRunCropS3A1MidTabs idx s3a side vInv eInv *
         Assn.block (q0 + 3 * FT) gLen *
         Assn.block (q0 + 3 * FT + gLen) FT *
         Assn.list s3a.pOTN (oldToNewTable idx.T.map.toMap side) *
         Assn.block s3a.pOutLb FT *
         Assn.block s3a.pOutHdr 2 *
         junk3a1 ≤ Assn.block q0 used)⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pS1 x.s1.toList *
      Assn.list pS2 (x.s2.toList idx) *
      Assn.list x.s1.pT0 (mapT0Table idx.T.map.toMap) *
      Assn.list x.s1.pT1 (mapT1Table idx.T.map.toMap) *
      Assn.list x.s1.pT2 (mapT2Table idx.T.map.toMap) *
      Assn.list x.s1.pLabT (nodeMapLabTable idx.T.map) *
      lhRunCropS3AS2Tabs idx x.s2 *
      lhRunCropS3A1MidTabs idx s3a side vInv eInv *
      Assn.list (q0 + 3 * FT) cycA *
      Assn.list (q0 + 3 * FT + gLen) (keptF.map Fin.val) *
      Assn.free (q0 + 3 * FT + gLen + rc.M_out.F) (FT - rc.M_out.F) *
      Assn.list s3a.pOTN (oldToNewTable idx.T.map.toMap side) *
      Assn.free s3a.pOutLb FT *
      Assn.free s3a.pOutHdr 2 *
      junk3a1 *
      Assn.free (q0 + used) ((lhRunCropS3ASpace cylLen - 18) + x.rem - used)

end

/-! ### Top-level split, block, and fit helpers for Stage 3A1 -/

public lemma lhRun_s3a_graph_encode_len (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  have hfm : ∀ es : List (ℕ × ℕ), (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
    intro es; induction es with
    | nil => rfl
    | cons _ _ ih => simp [ih]; wr_omega
  unfold Graph.encode encPairs Graph.m
  simp only [List.length_cons, hfm]; wr_omega

private lemma lhRun_s3a1_pad_le_block (p len k : ℕ) (xs : List ℕ)
    (hxs : xs.length = k) (hk : k ≤ len) :
    Assn.list p xs * Assn.free (p + k) (len - k) ≤ Assn.block p len := by
  calc _ ≤ Assn.block p k * Assn.block (p + k) (len - k) :=
        mul_le_mul' (Assn.list_le_block hxs) (Assn.free_le_block _ _)
    _ = Assn.block p len := by rw [← Assn.block_add, Nat.add_sub_cancel' hk]

public lemma lhRun_s2_get0 (s2 : LhRunCropS2Ptrs) (idx : Lemma107Idx) (h : 0 < (s2.toList idx).length) :
    (s2.toList idx)[0]'h = (letterHandleCropDet idx).ring.Ω_g.length := by
  unfold LhRunCropS2Ptrs.toList; rfl

public lemma lhRun_s2_get3 (s2 : LhRunCropS2Ptrs) (idx : Lemma107Idx) (h : 3 < (s2.toList idx).length) :
    (s2.toList idx)[3]'h = s2.pPts := by unfold LhRunCropS2Ptrs.toList; rfl

public lemma lhRun_s2_get4 (s2 : LhRunCropS2Ptrs) (idx : Lemma107Idx) (h : 4 < (s2.toList idx).length) :
    (s2.toList idx)[4]'h = s2.pGamG := by unfold LhRunCropS2Ptrs.toList; rfl

public lemma lhRun_s2_get5 (s2 : LhRunCropS2Ptrs) (idx : Lemma107Idx) (h : 5 < (s2.toList idx).length) :
    (s2.toList idx)[5]'h = s2.pOmG := by unfold LhRunCropS2Ptrs.toList; rfl

public lemma lhRun_s2_get6 (s2 : LhRunCropS2Ptrs) (idx : Lemma107Idx) (h : 6 < (s2.toList idx).length) :
    (s2.toList idx)[6]'h = s2.pVMask := by unfold LhRunCropS2Ptrs.toList; rfl

public lemma lhRun_s2_get7 (s2 : LhRunCropS2Ptrs) (idx : Lemma107Idx) (h : 7 < (s2.toList idx).length) :
    (s2.toList idx)[7]'h = s2.pEMask := by unfold LhRunCropS2Ptrs.toList; rfl

public lemma lhRun_s2_get8 (s2 : LhRunCropS2Ptrs) (idx : Lemma107Idx) (h : 8 < (s2.toList idx).length) :
    (s2.toList idx)[8]'h = s2.pMCI0Old := by unfold LhRunCropS2Ptrs.toList; rfl

private lemma lhRun_s3a1_free_A (q0 FT gLen : ℕ) :
    Assn.free q0 (10 * FT + gLen) =
      Assn.free q0 FT * Assn.free (q0 + FT) (FT + FT) *
      Assn.free (q0 + 3 * FT) gLen * Assn.free (q0 + 3 * FT + gLen) FT *
      Assn.free (q0 + 4 * FT + gLen) FT * Assn.free (q0 + 5 * FT + gLen) FT *
      Assn.free (q0 + 6 * FT + gLen) FT * Assn.free (q0 + 7 * FT + gLen) FT *
      Assn.free (q0 + 8 * FT + gLen) FT * Assn.free (q0 + 9 * FT + gLen) FT := by
  rw [show 10 * FT + gLen = FT + ((FT + FT) + (gLen + (FT + (FT + (FT + (FT + (FT + (FT + FT)))))))) by wr_omega]
  simp only [lhRun_free_split_add]
  have e1 : q0 + FT + (FT + FT) = q0 + 3 * FT := by wr_omega
  have e2 : q0 + 3 * FT + gLen + FT = q0 + 4 * FT + gLen := by wr_omega
  have e3 : q0 + 4 * FT + gLen + FT = q0 + 5 * FT + gLen := by wr_omega
  have e4 : q0 + 5 * FT + gLen + FT = q0 + 6 * FT + gLen := by wr_omega
  have e5 : q0 + 6 * FT + gLen + FT = q0 + 7 * FT + gLen := by wr_omega
  have e6 : q0 + 7 * FT + gLen + FT = q0 + 8 * FT + gLen := by wr_omega
  have e7 : q0 + 8 * FT + gLen + FT = q0 + 9 * FT + gLen := by wr_omega
  simp only [e1, e2, e3, e4, e5, e6, e7, mul_assoc]

private lemma lhRun_s3a1_free_B (q1 n m gLen : ℕ) :
    Assn.free q1 (3 * n + 4 * m + 4 * gLen + 10) =
      Assn.free q1 n * Assn.free (q1 + n) n *
      Assn.free (q1 + 2 * n) m * Assn.free (q1 + 2 * n + m) m *
      Assn.free (q1 + 2 * n + 2 * m) (2 + 2 * m) *
      Assn.free (q1 + 2 * n + 4 * m + 2) gLen *
      Assn.free (q1 + 2 * n + 4 * m + 2 + gLen) gLen *
      Assn.free (q1 + 2 * n + 4 * m + 2 + 2 * gLen) gLen *
      Assn.free (q1 + 2 * n + 4 * m + 2 + 3 * gLen) gLen *
      Assn.free (q1 + 2 * n + 4 * m + 2 + 4 * gLen) 2 *
      Assn.free (q1 + 2 * n + 4 * m + 4 + 4 * gLen) n *
      Assn.free (q1 + 3 * n + 4 * m + 4 + 4 * gLen) 4 *
      Assn.free (q1 + 3 * n + 4 * m + 8 + 4 * gLen) 2 := by
  rw [show 3 * n + 4 * m + 4 * gLen + 10 =
      n + (n + (m + (m + ((2 + 2 * m) + (gLen + (gLen + (gLen + (gLen + (2 + (n + (4 + 2))))))))))) by wr_omega]
  simp only [lhRun_free_split_add]
  have e1 : q1 + n + n = q1 + 2 * n := by wr_omega
  have e2 : q1 + 2 * n + m + m = q1 + 2 * n + 2 * m := by wr_omega
  have e3 : q1 + 2 * n + 2 * m + (2 + 2 * m) = q1 + 2 * n + 4 * m + 2 := by wr_omega
  have e4 : q1 + 2 * n + 4 * m + 2 + gLen + gLen = q1 + 2 * n + 4 * m + 2 + 2 * gLen := by wr_omega
  have e5 : q1 + 2 * n + 4 * m + 2 + 2 * gLen + gLen = q1 + 2 * n + 4 * m + 2 + 3 * gLen := by wr_omega
  have e6 : q1 + 2 * n + 4 * m + 2 + 3 * gLen + gLen = q1 + 2 * n + 4 * m + 2 + 4 * gLen := by wr_omega
  have e7 : q1 + 2 * n + 4 * m + 2 + 4 * gLen + 2 = q1 + 2 * n + 4 * m + 4 + 4 * gLen := by wr_omega
  have e8 : q1 + 2 * n + 4 * m + 4 + 4 * gLen + n = q1 + 3 * n + 4 * m + 4 + 4 * gLen := by wr_omega
  have e9 : q1 + 3 * n + 4 * m + 4 + 4 * gLen + 4 = q1 + 3 * n + 4 * m + 8 + 4 * gLen := by wr_omega
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, mul_assoc]

private lemma lhRun_s3a1_block_A (q0 FT gLen : ℕ) :
    Assn.block q0 (10 * FT + gLen) =
      (Assn.block q0 FT * Assn.block (q0 + FT) FT * Assn.block (q0 + FT + FT) FT *
       Assn.block (q0 + 3 * FT) gLen * Assn.block (q0 + 3 * FT + gLen) FT) *
      (Assn.block (q0 + 4 * FT + gLen) FT * Assn.block (q0 + 5 * FT + gLen) FT *
       Assn.block (q0 + 6 * FT + gLen) FT * Assn.block (q0 + 7 * FT + gLen) FT *
       Assn.block (q0 + 8 * FT + gLen) FT * Assn.block (q0 + 9 * FT + gLen) FT) := by
  rw [show 10 * FT + gLen = FT + (FT + (FT + (gLen + (FT + (FT + (FT + (FT + (FT + (FT + FT))))))))) by wr_omega]
  simp only [Assn.block_add]
  have e1 : q0 + FT + FT + FT = q0 + 3 * FT := by wr_omega
  have e2 : q0 + 3 * FT + gLen + FT = q0 + 4 * FT + gLen := by wr_omega
  have e3 : q0 + 4 * FT + gLen + FT = q0 + 5 * FT + gLen := by wr_omega
  have e4 : q0 + 5 * FT + gLen + FT = q0 + 6 * FT + gLen := by wr_omega
  have e5 : q0 + 6 * FT + gLen + FT = q0 + 7 * FT + gLen := by wr_omega
  have e6 : q0 + 7 * FT + gLen + FT = q0 + 8 * FT + gLen := by wr_omega
  have e7 : q0 + 8 * FT + gLen + FT = q0 + 9 * FT + gLen := by wr_omega
  simp only [e1, e2, e3, e4, e5, e6, e7, mul_assoc]

private lemma lhRun_s3a1_block_B (q1 n m gLen : ℕ) :
    Assn.block q1 (3 * n + 4 * m + 4 * gLen + 10) =
      (Assn.block q1 n * Assn.block (q1 + n) n *
       Assn.block (q1 + 2 * n) m * Assn.block (q1 + 2 * n + m) m *
       Assn.block (q1 + 2 * n + 2 * m) (2 + 2 * m) *
       Assn.block (q1 + 2 * n + 4 * m + 2) gLen) *
      (Assn.block (q1 + 2 * n + 4 * m + 2 + gLen) gLen *
       Assn.block (q1 + 2 * n + 4 * m + 2 + 2 * gLen) gLen *
       Assn.block (q1 + 2 * n + 4 * m + 2 + 3 * gLen) gLen *
       Assn.block (q1 + 2 * n + 4 * m + 2 + 4 * gLen) 2 *
       Assn.block (q1 + 2 * n + 4 * m + 4 + 4 * gLen) n *
       Assn.block (q1 + 3 * n + 4 * m + 4 + 4 * gLen) 4 *
       Assn.block (q1 + 3 * n + 4 * m + 8 + 4 * gLen) 2) := by
  rw [show 3 * n + 4 * m + 4 * gLen + 10 =
      n + (n + (m + (m + ((2 + 2 * m) + (gLen + (gLen + (gLen + (gLen + (2 + (n + (4 + 2))))))))))) by wr_omega]
  simp only [Assn.block_add]
  have e1 : q1 + n + n = q1 + 2 * n := by wr_omega
  have e2 : q1 + 2 * n + m + m = q1 + 2 * n + 2 * m := by wr_omega
  have e3 : q1 + 2 * n + 2 * m + (2 + 2 * m) = q1 + 2 * n + 4 * m + 2 := by wr_omega
  have e4 : q1 + 2 * n + 4 * m + 2 + gLen + gLen = q1 + 2 * n + 4 * m + 2 + 2 * gLen := by wr_omega
  have e5 : q1 + 2 * n + 4 * m + 2 + 2 * gLen + gLen = q1 + 2 * n + 4 * m + 2 + 3 * gLen := by wr_omega
  have e6 : q1 + 2 * n + 4 * m + 2 + 3 * gLen + gLen = q1 + 2 * n + 4 * m + 2 + 4 * gLen := by wr_omega
  have e7 : q1 + 2 * n + 4 * m + 2 + 4 * gLen + 2 = q1 + 2 * n + 4 * m + 4 + 4 * gLen := by wr_omega
  have e8 : q1 + 2 * n + 4 * m + 4 + 4 * gLen + n = q1 + 3 * n + 4 * m + 4 + 4 * gLen := by wr_omega
  have e9 : q1 + 3 * n + 4 * m + 4 + 4 * gLen + 4 = q1 + 3 * n + 4 * m + 8 + 4 * gLen := by wr_omega
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, mul_assoc]

private lemma lhRun_s3a1_fits {pCyl q0 st1 FT gLen n m cylLen rem W : ℕ}
    (hpCyl : pCyl + cylLen < W) (hst1 : st1 + (2 + 2 * m) ≤ cylLen)
    (hused : 10 * FT + 3 * n + 4 * m + 5 * gLen + 10 ≤ 15 * cylLen + 32)
    (hSp : q0 + (15 * cylLen + 32) + rem < W) :
    let q1 := q0 + 10 * FT + gLen
    pCyl + st1 + (2 + 2 * m) < W ∧
    q0 + FT < W ∧ q0 + FT + FT + FT < W ∧ q0 + 3 * FT + gLen < W ∧
    q0 + 3 * FT + gLen + FT < W ∧ q0 + 4 * FT + gLen + FT < W ∧
    q0 + 5 * FT + gLen + FT < W ∧ q0 + 6 * FT + gLen + FT < W ∧
    q0 + 7 * FT + gLen + FT < W ∧ q0 + 8 * FT + gLen + FT < W ∧
    q0 + 9 * FT + gLen + FT < W ∧
    q1 + n < W ∧ q1 + n + n < W ∧ q1 + 2 * n + m < W ∧ q1 + 2 * n + m + m < W ∧
    q1 + 2 * n + 2 * m + (2 + 2 * m) < W ∧
    q1 + 2 * n + 4 * m + 2 + gLen < W ∧ q1 + 2 * n + 4 * m + 2 + gLen + gLen < W ∧
    q1 + 2 * n + 4 * m + 2 + 2 * gLen + gLen < W ∧
    q1 + 2 * n + 4 * m + 2 + 3 * gLen + gLen < W ∧
    q1 + 2 * n + 4 * m + 2 + 4 * gLen + 2 < W ∧
    q1 + 2 * n + 4 * m + 4 + 4 * gLen + n < W ∧
    q1 + 3 * n + 4 * m + 4 + 4 * gLen + 4 < W ∧ 2 * gLen < W := by
  dsimp only; wr_omega

private lemma lhRun_s3a1_mid_reassoc
    (sSide sT0 sT1 sT2 sSgG sSgS sXA sYA sMC sKV sKE sVI sEI sMe sLA
     bCyc bKF sOTN bLb bOH jA jB : Assn) :
    (sSide * sT0 * sT1 * sT2 * sSgG * sSgS * sXA * sYA * sMC * sKV * sKE * sVI * sEI * sMe * sLA) *
    bCyc * bKF * sOTN * bLb * bOH * (jA * jB) =
    ((sSide * bCyc * bKF * sOTN * sT0 * sT1 * sT2 * bLb) * jA) *
    ((sKV * sVI * sKE * sEI * sSgG * sSgS * sXA * sYA * sLA * sMC * sMe * bOH) * jB) := by
  ac_rfl

private lemma lhRun_s3a1_reassocA
    (sSide bCyc bKF sOTN sT0 sT1 sT2 bLb jOnC jTk2 jLbT fT0 fT1 fT2 : Assn) :
    (sSide * bCyc * bKF * sOTN * sT0 * sT1 * sT2 * bLb) *
    (jOnC * jTk2 * jLbT * fT0 * fT1 * fT2) =
    (jOnC * sSide * jTk2 * bCyc * bKF) *
    (sOTN * (sT0 * fT0) * (sT1 * fT1) * (sT2 * fT2) * jLbT * bLb) := by
  ac_rfl

private lemma lhRun_s3a1_reassocB
    (sKV sVI sKE sEI sSgG sSgS sXA sYA sLA sMC sMe bOH
     jRot fKV fKE fSgG fXA fYA fMC : Assn) :
    (sKV * sVI * sKE * sEI * sSgG * sSgS * sXA * sYA * sLA * sMC * sMe * bOH) *
    (jRot * fKV * fKE * fSgG * fXA * fYA * fMC) =
    ((sKV * fKV) * sVI * (sKE * fKE) * sEI * (sSgG * fSgG) * sSgS) *
    (jRot * (sXA * fXA) * (sYA * fYA) * sLA * (sMC * fMC) * sMe * bOH) := by
  ac_rfl

/-- Helper to split `lhRunCropS3A1MidTabs` + `junkA` + `junkB` cleanly without huge `sep_entail`. -/
private noncomputable def lhRunCropS3A1JunkA (q0 FT gLen fOut : ℕ) : Assn :=
  Assn.block q0 FT * Assn.block (q0 + FT + FT) FT * Assn.block (q0 + 8 * FT + gLen) FT *
  Assn.free (q0 + 5 * FT + gLen + fOut) (FT - fOut) *
  Assn.free (q0 + 6 * FT + gLen + fOut) (FT - fOut) *
  Assn.free (q0 + 7 * FT + gLen + fOut) (FT - fOut)

private noncomputable def lhRunCropS3A1JunkB (q1 n m gLen kV kE xAL yAL : ℕ) : Assn :=
  Assn.block (q1 + 2 * n + 4 * m + 2 + gLen) gLen *
  Assn.free (q1 + kV) (n - kV) *
  Assn.free (q1 + 2 * n + kE) (m - kE) *
  Assn.free (q1 + 2 * n + 2 * m + (2 + 2 * kE)) (2 + 2 * m - (2 + 2 * kE)) *
  Assn.free (q1 + 2 * n + 4 * m + 2 + 2 * gLen + xAL) (gLen - xAL) *
  Assn.free (q1 + 2 * n + 4 * m + 2 + 3 * gLen + yAL) (gLen - yAL) *
  Assn.free (q1 + 2 * n + 4 * m + 4 + 4 * gLen + kV) (n - kV)

private noncomputable def lhRunCropS3A1Mid1 (idx : Lemma107Idx) (s : LhRunCropS3APtrs) (side : List ℕ) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  Assn.list s.pSideOut side * Assn.list s.pOutT0 (mapT0Table rc.M_out.toMap) *
  Assn.list s.pOutT1 (mapT1Table rc.M_out.toMap) * Assn.list s.pOutT2 (mapT2Table rc.M_out.toMap) *
  Assn.list s.pSgG rc.S_g.graph.encode

private noncomputable def lhRunCropS3A1Mid2 (idx : Lemma107Idx) (s : LhRunCropS3APtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  Assn.list s.pSgSites rc.S_g.sites * Assn.list s.pXSubA (cr.X_sub 0) *
  Assn.list s.pYSubA (cr.Y_sub 0) * Assn.list s.pMCI0 rc.mCI0 * Assn.list s.pKeptV rc.keptV

private noncomputable def lhRunCropS3A1Mid3 (idx : Lemma107Idx) (s : LhRunCropS3APtrs) (vInv eInv : List ℕ) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  Assn.list s.pKeptE rc.keptE * Assn.list s.pVInv vInv * Assn.list s.pEInv eInv *
  Assn.list s.pMeta [rc.M_out.F, rc.keptV.length, rc.keptE.length, 2 + 2 * rc.keptE.length] *
  Assn.list s.pLensA [(cr.X_sub 0).length, (cr.Y_sub 0).length]

private lemma lhRun_s3a1_cost_le {FT n m gLen cylLen : ℕ}
    (hFT : 1 + 4 * FT ≤ cylLen) (hn : n ≤ cylLen) (hm : 2 + 2 * m ≤ cylLen) (hg : gLen ≤ cylLen) :
    lhRunCropPeelBandCost FT n m gLen ≤ 2600 * cylLen + 2200 := by
  dsimp only [lhRunCropPeelBandCost, peelMapSideCost, peelMapScanCost, peelMapBuildCost,
    markCycleFlagsCost, traceSideScanCost, alignCycleBySideCost, collectKeptFlagsCost,
    copyPeeledTablesCost, rewirePeelT1Cost, cropAscCompactCost, cropCompactGraphCost,
    cropMapIdxSliceCost, cropExtractBanksCost, cropPullVertMaskCost]
  wr_omega

private lemma lhRun_s3a1_ptr_fits {q0 FT gLen n m fOut kV kE xAL yAL cylLen rem W : ℕ}
    (hF : fOut ≤ FT) (hKV : kV ≤ n) (hKE : kE ≤ m) (hXA : xAL ≤ gLen) (hYA : yAL ≤ gLen)
    (hused : 10 * FT + 3 * n + 4 * m + 5 * gLen + 10 ≤ 15 * cylLen + 32)
    (hSp : q0 + (15 * cylLen + 32) + rem < W) :
    let q1 := q0 + 10 * FT + gLen
    q0 + FT + FT < W ∧ q0 + 4 * FT + gLen + FT < W ∧
    q0 + 5 * FT + gLen + fOut < W ∧ q0 + 6 * FT + gLen + fOut < W ∧
    q0 + 7 * FT + gLen + fOut < W ∧ q0 + 9 * FT + gLen + fOut < W ∧
    q1 + 2 * n + 2 * m + (2 + 2 * kE) < W ∧ q1 + 2 * n + 4 * m + 2 + gLen < W ∧
    q1 + 2 * n + 4 * m + 2 + 2 * gLen + xAL < W ∧
    q1 + 2 * n + 4 * m + 2 + 3 * gLen + yAL < W ∧
    q1 + 2 * n + 4 * m + 4 + 4 * gLen + kV < W ∧
    q1 + kV < W ∧ q1 + 2 * n + kE < W ∧
    q1 + n + n < W ∧ q1 + 2 * n + m + m < W ∧
    q1 + 3 * n + 4 * m + 4 + 4 * gLen + 4 < W ∧
    q1 + 3 * n + 4 * m + 8 + 4 * gLen + 2 < W ∧
    q1 + 2 * n + 4 * m + 2 + 4 * gLen + 2 < W := by
  dsimp only; wr_omega

set_option maxHeartbeats 600000 in
public theorem lhRunCropStage3A1_meets {w : ℕ} {p : Program}
    {fn peelBand : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage3A1 peelBand))
    (hPB : Meets w p peelBand ((lhRunCropPeelBandSpec w).withCost fun x _ =>
      lhRunCropPeelBandCost x.idx.T.map.F x.idx.S.graph.n x.idx.S.graph.m
        (letterHandleCropDet x.idx).ring.Ω_g.length)) :
    Meets w p fn ((lhRunCropStage3A1Spec w).withCost fun x _ =>
      lhRunCropS3A1Cost x.idx.cylEnc.length) := by
  sep_enter x with hS1Fits hS2Fits hpCyl hpHdr hpS1 hpS2 hSpFit h2cyl
  rcases x with ⟨idx, hf, s1, s2, rem⟩
  dsimp only [lhRunCropStage3A1Spec, Spec.withCost, lhRunCropS3ASpace, lhRunCropS3A1Cost,
    lhRunCropS3A1Used] at *
  have hdims := lhRunCrop_cyl_dims idx hf
  have hn_le := hdims.2.1
  have hm_le := hdims.2.2.1
  have hFT_le := hdims.2.2.2.1
  have hdims6 := hdims.2.2.2.2.2.2
  have hCg_le := hdims6.1
  have hls_le := hdims6.2.2.1
  have hls_eq := hdims6.2.2.2.2
  clear hdims hdims6
  have hpT0 := hS1Fits.2.1
  have hpT1 := hS1Fits.2.2.1
  have hpT2 := hS1Fits.2.2.2.1
  have hpLabT := hS1Fits.2.2.2.2.1
  have hpPts := hS2Fits.2.2.1
  have hpGamG := hS2Fits.2.2.2.1
  have hpOmG := hS2Fits.2.2.2.2.1
  have hS2_5 := hS2Fits.2.2.2.2.2
  have hpVM := hS2_5.1
  have hpEM := hS2_5.2.1
  have hpMCI0O := hS2_5.2.2
  clear hS2_5
  have hGenc_len : idx.S.graph.encode.length = 2 + 2 * idx.S.graph.m :=
    lhRun_s3a_graph_encode_len idx.S.graph
  have hcr5 := hf.hCrop.2.2.2.2.2
  have hrc_Ω := hcr5.1
  have hcr14 := hcr5.2.2.2.2.2.2.2.2.2
  have hrc_Sg := hcr14.1
  have hrc_kE := hcr14.2.2.1
  have hrc_mCI0 := hcr14.2.2.2.2.2.2.1
  clear hcr5 hcr14
  generalize hcr_def : letterHandleCropDet idx = cr at *
  generalize hrc_def : cr.ring = rc at *
  have hgLen_le : rc.Ω_g.length ≤ idx.cylEnc.length := by
    let g_fin : Fin idx.s := ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩
    let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
    have h1 : rc.Ω_g.length = F_g.length := by
      rw [hrc_Ω, List.length_map]; unfold alignCycleBySideDet lcOrientDir
      split_ifs <;> simp [Map.reverseCycle, F_g]
    have h2 : F_g.length ≤ (idx.C g_fin).verts.length := by
      have htr := lhRun_traceCycle_cyl_eq idx.T idx.hR hf.hCyl idx.arcChoice idx.hN idx.P g_fin
      have h3 := congrArg List.length htr
      simp only [traceCycleDet, List.length_map, List.length_range] at h3
      have h4 : (traceCycleNodeIdxs (idx.C g_fin)
          (fun v => decide ((lcNodeMaskDet idx.T.map idx.S.graph.n).getD v 0 ≠ 0))).length ≤
          (idx.C g_fin).verts.length := by
        unfold traceCycleNodeIdxs; exact le_trans (List.length_filter_le _ _) (by simp)
      dsimp only [F_g]; wr_omega
    dsimp only [g_fin] at h2; wr_omega
  have hSgG_len : rc.S_g.graph.encode.length = 2 + 2 * rc.keptE.length := by
    rw [lhRun_s3a_graph_encode_len, hrc_Sg, hrc_kE]; simp [compactSocietyDet, compactGraphDet, Graph.m]
  have hSgS_len : rc.S_g.sites.length = rc.Ω_g.length := by
    rw [hrc_Sg]; simp [compactSocietyDet]
  have hmCI0_len : rc.mCI0.length = rc.keptV.length := by
    rw [hrc_mCI0]; simp [pullVertMask]
  clear hrc_Ω hrc_Sg hrc_kE hrc_mCI0
  wr_set ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P with hls_def
  have hcyl_eq : idx.cylEnc = encParts ls := rfl
  have hsp1 := lhRun_encParts_split1 pCyl ls (i := 1) (by wr_omega)
  dsimp only at hsp1
  rw [cylParts_getD_graph, ← hcyl_eq] at hsp1
  have hst1_le : partStart ls 1 + (2 + 2 * idx.S.graph.m) ≤ idx.cylEnc.length := by
    have := partStart_add_le ls (i := 1) (by wr_omega)
    rw [cylParts_getD_graph, hGenc_len, ← hcyl_eq] at this; exact this
  have hHdrL : (lhRunCropHdrList idx hf pCyl).length = 19 := by simp [lhRunCropHdrList]
  have hS1L : s1.toList.length = 15 := rfl
  have hS2L : (s2.toList idx).length = 9 := rfl
  generalize hcylLen : idx.cylEnc.length = cylLen at *
  generalize hst1 : partStart ls 1 = st1 at *
  generalize hHdrList_def : lhRunCropHdrList idx hf pCyl = hdrList at *
  generalize hS1List_def : s1.toList = s1List at *
  generalize hS2List_def : s2.toList idx = s2List at *
  have hH3 : hdrList[3]'(by wr_omega) = idx.S.graph.n := by subst hdrList; rfl
  have hH4 : hdrList[4]'(by wr_omega) = idx.S.graph.m := by subst hdrList; rfl
  have hH5 : hdrList[5]'(by wr_omega) = pCyl + st1 := by subst hdrList; rw [← hst1]; rfl
  have hH10 : hdrList[10]'(by wr_omega) = idx.T.map.F := by subst hdrList; rfl
  have hH11 : hdrList[11]'(by wr_omega) = idx.T.outerFlag.1 := by subst hdrList; rfl
  have hL1 : s1List[1]'(by wr_omega) = s1.pT0 := by subst s1List; rfl
  have hL2 : s1List[2]'(by wr_omega) = s1.pT1 := by subst s1List; rfl
  have hL3 : s1List[3]'(by wr_omega) = s1.pT2 := by subst s1List; rfl
  have hL4 : s1List[4]'(by wr_omega) = s1.pLabT := by subst s1List; rfl
  have hB0 : s2List[0]'(by wr_omega) = rc.Ω_g.length := by
    subst s2List; exact (lhRun_s2_get0 s2 idx _).trans (by rw [hcr_def, hrc_def])
  have hB3 : s2List[3]'(by wr_omega) = s2.pPts := by subst s2List; exact lhRun_s2_get3 s2 idx _
  have hB4 : s2List[4]'(by wr_omega) = s2.pGamG := by subst s2List; exact lhRun_s2_get4 s2 idx _
  have hB5 : s2List[5]'(by wr_omega) = s2.pOmG := by subst s2List; exact lhRun_s2_get5 s2 idx _
  have hB6 : s2List[6]'(by wr_omega) = s2.pVMask := by subst s2List; exact lhRun_s2_get6 s2 idx _
  have hB7 : s2List[7]'(by wr_omega) = s2.pEMask := by subst s2List; exact lhRun_s2_get7 s2 idx _
  have hB8 : s2List[8]'(by wr_omega) = s2.pMCI0Old := by subst s2List; exact lhRun_s2_get8 s2 idx _
  let FT := idx.T.map.F
  let n := idx.S.graph.n
  let m := idx.S.graph.m
  let gLen := rc.Ω_g.length
  let q1 := q0 + 10 * FT + gLen
  let used := 10 * FT + 3 * n + 4 * m + 5 * gLen + 10
  have hSpFit' : q0 + (15 * cylLen + 32) + rem < 2 ^ w := by wr_omega
  have hused_le : used ≤ 15 * cylLen + 32 := by dsimp only [used, FT, n, m, gLen]; wr_omega
  -- Abstract giant postcondition across all 50+ steps, and hide untouched atoms during loads/bumps.
  refine se_abstract_post fun Q' hQ => ?_
  -- Read 5 hdr + 4 s1 + 7 s2 fields over 4 atoms (4-bool short mask).
  refine se_hide_mask [false, true, true, true] fun H0 hH0 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH0 ⊢
  sep_step; rw [hH3]
  sep_step; rw [hH4]
  sep_step; rw [hH5]
  sep_step; rw [hH10]
  sep_step; rw [hH11]
  clear hH3 hH4 hH5 hH10 hH11
  sep_step; rw [hL1]
  sep_step; rw [hL2]
  sep_step; rw [hL3]
  sep_step; rw [hL4]
  clear hL1 hL2 hL3 hL4
  sep_step; rw [hB0]
  sep_step; rw [hB3]
  sep_step; rw [hB4]
  sep_step; rw [hB5]
  sep_step; rw [hB6]
  sep_step; rw [hB7]
  sep_step; rw [hB8]
  clear hB0 hB3 hB4 hB5 hB6 hB7 hB8
  refine se_unpack_idx 3 rfl hH0 ?_; clear hH0
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Pre-prove all fit bounds BEFORE pointer arithmetic
  have hw10 : 10 < 2 ^ w := by wr_omega
  obtain ⟨hfG, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14,
    hf15, hf16, hf17, hf18, hf19, hf20, hf21, hf22, hf2g⟩ :=
    lhRun_s3a1_fits hpCyl hst1_le hused_le hSpFit'
  -- Pointer arithmetic over 1 atom (all memory hidden!).
  refine se_hide_mask [] fun H1 hH1 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH1 ⊢
  sep_step -- pOnC3 := q0
  sep_step; subst pTank3
  sep_step; rw [show q0 + FT + 2 * FT = q0 + 3 * FT by dsimp only [FT]; wr_omega] at hpCycA3; subst pCycA3
  sep_step; subst pKeptF
  sep_step; rw [show q0 + 3 * FT + gLen + FT = q0 + 4 * FT + gLen by dsimp only [FT]; wr_omega] at hpOTN; subst pOTN
  sep_step; rw [show q0 + 4 * FT + gLen + FT = q0 + 5 * FT + gLen by dsimp only [FT]; wr_omega] at hpOutT0; subst pOutT0
  sep_step; rw [show q0 + 5 * FT + gLen + FT = q0 + 6 * FT + gLen by dsimp only [FT]; wr_omega] at hpOutT1; subst pOutT1
  sep_step; rw [show q0 + 6 * FT + gLen + FT = q0 + 7 * FT + gLen by dsimp only [FT]; wr_omega] at hpOutT2; subst pOutT2
  sep_step; rw [show q0 + 7 * FT + gLen + FT = q0 + 8 * FT + gLen by dsimp only [FT]; wr_omega] at hpOutLbTmp; subst pOutLbTmp
  sep_step; rw [show q0 + 8 * FT + gLen + FT = q0 + 9 * FT + gLen by dsimp only [FT]; wr_omega] at hpOutLb; subst pOutLb
  sep_step; rw [show q0 + 9 * FT + gLen + FT = q1 by dsimp only [q1, FT]; wr_omega] at hpKeptV; subst pKeptV
  sep_step; subst pVInv
  sep_step; rw [show q1 + n + n = q1 + 2 * n by dsimp only [n]; wr_omega] at hpKeptE; subst pKeptE
  sep_step; subst pEInv
  sep_step; rw [show q1 + 2 * n + m + m = q1 + 2 * n + 2 * m by dsimp only [m]; wr_omega] at hpSgG; subst pSgG
  sep_step; rw [show q1 + 2 * n + 2 * m + 2 + 2 * m = q1 + 2 * n + 4 * m + 2 by dsimp only [m]; wr_omega] at hpSgSites; subst pSgSites
  sep_step; subst pRot2
  sep_step; rw [show q1 + 2 * n + 4 * m + 2 + gLen + gLen = q1 + 2 * n + 4 * m + 2 + 2 * gLen by dsimp only [gLen]; wr_omega] at hpXSubA; subst pXSubA
  sep_step; rw [show q1 + 2 * n + 4 * m + 2 + 2 * gLen + gLen = q1 + 2 * n + 4 * m + 2 + 3 * gLen by dsimp only [gLen]; wr_omega] at hpYSubA; subst pYSubA
  sep_step; rw [show q1 + 2 * n + 4 * m + 2 + 3 * gLen + gLen = q1 + 2 * n + 4 * m + 2 + 4 * gLen by dsimp only [gLen]; wr_omega] at hpLensA; subst pLensA
  sep_step; rw [show q1 + 2 * n + 4 * m + 2 + 4 * gLen + 2 = q1 + 2 * n + 4 * m + 4 + 4 * gLen by wr_omega] at hpMCI0; subst pMCI0
  sep_step; rw [show q1 + 2 * n + 4 * m + 4 + 4 * gLen + n = q1 + 3 * n + 4 * m + 4 + 4 * gLen by dsimp only [n]; wr_omega] at hpMeta; subst pMeta
  refine se_unpack_idx 0 rfl hH1 ?_; clear hH1
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Open S3AS2Tabs and split free space into Region A + Region B
  have hS2Open : lhRunCropS3AS2Tabs idx s2 =
      Assn.list s2.pPts ((List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0) *
      Assn.list s2.pGamG rc.Γ_gFlags * Assn.list s2.pOmG rc.Ω_g *
      Assn.list s2.pVMask rc.vMask_g * Assn.list s2.pEMask rc.eMask_g *
      Assn.list s2.pMCI0Old rc.mCI0Old := by dsimp only [lhRunCropS3AS2Tabs]; rw [hcr_def, hrc_def]
  sep_apply hS2Open
  sep_apply (lhRun_free_split q0 used (15 * cylLen + 50 - 18 + rem) (by wr_omega))
  have hsplitAB : Assn.free q0 used =
      Assn.free q0 (10 * FT + gLen) * Assn.free q1 (3 * n + 4 * m + 4 * gLen + 10) := by
    rw [show used = (10 * FT + gLen) + (3 * n + 4 * m + 4 * gLen + 10) by dsimp only [used]; wr_omega,
      show q1 = q0 + (10 * FT + gLen) by dsimp only [q1]; wr_omega]
    exact lhRun_free_split_add q0 _ _
  sep_apply hsplitAB
  sep_apply (lhRun_s3a1_free_A q0 FT gLen)
  sep_apply (lhRun_s3a1_free_B q1 n m gLen)
  -- Call lhRunCropPeelBand
  sep_apply hsp1
  have hPB' := lhRun_meets_fix hPB ⟨idx, hf⟩
  dsimp only [lhRunCropPeelBandSpec, Spec.withCost] at hPB'
  rw [hcr_def, hrc_def, hGenc_len] at hPB'
  clear hPB
  sep_step from ()
  subst fOut
  sep_apply hsp1.symm
  sep_apply hS2Open.symm
  clear hsp1 hPB' hfG hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14
    hf15 hf16 hf17 hf18 hf19 hf20 hf21 hf22 hf2g
  -- Capture post facts from PeelBand
  have hFout_le : rc.M_out.F ≤ FT := by assumption
  have hkV_le : rc.keptV.length ≤ n := by assumption
  have hkE_le : rc.keptE.length ≤ m := by assumption
  have hXA_le : (cr.X_sub 0).length ≤ gLen := by assumption
  have hYA_le : (cr.Y_sub 0).length ≤ gLen := by assumption
  have hsideL : side.length = FT := by assumption
  have hside_iff : ∀ z : Fin FT, side.getD z.1 0 = 1 ↔ rc.sideOut_g.getD z.1 0 = 1 := by assumption
  have hvInvL : vInv.length = n := by assumption
  have heInvL : eInv.length = m := by assumption
  have hPure : LhRunCropS3A1Pure idx side cycA vInv eInv := by
    dsimp only [LhRunCropS3A1Pure]; rw [hcr_def, hrc_def]
    exact ⟨hFout_le, hsideL, hside_iff, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption, hvInvL, heInvL,
      by assumption, by assumption⟩
  let s3a := lhRunCropS3APtrsAt q0 FT gLen n m
  let junkA := lhRunCropS3A1JunkA q0 FT gLen rc.M_out.F
  let junkB := lhRunCropS3A1JunkB q1 n m gLen rc.keptV.length rc.keptE.length (cr.X_sub 0).length (cr.Y_sub 0).length
  let junk3a1 : Assn := junkA * junkB
  -- Prove Assn.block bound in two small independent halves (Region A and Region B)
  have hBlkA : (Assn.list (q0 + FT) side * Assn.block (q0 + 3 * FT) gLen *
      Assn.block (q0 + 3 * FT + gLen) FT *
      Assn.list (q0 + 4 * FT + gLen) (oldToNewTable idx.T.map.toMap side) *
      Assn.list (q0 + 5 * FT + gLen) (mapT0Table rc.M_out.toMap) *
      Assn.list (q0 + 6 * FT + gLen) (mapT1Table rc.M_out.toMap) *
      Assn.list (q0 + 7 * FT + gLen) (mapT2Table rc.M_out.toMap) *
      Assn.block (q0 + 9 * FT + gLen) FT) * junkA ≤ Assn.block q0 (10 * FT + gLen) := by
    rw [lhRun_s3a1_block_A q0 FT gLen]
    dsimp only [junkA, lhRunCropS3A1JunkA]
    have hS : Assn.list (q0 + FT) side ≤ Assn.block (q0 + FT) FT := Assn.list_le_block hsideL
    have hO : Assn.list (q0 + 4 * FT + gLen) (oldToNewTable idx.T.map.toMap side) ≤
        Assn.block (q0 + 4 * FT + gLen) FT :=
      Assn.list_le_block (oldToNewPrefix_length idx.T.map.toMap side FT)
    have hT0 := lhRun_s3a1_pad_le_block (q0 + 5 * FT + gLen) FT rc.M_out.F
      (mapT0Table rc.M_out.toMap) (by simp [mapT0Table]) hFout_le
    have hT1 := lhRun_s3a1_pad_le_block (q0 + 6 * FT + gLen) FT rc.M_out.F
      (mapT1Table rc.M_out.toMap) (by simp [mapT1Table]) hFout_le
    have hT2 := lhRun_s3a1_pad_le_block (q0 + 7 * FT + gLen) FT rc.M_out.F
      (mapT2Table rc.M_out.toMap) (by simp [mapT2Table]) hFout_le
    have hA1 := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
      (le_refl (Assn.block q0 FT)) hS) (le_refl (Assn.block (q0 + FT + FT) FT)))
      (le_refl (Assn.block (q0 + 3 * FT) gLen))) (le_refl (Assn.block (q0 + 3 * FT + gLen) FT))
    have hA2 := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
      hO hT0) hT1) hT2) (le_refl (Assn.block (q0 + 8 * FT + gLen) FT)))
      (le_refl (Assn.block (q0 + 9 * FT + gLen) FT))
    refine le_trans (le_of_eq ?_) (mul_le_mul' hA1 hA2)
    exact lhRun_s3a1_reassocA _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hBlkB : (Assn.list q1 rc.keptV * Assn.list (q1 + n) vInv *
      Assn.list (q1 + 2 * n) rc.keptE * Assn.list (q1 + 2 * n + m) eInv *
      Assn.list (q1 + 2 * n + 2 * m) rc.S_g.graph.encode *
      Assn.list (q1 + 2 * n + 4 * m + 2) rc.S_g.sites *
      Assn.list (q1 + 2 * n + 4 * m + 2 + 2 * gLen) (cr.X_sub 0) *
      Assn.list (q1 + 2 * n + 4 * m + 2 + 3 * gLen) (cr.Y_sub 0) *
      Assn.list (q1 + 2 * n + 4 * m + 2 + 4 * gLen) [(cr.X_sub 0).length, (cr.Y_sub 0).length] *
      Assn.list (q1 + 2 * n + 4 * m + 4 + 4 * gLen) rc.mCI0 *
      Assn.list (q1 + 3 * n + 4 * m + 4 + 4 * gLen) [rc.M_out.F, rc.keptV.length, rc.keptE.length, 2 + 2 * rc.keptE.length] *
      Assn.block (q1 + 3 * n + 4 * m + 8 + 4 * gLen) 2) * junkB ≤
      Assn.block q1 (3 * n + 4 * m + 4 * gLen + 10) := by
    rw [lhRun_s3a1_block_B q1 n m gLen]
    dsimp only [junkB, lhRunCropS3A1JunkB]
    have hKV := lhRun_s3a1_pad_le_block q1 n rc.keptV.length rc.keptV rfl hkV_le
    have hVI : Assn.list (q1 + n) vInv ≤ Assn.block (q1 + n) n := Assn.list_le_block hvInvL
    have hKE := lhRun_s3a1_pad_le_block (q1 + 2 * n) m rc.keptE.length rc.keptE rfl hkE_le
    have hEI : Assn.list (q1 + 2 * n + m) eInv ≤ Assn.block (q1 + 2 * n + m) m := Assn.list_le_block heInvL
    have hSgG := lhRun_s3a1_pad_le_block (q1 + 2 * n + 2 * m) (2 + 2 * m) (2 + 2 * rc.keptE.length)
      rc.S_g.graph.encode hSgG_len (by wr_omega)
    have hSgS : Assn.list (q1 + 2 * n + 4 * m + 2) rc.S_g.sites ≤ Assn.block (q1 + 2 * n + 4 * m + 2) gLen :=
      Assn.list_le_block hSgS_len
    have hXA := lhRun_s3a1_pad_le_block (q1 + 2 * n + 4 * m + 2 + 2 * gLen) gLen (cr.X_sub 0).length
      (cr.X_sub 0) rfl hXA_le
    have hYA := lhRun_s3a1_pad_le_block (q1 + 2 * n + 4 * m + 2 + 3 * gLen) gLen (cr.Y_sub 0).length
      (cr.Y_sub 0) rfl hYA_le
    have hLA : Assn.list (q1 + 2 * n + 4 * m + 2 + 4 * gLen) [(cr.X_sub 0).length, (cr.Y_sub 0).length] ≤
        Assn.block (q1 + 2 * n + 4 * m + 2 + 4 * gLen) 2 := Assn.list_le_block rfl
    have hMC := lhRun_s3a1_pad_le_block (q1 + 2 * n + 4 * m + 4 + 4 * gLen) n rc.keptV.length
      rc.mCI0 hmCI0_len hkV_le
    have hMe : Assn.list (q1 + 3 * n + 4 * m + 4 + 4 * gLen)
        [rc.M_out.F, rc.keptV.length, rc.keptE.length, 2 + 2 * rc.keptE.length] ≤
        Assn.block (q1 + 3 * n + 4 * m + 4 + 4 * gLen) 4 := Assn.list_le_block rfl
    have hB1 := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hKV hVI) hKE) hEI) hSgG) hSgS
    have hB2 := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
      (le_refl (Assn.block (q1 + 2 * n + 4 * m + 2 + gLen) gLen)) hXA) hYA) hLA) hMC) hMe)
      (le_refl (Assn.block (q1 + 3 * n + 4 * m + 8 + 4 * gLen) 2))
    refine le_trans (le_of_eq ?_) (mul_le_mul' hB1 hB2)
    exact lhRun_s3a1_reassocB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hjunk3a1_le : lhRunCropS3A1MidTabs idx s3a side vInv eInv *
      Assn.block (q0 + 3 * FT) gLen * Assn.block (q0 + 3 * FT + gLen) FT *
      Assn.list s3a.pOTN (oldToNewTable idx.T.map.toMap side) *
      Assn.block s3a.pOutLb FT * Assn.block s3a.pOutHdr 2 * junk3a1 ≤ Assn.block q0 used := by
    have hAB : Assn.block q0 (10 * FT + gLen) * Assn.block q1 (3 * n + 4 * m + 4 * gLen + 10) =
        Assn.block q0 used := by
      rw [show used = (10 * FT + gLen) + (3 * n + 4 * m + 4 * gLen + 10) by dsimp only [used]; wr_omega,
        show q1 = q0 + (10 * FT + gLen) by dsimp only [q1]; wr_omega]
      exact (Assn.block_add q0 _ _).symm
    rw [← hAB]
    refine le_trans (le_of_eq ?_) (mul_le_mul' hBlkA hBlkB)
    dsimp only [lhRunCropS3A1MidTabs, s3a, lhRunCropS3APtrsAt, junk3a1]
    rw [hcr_def, hrc_def]
    exact lhRun_s3a1_mid_reassoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hCostPB : lhRunCropPeelBandCost idx.T.map.F idx.S.graph.n idx.S.graph.m rc.Ω_g.length ≤
      2600 * cylLen + 2200 :=
    lhRun_s3a1_cost_le hFT_le hn_le hm_le hgLen_le
  have hs3aFits : s3a.Fits idx w := by
    dsimp only [LhRunCropS3APtrs.Fits, s3a, lhRunCropS3APtrsAt]
    rw [hcr_def, hrc_def, hSgG_len, hSgS_len, hmCI0_len]
    exact lhRun_s3a1_ptr_fits hFout_le hkV_le hkE_le hXA_le hYA_le hused_le hSpFit'
  -- Bundle the 15 MidTabs in 3 tiny 5-atom steps + junkA + junkB so sep_entail only sees ~15 atoms!
  have hpackM1 : Assn.list (q0 + FT) side *
      Assn.list (q0 + 5 * FT + gLen) (mapT0Table rc.M_out.toMap) *
      Assn.list (q0 + 6 * FT + gLen) (mapT1Table rc.M_out.toMap) *
      Assn.list (q0 + 7 * FT + gLen) (mapT2Table rc.M_out.toMap) *
      Assn.list (q1 + 2 * n + 2 * m) rc.S_g.graph.encode =
      lhRunCropS3A1Mid1 idx s3a side := by
    dsimp only [lhRunCropS3A1Mid1, s3a, lhRunCropS3APtrsAt]; rw [hcr_def, hrc_def]
  have hpackM2 : Assn.list (q1 + 2 * n + 4 * m + 2) rc.S_g.sites *
      Assn.list (q1 + 2 * n + 4 * m + 2 + 2 * gLen) (cr.X_sub 0) *
      Assn.list (q1 + 2 * n + 4 * m + 2 + 3 * gLen) (cr.Y_sub 0) *
      Assn.list (q1 + 2 * n + 4 * m + 4 + 4 * gLen) rc.mCI0 *
      Assn.list q1 rc.keptV =
      lhRunCropS3A1Mid2 idx s3a := by
    dsimp only [lhRunCropS3A1Mid2, s3a, lhRunCropS3APtrsAt]; rw [hcr_def, hrc_def]
  have hpackM3 : Assn.list (q1 + 2 * n) rc.keptE *
      Assn.list (q1 + n) vInv * Assn.list (q1 + 2 * n + m) eInv *
      Assn.list (q1 + 3 * n + 4 * m + 4 + 4 * gLen) [rc.M_out.F, rc.keptV.length, rc.keptE.length, 2 + 2 * rc.keptE.length] *
      Assn.list (q1 + 2 * n + 4 * m + 2 + 4 * gLen) [(cr.X_sub 0).length, (cr.Y_sub 0).length] =
      lhRunCropS3A1Mid3 idx s3a vInv eInv := by
    dsimp only [lhRunCropS3A1Mid3, s3a, lhRunCropS3APtrsAt]; rw [hcr_def, hrc_def]
  have hpackM123 : lhRunCropS3A1Mid1 idx s3a side * lhRunCropS3A1Mid2 idx s3a *
      lhRunCropS3A1Mid3 idx s3a vInv eInv = lhRunCropS3A1MidTabs idx s3a side vInv eInv := by
    dsimp only [lhRunCropS3A1Mid1, lhRunCropS3A1Mid2, lhRunCropS3A1Mid3, lhRunCropS3A1MidTabs]
    simp only [mul_assoc]
  have hpackJA : Assn.block q0 FT * Assn.block (q0 + FT + FT) FT * Assn.block (q0 + 8 * FT + gLen) FT *
      Assn.free (q0 + 5 * FT + gLen + rc.M_out.F) (FT - rc.M_out.F) *
      Assn.free (q0 + 6 * FT + gLen + rc.M_out.F) (FT - rc.M_out.F) *
      Assn.free (q0 + 7 * FT + gLen + rc.M_out.F) (FT - rc.M_out.F) =
      lhRunCropS3A1JunkA q0 FT gLen rc.M_out.F := rfl
  have hpackJB : Assn.block (q1 + 2 * n + 4 * m + 2 + gLen) gLen *
      Assn.free (q1 + rc.keptV.length) (n - rc.keptV.length) *
      Assn.free (q1 + 2 * n + rc.keptE.length) (m - rc.keptE.length) *
      Assn.free (q1 + 2 * n + 2 * m + (2 + 2 * rc.keptE.length)) (2 + 2 * m - (2 + 2 * rc.keptE.length)) *
      Assn.free (q1 + 2 * n + 4 * m + 2 + 2 * gLen + (cr.X_sub 0).length) (gLen - (cr.X_sub 0).length) *
      Assn.free (q1 + 2 * n + 4 * m + 2 + 3 * gLen + (cr.Y_sub 0).length) (gLen - (cr.Y_sub 0).length) *
      Assn.free (q1 + 2 * n + 4 * m + 4 + 4 * gLen + rc.keptV.length) (n - rc.keptV.length) =
      lhRunCropS3A1JunkB q1 n m gLen rc.keptV.length rc.keptE.length (cr.X_sub 0).length (cr.Y_sub 0).length := rfl
  sep_apply hpackM1
  sep_apply hpackM2
  sep_apply hpackM3
  sep_apply hpackM123
  sep_apply hpackJA
  sep_apply hpackJB
  rw [hQ]
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    s3a, lhRunCropS3APtrsAt, used, q1, FT, n, m, gLen, Expr.size]
  sep_exists pCyl, pHdr, pS1, pS2, q0, side, cycA, vInv, eInv, junk3a1
  dsimp only [junk3a1, junkA, junkB, q1, FT, n, m, gLen]
  sep_entail

end MinorDecomp
