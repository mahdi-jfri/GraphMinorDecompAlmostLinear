/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropS3B
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Assembly Part 3C1: Second Family Boundaries, Restricted Transactions, and Cycle `r0`
(`BandAlgoLetterHandleRunCropS3C1`)

Implements and verifies `lhRunCropStage3C1`, which allocates the 7-word Stage 3C handoff array at
`hp3b` together with the `lhRunCropFam` output and scratch buffers, runs `lhRunCropFam`, writes the
7 live pointers into `hp3b[0..6]`, and returns `hp3c`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pointer Record, Tables, and Specification -/

@[expose] public section

/-- Live pointers produced by Stage 3C1 (7 tables). -/
structure LhRunCropS3CPtrs where
  pXSubB : ℕ
  pYSubB : ℕ
  pLensB : ℕ
  pPcropA : ℕ
  pPcropB : ℕ
  pR0Verts : ℕ
  pCropLens : ℕ

/-- The 7-word handoff list written at `pS3C := hp3b`. -/
def LhRunCropS3CPtrs.toList (s : LhRunCropS3CPtrs) : List ℕ :=
  [s.pXSubB, s.pYSubB, s.pLensB, s.pPcropA, s.pPcropB, s.pR0Verts, s.pCropLens]

/-- Word-fit conditions for `LhRunCropS3CPtrs`. -/
def LhRunCropS3CPtrs.Fits (s : LhRunCropS3CPtrs) (idx : Lemma107Idx) (w : ℕ) : Prop :=
  let cr := letterHandleCropDet idx
  let r0Len := (lhRing idx (idx.c + 1)).verts.length
  s.pXSubB + (cr.X_sub 1).length < 2 ^ w ∧
  s.pYSubB + (cr.Y_sub 1).length < 2 ^ w ∧
  s.pLensB + 2 < 2 ^ w ∧
  s.pPcropA + (cr.P_crop 0).encode.length < 2 ^ w ∧
  s.pPcropB + (cr.P_crop 1).encode.length < 2 ^ w ∧
  s.pR0Verts + r0Len < 2 ^ w ∧
  s.pCropLens + 2 < 2 ^ w

/-- The 7 exact live tables produced by Stage 3C1. -/
noncomputable def lhRunCropS3CTabs (idx : Lemma107Idx) (s : LhRunCropS3CPtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
  Assn.list s.pXSubB (cr.X_sub 1) *
  Assn.list s.pYSubB (cr.Y_sub 1) *
  Assn.list s.pLensB [(cr.X_sub 1).length, (cr.Y_sub 1).length] *
  Assn.list s.pPcropA (cr.P_crop 0).encode *
  Assn.list s.pPcropB (cr.P_crop 1).encode *
  Assn.list s.pR0Verts r0Verts *
  Assn.list s.pCropLens [(cr.P_crop 0).encode.length, (cr.P_crop 1).encode.length]

/-- Input bundle for Stage 3C1. -/
structure LhRunCropStage3C1In where
  idx : Lemma107Idx
  facts : LhRunCropFacts idx
  s2 : LhRunCropS2Ptrs
  s3a : LhRunCropS3APtrs
  vInv : List ℕ
  eInv : List ℕ
  rem : ℕ

/-- Space budget (in words) for `lhRunCropStage3C1`. -/
def lhRunCropS3CSpace (cylLen linkLen : ℕ) : ℕ := 10 * cylLen + 2 * linkLen + 40

/-- Time cost for `lhRunCropStage3C1`. -/
def lhRunCropS3C1Cost (cylLen linkLen : ℕ) : ℕ := 1500 * cylLen + 300 * linkLen + 1200

/-- Stage 3C1: extract family-1 boundaries, pack restricted transactions, map `r0` vertices, write
the 7-word handoff table at `hp3b`, and return `hp3c`. -/
wram_def lhRunCropStage3C1 (fam : ℕ) (pCyl, r, pLink, linkLen, pHdr, pS2, pS3A, hp3b) {
  pCr0V := mem[pHdr + 16]
  lenCr0 := mem[pHdr + 18]
  gLen := mem[pS2 + 0]
  pB0 := mem[pS2 + 2]
  pPts := mem[pS2 + 3]
  pOmG := mem[pS2 + 5]
  pVInv := mem[pS3A + 13]
  pEInv := mem[pS3A + 14]
  q0 := hp3b + 7
  pRot3 := q0
  pXSubB := pRot3 + gLen
  pYSubB := pXSubB + gLen
  pLensB := pYSubB + gLen
  pBX0 := pLensB + 2
  pBY0 := pBX0 + r
  pBX1 := pBY0 + r
  pBY1 := pBX1 + r
  pPcropA := pBY1 + r
  pPcropB := pPcropA + linkLen
  pR0Verts := pPcropB + linkLen
  pCropLens := pR0Verts + lenCr0
  hp3c := pCropLens + 2
  r0 := fam(r, gLen, lenCr0, pPts, pB0, pOmG, pVInv, pEInv, pLink, pCr0V,
    pRot3, pXSubB, pYSubB, pLensB, pBX0, pBY0, pBX1, pBY1,
    pPcropA, pPcropB, pR0Verts, pCropLens)
  mem[hp3b + 0] := pXSubB
  mem[hp3b + 1] := pYSubB
  mem[hp3b + 2] := pLensB
  mem[hp3b + 3] := pPcropA
  mem[hp3b + 4] := pPcropB
  mem[hp3b + 5] := pR0Verts
  mem[hp3b + 6] := pCropLens
  return hp3c
}

/-- Specification of `lhRunCropStage3C1`. -/
noncomputable def lhRunCropStage3C1Spec (w : ℕ) : Spec LhRunCropStage3C1In where
  pre := fun x args =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    let linkLen := idx.linkEnc.length
    let rc := (letterHandleCropDet idx).ring
    let n := idx.S.graph.n
    let m := idx.S.graph.m
    let pts := (List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0
    ⨆ (pCyl : ℕ) (pLink : ℕ) (pHdr : ℕ) (pS2 : ℕ) (pS3A : ℕ) (hp3b : ℕ),
      ⌜args = [pCyl, idx.r, pLink, linkLen, pHdr, pS2, pS3A, hp3b] ∧
        x.s2.Fits idx w ∧ x.s3a.Fits idx w ∧
        x.vInv.length = n ∧ x.eInv.length = m ∧
        (∀ v < n, rc.vMask_g.getD v 0 ≠ 0 → x.vInv.getD v 0 = rc.keptV.idxOf v) ∧
        (∀ e < m, rc.eMask_g.getD e 0 ≠ 0 → x.eInv.getD e 0 = rc.keptE.idxOf e) ∧
        pCyl + cylLen < 2 ^ w ∧ pLink + linkLen < 2 ^ w ∧
        pHdr + 19 < 2 ^ w ∧ pS2 + 9 < 2 ^ w ∧ pS3A + 18 < 2 ^ w ∧
        hp3b + lhRunCropS3CSpace cylLen linkLen + x.rem < 2 ^ w ∧
        2 * cylLen + 100 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pLink idx.linkEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pS2 (x.s2.toList idx) *
      Assn.list pS3A x.s3a.toList *
      Assn.list x.s2.pPts pts *
      Assn.list x.s2.pB0 rc.b0 *
      Assn.list x.s2.pOmG rc.Ω_g *
      Assn.list x.s3a.pVInv x.vInv *
      Assn.list x.s3a.pEInv x.eInv *
      Assn.free hp3b (lhRunCropS3CSpace cylLen linkLen + x.rem)
  post := fun x args ret =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    let linkLen := idx.linkEnc.length
    let rc := (letterHandleCropDet idx).ring
    let pts := (List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0
    ⨆ (pCyl : ℕ) (pLink : ℕ) (pHdr : ℕ) (pS2 : ℕ) (pS3A : ℕ) (hp3b : ℕ)
      (s3c : LhRunCropS3CPtrs) (junk3c : Assn),
      ⌜args = [pCyl, idx.r, pLink, linkLen, pHdr, pS2, pS3A, hp3b] ∧
        hp3b + 7 ≤ ret ∧ ret ≤ hp3b + lhRunCropS3CSpace cylLen linkLen ∧
        s3c.Fits idx w ∧
        (Assn.list hp3b s3c.toList * lhRunCropS3CTabs idx s3c * junk3c ≤
          Assn.block hp3b (ret - hp3b))⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pLink idx.linkEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pS2 (x.s2.toList idx) *
      Assn.list pS3A x.s3a.toList *
      Assn.list x.s2.pPts pts *
      Assn.list x.s2.pB0 rc.b0 *
      Assn.list x.s2.pOmG rc.Ω_g *
      Assn.list x.s3a.pVInv x.vInv *
      Assn.list x.s3a.pEInv x.eInv *
      Assn.list hp3b s3c.toList *
      lhRunCropS3CTabs idx s3c *
      junk3c *
      Assn.free ret (hp3b + lhRunCropS3CSpace cylLen linkLen + x.rem - ret)

end

/-! ## 2. Private Helpers -/

private lemma lhRun_s3c1_free_list7 (p : ℕ) :
    Assn.free p 7 = Assn.list p [0, 0, 0, 0, 0, 0, 0] := rfl

private lemma lhRun_s3c1_s2_get2 (s2 : LhRunCropS2Ptrs) (idx : Lemma107Idx)
    (h : 2 < (s2.toList idx).length) :
    (s2.toList idx)[2]'h = s2.pB0 := by
  unfold LhRunCropS2Ptrs.toList; rfl

private lemma lhRun_s3c1_free_split (hp3b gLen r linkLen lenCr0 : ℕ) :
    let q0 := hp3b + 7
    Assn.free hp3b (3 * gLen + 4 * r + 2 * linkLen + lenCr0 + 11) =
      Assn.free hp3b 7 *
      Assn.free q0 gLen *
      Assn.free (q0 + gLen) gLen *
      Assn.free (q0 + gLen + gLen) gLen *
      Assn.free (q0 + gLen + gLen + gLen) 2 *
      Assn.free (q0 + gLen + gLen + gLen + 2) r *
      Assn.free (q0 + gLen + gLen + gLen + 2 + r) r *
      Assn.free (q0 + gLen + gLen + gLen + 2 + r + r) r *
      Assn.free (q0 + gLen + gLen + gLen + 2 + r + r + r) r *
      Assn.free (q0 + gLen + gLen + gLen + 2 + r + r + r + r) linkLen *
      Assn.free (q0 + gLen + gLen + gLen + 2 + r + r + r + r + linkLen) linkLen *
      Assn.free (q0 + gLen + gLen + gLen + 2 + r + r + r + r + linkLen + linkLen) lenCr0 *
      Assn.free (q0 + gLen + gLen + gLen + 2 + r + r + r + r + linkLen + linkLen + lenCr0) 2 := by
  intro q0
  conv_lhs =>
    rw [show 3 * gLen + 4 * r + 2 * linkLen + lenCr0 + 11 =
      7 + (gLen + (gLen + (gLen + (2 + (r + (r + (r + (r + (linkLen + (linkLen + (lenCr0 + 2))))))))))) by wr_omega]
    simp only [Assn.free_add]
  have e1 : hp3b + 7 = q0 := rfl
  conv_lhs => simp only [e1]
  simp only [Assn.free]; ac_rfl

private lemma lhRun_s3c1_block_split (hp3b gLen r linkLen lenCr0 : ℕ) :
    let q0 := hp3b + 7
    Assn.block hp3b (3 * gLen + 4 * r + 2 * linkLen + lenCr0 + 11) =
      (Assn.block hp3b 7 *
       Assn.block q0 gLen *
       Assn.block (q0 + gLen) gLen *
       Assn.block (q0 + gLen + gLen) gLen *
       Assn.block (q0 + gLen + gLen + gLen) 2 *
       Assn.block (q0 + gLen + gLen + gLen + 2) r *
       Assn.block (q0 + gLen + gLen + gLen + 2 + r) r) *
      (Assn.block (q0 + gLen + gLen + gLen + 2 + r + r) r *
       Assn.block (q0 + gLen + gLen + gLen + 2 + r + r + r) r *
       Assn.block (q0 + gLen + gLen + gLen + 2 + r + r + r + r) linkLen *
       Assn.block (q0 + gLen + gLen + gLen + 2 + r + r + r + r + linkLen) linkLen *
       Assn.block (q0 + gLen + gLen + gLen + 2 + r + r + r + r + linkLen + linkLen) lenCr0 *
       Assn.block (q0 + gLen + gLen + gLen + 2 + r + r + r + r + linkLen + linkLen + lenCr0) 2) := by
  intro q0
  rw [show 3 * gLen + 4 * r + 2 * linkLen + lenCr0 + 11 =
      7 + (gLen + (gLen + (gLen + (2 + (r + (r + (r + (r + (linkLen + (linkLen + (lenCr0 + 2))))))))))) by wr_omega]
  simp only [Assn.block_add]
  have e1 : hp3b + 7 = q0 := rfl
  simp only [e1]; ac_rfl

private lemma lhRun_s3c1_pad_le_block (p total len : ℕ) (xs : List ℕ)
    (hxs : xs.length = len) (hle : len ≤ total) :
    Assn.list p xs * Assn.free (p + len) (total - len) ≤ Assn.block p total := by
  calc _ ≤ Assn.block p len * Assn.block (p + len) (total - len) :=
        mul_le_mul' (Assn.list_le_block hxs) (Assn.free_le_block _ _)
    _ = Assn.block p total := by rw [← Assn.block_add, Nat.add_sub_cancel' hle]

private lemma lhRun_s3c1_reassoc
    (hH xB yB lB pcA pcB r0V cL bRot tXB tYB bX0 bY0 bX1 bY1 tPCA tPCB : Assn) :
    hH * (xB * yB * lB * pcA * pcB * r0V * cL) *
      (bRot * tXB * tYB * bX0 * bY0 * bX1 * bY1 * tPCA * tPCB) =
    (hH * bRot * (xB * tXB) * (yB * tYB) * lB * bX0 * bY0) *
      (bX1 * bY1 * (pcA * tPCA) * (pcB * tPCB) * r0V * cL) := by
  ac_rfl

private lemma lhRun_s3c1_fits_bundle {w hp3b gLen r linkLen lenCr0 cylLen rem : ℕ}
    (hg : gLen ≤ cylLen) (hr : 4 * r ≤ cylLen) (hr0 : lenCr0 ≤ cylLen)
    (hSp : hp3b + (10 * cylLen + 2 * linkLen + 40) + rem < 2 ^ w) :
    let q0 := hp3b + 7
    let p1 := q0 + gLen
    let p2 := p1 + gLen
    let p3 := p2 + gLen
    let p4 := p3 + 2
    let p5 := p4 + r
    let p6 := p5 + r
    let p7 := p6 + r
    let p8 := p7 + r
    let p9 := p8 + linkLen
    let p10 := p9 + linkLen
    let p11 := p10 + lenCr0
    hp3b + 7 < 2 ^ w ∧
    p1 < 2 ^ w ∧ p2 < 2 ^ w ∧ p3 < 2 ^ w ∧ p4 < 2 ^ w ∧
    p5 < 2 ^ w ∧ p6 < 2 ^ w ∧ p7 < 2 ^ w ∧ p8 < 2 ^ w ∧
    p9 < 2 ^ w ∧ p10 < 2 ^ w ∧ p11 < 2 ^ w ∧ p11 + 2 < 2 ^ w ∧
    3 * gLen + 4 * r + 2 * linkLen + lenCr0 + 11 ≤ 10 * cylLen + 2 * linkLen + 40 := by
  dsimp only; wr_omega

private lemma lhRun_s3c1_cost_le {r gLen linkLen lenCr0 cylLen : ℕ}
    (hr : 4 * r ≤ cylLen) (hg : gLen ≤ cylLen) (hr0 : lenCr0 ≤ cylLen) :
    lhRunCropFamCost r gLen linkLen lenCr0 + 300 ≤ 1500 * cylLen + 300 * linkLen + 1200 := by
  dsimp only [lhRunCropFamCost, cropExtractBanksCost, cropMapIdxSliceCost]
  wr_omega

private lemma lhRun_s3c1_gLen_le (idx : Lemma107Idx) (hf : LhRunCropFacts idx) :
    (letterHandleCropDet idx).ring.Ω_g.length ≤ idx.cylEnc.length := by
  have hCg_le := (lhRunCrop_cyl_dims idx hf).2.2.2.2.2.2.1
  have hrc_Ω := hf.hCrop.2.2.2.2.2.1
  let g_fin : Fin idx.s := ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩
  let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded g_fin) (idx.hN.avoids_center g_fin)
  have h1 : (letterHandleCropDet idx).ring.Ω_g.length = F_g.length := by
    rw [hrc_Ω, List.length_map]; unfold alignCycleBySideDet lcOrientDir
    split_ifs <;> simp [Map.reverseCycle, F_g]
  have h2 : F_g.length ≤ (idx.C g_fin).verts.length := by
    have htr := lhRun_traceCycle_cyl_eq idx.T idx.hR hf.hCyl idx.arcChoice idx.hN idx.P g_fin
    have h3 := congrArg List.length htr
    simp only [traceCycleDet, List.length_map, List.length_range] at h3
    have h4 : (traceCycleNodeIdxs (idx.C g_fin)
        (fun v => decide ((lcNodeMaskDet idx.T.map idx.S.graph.n).getD v 0 ≠ 0))).length ≤
        (idx.C g_fin).verts.length := by
      unfold traceCycleNodeIdxs
      calc _ ≤ (List.range (idx.C g_fin).verts.length).length := List.length_filter_le _ _
        _ = (idx.C g_fin).verts.length := List.length_range
    dsimp only [F_g] at h3 ⊢
    wr_omega
  dsimp only [g_fin] at h2
  wr_omega

/-! ## 3. Verification -/

set_option maxHeartbeats 600000 in
public theorem lhRunCropStage3C1_meets {w : ℕ} {p : Program}
    {fn fam : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage3C1 fam))
    (hFam : Meets w p fam ((lhRunCropFamSpec w).withCost fun x _ =>
      lhRunCropFamCost x.idx.r (letterHandleCropDet x.idx).ring.Ω_g.length
        x.idx.linkEnc.length (x.idx.C ⟨x.idx.c + 1, x.facts.hr0_lt⟩).verts.length)) :
    Meets w p fn ((lhRunCropStage3C1Spec w).withCost fun x _ =>
      lhRunCropS3C1Cost x.idx.cylEnc.length x.idx.linkEnc.length) := by
  sep_enter x with hS2Fits hS3AFits hvInvL heInvL hvInvOk heInvOk hpCyl hpLink hpHdr hpS2 hpS3A hSpFit h2cyl
  rcases x with ⟨idx, hf, s2, s3a, vInv, eInv, rem⟩
  dsimp only [lhRunCropStage3C1Spec, Spec.withCost, lhRunCropS3CSpace, lhRunCropS3C1Cost] at *
  have hDims := lhRunCrop_cyl_dims idx hf
  have hCr0_le := hDims.2.2.2.2.2.2.2.1
  have hls_le := hDims.2.2.2.2.2.2.2.2.1
  have h4r_le := hDims.2.2.2.2.2.2.2.2.2.1
  have hls_eq := hDims.2.2.2.2.2.2.2.2.2.2
  clear hDims
  have hgLen_le : (letterHandleCropDet idx).ring.Ω_g.length ≤ idx.cylEnc.length :=
    lhRun_s3c1_gLen_le idx hf
  have hpB0 := hS2Fits.2.1
  have hpPts := hS2Fits.2.2.1
  have hpOmG := hS2Fits.2.2.2.2.1
  have hpVInv := hS3AFits.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpEInv := hS3AFits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  let r0 := idx.c + 1
  let Cr0 := idx.C ⟨r0, hf.hr0_lt⟩
  have hcyl_eq : idx.cylEnc = encParts ls := rfl
  have hr0_lt := hf.hr0_lt
  have hstCr0V_le : partStart ls (9 + r0) + Cr0.verts.length ≤ idx.cylEnc.length := by
    have := partStart_add_le ls (i := 9 + r0) (by dsimp only [ls]; wr_omega)
    rwa [cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨r0, hf.hr0_lt⟩,
      ← hcyl_eq] at this
  generalize hcr_def : letterHandleCropDet idx = cr at *
  generalize hrc_def : cr.ring = rc at *
  generalize hcylLen : idx.cylEnc.length = cylLen at *
  generalize hlinkLen : idx.linkEnc.length = linkLen at *
  generalize hstCr0V : partStart ls (9 + r0) = stCr0V at *
  have hHdrL : (lhRunCropHdrList idx hf pCyl).length = 19 := by simp [lhRunCropHdrList]
  have hS2L : (s2.toList idx).length = 9 := rfl
  have hS3AL : s3a.toList.length = 18 := rfl
  generalize hHdrList_def : lhRunCropHdrList idx hf pCyl = hdrList at *
  generalize hS2List_def : s2.toList idx = s2List at *
  generalize hS3AList_def : s3a.toList = s3aList at *
  have hH16 : hdrList[16]'(by wr_omega) = pCyl + stCr0V := by subst hdrList; rw [← hstCr0V]; rfl
  have hH18 : hdrList[18]'(by wr_omega) = Cr0.verts.length := by subst hdrList; rfl
  have hB0 : s2List[0]'(by wr_omega) = rc.Ω_g.length := by
    subst s2List; exact (lhRun_s2_get0 s2 idx _).trans (by rw [hcr_def, hrc_def])
  have hB2 : s2List[2]'(by wr_omega) = s2.pB0 := by
    subst s2List; exact lhRun_s3c1_s2_get2 s2 idx _
  have hB3 : s2List[3]'(by wr_omega) = s2.pPts := by
    subst s2List; exact lhRun_s2_get3 s2 idx _
  have hB5 : s2List[5]'(by wr_omega) = s2.pOmG := by
    subst s2List; exact lhRun_s2_get5 s2 idx _
  have hA13 : s3aList[13]'(by wr_omega) = s3a.pVInv := by subst s3aList; rfl
  have hA14 : s3aList[14]'(by wr_omega) = s3a.pEInv := by subst s3aList; rfl
  generalize hgLen_def : rc.Ω_g.length = gLenV at *
  generalize hlenCr0_def : Cr0.verts.length = lenCr0V at *
  let q0V := hp3b + 7
  let used := 3 * gLenV + 4 * idx.r + 2 * linkLen + lenCr0V + 11
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hused_le⟩ :=
    lhRun_s3c1_fits_bundle (w := w) (hp3b := hp3b) (rem := rem) hgLen_le h4r_le hCr0_le hSpFit
  -- Read header and handoff pointers
  sep_step; rw [hH16]
  sep_step; rw [hH18]
  sep_step; rw [hB0]
  sep_step; rw [hB2]
  sep_step; rw [hB3]
  sep_step; rw [hB5]
  sep_step; rw [hA13]
  sep_step; rw [hA14]
  -- Compute buffer pointers
  iterate 14 sep_step
  -- Split free space at hp3b
  sep_apply (lhRun_free_split hp3b used (10 * cylLen + 2 * linkLen + 40 + rem) (by wr_omega))
  sep_apply (lhRun_s3c1_free_split hp3b gLenV idx.r linkLen lenCr0V)
  -- Split Cr0.verts out of pCyl
  have hSplitCr0 := lhRun_encParts_split1 pCyl ls (i := 9 + r0) (by dsimp only [ls]; wr_omega)
  dsimp only at hSplitCr0
  rw [cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨r0, hf.hr0_lt⟩,
    ← hcyl_eq, hstCr0V] at hSplitCr0
  sep_apply hSplitCr0
  -- Call lhRunCropFam
  have hFam' := lhRun_meets_fix hFam ⟨idx, hf, vInv, eInv⟩
  dsimp only [lhRunCropFamSpec, Spec.withCost] at hFam'
  rw [hcr_def, hrc_def, hlinkLen, hgLen_def, hlenCr0_def] at hFam'
  clear hFam
  have hpCr0V_f : pCyl + stCr0V + lenCr0V < 2 ^ w := by wr_omega
  have h2gLen_f : 2 * gLenV < 2 ^ w := by wr_omega
  have hw10 : 10 < 2 ^ w := by wr_omega
  sep_step from ()
  clear hFam'
  try subst pXSubB
  try subst pLensB
  try subst pBY0
  try subst pBX1
  try subst pBY1
  try subst pPcropA
  try subst pR0Verts
  -- Reassemble pCyl
  sep_apply hSplitCr0.symm
  -- Write 7-word handoff table at hp3b
  sep_apply (lhRun_s3c1_free_list7 hp3b)
  iterate 7 (sep_step; dsimp only [List.set])
  -- Package outputs and prove block bound
  let pRot3_v := q0V
  let pXSubB_v := pRot3_v + gLenV
  let pYSubB_v := pXSubB_v + gLenV
  let pLensB_v := pYSubB_v + gLenV
  let pBX0_v := pLensB_v + 2
  let pBY0_v := pBX0_v + idx.r
  let pBX1_v := pBY0_v + idx.r
  let pBY1_v := pBX1_v + idx.r
  let pPcropA_v := pBY1_v + idx.r
  let pPcropB_v := pPcropA_v + linkLen
  let pR0Verts_v := pPcropB_v + linkLen
  let pCropLens_v := pR0Verts_v + lenCr0V
  let s3c : LhRunCropS3CPtrs :=
    { pXSubB := pXSubB_v, pYSubB := pYSubB_v, pLensB := pLensB_v,
      pPcropA := pPcropA_v, pPcropB := pPcropB_v,
      pR0Verts := pR0Verts_v, pCropLens := pCropLens_v }
  let junk3c : Assn :=
    Assn.block pRot3_v gLenV *
    Assn.free (s3c.pXSubB + (cr.X_sub 1).length) (gLenV - (cr.X_sub 1).length) *
    Assn.free (s3c.pYSubB + (cr.Y_sub 1).length) (gLenV - (cr.Y_sub 1).length) *
    Assn.block pBX0_v idx.r *
    Assn.block pBY0_v idx.r *
    Assn.block pBX1_v idx.r *
    Assn.block pBY1_v idx.r *
    Assn.free (s3c.pPcropA + (cr.P_crop 0).encode.length) (linkLen - (cr.P_crop 0).encode.length) *
    Assn.free (s3c.pPcropB + (cr.P_crop 1).encode.length) (linkLen - (cr.P_crop 1).encode.length)
  have hXB_le : (cr.X_sub 1).length ≤ gLenV := by assumption
  have hYB_le : (cr.Y_sub 1).length ≤ gLenV := by assumption
  have hPA_le : (cr.P_crop 0).encode.length ≤ linkLen := by assumption
  have hPB_le : (cr.P_crop 1).encode.length ≤ linkLen := by assumption
  have hr0_len_eq : (lhRing idx (idx.c + 1)).verts.length = lenCr0V := by
    simpa [lhRing, hf.hr0_lt] using hlenCr0_def
  have hret_eq : hp3c = hp3b + used := by
    dsimp only [used]; wr_omega
  have hj3c_le : Assn.list hp3b s3c.toList * lhRunCropS3CTabs idx s3c * junk3c ≤
      Assn.block hp3b (hp3b + used - hp3b) := by
    rw [Nat.add_sub_cancel_left]
    dsimp only [used]
    rw [lhRun_s3c1_block_split hp3b gLenV idx.r linkLen lenCr0V]
    dsimp only [lhRunCropS3CTabs, junk3c]
    rw [hcr_def, hrc_def]
    have hH : Assn.list hp3b s3c.toList ≤ Assn.block hp3b 7 := Assn.list_le_block rfl
    have hXB := lhRun_s3c1_pad_le_block s3c.pXSubB gLenV (cr.X_sub 1).length (cr.X_sub 1) rfl hXB_le
    have hYB := lhRun_s3c1_pad_le_block s3c.pYSubB gLenV (cr.Y_sub 1).length (cr.Y_sub 1) rfl hYB_le
    have hLB : Assn.list s3c.pLensB [(cr.X_sub 1).length, (cr.Y_sub 1).length] ≤
        Assn.block s3c.pLensB 2 := Assn.list_le_block rfl
    have hPA := lhRun_s3c1_pad_le_block s3c.pPcropA linkLen (cr.P_crop 0).encode.length
      (cr.P_crop 0).encode rfl hPA_le
    have hPB := lhRun_s3c1_pad_le_block s3c.pPcropB linkLen (cr.P_crop 1).encode.length
      (cr.P_crop 1).encode rfl hPB_le
    have hR0 : Assn.list s3c.pR0Verts
        ((lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0) ≤
        Assn.block s3c.pR0Verts lenCr0V :=
      Assn.list_le_block (by simp [hr0_len_eq])
    have hCL : Assn.list s3c.pCropLens [(cr.P_crop 0).encode.length, (cr.P_crop 1).encode.length] ≤
        Assn.block s3c.pCropLens 2 := Assn.list_le_block rfl
    have hBlkA := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
      hH (le_refl (Assn.block pRot3_v gLenV))) hXB) hYB) hLB)
      (le_refl (Assn.block pBX0_v idx.r))) (le_refl (Assn.block pBY0_v idx.r))
    have hBlkB := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
      (le_refl (Assn.block pBX1_v idx.r)) (le_refl (Assn.block pBY1_v idx.r))) hPA) hPB) hR0) hCL
    refine le_trans (le_of_eq ?_) (mul_le_mul' hBlkA hBlkB)
    exact lhRun_s3c1_reassoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hs3cFits : s3c.Fits idx w := by
    dsimp only [LhRunCropS3CPtrs.Fits]
    rw [hcr_def, hr0_len_eq]
    dsimp only [s3c, pXSubB_v, pYSubB_v, pLensB_v, pPcropA_v, pPcropB_v, pR0Verts_v, pCropLens_v,
      pBY1_v, pBX1_v, pBY0_v, pBX0_v, pRot3_v, q0V]
    wr_omega
  have hcost : lhRunCropFamCost idx.r gLenV linkLen lenCr0V + 300 ≤
      1500 * cylLen + 300 * linkLen + 1200 :=
    lhRun_s3c1_cost_le h4r_le hgLen_le hCr0_le
  have hrem_end : 10 * cylLen + 2 * linkLen + 40 + rem - used =
      hp3b + (10 * cylLen + 2 * linkLen + 40) + rem - (hp3b + used) := by wr_omega
  rw [hret_eq, hrem_end]
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    Expr.size]
  sep_exists pCyl, pLink, pHdr, pS2, pS3A, hp3b, s3c, junk3c
  dsimp only [lhRunCropS3CTabs, junk3c, s3c, LhRunCropS3CPtrs.toList,
    pCropLens_v, pR0Verts_v, pPcropB_v, pPcropA_v, pBY1_v, pBX1_v, pBY0_v, pBX0_v,
    pLensB_v, pYSubB_v, pXSubB_v, pRot3_v, q0V]
  rw [hcr_def, hrc_def]
  sep_entail

end MinorDecomp
