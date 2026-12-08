/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropS2A
public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropRing3
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Assembly Part 2B & Combined Stage 2 (`BandAlgoLetterHandleRunCropS2`)

Implements and verifies:
1. `lhRunCropStage2B`: calls `lhRunCropMasks`, writes `pS2[6..8]`, and returns `hp2`.
2. `lhRunCropStage2`: composes `lhRunCropStage2A` and `lhRunCropStage2B`, leaving `pCyl`, `pHdr`,
   `pS1`, `lhRunCropS1Tabs`, `pS2`, and `lhRunCropS2Tabs` plus opaque `junk2` bounded by
   `Assn.block hp1 (hp2 - hp1)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Live pointers produced by Stage 2B (`vMask_g`, `eMask_g`, `mCI0Old`). -/
structure LhRunCropS2BPtrs where
  pVMask : ℕ
  pEMask : ℕ
  pMCI0Old : ℕ

/-- The 3-word suffix written to `pS2 + 6..8` by Stage 2B. -/
def LhRunCropS2BPtrs.toList (b : LhRunCropS2BPtrs) : List ℕ :=
  [b.pVMask, b.pEMask, b.pMCI0Old]

/-- Word-fit conditions for `LhRunCropS2BPtrs`. -/
def LhRunCropS2BPtrs.Fits (b : LhRunCropS2BPtrs) (idx : Lemma107Idx) (w : ℕ) : Prop :=
  b.pVMask + idx.S.graph.n < 2 ^ w ∧
  b.pEMask + idx.S.graph.m < 2 ^ w ∧
  b.pMCI0Old + idx.S.graph.n < 2 ^ w

/-- The 3 live Stage 2B tables. -/
noncomputable def lhRunCropS2BTabs (idx : Lemma107Idx) (b : LhRunCropS2BPtrs) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  Assn.list b.pVMask rc.vMask_g *
  Assn.list b.pEMask rc.eMask_g *
  Assn.list b.pMCI0Old rc.mCI0Old

/-- Input bundle for Stage 2B. -/
structure LhRunCropStage2BIn where
  idx : Lemma107Idx
  facts : LhRunCropFacts idx
  s1 : LhRunCropS1Ptrs
  s2a : LhRunCropS2APtrs
  rem : ℕ

/-- Stage 2B: runs `lhRunCropMasks` from `q2`, writes `pS2[6..8]`, and returns `hp2`. -/
wram_def lhRunCropStage2B (masks : ℕ) (pCyl, pHdr, pS1, pS2, q2) {
  nc := mem[pHdr + 2]
  n := mem[pHdr + 3]
  m := mem[pHdr + 4]
  FT := mem[pHdr + 10]
  centerFlag := mem[pHdr + 12]
  lenCg := mem[pHdr + 15]
  pCr0V := mem[pHdr + 16]
  pCr0E := mem[pHdr + 17]
  lenCr0 := mem[pHdr + 18]
  pLbt := mem[pS1 + 0]
  pT0 := mem[pS1 + 1]
  pT1 := mem[pS1 + 2]
  pT2 := mem[pS1 + 3]
  pIsNode := mem[pS1 + 5]
  pVF := mem[pS1 + 8]
  pVO := mem[pS1 + 9]
  pEF := mem[pS1 + 10]
  pEO := mem[pS1 + 11]
  pEdgeCell := mem[pS1 + 12]
  pChordTab := mem[pS1 + 13]
  pShrunk := mem[pS1 + 14]
  gLen := mem[pS2 + 0]
  pOmG := mem[pS2 + 5]
  pOnC1 := pS2 + 9 + 2 * lenCg
  pSideIn := pOnC1 + FT
  pVMask := q2
  pEMask := pVMask + n
  pTmpR0 := pEMask + m
  pGamR0 := pTmpR0 + lenCr0
  pOnC2 := pGamR0 + lenCr0
  pTank2 := pOnC2 + FT
  pCycA2 := pTank2 + 2 * FT
  pOmR0 := pCycA2 + lenCr0
  pMCI0Old := pOmR0 + lenCr0
  hp2 := pMCI0Old + n
  r2 := masks(nc, n, m, FT, centerFlag, gLen, pCr0V, pCr0E, lenCr0,
    pT0, pT1, pT2, pLbt, pIsNode, pEdgeCell, pChordTab,
    pVF, pVO, pEF, pEO, pShrunk, pSideIn, pOnC1, pOmG,
    pVMask, pEMask, pTmpR0, pGamR0, pOnC2, pTank2, pCycA2, pOmR0, pMCI0Old)
  mem[pS2 + 6] := pVMask
  mem[pS2 + 7] := pEMask
  mem[pS2 + 8] := pMCI0Old
  return hp2
}

/-- Specification of `lhRunCropStage2B`. -/
noncomputable def lhRunCropStage2BSpec (w : ℕ) : Spec LhRunCropStage2BIn where
  pre := fun x args =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    let g := idx.c + Wall.lemma106L idx.p + 1
    let lenCg := (idx.C ⟨g, hf.hg_lt⟩).verts.length
    let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨g, hf.hg_lt⟩) (idx.hN.avoids_center ⟨g, hf.hg_lt⟩)
    let rc := (letterHandleCropDet idx).ring
    ⨆ (pCyl : ℕ) (pHdr : ℕ) (pS1 : ℕ) (pS2 : ℕ) (q2 : ℕ),
      ⌜args = [pCyl, pHdr, pS1, pS2, q2] ∧
        x.s1.Fits idx w ∧ x.s2a.Fits idx w ∧
        pCyl + cylLen < 2 ^ w ∧
        pHdr + 19 < 2 ^ w ∧
        pS1 + 15 < 2 ^ w ∧
        pS2 + 9 < 2 ^ w ∧
        pS2 + 9 + 2 * lenCg + idx.T.map.F < 2 ^ w ∧
        pS2 + 9 + 2 * lenCg + idx.T.map.F + idx.T.map.F < 2 ^ w ∧
        q2 + lhRunCropS2BSpace cylLen + x.rem < 2 ^ w ∧
        2 * cylLen + 100 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pS1 x.s1.toList *
      lhRunCropS1Tabs idx x.s1 *
      Assn.list pS2 (x.s2a.toList idx) *
      Assn.free (pS2 + 6) 3 *
      Assn.list x.s2a.pOmG rc.Ω_g *
      Assn.list (pS2 + 9 + 2 * lenCg) (cycleMarkArray idx.T.map.toMap F_g) *
      Assn.list (pS2 + 9 + 2 * lenCg + idx.T.map.F) rc.sideIn_g *
      Assn.free q2 (lhRunCropS2BSpace cylLen + x.rem)
  post := fun x args ret =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    let g := idx.c + Wall.lemma106L idx.p + 1
    let lenCg := (idx.C ⟨g, hf.hg_lt⟩).verts.length
    let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨g, hf.hg_lt⟩) (idx.hN.avoids_center ⟨g, hf.hg_lt⟩)
    let rc := (letterHandleCropDet idx).ring
    ⨆ (pCyl : ℕ) (pHdr : ℕ) (pS1 : ℕ) (pS2 : ℕ) (q2 : ℕ) (s2b : LhRunCropS2BPtrs) (junk2b : Assn),
      ⌜args = [pCyl, pHdr, pS1, pS2, q2] ∧
        q2 ≤ ret ∧
        ret ≤ q2 + lhRunCropS2BSpace cylLen ∧
        s2b.Fits idx w ∧
        (lhRunCropS2BTabs idx s2b * junk2b ≤ Assn.block q2 (ret - q2))⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pS1 x.s1.toList *
      lhRunCropS1Tabs idx x.s1 *
      Assn.list pS2 (x.s2a.toList idx) *
      Assn.list (pS2 + 6) s2b.toList *
      Assn.list x.s2a.pOmG rc.Ω_g *
      Assn.list (pS2 + 9 + 2 * lenCg) (cycleMarkArray idx.T.map.toMap F_g) *
      Assn.list (pS2 + 9 + 2 * lenCg + idx.T.map.F) rc.sideIn_g *
      lhRunCropS2BTabs idx s2b *
      junk2b *
      Assn.free ret (q2 + lhRunCropS2BSpace cylLen + x.rem - ret)

/-- Combined Stage 2: calls Stage 2A then Stage 2B, returning `hp2`. -/
wram_def lhRunCropStage2 (stage2A stage2B : ℕ) (pCyl, r, pHdr, pS1, hp1) {
  q2 := stage2A(pCyl, r, pHdr, pS1, hp1)
  hp2 := stage2B(pCyl, pHdr, pS1, hp1, q2)
  return hp2
}

/-- Specification of combined `lhRunCropStage2`. -/
noncomputable def lhRunCropStage2Spec (w : ℕ) : Spec LhRunCropStage2In where
  pre := fun x args =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    ⨆ (pCyl : ℕ) (pHdr : ℕ) (pS1 : ℕ) (hp1 : ℕ),
      ⌜args = [pCyl, idx.r, pHdr, pS1, hp1] ∧
        x.s1.Fits idx w ∧
        pCyl + cylLen < 2 ^ w ∧
        pHdr + 19 < 2 ^ w ∧
        pS1 + 15 < 2 ^ w ∧
        hp1 + lhRunCropS2Space cylLen + x.rem < 2 ^ w ∧
        2 * cylLen + 100 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pS1 x.s1.toList *
      lhRunCropS1Tabs idx x.s1 *
      Assn.free hp1 (lhRunCropS2Space cylLen + x.rem)
  post := fun x args ret =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    ⨆ (pCyl : ℕ) (pHdr : ℕ) (pS1 : ℕ) (hp1 : ℕ) (s2 : LhRunCropS2Ptrs) (junk2 : Assn),
      ⌜args = [pCyl, idx.r, pHdr, pS1, hp1] ∧
        hp1 + 9 ≤ ret ∧
        ret ≤ hp1 + lhRunCropS2Space cylLen ∧
        s2.Fits idx w ∧
        (Assn.list hp1 (s2.toList idx) * lhRunCropS2Tabs idx s2 * junk2 ≤ Assn.block hp1 (ret - hp1))⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pS1 x.s1.toList *
      lhRunCropS1Tabs idx x.s1 *
      Assn.list hp1 (s2.toList idx) *
      lhRunCropS2Tabs idx s2 *
      junk2 *
      Assn.free ret (hp1 + lhRunCropS2Space cylLen + x.rem - ret)

end

/-! ### Top-level split, block, and fit helpers for Stage 2B -/

private noncomputable def lhRunCropS2BS1Rest (idx : Lemma107Idx) (s1 : LhRunCropS1Ptrs) : Assn :=
  Assn.list s1.pLabT (nodeMapLabTable idx.T.map) *
  Assn.list s1.pPF (idx.R.cells.map Cell.ports).flatten *
  Assn.free (s1.pPF + (idx.R.cells.map Cell.ports).flatten.length)
    (idx.R.encode.length - (idx.R.cells.map Cell.ports).flatten.length) *
  Assn.list s1.pPO (csrListOffs (idx.R.cells.map Cell.ports)) *
  Assn.free (s1.pVF + (idx.R.cells.map Cell.verts).flatten.length)
    (idx.R.encode.length - (idx.R.cells.map Cell.verts).flatten.length) *
  Assn.free (s1.pEF + (idx.R.cells.map Cell.edges).flatten.length)
    (idx.R.encode.length - (idx.R.cells.map Cell.edges).flatten.length)

private lemma lhRun_s2b_free (q2 n m lenCr0 FT : ℕ) :
    Assn.free q2 (2 * n + m + 4 * lenCr0 + 3 * FT) =
      Assn.free q2 n * Assn.free (q2 + n) m *
      Assn.free (q2 + n + m) lenCr0 * Assn.free (q2 + n + m + lenCr0) lenCr0 *
      Assn.free (q2 + n + m + 2 * lenCr0) FT * Assn.free (q2 + n + m + 2 * lenCr0 + FT) (FT + FT) *
      Assn.free (q2 + n + m + 2 * lenCr0 + 3 * FT) lenCr0 *
      Assn.free (q2 + n + m + 3 * lenCr0 + 3 * FT) lenCr0 *
      Assn.free (q2 + n + m + 4 * lenCr0 + 3 * FT) n := by
  rw [show 2 * n + m + 4 * lenCr0 + 3 * FT =
      n + (m + (lenCr0 + (lenCr0 + (FT + ((FT + FT) + (lenCr0 + (lenCr0 + n))))))) by wr_omega]
  simp only [lhRun_free_split_add]
  have e1 : q2 + n + m + lenCr0 + lenCr0 = q2 + n + m + 2 * lenCr0 := by wr_omega
  have e2 : q2 + n + m + 2 * lenCr0 + FT + (FT + FT) = q2 + n + m + 2 * lenCr0 + 3 * FT := by wr_omega
  have e3 : q2 + n + m + 2 * lenCr0 + 3 * FT + lenCr0 = q2 + n + m + 3 * lenCr0 + 3 * FT := by wr_omega
  have e4 : q2 + n + m + 3 * lenCr0 + 3 * FT + lenCr0 = q2 + n + m + 4 * lenCr0 + 3 * FT := by wr_omega
  simp only [e1, e2, e3, e4, mul_assoc]

private lemma lhRun_s2b_block_mid (p lenCr0 FT : ℕ) :
    Assn.block p lenCr0 * Assn.block (p + lenCr0) lenCr0 *
    Assn.block (p + 2 * lenCr0) FT * Assn.block (p + 2 * lenCr0 + FT) (FT + FT) *
    Assn.block (p + 2 * lenCr0 + 3 * FT) lenCr0 *
    Assn.block (p + 3 * lenCr0 + 3 * FT) lenCr0 =
    Assn.block p (4 * lenCr0 + 3 * FT) := by
  rw [show 4 * lenCr0 + 3 * FT = lenCr0 + (lenCr0 + (FT + ((FT + FT) + (lenCr0 + lenCr0)))) by wr_omega]
  simp only [Assn.block_add]
  have e1 : p + lenCr0 + lenCr0 = p + 2 * lenCr0 := by wr_omega
  have e2 : p + 2 * lenCr0 + FT + (FT + FT) = p + 2 * lenCr0 + 3 * FT := by wr_omega
  have e3 : p + 2 * lenCr0 + 3 * FT + lenCr0 = p + 3 * lenCr0 + 3 * FT := by wr_omega
  simp only [e1, e2, e3, mul_assoc]

private lemma lhRun_s2b_block_full (q2 n m lenCr0 FT : ℕ) :
    Assn.block q2 (2 * n + m + 4 * lenCr0 + 3 * FT) =
      (Assn.block q2 n * Assn.block (q2 + n) m * Assn.block (q2 + n + m + 4 * lenCr0 + 3 * FT) n) *
      Assn.block (q2 + n + m) (4 * lenCr0 + 3 * FT) := by
  rw [show 2 * n + m + 4 * lenCr0 + 3 * FT = n + (m + ((4 * lenCr0 + 3 * FT) + n)) by wr_omega]
  simp only [Assn.block_add]; ac_rfl

private lemma lhRun_s2b_fits {pCyl q2 stCr0V stCr0E lenCr0 FT n m cylLen rem W : ℕ}
    (hpCyl : pCyl + cylLen < W) (hV : stCr0V + lenCr0 ≤ cylLen) (hE : stCr0E + lenCr0 ≤ cylLen)
    (hsz : 2 * n + m + 4 * lenCr0 + 3 * FT ≤ 11 * cylLen + 25)
    (hSp : q2 + (11 * cylLen + 25) + rem < W) :
    pCyl + stCr0V + lenCr0 < W ∧ pCyl + stCr0E + lenCr0 < W ∧
    q2 + n < W ∧ q2 + n + m < W ∧
    q2 + n + m + lenCr0 < W ∧ q2 + n + m + lenCr0 + lenCr0 < W ∧
    q2 + n + m + 2 * lenCr0 + FT < W ∧ q2 + n + m + 2 * lenCr0 + FT + FT + FT < W ∧
    q2 + n + m + 2 * lenCr0 + 3 * FT + lenCr0 < W ∧
    q2 + n + m + 3 * lenCr0 + 3 * FT + lenCr0 < W ∧
    q2 + n + m + 4 * lenCr0 + 3 * FT + n < W := by
  wr_omega

private lemma lhRun_free_chunk3 (p : ℕ) :
    Assn.free p 3 = Assn.list p [0, 0, 0] := rfl

private lemma lhRun_s2a_toList_get0 (s2a : LhRunCropS2APtrs) (idx : Lemma107Idx)
    (h : 0 < (s2a.toList idx).length) :
    (s2a.toList idx)[0]'h = (letterHandleCropDet idx).ring.Ω_g.length := by
  unfold LhRunCropS2APtrs.toList; rfl

private lemma lhRun_s2a_toList_get5 (s2a : LhRunCropS2APtrs) (idx : Lemma107Idx)
    (h : 5 < (s2a.toList idx).length) :
    (s2a.toList idx)[5]'h = s2a.pOmG := by
  unfold LhRunCropS2APtrs.toList; rfl

set_option maxHeartbeats 600000 in
public theorem lhRunCropStage2B_meets {w : ℕ} {p : Program}
    {fn masks : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage2B masks))
    (hMK : Meets w p masks ((lhRunCropMasksSpec w).withCost fun x _ =>
      lhRunCropMasksCost x.idx.T.map.F x.idx.R.encode.length x.idx.R.cells.length
        (x.idx.C ⟨x.idx.c + Wall.lemma106L x.idx.p + 1, x.facts.hg_lt⟩).verts.length
        (x.idx.C ⟨x.idx.c + 1, x.facts.hr0_lt⟩).verts.length)) :
    Meets w p fn ((lhRunCropStage2BSpec w).withCost fun x _ =>
      lhRunCropS2BCost x.idx.cylEnc.length) := by
  sep_enter x with hS1Fits hS2AFits hpCyl hpHdr hpS1 hpS2 hOnCFit hSideFit hSpFit h2cyl
  rcases x with ⟨idx, hf, s1, s2a, rem⟩
  dsimp only [lhRunCropStage2BSpec, Spec.withCost, lhRunCropS2BSpace, lhRunCropS2BCost] at *
  have hdims := lhRunCrop_cyl_dims idx hf
  have hR_le := hdims.1
  have hn_le := hdims.2.1
  have hm_le := hdims.2.2.1
  have hFT_le := hdims.2.2.2.1
  have hnc_le := hdims.2.2.2.2.1
  have hCg_le := hdims.2.2.2.2.2.2.1
  have hCr0_le := hdims.2.2.2.2.2.2.2.1
  have hls_le := hdims.2.2.2.2.2.2.2.2.1
  have hls_eq := hdims.2.2.2.2.2.2.2.2.2.2
  clear hdims
  have hS1F := hS1Fits
  dsimp only [LhRunCropS1Ptrs.Fits] at hS1F
  have hpLbt := hS1F.1
  have hpT0 := hS1F.2.1
  have hpT1 := hS1F.2.2.1
  have hpT2 := hS1F.2.2.2.1
  have hpIsNode := hS1F.2.2.2.2.2.1
  have hpVF := hS1F.2.2.2.2.2.2.2.2.1
  have hpVO := hS1F.2.2.2.2.2.2.2.2.2.1
  have hpEF := hS1F.2.2.2.2.2.2.2.2.2.2.1
  have hpEO := hS1F.2.2.2.2.2.2.2.2.2.2.2.1
  have hpEC := hS1F.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpCh := hS1F.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpSh := hS1F.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hS1F
  have hpOmG_fit := hS2AFits.2.2.2.2
  have hrc_Ω := hf.hCrop.2.2.2.2.2.1
  have hrc_vMask := hf.hCrop.2.2.2.2.2.2.2.2.2.1
  have hrc_eMask := hf.hCrop.2.2.2.2.2.2.2.2.2.2.1
  have hrc_mCI0Old := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.1
  generalize hrc_def : (letterHandleCropDet idx).ring = rc at *
  wr_set ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P with hls_def
  have hcyl_eq : idx.cylEnc = encParts ls := rfl
  let g := idx.c + Wall.lemma106L idx.p + 1
  let r0 := idx.c + 1
  let Cg := idx.C ⟨g, hf.hg_lt⟩
  let Cr0 := idx.C ⟨r0, hf.hr0_lt⟩
  let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨g, hf.hg_lt⟩) (idx.hN.avoids_center ⟨g, hf.hg_lt⟩)
  have hΩ_g_len : rc.Ω_g.length = F_g.length := by
    rw [hrc_Ω, List.length_map]; unfold alignCycleBySideDet lcOrientDir
    split_ifs <;> simp [Map.reverseCycle, F_g]
  have hvMask_len : rc.vMask_g.length = idx.S.graph.n := by
    rw [hrc_vMask]; unfold innerSideVertMask; exact markListMask_length ..
  have heMask_len : rc.eMask_g.length = idx.S.graph.m := by
    rw [hrc_eMask]; unfold innerSideEdgeMask; exact markListMask_length ..
  have hmCI0Old_len : rc.mCI0Old.length = idx.S.graph.n := by
    rw [hrc_mCI0Old]; simp [closedInnerVertMask, orMasks]
  clear hrc_Ω hrc_vMask hrc_eMask hrc_mCI0Old
  have hr0_lt := hf.hr0_lt
  have hCr0_edges := hf.hCr0_edges
  have hspCr0 := lhRun_encParts_split2 pCyl ls (i := 9 + r0) (j := 9 + idx.s + r0) (by wr_omega) (by wr_omega)
  dsimp only at hspCr0
  rw [cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨r0, hf.hr0_lt⟩,
    cylParts_getD_ringEdges idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨r0, hf.hr0_lt⟩, ← hcyl_eq] at hspCr0
  have hstCr0V_le : partStart ls (9 + r0) + Cr0.verts.length ≤ idx.cylEnc.length := by
    have := partStart_add_le ls (i := 9 + r0) (by wr_omega)
    rwa [cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨r0, hf.hr0_lt⟩, ← hcyl_eq] at this
  have hstCr0E_le : partStart ls (9 + idx.s + r0) + Cr0.verts.length ≤ idx.cylEnc.length := by
    have := partStart_add_le ls (i := 9 + idx.s + r0) (by wr_omega)
    rw [cylParts_getD_ringEdges idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨r0, hf.hr0_lt⟩, hCr0_edges, ← hcyl_eq] at this
    exact this
  have hHdrL : (lhRunCropHdrList idx hf pCyl).length = 19 := by simp [lhRunCropHdrList]
  have hS1L : s1.toList.length = 15 := rfl
  have hS2AL : (s2a.toList idx).length = 6 := rfl
  generalize hcylLen : idx.cylEnc.length = cylLen at *
  generalize hstCr0V : partStart ls (9 + r0) = stCr0V at *
  generalize hstCr0E : partStart ls (9 + idx.s + r0) = stCr0E at *
  generalize hrLen_def : idx.R.encode.length = rLen at *
  generalize hHdrList_def : lhRunCropHdrList idx hf pCyl = hdrList at *
  generalize hS1List_def : s1.toList = s1List at *
  generalize hS2AList_def : s2a.toList idx = s2aList at *
  have hH2 : hdrList[2]'(by wr_omega) = idx.R.cells.length := by subst hdrList; rfl
  have hH3 : hdrList[3]'(by wr_omega) = idx.S.graph.n := by subst hdrList; rfl
  have hH4 : hdrList[4]'(by wr_omega) = idx.S.graph.m := by subst hdrList; rfl
  have hH10 : hdrList[10]'(by wr_omega) = idx.T.map.F := by subst hdrList; rfl
  have hH12 : hdrList[12]'(by wr_omega) = idx.T.centerFlag.1 := by subst hdrList; rfl
  have hH15 : hdrList[15]'(by wr_omega) = Cg.verts.length := by subst hdrList; rfl
  have hH16 : hdrList[16]'(by wr_omega) = pCyl + stCr0V := by subst hdrList; rw [← hstCr0V]; rfl
  have hH17 : hdrList[17]'(by wr_omega) = pCyl + stCr0E := by subst hdrList; rw [← hstCr0E]; rfl
  have hH18 : hdrList[18]'(by wr_omega) = Cr0.verts.length := by subst hdrList; rfl
  have hL0 : s1List[0]'(by wr_omega) = s1.pLbt := by subst s1List; rfl
  have hL1 : s1List[1]'(by wr_omega) = s1.pT0 := by subst s1List; rfl
  have hL2 : s1List[2]'(by wr_omega) = s1.pT1 := by subst s1List; rfl
  have hL3 : s1List[3]'(by wr_omega) = s1.pT2 := by subst s1List; rfl
  have hL5 : s1List[5]'(by wr_omega) = s1.pIsNode := by subst s1List; rfl
  have hL8 : s1List[8]'(by wr_omega) = s1.pVF := by subst s1List; rfl
  have hL9 : s1List[9]'(by wr_omega) = s1.pVO := by subst s1List; rfl
  have hL10 : s1List[10]'(by wr_omega) = s1.pEF := by subst s1List; rfl
  have hL11 : s1List[11]'(by wr_omega) = s1.pEO := by subst s1List; rfl
  have hL12 : s1List[12]'(by wr_omega) = s1.pEdgeCell := by subst s1List; rfl
  have hL13 : s1List[13]'(by wr_omega) = s1.pChordTab := by subst s1List; rfl
  have hL14 : s1List[14]'(by wr_omega) = s1.pShrunk := by subst s1List; rfl
  have hA0 : s2aList[0]'(by wr_omega) = F_g.length := by
    subst s2aList; exact (lhRun_s2a_toList_get0 s2a idx _).trans (by rw [hrc_def, hΩ_g_len])
  have hA5 : s2aList[5]'(by wr_omega) = s2a.pOmG := by
    subst s2aList; exact lhRun_s2a_toList_get5 s2a idx _
  let FT := idx.T.map.F
  let n := idx.S.graph.n
  let m := idx.S.graph.m
  let nc := idx.R.cells.length
  let lenCg := Cg.verts.length
  let lenCr0 := Cr0.verts.length
  -- Read 9 header fields, 12 s1 pointers, 2 s2a words
  sep_step; rw [hH2]
  sep_step; rw [hH3]
  sep_step; rw [hH4]
  sep_step; rw [hH10]
  sep_step; rw [hH12]
  sep_step; rw [hH15]
  sep_step; rw [hH16]
  sep_step; rw [hH17]
  sep_step; rw [hH18]
  clear hH2 hH3 hH4 hH10 hH12 hH15 hH16 hH17 hH18
  sep_step; rw [hL0]
  sep_step; rw [hL1]
  sep_step; rw [hL2]
  sep_step; rw [hL3]
  sep_step; rw [hL5]
  sep_step; rw [hL8]
  sep_step; rw [hL9]
  sep_step; rw [hL10]
  sep_step; rw [hL11]
  sep_step; rw [hL12]
  sep_step; rw [hL13]
  sep_step; rw [hL14]
  clear hL0 hL1 hL2 hL3 hL5 hL8 hL9 hL10 hL11 hL12 hL13 hL14
  sep_step; rw [hA0]
  sep_step; rw [hA5]
  clear hA0 hA5
  -- Pointer arithmetic (depth 0!)
  let szC := 2 * n + m + 4 * lenCr0 + 3 * FT
  have hszC_le : szC ≤ 11 * cylLen + 25 := by dsimp only [szC, n, m, lenCr0, FT]; wr_omega
  have h2lenCg_fit : 2 * lenCg < 2 ^ w := by dsimp only [lenCg, Cg, g]; wr_omega
  have hpOnC1_fit : pS2 + 9 + 2 * lenCg < 2 ^ w := by dsimp only [lenCg, Cg, g]; wr_omega
  have hpSideIn_fit : pS2 + 9 + 2 * lenCg + FT < 2 ^ w := by dsimp only [lenCg, Cg, g, FT]; wr_omega
  sep_step; subst pOnC1
  sep_step; subst pSideIn
  clear h2lenCg_fit hpOnC1_fit hpSideIn_fit
  sep_step -- pVMask := q2
  sep_step; subst pEMask
  sep_step; subst pTmpR0
  sep_step; subst pGamR0
  sep_step; rw [show q2 + n + m + lenCr0 + lenCr0 = q2 + n + m + 2 * lenCr0 by dsimp only [n, m, lenCr0]; wr_omega] at hpOnC2; subst pOnC2
  sep_step; subst pTank2
  sep_step; rw [show q2 + n + m + 2 * lenCr0 + FT + 2 * FT = q2 + n + m + 2 * lenCr0 + 3 * FT by dsimp only [FT]; wr_omega] at hpCycA2; subst pCycA2
  sep_step; rw [show q2 + n + m + 2 * lenCr0 + 3 * FT + lenCr0 = q2 + n + m + 3 * lenCr0 + 3 * FT by dsimp only [lenCr0]; wr_omega] at hpOmR0; subst pOmR0
  sep_step; rw [show q2 + n + m + 3 * lenCr0 + 3 * FT + lenCr0 = q2 + n + m + 4 * lenCr0 + 3 * FT by dsimp only [lenCr0]; wr_omega] at hpMCI0Old; subst pMCI0Old
  sep_step; rw [show q2 + n + m + 4 * lenCr0 + 3 * FT + n = q2 + szC by dsimp only [szC, n]; wr_omega] at hhp2; subst hp2
  -- Open S1 tabs into opaque S2BS1Rest + 12 needed atoms
  have hS1_open : lhRunCropS1Tabs idx s1 =
      lhRunCropS2BS1Rest idx s1 *
      (Assn.list s1.pLbt (tab FT idx.T.map.labN) *
       Assn.list s1.pT0 (mapT0Table idx.T.map.toMap) *
       Assn.list s1.pT1 (mapT1Table idx.T.map.toMap) *
       Assn.list s1.pT2 (mapT2Table idx.T.map.toMap) *
       Assn.list s1.pIsNode (lcNodeMaskDet idx.T.map n) *
       Assn.list s1.pVF (idx.R.cells.map Cell.verts).flatten *
       Assn.list s1.pVO (csrListOffs (idx.R.cells.map Cell.verts)) *
       Assn.list s1.pEF (idx.R.cells.map Cell.edges).flatten *
       Assn.list s1.pEO (csrListOffs (idx.R.cells.map Cell.edges)) *
       Assn.list s1.pEdgeCell (lcEdgeCellTabDet idx.R.cells m) *
       Assn.list s1.pChordTab (lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []) *
       Assn.list s1.pShrunk (List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1)) := by
    dsimp only [lhRunCropS1Tabs, lhRunCropS1ATabs, lhRunCropS1BTabs, lhRunCropS2BS1Rest, FT, n, m, nc, ls]; ac_rfl
  sep_apply hS1_open
  sep_apply (lhRun_free_split q2 szC (11 * cylLen + 25 + rem) (by wr_omega))
  sep_apply (lhRun_s2b_free q2 n m lenCr0 FT)
  -- Call lhRunCropMasks
  sep_apply hspCr0
  have hMK' := lhRun_meets_fix hMK ⟨idx, hf⟩
  dsimp only [lhRunCropMasksSpec, Spec.withCost] at hMK'
  rw [← hls_def, hrLen_def, hrc_def] at hMK'
  clear hMK
  have hpVF_fl : s1.pVF + (idx.R.cells.map Cell.verts).flatten.length < 2 ^ w := by
    have h := (lhRun_cells_flat_le_rend idx.R).2.1; rw [hrLen_def] at h; wr_omega
  have hpEF_fl : s1.pEF + (idx.R.cells.map Cell.edges).flatten.length < 2 ^ w := by
    have h := (lhRun_cells_flat_le_rend idx.R).2.2.1; rw [hrLen_def] at h; wr_omega
  have hpOmG_fg : s2a.pOmG + F_g.length < 2 ^ w := by rw [← hΩ_g_len]; exact hpOmG_fit
  have hw10 : 10 < 2 ^ w := by wr_omega
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11⟩ :=
    lhRun_s2b_fits hpCyl hstCr0V_le hstCr0E_le hszC_le hSpFit
  sep_step from ()
  sep_apply hspCr0.symm
  sep_apply hS1_open.symm
  clear hspCr0 hMK' hpVF_fl hpEF_fl hpOmG_fg hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11
  -- Package s2b and junk2b before writing pS2[6..8]
  sep_apply (lhRun_s2b_block_mid (q2 + n + m) lenCr0 FT)
  let s2b : LhRunCropS2BPtrs :=
    { pVMask := q2, pEMask := q2 + n, pMCI0Old := q2 + n + m + 4 * lenCr0 + 3 * FT }
  let junk2b : Assn := Assn.block (q2 + n + m) (4 * lenCr0 + 3 * FT)
  have hpackB : Assn.list s2b.pVMask rc.vMask_g * Assn.list s2b.pEMask rc.eMask_g *
      Assn.list s2b.pMCI0Old rc.mCI0Old = lhRunCropS2BTabs idx s2b := by
    dsimp only [lhRunCropS2BTabs]; rw [hrc_def]
  sep_apply hpackB; clear hpackB
  -- Write pS2[6..8]
  sep_apply (lhRun_free_chunk3 (pS2 + 6))
  iterate 3 sep_step
  dsimp only [List.set]
  -- Block bound
  have hjunk2b_le : lhRunCropS2BTabs idx s2b * junk2b ≤ Assn.block q2 (q2 + szC - q2) := by
    rw [Nat.add_sub_cancel_left]
    dsimp only [szC, lhRunCropS2BTabs, junk2b, s2b]; rw [hrc_def, lhRun_s2b_block_full q2 n m lenCr0 FT]
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' (Assn.list_le_block hvMask_len)
      (Assn.list_le_block heMask_len)) (Assn.list_le_block hmCI0Old_len)) (le_refl _)
  have hCostMK : lhRunCropMasksCost idx.T.map.F rLen idx.R.cells.length
      (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩).verts.length
      (idx.C ⟨idx.c + 1, hf.hr0_lt⟩).verts.length ≤ 5000 * cylLen + 1200 := by
    dsimp only [lhRunCropMasksCost, peelMapScanCost, markCycleFlagsCost, traceSideScanCost,
      alignCycleBySideCost, lcFlagLabelsCost]
    wr_omega
  have hs2bFits : s2b.Fits idx w := by
    dsimp only [LhRunCropS2BPtrs.Fits, s2b, szC, n, m, lenCr0, FT] at *; wr_omega
  have hrem_len : 11 * cylLen + 25 + rem - szC = q2 + (11 * cylLen + 25) + rem - (q2 + szC) := by wr_omega
  rw [hrem_len]
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    junk2b, szC, n, m, lenCr0, FT, Expr.size]
  sep_exists pCyl, pHdr, pS1, pS2, q2, s2b, junk2b

private lemma lhRun_s2_merge_reassoc (hL sA sB onC side jA jB : Assn) :
    hL * (sA * sB) * (onC * side * jA * jB) = (hL * sA * onC * side * jA) * (sB * jB) := by
  ac_rfl

public theorem lhRunCropStage2_meets {w : ℕ} {p : Program}
    {fn stage2A stage2B : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage2 stage2A stage2B))
    (h2A : Meets w p stage2A ((lhRunCropStage2ASpec w).withCost fun x _ =>
      lhRunCropS2ACost x.idx.cylEnc.length))
    (h2B : Meets w p stage2B ((lhRunCropStage2BSpec w).withCost fun x _ =>
      lhRunCropS2BCost x.idx.cylEnc.length)) :
    Meets w p fn ((lhRunCropStage2Spec w).withCost fun x _ =>
      lhRunCropS2Cost x.idx.cylEnc.length) := by
  sep_enter x with hS1Fits hpCyl hpHdr hpS1 hSpFit h2cyl
  rcases x with ⟨idx, hf, s1, rem⟩
  dsimp only [lhRunCropStage2Spec, Spec.withCost, lhRunCropS2Space, lhRunCropS2Cost] at *
  generalize hcylLen : idx.cylEnc.length = cylLen at *
  -- Call Stage 2A with remainder (11 * cylLen + 25 + rem)
  have hrem2A : 25 * cylLen + 50 + rem = lhRunCropS2ASpace cylLen + (11 * cylLen + 25 + rem) := by
    dsimp only [lhRunCropS2ASpace]; wr_omega
  rw [hrem2A]
  have h2A' := lhRun_meets_fix h2A ⟨idx, hf, s1, 11 * cylLen + 25 + rem⟩
  dsimp only [lhRunCropStage2ASpec, Spec.withCost] at h2A'
  rw [hcylLen] at h2A'
  clear h2A
  have hSpA : hp1 + lhRunCropS2ASpace cylLen + (11 * cylLen + 25 + rem) < 2 ^ w := by
    dsimp only [lhRunCropS2ASpace]; wr_omega
  sep_step from ()
  clear h2A' hSpA
  have hq2_lo : hp1 + 9 ≤ q2 := by assumption
  have hq2_hi : q2 ≤ hp1 + lhRunCropS2ASpace cylLen := by assumption
  have hs2aFits : s2a.Fits idx w := by assumption
  -- Split lhRunCropS2ATabs to expose Assn.list s2a.pOmG rc.Ω_g for Stage 2B
  let rc := (letterHandleCropDet idx).ring
  have hS2A_open : lhRunCropS2ATabs idx s2a =
      (Assn.list s2a.pOmMask rc.omMask * Assn.list s2a.pB0 rc.b0 *
       Assn.list s2a.pPts ((List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0) *
       Assn.list s2a.pGamG rc.Γ_gFlags) *
      Assn.list s2a.pOmG rc.Ω_g := rfl
  sep_apply hS2A_open
  -- Call Stage 2B with remainder (hp1 + (14 * cylLen + 25) - q2 + rem)
  let rem2B := hp1 + lhRunCropS2ASpace cylLen - q2 + rem
  have hrem2B : hp1 + lhRunCropS2ASpace cylLen + (11 * cylLen + 25 + rem) - q2 =
      lhRunCropS2BSpace cylLen + rem2B := by
    dsimp only [lhRunCropS2ASpace, lhRunCropS2BSpace, rem2B]; wr_omega
  rw [hrem2B]
  have h2B' := lhRun_meets_fix h2B ⟨idx, hf, s1, s2a, rem2B⟩
  dsimp only [lhRunCropStage2BSpec, Spec.withCost] at h2B'
  rw [hcylLen] at h2B'
  clear h2B
  have hpS2_fit : hp1 + 9 < 2 ^ w := by dsimp only [lhRunCropS2ASpace] at hq2_hi; wr_omega
  have hSpB : q2 + lhRunCropS2BSpace cylLen + rem2B < 2 ^ w := by
    dsimp only [lhRunCropS2ASpace, lhRunCropS2BSpace, rem2B]; wr_omega
  sep_step from ()
  clear h2B' hpS2_fit hSpB
  have hhp2_lo : q2 ≤ hp2 := by assumption
  have hhp2_hi : hp2 ≤ q2 + lhRunCropS2BSpace cylLen := by assumption
  have hs2bFits : s2b.Fits idx w := by assumption
  -- Merge s2a and s2b into s2
  let s2 : LhRunCropS2Ptrs :=
    { pOmMask := s2a.pOmMask, pB0 := s2a.pB0, pPts := s2a.pPts,
      pGamG := s2a.pGamG, pOmG := s2a.pOmG,
      pVMask := s2b.pVMask, pEMask := s2b.pEMask, pMCI0Old := s2b.pMCI0Old }
  have hlistMerge : Assn.list hp1 (s2a.toList idx) * Assn.list (hp1 + 6) s2b.toList =
      Assn.list hp1 (s2.toList idx) := by
    rw [show hp1 + 6 = hp1 + (s2a.toList idx).length by rfl, ← Assn.list_append]; rfl
  sep_apply hlistMerge
  have htabsMerge : (Assn.list s2a.pOmMask rc.omMask * Assn.list s2a.pB0 rc.b0 *
        Assn.list s2a.pPts ((List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0) *
        Assn.list s2a.pGamG rc.Γ_gFlags) *
      Assn.list s2a.pOmG rc.Ω_g * lhRunCropS2BTabs idx s2b = lhRunCropS2Tabs idx s2 := by
    dsimp only [lhRunCropS2Tabs, lhRunCropS2BTabs, s2, rc]; simp only [mul_assoc]
  sep_apply htabsMerge
  let g := idx.c + Wall.lemma106L idx.p + 1
  let lenCg := (idx.C ⟨g, hf.hg_lt⟩).verts.length
  let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨g, hf.hg_lt⟩) (idx.hN.avoids_center ⟨g, hf.hg_lt⟩)
  let junk2 : Assn :=
    Assn.list (hp1 + 9 + 2 * lenCg) (cycleMarkArray idx.T.map.toMap F_g) *
    Assn.list (hp1 + 9 + 2 * lenCg + idx.T.map.F) rc.sideIn_g * junk2a * junk2b
  have hj2_le : Assn.list hp1 (s2.toList idx) * lhRunCropS2Tabs idx s2 * junk2 ≤
      Assn.block hp1 (hp2 - hp1) := by
    have hj2a : Assn.list hp1 (s2a.toList idx) * Assn.block (hp1 + 6) 3 *
        lhRunCropS2ATabs idx s2a *
        Assn.list (hp1 + 9 + 2 * lenCg) (cycleMarkArray idx.T.map.toMap F_g) *
        Assn.list (hp1 + 9 + 2 * lenCg + idx.T.map.F) rc.sideIn_g *
        junk2a ≤ Assn.block hp1 (q2 - hp1) := by assumption
    have hj2b : lhRunCropS2BTabs idx s2b * junk2b ≤ Assn.block q2 (hp2 - q2) := by assumption
    have hB : Assn.block hp1 (q2 - hp1) * Assn.block q2 (hp2 - q2) = Assn.block hp1 (hp2 - hp1) := by
      have h1 := Assn.block_add hp1 (q2 - hp1) (hp2 - q2)
      rw [Nat.add_sub_cancel' (by wr_omega), show q2 - hp1 + (hp2 - q2) = hp2 - hp1 by wr_omega] at h1
      exact h1.symm
    rw [← hB]
    have h1 : Assn.list hp1 (s2a.toList idx) * Assn.list (hp1 + 6) s2b.toList *
        lhRunCropS2ATabs idx s2a *
        Assn.list (hp1 + 9 + 2 * lenCg) (cycleMarkArray idx.T.map.toMap F_g) *
        Assn.list (hp1 + 9 + 2 * lenCg + idx.T.map.F) rc.sideIn_g * junk2a ≤
        Assn.block hp1 (q2 - hp1) := by
      refine le_trans ?_ hj2a
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (le_refl _)
        (Assn.list_le_block rfl)) (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)
    have h2 := mul_le_mul' h1 hj2b
    refine le_trans (le_of_eq ?_) h2
    rw [← hlistMerge, ← htabsMerge, ← hS2A_open]
    exact lhRun_s2_merge_reassoc _ _ _ _ _ _ _
  have hs2Fits : s2.Fits idx w :=
    ⟨hs2aFits.1, hs2aFits.2.1, hs2aFits.2.2.1, hs2aFits.2.2.2.1, hs2aFits.2.2.2.2,
     hs2bFits.1, hs2bFits.2.1, hs2bFits.2.2⟩
  have hhp2_lo' : hp1 + 9 ≤ hp2 := by wr_omega
  have hhp2_hi' : hp2 ≤ hp1 + (25 * cylLen + 50) := by
    dsimp only [lhRunCropS2ASpace, lhRunCropS2BSpace] at hq2_hi hhp2_hi; wr_omega
  have hrem_end : q2 + lhRunCropS2BSpace cylLen + rem2B - hp2 =
      hp1 + (25 * cylLen + 50) + rem - hp2 := by
    dsimp only [lhRunCropS2ASpace, lhRunCropS2BSpace, rem2B]; wr_omega
  have hcost2 : lhRunCropS2ACost cylLen + lhRunCropS2BCost cylLen + 100 ≤ 9000 * cylLen + 3500 := by
    dsimp only [lhRunCropS2ACost, lhRunCropS2BCost]; wr_omega
  rw [hrem_end]
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  sep_exists pCyl, pHdr, pS1, hp1, s2, junk2
  dsimp only [junk2, g, lenCg, F_g, rc, Expr.size]
  sep_entail

end MinorDecomp
