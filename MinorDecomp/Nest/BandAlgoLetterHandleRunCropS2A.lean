/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropS1
public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropRing2
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Assembly Part 2A: Trace `C_g`, Radial paths, and Orient-Align
(`BandAlgoLetterHandleRunCropS2A`)

Implements and verifies `lhRunCropStage2A`, the first half of Stage 2:
1. Reads the needed header fields (`pHdr`) and Stage 1 pointers (`pS1`).
2. Bump-allocates from `hp1`: the 9-word Stage 2 handoff table `pS2 := hp1` (writing slots `0..5`
   and leaving slots `6..8` free for Stage 2B), Block A buffers for `lhRunCropTraceG1`, and Block B
   buffers for `lhRunCropTraceG2`.
3. Keeps `pOnC1` and `pSideIn` alive for Stage 2B (`lhRunCropMasks`), packages the remaining
   temporary buffers into `junk2a : Assn`, and returns `q2`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Live pointers produced by Stage 2A (first 5 buffers; `gLen` sits at `pS2 + 0`). -/
structure LhRunCropS2APtrs where
  pOmMask : ℕ
  pB0 : ℕ
  pPts : ℕ
  pGamG : ℕ
  pOmG : ℕ

/-- The 6-word prefix written to `pS2 + 0..5` by Stage 2A. -/
noncomputable def LhRunCropS2APtrs.toList (s : LhRunCropS2APtrs) (idx : Lemma107Idx) : List ℕ :=
  [(letterHandleCropDet idx).ring.Ω_g.length, s.pOmMask, s.pB0, s.pPts, s.pGamG, s.pOmG]

/-- Word-fit conditions for `LhRunCropS2APtrs`. -/
def LhRunCropS2APtrs.Fits (s : LhRunCropS2APtrs) (idx : Lemma107Idx) (w : ℕ) : Prop :=
  let gLen := (letterHandleCropDet idx).ring.Ω_g.length
  s.pOmMask + idx.S.graph.n < 2 ^ w ∧
  s.pB0 + 4 * idx.r < 2 ^ w ∧
  s.pPts + 4 * idx.r < 2 ^ w ∧
  s.pGamG + gLen < 2 ^ w ∧
  s.pOmG + gLen < 2 ^ w

/-- The 5 live Stage 2A tables. -/
noncomputable def lhRunCropS2ATabs (idx : Lemma107Idx) (s : LhRunCropS2APtrs) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  Assn.list s.pOmMask rc.omMask *
  Assn.list s.pB0 rc.b0 *
  Assn.list s.pPts ((List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0) *
  Assn.list s.pGamG rc.Γ_gFlags *
  Assn.list s.pOmG rc.Ω_g

/-- Live pointers produced by full Stage 2 (Stage 2A + Stage 2B). -/
structure LhRunCropS2Ptrs where
  pOmMask : ℕ
  pB0 : ℕ
  pPts : ℕ
  pGamG : ℕ
  pOmG : ℕ
  pVMask : ℕ
  pEMask : ℕ
  pMCI0Old : ℕ

/-- The 9-word handoff table written at `pS2 := hp1`. -/
noncomputable def LhRunCropS2Ptrs.toList (s : LhRunCropS2Ptrs) (idx : Lemma107Idx) : List ℕ :=
  [(letterHandleCropDet idx).ring.Ω_g.length, s.pOmMask, s.pB0, s.pPts,
   s.pGamG, s.pOmG, s.pVMask, s.pEMask, s.pMCI0Old]

/-- Word-fit conditions for `LhRunCropS2Ptrs`. -/
def LhRunCropS2Ptrs.Fits (s : LhRunCropS2Ptrs) (idx : Lemma107Idx) (w : ℕ) : Prop :=
  let gLen := (letterHandleCropDet idx).ring.Ω_g.length
  s.pOmMask + idx.S.graph.n < 2 ^ w ∧
  s.pB0 + 4 * idx.r < 2 ^ w ∧
  s.pPts + 4 * idx.r < 2 ^ w ∧
  s.pGamG + gLen < 2 ^ w ∧
  s.pOmG + gLen < 2 ^ w ∧
  s.pVMask + idx.S.graph.n < 2 ^ w ∧
  s.pEMask + idx.S.graph.m < 2 ^ w ∧
  s.pMCI0Old + idx.S.graph.n < 2 ^ w

/-- The 8 live tables produced by Stage 2. -/
noncomputable def lhRunCropS2Tabs (idx : Lemma107Idx) (s : LhRunCropS2Ptrs) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  Assn.list s.pOmMask rc.omMask *
  Assn.list s.pB0 rc.b0 *
  Assn.list s.pPts ((List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0) *
  Assn.list s.pGamG rc.Γ_gFlags *
  Assn.list s.pOmG rc.Ω_g *
  Assn.list s.pVMask rc.vMask_g *
  Assn.list s.pEMask rc.eMask_g *
  Assn.list s.pMCI0Old rc.mCI0Old

/-- Input bundle for Stage 2 sub-procedures. -/
structure LhRunCropStage2In where
  idx : Lemma107Idx
  facts : LhRunCropFacts idx
  s1 : LhRunCropS1Ptrs
  rem : ℕ

/-- Scratch space budget for Stage 2A. -/
def lhRunCropS2ASpace (cylLen : ℕ) : ℕ := 14 * cylLen + 25

/-- Cost budget for Stage 2A. -/
def lhRunCropS2ACost (cylLen : ℕ) : ℕ := 3500 * cylLen + 1800

/-- Scratch space budget for Stage 2B. -/
def lhRunCropS2BSpace (cylLen : ℕ) : ℕ := 11 * cylLen + 25

/-- Cost budget for Stage 2B. -/
def lhRunCropS2BCost (cylLen : ℕ) : ℕ := 5200 * cylLen + 1500

/-- Scratch space budget for full Stage 2. -/
def lhRunCropS2Space (cylLen : ℕ) : ℕ := 25 * cylLen + 50

/-- Cost budget for full Stage 2. -/
def lhRunCropS2Cost (cylLen : ℕ) : ℕ := 9000 * cylLen + 3500

/-- Stage 2A: runs `lhRunCropTraceG1` and `lhRunCropTraceG2`, writes `pS2[0..5]`, leaves `pS2[6..8]`
free, and keeps `pOnC1` and `pSideIn` alive for Stage 2B. Returns `q2`. -/
wram_def lhRunCropStage2A (traceG1 traceG2 : ℕ) (pCyl, r, pHdr, pS1, hp1) {
  s := mem[pHdr + 0]
  n := mem[pHdr + 3]
  FT := mem[pHdr + 10]
  centerFlag := mem[pHdr + 12]
  pCgV := mem[pHdr + 13]
  pCgE := mem[pHdr + 14]
  lenCg := mem[pHdr + 15]
  pLbt := mem[pS1 + 0]
  pT0 := mem[pS1 + 1]
  pT1 := mem[pS1 + 2]
  pT2 := mem[pS1 + 3]
  pIsNode := mem[pS1 + 5]
  pEdgeCell := mem[pS1 + 12]
  pChordTab := mem[pS1 + 13]
  -- Block A: TraceG1 buffers
  q0 := hp1 + 9
  pTmpCg := q0
  pGamRaw := pTmpCg + lenCg
  pOnC1 := pGamRaw + lenCg
  pTank1 := pOnC1 + FT
  pCycA1 := pTank1 + 2 * FT
  pOmRaw := pCycA1 + lenCg
  gLen := traceG1(pCgV, pCgE, lenCg, FT, centerFlag,
    pT0, pT1, pT2, pLbt, pIsNode, pEdgeCell, pChordTab,
    pTmpCg, pGamRaw, pOnC1, pTank1, pCycA1, pOmRaw)
  -- Block B: TraceG2 buffers
  q1 := pOmRaw + lenCg
  pOmMask := q1
  pB0 := pOmMask + n
  pPts := pB0 + 4 * r
  pTmp2 := pPts + 4 * r
  pRotBuf := pTmp2 + 2
  pDirBuf := pRotBuf + gLen
  pGamG := pDirBuf + gLen
  pOmG := pGamG + gLen
  r1 := traceG2(pCyl, s, r, n, FT, gLen,
    pT0, pT2, pLbt, pGamRaw, pOmRaw, pTank1,
    pOmMask, pB0, pPts, pTmp2, pRotBuf, pDirBuf, pGamG, pOmG)
  q2 := pOmG + gLen
  -- Write pS2[0..5]
  mem[hp1 + 0] := gLen
  mem[hp1 + 1] := pOmMask
  mem[hp1 + 2] := pB0
  mem[hp1 + 3] := pPts
  mem[hp1 + 4] := pGamG
  mem[hp1 + 5] := pOmG
  return q2
}

/-- Specification of `lhRunCropStage2A`. -/
noncomputable def lhRunCropStage2ASpec (w : ℕ) : Spec LhRunCropStage2In where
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
        hp1 + lhRunCropS2ASpace cylLen + x.rem < 2 ^ w ∧
        2 * cylLen + 100 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pS1 x.s1.toList *
      lhRunCropS1Tabs idx x.s1 *
      Assn.free hp1 (lhRunCropS2ASpace cylLen + x.rem)
  post := fun x args ret =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    let g := idx.c + Wall.lemma106L idx.p + 1
    let lenCg := (idx.C ⟨g, hf.hg_lt⟩).verts.length
    let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨g, hf.hg_lt⟩) (idx.hN.avoids_center ⟨g, hf.hg_lt⟩)
    let rc := (letterHandleCropDet idx).ring
    ⨆ (pCyl : ℕ) (pHdr : ℕ) (pS1 : ℕ) (hp1 : ℕ) (s2a : LhRunCropS2APtrs) (junk2a : Assn),
      ⌜args = [pCyl, idx.r, pHdr, pS1, hp1] ∧
        hp1 + 9 ≤ ret ∧
        ret ≤ hp1 + lhRunCropS2ASpace cylLen ∧
        s2a.Fits idx w ∧
        (hp1 + 9 + 2 * lenCg + idx.T.map.F < 2 ^ w) ∧
        (hp1 + 9 + 2 * lenCg + idx.T.map.F + idx.T.map.F < 2 ^ w) ∧
        (Assn.list hp1 (s2a.toList idx) * Assn.block (hp1 + 6) 3 *
         lhRunCropS2ATabs idx s2a *
         Assn.list (hp1 + 9 + 2 * lenCg) (cycleMarkArray idx.T.map.toMap F_g) *
         Assn.list (hp1 + 9 + 2 * lenCg + idx.T.map.F) rc.sideIn_g *
         junk2a ≤ Assn.block hp1 (ret - hp1))⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list pS1 x.s1.toList *
      lhRunCropS1Tabs idx x.s1 *
      Assn.list hp1 (s2a.toList idx) *
      Assn.free (hp1 + 6) 3 *
      lhRunCropS2ATabs idx s2a *
      Assn.list (hp1 + 9 + 2 * lenCg) (cycleMarkArray idx.T.map.toMap F_g) *
      Assn.list (hp1 + 9 + 2 * lenCg + idx.T.map.F) rc.sideIn_g *
      junk2a *
      Assn.free ret (hp1 + lhRunCropS2ASpace cylLen + x.rem - ret)

end

/-! ### Top-level split, block, and fit helpers for Stage 2A -/

private lemma lhRun_s2a_pad_le_block (p len k : ℕ) (xs : List ℕ)
    (hxs : xs.length = k) (hk : k ≤ len) :
    Assn.list p xs * Assn.free (p + k) (len - k) ≤ Assn.block p len := by
  calc _ ≤ Assn.block p k * Assn.block (p + k) (len - k) :=
        mul_le_mul' (Assn.list_le_block hxs) (Assn.free_le_block _ _)
    _ = Assn.block p len := by rw [← Assn.block_add, Nat.add_sub_cancel' hk]

private lemma lhRun_s2a_free_A (hp1 lenCg FT : ℕ) :
    let q0 := hp1 + 9
    Assn.free hp1 (9 + (4 * lenCg + 3 * FT)) =
      Assn.free hp1 6 * Assn.free (hp1 + 6) 3 *
      Assn.free q0 lenCg * Assn.free (q0 + lenCg) lenCg *
      Assn.free (q0 + 2 * lenCg) FT * Assn.free (q0 + 2 * lenCg + FT) (FT + FT) *
      Assn.free (q0 + 2 * lenCg + 3 * FT) lenCg *
      Assn.free (q0 + 3 * lenCg + 3 * FT) lenCg := by
  dsimp only
  rw [show 9 + (4 * lenCg + 3 * FT) =
      6 + (3 + (lenCg + (lenCg + (FT + ((FT + FT) + (lenCg + lenCg)))))) by wr_omega]
  simp only [lhRun_free_split_add]
  have e0 : hp1 + 6 + 3 = hp1 + 9 := by wr_omega
  have e1 : hp1 + 9 + lenCg + lenCg = hp1 + 9 + 2 * lenCg := by wr_omega
  have e2 : hp1 + 9 + 2 * lenCg + FT + (FT + FT) = hp1 + 9 + 2 * lenCg + 3 * FT := by wr_omega
  have e3 : hp1 + 9 + 2 * lenCg + 3 * FT + lenCg = hp1 + 9 + 3 * lenCg + 3 * FT := by wr_omega
  simp only [e0, e1, e2, e3, mul_assoc]

private lemma lhRun_s2a_free_B (q1 n r gLen : ℕ) :
    Assn.free q1 (n + 8 * r + 2 + 4 * gLen) =
      Assn.free q1 n * Assn.free (q1 + n) (4 * r) * Assn.free (q1 + n + 4 * r) (4 * r) *
      Assn.free (q1 + n + 8 * r) 2 * Assn.free (q1 + n + 8 * r + 2) gLen *
      Assn.free (q1 + n + 8 * r + 2 + gLen) gLen *
      Assn.free (q1 + n + 8 * r + 2 + 2 * gLen) gLen *
      Assn.free (q1 + n + 8 * r + 2 + 3 * gLen) gLen := by
  rw [show n + 8 * r + 2 + 4 * gLen =
      n + (4 * r + (4 * r + (2 + (gLen + (gLen + (gLen + gLen)))))) by wr_omega]
  simp only [lhRun_free_split_add]
  have e1 : q1 + n + 4 * r + 4 * r = q1 + n + 8 * r := by wr_omega
  have e2 : q1 + n + 8 * r + 2 + gLen + gLen = q1 + n + 8 * r + 2 + 2 * gLen := by wr_omega
  have e3 : q1 + n + 8 * r + 2 + 2 * gLen + gLen = q1 + n + 8 * r + 2 + 3 * gLen := by wr_omega
  simp only [e1, e2, e3, mul_assoc]

private lemma lhRun_s2a_block_full (hp1 lenCg FT n r gLen : ℕ) :
    let q0 := hp1 + 9
    let q1 := q0 + 4 * lenCg + 3 * FT
    Assn.block hp1 (9 + (4 * lenCg + 3 * FT) + (n + 8 * r + 2 + 4 * gLen)) =
      (Assn.block hp1 6 * Assn.block (hp1 + 6) 3) *
      (Assn.block q0 lenCg * Assn.block (q0 + lenCg) lenCg *
       Assn.block (q0 + 2 * lenCg) FT *
       (Assn.block (q0 + 2 * lenCg + FT) FT * Assn.block (q0 + 2 * lenCg + FT + FT) FT) *
       Assn.block (q0 + 2 * lenCg + 3 * FT) lenCg *
       Assn.block (q0 + 3 * lenCg + 3 * FT) lenCg) *
      (Assn.block q1 n * Assn.block (q1 + n) (4 * r) * Assn.block (q1 + n + 4 * r) (4 * r) *
       Assn.block (q1 + n + 8 * r) (2 + 2 * gLen) *
       Assn.block (q1 + n + 8 * r + 2 + 2 * gLen) gLen *
       Assn.block (q1 + n + 8 * r + 2 + 3 * gLen) gLen) := by
  dsimp only
  rw [show 9 + (4 * lenCg + 3 * FT) + (n + 8 * r + 2 + 4 * gLen) =
      6 + (3 + (lenCg + (lenCg + (FT + (FT + (FT + (lenCg + (lenCg +
      (n + (4 * r + (4 * r + ((2 + 2 * gLen) + (gLen + gLen))))))))))))) by wr_omega]
  simp only [Assn.block_add]
  have e0 : hp1 + 6 + 3 = hp1 + 9 := by wr_omega
  have e1 : hp1 + 9 + lenCg + lenCg = hp1 + 9 + 2 * lenCg := by wr_omega
  have e2 : hp1 + 9 + 2 * lenCg + FT + FT + FT = hp1 + 9 + 2 * lenCg + 3 * FT := by wr_omega
  have e3 : hp1 + 9 + 2 * lenCg + 3 * FT + lenCg = hp1 + 9 + 3 * lenCg + 3 * FT := by wr_omega
  have e4 : hp1 + 9 + 3 * lenCg + 3 * FT + lenCg = hp1 + 9 + 4 * lenCg + 3 * FT := by wr_omega
  have e5 : hp1 + 9 + 4 * lenCg + 3 * FT + n + 4 * r + 4 * r =
      hp1 + 9 + 4 * lenCg + 3 * FT + n + 8 * r := by wr_omega
  have e6 : hp1 + 9 + 4 * lenCg + 3 * FT + n + 8 * r + (2 + 2 * gLen) =
      hp1 + 9 + 4 * lenCg + 3 * FT + n + 8 * r + 2 + 2 * gLen := by wr_omega
  have e7 : hp1 + 9 + 4 * lenCg + 3 * FT + n + 8 * r + 2 + 2 * gLen + gLen =
      hp1 + 9 + 4 * lenCg + 3 * FT + n + 8 * r + 2 + 3 * gLen := by wr_omega
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, mul_assoc]

private lemma lhRun_s2a_fits_A {pCyl hp1 stCgV stCgE lenCg FT cylLen rem W : ℕ}
    (hpCyl : pCyl + cylLen < W) (hV : stCgV + lenCg ≤ cylLen) (hE : stCgE + lenCg ≤ cylLen)
    (hA : 9 + (4 * lenCg + 3 * FT) ≤ 14 * cylLen + 25)
    (hSp : hp1 + (14 * cylLen + 25) + rem < W) :
    pCyl + stCgV + lenCg < W ∧ pCyl + stCgE + lenCg < W ∧
    (hp1 + 9) + lenCg < W ∧ (hp1 + 9) + lenCg + lenCg < W ∧
    (hp1 + 9) + 2 * lenCg + FT < W ∧ (hp1 + 9) + 2 * lenCg + FT + FT + FT < W ∧
    (hp1 + 9) + 2 * lenCg + 3 * FT + lenCg < W ∧ (hp1 + 9) + 3 * lenCg + 3 * FT + lenCg < W := by
  wr_omega

private lemma lhRun_s2a_fits_B {hp1 lenCg FT n r gLen cylLen rem W : ℕ}
    (hg : gLen ≤ lenCg)
    (hAB : 9 + (4 * lenCg + 3 * FT) + (n + 8 * r + 2 + 4 * gLen) ≤ 14 * cylLen + 25)
    (hSp : hp1 + (14 * cylLen + 25) + rem < W) :
    let q0 := hp1 + 9
    let q1 := q0 + 4 * lenCg + 3 * FT
    q0 + lenCg + gLen < W ∧ q0 + 3 * lenCg + 3 * FT + gLen < W ∧
    q0 + 2 * lenCg + FT + FT < W ∧
    q1 + n < W ∧ q1 + n + 4 * r < W ∧ q1 + n + 4 * r + 4 * r < W ∧
    q1 + n + 8 * r + 2 < W ∧ q1 + n + 8 * r + 2 + gLen < W ∧
    q1 + n + 8 * r + 2 + gLen + gLen < W ∧
    q1 + n + 8 * r + 2 + 2 * gLen + gLen < W ∧
    q1 + n + 8 * r + 2 + 3 * gLen + gLen < W ∧ 2 * gLen < W := by
  dsimp only; wr_omega

private noncomputable def lhRunCropS2AS1Rest (idx : Lemma107Idx) (s1 : LhRunCropS1Ptrs) : Assn :=
  Assn.list s1.pLabT (nodeMapLabTable idx.T.map) *
  Assn.list s1.pPF (idx.R.cells.map Cell.ports).flatten *
  Assn.free (s1.pPF + (idx.R.cells.map Cell.ports).flatten.length)
    (idx.R.encode.length - (idx.R.cells.map Cell.ports).flatten.length) *
  Assn.list s1.pPO (csrListOffs (idx.R.cells.map Cell.ports)) *
  Assn.list s1.pVF (idx.R.cells.map Cell.verts).flatten *
  Assn.free (s1.pVF + (idx.R.cells.map Cell.verts).flatten.length)
    (idx.R.encode.length - (idx.R.cells.map Cell.verts).flatten.length) *
  Assn.list s1.pVO (csrListOffs (idx.R.cells.map Cell.verts)) *
  Assn.list s1.pEF (idx.R.cells.map Cell.edges).flatten *
  Assn.free (s1.pEF + (idx.R.cells.map Cell.edges).flatten.length)
    (idx.R.encode.length - (idx.R.cells.map Cell.edges).flatten.length) *
  Assn.list s1.pEO (csrListOffs (idx.R.cells.map Cell.edges)) *
  Assn.list s1.pShrunk (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1)

private lemma lhRun_free_chunk6 (p : ℕ) :
    Assn.free p 6 = Assn.list p [0, 0, 0, 0, 0, 0] := rfl

private lemma lhRun_s2a_reassoc (h0 h1 b1 b2 onC side j1 j2 j3 j4 j5 : Assn) :
    h0 * h1 * (b1 * b2) * onC * side * (j1 * j2 * j3 * j4 * j5) =
    (h0 * h1) * (j1 * onC * (side * j2) * j3 * j4) * (b1 * j5 * b2) := by
  ac_rfl

set_option maxHeartbeats 900000 in
public theorem lhRunCropStage2A_meets {w : ℕ} {p : Program}
    {fn traceG1 traceG2 : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage2A traceG1 traceG2))
    (hTG1 : Meets w p traceG1 ((lhRunCropTraceG1Spec w).withCost fun x _ =>
      lhRunCropTraceG1Cost x.idx.T.map.F
        (x.idx.C ⟨x.idx.c + Wall.lemma106L x.idx.p + 1, x.facts.hg_lt⟩).verts.length))
    (hTG2 : Meets w p traceG2 ((lhRunCropTraceG2Spec w).withCost fun x _ =>
      lhRunCropTraceG2Cost x.idx.cylEnc.length
        (x.idx.C ⟨x.idx.c + Wall.lemma106L x.idx.p + 1, x.facts.hg_lt⟩).verts.length)) :
    Meets w p fn ((lhRunCropStage2ASpec w).withCost fun x _ =>
      lhRunCropS2ACost x.idx.cylEnc.length) := by
  sep_enter x with hS1Fits hpCyl hpHdr hpS1 hSpFit h2cyl
  rcases x with ⟨idx, hf, s1, rem⟩
  dsimp only [lhRunCropStage2ASpec, Spec.withCost, lhRunCropS2ASpace, lhRunCropS2ACost] at *
  have hdims := lhRunCrop_cyl_dims idx hf
  have hn_le := hdims.2.1
  have hFT_le := hdims.2.2.2.1
  have hCg_le := hdims.2.2.2.2.2.2.1
  have hls_le := hdims.2.2.2.2.2.2.2.2.1
  have h4r_le := hdims.2.2.2.2.2.2.2.2.2.1
  have hls_eq := hdims.2.2.2.2.2.2.2.2.2.2
  clear hdims
  have hS1F := hS1Fits
  dsimp only [LhRunCropS1Ptrs.Fits] at hS1F
  have hpLbt := hS1F.1
  have hpT0 := hS1F.2.1
  have hpT1 := hS1F.2.2.1
  have hpT2 := hS1F.2.2.2.1
  have hpIsNode := hS1F.2.2.2.2.2.1
  have hpEC := hS1F.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpCh := hS1F.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hS1F
  have hrc_Γ := hf.hCrop.2.2.2.2.1
  have hrc_Ω := hf.hCrop.2.2.2.2.2.1
  have hrc_om := hf.hCrop.2.2.2.2.2.2.1
  have hrc_sideIn := hf.hCrop.2.2.2.2.2.2.2.1
  have hrc_b0 := hf.hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  generalize hrc_def : (letterHandleCropDet idx).ring = rc at *
  wr_set ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P with hls_def
  have hcyl_eq : idx.cylEnc = encParts ls := rfl
  let g := idx.c + Wall.lemma106L idx.p + 1
  let Cg := idx.C ⟨g, hf.hg_lt⟩
  let F_g := idx.T.fullTrace idx.hR (idx.hN.grounded ⟨g, hf.hg_lt⟩) (idx.hN.avoids_center ⟨g, hf.hg_lt⟩)
  let Ω_raw := F_g.map fun z => idx.T.map.labN z.1 - 1
  have hΩ_g_len : rc.Ω_g.length = F_g.length := by
    rw [hrc_Ω, List.length_map]; unfold alignCycleBySideDet lcOrientDir
    split_ifs <;> simp [Map.reverseCycle, F_g]
  have hΓ_g_len : rc.Γ_gFlags.length = F_g.length := by
    rw [hrc_Γ, List.length_map]; unfold alignCycleBySideDet lcOrientDir
    split_ifs <;> simp [Map.reverseCycle, F_g]
  have hsideIn_len : rc.sideIn_g.length = idx.T.map.F := by
    rw [hrc_sideIn]; simp [lcSideMaskDet]
  have homMask_len : rc.omMask.length = idx.S.graph.n := by
    rw [hrc_om]; exact markListMask_length ..
  have hb0_len : rc.b0.length = 4 * idx.r := by rw [hrc_b0]; simp
  have hpts_len : ((List.range (4 * idx.r)).map fun k =>
      (lhRay idx k).verts.getD (rc.b0.getD k 0) 0).length = 4 * idx.r := by simp
  clear hrc_Γ hrc_Ω hrc_om hrc_sideIn hrc_b0
  -- Split encParts for Cg (parts 9+g and 9+s+g)
  have hg_lt := hf.hg_lt
  have hCg_edges := hf.hCg_edges
  have hspCg := lhRun_encParts_split2 pCyl ls (i := 9 + g) (j := 9 + idx.s + g) (by wr_omega) (by wr_omega)
  dsimp only at hspCg
  rw [cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨g, hf.hg_lt⟩,
    cylParts_getD_ringEdges idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨g, hf.hg_lt⟩, ← hcyl_eq] at hspCg
  have hstCgV_le : partStart ls (9 + g) + Cg.verts.length ≤ idx.cylEnc.length := by
    have := partStart_add_le ls (i := 9 + g) (by wr_omega)
    rwa [cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨g, hf.hg_lt⟩, ← hcyl_eq] at this
  have hstCgE_le : partStart ls (9 + idx.s + g) + Cg.verts.length ≤ idx.cylEnc.length := by
    have := partStart_add_le ls (i := 9 + idx.s + g) (by wr_omega)
    rw [cylParts_getD_ringEdges idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨g, hf.hg_lt⟩, hCg_edges, ← hcyl_eq] at this
    exact this
  -- Generalize expensive cylinder lengths, partStarts, hdrList, s1List BEFORE `sep_step`
  have hHdrL : (lhRunCropHdrList idx hf pCyl).length = 19 := by simp [lhRunCropHdrList]
  have hS1L : s1.toList.length = 15 := rfl
  generalize hcylLen : idx.cylEnc.length = cylLen at *
  generalize hstCgV : partStart ls (9 + g) = stCgV at *
  generalize hstCgE : partStart ls (9 + idx.s + g) = stCgE at *
  generalize hHdrList_def : lhRunCropHdrList idx hf pCyl = hdrList at *
  generalize hS1List_def : s1.toList = s1List at *
  have hH0 : hdrList[0]'(by wr_omega) = idx.s := by subst hdrList; rfl
  have hH3 : hdrList[3]'(by wr_omega) = idx.S.graph.n := by subst hdrList; rfl
  have hH10 : hdrList[10]'(by wr_omega) = idx.T.map.F := by subst hdrList; rfl
  have hH12 : hdrList[12]'(by wr_omega) = idx.T.centerFlag.1 := by subst hdrList; rfl
  have hH13 : hdrList[13]'(by wr_omega) = pCyl + stCgV := by subst hdrList; rw [← hstCgV]; rfl
  have hH14 : hdrList[14]'(by wr_omega) = pCyl + stCgE := by subst hdrList; rw [← hstCgE]; rfl
  have hH15 : hdrList[15]'(by wr_omega) = Cg.verts.length := by subst hdrList; rfl
  have hL0 : s1List[0]'(by wr_omega) = s1.pLbt := by subst s1List; rfl
  have hL1 : s1List[1]'(by wr_omega) = s1.pT0 := by subst s1List; rfl
  have hL2 : s1List[2]'(by wr_omega) = s1.pT1 := by subst s1List; rfl
  have hL3 : s1List[3]'(by wr_omega) = s1.pT2 := by subst s1List; rfl
  have hL5 : s1List[5]'(by wr_omega) = s1.pIsNode := by subst s1List; rfl
  have hL12 : s1List[12]'(by wr_omega) = s1.pEdgeCell := by subst s1List; rfl
  have hL13 : s1List[13]'(by wr_omega) = s1.pChordTab := by subst s1List; rfl
  let FT := idx.T.map.F
  let n := idx.S.graph.n
  let m := idx.S.graph.m
  let lenCg := Cg.verts.length
  -- Read 7 header fields and 7 s1 pointers
  sep_step; rw [hH0]
  sep_step; rw [hH3]
  sep_step; rw [hH10]
  sep_step; rw [hH12]
  sep_step; rw [hH13]
  sep_step; rw [hH14]
  sep_step; rw [hH15]
  clear hH0 hH3 hH10 hH12 hH13 hH14 hH15
  sep_step; rw [hL0]
  sep_step; rw [hL1]
  sep_step; rw [hL2]
  sep_step; rw [hL3]
  sep_step; rw [hL5]
  sep_step; rw [hL12]
  sep_step; rw [hL13]
  clear hL0 hL1 hL2 hL3 hL5 hL12 hL13
  -- Unpack only the 7 S1 atoms needed by TraceG1 + TraceG2, keeping the rest opaque
  have hS1_open : lhRunCropS1Tabs idx s1 =
      lhRunCropS2AS1Rest idx s1 *
      (Assn.list s1.pLbt (tab FT idx.T.map.labN) *
       Assn.list s1.pT0 (mapT0Table idx.T.map.toMap) *
       Assn.list s1.pT1 (mapT1Table idx.T.map.toMap) *
       Assn.list s1.pT2 (mapT2Table idx.T.map.toMap) *
       Assn.list s1.pIsNode (lcNodeMaskDet idx.T.map n) *
       Assn.list s1.pEdgeCell (lcEdgeCellTabDet idx.R.cells m) *
       Assn.list s1.pChordTab (lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) [])) := by
    dsimp only [lhRunCropS1Tabs, lhRunCropS1ATabs, lhRunCropS1BTabs, lhRunCropS2AS1Rest, FT, n, m, ls]; ac_rfl
  sep_apply hS1_open
  -- Block A pointer arithmetic (depth 0)
  let q0 := hp1 + 9
  let szA := 4 * lenCg + 3 * FT
  have hA_le : 9 + szA ≤ 14 * cylLen + 25 := by dsimp only [szA, lenCg, FT]; wr_omega
  sep_step -- q0
  sep_step -- pTmpCg
  sep_step; subst pGamRaw
  sep_step; rw [show hp1 + 9 + lenCg + lenCg = q0 + 2 * lenCg by dsimp only [q0, lenCg]; wr_omega] at hpOnC1; subst pOnC1
  sep_step; subst pTank1
  sep_step; rw [show q0 + 2 * lenCg + FT + 2 * FT = q0 + 2 * lenCg + 3 * FT by dsimp only [FT]; wr_omega] at hpCycA1; subst pCycA1
  sep_step; rw [show q0 + 2 * lenCg + 3 * FT + lenCg = q0 + 3 * lenCg + 3 * FT by dsimp only [lenCg]; wr_omega] at hpOmRaw; subst pOmRaw
  sep_apply (lhRun_free_split hp1 (9 + szA) (14 * cylLen + 25 + rem) (by wr_omega))
  sep_apply (lhRun_s2a_free_A hp1 lenCg FT)
  -- Call 1: lhRunCropTraceG1
  sep_apply hspCg
  have hw10 : 10 < 2 ^ w := by wr_omega
  have hTG1' := lhRun_meets_fix hTG1 ⟨idx, hf⟩
  dsimp only [lhRunCropTraceG1Spec, Spec.withCost] at hTG1'
  clear hTG1
  obtain ⟨hfA1, hfA2, hfA3, hfA4, hfA5, hfA6, hfA7, hfA8⟩ :=
    lhRun_s2a_fits_A hpCyl hstCgV_le hstCgE_le hA_le hSpFit
  sep_step from ()
  subst gLen
  sep_apply hspCg.symm
  clear hspCg hTG1' hfA1 hfA2 hfA3 hfA4 hfA5 hfA6 hfA7 hfA8
  have hFg_le : F_g.length ≤ lenCg := by assumption
  -- Block B pointer arithmetic (depth 0)
  let q1 := q0 + 4 * lenCg + 3 * FT
  let szB := n + 8 * idx.r + 2 + 4 * F_g.length
  let used2A := 9 + szA + szB
  have hAB_le : used2A ≤ 14 * cylLen + 25 := by dsimp only [used2A, szA, szB, lenCg, FT, n]; wr_omega
  sep_step; rw [show q0 + 3 * lenCg + 3 * FT + lenCg = q1 by dsimp only [q1, lenCg]; wr_omega] at hq1_1; subst q1_1
  sep_step -- pOmMask
  sep_step; subst pB0
  sep_step; subst pPts
  sep_step; rw [show q1 + n + 4 * idx.r + 4 * idx.r = q1 + n + 8 * idx.r by dsimp only [n]; wr_omega] at hpTmp2; subst pTmp2
  sep_step; subst pRotBuf
  sep_step; subst pDirBuf
  sep_step; rw [show q1 + n + 8 * idx.r + 2 + F_g.length + F_g.length = q1 + n + 8 * idx.r + 2 + 2 * F_g.length by wr_omega] at hpGamG; subst pGamG
  sep_step; rw [show q1 + n + 8 * idx.r + 2 + 2 * F_g.length + F_g.length = q1 + n + 8 * idx.r + 2 + 3 * F_g.length by wr_omega] at hpOmG; subst pOmG
  have hq1_eq : hp1 + (9 + szA) = q1 := by dsimp only [q1, q0, szA]; wr_omega
  rw [hq1_eq]
  sep_apply (lhRun_free_split q1 szB (14 * cylLen + 25 + rem - (9 + szA)) (by dsimp only [used2A] at hAB_le; wr_omega))
  sep_apply (lhRun_s2a_free_B q1 n idx.r F_g.length)
  -- Call 2: lhRunCropTraceG2
  have hTG2' := lhRun_meets_fix hTG2 ⟨idx, hf⟩
  dsimp only [lhRunCropTraceG2Spec, Spec.withCost] at hTG2'
  rw [hcylLen] at hTG2'
  clear hTG2
  have h92s_fit : 9 + 2 * idx.s + 4 * idx.r < 2 ^ w := by wr_omega
  obtain ⟨hfB1, hfB2, hfB3, hfB4, hfB5, hfB6, hfB7, hfB8, hfB9, hfB10, hfB11, hfB12⟩ :=
    lhRun_s2a_fits_B hFg_le hAB_le hSpFit
  sep_step from ()
  clear hTG2' h92s_fit hfB1 hfB2 hfB3 hfB4 hfB5 hfB6 hfB7 hfB8 hfB9 hfB10 hfB11 hfB12
  sep_step; rw [show q1 + n + 8 * idx.r + 2 + 3 * F_g.length + F_g.length = hp1 + used2A by
    dsimp only [used2A, q1, q0, szA, szB, n]; wr_omega] at hq2; subst q2
  -- Re-fold S1 tabs
  sep_apply hS1_open.symm
  -- Collapse dead buffers of Block A and Block B into junk2a
  have hJ1 : Assn.block q0 lenCg *
      (Assn.list (q0 + lenCg) (F_g.map Fin.val) * Assn.free (q0 + lenCg + F_g.length) (lenCg - F_g.length)) ≤
      Assn.block q0 lenCg * Assn.block (q0 + lenCg) lenCg :=
    mul_le_mul' (le_refl _) (lhRun_s2a_pad_le_block (q0 + lenCg) lenCg F_g.length _ (by simp) hFg_le)
  have hJ4 : Assn.list (q0 + 3 * lenCg + 3 * FT) Ω_raw *
      Assn.free (q0 + 3 * lenCg + 3 * FT + F_g.length) (lenCg - F_g.length) ≤
      Assn.block (q0 + 3 * lenCg + 3 * FT) lenCg :=
    lhRun_s2a_pad_le_block (q0 + 3 * lenCg + 3 * FT) lenCg F_g.length _ (by simp [Ω_raw]) hFg_le
  have hJB : Assn.free (q1 + n + 8 * idx.r) 2 *
      Assn.block (q1 + n + 8 * idx.r + 2) F_g.length *
      Assn.block (q1 + n + 8 * idx.r + 2 + F_g.length) F_g.length ≤
      Assn.block (q1 + n + 8 * idx.r) (2 + 2 * F_g.length) := by
    calc _ ≤ Assn.block (q1 + n + 8 * idx.r) 2 *
          Assn.block (q1 + n + 8 * idx.r + 2) F_g.length *
          Assn.block (q1 + n + 8 * idx.r + 2 + F_g.length) F_g.length :=
        mul_le_mul' (mul_le_mul' (Assn.free_le_block _ _) (le_refl _)) (le_refl _)
      _ = Assn.block (q1 + n + 8 * idx.r) (2 + 2 * F_g.length) := by
        rw [show 2 + 2 * F_g.length = 2 + (F_g.length + F_g.length) by wr_omega]
        simp only [Assn.block_add]; ac_rfl
  sep_apply hJ1; clear hJ1
  sep_apply hJ4; clear hJ4
  sep_apply hJB; clear hJB
  let s2a : LhRunCropS2APtrs :=
    { pOmMask := q1, pB0 := q1 + n, pPts := q1 + n + 4 * idx.r,
      pGamG := q1 + n + 8 * idx.r + 2 + 2 * F_g.length,
      pOmG := q1 + n + 8 * idx.r + 2 + 3 * F_g.length }
  let junk2a : Assn :=
    (Assn.block q0 lenCg * Assn.block (q0 + lenCg) lenCg) *
    Assn.block (q0 + 2 * lenCg + FT + FT) FT *
    Assn.block (q0 + 2 * lenCg + 3 * FT) lenCg *
    Assn.block (q0 + 3 * lenCg + 3 * FT) lenCg *
    Assn.block (q1 + n + 8 * idx.r) (2 + 2 * F_g.length)
  have hpackS2A : Assn.list s2a.pOmMask rc.omMask * Assn.list s2a.pB0 rc.b0 *
      Assn.list s2a.pPts ((List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0) *
      Assn.list s2a.pGamG rc.Γ_gFlags * Assn.list s2a.pOmG rc.Ω_g = lhRunCropS2ATabs idx s2a := by
    dsimp only [lhRunCropS2ATabs]; rw [hrc_def]
  sep_apply hpackS2A; clear hpackS2A
  -- Write pS2[0..5]
  sep_apply (lhRun_free_chunk6 hp1)
  iterate 6 sep_step
  dsimp only [List.set]
  have hS2AList_eq : [F_g.length, q1, q1 + n, q1 + n + 4 * idx.r,
      q1 + n + 8 * idx.r + 2 + 2 * F_g.length, q1 + n + 8 * idx.r + 2 + 3 * F_g.length] =
      s2a.toList idx := by
    dsimp only [LhRunCropS2APtrs.toList, s2a]; rw [hrc_def, hΩ_g_len]
  rw [hS2AList_eq]
  -- Block bound
  have hjunk2a_le : Assn.list hp1 (s2a.toList idx) * Assn.block (hp1 + 6) 3 *
      lhRunCropS2ATabs idx s2a *
      Assn.list (hp1 + 9 + 2 * lenCg) (cycleMarkArray idx.T.map.toMap F_g) *
      Assn.list (hp1 + 9 + 2 * lenCg + FT) rc.sideIn_g *
      junk2a ≤ Assn.block hp1 (hp1 + used2A - hp1) := by
    rw [Nat.add_sub_cancel_left]
    dsimp only [used2A, szA, szB]
    rw [lhRun_s2a_block_full hp1 lenCg FT n idx.r F_g.length]
    dsimp only [lhRunCropS2ATabs, junk2a, s2a]; rw [hrc_def]
    have hH : Assn.list hp1 (s2a.toList idx) * Assn.block (hp1 + 6) 3 ≤
        Assn.block hp1 6 * Assn.block (hp1 + 6) 3 :=
      mul_le_mul' (Assn.list_le_block (by simp [LhRunCropS2APtrs.toList])) (le_refl _)
    have hOnC : Assn.list (q0 + 2 * lenCg) (cycleMarkArray idx.T.map.toMap F_g) ≤
        Assn.block (q0 + 2 * lenCg) FT :=
      Assn.list_le_block (by simp [cycleMarkArray, FT])
    have hSide : Assn.list (q0 + 2 * lenCg + FT) rc.sideIn_g ≤
        Assn.block (q0 + 2 * lenCg + FT) FT :=
      Assn.list_le_block hsideIn_len
    have hB1 : Assn.list q1 rc.omMask * Assn.list (q1 + n) rc.b0 *
        Assn.list (q1 + n + 4 * idx.r) ((List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0) ≤
        Assn.block q1 n * Assn.block (q1 + n) (4 * idx.r) * Assn.block (q1 + n + 4 * idx.r) (4 * idx.r) :=
      mul_le_mul' (mul_le_mul' (Assn.list_le_block homMask_len) (Assn.list_le_block hb0_len))
        (Assn.list_le_block hpts_len)
    have hB2 : Assn.list (q1 + n + 8 * idx.r + 2 + 2 * F_g.length) rc.Γ_gFlags *
        Assn.list (q1 + n + 8 * idx.r + 2 + 3 * F_g.length) rc.Ω_g ≤
        Assn.block (q1 + n + 8 * idx.r + 2 + 2 * F_g.length) F_g.length *
        Assn.block (q1 + n + 8 * idx.r + 2 + 3 * F_g.length) F_g.length :=
      mul_le_mul' (Assn.list_le_block hΓ_g_len) (Assn.list_le_block hΩ_g_len)
    have hA_le' : (Assn.block q0 lenCg * Assn.block (q0 + lenCg) lenCg) *
        Assn.list (q0 + 2 * lenCg) (cycleMarkArray idx.T.map.toMap F_g) *
        (Assn.list (q0 + 2 * lenCg + FT) rc.sideIn_g * Assn.block (q0 + 2 * lenCg + FT + FT) FT) *
        Assn.block (q0 + 2 * lenCg + 3 * FT) lenCg *
        Assn.block (q0 + 3 * lenCg + 3 * FT) lenCg ≤
        Assn.block q0 lenCg * Assn.block (q0 + lenCg) lenCg *
        Assn.block (q0 + 2 * lenCg) FT *
        (Assn.block (q0 + 2 * lenCg + FT) FT * Assn.block (q0 + 2 * lenCg + FT + FT) FT) *
        Assn.block (q0 + 2 * lenCg + 3 * FT) lenCg *
        Assn.block (q0 + 3 * lenCg + 3 * FT) lenCg :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (le_refl _) hOnC)
        (mul_le_mul' hSide (le_refl _))) (le_refl _)) (le_refl _)
    have hcomb := mul_le_mul' (mul_le_mul' hH hA_le')
      (mul_le_mul' (mul_le_mul' hB1 (le_refl (Assn.block (q1 + n + 8 * idx.r) (2 + 2 * F_g.length)))) hB2)
    refine le_trans (le_of_eq ?_) (le_trans hcomb (le_of_eq (by simp only [mul_assoc]; rfl)))
    have hEq := lhRun_s2a_reassoc
      (Assn.list hp1 (s2a.toList idx)) (Assn.block (hp1 + 6) 3)
      (Assn.list q1 rc.omMask * Assn.list (q1 + n) rc.b0 *
        Assn.list (q1 + n + 4 * idx.r) ((List.range (4 * idx.r)).map fun k => (lhRay idx k).verts.getD (rc.b0.getD k 0) 0))
      (Assn.list (q1 + n + 8 * idx.r + 2 + 2 * F_g.length) rc.Γ_gFlags *
        Assn.list (q1 + n + 8 * idx.r + 2 + 3 * F_g.length) rc.Ω_g)
      (Assn.list (q0 + 2 * lenCg) (cycleMarkArray idx.T.map.toMap F_g))
      (Assn.list (q0 + 2 * lenCg + FT) rc.sideIn_g)
      (Assn.block q0 lenCg * Assn.block (q0 + lenCg) lenCg)
      (Assn.block (q0 + 2 * lenCg + FT + FT) FT)
      (Assn.block (q0 + 2 * lenCg + 3 * FT) lenCg)
      (Assn.block (q0 + 3 * lenCg + 3 * FT) lenCg)
      (Assn.block (q1 + n + 8 * idx.r) (2 + 2 * F_g.length))
    rw [← hEq]; simp only [mul_assoc]; rfl
  -- Cost and fit bounds
  have hCostTG1 : lhRunCropTraceG1Cost idx.T.map.F
      (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩).verts.length ≤ 1500 * cylLen + 600 := by
    dsimp only [lhRunCropTraceG1Cost, peelMapScanCost, markCycleFlagsCost, traceSideScanCost,
      alignCycleBySideCost, lcFlagLabelsCost]
    wr_omega
  have hCostTG2 : lhRunCropTraceG2Cost cylLen
      (idx.C ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩).verts.length ≤ 1500 * cylLen + 600 := by
    dsimp only [lhRunCropTraceG2Cost, lcOrientAlignCost]
    wr_omega
  have hS2AFits : s2a.Fits idx w := by
    dsimp only [LhRunCropS2APtrs.Fits, s2a]; rw [hrc_def, hΩ_g_len]
    dsimp only [used2A, q1, q0, szA, szB, lenCg, FT, n] at *; wr_omega
  have hOnCFit : hp1 + 9 + 2 * lenCg + idx.T.map.F < 2 ^ w := by
    dsimp only [used2A, szA, szB, lenCg, FT] at *; wr_omega
  have hSideFit : hp1 + 9 + 2 * lenCg + idx.T.map.F + idx.T.map.F < 2 ^ w := by
    dsimp only [used2A, szA, szB, lenCg, FT] at *; wr_omega
  have hrem_eq : q1 + szB = hp1 + used2A := by dsimp only [used2A, q1, q0, szA, szB]; wr_omega
  have hrem_len : 14 * cylLen + 25 + rem - (9 + szA) - szB =
      hp1 + (14 * cylLen + 25) + rem - (hp1 + used2A) := by dsimp only [used2A]; wr_omega
  rw [hrem_eq, hrem_len]
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  sep_exists pCyl, pHdr, pS1, hp1, s2a, junk2a
  dsimp only [junk2a, q1, q0, szA, szB, lenCg, FT, n, Expr.size]
  sep_entail

end MinorDecomp
