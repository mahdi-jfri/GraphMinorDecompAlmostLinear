/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropS1A
import all MinorDecomp.Nest.BandAlgoGlueChordTab
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Assembly Part 1B & Combined Stage 1 (`BandAlgoLetterHandleRunCropS1`)

Implements and verifies `lhRunCropStage1B` (cell/chord/shrunk unpack) and composes
`lhRunCropStage1A` with `lhRunCropStage1B` into `lhRunCropStage1`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 4. `lhRunCropStage1B`: Cell, Chord, and Shrunk Unpack -/

/-- Unpack `R.cells`, `edgeCell`, `chordTab`, and `shrunkFlags` starting at `p1`, write the 9 cell
pointers to `pS1 + 6`, and return `hp1`. -/
wram_def lhRunCropStage1B (unpackCells : ℕ) (pCyl, pHdr, pS1, p1) {
  s := mem[pHdr + 0]
  K := mem[pHdr + 1]
  nc := mem[pHdr + 2]
  m := mem[pHdr + 4]
  pR := mem[pHdr + 6]
  rLen := mem[pHdr + 7]
  cellsStart := mem[pHdr + 8]
  pFace := p1
  pNp := pFace + nc
  pPF := pNp + nc
  pPO := pPF + rLen
  pVF := pPO + nc + 1
  pVO := pVF + rLen
  pEF := pVO + nc + 1
  pEO := pEF + rLen
  pC0 := pEO + nc + 1
  pC1 := pC0 + nc
  pC2 := pC1 + nc
  pEdgeCell := pC2 + nc
  pChordTab := pEdgeCell + m
  pShrunk := pChordTab + 10 * nc
  hp1 := pShrunk + nc
  r2 := unpackCells(pCyl, s, K, nc, m, pR, cellsStart,
    pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO, pC0, pC1, pC2, pEdgeCell, pChordTab, pShrunk)
  mem[pS1 + 6] := pPF
  mem[pS1 + 7] := pPO
  mem[pS1 + 8] := pVF
  mem[pS1 + 9] := pVO
  mem[pS1 + 10] := pEF
  mem[pS1 + 11] := pEO
  mem[pS1 + 12] := pEdgeCell
  mem[pS1 + 13] := pChordTab
  mem[pS1 + 14] := pShrunk
  return hp1
}

/-- Space budget (in words) for `lhRunCropStage1B`. -/
def lhRunCropS1BSpace (cylLen : ℕ) : ℕ := 27 * cylLen + 20

/-- Time cost for `lhRunCropStage1B`. -/
def lhRunCropS1BCost (cylLen : ℕ) : ℕ := 3800 * cylLen + 1200

/-- Specification of `lhRunCropStage1B`. -/
noncomputable def lhRunCropStage1BSpec (w : ℕ) : Spec (LhRunCropTraceGIn × ℕ) where
  pre := fun ⟨x, rem⟩ args =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    ⨆ (pCyl : ℕ) (pHdr : ℕ) (pS1 : ℕ) (p1 : ℕ),
      ⌜args = [pCyl, pHdr, pS1, p1] ∧
        pCyl + cylLen < 2 ^ w ∧ pHdr + 19 < 2 ^ w ∧ pS1 + 15 < 2 ^ w ∧
        p1 + lhRunCropS1BSpace cylLen + rem < 2 ^ w ∧
        2 * cylLen + 100 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.free (pS1 + 6) 9 *
      Assn.free p1 (lhRunCropS1BSpace cylLen + rem)
  post := fun ⟨x, rem⟩ args ret =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    ⨆ (pCyl : ℕ) (pHdr : ℕ) (pS1 : ℕ) (p1 : ℕ) (b : LhRunCropS1BPtrs) (junkB : Assn),
      ⌜args = [pCyl, pHdr, pS1, p1] ∧
        p1 ≤ ret ∧ ret ≤ p1 + lhRunCropS1BSpace cylLen ∧
        b.Fits idx w ∧
        (lhRunCropS1BTabs idx b * junkB ≤ Assn.block p1 (ret - p1))⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pHdr (lhRunCropHdrList idx hf pCyl) *
      Assn.list (pS1 + 6) b.toList *
      lhRunCropS1BTabs idx b * junkB *
      Assn.free ret (p1 + lhRunCropS1BSpace cylLen + rem - ret)

/-! ## 5. `lhRunCropStage1`: Combined Stage 1 Entry -/

/-- Run `lhRunCropStage1A` followed by `lhRunCropStage1B`, returning `hp1`. -/
wram_def lhRunCropStage1 (stage1A stage1B : ℕ) (p, c, pCyl, hp) {
  p1 := stage1A(p, c, pCyl, hp)
  hp1 := stage1B(pCyl, hp + 52, hp + 71, p1)
  return hp1
}

/-- Space budget (in words) for `lhRunCropStage1`. -/
def lhRunCropS1Space (cylLen : ℕ) : ℕ := 32 * cylLen + 110

/-- Time cost for `lhRunCropStage1`. -/
def lhRunCropS1Cost (cylLen : ℕ) : ℕ := 5000 * cylLen + 2500

/-- Specification of `lhRunCropStage1`. -/
noncomputable def lhRunCropStage1Spec (w : ℕ) : Spec (LhRunCropTraceGIn × ℕ) where
  pre := fun ⟨x, rem⟩ args =>
    let idx := x.idx
    let cylLen := idx.cylEnc.length
    ⨆ (pCyl : ℕ) (hp : ℕ),
      ⌜args = [idx.p, idx.c, pCyl, hp] ∧
        pCyl + cylLen < 2 ^ w ∧
        hp + lhRunCropS1Space cylLen + rem < 2 ^ w ∧
        2 * cylLen + 100 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc * Assn.free hp (lhRunCropS1Space cylLen + rem)
  post := fun ⟨x, rem⟩ args ret =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    ⨆ (pCyl : ℕ) (hp : ℕ) (s1 : LhRunCropS1Ptrs) (junk1 : Assn),
      ⌜args = [idx.p, idx.c, pCyl, hp] ∧
        hp + 86 ≤ ret ∧ ret ≤ hp + lhRunCropS1Space cylLen ∧
        s1.Fits idx w ∧
        (Assn.list (hp + 52) (lhRunCropHdrList idx hf pCyl) *
          Assn.list (hp + 71) s1.toList * lhRunCropS1Tabs idx s1 * junk1 ≤
            Assn.block (hp + 52) (ret - (hp + 52)))⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.free hp 52 * Assn.list (hp + 52) (lhRunCropHdrList idx hf pCyl) *
      Assn.list (hp + 71) s1.toList * lhRunCropS1Tabs idx s1 * junk1 *
      Assn.free ret (hp + lhRunCropS1Space cylLen + rem - ret)

end

private lemma lhRun_free_chunk9 (p : ℕ) :
    Assn.free p 9 = Assn.list p [0, 0, 0, 0, 0] * Assn.list (p + 5) [0, 0, 0, 0] := by
  rw [show p + 5 = p + ([0, 0, 0, 0, 0] : List ℕ).length by rfl, ← Assn.list_append]; rfl

private lemma lhRun_list_join9 (p : ℕ) (a b : List ℕ) (ha : a.length = 5) :
    Assn.list p a * Assn.list (p + 5) b = Assn.list p (a ++ b) := by
  rw [show p + 5 = p + a.length by wr_omega, ← Assn.list_append]

private lemma lhRun_s1b_reassoc (C1 C2 J1 J2 : Assn) :
    (C1 * C2) * (J1 * J2) = J1 * C1 * J2 * C2 := by ac_rfl

private lemma lhRun_s1b_free_split (p1 nc rLen m : ℕ) :
    Assn.free p1 (19 * nc + 3 * rLen + m + 3) =
      Assn.free p1 nc * Assn.free (p1 + nc) nc *
      Assn.free (p1 + 2 * nc) rLen * Assn.free (p1 + 2 * nc + rLen) (nc + 1) *
      Assn.free (p1 + 3 * nc + rLen + 1) rLen * Assn.free (p1 + 3 * nc + 2 * rLen + 1) (nc + 1) *
      Assn.free (p1 + 4 * nc + 2 * rLen + 2) rLen * Assn.free (p1 + 4 * nc + 3 * rLen + 2) (nc + 1) *
      Assn.free (p1 + 5 * nc + 3 * rLen + 3) nc * Assn.free (p1 + 6 * nc + 3 * rLen + 3) nc *
      Assn.free (p1 + 7 * nc + 3 * rLen + 3) nc * Assn.free (p1 + 8 * nc + 3 * rLen + 3) m *
      Assn.free (p1 + 8 * nc + 3 * rLen + 3 + m) (10 * nc) *
      Assn.free (p1 + 18 * nc + 3 * rLen + 3 + m) nc := by
  rw [show 19 * nc + 3 * rLen + m + 3 =
    nc + (nc + (rLen + ((nc + 1) + (rLen + ((nc + 1) + (rLen + ((nc + 1) +
    (nc + (nc + (nc + (m + (10 * nc + nc)))))))))))) by wr_omega]
  simp only [lhRun_free_split_add]
  have e1 : p1 + nc + nc = p1 + 2 * nc := by wr_omega
  have e2 : p1 + 2 * nc + rLen + (nc + 1) = p1 + 3 * nc + rLen + 1 := by wr_omega
  have e3 : p1 + 3 * nc + rLen + 1 + rLen = p1 + 3 * nc + 2 * rLen + 1 := by wr_omega
  have e4 : p1 + 3 * nc + 2 * rLen + 1 + (nc + 1) = p1 + 4 * nc + 2 * rLen + 2 := by wr_omega
  have e5 : p1 + 4 * nc + 2 * rLen + 2 + rLen = p1 + 4 * nc + 3 * rLen + 2 := by wr_omega
  have e6 : p1 + 4 * nc + 3 * rLen + 2 + (nc + 1) = p1 + 5 * nc + 3 * rLen + 3 := by wr_omega
  have e7 : p1 + 5 * nc + 3 * rLen + 3 + nc = p1 + 6 * nc + 3 * rLen + 3 := by wr_omega
  have e8 : p1 + 6 * nc + 3 * rLen + 3 + nc = p1 + 7 * nc + 3 * rLen + 3 := by wr_omega
  have e9 : p1 + 7 * nc + 3 * rLen + 3 + nc = p1 + 8 * nc + 3 * rLen + 3 := by wr_omega
  have e10 : p1 + 8 * nc + 3 * rLen + 3 + m + 10 * nc = p1 + 18 * nc + 3 * rLen + 3 + m := by wr_omega
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, mul_assoc]

private lemma lhRun_s1b_block_split (p1 nc rLen m : ℕ) :
    Assn.block p1 (19 * nc + 3 * rLen + m + 3) =
      (Assn.block p1 nc * Assn.block (p1 + nc) nc) *
      (Assn.block (p1 + 2 * nc) rLen * Assn.block (p1 + 2 * nc + rLen) (nc + 1) *
       Assn.block (p1 + 3 * nc + rLen + 1) rLen * Assn.block (p1 + 3 * nc + 2 * rLen + 1) (nc + 1) *
       Assn.block (p1 + 4 * nc + 2 * rLen + 2) rLen * Assn.block (p1 + 4 * nc + 3 * rLen + 2) (nc + 1)) *
      (Assn.block (p1 + 5 * nc + 3 * rLen + 3) nc * Assn.block (p1 + 6 * nc + 3 * rLen + 3) nc *
       Assn.block (p1 + 7 * nc + 3 * rLen + 3) nc) *
      (Assn.block (p1 + 8 * nc + 3 * rLen + 3) m *
       Assn.block (p1 + 8 * nc + 3 * rLen + 3 + m) (10 * nc) *
       Assn.block (p1 + 18 * nc + 3 * rLen + 3 + m) nc) := by
  rw [show 19 * nc + 3 * rLen + m + 3 =
    nc + (nc + (rLen + ((nc + 1) + (rLen + ((nc + 1) + (rLen + ((nc + 1) +
    (nc + (nc + (nc + (m + (10 * nc + nc)))))))))))) by wr_omega]
  simp only [Assn.block_add]
  have e1 : p1 + nc + nc = p1 + 2 * nc := by wr_omega
  have e2 : p1 + 2 * nc + rLen + (nc + 1) = p1 + 3 * nc + rLen + 1 := by wr_omega
  have e3 : p1 + 3 * nc + rLen + 1 + rLen = p1 + 3 * nc + 2 * rLen + 1 := by wr_omega
  have e4 : p1 + 3 * nc + 2 * rLen + 1 + (nc + 1) = p1 + 4 * nc + 2 * rLen + 2 := by wr_omega
  have e5 : p1 + 4 * nc + 2 * rLen + 2 + rLen = p1 + 4 * nc + 3 * rLen + 2 := by wr_omega
  have e6 : p1 + 4 * nc + 3 * rLen + 2 + (nc + 1) = p1 + 5 * nc + 3 * rLen + 3 := by wr_omega
  have e7 : p1 + 5 * nc + 3 * rLen + 3 + nc = p1 + 6 * nc + 3 * rLen + 3 := by wr_omega
  have e8 : p1 + 6 * nc + 3 * rLen + 3 + nc = p1 + 7 * nc + 3 * rLen + 3 := by wr_omega
  have e9 : p1 + 7 * nc + 3 * rLen + 3 + nc = p1 + 8 * nc + 3 * rLen + 3 := by wr_omega
  have e10 : p1 + 8 * nc + 3 * rLen + 3 + m + 10 * nc = p1 + 18 * nc + 3 * rLen + 3 + m := by wr_omega
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, mul_assoc]

private lemma lhRun_s1b_fits {p1 nc rLen m cylLen rem W : ℕ}
    (hR : rLen ≤ cylLen) (hm : 2 + 2 * m ≤ cylLen) (hnc : nc ≤ cylLen)
    (hSp : p1 + (27 * cylLen + 20) + rem < W) :
    p1 + nc < W ∧ p1 + nc + nc < W ∧ p1 + 2 * nc + rLen < W ∧
    p1 + 2 * nc + rLen + nc + 1 < W ∧ p1 + 3 * nc + rLen + 1 + rLen < W ∧
    p1 + 3 * nc + 2 * rLen + 1 + nc + 1 < W ∧ p1 + 4 * nc + 2 * rLen + 2 + rLen < W ∧
    p1 + 4 * nc + 3 * rLen + 2 + nc + 1 < W ∧ p1 + 5 * nc + 3 * rLen + 3 + nc < W ∧
    p1 + 6 * nc + 3 * rLen + 3 + nc < W ∧ p1 + 7 * nc + 3 * rLen + 3 + nc < W ∧
    p1 + 8 * nc + 3 * rLen + 3 + m < W ∧ p1 + 8 * nc + 3 * rLen + 3 + m + 10 * nc < W ∧
    p1 + 18 * nc + 3 * rLen + 3 + m + nc < W := by
  wr_omega

public theorem lhRun_meets_fix {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    (h : Meets w p f S) (x : α) :
    Meets w p f ⟨fun _ : Unit => S.pre x, fun _ : Unit => S.post x⟩ := by
  rcases h with ⟨body, hbody, htri⟩
  exact ⟨body, hbody, fun _ => htri x⟩

set_option maxHeartbeats 600000 in
public theorem lhRunCropStage1B_meets {w : ℕ} {p : Program}
    {fn unpackCells : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage1B unpackCells))
    (hUC : Meets w p unpackCells ((lhRunCropUnpackCellsSpec w).withCost fun x _ =>
      lhRunCropUnpackCellsCost x.idx.R.encode.length x.idx.R.cells.length)) :
    Meets w p fn ((lhRunCropStage1BSpec w).withCost fun x _ =>
      lhRunCropS1BCost x.1.idx.cylEnc.length) := by
  sep_enter x with hpCyl hpHdr hpS1 hSpFit h2cyl
  rcases x with ⟨⟨idx, hf⟩, rem⟩
  dsimp only [lhRunCropStage1BSpec, Spec.withCost, lhRunCropS1BSpace, lhRunCropS1BCost] at *
  have hdims := lhRunCrop_cyl_dims idx hf
  have hR_le := hdims.1
  have hn_le := hdims.2.1
  have hm_le := hdims.2.2.1
  have hnc_le := hdims.2.2.2.2.1
  have hcs_le := hdims.2.2.2.2.2.1
  have hls_le := hdims.2.2.2.2.2.2.2.2.1
  have hls_eq := hdims.2.2.2.2.2.2.2.2.2.2
  clear hdims
  wr_set ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P with hls_def
  have hHdrL : (lhRunCropHdrList idx hf pCyl).length = 19 := by simp [lhRunCropHdrList]
  have hH0 : (lhRunCropHdrList idx hf pCyl)[0]'(by rw [hHdrL]; wr_omega) = idx.s := rfl
  have hH1 : (lhRunCropHdrList idx hf pCyl)[1]'(by rw [hHdrL]; wr_omega) = idx.K := rfl
  have hH2 : (lhRunCropHdrList idx hf pCyl)[2]'(by rw [hHdrL]; wr_omega) = idx.R.cells.length := rfl
  have hH4 : (lhRunCropHdrList idx hf pCyl)[4]'(by rw [hHdrL]; wr_omega) = idx.S.graph.m := rfl
  have hH6 : (lhRunCropHdrList idx hf pCyl)[6]'(by rw [hHdrL]; wr_omega) = pCyl + partStart ls 3 := rfl
  have hH7 : (lhRunCropHdrList idx hf pCyl)[7]'(by rw [hHdrL]; wr_omega) = idx.R.encode.length := rfl
  have hH8 : (lhRunCropHdrList idx hf pCyl)[8]'(by rw [hHdrL]; wr_omega) = 1 + 4 * idx.R.map.F + 2 := rfl
  generalize hcylLen : idx.cylEnc.length = cylLen at *
  generalize hst3 : partStart ls 3 = st3 at *
  generalize hrLen_def : idx.R.encode.length = rLen at *
  let m := idx.S.graph.m
  let nc := idx.R.cells.length
  let usedB := 19 * nc + 3 * rLen + m + 3
  have husedB_le : usedB ≤ 27 * cylLen + 20 := by dsimp only [usedB, nc, m]; wr_omega
  -- Read 7 header fields, then generalize hdrList
  sep_step; subst s; rw [hH0]
  sep_step; subst K; rw [hH1]
  sep_step; subst nc_1; rw [hH2]
  sep_step; subst m_1; rw [hH4]
  sep_step; subst pR; rw [hH6]
  sep_step; subst rLen_1; rw [hH7]
  sep_step; subst cellsStart; rw [hH8]
  clear hH0 hH1 hH2 hH4 hH6 hH7 hH8
  generalize hHdrList_def : lhRunCropHdrList idx hf pCyl = hdrList at *
  -- Compute the 15 cell buffer pointers, substituting & normalizing each immediately (depth 0!)
  sep_step -- pFace := p1
  sep_step; subst pNp
  sep_step; rw [show p1 + idx.R.cells.length + idx.R.cells.length = p1 + 2 * nc by dsimp only [nc]; wr_omega] at hpPF; subst pPF
  sep_step; subst pPO -- pPO := pPF + rLen
  sep_step; rw [show p1 + 2 * nc + rLen + idx.R.cells.length + 1 = p1 + 3 * nc + rLen + 1 by dsimp only [nc]; wr_omega] at hpVF; subst pVF
  sep_step; rw [show p1 + 3 * nc + rLen + 1 + rLen = p1 + 3 * nc + 2 * rLen + 1 by wr_omega] at hpVO; subst pVO -- pVO := pVF + rLen
  sep_step; rw [show p1 + 3 * nc + 2 * rLen + 1 + idx.R.cells.length + 1 = p1 + 4 * nc + 2 * rLen + 2 by dsimp only [nc]; wr_omega] at hpEF; subst pEF
  sep_step; rw [show p1 + 4 * nc + 2 * rLen + 2 + rLen = p1 + 4 * nc + 3 * rLen + 2 by wr_omega] at hpEO; subst pEO -- pEO := pEF + rLen
  sep_step; rw [show p1 + 4 * nc + 3 * rLen + 2 + idx.R.cells.length + 1 = p1 + 5 * nc + 3 * rLen + 3 by dsimp only [nc]; wr_omega] at hpC0; subst pC0
  sep_step; rw [show p1 + 5 * nc + 3 * rLen + 3 + idx.R.cells.length = p1 + 6 * nc + 3 * rLen + 3 by dsimp only [nc]; wr_omega] at hpC1; subst pC1
  sep_step; rw [show p1 + 6 * nc + 3 * rLen + 3 + idx.R.cells.length = p1 + 7 * nc + 3 * rLen + 3 by dsimp only [nc]; wr_omega] at hpC2; subst pC2
  sep_step; rw [show p1 + 7 * nc + 3 * rLen + 3 + idx.R.cells.length = p1 + 8 * nc + 3 * rLen + 3 by dsimp only [nc]; wr_omega] at hpEdgeCell; subst pEdgeCell
  sep_step; subst pChordTab
  sep_step; rw [show p1 + 8 * nc + 3 * rLen + 3 + idx.S.graph.m + 10 * idx.R.cells.length = p1 + 18 * nc + 3 * rLen + 3 + m by dsimp only [nc, m]; wr_omega] at hpShrunk; subst pShrunk
  sep_step; rw [show p1 + 18 * nc + 3 * rLen + 3 + m + idx.R.cells.length = p1 + 19 * nc + 3 * rLen + 3 + m by dsimp only [nc]; wr_omega] at hhp1; subst hp1
  -- Now split free p1 into cell buffers
  sep_apply (lhRun_free_split p1 usedB (27 * cylLen + 20 + rem) (by wr_omega))
  sep_apply (lhRun_s1b_free_split p1 nc rLen m)
  -- Call unpackCells (specialize & abstract cylLen/rLen/st3 so `assumption` never unfolds cylEnc/R.encode!)
  have hUC' := lhRun_meets_fix hUC ⟨idx⟩
  dsimp only [lhRunCropUnpackCellsSpec, Spec.withCost] at hUC'
  rw [← hls_def, hcylLen, hrLen_def, hst3] at hUC'
  clear hUC
  have hPortsW : ∀ v ∈ (idx.R.cells.map Cell.ports).flatten, v + 1 < 2 ^ w := fun v hv => by
    have := hf.hPorts_lt v hv; wr_omega
  have hBaseFit : (9 + 3 * idx.s + 2 * idx.K) + cylLen < 2 ^ w := by wr_omega
  have hCSFit : (1 + 4 * idx.R.map.F + 2) + rLen < 2 ^ w := by wr_omega
  have hw10 : 10 < 2 ^ w := by wr_omega
  obtain ⟨hpFace_f, hpNp_f, hpPF_f, hpPO_f, hpVF_f, hpVO_f, hpEF_f, hpEO_f,
    hpC0_f, hpC1_f, hpC2_f, hpEC_f, hpCh_f, hpSh_f⟩ := lhRun_s1b_fits hR_le hm_le hnc_le hSpFit
  sep_step from ()
  clear hUC' hBaseFit hCSFit hPortsW hpFace_f hpNp_f hpPF_f hpPO_f hpVF_f hpVO_f
    hpEF_f hpEO_f hpC0_f hpC1_f hpC2_f hpEC_f hpCh_f hpSh_f
  obtain ⟨hPfl, hVfl, hEfl, _, _, _⟩ := lhRun_cells_flat_le_rend idx.R
  -- Split padded pPF, pVF, pEF and package b and junkB before writing pS1[6..14]
  sep_apply (lhRun_list_pad_split (p1 + 2 * nc) (idx.R.cells.map Cell.ports).flatten
    (rLen - (idx.R.cells.map Cell.ports).flatten.length))
  sep_apply (lhRun_list_pad_split (p1 + 3 * nc + rLen + 1) (idx.R.cells.map Cell.verts).flatten
    (rLen - (idx.R.cells.map Cell.verts).flatten.length))
  sep_apply (lhRun_list_pad_split (p1 + 4 * nc + 2 * rLen + 2) (idx.R.cells.map Cell.edges).flatten
    (rLen - (idx.R.cells.map Cell.edges).flatten.length))
  sep_apply (Assn.list_le_block (show (idx.R.cells.map Cell.face).length = nc by simp [nc]))
  sep_apply (Assn.list_le_block (show (idx.R.cells.map fun c => c.ports.length).length = nc by simp [nc]))
  sep_apply (Assn.list_le_block (show (idx.R.cells.map fun c => cellPortCode c 0).length = nc by simp [nc]))
  sep_apply (Assn.list_le_block (show (idx.R.cells.map fun c => cellPortCode c 1).length = nc by simp [nc]))
  sep_apply (Assn.list_le_block (show (idx.R.cells.map fun c => cellPortCode c 2).length = nc by simp [nc]))
  let b : LhRunCropS1BPtrs :=
    { pPF := p1 + 2 * nc, pPO := p1 + 2 * nc + rLen,
      pVF := p1 + 3 * nc + rLen + 1, pVO := p1 + 3 * nc + 2 * rLen + 1,
      pEF := p1 + 4 * nc + 2 * rLen + 2, pEO := p1 + 4 * nc + 3 * rLen + 2,
      pEdgeCell := p1 + 8 * nc + 3 * rLen + 3,
      pChordTab := p1 + 8 * nc + 3 * rLen + 3 + m,
      pShrunk := p1 + 18 * nc + 3 * rLen + 3 + m }
  let junkB : Assn :=
    (Assn.block p1 nc * Assn.block (p1 + nc) nc) *
    (Assn.block (p1 + 5 * nc + 3 * rLen + 3) nc *
     Assn.block (p1 + 6 * nc + 3 * rLen + 3) nc *
     Assn.block (p1 + 7 * nc + 3 * rLen + 3) nc)
  have hpackB : Assn.list (p1 + 2 * nc) (idx.R.cells.map Cell.ports).flatten *
      Assn.free (p1 + 2 * nc + (idx.R.cells.map Cell.ports).flatten.length)
        (rLen - (idx.R.cells.map Cell.ports).flatten.length) *
      Assn.list (p1 + 2 * nc + rLen) (csrListOffs (idx.R.cells.map Cell.ports)) *
      Assn.list (p1 + 3 * nc + rLen + 1) (idx.R.cells.map Cell.verts).flatten *
      Assn.free (p1 + 3 * nc + rLen + 1 + (idx.R.cells.map Cell.verts).flatten.length)
        (rLen - (idx.R.cells.map Cell.verts).flatten.length) *
      Assn.list (p1 + 3 * nc + 2 * rLen + 1) (csrListOffs (idx.R.cells.map Cell.verts)) *
      Assn.list (p1 + 4 * nc + 2 * rLen + 2) (idx.R.cells.map Cell.edges).flatten *
      Assn.free (p1 + 4 * nc + 2 * rLen + 2 + (idx.R.cells.map Cell.edges).flatten.length)
        (rLen - (idx.R.cells.map Cell.edges).flatten.length) *
      Assn.list (p1 + 4 * nc + 3 * rLen + 2) (csrListOffs (idx.R.cells.map Cell.edges)) *
      Assn.list (p1 + 8 * nc + 3 * rLen + 3) (lcEdgeCellTabDet idx.R.cells m) *
      Assn.list (p1 + 8 * nc + 3 * rLen + 3 + m) (lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []) *
      Assn.list (p1 + 18 * nc + 3 * rLen + 3 + m) (List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1) =
      lhRunCropS1BTabs idx b := by
    dsimp only [lhRunCropS1BTabs, b]; rw [hrLen_def]
  sep_apply hpackB; clear hpackB
  -- Write 9 cell pointers to pS1 + 6 in 2 chunks (5 + 4)
  sep_apply (lhRun_free_chunk9 (pS1 + 6))
  iterate 9 sep_step
  sep_apply (lhRun_list_join9 (pS1 + 6) _ _ rfl)
  dsimp only [List.set, List.cons_append, List.nil_append]
  -- Prove block bound
  have hret_eq : p1 + 19 * nc + 3 * rLen + 3 + m = p1 + usedB := by dsimp only [usedB]; wr_omega
  have hjunkB_le : lhRunCropS1BTabs idx b * junkB ≤ Assn.block p1 (p1 + usedB - p1) := by
    rw [Nat.add_sub_cancel_left]
    dsimp only [usedB]
    rw [lhRun_s1b_block_split p1 nc rLen m]
    dsimp only [lhRunCropS1BTabs, junkB, b]; rw [hrLen_def]
    have hpadP : Assn.list (p1 + 2 * nc) (idx.R.cells.map Cell.ports).flatten *
        Assn.free (p1 + 2 * nc + (idx.R.cells.map Cell.ports).flatten.length)
          (rLen - (idx.R.cells.map Cell.ports).flatten.length) ≤ Assn.block (p1 + 2 * nc) rLen := by
      calc _ ≤ Assn.block _ _ * Assn.block _ _ := mul_le_mul' (Assn.list_le_block rfl) (Assn.free_le_block _ _)
        _ = _ := by rw [← Assn.block_add, Nat.add_sub_cancel' (by rw [← hrLen_def]; exact hPfl)]
    have hpadV : Assn.list (p1 + 3 * nc + rLen + 1) (idx.R.cells.map Cell.verts).flatten *
        Assn.free (p1 + 3 * nc + rLen + 1 + (idx.R.cells.map Cell.verts).flatten.length)
          (rLen - (idx.R.cells.map Cell.verts).flatten.length) ≤ Assn.block (p1 + 3 * nc + rLen + 1) rLen := by
      calc _ ≤ Assn.block _ _ * Assn.block _ _ := mul_le_mul' (Assn.list_le_block rfl) (Assn.free_le_block _ _)
        _ = _ := by rw [← Assn.block_add, Nat.add_sub_cancel' (by rw [← hrLen_def]; exact hVfl)]
    have hpadE : Assn.list (p1 + 4 * nc + 2 * rLen + 2) (idx.R.cells.map Cell.edges).flatten *
        Assn.free (p1 + 4 * nc + 2 * rLen + 2 + (idx.R.cells.map Cell.edges).flatten.length)
          (rLen - (idx.R.cells.map Cell.edges).flatten.length) ≤ Assn.block (p1 + 4 * nc + 2 * rLen + 2) rLen := by
      calc _ ≤ Assn.block _ _ * Assn.block _ _ := mul_le_mul' (Assn.list_le_block rfl) (Assn.free_le_block _ _)
        _ = _ := by rw [← Assn.block_add, Nat.add_sub_cancel' (by rw [← hrLen_def]; exact hEfl)]
    have hC1 : (Assn.list (p1 + 2 * nc) (idx.R.cells.map Cell.ports).flatten *
          Assn.free (p1 + 2 * nc + (idx.R.cells.map Cell.ports).flatten.length)
            (rLen - (idx.R.cells.map Cell.ports).flatten.length)) *
        Assn.list (p1 + 2 * nc + rLen) (csrListOffs (idx.R.cells.map Cell.ports)) *
        (Assn.list (p1 + 3 * nc + rLen + 1) (idx.R.cells.map Cell.verts).flatten *
          Assn.free (p1 + 3 * nc + rLen + 1 + (idx.R.cells.map Cell.verts).flatten.length)
            (rLen - (idx.R.cells.map Cell.verts).flatten.length)) *
        Assn.list (p1 + 3 * nc + 2 * rLen + 1) (csrListOffs (idx.R.cells.map Cell.verts)) *
        (Assn.list (p1 + 4 * nc + 2 * rLen + 2) (idx.R.cells.map Cell.edges).flatten *
          Assn.free (p1 + 4 * nc + 2 * rLen + 2 + (idx.R.cells.map Cell.edges).flatten.length)
            (rLen - (idx.R.cells.map Cell.edges).flatten.length)) *
        Assn.list (p1 + 4 * nc + 3 * rLen + 2) (csrListOffs (idx.R.cells.map Cell.edges)) ≤
        Assn.block (p1 + 2 * nc) rLen * Assn.block (p1 + 2 * nc + rLen) (nc + 1) *
        Assn.block (p1 + 3 * nc + rLen + 1) rLen * Assn.block (p1 + 3 * nc + 2 * rLen + 1) (nc + 1) *
        Assn.block (p1 + 4 * nc + 2 * rLen + 2) rLen * Assn.block (p1 + 4 * nc + 3 * rLen + 2) (nc + 1) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
        hpadP (Assn.list_le_block (by simp [csrListOffs, nc])))
        hpadV) (Assn.list_le_block (by simp [csrListOffs, nc])))
        hpadE) (Assn.list_le_block (by simp [csrListOffs, nc]))
    have hC2 : Assn.list (p1 + 8 * nc + 3 * rLen + 3) (lcEdgeCellTabDet idx.R.cells m) *
        Assn.list (p1 + 8 * nc + 3 * rLen + 3 + m) (lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []) *
        Assn.list (p1 + 18 * nc + 3 * rLen + 3 + m) (List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1) ≤
        Assn.block (p1 + 8 * nc + 3 * rLen + 3) m *
        Assn.block (p1 + 8 * nc + 3 * rLen + 3 + m) (10 * nc) *
        Assn.block (p1 + 18 * nc + 3 * rLen + 3 + m) nc :=
      mul_le_mul' (mul_le_mul' (Assn.list_le_block (lhRun_edgeCellTab_length ..))
        (Assn.list_le_block (by simp [lcChordTabDet, nc]))) (Assn.list_le_block (by simp))
    have hcomb := mul_le_mul' (mul_le_mul' (mul_le_mul'
      (le_refl (Assn.block p1 nc * Assn.block (p1 + nc) nc)) hC1)
      (le_refl (Assn.block (p1 + 5 * nc + 3 * rLen + 3) nc *
        Assn.block (p1 + 6 * nc + 3 * rLen + 3) nc *
        Assn.block (p1 + 7 * nc + 3 * rLen + 3) nc))) hC2
    refine le_trans (le_of_eq ?_) hcomb
    have hEq := lhRun_s1b_reassoc
      ((Assn.list (p1 + 2 * nc) (idx.R.cells.map Cell.ports).flatten *
          Assn.free (p1 + 2 * nc + (idx.R.cells.map Cell.ports).flatten.length)
            (rLen - (idx.R.cells.map Cell.ports).flatten.length)) *
        Assn.list (p1 + 2 * nc + rLen) (csrListOffs (idx.R.cells.map Cell.ports)) *
        (Assn.list (p1 + 3 * nc + rLen + 1) (idx.R.cells.map Cell.verts).flatten *
          Assn.free (p1 + 3 * nc + rLen + 1 + (idx.R.cells.map Cell.verts).flatten.length)
            (rLen - (idx.R.cells.map Cell.verts).flatten.length)) *
        Assn.list (p1 + 3 * nc + 2 * rLen + 1) (csrListOffs (idx.R.cells.map Cell.verts)) *
        (Assn.list (p1 + 4 * nc + 2 * rLen + 2) (idx.R.cells.map Cell.edges).flatten *
          Assn.free (p1 + 4 * nc + 2 * rLen + 2 + (idx.R.cells.map Cell.edges).flatten.length)
            (rLen - (idx.R.cells.map Cell.edges).flatten.length)) *
        Assn.list (p1 + 4 * nc + 3 * rLen + 2) (csrListOffs (idx.R.cells.map Cell.edges)))
      (Assn.list (p1 + 8 * nc + 3 * rLen + 3) (lcEdgeCellTabDet idx.R.cells m) *
        Assn.list (p1 + 8 * nc + 3 * rLen + 3 + m) (lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []) *
        Assn.list (p1 + 18 * nc + 3 * rLen + 3 + m) (List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1))
      (Assn.block p1 nc * Assn.block (p1 + nc) nc)
      (Assn.block (p1 + 5 * nc + 3 * rLen + 3) nc *
        Assn.block (p1 + 6 * nc + 3 * rLen + 3) nc *
        Assn.block (p1 + 7 * nc + 3 * rLen + 3) nc)
    rw [← hEq]; simp only [mul_assoc]; rfl
  have hCostUC : lhRunCropUnpackCellsCost rLen idx.R.cells.length ≤ 3500 * cylLen + 800 := by
    dsimp only [lhRunCropUnpackCellsCost, lcReadCellsCost, lcPortCodesCost, lcEdgeCellTabCost,
      lcCylChordTabCost, lcSelectShrunkCost]
    wr_omega
  have hbFits : b.Fits idx w := by
    dsimp only [LhRunCropS1BPtrs.Fits, b, nc, m]; rw [hrLen_def]; wr_omega
  rw [hret_eq] at *
  have hrem_eq : 27 * cylLen + 20 + rem - usedB = p1 + (27 * cylLen + 20) + rem - (p1 + usedB) := by wr_omega
  rw [hrem_eq]
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  sep_exists pCyl, pHdr, pS1, p1, b, junkB
  dsimp only [junkB, nc, m, Expr.size]
  sep_entail

public theorem lhRunCropStage1_meets {w : ℕ} {p : Program}
    {fn stage1A stage1B : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage1 stage1A stage1B))
    (h1A : Meets w p stage1A ((lhRunCropStage1ASpec w).withCost fun x _ =>
      lhRunCropS1ACost x.1.idx.cylEnc.length))
    (h1B : Meets w p stage1B ((lhRunCropStage1BSpec w).withCost fun x _ =>
      lhRunCropS1BCost x.1.idx.cylEnc.length)) :
    Meets w p fn ((lhRunCropStage1Spec w).withCost fun x _ =>
      lhRunCropS1Cost x.1.idx.cylEnc.length) := by
  sep_enter x with hpCyl hSpFit h2cyl
  rcases x with ⟨⟨idx, hf⟩, rem⟩
  dsimp only [lhRunCropStage1Spec, Spec.withCost, lhRunCropS1Space, lhRunCropS1Cost] at *
  generalize hcylLen : idx.cylEnc.length = cylLen at *
  -- Call Stage1A with remaining space (27 * cylLen + 20 + rem)
  have hremA : 32 * cylLen + 110 + rem = lhRunCropS1ASpace cylLen + (27 * cylLen + 20 + rem) := by
    dsimp only [lhRunCropS1ASpace]; wr_omega
  rw [hremA]
  have hpCyl_orig : pCyl + idx.cylEnc.length < 2 ^ w := by rw [hcylLen]; exact hpCyl
  have hFitA : hp + lhRunCropS1ASpace idx.cylEnc.length + (27 * cylLen + 20 + rem) < 2 ^ w := by
    rw [hcylLen]; dsimp only [lhRunCropS1ASpace]; wr_omega
  have h2cyl_orig : 2 * idx.cylEnc.length + 100 < 2 ^ w := by rw [hcylLen]; exact h2cyl
  sep_apply (show Assn.free hp (lhRunCropS1ASpace cylLen + (27 * cylLen + 20 + rem)) =
    Assn.free hp (lhRunCropS1ASpace idx.cylEnc.length + (27 * cylLen + 20 + rem)) by rw [hcylLen])
  sep_step from ((⟨idx, hf⟩, 27 * cylLen + 20 + rem) : LhRunCropTraceGIn × ℕ)
  -- Call Stage1B with remaining space (hp + 32 * cylLen + 110 + rem - (p1 + 27 * cylLen + 20))
  have hp1_le : p1 ≤ hp + (5 * cylLen + 90) := by
    have h1 : p1 ≤ hp + lhRunCropS1ASpace idx.cylEnc.length := by assumption
    rw [hcylLen] at h1; dsimp only [lhRunCropS1ASpace] at h1; exact h1
  let remB := hp + (5 * cylLen + 90) + rem - p1
  have hremB_eq : hp + lhRunCropS1ASpace idx.cylEnc.length + (27 * cylLen + 20 + rem) - p1 =
      lhRunCropS1BSpace idx.cylEnc.length + remB := by
    rw [hcylLen]; dsimp only [lhRunCropS1ASpace, lhRunCropS1BSpace, remB]; wr_omega
  sep_apply (show Assn.free p1 (hp + lhRunCropS1ASpace idx.cylEnc.length + (27 * cylLen + 20 + rem) - p1) =
    Assn.free p1 (lhRunCropS1BSpace idx.cylEnc.length + remB) by rw [hremB_eq])
  have hpHdr_f : hp + 52 + 19 < 2 ^ w := by wr_omega
  have hpS1_f : hp + 71 + 15 < 2 ^ w := by wr_omega
  have hFitB : p1 + lhRunCropS1BSpace idx.cylEnc.length + remB < 2 ^ w := by
    rw [hcylLen]; dsimp only [lhRunCropS1BSpace, remB]; wr_omega
  sep_step from ((⟨idx, hf⟩, remB) : LhRunCropTraceGIn × ℕ)
  -- Join pS1[0..5] and pS1[6..14] and combine s1, junk1
  let s1 : LhRunCropS1Ptrs :=
    { pLbt := a.pLbt, pT0 := a.pT0, pT1 := a.pT1, pT2 := a.pT2, pLabT := a.pLabT,
      pIsNode := a.pIsNode, pPF := b.pPF, pPO := b.pPO, pVF := b.pVF, pVO := b.pVO,
      pEF := b.pEF, pEO := b.pEO, pEdgeCell := b.pEdgeCell, pChordTab := b.pChordTab,
      pShrunk := b.pShrunk }
  have hJoinS1 : Assn.list (hp + 71) a.toList * Assn.list (hp + 71 + 6) b.toList =
      Assn.list (hp + 71) s1.toList := by
    rw [show hp + 71 + 6 = hp + 71 + a.toList.length by rfl, ← Assn.list_append]; rfl
  sep_apply hJoinS1
  have hTabs : lhRunCropS1ATabs idx a * lhRunCropS1BTabs idx b = lhRunCropS1Tabs idx s1 := rfl
  sep_apply hTabs
  have hBlock1 : Assn.list (hp + 52) (lhRunCropHdrList idx hf pCyl) *
      Assn.list (hp + 71) s1.toList * lhRunCropS1Tabs idx s1 * (junkA * junkB) ≤
      Assn.block (hp + 52) (hp1 - (hp + 52)) := by
    have hA_le : Assn.list (hp + 52) (lhRunCropHdrList idx hf pCyl) *
        Assn.list (hp + 71) a.toList * Assn.block (hp + 77) 9 *
        lhRunCropS1ATabs idx a * junkA ≤ Assn.block (hp + 52) (p1 - (hp + 52)) := by assumption
    have hB_le : lhRunCropS1BTabs idx b * junkB ≤ Assn.block p1 (hp1 - p1) := by assumption
    have hS1_le : Assn.list (hp + 71) s1.toList ≤
        Assn.list (hp + 71) a.toList * Assn.block (hp + 77) 9 := by
      rw [← hJoinS1]
      exact mul_le_mul' (le_refl _) (Assn.list_le_block rfl)
    calc Assn.list (hp + 52) (lhRunCropHdrList idx hf pCyl) *
          Assn.list (hp + 71) s1.toList * lhRunCropS1Tabs idx s1 * (junkA * junkB)
        = (Assn.list (hp + 52) (lhRunCropHdrList idx hf pCyl) *
            Assn.list (hp + 71) s1.toList * lhRunCropS1ATabs idx a * junkA) *
          (lhRunCropS1BTabs idx b * junkB) := by
            rw [← hTabs]; ac_rfl
      _ ≤ (Assn.list (hp + 52) (lhRunCropHdrList idx hf pCyl) *
            Assn.list (hp + 71) a.toList * Assn.block (hp + 77) 9 *
            lhRunCropS1ATabs idx a * junkA) *
          (lhRunCropS1BTabs idx b * junkB) := by
            refine mul_le_mul' ?_ (le_refl _)
            have h1 := mul_le_mul' (mul_le_mul' (mul_le_mul'
              (le_refl (Assn.list (hp + 52) (lhRunCropHdrList idx hf pCyl))) hS1_le)
              (le_refl (lhRunCropS1ATabs idx a))) (le_refl junkA)
            simpa only [mul_assoc] using h1
      _ ≤ Assn.block (hp + 52) (p1 - (hp + 52)) * Assn.block p1 (hp1 - p1) := mul_le_mul' hA_le hB_le
      _ = Assn.block (hp + 52) (hp1 - (hp + 52)) := by
            have hp1_eq : p1 = (hp + 52) + (p1 - (hp + 52)) := by wr_omega
            conv_lhs => rw [hp1_eq, Nat.add_sub_cancel_left]
            rw [← Assn.block_add, show p1 - (hp + 52) + (hp1 - (hp + 52 + (p1 - (hp + 52)))) = hp1 - (hp + 52) by wr_omega]
  have hS1Fits : s1.Fits idx w := by
    have haF : a.Fits idx w := by assumption
    have hbF : b.Fits idx w := by assumption
    dsimp only [LhRunCropS1APtrs.Fits] at haF
    dsimp only [LhRunCropS1BPtrs.Fits] at hbF
    dsimp only [LhRunCropS1Ptrs.Fits, s1]
    wr_omega
  have hrem_end : p1 + lhRunCropS1BSpace idx.cylEnc.length + remB - hp1 =
      hp + (32 * cylLen + 110) + rem - hp1 := by
    rw [hcylLen]; dsimp only [lhRunCropS1BSpace, remB]; wr_omega
  rw [hrem_end]
  have hCost1A : lhRunCropS1ACost idx.cylEnc.length = 1000 * cylLen + 1100 := by
    rw [hcylLen]; rfl
  have hCost1B : lhRunCropS1BCost idx.cylEnc.length = 3800 * cylLen + 1200 := by
    rw [hcylLen]; rfl
  have hhp1_le : hp1 ≤ hp + (32 * cylLen + 110) := by
    have h1 : p1 ≤ hp + lhRunCropS1ASpace idx.cylEnc.length := by assumption
    have h2 : hp1 ≤ p1 + lhRunCropS1BSpace idx.cylEnc.length := by assumption
    rw [hcylLen] at h1 h2
    dsimp only [lhRunCropS1ASpace, lhRunCropS1BSpace] at h1 h2
    wr_omega
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  sep_exists pCyl, hp, s1, (junkA * junkB)
  dsimp only [Expr.size]; wr_omega

end MinorDecomp
