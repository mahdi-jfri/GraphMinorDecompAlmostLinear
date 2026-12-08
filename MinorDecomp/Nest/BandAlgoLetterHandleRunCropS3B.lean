/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropS3A
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Assembly Part 3B: Outer Cell Filtering (`BandAlgoLetterHandleRunCropS3B`)

Implements and verifies `lhRunCropStage3B`, which allocates the 9-word Stage 3B handoff array at
`hp3a` together with the `outerCells` output buffers, runs `lhRunCropOuter`, writes the 9 pointers
into `hp3a[0..8]`, and returns `hp3b`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pointer Record, Tables, and Specification -/

@[expose] public section

/-- Live pointers produced by Stage 3B (the 8 `outerCells` tables plus `pOCHdr`). -/
structure LhRunCropS3BPtrs where
  pOCFace : ℕ
  pOCNp : ℕ
  pOCPF : ℕ
  pOCPO : ℕ
  pOCVF : ℕ
  pOCVO : ℕ
  pOCEF : ℕ
  pOCEO : ℕ
  pOCHdr : ℕ

/-- The 9-word handoff list written at `pS3B := hp3a`. -/
def LhRunCropS3BPtrs.toList (s : LhRunCropS3BPtrs) : List ℕ :=
  [s.pOCFace, s.pOCNp, s.pOCPF, s.pOCPO, s.pOCVF, s.pOCVO, s.pOCEF, s.pOCEO, s.pOCHdr]

/-- Word-fit conditions for `LhRunCropS3BPtrs`. -/
def LhRunCropS3BPtrs.Fits (s : LhRunCropS3BPtrs) (idx : Lemma107Idx) (w : ℕ) : Prop :=
  let rc := (letterHandleCropDet idx).ring
  let O := rc.outerCells
  let ops := O.map Cell.ports
  let ovs := O.map Cell.verts
  let oes := O.map Cell.edges
  s.pOCFace + O.length < 2 ^ w ∧ s.pOCNp + O.length < 2 ^ w ∧
  s.pOCPF + ops.flatten.length < 2 ^ w ∧ s.pOCPO + O.length + 1 < 2 ^ w ∧
  s.pOCVF + ovs.flatten.length < 2 ^ w ∧ s.pOCVO + O.length + 1 < 2 ^ w ∧
  s.pOCEF + oes.flatten.length < 2 ^ w ∧ s.pOCEO + O.length + 1 < 2 ^ w ∧
  s.pOCHdr + 4 < 2 ^ w

/-- The 9 exact live tables produced by Stage 3B. -/
noncomputable def lhRunCropS3BTabs (idx : Lemma107Idx) (s : LhRunCropS3BPtrs) : Assn :=
  let rc := (letterHandleCropDet idx).ring
  let O := rc.outerCells
  let ops := O.map Cell.ports
  let ovs := O.map Cell.verts
  let oes := O.map Cell.edges
  Assn.list s.pOCFace (O.map Cell.face) *
  Assn.list s.pOCNp (O.map fun c => c.ports.length) *
  Assn.list s.pOCPF ops.flatten *
  Assn.list s.pOCPO (csrListOffs ops) *
  Assn.list s.pOCVF ovs.flatten *
  Assn.list s.pOCVO (csrListOffs ovs) *
  Assn.list s.pOCEF oes.flatten *
  Assn.list s.pOCEO (csrListOffs oes) *
  Assn.list s.pOCHdr [O.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length]

/-- The 7 Stage 1 cell tables read by Stage 3B (left unchanged). -/
def lhRunCropS3BCellTabs (idx : Lemma107Idx) (s1 : LhRunCropS1Ptrs) : Assn :=
  let nc := idx.R.cells.length
  let rLen := idx.R.encode.length
  let ps := idx.R.cells.map Cell.ports
  let vs := idx.R.cells.map Cell.verts
  let es := idx.R.cells.map Cell.edges
  let shrunk := List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1
  Assn.list s1.pShrunk shrunk *
  Assn.list s1.pPF ps.flatten * Assn.free (s1.pPF + ps.flatten.length) (rLen - ps.flatten.length) *
  Assn.list s1.pPO (csrListOffs ps) *
  Assn.list s1.pVF vs.flatten * Assn.free (s1.pVF + vs.flatten.length) (rLen - vs.flatten.length) *
  Assn.list s1.pVO (csrListOffs vs) *
  Assn.list s1.pEF es.flatten * Assn.free (s1.pEF + es.flatten.length) (rLen - es.flatten.length) *
  Assn.list s1.pEO (csrListOffs es)

/-- Input bundle for Stage 3B. -/
structure LhRunCropStage3BIn where
  idx : Lemma107Idx
  facts : LhRunCropFacts idx
  pCyl : ℕ
  s1 : LhRunCropS1Ptrs
  s3a : LhRunCropS3APtrs
  side : List ℕ
  rem : ℕ

/-- Space budget (in words) for `lhRunCropStage3B`. -/
def lhRunCropS3BSpace (cylLen : ℕ) : ℕ := 10 * cylLen + 30

/-- Time cost for `lhRunCropStage3B`. -/
def lhRunCropS3BCost (cylLen : ℕ) : ℕ := 600 * cylLen + 600

/-- Stage 3B: filter outer cells via `lhRunCropOuter`, write the 9-word handoff table at `hp3a`,
and return `hp3b`. -/
wram_def lhRunCropStage3B (outer : ℕ) (pHdr, pS1, pS3A, hp3a) {
  nc := mem[pHdr + 2]
  rLen := mem[pHdr + 7]
  pPF := mem[pS1 + 6]
  pPO := mem[pS1 + 7]
  pVF := mem[pS1 + 8]
  pVO := mem[pS1 + 9]
  pEF := mem[pS1 + 10]
  pEO := mem[pS1 + 11]
  pShrunk := mem[pS1 + 14]
  pSideOut := mem[pS3A + 0]
  pOTN := mem[pS3A + 1]
  q0 := hp3a + 9
  pOCFace := q0
  pOCNp := pOCFace + nc
  pOCPF := pOCNp + nc
  pOCPO := pOCPF + rLen
  pOCVF := pOCPO + nc + 1
  pOCVO := pOCVF + rLen
  pOCEF := pOCVO + nc + 1
  pOCEO := pOCEF + rLen
  pOCHdr := pOCEO + nc + 1
  hp3b := pOCHdr + 4
  nOC := outer(nc, pShrunk, pSideOut, pOTN, pPF, pPO, pVF, pVO, pEF, pEO,
    pOCFace, pOCNp, pOCPF, pOCPO, pOCVF, pOCVO, pOCEF, pOCEO, pOCHdr)
  mem[hp3a + 0] := pOCFace
  mem[hp3a + 1] := pOCNp
  mem[hp3a + 2] := pOCPF
  mem[hp3a + 3] := pOCPO
  mem[hp3a + 4] := pOCVF
  mem[hp3a + 5] := pOCVO
  mem[hp3a + 6] := pOCEF
  mem[hp3a + 7] := pOCEO
  mem[hp3a + 8] := pOCHdr
  return hp3b
}

/-- Specification of `lhRunCropStage3B`. -/
noncomputable def lhRunCropStage3BSpec (w : ℕ) : Spec LhRunCropStage3BIn where
  pre := fun x args =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    let rc := (letterHandleCropDet idx).ring
    let FT := idx.T.map.F
    ⨆ (pHdr : ℕ) (pS1 : ℕ) (pS3A : ℕ) (hp3a : ℕ),
      ⌜args = [pHdr, pS1, pS3A, hp3a] ∧
        x.s1.Fits idx w ∧ x.s3a.Fits idx w ∧
        x.side.length = FT ∧
        (∀ z : Fin FT, x.side.getD z.1 0 = 1 ↔ rc.sideOut_g.getD z.1 0 = 1) ∧
        pHdr + 19 < 2 ^ w ∧ pS1 + 15 < 2 ^ w ∧ pS3A + 18 < 2 ^ w ∧
        hp3a + lhRunCropS3BSpace cylLen + x.rem < 2 ^ w ∧
        2 * cylLen + 100 < 2 ^ w⌝ *
      Assn.list pHdr (lhRunCropHdrList idx hf x.pCyl) *
      Assn.list pS1 x.s1.toList *
      Assn.list pS3A x.s3a.toList *
      lhRunCropS3BCellTabs idx x.s1 *
      Assn.list x.s3a.pSideOut x.side *
      Assn.list x.s3a.pOTN (oldToNewTable idx.T.map.toMap x.side) *
      Assn.free hp3a (lhRunCropS3BSpace cylLen + x.rem)
  post := fun x args ret =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    ⨆ (pHdr : ℕ) (pS1 : ℕ) (pS3A : ℕ) (hp3a : ℕ) (s3b : LhRunCropS3BPtrs) (junk3b : Assn),
      ⌜args = [pHdr, pS1, pS3A, hp3a] ∧
        hp3a + 9 ≤ ret ∧ ret ≤ hp3a + lhRunCropS3BSpace cylLen ∧
        s3b.Fits idx w ∧
        (Assn.list hp3a s3b.toList * lhRunCropS3BTabs idx s3b * junk3b ≤
          Assn.block hp3a (ret - hp3a))⌝ *
      Assn.list pHdr (lhRunCropHdrList idx hf x.pCyl) *
      Assn.list pS1 x.s1.toList *
      Assn.list pS3A x.s3a.toList *
      lhRunCropS3BCellTabs idx x.s1 *
      Assn.list x.s3a.pSideOut x.side *
      Assn.list x.s3a.pOTN (oldToNewTable idx.T.map.toMap x.side) *
      Assn.list hp3a s3b.toList *
      lhRunCropS3BTabs idx s3b *
      junk3b *
      Assn.free ret (hp3a + lhRunCropS3BSpace cylLen + x.rem - ret)

end

/-! ## 2. Private Helpers -/

private lemma lhRun_s3b_free_list9 (p : ℕ) :
    Assn.free p 9 = Assn.list p [0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

private lemma lhRun_s3b_free_split (hp3a nc rLen : ℕ) :
    let q0 := hp3a + 9
    Assn.free hp3a (5 * nc + 3 * rLen + 16) =
      Assn.free hp3a 9 *
      Assn.free q0 nc *
      Assn.free (q0 + nc) nc *
      Assn.free (q0 + nc + nc) rLen *
      Assn.free (q0 + nc + nc + rLen) (nc + 1) *
      Assn.free (q0 + nc + nc + rLen + nc + 1) rLen *
      Assn.free (q0 + nc + nc + rLen + nc + 1 + rLen) (nc + 1) *
      Assn.free (q0 + nc + nc + rLen + nc + 1 + rLen + nc + 1) rLen *
      Assn.free (q0 + nc + nc + rLen + nc + 1 + rLen + nc + 1 + rLen) (nc + 1) *
      Assn.free (q0 + nc + nc + rLen + nc + 1 + rLen + nc + 1 + rLen + nc + 1) 4 := by
  intro q0
  generalize hnc1 : nc + 1 = nc1
  have hlen : 5 * nc + 3 * rLen + 16 =
      9 + (nc + (nc + (rLen + (nc1 + (rLen + (nc1 + (rLen + (nc1 + 4)))))))) := by wr_omega
  conv_lhs => rw [hlen]; simp only [Assn.free_add]
  have e1 : hp3a + 9 = q0 := rfl
  have e2 : q0 + nc + nc + rLen + nc1 = q0 + nc + nc + rLen + nc + 1 := by wr_omega
  have e3 : q0 + nc + nc + rLen + nc + 1 + rLen + nc1 =
      q0 + nc + nc + rLen + nc + 1 + rLen + nc + 1 := by wr_omega
  have e4 : q0 + nc + nc + rLen + nc + 1 + rLen + nc + 1 + rLen + nc1 =
      q0 + nc + nc + rLen + nc + 1 + rLen + nc + 1 + rLen + nc + 1 := by wr_omega
  conv_lhs => simp only [e1, e2, e3, e4]
  rw [← hnc1]; simp only [Assn.free]; ac_rfl

private lemma lhRun_s3b_block_split (hp3a nc rLen : ℕ) :
    let q0 := hp3a + 9
    Assn.block hp3a (5 * nc + 3 * rLen + 16) =
      (Assn.block hp3a 9 *
       Assn.block q0 nc *
       Assn.block (q0 + nc) nc *
       Assn.block (q0 + nc + nc) rLen *
       Assn.block (q0 + nc + nc + rLen) (nc + 1)) *
      (Assn.block (q0 + nc + nc + rLen + nc + 1) rLen *
       Assn.block (q0 + nc + nc + rLen + nc + 1 + rLen) (nc + 1) *
       Assn.block (q0 + nc + nc + rLen + nc + 1 + rLen + nc + 1) rLen *
       Assn.block (q0 + nc + nc + rLen + nc + 1 + rLen + nc + 1 + rLen) (nc + 1) *
       Assn.block (q0 + nc + nc + rLen + nc + 1 + rLen + nc + 1 + rLen + nc + 1) 4) := by
  intro q0
  generalize hnc1 : nc + 1 = nc1
  have hlen : 5 * nc + 3 * rLen + 16 =
      9 + (nc + (nc + (rLen + (nc1 + (rLen + (nc1 + (rLen + (nc1 + 4)))))))) := by wr_omega
  conv_lhs => rw [hlen]; simp only [Assn.block_add]
  have e1 : hp3a + 9 = q0 := rfl
  have e2 : q0 + nc + nc + rLen + nc1 = q0 + nc + nc + rLen + nc + 1 := by wr_omega
  have e3 : q0 + nc + nc + rLen + nc + 1 + rLen + nc1 =
      q0 + nc + nc + rLen + nc + 1 + rLen + nc + 1 := by wr_omega
  have e4 : q0 + nc + nc + rLen + nc + 1 + rLen + nc + 1 + rLen + nc1 =
      q0 + nc + nc + rLen + nc + 1 + rLen + nc + 1 + rLen + nc + 1 := by wr_omega
  conv_lhs => simp only [e1, e2, e3, e4]
  rw [← hnc1]; ac_rfl

private lemma lhRun_s3b_pad_le_block (p total len : ℕ) (xs : List ℕ)
    (hxs : xs.length = len) (hle : len ≤ total) :
    Assn.list p xs * Assn.free (p + len) (total - len) ≤ Assn.block p total := by
  calc _ ≤ Assn.block p len * Assn.block (p + len) (total - len) :=
        mul_le_mul' (Assn.list_le_block hxs) (Assn.free_le_block _ _)
    _ = Assn.block p total := by rw [← Assn.block_add, Nat.add_sub_cancel' hle]

private lemma lhRun_s3b_pad_off_le_block (p nc k : ℕ) (xs : List ℕ)
    (hxs : xs.length = k + 1) (hle : k ≤ nc) :
    Assn.list p xs * Assn.free (p + (k + 1)) (nc - k) ≤ Assn.block p (nc + 1) := by
  calc _ ≤ Assn.block p (k + 1) * Assn.block (p + (k + 1)) (nc - k) :=
        mul_le_mul' (Assn.list_le_block hxs) (Assn.free_le_block _ _)
    _ = Assn.block p (nc + 1) := by rw [← Assn.block_add, show k + 1 + (nc - k) = nc + 1 by wr_omega]

private lemma lhRun_s3b_reassoc
    (hH a0 a1 a2 a3 a4 a5 a6 a7 a8 t0 t1 t2 t3 t4 t5 t6 t7 : Assn) :
    hH * (a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8) *
      (t0 * t1 * t2 * t3 * t4 * t5 * t6 * t7) =
    (hH * (a0 * t0) * (a1 * t1) * (a2 * t2) * (a3 * t3)) *
      ((a4 * t4) * (a5 * t5) * (a6 * t6) * (a7 * t7) * a8) := by
  ac_rfl

private lemma lhRun_s3b_fits_bundle {w hp3a nc rLen cylLen rem : ℕ}
    (hnc : nc ≤ cylLen) (hrLen : rLen ≤ cylLen)
    (hSp : hp3a + (10 * cylLen + 30) + rem < 2 ^ w) :
    let q0 := hp3a + 9
    let p1 := q0 + nc
    let p2 := p1 + nc
    let p3 := p2 + rLen
    let p4 := p3 + nc + 1
    let p5 := p4 + rLen
    let p6 := p5 + nc + 1
    let p7 := p6 + rLen
    let p8 := p7 + nc + 1
    hp3a + 9 < 2 ^ w ∧
    p1 < 2 ^ w ∧ p2 < 2 ^ w ∧ p3 < 2 ^ w ∧
    p3 + nc < 2 ^ w ∧ p4 < 2 ^ w ∧ p5 < 2 ^ w ∧
    p5 + nc < 2 ^ w ∧ p6 < 2 ^ w ∧ p7 < 2 ^ w ∧
    p7 + nc < 2 ^ w ∧ p8 < 2 ^ w ∧ p8 + 4 < 2 ^ w ∧
    5 * nc + 3 * rLen + 16 ≤ 10 * cylLen + 30 := by
  dsimp only; wr_omega

private lemma lhRun_s3b_cost_le {nc rLen cylLen : ℕ}
    (hnc : nc ≤ cylLen) (hrLen : rLen ≤ cylLen) :
    lhRunCropOuterCost nc rLen + 250 ≤ 600 * cylLen + 600 := by
  dsimp only [lhRunCropOuterCost]; wr_omega

/-! ## 3. Verification -/

set_option maxHeartbeats 600000 in
public theorem lhRunCropStage3B_meets {w : ℕ} {p : Program}
    {fn outer : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage3B outer))
    (hOuter : Meets w p outer ((lhRunCropOuterSpec w).withCost fun x _ =>
      lhRunCropOuterCost x.idx.R.cells.length x.idx.R.encode.length)) :
    Meets w p fn ((lhRunCropStage3BSpec w).withCost fun x _ =>
      lhRunCropS3BCost x.idx.cylEnc.length) := by
  sep_enter x with hS1Fits hS3AFits hSideL hSideIff hpHdr hpS1 hpS3A hSpFit h2cyl
  rcases x with ⟨idx, hf, pCyl, s1, s3a, side, rem⟩
  dsimp only [lhRunCropStage3BSpec, Spec.withCost, lhRunCropS3BSpace, lhRunCropS3BCost,
    lhRunCropS3BCellTabs] at *
  have hDims := lhRunCrop_cyl_dims idx hf
  have hrLen_le := hDims.1
  have hnc_le := hDims.2.2.2.2.1
  clear hDims
  have hpPF := hS1Fits.2.2.2.2.2.2.1
  have hpPO := hS1Fits.2.2.2.2.2.2.2.1
  have hpVF := hS1Fits.2.2.2.2.2.2.2.2.1
  have hpVO := hS1Fits.2.2.2.2.2.2.2.2.2.1
  have hpEF := hS1Fits.2.2.2.2.2.2.2.2.2.2.1
  have hpEO := hS1Fits.2.2.2.2.2.2.2.2.2.2.2.1
  have hpShr := hS1Fits.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hpSideOut := hS3AFits.1
  have hpOTN := hS3AFits.2.1
  generalize hcr_def : letterHandleCropDet idx = cr at *
  generalize hrc_def : cr.ring = rc at *
  generalize hcylLen : idx.cylEnc.length = cylLen at *
  have hHdrL : (lhRunCropHdrList idx hf pCyl).length = 19 := by simp [lhRunCropHdrList]
  have hS1L : s1.toList.length = 15 := rfl
  have hS3AL : s3a.toList.length = 18 := rfl
  generalize hHdrList_def : lhRunCropHdrList idx hf pCyl = hdrList at *
  generalize hS1List_def : s1.toList = s1List at *
  generalize hS3AList_def : s3a.toList = s3aList at *
  have hH2 : hdrList[2]'(by wr_omega) = idx.R.cells.length := by subst hdrList; rfl
  have hH7 : hdrList[7]'(by wr_omega) = idx.R.encode.length := by subst hdrList; rfl
  have hL6 : s1List[6]'(by wr_omega) = s1.pPF := by subst s1List; rfl
  have hL7 : s1List[7]'(by wr_omega) = s1.pPO := by subst s1List; rfl
  have hL8 : s1List[8]'(by wr_omega) = s1.pVF := by subst s1List; rfl
  have hL9 : s1List[9]'(by wr_omega) = s1.pVO := by subst s1List; rfl
  have hL10 : s1List[10]'(by wr_omega) = s1.pEF := by subst s1List; rfl
  have hL11 : s1List[11]'(by wr_omega) = s1.pEO := by subst s1List; rfl
  have hL14 : s1List[14]'(by wr_omega) = s1.pShrunk := by subst s1List; rfl
  have hA0 : s3aList[0]'(by wr_omega) = s3a.pSideOut := by subst s3aList; rfl
  have hA1 : s3aList[1]'(by wr_omega) = s3a.pOTN := by subst s3aList; rfl
  let ncV := idx.R.cells.length
  generalize hrLen_def : idx.R.encode.length = rLenV at *
  let q0V := hp3a + 9
  let used := 5 * ncV + 3 * rLenV + 16
  obtain ⟨hf0, hf1, hf2, hf3, hf3c, hf4, hf5, hf5c, hf6, hf7, hf7c, hf8, hf9, hused_le⟩ :=
    lhRun_s3b_fits_bundle (w := w) (hp3a := hp3a) (rem := rem) hnc_le hrLen_le hSpFit
  -- Read scalars and pointers
  sep_step; rw [hH2]
  sep_step; rw [hH7]
  sep_step; rw [hL6]
  sep_step; rw [hL7]
  sep_step; rw [hL8]
  sep_step; rw [hL9]
  sep_step; rw [hL10]
  sep_step; rw [hL11]
  sep_step; rw [hL14]
  sep_step; rw [hA0]
  sep_step; rw [hA1]
  -- Compute buffer pointers
  iterate 11 sep_step
  -- Split free space at hp3a
  sep_apply (lhRun_free_split hp3a used (10 * cylLen + 30 + rem) (by wr_omega))
  sep_apply (lhRun_s3b_free_split hp3a ncV rLenV)
  -- Call lhRunCropOuter
  have hOuter' := lhRun_meets_fix hOuter ⟨idx, hf, side⟩
  dsimp only [lhRunCropOuterSpec, Spec.withCost] at hOuter'
  rw [hcr_def, hrc_def, hrLen_def] at hOuter'
  clear hOuter
  have hw10 : 10 < 2 ^ w := by wr_omega
  sep_step from ()
  clear hOuter'
  try subst pOCNp
  try subst pOCPF
  try subst pOCVF
  try subst pOCEF
  try subst pOCHdr
  -- Write 9-word handoff table at hp3a
  sep_apply (lhRun_s3b_free_list9 hp3a)
  iterate 9 (sep_step; dsimp only [List.set])
  -- Package outputs and prove block bound
  let s3b : LhRunCropS3BPtrs :=
    { pOCFace := q0V, pOCNp := q0V + ncV, pOCPF := q0V + ncV + ncV,
      pOCPO := q0V + ncV + ncV + rLenV,
      pOCVF := q0V + ncV + ncV + rLenV + ncV + 1,
      pOCVO := q0V + ncV + ncV + rLenV + ncV + 1 + rLenV,
      pOCEF := q0V + ncV + ncV + rLenV + ncV + 1 + rLenV + ncV + 1,
      pOCEO := q0V + ncV + ncV + rLenV + ncV + 1 + rLenV + ncV + 1 + rLenV,
      pOCHdr := q0V + ncV + ncV + rLenV + ncV + 1 + rLenV + ncV + 1 + rLenV + ncV + 1 }
  let O := rc.outerCells
  let ops := O.map Cell.ports
  let ovs := O.map Cell.verts
  let oes := O.map Cell.edges
  let junk3b : Assn :=
    Assn.free (s3b.pOCFace + O.length) (ncV - O.length) *
    Assn.free (s3b.pOCNp + O.length) (ncV - O.length) *
    Assn.free (s3b.pOCPF + ops.flatten.length) (rLenV - ops.flatten.length) *
    Assn.free (s3b.pOCPO + (O.length + 1)) (ncV - O.length) *
    Assn.free (s3b.pOCVF + ovs.flatten.length) (rLenV - ovs.flatten.length) *
    Assn.free (s3b.pOCVO + (O.length + 1)) (ncV - O.length) *
    Assn.free (s3b.pOCEF + oes.flatten.length) (rLenV - oes.flatten.length) *
    Assn.free (s3b.pOCEO + (O.length + 1)) (ncV - O.length)
  have hO_le : O.length ≤ ncV := by assumption
  have hOP_le : ops.flatten.length ≤ rLenV := by assumption
  have hOV_le : ovs.flatten.length ≤ rLenV := by assumption
  have hOE_le : oes.flatten.length ≤ rLenV := by assumption
  have hret_eq : s3b.pOCHdr + 4 = hp3a + used := by dsimp only [s3b, q0V, used]; wr_omega
  have hj3b_le : Assn.list hp3a s3b.toList * lhRunCropS3BTabs idx s3b * junk3b ≤
      Assn.block hp3a (hp3a + used - hp3a) := by
    rw [Nat.add_sub_cancel_left]
    dsimp only [used]
    rw [lhRun_s3b_block_split hp3a ncV rLenV]
    dsimp only [lhRunCropS3BTabs, junk3b]
    rw [hcr_def, hrc_def]
    have hH : Assn.list hp3a s3b.toList ≤ Assn.block hp3a 9 := Assn.list_le_block rfl
    have hF := lhRun_s3b_pad_le_block s3b.pOCFace ncV O.length (O.map Cell.face) (by simp) hO_le
    have hNp := lhRun_s3b_pad_le_block s3b.pOCNp ncV O.length
      (O.map fun c => c.ports.length) (by simp) hO_le
    have hPF' := lhRun_s3b_pad_le_block s3b.pOCPF rLenV ops.flatten.length ops.flatten rfl hOP_le
    have hPO' := lhRun_s3b_pad_off_le_block s3b.pOCPO ncV O.length (csrListOffs ops)
      (by simp [csrListOffs, ops]) hO_le
    have hVF' := lhRun_s3b_pad_le_block s3b.pOCVF rLenV ovs.flatten.length ovs.flatten rfl hOV_le
    have hVO' := lhRun_s3b_pad_off_le_block s3b.pOCVO ncV O.length (csrListOffs ovs)
      (by simp [csrListOffs, ovs]) hO_le
    have hEF' := lhRun_s3b_pad_le_block s3b.pOCEF rLenV oes.flatten.length oes.flatten rfl hOE_le
    have hEO' := lhRun_s3b_pad_off_le_block s3b.pOCEO ncV O.length (csrListOffs oes)
      (by simp [csrListOffs, oes]) hO_le
    have hOH : Assn.list s3b.pOCHdr [O.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length] ≤
        Assn.block s3b.pOCHdr 4 := Assn.list_le_block rfl
    have hBlkA := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hH hF) hNp) hPF') hPO'
    have hBlkB := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hVF' hVO') hEF') hEO') hOH
    refine le_trans (le_of_eq ?_) (mul_le_mul' hBlkA hBlkB)
    exact lhRun_s3b_reassoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hs3bFits : s3b.Fits idx w := by
    dsimp only [LhRunCropS3BPtrs.Fits]
    rw [hcr_def, hrc_def]
    dsimp only [s3b, q0V]
    wr_omega
  have hcost : lhRunCropOuterCost idx.R.cells.length rLenV + 250 ≤ 600 * cylLen + 600 :=
    lhRun_s3b_cost_le hnc_le hrLen_le
  have hrem_end : 10 * cylLen + 30 + rem - used =
      hp3a + (10 * cylLen + 30) + rem - (hp3a + used) := by wr_omega
  rw [hret_eq, hrem_end]
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
    Expr.size]
  sep_exists pHdr, pS1, pS3A, hp3a, s3b, junk3b
  dsimp only [lhRunCropS3BTabs, junk3b, s3b, O, ops, ovs, oes, LhRunCropS3BPtrs.toList]
  rw [hcr_def, hrc_def]
  sep_entail

end MinorDecomp
