/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereChordsDescA
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Chord-Pieces Descriptor Builder, Part B (`BandAlgoLetterCrossRunSphereChordsDescB`)

Populates the remaining eight descriptors of `lcBuildChordPieces` starting at `pDescBuf + 51`:
- `pRails` (9 words at `+51`),
- `pMapA` (8 words at `+60`),
- `pMapR` (8 words at `+68`),
- `pW1, pS1, pW2, pS2` (4 × 14 words at `+76, +90, +104, +118`), and
- `pRingOut` (5 words at `+132`),

in `O(1)` time using one `lcWrite10` call inside the 4-piece loop while keeping every input
descriptor intact.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Input, Procedure, and Spec -/

@[expose] public section

/-- Plain input record for `lcRunSphereChordsDescB`. -/
structure LcRunChordsDescBInput where
  railA : Path
  railB : Path
  M_A_F : ℕ
  M_R_F : ℕ
  f_rect : ℕ
  dRect : List ℕ
  dRef : List ℕ
  copyMeta : List ℕ
  nG : ℕ
  mG : ℕ
  S : ℕ
  pAT0 : ℕ
  pAT1 : ℕ
  pAT2 : ℕ
  pALb : ℕ
  pChA : ℕ
  pRT0 : ℕ
  pRT1 : ℕ
  pRT2 : ℕ
  pRLb : ℕ
  pChR : ℕ

/-- Constant time bound of `lcRunSphereChordsDescB`. -/
def lcRunSphereChordsDescBCost : ℕ := 1600

/-- Populate `pRails`, `pMapA`, `pMapR`, `pW1..pS2`, and `pRingOut` in `pDescBuf[51..136]` in
`O(1)` time using `lcWrite10` inside the 4-piece loop. -/
wram_def lcRunSphereChordsDescB (write10 : ℕ)
    (pRectDesc, pRefDesc, pPrepBuf, pCopyBuf, pDescBuf, pWork, nG, mG, S) {
  pC := pCopyBuf + 24
  pWR := pWork + 31 * S + 15
  pR := pDescBuf + 51
  mem[pR + 0] := pC + 10 * S
  a0 := mem[pCopyBuf + 22]; mem[pR + 1] := a0
  mem[pR + 2] := pC + 11 * S
  mem[pR + 3] := pC + 12 * S
  a1 := mem[pCopyBuf + 23]; mem[pR + 4] := a1
  mem[pR + 5] := pC + 13 * S
  mem[pR + 6] := pWR
  mem[pR + 7] := pWR + S
  a2 := mem[pRectDesc + 25]; mem[pR + 8] := a2
  pMA := pDescBuf + 60
  mem[pMA + 0] := pPrepBuf + nG
  mem[pMA + 1] := pPrepBuf + 2 * nG
  a0 := mem[pRefDesc + 6]; mem[pMA + 2] := a0
  a1 := mem[pRefDesc + 0]; mem[pMA + 3] := a1
  a2 := mem[pRefDesc + 1]; mem[pMA + 4] := a2
  a3 := mem[pRefDesc + 2]; mem[pMA + 5] := a3
  a4 := mem[pRefDesc + 3]; mem[pMA + 6] := a4
  a5 := mem[pRefDesc + 14]; mem[pMA + 7] := a5
  pMR := pDescBuf + 68
  mem[pMR + 0] := pPrepBuf + 2 * nG + mG
  mem[pMR + 1] := pPrepBuf + 3 * nG + mG
  a0 := mem[pRefDesc + 13]; mem[pMR + 2] := a0
  a1 := mem[pRefDesc + 7]; mem[pMR + 3] := a1
  a2 := mem[pRefDesc + 8]; mem[pMR + 4] := a2
  a3 := mem[pRefDesc + 9]; mem[pMR + 5] := a3
  a4 := mem[pRefDesc + 10]; mem[pMR + 6] := a4
  a5 := mem[pRefDesc + 15]; mem[pMR + 7] := a5
  pBase := pWork + 33 * S + 15
  pD := pDescBuf + 76
  for k in 0 .. 4 {
    u := write10(pD, 0,
      pBase, pBase + 4 * S, pBase + 8 * S, pBase + 12 * S + 4, pBase + 20 * S + 8,
      pBase + 21 * S + 8, pBase + 23 * S + 8, pBase + 31 * S + 12,
      pBase + 32 * S + 12, pBase + 33 * S + 12)
    mem[pD + 10] := pBase + 34 * S + 12
    mem[pD + 11] := pBase + 35 * S + 12
    mem[pD + 12] := pBase + 36 * S + 12
    mem[pD + 13] := pBase + 37 * S + 12
    pBase := pBase + 37 * S + 18
    pD := pD + 14
  }
  pWRO := pWork + 181 * S + 87
  pRO := pDescBuf + 132
  mem[pRO + 0] := pWRO
  mem[pRO + 1] := pWRO + 12
  mem[pRO + 2] := pWRO + 20
  mem[pRO + 3] := pWRO + 33
  mem[pRO + 4] := pWRO + 20 * S + 33
  return 0
}

/-- Output ownership of the eight descriptors written by `lcRunSphereChordsDescB`. -/
def lcRunChordsDescBOut (u : LcRunChordsDescBInput) (ptrs : BuildChordPiecesPtrs)
    (pDescBuf : ℕ) : Assn :=
  Assn.list (pDescBuf + 51) (railsDescList u.railA u.railB u.f_rect ptrs.rp) *
  Assn.list (pDescBuf + 60) [ptrs.mA.pIN, ptrs.mA.pEC, ptrs.mA.pCh, ptrs.mA.pT0, ptrs.mA.pT1,
    ptrs.mA.pT2, ptrs.mA.pLb, u.M_A_F] *
  Assn.list (pDescBuf + 68) [ptrs.mR.pIN, ptrs.mR.pEC, ptrs.mR.pCh, ptrs.mR.pT0, ptrs.mR.pT1,
    ptrs.mR.pT2, ptrs.mR.pLb, u.M_R_F] *
  Assn.list (pDescBuf + 76) (lcRunPieceDescList ptrs.bW1) *
  Assn.list (pDescBuf + 90) (lcRunPieceDescList ptrs.bS1) *
  Assn.list (pDescBuf + 104) (lcRunPieceDescList ptrs.bW2) *
  Assn.list (pDescBuf + 118) (lcRunPieceDescList ptrs.bS2) *
  Assn.list (pDescBuf + 132) [ptrs.ro.pIdx12, ptrs.ro.pCorners, ptrs.ro.pOffs,
    ptrs.ro.pFlat, ptrs.ro.pGlue]

/-- Specification of `lcRunSphereChordsDescB`. -/
def lcRunSphereChordsDescBSpec (w : ℕ) : Spec LcRunChordsDescBInput where
  pre := fun u args =>
    ⨆ (pRectDesc : ℕ) (pRefDesc : ℕ) (pPrepBuf : ℕ)
      (pCopyBuf : ℕ) (pDescBuf : ℕ) (pWork : ℕ),
      ⌜args = [pRectDesc, pRefDesc, pPrepBuf, pCopyBuf, pDescBuf, pWork, u.nG, u.mG, u.S] ∧
        u.dRect.length = 38 ∧ u.dRef.length = 16 ∧ u.copyMeta.length = 24 ∧
        u.dRect[25]! = u.f_rect ∧
        u.dRef[0]! = u.pAT0 ∧ u.dRef[1]! = u.pAT1 ∧ u.dRef[2]! = u.pAT2 ∧
        u.dRef[3]! = u.pALb ∧ u.dRef[6]! = u.pChA ∧
        u.dRef[7]! = u.pRT0 ∧ u.dRef[8]! = u.pRT1 ∧ u.dRef[9]! = u.pRT2 ∧
        u.dRef[10]! = u.pRLb ∧ u.dRef[13]! = u.pChR ∧
        u.dRef[14]! = u.M_A_F ∧ u.dRef[15]! = u.M_R_F ∧
        u.copyMeta[22]! = u.railA.verts.length ∧ u.copyMeta[23]! = u.railB.verts.length ∧
        pRectDesc + 38 < 2 ^ w ∧ pRefDesc + 16 < 2 ^ w ∧
        pPrepBuf + 3 * u.nG + 2 * u.mG < 2 ^ w ∧
        pCopyBuf + 24 + 14 * u.S < 2 ^ w ∧
        pDescBuf + 137 < 2 ^ w ∧
        pWork + lcRunChordsWorkSpace u.S < 2 ^ w ∧
        181 < 2 ^ w⌝ *
      Assn.list pRectDesc u.dRect * Assn.list pRefDesc u.dRef *
      Assn.list pCopyBuf u.copyMeta *
      Assn.free (pDescBuf + 51) 86
  post := fun u args ret =>
    ⨆ (pRectDesc : ℕ) (pRefDesc : ℕ) (pPrepBuf : ℕ)
      (pCopyBuf : ℕ) (pDescBuf : ℕ) (pWork : ℕ),
      let ptrs := lcRunChordsBuildPtrs
        0 0 0 0 0
        u.pAT0 u.pAT1 u.pAT2 u.pALb u.pChA
        u.pRT0 u.pRT1 u.pRT2 u.pRLb u.pChR
        pPrepBuf pCopyBuf pWork u.nG u.mG u.S
      ⌜args = [pRectDesc, pRefDesc, pPrepBuf, pCopyBuf, pDescBuf, pWork, u.nG, u.mG, u.S] ∧
        ret = 0⌝ *
      Assn.list pRectDesc u.dRect * Assn.list pRefDesc u.dRef *
      Assn.list pCopyBuf u.copyMeta *
      lcRunChordsDescBOut u ptrs pDescBuf

end

/-! ## 2. Proof of `lcRunSphereChordsDescB_meets` -/

private lemma free86_split (p : ℕ) :
    Assn.free (p + 51) 86 =
      Assn.free (p + 51) 9 *
      Assn.free (p + 60) 8 *
      Assn.free (p + 68) 8 *
      Assn.free (p + 76 + 0 * 14) ((4 - 0) * 14) *
      Assn.free (p + 132) 5 := by
  have hpeel : ∀ q a b, Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := fun q a b => by
    unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
  rw [show (86 : ℕ) = 9 + (8 + (8 + (4 * 14 + 5))) from rfl, hpeel, hpeel, hpeel, hpeel]
  simp only [show p + 51 + 9 = p + 60 by wr_omega, show p + 60 + 8 = p + 68 by wr_omega,
    show p + 68 + 8 = p + 76 by wr_omega, show p + 76 + 4 * 14 = p + 132 by wr_omega, mul_assoc]

private lemma free_piece14_step (pD0 k : ℕ) (hk : k < 4) :
    Assn.free (pD0 + k * 14) ((4 - k) * 14) =
      Assn.list (pD0 + k * 14) ([] ++ List.replicate 10 0) *
      Assn.free (pD0 + k * 14 + 10) 4 *
      Assn.free (pD0 + (k + 1) * 14) ((4 - (k + 1)) * 14) := by
  have hpeel : ∀ q a b, Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := fun q a b => by
    unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]
  have h1 : (4 - k) * 14 = 10 + (4 + (4 - (k + 1)) * 14) := by wr_omega
  rw [h1, hpeel, hpeel]
  simp only [Assn.free, List.nil_append,
    show pD0 + k * 14 + 10 + 4 = pD0 + (k + 1) * 14 by wr_omega, mul_assoc]

private def lcPieceDescsDone (pD0 pBase0 S : ℕ) : ℕ → Assn
  | 0 => 1
  | k + 1 =>
    lcPieceDescsDone pD0 pBase0 S k *
    Assn.list (pD0 + k * 14)
      (lcRunPieceDescList (lcRunChordPieceBufPtrs (pBase0 + k * lcRunChordPieceBlockSpace S) S))

set_option maxHeartbeats 800000 in
public theorem lcRunSphereChordsDescB_meets {w : ℕ} {p : Program} {fn write10 : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereChordsDescB write10))
    (hw10 : Meets w p write10 ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost)) :
    Meets w p fn ((lcRunSphereChordsDescBSpec w).withCost fun _ _ => lcRunSphereChordsDescBCost) := by
  sep_enter u with hRcL hRfL hCmL
    hRc25 hRf0 hRf1 hRf2 hRf3 hRf6 hRf7 hRf8 hRf9 hRf10 hRf13 hRf14 hRf15
    hCm22 hCm23 hpRc hpRf hpPrep hpCopy hpDesc hpWork hw10b
  dsimp only [lcRunSphereChordsDescBCost]
  dsimp only [lcRunChordsWorkSpace] at hpWork
  have gRc : ∀ i (hi : i < u.dRect.length), u.dRect[i]! = u.dRect[i] := fun i hi => getElem!_pos _ i hi
  have gRf : ∀ i (hi : i < u.dRef.length), u.dRef[i]! = u.dRef[i] := fun i hi => getElem!_pos _ i hi
  have gCm : ∀ i (hi : i < u.copyMeta.length), u.copyMeta[i]! = u.copyMeta[i] := fun i hi => getElem!_pos _ i hi
  rw [gRc 25 (by wr_omega)] at hRc25
  rw [gRf 0 (by wr_omega)] at hRf0; rw [gRf 1 (by wr_omega)] at hRf1
  rw [gRf 2 (by wr_omega)] at hRf2; rw [gRf 3 (by wr_omega)] at hRf3
  rw [gRf 6 (by wr_omega)] at hRf6; rw [gRf 7 (by wr_omega)] at hRf7
  rw [gRf 8 (by wr_omega)] at hRf8; rw [gRf 9 (by wr_omega)] at hRf9
  rw [gRf 10 (by wr_omega)] at hRf10; rw [gRf 13 (by wr_omega)] at hRf13
  rw [gRf 14 (by wr_omega)] at hRf14; rw [gRf 15 (by wr_omega)] at hRf15
  rw [gCm 22 (by wr_omega)] at hCm22; rw [gCm 23 (by wr_omega)] at hCm23
  sep_apply free86_split pDescBuf
  -- pRails (9 words)
  sep_step; sep_step; subst pWR; sep_step
  sep_step
  sep_step; rw [hCm22] at ha0; subst a0
  sep_step; sep_step; sep_step
  sep_step; rw [hCm23] at ha1; subst a1
  sep_step; sep_step; sep_step; sep_step
  sep_step; rw [hRc25] at ha2; subst a2
  sep_step
  -- pMapA (8 words)
  sep_step; sep_step; sep_step
  sep_step; rw [hRf6] at ha0; subst a0; sep_step
  sep_step; rw [hRf0] at ha1; subst a1; sep_step
  sep_step; rw [hRf1] at ha2; subst a2; sep_step
  sep_step; rw [hRf2] at ha3; subst a3; sep_step
  sep_step; rw [hRf3] at ha4; subst a4; sep_step
  sep_step; rw [hRf14] at ha5; subst a5; sep_step
  -- pMapR (8 words)
  sep_step; sep_step; sep_step
  sep_step; rw [hRf13] at ha0; subst a0; sep_step
  sep_step; rw [hRf7] at ha1; subst a1; sep_step
  sep_step; rw [hRf8] at ha2; subst a2; sep_step
  sep_step; rw [hRf9] at ha3; subst a3; sep_step
  sep_step; rw [hRf10] at ha4; subst a4; sep_step
  sep_step; rw [hRf15] at ha5; subst a5; sep_step
  -- Normalize the 3 written descriptors before the 4-piece loop
  have hR_eq :
      (((((((((List.replicate 9 0).set 0 (pCopyBuf + 24 + 10 * u.S)).set
        1 u.railA.verts.length).set 2 (pCopyBuf + 24 + 11 * u.S)).set
        3 (pCopyBuf + 24 + 12 * u.S)).set 4 u.railB.verts.length).set
        5 (pCopyBuf + 24 + 13 * u.S)).set 6 (pWork + 31 * u.S + 15)).set
        7 (pWork + 31 * u.S + 15 + u.S)).set 8 u.f_rect =
      railsDescList u.railA u.railB u.f_rect
        (lcRunChordsBuildPtrs 0 0 0 0 0 u.pAT0 u.pAT1 u.pAT2 u.pALb u.pChA
          u.pRT0 u.pRT1 u.pRT2 u.pRLb u.pChR pPrepBuf pCopyBuf pWork u.nG u.mG u.S).rp := rfl
  have hMA_eq :
      ((((((((List.replicate 8 0).set 0 (pPrepBuf + u.nG)).set
        1 (pPrepBuf + 2 * u.nG)).set 2 u.pChA).set 3 u.pAT0).set
        4 u.pAT1).set 5 u.pAT2).set 6 u.pALb).set 7 u.M_A_F =
      [pPrepBuf + u.nG, pPrepBuf + 2 * u.nG, u.pChA, u.pAT0, u.pAT1, u.pAT2, u.pALb, u.M_A_F] := rfl
  have hMR_eq :
      ((((((((List.replicate 8 0).set 0 (pPrepBuf + 2 * u.nG + u.mG)).set
        1 (pPrepBuf + 3 * u.nG + u.mG)).set 2 u.pChR).set 3 u.pRT0).set
        4 u.pRT1).set 5 u.pRT2).set 6 u.pRLb).set 7 u.M_R_F =
      [pPrepBuf + 2 * u.nG + u.mG, pPrepBuf + 3 * u.nG + u.mG, u.pChR, u.pRT0, u.pRT1,
        u.pRT2, u.pRLb, u.M_R_F] := rfl
  sep_apply congrArg (Assn.list (pDescBuf + 51)) hR_eq
  sep_apply congrArg (Assn.list (pDescBuf + 60)) hMA_eq
  sep_apply congrArg (Assn.list (pDescBuf + 68)) hMR_eq
  -- Set up pBase, pD and run the 4-piece loop
  sep_step; subst pBase
  sep_step
  wr_set blk := lcRunChordPieceBlockSpace u.S
  have hblk : blk = 37 * u.S + 18 := rfl
  sep_for (fun k (u0 : ℕ) =>
    ⟨[pRectDesc, pRefDesc, pPrepBuf, pCopyBuf, pDescBuf, pWork, u.nG, u.mG, u.S,
      pCopyBuf + 24, pWork + 31 * u.S + 15, pDescBuf + 51,
      u.pChR, u.pRT0, u.pRT1, pDescBuf + 60, u.pRT2, u.pRLb, u.M_R_F,
      pDescBuf + 68,
      pWork + 33 * u.S + 15 + k * blk, pDescBuf + 76 + k * 14, k, u0, 0, 0],
     k ≤ 4, (4 - k) * 240 + 140,
     [Assn.list pRectDesc u.dRect, Assn.list pRefDesc u.dRef, Assn.list pCopyBuf u.copyMeta,
      Assn.list (pDescBuf + 51) (railsDescList u.railA u.railB u.f_rect
        (lcRunChordsBuildPtrs 0 0 0 0 0 u.pAT0 u.pAT1 u.pAT2 u.pALb u.pChA
          u.pRT0 u.pRT1 u.pRT2 u.pRLb u.pChR pPrepBuf pCopyBuf pWork u.nG u.mG u.S).rp),
      Assn.list (pDescBuf + 60) [pPrepBuf + u.nG, pPrepBuf + 2 * u.nG, u.pChA,
        u.pAT0, u.pAT1, u.pAT2, u.pALb, u.M_A_F],
      Assn.list (pDescBuf + 68) [pPrepBuf + 2 * u.nG + u.mG, pPrepBuf + 3 * u.nG + u.mG, u.pChR,
        u.pRT0, u.pRT1, u.pRT2, u.pRLb, u.M_R_F],
      lcPieceDescsDone (pDescBuf + 76) (pWork + 33 * u.S + 15) u.S k,
      Assn.free (pDescBuf + 76 + k * 14) ((4 - k) * 14),
      Assn.free (pDescBuf + 132) 5]⟩) with u0
  · have hk : k < 4 := by wr_omega
    have hk_blk : (k + 1) * blk ≤ 4 * blk := Nat.mul_le_mul_right blk (by wr_omega)
    have hbase_w : pWork + 33 * u.S + 15 + k * blk + (37 * u.S + 18) < 2 ^ w := by
      rw [Nat.add_mul, Nat.one_mul] at hk_blk; wr_omega
    wr_set b := pWork + 33 * u.S + 15 + k * blk
    sep_apply free_piece14_step (pDescBuf + 76) k hk
    sep_step from (⟨[], 10, b, b + 4 * u.S, b + 8 * u.S, b + 12 * u.S + 4,
      b + 20 * u.S + 8, b + 21 * u.S + 8, b + 23 * u.S + 8, b + 31 * u.S + 12,
      b + 32 * u.S + 12, b + 33 * u.S + 12⟩ : Write10Input)
    sep_step; sep_step; sep_step; sep_step
    have hJoin14 :
        Assn.list (pDescBuf + 76 + k * 14)
          (([] ++ [b, b + 4 * u.S, b + 8 * u.S, b + 12 * u.S + 4, b + 20 * u.S + 8,
            b + 21 * u.S + 8, b + 23 * u.S + 8, b + 31 * u.S + 12,
            b + 32 * u.S + 12, b + 33 * u.S + 12]) ++ List.replicate (10 - 10) 0) *
        Assn.list (pDescBuf + 76 + k * 14 + 10)
          (((((List.replicate 4 0).set 0 (b + 34 * u.S + 12)).set 1 (b + 35 * u.S + 12)).set
            2 (b + 36 * u.S + 12)).set 3 (b + 37 * u.S + 12)) =
        Assn.list (pDescBuf + 76 + k * 14)
          (lcRunPieceDescList (lcRunChordPieceBufPtrs b u.S)) := by
      let L1 := [b, b + 4 * u.S, b + 8 * u.S, b + 12 * u.S + 4, b + 20 * u.S + 8,
        b + 21 * u.S + 8, b + 23 * u.S + 8, b + 31 * u.S + 12,
        b + 32 * u.S + 12, b + 33 * u.S + 12]
      let L2 := [b + 34 * u.S + 12, b + 35 * u.S + 12, b + 36 * u.S + 12, b + 37 * u.S + 12]
      change Assn.list (pDescBuf + 76 + k * 14) L1 *
        Assn.list (pDescBuf + 76 + k * 14 + L1.length) L2 =
        Assn.list (pDescBuf + 76 + k * 14) (L1 ++ L2)
      exact (Assn.list_append (pDescBuf + 76 + k * 14) L1 L2).symm
    sep_apply hJoin14
    sep_apply (show lcPieceDescsDone (pDescBuf + 76) (pWork + 33 * u.S + 15) u.S k *
        Assn.list (pDescBuf + 76 + k * 14)
          (lcRunPieceDescList (lcRunChordPieceBufPtrs b u.S)) =
        lcPieceDescsDone (pDescBuf + 76) (pWork + 33 * u.S + 15) u.S (k + 1) from rfl)
    dsimp only [lcWrite10Cost]
    sep_step
    sep_step
  · -- After loop: write pRingOut (5 words) and return 0
    sep_step; subst pWRO; sep_step
    sep_step; sep_step; sep_step; sep_step; sep_step
    have hRO_eq :
        (((((List.replicate 5 0).set 0 (pWork + 181 * u.S + 87)).set
          1 (pWork + 181 * u.S + 87 + 12)).set
          2 (pWork + 181 * u.S + 87 + 20)).set
          3 (pWork + 181 * u.S + 87 + 33)).set
          4 (pWork + 181 * u.S + 87 + 20 * u.S + 33) =
        [pWork + 181 * u.S + 87, pWork + 181 * u.S + 87 + 12, pWork + 181 * u.S + 87 + 20,
          pWork + 181 * u.S + 87 + 33, pWork + 181 * u.S + 87 + 20 * u.S + 33] := rfl
    sep_apply congrArg (Assn.list (pDescBuf + 132)) hRO_eq
    sep_apply (show Assn.free (pDescBuf + 76 + 4 * 14) ((4 - 4) * 14) = 1 by simp [Assn.free])
    sep_step
    unfold lcRunChordsDescBOut
    simp only [lcPieceDescsDone, lcRunChordsBuildPtrs, one_mul, Nat.zero_mul, Nat.add_zero,
      show pDescBuf + 76 + 14 = pDescBuf + 90 by wr_omega,
      show pDescBuf + 76 + 2 * 14 = pDescBuf + 104 by wr_omega,
      show pDescBuf + 76 + 3 * 14 = pDescBuf + 118 by wr_omega, mul_assoc]
    sep_entail
  · simp only [lcPieceDescsDone, one_mul]
    sep_entail

end MinorDecomp
