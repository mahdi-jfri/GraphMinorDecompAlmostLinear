/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsDefs
public import MinorDecomp.Nest.BandAlgoGlueRefine
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Chord-Pieces Descriptor Builder, Part A (`BandAlgoLetterCrossRunSphereChordsDescA`)

Defines the deterministic Stage (d) chord-pieces workspace layout (`lcRunChordsWorkSpace`,
`lcRunChordsBuildPtrs`) and populates the first two descriptors of `lcBuildChordPieces`:
- `pBanks` (24 words at `pDescBuf + 0`), and
- `pPaths` (27 words at `pDescBuf + 24`),

in `O(1)` time using four calls to `lcWrite10` while keeping every Stage (a)–(c) input descriptor
intact.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Deterministic Workspace Layout & Pointer Constructor -/

@[expose] public section

/-- Word size of one chord-piece workspace block (`pPhi .. pMeta`). -/
def lcRunChordPieceBlockSpace (S : ℕ) : ℕ := 37 * S + 18

/-- Total workspace words from `pWork` backing all output/scratch buffers of `lcBuildChordPieces`. -/
def lcRunChordsWorkSpace (S : ℕ) : ℕ := 201 * S + 124

/-- Construct the 14 buffer pointers for piece `k ∈ {0, 1, 2, 3}` starting at `base`. -/
def lcRunChordPieceBufPtrs (base S : ℕ) : PieceBufPtrs where
  pPhi  := base
  pNds  := base + 4 * S
  pRing := base + 8 * S
  pCyc  := base + 12 * S + 4
  pOnC  := base + 20 * S + 8
  pTank := base + 21 * S + 8
  pCycA := base + 23 * S + 8
  pKept := base + 31 * S + 12
  pOTN  := base + 32 * S + 12
  pNT0  := base + 33 * S + 12
  pNT1  := base + 34 * S + 12
  pNT2  := base + 35 * S + 12
  pNLab := base + 36 * S + 12
  pMeta := base + 37 * S + 12

/-- Construct all 10 buffer-pointer bundles for `lcBuildChordPieces` from the Stage (a)–(c)
table pointers, `pPrepBuf`, `pCopyBuf`, and workspace base `pWork`. -/
def lcRunChordsBuildPtrs
    (pOmG pInX pInY pInR pInL
     pAT0 pAT1 pAT2 pALb pChA
     pRT0 pRT1 pRT2 pRLb pChR
     pPrepBuf pCopyBuf pWork nG mG S : ℕ) : BuildChordPiecesPtrs :=
  let pCopySlots := pCopyBuf + 24
  let pWP := pWork + 10 * S + 11
  let pWR := pWork + 31 * S + 15
  let pWPc := pWork + 33 * S + 15
  let blk := lcRunChordPieceBlockSpace S
  let pWRO := pWork + 181 * S + 87
  { bp := {
      pOmG := pOmG, pInX := pInX, pInY := pInY, pInR := pInR, pInL := pInL,
      pLOm := pWork,
      pXb := pWork + S,
      pYb := pWork + 2 * S + 2,
      pInG1 := pWork + 3 * S + 4,
      pInG2 := pWork + 4 * S + 4,
      pOmC := pWork + 5 * S + 4,
      pLam := pWork + 6 * S + 4,
      pBMeta := pWork + 10 * S + 8 }
    pp := {
      pCiV := pCopySlots,
      pCiE := pCopySlots + S,
      pOmM := pPrepBuf,
      pRXaV := pCopySlots + 2 * S,
      pRXaE := pCopySlots + 3 * S,
      pRYaV := pCopySlots + 4 * S,
      pRYaE := pCopySlots + 5 * S,
      pRXbV := pCopySlots + 6 * S,
      pRXbE := pCopySlots + 7 * S,
      pRYbV := pCopySlots + 8 * S,
      pRYbE := pCopySlots + 9 * S,
      pRingM := pWP,
      pArcGV := pWP + S,
      pArcGE := pWP + 2 * S + 1,
      pArcWV := pWP + 3 * S + 1,
      pArcWE := pWP + 4 * S + 2,
      pW1V := pWP + 5 * S + 2,
      pW1E := pWP + 9 * S + 2,
      pW2V := pWP + 13 * S + 2,
      pW2E := pWP + 17 * S + 2,
      pPLen := pWP + 21 * S + 2 }
    rp := {
      pRaV := pCopySlots + 10 * S,
      pRaE := pCopySlots + 11 * S,
      pRbV := pCopySlots + 12 * S,
      pRbE := pCopySlots + 13 * S,
      pRbRV := pWR,
      pRbRE := pWR + S }
    mA := {
      pIN := pPrepBuf + nG, pEC := pPrepBuf + 2 * nG, pCh := pChA,
      pT0 := pAT0, pT1 := pAT1, pT2 := pAT2, pLb := pALb }
    mR := {
      pIN := pPrepBuf + 2 * nG + mG, pEC := pPrepBuf + 3 * nG + mG, pCh := pChR,
      pT0 := pRT0, pT1 := pRT1, pT2 := pRT2, pLb := pRLb }
    bW1 := lcRunChordPieceBufPtrs pWPc S
    bS1 := lcRunChordPieceBufPtrs (pWPc + blk) S
    bW2 := lcRunChordPieceBufPtrs (pWPc + 2 * blk) S
    bS2 := lcRunChordPieceBufPtrs (pWPc + 3 * blk) S
    ro := {
      pIdx12 := pWRO,
      pCorners := pWRO + 12,
      pOffs := pWRO + 20,
      pFlat := pWRO + 33,
      pGlue := pWRO + 20 * S + 33 } }

/-- The 14-word descriptor list of one `PieceBufPtrs`. -/
def lcRunPieceDescList (b : PieceBufPtrs) : List ℕ :=
  [b.pPhi, b.pNds, b.pRing, b.pCyc, b.pOnC, b.pTank, b.pCycA, b.pKept, b.pOTN,
   b.pNT0, b.pNT1, b.pNT2, b.pNLab, b.pMeta]

/-- Plain input record for `lcRunSphereChordsDescA`. -/
structure LcRunChordsDescAInput where
  banks : CrossBanksInput
  paths : CrossChordPathsInput
  dCrop : List ℕ
  dRect : List ℕ
  copyMeta : List ℕ
  nG : ℕ
  S : ℕ
  pOmG : ℕ
  pInX : ℕ
  pInY : ℕ
  pInR : ℕ
  pInL : ℕ

/-- Constant time bound of `lcRunSphereChordsDescA`. -/
def lcRunSphereChordsDescACost : ℕ := 1100

/-- Populate `pBanks` (24 words at `pDescBuf`) and `pPaths` (27 words at `pDescBuf + 24`) in
`O(1)` time via four calls to `lcWrite10`. -/
wram_def lcRunSphereChordsDescA (write10 : ℕ)
    (pCropDesc, pRectDesc, pPrepBuf, pCopyBuf, pDescBuf, pWork, nG, S) {
  a0 := mem[pCropDesc + 0]; a1 := mem[pCropDesc + 33]; a2 := mem[pCropDesc + 27]
  a3 := mem[pRectDesc + 30]; a4 := mem[pRectDesc + 31]; a5 := mem[pRectDesc + 33]
  a6 := mem[pRectDesc + 32]; a7 := mem[pRectDesc + 18]; a8 := mem[pRectDesc + 34]
  a9 := mem[pRectDesc + 20]
  u := write10(pDescBuf, 0, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9)
  a0 := mem[pRectDesc + 36]; a1 := mem[pRectDesc + 19]; a2 := mem[pRectDesc + 35]
  a3 := mem[pRectDesc + 21]; a4 := mem[pRectDesc + 37]; a5 := mem[pCropDesc + 32]
  u := write10(pDescBuf, 10, a0, a1, a2, a3, a4, a5,
    pWork, pWork + S, pWork + 2 * S + 2, pWork + 3 * S + 4)
  mem[pDescBuf + 20] := pWork + 4 * S + 4
  mem[pDescBuf + 21] := pWork + 5 * S + 4
  mem[pDescBuf + 22] := pWork + 6 * S + 4
  mem[pDescBuf + 23] := pWork + 10 * S + 8
  pC := pCopyBuf + 24
  pWP := pWork + 10 * S + 11
  pP := pDescBuf + 24
  a0 := mem[pCopyBuf + 10]; a1 := mem[pCopyBuf + 12]; a2 := mem[pCopyBuf + 14]
  u := write10(pP, 0, nG, pC, pC + S, a0, pPrepBuf, pC + 2 * S, a1, pC + 3 * S, pC + 4 * S, a2)
  a3 := mem[pCopyBuf + 16]; a4 := mem[pCopyBuf + 18]
  u := write10(pP, 10, pC + 5 * S, pC + 6 * S, a3, pC + 7 * S, pC + 8 * S, a4,
    pC + 9 * S, pWP, pWP + S, pWP + 2 * S + 1)
  mem[pP + 20] := pWP + 3 * S + 1
  mem[pP + 21] := pWP + 4 * S + 2
  mem[pP + 22] := pWP + 5 * S + 2
  mem[pP + 23] := pWP + 9 * S + 2
  mem[pP + 24] := pWP + 13 * S + 2
  mem[pP + 25] := pWP + 17 * S + 2
  mem[pP + 26] := pWP + 21 * S + 2
  return 0
}

/-- Specification of `lcRunSphereChordsDescA`. -/
def lcRunSphereChordsDescASpec (w : ℕ) : Spec LcRunChordsDescAInput where
  pre := fun u args =>
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (pPrepBuf : ℕ)
      (pCopyBuf : ℕ) (pDescBuf : ℕ) (pWork : ℕ),
      ⌜args = [pCropDesc, pRectDesc, pPrepBuf, pCopyBuf, pDescBuf, pWork, u.nG, u.S] ∧
        u.paths.nG = u.nG ∧
        u.dCrop.length = 46 ∧ u.dRect.length = 38 ∧ u.copyMeta.length = 24 ∧
        u.dCrop[0]! = u.pOmG ∧ u.dCrop[27]! = u.banks.x0 ∧
        u.dCrop[32]! = u.banks.hole_out ∧ u.dCrop[33]! = u.banks.Ω_g.length ∧
        u.dRect[18]! = u.pInX ∧ u.dRect[19]! = u.pInR ∧
        u.dRect[20]! = u.pInY ∧ u.dRect[21]! = u.pInL ∧
        u.dRect[30]! = u.banks.x1 ∧ u.dRect[31]! = u.banks.xR ∧
        u.dRect[32]! = u.banks.yR ∧ u.dRect[33]! = u.banks.y1 ∧
        u.dRect[34]! = u.banks.inX.length ∧ u.dRect[35]! = u.banks.inR.length ∧
        u.dRect[36]! = u.banks.inY.length ∧ u.dRect[37]! = u.banks.inL.length ∧
        u.copyMeta[10]! = u.paths.Ci.verts.length ∧
        u.copyMeta[12]! = u.paths.radXa.verts.length ∧
        u.copyMeta[14]! = u.paths.radYa.verts.length ∧
        u.copyMeta[16]! = u.paths.radXb.verts.length ∧
        u.copyMeta[18]! = u.paths.radYb.verts.length ∧
        pCropDesc + 46 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧
        pPrepBuf < 2 ^ w ∧ pCopyBuf + 24 + 14 * u.S < 2 ^ w ∧
        pDescBuf + 51 < 2 ^ w ∧ pWork + 31 * u.S + 15 < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect *
      Assn.list pCopyBuf u.copyMeta *
      Assn.free pDescBuf 51
  post := fun u args ret =>
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (pPrepBuf : ℕ)
      (pCopyBuf : ℕ) (pDescBuf : ℕ) (pWork : ℕ),
      let ptrs := lcRunChordsBuildPtrs
        u.pOmG u.pInX u.pInY u.pInR u.pInL
        0 0 0 0 0 0 0 0 0 0
        pPrepBuf pCopyBuf pWork u.nG 0 u.S
      ⌜args = [pCropDesc, pRectDesc, pPrepBuf, pCopyBuf, pDescBuf, pWork, u.nG, u.S] ∧
        ret = 0⌝ *
      Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect *
      Assn.list pCopyBuf u.copyMeta *
      Assn.list pDescBuf (banksDescList u.banks ptrs.bp) *
      Assn.list (pDescBuf + 24) (pathsDescList u.paths ptrs.pp)

end

/-! ## 2. Proof of `lcRunSphereChordsDescA_meets` -/

private lemma free51_split4 (p : ℕ) :
    Assn.free p 51 =
      Assn.list p ([] ++ List.replicate 20 0) *
      Assn.free (p + 20) 4 *
      Assn.list (p + 24) ([] ++ List.replicate 20 0) *
      Assn.free (p + 44) 7 := by
  have hpeel : ∀ q a b, Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := fun q a b => by
    unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]
  rw [show (51 : ℕ) = 20 + (4 + (20 + 7)) from rfl, hpeel, hpeel, hpeel]
  simp only [show p + 20 + 4 = p + 24 by wr_omega, show p + 24 + 20 = p + 44 by wr_omega,
    Assn.free, List.nil_append, mul_assoc]

set_option maxHeartbeats 600000 in
public theorem lcRunSphereChordsDescA_meets {w : ℕ} {p : Program} {fn write10 : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereChordsDescA write10))
    (hw10 : Meets w p write10 ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost)) :
    Meets w p fn ((lcRunSphereChordsDescASpec w).withCost fun _ _ => lcRunSphereChordsDescACost) := by
  sep_enter u with hnG
    hCrL hRcL hCmL
    hCr0 hCr27 hCr32 hCr33
    hRc18 hRc19 hRc20 hRc21 hRc30 hRc31 hRc32 hRc33 hRc34 hRc35 hRc36 hRc37
    hCm10 hCm12 hCm14 hCm16 hCm18
    hpCr hpRc hpPrep hpCopy hpDesc hpWork hw10b
  dsimp only [lcRunSphereChordsDescACost]
  have gCr : ∀ i (hi : i < u.dCrop.length), u.dCrop[i]! = u.dCrop[i] := fun i hi => getElem!_pos _ i hi
  have gRc : ∀ i (hi : i < u.dRect.length), u.dRect[i]! = u.dRect[i] := fun i hi => getElem!_pos _ i hi
  have gCm : ∀ i (hi : i < u.copyMeta.length), u.copyMeta[i]! = u.copyMeta[i] := fun i hi => getElem!_pos _ i hi
  rw [gCr 0 (by wr_omega)] at hCr0; rw [gCr 27 (by wr_omega)] at hCr27
  rw [gCr 32 (by wr_omega)] at hCr32; rw [gCr 33 (by wr_omega)] at hCr33
  rw [gRc 18 (by wr_omega)] at hRc18; rw [gRc 19 (by wr_omega)] at hRc19
  rw [gRc 20 (by wr_omega)] at hRc20; rw [gRc 21 (by wr_omega)] at hRc21
  rw [gRc 30 (by wr_omega)] at hRc30; rw [gRc 31 (by wr_omega)] at hRc31
  rw [gRc 32 (by wr_omega)] at hRc32; rw [gRc 33 (by wr_omega)] at hRc33
  rw [gRc 34 (by wr_omega)] at hRc34; rw [gRc 35 (by wr_omega)] at hRc35
  rw [gRc 36 (by wr_omega)] at hRc36; rw [gRc 37 (by wr_omega)] at hRc37
  rw [gCm 10 (by wr_omega)] at hCm10; rw [gCm 12 (by wr_omega)] at hCm12
  rw [gCm 14 (by wr_omega)] at hCm14; rw [gCm 16 (by wr_omega)] at hCm16
  rw [gCm 18 (by wr_omega)] at hCm18
  sep_apply free51_split4 pDescBuf
  -- First 10 words of pBanks
  sep_step; rw [hCr0] at ha0; subst a0
  sep_step; rw [hCr33] at ha1; subst a1
  sep_step; rw [hCr27] at ha2; subst a2
  sep_step; rw [hRc30] at ha3; subst a3
  sep_step; rw [hRc31] at ha4; subst a4
  sep_step; rw [hRc33] at ha5; subst a5
  sep_step; rw [hRc32] at ha6; subst a6
  sep_step; rw [hRc18] at ha7; subst a7
  sep_step; rw [hRc34] at ha8; subst a8
  sep_step; rw [hRc20] at ha9; subst a9
  sep_step from (⟨[], 20, u.pOmG, u.banks.Ω_g.length, u.banks.x0, u.banks.x1, u.banks.xR,
    u.banks.y1, u.banks.yR, u.pInX, u.banks.inX.length, u.pInY⟩ : Write10Input)
  -- Next 10 words of pBanks
  sep_step; rw [hRc36] at ha0; subst a0
  sep_step; rw [hRc19] at ha1; subst a1
  sep_step; rw [hRc35] at ha2; subst a2
  sep_step; rw [hRc21] at ha3; subst a3
  sep_step; rw [hRc37] at ha4; subst a4
  sep_step; rw [hCr32] at ha5; subst a5
  sep_step from (⟨[u.pOmG, u.banks.Ω_g.length, u.banks.x0, u.banks.x1, u.banks.xR,
    u.banks.y1, u.banks.yR, u.pInX, u.banks.inX.length, u.pInY], 10,
    u.banks.inY.length, u.pInR, u.banks.inR.length, u.pInL, u.banks.inL.length, u.banks.hole_out,
    pWork, pWork + u.S, pWork + 2 * u.S + 2, pWork + 3 * u.S + 4⟩ : Write10Input)
  -- Last 4 words of pBanks
  sep_step; sep_step; sep_step; sep_step
  -- First 10 words of pPaths
  sep_step; sep_step; subst pWP; sep_step
  sep_step; rw [hCm10] at ha0; subst a0
  sep_step; rw [hCm12] at ha1; subst a1
  sep_step; rw [hCm14] at ha2; subst a2
  sep_step from (⟨[], 20, u.nG, pCopyBuf + 24, pCopyBuf + 24 + u.S, u.paths.Ci.verts.length,
    pPrepBuf, pCopyBuf + 24 + 2 * u.S, u.paths.radXa.verts.length,
    pCopyBuf + 24 + 3 * u.S, pCopyBuf + 24 + 4 * u.S, u.paths.radYa.verts.length⟩ : Write10Input)
  -- Next 10 words of pPaths
  sep_step; rw [hCm16] at ha3; subst a3
  sep_step; rw [hCm18] at ha4; subst a4
  sep_step from (⟨[u.nG, pCopyBuf + 24, pCopyBuf + 24 + u.S, u.paths.Ci.verts.length,
    pPrepBuf, pCopyBuf + 24 + 2 * u.S, u.paths.radXa.verts.length,
    pCopyBuf + 24 + 3 * u.S, pCopyBuf + 24 + 4 * u.S, u.paths.radYa.verts.length], 10,
    pCopyBuf + 24 + 5 * u.S, pCopyBuf + 24 + 6 * u.S, u.paths.radXb.verts.length,
    pCopyBuf + 24 + 7 * u.S, pCopyBuf + 24 + 8 * u.S, u.paths.radYb.verts.length,
    pCopyBuf + 24 + 9 * u.S, pWork + 10 * u.S + 11, pWork + 10 * u.S + 11 + u.S,
    pWork + 10 * u.S + 11 + 2 * u.S + 1⟩ : Write10Input)
  -- Last 7 words of pPaths
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Join the 20 + 4 words of pBanks and 20 + 7 words of pPaths BEFORE `return 0`
  have hJoinB :
      Assn.list pDescBuf
        (([u.pOmG, u.banks.Ω_g.length, u.banks.x0, u.banks.x1, u.banks.xR,
            u.banks.y1, u.banks.yR, u.pInX, u.banks.inX.length, u.pInY] ++
          [u.banks.inY.length, u.pInR, u.banks.inR.length, u.pInL, u.banks.inL.length, u.banks.hole_out,
            pWork, pWork + u.S, pWork + 2 * u.S + 2, pWork + 3 * u.S + 4]) ++
          List.replicate (10 - 10) 0) *
      Assn.list (pDescBuf + 20)
        (((((List.replicate 4 0).set 0 (pWork + 4 * u.S + 4)).set 1 (pWork + 5 * u.S + 4)).set
          2 (pWork + 6 * u.S + 4)).set 3 (pWork + 10 * u.S + 8)) =
      Assn.list pDescBuf (banksDescList u.banks
        (lcRunChordsBuildPtrs u.pOmG u.pInX u.pInY u.pInR u.pInL
          0 0 0 0 0 0 0 0 0 0 pPrepBuf pCopyBuf pWork u.nG 0 u.S).bp) := by
    let L1 := [u.pOmG, u.banks.Ω_g.length, u.banks.x0, u.banks.x1, u.banks.xR,
      u.banks.y1, u.banks.yR, u.pInX, u.banks.inX.length, u.pInY,
      u.banks.inY.length, u.pInR, u.banks.inR.length, u.pInL, u.banks.inL.length, u.banks.hole_out,
      pWork, pWork + u.S, pWork + 2 * u.S + 2, pWork + 3 * u.S + 4]
    let L2 := [pWork + 4 * u.S + 4, pWork + 5 * u.S + 4, pWork + 6 * u.S + 4, pWork + 10 * u.S + 8]
    change Assn.list pDescBuf L1 * Assn.list (pDescBuf + L1.length) L2 = Assn.list pDescBuf (L1 ++ L2)
    exact (Assn.list_append pDescBuf L1 L2).symm
  have hJoinP :
      Assn.list (pDescBuf + 24)
        (([u.nG, pCopyBuf + 24, pCopyBuf + 24 + u.S, u.paths.Ci.verts.length,
            pPrepBuf, pCopyBuf + 24 + 2 * u.S, u.paths.radXa.verts.length,
            pCopyBuf + 24 + 3 * u.S, pCopyBuf + 24 + 4 * u.S, u.paths.radYa.verts.length] ++
          [pCopyBuf + 24 + 5 * u.S, pCopyBuf + 24 + 6 * u.S, u.paths.radXb.verts.length,
            pCopyBuf + 24 + 7 * u.S, pCopyBuf + 24 + 8 * u.S, u.paths.radYb.verts.length,
            pCopyBuf + 24 + 9 * u.S, pWork + 10 * u.S + 11, pWork + 10 * u.S + 11 + u.S,
            pWork + 10 * u.S + 11 + 2 * u.S + 1]) ++
          List.replicate (10 - 10) 0) *
      Assn.list (pDescBuf + 44)
        ((((((((List.replicate 7 0).set 0 (pWork + 10 * u.S + 11 + 3 * u.S + 1)).set
          1 (pWork + 10 * u.S + 11 + 4 * u.S + 2)).set
          2 (pWork + 10 * u.S + 11 + 5 * u.S + 2)).set
          3 (pWork + 10 * u.S + 11 + 9 * u.S + 2)).set
          4 (pWork + 10 * u.S + 11 + 13 * u.S + 2)).set
          5 (pWork + 10 * u.S + 11 + 17 * u.S + 2)).set
          6 (pWork + 10 * u.S + 11 + 21 * u.S + 2)) =
      Assn.list (pDescBuf + 24) (pathsDescList u.paths
        (lcRunChordsBuildPtrs u.pOmG u.pInX u.pInY u.pInR u.pInL
          0 0 0 0 0 0 0 0 0 0 pPrepBuf pCopyBuf pWork u.nG 0 u.S).pp) := by
    let L1 := [u.nG, pCopyBuf + 24, pCopyBuf + 24 + u.S, u.paths.Ci.verts.length,
      pPrepBuf, pCopyBuf + 24 + 2 * u.S, u.paths.radXa.verts.length,
      pCopyBuf + 24 + 3 * u.S, pCopyBuf + 24 + 4 * u.S, u.paths.radYa.verts.length,
      pCopyBuf + 24 + 5 * u.S, pCopyBuf + 24 + 6 * u.S, u.paths.radXb.verts.length,
      pCopyBuf + 24 + 7 * u.S, pCopyBuf + 24 + 8 * u.S, u.paths.radYb.verts.length,
      pCopyBuf + 24 + 9 * u.S, pWork + 10 * u.S + 11, pWork + 10 * u.S + 11 + u.S,
      pWork + 10 * u.S + 11 + 2 * u.S + 1]
    let L2 := [pWork + 10 * u.S + 11 + 3 * u.S + 1, pWork + 10 * u.S + 11 + 4 * u.S + 2,
      pWork + 10 * u.S + 11 + 5 * u.S + 2, pWork + 10 * u.S + 11 + 9 * u.S + 2,
      pWork + 10 * u.S + 11 + 13 * u.S + 2, pWork + 10 * u.S + 11 + 17 * u.S + 2,
      pWork + 10 * u.S + 11 + 21 * u.S + 2]
    have h44 : pDescBuf + 44 = pDescBuf + 24 + L1.length := by
      show pDescBuf + 44 = pDescBuf + 24 + 20; wr_omega
    rw [h44]
    change Assn.list (pDescBuf + 24) L1 * Assn.list (pDescBuf + 24 + L1.length) L2 =
      Assn.list (pDescBuf + 24) (pathsDescList u.paths
        (lcRunChordsBuildPtrs u.pOmG u.pInX u.pInY u.pInR u.pInL
          0 0 0 0 0 0 0 0 0 0 pPrepBuf pCopyBuf pWork u.nG 0 u.S).pp)
    rw [show pathsDescList u.paths
        (lcRunChordsBuildPtrs u.pOmG u.pInX u.pInY u.pInR u.pInL
          0 0 0 0 0 0 0 0 0 0 pPrepBuf pCopyBuf pWork u.nG 0 u.S).pp = L1 ++ L2 by
      simp only [pathsDescList, lcRunChordsBuildPtrs, hnG, L1, L2]; rfl]
    exact (Assn.list_append (pDescBuf + 24) L1 L2).symm
  sep_apply hJoinB
  sep_apply hJoinP
  dsimp only [lcWrite10Cost]
  sep_step

end MinorDecomp
