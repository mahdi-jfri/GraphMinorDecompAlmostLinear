/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsMain
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereChordsCopy
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereChordsDescB
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Chord Pieces Stage (`BandAlgoLetterCrossRunSphereChords`)

Executes Call 18 of the crosscap Stage (d) pipeline (`lcRunSphereChords`) in four verified calls:

1. `lcRunSphereChordsCopy` — copies the exchange cycle `C_{g+1+ex}`, four exchange radial paths, and
   two exchange paths into contiguous `S`-word slots at `pBuf`.
2. `lcRunSphereChordsDescA` — writes the `pBanks` and `pPaths` descriptors at `pBuf + 24 + 14 * S`.
3. `lcRunSphereChordsDescB` — writes the remaining eight descriptors (`pRails`, `pMapA`, `pMapR`,
   `pW1..pS2`, `pRingOut`).
4. `lcBuildChordPieces` — computes `Xb, Yb, inG1, inG2, Ωc, Λ, fa`, all four chord pieces
   `W1, S1, W2, S2`, the 8 cycle-4 corners, the 12 cycle-4 edge lists, and `[g0, g1, g2, g3]`,
   returning `edges12.flatten.length`.

Total buffer footprint from `pBuf` is `lcRunSphereChordsSpace S = 215 * S + 285` words.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Input, Space/Cost, Procedure, and Spec -/

@[expose] public section

/-- Total buffer footprint (words from `pBuf`) of `lcRunSphereChords`. -/
def lcRunSphereChordsSpace (S : ℕ) : ℕ :=
  lcRunSphereChordsCopySpace S + 137 + lcRunChordsWorkSpace S

/-- Plain bundled input for `lcRunSphereChords`. -/
structure LcRunSphereChordsInput where
  x : BuildChordPiecesInput
  ls : List (List ℕ)
  rails_S : List Path
  selAll : List ℕ
  dCrop : List ℕ
  dRect : List ℕ
  dRef : List ℕ
  s : ℕ
  K : ℕ
  r : ℕ
  g : ℕ
  n : ℕ
  nG : ℕ
  mG : ℕ
  S : ℕ

/-- Explicit linear time bound of `lcRunSphereChords` (including `Assn.tank` credits for the four
chord pieces). -/
noncomputable def lcRunSphereChordsCost (u : LcRunSphereChordsInput) : ℕ :=
  lcRunSphereChordsCopyCost u.S + lcRunSphereChordsDescACost + lcRunSphereChordsDescBCost +
  lcBuildChordPiecesCost u.x + 4 * u.x.banks.M_A.F + 4 * u.x.M_R.F + 300

/-- Stage (d) Call 18 driver: slices exchange cylinder/rail parts, builds the 10 descriptors, and
runs `lcBuildChordPieces`, returning `edges12.flatten.length`. -/
wram_def lcRunSphereChords (copySlicesP descAP descBP buildChordsP : ℕ)
    (pCyl, pCropDesc, pRectDesc, pRefDesc, pPrepBuf, s, K, r, n, nG, mG, S, pBuf) {
  g := mem[pCropDesc + 26]
  pSelAll := mem[pRectDesc + 2]
  pRailsS := mem[pRectDesc + 3]
  pRailOffs := pPrepBuf + 3 * nG + 2 * mG
  pCopyBuf := pBuf
  pDescBuf := pBuf + 24 + 14 * S
  pWork := pDescBuf + 137
  u := copySlicesP(pCyl, pRailsS, pRailOffs, pSelAll, s, K, r, g, n, S, pCopyBuf)
  u := descAP(pCropDesc, pRectDesc, pPrepBuf, pCopyBuf, pDescBuf, pWork, nG, S)
  u := descBP(pRectDesc, pRefDesc, pPrepBuf, pCopyBuf, pDescBuf, pWork, nG, mG, S)
  tot := buildChordsP(pDescBuf, pDescBuf + 24, pDescBuf + 51, pDescBuf + 60, pDescBuf + 68,
    pDescBuf + 76, pDescBuf + 90, pDescBuf + 104, pDescBuf + 118, pDescBuf + 132)
  return tot
}

/-- Derived `LcRunSphereChordsCopyInput` from `LcRunSphereChordsInput`. -/
abbrev LcRunSphereChordsInput.toCopy (u : LcRunSphereChordsInput) : LcRunSphereChordsCopyInput :=
  ⟨u.ls, u.rails_S, u.selAll, u.s, u.K, u.r, u.g, u.n, u.S⟩

/-- Pure preconditions linking `u.x` to `u.ls`, `u.rails_S`, `u.dCrop`, `u.dRect`, `u.dRef`, and
`S`-capacity bounds. -/
def LcRunSphereChordsPre (w : ℕ) (u : LcRunSphereChordsInput)
    (pCyl pCropDesc pRectDesc pRefDesc pPrepBuf pBuf
     pOmG pInX pInY pInR pInL pSelAll pRailsS
     pAT0 pAT1 pAT2 pALb pChA pRT0 pRT1 pRT2 pRLb pChR : ℕ) : Prop :=
  let idxs := lcRunChordsPartIdxs u.toCopy
  let ex := 3 * u.n + 2
  let aS := 2 + ex
  let bS := 8 * u.n - 3 - ex
  let pDescBuf := pBuf + 24 + 14 * u.S
  let pWork := pDescBuf + 137
  let ptrs := lcRunChordsBuildPtrs
    pOmG pInX pInY pInR pInL pAT0 pAT1 pAT2 pALb pChA pRT0 pRT1 pRT2 pRLb pChR
    pPrepBuf pBuf pWork u.nG u.mG u.S
  10 ≤ u.n ∧ u.selAll.length = 8 * u.n ∧ u.rails_S.length = 8 * u.n ∧
  u.x.paths.nG = u.nG ∧
  u.x.rTankW1 = 0 ∧ u.x.rTankS1 = 0 ∧ u.x.rTankW2 = 0 ∧ u.x.rTankS2 = 0 ∧
  u.x.paths.capW1V = 4 * u.S ∧ u.x.paths.capW1E = 4 * u.S ∧
  u.x.paths.capW2V = 4 * u.S ∧ u.x.paths.capW2E = 4 * u.S ∧
  u.x.capFlat = 20 * u.S ∧
  -- Slice equalities linking `u.ls` and `u.rails_S` to `u.x`
  u.ls.getD (idxs.getD 0 0) [] = u.x.paths.Ci.verts ∧
  u.ls.getD (idxs.getD 1 0) [] = u.x.paths.Ci.edges ∧
  u.ls.getD (idxs.getD 2 0) [] = u.x.paths.radXa.verts ∧
  u.ls.getD (idxs.getD 3 0) [] = u.x.paths.radXa.edges ∧
  u.ls.getD (idxs.getD 4 0) [] = u.x.paths.radYa.verts ∧
  u.ls.getD (idxs.getD 5 0) [] = u.x.paths.radYa.edges ∧
  u.ls.getD (idxs.getD 6 0) [] = u.x.paths.radXb.verts ∧
  u.ls.getD (idxs.getD 7 0) [] = u.x.paths.radXb.edges ∧
  u.ls.getD (idxs.getD 8 0) [] = u.x.paths.radYb.verts ∧
  u.ls.getD (idxs.getD 9 0) [] = u.x.paths.radYb.edges ∧
  u.rails_S.getD aS ⟨[], []⟩ = u.x.railA ∧
  u.rails_S.getD bS ⟨[], []⟩ = u.x.railB ∧
  -- S-capacity bounds
  (∀ q ∈ idxs, q < u.ls.length ∧ (u.ls.getD q []).length ≤ u.S) ∧
  u.x.railA.verts.length ≤ u.S ∧ u.x.railA.edges.length ≤ u.S ∧
  u.x.railB.verts.length ≤ u.S ∧ u.x.railB.edges.length ≤ u.S ∧
  u.nG ≤ u.S ∧ u.x.banks.Ω_g.length ≤ u.S ∧
  u.x.banks.inX.length ≤ u.S ∧ u.x.banks.inY.length ≤ u.S ∧
  u.x.banks.inR.length ≤ u.S ∧ u.x.banks.inL.length ≤ u.S ∧
  u.x.banks.M_A.F ≤ u.S ∧ u.x.M_R.F ≤ u.S ∧
  -- Descriptor slot equalities
  u.dCrop.length = 46 ∧ u.dRect.length = 38 ∧ u.dRef.length = 16 ∧
  u.dCrop[0]! = pOmG ∧ u.dCrop[26]! = u.g ∧ u.dCrop[27]! = u.x.banks.x0 ∧
  u.dCrop[32]! = u.x.banks.hole_out ∧ u.dCrop[33]! = u.x.banks.Ω_g.length ∧
  u.dRect[2]! = pSelAll ∧ u.dRect[3]! = pRailsS ∧
  u.dRect[18]! = pInX ∧ u.dRect[19]! = pInR ∧
  u.dRect[20]! = pInY ∧ u.dRect[21]! = pInL ∧ u.dRect[25]! = u.x.f_rect ∧
  u.dRect[30]! = u.x.banks.x1 ∧ u.dRect[31]! = u.x.banks.xR ∧
  u.dRect[32]! = u.x.banks.yR ∧ u.dRect[33]! = u.x.banks.y1 ∧
  u.dRect[34]! = u.x.banks.inX.length ∧ u.dRect[35]! = u.x.banks.inR.length ∧
  u.dRect[36]! = u.x.banks.inY.length ∧ u.dRect[37]! = u.x.banks.inL.length ∧
  u.dRef[0]! = pAT0 ∧ u.dRef[1]! = pAT1 ∧ u.dRef[2]! = pAT2 ∧
  u.dRef[3]! = pALb ∧ u.dRef[6]! = pChA ∧
  u.dRef[7]! = pRT0 ∧ u.dRef[8]! = pRT1 ∧ u.dRef[9]! = pRT2 ∧
  u.dRef[10]! = pRLb ∧ u.dRef[13]! = pChR ∧
  u.dRef[14]! = u.x.banks.M_A.F ∧ u.dRef[15]! = u.x.M_R.F ∧
  -- Word-size bounds & lcBuildChordPiecesValid
  pCyl + (encParts u.ls).length < 2 ^ w ∧
  pCropDesc + 46 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧ pRefDesc + 16 < 2 ^ w ∧
  pPrepBuf + 3 * u.nG + 2 * u.mG + u.rails_S.length < 2 ^ w ∧
  pSelAll + u.selAll.length < 2 ^ w ∧
  pRailsS + (Transaction.mk u.rails_S).encode.length < 2 ^ w ∧
  pBuf + lcRunSphereChordsSpace u.S < 2 ^ w ∧
  8 * u.n < 2 ^ w ∧ 181 < 2 ^ w ∧
  lcBuildChordPiecesValid w u.x ptrs
    pDescBuf (pDescBuf + 24) (pDescBuf + 51) (pDescBuf + 60) (pDescBuf + 68)
    (pDescBuf + 76) (pDescBuf + 90) (pDescBuf + 104) (pDescBuf + 118) (pDescBuf + 132)

/-- Read-only input tables preserved across `lcRunSphereChords`. -/
def lcRunSphereChordsRO (u : LcRunSphereChordsInput)
    (pCyl pCropDesc pRectDesc pRefDesc pPrepBuf
     pOmG pInX pInY pInR pInL pSelAll pRailsS
     pAT0 pAT1 pAT2 pALb pChA pRT0 pRT1 pRT2 pRLb pChR : ℕ) : Assn :=
  Assn.list pCyl (encParts u.ls) *
  Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect * Assn.list pRefDesc u.dRef *
  Assn.list pOmG u.x.banks.Ω_g * Assn.list pInX u.x.banks.inX * Assn.list pInY u.x.banks.inY *
  Assn.list pInR u.x.banks.inR * Assn.list pInL u.x.banks.inL *
  Assn.list pSelAll u.selAll * Assn.list pRailsS (Transaction.mk u.rails_S).encode *
  Assn.list pPrepBuf u.x.paths.omMask *
  Assn.list (pPrepBuf + u.nG) u.x.isNodeA *
  Assn.list (pPrepBuf + 2 * u.nG) u.x.edgeCellA *
  Assn.list (pPrepBuf + 2 * u.nG + u.mG) u.x.isNodeR *
  Assn.list (pPrepBuf + 3 * u.nG + u.mG) u.x.edgeCellR *
  Assn.list (pPrepBuf + 3 * u.nG + 2 * u.mG) (lcRunTxPathOffs u.rails_S) *
  Assn.list pChA u.x.chordTabA *
  Assn.list pAT0 (mapT0Table u.x.banks.M_A.toMap) *
  Assn.list pAT1 (mapT1Table u.x.banks.M_A.toMap) *
  Assn.list pAT2 (mapT2Table u.x.banks.M_A.toMap) *
  Assn.list pALb (nodeMapLabEnc u.x.banks.M_A) *
  Assn.list pChR u.x.chordTabR *
  Assn.list pRT0 (mapT0Table u.x.M_R.toMap) *
  Assn.list pRT1 (mapT1Table u.x.M_R.toMap) *
  Assn.list pRT2 (mapT2Table u.x.M_R.toMap) *
  Assn.list pRLb (nodeMapLabEnc u.x.M_R)

/-- Post-owned chord-piece outputs inside `pBuf` returned by `lcRunSphereChords`:
boundaries (`Xb, Yb, inG1, inG2, Ωc, Λ, pBMeta`), the four chord pieces `W1, S1, W2, S2`
(`Φ, nds, side, otn, NT0..NLab, meta`), and the cycle-4 output (`corners, offs, flat, glue`). -/
def lcRunSphereChordsOut (u : LcRunSphereChordsInput) (ptrs : BuildChordPiecesPtrs)
    (pDescBuf : ℕ) : Assn :=
  let dA := twoPiecesADerived (buildChordPiecesTwoA u.x)
  let dR := twoPiecesRDerived (buildChordPiecesTwoR u.x)
  let inW1 := dA.2.2.2.2.1
  let inW2 := dA.2.2.2.2.2
  let inS1 := dR.2.1
  let inS2 := dR.2.2
  let L_Ω := u.x.banks.Ω_g.rotate (u.x.banks.Ω_g.idxOf u.x.banks.x0)
  let a0 := L_Ω.idxOf u.x.banks.x1
  let b0 := L_Ω.idxOf u.x.banks.y1
  let Xb := [u.x.banks.x1] ++ u.x.banks.inX ++ [u.x.banks.xR]
  let Yb := [u.x.banks.y1] ++ u.x.banks.inY.reverse ++ [u.x.banks.yR]
  let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
  let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
  let Ωc := Xb ++ inG1 ++ Yb ++ inG2
  let Λ := Xb ++ u.x.banks.inR ++ Yb.reverse ++ u.x.banks.inL
  let fa := (u.x.banks.M_A.faceStep^[u.x.banks.Ω_g.idxOf u.x.banks.x1]
    ⟨u.x.banks.hole_out, u.x.banks.hHole⟩).1
  Assn.list ptrs.bp.pXb Xb * Assn.list ptrs.bp.pYb Yb *
  Assn.list ptrs.bp.pInG1 inG1 * Assn.list ptrs.bp.pInG2 inG2 *
  Assn.list ptrs.bp.pOmC Ωc * Assn.list ptrs.bp.pLam Λ *
  Assn.list ptrs.bp.pBMeta [fa, inG1.length, inG2.length] *
  lcPieceBufOwnPost inW1 (pDescBuf + 76) ptrs.bW1 *
  lcPieceBufOwnPost inS1 (pDescBuf + 90) ptrs.bS1 *
  lcPieceBufOwnPost inW2 (pDescBuf + 104) ptrs.bW2 *
  lcPieceBufOwnPost inS2 (pDescBuf + 118) ptrs.bS2 *
  lcRingOutOwnPost u.x (pDescBuf + 132) ptrs.ro

/-- Specification of `lcRunSphereChords`. -/
def lcRunSphereChordsSpec (w : ℕ) : Spec LcRunSphereChordsInput where
  pre := fun u args =>
    ⨆ (pCyl : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pRefDesc : ℕ) (pPrepBuf : ℕ) (pBuf : ℕ)
      (pOmG : ℕ) (pInX : ℕ) (pInY : ℕ) (pInR : ℕ) (pInL : ℕ) (pSelAll : ℕ) (pRailsS : ℕ)
      (pAT0 : ℕ) (pAT1 : ℕ) (pAT2 : ℕ) (pALb : ℕ) (pChA : ℕ)
      (pRT0 : ℕ) (pRT1 : ℕ) (pRT2 : ℕ) (pRLb : ℕ) (pChR : ℕ),
      ⌜args = [pCyl, pCropDesc, pRectDesc, pRefDesc, pPrepBuf, u.s, u.K, u.r, u.n, u.nG, u.mG, u.S, pBuf] ∧
        LcRunSphereChordsPre w u pCyl pCropDesc pRectDesc pRefDesc pPrepBuf pBuf
          pOmG pInX pInY pInR pInL pSelAll pRailsS
          pAT0 pAT1 pAT2 pALb pChA pRT0 pRT1 pRT2 pRLb pChR⌝ *
      lcRunSphereChordsRO u pCyl pCropDesc pRectDesc pRefDesc pPrepBuf
        pOmG pInX pInY pInR pInL pSelAll pRailsS
        pAT0 pAT1 pAT2 pALb pChA pRT0 pRT1 pRT2 pRLb pChR *
      Assn.free pBuf (lcRunSphereChordsSpace u.S)
  post := fun u args ret =>
    ⨆ (pCyl : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pRefDesc : ℕ) (pPrepBuf : ℕ) (pBuf : ℕ)
      (pOmG : ℕ) (pInX : ℕ) (pInY : ℕ) (pInR : ℕ) (pInL : ℕ) (pSelAll : ℕ) (pRailsS : ℕ)
      (pAT0 : ℕ) (pAT1 : ℕ) (pAT2 : ℕ) (pALb : ℕ) (pChA : ℕ)
      (pRT0 : ℕ) (pRT1 : ℕ) (pRT2 : ℕ) (pRLb : ℕ) (pChR : ℕ),
      let pDescBuf := pBuf + 24 + 14 * u.S
      let pWork := pDescBuf + 137
      let ptrs := lcRunChordsBuildPtrs
        pOmG pInX pInY pInR pInL pAT0 pAT1 pAT2 pALb pChA pRT0 pRT1 pRT2 pRLb pChR
        pPrepBuf pBuf pWork u.nG u.mG u.S
      let rIn := runRing4Input (buildChordPiecesRingOut u.x)
      ⌜args = [pCyl, pCropDesc, pRectDesc, pRefDesc, pPrepBuf, u.s, u.K, u.r, u.n, u.nG, u.mG, u.S, pBuf] ∧
        ret = (lcCrossRing4Edges rIn).flatten.length ∧
        u.dCrop[0]! = pOmG ∧
        u.dRect[2]! = pSelAll ∧ u.dRect[3]! = pRailsS ∧
        u.dRect[18]! = pInX ∧ u.dRect[19]! = pInR ∧
        u.dRect[20]! = pInY ∧ u.dRect[21]! = pInL ∧
        u.dRef[0]! = pAT0 ∧ u.dRef[1]! = pAT1 ∧ u.dRef[2]! = pAT2 ∧
        u.dRef[3]! = pALb ∧ u.dRef[6]! = pChA ∧
        u.dRef[7]! = pRT0 ∧ u.dRef[8]! = pRT1 ∧ u.dRef[9]! = pRT2 ∧
        u.dRef[10]! = pRLb ∧ u.dRef[13]! = pChR⌝ *
      lcRunSphereChordsRO u pCyl pCropDesc pRectDesc pRefDesc pPrepBuf
        pOmG pInX pInY pInR pInL pSelAll pRailsS
        pAT0 pAT1 pAT2 pALb pChA pRT0 pRT1 pRT2 pRLb pChR *
      lcRunSphereChordsOut u ptrs pDescBuf

end

/-! ## 2. Workspace Packing Lemmas & Proof of `lcRunSphereChords_meets` -/

private lemma free_peel (q a b : ℕ) :
    Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := by
  unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_shrink {q n cap : ℕ} (h : n ≤ cap) :
    Assn.free q cap ≤ Assn.free q n * Assn.gc := by
  rw [show cap = n + (cap - n) by wr_omega, free_peel]
  exact Assn.mul_le_mul_gc (Assn.noDebt_free _ _)

private lemma list_pad_drop (q : ℕ) (xs : List ℕ) (cap : ℕ) :
    Assn.list q (xs ++ List.replicate (cap - xs.length) 0) ≤ Assn.list q xs * Assn.gc := by
  rw [Assn.list_append]
  exact Assn.mul_le_mul_gc (Assn.noDebt_list _ _)

private lemma gc_absorb {A B C D : Assn} (h1 : A ≤ C * Assn.gc) (h2 : B ≤ D * Assn.gc) :
    A * B ≤ (C * D) * Assn.gc := by
  calc A * B ≤ (C * Assn.gc) * (D * Assn.gc) := Assn.mul_le_mul_of_le h1 h2
    _ = (C * D) * (Assn.gc * Assn.gc) := by ac_rfl
    _ = (C * D) * Assn.gc := by rw [Assn.gc_mul_gc]

private lemma gc_absorb_r {A B C : Assn} (h1 : A ≤ C * Assn.gc) :
    A * B ≤ (C * B) * Assn.gc := by
  calc A * B ≤ (C * Assn.gc) * B := Assn.mul_le_mul_of_le h1 le_rfl
    _ = (C * B) * Assn.gc := by ac_rfl

private lemma gc_absorb_l {A B D : Assn} (h2 : B ≤ D * Assn.gc) :
    A * B ≤ (A * D) * Assn.gc := by
  calc A * B ≤ A * (D * Assn.gc) := Assn.mul_le_mul_of_le le_rfl h2
    _ = (A * D) * Assn.gc := by ac_rfl

private lemma free_to_tank_neg (q n : ℕ) :
    Assn.free q n = Assn.tank q (n + 0) * $ (-(n : ℤ)) := by
  rw [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one]

private lemma peel_work_8 (pWork S : ℕ) :
    let blk := lcRunChordPieceBlockSpace S
    Assn.free pWork (lcRunChordsWorkSpace S) =
      Assn.free pWork (10 * S + 11) *
      Assn.free (pWork + 10 * S + 11) (21 * S + 4) *
      Assn.free (pWork + 31 * S + 15) (2 * S) *
      Assn.free (pWork + 33 * S + 15) blk *
      Assn.free (pWork + 33 * S + 15 + blk) blk *
      Assn.free (pWork + 33 * S + 15 + 2 * blk) blk *
      Assn.free (pWork + 33 * S + 15 + 3 * blk) blk *
      Assn.free (pWork + 181 * S + 87) (20 * S + 37) := by
  intro blk
  have h1 : lcRunChordsWorkSpace S = (10 * S + 11) + ((21 * S + 4) + (2 * S +
      (blk + (blk + (blk + (blk + (20 * S + 37))))))) := by
    unfold lcRunChordsWorkSpace blk lcRunChordPieceBlockSpace; wr_omega
  rw [h1,
    free_peel pWork (10 * S + 11),
    free_peel (pWork + (10 * S + 11)) (21 * S + 4),
    free_peel (pWork + (10 * S + 11) + (21 * S + 4)) (2 * S),
    free_peel (pWork + (10 * S + 11) + (21 * S + 4) + 2 * S) blk,
    free_peel (pWork + (10 * S + 11) + (21 * S + 4) + 2 * S + blk) blk,
    free_peel (pWork + (10 * S + 11) + (21 * S + 4) + 2 * S + blk + blk) blk,
    free_peel (pWork + (10 * S + 11) + (21 * S + 4) + 2 * S + blk + blk + blk) blk]
  have e1 : pWork + (10 * S + 11) = pWork + 10 * S + 11 := by wr_omega
  have e2 : pWork + (10 * S + 11) + (21 * S + 4) = pWork + 31 * S + 15 := by wr_omega
  have e3 : pWork + (10 * S + 11) + (21 * S + 4) + 2 * S = pWork + 33 * S + 15 := by wr_omega
  have e4 : pWork + (10 * S + 11) + (21 * S + 4) + 2 * S + blk = pWork + 33 * S + 15 + blk := by wr_omega
  have e5 : pWork + (10 * S + 11) + (21 * S + 4) + 2 * S + blk + blk = pWork + 33 * S + 15 + 2 * blk := by wr_omega
  have e6 : pWork + (10 * S + 11) + (21 * S + 4) + 2 * S + blk + blk + blk = pWork + 33 * S + 15 + 3 * blk := by wr_omega
  have e7 : pWork + (10 * S + 11) + (21 * S + 4) + 2 * S + blk + blk + blk + blk = pWork + 181 * S + 87 := by
    dsimp only [blk, lcRunChordPieceBlockSpace]; wr_omega
  rw [e7, e6, e5, e4, e3, e2, e1]; ac_rfl

private lemma pack_banks (x : CrossBanksInput) (pBanks pWork S : ℕ) (bp : BanksBufPtrs)
    (hbp : bp.pLOm = pWork ∧ bp.pXb = pWork + S ∧ bp.pYb = pWork + 2 * S + 2 ∧
      bp.pInG1 = pWork + 3 * S + 4 ∧ bp.pInG2 = pWork + 4 * S + 4 ∧
      bp.pOmC = pWork + 5 * S + 4 ∧ bp.pLam = pWork + 6 * S + 4 ∧
      bp.pBMeta = pWork + 10 * S + 8)
    (hOm : x.Ω_g.length ≤ S) (hX : x.inX.length ≤ S) (hY : x.inY.length ≤ S)
    (hR : x.inR.length ≤ S) (hL : x.inL.length ≤ S) :
    Assn.list pBanks (banksDescList x bp) *
      Assn.list bp.pOmG x.Ω_g * Assn.list bp.pInX x.inX * Assn.list bp.pInY x.inY *
      Assn.list bp.pInR x.inR * Assn.list bp.pInL x.inL *
      Assn.free pWork (10 * S + 11) ≤
      lcBanksOwnPre x pBanks bp * Assn.gc := by
  have h1 : 10 * S + 11 = S + ((S + 2) + ((S + 2) + (S + (S + (S + ((4 * S + 4) + 3)))))) := by wr_omega
  have hF : Assn.free pWork (10 * S + 11) =
      Assn.free bp.pLOm S * Assn.free bp.pXb (S + 2) * Assn.free bp.pYb (S + 2) *
      Assn.free bp.pInG1 S * Assn.free bp.pInG2 S * Assn.free bp.pOmC S *
      Assn.free bp.pLam (4 * S + 4) * Assn.free bp.pBMeta 3 := by
    rw [h1, free_peel pWork S, free_peel (pWork + S) (S + 2),
      free_peel (pWork + S + (S + 2)) (S + 2), free_peel (pWork + S + (S + 2) + (S + 2)) S,
      free_peel (pWork + S + (S + 2) + (S + 2) + S) S,
      free_peel (pWork + S + (S + 2) + (S + 2) + S + S) S,
      free_peel (pWork + S + (S + 2) + (S + 2) + S + S + S) (4 * S + 4)]
    rw [← hbp.1, show bp.pLOm + S = bp.pXb by wr_omega, show bp.pXb + (S + 2) = bp.pYb by wr_omega,
      show bp.pYb + (S + 2) = bp.pInG1 by wr_omega, show bp.pInG1 + S = bp.pInG2 by wr_omega,
      show bp.pInG2 + S = bp.pOmC by wr_omega, show bp.pOmC + S = bp.pLam by wr_omega,
      show bp.pLam + (4 * S + 4) = bp.pBMeta by wr_omega]; ac_rfl
  rw [hF]; unfold lcBanksOwnPre
  have hmul := gc_absorb_r (B := Assn.free bp.pBMeta 3) <|
    gc_absorb (gc_absorb (gc_absorb (gc_absorb (gc_absorb (gc_absorb
      (free_shrink (q := bp.pLOm) hOm)
      (free_shrink (q := bp.pXb) (n := x.inX.length + 2) (cap := S + 2) (by wr_omega)))
      (free_shrink (q := bp.pYb) (n := x.inY.length + 2) (cap := S + 2) (by wr_omega)))
      (free_shrink (q := bp.pInG1) hOm))
      (free_shrink (q := bp.pInG2) hOm))
      (free_shrink (q := bp.pOmC) hOm))
      (free_shrink (q := bp.pLam)
        (n := x.inX.length + 2 + x.inR.length + (x.inY.length + 2) + x.inL.length)
        (cap := 4 * S + 4) (by wr_omega))
  exact (gc_absorb_l hmul).trans_eq (by ac_rfl)

private lemma pack_paths (x : CrossChordPathsInput) (pPaths pWork S : ℕ) (pp : PathsBufPtrs)
    (hpp : pp.pRingM = pWork + 10 * S + 11 ∧ pp.pArcGV = pWork + 10 * S + 11 + S ∧
      pp.pArcGE = pWork + 10 * S + 11 + 2 * S + 1 ∧ pp.pArcWV = pWork + 10 * S + 11 + 3 * S + 1 ∧
      pp.pArcWE = pWork + 10 * S + 11 + 4 * S + 2 ∧ pp.pW1V = pWork + 10 * S + 11 + 5 * S + 2 ∧
      pp.pW1E = pWork + 10 * S + 11 + 9 * S + 2 ∧ pp.pW2V = pWork + 10 * S + 11 + 13 * S + 2 ∧
      pp.pW2E = pWork + 10 * S + 11 + 17 * S + 2 ∧ pp.pPLen = pWork + 10 * S + 11 + 21 * S + 2)
    (hcaps : x.capW1V = 4 * S ∧ x.capW1E = 4 * S ∧ x.capW2V = 4 * S ∧ x.capW2E = 4 * S)
    (hnG : x.nG ≤ S) (hCi : x.Ci.verts.length ≤ S) :
    Assn.list pPaths (pathsDescList x pp) *
      Assn.list pp.pCiV x.Ci.verts * Assn.list pp.pCiE x.Ci.edges * Assn.list pp.pOmM x.omMask *
      Assn.list pp.pRXaV x.radXa.verts * Assn.list pp.pRXaE x.radXa.edges *
      Assn.list pp.pRYaV x.radYa.verts * Assn.list pp.pRYaE x.radYa.edges *
      Assn.list pp.pRXbV x.radXb.verts * Assn.list pp.pRXbE x.radXb.edges *
      Assn.list pp.pRYbV x.radYb.verts * Assn.list pp.pRYbE x.radYb.edges *
      Assn.free (pWork + 10 * S + 11) (21 * S + 4) ≤
      lcPathsOwnPre x pPaths pp * Assn.gc := by
  have h1 : 21 * S + 4 = S + ((S + 1) + (S + ((S + 1) + (S + (4 * S + (4 * S + (4 * S + (4 * S + 2)))))))) := by wr_omega
  have hF : Assn.free (pWork + 10 * S + 11) (21 * S + 4) =
      (Assn.free pp.pRingM S * Assn.free pp.pArcGV (S + 1) * Assn.free pp.pArcGE S *
      Assn.free pp.pArcWV (S + 1) * Assn.free pp.pArcWE S) *
      (Assn.free pp.pW1V x.capW1V * Assn.free pp.pW1E x.capW1E *
      Assn.free pp.pW2V x.capW2V * Assn.free pp.pW2E x.capW2E * Assn.free pp.pPLen 2) := by
    rw [h1, ← hpp.1, free_peel pp.pRingM S,
      show pp.pRingM + S = pp.pArcGV by wr_omega, free_peel pp.pArcGV (S + 1),
      show pp.pArcGV + (S + 1) = pp.pArcGE by wr_omega, free_peel pp.pArcGE S,
      show pp.pArcGE + S = pp.pArcWV by wr_omega, free_peel pp.pArcWV (S + 1),
      show pp.pArcWV + (S + 1) = pp.pArcWE by wr_omega, free_peel pp.pArcWE S,
      show pp.pArcWE + S = pp.pW1V by wr_omega, free_peel pp.pW1V (4 * S),
      show pp.pW1V + 4 * S = pp.pW1E by wr_omega, free_peel pp.pW1E (4 * S),
      show pp.pW1E + 4 * S = pp.pW2V by wr_omega, free_peel pp.pW2V (4 * S),
      show pp.pW2V + 4 * S = pp.pW2E by wr_omega, free_peel pp.pW2E (4 * S),
      show pp.pW2E + 4 * S = pp.pPLen by wr_omega, hcaps.1, hcaps.2.1, hcaps.2.2.1, hcaps.2.2.2]
    ac_rfl
  rw [hF]; unfold lcPathsOwnPre
  have hmul := gc_absorb_r (B := Assn.free pp.pW1V x.capW1V * Assn.free pp.pW1E x.capW1E *
      Assn.free pp.pW2V x.capW2V * Assn.free pp.pW2E x.capW2E * Assn.free pp.pPLen 2) <|
    gc_absorb (gc_absorb (gc_absorb (gc_absorb
      (free_shrink (q := pp.pRingM) hnG)
      (free_shrink (q := pp.pArcGV) (n := x.Ci.verts.length + 1) (cap := S + 1) (by wr_omega)))
      (free_shrink (q := pp.pArcGE) hCi))
      (free_shrink (q := pp.pArcWV) (n := x.Ci.verts.length + 1) (cap := S + 1) (by wr_omega)))
      (free_shrink (q := pp.pArcWE) hCi)
  exact (gc_absorb_l hmul).trans_eq (by ac_rfl)

private lemma pack_rails (railA railB : Path) (fRect pRails pWork S : ℕ) (rp : RailsBufPtrs)
    (hrp : rp.pRbRV = pWork + 31 * S + 15 ∧ rp.pRbRE = pWork + 31 * S + 15 + S)
    (hV : railB.verts.length ≤ S) (hE : railB.edges.length ≤ S) :
    Assn.list pRails (railsDescList railA railB fRect rp) *
      Assn.list rp.pRaV railA.verts * Assn.list rp.pRaE railA.edges *
      Assn.list rp.pRbV railB.verts * Assn.list rp.pRbE railB.edges *
      Assn.free (pWork + 31 * S + 15) (2 * S) ≤
      lcRailsOwnPre railA railB fRect pRails rp * Assn.gc := by
  rw [show 2 * S = S + S by wr_omega, free_peel (pWork + 31 * S + 15) S S,
    ← hrp.1, show rp.pRbRV + S = rp.pRbRE by wr_omega]
  unfold lcRailsOwnPre
  have hmul := gc_absorb (free_shrink (q := rp.pRbRV) hV) (free_shrink (q := rp.pRbRE) hE)
  exact (gc_absorb_l hmul).trans_eq (by ac_rfl)

private lemma pack_piece (x : TracePeelChordInput) (pDesc base S : ℕ)
    (hr : x.rTank = 0)
    (hPV : x.P.verts.length ≤ 4 * S) (hOm : x.Ω.length ≤ 4 * S + 4) (hF : x.M.F ≤ S) :
    let b := lcRunChordPieceBufPtrs base S
    Assn.list pDesc [b.pPhi, b.pNds, b.pRing, b.pCyc, b.pOnC, b.pTank, b.pCycA,
      b.pKept, b.pOTN, b.pNT0, b.pNT1, b.pNT2, b.pNLab, b.pMeta] *
      Assn.free base (lcRunChordPieceBlockSpace S) ≤
      lcPieceBufOwnPre x pDesc b * Assn.gc * $ (-(2 * x.M.F : ℤ)) := by
  intro b
  wr_set tr := tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
    (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)
  wr_set i1 := x.Ω.idxOf (tr.2.getD 0 0)
  wr_set i2 := x.Ω.idxOf (tr.2.getLastD 0)
  wr_set cycLen := tr.1.length + (i1 + x.Ω.length - i2) % x.Ω.length
  have hPhiLe : tr.1.length ≤ x.P.verts.length := by
    simp only [tr, tracePathDet, List.length_map, List.length_range]
    exact Nat.le_trans (Nat.sub_le _ _) ((List.length_filter_le _ _).trans (by simp))
  have hModLe : (i1 + x.Ω.length - i2) % x.Ω.length ≤ x.Ω.length := by
    by_cases h0 : x.Ω.length = 0
    · have hnil : x.Ω = [] := List.eq_nil_of_length_eq_zero h0
      simp [i1, i2, hnil]
    · exact Nat.le_of_lt (Nat.mod_lt _ (by wr_omega))
  have hCycLe : cycLen ≤ 8 * S + 4 := by dsimp only [cycLen]; wr_omega
  have hBlk : lcRunChordPieceBlockSpace S =
      4 * S + (4 * S + ((4 * S + 4) + ((8 * S + 4) + (S + (2 * S + ((8 * S + 4) +
        (S + (S + (S + (S + (S + (S + 6)))))))))))) := by
    unfold lcRunChordPieceBlockSpace; wr_omega
  have hFreeEq : Assn.free base (lcRunChordPieceBlockSpace S) =
      Assn.free b.pPhi (4 * S) * Assn.free b.pNds (4 * S) * Assn.free b.pRing (4 * S + 4) *
      Assn.free b.pCyc (8 * S + 4) * Assn.free b.pOnC S * Assn.free b.pTank (2 * S) *
      Assn.free b.pCycA (8 * S + 4) * Assn.free b.pKept S * Assn.free b.pOTN S *
      Assn.free b.pNT0 S * Assn.free b.pNT1 S * Assn.free b.pNT2 S * Assn.free b.pNLab S *
      Assn.free b.pMeta 6 := by
    have hb : b.pPhi = base ∧ b.pNds = base + 4 * S ∧ b.pRing = base + 8 * S ∧
        b.pCyc = base + 12 * S + 4 ∧ b.pOnC = base + 20 * S + 8 ∧
        b.pTank = base + 21 * S + 8 ∧ b.pCycA = base + 23 * S + 8 ∧
        b.pKept = base + 31 * S + 12 ∧ b.pOTN = base + 32 * S + 12 ∧
        b.pNT0 = base + 33 * S + 12 ∧ b.pNT1 = base + 34 * S + 12 ∧
        b.pNT2 = base + 35 * S + 12 ∧ b.pNLab = base + 36 * S + 12 ∧
        b.pMeta = base + 37 * S + 12 := by
      dsimp only [b, lcRunChordPieceBufPtrs]; wr_omega
    rw [hBlk, ← hb.1, free_peel b.pPhi (4 * S),
      show b.pPhi + 4 * S = b.pNds by wr_omega, free_peel b.pNds (4 * S),
      show b.pNds + 4 * S = b.pRing by wr_omega, free_peel b.pRing (4 * S + 4),
      show b.pRing + (4 * S + 4) = b.pCyc by wr_omega, free_peel b.pCyc (8 * S + 4),
      show b.pCyc + (8 * S + 4) = b.pOnC by wr_omega, free_peel b.pOnC S,
      show b.pOnC + S = b.pTank by wr_omega, free_peel b.pTank (2 * S),
      show b.pTank + 2 * S = b.pCycA by wr_omega, free_peel b.pCycA (8 * S + 4),
      show b.pCycA + (8 * S + 4) = b.pKept by wr_omega, free_peel b.pKept S,
      show b.pKept + S = b.pOTN by wr_omega, free_peel b.pOTN S,
      show b.pOTN + S = b.pNT0 by wr_omega, free_peel b.pNT0 S,
      show b.pNT0 + S = b.pNT1 by wr_omega, free_peel b.pNT1 S,
      show b.pNT1 + S = b.pNT2 by wr_omega, free_peel b.pNT2 S,
      show b.pNT2 + S = b.pNLab by wr_omega, free_peel b.pNLab S,
      show b.pNLab + S = b.pMeta by wr_omega]
    ac_rfl
  have hTank : Assn.free b.pTank (2 * S) ≤
      (Assn.tank b.pTank (x.M.F + x.M.F + x.rTank) * $ (-(2 * x.M.F : ℤ))) * Assn.gc := by
    rw [hr, show x.M.F + x.M.F = 2 * x.M.F by wr_omega]
    have h1 := free_shrink (q := b.pTank) (n := 2 * x.M.F) (cap := 2 * S) (by wr_omega)
    rw [free_to_tank_neg b.pTank (2 * x.M.F)] at h1
    refine h1.trans_eq ?_; push_cast; ac_rfl
  rw [hFreeEq]; dsimp only [lcPieceBufOwnPre]
  have hmul := gc_absorb_r (B := Assn.free b.pMeta 6) <|
    gc_absorb (gc_absorb (gc_absorb (gc_absorb (gc_absorb (gc_absorb (gc_absorb
      (gc_absorb (gc_absorb (gc_absorb (gc_absorb (gc_absorb
        (free_shrink (q := b.pPhi) hPV) (free_shrink (q := b.pNds) hPV))
        (free_shrink (q := b.pRing) hOm)) (free_shrink (q := b.pCyc) hCycLe))
        (free_shrink (q := b.pOnC) hF)) hTank)
      (free_shrink (q := b.pCycA) hCycLe)) (free_shrink (q := b.pKept) hF))
      (free_shrink (q := b.pOTN) hF)) (free_shrink (q := b.pNT0) hF))
      (free_shrink (q := b.pNT1) hF)) (free_shrink (q := b.pNT2) hF))
      (free_shrink (q := b.pNLab) hF)
  exact (gc_absorb_l hmul).trans_eq (by dsimp only [cycLen, i1, i2, tr]; ac_rfl)

private lemma pack_ro (capFlat pRingOut pWork S : ℕ) (ro : RingOutBufPtrs)
    (hro : ro.pIdx12 = pWork + 181 * S + 87 ∧ ro.pCorners = pWork + 181 * S + 87 + 12 ∧
      ro.pOffs = pWork + 181 * S + 87 + 20 ∧ ro.pFlat = pWork + 181 * S + 87 + 33 ∧
      ro.pGlue = pWork + 181 * S + 87 + 20 * S + 33)
    (hcap : capFlat = 20 * S) :
    Assn.list pRingOut [ro.pIdx12, ro.pCorners, ro.pOffs, ro.pFlat, ro.pGlue] *
      Assn.free (pWork + 181 * S + 87) (20 * S + 37) =
      lcRingOutOwnPre capFlat pRingOut ro := by
  unfold lcRingOutOwnPre
  rw [← hro.1, show 20 * S + 37 = 12 + (8 + (13 + (20 * S + 4))) by wr_omega,
    free_peel ro.pIdx12 12,
    show ro.pIdx12 + 12 = ro.pCorners by wr_omega, free_peel ro.pCorners 8,
    show ro.pCorners + 8 = ro.pOffs by wr_omega, free_peel ro.pOffs 13,
    show ro.pOffs + 13 = ro.pFlat by wr_omega, free_peel ro.pFlat (20 * S),
    show ro.pFlat + 20 * S = ro.pGlue by wr_omega, hcap]
  ac_rfl

private lemma copy_slots_extract (u : LcRunSphereChordsInput) (pBuf : ℕ)
    (h0 : u.ls.getD ((lcRunChordsPartIdxs u.toCopy).getD 0 0) [] = u.x.paths.Ci.verts)
    (h1 : u.ls.getD ((lcRunChordsPartIdxs u.toCopy).getD 1 0) [] = u.x.paths.Ci.edges)
    (h2 : u.ls.getD ((lcRunChordsPartIdxs u.toCopy).getD 2 0) [] = u.x.paths.radXa.verts)
    (h3 : u.ls.getD ((lcRunChordsPartIdxs u.toCopy).getD 3 0) [] = u.x.paths.radXa.edges)
    (h4 : u.ls.getD ((lcRunChordsPartIdxs u.toCopy).getD 4 0) [] = u.x.paths.radYa.verts)
    (h5 : u.ls.getD ((lcRunChordsPartIdxs u.toCopy).getD 5 0) [] = u.x.paths.radYa.edges)
    (h6 : u.ls.getD ((lcRunChordsPartIdxs u.toCopy).getD 6 0) [] = u.x.paths.radXb.verts)
    (h7 : u.ls.getD ((lcRunChordsPartIdxs u.toCopy).getD 7 0) [] = u.x.paths.radXb.edges)
    (h8 : u.ls.getD ((lcRunChordsPartIdxs u.toCopy).getD 8 0) [] = u.x.paths.radYb.verts)
    (h9 : u.ls.getD ((lcRunChordsPartIdxs u.toCopy).getD 9 0) [] = u.x.paths.radYb.edges) :
    lcRunCopyCylSlots u.ls (lcRunChordsPartIdxs u.toCopy) (pBuf + 24) u.S 10 ≤
      Assn.list (pBuf + 24) u.x.paths.Ci.verts *
      Assn.list (pBuf + 24 + u.S) u.x.paths.Ci.edges *
      Assn.list (pBuf + 24 + 2 * u.S) u.x.paths.radXa.verts *
      Assn.list (pBuf + 24 + 3 * u.S) u.x.paths.radXa.edges *
      Assn.list (pBuf + 24 + 4 * u.S) u.x.paths.radYa.verts *
      Assn.list (pBuf + 24 + 5 * u.S) u.x.paths.radYa.edges *
      Assn.list (pBuf + 24 + 6 * u.S) u.x.paths.radXb.verts *
      Assn.list (pBuf + 24 + 7 * u.S) u.x.paths.radXb.edges *
      Assn.list (pBuf + 24 + 8 * u.S) u.x.paths.radYb.verts *
      Assn.list (pBuf + 24 + 9 * u.S) u.x.paths.radYb.edges * Assn.gc := by
  simp only [lcRunCopyCylSlots, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    Nat.zero_mul, Nat.add_zero, Nat.one_mul]
  rw [show Assn.emp = 1 from rfl, one_mul]
  exact gc_absorb (gc_absorb (gc_absorb (gc_absorb (gc_absorb (gc_absorb (gc_absorb (gc_absorb
    (gc_absorb
      (list_pad_drop (pBuf + 24) u.x.paths.Ci.verts u.S)
      (list_pad_drop (pBuf + 24 + u.S) u.x.paths.Ci.edges u.S))
      (list_pad_drop (pBuf + 24 + 2 * u.S) u.x.paths.radXa.verts u.S))
      (list_pad_drop (pBuf + 24 + 3 * u.S) u.x.paths.radXa.edges u.S))
      (list_pad_drop (pBuf + 24 + 4 * u.S) u.x.paths.radYa.verts u.S))
      (list_pad_drop (pBuf + 24 + 5 * u.S) u.x.paths.radYa.edges u.S))
      (list_pad_drop (pBuf + 24 + 6 * u.S) u.x.paths.radXb.verts u.S))
      (list_pad_drop (pBuf + 24 + 7 * u.S) u.x.paths.radXb.edges u.S))
      (list_pad_drop (pBuf + 24 + 8 * u.S) u.x.paths.radYb.verts u.S))
      (list_pad_drop (pBuf + 24 + 9 * u.S) u.x.paths.radYb.edges u.S)

private local instance instAffineBlock (a n : ℕ) : Affine (Assn.block a n) :=
  ⟨Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)⟩

private lemma unpack_chords_post (x : BuildChordPiecesInput) (ptrs : BuildChordPiecesPtrs)
    (pBanks pPaths pRails pMapA pMapR : ℕ) :
    let L_Ω := x.banks.Ω_g.rotate (x.banks.Ω_g.idxOf x.banks.x0)
    let a0 := L_Ω.idxOf x.banks.x1
    let b0 := L_Ω.idxOf x.banks.y1
    let Xb := [x.banks.x1] ++ x.banks.inX ++ [x.banks.xR]
    let Yb := [x.banks.y1] ++ x.banks.inY.reverse ++ [x.banks.yR]
    let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
    let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
    let Ωc := Xb ++ inG1 ++ Yb ++ inG2
    let Λ := Xb ++ x.banks.inR ++ Yb.reverse ++ x.banks.inL
    let fa := (x.banks.M_A.faceStep^[x.banks.Ω_g.idxOf x.banks.x1]
      ⟨x.banks.hole_out, x.banks.hHole⟩).1
    lcBanksOwnPost x.banks pBanks ptrs.bp *
      lcPathsOwnPost x.paths pPaths ptrs.pp *
      lcRailsOwnPost x.railA x.railB x.f_rect pRails ptrs.rp *
      lcMapAOwn x pMapA ptrs.mA *
      lcMapROwn x pMapR ptrs.mR ≤
      Assn.list ptrs.bp.pOmG x.banks.Ω_g * Assn.list ptrs.bp.pInX x.banks.inX *
      Assn.list ptrs.bp.pInY x.banks.inY * Assn.list ptrs.bp.pInR x.banks.inR *
      Assn.list ptrs.bp.pInL x.banks.inL * Assn.list ptrs.pp.pOmM x.paths.omMask *
      Assn.list ptrs.mA.pIN x.isNodeA * Assn.list ptrs.mA.pEC x.edgeCellA *
      Assn.list ptrs.mA.pCh x.chordTabA *
      Assn.list ptrs.mA.pT0 (mapT0Table x.banks.M_A.toMap) *
      Assn.list ptrs.mA.pT1 (mapT1Table x.banks.M_A.toMap) *
      Assn.list ptrs.mA.pT2 (mapT2Table x.banks.M_A.toMap) *
      Assn.list ptrs.mA.pLb (nodeMapLabEnc x.banks.M_A) *
      Assn.list ptrs.mR.pIN x.isNodeR * Assn.list ptrs.mR.pEC x.edgeCellR *
      Assn.list ptrs.mR.pCh x.chordTabR *
      Assn.list ptrs.mR.pT0 (mapT0Table x.M_R.toMap) *
      Assn.list ptrs.mR.pT1 (mapT1Table x.M_R.toMap) *
      Assn.list ptrs.mR.pT2 (mapT2Table x.M_R.toMap) *
      Assn.list ptrs.mR.pLb (nodeMapLabEnc x.M_R) *
      Assn.list ptrs.bp.pXb Xb * Assn.list ptrs.bp.pYb Yb *
      Assn.list ptrs.bp.pInG1 inG1 * Assn.list ptrs.bp.pInG2 inG2 *
      Assn.list ptrs.bp.pOmC Ωc * Assn.list ptrs.bp.pLam Λ *
      Assn.list ptrs.bp.pBMeta [fa, inG1.length, inG2.length] * Assn.gc := by
  intro L_Ω a0 b0 Xb Yb inG1 inG2 Ωc Λ fa
  have hdrop : ∀ (P Q : Assn) [Affine Q], P * Q ≤ P * Assn.gc :=
    fun _ _ _ => Assn.mul_le_mul_gc Affine.noDebt
  have hB : lcBanksOwnPost x.banks pBanks ptrs.bp ≤
      (Assn.list ptrs.bp.pOmG x.banks.Ω_g * Assn.list ptrs.bp.pInX x.banks.inX *
       Assn.list ptrs.bp.pInY x.banks.inY * Assn.list ptrs.bp.pInR x.banks.inR *
       Assn.list ptrs.bp.pInL x.banks.inL *
       Assn.list ptrs.bp.pXb Xb * Assn.list ptrs.bp.pYb Yb *
       Assn.list ptrs.bp.pInG1 inG1 * Assn.list ptrs.bp.pInG2 inG2 *
       Assn.list ptrs.bp.pOmC Ωc * Assn.list ptrs.bp.pLam Λ *
       Assn.list ptrs.bp.pBMeta [fa, inG1.length, inG2.length]) * Assn.gc := by
    dsimp only [lcBanksOwnPost, lcBanksRing4Post, lcBanksRestPost]
    refine (by dsimp only [L_Ω, a0, b0, Xb, Yb, inG1, inG2, Ωc, Λ, fa]; ac_rfl :
      _ = _ * (Assn.list pBanks (banksDescList x.banks ptrs.bp) *
      Assn.list ptrs.bp.pLOm L_Ω *
      Assn.free (ptrs.bp.pInG1 + inG1.length) (x.banks.Ω_g.length - inG1.length) *
      Assn.free (ptrs.bp.pInG2 + inG2.length) (x.banks.Ω_g.length - inG2.length))).trans_le
      (hdrop _ _)
  have hP : lcPathsOwnPost x.paths pPaths ptrs.pp ≤ Assn.list ptrs.pp.pOmM x.paths.omMask * Assn.gc := by
    dsimp only [lcPathsOwnPost, lcPathsW1W2Post, lcPathsRestPost]
    refine (by ac_rfl : _ = Assn.list ptrs.pp.pOmM x.paths.omMask *
      (Assn.list pPaths (pathsDescList x.paths ptrs.pp) *
       Assn.list ptrs.pp.pW1V _ * Assn.list ptrs.pp.pW1E _ *
       Assn.list ptrs.pp.pW2V _ * Assn.list ptrs.pp.pW2E _ *
       Assn.list ptrs.pp.pPLen _ *
       Assn.list ptrs.pp.pCiV _ * Assn.list ptrs.pp.pCiE _ *
       Assn.list ptrs.pp.pRXaV _ * Assn.list ptrs.pp.pRXaE _ *
       Assn.list ptrs.pp.pRYaV _ * Assn.list ptrs.pp.pRYaE _ *
       Assn.list ptrs.pp.pRXbV _ * Assn.list ptrs.pp.pRXbE _ *
       Assn.list ptrs.pp.pRYbV _ * Assn.list ptrs.pp.pRYbE _ *
       Assn.list ptrs.pp.pRingM _ *
       Assn.list ptrs.pp.pArcGV _ * Assn.block _ _ *
       Assn.list ptrs.pp.pArcGE _ * Assn.block _ _ *
       Assn.list ptrs.pp.pArcWV _ * Assn.block _ _ *
       Assn.list ptrs.pp.pArcWE _ * Assn.block _ _ *
       Assn.free _ _ * Assn.free _ _ * Assn.free _ _ * Assn.free _ _)).trans_le (hdrop _ _)
  have hRl : lcRailsOwnPost x.railA x.railB x.f_rect pRails ptrs.rp ≤ 1 * Assn.gc := by
    unfold lcRailsOwnPost
    rw [one_mul]; exact Affine.noDebt
  have hMA : lcMapAOwn x pMapA ptrs.mA ≤
      (Assn.list ptrs.mA.pIN x.isNodeA * Assn.list ptrs.mA.pEC x.edgeCellA *
       Assn.list ptrs.mA.pCh x.chordTabA *
       Assn.list ptrs.mA.pT0 (mapT0Table x.banks.M_A.toMap) *
       Assn.list ptrs.mA.pT1 (mapT1Table x.banks.M_A.toMap) *
       Assn.list ptrs.mA.pT2 (mapT2Table x.banks.M_A.toMap) *
       Assn.list ptrs.mA.pLb (nodeMapLabEnc x.banks.M_A)) * Assn.gc := by
    unfold lcMapAOwn lcMapAT01Own lcMapARestOwn
    refine (by ac_rfl : _ = _ * Assn.list pMapA [ptrs.mA.pIN, ptrs.mA.pEC, ptrs.mA.pCh,
      ptrs.mA.pT0, ptrs.mA.pT1, ptrs.mA.pT2, ptrs.mA.pLb, x.banks.M_A.F]).trans_le (hdrop _ _)
  have hMR : lcMapROwn x pMapR ptrs.mR ≤
      (Assn.list ptrs.mR.pIN x.isNodeR * Assn.list ptrs.mR.pEC x.edgeCellR *
       Assn.list ptrs.mR.pCh x.chordTabR *
       Assn.list ptrs.mR.pT0 (mapT0Table x.M_R.toMap) *
       Assn.list ptrs.mR.pT1 (mapT1Table x.M_R.toMap) *
       Assn.list ptrs.mR.pT2 (mapT2Table x.M_R.toMap) *
       Assn.list ptrs.mR.pLb (nodeMapLabEnc x.M_R)) * Assn.gc := by
    unfold lcMapROwn
    refine (by ac_rfl : _ = _ * Assn.list pMapR [ptrs.mR.pIN, ptrs.mR.pEC, ptrs.mR.pCh,
      ptrs.mR.pT0, ptrs.mR.pT1, ptrs.mR.pT2, ptrs.mR.pLb, x.M_R.F]).trans_le (hdrop _ _)
  exact (gc_absorb (gc_absorb (gc_absorb (gc_absorb hB hP) hRl) hMA) hMR).trans_eq
    (by simp only [mul_one]; ac_rfl)

set_option maxHeartbeats 1200000 in
public theorem lcRunSphereChords_meets {w : ℕ} {p : Program}
    {fn copySlicesP descAP descBP buildChordsP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereChords copySlicesP descAP descBP buildChordsP))
    (hCp : Meets w p copySlicesP ((lcRunSphereChordsCopySpec w).withCost fun x _ =>
      lcRunSphereChordsCopyCost x.S))
    (hDA : Meets w p descAP ((lcRunSphereChordsDescASpec w).withCost fun _ _ =>
      lcRunSphereChordsDescACost))
    (hDB : Meets w p descBP ((lcRunSphereChordsDescBSpec w).withCost fun _ _ =>
      lcRunSphereChordsDescBCost))
    (hBC : Meets w p buildChordsP ((lcBuildChordPiecesSpec w).withCost fun x _ =>
      lcBuildChordPiecesCost x.1)) :
    Meets w p fn ((lcRunSphereChordsSpec w).withCost fun u _ => lcRunSphereChordsCost u) := by
  sep_enter u with hPre
  dsimp only [lcRunSphereChordsCost]
  rcases hPre with ⟨hn10, hSelL, hRlL, hnG, hrW1, hrS1, hrW2, hrS2,
    hcW1V, hcW1E, hcW2V, hcW2E, hcFl,
    hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hRA, hRB,
    hParts, hRAv, hRAe, hRBv, hRBe, hnGS, hOmS, hInXS, hInYS, hInRS, hInLS, hMAS, hMRS,
    hCrL, hRcL, hRfL,
    hCr0, hCr26, hCr27, hCr32, hCr33,
    hRc2, hRc3, hRc18, hRc19, hRc20, hRc21, hRc25, hRc30, hRc31, hRc32, hRc33,
    hRc34, hRc35, hRc36, hRc37,
    hRf0, hRf1, hRf2, hRf3, hRf6, hRf7, hRf8, hRf9, hRf10, hRf13, hRf14, hRf15,
    hpCyl, hpCr, hpRc, hpRf, hpPrep, hpSel, hpRlS, hpBuf, h8n, hw181, hBCPVal⟩
  dsimp only [lcRunSphereChordsSpace, lcRunSphereChordsCopySpace, lcRunChordsWorkSpace] at hpBuf
  have gCr : ∀ i (hi : i < u.dCrop.length), u.dCrop[i]! = u.dCrop[i] := fun i hi => getElem!_pos _ i hi
  have gRc : ∀ i (hi : i < u.dRect.length), u.dRect[i]! = u.dRect[i] := fun i hi => getElem!_pos _ i hi
  have hCr26' : u.dCrop[26]'(by wr_omega) = u.g := by rw [← gCr 26 (by wr_omega)]; exact hCr26
  have hRc2' : u.dRect[2]'(by wr_omega) = pSelAll := by rw [← gRc 2 (by wr_omega)]; exact hRc2
  have hRc3' : u.dRect[3]'(by wr_omega) = pRailsS := by rw [← gRc 3 (by wr_omega)]; exact hRc3
  unfold lcRunSphereChordsRO
  sep_apply (show Assn.free pBuf (lcRunSphereChordsSpace u.S) =
      Assn.free pBuf (lcRunSphereChordsCopySpace u.S) *
      Assn.free (pBuf + 24 + 14 * u.S) 51 *
      Assn.free (pBuf + 24 + 14 * u.S + 51) 86 *
      Assn.free (pBuf + 24 + 14 * u.S + 137) (lcRunChordsWorkSpace u.S) by
    unfold lcRunSphereChordsSpace lcRunSphereChordsCopySpace
    rw [show 24 + 14 * u.S + 137 + lcRunChordsWorkSpace u.S =
        (24 + 14 * u.S) + (51 + (86 + lcRunChordsWorkSpace u.S)) by wr_omega,
      free_peel pBuf (24 + 14 * u.S),
      show pBuf + (24 + 14 * u.S) = pBuf + 24 + 14 * u.S by wr_omega,
      free_peel (pBuf + 24 + 14 * u.S) 51,
      free_peel (pBuf + 24 + 14 * u.S + 51) 86,
      show pBuf + 24 + 14 * u.S + 51 + 86 = pBuf + 24 + 14 * u.S + 137 by wr_omega]
    ac_rfl)
  -- Read g, pSelAll, pRailsS and compute buffer addresses
  sep_step; rw [hCr26'] at hg; subst g
  sep_step; rw [hRc2'] at hpSelAll_1; subst pSelAll_1
  sep_step; rw [hRc3'] at hpRailsS_1; subst pRailsS_1
  sep_step; subst pRailOffs
  sep_step
  sep_step; subst pDescBuf
  sep_step; subst pWork
  have hpCpBuf : pBuf + lcRunSphereChordsCopySpace u.S < 2 ^ w := by
    unfold lcRunSphereChordsCopySpace; wr_omega
  have hpWkBuf : pBuf + 24 + 14 * u.S + 137 + lcRunChordsWorkSpace u.S < 2 ^ w := by
    unfold lcRunChordsWorkSpace; wr_omega
  have hRAv' : (u.rails_S.getD (2 + (3 * u.n + 2)) ⟨[], []⟩).verts.length ≤ u.S := by
    rw [hRA]; exact hRAv
  have hRAe' : (u.rails_S.getD (2 + (3 * u.n + 2)) ⟨[], []⟩).edges.length ≤ u.S := by
    rw [hRA]; exact hRAe
  have hRBv' : (u.rails_S.getD (8 * u.n - 3 - (3 * u.n + 2)) ⟨[], []⟩).verts.length ≤ u.S := by
    rw [hRB]; exact hRBv
  have hRBe' : (u.rails_S.getD (8 * u.n - 3 - (3 * u.n + 2)) ⟨[], []⟩).edges.length ≤ u.S := by
    rw [hRB]; exact hRBe
  -- Call 1: lcRunSphereChordsCopy
  sep_step from u.toCopy
  wr_set copyMeta := lcRunChordsCopyMeta u.toCopy
  have hCmL : copyMeta.length = 24 := by
    simp [copyMeta, lcRunChordsCopyMeta, lcRunChordsPartIdxs]
  have hCm10 : copyMeta[10]! = u.x.paths.Ci.verts.length := by
    simp [copyMeta, lcRunChordsCopyMeta, lcRunChordsPartIdxs, ← hS0]
  have hCm12 : copyMeta[12]! = u.x.paths.radXa.verts.length := by
    simp [copyMeta, lcRunChordsCopyMeta, lcRunChordsPartIdxs, ← hS2]
  have hCm14 : copyMeta[14]! = u.x.paths.radYa.verts.length := by
    simp [copyMeta, lcRunChordsCopyMeta, lcRunChordsPartIdxs, ← hS4]
  have hCm16 : copyMeta[16]! = u.x.paths.radXb.verts.length := by
    simp [copyMeta, lcRunChordsCopyMeta, lcRunChordsPartIdxs, ← hS6]
  have hCm18 : copyMeta[18]! = u.x.paths.radYb.verts.length := by
    simp [copyMeta, lcRunChordsCopyMeta, lcRunChordsPartIdxs, ← hS8]
  have hCm22 : copyMeta[22]! = u.x.railA.verts.length := by
    simp [copyMeta, lcRunChordsCopyMeta, lcRunChordsPartIdxs, ← hRA]
  have hCm23 : copyMeta[23]! = u.x.railB.verts.length := by
    simp [copyMeta, lcRunChordsCopyMeta, lcRunChordsPartIdxs, ← hRB]
  unfold lcRunSphereChordsCopyOut
  -- Call 2: lcRunSphereChordsDescA
  sep_step from (⟨u.x.banks, u.x.paths, u.dCrop, u.dRect, copyMeta, u.nG, u.S,
    pOmG, pInX, pInY, pInR, pInL⟩ : LcRunChordsDescAInput)
  -- Call 3: lcRunSphereChordsDescB
  sep_step from (⟨u.x.railA, u.x.railB, u.x.banks.M_A.F, u.x.M_R.F, u.x.f_rect,
    u.dRect, u.dRef, copyMeta, u.nG, u.mG, u.S,
    pAT0, pAT1, pAT2, pALb, pChA, pRT0, pRT1, pRT2, pRLb, pChR⟩ : LcRunChordsDescBInput)
  have hPin := And.intro hCr0 (And.intro hRc2 (And.intro hRc3 (And.intro hRc18
    (And.intro hRc19 (And.intro hRc20 (And.intro hRc21 (And.intro hRf0
    (And.intro hRf1 (And.intro hRf2 (And.intro hRf3 (And.intro hRf6
    (And.intro hRf7 (And.intro hRf8 (And.intro hRf9 (And.intro hRf10 hRf13)))))))))))))))
  clear hCrL hRcL hRfL hCr0 hCr26 hCr27 hCr32 hCr33
    hRc2 hRc3 hRc18 hRc19 hRc20 hRc21 hRc25 hRc30 hRc31 hRc32 hRc33
    hRc34 hRc35 hRc36 hRc37
    hRf0 hRf1 hRf2 hRf3 hRf6 hRf7 hRf8 hRf9 hRf10 hRf13 hRf14 hRf15
    hCmL hCm10 hCm12 hCm14 hCm16 hCm18 hCm22 hCm23 gCr gRc hCr26' hRc2' hRc3'
    hpCyl hpCr hpRc hpRf hpPrep hpSel hpRlS hpBuf h8n hw181 hSelL hRlL hn10
  -- Pack the 10 `lc*OwnPre` bundles for Call 4 (`lcBuildChordPieces`)
  unfold lcRunChordsDescBOut
  wr_set pDB := pBuf + 24 + 14 * u.S
  wr_set pWk := pDB + 137
  wr_set ptrs := lcRunChordsBuildPtrs
    pOmG pInX pInY pInR pInL pAT0 pAT1 pAT2 pALb pChA pRT0 pRT1 pRT2 pRLb pChR
    pPrepBuf pBuf pWk u.nG u.mG u.S
  have hPaVal : lcPathsValid w u.x.paths (pDB + 24) ptrs.pp := hBCPVal.2.1
  have hW12 :
      let dA := twoPiecesADerived (buildChordPiecesTwoA u.x)
      dA.2.2.2.2.1.P.verts.length ≤ 4 * u.S ∧ dA.2.2.2.2.2.P.verts.length ≤ 4 * u.S := by
    rcases hPaVal with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hw1v, _, hw2v, _, _⟩
    exact ⟨hcW1V ▸ hw1v, hcW2V ▸ hw2v⟩
  have hOmC_len : (twoPiecesADerived (buildChordPiecesTwoA u.x)).2.2.2.2.1.Ω.length ≤ 4 * u.S + 4 := by
    have hBkVal := hBCPVal.1
    have hG1 := lcBanks_inG1_len_le u.x.banks
    have hG2 := lcBanks_inG2_len_le u.x.banks hBkVal.1 hBkVal.2.1
    show (([u.x.banks.x1] ++ u.x.banks.inX ++ [u.x.banks.xR]) ++ _ ++
      ([u.x.banks.y1] ++ u.x.banks.inY.reverse ++ [u.x.banks.yR]) ++ _).length ≤ 4 * u.S + 4
    simp only [List.length_append, List.length_reverse, List.length_singleton] at hG1 hG2 ⊢
    wr_omega
  have hLamLen : (twoPiecesRDerived (buildChordPiecesTwoR u.x)).2.1.Ω.length ≤ 4 * u.S + 4 := by
    show (([u.x.banks.x1] ++ u.x.banks.inX ++ [u.x.banks.xR]) ++ u.x.banks.inR ++
      ([u.x.banks.y1] ++ u.x.banks.inY.reverse ++ [u.x.banks.yR]).reverse ++ u.x.banks.inL).length ≤
      4 * u.S + 4
    simp only [List.length_append, List.length_reverse, List.length_singleton]; wr_omega
  have hS2V : (twoPiecesRDerived (buildChordPiecesTwoR u.x)).2.2.P.verts.length ≤ 4 * u.S := by
    show u.x.railB.reverse.verts.length ≤ 4 * u.S
    simp only [Path.reverse, List.length_reverse]; wr_omega
  -- Box untouched RO atoms during Call 4
  sep_apply (lcSepBox_eq (Assn.list pCyl (encParts u.ls) *
    Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect * Assn.list pRefDesc u.dRef *
    Assn.list pSelAll u.selAll * Assn.list pRailsS (Transaction.mk u.rails_S).encode *
    Assn.list (pPrepBuf + 3 * u.nG + 2 * u.mG) (lcRunTxPathOffs u.rails_S))).symm
  sep_apply copy_slots_extract u pBuf hS0 hS1 hS2 hS3 hS4 hS5 hS6 hS7 hS8 hS9
  sep_apply (show Assn.list (pBuf + 24 + 10 * u.S)
      ((u.rails_S.getD (2 + (3 * u.n + 2)) ⟨[], []⟩).verts ++ _) ≤
      Assn.list (pBuf + 24 + 10 * u.S) u.x.railA.verts * Assn.gc by
    rw [hRA]; exact list_pad_drop _ _ _)
  sep_apply (show Assn.list (pBuf + 24 + 11 * u.S)
      ((u.rails_S.getD (2 + (3 * u.n + 2)) ⟨[], []⟩).edges ++ _) ≤
      Assn.list (pBuf + 24 + 11 * u.S) u.x.railA.edges * Assn.gc by
    rw [hRA]; exact list_pad_drop _ _ _)
  sep_apply (show Assn.list (pBuf + 24 + 12 * u.S)
      ((u.rails_S.getD (8 * u.n - 3 - (3 * u.n + 2)) ⟨[], []⟩).verts ++ _) ≤
      Assn.list (pBuf + 24 + 12 * u.S) u.x.railB.verts * Assn.gc by
    rw [hRB]; exact list_pad_drop _ _ _)
  sep_apply (show Assn.list (pBuf + 24 + 13 * u.S)
      ((u.rails_S.getD (8 * u.n - 3 - (3 * u.n + 2)) ⟨[], []⟩).edges ++ _) ≤
      Assn.list (pBuf + 24 + 13 * u.S) u.x.railB.edges * Assn.gc by
    rw [hRB]; exact list_pad_drop _ _ _)
  sep_apply peel_work_8 pWk u.S
  have hPB := pack_banks u.x.banks pDB pWk u.S ptrs.bp
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hOmS hInXS hInYS hInRS hInLS
  conv_lhs at hPB => dsimp only [ptrs, lcRunChordsBuildPtrs]
  sep_apply hPB
  have hPP := pack_paths u.x.paths (pDB + 24) pWk u.S ptrs.pp
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨hcW1V, hcW1E, hcW2V, hcW2E⟩ (hnG ▸ hnGS)
    (hS0 ▸ (hParts _ (by simp [lcRunChordsPartIdxs])).2)
  conv_lhs at hPP => dsimp only [ptrs, lcRunChordsBuildPtrs]
  sep_apply hPP
  have hPR := pack_rails u.x.railA u.x.railB u.x.f_rect (pDB + 51) pWk u.S ptrs.rp
    ⟨rfl, rfl⟩ hRBv hRBe
  conv_lhs at hPR => dsimp only [ptrs, lcRunChordsBuildPtrs]
  sep_apply hPR
  have hPMA : Assn.list (pDB + 60)
      [ptrs.mA.pIN, ptrs.mA.pEC, ptrs.mA.pCh, ptrs.mA.pT0, ptrs.mA.pT1, ptrs.mA.pT2, ptrs.mA.pLb,
        u.x.banks.M_A.F] *
      Assn.list ptrs.mA.pIN u.x.isNodeA * Assn.list ptrs.mA.pEC u.x.edgeCellA *
      Assn.list ptrs.mA.pCh u.x.chordTabA *
      Assn.list ptrs.mA.pT0 (mapT0Table u.x.banks.M_A.toMap) *
      Assn.list ptrs.mA.pT1 (mapT1Table u.x.banks.M_A.toMap) *
      Assn.list ptrs.mA.pT2 (mapT2Table u.x.banks.M_A.toMap) *
      Assn.list ptrs.mA.pLb (nodeMapLabEnc u.x.banks.M_A) =
      lcMapAOwn u.x (pDB + 60) ptrs.mA := by
    unfold lcMapAOwn lcMapAT01Own lcMapARestOwn; ac_rfl
  conv_lhs at hPMA => dsimp only [ptrs, lcRunChordsBuildPtrs]
  sep_apply hPMA
  have hPMR : Assn.list (pDB + 68)
      [ptrs.mR.pIN, ptrs.mR.pEC, ptrs.mR.pCh, ptrs.mR.pT0, ptrs.mR.pT1, ptrs.mR.pT2, ptrs.mR.pLb,
        u.x.M_R.F] *
      Assn.list ptrs.mR.pIN u.x.isNodeR * Assn.list ptrs.mR.pEC u.x.edgeCellR *
      Assn.list ptrs.mR.pCh u.x.chordTabR *
      Assn.list ptrs.mR.pT0 (mapT0Table u.x.M_R.toMap) *
      Assn.list ptrs.mR.pT1 (mapT1Table u.x.M_R.toMap) *
      Assn.list ptrs.mR.pT2 (mapT2Table u.x.M_R.toMap) *
      Assn.list ptrs.mR.pLb (nodeMapLabEnc u.x.M_R) =
      lcMapROwn u.x (pDB + 68) ptrs.mR := by
    unfold lcMapROwn; ac_rfl
  conv_lhs at hPMR => dsimp only [ptrs, lcRunChordsBuildPtrs]
  sep_apply hPMR
  sep_apply pack_piece (twoPiecesADerived (buildChordPiecesTwoA u.x)).2.2.2.2.1
    (pDB + 76) (pWk + 33 * u.S + 15) u.S hrW1 hW12.1 hOmC_len hMAS
  sep_apply pack_piece (twoPiecesRDerived (buildChordPiecesTwoR u.x)).2.1
    (pDB + 90) (pWk + 33 * u.S + 15 + lcRunChordPieceBlockSpace u.S) u.S
    hrS1 (by show u.x.railA.verts.length ≤ 4 * u.S; wr_omega) hLamLen hMRS
  sep_apply pack_piece (twoPiecesADerived (buildChordPiecesTwoA u.x)).2.2.2.2.2
    (pDB + 104) (pWk + 33 * u.S + 15 + 2 * lcRunChordPieceBlockSpace u.S) u.S
    hrW2 hW12.2 hOmC_len hMAS
  sep_apply pack_piece (twoPiecesRDerived (buildChordPiecesTwoR u.x)).2.2
    (pDB + 118) (pWk + 33 * u.S + 15 + 3 * lcRunChordPieceBlockSpace u.S) u.S
    hrS2 hS2V hLamLen hMRS
  have hPRO := pack_ro u.x.capFlat (pDB + 132) pWk u.S ptrs.ro ⟨rfl, rfl, rfl, rfl, rfl⟩ hcFl
  conv_lhs at hPRO => dsimp only [ptrs, lcRunChordsBuildPtrs]
  sep_apply hPRO
  clear hPB hPP hPR hPMA hPMR hPRO
    hS0 hS1 hS2 hS3 hS4 hS5 hS6 hS7 hS8 hS9 hRA hRB hParts hRAv hRAe hRBv hRBe
    hnG hnGS hOmS hInXS hInYS hInRS hInLS hrW1 hrS1 hrW2 hrS2 hcW1V hcW1E hcW2V hcW2E hcFl
    hPaVal hW12 hOmC_len hLamLen hS2V
  -- Call 4: lcBuildChordPieces (only 10 packed pre atoms + 1 box!)
  sep_step from (u.x, ptrs)
  -- Unpack post bundles, unbox RO atoms, and pack `lcRunSphereChordsRO * lcRunSphereChordsOut`
  have hUP := unpack_chords_post u.x ptrs pDB (pDB + 24) (pDB + 51) (pDB + 60) (pDB + 68)
  dsimp only at hUP
  conv_rhs at hUP => dsimp only [ptrs, lcRunChordsBuildPtrs]
  sep_apply hUP
  sep_apply lcSepBox_eq (Assn.list pCyl (encParts u.ls) *
    Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect * Assn.list pRefDesc u.dRef *
    Assn.list pSelAll u.selAll * Assn.list pRailsS (Transaction.mk u.rails_S).encode *
    Assn.list (pPrepBuf + 3 * u.nG + 2 * u.mG) (lcRunTxPathOffs u.rails_S))
  sep_apply (show Assn.list pCyl (encParts u.ls) *
      Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect * Assn.list pRefDesc u.dRef *
      Assn.list pOmG u.x.banks.Ω_g * Assn.list pInX u.x.banks.inX * Assn.list pInY u.x.banks.inY *
      Assn.list pInR u.x.banks.inR * Assn.list pInL u.x.banks.inL *
      Assn.list pSelAll u.selAll * Assn.list pRailsS (Transaction.mk u.rails_S).encode *
      Assn.list pPrepBuf u.x.paths.omMask *
      Assn.list (pPrepBuf + u.nG) u.x.isNodeA *
      Assn.list (pPrepBuf + 2 * u.nG) u.x.edgeCellA *
      Assn.list (pPrepBuf + 2 * u.nG + u.mG) u.x.isNodeR *
      Assn.list (pPrepBuf + 3 * u.nG + u.mG) u.x.edgeCellR *
      Assn.list (pPrepBuf + 3 * u.nG + 2 * u.mG) (lcRunTxPathOffs u.rails_S) *
      Assn.list pChA u.x.chordTabA *
      Assn.list pAT0 (mapT0Table u.x.banks.M_A.toMap) *
      Assn.list pAT1 (mapT1Table u.x.banks.M_A.toMap) *
      Assn.list pAT2 (mapT2Table u.x.banks.M_A.toMap) *
      Assn.list pALb (nodeMapLabEnc u.x.banks.M_A) *
      Assn.list pChR u.x.chordTabR *
      Assn.list pRT0 (mapT0Table u.x.M_R.toMap) *
      Assn.list pRT1 (mapT1Table u.x.M_R.toMap) *
      Assn.list pRT2 (mapT2Table u.x.M_R.toMap) *
      Assn.list pRLb (nodeMapLabEnc u.x.M_R) =
      lcRunSphereChordsRO u pCyl pCropDesc pRectDesc pRefDesc pPrepBuf
        pOmG pInX pInY pInR pInL pSelAll pRailsS
        pAT0 pAT1 pAT2 pALb pChA pRT0 pRT1 pRT2 pRLb pChR from rfl)
  have hPOut :
      (let L_Ω := u.x.banks.Ω_g.rotate (u.x.banks.Ω_g.idxOf u.x.banks.x0)
       let a0 := L_Ω.idxOf u.x.banks.x1
       let b0 := L_Ω.idxOf u.x.banks.y1
       let Xb := [u.x.banks.x1] ++ u.x.banks.inX ++ [u.x.banks.xR]
       let Yb := [u.x.banks.y1] ++ u.x.banks.inY.reverse ++ [u.x.banks.yR]
       let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
       let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
       let Ωc := Xb ++ inG1 ++ Yb ++ inG2
       let Λ := Xb ++ u.x.banks.inR ++ Yb.reverse ++ u.x.banks.inL
       let fa := (u.x.banks.M_A.faceStep^[u.x.banks.Ω_g.idxOf u.x.banks.x1]
         ⟨u.x.banks.hole_out, u.x.banks.hHole⟩).1
       Assn.list ptrs.bp.pXb Xb * Assn.list ptrs.bp.pYb Yb *
       Assn.list ptrs.bp.pInG1 inG1 * Assn.list ptrs.bp.pInG2 inG2 *
       Assn.list ptrs.bp.pOmC Ωc * Assn.list ptrs.bp.pLam Λ *
       Assn.list ptrs.bp.pBMeta [fa, inG1.length, inG2.length] *
       lcPieceBufOwnPost (twoPiecesADerived (buildChordPiecesTwoA u.x)).2.2.2.2.1 (pDB + 76) ptrs.bW1 *
       lcPieceBufOwnPost (twoPiecesRDerived (buildChordPiecesTwoR u.x)).2.1 (pDB + 90) ptrs.bS1 *
       lcPieceBufOwnPost (twoPiecesADerived (buildChordPiecesTwoA u.x)).2.2.2.2.2 (pDB + 104) ptrs.bW2 *
       lcPieceBufOwnPost (twoPiecesRDerived (buildChordPiecesTwoR u.x)).2.2 (pDB + 118) ptrs.bS2 *
       lcRingOutOwnPost u.x (pDB + 132) ptrs.ro) =
      lcRunSphereChordsOut u ptrs pDB := rfl
  conv_lhs at hPOut => dsimp only [ptrs, lcRunChordsBuildPtrs]
  sep_apply hPOut
  have hMF1 : (twoPiecesADerived (buildChordPiecesTwoA u.x)).2.2.2.2.1.M.F = u.x.banks.M_A.F := rfl
  have hMF2 : (twoPiecesRDerived (buildChordPiecesTwoR u.x)).2.1.M.F = u.x.M_R.F := rfl
  have hMF3 : (twoPiecesADerived (buildChordPiecesTwoA u.x)).2.2.2.2.2.M.F = u.x.banks.M_A.F := rfl
  have hMF4 : (twoPiecesRDerived (buildChordPiecesTwoR u.x)).2.2.M.F = u.x.M_R.F := rfl
  rcases hPin with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  sep_step

end MinorDecomp
