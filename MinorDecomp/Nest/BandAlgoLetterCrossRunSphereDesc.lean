/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereSpecs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) 75-Word Descriptor Writer (`BandAlgoLetterCrossRunSphereDesc`)

Verifies `lcRunSphereWriteDescA`, `lcRunSphereWriteDescB`, and `lcRunSphereWriteDesc`
(specified in `MinorDecomp/Nest/BandAlgoLetterCrossRunSphereSpecs.lean`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Proofs of `lcRunSphereWriteDescA_meets`, `B_meets`, and `lcRunSphereWriteDesc_meets` -/

private lemma desc_set5_eq (P : List ℕ) (hP : P.length = 70) (a b c d e : ℕ) :
    (((((P ++ List.replicate 5 0).set 70 a).set 71 b).set 72 c).set 73 d).set 74 e =
      P ++ [a, b, c, d, e] := by
  have h5 : List.replicate 5 0 = [0, 0, 0, 0, 0] := rfl
  rw [h5]
  simp only [List.set_append, hP, show ¬(70 < 70) by wr_omega, show ¬(71 < 70) by wr_omega,
    show ¬(72 < 70) by wr_omega, show ¬(73 < 70) by wr_omega, show ¬(74 < 70) by wr_omega,
    ite_false, show 70 - 70 = 0 by wr_omega, show 71 - 70 = 1 by wr_omega, show 72 - 70 = 2 by wr_omega,
    show 73 - 70 = 3 by wr_omega, show 74 - 70 = 4 by wr_omega, List.set_cons_zero, List.set_cons_succ]

private lemma desc_ptr_bounds {w hp n nG mG S : ℕ}
    (hSp : hp + lcRunSphereTotalSpace n nG mG S < 2 ^ w) :
    let pWork := lcRunSphWorkPtr hp n nG mG S
    let pMapBuf := lcRunSphMapPtr hp n nG mG S
    let pPasteBuf := pMapBuf + lcRunMapPasteOff S
    let pCellsBuf := pMapBuf + lcRunMapCellsOff S
    let pLvlBuf := lcRunSphLvlPtr hp n nG mG S
    let L := 3 * n + 2
    hp + 75 < 2 ^ w ∧
    pWork + 181 * S + 87 < 2 ^ w ∧
    pPasteBuf + 2692 * S + 1566 < 2 ^ w ∧
    pCellsBuf + 82 * S + 7 < 2 ^ w ∧
    pLvlBuf + (278 * S + 172 + 2 * nG + 24 * (L * S) + 3 * L + 3 + L * nG + 2 * (L * mG) + nG + mG) < 2 ^ w := by
  dsimp only [lcRunSphereTotalSpace, lcRunSphereChordsSpace, lcRunSphereChordsCopySpace,
    lcRunChordsWorkSpace, lcRunChordPieceBlockSpace, lcRunSphereMapSpace, lcRunSphereLevelsSpace,
    lcRunSphWorkPtr, lcRunSphMapPtr, lcRunSphLvlPtr, lcRunSphChordsPtr,
    lcRunMapPasteOff, lcRunMapCellsOff] at hSp ⊢
  rw [Nat.mul_assoc 24 (3 * n + 2) S, Nat.mul_assoc 2 (3 * n + 2) mG] at hSp
  wr_omega

private lemma descB_ro_unfold (u : LcRunSphereDescBInput) (pRectDesc : ℕ) :
    lcRunSphereDescBRO u pRectDesc =
      let pWork := lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S
      let pM0 := pWork + 33 * u.S + 15 + 37 * u.S + 12
      let blk := 37 * u.S + 18
      let pMapBuf := lcRunSphMapPtr u.hp u.n u.nG u.mG u.S
      let pPasteBuf := pMapBuf + lcRunMapPasteOff u.S
      let pCellsBuf := pMapBuf + lcRunMapCellsOff u.S
      let pLvlBuf := lcRunSphLvlPtr u.hp u.n u.nG u.mG u.S
      Assn.list pRectDesc u.dRect *
      Assn.list (pWork + 10 * u.S + 8) [u.fa, u.lenInG1, u.lenInG2] *
      Assn.list pM0 u.meta0 *
      Assn.list (pM0 + blk) u.meta1 *
      Assn.list (pM0 + blk + blk) u.meta2 *
      Assn.list (pM0 + blk + blk + blk) u.meta3 *
      Assn.list (pPasteBuf + 9) [u.fSph, u.fOpen, u.fOut] *
      Assn.list pCellsBuf [u.kc, u.tp, u.tv, u.te] *
      Assn.list (pLvlBuf + 8) [u.dvTot, u.deTot, u.gamTot] := by
  unfold lcRunSphereDescBRO lcRunChordPieceBlockSpace lcRunPasteMetaOff
  simp only [show ∀ a b : ℕ, a + 2 * b = a + b + b by intros; wr_omega,
    show ∀ a b : ℕ, a + 3 * b = a + b + b + b by intros; wr_omega]

private lemma descA_words_eq (u : LcRunSphereDescAInput) :
    let pWork := lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S
    let pMapBuf := lcRunSphMapPtr u.hp u.n u.nG u.mG u.S
    let pPasteBuf := pMapBuf + lcRunMapPasteOff u.S
    let pCellsBuf := pMapBuf + lcRunMapCellsOff u.S
    let pLvlBuf := lcRunSphLvlPtr u.hp u.n u.nG u.mG u.S
    let pB0 := pWork + 33 * u.S + 15
    let blk := 37 * u.S + 18
    let pB1 := pB0 + blk
    let pB2 := pB1 + blk
    let pB3 := pB2 + blk
    let tabCap := 84 * u.S + 48
    let pSphT0 := pPasteBuf + 4 * u.S + 18
    let pSphT1 := pSphT0 + tabCap
    let pSphT2 := pSphT1 + tabCap
    let pSphLb := pSphT2 + tabCap
    let L := 3 * u.n + 2
    let pDVFlat := pLvlBuf + 278 * u.S + 172 + 2 * u.nG
    let pDVOffs := pDVFlat + 8 * (L * u.S)
    let pDEFlat := pDVOffs + L + 1
    let pDEOffs := pDEFlat + 8 * (L * u.S)
    let pGamFlat := pDEOffs + L + 1
    let pGamOffs := pGamFlat + 8 * (L * u.S)
    let pInVAll := pGamOffs + L + 1
    let pInEAll := pInVAll + L * u.nG
    let pCoreEAll := pInEAll + L * u.mG
    ([] ++ [pWork + u.S, pWork + 2 * u.S + 2, pWork + 3 * u.S + 4, pWork + 4 * u.S + 4,
            pWork + 5 * u.S + 4, pWork + 6 * u.S + 4, pB0, pB0 + 4 * u.S, pB1, pB1 + 4 * u.S] ++
           [pB2, pB2 + 4 * u.S, pB3, pB3 + 4 * u.S, pSphT0, pSphT1, pSphT2, pSphLb,
            pCellsBuf + 4, pCellsBuf + u.S + 4] ++
           [pCellsBuf + 2 * u.S + 4, pCellsBuf + 6 * u.S + 4, pCellsBuf + 10 * u.S + 4,
            pCellsBuf + 14 * u.S + 4, pCellsBuf + 18 * u.S + 5, pCellsBuf + 22 * u.S + 5,
            pCellsBuf + 26 * u.S + 6, pCellsBuf + 30 * u.S + 6, pCellsBuf + 34 * u.S + 7,
            pCellsBuf + 38 * u.S + 7] ++
           [pCellsBuf + 42 * u.S + 7, pDVFlat, pDVOffs, pDEFlat, pDEOffs,
            pGamFlat, pGamOffs, pInVAll, pInEAll, pCoreEAll]) =
      u.words := by
  simp only [LcRunSphereDescAInput.words, lcRunSphereBuildPtrs, lcRunChordPieceBlockSpace,
    lcRunPasteSphTabOff, lcRunLevelsBuildPtrs, List.nil_append, List.cons_append,
    List.cons.injEq, and_true, true_and]
  have h8 : 8 * ((3 * u.n + 2) * u.S) = 8 * (3 * u.n + 2) * u.S := (Nat.mul_assoc _ _ _).symm
  repeat (apply And.intro)
  all_goals wr_omega

private lemma descB_cvTop_eq (hp n nG mG S : ℕ) :
    let L := 3 * n + 2
    lcRunSphLvlPtr hp n nG mG S + 278 * S + 172 + 2 * nG +
      24 * (L * S) + 3 * L + 3 + L * nG + 2 * (L * mG) =
      (lcRunSphereBuildPtrs hp n nG mG S).pCoreVTop := by
  dsimp only [lcRunSphereBuildPtrs, lcRunLevelsBuildPtrs]; ring

private lemma desc_wrap_eqs (hp n nG mG S : ℕ) :
    hp + 75 + 3 * nG + 2 * mG + 8 * n + 14 * S + 161 =
      lcRunSphWorkPtr hp n nG mG S ∧
    hp + 75 + 3 * nG + 2 * mG + 8 * n + 215 * S + 285 + 656 * S + 485 =
      lcRunSphMapPtr hp n nG mG S + lcRunMapPasteOff S ∧
    hp + 75 + 3 * nG + 2 * mG + 8 * n + 215 * S + 285 + 656 * S + 485 + 2692 * S + 1566 =
      lcRunSphMapPtr hp n nG mG S + lcRunMapCellsOff S ∧
    hp + 75 + 3 * nG + 2 * mG + 8 * n + 215 * S + 285 + 3430 * S + 2058 =
      lcRunSphLvlPtr hp n nG mG S := by
  dsimp only [lcRunSphWorkPtr, lcRunSphMapPtr, lcRunSphLvlPtr, lcRunSphChordsPtr,
    lcRunSphereChordsSpace, lcRunSphereChordsCopySpace, lcRunChordsWorkSpace,
    lcRunChordPieceBlockSpace, lcRunSphereMapSpace, lcRunMapPasteOff, lcRunMapCellsOff]
  wr_omega

attribute [local irreducible] lcRunSphereDescBRO lcRunSphWorkPtr lcRunSphMapPtr lcRunSphLvlPtr
  lcRunMapPasteOff lcRunMapCellsOff lcRunSphereTotalSpace lcRunSphereBuildPtrs

set_option maxHeartbeats 800000 in
public theorem lcRunSphereWriteDescA_meets {w : ℕ} {p : Program} {fn write10 : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereWriteDescA write10))
    (hw10 : Meets w p write10 ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost)) :
    Meets w p fn ((lcRunSphereWriteDescASpec w).withCost fun _ _ => lcRunSphereWriteDescACost) := by
  sep_enter u with hSp hw278
  dsimp only [lcRunSphereWriteDescACost]
  dsimp only [lcWrite10Cost] at hw10
  obtain ⟨hhp75, hW_lt, hPa_lt, hCe_lt, hLv_lt⟩ := desc_ptr_bounds hSp
  have hLvlEq :
      8 * ((3 * u.n + 2) * u.S) = 8 * (3 * u.n + 2) * u.S := (Nat.mul_assoc _ _ _).symm
  have : 172 < 2 ^ w := lt_trans (by decide) hw278
  sep_apply (show Assn.free u.hp 75 = Assn.list u.hp ([] ++ List.replicate 75 0) by simp [Assn.free])
  sep_step; subst pB0
  sep_step; subst blk
  sep_step
  sep_step
  sep_step
  sep_step from (⟨[], 75,
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + u.S,
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 2 * u.S + 2,
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 3 * u.S + 4,
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 4 * u.S + 4,
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 5 * u.S + 4,
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 6 * u.S + 4,
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15,
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + 4 * u.S,
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + (37 * u.S + 18),
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + (37 * u.S + 18) + 4 * u.S⟩ : Write10Input)
  sep_step; subst tabCap
  sep_step; subst pSphT0
  sep_step
  sep_step
  sep_step
  sep_step from (⟨_, 65,
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18),
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + 4 * u.S,
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18),
    lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18) + 4 * u.S,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapPasteOff u.S + 4 * u.S + 18,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapPasteOff u.S + 4 * u.S + 18 + (84 * u.S + 48),
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapPasteOff u.S + 4 * u.S + 18 + (84 * u.S + 48) + (84 * u.S + 48),
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapPasteOff u.S + 4 * u.S + 18 + (84 * u.S + 48) + (84 * u.S + 48) + (84 * u.S + 48),
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 4,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + u.S + 4⟩ : Write10Input)
  sep_step from (⟨_, 55,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 2 * u.S + 4,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 6 * u.S + 4,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 10 * u.S + 4,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 14 * u.S + 4,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 18 * u.S + 5,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 22 * u.S + 5,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 26 * u.S + 6,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 30 * u.S + 6,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 34 * u.S + 7,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 38 * u.S + 7⟩ : Write10Input)
  sep_step; subst L
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step from (⟨_, 45,
    lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 42 * u.S + 7,
    pDVFlat, pDVOffs, pDEFlat, pDEOffs, pGamFlat, pGamOffs, pInVAll, pInEAll, pCoreEAll⟩ : Write10Input)
  have hW_eq : Assn.list u.hp
      (([] ++
        [lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + u.S,
         lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 2 * u.S + 2,
         lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 3 * u.S + 4,
         lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 4 * u.S + 4,
         lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 5 * u.S + 4,
         lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 6 * u.S + 4,
         lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15,
         lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + 4 * u.S,
         lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + (37 * u.S + 18),
         lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + (37 * u.S + 18) + 4 * u.S] ++
        [lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18),
         lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + 4 * u.S,
         lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18),
         lcRunSphWorkPtr u.hp u.n u.nG u.mG u.S + 33 * u.S + 15 + (37 * u.S + 18) + (37 * u.S + 18) + (37 * u.S + 18) + 4 * u.S,
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapPasteOff u.S + 4 * u.S + 18,
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapPasteOff u.S + 4 * u.S + 18 + (84 * u.S + 48),
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapPasteOff u.S + 4 * u.S + 18 + (84 * u.S + 48) + (84 * u.S + 48),
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapPasteOff u.S + 4 * u.S + 18 + (84 * u.S + 48) + (84 * u.S + 48) + (84 * u.S + 48),
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 4,
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + u.S + 4] ++
        [lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 2 * u.S + 4,
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 6 * u.S + 4,
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 10 * u.S + 4,
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 14 * u.S + 4,
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 18 * u.S + 5,
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 22 * u.S + 5,
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 26 * u.S + 6,
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 30 * u.S + 6,
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 34 * u.S + 7,
         lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 38 * u.S + 7] ++
        [lcRunSphMapPtr u.hp u.n u.nG u.mG u.S + lcRunMapCellsOff u.S + 42 * u.S + 7,
         pDVFlat, pDVOffs, pDEFlat, pDEOffs, pGamFlat, pGamOffs, pInVAll, pInEAll, pCoreEAll]) ++
        List.replicate 35 0) =
      Assn.list u.hp (u.words ++ List.replicate 35 0) := by
    rw [hpCoreEAll, hpInEAll, hpInVAll, hpGamOffs, hpGamFlat, hpDEOffs, hpDEFlat, hpDVOffs, hpDVFlat]
    rw [descA_words_eq u]
  sep_apply hW_eq
  sep_step

set_option maxHeartbeats 1200000 in
public theorem lcRunSphereWriteDescB_meets {w : ℕ} {p : Program} {fn write10 : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereWriteDescB write10))
    (hw10 : Meets w p write10 ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost)) :
    Meets w p fn ((lcRunSphereWriteDescBSpec w).withCost fun _ _ => lcRunSphereWriteDescBCost) := by
  sep_enter u with hP40 hRcL hRc34 hRc35 hRc36 hRc37
    hm0L hm1L hm2L hm3L hm0p hm1p hm2p hm3p hOmB hLmB hpRc hSp hw278
  dsimp only [lcRunSphereWriteDescBCost]
  dsimp only [lcWrite10Cost] at hw10
  obtain ⟨hhp75, hW_lt, hPa_lt, hCe_lt, hLv_lt⟩ := desc_ptr_bounds hSp
  have : 172 < 2 ^ w := lt_trans (by decide) hw278
  have gRc : ∀ i (hi : i < u.dRect.length), u.dRect[i]! = u.dRect[i] := fun i hi => getElem!_pos _ i hi
  have gm0 : ∀ i (hi : i < u.meta0.length), u.meta0[i]! = u.meta0[i] := fun i hi => getElem!_pos _ i hi
  have gm1 : ∀ i (hi : i < u.meta1.length), u.meta1[i]! = u.meta1[i] := fun i hi => getElem!_pos _ i hi
  have gm2 : ∀ i (hi : i < u.meta2.length), u.meta2[i]! = u.meta2[i] := fun i hi => getElem!_pos _ i hi
  have gm3 : ∀ i (hi : i < u.meta3.length), u.meta3[i]! = u.meta3[i] := fun i hi => getElem!_pos _ i hi
  sep_apply descB_ro_unfold u pRectDesc
  -- Step through slots 40..49
  sep_step; subst L
  sep_step; subst pCoreVTop
  sep_step
  sep_step; subst pBMeta
  sep_step; simp only [List.getElem_cons_zero] at hfa; subst fa
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenInG1; subst lenInG1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenInG2; subst lenInG2
  sep_step; simp only [List.getElem_cons_zero] at hfSph; subst fSph
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hfOpen; subst fOpen
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hfOut; subst fOut
  sep_step; rw [← gRc 34 (by wr_omega), hRc34] at hlenInX; subst lenInX
  sep_step; rw [← gRc 35 (by wr_omega), hRc35] at hlenInR; subst lenInR
  sep_step; rw [← gRc 36 (by wr_omega), hRc36] at hlenInY; subst lenInY
  sep_step; rw [← gRc 37 (by wr_omega), hRc37] at hlenInL; subst lenInL
  sep_step
  sep_step
  sep_step; subst lenOmC
  sep_step; subst lenLam
  have hCVT_eq := descB_cvTop_eq u.hp u.n u.nG u.mG u.S
  have hCET_eq : (lcRunSphereBuildPtrs u.hp u.n u.nG u.mG u.S).pCoreVTop + u.nG =
      (lcRunSphereBuildPtrs u.hp u.n u.nG u.mG u.S).pCoreETop := by
    unfold lcRunSphereBuildPtrs lcRunLevelsBuildPtrs; rfl
  sep_step from (⟨u.pref40, 35,
    (lcRunSphereBuildPtrs u.hp u.n u.nG u.mG u.S).pCoreVTop,
    (lcRunSphereBuildPtrs u.hp u.n u.nG u.mG u.S).pCoreETop,
    u.fa, u.fOpen, u.fOut, u.lenInX + 2, u.lenInY + 2, u.lenInG1, u.lenInG2,
    u.lenInX + 2 + u.lenInG1 + (u.lenInY + 2) + u.lenInG2⟩ : Write10Input)
  -- Step through slots 50..59
  sep_step; subst blk
  sep_step; subst m0
  sep_step; rw [← gm0 0 (by wr_omega)] at hw1i1; subst w1i1
  sep_step; rw [← gm0 1 (by wr_omega)] at hw1i2; subst w1i2
  sep_step; rw [← gm0 5 (by wr_omega)] at hw1n; subst w1n
  sep_step
  sep_step; subst m1
  sep_step; rw [← gm1 0 (by wr_omega)] at hs1i1; subst s1i1
  sep_step; rw [← gm1 1 (by wr_omega)] at hs1i2; subst s1i2
  sep_step; rw [← gm1 5 (by wr_omega)] at hs1n; subst s1n
  sep_step
  sep_step; subst m2
  sep_step; rw [← gm2 0 (by wr_omega)] at hw2i1; subst w2i1
  sep_step from (⟨_, 25,
    u.lenInX + 2 + u.lenInR + (u.lenInY + 2) + u.lenInL,
    u.meta0[0]!, u.meta0[1]!, u.meta0[5]! - 1, u.meta0[5]!,
    u.meta1[0]!, u.meta1[1]!, u.meta1[5]! - 1, u.meta1[5]!,
    u.meta2[0]!⟩ : Write10Input)
  -- Step through slots 60..69
  sep_step; rw [← gm2 1 (by wr_omega)] at hw2i2; subst w2i2
  sep_step; rw [← gm2 5 (by wr_omega)] at hw2n; subst w2n
  sep_step
  sep_step; subst m3
  sep_step; rw [← gm3 0 (by wr_omega)] at hs2i1; subst s2i1
  sep_step; rw [← gm3 1 (by wr_omega)] at hs2i2; subst s2i2
  sep_step; rw [← gm3 5 (by wr_omega)] at hs2n; subst s2n
  sep_step
  sep_step; simp only [List.getElem_cons_zero] at hkc; subst kc
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at htp; subst tp
  sep_step from (⟨_, 15,
    u.meta2[1]!, u.meta2[5]! - 1, u.meta2[5]!,
    u.meta3[0]!, u.meta3[1]!, u.meta3[5]! - 1, u.meta3[5]!,
    u.fSph, u.kc, u.tp⟩ : Write10Input)
  -- Step through slots 70..74
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at htv; subst tv
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hte; subst te
  sep_step; simp only [List.getElem_cons_zero] at hdvTot; subst dvTot
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hdeTot; subst deTot
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hgamTot; subst gamTot
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (descB_ro_unfold u pRectDesc).symm
  sep_apply (show Assn.list u.hp _ = Assn.list u.hp (u.pref40 ++ u.tail35) by
    rw [desc_set5_eq _ (by simp [hP40])]
    congr 1; simp [LcRunSphereDescBInput.tail35, List.append_assoc])
  sep_step

set_option maxHeartbeats 600000 in
public theorem lcRunSphereWriteDesc_meets {w : ℕ} {p : Program} {fn descAP descBP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereWriteDesc descAP descBP))
    (hA : Meets w p descAP ((lcRunSphereWriteDescASpec w).withCost fun _ _ => lcRunSphereWriteDescACost))
    (hB : Meets w p descBP ((lcRunSphereWriteDescBSpec w).withCost fun _ _ => lcRunSphereWriteDescBCost)) :
    Meets w p fn ((lcRunSphereWriteDescSpec w).withCost fun _ _ => lcRunSphereWriteDescCost) := by
  sep_enter u with hP40Eq hRcL hRc34 hRc35 hRc36 hRc37
    hm0L hm1L hm2L hm3L hm0p hm1p hm2p hm3p hOmB hLmB hpRc hSp hw3430
  dsimp only [lcRunSphereWriteDescCost]
  dsimp only [lcRunSphereWriteDescACost] at hA
  dsimp only [lcRunSphereWriteDescBCost] at hB
  obtain ⟨hhp75, hW_lt, hPa_lt, hCe_lt, hLv_lt⟩ := desc_ptr_bounds hSp
  have hEqs := desc_wrap_eqs u.hp u.n u.nG u.mG u.S
  have : 215 < 2 ^ w := lt_trans (by decide) hw3430
  have : 278 < 2 ^ w := lt_trans (by decide) hw3430
  have : 285 < 2 ^ w := lt_trans (by decide) hw3430
  have : 485 < 2 ^ w := lt_trans (by decide) hw3430
  have : 656 < 2 ^ w := lt_trans (by decide) hw3430
  have : 1566 < 2 ^ w := lt_trans (by decide) hw3430
  have : 2058 < 2 ^ w := lt_trans (by decide) hw3430
  have : 2692 < 2 ^ w := lt_trans (by decide) hw3430
  sep_step; subst pChordsBuf
  sep_step; subst pWork
  sep_step; subst pMapBuf
  sep_step; subst pPasteBuf
  sep_step; subst pCellsBuf
  sep_step; subst pLvlBuf
  have hP40L : u.pref40.length = 40 := by rw [hP40Eq]; rfl
  sep_step from (⟨u.hp, u.n, u.nG, u.mG, u.S⟩ : LcRunSphereDescAInput)
  sep_apply (show Assn.list u.hp ((LcRunSphereDescAInput.mk u.hp u.n u.nG u.mG u.S).words ++ List.replicate 35 0) =
      Assn.list u.hp (u.pref40 ++ List.replicate 35 0) by rw [hP40Eq])
  sep_step from u
  sep_step

end MinorDecomp
