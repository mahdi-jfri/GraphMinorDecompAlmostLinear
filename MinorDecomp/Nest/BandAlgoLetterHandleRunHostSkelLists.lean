/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSkelA
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Bridge
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Handle Host Skeleton Lists Driver (`BandAlgoLetterHandleRunHostSkelLists`)

Two-call procedure `lhRunHostSkelLists` composing `lhRunHostEnds8` and `lhHostLists` to compute
`pIdxs` (`lhHostIdxs`) and `pCorners` (`lhHostCorners`) from descriptors `pRcAD`, `pRcBD`, `pSpD`
and an 18-word scratch buffer `pScr`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wram

@[expose] public section

/-- Input record for `lhRunHostSkelLists`. -/
structure LhRunHostSkelListsIn where
  rcAD : List ℕ
  rcBD : List ℕ
  spD : List ℕ
  chD : List ℕ
  inXA : List ℕ
  inXB : List ℕ
  inYA : List ℕ
  inYB : List ℕ
  w1Nds : List ℕ
  w2Nds : List ℕ
  w3Nds : List ℕ
  w4Nds : List ℕ
  sa1Nds : List ℕ
  sa2Nds : List ℕ
  sb1Nds : List ℕ
  sb2Nds : List ℕ
  pRcAD : ℕ
  pRcBD : ℕ
  pSpD : ℕ
  pChD : ℕ
  pInXA : ℕ
  pInXB : ℕ
  pInYA : ℕ
  pInYB : ℕ
  pW1N : ℕ
  pW2N : ℕ
  pW3N : ℕ
  pW4N : ℕ
  pSA1N : ℕ
  pSA2N : ℕ
  pSB1N : ℕ
  pSB2N : ℕ
  pScr : ℕ
  pIdxs : ℕ
  pCorners : ℕ

/-- The 16 chord endpoints extracted by `lhRunHostSkelLists`. -/
def LhRunHostSkelListsIn.ends (x : LhRunHostSkelListsIn) : List ℕ :=
  [x.w1Nds.getD 0 0, x.w1Nds.getLastD 0, x.w2Nds.getD 0 0, x.w2Nds.getLastD 0,
   x.w3Nds.getD 0 0, x.w3Nds.getLastD 0, x.w4Nds.getD 0 0, x.w4Nds.getLastD 0,
   x.sa1Nds.getD 0 0, x.sa1Nds.getLastD 0, x.sa2Nds.getD 0 0, x.sa2Nds.getLastD 0,
   x.sb1Nds.getD 0 0, x.sb1Nds.getLastD 0, x.sb2Nds.getD 0 0, x.sb2Nds.getLastD 0]

/-- Associated `LhHostListsInput`. -/
def LhRunHostSkelListsIn.toListsIn (x : LhRunHostSkelListsIn) : LhHostListsInput :=
  ⟨x.inXA, x.inXB, x.inYA, x.inYB, x.ends⟩

/-- Extract the 16 chord endpoints into `pScr[0..15]` (`ends8`) and compute `pIdxs`, `pCorners`
via `hostLists` using `pScr[16..17]` as `pPair`. -/
wram_def lhRunHostSkelLists (ends8 hostLists : ℕ)
    (pRcAD, pRcBD, pSpD, pScr, pIdxs, pCorners) {
  pChD := mem[pSpD + 23]
  d := ends8(pChD, pScr)
  lInXA := mem[pRcAD + 9];  pInXA := mem[pRcAD + 34]
  lInYA := mem[pRcAD + 11]; pInYA := mem[pRcAD + 36]
  lInXB := mem[pRcBD + 9];  pInXB := mem[pRcBD + 34]
  lInYB := mem[pRcBD + 11]; pInYB := mem[pRcBD + 36]
  d := hostLists(pInXA, lInXA, pInXB, lInXB, pInYA, lInYA, pInYB, lInYB,
    pScr, pScr + 16, pIdxs, pCorners)
  return 0
}

/-- Linear cost of `lhRunHostSkelLists`. -/
def lhRunHostSkelListsCost (x : LhRunHostSkelListsIn) : ℕ :=
  lhHostListsCost x.toListsIn + 600

/-- Preconditions for `lhRunHostSkelLists`. -/
def LhRunHostSkelListsIn.Ok (x : LhRunHostSkelListsIn) (w : ℕ) : Prop :=
  let idxs := lhHostIdxs x.toListsIn
  x.rcAD.length = 38 ∧ x.rcBD.length = 38 ∧ x.spD.length = 66 ∧ x.chD.length = 48 ∧
  x.spD.getD 23 0 = x.pChD ∧
  x.rcAD.getD 9 0 = x.inXA.length ∧ x.rcAD.getD 11 0 = x.inYA.length ∧
  x.rcAD.getD 34 0 = x.pInXA ∧ x.rcAD.getD 36 0 = x.pInYA ∧
  x.rcBD.getD 9 0 = x.inXB.length ∧ x.rcBD.getD 11 0 = x.inYB.length ∧
  x.rcBD.getD 34 0 = x.pInXB ∧ x.rcBD.getD 36 0 = x.pInYB ∧
  x.chD.getD 3 0 = x.w1Nds.length ∧ x.chD.getD 5 0 = x.pW1N ∧
  x.chD.getD 9 0 = x.w2Nds.length ∧ x.chD.getD 11 0 = x.pW2N ∧
  x.chD.getD 15 0 = x.w3Nds.length ∧ x.chD.getD 17 0 = x.pW3N ∧
  x.chD.getD 21 0 = x.w4Nds.length ∧ x.chD.getD 23 0 = x.pW4N ∧
  x.chD.getD 27 0 = x.sa1Nds.length ∧ x.chD.getD 29 0 = x.pSA1N ∧
  x.chD.getD 33 0 = x.sa2Nds.length ∧ x.chD.getD 35 0 = x.pSA2N ∧
  x.chD.getD 39 0 = x.sb1Nds.length ∧ x.chD.getD 41 0 = x.pSB1N ∧
  x.chD.getD 45 0 = x.sb2Nds.length ∧ x.chD.getD 47 0 = x.pSB2N ∧
  0 < x.w1Nds.length ∧ 0 < x.w2Nds.length ∧ 0 < x.w3Nds.length ∧ 0 < x.w4Nds.length ∧
  0 < x.sa1Nds.length ∧ 0 < x.sa2Nds.length ∧ 0 < x.sb1Nds.length ∧ 0 < x.sb2Nds.length ∧
  idxs.getD 0 0 < x.inXA.length ∧ idxs.getD 1 0 < x.inXA.length ∧
  idxs.getD 2 0 < x.inXB.length ∧ idxs.getD 3 0 < x.inXB.length ∧
  idxs.getD 4 0 < x.inYA.length ∧ idxs.getD 5 0 < x.inYA.length ∧
  idxs.getD 6 0 < x.inYB.length ∧ idxs.getD 7 0 < x.inYB.length ∧
  x.pRcAD + 38 < 2 ^ w ∧ x.pRcBD + 38 < 2 ^ w ∧
  x.pSpD + 66 < 2 ^ w ∧ x.pChD + 48 < 2 ^ w ∧
  x.pInXA + x.inXA.length < 2 ^ w ∧ x.pInXB + x.inXB.length < 2 ^ w ∧
  x.pInYA + x.inYA.length < 2 ^ w ∧ x.pInYB + x.inYB.length < 2 ^ w ∧
  x.pW1N + x.w1Nds.length < 2 ^ w ∧ x.pW2N + x.w2Nds.length < 2 ^ w ∧
  x.pW3N + x.w3Nds.length < 2 ^ w ∧ x.pW4N + x.w4Nds.length < 2 ^ w ∧
  x.pSA1N + x.sa1Nds.length < 2 ^ w ∧ x.pSA2N + x.sa2Nds.length < 2 ^ w ∧
  x.pSB1N + x.sb1Nds.length < 2 ^ w ∧ x.pSB2N + x.sb2Nds.length < 2 ^ w ∧
  x.pScr + 18 < 2 ^ w ∧ x.pIdxs + 8 < 2 ^ w ∧ x.pCorners + 8 < 2 ^ w ∧ 66 < 2 ^ w

/-- Shared read-only tables of `lhRunHostSkelLists`. -/
def LhRunHostSkelListsIn.roTabs (x : LhRunHostSkelListsIn) : Assn :=
  Assn.list x.pRcAD x.rcAD * Assn.list x.pRcBD x.rcBD *
  Assn.list x.pSpD x.spD * Assn.list x.pChD x.chD *
  Assn.list x.pInXA x.inXA * Assn.list x.pInXB x.inXB *
  Assn.list x.pInYA x.inYA * Assn.list x.pInYB x.inYB *
  Assn.list x.pW1N x.w1Nds * Assn.list x.pW2N x.w2Nds *
  Assn.list x.pW3N x.w3Nds * Assn.list x.pW4N x.w4Nds *
  Assn.list x.pSA1N x.sa1Nds * Assn.list x.pSA2N x.sa2Nds *
  Assn.list x.pSB1N x.sb1Nds * Assn.list x.pSB2N x.sb2Nds

/-- Specification of `lhRunHostSkelLists`. -/
def lhRunHostSkelListsSpec (w : ℕ) : Spec LhRunHostSkelListsIn where
  pre := fun x args =>
    ⌜args = [x.pRcAD, x.pRcBD, x.pSpD, x.pScr, x.pIdxs, x.pCorners] ∧ x.Ok w⌝ *
    x.roTabs *
    Assn.free x.pScr 18 * Assn.free x.pIdxs 8 * Assn.free x.pCorners 8
  post := fun x args ret =>
    ⌜args = [x.pRcAD, x.pRcBD, x.pSpD, x.pScr, x.pIdxs, x.pCorners] ∧ ret = 0⌝ *
    x.roTabs *
    Assn.block x.pScr 18 *
    Assn.list x.pIdxs (lhHostIdxs x.toListsIn) *
    Assn.list x.pCorners (lhHostCorners x.toListsIn)

end

private def lhHostListsDirectSpec (w : ℕ) : Spec LhRunHostSkelListsIn where
  pre := fun x args =>
    let idxs := lhHostIdxs x.toListsIn
    ⌜args = [x.pInXA, x.inXA.length, x.pInXB, x.inXB.length, x.pInYA, x.inYA.length,
        x.pInYB, x.inYB.length, x.pScr, x.pScr + 16, x.pIdxs, x.pCorners] ∧
      idxs.getD 0 0 < x.inXA.length ∧ idxs.getD 1 0 < x.inXA.length ∧
      idxs.getD 2 0 < x.inXB.length ∧ idxs.getD 3 0 < x.inXB.length ∧
      idxs.getD 4 0 < x.inYA.length ∧ idxs.getD 5 0 < x.inYA.length ∧
      idxs.getD 6 0 < x.inYB.length ∧ idxs.getD 7 0 < x.inYB.length ∧
      x.pInXA + x.inXA.length < 2 ^ w ∧ x.pInXB + x.inXB.length < 2 ^ w ∧
      x.pInYA + x.inYA.length < 2 ^ w ∧ x.pInYB + x.inYB.length < 2 ^ w ∧
      x.pScr + 16 < 2 ^ w ∧ x.pScr + 16 + 2 < 2 ^ w ∧
      x.pIdxs + 8 < 2 ^ w ∧ x.pCorners + 8 < 2 ^ w ∧ 15 < 2 ^ w⌝ *
    Assn.list x.pInXA x.inXA * Assn.list x.pInXB x.inXB *
    Assn.list x.pInYA x.inYA * Assn.list x.pInYB x.inYB *
    Assn.list x.pScr x.toListsIn.ends *
    Assn.free (x.pScr + 16) 2 * Assn.free x.pIdxs 8 * Assn.free x.pCorners 8
  post := fun x args ret =>
    ⌜args = [x.pInXA, x.inXA.length, x.pInXB, x.inXB.length, x.pInYA, x.inYA.length,
        x.pInYB, x.inYB.length, x.pScr, x.pScr + 16, x.pIdxs, x.pCorners] ∧
      ret = 0⌝ *
    Assn.list x.pInXA x.inXA * Assn.list x.pInXB x.inXB *
    Assn.list x.pInYA x.inYA * Assn.list x.pInYB x.inYB *
    Assn.list x.pScr x.toListsIn.ends * Assn.block (x.pScr + 16) 2 *
    Assn.list x.pIdxs (lhHostIdxs x.toListsIn) *
    Assn.list x.pCorners (lhHostCorners x.toListsIn)

private lemma lhHostLists_direct {w : ℕ} {p : Program} {hostLists : ℕ}
    (hHL : Meets w p hostLists ((lhHostListsSpec w).withCost fun x _ => lhHostListsCost x)) :
    Meets w p hostLists ((lhHostListsDirectSpec w).withCost fun x _ => lhHostListsCost x.toListsIn) := by
  refine Meets.weaken hHL ?_
  intro y args _ h c _ hpre
  refine ⟨y.toListsIn, ?_, ?_⟩
  · dsimp only [Spec.withCost, lhHostListsDirectSpec, lhHostListsSpec] at hpre ⊢
    rw [mul_comm _ ($ _), Assn.credits_mul_apply] at hpre ⊢
    simp only [mul_assoc] at hpre
    obtain ⟨⟨hargs, hrest⟩, hh⟩ := Assn.pure_mul_apply.mp hpre
    refine (Assn.iSup_apply _ _ _).mpr ⟨y.pInXA,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pInXB,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pInYA,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pInYB,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pScr,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pScr + 16,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pIdxs,
      (Assn.iSup_apply _ _ _).mpr ⟨y.pCorners, ?_⟩⟩⟩⟩⟩⟩⟩⟩
    simp only [mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨⟨hargs, rfl, hrest⟩, hh⟩
  · intro v h' c' hpost
    dsimp only [Spec.withCost, lhHostListsSpec, lhHostListsDirectSpec] at hpre hpost ⊢
    rw [mul_comm _ ($ _), Assn.credits_mul_apply] at hpre
    simp only [mul_assoc] at hpre
    obtain ⟨⟨hargsY, _⟩, _⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨p1, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p2, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p3, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p4, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p5, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p6, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p7, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨p8, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨pairEnd, hpost⟩ := (Assn.iSup_apply _ _ _).mp hpost
    simp only [mul_assoc] at hpost
    obtain ⟨⟨hargs, hret, hpairL⟩, hh⟩ := Assn.pure_mul_apply.mp hpost
    have hEq := hargs
    rw [hargsY] at hEq
    simp only [List.cons.injEq] at hEq
    rcases hEq with ⟨rfl, _, rfl, _, rfl, _, rfl, _, rfl, rfl, rfl, rfl, _⟩
    refine Assn.le_mul_gc _ _ _ ?_
    simp only [mul_assoc]
    rw [Assn.pure_mul_apply]
    refine ⟨⟨hargsY, hret⟩, ?_⟩
    have hle : Assn.list y.pInXA y.toListsIn.inXA * (Assn.list y.pInXB y.toListsIn.inXB *
          (Assn.list y.pInYA y.toListsIn.inYA * (Assn.list y.pInYB y.toListsIn.inYB *
          (Assn.list y.pScr y.toListsIn.ends * (Assn.list (y.pScr + 16) pairEnd *
          (Assn.list y.pIdxs (lhHostIdxs y.toListsIn) * Assn.list y.pCorners (lhHostCorners y.toListsIn))))))) ≤
        Assn.list y.pInXA y.inXA * (Assn.list y.pInXB y.inXB *
          (Assn.list y.pInYA y.inYA * (Assn.list y.pInYB y.inYB *
          (Assn.list y.pScr y.toListsIn.ends * (Assn.block (y.pScr + 16) 2 *
          (Assn.list y.pIdxs (lhHostIdxs y.toListsIn) * Assn.list y.pCorners (lhHostCorners y.toListsIn))))))) := by
      dsimp only [LhRunHostSkelListsIn.toListsIn]
      gcongr
      exact Assn.list_le_block hpairL
    exact hle h' c' hh

private lemma getElem_of_getD {l : List ℕ} {i v : ℕ} (hi : i < l.length) (h : l.getD i 0 = v) :
    l[i]'hi = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

private lemma lists_load_bounds {pA pB pSp pScr w : ℕ}
    (hA : pA + 38 < 2 ^ w) (hB : pB + 38 < 2 ^ w) (hS : pSp + 66 < 2 ^ w)
    (hSc : pScr + 18 < 2 ^ w) (hw66 : 66 < 2 ^ w) :
    48 < 2 ^ w ∧ 15 < 2 ^ w ∧
    pSp + 23 < 2 ^ w ∧ pScr + 16 < 2 ^ w ∧ pScr + 16 + 2 < 2 ^ w ∧
    pA + 9 < 2 ^ w ∧ pA + 11 < 2 ^ w ∧ pA + 34 < 2 ^ w ∧ pA + 36 < 2 ^ w ∧
    pB + 9 < 2 ^ w ∧ pB + 11 < 2 ^ w ∧ pB + 34 < 2 ^ w ∧ pB + 36 < 2 ^ w := by
  wr_omega

attribute [local irreducible] lhHostIdxs lhHostCorners LhRunHostEnds8In.ChDOk

public section

/-- Verification of `lhRunHostSkelLists`. -/
theorem lhRunHostSkelLists_meets {w : ℕ} {p : Program} {fn ends8 hostLists : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostSkelLists ends8 hostLists))
    (hE8 : Meets w p ends8 ((lhRunHostEnds8Spec w).withCost fun _ _ => lhRunHostEnds8Cost))
    (hHL : Meets w p hostLists ((lhHostListsSpec w).withCost fun x _ => lhHostListsCost x)) :
    Meets w p fn ((lhRunHostSkelListsSpec w).withCost fun x _ => lhRunHostSkelListsCost x) := by
  have hHL' := lhHostLists_direct hHL
  clear hHL
  sep_enter x with hOk
  rcases hOk with ⟨hRcAL, hRcBL, hSpL, hChL, hSp23,
    hRcA9, hRcA11, hRcA34, hRcA36, hRcB9, hRcB11, hRcB34, hRcB36,
    hCh3, hCh5, hCh9, hCh11, hCh15, hCh17, hCh21, hCh23,
    hCh27, hCh29, hCh33, hCh35, hCh39, hCh41, hCh45, hCh47,
    hw1, hw2, hw3, hw4, hsa1, hsa2, hsb1, hsb2,
    hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7,
    hpRcA, hpRcB, hpSp, hpCh, hpInXA, hpInXB, hpInYA, hpInYB,
    hpW1, hpW2, hpW3, hpW4, hpSA1, hpSA2, hpSB1, hpSB2,
    hpScr, hpId, hpCo, hw66⟩
  obtain ⟨hw48, hw15, hpSp23, hpS16, hpS162, hpA9, hpA11, hpA34, hpA36,
    hpB9, hpB11, hpB34, hpB36⟩ := lists_load_bounds hpRcA hpRcB hpSp hpScr hw66
  dsimp only [lhRunHostSkelListsCost, LhRunHostSkelListsIn.roTabs]
  let inE8 : LhRunHostEnds8In :=
    { chD := x.chD, w1Nds := x.w1Nds, w2Nds := x.w2Nds, w3Nds := x.w3Nds, w4Nds := x.w4Nds,
      sa1Nds := x.sa1Nds, sa2Nds := x.sa2Nds, sb1Nds := x.sb1Nds, sb2Nds := x.sb2Nds,
      pChD := x.pChD, pW1N := x.pW1N, pW2N := x.pW2N, pW3N := x.pW3N, pW4N := x.pW4N,
      pSA1N := x.pSA1N, pSA2N := x.pSA2N, pSB1N := x.pSB1N, pSB2N := x.pSB2N,
      pEnds := x.pScr }
  have hE8ChD : inE8.ChDOk := by
    unfold LhRunHostEnds8In.ChDOk
    exact ⟨hChL, hCh3, hCh5, hCh9, hCh11, hCh15, hCh17, hCh21, hCh23,
      hCh27, hCh29, hCh33, hCh35, hCh39, hCh41, hCh45, hCh47⟩
  have hE8Ends : inE8.ends = x.toListsIn.ends := rfl
  have hEndsL : x.toListsIn.ends.length = 16 := rfl
  have hSp23' := getElem_of_getD (by rw [hSpL]; decide) hSp23
  have hRcA9' := getElem_of_getD (by rw [hRcAL]; decide) hRcA9
  have hRcA11' := getElem_of_getD (by rw [hRcAL]; decide) hRcA11
  have hRcA34' := getElem_of_getD (by rw [hRcAL]; decide) hRcA34
  have hRcA36' := getElem_of_getD (by rw [hRcAL]; decide) hRcA36
  have hRcB9' := getElem_of_getD (by rw [hRcBL]; decide) hRcB9
  have hRcB11' := getElem_of_getD (by rw [hRcBL]; decide) hRcB11
  have hRcB34' := getElem_of_getD (by rw [hRcBL]; decide) hRcB34
  have hRcB36' := getElem_of_getD (by rw [hRcBL]; decide) hRcB36
  sep_apply lhRunSph_free_peel x.pScr 16 2
  sep_step
  rw [hSp23'] at hpChD; subst pChD
  sep_step from inE8
  rw [hE8Ends]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [hRcA9'] at hlInXA; rw [hRcA34'] at hpInXA_1
  rw [hRcA11'] at hlInYA; rw [hRcA36'] at hpInYA_1
  rw [hRcB9'] at hlInXB; rw [hRcB34'] at hpInXB_1
  rw [hRcB11'] at hlInYB; rw [hRcB36'] at hpInYB_1
  subst lInXA pInXA lInYA pInYA lInXB pInXB lInYB pInYB
  sep_step from x
  sep_apply (Assn.list_le_block (a := x.pScr) (l := x.toListsIn.ends) (n := 16) hEndsL)
  sep_apply lhRunSph_block_add_eq (p := x.pScr) (a := 16) (b := 2) (q := x.pScr + 16) rfl
  dsimp only [lhRunHostEnds8Cost, lhRunHostSkelListsSpec, Spec.withCost,
    LhRunHostSkelListsIn.roTabs]
  sep_run

end

end MinorDecomp
