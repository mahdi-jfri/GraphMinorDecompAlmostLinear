/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandAux
public import MinorDecomp.Nest.BandAlgoCropMain
public import MinorDecomp.Nest.BandAlgoGlueChords
public import MinorDecomp.Nest.BandAlgoPasteTwo
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Stage (c) Skeleton & Gap Builder (`BandAlgoPlanarRunRefBandSkel`)

Computes the boundary rotation `shift`, gap slices `inG1` and `inG2`, hole-face rotation
`x1_face`, and encoded planar band skeleton `B.encode` (`planarBandSkelDet`) from the Stage (a)
annulus and Stage (b) rectangle tables, using only already-verified procedures (`cropFindIdx`,
`cropRotateCopy`, `layerCopyOff`, `lcWalkFace`, `lpRunRefBandInitBase`, `bandBuildSkelMain`).

Factored into two short helpers (`lpRunRefBandSkelGaps` and `lpRunRefBandSkelBuild`) composed by
`lpRunRefBandSkel`, which writes `[shift, |inG1|, |inG2|, x1_face, pInG1, pInG2, outB, B.F]` at
`pMeta` and returns `hp + lpRunRefBandSkelSpace x`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Generic input of `lpRunRefBandSkel`, independent of `planarCropDet`/`planarRectDet`. -/
structure LpRunRefBandSkelInput where
  Ω : List ℕ
  M_A : NodeMap
  holeOut : ℕ
  x1 : ℕ
  xR : ℕ
  yR : ℕ
  y1 : ℕ
  inX : List ℕ
  inY : List ℕ
  inR : List ℕ
  inL : List ℕ

def LpRunRefBandSkelInput.shift (x : LpRunRefBandSkelInput) : ℕ := x.Ω.idxOf x.x1
def LpRunRefBandSkelInput.rotΩ (x : LpRunRefBandSkelInput) : List ℕ := x.Ω.rotate x.shift
def LpRunRefBandSkelInput.iYR (x : LpRunRefBandSkelInput) : ℕ := x.rotΩ.idxOf x.yR
def LpRunRefBandSkelInput.inG1 (x : LpRunRefBandSkelInput) : List ℕ :=
  lcSlice x.rotΩ (x.inX.length + 2) x.iYR
def LpRunRefBandSkelInput.inG2 (x : LpRunRefBandSkelInput) : List ℕ :=
  x.rotΩ.drop (x.iYR + x.inY.length + 2)
def LpRunRefBandSkelInput.x1Face (x : LpRunRefBandSkelInput) : ℕ :=
  if h : x.holeOut < x.M_A.F then (x.M_A.faceStep^[x.shift] ⟨x.holeOut, h⟩).1 else 0
def LpRunRefBandSkelInput.flatL (x : LpRunRefBandSkelInput) : List ℕ :=
  x.inX ++ x.inG1 ++ x.inY ++ x.inG2 ++ x.inR ++ x.inL
def LpRunRefBandSkelInput.B (x : LpRunRefBandSkelInput) : NodeMap :=
  planarBandSkelDet x.x1 x.xR x.yR x.y1 x.inX x.inG1 x.inY x.inG2 x.inR x.inL
def LpRunRefBandSkelInput.BF (x : LpRunRefBandSkelInput) : ℕ :=
  24 + 4 * x.flatL.length

/-! ## 1. `lpRunRefBandSkelGaps`: compute `shift`, `x1_face`, `inG1`, `inG2` -/

/-- Compute `shift`, `x1_face`, `inG1`, `inG2` and write `[shift, |inG1|, |inG2|, x1_face]` at
`pMeta[0..3]`. -/
wram_def lpRunRefBandSkelGaps (findIdxP rotCopyP copyOffP walkFaceP : ℕ)
    (pOmG, omLen, holeOut, pAT0, pAT1, x1, yR, lenInX, lenInY, pRot, pInG1, pMeta) {
  shift := findIdxP(pOmG, omLen, x1)
  x1f := walkFaceP(pAT0, pAT1, holeOut, shift)
  u := rotCopyP(pOmG, omLen, shift, pRot)
  iYR := findIdxP(pRot, omLen, yR)
  lenG1 := iYR - (lenInX + 2)
  lenG2 := omLen - (iYR + lenInY + 2)
  pInG2 := pInG1 + lenG1
  u := copyOffP(pRot, lenInX + 2, pInG1, 0, lenG1)
  u := copyOffP(pRot, iYR + lenInY + 2, pInG2, 0, lenG2)
  mem[pMeta + 0] := shift
  mem[pMeta + 1] := lenG1
  mem[pMeta + 2] := lenG2
  mem[pMeta + 3] := x1f
  return 0
}

/-- Specification of `lpRunRefBandSkelGaps`. -/
def lpRunRefBandSkelGapsSpec (w : ℕ) : Spec LpRunRefBandSkelInput where
  pre := fun x args =>
    ⨆ (pOmG : ℕ) (pAT0 : ℕ) (pAT1 : ℕ) (pRot : ℕ) (pInG1 : ℕ) (pMeta : ℕ),
      ⌜args = [pOmG, x.Ω.length, x.holeOut, pAT0, pAT1, x.x1, x.yR,
          x.inX.length, x.inY.length, pRot, pInG1, pMeta] ∧
        x.holeOut < x.M_A.F ∧
        x.inX.length + 2 ≤ x.iYR ∧ x.iYR + x.inY.length + 2 ≤ x.Ω.length ∧
        4 + x.inX.length + x.inG1.length + x.inY.length + x.inG2.length = x.Ω.length ∧
        pOmG + x.Ω.length < 2 ^ w ∧
        pAT0 + x.M_A.F < 2 ^ w ∧ pAT1 + x.M_A.F < 2 ^ w ∧
        pRot + x.Ω.length < 2 ^ w ∧
        pInG1 + (x.inG1.length + x.inG2.length) < 2 ^ w ∧
        pMeta + 4 < 2 ^ w ∧ 2 * x.Ω.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pOmG x.Ω *
      Assn.list pAT0 (mapT0Table x.M_A.toMap) *
      Assn.list pAT1 (mapT1Table x.M_A.toMap) *
      Assn.free pRot x.Ω.length *
      Assn.free pInG1 (x.inG1.length + x.inG2.length) *
      Assn.free pMeta 4
  post := fun x args ret =>
    ⨆ (pOmG : ℕ) (pAT0 : ℕ) (pAT1 : ℕ) (pRot : ℕ) (pInG1 : ℕ) (pMeta : ℕ),
      ⌜args = [pOmG, x.Ω.length, x.holeOut, pAT0, pAT1, x.x1, x.yR,
          x.inX.length, x.inY.length, pRot, pInG1, pMeta] ∧ ret = 0⌝ *
      Assn.list pOmG x.Ω *
      Assn.list pAT0 (mapT0Table x.M_A.toMap) *
      Assn.list pAT1 (mapT1Table x.M_A.toMap) *
      Assn.list pInG1 x.inG1 *
      Assn.list (pInG1 + x.inG1.length) x.inG2 *
      Assn.list pMeta [x.shift, x.inG1.length, x.inG2.length, x.x1Face]

/-- Cost of `lpRunRefBandSkelGaps`: linear in `|Ω|`. -/
def lpRunRefBandSkelGapsCost (omLen : ℕ) : ℕ := 500 * omLen + 400

/-! ## 2. `lpRunRefBandSkelBuild`: build `B.encode` from the 6 edge lists -/

/-- Input of `lpRunRefBandSkelBuild`. -/
structure LpRunRefBandSkelBuildInput where
  x1 : ℕ
  xR : ℕ
  yR : ℕ
  y1 : ℕ
  inX : List ℕ
  inG1 : List ℕ
  inY : List ℕ
  inG2 : List ℕ
  inR : List ℕ
  inL : List ℕ

def LpRunRefBandSkelBuildInput.flatL (x : LpRunRefBandSkelBuildInput) : List ℕ :=
  x.inX ++ x.inG1 ++ x.inY ++ x.inG2 ++ x.inR ++ x.inL
def LpRunRefBandSkelBuildInput.BF (x : LpRunRefBandSkelBuildInput) : ℕ :=
  24 + 4 * x.flatL.length
def LpRunRefBandSkelBuildInput.B (x : LpRunRefBandSkelBuildInput) : NodeMap :=
  planarBandSkelDet x.x1 x.xR x.yR x.y1 x.inX x.inG1 x.inY x.inG2 x.inR x.inL

/-- Build `planarBandSkelDet` into `outB` using scratch workspace `pWk` of size
`59 + flatLen + 4 * BF`, returning `pWk + 59 + flatLen + 4 * BF`. -/
wram_def lpRunRefBandSkelBuild (copyOffP initBaseP buildSkelP : ℕ)
    (x1, xR, yR, y1, pInX, lenInX, pInG1, lenG1, pInY, lenInY, pInG2, lenG2,
      pInR, lenInR, pInL, lenInL, outB, pWk) {
  o1 := lenInX
  o2 := o1 + lenG1
  o3 := o2 + lenInY
  o4 := o3 + lenG2
  o5 := o4 + lenInR
  flatLen := o5 + lenInL
  BF := 24 + 4 * flatLen
  pT1 := pWk
  pVCls := pT1 + 24
  pCnr := pVCls + 24
  pOffs := pCnr + 4
  pFlat := pOffs + 7
  t0 := pFlat + flatLen
  t1 := t0 + BF
  t2 := t1 + BF
  lb := t2 + BF
  u := initBaseP(pT1, pVCls)
  mem[pCnr + 0] := x1
  mem[pCnr + 1] := xR
  mem[pCnr + 2] := yR
  mem[pCnr + 3] := y1
  mem[pOffs + 0] := 0
  mem[pOffs + 1] := o1
  mem[pOffs + 2] := o2
  mem[pOffs + 3] := o3
  mem[pOffs + 4] := o4
  mem[pOffs + 5] := o5
  mem[pOffs + 6] := flatLen
  u := copyOffP(pInX, 0, pFlat, 0, lenInX)
  u := copyOffP(pInG1, 0, pFlat, o1, lenG1)
  u := copyOffP(pInY, 0, pFlat, o2, lenInY)
  u := copyOffP(pInG2, 0, pFlat, o3, lenG2)
  u := copyOffP(pInR, 0, pFlat, o4, lenInR)
  u := copyOffP(pInL, 0, pFlat, o5, lenInL)
  u := buildSkelP(6, pT1, pVCls, pCnr, pOffs, pFlat, t0, t1, t2, lb, outB)
  return lb + BF
}

/-- Specification of `lpRunRefBandSkelBuild`. -/
def lpRunRefBandSkelBuildSpec (w : ℕ) : Spec LpRunRefBandSkelBuildInput where
  pre := fun x args =>
    ⨆ (pInX : ℕ) (pInG1 : ℕ) (pInY : ℕ) (pInG2 : ℕ) (pInR : ℕ) (pInL : ℕ)
      (outB : ℕ) (pWk : ℕ),
      ⌜args = [x.x1, x.xR, x.yR, x.y1, pInX, x.inX.length, pInG1, x.inG1.length,
          pInY, x.inY.length, pInG2, x.inG2.length, pInR, x.inR.length, pInL, x.inL.length,
          outB, pWk] ∧
        (∀ c ∈ [x.x1, x.xR, x.yR, x.y1], c + 1 < 2 ^ w) ∧
        (∀ u ∈ x.flatL, u + 1 < 2 ^ w) ∧
        pInX + x.inX.length < 2 ^ w ∧ pInG1 + x.inG1.length < 2 ^ w ∧
        pInY + x.inY.length < 2 ^ w ∧ pInG2 + x.inG2.length < 2 ^ w ∧
        pInR + x.inR.length < 2 ^ w ∧ pInL + x.inL.length < 2 ^ w ∧
        outB + (1 + 4 * x.BF) < 2 ^ w ∧
        pWk + (59 + x.flatL.length + 4 * x.BF) < 2 ^ w ∧
        x.BF + 4 < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.list pInX x.inX * Assn.list pInG1 x.inG1 *
      Assn.list pInY x.inY * Assn.list pInG2 x.inG2 *
      Assn.list pInR x.inR * Assn.list pInL x.inL *
      Assn.free outB (1 + 4 * x.BF) *
      Assn.free pWk (59 + x.flatL.length + 4 * x.BF)
  post := fun x args ret =>
    ⨆ (pInX : ℕ) (pInG1 : ℕ) (pInY : ℕ) (pInG2 : ℕ) (pInR : ℕ) (pInL : ℕ)
      (outB : ℕ) (pWk : ℕ),
      ⌜args = [x.x1, x.xR, x.yR, x.y1, pInX, x.inX.length, pInG1, x.inG1.length,
          pInY, x.inY.length, pInG2, x.inG2.length, pInR, x.inR.length, pInL, x.inL.length,
          outB, pWk] ∧
        ret = pWk + (59 + x.flatL.length + 4 * x.BF)⌝ *
      Assn.list pInX x.inX * Assn.list pInG1 x.inG1 *
      Assn.list pInY x.inY * Assn.list pInG2 x.inG2 *
      Assn.list pInR x.inR * Assn.list pInL x.inL *
      Assn.list outB x.B.encode

/-- Cost of `lpRunRefBandSkelBuild`: linear in `flatLen`. -/
def lpRunRefBandSkelBuildCost (flatLen : ℕ) : ℕ := 1100 * flatLen + 7500

/-! ## 3. `lpRunRefBandSkel`: combined Stage (c) gap & skeleton builder -/

/-- Free heap space (words from `hp`) used by `lpRunRefBandSkel`. -/
def lpRunRefBandSkelSpace (x : LpRunRefBandSkelInput) : ℕ :=
  x.inG1.length + x.inG2.length + (1 + 4 * x.BF) + x.Ω.length + 59 + x.flatL.length + 4 * x.BF

/-- Explicit linear time bound of `lpRunRefBandSkel`. -/
def lpRunRefBandSkelCost (x : LpRunRefBandSkelInput) : ℕ :=
  600 * x.Ω.length + 1200 * x.flatL.length + 8200

/-- Compute `shift`, `inG1`, `inG2`, `x1_face`, and `B.encode` (`planarBandSkelDet`).
Writes `[shift, |inG1|, |inG2|, x1_face, pInG1, pInG2, outB, B.F]` at `pMeta` and returns
`hp + lpRunRefBandSkelSpace x`. -/
wram_def lpRunRefBandSkel (gapsP buildP : ℕ)
    (pOmG, omLen, holeOut, pAT0, pAT1, x1, xR, yR, y1,
      pInX, lenInX, pInY, lenInY, pInR, lenInR, pInL, lenInL, pMeta, hp) {
  gTot := omLen - 4 - lenInX - lenInY
  flatLen := omLen - 4 + lenInR + lenInL
  BF := 24 + 4 * flatLen
  outB := hp + gTot
  pRot := outB + 1 + 4 * BF
  pWk := pRot + omLen
  u := gapsP(pOmG, omLen, holeOut, pAT0, pAT1, x1, yR, lenInX, lenInY, pRot, hp, pMeta)
  lenG1 := mem[pMeta + 1]
  lenG2 := mem[pMeta + 2]
  pInG2 := hp + lenG1
  endHp := buildP(x1, xR, yR, y1, pInX, lenInX, hp, lenG1, pInY, lenInY, pInG2, lenG2,
    pInR, lenInR, pInL, lenInL, outB, pWk)
  mem[pMeta + 4] := hp
  mem[pMeta + 5] := pInG2
  mem[pMeta + 6] := outB
  mem[pMeta + 7] := BF
  return endHp
}

/-- Specification of `lpRunRefBandSkel`. -/
def lpRunRefBandSkelSpec (w : ℕ) : Spec LpRunRefBandSkelInput where
  pre := fun x args =>
    ⨆ (pOmG : ℕ) (pAT0 : ℕ) (pAT1 : ℕ) (pInX : ℕ) (pInY : ℕ) (pInR : ℕ) (pInL : ℕ)
      (pMeta : ℕ) (hp : ℕ),
      ⌜args = [pOmG, x.Ω.length, x.holeOut, pAT0, pAT1, x.x1, x.xR, x.yR, x.y1,
          pInX, x.inX.length, pInY, x.inY.length, pInR, x.inR.length, pInL, x.inL.length,
          pMeta, hp] ∧
        x.holeOut < x.M_A.F ∧
        x.inX.length + 2 ≤ x.iYR ∧ x.iYR + x.inY.length + 2 ≤ x.Ω.length ∧
        4 + x.inX.length + x.inG1.length + x.inY.length + x.inG2.length = x.Ω.length ∧
        (∀ c ∈ [x.x1, x.xR, x.yR, x.y1], c + 1 < 2 ^ w) ∧
        (∀ u ∈ x.flatL, u + 1 < 2 ^ w) ∧
        pOmG + x.Ω.length < 2 ^ w ∧
        pAT0 + x.M_A.F < 2 ^ w ∧ pAT1 + x.M_A.F < 2 ^ w ∧
        pInX + x.inX.length < 2 ^ w ∧ pInY + x.inY.length < 2 ^ w ∧
        pInR + x.inR.length < 2 ^ w ∧ pInL + x.inL.length < 2 ^ w ∧
        pMeta + 8 < 2 ^ w ∧ hp + lpRunRefBandSkelSpace x < 2 ^ w ∧
        2 * x.Ω.length < 2 ^ w ∧ x.BF + 4 < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.list pOmG x.Ω *
      Assn.list pAT0 (mapT0Table x.M_A.toMap) *
      Assn.list pAT1 (mapT1Table x.M_A.toMap) *
      Assn.list pInX x.inX * Assn.list pInY x.inY *
      Assn.list pInR x.inR * Assn.list pInL x.inL *
      Assn.free pMeta 8 *
      Assn.free hp (lpRunRefBandSkelSpace x)
  post := fun x args ret =>
    ⨆ (pOmG : ℕ) (pAT0 : ℕ) (pAT1 : ℕ) (pInX : ℕ) (pInY : ℕ) (pInR : ℕ) (pInL : ℕ)
      (pMeta : ℕ) (hp : ℕ),
      let pInG1 := hp
      let pInG2 := hp + x.inG1.length
      let outB := hp + x.inG1.length + x.inG2.length
      ⌜args = [pOmG, x.Ω.length, x.holeOut, pAT0, pAT1, x.x1, x.xR, x.yR, x.y1,
          pInX, x.inX.length, pInY, x.inY.length, pInR, x.inR.length, pInL, x.inL.length,
          pMeta, hp] ∧
        ret = hp + lpRunRefBandSkelSpace x⌝ *
      Assn.list pOmG x.Ω *
      Assn.list pAT0 (mapT0Table x.M_A.toMap) *
      Assn.list pAT1 (mapT1Table x.M_A.toMap) *
      Assn.list pInX x.inX * Assn.list pInY x.inY *
      Assn.list pInR x.inR * Assn.list pInL x.inL *
      Assn.list pInG1 x.inG1 *
      Assn.list pInG2 x.inG2 *
      Assn.list outB x.B.encode *
      Assn.list pMeta [x.shift, x.inG1.length, x.inG2.length, x.x1Face,
        pInG1, pInG2, outB, x.BF]

end

/-! ## Private Lemmas -/

private lemma skel_copy_slice (S : List ℕ) (lo len : ℕ) :
    (List.replicate len 0).take 0 ++ (S.drop lo).take len ++ (List.replicate len 0).drop (0 + len) =
      (S.drop lo).take len := by
  simp

private lemma skel_copy_first (S : List ℕ) (tot : ℕ) :
    (List.replicate tot 0).take 0 ++ (S.drop 0).take S.length ++
      (List.replicate tot 0).drop (0 + S.length) =
    S ++ List.replicate (tot - S.length) 0 := by
  simp

private lemma skel_copy_append (pref S : List ℕ) (rem : ℕ) :
    (pref ++ List.replicate rem 0).take pref.length ++ (S.drop 0).take S.length ++
      (pref ++ List.replicate rem 0).drop (pref.length + S.length) =
    (pref ++ S) ++ List.replicate (rem - S.length) 0 := by
  have h1 : (pref ++ List.replicate rem 0).take pref.length = pref := by simp
  have h2 : (S.drop 0).take S.length = S := by simp
  have h3 : (pref ++ List.replicate rem 0).drop (pref.length + S.length) =
      List.replicate (rem - S.length) 0 := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by wr_omega), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_replicate]
  rw [h1, h2, h3, List.append_assoc]

private lemma skel_csrEdgeLists_6 (l0 l1 l2 l3 l4 l5 : List ℕ) :
    let o1 := l0.length
    let o2 := o1 + l1.length
    let o3 := o2 + l2.length
    let o4 := o3 + l3.length
    let o5 := o4 + l4.length
    let o6 := o5 + l5.length
    let offs := [0, o1, o2, o3, o4, o5, o6]
    let flat := l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5
    csrEdgeLists 6 offs flat = [l0, l1, l2, l3, l4, l5] := by
  intro o1 o2 o3 o4 o5 o6 offs flat
  have hslice : ∀ (a b c : List ℕ), ((a ++ b ++ c).drop a.length).take b.length = b := by
    intro a b c
    rw [List.append_assoc, List.drop_left, List.take_left]
  apply List.ext_getElem (by simp [csrEdgeLists])
  intro i hi1 hi2
  simp only [csrEdgeLists, List.getElem_ofFn]
  have hi : i < 6 := by simp [csrEdgeLists] at hi1; exact hi1
  interval_cases i
  · simp only [offs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Nat.sub_zero, List.drop_zero, List.getElem_cons_zero]
    have heq : flat = l0 ++ (l1 ++ l2 ++ l3 ++ l4 ++ l5) := by simp [flat, List.append_assoc]
    rw [heq, show o1 = l0.length from rfl, List.take_left]
  · simp only [offs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem_cons_succ, List.getElem_cons_zero]
    have heq : flat = l0 ++ l1 ++ (l2 ++ l3 ++ l4 ++ l5) := by simp [flat, List.append_assoc]
    rw [heq, show o2 - o1 = l1.length by wr_omega]; exact hslice l0 l1 (l2 ++ l3 ++ l4 ++ l5)
  · simp only [offs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem_cons_succ, List.getElem_cons_zero]
    have heq : flat = (l0 ++ l1) ++ l2 ++ (l3 ++ l4 ++ l5) := by simp [flat, List.append_assoc]
    have hlen : o2 = (l0 ++ l1).length := by simp [o1, o2]
    rw [heq, show o3 - o2 = l2.length by wr_omega, hlen]; exact hslice (l0 ++ l1) l2 (l3 ++ l4 ++ l5)
  · simp only [offs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem_cons_succ, List.getElem_cons_zero]
    have heq : flat = (l0 ++ l1 ++ l2) ++ l3 ++ (l4 ++ l5) := by simp [flat, List.append_assoc]
    have hlen : o3 = (l0 ++ l1 ++ l2).length := by simp [o1, o2, o3]; wr_omega
    rw [heq, show o4 - o3 = l3.length by wr_omega, hlen]; exact hslice (l0 ++ l1 ++ l2) l3 (l4 ++ l5)
  · simp only [offs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem_cons_succ, List.getElem_cons_zero]
    have heq : flat = (l0 ++ l1 ++ l2 ++ l3) ++ l4 ++ l5 := by simp [flat, List.append_assoc]
    have hlen : o4 = (l0 ++ l1 ++ l2 ++ l3).length := by simp [o1, o2, o3, o4]; wr_omega
    rw [heq, show o5 - o4 = l4.length by wr_omega, hlen]; exact hslice (l0 ++ l1 ++ l2 ++ l3) l4 l5
  · simp only [offs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.getElem_cons_succ, List.getElem_cons_zero]
    have heq : flat = (l0 ++ l1 ++ l2 ++ l3 ++ l4) ++ l5 ++ [] := by simp [flat, List.append_assoc]
    have hlen : o5 = (l0 ++ l1 ++ l2 ++ l3 ++ l4).length := by simp [o1, o2, o3, o4, o5]; wr_omega
    rw [heq, show o6 - o5 = l5.length by wr_omega, hlen]; exact hslice (l0 ++ l1 ++ l2 ++ l3 ++ l4) l5 []

private lemma planarBaseVCls_lt : ∀ z < 24, planarBaseVCls.getD z 0 < 4 := by decide

private lemma skel_build_free_split (pWk flatLen BF : ℕ) :
    Assn.free pWk (59 + flatLen + 4 * BF) =
      Assn.free pWk 24 *
      Assn.free (pWk + 24) 24 *
      Assn.list (pWk + 24 + 24) [0, 0, 0, 0] *
      Assn.list (pWk + 24 + 24 + 4) [0, 0, 0, 0] *
      Assn.list (pWk + 24 + 24 + 4 + 4) [0, 0, 0] *
      Assn.free (pWk + 24 + 24 + 4 + 7) flatLen *
      Assn.free (pWk + 24 + 24 + 4 + 7 + flatLen) BF *
      Assn.free (pWk + 24 + 24 + 4 + 7 + flatLen + BF) BF *
      Assn.free (pWk + 24 + 24 + 4 + 7 + flatLen + BF + BF) BF *
      Assn.free (pWk + 24 + 24 + 4 + 7 + flatLen + BF + BF + BF) BF := by
  rw [show 59 + flatLen + 4 * BF = 24 + 24 + 4 + 7 + flatLen + BF + BF + BF + BF by wr_omega]
  simp only [Assn.free_add']
  have h7 : Assn.free (pWk + 24 + 24 + 4) 7 =
      Assn.list (pWk + 24 + 24 + 4) [0, 0, 0, 0] * Assn.list (pWk + 24 + 24 + 4 + 4) [0, 0, 0] := by
    rw [show (7 : ℕ) = 4 + 3 from rfl, Assn.free_add']; rfl
  simp only [← Nat.add_assoc] at *
  rw [h7]
  simp only [mul_assoc]
  rfl

/-! ## Verification Theorems -/

set_option maxHeartbeats 800000 in
public theorem lpRunRefBandSkelGaps_meets {w : ℕ} {p : Program}
    {fn findIdxP rotCopyP copyOffP walkFaceP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandSkelGaps findIdxP rotCopyP copyOffP walkFaceP))
    (hFind : Meets w p findIdxP ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length))
    (hRot : Meets w p rotCopyP ((cropRotateCopySpec w).withCost fun x _ => cropRotateCopyCost x.1.length))
    (hCopy : Meets w p copyOffP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20))
    (hWalk : Meets w p walkFaceP ((lcWalkFaceSpec w).withCost fun x _ => lcWalkFaceCost x.2.2.2)) :
    Meets w p fn ((lpRunRefBandSkelGapsSpec w).withCost fun x _ => lpRunRefBandSkelGapsCost x.Ω.length) := by
  sep_enter x with hHoleLt hSl1 hSl2 hOmEq hpOm hpT0 hpT1 hpRot hpG1 hpMeta h2Om hw4
  dsimp only [lpRunRefBandSkelGapsCost] at *
  wr_set shift := x.shift with hshDef
  wr_set rotΩ := x.rotΩ with hrotDef
  wr_set iYR := x.iYR with hiYRDef
  wr_set inG1 := x.inG1 with hG1Def
  wr_set inG2 := x.inG2 with hG2Def
  have hshLe : shift ≤ x.Ω.length := List.idxOf_le_length
  have hrotLen : rotΩ.length = x.Ω.length := List.length_rotate x.Ω shift
  have hG1Len : inG1.length = iYR - (x.inX.length + 2) := by
    simp only [hG1Def, LpRunRefBandSkelInput.inG1, lcSlice, List.length_take, List.length_drop,
      ← hrotDef, hrotLen, ← hiYRDef]; wr_omega
  have hG2Len : inG2.length = x.Ω.length - (iYR + x.inY.length + 2) := by
    simp only [hG2Def, LpRunRefBandSkelInput.inG2, List.length_drop, ← hrotDef, hrotLen, ← hiYRDef]
  have hG1Eq : (rotΩ.drop (x.inX.length + 2)).take inG1.length = inG1 := by rw [hG1Len]; rfl
  have hG2Eq : (rotΩ.drop (iYR + x.inY.length + 2)).take inG2.length = inG2 := by
    rw [hG2Len, ← hrotLen, ← List.length_drop, List.take_length]; rfl
  have hx1FaceEq : (x.M_A.faceStep^[shift] ⟨x.holeOut, hHoleLt⟩).1 = x.x1Face := by
    unfold LpRunRefBandSkelInput.x1Face; rw [dite_eq_left hHoleLt]
  have hmapT0 : mapT0Table x.M_A.toMap = tab x.M_A.F x.M_A.t0N := mapT0Table_eq_tab _
  have hmapT1 : mapT1Table x.M_A.toMap = tab x.M_A.F x.M_A.t1N := mapT1Table_eq_tab _
  sep_apply (show Assn.free pInG1 (inG1.length + inG2.length) =
      Assn.list pInG1 (List.replicate inG1.length 0) *
      Assn.list (pInG1 + inG1.length) (List.replicate inG2.length 0) by
    rw [Assn.free_add']; rfl)
  sep_apply (show Assn.free pMeta 4 = Assn.list pMeta [0, 0, 0, 0] from rfl)
  sep_apply (show Assn.list pAT0 (mapT0Table x.M_A.toMap) = Assn.list pAT0 (tab x.M_A.F x.M_A.t0N)
    from congrArg (Assn.list pAT0) hmapT0)
  sep_apply (show Assn.list pAT1 (mapT1Table x.M_A.toMap) = Assn.list pAT1 (tab x.M_A.F x.M_A.t1N)
    from congrArg (Assn.list pAT1) hmapT1)
  sep_step from (x.Ω, x.x1)
  try subst shift_1
  sep_step from (⟨x.M_A.toMap, x.M_A.F, ⟨x.holeOut, hHoleLt⟩, shift⟩ : Σ M : Map, ℕ × Fin M.F × ℕ)
  rw [hx1FaceEq] at hx1f; subst x1f
  sep_step from (x.Ω, shift)
  sep_step from (rotΩ, x.yR)
  have hiYR_rfl : rotΩ.idxOf x.yR = iYR := rfl
  rw [hiYR_rfl] at hiYR_1; subst iYR_1
  sep_step; rw [← hG1Len] at hlenG1; subst lenG1
  sep_step; rw [← hG2Len] at hlenG2; subst lenG2
  sep_step
  sep_step from (rotΩ, x.inX.length + 2, inG1.length, List.replicate inG1.length 0, 0)
  rw [skel_copy_slice rotΩ (x.inX.length + 2) inG1.length, hG1Eq]
  sep_step from (rotΩ, iYR + x.inY.length + 2, inG2.length, List.replicate inG2.length 0, 0)
  rw [skel_copy_slice rotΩ (iYR + x.inY.length + 2) inG2.length, hG2Eq]
  sep_step; sep_step; sep_step; sep_step
  simp only [List.set_cons_zero, List.set_cons_succ]
  sep_apply (show Assn.list pAT0 (tab x.M_A.F x.M_A.t0N) = Assn.list pAT0 (mapT0Table x.M_A.toMap)
    from congrArg (Assn.list pAT0) hmapT0.symm)
  sep_apply (show Assn.list pAT1 (tab x.M_A.F x.M_A.t1N) = Assn.list pAT1 (mapT1Table x.M_A.toMap)
    from congrArg (Assn.list pAT1) hmapT1.symm)
  dsimp only [cropFindIdxCost, cropRotateCopyCost, lcWalkFaceCost] at *
  sep_run

set_option maxHeartbeats 1200000 in
public theorem lpRunRefBandSkelBuild_meets {w : ℕ} {p : Program}
    {fn copyOffP initBaseP buildSkelP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandSkelBuild copyOffP initBaseP buildSkelP))
    (hCopy : Meets w p copyOffP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20))
    (hBase : Meets w p initBaseP ((lpRunRefBandInitBaseSpec w).withCost fun _ _ => lpRunRefBandInitBaseCost))
    (hSkel : Meets w p buildSkelP ((bandBuildSkelMainSpec w).withCost fun x _ =>
      1100 * x.2.1 + 900 * x.2.2.2.2.2.2.2.length + 200)) :
    Meets w p fn ((lpRunRefBandSkelBuildSpec w).withCost fun x _ =>
      lpRunRefBandSkelBuildCost x.flatL.length) := by
  sep_enter x with hCnrLt hFlatLt hpX hpG1 hpY hpG2 hpR hpL houtB hpWk hBFw hw24
  dsimp only [lpRunRefBandSkelBuildCost] at *
  wr_set flatL := x.flatL with hflatDef
  wr_set BF := x.BF with hBFDef
  have hflatLen : flatL.length = x.inX.length + x.inG1.length + x.inY.length + x.inG2.length +
      x.inR.length + x.inL.length := by
    simp only [hflatDef, LpRunRefBandSkelBuildInput.flatL, List.length_append]
  have hBFdef : 24 + 4 * flatL.length = BF := rfl
  sep_apply (skel_build_free_split pWk flatL.length BF)
  sep_step; sep_step; sep_step; sep_step; sep_step
  subst o5 o4 o3 o2 o1
  sep_step; rw [← hflatLen] at hflatLen_1; subst flatLen
  sep_step; rw [hBFdef] at hBF_1; subst BF_1
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from ()
  sep_step; sep_step; sep_step; sep_step
  simp only [List.set_cons_zero]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.set_cons_zero]
  wr_set offsL : List ℕ := [0, x.inX.length, x.inX.length + x.inG1.length,
    x.inX.length + x.inG1.length + x.inY.length,
    x.inX.length + x.inG1.length + x.inY.length + x.inG2.length,
    x.inX.length + x.inG1.length + x.inY.length + x.inG2.length + x.inR.length, flatL.length]
  sep_apply (show Assn.list (pWk + 24 + 24 + 4)
        [0, x.inX.length, x.inX.length + x.inG1.length,
          x.inX.length + x.inG1.length + x.inY.length] *
      Assn.list (pWk + 24 + 24 + 4 + 4)
        [x.inX.length + x.inG1.length + x.inY.length + x.inG2.length,
          x.inX.length + x.inG1.length + x.inY.length + x.inG2.length + x.inR.length,
          flatL.length] =
      Assn.list (pWk + 24 + 24 + 4) offsL by
    rw [show pWk + 24 + 24 + 4 + 4 = (pWk + 24 + 24 + 4) +
      [0, x.inX.length, x.inX.length + x.inG1.length,
        x.inX.length + x.inG1.length + x.inY.length].length from rfl, ← Assn.list_append]; rfl)
  sep_apply (show Assn.free (pWk + 24 + 24 + 4 + 7) flatL.length =
      Assn.list (pWk + 24 + 24 + 4 + 7) (List.replicate flatL.length 0) from rfl)
  sep_step from (x.inX, 0, x.inX.length, List.replicate flatL.length 0, 0)
  rw [skel_copy_first x.inX flatL.length]
  sep_step from (x.inG1, 0, x.inG1.length,
    x.inX ++ List.replicate (flatL.length - x.inX.length) 0, x.inX.length)
  rw [skel_copy_append x.inX x.inG1 (flatL.length - x.inX.length)]
  have hL2 : (x.inX ++ x.inG1).length = x.inX.length + x.inG1.length := by simp
  sep_step from (x.inY, 0, x.inY.length,
    (x.inX ++ x.inG1) ++ List.replicate (flatL.length - x.inX.length - x.inG1.length) 0,
    x.inX.length + x.inG1.length)
  rw [← hL2, skel_copy_append (x.inX ++ x.inG1) x.inY _, hL2]
  have hL3 : (x.inX ++ x.inG1 ++ x.inY).length = x.inX.length + x.inG1.length + x.inY.length := by simp; wr_omega
  sep_step from (x.inG2, 0, x.inG2.length,
    (x.inX ++ x.inG1 ++ x.inY) ++ List.replicate (flatL.length - x.inX.length - x.inG1.length - x.inY.length) 0,
    x.inX.length + x.inG1.length + x.inY.length)
  rw [← hL3, skel_copy_append (x.inX ++ x.inG1 ++ x.inY) x.inG2 _, hL3]
  have hL4 : (x.inX ++ x.inG1 ++ x.inY ++ x.inG2).length =
      x.inX.length + x.inG1.length + x.inY.length + x.inG2.length := by simp; wr_omega
  sep_step from (x.inR, 0, x.inR.length,
    (x.inX ++ x.inG1 ++ x.inY ++ x.inG2) ++
      List.replicate (flatL.length - x.inX.length - x.inG1.length - x.inY.length - x.inG2.length) 0,
    x.inX.length + x.inG1.length + x.inY.length + x.inG2.length)
  rw [← hL4, skel_copy_append (x.inX ++ x.inG1 ++ x.inY ++ x.inG2) x.inR _, hL4]
  have hL5 : (x.inX ++ x.inG1 ++ x.inY ++ x.inG2 ++ x.inR).length =
      x.inX.length + x.inG1.length + x.inY.length + x.inG2.length + x.inR.length := by simp; wr_omega
  sep_step from (x.inL, 0, x.inL.length,
    (x.inX ++ x.inG1 ++ x.inY ++ x.inG2 ++ x.inR) ++
      List.replicate (flatL.length - x.inX.length - x.inG1.length - x.inY.length - x.inG2.length - x.inR.length) 0,
    x.inX.length + x.inG1.length + x.inY.length + x.inG2.length + x.inR.length)
  rw [← hL5, skel_copy_append (x.inX ++ x.inG1 ++ x.inY ++ x.inG2 ++ x.inR) x.inL _,
    show flatL.length - x.inX.length - x.inG1.length - x.inY.length - x.inG2.length - x.inR.length - x.inL.length = 0 by wr_omega,
    List.replicate_zero, List.append_nil]
  have hmono : ∀ e < 6, offsL.getD e 0 ≤ offsL.getD (e + 1) 0 := by
    intro e he
    interval_cases e
    all_goals (simp only [offsL, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]; wr_omega)
  have hcsr : csrEdgeLists 6 offsL flatL = [x.inX, x.inG1, x.inY, x.inG2, x.inR, x.inL] := by
    have h6 := skel_csrEdgeLists_6 x.inX x.inG1 x.inY x.inG2 x.inR x.inL
    dsimp only at h6
    have hoffsEq : offsL = [0, x.inX.length, x.inX.length + x.inG1.length,
        x.inX.length + x.inG1.length + x.inY.length,
        x.inX.length + x.inG1.length + x.inY.length + x.inG2.length,
        x.inX.length + x.inG1.length + x.inY.length + x.inG2.length + x.inR.length,
        x.inX.length + x.inG1.length + x.inY.length + x.inG2.length + x.inR.length + x.inL.length] := by
      simp only [offsL, hflatLen]
    rw [hoffsEq, hflatDef, LpRunRefBandSkelBuildInput.flatL]
    exact h6
  have hcan : IsCanonicalBaseMap planarBaseMap 6 := planarBaseMap_canonical
  have ht1eq : ∀ z < 24, planarBaseT1.getD z 0 = planarBaseMap.t1N z := planarBaseT1_eq
  have hvlt : ∀ z < 24, planarBaseVCls.getD z 0 < [x.x1, x.xR, x.yR, x.y1].length :=
    planarBaseVCls_lt
  -- base tables and offsets fit in a word
  have hT1W : pWk + planarBaseT1.length < 2 ^ w := by
    have : planarBaseT1.length = 24 := by decide
    wr_omega
  have hVCW : pWk + 24 + planarBaseVCls.length < 2 ^ w := by
    have : planarBaseVCls.length = 24 := by decide
    wr_omega
  have hOffsW : pCnr + 4 + offsL.length < 2 ^ w := by
    have : offsL.length = 7 := rfl
    wr_omega
  sep_step from (planarBaseMap, 6, BF, planarBaseT1, planarBaseVCls, [x.x1, x.xR, x.yR, x.y1],
    offsL, flatL)
  have hB_le : 4 * (csrEdgeLists 6 offsL flatL).length ≤ planarBaseMap.F := by
    simp [csrEdgeLists]
  rw [dite_eq_left hB_le]
  have hBeq : mkBandSkelDet planarBaseMap planarBaseVCls [x.x1, x.xR, x.yR, x.y1]
      (csrEdgeLists 6 offsL flatL) hB_le = x.B := by
    unfold LpRunRefBandSkelBuildInput.B planarBandSkelDet
    simp only [hcsr]
  rw [hBeq]
  dsimp only [lpRunRefBandInitBaseCost, flatL, BF] at *
  sep_run

set_option maxHeartbeats 800000 in
public theorem lpRunRefBandSkel_meets {w : ℕ} {p : Program} {fn gapsP buildP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandSkel gapsP buildP))
    (hGaps : Meets w p gapsP ((lpRunRefBandSkelGapsSpec w).withCost fun x _ =>
      lpRunRefBandSkelGapsCost x.Ω.length))
    (hBuild : Meets w p buildP ((lpRunRefBandSkelBuildSpec w).withCost fun x _ =>
      lpRunRefBandSkelBuildCost x.flatL.length)) :
    Meets w p fn ((lpRunRefBandSkelSpec w).withCost fun x _ => lpRunRefBandSkelCost x) := by
  sep_enter x with hHoleLt hSl1 hSl2 hOmEq hCnrLt hFlatLt hpOm hpT0 hpT1
    hpX hpY hpR hpL hpMeta hhp h2Om hBFw hw24
  dsimp only [lpRunRefBandSkelCost, lpRunRefBandSkelSpace] at *
  have hgTot : x.Ω.length - 4 - x.inX.length - x.inY.length = x.inG1.length + x.inG2.length := by wr_omega
  have hflatLen : x.flatL.length = x.inX.length + x.inG1.length + x.inY.length + x.inG2.length +
      x.inR.length + x.inL.length := by
    simp only [LpRunRefBandSkelInput.flatL, List.length_append]
  have hflatEq : x.Ω.length - 4 + x.inR.length + x.inL.length = x.flatL.length := by wr_omega
  have hBFdef : 24 + 4 * x.flatL.length = x.BF := rfl
  sep_apply (show Assn.free pMeta 8 = Assn.free pMeta 4 * Assn.list (pMeta + 4) [0, 0, 0, 0] by
    rw [show Assn.list (pMeta + 4) [0, 0, 0, 0] = Assn.free (pMeta + 4) 4 from rfl, ← Assn.free_add'])
  sep_apply (show Assn.free hp_1 (x.inG1.length + x.inG2.length + (1 + 4 * x.BF) + x.Ω.length +
        59 + x.flatL.length + 4 * x.BF) =
      Assn.free hp_1 (x.inG1.length + x.inG2.length) *
      Assn.free (hp_1 + (x.inG1.length + x.inG2.length)) (1 + 4 * x.BF) *
      Assn.free (hp_1 + (x.inG1.length + x.inG2.length) + 1 + 4 * x.BF) x.Ω.length *
      Assn.free (hp_1 + (x.inG1.length + x.inG2.length) + 1 + 4 * x.BF + x.Ω.length)
        (59 + x.flatL.length + 4 * x.BF) by
    have hjoin : ∀ a m n, Assn.free a m * Assn.free (a + m) n = Assn.free a (m + n) :=
      fun a m n => (Assn.free_add' a m n).symm
    rw [show hp_1 + (x.inG1.length + x.inG2.length) + 1 + 4 * x.BF + x.Ω.length =
        hp_1 + ((x.inG1.length + x.inG2.length) + (1 + 4 * x.BF) + x.Ω.length) by wr_omega]
    rw [show hp_1 + (x.inG1.length + x.inG2.length) + 1 + 4 * x.BF =
        hp_1 + ((x.inG1.length + x.inG2.length) + (1 + 4 * x.BF)) by wr_omega]
    rw [hjoin, hjoin, hjoin]; congr 1; wr_omega)
  sep_step; rw [hgTot] at hgTot_1; subst gTot
  sep_step; rw [hflatEq] at hflatLen_1; subst flatLen
  sep_step; rw [hBFdef] at hBF; subst BF
  sep_step; sep_step; sep_step
  subst pWk pRot outB
  sep_step from x
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenG1; subst lenG1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenG2; subst lenG2
  sep_step; subst pInG2
  let xb : LpRunRefBandSkelBuildInput :=
    ⟨x.x1, x.xR, x.yR, x.y1, x.inX, x.inG1, x.inY, x.inG2, x.inR, x.inL⟩
  have hxbL : xb.flatL.length = x.flatL.length := rfl
  have hxbF : xb.BF = x.BF := rfl
  have hxbG2 : xb.inG2.length = x.inG2.length := rfl
  sep_apply (show Assn.free (hp_1 + (x.inG1.length + x.inG2.length)) (1 + 4 * x.BF) =
      Assn.free (hp_1 + (x.inG1.length + x.inG2.length)) (1 + 4 * xb.BF) from rfl)
  sep_apply (show Assn.free (hp_1 + (x.inG1.length + x.inG2.length) + 1 + 4 * x.BF + x.Ω.length)
        (59 + x.flatL.length + 4 * x.BF) =
      Assn.free (hp_1 + (x.inG1.length + x.inG2.length) + 1 + 4 * x.BF + x.Ω.length)
        (59 + xb.flatL.length + 4 * xb.BF) from rfl)
  sep_step from xb
  sep_apply (show Assn.list (hp_1 + (x.inG1.length + x.inG2.length)) xb.B.encode =
      Assn.list (hp_1 + (x.inG1.length + x.inG2.length)) x.B.encode from rfl)
  sep_step; sep_step; sep_step; sep_step
  simp only [List.set_cons_zero, List.set_cons_succ]
  sep_apply (show Assn.list pMeta [x.shift, x.inG1.length, x.inG2.length, x.x1Face] *
      Assn.list (pMeta + 4) [hp_1, hp_1 + x.inG1.length, hp_1 + (x.inG1.length + x.inG2.length), x.BF] =
      Assn.list pMeta [x.shift, x.inG1.length, x.inG2.length, x.x1Face,
        hp_1, hp_1 + x.inG1.length, hp_1 + x.inG1.length + x.inG2.length, x.BF] by
    rw [show pMeta + 4 = pMeta + [x.shift, x.inG1.length, x.inG2.length, x.x1Face].length from rfl,
      ← Assn.list_append, show hp_1 + (x.inG1.length + x.inG2.length) = hp_1 + x.inG1.length + x.inG2.length by wr_omega]; rfl)
  sep_apply (show Assn.list (hp_1 + (x.inG1.length + x.inG2.length)) x.B.encode =
      Assn.list (hp_1 + x.inG1.length + x.inG2.length) x.B.encode by congr 1; wr_omega)
  dsimp only [lpRunRefBandSkelGapsCost, lpRunRefBandSkelBuildCost] at *
  sep_step
  dsimp only [lpRunRefBandSkelSpace]; wr_omega

end MinorDecomp
