/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChords
public import MinorDecomp.Nest.BandAlgoGlueRefineFilter
public import MinorDecomp.Nest.BandAlgoRectMain
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Glue Procedures for Chord Pieces

Middle-layer deterministic Word-RAM procedures for `lcBuildChordPieces`:

1. `lcCopySlice` / `lcCopySlice_meets`: safe forward or reversed copy of `lcSlice src lo hi`
   for arbitrary `lo, hi ≤ |src|` (handles `hi ≤ lo` without underflow).
2. `lcMinMax` / `lcMinMax_meets`: `O(1)` min/max helper.
3. `lcCrossBanks` / `lcCrossBanks_meets`: builds `Xb, Yb, inG1, inG2, Ωc, Λ, fa` matching
   `letterCrossSphereDet`.
4. `lcTraceAndPeelChord` / `lcTraceAndPeelChord_meets`: runs `"bandTraceRail"`, `lcChordPiece`
  , and `lcGlueFlag` on one chord, producing `(Φ, nds)`, the peeled piece tables,
   `side`, `otn`, and the glue flag `g`.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std Nest MinorDecomp.Wall

/-! ## 1. `lcCopySlice` and `lcMinMax` -/

@[expose] public section

/-- Copy `lcSlice src lo hi` (or its reverse when `rev ≠ 0`) into `pDst + dOff`, safely handling
`hi ≤ lo` by writing `0` words. Returns `hi - lo`. -/
wram_def lcCopySlice (copyRev : ℕ) (pSrc, lo, hi, pDst, dOff, rev) {
  if lo < hi {
    len := hi - lo
    r0 := copyRev(pSrc, lo, len, pDst, dOff, rev)
    return len
  } else {
    return 0
  }
}

/-- Input of `lcCopySlice`. -/
structure LcCopySliceInput where
  src : List ℕ
  lo : ℕ
  hi : ℕ
  dst : List ℕ
  dOff : ℕ
  rev : ℕ

/-- Specification of `lcCopySlice`: replaces `[dOff, dOff + (hi - lo))` in `dst` by
`lcSlice src lo hi` (reversed if `rev ≠ 0`) and returns `hi - lo`. -/
def lcCopySliceSpec (w : ℕ) : Spec LcCopySliceInput where
  pre := fun x args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, x.lo, x.hi, pDst, x.dOff, x.rev] ∧
        x.lo ≤ x.src.length ∧ x.hi ≤ x.src.length ∧ x.dOff + (x.hi - x.lo) ≤ x.dst.length ∧
        pSrc + x.src.length < 2 ^ w ∧ pDst + x.dst.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pSrc x.src * Assn.list pDst x.dst
  post := fun x args ret =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      let sl := lcSlice x.src x.lo x.hi
      let X := if x.rev = 0 then sl else sl.reverse
      ⌜args = [pSrc, x.lo, x.hi, pDst, x.dOff, x.rev] ∧ ret = x.hi - x.lo⌝ *
      Assn.list pSrc x.src *
      Assn.list pDst (x.dst.take x.dOff ++ X ++ x.dst.drop (x.dOff + (x.hi - x.lo)))

/-- Cost of `lcCopySlice`: `O((hi - lo) + 1)`. -/
def lcCopySliceCost (lo hi : ℕ) : ℕ := 60 * (hi - lo) + 60

/-- Return `min a b` if `mode = 0`, else `max a b`. -/
wram_def lcMinMax (a, b, mode) {
  if mode == 0 {
    if a < b {
      return a
    } else {
      return b
    }
  } else {
    if a < b {
      return b
    } else {
      return a
    }
  }
}

/-- Specification of `lcMinMax`. -/
def lcMinMaxSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun ⟨a, b, mode⟩ args =>
    ⌜args = [a, b, mode] ∧ a < 2 ^ w ∧ b < 2 ^ w ∧ mode < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun ⟨a, b, mode⟩ args ret =>
    ⌜args = [a, b, mode] ∧ ret = if mode = 0 then min a b else max a b⌝

/-- Cost of `lcMinMax`: `O(1)`. -/
def lcMinMaxCost : ℕ := 30

end

public theorem lcSlice_length {l : List ℕ} {lo hi : ℕ} (hlo : lo ≤ l.length) (hhi : hi ≤ l.length) :
    (lcSlice l lo hi).length = hi - lo := by
  simp only [lcSlice, List.length_take, List.length_drop]; wr_omega

public theorem lcCopySlice_meets {w : ℕ} {p : Program} {fn copyRev : ℕ}
    (hp : p.procs[fn]? = some (lcCopySlice copyRev))
    (hcr : Meets w p copyRev ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lcCopySliceSpec w).withCost fun x _ => lcCopySliceCost x.lo x.hi) := by
  sep_enter x with hlo hhi hdL hpS hpD hw
  rcases x with ⟨src, lo, hi, dst, dOff, rev⟩
  dsimp only [lcCopySliceCost] at *
  sep_step
  · sep_step
    sep_step from (⟨src, lo, hi - lo, dst, dOff, rev⟩ : CopyRevSliceInput)
    dsimp only [lcCopyRevSliceCost]
    sep_run
  · have hzero : hi - lo = 0 := by wr_omega
    have hsl : lcSlice src lo hi = [] := by simp [lcSlice, hzero]
    have hX : (if rev = 0 then lcSlice src lo hi else (lcSlice src lo hi).reverse) = [] := by
      simp [hsl]
    have hdst : dst.take dOff ++ [] ++ dst.drop (dOff + 0) = dst := by simp
    sep_step

public theorem lcMinMax_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcMinMax) :
    Meets w p fn ((lcMinMaxSpec w).withCost fun _ _ => lcMinMaxCost) := by
  sep_enter ⟨a, b, mode⟩ with ha hb hm hw1
  dsimp only [lcMinMaxCost] at *
  sep_step
  · sep_step
    · sep_run; split_ifs; wr_omega
    · sep_run
  · sep_step
    · sep_run; split_ifs <;> wr_omega
    · sep_run

/-! ## 2. `lcBuildBank`, `lcConcat4`, and `lcCrossBanks` -/

@[expose] public section

/-- Write `[x1] ++ (if rev = 0 then inL else inL.reverse) ++ [xR]` to `pOut` and return `lenIn + 2`. -/
wram_def lcBuildBank (copyRev : ℕ) (x1, pIn, lenIn, rev, xR, pOut) {
  mem[pOut + 0] := x1
  r := copyRev(pIn, 0, lenIn, pOut, 1, rev)
  mem[pOut + (lenIn + 1)] := xR
  return lenIn + 2
}

/-- Specification of `lcBuildBank`. -/
def lcBuildBankSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ × ℕ) where
  pre := fun ⟨x1, inL, rev, xR⟩ args =>
    ⨆ (pIn : ℕ) (pOut : ℕ),
      ⌜args = [x1, pIn, inL.length, rev, xR, pOut] ∧
        pIn + inL.length < 2 ^ w ∧ pOut + (inL.length + 2) < 2 ^ w ∧
        x1 < 2 ^ w ∧ xR < 2 ^ w ∧ rev < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pIn inL * Assn.free pOut (inL.length + 2)
  post := fun ⟨x1, inL, rev, xR⟩ args ret =>
    ⨆ (pIn : ℕ) (pOut : ℕ),
      ⌜args = [x1, pIn, inL.length, rev, xR, pOut] ∧ ret = inL.length + 2⌝ *
      Assn.list pIn inL * Assn.list pOut ([x1] ++ (if rev = 0 then inL else inL.reverse) ++ [xR])

/-- Cost of `lcBuildBank`: `O(|inL| + 1)`. -/
def lcBuildBankCost (lenIn : ℕ) : ℕ :=
  lcCopyRevSliceCost lenIn + 80

/-- Input of `lcConcat4`. -/
structure Concat4Input where
  A : List ℕ
  B : List ℕ
  C : List ℕ
  revC : ℕ
  D : List ℕ

/-- Concatenate `A ++ B ++ (if revC = 0 then C else C.reverse) ++ D` into `pOut`. -/
wram_def lcConcat4 (copyRev : ℕ) (pA, lenA, pB, lenB, pC, lenC, revC, pD, lenD, pOut) {
  r0 := copyRev(pA, 0, lenA, pOut, 0, 0)
  r1 := copyRev(pB, 0, lenB, pOut, lenA, 0)
  r2 := copyRev(pC, 0, lenC, pOut, lenA + lenB, revC)
  r3 := copyRev(pD, 0, lenD, pOut, lenA + lenB + lenC, 0)
  return lenA + lenB + lenC + lenD
}

/-- Specification of `lcConcat4`. -/
def lcConcat4Spec (w : ℕ) : Spec Concat4Input where
  pre := fun x args =>
    ⨆ (pA : ℕ) (pB : ℕ) (pC : ℕ) (pD : ℕ) (pOut : ℕ),
      let tot := x.A.length + x.B.length + x.C.length + x.D.length
      ⌜args = [pA, x.A.length, pB, x.B.length, pC, x.C.length, x.revC, pD, x.D.length, pOut] ∧
        pA + x.A.length < 2 ^ w ∧ pB + x.B.length < 2 ^ w ∧
        pC + x.C.length < 2 ^ w ∧ pD + x.D.length < 2 ^ w ∧
        pOut + tot < 2 ^ w ∧ x.revC < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pA x.A * Assn.list pB x.B * Assn.list pC x.C * Assn.list pD x.D *
      Assn.free pOut tot
  post := fun x args ret =>
    ⨆ (pA : ℕ) (pB : ℕ) (pC : ℕ) (pD : ℕ) (pOut : ℕ),
      let C' := if x.revC = 0 then x.C else x.C.reverse
      ⌜args = [pA, x.A.length, pB, x.B.length, pC, x.C.length, x.revC, pD, x.D.length, pOut] ∧
        ret = x.A.length + x.B.length + x.C.length + x.D.length⌝ *
      Assn.list pA x.A * Assn.list pB x.B * Assn.list pC x.C * Assn.list pD x.D *
      Assn.list pOut (x.A ++ x.B ++ C' ++ x.D)

/-- Cost of `lcConcat4`: `O(|A| + |B| + |C| + |D| + 1)`. -/
def lcConcat4Cost (x : Concat4Input) : ℕ :=
  lcCopyRevSliceCost x.A.length + lcCopyRevSliceCost x.B.length +
    lcCopyRevSliceCost x.C.length + lcCopyRevSliceCost x.D.length + 140

/-- Build `Xb, Yb, inG1, inG2, Ωc, Λ, fa` matching `letterCrossSphereDet`.
Writes `[fa, |inG1|, |inG2|]` to `pMeta` and returns `fa`. -/
wram_def lcCrossBanks (findIdx rotCopy copyRev buildBank concat4 walkFace : ℕ)
    (pOmG, lenOmG, x0, x1, xR, y1, yR, pInX, lenInX, pInY, lenInY, pInR, lenInR, pInL, lenInL,
     pT0A, pT1A, holeOut, pLOm, pXb, pYb, pInG1, pInG2, pOmC, pLam, pMeta) {
  ix0 := findIdx(pOmG, lenOmG, x0)
  r0 := rotCopy(pOmG, lenOmG, ix0, pLOm)
  a0 := findIdx(pLOm, lenOmG, x1)
  b0 := findIdx(pLOm, lenOmG, y1)
  lenXb := buildBank(x1, pInX, lenInX, 0, xR, pXb)
  lenYb := buildBank(y1, pInY, lenInY, 1, yR, pYb)
  lenG1 := b0 - (a0 + lenXb)
  r3 := copyRev(pLOm, a0 + lenXb, lenG1, pInG1, 0, 0)
  tail2 := lenOmG - (b0 + lenYb)
  r4 := copyRev(pLOm, b0 + lenYb, tail2, pInG2, 0, 0)
  r5 := copyRev(pLOm, 0, a0, pInG2, tail2, 0)
  lenG2 := tail2 + a0
  r6 := concat4(pXb, lenXb, pInG1, lenG1, pYb, lenYb, 0, pInG2, lenG2, pOmC)
  r7 := concat4(pXb, lenXb, pInR, lenInR, pYb, lenYb, 1, pInL, lenInL, pLam)
  ix1 := findIdx(pOmG, lenOmG, x1)
  fa := walkFace(pT0A, pT1A, holeOut, ix1)
  mem[pMeta + 0] := fa
  mem[pMeta + 1] := lenG1
  mem[pMeta + 2] := lenG2
  return fa
}

/-- Input of `lcCrossBanks`. -/
structure CrossBanksInput where
  Ω_g : List ℕ
  x0 : ℕ
  x1 : ℕ
  xR : ℕ
  y1 : ℕ
  yR : ℕ
  inX : List ℕ
  inY : List ℕ
  inR : List ℕ
  inL : List ℕ
  M_A : NodeMap
  hole_out : ℕ
  hHole : hole_out < M_A.F

/-- Specification of `lcCrossBanks`: writes `Xb, Yb, inG1, inG2, Ωc, Λ` and `[fa, |inG1|, |inG2|]`,
returning `fa`. -/
def lcCrossBanksSpec (w : ℕ) : Spec CrossBanksInput where
  pre := fun x args =>
    ⨆ (pOmG : ℕ) (pInX : ℕ) (pInY : ℕ) (pInR : ℕ) (pInL : ℕ) (pT0A : ℕ) (pT1A : ℕ)
      (pLOm : ℕ) (pXb : ℕ) (pYb : ℕ) (pInG1 : ℕ) (pInG2 : ℕ) (pOmC : ℕ) (pLam : ℕ) (pMeta : ℕ),
      let L_Ω := x.Ω_g.rotate (x.Ω_g.idxOf x.x0)
      let a0 := L_Ω.idxOf x.x1
      let b0 := L_Ω.idxOf x.y1
      let lenXb := x.inX.length + 2
      let lenYb := x.inY.length + 2
      let lenLam := lenXb + x.inR.length + lenYb + x.inL.length
      ⌜args = [pOmG, x.Ω_g.length, x.x0, x.x1, x.xR, x.y1, x.yR,
          pInX, x.inX.length, pInY, x.inY.length, pInR, x.inR.length, pInL, x.inL.length,
          pT0A, pT1A, x.hole_out, pLOm, pXb, pYb, pInG1, pInG2, pOmC, pLam, pMeta] ∧
        a0 + lenXb ≤ b0 ∧ b0 + lenYb ≤ x.Ω_g.length ∧
        pOmG + x.Ω_g.length < 2 ^ w ∧ pInX + x.inX.length < 2 ^ w ∧ pInY + x.inY.length < 2 ^ w ∧
        pInR + x.inR.length < 2 ^ w ∧ pInL + x.inL.length < 2 ^ w ∧
        pT0A + x.M_A.F < 2 ^ w ∧ pT1A + x.M_A.F < 2 ^ w ∧
        pLOm + x.Ω_g.length < 2 ^ w ∧ pXb + lenXb < 2 ^ w ∧ pYb + lenYb < 2 ^ w ∧
        pInG1 + x.Ω_g.length < 2 ^ w ∧ pInG2 + x.Ω_g.length < 2 ^ w ∧
        pOmC + x.Ω_g.length < 2 ^ w ∧ pLam + lenLam < 2 ^ w ∧ pMeta + 3 < 2 ^ w ∧
        2 * x.Ω_g.length + 2 < 2 ^ w ∧ x.x0 < 2 ^ w ∧ x.x1 < 2 ^ w ∧ x.xR < 2 ^ w ∧
        x.y1 < 2 ^ w ∧ x.yR < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pOmG x.Ω_g * Assn.list pInX x.inX * Assn.list pInY x.inY *
      Assn.list pInR x.inR * Assn.list pInL x.inL *
      Assn.list pT0A (mapT0Table x.M_A.toMap) * Assn.list pT1A (mapT1Table x.M_A.toMap) *
      Assn.free pLOm x.Ω_g.length * Assn.free pXb lenXb * Assn.free pYb lenYb *
      Assn.free pInG1 x.Ω_g.length * Assn.free pInG2 x.Ω_g.length *
      Assn.free pOmC x.Ω_g.length * Assn.free pLam lenLam * Assn.free pMeta 3
  post := fun x args ret =>
    ⨆ (pOmG : ℕ) (pInX : ℕ) (pInY : ℕ) (pInR : ℕ) (pInL : ℕ) (pT0A : ℕ) (pT1A : ℕ)
      (pLOm : ℕ) (pXb : ℕ) (pYb : ℕ) (pInG1 : ℕ) (pInG2 : ℕ) (pOmC : ℕ) (pLam : ℕ) (pMeta : ℕ),
      let L_Ω := x.Ω_g.rotate (x.Ω_g.idxOf x.x0)
      let a0 := L_Ω.idxOf x.x1
      let b0 := L_Ω.idxOf x.y1
      let Xb := [x.x1] ++ x.inX ++ [x.xR]
      let Yb := [x.y1] ++ x.inY.reverse ++ [x.yR]
      let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
      let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
      let Ωc := Xb ++ inG1 ++ Yb ++ inG2
      let Λ := Xb ++ x.inR ++ Yb.reverse ++ x.inL
      let fa := (x.M_A.faceStep^[x.Ω_g.idxOf x.x1] ⟨x.hole_out, x.hHole⟩).1
      ⌜args = [pOmG, x.Ω_g.length, x.x0, x.x1, x.xR, x.y1, x.yR,
          pInX, x.inX.length, pInY, x.inY.length, pInR, x.inR.length, pInL, x.inL.length,
          pT0A, pT1A, x.hole_out, pLOm, pXb, pYb, pInG1, pInG2, pOmC, pLam, pMeta] ∧
        ret = fa⌝ *
      Assn.list pOmG x.Ω_g * Assn.list pInX x.inX * Assn.list pInY x.inY *
      Assn.list pInR x.inR * Assn.list pInL x.inL *
      Assn.list pT0A (mapT0Table x.M_A.toMap) * Assn.list pT1A (mapT1Table x.M_A.toMap) *
      Assn.list pLOm L_Ω * Assn.list pXb Xb * Assn.list pYb Yb *
      Assn.list pInG1 inG1 * Assn.free (pInG1 + inG1.length) (x.Ω_g.length - inG1.length) *
      Assn.list pInG2 inG2 * Assn.free (pInG2 + inG2.length) (x.Ω_g.length - inG2.length) *
      Assn.list pOmC Ωc * Assn.list pLam Λ * Assn.list pMeta [fa, inG1.length, inG2.length]

/-- Cost of `lcCrossBanks`: `O(|Ω_g| + |inX| + |inY| + |inR| + |inL| + 1)`. -/
def lcCrossBanksCost (x : CrossBanksInput) : ℕ :=
  1100 * x.Ω_g.length + 240 * (x.inX.length + x.inY.length + x.inR.length + x.inL.length) + 2000

end

private lemma list_set_zero_rep (v k : ℕ) :
    (List.replicate (k + 1) 0).set 0 v = [v] ++ List.replicate k 0 := by
  simp [List.replicate_succ]

private lemma list_set_last_one (A : List ℕ) (v : ℕ) :
    (A ++ List.replicate 1 0).set A.length v = A ++ [v] := by
  simp

private lemma list_set3_eq (a b c : ℕ) :
    (((List.replicate 3 0).set 0 a).set 1 b).set 2 c = [a, b, c] := rfl

public theorem lcBuildBank_meets {w : ℕ} {p : Program} {fn copyRev : ℕ}
    (hp : p.procs[fn]? = some (lcBuildBank copyRev))
    (hcr : Meets w p copyRev ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lcBuildBankSpec w).withCost fun x _ => lcBuildBankCost x.2.1.length) := by
  sep_enter ⟨x1, inL, rev, xR⟩ with hpI hpO hx1 hxR hrev hw
  dsimp only [lcBuildBankCost] at *
  wr_set mid := if rev = 0 then inL else inL.reverse with hmid
  have hmidL : mid.length = inL.length := by
    simp only [mid]; split_ifs <;> simp
  sep_apply (show Assn.free pOut (inL.length + 2) = Assn.list pOut (List.replicate (inL.length + 2) 0) by
    simp [Assn.free])
  sep_step
  rw [list_set_zero_rep x1 (inL.length + 1)]
  sep_step from (⟨inL, 0, inL.length, [x1] ++ List.replicate (inL.length + 1) 0, 1, rev⟩ :
    CopyRevSliceInput)
  simp only [List.drop_zero, List.take_length, ← hmid]
  rw [glue_list_patch_prefix [x1] mid 1 inL.length (inL.length + 1) rfl hmidL,
    show inL.length + 1 - inL.length = 1 by wr_omega]
  have hprefL : ([x1] ++ mid).length = inL.length + 1 := by simp [hmidL]
  sep_step
  rw [← hprefL, list_set_last_one ([x1] ++ mid) xR]
  sep_run

set_option maxHeartbeats 1500000 in
public theorem lcConcat4_meets {w : ℕ} {p : Program} {fn copyRev : ℕ}
    (hp : p.procs[fn]? = some (lcConcat4 copyRev))
    (hcr : Meets w p copyRev ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lcConcat4Spec w).withCost fun x _ => lcConcat4Cost x) := by
  sep_enter x with hpA hpB hpC hpD hpO hrev hw
  rcases x with ⟨A, B, C, revC, D⟩
  dsimp only [lcConcat4Cost] at *
  wr_set tot := A.length + B.length + C.length + D.length with htot
  wr_set C' := if revC = 0 then C else C.reverse with hC'
  have hC'L : C'.length = C.length := by simp only [C']; split_ifs <;> simp
  have hrep : (List.replicate tot 0).length = tot := List.length_replicate
  sep_apply (show Assn.free pOut tot = Assn.list pOut (List.replicate tot 0) by simp [Assn.free])
  sep_step from (⟨A, 0, A.length, List.replicate tot 0, 0, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, List.drop_zero, List.take_length]
  rw [glue_list_patch_zero A A.length tot rfl]
  have hd1 : (A ++ List.replicate (tot - A.length) 0).length = tot := by simp; wr_omega
  sep_step from (⟨B, 0, B.length, A ++ List.replicate (tot - A.length) 0, A.length, 0⟩ :
    CopyRevSliceInput)
  simp only [↓reduceIte, List.drop_zero, List.take_length]
  rw [glue_list_patch_prefix A B A.length B.length _ rfl rfl]
  have hl2 : (A ++ B).length = A.length + B.length := List.length_append
  have hd2 : ((A ++ B) ++ List.replicate (tot - A.length - B.length) 0).length = tot := by
    simp; wr_omega
  sep_step from (⟨C, 0, C.length,
    (A ++ B) ++ List.replicate (tot - A.length - B.length) 0, A.length + B.length, revC⟩ :
    CopyRevSliceInput)
  simp only [List.drop_zero, List.take_length, ← hC']
  rw [glue_list_patch_prefix (A ++ B) C' (A.length + B.length) C.length _ hl2 hC'L]
  have hl3 : (A ++ B ++ C').length = A.length + B.length + C.length := by simp [hC'L]; wr_omega
  have hd3 : ((A ++ B ++ C') ++ List.replicate (tot - A.length - B.length - C.length) 0).length =
      tot := by simp [hC'L]; wr_omega
  sep_step from (⟨D, 0, D.length,
    (A ++ B ++ C') ++ List.replicate (tot - A.length - B.length - C.length) 0,
    A.length + B.length + C.length, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, List.drop_zero, List.take_length]
  rw [glue_list_patch_prefix (A ++ B ++ C') D (A.length + B.length + C.length) D.length _ hl3 rfl,
    show tot - A.length - B.length - C.length - D.length = 0 by wr_omega,
    List.replicate_zero, List.append_nil]
  sep_run

private lemma lcCrossBanks_credit (nOm nLOm nX nY nR nL nXb nYb nG1 nG2 a0 b0 ix1 : ℕ)
    (hLOm : nLOm = nOm) (hXb : nXb = nX + 2) (hYb : nYb = nY + 2)
    (hab : a0 + (nX + 2) ≤ b0) (hbl : b0 + (nY + 2) ≤ nOm)
    (hG1 : nG1 = b0 - (a0 + nXb)) (hG2 : nG2 = nOm - (b0 + nYb) + a0) (hix1 : ix1 ≤ nOm) :
    (0 : ℤ) ≤
      ↑(1100 * nOm + 240 * (nX + nY + nR + nL) + 2000) - ↑(120 * nOm + 40) - 5 -
        ↑(130 * nOm + 40) - 6 - ↑(120 * nLOm + 40) - 5 - ↑(120 * nLOm + 40) - 5 -
        ↑(60 * nX + 25 + 80) - 8 - ↑(60 * nY + 25 + 80) - 15 - ↑(60 * nG1 + 25) - 17 -
        ↑(60 * (nOm - (b0 + nYb)) + 25) - 10 - ↑(60 * a0 + 25) - 13 -
        ↑(60 * nXb + 25 + (60 * nG1 + 25) + (60 * nYb + 25) + (60 * nG2 + 25) + 140) - 12 -
        ↑(60 * nXb + 25 + (60 * nR + 25) + (60 * nYb + 25) + (60 * nL + 25) + 140) - 12 -
        ↑(120 * nOm + 40) - 5 - ↑(60 * ix1 + 40) - 26 := by
  wr_omega

set_option maxHeartbeats 2000000 in
public theorem lcCrossBanks_meets {w : ℕ} {p : Program}
    {fn findIdx rotCopy copyRev buildBank concat4 walkFace : ℕ}
    (hp : p.procs[fn]? = some (lcCrossBanks findIdx rotCopy copyRev buildBank concat4 walkFace))
    (hfi : Meets w p findIdx ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length))
    (hrc : Meets w p rotCopy ((cropRotateCopySpec w).withCost fun x _ => cropRotateCopyCost x.1.length))
    (hcr : Meets w p copyRev ((lcCopyRevSliceSpec w).withCost fun x _ => lcCopyRevSliceCost x.len))
    (hbb : Meets w p buildBank ((lcBuildBankSpec w).withCost fun x _ => lcBuildBankCost x.2.1.length))
    (hc4 : Meets w p concat4 ((lcConcat4Spec w).withCost fun x _ => lcConcat4Cost x))
    (hwf : Meets w p walkFace ((lcWalkFaceSpec w).withCost fun x _ => lcWalkFaceCost x.2.2.2)) :
    Meets w p fn ((lcCrossBanksSpec w).withCost fun x _ => lcCrossBanksCost x) := by
  sep_enter x with hab hbl hpOm hpX hpY hpR hpL hpT0 hpT1 hpLO hpXb hpYb hpG1 hpG2 hpOC hpLm hpMt
    h2Om hx0 hx1 hxR hy1 hyR hw
  rcases x with ⟨Ω_g, x0, x1, xR, y1, yR, inX, inY, inR, inL, M_A, hole_out, hHole⟩
  dsimp only [lcCrossBanksCost] at *
  wr_set L_Ω := Ω_g.rotate (Ω_g.idxOf x0) with hLΩ
  have hLΩL : L_Ω.length = Ω_g.length := List.length_rotate Ω_g _
  wr_set a0 := L_Ω.idxOf x1 with ha0
  wr_set b0 := L_Ω.idxOf y1 with hb0
  wr_set Xb := [x1] ++ inX ++ [xR] with hXb
  wr_set Yb := [y1] ++ inY.reverse ++ [yR] with hYb
  have hXbL : Xb.length = inX.length + 2 := by simp [Xb]
  have hYbL : Yb.length = inY.length + 2 := by simp [Yb]
  wr_set inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length)) with hinG1
  wr_set inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0) with hinG2
  have hinG1L : inG1.length = b0 - (a0 + Xb.length) := by simp [inG1, hLΩL]; wr_omega
  have htail2L : (L_Ω.drop (b0 + Yb.length)).length = Ω_g.length - (b0 + Yb.length) := by
    simp [hLΩL]
  have htakea0L : (L_Ω.take a0).length = a0 := by simp [hLΩL]; wr_omega
  have hinG2L : inG2.length = (Ω_g.length - (b0 + Yb.length)) + a0 := by
    simp [inG2, htail2L, htakea0L]
  wr_set Ωc := Xb ++ inG1 ++ Yb ++ inG2 with hΩc
  wr_set Λ := Xb ++ inR ++ Yb.reverse ++ inL with hΛ
  have hΩcL : Ωc.length = Ω_g.length := by
    simp only [Ωc, List.length_append, hXbL, hYbL, hinG1L, hinG2L]; wr_omega
  have hΛL : Λ.length = Xb.length + inR.length + Yb.length + inL.length := by
    simp [Λ, List.length_append]; wr_omega
  have hix0_le : Ω_g.idxOf x0 ≤ Ω_g.length := List.idxOf_le_length
  have hix1_le : Ω_g.idxOf x1 ≤ Ω_g.length := List.idxOf_le_length
  have hrepOm : (List.replicate Ω_g.length 0).length = Ω_g.length := List.length_replicate
  have hpXb' : pXb + Xb.length < 2 ^ w := by wr_omega
  have hpYb' : pYb + Yb.length < 2 ^ w := by wr_omega
  have hpG1' : pInG1 + inG1.length < 2 ^ w := by wr_omega
  have hpG2' : pInG2 + inG2.length < 2 ^ w := by wr_omega
  have hpOC' : pOmC + (Xb.length + inG1.length + Yb.length + inG2.length) < 2 ^ w := by wr_omega
  have hpLm' : pLam + (Xb.length + inR.length + Yb.length + inL.length) < 2 ^ w := by wr_omega
  -- Find x0, rotate Ω_g, find a0, b0
  sep_step from (Ω_g, x0)
  sep_step from (Ω_g, Ω_g.idxOf x0)
  sep_step from (L_Ω, x1)
  sep_step from (L_Ω, y1)
  -- Build Xb and Yb
  sep_step from (x1, inX, 0, xR)
  simp only [↓reduceIte, ← hXb]
  have hlenXb' : lenXb = Xb.length := by wr_omega
  subst hlenXb'
  sep_step from (y1, inY, 1, yR)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, ← hYb]
  have hlenYb' : lenYb = Yb.length := by wr_omega
  subst hlenYb'
  -- Build inG1
  sep_step
  have hlenG1' : lenG1 = inG1.length := by rw [hlenG1, ← ha0, ← hb0, hinG1L]
  subst hlenG1'
  sep_apply (show Assn.free pInG1 Ω_g.length = Assn.list pInG1 (List.replicate Ω_g.length 0) by
    simp [Assn.free])
  sep_step from (⟨L_Ω, a0 + Xb.length, b0 - (a0 + Xb.length), List.replicate Ω_g.length 0, 0, 0⟩ :
    CopyRevSliceInput)
  simp only [↓reduceIte]
  rw [← hinG1, glue_list_patch_zero inG1 (b0 - (a0 + Xb.length)) Ω_g.length hinG1L, ← hinG1L]
  sep_apply (show Assn.list pInG1 (inG1 ++ List.replicate (Ω_g.length - inG1.length) 0) =
    Assn.list pInG1 inG1 * Assn.free (pInG1 + inG1.length) (Ω_g.length - inG1.length) by
    rw [Assn.list_append]; rfl)
  -- Build inG2
  sep_step
  have htail2' : tail2 = Ω_g.length - (b0 + Yb.length) := by rw [htail2, ← hb0]
  subst htail2'
  sep_apply (show Assn.free pInG2 Ω_g.length = Assn.list pInG2 (List.replicate Ω_g.length 0) by
    simp [Assn.free])
  sep_step from (⟨L_Ω, b0 + Yb.length, Ω_g.length - (b0 + Yb.length),
    List.replicate Ω_g.length 0, 0, 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, show (L_Ω.drop (b0 + Yb.length)).take (Ω_g.length - (b0 + Yb.length)) =
    L_Ω.drop (b0 + Yb.length) by rw [← htail2L, List.take_length]]
  rw [glue_list_patch_zero (L_Ω.drop (b0 + Yb.length)) (Ω_g.length - (b0 + Yb.length)) Ω_g.length htail2L]
  have hdstG2 : (L_Ω.drop (b0 + Yb.length) ++
      List.replicate (Ω_g.length - (Ω_g.length - (b0 + Yb.length))) 0).length = Ω_g.length := by
    simp [htail2L]
  sep_step from (⟨L_Ω, 0, a0,
    L_Ω.drop (b0 + Yb.length) ++ List.replicate (Ω_g.length - (Ω_g.length - (b0 + Yb.length))) 0,
    Ω_g.length - (b0 + Yb.length), 0⟩ : CopyRevSliceInput)
  simp only [↓reduceIte, List.drop_zero]
  rw [glue_list_patch_prefix (L_Ω.drop (b0 + Yb.length)) (L_Ω.take a0)
    (Ω_g.length - (b0 + Yb.length)) a0 _ htail2L htakea0L, ← hinG2,
    show Ω_g.length - (Ω_g.length - (b0 + Yb.length)) - a0 = Ω_g.length - inG2.length by wr_omega]
  sep_apply (show Assn.list pInG2 (inG2 ++ List.replicate (Ω_g.length - inG2.length) 0) =
    Assn.list pInG2 inG2 * Assn.free (pInG2 + inG2.length) (Ω_g.length - inG2.length) by
    rw [Assn.list_append]; rfl)
  sep_step
  have hlenG2' : lenG2 = inG2.length := by rw [hlenG2, ← ha0, hinG2L]
  subst hlenG2'
  -- Build Ωc and Λ via concat4
  sep_apply (show Assn.free pOmC Ω_g.length =
    Assn.free pOmC (Xb.length + inG1.length + Yb.length + inG2.length) by
    congr 1; wr_omega)
  sep_step from (⟨Xb, inG1, Yb, 0, inG2⟩ : Concat4Input)
  simp only [↓reduceIte, ← hΩc]
  sep_apply (show Assn.free pLam (inX.length + 2 + inR.length + (inY.length + 2) + inL.length) =
    Assn.free pLam (Xb.length + inR.length + Yb.length + inL.length) by
    congr 1; wr_omega)
  sep_step from (⟨Xb, inR, Yb, 1, inL⟩ : Concat4Input)
  simp only [show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, ← hΛ]
  -- Compute fa and write pMeta
  sep_step from (Ω_g, x1)
  sep_apply (show Assn.list pT0A (mapT0Table M_A.toMap) = Assn.list pT0A (tab M_A.F M_A.t0N) by
    rw [mapT0Table_eq_tab])
  sep_apply (show Assn.list pT1A (mapT1Table M_A.toMap) = Assn.list pT1A (tab M_A.F M_A.t1N) by
    rw [mapT1Table_eq_tab])
  sep_step from (⟨M_A.toMap, M_A.F, ⟨hole_out, hHole⟩, Ω_g.idxOf x1⟩ : Σ M : Map, ℕ × Fin M.F × ℕ)
  subst hfa
  sep_apply (show Assn.list pT0A (tab M_A.F M_A.t0N) = Assn.list pT0A (mapT0Table M_A.toMap) by
    rw [mapT0Table_eq_tab])
  sep_apply (show Assn.list pT1A (tab M_A.F M_A.t1N) = Assn.list pT1A (mapT1Table M_A.toMap) by
    rw [mapT1Table_eq_tab])
  sep_apply (show Assn.free pMeta 3 = Assn.list pMeta (List.replicate 3 0) by simp [Assn.free])
  sep_step; sep_step; sep_step
  rw [list_set3_eq]
  dsimp only [cropFindIdxCost, cropRotateCopyCost, lcCopyRevSliceCost, lcBuildBankCost,
    lcConcat4Cost, lcWalkFaceCost]
  sep_run
  exact lcCrossBanks_credit _ _ _ _ _ _ _ _ _ _ _ _ _ hLΩL hXbL hYbL hab hbl hinG1L hinG2L hix1_le

/-! ## 3. `lcTraceAndPeelChord` -/

@[expose] public section

/-- Trace path `P` via `"bandTraceRail"`, peel the chord piece via `lcChordPiece`, and
compute its glue flag via `lcGlueFlag`. Writes `[ch.i1, ch.i2, ch.piece.F, ch.bdry, g, nds.length]`
to `pMeta` (6 words) and returns `g`. -/
wram_def lcTraceAndPeelChord (traceRail chordPiece glueFlag : ℕ)
    (pPV, lenPV, pPE, pIsNode, pEdgeCell, pChords,
     pT0, pT1, pT2, pLab, F, f, pOm, lenOm, target, useT1,
     pOutPhi, pOutNds, pRing, pCyc, pOnC, pTank, pCycA, pKept, pOTN,
     pNT0, pNT1, pNT2, pNLab, pMeta) {
  lenNds := traceRail(pPV, lenPV, pPE, pIsNode, pEdgeCell, pChords, pOutPhi, pOutNds)
  lenPhi := lenNds - 1
  F' := chordPiece(pT0, pT1, pT2, pLab, F, f, pOm, lenOm, pOutPhi, lenPhi, pOutNds, lenNds,
    pRing, pCyc, pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pMeta)
  bdry := mem[pMeta + 3]
  g := glueFlag(pNT0, pNT1, pNLab, bdry, F', target, useT1)
  mem[pMeta + 4] := g
  mem[pMeta + 5] := lenNds
  return g
}

/-- Input of `lcTraceAndPeelChord`. -/
structure TracePeelChordInput where
  P : Path
  isNodeTab : List ℕ
  edgeCellTab : List ℕ
  chordTab : List ℕ
  M : NodeMap
  f : ℕ
  hf : f < M.F
  Ω : List ℕ
  target : ℕ
  useT1 : ℕ
  rTank : ℕ

/-- Specification of `lcTraceAndPeelChord`: traces `P`, peels `ch = lcBuildChordPiece M f Ω Φ nds`,
computes `g = lcGlueFlagVal ch.piece ⟨ch.bdry, hbdry⟩ ch.piece.F target useT1`, and writes
`[ch.i1, ch.i2, ch.piece.F, ch.bdry, g, nds.length]` to `pMeta`. -/
def lcTraceAndPeelChordSpec (w : ℕ) : Spec TracePeelChordInput where
  pre := fun x args =>
    ⨆ (pPV : ℕ) (pPE : ℕ) (pIsNode : ℕ) (pEdgeCell : ℕ) (pChords : ℕ)
      (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pOm : ℕ)
      (pOutPhi : ℕ) (pOutNds : ℕ) (pRing : ℕ) (pCyc : ℕ) (pOnC : ℕ) (pTank : ℕ)
      (pCycA : ℕ) (pKept : ℕ) (pOTN : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ)
      (pMeta : ℕ),
      let F := x.M.F
      let tr := tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)
      let Φ := tr.1
      let nds := tr.2
      let i1 := x.Ω.idxOf (nds.getD 0 0)
      let i2 := x.Ω.idxOf (nds.getLastD 0)
      let cyc := lcChordCycleDet x.M ⟨x.f, x.hf⟩ x.Ω.length i1 i2 Φ
      let cycLen := Φ.length + (i1 + x.Ω.length - i2) % x.Ω.length
      let ch := lcBuildChordPiece x.M x.f x.Ω Φ nds
      ⌜args = [pPV, x.P.verts.length, pPE, pIsNode, pEdgeCell, pChords,
          pT0, pT1, pT2, pLab, F, x.f, pOm, x.Ω.length, x.target, x.useT1,
          pOutPhi, pOutNds, pRing, pCyc, pOnC, pTank, pCycA, pKept, pOTN,
          pNT0, pNT1, pNT2, pNLab, pMeta] ∧
        x.P.edges.length + 1 = x.P.verts.length ∧
        (∀ v ∈ x.P.verts, v < x.isNodeTab.length) ∧
        (∀ e ∈ x.P.edges, e < x.edgeCellTab.length ∧
          10 * x.edgeCellTab.getD e 0 + 10 ≤ x.chordTab.length) ∧
        x.M.IsValid ∧ x.M.eulerChar = 2 ∧ x.M.toMap.IsCycle cyc.1 ∧
        0 < x.Ω.length ∧ 0 < nds.length ∧ i1 < x.Ω.length ∧ i2 < x.Ω.length ∧
        (∀ z ∈ Φ, z < F) ∧ ch.bdry < ch.piece.F ∧ ch.piece.F ≤ F ∧
        i1 + x.Ω.length < 2 ^ w ∧ i2 + x.Ω.length < 2 ^ w ∧
        pPV + x.P.verts.length < 2 ^ w ∧ pPE + x.P.edges.length < 2 ^ w ∧
        pIsNode + x.isNodeTab.length < 2 ^ w ∧ pEdgeCell + x.edgeCellTab.length < 2 ^ w ∧
        pChords + x.chordTab.length < 2 ^ w ∧
        pOutPhi + x.P.verts.length < 2 ^ w ∧ pOutNds + x.P.verts.length < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pOm + x.Ω.length < 2 ^ w ∧ pRing + x.Ω.length < 2 ^ w ∧ pCyc + cycLen < 2 ^ w ∧
        pOnC + F < 2 ^ w ∧ pTank + F + F < 2 ^ w ∧ pCycA + cycLen < 2 ^ w ∧
        pKept + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧ pNLab + F < 2 ^ w ∧
        pMeta + 6 < 2 ^ w ∧ x.target + 1 < 2 ^ w ∧ x.useT1 < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pPV x.P.verts * Assn.list pPE x.P.edges *
      Assn.list pIsNode x.isNodeTab * Assn.list pEdgeCell x.edgeCellTab *
      Assn.list pChords x.chordTab *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLab (nodeMapLabEnc x.M) *
      Assn.list pOm x.Ω *
      Assn.free pOutPhi x.P.verts.length * Assn.free pOutNds x.P.verts.length *
      Assn.free pRing x.Ω.length * Assn.free pCyc cycLen * Assn.free pOnC F *
      Assn.tank pTank (F + F + x.rTank) * Assn.free pCycA cycLen * Assn.free pKept F *
      Assn.free pOTN F * Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F *
      Assn.free pNLab F * Assn.free pMeta 6
  post := fun x args ret =>
    ⨆ (pPV : ℕ) (pPE : ℕ) (pIsNode : ℕ) (pEdgeCell : ℕ) (pChords : ℕ)
      (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pOm : ℕ)
      (pOutPhi : ℕ) (pOutNds : ℕ) (pRing : ℕ) (pCyc : ℕ) (pOnC : ℕ) (pTank : ℕ)
      (pCycA : ℕ) (pKept : ℕ) (pOTN : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ)
      (pMeta : ℕ),
      let F := x.M.F
      let tr := tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)
      let Φ := tr.1
      let nds := tr.2
      let ch := lcBuildChordPiece x.M x.f x.Ω Φ nds
      let g := if h : ch.bdry < ch.piece.F then
        lcGlueFlagVal ch.piece ⟨ch.bdry, h⟩ ch.piece.F x.target x.useT1 else 0
      ⌜args = [pPV, x.P.verts.length, pPE, pIsNode, pEdgeCell, pChords,
          pT0, pT1, pT2, pLab, F, x.f, pOm, x.Ω.length, x.target, x.useT1,
          pOutPhi, pOutNds, pRing, pCyc, pOnC, pTank, pCycA, pKept, pOTN,
          pNT0, pNT1, pNT2, pNLab, pMeta] ∧
        ret = g⌝ *
      Assn.list pPV x.P.verts * Assn.list pPE x.P.edges *
      Assn.list pIsNode x.isNodeTab * Assn.list pEdgeCell x.edgeCellTab *
      Assn.list pChords x.chordTab *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLab (nodeMapLabEnc x.M) *
      Assn.list pOm x.Ω *
      Assn.list pOutPhi Φ * Assn.free (pOutPhi + Φ.length) (x.P.verts.length - Φ.length) *
      Assn.list pOutNds nds * Assn.free (pOutNds + nds.length) (x.P.verts.length - nds.length) *
      Assn.list pTank ch.side * Assn.block (pTank + F) F * Assn.tank (pTank + (F + F)) x.rTank *
      Assn.list pOTN ch.otn *
      Assn.list pNT0 (mapT0Table ch.piece.toMap) * Assn.free (pNT0 + ch.piece.F) (F - ch.piece.F) *
      Assn.list pNT1 (mapT1Table ch.piece.toMap) * Assn.free (pNT1 + ch.piece.F) (F - ch.piece.F) *
      Assn.list pNT2 (mapT2Table ch.piece.toMap) * Assn.free (pNT2 + ch.piece.F) (F - ch.piece.F) *
      Assn.list pNLab (nodeMapLabEnc ch.piece) * Assn.free (pNLab + ch.piece.F) (F - ch.piece.F) *
      Assn.list pMeta [ch.i1, ch.i2, ch.piece.F, ch.bdry, g, nds.length]

/-- Cost of `lcTraceAndPeelChord`: linear in `|P.verts| + M.F + |Ω| + 1`. -/
def lcTraceAndPeelChordCost (x : TracePeelChordInput) : ℕ :=
  rectTraceRailCost x.P.verts.length +
    380 * x.Ω.length + 45 * x.P.verts.length +
    peelMapSideCost x.M.F (x.P.verts.length + x.Ω.length) +
    lcGlueFlagCost x.M.F + 500

end

private lemma tracePathDet_phi_len (P : Path) (isNode : ℕ → Bool) (edgeCell : ℕ → ℕ)
    (ch : ℕ → ℕ → ℕ → ℕ) :
    (tracePathDet P isNode edgeCell ch).1.length =
      (tracePathDet P isNode edgeCell ch).2.length - 1 := by
  simp [tracePathDet]

private lemma list_meta6_eq (a b c d e f : ℕ) :
    (([a, b, c, d] ++ [0, 0]).set 4 e).set 5 f = [a, b, c, d, e, f] := rfl

set_option maxHeartbeats 2000000 in
public theorem lcTraceAndPeelChord_meets {w : ℕ} {p : Program}
    {fn traceRail chordPiece glueFlag : ℕ}
    (hp : p.procs[fn]? = some (lcTraceAndPeelChord traceRail chordPiece glueFlag))
    (htr : Meets w p traceRail ((rectTraceRailSpec w).withCost fun x _ =>
      rectTraceRailCost x.P.verts.length))
    (hcp : Meets w p chordPiece ((lcChordPieceSpec w).withCost fun x _ => lcChordPieceCost x))
    (hgf : Meets w p glueFlag ((lcGlueFlagSpec w).withCost fun x _ => lcGlueFlagCost x.2.2.2.1)) :
    Meets w p fn ((lcTraceAndPeelChordSpec w).withCost fun x _ => lcTraceAndPeelChordCost x) := by
  sep_enter x with hPE hVlt hElt hMval hMchi hCyc hOmPos hNdsPos hi1 hi2 hPhiF hbdry hF'le
    hi1w hi2w hpPV hpPE hpIN hpEC hpCh hpPhi hpNds hpT0 hpT1 hpT2 hpLb hpOm hpRg hpCy hpOnC
    hpTk hpCA hpKp hpOT hpNT0 hpNT1 hpNT2 hpNLb hpMt htgt huse hw10
  rcases x with ⟨P, isNodeTab, edgeCellTab, chordTab, M, f, hf, Ω, target, useT1, rTank⟩
  dsimp only [lcTraceAndPeelChordCost] at *
  wr_set tr := tracePathDet P (fun v => decide (isNodeTab.getD v 0 ≠ 0))
    (fun e => edgeCellTab.getD e 0) (chordLookup10 chordTab) with htrDef
  wr_set Φ := tr.1 with hΦ
  wr_set nds := tr.2 with hnds
  wr_set ch := lcBuildChordPiece M f Ω Φ nds with hch
  have hPhiLen : Φ.length = nds.length - 1 := tracePathDet_phi_len P _ _ _
  -- Step 1: traceRail
  sep_step from (⟨P, isNodeTab, edgeCellTab, chordTab⟩ : RectTraceRailInput)
  sep_step
  -- Split pMeta (6) into 4 + 2 for chordPiece
  sep_apply (show Assn.free pMeta 6 = Assn.free pMeta 4 * Assn.free (pMeta + 4) 2 by
    exact Assn.free_add' pMeta 4 2)
  -- Step 2: chordPiece
  have hndsLe : nds.length ≤ P.verts.length := h_1
  have hlenNds' : lenNds = nds.length := hlenNds
  have hlenPhi : lenNds - 1 = Φ.length := by wr_omega
  have hPhiLe : Φ.length ≤ P.verts.length := by wr_omega
  have hpeelMono : peelMapSideCost M.F (Φ.length + Ω.length) ≤
      peelMapSideCost M.F (P.verts.length + Ω.length) :=
    peelMapSideCost_mono_len (by wr_omega)
  sep_step from (⟨M, f, hf, Ω, Φ, nds, rTank⟩ : ChordPieceInput)
  -- Recombine pMeta into 6 words
  sep_apply (show Assn.list pMeta [ch.i1, ch.i2, ch.piece.F, ch.bdry] * Assn.free (pMeta + 4) 2 =
    Assn.list pMeta ([ch.i1, ch.i2, ch.piece.F, ch.bdry] ++ [0, 0]) by
    rw [Assn.list_append]; rfl)
  -- Step 3: read bdry and call glueFlag
  sep_step
  sep_apply (show Assn.list pNT0 (mapT0Table ch.piece.toMap) =
    Assn.list pNT0 (tab ch.piece.F ch.piece.t0N) by rw [mapT0Table_eq_tab])
  sep_apply (show Assn.list pNT1 (mapT1Table ch.piece.toMap) =
    Assn.list pNT1 (tab ch.piece.F ch.piece.t1N) by rw [mapT1Table_eq_tab])
  sep_apply (show Assn.list pNLab (nodeMapLabEnc ch.piece) =
    Assn.list pNLab (tab ch.piece.F ch.piece.labN) by rfl)
  sep_step from (⟨ch.piece, ch.piece.F, ⟨ch.bdry, hbdry⟩, ch.piece.F, target, useT1⟩ :
    Σ M : NodeMap, ℕ × Fin M.F × ℕ × ℕ × ℕ)
  sep_apply (show Assn.list pNT0 (tab ch.piece.F ch.piece.t0N) =
    Assn.list pNT0 (mapT0Table ch.piece.toMap) by rw [mapT0Table_eq_tab])
  sep_apply (show Assn.list pNT1 (tab ch.piece.F ch.piece.t1N) =
    Assn.list pNT1 (mapT1Table ch.piece.toMap) by rw [mapT1Table_eq_tab])
  sep_apply (show Assn.list pNLab (tab ch.piece.F ch.piece.labN) =
    Assn.list pNLab (nodeMapLabEnc ch.piece) by rfl)
  sep_step; sep_step
  rw [list_meta6_eq]
  dsimp only [lcChordPieceCost, lcGlueFlagCost]
  sep_step
  · simp only [hg, hlenNds, hbdry, ↓reduceDIte, ch, Φ, nds, tr]
  · simp only [hg, hbdry, ↓reduceDIte, ch, Φ, nds, tr]

end MinorDecomp
