/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandAux
public import MinorDecomp.Nest.BandAlgoPasteProcs
public import MinorDecomp.Nest.BandAlgoLetterBuildProcs
public import MinorDecomp.Nest.BandAlgoGlueMap
public import MinorDecomp.Nest.BandAlgoGlueCrop
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Stage (c) Double-Paste & Unpack (`BandAlgoPlanarRunRefBandPaste`)

Emits `M_A.encode` and `M_R.encode` (`bandEmitEncodedMap`), performs the two simple face pastes
`P₁ = M_A ⊕ B` and `M_ref = P₁ ⊕ M_R` (`lbSimplePaste`), unpacks `M_ref` into exact-length plain
tables (`lcUnpackMap`), and extracts the two face-remapping arrays `mapA = inL₂ ∘ inL₁`
(`lcMapSliceOff`) and `mapR = inR₂` (`lpRunRefBandAddOff`).

Factored into two short helpers (`lpRunRefBandPasteFirst` and `lpRunRefBandPasteSecond`) composed
by `lpRunRefBandPaste`, which writes the 10-word summary
`[pRefT0, pRefT1, pRefT2, pRefLb, M_ref.F, outer_ref, f_open1, f_open2, pMapA, pMapR]` at
`pOutMeta` and returns `hp + lpRunRefBandPasteSpace x`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Generic input of `lpRunRefBandPaste`, parameterized by arbitrary `NodeMap`s and paste outputs. -/
structure LpRunRefBandPasteInput where
  M_A : NodeMap
  B : NodeMap
  M_R : NodeMap
  x1_face : ℕ
  f_rect : ℕ
  outer_out : ℕ
  omLen : ℕ
  lenR : ℕ
  p1 : NodeMap × (ℕ → ℕ) × (ℕ → ℕ)
  p2 : NodeMap × (ℕ → ℕ) × (ℕ → ℕ)

def LpRunRefBandPasteInput.M_ref (x : LpRunRefBandPasteInput) : NodeMap := x.p2.1
def LpRunRefBandPasteInput.outer_ref (x : LpRunRefBandPasteInput) : ℕ :=
  x.p2.2.1 (x.p1.2.1 x.outer_out)
def LpRunRefBandPasteInput.f_open1 (x : LpRunRefBandPasteInput) : ℕ :=
  x.p2.2.1 (x.p1.2.2 16)
def LpRunRefBandPasteInput.f_open2 (x : LpRunRefBandPasteInput) : ℕ :=
  x.p2.2.1 (x.p1.2.2 20)
def LpRunRefBandPasteInput.mapAFn (x : LpRunRefBandPasteInput) (z : ℕ) : ℕ :=
  x.p2.2.1 (x.p1.2.1 z)
def LpRunRefBandPasteInput.mapRFn (x : LpRunRefBandPasteInput) (z : ℕ) : ℕ :=
  x.p2.2.2 z

/-- Combinatorial validity hypotheses tying `p1` and `p2` to `NodeMap.pasteN`. -/
structure LpRunRefBandPasteHyp (x : LpRunRefBandPasteInput) : Prop where
  hOuterLt : x.outer_out < x.M_A.F
  hBF_ge : 24 ≤ x.B.F
  hMA_cl : x.M_A.IsClosed
  hB_cl : x.B.IsClosed
  hPaste1 :
    ∃ (hx1 : x.x1_face < x.M_A.F) (h0B : 0 < x.B.F)
      (hL1 : x.M_A.faceLength ⟨x.x1_face, hx1⟩ = x.B.faceLength ⟨0, h0B⟩)
      (hS1_B : x.B.IsSimpleFace ⟨0, h0B⟩),
      x.M_A.IsSimpleFace ⟨x.x1_face, hx1⟩ ∧
      x.M_A.faceLength ⟨x.x1_face, hx1⟩ = x.omLen ∧
      x.p1 = (NodeMap.pasteN x.M_A x.B ⟨x.x1_face, hx1⟩ ⟨0, h0B⟩ hMA_cl hB_cl hL1 hS1_B,
        NodeMap.pasteInLN x.M_A ⟨x.x1_face, hx1⟩,
        NodeMap.pasteInRN x.M_A x.B ⟨x.x1_face, hx1⟩ ⟨0, h0B⟩)
  hPaste2 :
    ∃ (hP1_cl : x.p1.1.IsClosed) (hMR_cl : x.M_R.IsClosed)
      (hb2 : x.p1.2.2 2 < x.p1.1.F) (hfR : x.f_rect < x.M_R.F)
      (hL2 : x.p1.1.faceLength ⟨x.p1.2.2 2, hb2⟩ = x.M_R.faceLength ⟨x.f_rect, hfR⟩)
      (hS2_MR : x.M_R.IsSimpleFace ⟨x.f_rect, hfR⟩),
      x.p1.1.IsSimpleFace ⟨x.p1.2.2 2, hb2⟩ ∧
      x.p1.2.2 16 < x.p1.1.F ∧ x.p1.2.2 20 < x.p1.1.F ∧
      x.p1.1.faceLength ⟨x.p1.2.2 2, hb2⟩ = x.lenR ∧
      x.p2 = (NodeMap.pasteN x.p1.1 x.M_R ⟨x.p1.2.2 2, hb2⟩ ⟨x.f_rect, hfR⟩ hP1_cl hMR_cl hL2 hS2_MR,
        NodeMap.pasteInLN x.p1.1 ⟨x.p1.2.2 2, hb2⟩,
        NodeMap.pasteInRN x.p1.1 x.M_R ⟨x.p1.2.2 2, hb2⟩ ⟨x.f_rect, hfR⟩)

/-- Heap space of Stage 1 (`lpRunRefBandPasteFirst`). -/
noncomputable def lpRunRefBandPasteFirstSpace (x : LpRunRefBandPasteInput) : ℕ :=
  11 * x.M_A.F + 7 * x.B.F + 4 * x.M_R.F + 5

/-- Heap space of Stage 2 (`lpRunRefBandPasteSecond`). -/
noncomputable def lpRunRefBandPasteSecondSpace (x : LpRunRefBandPasteInput) : ℕ :=
  x.M_A.F + 8 * x.M_R.F + 7 * x.p1.1.F + 4 * x.M_ref.F + 3

/-- Exact free heap space (words from `hp`) used by `lpRunRefBandPaste`. -/
noncomputable def lpRunRefBandPasteSpace (x : LpRunRefBandPasteInput) : ℕ :=
  12 * x.M_A.F + 7 * x.B.F + 12 * x.M_R.F + 7 * x.p1.1.F + 4 * x.M_ref.F + 8

/-- Cost of Stage 1 (`lpRunRefBandPasteFirst`). -/
noncomputable def lpRunRefBandPasteFirstCost (x : LpRunRefBandPasteInput) : ℕ :=
  800 * (x.M_A.F + x.B.F + x.M_R.F) + 800

/-- Cost of Stage 2 (`lpRunRefBandPasteSecond`). -/
noncomputable def lpRunRefBandPasteSecondCost (x : LpRunRefBandPasteInput) : ℕ :=
  800 * (x.M_A.F + x.M_R.F + x.p1.1.F + x.M_ref.F) + 1000

/-- Explicit linear time bound of `lpRunRefBandPaste`. -/
noncomputable def lpRunRefBandPasteCost (x : LpRunRefBandPasteInput) : ℕ :=
  1600 * (x.M_A.F + x.B.F + x.M_R.F + x.p1.1.F + x.M_ref.F) + 2000

/-! ## 1. `lpRunRefBandPasteFirst`: emit `M_A`, `M_R` and perform 1st paste `P₁ = M_A ⊕ B` -/

wram_def lpRunRefBandPasteFirst (emitMapP pasteP : ℕ)
    (pAT0, pAT1, pAT2, pALb, FA, outB, BF, pRT0, pRT1, pRT2, pRLb, FR,
      x1f, outerOut, omLen, pOutMeta, hp) {
  pMAEnc := hp
  pMREnc := pMAEnc + 1 + 4 * FA
  pWk1 := pMREnc + 1 + 4 * FR
  pP1Enc := pWk1 + 3 * FA + 3 * BF + 2
  u := emitMapP(pAT0, pAT1, pAT2, pALb, FA, pMAEnc)
  u := emitMapP(pRT0, pRT1, pRT2, pRLb, FR, pMREnc)
  u := pasteP(pMAEnc, x1f, outB, 0, omLen, pWk1, pP1Enc)
  P1F := mem[pP1Enc]
  rk11 := pWk1 + 2 * FA
  n11 := mem[rk11 + FA]
  rk21 := pWk1 + 3 * FA + 1 + 2 * BF
  b2 := n11 + mem[rk21 + 2]
  op1m := n11 + mem[rk21 + 16]
  op2m := n11 + mem[rk21 + 20]
  outm := mem[rk11 + outerOut]
  mem[pOutMeta + 0] := P1F
  mem[pOutMeta + 1] := b2
  mem[pOutMeta + 2] := op1m
  mem[pOutMeta + 3] := op2m
  mem[pOutMeta + 4] := outm
  mem[pOutMeta + 5] := rk11
  return pP1Enc + 1 + 4 * (FA + BF)
}

def lpRunRefBandPasteFirstSpec (w : ℕ) : Spec LpRunRefBandPasteInput where
  pre := fun x args =>
    ⨆ (pAT0 : ℕ) (pAT1 : ℕ) (pAT2 : ℕ) (pALb : ℕ) (outB : ℕ)
      (pRT0 : ℕ) (pRT1 : ℕ) (pRT2 : ℕ) (pRLb : ℕ) (pOutMeta : ℕ) (hp : ℕ),
      ⌜args = [pAT0, pAT1, pAT2, pALb, x.M_A.F, outB, x.B.F,
          pRT0, pRT1, pRT2, pRLb, x.M_R.F, x.x1_face, x.outer_out, x.omLen, pOutMeta, hp] ∧
        LpRunRefBandPasteHyp x ∧
        pAT0 + x.M_A.F < 2 ^ w ∧ pAT1 + x.M_A.F < 2 ^ w ∧
        pAT2 + x.M_A.F < 2 ^ w ∧ pALb + x.M_A.F < 2 ^ w ∧
        outB + x.B.encode.length < 2 ^ w ∧
        pRT0 + x.M_R.F < 2 ^ w ∧ pRT1 + x.M_R.F < 2 ^ w ∧
        pRT2 + x.M_R.F < 2 ^ w ∧ pRLb + x.M_R.F < 2 ^ w ∧
        pOutMeta + 6 < 2 ^ w ∧ hp + lpRunRefBandPasteFirstSpace x < 2 ^ w ∧
        4 * (x.M_A.F + x.B.F) + 1 < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.list pAT0 (mapT0Table x.M_A.toMap) *
      Assn.list pAT1 (mapT1Table x.M_A.toMap) *
      Assn.list pAT2 (mapT2Table x.M_A.toMap) *
      Assn.list pALb (nodeMapLabEnc x.M_A) *
      Assn.list outB x.B.encode *
      Assn.list pRT0 (mapT0Table x.M_R.toMap) *
      Assn.list pRT1 (mapT1Table x.M_R.toMap) *
      Assn.list pRT2 (mapT2Table x.M_R.toMap) *
      Assn.list pRLb (nodeMapLabEnc x.M_R) *
      Assn.free pOutMeta 6 *
      Assn.free hp (lpRunRefBandPasteFirstSpace x)
  post := fun x args ret =>
    ⨆ (pAT0 : ℕ) (pAT1 : ℕ) (pAT2 : ℕ) (pALb : ℕ) (outB : ℕ)
      (pRT0 : ℕ) (pRT1 : ℕ) (pRT2 : ℕ) (pRLb : ℕ) (pOutMeta : ℕ) (hp : ℕ),
      let pMREnc := hp + 1 + 4 * x.M_A.F
      let pWk1 := pMREnc + 1 + 4 * x.M_R.F
      let rk11 := pWk1 + 2 * x.M_A.F
      let pP1Enc := pWk1 + 3 * x.M_A.F + 3 * x.B.F + 2
      ⌜args = [pAT0, pAT1, pAT2, pALb, x.M_A.F, outB, x.B.F,
          pRT0, pRT1, pRT2, pRLb, x.M_R.F, x.x1_face, x.outer_out, x.omLen, pOutMeta, hp] ∧
        ret = hp + lpRunRefBandPasteFirstSpace x⌝ *
      Assn.list pAT0 (mapT0Table x.M_A.toMap) *
      Assn.list pAT1 (mapT1Table x.M_A.toMap) *
      Assn.list pAT2 (mapT2Table x.M_A.toMap) *
      Assn.list pALb (nodeMapLabEnc x.M_A) *
      Assn.list outB x.B.encode *
      Assn.list pRT0 (mapT0Table x.M_R.toMap) *
      Assn.list pRT1 (mapT1Table x.M_R.toMap) *
      Assn.list pRT2 (mapT2Table x.M_R.toMap) *
      Assn.list pRLb (nodeMapLabEnc x.M_R) *
      Assn.list pMREnc x.M_R.encode *
      Assn.list rk11 (tab (x.M_A.F + 1) x.p1.2.1) *
      Assn.list pP1Enc x.p1.1.encode *
      Assn.list pOutMeta [x.p1.1.F, x.p1.2.2 2, x.p1.2.2 16, x.p1.2.2 20,
        x.p1.2.1 x.outer_out, rk11]

/-! ## 2. `lpRunRefBandPasteSecond`: 2nd paste `M_ref`, unpack, `mapA`, `mapR`, `pOutMeta` -/

wram_def lpRunRefBandPasteSecond (pasteP unpackMapP mapSliceP addOffP : ℕ)
    (pP1Enc, P1F, b2, op1m, op2m, outm, pMREnc, FR, fRect, lenR, rk11, FA, pOutMeta, pWk2) {
  pMrefEnc := pWk2 + 3 * P1F + 3 * FR + 2
  u := pasteP(pP1Enc, b2, pMREnc, fRect, lenR, pWk2, pMrefEnc)
  MrefF := mem[pMrefEnc]
  rk12 := pWk2 + 2 * P1F
  n12 := mem[rk12 + P1F]
  rk22 := pWk2 + 3 * P1F + 1 + 2 * FR
  outerRef := mem[rk12 + outm]
  fOpen1 := mem[rk12 + op1m]
  fOpen2 := mem[rk12 + op2m]
  pRefT0 := pMrefEnc + 1 + 4 * (P1F + FR)
  pRefT1 := pRefT0 + MrefF
  pRefT2 := pRefT1 + MrefF
  pRefLb := pRefT2 + MrefF
  pMapA := pRefLb + MrefF
  pMapR := pMapA + FA
  u := unpackMapP(pMrefEnc, pRefT0, pRefT1, pRefT2, pRefLb)
  u := mapSliceP(rk11, 0, FA, rk12, pMapA, 0)
  u := addOffP(rk22, 0, FR, n12, pMapR, 0)
  mem[pOutMeta + 0] := pRefT0
  mem[pOutMeta + 1] := pRefT1
  mem[pOutMeta + 2] := pRefT2
  mem[pOutMeta + 3] := pRefLb
  mem[pOutMeta + 4] := MrefF
  mem[pOutMeta + 5] := outerRef
  mem[pOutMeta + 6] := fOpen1
  mem[pOutMeta + 7] := fOpen2
  mem[pOutMeta + 8] := pMapA
  mem[pOutMeta + 9] := pMapR
  return pMapR + FR
}

def lpRunRefBandPasteSecondSpec (w : ℕ) : Spec LpRunRefBandPasteInput where
  pre := fun x args =>
    ⨆ (pP1Enc : ℕ) (pMREnc : ℕ) (rk11 : ℕ) (pOutMeta : ℕ) (pWk2 : ℕ) (oldMeta : List ℕ),
      ⌜args = [pP1Enc, x.p1.1.F, x.p1.2.2 2, x.p1.2.2 16, x.p1.2.2 20, x.p1.2.1 x.outer_out,
          pMREnc, x.M_R.F, x.f_rect, x.lenR, rk11, x.M_A.F, pOutMeta, pWk2] ∧
        LpRunRefBandPasteHyp x ∧
        oldMeta.length = 10 ∧
        pP1Enc + x.p1.1.encode.length < 2 ^ w ∧
        pMREnc + x.M_R.encode.length < 2 ^ w ∧
        rk11 + (x.M_A.F + 1) < 2 ^ w ∧
        pOutMeta + 10 < 2 ^ w ∧
        pWk2 + lpRunRefBandPasteSecondSpace x < 2 ^ w ∧
        4 * (x.p1.1.F + x.M_R.F) + 1 < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pP1Enc x.p1.1.encode *
      Assn.list pMREnc x.M_R.encode *
      Assn.list rk11 (tab (x.M_A.F + 1) x.p1.2.1) *
      Assn.list pOutMeta oldMeta *
      Assn.free pWk2 (lpRunRefBandPasteSecondSpace x)
  post := fun x args ret =>
    ⨆ (pP1Enc : ℕ) (pMREnc : ℕ) (rk11 : ℕ) (pOutMeta : ℕ) (pWk2 : ℕ)
      (pRefT0 : ℕ) (pRefT1 : ℕ) (pRefT2 : ℕ) (pRefLb : ℕ) (pMapA : ℕ) (pMapR : ℕ),
      ⌜args = [pP1Enc, x.p1.1.F, x.p1.2.2 2, x.p1.2.2 16, x.p1.2.2 20, x.p1.2.1 x.outer_out,
          pMREnc, x.M_R.F, x.f_rect, x.lenR, rk11, x.M_A.F, pOutMeta, pWk2] ∧
        ret = pWk2 + lpRunRefBandPasteSecondSpace x ∧
        pRefT0 + x.M_ref.F < 2 ^ w ∧ pRefT1 + x.M_ref.F < 2 ^ w ∧
        pRefT2 + x.M_ref.F < 2 ^ w ∧ pRefLb + x.M_ref.F < 2 ^ w ∧
        pMapA + x.M_A.F < 2 ^ w ∧ pMapR + x.M_R.F < 2 ^ w⌝ *
      Assn.list pRefT0 (mapT0Table x.M_ref.toMap) *
      Assn.list pRefT1 (mapT1Table x.M_ref.toMap) *
      Assn.list pRefT2 (mapT2Table x.M_ref.toMap) *
      Assn.list pRefLb (nodeMapLabEnc x.M_ref) *
      Assn.list pMapA (tab x.M_A.F x.mapAFn) *
      Assn.list pMapR (tab x.M_R.F x.mapRFn) *
      Assn.list pOutMeta [pRefT0, pRefT1, pRefT2, pRefLb, x.M_ref.F,
        x.outer_ref, x.f_open1, x.f_open2, pMapA, pMapR]

/-! ## 3. `lpRunRefBandPaste`: combined Stage (c) double-paste & unpack -/

/-- Emit `M_A.encode` and `M_R.encode`, double-paste `M_ref`, unpack `M_ref` into exact-length
plain tables, build `mapA` and `mapR`, write the 10-word summary at `pOutMeta`, and return
`hp + lpRunRefBandPasteSpace x`. -/
wram_def lpRunRefBandPaste (firstP secondP : ℕ)
    (pAT0, pAT1, pAT2, pALb, FA, outB, BF, pRT0, pRT1, pRT2, pRLb, FR,
      x1f, fRect, outerOut, omLen, lenR, pOutMeta, hp) {
  pWk2 := firstP(pAT0, pAT1, pAT2, pALb, FA, outB, BF, pRT0, pRT1, pRT2, pRLb, FR,
    x1f, outerOut, omLen, pOutMeta, hp)
  P1F := mem[pOutMeta + 0]
  b2 := mem[pOutMeta + 1]
  op1m := mem[pOutMeta + 2]
  op2m := mem[pOutMeta + 3]
  outm := mem[pOutMeta + 4]
  rk11 := mem[pOutMeta + 5]
  pMREnc := hp + 1 + 4 * FA
  pP1Enc := pMREnc + 1 + 4 * FR + 3 * FA + 3 * BF + 2
  endHp := secondP(pP1Enc, P1F, b2, op1m, op2m, outm, pMREnc, FR, fRect, lenR, rk11, FA,
    pOutMeta, pWk2)
  return endHp
}

/-- Specification of `lpRunRefBandPaste`. -/
def lpRunRefBandPasteSpec (w : ℕ) : Spec LpRunRefBandPasteInput where
  pre := fun x args =>
    ⨆ (pAT0 : ℕ) (pAT1 : ℕ) (pAT2 : ℕ) (pALb : ℕ) (outB : ℕ)
      (pRT0 : ℕ) (pRT1 : ℕ) (pRT2 : ℕ) (pRLb : ℕ) (pOutMeta : ℕ) (hp : ℕ),
      ⌜args = [pAT0, pAT1, pAT2, pALb, x.M_A.F, outB, x.B.F,
          pRT0, pRT1, pRT2, pRLb, x.M_R.F, x.x1_face, x.f_rect, x.outer_out,
          x.omLen, x.lenR, pOutMeta, hp] ∧
        LpRunRefBandPasteHyp x ∧
        pAT0 + x.M_A.F < 2 ^ w ∧ pAT1 + x.M_A.F < 2 ^ w ∧
        pAT2 + x.M_A.F < 2 ^ w ∧ pALb + x.M_A.F < 2 ^ w ∧
        outB + x.B.encode.length < 2 ^ w ∧
        pRT0 + x.M_R.F < 2 ^ w ∧ pRT1 + x.M_R.F < 2 ^ w ∧
        pRT2 + x.M_R.F < 2 ^ w ∧ pRLb + x.M_R.F < 2 ^ w ∧
        pOutMeta + 10 < 2 ^ w ∧ hp + lpRunRefBandPasteSpace x < 2 ^ w ∧
        4 * (x.M_A.F + x.B.F) + 1 < 2 ^ w ∧ 4 * (x.p1.1.F + x.M_R.F) + 1 < 2 ^ w ∧
        24 < 2 ^ w⌝ *
      Assn.list pAT0 (mapT0Table x.M_A.toMap) *
      Assn.list pAT1 (mapT1Table x.M_A.toMap) *
      Assn.list pAT2 (mapT2Table x.M_A.toMap) *
      Assn.list pALb (nodeMapLabEnc x.M_A) *
      Assn.list outB x.B.encode *
      Assn.list pRT0 (mapT0Table x.M_R.toMap) *
      Assn.list pRT1 (mapT1Table x.M_R.toMap) *
      Assn.list pRT2 (mapT2Table x.M_R.toMap) *
      Assn.list pRLb (nodeMapLabEnc x.M_R) *
      Assn.free pOutMeta 10 *
      Assn.free hp (lpRunRefBandPasteSpace x)
  post := fun x args ret =>
    ⨆ (pAT0 : ℕ) (pAT1 : ℕ) (pAT2 : ℕ) (pALb : ℕ) (outB : ℕ)
      (pRT0 : ℕ) (pRT1 : ℕ) (pRT2 : ℕ) (pRLb : ℕ) (pOutMeta : ℕ) (hp : ℕ)
      (pRefT0 : ℕ) (pRefT1 : ℕ) (pRefT2 : ℕ) (pRefLb : ℕ) (pMapA : ℕ) (pMapR : ℕ),
      ⌜args = [pAT0, pAT1, pAT2, pALb, x.M_A.F, outB, x.B.F,
          pRT0, pRT1, pRT2, pRLb, x.M_R.F, x.x1_face, x.f_rect, x.outer_out,
          x.omLen, x.lenR, pOutMeta, hp] ∧
        ret = hp + lpRunRefBandPasteSpace x ∧
        pRefT0 + x.M_ref.F < 2 ^ w ∧ pRefT1 + x.M_ref.F < 2 ^ w ∧
        pRefT2 + x.M_ref.F < 2 ^ w ∧ pRefLb + x.M_ref.F < 2 ^ w ∧
        pMapA + x.M_A.F < 2 ^ w ∧ pMapR + x.M_R.F < 2 ^ w⌝ *
      Assn.list pAT0 (mapT0Table x.M_A.toMap) *
      Assn.list pAT1 (mapT1Table x.M_A.toMap) *
      Assn.list pAT2 (mapT2Table x.M_A.toMap) *
      Assn.list pALb (nodeMapLabEnc x.M_A) *
      Assn.list outB x.B.encode *
      Assn.list pRT0 (mapT0Table x.M_R.toMap) *
      Assn.list pRT1 (mapT1Table x.M_R.toMap) *
      Assn.list pRT2 (mapT2Table x.M_R.toMap) *
      Assn.list pRLb (nodeMapLabEnc x.M_R) *
      Assn.list pRefT0 (mapT0Table x.M_ref.toMap) *
      Assn.list pRefT1 (mapT1Table x.M_ref.toMap) *
      Assn.list pRefT2 (mapT2Table x.M_ref.toMap) *
      Assn.list pRefLb (nodeMapLabEnc x.M_ref) *
      Assn.list pMapA (tab x.M_A.F x.mapAFn) *
      Assn.list pMapR (tab x.M_R.F x.mapRFn) *
      Assn.list pOutMeta [pRefT0, pRefT1, pRefT2, pRefLb, x.M_ref.F,
        x.outer_ref, x.f_open1, x.f_open2, pMapA, pMapR]

end

/-! ## Private Lemmas -/

private lemma paste_surfCount_mono (p : ℕ → Bool) {a b : ℕ} (h : a ≤ b) :
    surfCount p a ≤ surfCount p b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [surfCount_succ]; split <;> wr_omega

private lemma paste_nodeMap_enc0 (M : NodeMap) (cap : ℕ) :
    (M.encode ++ List.replicate (cap - M.encode.length) 0)[0]'(by
      simp [NodeMap.encode, Map.encode]) = M.F := by
  simp [NodeMap.encode, Map.encode]

private lemma paste_map_tab (n : ℕ) (f g : ℕ → ℕ) (T : List ℕ)
    (h : ∀ z < n, T.getD (f z) 0 = g z) :
    (((tab (n + 1) f).drop 0).take n).map (T.getD · 0) = tab n g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < n := by simpa using h2
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, Nat.zero_add,
    surf_getElem_tab]
  exact h i hi

private lemma paste_addOff_tab (n addVal : ℕ) (f : ℕ → ℕ) :
    (((tab (n + 1) f).drop 0).take n).map (addVal + ·) = tab n (fun z => addVal + f z) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, Nat.zero_add,
    surf_getElem_tab]

private lemma paste_first_free_split (hp FA BF FR : ℕ) :
    Assn.free hp (11 * FA + 7 * BF + 4 * FR + 5) =
      Assn.free hp (1 + 4 * FA) *
      Assn.free (hp + 1 + 4 * FA) (1 + 4 * FR) *
      Assn.free (hp + 1 + 4 * FA + 1 + 4 * FR) (3 * FA + 3 * BF + 2) *
      Assn.free (hp + 1 + 4 * FA + 1 + 4 * FR + 3 * FA + 3 * BF + 2) (1 + 4 * (FA + BF)) := by
  have hjoin : ∀ a m n, Assn.free a m * Assn.free (a + m) n = Assn.free a (m + n) :=
    fun a m n => (Assn.free_add' a m n).symm
  rw [show hp + 1 + 4 * FA + 1 + 4 * FR + 3 * FA + 3 * BF + 2 =
      hp + ((1 + 4 * FA) + (1 + 4 * FR) + (3 * FA + 3 * BF + 2)) by wr_omega]
  rw [show hp + 1 + 4 * FA + 1 + 4 * FR = hp + ((1 + 4 * FA) + (1 + 4 * FR)) by wr_omega]
  rw [show hp + 1 + 4 * FA = hp + (1 + 4 * FA) by wr_omega]
  rw [hjoin, hjoin, hjoin]; congr 1; wr_omega

private lemma paste_second_free_split (pWk2 FA FR P1F MrefF : ℕ) :
    Assn.free pWk2 (FA + 8 * FR + 7 * P1F + 4 * MrefF + 3) =
      Assn.free pWk2 (3 * P1F + 3 * FR + 2) *
      Assn.free (pWk2 + 3 * P1F + 3 * FR + 2) (1 + 4 * (P1F + FR)) *
      Assn.free (pWk2 + 3 * P1F + 3 * FR + 2 + 1 + 4 * (P1F + FR)) MrefF *
      Assn.free (pWk2 + 3 * P1F + 3 * FR + 2 + 1 + 4 * (P1F + FR) + MrefF) MrefF *
      Assn.free (pWk2 + 3 * P1F + 3 * FR + 2 + 1 + 4 * (P1F + FR) + MrefF + MrefF) MrefF *
      Assn.free (pWk2 + 3 * P1F + 3 * FR + 2 + 1 + 4 * (P1F + FR) + MrefF + MrefF + MrefF) MrefF *
      Assn.free (pWk2 + 3 * P1F + 3 * FR + 2 + 1 + 4 * (P1F + FR) + MrefF + MrefF + MrefF + MrefF) FA *
      Assn.free (pWk2 + 3 * P1F + 3 * FR + 2 + 1 + 4 * (P1F + FR) + MrefF + MrefF + MrefF + MrefF + FA) FR := by
  have hjoin : ∀ a m n, Assn.free a m * Assn.free (a + m) n = Assn.free a (m + n) :=
    fun a m n => (Assn.free_add' a m n).symm
  rw [show pWk2 + 3 * P1F + 3 * FR + 2 + 1 + 4 * (P1F + FR) + MrefF + MrefF + MrefF + MrefF + FA =
      pWk2 + ((3 * P1F + 3 * FR + 2) + (1 + 4 * (P1F + FR)) + MrefF + MrefF + MrefF + MrefF + FA) by wr_omega]
  rw [show pWk2 + 3 * P1F + 3 * FR + 2 + 1 + 4 * (P1F + FR) + MrefF + MrefF + MrefF + MrefF =
      pWk2 + ((3 * P1F + 3 * FR + 2) + (1 + 4 * (P1F + FR)) + MrefF + MrefF + MrefF + MrefF) by wr_omega]
  rw [show pWk2 + 3 * P1F + 3 * FR + 2 + 1 + 4 * (P1F + FR) + MrefF + MrefF + MrefF =
      pWk2 + ((3 * P1F + 3 * FR + 2) + (1 + 4 * (P1F + FR)) + MrefF + MrefF + MrefF) by wr_omega]
  rw [show pWk2 + 3 * P1F + 3 * FR + 2 + 1 + 4 * (P1F + FR) + MrefF + MrefF =
      pWk2 + ((3 * P1F + 3 * FR + 2) + (1 + 4 * (P1F + FR)) + MrefF + MrefF) by wr_omega]
  rw [show pWk2 + 3 * P1F + 3 * FR + 2 + 1 + 4 * (P1F + FR) + MrefF =
      pWk2 + ((3 * P1F + 3 * FR + 2) + (1 + 4 * (P1F + FR)) + MrefF) by wr_omega]
  rw [show pWk2 + 3 * P1F + 3 * FR + 2 + 1 + 4 * (P1F + FR) =
      pWk2 + ((3 * P1F + 3 * FR + 2) + (1 + 4 * (P1F + FR))) by wr_omega]
  rw [show pWk2 + 3 * P1F + 3 * FR + 2 = pWk2 + (3 * P1F + 3 * FR + 2) by wr_omega]
  rw [hjoin, hjoin, hjoin, hjoin, hjoin, hjoin, hjoin]; congr 1; wr_omega

private lemma paste_list10_split (p : ℕ) (L : List ℕ) (hL : L.length = 10) :
    Assn.list p L =
      Assn.list p [L[0]'(by wr_omega), L[1]'(by wr_omega), L[2]'(by wr_omega), L[3]'(by wr_omega)] *
      Assn.list (p + 4) [L[4]'(by wr_omega), L[5]'(by wr_omega), L[6]'(by wr_omega), L[7]'(by wr_omega)] *
      Assn.list (p + 8) [L[8]'(by wr_omega), L[9]'(by wr_omega)] := by
  have hj : ∀ a (L1 L2 : List ℕ), Assn.list a L1 * Assn.list (a + L1.length) L2 = Assn.list a (L1 ++ L2) :=
    fun a L1 L2 => (Assn.list_append a L1 L2).symm
  rw [show p + 4 = p + 4 from rfl,
    show p + 4 = p + [L[0]'(by wr_omega), L[1]'(by wr_omega), L[2]'(by wr_omega), L[3]'(by wr_omega)].length from rfl, hj]
  rw [show p + 8 = p + ([L[0]'(by wr_omega), L[1]'(by wr_omega), L[2]'(by wr_omega), L[3]'(by wr_omega)] ++
      [L[4]'(by wr_omega), L[5]'(by wr_omega), L[6]'(by wr_omega), L[7]'(by wr_omega)]).length from rfl, hj]
  congr 1
  apply List.ext_getElem (by simp [hL])
  intro i hi1 hi2
  have hi : i < 10 := by wr_omega
  interval_cases i <;> rfl

/-! ## Verification Theorems -/

set_option maxHeartbeats 1200000 in
public theorem lpRunRefBandPasteFirst_meets {w : ℕ} {p : Program}
    {fn emitMapP pasteP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandPasteFirst emitMapP pasteP))
    (hEmit : Meets w p emitMapP ((bandEmitEncodedMapSpec w).withCost fun x _ => 140 * x.1.F + 50))
    (hPaste : Meets w p pasteP ((lbSimplePasteSpec w).withCost fun x _ =>
      lbSimplePasteCost x.M₁.F x.M₂.F)) :
    Meets w p fn ((lpRunRefBandPasteFirstSpec w).withCost fun x _ =>
      lpRunRefBandPasteFirstCost x) := by
  sep_enter x with hHyp hpAT0 hpAT1 hpAT2 hpALb houtB hpRT0 hpRT1 hpRT2 hpRLb
    hpMeta hhp hF1w hw24
  dsimp only [lpRunRefBandPasteFirstCost, lpRunRefBandPasteFirstSpace] at *
  obtain ⟨hx1, h0B, hL1, hS1_B, hS1_A, hfl1, hp1_eq⟩ := hHyp.hPaste1
  have hOuterLt := hHyp.hOuterLt
  have hBF_ge := hHyp.hBF_ge
  wr_set FA := x.M_A.F with hFAdef
  wr_set BF := x.B.F with hBFdef
  wr_set FR := x.M_R.F with hFRdef
  wr_set P1 := x.p1.1 with hP1def
  wr_set P1F := P1.F with hP1Fdef
  have hP1_eq : P1 = NodeMap.pasteN x.M_A x.B ⟨x.x1_face, hx1⟩ ⟨0, h0B⟩ hHyp.hMA_cl hHyp.hB_cl hL1 hS1_B :=
    congrArg Prod.fst hp1_eq
  have hinL1_eq : x.p1.2.1 = NodeMap.pasteInLN x.M_A ⟨x.x1_face, hx1⟩ :=
    congrArg (fun t => t.2.1) hp1_eq
  have hinR1_eq : x.p1.2.2 = NodeMap.pasteInRN x.M_A x.B ⟨x.x1_face, hx1⟩ ⟨0, h0B⟩ :=
    congrArg (fun t => t.2.2) hp1_eq
  have hP1F_le : P1F ≤ FA + BF := by
    have hF : P1F = surfCount (x.M_A.outFace ⟨x.x1_face, hx1⟩) FA +
        surfCount (x.B.outFace ⟨0, h0B⟩) BF := by rw [hP1Fdef, hP1_eq]; rfl
    have h1 := surfCount_le (x.M_A.outFace ⟨x.x1_face, hx1⟩) FA
    have h2 := surfCount_le (x.B.outFace ⟨0, h0B⟩) BF; wr_omega
  have hP1_enc_len : P1.encode.length = 1 + 4 * P1F := surf_encode_length P1
  have hB_enc_len : x.B.encode.length = 1 + 4 * BF := surf_encode_length x.B
  have hAT0 : mapT0Table x.M_A.toMap = tab FA x.M_A.t0N := mapT0Table_eq_tab _
  have hAT1 : mapT1Table x.M_A.toMap = tab FA x.M_A.t1N := mapT1Table_eq_tab _
  have hAT2 : mapT2Table x.M_A.toMap = tab FA x.M_A.t2N := mapT2Table_eq_tab _
  have hALb : nodeMapLabEnc x.M_A = tab FA x.M_A.labN := rfl
  have hRT0 : mapT0Table x.M_R.toMap = tab FR x.M_R.t0N := mapT0Table_eq_tab _
  have hRT1 : mapT1Table x.M_R.toMap = tab FR x.M_R.t1N := mapT1Table_eq_tab _
  have hRT2 : mapT2Table x.M_R.toMap = tab FR x.M_R.t2N := mapT2Table_eq_tab _
  have hRLb : nodeMapLabEnc x.M_R = tab FR x.M_R.labN := rfl
  sep_apply (paste_first_free_split hp_1 FA BF FR)
  sep_apply (show Assn.list pAT0 (mapT0Table x.M_A.toMap) = Assn.list pAT0 (tab FA x.M_A.t0N) from congrArg _ hAT0)
  sep_apply (show Assn.list pAT1 (mapT1Table x.M_A.toMap) = Assn.list pAT1 (tab FA x.M_A.t1N) from congrArg _ hAT1)
  sep_apply (show Assn.list pAT2 (mapT2Table x.M_A.toMap) = Assn.list pAT2 (tab FA x.M_A.t2N) from congrArg _ hAT2)
  sep_apply (show Assn.list pALb (nodeMapLabEnc x.M_A) = Assn.list pALb (tab FA x.M_A.labN) from congrArg _ hALb)
  sep_apply (show Assn.list pRT0 (mapT0Table x.M_R.toMap) = Assn.list pRT0 (tab FR x.M_R.t0N) from congrArg _ hRT0)
  sep_apply (show Assn.list pRT1 (mapT1Table x.M_R.toMap) = Assn.list pRT1 (tab FR x.M_R.t1N) from congrArg _ hRT1)
  sep_apply (show Assn.list pRT2 (mapT2Table x.M_R.toMap) = Assn.list pRT2 (tab FR x.M_R.t2N) from congrArg _ hRT2)
  sep_apply (show Assn.list pRLb (nodeMapLabEnc x.M_R) = Assn.list pRLb (tab FR x.M_R.labN) from congrArg _ hRLb)
  sep_step; sep_step; sep_step; sep_step
  sep_step from (x.M_A, FA)
  sep_step from (x.M_R, FR)
  sep_step from (⟨x.M_A, x.B, ⟨x.x1_face, hx1⟩, ⟨0, h0B⟩, hHyp.hMA_cl, hHyp.hB_cl, hL1, hS1_A, hS1_B,
    1 + 4 * (FA + BF)⟩ : SimplePasteInput)
  rw [← hP1_eq]
  have hP1_get0 := paste_nodeMap_enc0 P1 (1 + 4 * (FA + BF))
  sep_step; rw [hP1_get0] at hP1F_1; subst P1F_1
  sep_step
  have hidx_rk11 : ∀ z, rk11 + z - (pWk1 + 2 * x.M_A.F) = z := fun z => by wr_omega
  sep_step; simp only [hidx_rk11, surf_getElem_tab, NodeMap.pasteInLN] at hn11; subst n11
  sep_step
  have hidx_rk21 : ∀ z, rk21 + z - (pWk1 + 3 * x.M_A.F + 1 + 2 * x.B.F) = z := fun z => by wr_omega
  have hrk21_val : ∀ z (hz : z < BF),
      surfCount (x.M_A.outFace ⟨x.x1_face, hx1⟩) FA +
        surfCount (x.B.outFace ⟨0, h0B⟩) z = x.p1.2.2 z := fun z hz => by
    rw [hinR1_eq]; rfl
  have hscA := surfCount_le (x.M_A.outFace ⟨x.x1_face, hx1⟩) FA
  have hscB2 := surfCount_le (x.B.outFace ⟨0, h0B⟩) 2
  have hscB16 := surfCount_le (x.B.outFace ⟨0, h0B⟩) 16
  have hscB20 := surfCount_le (x.B.outFace ⟨0, h0B⟩) 20
  sep_step; simp only [hidx_rk21, surf_getElem_tab, show 2 ≤ x.B.F by wr_omega, ↓reduceIte] at hb2
  rw [hrk21_val 2 (by wr_omega)] at hb2; subst b2
  sep_step; simp only [hidx_rk21, surf_getElem_tab, show 16 ≤ x.B.F by wr_omega, ↓reduceIte] at hop1m
  rw [hrk21_val 16 (by wr_omega)] at hop1m; subst op1m
  sep_step; simp only [hidx_rk21, surf_getElem_tab, show 20 ≤ x.B.F by wr_omega, ↓reduceIte] at hop2m
  rw [hrk21_val 20 (by wr_omega)] at hop2m; subst op2m
  sep_step; simp only [hidx_rk11, surf_getElem_tab, ← hinL1_eq] at houtm; subst outm
  sep_apply (show Assn.free pOutMeta 6 =
      Assn.list pOutMeta [0, 0, 0, 0] * Assn.list (pOutMeta + 4) [0, 0] by
    rw [show (6 : ℕ) = 4 + 2 from rfl, Assn.free_add']; rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.set_cons_zero, List.set_cons_succ]
  sep_apply (show Assn.list pOutMeta [P1F, x.p1.2.2 2, x.p1.2.2 16, x.p1.2.2 20] *
      Assn.list (pOutMeta + 4) [x.p1.2.1 x.outer_out, rk11] =
      Assn.list pOutMeta [P1F, x.p1.2.2 2, x.p1.2.2 16, x.p1.2.2 20, x.p1.2.1 x.outer_out, rk11] by
    rw [show pOutMeta + 4 = pOutMeta + [P1F, x.p1.2.2 2, x.p1.2.2 16, x.p1.2.2 20].length from rfl,
      ← Assn.list_append]; rfl)
  sep_apply (show Assn.list pP1Enc (P1.encode ++ List.replicate (1 + 4 * (FA + BF) - P1.encode.length) 0) =
      Assn.list pP1Enc P1.encode *
      Assn.list (pP1Enc + P1.encode.length) (List.replicate (1 + 4 * (FA + BF) - P1.encode.length) 0)
    from Assn.list_append _ _ _)
  sep_apply (show Assn.list (pWk1 + 2 * FA) (tab (FA + 1) (NodeMap.pasteInLN x.M_A ⟨x.x1_face, hx1⟩)) =
      Assn.list (pWk1 + 2 * FA) (tab (FA + 1) x.p1.2.1) from congrArg _ (by rw [← hinL1_eq]))
  sep_apply (show Assn.list pAT0 (tab FA x.M_A.t0N) = Assn.list pAT0 (mapT0Table x.M_A.toMap) from congrArg _ hAT0.symm)
  sep_apply (show Assn.list pAT1 (tab FA x.M_A.t1N) = Assn.list pAT1 (mapT1Table x.M_A.toMap) from congrArg _ hAT1.symm)
  sep_apply (show Assn.list pAT2 (tab FA x.M_A.t2N) = Assn.list pAT2 (mapT2Table x.M_A.toMap) from congrArg _ hAT2.symm)
  sep_apply (show Assn.list pALb (tab FA x.M_A.labN) = Assn.list pALb (nodeMapLabEnc x.M_A) from congrArg _ hALb.symm)
  sep_apply (show Assn.list pRT0 (tab FR x.M_R.t0N) = Assn.list pRT0 (mapT0Table x.M_R.toMap) from congrArg _ hRT0.symm)
  sep_apply (show Assn.list pRT1 (tab FR x.M_R.t1N) = Assn.list pRT1 (mapT1Table x.M_R.toMap) from congrArg _ hRT1.symm)
  sep_apply (show Assn.list pRT2 (tab FR x.M_R.t2N) = Assn.list pRT2 (mapT2Table x.M_R.toMap) from congrArg _ hRT2.symm)
  sep_apply (show Assn.list pRLb (tab FR x.M_R.labN) = Assn.list pRLb (nodeMapLabEnc x.M_R) from congrArg _ hRLb.symm)
  dsimp only [lbSimplePasteCost, FA, BF, FR, P1, P1F] at *
  sep_step
  all_goals (
    try dsimp only [lpRunRefBandPasteFirstSpace]
    try simp only [hidx_rk21, surf_getElem_tab, show 2 ≤ x.B.F by wr_omega,
      show 16 ≤ x.B.F by wr_omega, show 20 ≤ x.B.F by wr_omega, ↓reduceIte]
    wr_omega)

set_option maxHeartbeats 1200000 in
public theorem lpRunRefBandPasteSecond_meets {w : ℕ} {p : Program}
    {fn pasteP unpackMapP mapSliceP addOffP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandPasteSecond pasteP unpackMapP mapSliceP addOffP))
    (hPaste : Meets w p pasteP ((lbSimplePasteSpec w).withCost fun x _ =>
      lbSimplePasteCost x.M₁.F x.M₂.F))
    (hUnpack : Meets w p unpackMapP ((lcUnpackMapSpec w).withCost fun x _ => lcUnpackMapCost x.1.F))
    (hMap : Meets w p mapSliceP ((lcMapSliceOffSpec w).withCost fun x _ => 50 * x.len + 20))
    (hAdd : Meets w p addOffP ((lpRunRefBandAddOffSpec w).withCost fun x _ =>
      lpRunRefBandAddOffCost x.len)) :
    Meets w p fn ((lpRunRefBandPasteSecondSpec w).withCost fun x _ =>
      lpRunRefBandPasteSecondCost x) := by
  sep_enter x with hHyp holdL hpP1 hpMR hrk11 hpMeta hpWk2 hF2w hw10
  dsimp only [lpRunRefBandPasteSecondCost, lpRunRefBandPasteSecondSpace] at *
  obtain ⟨hx1, h0B, hL1, hS1_B, hS1_A, hfl1, hp1_eq⟩ := hHyp.hPaste1
  obtain ⟨hP1_cl, hMR_cl, hb2, hfR, hL2, hS2_MR, hS2_P1, hop1, hop2, hfl2, hp2_eq⟩ := hHyp.hPaste2
  have hOuterLt := hHyp.hOuterLt
  wr_set FA := x.M_A.F with hFAdef
  wr_set FR := x.M_R.F with hFRdef
  wr_set P1 := x.p1.1 with hP1def
  wr_set P1F := P1.F with hP1Fdef
  wr_set Mref := x.M_ref with hMrefdef
  wr_set MrefF := Mref.F with hMrefFdef
  have hP1_eq : P1 = NodeMap.pasteN x.M_A x.B ⟨x.x1_face, hx1⟩ ⟨0, h0B⟩ hHyp.hMA_cl hHyp.hB_cl hL1 hS1_B :=
    congrArg Prod.fst hp1_eq
  have hinL1_eq : x.p1.2.1 = NodeMap.pasteInLN x.M_A ⟨x.x1_face, hx1⟩ :=
    congrArg (fun t => t.2.1) hp1_eq
  have hMref_eq : Mref = NodeMap.pasteN P1 x.M_R ⟨x.p1.2.2 2, hb2⟩ ⟨x.f_rect, hfR⟩ hP1_cl hMR_cl hL2 hS2_MR :=
    congrArg Prod.fst hp2_eq
  have hinL2_eq : x.p2.2.1 = NodeMap.pasteInLN P1 ⟨x.p1.2.2 2, hb2⟩ :=
    congrArg (fun t => t.2.1) hp2_eq
  have hinR2_eq : x.p2.2.2 = NodeMap.pasteInRN P1 x.M_R ⟨x.p1.2.2 2, hb2⟩ ⟨x.f_rect, hfR⟩ :=
    congrArg (fun t => t.2.2) hp2_eq
  have hP1F_val : P1F = surfCount (x.M_A.outFace ⟨x.x1_face, hx1⟩) FA +
      surfCount (x.B.outFace ⟨0, h0B⟩) x.B.F := by rw [hP1Fdef, hP1_eq]; rfl
  have hMrefF_le : MrefF ≤ P1F + FR := by
    have hF : MrefF = surfCount (P1.outFace ⟨x.p1.2.2 2, hb2⟩) P1F +
        surfCount (x.M_R.outFace ⟨x.f_rect, hfR⟩) FR := by rw [hMrefFdef, hMref_eq]; rfl
    have h1 := surfCount_le (P1.outFace ⟨x.p1.2.2 2, hb2⟩) P1F
    have h2 := surfCount_le (x.M_R.outFace ⟨x.f_rect, hfR⟩) FR; wr_omega
  have houtm_le : x.p1.2.1 x.outer_out ≤ P1F := by
    rw [hinL1_eq, hP1F_val]
    have h1 := paste_surfCount_mono (x.M_A.outFace ⟨x.x1_face, hx1⟩) (Nat.le_of_lt hOuterLt)
    dsimp only [NodeMap.pasteInLN]; wr_omega
  have hMref_enc_len : Mref.encode.length = 1 + 4 * MrefF := surf_encode_length Mref
  have hP1_enc_len : P1.encode.length = 1 + 4 * P1F := surf_encode_length P1
  have hMR_enc_len : x.M_R.encode.length = 1 + 4 * FR := surf_encode_length x.M_R
  have hfl2' : x.lenR = P1.faceLength ⟨x.p1.2.2 2, hb2⟩ := hfl2.symm
  sep_apply (paste_second_free_split pWk2 FA FR P1F MrefF)
  sep_step
  sep_step from (⟨P1, x.M_R, ⟨x.p1.2.2 2, hb2⟩, ⟨x.f_rect, hfR⟩, hP1_cl, hMR_cl, hL2, hS2_P1, hS2_MR,
    1 + 4 * (P1F + FR)⟩ : SimplePasteInput)
  rw [← hMref_eq]
  have hMref_get0 := paste_nodeMap_enc0 Mref (1 + 4 * (P1F + FR))
  sep_step; rw [hMref_get0] at hMrefF_1; subst MrefF_1
  sep_step
  have hidx_rk12 : ∀ z, rk12 + z - (pWk2 + 2 * P1.F) = z := fun z => by wr_omega
  sep_step; simp only [hidx_rk12, surf_getElem_tab, NodeMap.pasteInLN] at hn12; subst n12
  sep_step
  sep_step; simp only [hidx_rk12, surf_getElem_tab, ← hinL2_eq] at houterRef; subst outerRef
  sep_step; simp only [hidx_rk12, surf_getElem_tab, ← hinL2_eq] at hfOpen1; subst fOpen1
  sep_step; simp only [hidx_rk12, surf_getElem_tab, ← hinL2_eq] at hfOpen2; subst fOpen2
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.list pMrefEnc (Mref.encode ++ List.replicate (1 + 4 * (P1F + FR) - Mref.encode.length) 0) =
      Assn.list pMrefEnc Mref.encode *
      Assn.list (pMrefEnc + Mref.encode.length) (List.replicate (1 + 4 * (P1F + FR) - Mref.encode.length) 0)
    from Assn.list_append _ _ _)
  sep_step from (Mref, MrefF)
  wr_set rk11L := tab (FA + 1) x.p1.2.1
  wr_set rk12L := tab (P1F + 1) (NodeMap.pasteInLN P1 ⟨x.p1.2.2 2, hb2⟩)
  wr_set rk22L := tab (FR + 1) fun z => if z ≤ FR then surfCount (x.M_R.outFace ⟨x.f_rect, hfR⟩) z else 0
  have hrk11L_len : rk11L.length = FA + 1 := surf_length_tab _ _
  have hrk12L_len : rk12L.length = P1F + 1 := surf_length_tab _ _
  have hrk22L_len : rk22L.length = FR + 1 := surf_length_tab _ _
  have hrk11_bd : ∀ z ∈ (rk11L.drop 0).take FA, z < rk12L.length := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    have hiF : i < FA := by simp [rk11L] at hi; wr_omega
    simp only [List.getElem_take, List.getElem_drop, Nat.zero_add, rk11L, surf_getElem_tab,
      hinL1_eq, NodeMap.pasteInLN, rk12L, surf_length_tab]
    have hle := paste_surfCount_mono (x.M_A.outFace ⟨x.x1_face, hx1⟩) (Nat.le_of_lt hiF)
    wr_omega
  sep_apply (show Assn.free pMapA FA = Assn.list pMapA (List.replicate FA 0) from rfl)
  sep_step from (⟨rk11L, 0, FA, rk12L, List.replicate FA 0, 0⟩ : MapSliceOffInput)
  have hmapA_eq : (List.replicate FA 0).take 0 ++
      ((rk11L.drop 0).take FA).map (rk12L.getD · 0) ++ (List.replicate FA 0).drop (0 + FA) =
      tab FA x.mapAFn := by
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
      List.replicate_zero, List.append_nil]
    apply paste_map_tab FA _ x.mapAFn rk12L
    intro z hz
    have hle : x.p1.2.1 z ≤ P1F := by
      rw [hinL1_eq, hP1F_val]; dsimp only [NodeMap.pasteInLN]
      have := paste_surfCount_mono (x.M_A.outFace ⟨x.x1_face, hx1⟩) (Nat.le_of_lt hz); wr_omega
    rw [List.getD_eq_getElem _ _ (by simp [rk12L]; wr_omega)]
    simp only [rk12L, surf_getElem_tab, LpRunRefBandPasteInput.mapAFn, hinL2_eq]
  rw [hmapA_eq]
  have hrk22_bd : ∀ i < FR, surfCount (P1.outFace ⟨x.p1.2.2 2, hb2⟩) P1F +
      rk22L.getD (0 + i) 0 < 2 ^ w := by
    intro i hi
    rw [Nat.zero_add, List.getD_eq_getElem _ _ (by simp [rk22L]; wr_omega)]
    simp only [rk22L, surf_getElem_tab, show i ≤ FR by wr_omega, ↓reduceIte]
    have h1 := surfCount_le (P1.outFace ⟨x.p1.2.2 2, hb2⟩) P1F
    have h2 := surfCount_le (x.M_R.outFace ⟨x.f_rect, hfR⟩) i
    wr_omega
  sep_apply (show Assn.free (pMapA + FA) FR = Assn.list (pMapA + FA) (List.replicate FR 0) from rfl)
  sep_step from (⟨rk22L, 0, FR, surfCount (P1.outFace ⟨x.p1.2.2 2, hb2⟩) P1F,
    List.replicate FR 0, 0⟩ : LpRunRefBandAddOffInput)
  have hmapR_eq : (List.replicate FR 0).take 0 ++
      ((rk22L.drop 0).take FR).map (surfCount (P1.outFace ⟨x.p1.2.2 2, hb2⟩) P1F + ·) ++
      (List.replicate FR 0).drop (0 + FR) = tab FR x.mapRFn := by
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
      List.replicate_zero, List.append_nil]
    rw [paste_addOff_tab]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < FR := by simpa using h2
    simp only [surf_getElem_tab, show i ≤ FR by wr_omega, ↓reduceIte, LpRunRefBandPasteInput.mapRFn,
      hinR2_eq, NodeMap.pasteInRN, hP1Fdef]
  rw [hmapR_eq]
  sep_apply (paste_list10_split pOutMeta oldMeta holdL)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.set_cons_zero, List.set_cons_succ]
  sep_apply (show Assn.list pOutMeta [pRefT0, pRefT1, pRefT2, pRefLb] *
      Assn.list (pOutMeta + 4) [MrefF, x.outer_ref, x.f_open1, x.f_open2] *
      Assn.list (pOutMeta + 8) [pMapA, pMapA + FA] =
      Assn.list pOutMeta [pRefT0, pRefT1, pRefT2, pRefLb, MrefF,
        x.outer_ref, x.f_open1, x.f_open2, pMapA, pMapA + FA] by
    have hj : ∀ a (L1 L2 : List ℕ), Assn.list a L1 * Assn.list (a + L1.length) L2 = Assn.list a (L1 ++ L2) :=
      fun a L1 L2 => (Assn.list_append a L1 L2).symm
    rw [show pOutMeta + 4 = pOutMeta + [pRefT0, pRefT1, pRefT2, pRefLb].length from rfl, hj]
    rw [show pOutMeta + 8 = pOutMeta + ([pRefT0, pRefT1, pRefT2, pRefLb] ++
      [MrefF, x.outer_ref, x.f_open1, x.f_open2]).length from rfl, hj]
    rfl)
  have hRefT0 : tab MrefF Mref.t0N = mapT0Table Mref.toMap := (mapT0Table_eq_tab _).symm
  have hRefT1 : tab MrefF Mref.t1N = mapT1Table Mref.toMap := (mapT1Table_eq_tab _).symm
  have hRefT2 : tab MrefF Mref.t2N = mapT2Table Mref.toMap := (mapT2Table_eq_tab _).symm
  have hRefLb : tab MrefF Mref.labN = nodeMapLabEnc Mref := rfl
  sep_apply (show Assn.list pRefT0 (tab MrefF Mref.t0N) = Assn.list pRefT0 (mapT0Table Mref.toMap) from congrArg _ hRefT0)
  sep_apply (show Assn.list pRefT1 (tab MrefF Mref.t1N) = Assn.list pRefT1 (mapT1Table Mref.toMap) from congrArg _ hRefT1)
  sep_apply (show Assn.list pRefT2 (tab MrefF Mref.t2N) = Assn.list pRefT2 (mapT2Table Mref.toMap) from congrArg _ hRefT2)
  sep_apply (show Assn.list pRefLb (tab MrefF Mref.labN) = Assn.list pRefLb (nodeMapLabEnc Mref) from congrArg _ hRefLb)
  dsimp only [lbSimplePasteCost, lcUnpackMapCost, lpRunRefBandAddOffCost, FA, FR, P1, P1F, Mref, MrefF] at *
  sep_step
  all_goals (dsimp only [lpRunRefBandPasteSecondSpace]; wr_omega)

set_option maxHeartbeats 800000 in
public theorem lpRunRefBandPaste_meets {w : ℕ} {p : Program}
    {fn firstP secondP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandPaste firstP secondP))
    (hFirst : Meets w p firstP ((lpRunRefBandPasteFirstSpec w).withCost fun x _ =>
      lpRunRefBandPasteFirstCost x))
    (hSecond : Meets w p secondP ((lpRunRefBandPasteSecondSpec w).withCost fun x _ =>
      lpRunRefBandPasteSecondCost x)) :
    Meets w p fn ((lpRunRefBandPasteSpec w).withCost fun x _ =>
      lpRunRefBandPasteCost x) := by
  sep_enter x with hHyp hpAT0 hpAT1 hpAT2 hpALb houtB hpRT0 hpRT1 hpRT2 hpRLb
    hpMeta hhp hF1w hF2w hw24
  dsimp only [lpRunRefBandPasteCost, lpRunRefBandPasteSpace] at *
  have hsp : lpRunRefBandPasteFirstSpace x + lpRunRefBandPasteSecondSpace x =
      12 * x.M_A.F + 7 * x.B.F + 12 * x.M_R.F + 7 * x.p1.1.F + 4 * x.M_ref.F + 8 := by
    dsimp only [lpRunRefBandPasteFirstSpace, lpRunRefBandPasteSecondSpace]; wr_omega
  sep_apply (show Assn.free pOutMeta 10 = Assn.free pOutMeta 6 * Assn.list (pOutMeta + 6) [0, 0, 0, 0] by
    rw [show Assn.list (pOutMeta + 6) [0, 0, 0, 0] = Assn.free (pOutMeta + 6) 4 from rfl, ← Assn.free_add'])
  sep_apply (show Assn.free hp_1 (12 * x.M_A.F + 7 * x.B.F + 12 * x.M_R.F + 7 * x.p1.1.F + 4 * x.M_ref.F + 8) =
      Assn.free hp_1 (lpRunRefBandPasteFirstSpace x) *
      Assn.free (hp_1 + lpRunRefBandPasteFirstSpace x) (lpRunRefBandPasteSecondSpace x) by
    rw [← hsp, Assn.free_add'])
  sep_step from x
  subst pWk2
  sep_step; simp only [List.getElem_cons_zero] at hP1F; subst P1F
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb2; subst b2
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hop1m; subst op1m
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hop2m; subst op2m
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at houtm; subst outm
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hrk11; subst rk11
  sep_step; sep_step
  wr_set oldM : List ℕ := [x.p1.1.F, x.p1.2.2 2, x.p1.2.2 16, x.p1.2.2 20, x.p1.2.1 x.outer_out,
    hp_1 + 1 + 4 * x.M_A.F + 1 + 4 * x.M_R.F + 2 * x.M_A.F, 0, 0, 0, 0]
  sep_apply (show Assn.list pOutMeta [x.p1.1.F, x.p1.2.2 2, x.p1.2.2 16, x.p1.2.2 20,
        x.p1.2.1 x.outer_out, hp_1 + 1 + 4 * x.M_A.F + 1 + 4 * x.M_R.F + 2 * x.M_A.F] *
      Assn.list (pOutMeta + 6) [0, 0, 0, 0] = Assn.list pOutMeta oldM by
    rw [show pOutMeta + 6 = pOutMeta + [x.p1.1.F, x.p1.2.2 2, x.p1.2.2 16, x.p1.2.2 20,
      x.p1.2.1 x.outer_out, hp_1 + 1 + 4 * x.M_A.F + 1 + 4 * x.M_R.F + 2 * x.M_A.F].length from rfl,
      ← Assn.list_append]; rfl)
  have hP1enc : x.p1.1.encode.length = 1 + 4 * x.p1.1.F := surf_encode_length x.p1.1
  have hMRenc : x.M_R.encode.length = 1 + 4 * x.M_R.F := surf_encode_length x.M_R
  have hP1F_le : x.p1.1.F ≤ x.M_A.F + x.B.F := by
    obtain ⟨hx1, h0B, hL1, hS1_B, _, _, hp1_eq⟩ := hHyp.hPaste1
    have hP1_eq := congrArg Prod.fst hp1_eq
    have hF : x.p1.1.F = surfCount (x.M_A.outFace ⟨x.x1_face, hx1⟩) x.M_A.F +
        surfCount (x.B.outFace ⟨0, h0B⟩) x.B.F := by rw [hP1_eq]; rfl
    have h1 := surfCount_le (x.M_A.outFace ⟨x.x1_face, hx1⟩) x.M_A.F
    have h2 := surfCount_le (x.B.outFace ⟨0, h0B⟩) x.B.F; wr_omega
  sep_step from x with hendHp hRT0w hRT1w hRT2w hRLbw hMAw hMRw
  dsimp only [lpRunRefBandPasteFirstCost, lpRunRefBandPasteSecondCost,
    lpRunRefBandPasteFirstSpace, lpRunRefBandPasteSecondSpace] at *
  sep_step
  dsimp only [lpRunRefBandPasteSpace]; wr_omega

end MinorDecomp
