/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutMath
public import MinorDecomp.Nest.BandAlgoGlueHost
public import MinorDecomp.Nest.BandAlgoLetterBuildProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap Stage (f) Helper 4: Hole Lists, Host Fill, and 5-Part Answer Emit (`BandAlgoLetterCrossRunOutEmit`)

Calls `"lcBuildHoleLists"`, `"lb.fillHostHole"`, and `"lb.emitEncParts5"` on a contiguous bump
buffer `[vWork, vWork + emitSpace)` to construct:
- `holeVMask`, `holeEMask`, `Vh`, `Eh`,
- `B = letterFillHostDet H holeIdx.1 Vh Eh`, and
- `out = encParts [Zl, B.encode, Vh, Eh, cyl']` at `pAns`,
writes `(pAns, out.length)` at `(hp, hp + 1)`, collapses all intermediate work buffers in
`[vWork, pAns)` into a single `Assn.block vWork (pAns - vWork)`, and returns `pAns + out.length`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Pure input bundle for `lcRunOutEmit`. -/
structure LcRunOutEmitIn where
  nV : ℕ
  mE : ℕ
  coreVTop : List ℕ
  voutMask : List ℕ
  coreETop : List ℕ
  eoutMask : List ℕ
  Zl : List ℕ
  H : Rendition
  holeIdx : Fin H.cells.length
  cyl' : List ℕ
  pHEnc : ℕ
  pCylEnc : ℕ

/-- Hole vertex list computed by `lcRunOutEmit`. -/
def lcRunOutEmitVh (x : LcRunOutEmitIn) : List ℕ :=
  ascCompactList x.nV (orMasks x.nV x.coreVTop x.voutMask)

/-- Hole edge list computed by `lcRunOutEmit`. -/
def lcRunOutEmitEh (x : LcRunOutEmitIn) : List ℕ :=
  ascCompactList x.mE (orMasks x.mE x.coreETop x.eoutMask)

/-- Filled host rendition computed by `lcRunOutEmit`. -/
def lcRunOutEmitB (x : LcRunOutEmitIn) : Rendition :=
  letterFillHostDet x.H x.holeIdx.1 (lcRunOutEmitVh x) (lcRunOutEmitEh x)

/-- Final 5-part encoded answer words emitted by `lcRunOutEmit`. -/
def lcRunOutEmitOut (x : LcRunOutEmitIn) : List ℕ :=
  encParts [x.Zl, (lcRunOutEmitB x).encode, lcRunOutEmitVh x, lcRunOutEmitEh x, x.cyl']

/-- Exact work-buffer prefix length `[vWork, pAns)` used before the answer words. -/
def lcRunOutEmitPreLen (x : LcRunOutEmitIn) : ℕ :=
  3 * x.nV + 3 * x.mE + 2 + (lcRunOutEmitB x).encode.length

/-- Exact total bump-buffer length `[vWork, pAns + out.length)` consumed by `lcRunOutEmit`. -/
def lcRunOutEmitSpace (x : LcRunOutEmitIn) : ℕ :=
  lcRunOutEmitPreLen x + (lcRunOutEmitOut x).length

/-- Time cost of `lcRunOutEmit`. -/
def lcRunOutEmitCost (nV mE hLen cyl'Len : ℕ) : ℕ :=
  120 * cyl'Len + 360 * hLen + 820 * nV + 700 * mE + 1200

/-- Run `holeListsP`, `fillHostP`, and `emit5P`, store `(pAns, ansLen)` at `(hp, hp + 1)`,
and return `pAns + ansLen`. -/
wram_def lcRunOutEmit (holeListsP fillHostP emit5P : ℕ)
    (nV, mE, pCoreV, pVout, pCoreE, pEout, pZl, lenZl, pHostDesc, hpCyl, hp, vWork) {
  pHoleV := vWork
  pHoleE := pHoleV + nV
  pVh := pHoleE + mE
  pVInv := pVh + nV
  pEh := pVInv + nV
  pEInv := pEh + mE
  pLens := pEInv + mE
  pB := pLens + 2
  r := holeListsP(nV, mE, pCoreV, pVout, pCoreE, pEout, pHoleV, pHoleE, pVh, pVInv, pEh, pEInv, pLens)
  lenV := mem[pLens + 0]
  lenE := mem[pLens + 1]
  pH := mem[pHostDesc + 0]
  hLen := mem[pHostDesc + 1]
  holeIdx := mem[pHostDesc + 2]
  bLen := fillHostP(pH, hLen, holeIdx, pVh, lenV, pEh, lenE, pB)
  pAns := pB + bLen
  pCyl := mem[hpCyl + 0]
  cylLen := mem[hpCyl + 1]
  ansLen := emit5P(pZl, lenZl, pB, bLen, pVh, lenV, pEh, lenE, pCyl, cylLen, pAns)
  mem[hp + 0] := pAns
  mem[hp + 1] := ansLen
  return pAns + ansLen
}

/-- Specification of `lcRunOutEmit`. -/
def lcRunOutEmitSpec (w : ℕ) : Spec LcRunOutEmitIn where
  pre := fun x args =>
    let sp := lcRunOutEmitSpace x
    ⨆ (pCoreV : ℕ) (pVout : ℕ) (pCoreE : ℕ) (pEout : ℕ) (pZl : ℕ)
      (pHostDesc : ℕ) (hpCyl : ℕ) (hp : ℕ) (vWork : ℕ),
      ⌜args = [x.nV, x.mE, pCoreV, pVout, pCoreE, pEout, pZl, x.Zl.length,
          pHostDesc, hpCyl, hp, vWork] ∧
        x.coreVTop.length = x.nV ∧ x.voutMask.length = x.nV ∧
        x.coreETop.length = x.mE ∧ x.eoutMask.length = x.mE ∧
        x.Zl.length ≤ x.nV ∧
        pCoreV + x.nV < 2 ^ w ∧ pVout + x.nV < 2 ^ w ∧
        pCoreE + x.mE < 2 ^ w ∧ pEout + x.mE < 2 ^ w ∧
        pZl + x.Zl.length < 2 ^ w ∧
        pHostDesc + 3 < 2 ^ w ∧ x.pHEnc + x.H.encode.length < 2 ^ w ∧
        hpCyl + 2 < 2 ^ w ∧ x.pCylEnc + x.cyl'.length < 2 ^ w ∧
        hp + 2 < 2 ^ w ∧ vWork + sp < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pCoreV x.coreVTop * Assn.list pVout x.voutMask *
      Assn.list pCoreE x.coreETop * Assn.list pEout x.eoutMask *
      Assn.list pZl x.Zl *
      Assn.list pHostDesc [x.pHEnc, x.H.encode.length, x.holeIdx.1] *
      Assn.list x.pHEnc x.H.encode *
      (hpCyl ↦ x.pCylEnc) * (hpCyl + 1 ↦ x.cyl'.length) * Assn.list x.pCylEnc x.cyl' *
      Assn.free hp 2 * Assn.free vWork sp
  post := fun x args ret =>
    let preLen := lcRunOutEmitPreLen x
    let out := lcRunOutEmitOut x
    ⨆ (pCoreV : ℕ) (pVout : ℕ) (pCoreE : ℕ) (pEout : ℕ) (pZl : ℕ)
      (pHostDesc : ℕ) (hpCyl : ℕ) (hp : ℕ) (vWork : ℕ),
      ⌜args = [x.nV, x.mE, pCoreV, pVout, pCoreE, pEout, pZl, x.Zl.length,
          pHostDesc, hpCyl, hp, vWork] ∧
        ret = vWork + preLen + out.length⌝ *
      Assn.list pCoreV x.coreVTop * Assn.list pVout x.voutMask *
      Assn.list pCoreE x.coreETop * Assn.list pEout x.eoutMask *
      Assn.list pZl x.Zl *
      Assn.list pHostDesc [x.pHEnc, x.H.encode.length, x.holeIdx.1] *
      Assn.list x.pHEnc x.H.encode *
      (hpCyl ↦ x.pCylEnc) * (hpCyl + 1 ↦ x.cyl'.length) * Assn.list x.pCylEnc x.cyl' *
      (hp ↦ vWork + preLen) * (hp + 1 ↦ out.length) *
      Assn.block vWork preLen * Assn.list (vWork + preLen) out

end

private lemma emit_split_free (vWork nV mE bLen outLen : ℕ) :
    let a1 := vWork + nV
    let a2 := a1 + mE
    let a3 := a2 + nV
    let a4 := a3 + nV
    let a5 := a4 + mE
    let a6 := a5 + mE
    let a7 := a6 + 2
    let a8 := a7 + bLen
    Assn.free vWork (3 * nV + 3 * mE + 2 + bLen + outLen) =
      Assn.free vWork nV * Assn.free a1 mE *
      Assn.free a2 nV * Assn.free a3 nV *
      Assn.free a4 mE * Assn.free a5 mE *
      Assn.free a6 2 * Assn.free a7 bLen * Assn.free a8 outLen := by
  dsimp only
  rw [show 3 * nV + 3 * mE + 2 + bLen + outLen =
      (((((((nV + mE) + nV) + nV) + mE) + mE) + 2) + bLen) + outLen by wr_omega]
  simp only [assn_free_split]
  have h1 : vWork + (nV + mE) = vWork + nV + mE := by wr_omega
  have h2 : vWork + (nV + mE + nV) = vWork + nV + mE + nV := by wr_omega
  have h3 : vWork + (nV + mE + nV + nV) = vWork + nV + mE + nV + nV := by wr_omega
  have h4 : vWork + (nV + mE + nV + nV + mE) = vWork + nV + mE + nV + nV + mE := by wr_omega
  have h5 : vWork + (nV + mE + nV + nV + mE + mE) = vWork + nV + mE + nV + nV + mE + mE := by wr_omega
  have h6 : vWork + (nV + mE + nV + nV + mE + mE + 2) = vWork + nV + mE + nV + nV + mE + mE + 2 := by
    wr_omega
  have h7 : vWork + (nV + mE + nV + nV + mE + mE + 2 + bLen) =
      vWork + nV + mE + nV + nV + mE + mE + 2 + bLen := by wr_omega
  rw [h1, h2, h3, h4, h5, h6, h7]

private lemma emit_collapse_block {vWork pHoleE pVh pVInv pEh pEInv pLens pB nV mE bLen : ℕ}
    {holeV holeE Vh vInv Eh eInv lens Benc : List ℕ}
    (hp1 : pHoleE = vWork + nV) (hp2 : pVh = pHoleE + mE) (hp3 : pVInv = pVh + nV)
    (hp4 : pEh = pVInv + nV) (hp5 : pEInv = pEh + mE) (hp6 : pLens = pEInv + mE)
    (hp7 : pB = pLens + 2)
    (h1 : holeV.length = nV) (h2 : holeE.length = mE)
    (h3 : Vh.length ≤ nV) (h4 : vInv.length = nV)
    (h5 : Eh.length ≤ mE) (h6 : eInv.length = mE)
    (h7 : lens.length = 2) (h8 : Benc.length = bLen) :
    Assn.list vWork holeV * Assn.list pHoleE holeE *
      Assn.list pVh Vh * Assn.free (pVh + Vh.length) (nV - Vh.length) *
      Assn.list pVInv vInv *
      Assn.list pEh Eh * Assn.free (pEh + Eh.length) (mE - Eh.length) *
      Assn.list pEInv eInv * Assn.list pLens lens * Assn.list pB Benc ≤
      Assn.block vWork (3 * nV + 3 * mE + 2 + bLen) := by
  subst hp1 hp2 hp3 hp4 hp5 hp6 hp7
  have hbVh : Assn.list (vWork + nV + mE) Vh *
      Assn.free (vWork + nV + mE + Vh.length) (nV - Vh.length) ≤
      Assn.block (vWork + nV + mE) nV := by
    have hsplit : Assn.block (vWork + nV + mE) nV =
        Assn.block (vWork + nV + mE) Vh.length *
        Assn.block (vWork + nV + mE + Vh.length) (nV - Vh.length) := by
      rw [← Assn.block_add, Nat.add_sub_cancel' h3]
    rw [hsplit]
    gcongr
    · exact Assn.list_le_block rfl
    · exact Assn.free_le_block _ _
  have hbEh : Assn.list (vWork + nV + mE + nV + nV) Eh *
      Assn.free (vWork + nV + mE + nV + nV + Eh.length) (mE - Eh.length) ≤
      Assn.block (vWork + nV + mE + nV + nV) mE := by
    have hsplit : Assn.block (vWork + nV + mE + nV + nV) mE =
        Assn.block (vWork + nV + mE + nV + nV) Eh.length *
        Assn.block (vWork + nV + mE + nV + nV + Eh.length) (mE - Eh.length) := by
      rw [← Assn.block_add, Nat.add_sub_cancel' h5]
    rw [hsplit]
    gcongr
    · exact Assn.list_le_block rfl
    · exact Assn.free_le_block _ _
  have hblocks : Assn.block vWork (3 * nV + 3 * mE + 2 + bLen) =
      Assn.block vWork nV * Assn.block (vWork + nV) mE *
      Assn.block (vWork + nV + mE) nV * Assn.block (vWork + nV + mE + nV) nV *
      Assn.block (vWork + nV + mE + nV + nV) mE *
      Assn.block (vWork + nV + mE + nV + nV + mE) mE *
      Assn.block (vWork + nV + mE + nV + nV + mE + mE) 2 *
      Assn.block (vWork + nV + mE + nV + nV + mE + mE + 2) bLen := by
    rw [show 3 * nV + 3 * mE + 2 + bLen =
        ((((((nV + mE) + nV) + nV) + mE) + mE) + 2) + bLen by wr_omega]
    simp only [Assn.block_add, Nat.add_assoc, mul_assoc]
  rw [hblocks]
  calc Assn.list vWork holeV * Assn.list (vWork + nV) holeE *
        Assn.list (vWork + nV + mE) Vh *
        Assn.free (vWork + nV + mE + Vh.length) (nV - Vh.length) *
        Assn.list (vWork + nV + mE + nV) vInv *
        Assn.list (vWork + nV + mE + nV + nV) Eh *
        Assn.free (vWork + nV + mE + nV + nV + Eh.length) (mE - Eh.length) *
        Assn.list (vWork + nV + mE + nV + nV + mE) eInv *
        Assn.list (vWork + nV + mE + nV + nV + mE + mE) lens *
        Assn.list (vWork + nV + mE + nV + nV + mE + mE + 2) Benc
      = Assn.list vWork holeV * Assn.list (vWork + nV) holeE *
        (Assn.list (vWork + nV + mE) Vh *
          Assn.free (vWork + nV + mE + Vh.length) (nV - Vh.length)) *
        Assn.list (vWork + nV + mE + nV) vInv *
        (Assn.list (vWork + nV + mE + nV + nV) Eh *
          Assn.free (vWork + nV + mE + nV + nV + Eh.length) (mE - Eh.length)) *
        Assn.list (vWork + nV + mE + nV + nV + mE) eInv *
        Assn.list (vWork + nV + mE + nV + nV + mE + mE) lens *
        Assn.list (vWork + nV + mE + nV + nV + mE + mE + 2) Benc := by ac_rfl
    _ ≤ _ := by
      gcongr
      · exact Assn.list_le_block h1
      · exact Assn.list_le_block h2
      · exact Assn.list_le_block h4
      · exact Assn.list_le_block h6
      · exact Assn.list_le_block h7
      · exact Assn.list_le_block h8

set_option maxHeartbeats 1200000 in
public theorem lcRunOutEmit_meets {w : ℕ} {p : Program} {fn holeListsP fillHostP emit5P : ℕ}
    (hproc : p.procs[fn]? = some (lcRunOutEmit holeListsP fillHostP emit5P))
    (hHL : Meets w p holeListsP ((lcBuildHoleListsSpec w).withCost fun x _ =>
      lcBuildHoleListsCost x.n x.m))
    (hFH : Meets w p fillHostP ((lbFillHostHoleSpec w).withCost fun x _ =>
      lbFillHostHoleCost x.H.encode.length x.Vh.length x.Eh.length))
    (hE5 : Meets w p emit5P ((lbEmitEncParts5Spec w).withCost fun x _ =>
      lbEmitEncParts5Cost x.W0.length x.W1.length x.W2.length x.W3.length x.W4.length)) :
    Meets w p fn ((lcRunOutEmitSpec w).withCost fun x _ =>
      lcRunOutEmitCost x.nV x.mE x.H.encode.length x.cyl'.length) := by
  sep_enter x with hcvL hvoL hceL heoL hzlLe hpCV hpVO hpCE hpEO hpZl
    hpHD hpHW hhpC hpCylW hhp hvW hw2
  dsimp only [lcRunOutEmitCost]
  wr_set Vh := lcRunOutEmitVh x
  wr_set Eh := lcRunOutEmitEh x
  wr_set B := lcRunOutEmitB x
  wr_set out := lcRunOutEmitOut x
  have hVhLe : Vh.length ≤ x.nV := lcRunOut_ascCompact_len_le x.nV _
  have hEhLe : Eh.length ≤ x.mE := lcRunOut_ascCompact_len_le x.mE _
  have hBLe : B.encode.length ≤ x.H.encode.length + Vh.length + Eh.length :=
    lcRunOut_fillHost_len_le x.H x.holeIdx Vh Eh
  have hHoleVL : (orMasks x.nV x.coreVTop x.voutMask).length = x.nV := orMasks_length _ _ _
  have hHoleEL : (orMasks x.mE x.coreETop x.eoutMask).length = x.mE := orMasks_length _ _ _
  have hspDef : lcRunOutEmitSpace x = 3 * x.nV + 3 * x.mE + 2 + B.encode.length + out.length := rfl
  have hpreDef : lcRunOutEmitPreLen x = 3 * x.nV + 3 * x.mE + 2 + B.encode.length := rfl
  have hBeq : (letterFillHostDet x.H x.holeIdx.1 Vh Eh).encode.length = B.encode.length := rfl
  have hOutEq : (encParts [x.Zl, B.encode, Vh, Eh, x.cyl']).length = out.length := rfl
  sep_apply (show Assn.free vWork (lcRunOutEmitSpace x) =
      Assn.free vWork x.nV * Assn.free (vWork + x.nV) x.mE *
      Assn.free (vWork + x.nV + x.mE) x.nV * Assn.free (vWork + x.nV + x.mE + x.nV) x.nV *
      Assn.free (vWork + x.nV + x.mE + x.nV + x.nV) x.mE *
      Assn.free (vWork + x.nV + x.mE + x.nV + x.nV + x.mE) x.mE *
      Assn.free (vWork + x.nV + x.mE + x.nV + x.nV + x.mE + x.mE) 2 *
      Assn.free (vWork + x.nV + x.mE + x.nV + x.nV + x.mE + x.mE + 2) B.encode.length *
      Assn.free (vWork + x.nV + x.mE + x.nV + x.nV + x.mE + x.mE + 2 + B.encode.length) out.length by
    rw [hspDef]; exact emit_split_free vWork x.nV x.mE B.encode.length out.length)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (⟨x.nV, x.mE, x.coreVTop, x.voutMask, x.coreETop, x.eoutMask⟩ : HoleListsInput)
    with hvInvL _ heInvL _
  sep_step; obtain rfl : lenV = Vh.length := hlenV
  sep_step; obtain rfl : lenE = Eh.length := hlenE
  sep_step; obtain rfl : pH = x.pHEnc := hpH
  sep_step; obtain rfl : hLen = x.H.encode.length := hhLen
  sep_step; obtain rfl : holeIdx = x.holeIdx.1 := hholeIdx
  sep_apply (show Assn.free (vWork + x.nV + x.mE + x.nV + x.nV + x.mE + x.mE + 2) B.encode.length =
      Assn.free (pLens + 2) (letterFillHostDet x.H x.holeIdx.1 Vh Eh).encode.length by
    congr 1; wr_omega)
  sep_step from (⟨x.H, x.holeIdx, Vh, Eh⟩ : FillHostHoleInput)
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.free (vWork + x.nV + x.mE + x.nV + x.nV + x.mE + x.mE + 2 + B.encode.length) out.length =
      Assn.free pAns (encParts [x.Zl, B.encode, Vh, Eh, x.cyl']).length by
    congr 1; wr_omega)
  sep_step from (⟨x.Zl, B.encode, Vh, Eh, x.cyl'⟩ : EmitParts5Input)
  sep_apply (show Assn.free hp 2 = (hp + 0 ↦ 0) * (hp + 1 ↦ 0) by
    simp [Assn.free, Assn.list])
  sep_step
  sep_step
  sep_apply (show Assn.list pAns (encParts [x.Zl, B.encode, Vh, Eh, x.cyl']) =
      Assn.list (vWork + lcRunOutEmitPreLen x) out by
    congr 1; rw [hpreDef]; wr_omega)
  sep_apply (show (hp + 0 ↦ pAns) = (hp ↦ vWork + lcRunOutEmitPreLen x) by
    rw [Nat.add_zero]; congr 1; rw [hpreDef]; wr_omega)
  sep_apply (show (hp + 1 ↦ ansLen) = (hp + 1 ↦ out.length) by
    congr 1)
  sep_apply (emit_collapse_block
    (vWork := vWork) (pHoleE := pHoleE) (pVh := pVh) (pVInv := pVInv)
    (pEh := pEh) (pEInv := pEInv) (pLens := pLens) (pB := pLens + 2)
    (nV := x.nV) (mE := x.mE) (bLen := B.encode.length)
    (holeV := orMasks x.nV x.coreVTop x.voutMask)
    (holeE := orMasks x.mE x.coreETop x.eoutMask)
    (Vh := ascCompactList x.nV (orMasks x.nV x.coreVTop x.voutMask))
    (vInv := vInv)
    (Eh := ascCompactList x.mE (orMasks x.mE x.coreETop x.eoutMask))
    (eInv := eInv)
    (lens := [(ascCompactList x.nV (orMasks x.nV x.coreVTop x.voutMask)).length,
      (ascCompactList x.mE (orMasks x.mE x.coreETop x.eoutMask)).length])
    (Benc := (letterFillHostDet x.H x.holeIdx.1 Vh Eh).encode)
    (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) rfl
    hHoleVL hHoleEL hVhLe hvInvL hEhLe heInvL rfl rfl)
  sep_run
  · dsimp only [lcBuildHoleListsCost, lbFillHostHoleCost, lbEmitEncParts5Cost]
    wr_omega
  · rw [hpreDef]; change _ = _ + out.length; wr_omega

end MinorDecomp
