/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePiece
public import MinorDecomp.Nest.BandAlgoGlueRefine
public import MinorDecomp.Nest.BandAlgoLetterHandleDet
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: near-map peel and piece cells

This file provides:
1. `lcPeelNearMap`: peels `A_sph` along raw top-cycle flags `Γ_top` toward `fOut`,
   calling `lcPeelCycle` to write the exact deterministic tuple
   `lcPeelDet A_sph (lcFlagsFin A_sph Γ_top) ⟨fOut, hfOut⟩` of `letterCrossHostDet` /
   `letterHandleHostDet` in `O(A_sph.F + |Γ_top| + 1)`.
2. `lcMapChordRow10`: copies slots `0..3` of a 10-word chord table row unchanged and maps slots
   `4..9` through a flag map `mp` in `O(1)`.
3. `lcPieceCells`: appends the kept cells, mapped `faceA`/`faceB`, and mapped chord
   rows of `lhKeepFrom` (keeping each source cell unchanged, face included) onto accumulator
   arrays tracked by a 4-word cursor `[kc, tp, tv, te]`, in `O(|cells| + Σ |items| + 1)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## 1. `lcPeelNearMap`: peel `A_sph` along `Γ_top` toward `fOut` -/

@[expose] public section

/-- Peel `A_sph` along the raw top cycle `Γ_top` toward `fOut` by calling `lcPeelCycle`. -/
wram_def lcPeelNearMap (peelCycle : ℕ)
    (pT0, pT1, pT2, pLab, F, pCyc, cycLen, fOut,
     pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pBdry) {
  F' := peelCycle(pT0, pT1, pT2, pLab, F, pCyc, cycLen, fOut,
    pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pBdry)
  return F'
}

/-- Input of `lcPeelNearMap`: the child sphere `A_sph`, raw cycle flags `Γ_top`, outer seed
`fOut < A_sph.F`, and tank remainder `rTank`. -/
structure PeelNearInput where
  A_sph : NodeMap
  Γ_top : List ℕ
  fOut : ℕ
  hfOut : fOut < A_sph.F
  rTank : ℕ

/-- Specification of `lcPeelNearMap`: writes `lcPeelDet A_sph (lcFlagsFin A_sph Γ_top) ⟨fOut, hfOut⟩`. -/
def lcPeelNearMapSpec (w : ℕ) : Spec PeelNearInput where
  pre := fun x args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ)
      (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKept : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pBdry : ℕ),
      let F := x.A_sph.F
      let C := lcFlagsFin x.A_sph x.Γ_top
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, x.Γ_top.length, x.fOut,
          pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pBdry] ∧
        x.A_sph.IsValid ∧ x.A_sph.eulerChar = 2 ∧ x.A_sph.toMap.IsCycle C ∧
        (∀ z ∈ x.Γ_top, z < F) ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pCyc + x.Γ_top.length < 2 ^ w ∧ pOnC + F < 2 ^ w ∧ pTank + F + F < 2 ^ w ∧
        pCycA + x.Γ_top.length < 2 ^ w ∧ pKept + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧ pNLab + F < 2 ^ w ∧
        pBdry + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table x.A_sph.toMap) * Assn.list pT1 (mapT1Table x.A_sph.toMap) *
      Assn.list pT2 (mapT2Table x.A_sph.toMap) * Assn.list pLab (nodeMapLabEnc x.A_sph) *
      Assn.list pCyc x.Γ_top *
      Assn.free pOnC F * Assn.tank pTank (F + F + x.rTank) *
      Assn.free pCycA x.Γ_top.length * Assn.free pKept F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F *
      Assn.free pBdry 1
  post := fun x args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ)
      (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKept : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pBdry : ℕ),
      let F := x.A_sph.F
      let C := lcFlagsFin x.A_sph x.Γ_top
      let pl := lcPeelDet x.A_sph C ⟨x.fOut, x.hfOut⟩
      let C' := alignCycleBySideDet x.A_sph.toMap C pl.2.1
      let kept := keptFlagsBySide x.A_sph.toMap pl.2.1
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, x.Γ_top.length, x.fOut,
          pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pBdry] ∧
        ret = pl.1.F⌝ *
      Assn.list pT0 (mapT0Table x.A_sph.toMap) * Assn.list pT1 (mapT1Table x.A_sph.toMap) *
      Assn.list pT2 (mapT2Table x.A_sph.toMap) * Assn.list pLab (nodeMapLabEnc x.A_sph) *
      Assn.list pCyc x.Γ_top *
      Assn.list pOnC (cycleMarkArray x.A_sph.toMap C) *
      Assn.list pTank pl.2.1 * Assn.block (pTank + F) F * Assn.tank (pTank + (F + F)) x.rTank *
      Assn.list pCycA (C'.map Fin.val) *
      Assn.list pKept (kept.map Fin.val) * Assn.free (pKept + pl.1.F) (F - pl.1.F) *
      Assn.list pOTN pl.2.2.1 *
      Assn.list pNT0 (mapT0Table pl.1.toMap) * Assn.free (pNT0 + pl.1.F) (F - pl.1.F) *
      Assn.list pNT1 (mapT1Table pl.1.toMap) * Assn.free (pNT1 + pl.1.F) (F - pl.1.F) *
      Assn.list pNT2 (mapT2Table pl.1.toMap) * Assn.free (pNT2 + pl.1.F) (F - pl.1.F) *
      Assn.list pNLab (nodeMapLabEnc pl.1) * Assn.free (pNLab + pl.1.F) (F - pl.1.F) *
      Assn.list pBdry [pl.2.2.2]

/-- Cost of `lcPeelNearMap`: `peelMapSideCost A_sph.F Γ_top.length + 90`. -/
def lcPeelNearMapCost (F len : ℕ) : ℕ := peelMapSideCost F len + 90

end

public theorem lcPeelNearMap_meets {w : ℕ} {p : Program} {fn peelCycle : ℕ}
    (hp : p.procs[fn]? = some (lcPeelNearMap peelCycle))
    (hpeel : Meets w p peelCycle ((lcPeelCycleSpec w).withCost fun s _ =>
      lcPeelCycleCost s.M.F s.C.length)) :
    Meets w p fn ((lcPeelNearMapSpec w).withCost fun x _ =>
      lcPeelNearMapCost x.A_sph.F x.Γ_top.length) := by
  sep_enter x with hM hχ hC hΓF hpT0 hpT1 hpT2 hpLab hpCyc hpOnC hpTank hpCycA hpKept hpOTN
    hpNT0 hpNT1 hpNT2 hpNLab hpBdry hw
  rcases x with ⟨A_sph, Γ_top, fOut, hfOut, rTank⟩
  dsimp only [lcPeelNearMapCost] at *
  wr_set C := lcFlagsFin A_sph Γ_top with hCdef
  have hCL : C.length = Γ_top.length := glue_lcFlagsFin_length A_sph Γ_top hΓF
  have hCv : C.map Fin.val = Γ_top := glue_lcFlagsFin_map_val A_sph Γ_top hΓF
  sep_apply (show Assn.list pCyc Γ_top = Assn.list pCyc (C.map Fin.val) by rw [hCv])
  sep_apply (show Assn.free pCycA Γ_top.length = Assn.free pCycA C.length by rw [hCL])
  have hpCyc' : pCyc + C.length < 2 ^ w := by wr_omega
  have hpCycA' : pCycA + C.length < 2 ^ w := by wr_omega
  rw [← hCL]
  sep_step from (⟨A_sph, C, ⟨fOut, hfOut⟩, rTank⟩ : PeelMapInput)
  rw [hCv, hCL]
  dsimp only [lcPeelCycleCost]
  sep_run

/-! ## 2. `lcMapChordRow10`: map a 10-word chord row through a flag map `mp` -/

public section

/-- Pure 10-word mapped chord row for cell `k` of `srcCh` through `mp`: slots `0..3` unchanged,
slots `4..9` mapped by `mp.getD · 0`. -/
@[expose] def lcMapChordRowDet (srcCh mp : List ℕ) (k : ℕ) : List ℕ :=
  let b := 10 * k
  [srcCh.getD (b + 0) 0, srcCh.getD (b + 1) 0, srcCh.getD (b + 2) 0, srcCh.getD (b + 3) 0,
   mp.getD (srcCh.getD (b + 4) 0) 0, mp.getD (srcCh.getD (b + 5) 0) 0,
   mp.getD (srcCh.getD (b + 6) 0) 0, mp.getD (srcCh.getD (b + 7) 0) 0,
   mp.getD (srcCh.getD (b + 8) 0) 0, mp.getD (srcCh.getD (b + 9) 0) 0]

theorem lcMapChordRowDet_length (srcCh mp : List ℕ) (k : ℕ) :
    (lcMapChordRowDet srcCh mp k).length = 10 := rfl

/-- Looking up `(a, b)` in a table whose `j`-th 10-word row is `lcMapChordRowDet srcCh mp k`
yields `mp.getD (chordLookup10 srcCh k a b) 0` unconditionally. -/
theorem lcMapChordRowDet_lookup (tb srcCh mp : List ℕ) (j k a b : ℕ)
    (hrow : ∀ s < 10, tb.getD (10 * j + s) 0 = (lcMapChordRowDet srcCh mp k).getD s 0) :
    chordLookup10 tb j a b = mp.getD (chordLookup10 srcCh k a b) 0 := by
  unfold chordLookup10
  simp only [hrow 1 (by wr_omega), hrow 2 (by wr_omega), hrow 3 (by wr_omega),
    hrow 4 (by wr_omega), hrow 5 (by wr_omega), hrow 6 (by wr_omega),
    hrow 7 (by wr_omega), hrow 8 (by wr_omega), hrow 9 (by wr_omega)]
  unfold lcMapChordRowDet
  dsimp only
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  split_ifs <;> rfl

end

@[expose] public section

/-- Read the 10-word chord row at `pSrc + 10 * i`, map slots `4..9` through `pMp`, and append it
at `pDst + dstOff` using `write10`. -/
wram_def lcMapChordRow10 (write10 : ℕ) (pSrc, i, pMp, pDst, dstOff) {
  b := 10 * i
  w0 := mem[pSrc + (b + 0)]
  w1 := mem[pSrc + (b + 1)]
  w2 := mem[pSrc + (b + 2)]
  w3 := mem[pSrc + (b + 3)]
  r4 := mem[pSrc + (b + 4)]
  w4 := mem[pMp + r4]
  r5 := mem[pSrc + (b + 5)]
  w5 := mem[pMp + r5]
  r6 := mem[pSrc + (b + 6)]
  w6 := mem[pMp + r6]
  r7 := mem[pSrc + (b + 7)]
  w7 := mem[pMp + r7]
  r8 := mem[pSrc + (b + 8)]
  w8 := mem[pMp + r8]
  r9 := mem[pSrc + (b + 9)]
  w9 := mem[pMp + r9]
  t := write10(pDst, dstOff, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9)
  return 0
}

/-- Input of `lcMapChordRow10`. -/
structure MapChordRow10Input where
  srcCh : List ℕ
  i : ℕ
  mp : List ℕ
  A : List ℕ
  m : ℕ

/-- The post appends `lcMapChordRowDet srcCh mp i` after `A` at `pDst`. -/
def lcMapChordRow10Spec (w : ℕ) : Spec MapChordRow10Input where
  pre := fun x args =>
    ⨆ (pSrc : ℕ) (pMp : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, x.i, pMp, pDst, x.A.length] ∧
        10 * x.i + 10 ≤ x.srcCh.length ∧ 10 ≤ x.m ∧
        (∀ s, 4 ≤ s → s < 10 → x.srcCh.getD (10 * x.i + s) 0 < x.mp.length) ∧
        pSrc + x.srcCh.length < 2 ^ w ∧ pMp + x.mp.length < 2 ^ w ∧
        pDst + x.A.length + x.m < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pSrc x.srcCh * Assn.list pMp x.mp *
      Assn.list pDst (x.A ++ List.replicate x.m 0)
  post := fun x args ret =>
    ⨆ (pSrc : ℕ) (pMp : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, x.i, pMp, pDst, x.A.length] ∧ ret = 0⌝ *
      Assn.list pSrc x.srcCh * Assn.list pMp x.mp *
      Assn.list pDst ((x.A ++ lcMapChordRowDet x.srcCh x.mp x.i) ++ List.replicate (x.m - 10) 0)

/-- Cost of `lcMapChordRow10`: `O(1)`. -/
def lcMapChordRow10Cost : ℕ := 260

end

public theorem lcMapChordRow10_meets {w : ℕ} {p : Program} {fn write10 : ℕ}
    (hp : p.procs[fn]? = some (lcMapChordRow10 write10))
    (hw10 : Meets w p write10 ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost)) :
    Meets w p fn ((lcMapChordRow10Spec w).withCost fun _ _ => lcMapChordRow10Cost) := by
  sep_enter x with hsrc hm hmpB hpS hpM hpD hw10_w
  rcases x with ⟨srcCh, i, mp, A, m⟩
  dsimp only [lcMapChordRow10Cost] at *
  have hget : ∀ s (hs : s < 10), srcCh[10 * i + s]'(by wr_omega) = srcCh.getD (10 * i + s) 0 :=
    fun s hs => (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hmp : ∀ s (h4 : 4 ≤ s) (hs : s < 10),
      mp[srcCh.getD (10 * i + s) 0]'(hmpB s h4 hs) = mp.getD (srcCh.getD (10 * i + s) 0) 0 :=
    fun s h4 hs => (List.getD_eq_getElem _ _ (hmpB s h4 hs)).symm
  sep_words
  sep_step
  sep_step; rw [hget 0 (by wr_omega)] at hw0; subst hw0
  sep_step; rw [hget 1 (by wr_omega)] at hw1; subst hw1
  sep_step; rw [hget 2 (by wr_omega)] at hw2; subst hw2
  sep_step; rw [hget 3 (by wr_omega)] at hw3; subst hw3
  sep_step; rw [hget 4 (by wr_omega)] at hr4; subst hr4
  have h4b := hmpB 4 (by wr_omega) (by wr_omega)
  sep_step; rw [hmp 4 (by wr_omega) (by wr_omega)] at hw4; subst hw4
  sep_step; rw [hget 5 (by wr_omega)] at hr5; subst hr5
  have h5b := hmpB 5 (by wr_omega) (by wr_omega)
  sep_step; rw [hmp 5 (by wr_omega) (by wr_omega)] at hw5; subst hw5
  sep_step; rw [hget 6 (by wr_omega)] at hr6; subst hr6
  have h6b := hmpB 6 (by wr_omega) (by wr_omega)
  sep_step; rw [hmp 6 (by wr_omega) (by wr_omega)] at hw6; subst hw6
  sep_step; rw [hget 7 (by wr_omega)] at hr7; subst hr7
  have h7b := hmpB 7 (by wr_omega) (by wr_omega)
  sep_step; rw [hmp 7 (by wr_omega) (by wr_omega)] at hw7; subst hw7
  sep_step; rw [hget 8 (by wr_omega)] at hr8; subst hr8
  have h8b := hmpB 8 (by wr_omega) (by wr_omega)
  sep_step; rw [hmp 8 (by wr_omega) (by wr_omega)] at hw8; subst hw8
  sep_step; rw [hget 9 (by wr_omega)] at hr9; subst hr9
  have h9b := hmpB 9 (by wr_omega) (by wr_omega)
  sep_step; rw [hmp 9 (by wr_omega) (by wr_omega)] at hw9; subst hw9
  sep_step from (⟨A, m, srcCh.getD (10 * i + 0) 0, srcCh.getD (10 * i + 1) 0,
    srcCh.getD (10 * i + 2) 0, srcCh.getD (10 * i + 3) 0,
    mp.getD (srcCh.getD (10 * i + 4) 0) 0, mp.getD (srcCh.getD (10 * i + 5) 0) 0,
    mp.getD (srcCh.getD (10 * i + 6) 0) 0, mp.getD (srcCh.getD (10 * i + 7) 0) 0,
    mp.getD (srcCh.getD (10 * i + 8) 0) 0, mp.getD (srcCh.getD (10 * i + 9) 0) 0⟩ : Write10Input)
  dsimp only [lcWrite10Cost]
  sep_run

/-! ## 3. `lcPieceCells`: append kept piece cells (`lhKeepFrom`) -/

public section

/-- One kept record `(cell, mp fA, mp fB, mappedChordRow)` if both `fA` and `fB` are on `side`. -/
@[expose] def lcPieceCellRec (cells : List Cell) (fAs fBs side mp srcCh : List ℕ) (k : ℕ) :
    Option (Cell × ℕ × ℕ × List ℕ) :=
  if side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1 then
    some (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0, mp.getD (fBs.getD k 0) 0,
      lcMapChordRowDet srcCh mp k)
  else none

/-- Kept piece records from the first `k` cells, appended onto an existing accumulator `O0`. -/
@[expose] def lcPieceRecPref (O0 : List (Cell × ℕ × ℕ × List ℕ))
    (cells : List Cell) (fAs fBs side mp srcCh : List ℕ) (k : ℕ) :
    List (Cell × ℕ × ℕ × List ℕ) :=
  O0 ++ (List.range k).filterMap (lcPieceCellRec cells fAs fBs side mp srcCh)

theorem lcPieceRecPref_succ (O0 : List (Cell × ℕ × ℕ × List ℕ))
    (cells : List Cell) (fAs fBs side mp srcCh : List ℕ) (k : ℕ) :
    lcPieceRecPref O0 cells fAs fBs side mp srcCh (k + 1) =
      lcPieceRecPref O0 cells fAs fBs side mp srcCh k ++
        (lcPieceCellRec cells fAs fBs side mp srcCh k).toList := by
  simp only [lcPieceRecPref, List.range_succ, List.filterMap_append, List.append_assoc]
  cases h : lcPieceCellRec cells fAs fBs side mp srcCh k <;> simp [h]

/-- The cells, `faceAs`, and `faceBs` of `lcPieceRecPref` match `lhKeepFrom` verbatim. -/
theorem lcPieceRecPref_eq_lhKeepFrom (cells : List Cell) (fAs fBs side mp srcCh : List ℕ)
    (ch : ℕ → ℕ → ℕ → ℕ) :
    let R := lcPieceRecPref [] cells fAs fBs side mp srcCh cells.length
    let K := lhKeepFrom cells fAs fBs side (mp.getD · 0) ch
    R.map (·.1) = K.map (·.1) ∧
    R.map (·.2.1) = K.map (·.2.1) ∧
    R.map (·.2.2.1) = K.map (·.2.2.1) := by
  have key : ∀ l : List ℕ,
      let R := l.filterMap (lcPieceCellRec cells fAs fBs side mp srcCh)
      let K := (l.filter fun k =>
        decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
        (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0, mp.getD (fBs.getD k 0) 0,
          fun a b => mp.getD (ch k a b) 0)
      R.map (·.1) = K.map (·.1) ∧ R.map (·.2.1) = K.map (·.2.1) ∧
        R.map (·.2.2.1) = K.map (·.2.2.1) := by
    intro l
    induction l with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons k ks ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      dsimp only
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases h : side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1
      · have hsome : lcPieceCellRec cells fAs fBs side mp srcCh k =
            some (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0, mp.getD (fBs.getD k 0) 0,
              lcMapChordRowDet srcCh mp k) := by
          unfold lcPieceCellRec; exact ite_eq_left h
        rw [hsome]
        simp only [h, and_self, decide_true, ↓reduceIte, List.map_cons, ih1, ih2, ih3, and_self]
      · have hnone : lcPieceCellRec cells fAs fBs side mp srcCh k = none := by
          unfold lcPieceCellRec; exact ite_eq_right h
        rw [hnone]
        simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ih1, ih2, ih3⟩
  simpa [lcPieceRecPref, lhKeepFrom] using key (List.range cells.length)

theorem lcPieceRecPref_length_le (O0 : List (Cell × ℕ × ℕ × List ℕ))
    (cells : List Cell) (fAs fBs side mp srcCh : List ℕ) (k : ℕ) :
    (lcPieceRecPref O0 cells fAs fBs side mp srcCh k).length ≤ O0.length + k := by
  induction k with
  | zero => simp [lcPieceRecPref]
  | succ k ih =>
    rw [lcPieceRecPref_succ]
    cases lcPieceCellRec cells fAs fBs side mp srcCh k <;> simp <;> wr_omega

theorem lcPieceRecPref_flat_le (O0 : List (Cell × ℕ × ℕ × List ℕ))
    (cells : List Cell) (fAs fBs side mp srcCh : List ℕ)
    (f : Cell → List ℕ) (k : ℕ) (hk : k ≤ cells.length) :
    ((lcPieceRecPref O0 cells fAs fBs side mp srcCh k).map (fun r => f r.1)).flatten.length ≤
      (O0.map (fun r => f r.1)).flatten.length + ((cells.map f).take k).flatten.length := by
  induction k with
  | zero => simp [lcPieceRecPref]
  | succ k ih =>
    have ih := ih (by wr_omega)
    have hk' : k < cells.length := by wr_omega
    have hsucc : ((cells.map f).take (k + 1)).flatten.length =
        ((cells.map f).take k).flatten.length + (f cells[k]).length := by
      rw [glueFlat_take_succ (cells.map f) (by simpa using hk'), List.length_append,
        List.getElem_map]
    rw [lcPieceRecPref_succ, hsucc]
    cases hc : lcPieceCellRec cells fAs fBs side mp srcCh k with
    | none => simp only [Option.toList_none, List.append_nil]; wr_omega
    | some r =>
      have hr1 : r.1 = cells[k] := by
        unfold lcPieceCellRec at hc; split_ifs at hc; cases hc
        exact List.getD_eq_getElem _ _ hk'
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, hr1]
      wr_omega

theorem lcPieceRecPref_chords_len (O0 : List (Cell × ℕ × ℕ × List ℕ))
    (hO0 : ∀ r ∈ O0, r.2.2.2.length = 10)
    (cells : List Cell) (fAs fBs side mp srcCh : List ℕ) (k : ℕ) :
    ((lcPieceRecPref O0 cells fAs fBs side mp srcCh k).map (·.2.2.2)).flatten.length =
      10 * (lcPieceRecPref O0 cells fAs fBs side mp srcCh k).length := by
  induction k with
  | zero =>
    simp only [lcPieceRecPref, List.range_zero, List.filterMap_nil, List.append_nil]
    rw [List.length_flatten, List.map_map]
    have hm : (O0.map (List.length ∘ fun r => r.2.2.2)) = List.replicate O0.length 10 := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp [hO0 _ (List.getElem_mem _)]
    rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  | succ k ih =>
    rw [lcPieceRecPref_succ]
    cases hc : lcPieceCellRec cells fAs fBs side mp srcCh k with
    | none => simp only [Option.toList_none, List.append_nil]; exact ih
    | some r =>
      have hr : r.2.2.2.length = 10 := by
        unfold lcPieceCellRec at hc; split_ifs at hc; cases hc; rfl
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, List.length_singleton, ih, hr]
      wr_omega

end

@[expose] public section

/-- Append the kept cells (`lhKeepFrom`) of one piece onto the sphere accumulator arrays, copying
each source cell unchanged (face included), mapping `faceA`/`faceB` and the chord row through
`pMp`, and updating the 4-word cursor `pCur = [kc, tp, tv, te]`. Return the new `kc`. -/
wram_def lcPieceCells (copyCsr mapRow10 : ℕ)
    (nc, pFace, pFA, pFB, pSide, pMp, pCh, pPF, pPO, pVF, pVO, pEF, pEO,
     pCur, qFace, qNp, qFA, qFB, qCh, qPF, qPO, qVF, qVO, qEF, qEO) {
  kc := mem[pCur + 0]
  tp := mem[pCur + 1]
  tv := mem[pCur + 2]
  te := mem[pCur + 3]
  for i in 0 .. nc {
    fa := mem[pFA + i]
    fb := mem[pFB + i]
    s1 := mem[pSide + fa]
    s2 := mem[pSide + fb]
    if s1 == 1 {
      if s2 == 1 {
        fc := mem[pFace + i]
        mem[qFace + kc] := fc
        mA := mem[pMp + fa]
        mem[qFA + kc] := mA
        mB := mem[pMp + fb]
        mem[qFB + kc] := mB
        r0 := mapRow10(pCh, i, pMp, qCh, 10 * kc)
        np := copyCsr(pPF, pPO, i, qPF, qPO, kc, tp)
        mem[qNp + kc] := np
        tp := tp + np
        nv := copyCsr(pVF, pVO, i, qVF, qVO, kc, tv)
        tv := tv + nv
        ne := copyCsr(pEF, pEO, i, qEF, qEO, kc, te)
        te := te + ne
        kc := kc + 1
      }
    }
  }
  mem[pCur + 0] := kc
  mem[pCur + 1] := tp
  mem[pCur + 2] := tv
  mem[pCur + 3] := te
  return kc
}

/-- Input of `lcPieceCells`: existing accumulated records `O0`, source piece cells and metadata,
and output capacities `(capN, capF)`. -/
structure PieceCellsInput where
  O0 : List (Cell × ℕ × ℕ × List ℕ)
  cells : List Cell
  fAs : List ℕ
  fBs : List ℕ
  side : List ℕ
  mp : List ℕ
  srcCh : List ℕ
  capN : ℕ
  capP : ℕ
  capV : ℕ
  capE : ℕ

/-- Specification of `lcPieceCells`: appends `lcPieceRecPref` (matching `lhKeepFrom`) onto `O0`. -/
def lcPieceCellsSpec (w : ℕ) : Spec PieceCellsInput where
  pre := fun x args =>
    ⨆ (pFace : ℕ) (pFA : ℕ) (pFB : ℕ) (pSide : ℕ) (pMp : ℕ) (pCh : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pCur : ℕ)
      (qFace : ℕ) (qNp : ℕ) (qFA : ℕ) (qFB : ℕ) (qCh : ℕ)
      (qPF : ℕ) (qPO : ℕ) (qVF : ℕ) (qVO : ℕ) (qEF : ℕ) (qEO : ℕ),
      let nc := x.cells.length
      let ps := x.cells.map Cell.ports
      let vs := x.cells.map Cell.verts
      let es := x.cells.map Cell.edges
      let ops0 := x.O0.map (fun r => r.1.ports)
      let ovs0 := x.O0.map (fun r => r.1.verts)
      let oes0 := x.O0.map (fun r => r.1.edges)
      let och0 := (x.O0.map (·.2.2.2)).flatten
      ⌜args = [nc, pFace, pFA, pFB, pSide, pMp, pCh, pPF, pPO, pVF, pVO, pEF, pEO,
          pCur, qFace, qNp, qFA, qFB, qCh, qPF, qPO, qVF, qVO, qEF, qEO] ∧
        (∀ r ∈ x.O0, r.2.2.2.length = 10) ∧
        x.fAs.length = nc ∧ x.fBs.length = nc ∧ x.srcCh.length = 10 * nc ∧
        (∀ i < nc, x.fAs.getD i 0 < x.side.length ∧ x.fBs.getD i 0 < x.side.length ∧
          x.fAs.getD i 0 < x.mp.length ∧ x.fBs.getD i 0 < x.mp.length) ∧
        (∀ i < nc, ∀ s, 4 ≤ s → s < 10 → x.srcCh.getD (10 * i + s) 0 < x.mp.length) ∧
        x.O0.length + nc ≤ x.capN ∧
        ops0.flatten.length + ps.flatten.length ≤ x.capP ∧
        ovs0.flatten.length + vs.flatten.length ≤ x.capV ∧
        oes0.flatten.length + es.flatten.length ≤ x.capE ∧
        pFace + nc < 2 ^ w ∧ pFA + nc < 2 ^ w ∧ pFB + nc < 2 ^ w ∧
        pSide + x.side.length < 2 ^ w ∧ pMp + x.mp.length < 2 ^ w ∧ pCh + 10 * nc < 2 ^ w ∧
        pPF + ps.flatten.length < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pVF + vs.flatten.length < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧
        pEF + es.flatten.length < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        pCur + 4 < 2 ^ w ∧
        qFace + x.capN < 2 ^ w ∧ qNp + x.capN < 2 ^ w ∧ qFA + x.capN < 2 ^ w ∧
        qFB + x.capN < 2 ^ w ∧ qCh + 10 * x.capN < 2 ^ w ∧
        qPF + x.capP < 2 ^ w ∧ qPO + x.capN + 1 < 2 ^ w ∧
        qVF + x.capV < 2 ^ w ∧ qVO + x.capN + 1 < 2 ^ w ∧
        qEF + x.capE < 2 ^ w ∧ qEO + x.capN + 1 < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pFace (x.cells.map Cell.face) * Assn.list pFA x.fAs * Assn.list pFB x.fBs *
      Assn.list pSide x.side * Assn.list pMp x.mp * Assn.list pCh x.srcCh *
      Assn.list pPF ps.flatten * Assn.list pPO (csrListOffs ps) *
      Assn.list pVF vs.flatten * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF es.flatten * Assn.list pEO (csrListOffs es) *
      Assn.list pCur [x.O0.length, ops0.flatten.length, ovs0.flatten.length, oes0.flatten.length] *
      Assn.list qFace (x.O0.map (fun r => r.1.face) ++ List.replicate (x.capN - x.O0.length) 0) *
      Assn.list qNp (x.O0.map (fun r => r.1.ports.length) ++ List.replicate (x.capN - x.O0.length) 0) *
      Assn.list qFA (x.O0.map (·.2.1) ++ List.replicate (x.capN - x.O0.length) 0) *
      Assn.list qFB (x.O0.map (·.2.2.1) ++ List.replicate (x.capN - x.O0.length) 0) *
      Assn.list qCh (och0 ++ List.replicate (10 * x.capN - och0.length) 0) *
      Assn.list qPF (ops0.flatten ++ List.replicate (x.capP - ops0.flatten.length) 0) *
      Assn.list qPO (lcOffsPref ops0 ++ List.replicate (x.capN + 1 - ops0.length) 0) *
      Assn.list qVF (ovs0.flatten ++ List.replicate (x.capV - ovs0.flatten.length) 0) *
      Assn.list qVO (lcOffsPref ovs0 ++ List.replicate (x.capN + 1 - ovs0.length) 0) *
      Assn.list qEF (oes0.flatten ++ List.replicate (x.capE - oes0.flatten.length) 0) *
      Assn.list qEO (lcOffsPref oes0 ++ List.replicate (x.capN + 1 - oes0.length) 0)
  post := fun x args ret =>
    ⨆ (pFace : ℕ) (pFA : ℕ) (pFB : ℕ) (pSide : ℕ) (pMp : ℕ) (pCh : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pCur : ℕ)
      (qFace : ℕ) (qNp : ℕ) (qFA : ℕ) (qFB : ℕ) (qCh : ℕ)
      (qPF : ℕ) (qPO : ℕ) (qVF : ℕ) (qVO : ℕ) (qEF : ℕ) (qEO : ℕ),
      let nc := x.cells.length
      let ps := x.cells.map Cell.ports
      let vs := x.cells.map Cell.verts
      let es := x.cells.map Cell.edges
      let O := lcPieceRecPref x.O0 x.cells x.fAs x.fBs x.side x.mp x.srcCh nc
      let ops := O.map (fun r => r.1.ports)
      let ovs := O.map (fun r => r.1.verts)
      let oes := O.map (fun r => r.1.edges)
      let och := (O.map (·.2.2.2)).flatten
      ⌜args = [nc, pFace, pFA, pFB, pSide, pMp, pCh, pPF, pPO, pVF, pVO, pEF, pEO,
          pCur, qFace, qNp, qFA, qFB, qCh, qPF, qPO, qVF, qVO, qEF, qEO] ∧
        ret = O.length⌝ *
      Assn.list pFace (x.cells.map Cell.face) * Assn.list pFA x.fAs * Assn.list pFB x.fBs *
      Assn.list pSide x.side * Assn.list pMp x.mp * Assn.list pCh x.srcCh *
      Assn.list pPF ps.flatten * Assn.list pPO (csrListOffs ps) *
      Assn.list pVF vs.flatten * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF es.flatten * Assn.list pEO (csrListOffs es) *
      Assn.list pCur [O.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length] *
      Assn.list qFace (O.map (fun r => r.1.face) ++ List.replicate (x.capN - O.length) 0) *
      Assn.list qNp (O.map (fun r => r.1.ports.length) ++ List.replicate (x.capN - O.length) 0) *
      Assn.list qFA (O.map (·.2.1) ++ List.replicate (x.capN - O.length) 0) *
      Assn.list qFB (O.map (·.2.2.1) ++ List.replicate (x.capN - O.length) 0) *
      Assn.list qCh (och ++ List.replicate (10 * x.capN - och.length) 0) *
      Assn.list qPF (ops.flatten ++ List.replicate (x.capP - ops.flatten.length) 0) *
      Assn.list qPO (lcOffsPref ops ++ List.replicate (x.capN + 1 - ops.length) 0) *
      Assn.list qVF (ovs.flatten ++ List.replicate (x.capV - ovs.flatten.length) 0) *
      Assn.list qVO (lcOffsPref ovs ++ List.replicate (x.capN + 1 - ovs.length) 0) *
      Assn.list qEF (oes.flatten ++ List.replicate (x.capE - oes.flatten.length) 0) *
      Assn.list qEO (lcOffsPref oes ++ List.replicate (x.capN + 1 - oes.length) 0)

/-- Cost of `lcPieceCells`: `O(|cells| + Σ |items| + 1)`. -/
def lcPieceCellsCost (x : PieceCellsInput) : ℕ :=
  640 * x.cells.length + 50 * ((x.cells.map Cell.ports).flatten.length +
    (x.cells.map Cell.verts).flatten.length + (x.cells.map Cell.edges).flatten.length) + 120

end

private lemma list_set4_eq (a b c d x y z w : ℕ) :
    (((([a, b, c, d].set 0 x).set 1 y).set 2 z).set 3 w) = [x, y, z, w] := rfl

set_option maxHeartbeats 8000000 in
public theorem lcPieceCells_meets {w : ℕ} {p : Program} {fn copyCsr mapRow10 : ℕ}
    (hp : p.procs[fn]? = some (lcPieceCells copyCsr mapRow10))
    (hcc : Meets w p copyCsr ((lcCopyCsrItemSpec w).withCost fun x _ =>
      45 * (x.xss.getD x.i []).length + 60))
    (hmr : Meets w p mapRow10 ((lcMapChordRow10Spec w).withCost fun _ _ => lcMapChordRow10Cost)) :
    Meets w p fn ((lcPieceCellsSpec w).withCost fun x _ => lcPieceCellsCost x) := by
  sep_enter x with hO0ch hfAL hfBL hchL hfB hchB hcapN hcapP hcapV hcapE
    hpFc hpFA hpFB hpSd hpMp hpCh hpPF hpPO hpVF hpVO hpEF hpEO hpCu
    hqFc hqNp hqFA hqFB hqCh hqPF hqPO hqVF hqVO hqEF hqEO hw
  rcases x with ⟨O0, cells, fAs, fBs, side, mp, srcCh, capN, capP, capV, capE⟩
  dsimp only [lcPieceCellsCost] at *
  wr_set nc := cells.length with hnc
  wr_set ps := cells.map Cell.ports with hps
  wr_set vs := cells.map Cell.verts with hvs
  wr_set es := cells.map Cell.edges with hes
  have hO0eq : lcPieceRecPref O0 cells fAs fBs side mp srcCh 0 = O0 := by simp [lcPieceRecPref]
  sep_step; sep_step; sep_step; sep_step
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let O := lcPieceRecPref O0 cells fAs fBs side mp srcCh i
    let ops := O.map (fun r => r.1.ports)
    let ovs := O.map (fun r => r.1.verts)
    let oes := O.map (fun r => r.1.edges)
    let och := (O.map (·.2.2.2)).flatten
    ⟨[nc, pFace, pFA, pFB, pSide, pMp, pCh, pPF, pPO, pVF, pVO, pEF, pEO,
      pCur, qFace, qNp, qFA, qFB, qCh, qPF, qPO, qVF, qVO, qEF, qEO,
      O.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length, i,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
      st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2],
     i ≤ nc, 600 * (nc - i) + 50 * (ps.flatten.length + vs.flatten.length + es.flatten.length -
       ((ps.take i).flatten.length + (vs.take i).flatten.length + (es.take i).flatten.length)) + 45,
     [Assn.list pFace (cells.map Cell.face), Assn.list pFA fAs, Assn.list pFB fBs,
      Assn.list pSide side, Assn.list pMp mp, Assn.list pCh srcCh,
      Assn.list pPF ps.flatten, Assn.list pPO (csrListOffs ps),
      Assn.list pVF vs.flatten, Assn.list pVO (csrListOffs vs),
      Assn.list pEF es.flatten, Assn.list pEO (csrListOffs es),
      Assn.list pCur [O0.length, (O0.map fun r => r.1.ports).flatten.length,
        (O0.map fun r => r.1.verts).flatten.length, (O0.map fun r => r.1.edges).flatten.length],
      Assn.list qFace (O.map (fun r => r.1.face) ++ List.replicate (capN - O.length) 0),
      Assn.list qNp (O.map (fun r => r.1.ports.length) ++ List.replicate (capN - O.length) 0),
      Assn.list qFA (O.map (·.2.1) ++ List.replicate (capN - O.length) 0),
      Assn.list qFB (O.map (·.2.2.1) ++ List.replicate (capN - O.length) 0),
      Assn.list qCh (och ++ List.replicate (10 * capN - och.length) 0),
      Assn.list qPF (ops.flatten ++ List.replicate (capP - ops.flatten.length) 0),
      Assn.list qPO (lcOffsPref ops ++ List.replicate (capN + 1 - ops.length) 0),
      Assn.list qVF (ovs.flatten ++ List.replicate (capV - ovs.flatten.length) 0),
      Assn.list qVO (lcOffsPref ovs ++ List.replicate (capN + 1 - ovs.length) 0),
      Assn.list qEF (oes.flatten ++ List.replicate (capE - oes.flatten.length) 0),
      Assn.list qEO (lcOffsPref oes ++ List.replicate (capN + 1 - oes.length) 0)]⟩)
    with ⟨fa0, fb0, s10, s20, fc0, mA0, mB0, r00, np0, nv0, ne0⟩
  · have hi : i < cells.length := by wr_omega
    wr_set O := lcPieceRecPref O0 cells fAs fBs side mp srcCh i with hOdef
    obtain ⟨hfaS, hfbS, hfaM, hfbM⟩ := hfB i hi
    have hOL : O.length ≤ O0.length + i := lcPieceRecPref_length_le O0 cells fAs fBs side mp srcCh i
    have hOchL : (O.map (·.2.2.2)).flatten.length = 10 * O.length :=
      lcPieceRecPref_chords_len O0 hO0ch cells fAs fBs side mp srcCh i
    have hOp : (O.map fun r => r.1.ports).flatten.length ≤
        (O0.map fun r => r.1.ports).flatten.length + (ps.take i).flatten.length :=
      lcPieceRecPref_flat_le O0 cells fAs fBs side mp srcCh Cell.ports i hinv
    have hOv : (O.map fun r => r.1.verts).flatten.length ≤
        (O0.map fun r => r.1.verts).flatten.length + (vs.take i).flatten.length :=
      lcPieceRecPref_flat_le O0 cells fAs fBs side mp srcCh Cell.verts i hinv
    have hOe : (O.map fun r => r.1.edges).flatten.length ≤
        (O0.map fun r => r.1.edges).flatten.length + (es.take i).flatten.length :=
      lcPieceRecPref_flat_le O0 cells fAs fBs side mp srcCh Cell.edges i hinv
    have hpS : ((ps.take (i + 1)).flatten).length =
        (ps.take i).flatten.length + cells[i].ports.length := by
      rw [glueFlat_take_succ ps (by simp [ps]; wr_omega), List.length_append]; simp [ps]
    have hvS : ((vs.take (i + 1)).flatten).length =
        (vs.take i).flatten.length + cells[i].verts.length := by
      rw [glueFlat_take_succ vs (by simp [vs]; wr_omega), List.length_append]; simp [vs]
    have heS : ((es.take (i + 1)).flatten).length =
        (es.take i).flatten.length + cells[i].edges.length := by
      rw [glueFlat_take_succ es (by simp [es]; wr_omega), List.length_append]; simp [es]
    have hpL := glueFlat_take_length_le ps (i + 1)
    have hvL := glueFlat_take_length_le vs (i + 1)
    have heL := glueFlat_take_length_le es (i + 1)
    have hgfa : fAs.getD i 0 = fAs[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hgfb : fBs.getD i 0 = fBs[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hgc : cells.getD i emptyCell = cells[i] := List.getD_eq_getElem _ _ hi
    have hpi : ps.getD i [] = cells[i].ports := by
      rw [List.getD_eq_getElem _ _ (by simp [ps]; wr_omega)]; simp [ps]
    have hvi : vs.getD i [] = cells[i].verts := by
      rw [List.getD_eq_getElem _ _ (by simp [vs]; wr_omega)]; simp [vs]
    have hei : es.getD i [] = cells[i].edges := by
      rw [List.getD_eq_getElem _ _ (by simp [es]; wr_omega)]; simp [es]
    have hpS' : ((ps.take (i + 1)).flatten).length = (ps.take i).flatten.length + (ps.getD i []).length := by
      rw [hpi]; exact hpS
    have hvS' : ((vs.take (i + 1)).flatten).length = (vs.take i).flatten.length + (vs.getD i []).length := by
      rw [hvi]; exact hvS
    have heS' : ((es.take (i + 1)).flatten).length = (es.take i).flatten.length + (es.getD i []).length := by
      rw [hei]; exact heS
    have hfaS' : fAs[i]'(by wr_omega) < side.length := by rw [← hgfa]; exact hfaS
    have hfbS' : fBs[i]'(by wr_omega) < side.length := by rw [← hgfb]; exact hfbS
    have hfaM' : fAs[i]'(by wr_omega) < mp.length := by rw [← hgfa]; exact hfaM
    have hfbM' : fBs[i]'(by wr_omega) < mp.length := by rw [← hgfb]; exact hfbM
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    · sep_step
      · have hs1' : side.getD (fAs.getD i 0) 0 = 1 := by
          rw [hgfa, List.getD_eq_getElem _ _ hfaS']; wr_omega
        have hs2' : side.getD (fBs.getD i 0) 0 = 1 := by
          rw [hgfb, List.getD_eq_getElem _ _ hfbS']; wr_omega
        wr_set rec : Cell × ℕ × ℕ × List ℕ :=
          (cells[i], mp.getD (fAs.getD i 0) 0, mp.getD (fBs.getD i 0) 0,
            lcMapChordRowDet srcCh mp i) with hrec
        have hsome : lcPieceCellRec cells fAs fBs side mp srcCh i = some rec := by
          unfold lcPieceCellRec; rw [ite_eq_left ⟨hs1', hs2'⟩, hgc]
        have hO1 : lcPieceRecPref O0 cells fAs fBs side mp srcCh (i + 1) = O ++ [rec] := by
          rw [lcPieceRecPref_succ, hsome]; rfl
        have hBp : (lcPieceRecPref O0 cells fAs fBs side mp srcCh (i + 1)).map (fun r => r.1.ports) =
            O.map (fun r => r.1.ports) ++ [ps.getD i []] := by rw [hO1, hpi]; simp [rec]
        have hBv : (lcPieceRecPref O0 cells fAs fBs side mp srcCh (i + 1)).map (fun r => r.1.verts) =
            O.map (fun r => r.1.verts) ++ [vs.getD i []] := by rw [hO1, hvi]; simp [rec]
        have hBe : (lcPieceRecPref O0 cells fAs fBs side mp srcCh (i + 1)).map (fun r => r.1.edges) =
            O.map (fun r => r.1.edges) ++ [es.getD i []] := by rw [hO1, hei]; simp [rec]
        have hBch : ((lcPieceRecPref O0 cells fAs fBs side mp srcCh (i + 1)).map (·.2.2.2)).flatten =
            (O.map (·.2.2.2)).flatten ++ lcMapChordRowDet srcCh mp i := by rw [hO1]; simp [rec]
        have hOL1 : (lcPieceRecPref O0 cells fAs fBs side mp srcCh (i + 1)).length = O.length + 1 := by
          rw [hO1]; simp
        have hTp : ((lcPieceRecPref O0 cells fAs fBs side mp srcCh (i + 1)).map (fun r => r.1.ports)).flatten.length =
            (O.map (fun r => r.1.ports)).flatten.length + (ps.getD i []).length := by rw [hBp]; simp
        have hTv : ((lcPieceRecPref O0 cells fAs fBs side mp srcCh (i + 1)).map (fun r => r.1.verts)).flatten.length =
            (O.map (fun r => r.1.verts)).flatten.length + (vs.getD i []).length := by rw [hBv]; simp
        have hTe : ((lcPieceRecPref O0 cells fAs fBs side mp srcCh (i + 1)).map (fun r => r.1.edges)).flatten.length =
            (O.map (fun r => r.1.edges)).flatten.length + (es.getD i []).length := by rw [hBe]; simp
        have hpk : (ps.getD i []).length ≤ capP - (O.map (fun r => r.1.ports)).flatten.length := by
          rw [hpi]; wr_omega
        have hvk : (vs.getD i []).length ≤ capV - (O.map (fun r => r.1.verts)).flatten.length := by
          rw [hvi]; wr_omega
        have hek : (es.getD i []).length ≤ capE - (O.map (fun r => r.1.edges)).flatten.length := by
          rw [hei]; wr_omega
        have hpsL : ps.length = nc := by simp [ps, nc]
        have hvsL : vs.length = nc := by simp [vs, nc]
        have hesL : es.length = nc := by simp [es, nc]
        have hchBi := hchB i hi
        sep_step
        have hfc' : fc = rec.1.face := by rw [hfc, List.getElem_map]
        sep_step
        rw [glue_set_after (m := capN - O.length) (o := O.length) (O.map fun r => r.1.face) _
          (by wr_omega) (by simp)]
        sep_step
        have hmA' : mA = rec.2.1 := by rw [hmA, ← List.getD_eq_getElem _ 0 hfaM', ← hgfa]
        sep_step
        rw [glue_set_after (m := capN - O.length) (o := O.length) (O.map (·.2.1)) _
          (by wr_omega) (by simp)]
        sep_step
        have hmB' : mB = rec.2.2.1 := by rw [hmB, ← List.getD_eq_getElem _ 0 hfbM', ← hgfb]
        sep_step
        rw [glue_set_after (m := capN - O.length) (o := O.length) (O.map (·.2.2.1)) _
          (by wr_omega) (by simp)]
        sep_step from (⟨srcCh, i, mp, (O.map (·.2.2.2)).flatten,
          10 * capN - (O.map (·.2.2.2)).flatten.length⟩ : MapChordRow10Input)
        rw [← hBch, show 10 * capN - (O.map (·.2.2.2)).flatten.length - 10 =
          10 * capN - ((lcPieceRecPref O0 cells fAs fBs side mp srcCh (i + 1)).map (·.2.2.2)).flatten.length by
            rw [hBch, List.length_append, lcMapChordRowDet_length]; wr_omega]
        sep_apply (show Assn.list pPF ps.flatten = Assn.list pPF (ps.flatten ++ []) by simp)
        sep_step from (⟨ps, [], i, O.map (fun r => r.1.ports),
          capP - (O.map (fun r => r.1.ports)).flatten.length,
          capN + 1 - (O.map (fun r => r.1.ports)).length⟩ : CsrItemInput)
        sep_apply (show Assn.list pPF (ps.flatten ++ []) = Assn.list pPF ps.flatten by simp)
        rw [glue_pad_flat_step capP hBp, glue_pad_offs_step (capN + 1) hBp]
        have hnp' : np = rec.1.ports.length := by rw [hnp, hpi]
        sep_step
        rw [glue_set_after (m := capN - O.length) (o := O.length) (O.map fun r => r.1.ports.length) _
          (by wr_omega) (by simp)]
        sep_step
        sep_apply (show Assn.list pVF vs.flatten = Assn.list pVF (vs.flatten ++ []) by simp)
        have hOlenV : (O.map (fun r => r.1.verts)).length = O.length := List.length_map _
        have hOlenE : (O.map (fun r => r.1.edges)).length = O.length := List.length_map _
        have hqVO_fit : qVO + (O.map (fun r => r.1.verts)).length +
            (capN + 1 - (O.map (fun r => r.1.verts)).length) < 2 ^ w := by wr_omega
        have hqEO_fit : qEO + (O.map (fun r => r.1.edges)).length +
            (capN + 1 - (O.map (fun r => r.1.edges)).length) < 2 ^ w := by wr_omega
        sep_step from (⟨vs, [], i, O.map (fun r => r.1.verts),
          capV - (O.map (fun r => r.1.verts)).flatten.length,
          capN + 1 - (O.map (fun r => r.1.verts)).length⟩ : CsrItemInput)
        sep_apply (show Assn.list pVF (vs.flatten ++ []) = Assn.list pVF vs.flatten by simp)
        rw [glue_pad_flat_step capV hBv, glue_pad_offs_step (capN + 1) hBv]
        sep_step
        sep_apply (show Assn.list pEF es.flatten = Assn.list pEF (es.flatten ++ []) by simp)
        sep_step from (⟨es, [], i, O.map (fun r => r.1.edges),
          capE - (O.map (fun r => r.1.edges)).flatten.length,
          capN + 1 - (O.map (fun r => r.1.edges)).length⟩ : CsrItemInput)
        sep_apply (show Assn.list pEF (es.flatten ++ []) = Assn.list pEF es.flatten by simp)
        rw [glue_pad_flat_step capE hBe, glue_pad_offs_step (capN + 1) hBe,
          glue_pad_word_step (fun r : Cell × ℕ × ℕ × List ℕ => r.1.face) capN hO1 hfc',
          glue_pad_word_step (fun r : Cell × ℕ × ℕ × List ℕ => r.1.ports.length) capN hO1 hnp',
          glue_pad_word_step (fun r : Cell × ℕ × ℕ × List ℕ => r.2.1) capN hO1 hmA',
          glue_pad_word_step (fun r : Cell × ℕ × ℕ × List ℕ => r.2.2.1) capN hO1 hmB']
        subst hne
        dsimp only [lcMapChordRow10Cost]
        sep_step
        sep_step
      · have hnot : ¬ (side.getD (fAs.getD i 0) 0 = 1 ∧ side.getD (fBs.getD i 0) 0 = 1) := by
          intro h; rw [hgfb, List.getD_eq_getElem _ _ hfbS', ← hs2] at h; exact hcond_1 h.2
        have hstay : lcPieceRecPref O0 cells fAs fBs side mp srcCh (i + 1) = O := by
          rw [lcPieceRecPref_succ]; unfold lcPieceCellRec; rw [ite_eq_right hnot]; simp [hOdef]
        rw [← hstay]
        sep_step
    · have hnot : ¬ (side.getD (fAs.getD i 0) 0 = 1 ∧ side.getD (fBs.getD i 0) 0 = 1) := by
        intro h; rw [hgfa, List.getD_eq_getElem _ _ hfaS', ← hs1] at h; exact hcond h.1
      have hstay : lcPieceRecPref O0 cells fAs fBs side mp srcCh (i + 1) = O := by
        rw [lcPieceRecPref_succ]; unfold lcPieceCellRec; rw [ite_eq_right hnot]; simp [hOdef]
      rw [← hstay]
      sep_step
  · sep_step; sep_step; sep_step; sep_step
    rw [list_set4_eq]
    have ht1 := glueFlat_take_length_le ps nc
    have ht2 := glueFlat_take_length_le vs nc
    have ht3 := glueFlat_take_length_le es nc
    sep_run

end MinorDecomp
