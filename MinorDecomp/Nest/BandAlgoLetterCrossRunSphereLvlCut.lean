/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSpherePrep
public import MinorDecomp.Nest.BandAlgoCropProcs
public import MinorDecomp.Nest.BandAlgoPasteTwo
import MinorDecomp.Nest.BandAlgoGlueAlign
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Per-Level Cycle Cut Indices (`BandAlgoLetterCrossRunSphereLvlCut`)

Implements and verifies `lcRunSphereLvlCut` (Stage (d), Call 21a): for a single level
`i < 3 * n + 2`, marks `C_{g+1+i}.verts` in a reusable `nG`-word mask via `lcSetSlice`, finds the
four last-in-mask indices `(axA, ayA, axB, ayB)` and their cut vertices `(uA, vA, uB, vB)` on the
four level radial paths via four calls to `cropLastInMask`, clears the mask via `bandZero`, and
writes `[axA, ayA, axB, ayB, uA, vA, uB, vB]` to `pCutOut` (6 calls total, `O(S)` time).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Program and Specification -/

@[expose] public section

/-- Compute `[axA, ayA, axB, ayB, uA, vA, uB, vB]` for level `i`, resetting `pRMask` to zeros
(6 calls: `lcSetSlice`, `4 × cropLastInMask`, `bandZero`). -/
wram_def lcRunSphereLvlCut (setSliceP lastInMaskP zeroP : ℕ)
    (pCyl, pCropDesc, pRectDesc, s, r, n, nG, i, pRMask, pCutOut) {
  g := mem[pCropDesc + 26]
  pSelAll := mem[pRectDesc + 2]
  jA := mem[pSelAll + 2 + i]
  jB := mem[pSelAll + 8 * n - 3 - i]
  cIdx := 9 + g + 1 + i
  stC := mem[pCyl + 1 + cIdx]
  enC := mem[pCyl + 2 + cIdx]
  lenC := enC - stC
  t := setSliceP(pCyl, stC, lenC, pRMask, nG, 1)
  qXA := 9 + 2 * s + jA
  stXA := mem[pCyl + 1 + qXA]
  enXA := mem[pCyl + 2 + qXA]
  lenXA := enXA - stXA
  axA := lastInMaskP(pRMask, pCyl + stXA, lenXA)
  uA := mem[pCyl + stXA + axA]
  qYA := 9 + 2 * s + r + jA
  stYA := mem[pCyl + 1 + qYA]
  enYA := mem[pCyl + 2 + qYA]
  lenYA := enYA - stYA
  ayA := lastInMaskP(pRMask, pCyl + stYA, lenYA)
  vA := mem[pCyl + stYA + ayA]
  qXB := 9 + 2 * s + jB
  stXB := mem[pCyl + 1 + qXB]
  enXB := mem[pCyl + 2 + qXB]
  lenXB := enXB - stXB
  axB := lastInMaskP(pRMask, pCyl + stXB, lenXB)
  uB := mem[pCyl + stXB + axB]
  qYB := 9 + 2 * s + r + jB
  stYB := mem[pCyl + 1 + qYB]
  enYB := mem[pCyl + 2 + qYB]
  lenYB := enYB - stYB
  ayB := lastInMaskP(pRMask, pCyl + stYB, lenYB)
  vB := mem[pCyl + stYB + ayB]
  t := zeroP(pRMask, nG)
  mem[pCutOut + 0] := axA
  mem[pCutOut + 1] := ayA
  mem[pCutOut + 2] := axB
  mem[pCutOut + 3] := ayB
  mem[pCutOut + 4] := uA
  mem[pCutOut + 5] := vA
  mem[pCutOut + 6] := uB
  mem[pCutOut + 7] := vB
  return 0
}

/-- Input of `lcRunSphereLvlCut`. -/
structure LcRunLvlCutInput where
  ls : List (List ℕ)
  dCrop : List ℕ
  dRect : List ℕ
  selAll : List ℕ
  oldCut : List ℕ
  s : ℕ
  r : ℕ
  n : ℕ
  g : ℕ
  nG : ℕ
  i : ℕ
  S : ℕ
  pSelAll : ℕ

/-- The 8-word cut output `[axA, ayA, axB, ayB, uA, vA, uB, vB]` of `lcRunSphereLvlCut`. -/
def LcRunLvlCutInput.cutOut (u : LcRunLvlCutInput) : List ℕ :=
  let jA := u.selAll.getD (2 + u.i) 0
  let jB := u.selAll.getD (8 * u.n - 3 - u.i) 0
  let ciV := u.ls.getD (9 + u.g + 1 + u.i) []
  let rMask := markListMask u.nG ciV
  let rXa := u.ls.getD (9 + 2 * u.s + jA) []
  let rYa := u.ls.getD (9 + 2 * u.s + u.r + jA) []
  let rXb := u.ls.getD (9 + 2 * u.s + jB) []
  let rYb := u.ls.getD (9 + 2 * u.s + u.r + jB) []
  let axA := lastIdxInMask rMask rXa
  let ayA := lastIdxInMask rMask rYa
  let axB := lastIdxInMask rMask rXb
  let ayB := lastIdxInMask rMask rYb
  [axA, ayA, axB, ayB, rXa.getD axA 0, rYa.getD ayA 0, rXb.getD axB 0, rYb.getD ayB 0]

/-- Explicit linear cost of `lcRunSphereLvlCut`: `O(S + 1)`. -/
def lcRunSphereLvlCutCost (S : ℕ) : ℕ := 650 * S + 600

/-- Specification of `lcRunSphereLvlCut`. -/
def lcRunSphereLvlCutSpec (w : ℕ) : Spec LcRunLvlCutInput where
  pre := fun u args =>
    ⨆ (pCyl : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pRMask : ℕ) (pCutOut : ℕ),
      let jA := u.selAll.getD (2 + u.i) 0
      let jB := u.selAll.getD (8 * u.n - 3 - u.i) 0
      let ciV := u.ls.getD (9 + u.g + 1 + u.i) []
      let rMask := markListMask u.nG ciV
      let rXa := u.ls.getD (9 + 2 * u.s + jA) []
      let rYa := u.ls.getD (9 + 2 * u.s + u.r + jA) []
      let rXb := u.ls.getD (9 + 2 * u.s + jB) []
      let rYb := u.ls.getD (9 + 2 * u.s + u.r + jB) []
      ⌜args = [pCyl, pCropDesc, pRectDesc, u.s, u.r, u.n, u.nG, u.i, pRMask, pCutOut] ∧
        10 ≤ u.n ∧ u.i < 3 * u.n + 2 ∧ u.selAll.length = 8 * u.n ∧
        9 + u.g + 1 + u.i < u.ls.length ∧
        9 + 2 * u.s + jA < u.ls.length ∧ 9 + 2 * u.s + u.r + jA < u.ls.length ∧
        9 + 2 * u.s + jB < u.ls.length ∧ 9 + 2 * u.s + u.r + jB < u.ls.length ∧
        ciV.length ≤ u.S ∧ rXa.length ≤ u.S ∧ rYa.length ≤ u.S ∧
        rXb.length ≤ u.S ∧ rYb.length ≤ u.S ∧ u.nG ≤ u.S ∧
        (∀ v ∈ rXa, v < u.nG) ∧ (∀ v ∈ rYa, v < u.nG) ∧
        (∀ v ∈ rXb, v < u.nG) ∧ (∀ v ∈ rYb, v < u.nG) ∧
        lastIdxInMask rMask rXa < rXa.length ∧ lastIdxInMask rMask rYa < rYa.length ∧
        lastIdxInMask rMask rXb < rXb.length ∧ lastIdxInMask rMask rYb < rYb.length ∧
        u.dCrop.length = 46 ∧ u.dCrop[26]! = u.g ∧
        u.dRect.length = 38 ∧ u.dRect[2]! = u.pSelAll ∧
        u.oldCut.length = 8 ∧
        pCyl + (encParts u.ls).length < 2 ^ w ∧
        pCropDesc + 46 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧
        u.pSelAll + u.selAll.length < 2 ^ w ∧
        pRMask + u.nG < 2 ^ w ∧ pCutOut + 8 < 2 ^ w ∧
        8 * u.n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pCyl (encParts u.ls) *
      Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect *
      Assn.list u.pSelAll u.selAll *
      Assn.free pRMask u.nG * Assn.list pCutOut u.oldCut
  post := fun u args ret =>
    ⨆ (pCyl : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pRMask : ℕ) (pCutOut : ℕ),
      ⌜args = [pCyl, pCropDesc, pRectDesc, u.s, u.r, u.n, u.nG, u.i, pRMask, pCutOut] ∧
        ret = 0⌝ *
      Assn.list pCyl (encParts u.ls) *
      Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect *
      Assn.list u.pSelAll u.selAll *
      Assn.free pRMask u.nG * Assn.list pCutOut u.cutOut

end

/-! ## 2. Proof of `lcRunSphereLvlCut_meets` -/

private lemma encParts_getElem_start (ls : List (List ℕ)) {q : ℕ} (hq : q < ls.length) :
    (encParts ls)[1 + q]'(by have := encParts_length ls; wr_omega) = partStart ls q := by
  rw [← List.getD_eq_getElem _ 0, show 1 + q = q + 1 by wr_omega]
  exact encParts_getD_start ls (by wr_omega)

private lemma encParts_getElem_end (ls : List (List ℕ)) {q : ℕ} (hq : q < ls.length) :
    (encParts ls)[2 + q]'(by have := encParts_length ls; wr_omega) =
      partStart ls q + (ls.getD q []).length := by
  rw [← List.getD_eq_getElem _ 0, show 2 + q = (q + 1) + 1 by wr_omega,
    encParts_getD_start ls (by wr_omega)]
  exact partStart_succ ls hq

private lemma list_set8_eq (L : List ℕ) (hL : L.length = 8) (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    ((((((((L.set 0 a0).set 1 a1).set 2 a2).set 3 a3).set 4 a4).set 5 a5).set 6 a6).set 7 a7) =
      [a0, a1, a2, a3, a4, a5, a6, a7] := by
  rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all

set_option maxHeartbeats 800000 in
public theorem lcRunSphereLvlCut_meets {w : ℕ} {p : Program}
    {fn setSliceP lastInMaskP zeroP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereLvlCut setSliceP lastInMaskP zeroP))
    (hSS : Meets w p setSliceP ((lcSetSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30))
    (hLM : Meets w p lastInMaskP ((cropLastInMaskSpec w).withCost fun x _ =>
      cropLastInMaskCost x.2.length))
    (hZr : Meets w p zeroP ((bandZeroSpec w).withCost fun L _ => 30 * L.length + 20)) :
    Meets w p fn ((lcRunSphereLvlCutSpec w).withCost fun u _ => lcRunSphereLvlCutCost u.S) := by
  sep_enter u with hn10 hi hSelL hcLt hxaLt hyaLt hxbLt hybLt
    hciS hxaS hyaS hxbS hybS hnGS
    hxaN hyaN hxbN hybN haxA hayA haxB hayB
    hCrL hCr26 hRcL hRc2 hOldL hpCyl hpCr hpRc hpSel hpRM hpCut h8n hw2
  dsimp only [lcRunSphereLvlCutCost, cropLastInMaskCost]
  wr_set E := encParts u.ls
  have hEL : E.length = 2 + u.ls.length + u.ls.flatten.length := by
    rw [show E = encParts u.ls from rfl, encParts_length, List.length_flatten]; wr_omega
  have hEL' : (encParts u.ls).length = 2 + u.ls.length + u.ls.flatten.length := hEL
  wr_set jA := u.selAll.getD (2 + u.i) 0
  wr_set jB := u.selAll.getD (8 * u.n - 3 - u.i) 0
  wr_set ciV := u.ls.getD (9 + u.g + 1 + u.i) []
  wr_set rMask := markListMask u.nG ciV
  wr_set rXa := u.ls.getD (9 + 2 * u.s + jA) []
  wr_set rYa := u.ls.getD (9 + 2 * u.s + u.r + jA) []
  wr_set rXb := u.ls.getD (9 + 2 * u.s + jB) []
  wr_set rYb := u.ls.getD (9 + 2 * u.s + u.r + jB) []
  have hrMaskL : rMask.length = u.nG := markListMask_length u.nG ciV
  rw [← hrMaskL] at hxaN hyaN hxbN hybN
  have hCr26' : u.dCrop[26]'(by wr_omega) = u.g := by rw [← getElem!_pos u.dCrop 26 (by wr_omega)]; exact hCr26
  have hRc2' : u.dRect[2]'(by wr_omega) = u.pSelAll := by rw [← getElem!_pos u.dRect 2 (by wr_omega)]; exact hRc2
  have hjA' : u.selAll[u.i + 2]'(by wr_omega) = jA := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
    exact congrArg (fun k => u.selAll.getD k 0) (by wr_omega)
  have hjB' : u.selAll[8 * u.n - 3 - u.i]'(by wr_omega) = jB := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  -- Read g, pSelAll, jA, jB, stC, enC, lenC
  sep_step; rw [hCr26'] at hg; subst g
  sep_step; rw [hRc2'] at hpSelAll; subst pSelAll
  sep_step; rw [hjA'] at hjA_1; subst jA_1
  sep_step; rw [hjB'] at hjB_1; subst jB_1
  sep_step; subst cIdx
  have hstC_g : E[1 + (9 + u.g + 1 + u.i)]'(by wr_omega) = partStart u.ls (9 + u.g + 1 + u.i) :=
    encParts_getElem_start u.ls hcLt
  have henC_g : E[2 + (9 + u.g + 1 + u.i)]'(by wr_omega) =
      partStart u.ls (9 + u.g + 1 + u.i) + ciV.length := encParts_getElem_end u.ls hcLt
  have hC_le : partStart u.ls (9 + u.g + 1 + u.i) + ciV.length ≤ E.length :=
    partStart_add_le u.ls hcLt
  sep_step; have hstC' : stC = partStart u.ls (9 + u.g + 1 + u.i) := by
    rw [hstC]; convert hstC_g using 2; wr_omega
  subst hstC'
  sep_step; have henC' : enC = partStart u.ls (9 + u.g + 1 + u.i) + ciV.length := by
    rw [henC]; convert henC_g using 2; wr_omega
  subst henC'
  sep_step; subst lenC
  -- Call 1: lcSetSlice
  have hCslice : (E.drop (partStart u.ls (9 + u.g + 1 + u.i))).take ciV.length = ciV :=
    encParts_drop_take u.ls hcLt
  sep_apply (show Assn.free pRMask u.nG = Assn.list pRMask (List.replicate u.nG 0) from rfl)
  sep_step from (E, partStart u.ls (9 + u.g + 1 + u.i), ciV.length, List.replicate u.nG 0, 1)
  sep_apply (show Assn.list pRMask (lcSetFold ((E.drop (partStart u.ls (9 + u.g + 1 + u.i))).take ciV.length) 1
      (List.replicate u.nG 0)) = Assn.list pRMask rMask by
    rw [hCslice, lcSetFold_markListMask])
  -- Call 2: axA, uA
  have hSpXA := lcRun_encParts_split1 pCyl u.ls hxaLt
  have hXA_le : partStart u.ls (9 + 2 * u.s + jA) + rXa.length ≤ E.length := partStart_add_le u.ls hxaLt
  sep_step; subst qXA
  sep_step; have hstXA' : stXA = partStart u.ls (9 + 2 * u.s + jA) := by
    rw [hstXA]; convert encParts_getElem_start u.ls hxaLt using 2; wr_omega
  subst hstXA'
  sep_step; have henXA' : enXA = partStart u.ls (9 + 2 * u.s + jA) + rXa.length := by
    rw [henXA]; convert encParts_getElem_end u.ls hxaLt using 2; wr_omega
  subst henXA'
  sep_step; subst lenXA
  sep_apply hSpXA
  sep_step from (rMask, rXa)
  sep_step; have huA' : uA = rXa.getD (lastIdxInMask rMask rXa) 0 := by
    rw [huA]; exact (List.getD_eq_getElem _ 0 haxA).symm
  subst huA'
  sep_apply hSpXA.symm
  -- Call 3: ayA, vA
  have hSpYA := lcRun_encParts_split1 pCyl u.ls hyaLt
  have hYA_le : partStart u.ls (9 + 2 * u.s + u.r + jA) + rYa.length ≤ E.length := partStart_add_le u.ls hyaLt
  sep_step; subst qYA
  sep_step; have hstYA' : stYA = partStart u.ls (9 + 2 * u.s + u.r + jA) := by
    rw [hstYA]; convert encParts_getElem_start u.ls hyaLt using 2; wr_omega
  subst hstYA'
  sep_step; have henYA' : enYA = partStart u.ls (9 + 2 * u.s + u.r + jA) + rYa.length := by
    rw [henYA]; convert encParts_getElem_end u.ls hyaLt using 2; wr_omega
  subst henYA'
  sep_step; subst lenYA
  sep_apply hSpYA
  sep_step from (rMask, rYa)
  sep_step; have hvA' : vA = rYa.getD (lastIdxInMask rMask rYa) 0 := by
    rw [hvA]; exact (List.getD_eq_getElem _ 0 hayA).symm
  subst hvA'
  sep_apply hSpYA.symm
  -- Call 4: axB, uB
  have hSpXB := lcRun_encParts_split1 pCyl u.ls hxbLt
  have hXB_le : partStart u.ls (9 + 2 * u.s + jB) + rXb.length ≤ E.length := partStart_add_le u.ls hxbLt
  sep_step; subst qXB
  sep_step; have hstXB' : stXB = partStart u.ls (9 + 2 * u.s + jB) := by
    rw [hstXB]; convert encParts_getElem_start u.ls hxbLt using 2; wr_omega
  subst hstXB'
  sep_step; have henXB' : enXB = partStart u.ls (9 + 2 * u.s + jB) + rXb.length := by
    rw [henXB]; convert encParts_getElem_end u.ls hxbLt using 2; wr_omega
  subst henXB'
  sep_step; subst lenXB
  sep_apply hSpXB
  sep_step from (rMask, rXb)
  sep_step; have huB' : uB = rXb.getD (lastIdxInMask rMask rXb) 0 := by
    rw [huB]; exact (List.getD_eq_getElem _ 0 haxB).symm
  subst huB'
  sep_apply hSpXB.symm
  -- Call 5: ayB, vB
  have hSpYB := lcRun_encParts_split1 pCyl u.ls hybLt
  have hYB_le : partStart u.ls (9 + 2 * u.s + u.r + jB) + rYb.length ≤ E.length := partStart_add_le u.ls hybLt
  sep_step; subst qYB
  sep_step; have hstYB' : stYB = partStart u.ls (9 + 2 * u.s + u.r + jB) := by
    rw [hstYB]; convert encParts_getElem_start u.ls hybLt using 2; wr_omega
  subst hstYB'
  sep_step; have henYB' : enYB = partStart u.ls (9 + 2 * u.s + u.r + jB) + rYb.length := by
    rw [henYB]; convert encParts_getElem_end u.ls hybLt using 2; wr_omega
  subst henYB'
  sep_step; subst lenYB
  sep_apply hSpYB
  sep_step from (rMask, rYb)
  sep_step; have hvB' : vB = rYb.getD (lastIdxInMask rMask rYb) 0 := by
    rw [hvB]; exact (List.getD_eq_getElem _ 0 hayB).symm
  subst hvB'
  sep_apply hSpYB.symm
  -- Call 6: bandZero(pRMask, nG)
  sep_step from rMask
  -- Write 8-word pCutOut and return 0
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hCutEq := list_set8_eq u.oldCut hOldL
    (lastIdxInMask rMask rXa) (lastIdxInMask rMask rYa)
    (lastIdxInMask rMask rXb) (lastIdxInMask rMask rYb)
    (rXa.getD (lastIdxInMask rMask rXa) 0) (rYa.getD (lastIdxInMask rMask rYa) 0)
    (rXb.getD (lastIdxInMask rMask rXb) 0) (rYb.getD (lastIdxInMask rMask rYb) 0)
  sep_apply (congrArg (Assn.list pCutOut) hCutEq)
  dsimp only [cropLastInMaskCost]
  sep_step

end MinorDecomp
