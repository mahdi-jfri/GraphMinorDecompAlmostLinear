/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunTabs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Band Table Preparation for Stage (f) (`lpRunPackBandPrep`)

Prepares the three tables that `lpPackBandWords` reads: the 12-word pointer table `pPtrsA` at
`pDst`, the 9-word pointer table `pPtrsB` at `pDst + 12`, and the 15-word size table `pLens` at
`pDst + 21`, reading from the descriptors of stages (a), (b), and (e) (`lpRunCropDesc` at `pCD`,
`lpRunRectDesc` at `pRD`, and `lpRunSpheresDesc` at `pSD`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Write `pPtrsA` (12 words at `pDst`), `pPtrsB` (9 words at `pDst + 12`), and `pLens` (15 words
at `pDst + 21`) for `lpPackBandWords`, reading from the descriptors of stages (a), (b), and (e). -/
wram_def lpRunPackBandPrep (nI, gn, gm, pCD, pRD, pSD, pDst, pS0, len0, len1) {
  nLev := 3 * nI + 2
  mem[pDst + 0] := mem[pRD + 1]
  mem[pDst + 1] := mem[pSD + 51]
  mem[pDst + 2] := mem[pSD + 52]
  mem[pDst + 3] := mem[pSD + 53]
  mem[pDst + 4] := mem[pSD + 54]
  mem[pDst + 5] := mem[pSD + 55]
  mem[pDst + 6] := mem[pSD + 56]
  mem[pDst + 7] := mem[pSD + 57]
  mem[pDst + 8] := mem[pSD + 58]
  mem[pDst + 9] := mem[pSD + 59]
  mem[pDst + 10] := pS0
  mem[pDst + 11] := pS0 + len0
  mem[pDst + 12] := mem[pSD + 15]
  mem[pDst + 13] := mem[pSD + 40]
  mem[pDst + 14] := mem[pSD + 16]
  mem[pDst + 15] := mem[pSD + 41]
  mem[pDst + 16] := mem[pSD + 17]
  mem[pDst + 17] := mem[pSD + 42]
  mem[pDst + 18] := mem[pSD + 18]
  mem[pDst + 19] := mem[pSD + 43]
  mem[pDst + 20] := mem[pSD + 50]
  mem[pDst + 21] := gn
  mem[pDst + 22] := gm
  mem[pDst + 23] := mem[pCD + 28]
  mem[pDst + 24] := mem[pSD + 65]
  mem[pDst + 25] := mem[pSD + 66]
  mem[pDst + 26] := nI
  mem[pDst + 27] := len0
  mem[pDst + 28] := len1
  mem[pDst + 29] := nLev
  mem[pDst + 30] := nLev
  mem[pDst + 31] := mem[pSD + 60]
  mem[pDst + 32] := mem[pSD + 61]
  mem[pDst + 33] := mem[pSD + 62]
  mem[pDst + 34] := mem[pSD + 63]
  mem[pDst + 35] := mem[pSD + 64]
  return 0
}

/-- The 12-word pointer table `pPtrsA` for `lpPackBandWords`, extracted from the stage (b) and
(e) descriptors `rd`, `sd` and sphere-0 location `(pS0, len0)`. -/
def lpRunPackBandPtrsAList (rd sd : List ℕ) (pS0 len0 : ℕ) : List ℕ :=
  [rd.getD 1 0, sd.getD 51 0, sd.getD 52 0, sd.getD 53 0, sd.getD 54 0, sd.getD 55 0,
   sd.getD 56 0, sd.getD 57 0, sd.getD 58 0, sd.getD 59 0, pS0, pS0 + len0]

/-- The 9-word pointer table `pPtrsB` for `lpPackBandWords`, extracted from the stage (e)
descriptor `sd`. -/
def lpRunPackBandPtrsBList (sd : List ℕ) : List ℕ :=
  [sd.getD 15 0, sd.getD 40 0, sd.getD 16 0, sd.getD 41 0, sd.getD 17 0,
   sd.getD 42 0, sd.getD 18 0, sd.getD 43 0, sd.getD 50 0]

/-- The 15-word size table `pLens` for `lpPackBandWords`, extracted from `(nI, gn, gm, len0, len1)`
and the stage (a) and (e) descriptors `cd`, `sd`. -/
def lpRunPackBandLensList (cd sd : List ℕ) (nI gn gm len0 len1 : ℕ) : List ℕ :=
  let nLev := 3 * nI + 2
  [gn, gm, cd.getD 28 0, sd.getD 65 0, sd.getD 66 0, nI, len0, len1, nLev, nLev,
   sd.getD 60 0, sd.getD 61 0, sd.getD 62 0, sd.getD 63 0, sd.getD 64 0]

/-- Specification of `lpRunPackBandPrep`: reads the descriptors `cd`, `rd`, `sd` of stages (a),
(b), and (e) and writes `pPtrsA` at `pDst`, `pPtrsB` at `pDst + 12`, and `pLens` at `pDst + 21`. -/
def lpRunPackBandPrepSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (nI, gn, gm, pS0, len0, len1, cd, rd, sd) args =>
    ⨆ (pCD : ℕ) (pRD : ℕ) (pSD : ℕ) (pDst : ℕ),
      ⌜args = [nI, gn, gm, pCD, pRD, pSD, pDst, pS0, len0, len1] ∧
        29 ≤ cd.length ∧ 2 ≤ rd.length ∧ 67 ≤ sd.length ∧
        pCD + cd.length < 2 ^ w ∧ pRD + rd.length < 2 ^ w ∧ pSD + sd.length < 2 ^ w ∧
        pDst + 36 < 2 ^ w ∧ pS0 + len0 < 2 ^ w ∧ len1 < 2 ^ w ∧
        gn < 2 ^ w ∧ gm < 2 ^ w ∧ 3 * nI + 2 < 2 ^ w⌝ *
      Assn.list pCD cd * Assn.list pRD rd * Assn.list pSD sd * Assn.free pDst 36
  post := fun (nI, gn, gm, pS0, len0, len1, cd, rd, sd) args ret =>
    ⨆ (pCD : ℕ) (pRD : ℕ) (pSD : ℕ) (pDst : ℕ),
      ⌜args = [nI, gn, gm, pCD, pRD, pSD, pDst, pS0, len0, len1] ∧ ret = 0⌝ *
      Assn.list pCD cd * Assn.list pRD rd * Assn.list pSD sd *
      Assn.list pDst (lpRunPackBandPtrsAList rd sd pS0 len0) *
      Assn.list (pDst + 12) (lpRunPackBandPtrsBList sd) *
      Assn.list (pDst + 21) (lpRunPackBandLensList cd sd nI gn gm len0 len1)

/-- Time of `lpRunPackBandPrep`: constant `350`. -/
def lpRunPackBandPrepCost : ℕ := 350

end

private theorem bandPrep_join12 (p : ℕ) (a b : List ℕ) (ha : a.length = 6) :
    Assn.list p a * Assn.list (p + 6) b = Assn.list p (a ++ b) := by
  rw [show p + 6 = p + a.length by wr_omega, ← Assn.list_append]

private theorem bandPrep_join9 (p : ℕ) (a b : List ℕ) (ha : a.length = 5) :
    Assn.list (p + 12) a * Assn.list (p + 17) b = Assn.list (p + 12) (a ++ b) := by
  rw [show p + 17 = (p + 12) + a.length by wr_omega, ← Assn.list_append]

private theorem bandPrep_join15 (p : ℕ) (a b c : List ℕ) (ha : a.length = 5) (hb : b.length = 5) :
    Assn.list (p + 21) a * Assn.list (p + 26) b * Assn.list (p + 31) c =
      Assn.list (p + 21) (a ++ b ++ c) := by
  rw [show p + 26 = (p + 21) + a.length by wr_omega, ← Assn.list_append,
    show p + 31 = (p + 21) + (a ++ b).length by simp [ha, hb], ← Assn.list_append]

private theorem bandPrep_free36 (p : ℕ) :
    Assn.free p 36 =
      Assn.list p [0, 0, 0, 0, 0, 0] * Assn.list (p + 6) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 12) [0, 0, 0, 0, 0] * Assn.list (p + 17) [0, 0, 0, 0] *
      Assn.list (p + 21) [0, 0, 0, 0, 0] * Assn.list (p + 26) [0, 0, 0, 0, 0] *
      Assn.list (p + 31) [0, 0, 0, 0, 0] := by
  rw [bandPrep_join12 p _ _ rfl,
    mul_assoc (Assn.list p _), bandPrep_join9 p _ _ rfl,
    show p + 12 = p + ([0, 0, 0, 0, 0, 0] ++ [0, 0, 0, 0, 0, 0]).length by rfl,
    ← Assn.list_append,
    mul_assoc (Assn.list p _), mul_assoc (Assn.list p _),
    bandPrep_join15 p _ _ _ rfl rfl,
    show p + 21 = p + (([0, 0, 0, 0, 0, 0] ++ [0, 0, 0, 0, 0, 0]) ++
      ([0, 0, 0, 0, 0] ++ [0, 0, 0, 0])).length by rfl,
    ← Assn.list_append]
  rfl

private theorem getElem_eq_getD_zero (xs : List ℕ) (j : ℕ) (hj : j < xs.length) :
    xs[j]'hj = xs.getD j 0 :=
  (List.getD_eq_getElem xs 0 hj).symm

set_option maxHeartbeats 4000000 in
/-- `lpRunPackBandPrep` meets `lpRunPackBandPrepSpec w` in constant time `lpRunPackBandPrepCost`. -/
public theorem lpRunPackBandPrep_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpRunPackBandPrep) :
    Meets w p fn ((lpRunPackBandPrepSpec w).withCost fun _ _ => lpRunPackBandPrepCost) := by
  sep_enter ⟨nI, gn, gm, pS0, len0, len1, cd, rd, sd⟩ with
    hcd hrd hsd hpCD hpRD hpSD hpDst hpS0 hlen1 hgn hgm hnLev
  dsimp only [lpRunPackBandPrepCost]
  sep_apply (bandPrep_free36 pDst)
  sep_step; subst nLev
  iterate 36 sep_step
  sep_apply (bandPrep_join12 pDst _ _ (by simp))
  sep_apply (bandPrep_join9 pDst _ _ (by simp))
  sep_apply (bandPrep_join15 pDst _ _ _ (by simp) (by simp))
  sep_run
  · simp only [lpRunPackBandPtrsAList, List.set, List.cons_append, List.nil_append,
      getElem_eq_getD_zero]
  · simp only [lpRunPackBandPtrsBList, List.set, List.cons_append, List.nil_append,
      getElem_eq_getD_zero]
  · simp only [lpRunPackBandLensList, List.set, List.cons_append, List.nil_append,
      getElem_eq_getD_zero]

end MinorDecomp
