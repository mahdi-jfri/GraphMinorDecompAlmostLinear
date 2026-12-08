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
# Sphere Table Preparation for Stage (f) (`lpRunPackSphPrep`)

Prepares the 18-word pointer table (`pSPtrs`) and 7-word size table (`pSMeta`) that
`lpPackSphereWords` reads, at `pDst` and `pDst + 18`, from the descriptors of stages (d) and (e)
(`lpRunCyclesDesc` at `pYD` and `lpRunSpheresDesc` at `pSD`) for opening `op` (`0` or `1`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Write the 18-word pointer table at `pDst` and 7-word size table at `pDst + 18` for
`lpPackSphereWords` of opening `op` (`0` or `1`), reading from the descriptors of stages (d) and
(e). -/
wram_def lpRunPackSphPrep (nI, pYD, pSD, op, pDst) {
  sb := pSD + 25 * op
  yb := pYD + 4 * op
  nLev := 3 * nI + 2
  mem[pDst + 0] := mem[sb + 0]
  mem[pDst + 1] := mem[sb + 1]
  mem[pDst + 2] := mem[sb + 2]
  mem[pDst + 3] := mem[sb + 4]
  mem[pDst + 4] := mem[sb + 5]
  mem[pDst + 5] := mem[sb + 6]
  mem[pDst + 6] := mem[sb + 7]
  mem[pDst + 7] := mem[sb + 8]
  mem[pDst + 8] := mem[sb + 9]
  mem[pDst + 9] := mem[sb + 10]
  mem[pDst + 10] := mem[sb + 11]
  mem[pDst + 11] := mem[sb + 12]
  mem[pDst + 12] := mem[yb + 0]
  mem[pDst + 13] := mem[yb + 1]
  mem[pDst + 14] := mem[yb + 2]
  mem[pDst + 15] := mem[yb + 3]
  mem[pDst + 16] := mem[sb + 13]
  mem[pDst + 17] := mem[sb + 14]
  mem[pDst + 18] := mem[sb + 19]
  mem[pDst + 19] := mem[sb + 20]
  mem[pDst + 20] := mem[sb + 21]
  mem[pDst + 21] := mem[sb + 23]
  mem[pDst + 22] := mem[sb + 22]
  mem[pDst + 23] := nLev
  mem[pDst + 24] := nLev
  return 0
}

/-- The 18-word pointer table for `lpPackSphereWords`, extracted from the stage (d) and (e)
descriptors `yd` and `sd` for opening `op`. -/
def lpRunPackSphPtrsList (yd sd : List ℕ) (op : ℕ) : List ℕ :=
  let s := 25 * op
  let y := 4 * op
  [sd.getD s 0, sd.getD (s + 1) 0, sd.getD (s + 2) 0,
   sd.getD (s + 4) 0, sd.getD (s + 5) 0, sd.getD (s + 6) 0,
   sd.getD (s + 7) 0, sd.getD (s + 8) 0, sd.getD (s + 9) 0,
   sd.getD (s + 10) 0, sd.getD (s + 11) 0, sd.getD (s + 12) 0,
   yd.getD y 0, yd.getD (y + 1) 0, yd.getD (y + 2) 0, yd.getD (y + 3) 0,
   sd.getD (s + 13) 0, sd.getD (s + 14) 0]

/-- The 7-word size table for `lpPackSphereWords`, extracted from the stage (e) descriptor `sd`
for opening `op` and level parameter `nI`. -/
def lpRunPackSphMetaList (sd : List ℕ) (op nI : ℕ) : List ℕ :=
  let s := 25 * op
  let nLev := 3 * nI + 2
  [sd.getD (s + 19) 0, sd.getD (s + 20) 0, sd.getD (s + 21) 0,
   sd.getD (s + 23) 0, sd.getD (s + 22) 0, nLev, nLev]

/-- Specification of `lpRunPackSphPrep`: reads the stage (d) and (e) descriptors `yd` and `sd`
and writes the 18-word pointer table at `pDst` and 7-word size table at `pDst + 18`. -/
def lpRunPackSphPrepSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (nI, op, yd, sd) args =>
    ⨆ (pYD : ℕ) (pSD : ℕ) (pDst : ℕ),
      ⌜args = [nI, pYD, pSD, op, pDst] ∧
        4 * op + 4 ≤ yd.length ∧ 25 * op + 25 ≤ sd.length ∧
        pYD + yd.length < 2 ^ w ∧ pSD + sd.length < 2 ^ w ∧
        pDst + 25 < 2 ^ w ∧ 3 * nI + 2 < 2 ^ w ∧ 25 < 2 ^ w⌝ *
      Assn.list pYD yd * Assn.list pSD sd * Assn.free pDst 25
  post := fun (nI, op, yd, sd) args ret =>
    ⨆ (pYD : ℕ) (pSD : ℕ) (pDst : ℕ),
      ⌜args = [nI, pYD, pSD, op, pDst] ∧ ret = 0⌝ *
      Assn.list pYD yd * Assn.list pSD sd *
      Assn.list pDst (lpRunPackSphPtrsList yd sd op) *
      Assn.list (pDst + 18) (lpRunPackSphMetaList sd op nI)

/-- Time of `lpRunPackSphPrep`: constant `260`. -/
def lpRunPackSphPrepCost : ℕ := 260

end

private theorem sphPrep_split_list (p k : ℕ) (xs : List ℕ) (hk : k ≤ xs.length) :
    Assn.list p xs = Assn.list p (xs.take k) * Assn.list (p + k) (xs.drop k) := by
  conv_lhs => rw [← List.take_append_drop k xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hk]

private theorem sphPrep_join18 (p : ℕ) (a b c : List ℕ) (ha : a.length = 6) (hb : b.length = 6) :
    Assn.list p a * Assn.list (p + 6) b * Assn.list (p + 12) c = Assn.list p (a ++ b ++ c) := by
  rw [show p + 6 = p + a.length by wr_omega, ← Assn.list_append,
    show p + 12 = p + (a ++ b).length by simp [ha, hb], ← Assn.list_append]

private theorem sphPrep_join7 (p : ℕ) (a b : List ℕ) (ha : a.length = 6) :
    Assn.list (p + 18) a * Assn.list (p + 24) b = Assn.list (p + 18) (a ++ b) := by
  rw [show p + 24 = (p + 18) + a.length by wr_omega, ← Assn.list_append]

private theorem sphPrep_free25 (p : ℕ) :
    Assn.free p 25 = Assn.list p [0, 0, 0, 0, 0, 0] * Assn.list (p + 6) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 12) [0, 0, 0, 0, 0, 0] * Assn.list (p + 18) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 24) [0] := by
  rw [sphPrep_join18 p _ _ _ rfl rfl, mul_assoc (Assn.list p _), sphPrep_join7 p _ _ rfl,
    show p + 18 = p + ([0, 0, 0, 0, 0, 0] ++ [0, 0, 0, 0, 0, 0] ++ [0, 0, 0, 0, 0, 0]).length by
      rfl,
    ← Assn.list_append]
  rfl

private theorem drop_getElem_eq_getD (xs : List ℕ) (k j : ℕ) (hj : j < (xs.drop k).length) :
    (xs.drop k)[j]'hj = xs.getD (k + j) 0 := by
  rw [List.getElem_drop, List.getD_eq_getElem _ _ (by simp at hj; wr_omega)]

set_option maxHeartbeats 2000000 in
/-- `lpRunPackSphPrep` meets `lpRunPackSphPrepSpec w` in constant time `lpRunPackSphPrepCost`. -/
public theorem lpRunPackSphPrep_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpRunPackSphPrep) :
    Meets w p fn ((lpRunPackSphPrepSpec w).withCost fun _ _ => lpRunPackSphPrepCost) := by
  sep_enter ⟨nI, op, yd, sd⟩ with hyd hsd hpYD hpSD hpDst hnLev hw25
  dsimp only [lpRunPackSphPrepCost]
  sep_apply (sphPrep_split_list pSD (25 * op) sd (by wr_omega))
  sep_apply (sphPrep_split_list pYD (4 * op) yd (by wr_omega))
  sep_apply (sphPrep_free25 pDst)
  have hsdDrop : 25 ≤ (sd.drop (25 * op)).length := by simp; wr_omega
  have hydDrop : 4 ≤ (yd.drop (4 * op)).length := by simp; wr_omega
  sep_step; subst sb
  sep_step; subst yb
  sep_step; subst nLev
  iterate 25 sep_step
  sep_apply (sphPrep_join18 pDst _ _ _ (by simp) (by simp))
  sep_apply (sphPrep_join7 pDst _ _ (by simp))
  sep_apply (sphPrep_split_list pSD (25 * op) sd (by wr_omega)).symm
  sep_apply (sphPrep_split_list pYD (4 * op) yd (by wr_omega)).symm
  sep_run
  · simp only [lpRunPackSphPtrsList, List.set, List.cons_append, List.nil_append,
      drop_getElem_eq_getD, Nat.add_zero]
  · simp only [lpRunPackSphMetaList, List.set, List.cons_append, List.nil_append,
      drop_getElem_eq_getD]

end MinorDecomp
