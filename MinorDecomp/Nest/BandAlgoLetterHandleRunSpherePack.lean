/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
public import MinorDecomp.Nest.BandAlgoGlueStrip
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Part 1a: Pack 8-Piece Paste Tracking Buffer (`lhRunPackSphTrack`)

Packs the `pLens[0..7]` length array, the 10-word skeleton header `[2, 6, 10, 14, 18, 22, 26, 30,
0, 32]`, and the 8 source `otn` arrays (via `lcCopyRevSlice`) into `pTrack`, recording the 8
starting pointers in `pLifted[0..7]`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunPackSphTrack`. -/
structure LhRunPackSphTrackInput where
  slots : List (List ℕ)
  srcFA : ℕ
  srcFR0 : ℕ
  srcFR1 : ℕ
  otnPtrs : List ℕ

/-- Cost of `lhRunPackSphTrack`: linear in total slot length. -/
def lhRunPackSphTrackCost (srcFA srcFR0 srcFR1 : ℕ) : ℕ :=
  60 * (4 * srcFA + 2 * srcFR0 + 2 * srcFR1) + 1500

/-- Pack `pLens`, `pLifted`, and `pTrack` for the 8-piece sphere paste. -/
wram_def lhRunPackSphTrack (copyP : ℕ)
    (pOtns, srcFA, srcFR0, srcFR1, pLens, pLifted, pTrack) {
  mem[pLens + 0] := srcFA
  mem[pLens + 1] := srcFR1
  mem[pLens + 2] := srcFA
  mem[pLens + 3] := srcFR0
  mem[pLens + 4] := srcFA
  mem[pLens + 5] := srcFR1
  mem[pLens + 6] := srcFA
  mem[pLens + 7] := srcFR0
  mem[pTrack + 0] := 2
  mem[pTrack + 1] := 6
  mem[pTrack + 2] := 10
  mem[pTrack + 3] := 14
  mem[pTrack + 4] := 18
  mem[pTrack + 5] := 22
  mem[pTrack + 6] := 26
  mem[pTrack + 7] := 30
  mem[pTrack + 8] := 0
  mem[pTrack + 9] := 32
  cur := 10
  for i in 0 .. 8 {
    src := mem[pOtns + i]
    len := mem[pLens + i]
    mem[pLifted + i] := pTrack + cur
    d := copyP(src, 0, len, pTrack, cur, 0)
    cur := cur + len
  }
  return cur
}

/-- Specification of `lhRunPackSphTrack`. -/
def lhRunPackSphTrackSpec (w : ℕ) : Spec LhRunPackSphTrackInput where
  pre := fun x args =>
    ⨆ (pOtns : ℕ) (pLens : ℕ) (pLifted : ℕ) (pTrack : ℕ),
      let totSlots := 4 * x.srcFA + 2 * x.srcFR0 + 2 * x.srcFR1
      ⌜args = [pOtns, x.srcFA, x.srcFR0, x.srcFR1, pLens, pLifted, pTrack] ∧
        x.slots.length = 8 ∧ x.otnPtrs.length = 8 ∧
        x.slots.map List.length = [x.srcFA, x.srcFR1, x.srcFA, x.srcFR0,
          x.srcFA, x.srcFR1, x.srcFA, x.srcFR0] ∧
        (∀ i < 8, x.otnPtrs.getD i 0 + (x.slots.getD i []).length < 2 ^ w) ∧
        pOtns + 8 < 2 ^ w ∧ pLens + 8 < 2 ^ w ∧ pLifted + 8 < 2 ^ w ∧
        pTrack + (10 + totSlots) < 2 ^ w ∧ 32 < 2 ^ w⌝ *
      Assn.list pOtns x.otnPtrs *
      lhRunListArrAssn x.otnPtrs x.slots *
      Assn.free pLens 8 *
      Assn.free pLifted 8 *
      Assn.free pTrack (10 + totSlots)
  post := fun x args ret =>
    ⨆ (pOtns : ℕ) (pLens : ℕ) (pLifted : ℕ) (pTrack : ℕ),
      let totSlots := 4 * x.srcFA + 2 * x.srcFR0 + 2 * x.srcFR1
      let liftedPtrs := (List.range 8).map fun j => pTrack + 10 + (x.slots.take j).flatten.length
      ⌜args = [pOtns, x.srcFA, x.srcFR0, x.srcFR1, pLens, pLifted, pTrack] ∧
        ret = 10 + totSlots⌝ *
      Assn.list pOtns x.otnPtrs *
      lhRunListArrAssn x.otnPtrs x.slots *
      Assn.list pLens (x.slots.map List.length) *
      Assn.list pLifted liftedPtrs *
      Assn.list pTrack ([2, 6, 10, 14, 18, 22, 26, 30, 0, 32] ++ x.slots.flatten)

end

set_option maxHeartbeats 600000 in
/-- Verification of `lhRunPackSphTrack`. -/
public theorem lhRunPackSphTrack_meets {w : ℕ} {p : Program} {fn copyP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunPackSphTrack copyP))
    (hCopy : Meets w p copyP ((lcCopyRevSliceSpec w).withCost fun x _ =>
      lcCopyRevSliceCost x.len)) :
    Meets w p fn ((lhRunPackSphTrackSpec w).withCost fun x _ =>
      lhRunPackSphTrackCost x.srcFA x.srcFR0 x.srcFR1) := by
  sep_enter x with hS8 hOP8 hSlotLens hOFit hpOt hpL hpLif hpTr hw32
  rcases x with ⟨slots, srcFA, srcFR0, srcFR1, otnPtrs⟩
  dsimp only [lhRunPackSphTrackCost] at *
  wr_set totSlots := 4 * srcFA + 2 * srcFR0 + 2 * srcFR1
  have hflatLen : slots.flatten.length = totSlots := by
    rw [List.length_flatten, hSlotLens]; simp only [List.sum_cons, List.sum_nil, totSlots]; wr_omega
  sep_apply (show Assn.free pLens 8 = Assn.list pLens (List.replicate 8 0) by rfl)
  sep_apply (show Assn.free pTrack (10 + totSlots) = Assn.list pTrack (List.replicate (10 + totSlots) 0) by rfl)
  generalize hrl8 : List.replicate 8 0 = rl8
  generalize hrt : List.replicate (10 + totSlots) 0 = rt
  have hrl8L : rl8.length = 8 := by rw [← hrl8]; simp
  have hrtL : rt.length = 10 + totSlots := by rw [← hrt]; simp
  repeat sep_step
  subst hrl8; subst hrt
  wr_set lensL := [srcFA, srcFR1, srcFA, srcFR0, srcFA, srcFR1, srcFA, srcFR0]
  wr_set hdr10 := [2, 6, 10, 14, 18, 22, 26, 30, 0, 32]
  have hLens_eq : ((((((((List.replicate 8 0).set 0 srcFA).set 1 srcFR1).set
      2 srcFA).set 3 srcFR0).set 4 srcFA).set 5 srcFR1).set 6 srcFA).set 7 srcFR0 = lensL := rfl
  have hTrack0_eq : ((((((((((List.replicate (10 + totSlots) 0).set 0 2).set 1 6).set
      2 10).set 3 14).set 4 18).set 5 22).set 6 26).set 7 30).set 8 0).set 9 32 =
      hdr10 ++ List.replicate totSlots 0 := by
    apply List.ext_getElem (by simp [hdr10]; wr_omega)
    intro k h1 h2
    by_cases hk : k < 10
    · interval_cases k <;> simp [hdr10]
    · simp only [List.getElem_set_ne (show 9 ≠ k by wr_omega), List.getElem_set_ne (show 8 ≠ k by wr_omega),
        List.getElem_set_ne (show 7 ≠ k by wr_omega), List.getElem_set_ne (show 6 ≠ k by wr_omega),
        List.getElem_set_ne (show 5 ≠ k by wr_omega), List.getElem_set_ne (show 4 ≠ k by wr_omega),
        List.getElem_set_ne (show 3 ≠ k by wr_omega), List.getElem_set_ne (show 2 ≠ k by wr_omega),
        List.getElem_set_ne (show 1 ≠ k by wr_omega), List.getElem_set_ne (show 0 ≠ k by wr_omega),
        List.getElem_replicate, List.getElem_append_right (show hdr10.length ≤ k by simp [hdr10]; wr_omega)]
  sep_apply (show Assn.list pLens _ = Assn.list pLens lensL by exact congrArg (Assn.list pLens) hLens_eq)
  sep_apply (show Assn.list pTrack _ = Assn.list pTrack (hdr10 ++
      (slots.take 0).flatten ++ List.replicate (totSlots - (slots.take 0).flatten.length) 0) by
    simp [hTrack0_eq])
  sep_apply (show Assn.free pLifted 8 = Assn.list pLifted
      (((List.range 0).map fun j => pTrack + 10 + (slots.take j).flatten.length) ++
        List.replicate (8 - 0) 0) by simp [Assn.free])
  sep_for (fun i (st0 : ℕ × ℕ × ℕ) =>
    let pref := (slots.take i).flatten
    let liftedPref := (List.range i).map fun j => pTrack + 10 + (slots.take j).flatten.length
    ⟨[pOtns, srcFA, srcFR0, srcFR1, pLens, pLifted, pTrack,
      10 + pref.length, i, st0.1, st0.2.1, st0.2.2],
     i ≤ 8,
     60 * (totSlots - pref.length) + 120 * (8 - i) + 20,
     [Assn.list pOtns otnPtrs, lhRunListArrAssn otnPtrs slots, Assn.list pLens lensL,
      Assn.list pLifted (liftedPref ++ List.replicate (8 - i) 0),
      Assn.list pTrack (hdr10 ++ pref ++ List.replicate (totSlots - pref.length) 0)]⟩) with ⟨src0, len0, dum0⟩
  · have hi8 : i < 8 := by wr_omega
    have hPrefLe : (slots.take i).flatten.length + (slots[i]'(by wr_omega)).length ≤ totSlots := by
      have h1 : (slots.take (i + 1)).flatten.length ≤ slots.flatten.length := by
        have hf := congrArg (fun l => l.flatten.length) (List.take_append_drop (i + 1) slots)
        rw [List.flatten_append, List.length_append] at hf; wr_omega
      rw [List.take_succ_eq_append_getElem (by wr_omega), List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.length_append] at h1
      wr_omega
    have hLenGet : lensL.getD i 0 = (slots[i]'(by wr_omega)).length := by
      rw [← hSlotLens, List.getD_eq_getElem _ _ (by simp [hS8]; wr_omega), List.getElem_map]
    sep_step; sep_step; sep_step
    have hSplit := lhRunListArrAssn_split otnPtrs slots i (by wr_omega) (by wr_omega)
    sep_apply hSplit
    let sl_i := slots[i]'(by wr_omega)
    have hSrcEq : otnPtrs.getD i 0 = otnPtrs[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hLenEq : lensL[i]'(by simp [lensL]; wr_omega) = sl_i.length := by
      have := hLenGet; rw [List.getD_eq_getElem _ _ (by simp [lensL]; wr_omega)] at this; exact this
    sep_apply (show Assn.list (otnPtrs.getD i 0) (slots[i]'(by wr_omega)) =
        Assn.list (otnPtrs[i]'(by wr_omega)) sl_i by rw [hSrcEq])
    have hSrcFit : otnPtrs[i]'(by wr_omega) + sl_i.length < 2 ^ w := by
      have hof := hOFit i hi8
      rw [hSrcEq, List.getD_eq_getElem _ _ (by wr_omega)] at hof; exact hof
    have hHdrL : hdr10.length = 10 := rfl
    let cInp : CopyRevSliceInput :=
      { src := sl_i, off := 0, len := sl_i.length,
        dst := hdr10 ++ (slots.take i).flatten ++
          List.replicate (totSlots - (slots.take i).flatten.length) 0,
        dOff := 10 + (slots.take i).flatten.length, rev := 0 }
    have hcDstL : cInp.dst.length = 10 + totSlots := by
      dsimp only [cInp]
      rw [List.length_append, List.length_append, hHdrL, List.length_replicate]
      wr_omega
    have hcOff : cInp.off + cInp.len ≤ cInp.src.length := by simp [cInp]
    have hcDOff : cInp.dOff + cInp.len ≤ cInp.dst.length := by
      rw [hcDstL]; dsimp only [cInp, sl_i]; wr_omega
    have hcDstFit : pTrack + cInp.dst.length < 2 ^ w := by rw [hcDstL]; exact hpTr
    sep_step from cInp
    sep_apply (show Assn.list (otnPtrs[i]'(by wr_omega)) sl_i =
        Assn.list (otnPtrs.getD i 0) (slots[i]'(by wr_omega)) by rw [hSrcEq])
    sep_apply hSplit.symm
    have hLiftedNext : (((List.range i).map fun j => pTrack + 10 + (slots.take j).flatten.length) ++
          List.replicate (8 - i) 0).set i (pTrack + (10 + (slots.take i).flatten.length)) =
        ((List.range (i + 1)).map fun j => pTrack + 10 + (slots.take j).flatten.length) ++
        List.replicate (8 - (i + 1)) 0 := by
      apply List.ext_getElem (by simp; wr_omega)
      intro k h1 h2
      by_cases hki : k = i
      · subst hki; rw [List.getElem_set_self, List.getElem_append_left (by simp), List.getElem_map,
          List.getElem_range]; wr_omega
      · rw [List.getElem_set_ne (Ne.symm hki)]
        by_cases hlt : k < i
        · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
          simp [List.getElem_map, List.getElem_range]
        · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
          simp
    have hTrackNext :
        (cInp.dst.take cInp.dOff ++
          (if cInp.rev = 0 then (cInp.src.drop cInp.off).take cInp.len
           else ((cInp.src.drop cInp.off).take cInp.len).reverse)) ++
          cInp.dst.drop (cInp.dOff + cInp.len) =
        hdr10 ++ (slots.take (i + 1)).flatten ++
          List.replicate (totSlots - (slots.take (i + 1)).flatten.length) 0 := by
      dsimp only [cInp]
      simp only [↓reduceIte, List.drop_zero, List.take_length]
      have hlenH : (hdr10 ++ (slots.take i).flatten).length =
          10 + (slots.take i).flatten.length := by rw [List.length_append, hHdrL]
      rw [List.take_left' hlenH, List.drop_append,
        List.drop_eq_nil_of_le (by rw [hlenH]; wr_omega), List.nil_append,
        List.drop_replicate, List.take_succ_eq_append_getElem (by wr_omega),
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
      simp only [List.length_append, List.append_assoc, hlenH]
      congr 4; dsimp only [sl_i]; wr_omega
    have hCurNext : 10 + (slots.take i).flatten.length + lensL[i]'(by simp [lensL]; wr_omega) =
        10 + (slots.take (i + 1)).flatten.length := by
      rw [hLenEq, List.take_succ_eq_append_getElem (by wr_omega), List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.length_append]
      dsimp only [sl_i]; wr_omega
    have hlenStep : (slots.take (i + 1)).flatten.length =
        (slots.take i).flatten.length + sl_i.length := by rw [hLenEq] at hCurNext; wr_omega
    have hPrefNext : (slots.take (i + 1)).flatten.length ≤ totSlots := by
      rw [hlenStep]; dsimp only [sl_i]; exact hPrefLe
    have hCurFit : 10 + (slots.take i).flatten.length + lensL[i]'(by simp [lensL]; wr_omega) < 2 ^ w := by
      rw [hLenEq]; dsimp only [sl_i]; wr_omega
    sep_apply congrArg (Assn.list pLifted) hLiftedNext
    sep_apply congrArg (Assn.list pTrack) hTrackNext
    sep_step
    dsimp only [lcCopyRevSliceCost, cInp]
    rw [hlenStep]; push_cast; wr_omega
  · have hTake8 : (slots.take 8).flatten = slots.flatten := by rw [List.take_of_length_le (by wr_omega)]
    simp only [hTake8, hflatLen, Nat.sub_self, List.replicate_zero, List.append_nil, ← hSlotLens]
    sep_run

end MinorDecomp
