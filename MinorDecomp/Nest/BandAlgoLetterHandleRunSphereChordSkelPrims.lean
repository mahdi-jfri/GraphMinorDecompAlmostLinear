/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts
public import WordRAM.Logic
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Leaf `lhRunSphChordSkel`: Packing and Left-Shift Helpers

Three small linear-time helper procedures called by `lhRunSphChordSkel`, specified over plain
`List ℕ` arrays so they are completely independent of the graph-minor structures:

1. `lhRunSphChordSkelPackBanks` / `lhRunSphChordSkelPackBanks_meets`: reads the boundary, corner,
   and inner-edge pointers and lengths from `pMeta0`, `pMeta14`, `pRc0D`, and `pRc1D` and writes the
   four 8-word input arrays (`pBanks8`, `pA8`, `pInPtrs`, `pInLens`) at `pOut32 .. pOut32 + 32` in
   `O(1)` time.
2. `lhRunSphChordSkelPackChords` / `lhRunSphChordSkelPackChords_meets`: reads the 8 chord
   descriptors from `pChDesc` (reordering `(S1 0, S2 0, S1 1, S2 1)` to `(S1 0, S1 1, S2 0, S2 1)`)
   and writes the three 8-word arrays (`pNdsPtrs`, `pNdsLens`, `pPhiLens`) at `pOut24 .. pOut24 + 24`
   in `O(1)` time.
3. `lhRunSphChordSkelShift` / `lhRunSphChordSkelShift_meets`: shifts a `len`-word array left by 80
   words in place (`mem[dst + i] := mem[dst + 80 + i]`), converting
   `Assn.block dst 80 * Assn.list (dst + 80) xs` into `Assn.list dst xs * Assn.block (dst + xs.length) 80`
   in `30 * xs.length + 30` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## 1. Packing Boundaries, Corners, and Inner-Edge Tables (`lhRunSphChordSkelPackBanks`) -/

@[expose] public section

/-- Pack the four 8-word input arrays (`banks8`, `a8`, `inPtrs`, `inLens`) for `lhRing8Lists`
at `pOut32 + 0, +8, +16, +24` from `pMeta0`, `pMeta14`, `pRc0D`, and `pRc1D`. -/
wram_def lhRunSphChordSkelPackBanks (pMeta0, pMeta14, pRc0D, pRc1D, pOut32) {
  v := mem[pMeta14 + 0]; mem[pOut32 + 0] := v
  v := mem[pMeta0 + 0];  mem[pOut32 + 1] := v
  v := mem[pMeta14 + 3]; mem[pOut32 + 2] := v
  v := mem[pMeta0 + 3];  mem[pOut32 + 3] := v
  v := mem[pMeta14 + 1]; mem[pOut32 + 4] := v
  v := mem[pMeta0 + 1];  mem[pOut32 + 5] := v
  v := mem[pMeta14 + 4]; mem[pOut32 + 6] := v
  v := mem[pMeta0 + 4];  mem[pOut32 + 7] := v
  pA := pOut32 + 8
  v := mem[pRc0D + 6]; mem[pA + 0] := v
  v := mem[pRc1D + 5]; mem[pA + 1] := v
  v := mem[pRc1D + 8]; mem[pA + 2] := v
  v := mem[pRc0D + 5]; mem[pA + 3] := v
  v := mem[pRc0D + 8]; mem[pA + 4] := v
  v := mem[pRc1D + 7]; mem[pA + 5] := v
  v := mem[pRc1D + 6]; mem[pA + 6] := v
  v := mem[pRc0D + 7]; mem[pA + 7] := v
  pIP := pOut32 + 16
  v := mem[pMeta14 + 7];  mem[pIP + 0] := v
  v := mem[pRc1D + 37];   mem[pIP + 1] := v
  v := mem[pMeta14 + 10]; mem[pIP + 2] := v
  v := mem[pRc0D + 37];   mem[pIP + 3] := v
  v := mem[pMeta14 + 9];  mem[pIP + 4] := v
  v := mem[pRc1D + 35];   mem[pIP + 5] := v
  v := mem[pMeta14 + 8];  mem[pIP + 6] := v
  v := mem[pRc0D + 35];   mem[pIP + 7] := v
  pIL := pOut32 + 24
  v := mem[pMeta0 + 7];  mem[pIL + 0] := v
  v := mem[pRc1D + 12];  mem[pIL + 1] := v
  v := mem[pMeta0 + 10]; mem[pIL + 2] := v
  v := mem[pRc0D + 12];  mem[pIL + 3] := v
  v := mem[pMeta0 + 9];  mem[pIL + 4] := v
  v := mem[pRc1D + 10];  mem[pIL + 5] := v
  v := mem[pMeta0 + 8];  mem[pIL + 6] := v
  v := mem[pRc0D + 10];  mem[pIL + 7] := v
  return 0
}

/-- Specification of `lhRunSphChordSkelPackBanks` over four plain `List ℕ` descriptors. -/
def lhRunSphChordSkelPackBanksSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (m0, m14, d0, d1) args =>
    ⨆ (pMeta0 : ℕ) (pMeta14 : ℕ) (pRc0D : ℕ) (pRc1D : ℕ) (pOut32 : ℕ),
      ⌜args = [pMeta0, pMeta14, pRc0D, pRc1D, pOut32] ∧
        m0.length = 12 ∧ m14.length = 11 ∧ d0.length = 38 ∧ d1.length = 38 ∧
        pMeta0 + 12 < 2 ^ w ∧ pMeta14 + 11 < 2 ^ w ∧
        pRc0D + 38 < 2 ^ w ∧ pRc1D + 38 < 2 ^ w ∧
        pOut32 + 32 < 2 ^ w ∧ 40 < 2 ^ w⌝ *
      Assn.list pMeta0 m0 *
      Assn.list pMeta14 m14 *
      Assn.list pRc0D d0 *
      Assn.list pRc1D d1 *
      Assn.free pOut32 32
  post := fun (m0, m14, d0, d1) args ret =>
    ⨆ (pMeta0 : ℕ) (pMeta14 : ℕ) (pRc0D : ℕ) (pRc1D : ℕ) (pOut32 : ℕ),
      ⌜args = [pMeta0, pMeta14, pRc0D, pRc1D, pOut32] ∧ ret = 0⌝ *
      Assn.list pMeta0 m0 *
      Assn.list pMeta14 m14 *
      Assn.list pRc0D d0 *
      Assn.list pRc1D d1 *
      Assn.list pOut32
        [m14.getD 0 0, m0.getD 0 0, m14.getD 3 0, m0.getD 3 0,
         m14.getD 1 0, m0.getD 1 0, m14.getD 4 0, m0.getD 4 0] *
      Assn.list (pOut32 + 8)
        [d0.getD 6 0, d1.getD 5 0, d1.getD 8 0, d0.getD 5 0,
         d0.getD 8 0, d1.getD 7 0, d1.getD 6 0, d0.getD 7 0] *
      Assn.list (pOut32 + 16)
        [m14.getD 7 0, d1.getD 37 0, m14.getD 10 0, d0.getD 37 0,
         m14.getD 9 0, d1.getD 35 0, m14.getD 8 0, d0.getD 35 0] *
      Assn.list (pOut32 + 24)
        [m0.getD 7 0, d1.getD 12 0, m0.getD 10 0, d0.getD 12 0,
         m0.getD 9 0, d1.getD 10 0, m0.getD 8 0, d0.getD 10 0]

/-- Constant cost of `lhRunSphChordSkelPackBanks`. -/
def lhRunSphChordSkelPackBanksCost : ℕ := 700

end

private lemma free32_split4 (p : ℕ) :
    Assn.free p 32 =
      Assn.list p [0, 0, 0, 0, 0, 0, 0, 0] *
      Assn.list (p + 8) [0, 0, 0, 0, 0, 0, 0, 0] *
      Assn.list (p + 16) [0, 0, 0, 0, 0, 0, 0, 0] *
      Assn.list (p + 24) [0, 0, 0, 0, 0, 0, 0, 0] := by
  have h1 : Assn.free p 32 = Assn.free p 8 * Assn.free (p + 8) 24 := by
    rw [show (32 : ℕ) = 8 + 24 from rfl, Assn.free_add']
  have h2 : Assn.free (p + 8) 24 = Assn.free (p + 8) 8 * Assn.free (p + 16) 16 := by
    rw [show (24 : ℕ) = 8 + 16 from rfl, Assn.free_add', Nat.add_assoc]
  have h3 : Assn.free (p + 16) 16 = Assn.free (p + 16) 8 * Assn.free (p + 24) 8 := by
    rw [show (16 : ℕ) = 8 + 8 from rfl, Assn.free_add', Nat.add_assoc]
  rw [h1, h2, h3, ← mul_assoc, ← mul_assoc]
  rfl

private lemma list8_set8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    (((((((([0, 0, 0, 0, 0, 0, 0, 0].set 0 a0).set 1 a1).set 2 a2).set 3 a3).set
      4 a4).set 5 a5).set 6 a6).set 7 a7) = [a0, a1, a2, a3, a4, a5, a6, a7] := rfl

/-- Verification of `lhRunSphChordSkelPackBanks`. -/
public theorem lhRunSphChordSkelPackBanks_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hproc : p.procs[fn]? = some lhRunSphChordSkelPackBanks) :
    Meets w p fn ((lhRunSphChordSkelPackBanksSpec w).withCost fun _ _ =>
      lhRunSphChordSkelPackBanksCost) := by
  sep_enter ⟨m0, m14, d0, d1⟩ with hl0 hl14 hlr0 hlr1 hm0 hm14 hr0 hr1 hout hw40
  dsimp only [lhRunSphChordSkelPackBanksCost] at *
  sep_apply (free32_split4 pOut32)
  iterate 16 sep_step
  rw [list8_set8]
  iterate 17 sep_step
  rw [list8_set8]
  iterate 17 sep_step
  rw [list8_set8]
  iterate 17 sep_step
  rw [list8_set8]
  sep_step

/-! ## 2. Packing Chord Descriptor Arrays (`lhRunSphChordSkelPackChords`) -/

@[expose] public section

/-- Pack the three 8-word chord arrays (`ndsPtrs`, `ndsLens`, `phiLens`) in order
`[W1, W2, W3, W4, S1 0, S1 1, S2 0, S2 1]` at `pOut24 + 0, +8, +16` from `pChDesc`. -/
wram_def lhRunSphChordSkelPackChords (pChDesc, pOut24) {
  v := mem[pChDesc + 5];  mem[pOut24 + 0] := v
  v := mem[pChDesc + 11]; mem[pOut24 + 1] := v
  v := mem[pChDesc + 17]; mem[pOut24 + 2] := v
  v := mem[pChDesc + 23]; mem[pOut24 + 3] := v
  v := mem[pChDesc + 29]; mem[pOut24 + 4] := v
  v := mem[pChDesc + 41]; mem[pOut24 + 5] := v
  v := mem[pChDesc + 35]; mem[pOut24 + 6] := v
  v := mem[pChDesc + 47]; mem[pOut24 + 7] := v
  pNL := pOut24 + 8
  v := mem[pChDesc + 3];  mem[pNL + 0] := v
  v := mem[pChDesc + 9];  mem[pNL + 1] := v
  v := mem[pChDesc + 15]; mem[pNL + 2] := v
  v := mem[pChDesc + 21]; mem[pNL + 3] := v
  v := mem[pChDesc + 27]; mem[pNL + 4] := v
  v := mem[pChDesc + 39]; mem[pNL + 5] := v
  v := mem[pChDesc + 33]; mem[pNL + 6] := v
  v := mem[pChDesc + 45]; mem[pNL + 7] := v
  pPL := pOut24 + 16
  v := mem[pChDesc + 2];  mem[pPL + 0] := v
  v := mem[pChDesc + 8];  mem[pPL + 1] := v
  v := mem[pChDesc + 14]; mem[pPL + 2] := v
  v := mem[pChDesc + 20]; mem[pPL + 3] := v
  v := mem[pChDesc + 26]; mem[pPL + 4] := v
  v := mem[pChDesc + 38]; mem[pPL + 5] := v
  v := mem[pChDesc + 32]; mem[pPL + 6] := v
  v := mem[pChDesc + 44]; mem[pPL + 7] := v
  return 0
}

/-- Specification of `lhRunSphChordSkelPackChords` over a plain 48-word `List ℕ`. -/
def lhRunSphChordSkelPackChordsSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun ch args =>
    ⨆ (pChDesc : ℕ) (pOut24 : ℕ),
      ⌜args = [pChDesc, pOut24] ∧
        ch.length = 48 ∧ pChDesc + 48 < 2 ^ w ∧ pOut24 + 24 < 2 ^ w ∧ 48 < 2 ^ w⌝ *
      Assn.list pChDesc ch *
      Assn.free pOut24 24
  post := fun ch args ret =>
    ⨆ (pChDesc : ℕ) (pOut24 : ℕ),
      ⌜args = [pChDesc, pOut24] ∧ ret = 0⌝ *
      Assn.list pChDesc ch *
      Assn.list pOut24
        [ch.getD 5 0, ch.getD 11 0, ch.getD 17 0, ch.getD 23 0,
         ch.getD 29 0, ch.getD 41 0, ch.getD 35 0, ch.getD 47 0] *
      Assn.list (pOut24 + 8)
        [ch.getD 3 0, ch.getD 9 0, ch.getD 15 0, ch.getD 21 0,
         ch.getD 27 0, ch.getD 39 0, ch.getD 33 0, ch.getD 45 0] *
      Assn.list (pOut24 + 16)
        [ch.getD 2 0, ch.getD 8 0, ch.getD 14 0, ch.getD 20 0,
         ch.getD 26 0, ch.getD 38 0, ch.getD 32 0, ch.getD 44 0]

/-- Constant cost of `lhRunSphChordSkelPackChords`. -/
def lhRunSphChordSkelPackChordsCost : ℕ := 600

end

private lemma free24_split3 (p : ℕ) :
    Assn.free p 24 =
      Assn.list p [0, 0, 0, 0, 0, 0, 0, 0] *
      Assn.list (p + 8) [0, 0, 0, 0, 0, 0, 0, 0] *
      Assn.list (p + 16) [0, 0, 0, 0, 0, 0, 0, 0] := by
  have h1 : Assn.free p 24 = Assn.free p 8 * Assn.free (p + 8) 16 := by
    rw [show (24 : ℕ) = 8 + 16 from rfl, Assn.free_add']
  have h2 : Assn.free (p + 8) 16 = Assn.free (p + 8) 8 * Assn.free (p + 16) 8 := by
    rw [show (16 : ℕ) = 8 + 8 from rfl, Assn.free_add', Nat.add_assoc]
  rw [h1, h2, ← mul_assoc]
  rfl

/-- Verification of `lhRunSphChordSkelPackChords`. -/
public theorem lhRunSphChordSkelPackChords_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hproc : p.procs[fn]? = some lhRunSphChordSkelPackChords) :
    Meets w p fn ((lhRunSphChordSkelPackChordsSpec w).withCost fun _ _ =>
      lhRunSphChordSkelPackChordsCost) := by
  sep_enter ch with hlch hch hout hw48
  dsimp only [lhRunSphChordSkelPackChordsCost] at *
  sep_apply (free24_split3 pOut24)
  iterate 16 sep_step
  rw [list8_set8]
  iterate 17 sep_step
  rw [list8_set8]
  iterate 17 sep_step
  rw [list8_set8]
  sep_step

/-! ## 3. In-Place Left Shift by 80 Words (`lhRunSphChordSkelShift`) -/

@[expose] public section

/-- Shift a `len`-word array left by 80 words in place: `mem[dst + i] := mem[dst + 80 + i]` for
`i = 0 .. len - 1`. -/
wram_def lhRunSphChordSkelShift (dst, len) {
  for i in 0 .. len {
    v := mem[dst + 80 + i]
    mem[dst + i] := v
  }
  return 0
}

/-- Specification of `lhRunSphChordSkelShift`. -/
def lhRunSphChordSkelShiftSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun xs args =>
    ⨆ (dst : ℕ),
      ⌜args = [dst, xs.length] ∧ dst + 80 + xs.length < 2 ^ w ∧ 80 < 2 ^ w⌝ *
      Assn.block dst 80 *
      Assn.list (dst + 80) xs
  post := fun xs args ret =>
    ⨆ (dst : ℕ),
      ⌜args = [dst, xs.length] ∧ ret = 0⌝ *
      Assn.list dst xs *
      Assn.block (dst + xs.length) 80

/-- Cost of `lhRunSphChordSkelShift`: `30 * len + 30`. -/
def lhRunSphChordSkelShiftCost (len : ℕ) : ℕ := 30 * len + 30

end

private lemma list_shift_step (xs blk : List ℕ) {i : ℕ} (hi : i < xs.length) (hblk : blk.length = 80) :
    ∃ blk' : List ℕ, blk'.length = 80 ∧
      (xs.take i ++ blk ++ xs.drop i)[80 + i]'(by
        simp [List.length_take_of_le (Nat.le_of_lt hi), hblk]; wr_omega) = xs[i]'hi ∧
      (xs.take i ++ blk ++ xs.drop i).set i (xs[i]'hi) =
        xs.take (i + 1) ++ blk' ++ xs.drop (i + 1) := by
  cases blk with
  | nil => simp at hblk
  | cons u tl =>
    have htl : tl.length = 79 := by simpa using hblk
    refine ⟨tl ++ [xs[i]'hi], by simp [htl], ?_, ?_⟩
    · have h1 : (xs.take i ++ (u :: tl)).length = 80 + i := by
        simp [List.length_take_of_le (Nat.le_of_lt hi), htl]; wr_omega
      rw [List.getElem_append_right (by wr_omega)]
      simp only [h1, Nat.sub_self, List.getElem_drop, Nat.add_zero]
    · have hlt : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
      rw [List.append_assoc, List.set_append]
      simp only [hlt, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.cons_append, List.set_cons_zero]
      have h1 : xs.take (i + 1) = xs.take i ++ [xs[i]'hi] := List.take_succ_eq_append_getElem hi
      have h2 : xs.drop i = xs[i]'hi :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
      rw [h1, h2]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

private def lhRunSphChordSkelShiftListSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, blk) args =>
    ⨆ (dst : ℕ),
      ⌜args = [dst, xs.length] ∧ blk.length = 80 ∧ dst + 80 + xs.length < 2 ^ w ∧ 80 < 2 ^ w⌝ *
      Assn.list dst blk *
      Assn.list (dst + 80) xs
  post := fun (xs, _) args ret =>
    ⨆ (dst : ℕ),
      ⌜args = [dst, xs.length] ∧ ret = 0⌝ *
      Assn.list dst xs *
      Assn.block (dst + xs.length) 80

private theorem lhRunSphChordSkelShiftList_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hproc : p.procs[fn]? = some lhRunSphChordSkelShift) :
    Meets w p fn ((lhRunSphChordSkelShiftListSpec w).withCost fun x _ =>
      lhRunSphChordSkelShiftCost x.1.length) := by
  sep_enter ⟨xs, blk0⟩ with hblk0 hW hw80
  dsimp only [lhRunSphChordSkelShiftCost] at *
  sep_apply (show Assn.list dst blk0 * Assn.list (dst + 80) xs =
      Assn.list dst (xs.take 0 ++ blk0 ++ xs.drop 0) by
    simp [Assn.list_append, hblk0])
  sep_for (fun i (st : ℕ × List ℕ) =>
    ⟨[dst, xs.length, i, st.1],
     i ≤ xs.length ∧ st.2.length = 80,
     20 * (xs.length - i) + 12,
     [Assn.list dst (xs.take i ++ st.2 ++ xs.drop i)]⟩) with ⟨v0, blk⟩
  · have hi : i < xs.length := by wr_omega
    obtain ⟨blk', hblk', hget, hset⟩ := list_shift_step xs blk hi hinv_1
    have hL : (xs.take i ++ blk ++ xs.drop i).length = 80 + xs.length := by
      simp [List.length_take_of_le (Nat.le_of_lt hi), hinv_1]; wr_omega
    sep_step
    have hvEq : v = xs[i]'hi := by
      rw [hv]
      convert hget using 2
      wr_omega
    subst hvEq
    sep_step
    rw [hset]
    sep_exists (xs[i]'hi, blk')
  · rw [List.take_length, List.drop_length, List.append_nil]
    sep_apply (show Assn.list dst (xs ++ blk) = Assn.list dst xs * Assn.list (dst + xs.length) blk by
      rw [Assn.list_append])
    sep_apply (Assn.list_le_block hinv_1)
    sep_run

/-- Verification of `lhRunSphChordSkelShift`. -/
public theorem lhRunSphChordSkelShift_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hproc : p.procs[fn]? = some lhRunSphChordSkelShift) :
    Meets w p fn ((lhRunSphChordSkelShiftSpec w).withCost fun xs _ =>
      lhRunSphChordSkelShiftCost xs.length) := by
  rcases lhRunSphChordSkelShiftList_meets (w := w) hproc with ⟨body, hbody, htri⟩
  refine ⟨body, hbody, fun xs args => ?_⟩
  refine Tri.mono_pre (Tri.exists_pre fun blk => htri (xs, blk) args) fun ρ => ?_
  dsimp only [Spec.withCost, lhRunSphChordSkelShiftSpec, lhRunSphChordSkelShiftListSpec,
    Assn.block]
  simp only [Assn.mul_iSup, Assn.iSup_mul]
  refine iSup_le fun dst => iSup_le fun blk => ?_
  refine le_trans ?_ (le_iSup_of_le blk (le_iSup_of_le dst le_rfl))
  sep_entail

end MinorDecomp
