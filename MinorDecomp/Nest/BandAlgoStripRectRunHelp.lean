/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoCropMath
public import MinorDecomp.Nest.BandAlgoLayersMain
public import MinorDecomp.Nest.BandAlgoRectCutMath
public import MinorDecomp.Wall.PeelSide
public import WordRAM.Module
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Small helpers for the rectangle of a strip

The program `bandStripRect` needs the number of marked entries of a mask (the number of vertices
and of edges of the strip society). Here is the procedure `bandRectCountNz` that counts them, and
a few facts about lists that the proofs of the parts of `bandStripRect` use: the offsets of a list
of lists with an empty list in front, the last offset, and the alignment of a cycle by a side
mask.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

@[expose] public section

/-- Count the nonzero entries among the first `n` entries of the mask at `pM`. -/
wram_def bandRectCountNz (pM, n) {
  c := 0
  for i in 0 .. n {
    v := mem[pM + i]
    if v == 0 {
      nop := 0
    } else {
      c := c + 1
    }
  }
  return c
}

/-- **The spec of `bandRectCountNz`.** It returns the number of places below `n` where the mask is
not zero, which is the length of `ascCompactList n M`. -/
def bandRectCountNzSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (M, n) args =>
    ⨆ (pM : ℕ), ⌜args = [pM, n] ∧ n ≤ M.length ∧ pM + M.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pM M
  post := fun (M, n) args ret =>
    ⨆ (pM : ℕ), ⌜args = [pM, n] ∧ ret = (ascCompactList n M).length⌝ * Assn.list pM M

end

public section

/-- One more place of the mask adds one to the count when the mask is not zero there. -/
theorem bandRect_ascCompactList_succ (M : List ℕ) (i : ℕ) :
    (ascCompactList (i + 1) M).length =
      (ascCompactList i M).length + if M.getD i 0 = 0 then 0 else 1 := by
  simp only [ascCompactList, List.range_succ, List.filter_append, List.length_append]
  by_cases h : M.getD i 0 = 0
  · simp only [List.filter_singleton, h, bne_self_eq_false, Bool.cond_false, List.length_nil,
      ↓reduceIte]
  · have hb : (M.getD i 0 != 0) = true := bne_iff_ne.mpr h
    simp only [List.filter_singleton, hb, h, Bool.cond_true, List.length_singleton, ↓reduceIte]

/-- The count of the first `i` places is at most `i`. -/
theorem bandRect_ascCompactList_length_le (M : List ℕ) (i : ℕ) :
    (ascCompactList i M).length ≤ i := by
  simpa [ascCompactList] using List.length_filter_le (fun j => M.getD j 0 != 0) (List.range i)

end

set_option maxHeartbeats 400000 in
public theorem bandRectCountNz_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some bandRectCountNz) :
    Meets w p fn ((bandRectCountNzSpec w).withCost fun x _ => 40 * x.2 + 20) := by
  sep_enter x with hn hpM hw
  rcases x with ⟨M, n⟩
  dsimp only at *
  sep_step
  sep_for (fun i (st : ℕ × ℕ) => ⟨[pM, n, (ascCompactList i M).length, i, st.1, st.2], i ≤ n,
    20 * (n - i) + 5, [Assn.list pM M]⟩) with ⟨v0, nop0⟩
  · have hi : i < M.length := by wr_omega
    have hle := bandRect_ascCompactList_length_le M i
    have hstep := bandRect_ascCompactList_succ M i
    rw [List.getD_eq_getElem _ _ hi] at hstep
    sep_step
    sep_step
    · rw [ite_eq_left hcond] at hstep
      sep_run
    · rw [ite_eq_right hcond] at hstep
      sep_run
  · sep_run

public section

/-- A block of free words in slots of `S` words: the slot at `b + k * S`, and the rest. -/
theorem bandRect_free_slots (b S k n : ℕ) :
    Assn.free (b + k * S) ((n + 1) * S) =
      Assn.free (b + k * S) S * Assn.free (b + (k + 1) * S) (n * S) := by
  rw [Nat.succ_mul, Nat.add_comm (n * S) S, Assn.free_add']
  congr 2
  ring

/-- A block of free words in slots of `S` words: two slots at `b + k * S`, and the rest. -/
theorem bandRect_free_slots2 (b S k n : ℕ) :
    Assn.free (b + k * S) ((n + 2) * S) =
      Assn.free (b + k * S) (2 * S) * Assn.free (b + (k + 2) * S) (n * S) := by
  rw [Nat.add_mul, Nat.add_comm (n * S) (2 * S), Assn.free_add']
  congr 2
  ring

/-- The first `a` words of a block of `S` free words, and the rest. -/
theorem bandRect_free_take (p S a : ℕ) (h : a ≤ S) :
    Assn.free p S = Assn.free p a * Assn.free (p + a) (S - a) := by
  rw [← Assn.free_add']
  congr 1
  wr_omega

/-- The offsets of a list of lists with an empty list in front are `0` and then the offsets of
the list. -/
theorem bandRect_csrListOffs_nil_cons (L : List (List ℕ)) :
    csrListOffs ([] :: L) = 0 :: csrListOffs L := by
  apply List.ext_getElem (by simp [csrListOffs])
  intro i h1 h2
  cases i with
  | zero => simp [csrListOffs]
  | succ i => simp [csrListOffs, List.take_succ_cons]

/-- The last offset of a list of lists is the length of the whole list. -/
theorem bandRect_csrListOffs_getD_length (L : List (List ℕ)) :
    (csrListOffs L).getD L.length 0 = L.flatten.length := by
  rw [List.getD_eq_getElem _ _ (by simp [csrListOffs])]
  simp only [csrListOffs, List.getElem_ofFn, List.take_length]

/-- The offsets of a list of lists have one more entry than the list. -/
theorem bandRect_csrListOffs_length (L : List (List ℕ)) :
    (csrListOffs L).length = L.length + 1 := by
  simp [csrListOffs]

/-- **The alignment by a side mask is the alignment by the side.** When the mask is `1` exactly on
the flags on the side of `f_side`, turning the cycle by the mask is turning it to that side. -/
theorem bandRect_alignCycleBySideDet_eq {M : Map} {C : List (Fin M.F)} {f_side : Fin M.F}
    {side : List ℕ} (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.SameFaceSide C f_side z) :
    alignCycleBySideDet M C side = M.alignCycleToSide C f_side := by
  unfold alignCycleBySideDet Map.alignCycleToSide
  apply List.map_congr_left
  intro c _
  by_cases hc : M.SameFaceSide C f_side c
  · rw [ite_eq_left ((hside c).mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc ((hside c).mp h)), ite_eq_right hc]

end

end MinorDecomp
