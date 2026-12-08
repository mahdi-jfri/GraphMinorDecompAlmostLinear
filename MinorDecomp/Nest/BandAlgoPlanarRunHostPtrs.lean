/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunBase
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Pointer Tables of the Host Peel (`lpRunHostPtrs`)

`lpPeelHost` (call 24) reads the 39 pointers of its tables from three tables in memory: 17 for
the first peel, 10 for the second peel, and 12 for the cells, the top lists and the outputs. The
host of stage (e) keeps its tables in slots of `S` words from a base `b`: slot `k` starts at
`b + k * S`. `lpRunHostPtrs` writes the three pointer tables into slots `0`, `1`, `2`. The two
traces sit in slots `3` and `4`, the work tables of the first peel in slots `5` to `15`, those of
the second peel in slots `16` to `25`, and the count, the holes and the reversal flags in slots
`26`, `27`, `28`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The 17 pointers of the first peel. -/
def lpRunHostPeel1Ptrs (b S pT0 pT1 pT2 pLab : ℕ) : List ℕ :=
  [pT0, pT1, pT2, pLab, b + 3 * S, b + 5 * S, b + 6 * S, b + 7 * S, b + 8 * S, b + 9 * S,
    b + 10 * S, b + 11 * S, b + 12 * S, b + 13 * S, b + 14 * S, b + 4 * S, b + 15 * S]

/-- The 10 pointers of the second peel. -/
def lpRunHostPeel2Ptrs (b S : ℕ) : List ℕ :=
  [b + 16 * S, b + 17 * S, b + 18 * S, b + 19 * S, b + 20 * S, b + 21 * S, b + 22 * S,
    b + 23 * S, b + 24 * S, b + 25 * S]

/-- The 12 pointers of the cells, the top lists and the outputs. -/
def lpRunHostOutPtrs (b S pFA pPF pPO pVF pVO pEF pEO pTop0 pTop1 : ℕ) : List ℕ :=
  [pFA, pPF, pPO, pVF, pVO, pEF, pEO, pTop0, pTop1, b + 26 * S, b + 27 * S, b + 28 * S]

/-- Write the three pointer tables of `lpPeelHost` into slots `0`, `1`, `2`. -/
wram_def lpRunHostPtrs
    (b, S, pT0, pT1, pT2, pLab, pFA, pPF, pPO, pVF, pVO, pEF, pEO, pTop0, pTop1) {
  mem[b + 0] := pT0
  mem[b + 1] := pT1
  mem[b + 2] := pT2
  mem[b + 3] := pLab
  mem[b + 4] := b + 3 * S
  mem[b + 5] := b + 5 * S
  mem[b + 6] := b + 6 * S
  mem[b + 7] := b + 7 * S
  mem[b + 8] := b + 8 * S
  mem[b + 9] := b + 9 * S
  mem[b + 10] := b + 10 * S
  mem[b + 11] := b + 11 * S
  mem[b + 12] := b + 12 * S
  mem[b + 13] := b + 13 * S
  mem[b + 14] := b + 14 * S
  mem[b + 15] := b + 4 * S
  mem[b + 16] := b + 15 * S
  c := b + S
  mem[c + 0] := b + 16 * S
  mem[c + 1] := b + 17 * S
  mem[c + 2] := b + 18 * S
  mem[c + 3] := b + 19 * S
  mem[c + 4] := b + 20 * S
  mem[c + 5] := b + 21 * S
  mem[c + 6] := b + 22 * S
  mem[c + 7] := b + 23 * S
  mem[c + 8] := b + 24 * S
  mem[c + 9] := b + 25 * S
  t := b + 2 * S
  mem[t + 0] := pFA
  mem[t + 1] := pPF
  mem[t + 2] := pPO
  mem[t + 3] := pVF
  mem[t + 4] := pVO
  mem[t + 5] := pEF
  mem[t + 6] := pEO
  mem[t + 7] := pTop0
  mem[t + 8] := pTop1
  mem[t + 9] := b + 26 * S
  mem[t + 10] := b + 27 * S
  mem[t + 11] := b + 28 * S
  return 0
}

/-- Spec of `lpRunHostPtrs`: the input is the slot size `S`. -/
def lpRunHostPtrsSpec (w : ℕ) : Spec ℕ where
  pre := fun S args =>
    ⨆ (b : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pFA : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pTop0 : ℕ) (pTop1 : ℕ),
      ⌜args = [b, S, pT0, pT1, pT2, pLab, pFA, pPF, pPO, pVF, pVO, pEF, pEO, pTop0, pTop1] ∧
        17 ≤ S ∧ b + 29 * S < 2 ^ w ∧ pT0 < 2 ^ w ∧ pT1 < 2 ^ w ∧ pT2 < 2 ^ w ∧
        pLab < 2 ^ w ∧ pFA < 2 ^ w ∧ pPF < 2 ^ w ∧ pPO < 2 ^ w ∧ pVF < 2 ^ w ∧
        pVO < 2 ^ w ∧ pEF < 2 ^ w ∧ pEO < 2 ^ w ∧ pTop0 < 2 ^ w ∧ pTop1 < 2 ^ w⌝ *
      Assn.free b 17 * Assn.free (b + S) 10 * Assn.free (b + 2 * S) 12
  post := fun S args ret =>
    ⨆ (b : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pFA : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pTop0 : ℕ) (pTop1 : ℕ),
      ⌜args = [b, S, pT0, pT1, pT2, pLab, pFA, pPF, pPO, pVF, pVO, pEF, pEO, pTop0, pTop1] ∧
        ret = 0⌝ *
      Assn.list b (lpRunHostPeel1Ptrs b S pT0 pT1 pT2 pLab) *
      Assn.list (b + S) (lpRunHostPeel2Ptrs b S) *
      Assn.list (b + 2 * S) (lpRunHostOutPtrs b S pFA pPF pPO pVF pVO pEF pEO pTop0 pTop1)

/-- Time of `lpRunHostPtrs`. -/
def lpRunHostPtrsCost : ℕ := 500

end

private theorem lpRunHostPt_join3 (p : ℕ) (a b c : List ℕ) (ha : a.length = 6)
    (hb : b.length = 6) :
    Assn.list p a * Assn.list (p + 6) b * Assn.list (p + 12) c = Assn.list p (a ++ b ++ c) := by
  rw [show p + 6 = p + a.length by wr_omega, ← Assn.list_append,
    show p + 12 = p + (a ++ b).length by simp [ha, hb], ← Assn.list_append]

private theorem lpRunHostPt_join2 (p : ℕ) (a b : List ℕ) (ha : a.length = 6) :
    Assn.list p a * Assn.list (p + 6) b = Assn.list p (a ++ b) := by
  rw [show p + 6 = p + a.length by wr_omega, ← Assn.list_append]

private theorem lpRunHostPt_free17 (p : ℕ) :
    Assn.free p 17 = Assn.list p [0, 0, 0, 0, 0, 0] * Assn.list (p + 6) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 12) [0, 0, 0, 0, 0] := by
  rw [lpRunHostPt_join3 p _ _ _ rfl rfl]; rfl

private theorem lpRunHostPt_free10 (p : ℕ) :
    Assn.free p 10 = Assn.list p [0, 0, 0, 0, 0, 0] * Assn.list (p + 6) [0, 0, 0, 0] := by
  rw [lpRunHostPt_join2 p _ _ rfl]; rfl

private theorem lpRunHostPt_free12 (p : ℕ) :
    Assn.free p 12 = Assn.list p [0, 0, 0, 0, 0, 0] * Assn.list (p + 6) [0, 0, 0, 0, 0, 0] := by
  rw [lpRunHostPt_join2 p _ _ rfl]; rfl

set_option maxHeartbeats 2000000 in
public theorem lpRunHostPtrs_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpRunHostPtrs) :
    Meets w p fn ((lpRunHostPtrsSpec w).withCost fun _ _ => lpRunHostPtrsCost) := by
  sep_enter S with hS hb h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  dsimp only [lpRunHostPtrsCost]
  sep_apply (lpRunHostPt_free17 b)
  sep_apply (lpRunHostPt_free10 (b + S))
  sep_apply (lpRunHostPt_free12 (b + 2 * S))
  iterate 17 sep_step
  sep_step
  iterate 10 sep_step
  sep_step
  iterate 12 sep_step
  sep_apply (lpRunHostPt_join3 b _ _ _ rfl rfl)
  sep_apply (lpRunHostPt_join2 (b + S) _ _ rfl)
  sep_apply (lpRunHostPt_join2 (b + 2 * S) _ _ (by simp))
  sep_run
  subst ht
  simp only [lpRunHostOutPtrs, Nat.add_sub_cancel_left, Nat.add_sub_add_left]
  rfl

end MinorDecomp
