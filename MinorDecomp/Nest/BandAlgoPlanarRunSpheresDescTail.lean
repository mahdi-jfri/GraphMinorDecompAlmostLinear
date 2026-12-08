/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresSpec
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Last 17 Words of the Descriptor of Stage (e) (`lpRunSpheresDescTail`)

The descriptor of stage (e) ends with the pointers of the words of the host and of the outputs of
the band, then seven numbers: the length of the words of the host, the two holes, the two
reversal flags (both `0`), and the numbers of gap radial paths of both openings. The outputs of the
band lie in a block at `q` (`lpRunBandOff`): the scratch words of the out masks, `Vout`, `Eout`, the
work masks, the cuts and joins of both openings, the selector, and the entry arrays.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The start of the cuts of opening `0` in the block of the band outputs at `q`. -/
def lpRunBandCut0 (q n m : ℕ) : ℕ := q + 2 + 5 * m + 8 * n

/-- The last 17 words of the descriptor. -/
def lpRunSphTailWords (bh S q n m nI g0 g1 hl h0 h1 : ℕ) : List ℕ :=
  let c0 := lpRunBandCut0 q n m
  [bh + 29 * S, q + 2 + 4 * m + n, q + 2 + 4 * m + 2 * n, c0, c0 + 2 * g0, c0 + g0,
    c0 + 2 * g0 + g1, c0 + 2 * g0 + 2 * g1 + nI, c0 + 3 * g0 + 2 * g1 + nI, c0 + 2 * g0 + 2 * g1,
    hl, h0, h1, 0, 0, g0, g1]

/-- Write the last 17 words of the descriptor at `pd`. -/
wram_def lpRunSpheresDescTail (pd, bh, S, q, n, m, nI, g0, g1, hl) {
  h0 := mem[bh + 27 * S]
  h1 := mem[bh + 27 * S + 1]
  c0 := q + 2 + 5 * m + 8 * n
  mem[pd + 0] := bh + 29 * S
  mem[pd + 1] := q + 2 + 4 * m + n
  mem[pd + 2] := q + 2 + 4 * m + 2 * n
  mem[pd + 3] := c0
  mem[pd + 4] := c0 + 2 * g0
  mem[pd + 5] := c0 + g0
  mem[pd + 6] := c0 + 2 * g0 + g1
  mem[pd + 7] := c0 + 2 * g0 + 2 * g1 + nI
  mem[pd + 8] := c0 + 3 * g0 + 2 * g1 + nI
  mem[pd + 9] := c0 + 2 * g0 + 2 * g1
  mem[pd + 10] := hl
  mem[pd + 11] := h0
  mem[pd + 12] := h1
  mem[pd + 13] := 0
  mem[pd + 14] := 0
  mem[pd + 15] := g0
  mem[pd + 16] := g1
  return 0
}

/-- Spec of `lpRunSpheresDescTail`: the input is the two holes. -/
def lpRunSpheresDescTailSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (h0, h1) args =>
    ⨆ (pd : ℕ) (bh : ℕ) (S : ℕ) (q : ℕ) (n : ℕ) (m : ℕ) (nI : ℕ) (g0 : ℕ) (g1 : ℕ) (hl : ℕ),
      ⌜args = [pd, bh, S, q, n, m, nI, g0, g1, hl] ∧ bh + 29 * S < 2 ^ w ∧
        q + lpRunBandSpace n m nI g0 g1 < 2 ^ w ∧ pd + 17 < 2 ^ w ∧ 40 < 2 ^ w⌝ *
      Assn.list (bh + 27 * S) [h0, h1] * Assn.free pd 17
  post := fun (h0, h1) args ret =>
    ⨆ (pd : ℕ) (bh : ℕ) (S : ℕ) (q : ℕ) (n : ℕ) (m : ℕ) (nI : ℕ) (g0 : ℕ) (g1 : ℕ) (hl : ℕ),
      ⌜args = [pd, bh, S, q, n, m, nI, g0, g1, hl] ∧ ret = 0⌝ *
      Assn.list (bh + 27 * S) [h0, h1] *
      Assn.list pd (lpRunSphTailWords bh S q n m nI g0 g1 hl h0 h1)

/-- Time of `lpRunSpheresDescTail`. -/
def lpRunSpheresDescTailCost : ℕ := 200

end

/-- Three lists of at most six words, one after the other. -/
private theorem lpRunTail_join (p : ℕ) (a b c : List ℕ) (ha : a.length = 6)
    (hb : b.length = 6) :
    Assn.list p a * Assn.list (p + 6) b * Assn.list (p + 12) c = Assn.list p (a ++ b ++ c) := by
  rw [show p + 6 = p + a.length by wr_omega, ← Assn.list_append,
    show p + 12 = p + (a ++ b).length by simp [ha, hb], ← Assn.list_append]

private theorem lpRunTail_free17 (p : ℕ) :
    Assn.free p 17 = Assn.list p [0, 0, 0, 0, 0, 0] * Assn.list (p + 6) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 12) [0, 0, 0, 0, 0] := by
  rw [lpRunTail_join p _ _ _ rfl rfl]; rfl

set_option maxHeartbeats 1000000 in
public theorem lpRunSpheresDescTail_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpRunSpheresDescTail) :
    Meets w p fn ((lpRunSpheresDescTailSpec w).withCost fun _ _ => lpRunSpheresDescTailCost) := by
  sep_enter ⟨h0, h1⟩ with hb hq hpd hw
  dsimp only [lpRunSpheresDescTailCost]
  unfold lpRunBandSpace at hq
  sep_apply (lpRunTail_free17 pd)
  iterate 3 sep_step
  iterate 17 sep_step
  sep_apply (lpRunTail_join pd _ _ _ (by simp) (by simp))
  sep_run
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hh0_1 hh1_1
  subst hh0_1 hh1_1 hc0
  rfl

end MinorDecomp
