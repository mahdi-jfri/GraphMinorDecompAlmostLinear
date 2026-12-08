/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoCropMain
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The outer flag of the rectangle of a strip: `bandStripRectCutPick`

The last step of the cut phase of `bandStripRect` finds the outer flag of the rectangle. It reads
the first word `c` of the turned boundary `C`, then the word `T[c]` of the gluing table `T`, finds
the place of that word among the kept flags `K` (`cropFindIdx`), and writes it at `q`.

The spec holds for any three lists. So its proof never looks inside the tables of the cut, and
the cut phase only calls it.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Write at `q` the place of the word `T[C[0]]` among the `n` words of `K`. The lists `C`, `T`
and `K` are at `pC`, `pT` and `pK`. -/
wram_def bandStripRectCutPick (find : ℕ) (pC, pT, pK, n, q) {
  c := mem[pC]
  t := mem[pT + c]
  k := find(pK, n, t)
  mem[q] := k
  return 0
}

/-- The cost of `bandStripRectCutPick`: linear in the length of `K`. -/
def bandStripRectCutPickCost (n : ℕ) : ℕ := 120 * n + 100

/-- **The spec of `bandStripRectCutPick`**, for lists `C`, `T` and `K`: the first word of `C` is a
place in `T`, and that word of `T` fits in a word. The post writes the place of that word among
`K` in the free word at `q`. -/
def bandStripRectCutPickSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (C, T, K) args =>
    ⨆ (pC : ℕ) (pT : ℕ) (pK : ℕ) (q : ℕ),
      ⌜args = [pC, pT, pK, K.length, q] ∧ 0 < C.length ∧ C.getD 0 0 < T.length ∧
        T.getD (C.getD 0 0) 0 < 2 ^ w ∧ pC + C.length < 2 ^ w ∧ pT + T.length < 2 ^ w ∧
        pK + K.length < 2 ^ w ∧ q + 1 < 2 ^ w⌝ *
      Assn.list pC C * Assn.list pT T * Assn.list pK K * Assn.free q 1
  post := fun (C, T, K) args ret =>
    ⨆ (pC : ℕ) (pT : ℕ) (pK : ℕ) (q : ℕ),
      ⌜args = [pC, pT, pK, K.length, q] ∧ ret = 0⌝ *
      Assn.list pC C * Assn.list pT T * Assn.list pK K *
      Assn.list q [K.idxOf (T.getD (C.getD 0 0) 0)]

end

public theorem bandStripRectCutPick_meets {w : ℕ} {p : Program} {fn find : ℕ}
    (hproc : p.procs[fn]? = some (bandStripRectCutPick find))
    (hFd : Meets w p find ((cropFindIdxSpec w).withCost fun x _ =>
      cropFindIdxCost x.1.length)) :
    Meets w p fn ((bandStripRectCutPickSpec w).withCost fun x _ =>
      bandStripRectCutPickCost x.2.2.length) := by
  sep_enter ⟨C, T, K⟩ with hC hCT hTw hpC hpT hpK hq
  dsimp only [bandStripRectCutPickCost, cropFindIdxCost]
  rw [List.getD_eq_getElem _ _ hC] at hCT hTw
  rw [List.getD_eq_getElem _ _ hCT] at hTw
  sep_step
  sep_step
  sep_step from (K, T[C[0]])
  have e : K.idxOf (T.getD (C.getD 0 0) 0) = k := by
    rw [hk, List.getD_eq_getElem _ _ hC, List.getD_eq_getElem _ _ hCT]
  dsimp only [cropFindIdxCost]
  sep_step
  sep_run

end MinorDecomp
