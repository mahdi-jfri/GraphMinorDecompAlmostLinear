/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesFetch
public import MinorDecomp.Nest.BandAlgoGlueAlign
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Cycle of a Level and its Mask (`lpRunCyclesRing`)

At level `i` stage (d) uses cycle `g + 1 + i` of the cylinder. `lpRunCyclesRing` copies its
vertices and edges out of the cylinder words (two calls of `lpRunCyclesFetch`) and writes the
mask of its vertices in a zero list of length `gn` (`lcSetSlice` with value `1`). The mask is
`markListMask gn` of the vertices (`lcSetFold_markListMask`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Copy the parts `jV` and `jE` of the cylinder words to `pRV` and `pRE`, and write the mask of
the list at `pRV` at `pMask`. Return the length of that list. -/
wram_def lpRunCyclesRing (fetchP setP : ℕ) (pCyl, jV, jE, pRV, pRE, pMask, gn) {
  lv := fetchP(pCyl, jV, pRV)
  le := fetchP(pCyl, jE, pRE)
  r := setP(pRV, 0, lv, pMask, gn, 1)
  return lv
}

/-- Input of `lpRunCyclesRing`: the parts of the cylinder words, the two part numbers, the
length of the mask, and the room for each list. -/
structure LpRunCycRingIn where
  ls : List (List ℕ)
  jV : ℕ
  jE : ℕ
  gn : ℕ
  cap : ℕ

/-- Spec of `lpRunCyclesRing`. -/
def lpRunCyclesRingSpec (w : ℕ) : Spec LpRunCycRingIn where
  pre := fun x args =>
    ⨆ (pCyl : ℕ) (pRV : ℕ) (pRE : ℕ) (pMask : ℕ),
      ⌜args = [pCyl, x.jV, x.jE, pRV, pRE, pMask, x.gn] ∧ x.jV < x.ls.length ∧
        x.jE < x.ls.length ∧
        (x.ls.getD x.jV []).length ≤ x.cap ∧ (x.ls.getD x.jE []).length ≤ x.cap ∧
        pCyl + (encParts x.ls).length < 2 ^ w ∧ pRV + x.cap < 2 ^ w ∧ pRE + x.cap < 2 ^ w ∧
        pMask + x.gn < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pCyl (encParts x.ls) * Assn.free pRV x.cap * Assn.free pRE x.cap *
      Assn.free pMask x.gn
  post := fun x args ret =>
    ⨆ (pCyl : ℕ) (pRV : ℕ) (pRE : ℕ) (pMask : ℕ),
      ⌜args = [pCyl, x.jV, x.jE, pRV, pRE, pMask, x.gn] ∧
        ret = (x.ls.getD x.jV []).length⌝ *
      Assn.list pCyl (encParts x.ls) * Assn.list pRV (x.ls.getD x.jV []) *
      Assn.list pRE (x.ls.getD x.jE []) * Assn.list pMask (markListMask x.gn (x.ls.getD x.jV []))

/-- Time of `lpRunCyclesRing`. -/
def lpRunCyclesRingCost (cap : ℕ) : ℕ := 150 * cap + 200

end

public theorem lpRunCyclesRing_meets {w : ℕ} {p : Program} {fn fetchP setP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesRing fetchP setP))
    (hf : Meets w p fetchP ((lpRunCyclesFetchSpec w).withCost fun x _ =>
      lpRunCyclesFetchCost (x.1.getD x.2 []).length))
    (hs : Meets w p setP ((lcSetSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30)) :
    Meets w p fn ((lpRunCyclesRingSpec w).withCost fun x _ => lpRunCyclesRingCost x.cap) := by
  sep_enter x with hjV hjE hcV hcE hpC hpV hpE hpM hw
  dsimp only [lpRunCyclesRingCost, lpRunCyclesFetchCost] at *
  sep_apply (lp_free_split (h := pRV) (k := (x.ls.getD x.jV []).length) (n := x.cap) hcV)
  sep_apply (lp_free_split (h := pRE) (k := (x.ls.getD x.jE []).length) (n := x.cap) hcE)
  sep_apply (show Assn.free pMask x.gn = Assn.list pMask (List.replicate x.gn 0) by
    simp [Assn.free])
  sep_step from (x.ls, x.jV)
  sep_step from (x.ls, x.jE)
  sep_step from (x.ls.getD x.jV [], 0, (x.ls.getD x.jV []).length, List.replicate x.gn 0, 1)
  rw [List.drop_zero, List.take_length, lcSetFold_markListMask]
  sep_run
