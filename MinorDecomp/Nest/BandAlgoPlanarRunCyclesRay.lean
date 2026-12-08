/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesFetch
public import MinorDecomp.Nest.BandAlgoCropProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# A Radial path and its Last Contact with a Cycle (`lpRunCyclesRay`)

At each level stage (d) uses four radial paths of the cylinder. `lpRunCyclesRay` copies the vertices
and the edges of one radial path out of the cylinder words (two calls of `lpRunCyclesFetch`) and
finds the last vertex of the radial path that the mask of the cycle marks (`cropLastInMask`). It
returns the place of that vertex on the radial path.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Copy the parts `jV` and `jE` of the cylinder words to `pV` and `pE`, and return the last
place of the list at `pV` that the mask at `pMask` marks. -/
wram_def lpRunCyclesRay (fetchP lastP : ℕ) (pCyl, jV, jE, pV, pE, pMask) {
  lv := fetchP(pCyl, jV, pV)
  le := fetchP(pCyl, jE, pE)
  c := lastP(pMask, pV, lv)
  return c
}

/-- Input of `lpRunCyclesRay`: the parts of the cylinder words, the two part numbers, the mask,
and the room for each list. -/
structure LpRunCycRayIn where
  ls : List (List ℕ)
  jV : ℕ
  jE : ℕ
  mask : List ℕ
  cap : ℕ

/-- Spec of `lpRunCyclesRay`. -/
def lpRunCyclesRaySpec (w : ℕ) : Spec LpRunCycRayIn where
  pre := fun x args =>
    ⨆ (pCyl : ℕ) (pV : ℕ) (pE : ℕ) (pMask : ℕ),
      ⌜args = [pCyl, x.jV, x.jE, pV, pE, pMask] ∧ x.jV < x.ls.length ∧ x.jE < x.ls.length ∧
        (∀ v ∈ x.ls.getD x.jV [], v < x.mask.length) ∧
        (x.ls.getD x.jV []).length ≤ x.cap ∧ (x.ls.getD x.jE []).length ≤ x.cap ∧
        pCyl + (encParts x.ls).length < 2 ^ w ∧ pV + x.cap < 2 ^ w ∧ pE + x.cap < 2 ^ w ∧
        pMask + x.mask.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pCyl (encParts x.ls) * Assn.free pV x.cap * Assn.free pE x.cap *
      Assn.list pMask x.mask
  post := fun x args ret =>
    ⨆ (pCyl : ℕ) (pV : ℕ) (pE : ℕ) (pMask : ℕ),
      ⌜args = [pCyl, x.jV, x.jE, pV, pE, pMask] ∧
        ret = lastIdxInMask x.mask (x.ls.getD x.jV [])⌝ *
      Assn.list pCyl (encParts x.ls) * Assn.list pV (x.ls.getD x.jV []) *
      Assn.list pE (x.ls.getD x.jE []) * Assn.list pMask x.mask

/-- Time of `lpRunCyclesRay`. -/
def lpRunCyclesRayCost (cap : ℕ) : ℕ := 210 * cap + 200

end

public theorem lpRunCyclesRay_meets {w : ℕ} {p : Program} {fn fetchP lastP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesRay fetchP lastP))
    (hf : Meets w p fetchP ((lpRunCyclesFetchSpec w).withCost fun x _ =>
      lpRunCyclesFetchCost (x.1.getD x.2 []).length))
    (hl : Meets w p lastP ((cropLastInMaskSpec w).withCost fun x _ =>
      cropLastInMaskCost x.2.length)) :
    Meets w p fn ((lpRunCyclesRaySpec w).withCost fun x _ => lpRunCyclesRayCost x.cap) := by
  sep_enter x with hjV hjE hvm hcV hcE hpC hpV hpE hpM hw
  dsimp only [lpRunCyclesRayCost, lpRunCyclesFetchCost, cropLastInMaskCost] at *
  sep_apply (lp_free_split (h := pV) (k := (x.ls.getD x.jV []).length) (n := x.cap) hcV)
  sep_apply (lp_free_split (h := pE) (k := (x.ls.getD x.jE []).length) (n := x.cap) hcE)
  sep_step from (x.ls, x.jV)
  sep_step from (x.ls, x.jE)
  sep_step from (x.mask, x.ls.getD x.jV [])
  sep_run
