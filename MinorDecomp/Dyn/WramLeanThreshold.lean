module

public import MinorDecomp.Lean.Contract
public import MinorDecomp.Dyn.LeanRefineDyn
public import WordRAM.Std.Array

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Base-2 Logarithm `dynLog2`

Defines `dynLog2`, which computes `Nat.log 2 x` in `O(Nat.log 2 x + 1)` time, and proves it
correct (`dynLog2_meets`). The parameter calculators of `dynInit` (`WramDynInitCalc.lean`) use it.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp
open scoped Classical

section LeanThreshMath

end LeanThreshMath

section WramLeanThresh

/-- Computes `Nat.log 2 x` in `O(Nat.log 2 x + 1)` time. -/
wram_def dynLog2 (x) {
  res := 0
  cur := x
  while 1 < cur {
    cur := cur / 2
    res := res + 1
  }
  return res
}

def dynLog2Spec (ws : ℕ) : Spec ℕ where
  pre := fun x args =>
    ⌜args = [x] ∧ x + 16 < 2 ^ ws⌝
  post := fun x args r =>
    ⌜args = [x] ∧ r = Nat.log 2 x⌝

theorem dynLog2_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dynLog2) :
    Meets ws prog f ((dynLog2Spec ws).withCost fun x _ => 35 * Nat.log 2 x + 25) := by
  sep_enter x with hx_ws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  sep_step -- res := 0
  sep_step -- cur := x
  sep_while (fun st : ℕ × ℕ =>
    (⟨[x, st.1, st.2],
      st.1 + Nat.log 2 st.2 = Nat.log 2 x ∧ st.2 ≤ x,
      35 * Nat.log 2 st.2 + 12, []⟩ : SInv))
    (fun st => Nat.log 2 st.2)
    from (0, x) with ⟨res, cur⟩
  · have hcur_ge2 : 2 ≤ cur := by wr_omega
    have hlog_step : Nat.log 2 cur = Nat.log 2 (cur / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by decide : 1 < 2) hcur_ge2
    have hres_le : res + 1 ≤ Nat.log 2 x := by wr_omega
    have hlogx_le : Nat.log 2 x ≤ x := Nat.log_le_self 2 x
    have hres1_ws : res + 1 < 2 ^ ws := by wr_omega
    have hdiv_le : cur / 2 ≤ cur := Nat.div_le_self cur 2
    sep_step -- cur := cur / 2
    sep_step -- res := res + 1
  · have hcur_le1 : cur ≤ 1 := by wr_omega
    have hlog0 : Nat.log 2 cur = 0 := by
      rcases (show cur = 0 ∨ cur = 1 by wr_omega) with rfl | rfl <;> simp
    have hres_eq : res = Nat.log 2 x := by wr_omega
    subst hres_eq
    sep_step -- return res

end WramLeanThresh

end MinorDecomp.Dyn
