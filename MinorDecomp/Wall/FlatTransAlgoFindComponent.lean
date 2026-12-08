module

public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Finding a component with independent attachment columns

In the consecutive-column case of the maximal-forest proof of GSW Theorem 6.3
(arXiv:2504.02532v1, Section 6.1), two attachment columns are independent when
their indices differ by more than one. A component with lowest column `l` and
highest column `h` has such a pair exactly when `l + 1 < h`. This file scans
the component tables for that condition. Component indices are `0, …, c - 1`, matching `Wram.compOff`.
A failed scan returns `c`, outside that range.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Find the first component with independent extreme attachment columns. -/
wram_def flatFindWideComponent (lp, hp, count) {
  for i in 0 .. count {
    low := mem[lp + i]
    high := mem[hp + i]
    if low + 1 < high { return i }
    low := 0
    high := 0
  }
  return count
}

/-- A result below the table length is the first component whose extreme columns
are independent. Returning the table length certifies that no component has
that property. Both component tables are preserved. -/
def flatFindWideComponentSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (low, high) args => ⨆ (lp : ℕ) (hp : ℕ),
    ⌜args = [lp, hp, low.length] ∧ high.length = low.length ∧
      (∀ x ∈ low, x + 1 < 2 ^ w) ∧ 1 < 2 ^ w⌝ *
    Assn.list lp low * Assn.list hp high
  post := fun (low, high) args v => ⨆ (lp : ℕ) (hp : ℕ),
    ⌜args = [lp, hp, low.length] ∧ v ≤ low.length ∧
      (v < low.length → low.getD v 0 + 1 < high.getD v 0) ∧
      (∀ j < v, high.getD j 0 ≤ low.getD j 0 + 1)⌝ *
    Assn.list lp low * Assn.list hp high

/-- Scanning the component tables takes at most `40 * low.length + 30` steps. -/
theorem flatFindWideComponent_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some flatFindWideComponent) :
    Meets w p f ((flatFindWideComponentSpec w).withCost fun x _ => 40 * x.1.length + 30) := by
  sep_enter ⟨low, high⟩ with hlen hfit hw
  sep_for fun i => ⟨[lp, hp, low.length, i, 0, 0],
    i ≤ low.length ∧ (∀ j < i, high.getD j 0 ≤ low.getD j 0 + 1),
    30 * (low.length - i) + 10, [Assn.list lp low, Assn.list hp high]⟩
  · have hhigh : i < high.length := by wr_omega
    have hlowget := List.getD_eq_getElem low 0 hhi
    have hhighget := List.getD_eq_getElem high 0 hhigh
    have hsmall : low[i]'hhi + 1 < 2 ^ w := hfit _ (List.getElem_mem hhi)
    sep_run
    intro j hji
    rcases Nat.lt_or_ge j i with hlt | hge
    · exact hinv_1 j hlt
    · have heq : j = i := by wr_omega
      rw [heq, hlowget, hhighget]
      exact hcond
  · sep_run

/-- The component-table scan is deterministic. -/
theorem flatFindWideComponent_noRand : flatFindWideComponent.NoRand := by
  simp [flatFindWideComponent, forRange, forUp, Stmt.NoRand]

end

end MinorDecomp.Wall
