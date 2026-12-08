module

public import MinorDecomp.Lean.HGraphStore
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Headroom for repeated local contractions in Lemma 11.4

A contraction adds one edge identifier and at most `r` incidence slots. A
local copy with at most `m+1` initial edges therefore reserves `2(m+1)` edge
identifiers and `1+2r(m+1)` incidence slots. The bounds below pay for at most
`m+1` contractions and keep the allocated space linear in the local graph size
up to its rank factor. The incidence capacity is computed at run time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Reserving both kinds of slots keeps the local store space linear in
`(r+1)(m+1)`, including rank zero. -/
theorem connChipCopy_space_le {v r m : ℕ} (hv : v ≤ r * m) :
    hgSpace v (2 * (m + 1)) (1 + 2 * r * (m + 1)) ≤ 50 * (r + 1) * (m + 1) := by
  have h1 : 1 ≤ (r + 1) * (m + 1) := Nat.mul_pos (by wr_omega) (by wr_omega)
  have h2 : r * (m + 1) ≤ (r + 1) * (m + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h3 : m + 1 ≤ (r + 1) * (m + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have h4 : r * m ≤ r * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  unfold hgSpace
  wr_nlinarith only [hv, h1, h2, h3, h4]

/-- Compute the reserved incidence capacity from the rank bound and edge
count. Adding `r+r` avoids needing a literal two in the smallest word sizes. -/
wram_def connChipCopyIncCapacity (r, m) {
  cap := 1 + (r + r) * (m + 1)
  return cap
}

/-- The capacity computation owns no memory. Its word bounds state that
both the count increment and the resulting capacity fit directly. -/
def connChipCopyIncCapacitySpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (r,m) args => ⌜args = [r,m] ∧ m + 1 < 2 ^ w ∧ 1 + 2 * r * (m + 1) < 2 ^ w⌝
  post := fun (r,m) args result => ⌜args = [r,m] ∧ result = 1 + 2 * r * (m + 1)⌝

/-- Computing the local incidence reservation takes at most twenty steps. -/
theorem connChipCopyIncCapacity_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some connChipCopyIncCapacity) :
    Meets w prog f ((connChipCopyIncCapacitySpec w).withCost fun _ _ => 20) := by
  sep_enter ⟨r,m⟩ with hm hcap
  have hdouble : r + r ≤ 2 * r * (m + 1) := by
    have h := Nat.le_mul_of_pos_right (2 * r) (show 0 < m + 1 by wr_omega)
    simpa only [Nat.two_mul] using h
  have hcap' : 1 + (r + r) * (m + 1) < 2 ^ w := by
    simpa only [Nat.two_mul] using hcap
  sep_run
  wr_nlinarith

end MinorDecomp
