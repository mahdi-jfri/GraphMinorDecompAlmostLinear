module

public import MinorDecomp.Drivers.SmallSocietyChecker
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Checking flag tables

The rendition checker reads the three flag permutations of the sphere
map. It checks that each array entry names a flag before following it.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Check that the table is a fixed-point-free involution on its indices. -/
wram_def checkedFlagInvolution (a, n) {
  for i in 0 .. n {
    j := mem[a + i]
    if j < n {
      if j == i { return 0 }
      if mem[a + j] == i { skip } else { return 0 }
    } else { return 0 }
  }
  return 1
}

/-- The flag condition for one of the permutation arrays in Section 4. -/
def ValidFlagImage (xs : List ℕ) (i : ℕ) : Prop :=
  xs.getD i 0 < xs.length ∧ xs.getD i 0 ≠ i ∧ xs.getD (xs.getD i 0) 0 = i

/-- The table is preserved and the return value decides its involution conditions. -/
def checkedFlagInvolutionSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun xs args => ⨆ a : ℕ,
    ⌜args = [a, xs.length] ∧ a + xs.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a xs * $ ((70 * xs.length + 30 : ℕ) : ℤ)
  post := fun xs args r => ⨆ a : ℕ,
    ⌜args = [a, xs.length] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ i < xs.length, ValidFlagImage xs i)⌝ * Assn.list a xs

/-- The array scan checks each implication required to follow and reverse a flag step. -/
theorem checkedFlagInvolution_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some checkedFlagInvolution) :
    Meets w p f (checkedFlagInvolutionSpec w) := by
  sep_enter xs
  sep_for (fun i (oldJ : ℕ) =>
    ⟨[a, xs.length, i, oldJ], i ≤ xs.length ∧ (∀ t < i, ValidFlagImage xs t),
      55 * (xs.length - i) + 5, [Assn.list a xs]⟩) with oldJ
  · have hg := List.getD_eq_getElem xs 0 hhi
    sep_step
    sep_step
    · have hj := List.getD_eq_getElem xs 0 hcond
      sep_run
      all_goals first
        | (intro t ht
           rcases Nat.lt_or_eq_of_le (show t ≤ i by wr_omega) with hlt | rfl
           · exact hinv_1 t hlt
           · exact ⟨hg ▸ hcond, hg ▸ (by assumption : xs[t] ≠ t),
               by rwa [hg, hj]⟩)
        | (refine ⟨fun he => by wr_omega, fun hall => False.elim ?_⟩
           have hi := hall i hhi
           rw [ValidFlagImage, hg, hj] at hi
           first | exact hi.2.1 (by assumption) | exact (by assumption : xs[xs[i]] ≠ i) hi.2.2)
    · sep_run
      refine ⟨fun he => by wr_omega, fun hall => False.elim ?_⟩
      have hi := (hall i hhi).1
      wr_omega
  · sep_run
    exact ⟨fun _ i hi => hinv_1 i (by wr_omega), fun _ => rfl⟩

/-- Check that the first and third flag tables commute and have different images. -/
wram_def checkedFlagPair (a, b, n) {
  for i in 0 .. n {
    x := mem[a + i]
    y := mem[b + i]
    if x == y { return 0 }
    if mem[a + y] == mem[b + x] { skip } else { return 0 }
  }
  return 1
}

/-- The two-table flag condition of `Map.IsClosed` in Section 4. -/
def ValidFlagPair (xs ys : List ℕ) (i : ℕ) : Prop :=
  xs.getD i 0 ≠ ys.getD i 0 ∧
    xs.getD (ys.getD i 0) 0 = ys.getD (xs.getD i 0) 0

/-- Check the pair after both tables have passed their individual checks. -/
def checkedFlagPairSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, ys) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, xs.length] ∧ xs.length = ys.length ∧
      a + xs.length < 2 ^ w ∧ b + ys.length < 2 ^ w ∧ 1 < 2 ^ w ∧
      (∀ i < xs.length, ValidFlagImage xs i) ∧ (∀ i < ys.length, ValidFlagImage ys i)⌝ *
    Assn.list a xs * Assn.list b ys * $ ((85 * xs.length + 30 : ℕ) : ℤ)
  post := fun (xs, ys) args r => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, xs.length] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ i < xs.length, ValidFlagPair xs ys i)⌝ *
    Assn.list a xs * Assn.list b ys

/-- The range facts from the individual checks justify both indirect flag reads. -/
theorem checkedFlagPair_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some checkedFlagPair) :
    Meets w p f (checkedFlagPairSpec w) := by
  sep_enter ⟨xs, ys⟩ with hlen ha hb hw hx hy
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[a, b, xs.length, i, t.1, t.2], i ≤ xs.length ∧
      (∀ j < i, ValidFlagPair xs ys j), 70 * (xs.length - i) + 5,
      [Assn.list a xs, Assn.list b ys]⟩) with ⟨oldX, oldY⟩
  · have hi : i < ys.length := by wr_omega
    have hxi := List.getD_eq_getElem xs 0 hhi
    have hyi := List.getD_eq_getElem ys 0 hi
    have hxx := (hx i hhi).1
    have hyy := (hy i hi).1
    rw [hxi] at hxx
    rw [hyi] at hyy
    have hxy : ys[i] < xs.length := by wr_omega
    have hyx : xs[i] < ys.length := by wr_omega
    have hxj := List.getD_eq_getElem xs 0 hxy
    have hyj := List.getD_eq_getElem ys 0 hyx
    sep_run
    · refine ⟨fun he => by wr_omega, fun hall => False.elim ?_⟩
      exact (hall i hhi).1 (hxi.trans (hcond.trans hyi.symm))
    · intro j hj
      rcases Nat.lt_or_eq_of_le (show j ≤ i by wr_omega) with hlt | rfl
      · exact hinv_1 j hlt
      · unfold ValidFlagPair
        rw [hxi, hyi, hxj, hyj]
        exact ⟨hcond, hcond_1⟩
    · refine ⟨fun he => by wr_omega, fun hall => False.elim ?_⟩
      have hh := (hall i hhi).2
      rw [hxi, hyi, hxj, hyj] at hh
      exact hcond_1 hh
  · sep_run
    exact ⟨fun _ i hi => hinv_1 i (by wr_omega), fun _ => rfl⟩

/-- Read the flag count and skip the three permutation arrays and the label array. -/
wram_def checkedNodeMapEnd (a, n, i) {
  if i < n {
    flags := mem[a + i]
    next := i + 1
    room := (n - next) / 4
    if room < flags { return 0 } else { return next + flags * 4 }
  } else { return 0 }
}

/-- The end of the map prefix in the rendition encoding, or zero when it is truncated. -/
def checkedNodeMapEndOffset (xs : List ℕ) (i : ℕ) : ℕ :=
  if i < xs.length ∧ xs.getD i 0 ≤ (xs.length - (i + 1)) / 4
  then i + 1 + 4 * xs.getD i 0 else 0

/-- A bounded read of the map prefix in a candidate rendition. -/
def checkedNodeMapEndSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, i) args => ⨆ a : ℕ,
    ⌜args = [a, xs.length, i] ∧ a + xs.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list a xs * $ 60
  post := fun (xs, i) args v => ⨆ a : ℕ,
    ⌜args = [a, xs.length, i] ∧ v = checkedNodeMapEndOffset xs i⌝ *
    Assn.list a xs

/-- Checking the available room before multiplying rules out overflow and truncated tables. -/
theorem checkedNodeMapEnd_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some checkedNodeMapEnd) :
    Meets w p f (checkedNodeMapEndSpec w) := by
  sep_enter ⟨xs, i⟩ with hfit hw
  sep_step
  · sep_step
    sep_step
    sep_step
    sep_step
    · sep_run
      simp only [checkedNodeMapEndOffset, List.getD_eq_getElem _ _ hcond, hcond, true_and]
      split
      · wr_omega
      · rfl
    · have hspace : xs[i] * 4 ≤ xs.length - (i + 1) := by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp
        wr_omega
      sep_run
      simp only [checkedNodeMapEndOffset, List.getD_eq_getElem _ _ hcond, hcond, true_and]
      split <;> wr_omega
  · sep_run
    simp only [checkedNodeMapEndOffset, Nat.not_lt.mpr hcond, false_and, ↓reduceIte]

end MinorDecomp
