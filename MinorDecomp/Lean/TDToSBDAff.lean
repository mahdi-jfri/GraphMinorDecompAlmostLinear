module

public import MinorDecomp.Lean.HGraphStore
import MinorDecomp.Wram.FastArithHook

/-!
# Writing an arithmetic pattern into an array

The star that starts the builder of Main Lemma 4.2 has many arrays whose entries follow a simple
pattern: for `i < n`, position `s * i + o` holds `c * i + d`. The program `affWrite` writes such a
pattern in `O(n)` steps.

* `affList xs n s o c d` is `xs` after these `n` writes.
* `getD_affList_hit` and `getD_affList_miss` read it back: a written position holds its value,
  and every other position keeps its old value.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- `xs` after writing `c * i + d` at position `s * i + o` for each `i < n`, in order. -/
@[expose] def affList (xs : List ℕ) (s o c d : ℕ) : ℕ → List ℕ
  | 0 => xs
  | i + 1 => (affList xs s o c d i).set (s * i + o) (c * i + d)

@[simp] lemma length_affList (xs : List ℕ) (s o c d n : ℕ) :
    (affList xs s o c d n).length = xs.length := by
  induction n with
  | zero => rfl
  | succ n ih => simp [affList, ih]

/-- A position that no write touches keeps its old value. -/
lemma getD_affList_miss {xs : List ℕ} {s o c d n p : ℕ} (h : ∀ i < n, s * i + o ≠ p) :
    (affList xs s o c d n).getD p 0 = xs.getD p 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [affList, List.getD_eq_getElem?_getD, List.getElem?_set_ne (h n (by wr_omega)),
      ← List.getD_eq_getElem?_getD]
    exact ih fun i hi => h i (by wr_omega)

/-- A written position holds its value, since the stride `s` is positive and no other write
hits it. -/
lemma getD_affList_hit {xs : List ℕ} {s o c d n i p : ℕ} (hs : 0 < s) (hi : i < n)
    (hp : p = s * i + o) (hlen : p < xs.length) :
    (affList xs s o c d n).getD p 0 = c * i + d := by
  induction n with
  | zero => wr_omega
  | succ n ih =>
    rw [affList]
    by_cases hin : i = n
    · subst hin hp
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa using hlen),
        Option.getD_some]
    · have hne : s * n + o ≠ p := by
        intro h; subst hp
        have : s * n = s * i := by wr_omega
        exact hin (Nat.eq_of_mul_eq_mul_left hs this).symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
      exact ih (by wr_omega)

wram_def affWrite (a, n, s, o, c, d) {
  for i in 0 .. n {
    mem[a + s * i + o] := c * i + d
  }
  return 0
}

/-- `affWrite` writes `c * i + d` at position `s * i + o` of the array at `a`, for `i < n`. -/
@[expose] def affWriteSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (xs, n, s, o, c, d) args => ⨆ (a : ℕ),
    ⌜args = [a, n, s, o, c, d] ∧ (n = 0 ∨ s * (n - 1) + o < xs.length) ∧
      a + s * n + o < 2 ^ w ∧ c * n + d < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.list a xs
  post := fun (xs, n, s, o, c, d) args r => ⨆ (a : ℕ),
    ⌜args = [a, n, s, o, c, d] ∧ r = 0⌝ * Assn.list a (affList xs s o c d n)

theorem affWrite_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some affWrite) :
    Meets w p f ((affWriteSpec w).withCost fun x _ => 25 * x.2.1 + 12) := by
  sep_enter ⟨xs, n, s, o, c, d⟩ with hlen ha hc hw1
  sep_for fun i => ⟨[a, n, s, o, c, d, i], i ≤ n, 13 * (n - i) + 2,
    [Assn.list a (affList xs s o c d i)]⟩
  · have hpos : s * i + o < xs.length := by
      rcases hlen with h | h
      · wr_omega
      · have : s * i ≤ s * (n - 1) := Nat.mul_le_mul_left s (by wr_omega)
        wr_omega
    have hsi : s * i ≤ s * n := Nat.mul_le_mul_left s (by wr_omega)
    have hci : c * i ≤ c * n := Nat.mul_le_mul_left c (by wr_omega)
    have hpos' : s * i + o < (affList xs s o c d i).length := by rw [length_affList]; exact hpos
    sep_run
  · sep_run

end MinorDecomp
