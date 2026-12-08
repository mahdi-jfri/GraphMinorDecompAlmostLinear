module

public import MinorDecomp.Drivers.SmallSocietyChecker
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Enumerating finite strings for the vortex depth test

The path system candidates can be stored as digits. Advancing an array
does not require the number of strings to fit in a word.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Advance a little-endian string of digits, returning zero on wraparound. -/
def advanceDigits (base : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | x :: xs =>
    if x + 1 < base then (1, (x + 1) :: xs)
    else let (bit, tail) := advanceDigits base xs; (bit, 0 :: tail)

/-- Add one to the digit array, returning one unless the array wraps. -/
wram_def advanceDigitArray (a, n, base) {
  for i in 0 .. n {
    x := mem[a + i] + 1
    if x < base {
      mem[a + i] := x
      return 1
    }
    mem[a + i] := 0
  }
  return 0
}

/-- The digit increment updates the one owned array. -/
def advanceDigitArraySpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, base) args => ⨆ a : ℕ,
    ⌜args = [a, xs.length, base] ∧ a + xs.length < 2 ^ w ∧ 0 < base ∧
      (∀ x ∈ xs, x < base) ∧ 1 < 2 ^ w⌝ *
    Assn.list a xs * $ ((70 * xs.length + 25 : ℕ) : ℤ)
  post := fun (xs, base) args r => ⨆ a : ℕ,
    ⌜args = [a, xs.length, base] ∧ r = (advanceDigits base xs).1⌝ *
    Assn.list a (advanceDigits base xs).2

private theorem repDrop_get {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (List.replicate i 0 ++ xs.drop i)[i]'(by simp; wr_omega) = xs[i] := by
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_replicate, Nat.sub_self, List.getElem_drop, Nat.add_zero]

private theorem repDrop_set {xs : List ℕ} {i : ℕ} (hi : i < xs.length) (v : ℕ) :
    (List.replicate i 0 ++ xs.drop i).set i v =
      List.replicate i 0 ++ v :: xs.drop (i + 1) := by
  rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.set_cons_zero]

/-- The verified carry loop works with an array of any size that fits in addressable memory. -/
theorem advanceDigitArray_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some advanceDigitArray) :
    Meets w p f (advanceDigitArraySpec w) := by
  sep_enter ⟨xs, base⟩ with hfit hbase hdigits hw
  have hlen (i : ℕ) (hi : i ≤ xs.length) :
      (List.replicate i 0 ++ xs.drop i).length = xs.length := by
    simp only [List.length_append, List.length_replicate, List.length_drop]
    wr_omega
  sep_for (fun i (oldX : ℕ) =>
    ⟨[a, xs.length, base, i, oldX], i ≤ xs.length ∧
      advanceDigits base xs = ((advanceDigits base (xs.drop i)).1,
        List.replicate i 0 ++ (advanceDigits base (xs.drop i)).2),
      50 * (xs.length - i) + 5,
      [Assn.list a (List.replicate i 0 ++ xs.drop i)]⟩) with oldX
  · have hcurrent := hlen i hhi.le
    have hget := repDrop_get hhi
    have hword := hdigits xs[i] (List.getElem_mem hhi)
    sep_step
    rw [hget] at hx
    subst hx
    sep_step
    · have hfinal : advanceDigits base xs =
          (1, List.replicate i 0 ++ (xs[i] + 1) :: xs.drop (i + 1)) := by
        rw [hinv_1, List.drop_eq_getElem_cons hhi, advanceDigits]
        simp [hcond]
      sep_run
      · rw [repDrop_set hhi, hfinal]
      · rw [hfinal]
    · have hcarry : advanceDigits base xs =
          ((advanceDigits base (xs.drop (i + 1))).1,
            List.replicate (i + 1) 0 ++ (advanceDigits base (xs.drop (i + 1))).2) := by
        rw [hinv_1, List.drop_eq_getElem_cons hhi, advanceDigits]
        have hno : ¬ xs[i] + 1 < base := by wr_omega
        cases h : advanceDigits base (xs.drop (i + 1))
        simp [hno, List.replicate_succ', List.append_assoc]
      sep_run
      rw [repDrop_set hhi]
      simp [List.replicate_succ', List.append_assoc]
  · have hfinal : advanceDigits base xs = (0, List.replicate xs.length 0) := by
      simpa [advanceDigits] using hinv_1
    sep_run
    · rw [hfinal]
      simp
    · rw [hfinal]

/-- The numerical rank of the little-endian candidate, used only in proofs. -/
def digitRank (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + base * digitRank base xs

/-- A fixed-length candidate has rank strictly below the number of strings. -/
theorem digitRank_lt_pow {base : ℕ} (xs : List ℕ) (hx : ∀ x ∈ xs, x < base) :
    digitRank base xs < base ^ xs.length := by
  induction xs with
  | nil => simp [digitRank]
  | cons x xs ih =>
    have h := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have hx' : x < base := hx x (by simp)
    have hm := Nat.mul_le_mul_left base (Nat.succ_le_of_lt h)
    simp only [Nat.mul_succ] at hm
    simp only [digitRank, List.length_cons, pow_succ']
    wr_omega

/-- The successor preserves length and the alphabet. A successful step adds one to
the rank. Wraparound occurs at the last rank and restores rank zero. -/
theorem advanceDigits_rank {base : ℕ} (xs : List ℕ) (hb : 0 < base)
    (hx : ∀ x ∈ xs, x < base) :
    let out := advanceDigits base xs
    out.2.length = xs.length ∧ (∀ d ∈ out.2, d < base) ∧
      ((out.1 = 1 ∧ digitRank base out.2 = digitRank base xs + 1) ∨
        (out.1 = 0 ∧ digitRank base xs + 1 = base ^ xs.length ∧ digitRank base out.2 = 0)) := by
  induction xs with
  | nil => simp [advanceDigits, digitRank]
  | cons x xs ih =>
    have hx' : x < base := hx x (by simp)
    have htail : ∀ y ∈ xs, y < base := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hrec := ih htail
    by_cases h : x + 1 < base
    · simp only [advanceDigits, h, ↓reduceIte, List.length_cons, digitRank, List.mem_cons]
      refine ⟨True.intro, fun y hy => ?_, Or.inl ⟨True.intro, by wr_omega⟩⟩
      rcases hy with rfl | hy
      · exact h
      · exact htail y hy
    · have hxB : x + 1 = base := by wr_omega
      obtain ⟨hlen, hdigits, hadvance⟩ := hrec
      have hsucc : digitRank base (x :: xs) + 1 = base * (digitRank base xs + 1) := by
        simp only [digitRank, Nat.mul_add, Nat.mul_one]
        wr_omega
      simp only [advanceDigits, h, ↓reduceIte]
      cases he : advanceDigits base xs with
      | mk bit ds =>
        simp only [he, List.length_cons, List.mem_cons, digitRank, Nat.zero_add] at *
        refine ⟨congrArg Nat.succ hlen, fun y hy => ?_, ?_⟩
        · rcases hy with rfl | hy
          · exact hb
          · exact hdigits y hy
        · rcases hadvance with ⟨hbit, hnext⟩ | ⟨hbit, hlast, hzero⟩
          · exact Or.inl ⟨hbit, by rw [hnext, ← hsucc]⟩
          · refine Or.inr ⟨hbit, ?_, by simp [hzero]⟩
            rw [hsucc, hlast, pow_succ']

/-- Each valid string of a fixed length has a distinct rank. -/
theorem eq_of_digitRank_eq {base : ℕ} (hb : 0 < base) {xs ys : List ℕ}
    (hlen : xs.length = ys.length) (hx : ∀ x ∈ xs, x < base) (hy : ∀ y ∈ ys, y < base)
    (he : digitRank base xs = digitRank base ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have xlt := hx x (by simp)
      have ylt := hy y (by simp)
      have hmod := congrArg (· % base) he
      have hxy : x = y := by
        simpa [digitRank, Nat.add_mod, Nat.mod_eq_of_lt xlt, Nat.mod_eq_of_lt ylt] using hmod
      subst y
      have hmul : base * digitRank base xs = base * digitRank base ys := by
        simp only [digitRank] at he
        wr_omega
      have ht := Nat.eq_of_mul_eq_mul_left hb hmul
      exact congrArg (x :: ·) (ih (by simpa using hlen)
        (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz)) ht)

/-- The all-zero buffer is the first candidate of each length. -/
theorem digitRank_replicate_zero (base len : ℕ) : digitRank base (List.replicate len 0) = 0 := by
  induction len with
  | zero => rfl
  | succ len ih => simp [List.replicate_succ, digitRank, ih]

end MinorDecomp
