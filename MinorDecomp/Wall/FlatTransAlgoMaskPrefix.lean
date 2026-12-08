module

public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Prefix writes for extension-search masks

GSW Lemma 7.1 prepares several vertex masks in one linear pass.
This file describes overwriting a mask from left to right. Its length is
preserved, and each completed entry is its specified bit. The function
argument here is proof data describing the arithmetic in the program.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- Overwrite the first `j` entries with the specified mask values. -/
def flatWriteMaskPrefix (bit : ℕ → ℕ) (initial : List ℕ) : ℕ → List ℕ
  | 0 => initial
  | j + 1 => (flatWriteMaskPrefix bit initial j).set j (bit j)

/-- Writing mask entries preserves its array length. -/
theorem flatWriteMaskPrefix_length (bit : ℕ → ℕ) (initial : List ℕ) (j : ℕ) :
    (flatWriteMaskPrefix bit initial j).length = initial.length := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [flatWriteMaskPrefix, List.length_set] using ih

private theorem getD_set_other (xs : List ℕ) {i j v : ℕ} (h : j ≠ i) :
    (xs.set i v).getD j 0 = xs.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h, ↓reduceIte]

/-- Every completed entry equals its specified mask value. -/
theorem flatWriteMaskPrefix_getD (bit : ℕ → ℕ) (initial : List ℕ)
    {i j : ℕ} (hij : i < j) (hj : j ≤ initial.length) :
    (flatWriteMaskPrefix bit initial j).getD i 0 = bit i := by
  induction j with
  | zero => wr_omega
  | succ j ih =>
    by_cases heq : i = j
    · subst i
      rw [flatWriteMaskPrefix, List.getD_eq_getElem _ _
        (by rw [List.length_set, flatWriteMaskPrefix_length]; wr_omega), List.getElem_set_self]
    · rw [flatWriteMaskPrefix, getD_set_other _ heq]
      exact ih (by wr_omega) (by wr_omega)

end

end MinorDecomp.Wall
