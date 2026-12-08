module

public import WordRAM.Std.Array
public import MinorDecomp.Wall.GallaiJumps
import MinorDecomp.Wram.FastArithHook

/-!
# Updating the leaf-column marks in the jump-search forest

The maximal-forest argument in GSW Theorem 6.3 (arXiv:2504.02532v1,
Section 6.1) records the family sets containing a leaf already added to its
forest. In the application of Corollary 6.5, each family set is the union of
two consecutive column graphs. A new leaf in column `i` therefore rules out
columns `i - 1`, `i`, and `i + 1` for later leaves. This file implements that
constant-time update, retaining the existing marks in every other column.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- The column marks after adding one forest leaf. -/
def flatLeafMarks (marks : List ℕ) (col : ℕ) : List ℕ :=
  let middle := marks.set col 1
  let left := if col = 0 then middle else middle.set (col - 1) 1
  if col + 1 < marks.length then left.set (col + 1) 1 else left

/-- Rule out a leaf's column and its immediate neighbours. -/
wram_def flatMarkLeafColumn (base, n, col) {
  mem[base + col] := 1
  if col {
    mem[base + (col - 1)] := 1
  }
  if col + 1 < n {
    mem[base + (col + 1)] := 1
  }
  return 0
}

/-- A leaf-column update preserves the length and all marks outside the three
columns affected by the update. Its postcondition records the exact array. -/
def flatMarkLeafColumnSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (marks, col) args => ⨆ base : ℕ,
    ⌜args = [base, marks.length, col] ∧ col < marks.length ∧
      base + marks.length < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.list base marks
  post := fun (marks, col) args v => ⨆ base : ℕ,
    ⌜args = [base, marks.length, col] ∧ v = 0⌝ *
    Assn.list base (flatLeafMarks marks col)

/-- Updating leaf-column marks takes at most 100 steps. -/
theorem flatMarkLeafColumn_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatMarkLeafColumn) :
    Meets w p f ((flatMarkLeafColumnSpec w).withCost fun _ _ => 100) := by
  sep_enter ⟨marks, col⟩ with hcol haddr hw
  dsimp only [Spec.withCost, flatMarkLeafColumnSpec]
  unfold flatLeafMarks
  sep_run
  all_goals split_ifs <;> first | rfl | wr_omega

/-- Leaf-column marking is deterministic. -/
theorem flatMarkLeafColumn_noRand : flatMarkLeafColumn.NoRand := by
  simp [flatMarkLeafColumn, Stmt.NoRand]

/-- The leaf-column update preserves array length. -/
theorem flatLeafMarks_length (marks : List ℕ) (col : ℕ) :
    (flatLeafMarks marks col).length = marks.length := by
  unfold flatLeafMarks
  split <;> split <;> simp

/-- The update sets exactly the columns that are not independent of the new
leaf's column, in the sense of GSW Section 6.2. -/
theorem flatLeafMarks_getD {marks : List ℕ} {col j : ℕ}
    (hcol : col < marks.length) (hj : j < marks.length) :
    (flatLeafMarks marks col).getD j 0 =
      if col ≤ j + 1 ∧ j ≤ col + 1 then 1 else marks.getD j 0 := by
  unfold flatLeafMarks
  split_ifs
  all_goals rw [List.getD_eq_getElem _ 0 (by simpa only [List.length_set] using hj)]
  all_goals try rw [List.getD_eq_getElem marks 0 hj]
  all_goals simp only [List.getElem_set]
  all_goals split_ifs <;> wr_omega

end

end MinorDecomp.Wall
