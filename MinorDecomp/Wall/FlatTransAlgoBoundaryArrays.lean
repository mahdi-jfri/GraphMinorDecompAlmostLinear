module

public import WordRAM.Std.Adjacency
import MinorDecomp.Wram.FastArithHook

/-!
# Accessing component boundary rows

The component procedure stores boundary lists in the standard adjacency-array
layout. Splitting its target array at a component exposes exactly that row to
the attachment scan, while the frame rule preserves the other rows.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

public section

private theorem targets_row_exists (rows : ℕ → List ℕ) {n j : ℕ} (hj : j < n) :
    ∃ tail, targets n rows = targets j rows ++ rows j ++ tail := by
  induction n with
  | zero => wr_omega
  | succ n ih =>
    by_cases heq : j = n
    · subst j
      exact ⟨[], by simp only [targets_succ, List.append_nil]⟩
    · obtain ⟨tail, htail⟩ := ih (by wr_omega)
      exact ⟨tail ++ rows n, by rw [targets_succ, htail, List.append_assoc]⟩

/-- The target array splits into earlier rows, the selected row, and later rows. -/
theorem flatBoundaryTargets_split (rows : ℕ → List ℕ) {n j : ℕ} (hj : j < n) :
    targets n rows = targets j rows ++ rows j ++
      (targets n rows).drop (start rows (j + 1)) := by
  obtain ⟨tail, ht⟩ := targets_row_exists rows hj
  have hlen : (targets j rows ++ rows j).length = start rows (j + 1) := by
    rw [List.length_append, length_targets, start_succ]
  rw [ht, ← hlen, List.drop_left]

/-- Expose one boundary row without changing the ownership of other rows. -/
theorem flatBoundaryTargets_assn (base : ℕ) (rows : ℕ → List ℕ)
    {n j : ℕ} (hj : j < n) :
    Assn.list base (targets n rows) =
      Assn.list base (targets j rows) *
      (Assn.list (base + start rows j) (rows j) *
       Assn.list (base + start rows (j + 1))
         ((targets n rows).drop (start rows (j + 1)))) := by
  conv_lhs => rw [flatBoundaryTargets_split rows hj]
  rw [Assn.list_append, Assn.list_append,
    List.length_append, length_targets, ← start_succ]
  simp only [mul_assoc]

end

end MinorDecomp.Wall
