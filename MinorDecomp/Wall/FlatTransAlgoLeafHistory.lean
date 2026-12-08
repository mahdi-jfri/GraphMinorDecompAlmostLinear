module

public import MinorDecomp.Wall.FlatTransAlgoLeafMarks
import MinorDecomp.Wram.FastArithHook

/-!
# Leaf history with a fixed column index type

The forest driver keeps the column count fixed while replacing its mark
array after each new leaf. These lemmas express the existing conflict-mark
invariant over `Fin w`, so its index type is unchanged by an array update.
They also preserve the covered leaf columns and their pairwise independence.
-/

namespace MinorDecomp.Wall

public section

/-- Availability after one leaf update, with a fixed column-count parameter. -/
theorem flatLeafMarks_zero_iff_fixed {w : ℕ} {marks : List ℕ}
    (hlen : marks.length = w) (col j : Fin w) :
    (flatLeafMarks marks col.1).getD j.1 0 = 0 ↔
      marks.getD j.1 0 = 0 ∧ SeqIndep col j := by
  rw [flatLeafMarks_getD (by rw [hlen]; exact col.2) (by rw [hlen]; exact j.2)]
  unfold SeqIndep
  split <;> wr_omega

/-- A leaf update records exactly the conflicts with the enlarged leaf-column
set, keeping its index type `Fin w` fixed. -/
theorem flatLeafMarks_history_fixed {w : ℕ} {marks : List ℕ}
    (hlen : marks.length = w) (used : Finset (Fin w)) (col : Fin w)
    (hhistory : ∀ j : Fin w, marks.getD j.1 0 ≠ 0 ↔ ∃ i ∈ used, ¬ SeqIndep i j) :
    ∀ j : Fin w, (flatLeafMarks marks col.1).getD j.1 0 ≠ 0 ↔
      ∃ i ∈ insert col used, ¬ SeqIndep i j := by
  intro j
  have hzero := flatLeafMarks_zero_iff_fixed hlen col j
  constructor
  · intro hn
    by_cases hind : SeqIndep col j
    · have hold : marks.getD j.1 0 ≠ 0 := fun hz => hn (hzero.mpr ⟨hz, hind⟩)
      obtain ⟨i, hi, hconf⟩ := (hhistory j).mp hold
      exact ⟨i, Finset.mem_insert_of_mem hi, hconf⟩
    · exact ⟨col, Finset.mem_insert_self _ _, hind⟩
  · rintro ⟨i, hi, hconf⟩ hz
    obtain ⟨hold, hind⟩ := hzero.mp hz
    rcases Finset.mem_insert.mp hi with heq | hi
    · subst i
      exact hconf hind
    · exact ((hhistory j).mpr ⟨i, hi, hconf⟩) hold

/-- Registering an available column preserves independence of all leaf columns. -/
theorem flatLeafMarks_independent_insert_fixed {w : ℕ} {marks : List ℕ}
    (used : Finset (Fin w)) (col : Fin w)
    (hhistory : ∀ j : Fin w, marks.getD j.1 0 ≠ 0 ↔ ∃ i ∈ used, ¬ SeqIndep i j)
    (hused : (used : Set (Fin w)).Pairwise SeqIndep) (hfree : marks.getD col.1 0 = 0) :
    ((insert col used : Finset (Fin w)) : Set (Fin w)).Pairwise SeqIndep := by
  have hind : ∀ i ∈ used, SeqIndep i col := by
    intro i hi
    by_contra hn
    exact ((hhistory col).mpr ⟨i, hi, hn⟩) hfree
  intro i hi j hj hij
  rcases Finset.mem_insert.mp hi with hi | hi
  · rcases Finset.mem_insert.mp hj with hj | hj
    · exact (hij (hi.trans hj.symm)).elim
    · rw [hi]
      rcases hind j hj with h | h
      · exact Or.inr h
      · exact Or.inl h
  · rcases Finset.mem_insert.mp hj with hj | hj
    · rw [hj]
      exact hind i hi
    · exact hused hi hj hij

/-- Adding a new leaf and its column preserves coverage of the leaf set. -/
theorem flatLeafColumns_cover_insert {V : Type*} [DecidableEq V] {w : ℕ}
    (parts : Fin w → Finset V) (used : Finset (Fin w)) (leaves : Finset V)
    (hcover : ∀ v ∈ leaves, ∃ i ∈ used, v ∈ parts i)
    {v : V} {col : Fin w} (hv : v ∈ parts col) :
    ∀ u ∈ insert v leaves, ∃ i ∈ insert col used, u ∈ parts i := by
  intro u hu
  rcases Finset.mem_insert.mp hu with heq | hu
  · subst u
    exact ⟨col, Finset.mem_insert_self _ _, hv⟩
  · obtain ⟨i, hi, hui⟩ := hcover u hu
    exact ⟨i, Finset.mem_insert_of_mem hi, hui⟩

end

end MinorDecomp.Wall
