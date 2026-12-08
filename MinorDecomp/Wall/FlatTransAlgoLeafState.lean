module

public import MinorDecomp.Wall.FlatTransAlgoLeafCount
import MinorDecomp.Wram.FastArithHook

/-!
# Preserving the leaf-column state of the forest loop

Each new leaf in GSW Lemma 7.1 updates the conflict marks of its
column. The loop also keeps the finite set of actual leaf columns as proof
data. This file preserves the exact conflict history, independence, and
both directions of coverage in one step. Independent endpoints of a new
tree can be registered in sequence without blocking the second endpoint.
-/

namespace MinorDecomp.Wall

public section

/-- Adding an available leaf preserves all four leaf-column invariants. -/
theorem flatLeafState_insert {V : Type*} [DecidableEq V] {w : ℕ}
    (parts : Fin w → Finset V) (used : Finset (Fin w)) (leaves : Finset V)
    (marks : List ℕ) (hlen : marks.length = w)
    (hhistory : ∀ j : Fin w, marks.getD j.1 0 ≠ 0 ↔ ∃ i ∈ used, ¬ SeqIndep i j)
    (hind : (used : Set (Fin w)).Pairwise SeqIndep)
    (hcover : ∀ v ∈ leaves, ∃ i ∈ used, v ∈ parts i)
    (hwitness : ∀ i ∈ used, ∃ v ∈ leaves, v ∈ parts i)
    {v : V} {col : Fin w} (hv : v ∈ parts col) (hfree : marks.getD col.1 0 = 0) :
    (flatLeafMarks marks col.1).length = w ∧
      (∀ j : Fin w, (flatLeafMarks marks col.1).getD j.1 0 ≠ 0 ↔
        ∃ i ∈ insert col used, ¬ SeqIndep i j) ∧
      ((insert col used : Finset (Fin w)) : Set (Fin w)).Pairwise SeqIndep ∧
      (∀ u ∈ insert v leaves, ∃ i ∈ insert col used, u ∈ parts i) ∧
      (∀ i ∈ insert col used, ∃ u ∈ insert v leaves, u ∈ parts i) := by
  exact ⟨(flatLeafMarks_length _ _).trans hlen,
    flatLeafMarks_history_fixed hlen used col hhistory,
    flatLeafMarks_independent_insert_fixed used col hhistory hind hfree,
    flatLeafColumns_cover_insert parts used leaves hcover hv,
    flatLeafColumns_witness_insert parts used leaves hwitness hv⟩

/-- Registering the first of two independent available columns leaves the
second column available for the next registration call. -/
theorem flatLeafState_second_available {w : ℕ} (marks : List ℕ)
    (hlen : marks.length = w) {first second : Fin w}
    (hfree : marks.getD second.1 0 = 0) (hind : SeqIndep first second) :
    (flatLeafMarks marks first.1).getD second.1 0 = 0 :=
  (flatLeafMarks_zero_iff_fixed hlen first second).mpr ⟨hfree, hind⟩

end

end MinorDecomp.Wall
