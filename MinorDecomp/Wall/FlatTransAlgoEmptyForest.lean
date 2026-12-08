module

public import MinorDecomp.Wall.FlatTransAlgoInitForest
public import MinorDecomp.Wall.FlatTransAlgoDegreeUpdate
import MinorDecomp.Wram.FastArithHook

/-!
# The initial forest represented by the initialized arrays

The maximal-forest construction used by GSW Lemma 7.1 begins
with the empty forest. This file connects that graph with the verified
initializer's parent, child, and active arrays. All forest conditions and
both directions of leaf-column coverage hold at this initial state.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- The empty forest at the start of the Gallai extension construction
in GSW Theorem 6.3, used by GSW Lemma 7.1. -/
def flatEmptyForest {V : Type*} (G : SimpleGraph V) : FinSubgraph G where
  verts := ∅
  adj := ⊥
  le := bot_le
  mem_of_adj := fun h => False.elim h

/-- The empty forest has no cycles. -/
theorem flatEmptyForest_acyclic {V : Type*} (G : SimpleGraph V) :
    (flatEmptyForest G).adj.IsAcyclic := by
  intro v p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons h _ => exact False.elim h

/-- Every degree in the empty forest is zero. -/
theorem flatEmptyForest_degree {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) :
    (flatEmptyForest G).deg v = 0 :=
  FinSubgraph.deg_eq_zero_of_not_mem _ (Finset.notMem_empty v)

/-- The empty forest has no leaves. -/
theorem flatEmptyForest_leaves {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    (flatEmptyForest G).leaves = ∅ := by
  classical
  exact Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
    Finset.notMem_empty v (Finset.mem_filter.mp hv).1

/-- The mathematical initial state satisfies all forest conditions used by
the extension loop, for every terminal family. -/
theorem flatEmptyForest_valid {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (𝒜 : Finset (Finset V)) :
    (flatEmptyForest G).adj.IsAcyclic ∧
      (∀ v ∈ (flatEmptyForest G).verts, 1 ≤ (flatEmptyForest G).deg v ∧
        (flatEmptyForest G).deg v ≤ 3) ∧
      (∀ v ∈ (flatEmptyForest G).verts, (flatEmptyForest G).deg v = 1 ↔ v ∈ unionFamily 𝒜) ∧
      (∀ X ∈ 𝒜, ((flatEmptyForest G).leaves ∩ X).card ≤ 1) := by
  refine ⟨flatEmptyForest_acyclic G, ?_, ?_, ?_⟩
  · intro v hv
    exact (Finset.notMem_empty v hv).elim
  · intro v hv
    exact (Finset.notMem_empty v hv).elim
  · intro X _
    rw [flatEmptyForest_leaves]
    simp

/-- The initializer's numeric degrees agree with the empty forest. -/
theorem flatInitForest_degree_agrees (G : SimpleGraph ℕ) {n v : ℕ} (hv : v < n) :
    flatForestDegree n (List.replicate n n) (List.replicate n 0) v =
      (flatEmptyForest G).deg v := by
  rw [flatInitForest_degree hv, flatEmptyForest_degree]

/-- The initializer's active mask agrees with the empty vertex set. -/
theorem flatInitForest_active_agrees (G : SimpleGraph ℕ) (n v : ℕ) :
    (List.replicate n 0).getD v 0 ≠ 0 ↔ v ∈ (flatEmptyForest G).verts := by
  simp [flatEmptyForest]

/-- No initial leaf needs a recorded column, and no initial recorded column
needs a leaf witness. These are both directions of the loop's coverage invariant. -/
theorem flatInitForest_leaf_coverage {V : Type*} [DecidableEq V] {w : ℕ}
    (G : SimpleGraph V) (parts : Fin w → Finset V) :
    (∀ v ∈ (flatEmptyForest G).leaves, ∃ i ∈ (∅ : Finset (Fin w)), v ∈ parts i) ∧
      (∀ i ∈ (∅ : Finset (Fin w)), ∃ v ∈ (flatEmptyForest G).leaves, v ∈ parts i) := by
  rw [flatEmptyForest_leaves]
  simp

end

end MinorDecomp.Wall
