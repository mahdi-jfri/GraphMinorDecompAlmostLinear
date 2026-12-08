module

public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Testing independent available terminal endpoints

The forest-extension argument of GSW Theorem 6.3 (arXiv:2504.02532v1,
Section 6.1), used in GSW Lemma 7.1, allows a path with two available
terminal endpoints in independent columns. For consecutive column families,
independence means that the column indices differ by more than one. This
procedure tests the endpoints without changing their labels or leaf marks.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Both vertices have terminal labels, unblocked columns, and column indices
that differ by more than one. Terminal labels are one plus their column. -/
def FlatAvailablePair (labels blocked : List ℕ) (u v : ℕ) : Prop :=
  labels.getD u 0 ≠ 0 ∧ labels.getD v 0 ≠ 0 ∧
  blocked.getD (labels.getD u 0 - 1) 0 = 0 ∧
  blocked.getD (labels.getD v 0 - 1) 0 = 0 ∧
  ((labels.getD u 0 - 1) + 1 < labels.getD v 0 - 1 ∨
    (labels.getD v 0 - 1) + 1 < labels.getD u 0 - 1)

instance (labels blocked : List ℕ) (u v : ℕ) : Decidable (FlatAvailablePair labels blocked u v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ (_ ∨ _)))

/-- Test a pair of vertices for an available independent terminal pair. -/
wram_def flatTestAvailablePair (lp, bp, u, v) {
  a := mem[lp + u]
  b := mem[lp + v]
  if a {
    if b {
      ca := a - 1
      cb := b - 1
      if mem[bp + ca] { return 0 }
      if mem[bp + cb] { return 0 }
      if ca + 1 < cb { return 1 }
      if cb + 1 < ca { return 1 }
    }
  }
  return 0
}

/-- The endpoint test preserves the label and blocked-column arrays. -/
def flatTestAvailablePairSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (labels, blocked, u, v) args => ⨆ (lp : ℕ) (bp : ℕ),
    ⌜args = [lp, bp, u, v] ∧ u < labels.length ∧ v < labels.length ∧
      labels.getD u 0 ≤ blocked.length ∧ labels.getD v 0 ≤ blocked.length ∧
      blocked.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list lp labels * Assn.list bp blocked
  post := fun (labels, blocked, u, v) args ret => ⨆ (lp : ℕ) (bp : ℕ),
    ⌜args = [lp, bp, u, v] ∧ ret = if FlatAvailablePair labels blocked u v then 1 else 0⌝ *
    Assn.list lp labels * Assn.list bp blocked

/-- Testing endpoint availability and independence costs at most 120 steps. -/
theorem flatTestAvailablePair_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some flatTestAvailablePair) :
    Meets w p f ((flatTestAvailablePairSpec w).withCost fun _ _ => 120) := by
  sep_enter ⟨labels, blocked, u, v⟩ with hu hv hua hvb hfit hw
  have hgu := List.getD_eq_getElem labels 0 hu
  have hgv := List.getD_eq_getElem labels 0 hv
  have hca : labels.getD u 0 ≠ 0 → labels.getD u 0 - 1 < blocked.length := by wr_omega
  have hcb : labels.getD v 0 ≠ 0 → labels.getD v 0 - 1 < blocked.length := by wr_omega
  dsimp only [Spec.withCost, flatTestAvailablePairSpec, FlatAvailablePair]
  simp only [hgu, hgv]
  sep_run
  all_goals
    subst_vars
    try have huc : labels[u] - 1 < blocked.length := by wr_omega
    try have hvc : labels[v] - 1 < blocked.length := by wr_omega
    try rw [List.getD_eq_getElem blocked 0 huc]
    try rw [List.getD_eq_getElem blocked 0 hvc]
    split_ifs <;> wr_omega

/-- Independent terminal columns give distinct endpoints. -/
theorem FlatAvailablePair.ne {labels blocked : List ℕ} {u v : ℕ}
    (h : FlatAvailablePair labels blocked u v) : u ≠ v := by
  intro heq
  subst v
  rcases h.2.2.2.2 with hind | hind <;> wr_omega

/-- Availability and independence are symmetric in the two endpoints. -/
theorem FlatAvailablePair.symm {labels blocked : List ℕ} {u v : ℕ}
    (h : FlatAvailablePair labels blocked u v) : FlatAvailablePair labels blocked v u := by
  refine ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, ?_⟩
  rcases h.2.2.2.2 with hind | hind
  · exact Or.inr hind
  · exact Or.inl hind

/-- The endpoint test has no random instructions. -/
theorem flatTestAvailablePair_noRand : flatTestAvailablePair.NoRand := by
  simp [flatTestAvailablePair, Stmt.NoRand]

end

end MinorDecomp.Wall
