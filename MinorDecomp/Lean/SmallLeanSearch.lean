module

public import MinorDecomp.Lean.SmallLeanWit
public import MinorDecomp.Lean.UnbrLeanEnumMath
import MinorDecomp.Wram.FastArithHook

/-!
# Which pairs of nodes the search of Lemma 15.22 tests

Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`) first finds a
non-`k`-lean-witness `(A, B, t₁, t₂)` whose nodes are at the least distance in `T`. By Lemma 15.1
there is at most one node `t` with `|bag(t)| ≥ 2s`, and by Lemma 15.3 the least distance is
reached by a witness with `t₁ = t₂ = t` or with a `(t₁, t₂)`-path that avoids `t`. So the
algorithm only tests
* the pair `(t, t)` of the big node, with Lemma 15.17 (`wsFind`), and
* the pairs `(t₁, t₂)` whose two bags have fewer than `2s` vertices, with flows.

This file proves that these tests suffice.

* `exists_minDist_slTested`: if there is a witness, then some tested pair carries a witness at
  the least distance.
* `not_isNonLeanWitness_big`: if `wsFind` returns `0` for every vertex of degree `< s`, then no
  witness has the form `(A, B, t, t)`.
-/

@[expose] public section

open Finset

namespace MinorDecomp

namespace TreeDecomp

/-- The pairs of nodes that the search of Lemma 15.22 tests: the big node with itself, or two
nodes whose bags have fewer than `2s` vertices. -/
def SlTested (s : ℕ) (D : TreeDecomp) (t₁ t₂ : Fin D.k) : Prop :=
  (t₁ = t₂ ∧ 2 * s ≤ (D.bag t₁).card) ∨ ((D.bag t₁).card < 2 * s ∧ (D.bag t₂).card < 2 * s)

/-- The search of Lemma 15.22: if `D` has a non-`k`-lean-witness, then a
pair of nodes that the search tests carries a witness whose nodes are at the least distance among
all witnesses.

Take a witness at the least distance. If no bag has `2s` vertices, its pair is tested. Otherwise
let `t` be a node with `|bag(t)| ≥ 2s`. Lemma 15.3 gives a witness at no larger distance, so
again at the least distance, with `x' = y' = t` or with an `(x', y')`-path that avoids `t`. In
the second case `x' ≠ t` and `y' ≠ t`, so their bags have fewer than `s ≤ 2s` vertices by
Lemma 15.1. -/
theorem exists_minDist_slTested {G : Graph} {s k : ℕ} {D : TreeDecomp} (hs : k ≤ s)
    (hD : D.IsTreeDecomposition G) (hunbr : G.IsUnbreakable s k)
    (hadh : ∀ u v : Fin D.k, D.tree.Adj u v → (D.bag u ∩ D.bag v).card < k)
    (hex : ∃ (A B : Finset ℕ) (x y : Fin D.k), D.IsNonLeanWitness G k A B x y) :
    ∃ (A B : Finset ℕ) (x y : Fin D.k), D.IsNonLeanWitness G k A B x y ∧ D.SlTested s x y ∧
      ∀ A' B' (x' y' : Fin D.k), D.IsNonLeanWitness G k A' B' x' y' →
        D.tree.dist x y ≤ D.tree.dist x' y' := by
  classical
  have hP : ∃ d, ∃ (A B : Finset ℕ) (x y : Fin D.k), D.IsNonLeanWitness G k A B x y ∧ D.tree.dist x y = d := by
    obtain ⟨A, B, x, y, hw⟩ := hex
    exact ⟨_, A, B, x, y, hw, rfl⟩
  obtain ⟨A, B, x, y, hw, hd⟩ := Nat.find_spec hP
  have hmin : ∀ A' B' (x' y' : Fin D.k), D.IsNonLeanWitness G k A' B' x' y' →
      D.tree.dist x y ≤ D.tree.dist x' y' := fun A' B' x' y' hw' => by
    rw [hd]
    exact Nat.find_min' hP ⟨A', B', x', y', hw', rfl⟩
  by_cases hbig : ∃ t : Fin D.k, 2 * s ≤ (D.bag t).card
  · obtain ⟨t, ht⟩ := hbig
    obtain ⟨A', B', x', y', hw', hcase, hle⟩ :=
      D.exists_structured_nonLeanWitness hs hD hunbr hadh ht hw
    have hmin' : ∀ A'' B'' (x'' y'' : Fin D.k), D.IsNonLeanWitness G k A'' B'' x'' y'' →
        D.tree.dist x' y' ≤ D.tree.dist x'' y'' := fun A'' B'' x'' y'' hw'' =>
      le_trans hle (hmin A'' B'' x'' y'' hw'')
    refine ⟨A', B', x', y', hw', ?_, hmin'⟩
    rcases hcase with ⟨rfl, rfl⟩ | havoid
    · exact Or.inl ⟨rfl, ht⟩
    · have hT : D.tree.IsTree := hD.2.2.1
      obtain ⟨p⟩ := hT.1.preconnected x' y'
      have hne₁ : x' ≠ t := fun h => havoid p.toPath.1 p.toPath.2 (h ▸ p.toPath.1.start_mem_support)
      have hne₂ : y' ≠ t := fun h => havoid p.toPath.1 p.toPath.2 (h ▸ p.toPath.1.end_mem_support)
      have hone := D.card_bags_ge_le_one hD hunbr hadh
      rw [Finset.card_le_one] at hone
      have hsmall : ∀ u : Fin D.k, u ≠ t → (D.bag u).card < 2 * s := fun u hu => by
        by_contra hge
        have := hone u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) t
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        exact hu this
      exact Or.inr ⟨hsmall x' hne₁, hsmall y' hne₂⟩
  · push Not at hbig
    exact ⟨A, B, x, y, hw, Or.inr ⟨hbig x, hbig y⟩, hmin⟩

/-- The test of the big node (with Lemmas 15.15–15.17): if `|bag(t)| ≥ s` and no
well-structured witness `(A, B, t, t)` has a vertex `v` of degree `< s` in `A`, then there is no
non-`k`-lean-witness `(A, B, t, t)`. A witness would give a well-structured one, and its set
`A \ B` is a nonempty set of vertices of degree `< s`. -/
theorem not_isNonLeanWitness_big {G : Graph} {s k : ℕ} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) (hunbr : G.IsUnbreakable s k)
    (hadh : ∀ u v : Fin D.k, D.tree.Adj u v → (D.bag u ∩ D.bag v).card < k)
    {t : Fin D.k} (ht : s ≤ (D.bag t).card)
    (hnone : ∀ v ∈ G.lowDeg s, ∀ A B, D.IsWellStructured G s k t A B → v ∉ A)
    (A B : Finset ℕ) : ¬ D.IsNonLeanWitness G k A B t t := by
  intro hw
  obtain ⟨A', B', hws⟩ := D.exists_isWellStructured hD hunbr hadh ht ⟨A, B, hw⟩
  obtain ⟨v, hv⟩ := hws.2.2.2.1
  exact hnone v (hws.2.2.1 hv) A' B' hws (Finset.mem_sdiff.mp hv).1

end TreeDecomp

end MinorDecomp
