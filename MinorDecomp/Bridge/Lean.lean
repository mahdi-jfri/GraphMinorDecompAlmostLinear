module

public import MinorDecomp.Bridge.Menger
public import MinorDecomp.Lean.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Disjoint paths inside a lean bag

This file proves the Menger consequence of `h`-leanness inside a single bag of an `h`-lean tree
decomposition, as used in M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in
Almost-Linear Time* (version of November 27, 2026):

* Section 2 ("The two algorithms"): "In a lean bag, equal-sized sets up to a fixed
  threshold link by disjoint paths."
* Section 5 ("A linkage condition on the bags", inequality `(1)` / `eq:lean-side`):
  "Otherwise leanness at `B` gives `s + 1` disjoint paths through `X ∩ Y`."

Main results:
* `TreeDecomp.IsLean.hasDisjointPaths_same_bag`: for `X₁, X₂ ⊆ D.bag t` in an `h`-lean
  decomposition `D` of `G`, `G.HasDisjointPaths X₁ X₂ (min h (min X₁.card X₂.card))`.
* `TreeDecomp.IsLean.hasDisjointPaths_same_bag_of_le` and
  `TreeDecomp.IsLean.hasDisjointPaths_same_bag_equal`: the threshold and equal-sized corollaries.
-/

public section

namespace MinorDecomp

/-- In an `h`-lean tree decomposition `D` of `G`, any two subsets `X₁, X₂` of a single bag `D.bag t`
are linked by `min h (min X₁.card X₂.card)` pairwise vertex-disjoint paths in `G`.

Derived from `TreeDecomp.IsLean.no_small_separator_same_bag` via Menger's theorem
(`Graph.exists_disjointPaths_of_separator`). -/
theorem TreeDecomp.IsLean.hasDisjointPaths_same_bag {G : Graph} {h : ℕ} {D : TreeDecomp}
    (hlean : D.IsLean G h) (t : Fin D.k) {X₁ X₂ : Finset ℕ}
    (h₁ : X₁ ⊆ D.bag t) (h₂ : X₂ ⊆ D.bag t) :
    G.HasDisjointPaths X₁ X₂ (min h (min X₁.card X₂.card)) := by
  have h₁_range : X₁ ⊆ Finset.range G.n := fun v hv =>
    Finset.mem_range.mpr (hlean.1.2.2.2.2.1 t v (h₁ hv))
  exact Graph.exists_disjointPaths_of_separator hlean.1.graph_isValid h₁_range
    fun _ hS => hlean.no_small_separator_same_bag t h₁ h₂ hS

/-- Any two subsets `X₁, X₂` of a single bag of an `h`-lean decomposition with size at least `k ≤ h`
are linked by `k` pairwise vertex-disjoint paths in `G`. -/
theorem TreeDecomp.IsLean.hasDisjointPaths_same_bag_of_le {G : Graph} {h : ℕ} {D : TreeDecomp}
    (hlean : D.IsLean G h) (t : Fin D.k) {X₁ X₂ : Finset ℕ}
    (h₁ : X₁ ⊆ D.bag t) (h₂ : X₂ ⊆ D.bag t) {k : ℕ}
    (hkh : k ≤ h) (hk₁ : k ≤ X₁.card) (hk₂ : k ≤ X₂.card) :
    G.HasDisjointPaths X₁ X₂ k :=
  (hlean.hasDisjointPaths_same_bag t h₁ h₂).mono_k (le_min hkh (le_min hk₁ hk₂))

/-- "In a lean bag, equal-sized sets up to a fixed threshold link by disjoint paths" (Section 2): if
`X₁, X₂ ⊆ D.bag t` satisfy `X₁.card = k`, `X₂.card = k`, and `k ≤ h`, then `G` has `k` pairwise
vertex-disjoint `(X₁, X₂)`-paths. -/
theorem TreeDecomp.IsLean.hasDisjointPaths_same_bag_equal {G : Graph} {h : ℕ} {D : TreeDecomp}
    (hlean : D.IsLean G h) (t : Fin D.k) {X₁ X₂ : Finset ℕ}
    (h₁ : X₁ ⊆ D.bag t) (h₂ : X₂ ⊆ D.bag t) {k : ℕ}
    (hkh : k ≤ h) (hk₁ : X₁.card = k) (hk₂ : X₂.card = k) :
    G.HasDisjointPaths X₁ X₂ k :=
  hlean.hasDisjointPaths_same_bag_of_le t h₁ h₂ hkh hk₁.ge hk₂.ge

end MinorDecomp
