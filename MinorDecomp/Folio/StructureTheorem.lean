module

public import MinorDecomp.Statement.Surface
public import MinorDecomp.Planar.Statement
import MinorDecomp.Maps.Surfaces
import MinorDecomp.Maps.BaseOps
import MinorDecomp.Wram.FastArithHook

/-!
# Global structure theorem for `K_h`-minor-free graphs (`[KTW, Theorem 16.3]`)

This file states the global structure theorem `[KTW, Theorem 16.3 and its preceding definition, v2]`
used in our formalization of **Lemma 14.1** (Section 14) of *Graph Minor Decomposition in
Almost-Linear Time* (version of November 27, 2026), in our `MinorDecomp` types, without importing
`GraphMinor`.

Main declarations:
- `deleteSimpleVerts G A`: the simple graph obtained from `G : SimpleGraph ℕ` by deleting all
  vertices in `A : Finset ℕ`.
- `KTWTheorem163Statement r a g v w`: the statement of the cited global structure theorem with
  computable bounds `r, a, g, v, w : ℕ → ℕ` (`1 ≤ w h`), producing a `TreeDecomp` of adhesion
  `≤ r h` and, for every node `t`, an apex set `A ⊆ D.bag t` (`|A| ≤ a h`) and an apex-free
  `AlmostEmbedding` (`AlmostEmbedding.IsAlmostEmbedding`) of `deleteSimpleVerts (D.torso J t) A` on
  `D.bag t \ A` with Euler genus `≤ g h`, at most `v h` vortices, and vortex bags of order `≤ w h`.
-/

namespace MinorDecomp

@[expose] public section

/-- The simple graph obtained from `G : SimpleGraph ℕ` by removing all vertices in `A`. -/
def deleteSimpleVerts (G : SimpleGraph ℕ) (A : Finset ℕ) : SimpleGraph ℕ where
  Adj u v := G.Adj u v ∧ u ∉ A ∧ v ∉ A
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun u ⟨h, _, _⟩ => G.loopless.irrefl u h⟩

/-- The global structure theorem for `K_h`-minor-free graphs cited in the proof of the
rows-or-clique step of Lemma 14.1 (`[KTW, Theorem 16.3 and its preceding definition, v2]`):

Given computable bounds `r, a, g, v, w : ℕ → ℕ` with `1 ≤ w h`, every finite simple
`K_h`-minor-free graph `J` admits a tree decomposition `D` of adhesion at most `r h` such that
every torso `D.torso J t` has an apex set `A ⊆ D.bag t` of size at most `a h` whose deletion
`deleteSimpleVerts (D.torso J t) A` on `D.bag t \ A` admits an apex-free `AlmostEmbedding` on a
closed surface of Euler genus `2 - χ ≤ g h`, with at most `v h` pairwise disjoint vortices and
vortex path bags of order at most `w h`. -/
def KTWTheorem163Statement (r a g v w : ℕ → ℕ) : Prop :=
  Computable r ∧ Computable a ∧ Computable g ∧ Computable v ∧ Computable w ∧
  (∀ h, 1 ≤ w h) ∧
  ∀ (h : ℕ) (J : Graph), J.IsSimple → ¬ (completeGraph h).HasMinor J →
    ∃ D : TreeDecomp, D.IsTreeDecomposition J ∧ D.AdhesionAtMost (r h) ∧
      ∀ t : Fin D.k, ∃ (A : Finset ℕ) (E : AlmostEmbedding),
        A ⊆ D.bag t ∧ A.card ≤ a h ∧
        E.apex = [] ∧
        E.IsAlmostEmbedding (deleteSimpleVerts (D.torso J t) A) (D.bag t \ A) ∧
        2 - E.map.eulerChar ≤ g h ∧
        E.vortices.length ≤ v h ∧
        ∀ W ∈ E.vortices, ∀ b ∈ W.bags, b.toFinset.card ≤ w h

end

public section

end

end MinorDecomp
