module

public import MinorDecomp.Society.Improper
public import Mathlib.Data.Set.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Target statement of Graph Minors IX (6.1) in our types

This file states the form of Robertson and Seymour, *Graph Minors. IX. Disjoint crossed paths*,
J. Combin. Theory Ser. B **49** (1990), (6.1), that the proof of Lemma 8.1
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026) invokes:

> Each nonempty set off `Ω` has at least four neighbours in `T`. We use Robertson and Seymour,
> Graph Minors IX (6.1) `[RS9]`, in the rendition terminology of KTW immediately before Lemma 3.6
> `[KTW, v2]`: a `3`-connected, internally four-connected society with no crooked transaction of
> order `u`, even one whose paths may have internal vertices in `Ω`, for an integer `u` of at least
> four, has a cylindrical rendition of depth at most `3u + 7`. The four-neighbour condition implies
> both connectivity conditions. Delete loops and retain one copy of each edge, apply the result to
> the resulting simple graph, and then return each parallel copy to its own edge group.

## Comparison of hypotheses with `GraphMinor.GM09.theorem_6_1`

The library theorem `GraphMinor.GM09.theorem_6_1` requires:
1. `2 ≤ p` and `p ≠ 3` — implied by `4 ≤ u` (with `p = u`).
2. `S.IsKConnected 3` — implied by the four-neighbour condition (`Society.FourNeighbour`), which
   implies `S.IsKConnected 4` (proved in `MinorDecomp/Bridge/Society.lean`).
3. `S.IsInternallyKConnected 4` — implied by `Society.FourNeighbour` (via `S.IsKConnected 4`).
4. `∀ P_set, S.IsCrookedTransaction P_set → P_set.ncard ≠ p` — **mismatch at `p = u`**.
   In `GraphMinor.GM09`, `Ω`-paths are allowed to have internal vertices in `Ω`, whereas our
   `Transaction.IsTransaction` (following `[TW24, KTW]` and Lemma 8.1) requires *proper*
   paths (`∀ v ∈ P.inner, v ∉ S.sites`). A valid simple society satisfying `Society.FourNeighbour`
   with no *proper* crooked transaction of order `u` can still have an *improper* (`GM09`) crooked
   transaction of order `u`.

Accordingly, the target statement is `RS9ImproperStatement`. It excludes *improper*
(`GM09`-style) crooked transactions of order `u` (`Transaction.IsImproperTransaction`), which
directly matches `GM09.theorem_6_1` at `p = u` and is what the proof of Lemma 12.1
(`CrookedPaths`) certifies on a miss.
-/

@[expose] public section

namespace MinorDecomp

/-! ## The four-neighbour condition -/

namespace Society

/-- The open neighbourhood of a vertex set `U` in the graph of `S`: vertices of `S` outside `U`
that are adjacent to at least one vertex of `U`. -/
def nbrs (S : Society) (U : Set ℕ) : Set ℕ :=
  {w | w < S.graph.n ∧ w ∉ U ∧ ∃ u ∈ U, S.graph.adj.Adj u w}

/-- The four-neighbour condition of Lemma 8.1: every nonempty set of vertices of
`S` disjoint from `S.sites` has at least four neighbours in `S`. -/
def FourNeighbour (S : Society) : Prop :=
  ∀ U : Set ℕ, U.Nonempty → (∀ u ∈ U, u < S.graph.n ∧ u ∉ S.sites) → 4 ≤ (S.nbrs U).ncard

end Society

/-! ## Target statements of Graph Minors IX (6.1) -/

/-- The statement of Lemma 8.1 excluding improper (`GM09`-style) crooked transactions of order
`u`, matching the exact hypothesis of `GraphMinor.GM09.theorem_6_1` at `p = u` and the miss
guarantee actually established in the proof of Lemma 12.1. -/
def RS9ImproperStatement : Prop :=
  ∀ (S : Society) (u : ℕ), S.IsValid → S.graph.IsSimple → S.FourNeighbour → 4 ≤ u →
    (∀ T : Transaction, T.IsImproperTransaction S → T.IsCrooked S.sites → T.paths.length ≠ u) →
    ∃ R : Rendition, R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S (3 * u + 7)

end MinorDecomp
