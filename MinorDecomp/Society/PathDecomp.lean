module

public import MinorDecomp.Statement.Graph
public import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Path decompositions

This file defines path decompositions of a `Graph` (and of a graph restricted to an active vertex
set `V`) as a list of bags `B_0, …, B_{t-1}` covering all vertices and edges with the interval
occurrence property.

## Main definitions
* `Graph.IsPathDecomposition`: a list of finset bags `B_0, …, B_{t-1}` forming a path decomposition
  of `G` (nonempty, single bag for the empty graph, bags inside `V(G)`, covering all vertices and
  edges, and interval occurrence for every vertex).
* `Graph.IsPathDecompositionOn`: path decomposition of a graph `G` with respect to an active vertex
  set `V`.
* `PathAdhesionAtMost`: every consecutive intersection `B_i ∩ B_{i+1}` has size at most `d`.
-/

namespace MinorDecomp

@[expose] public section

/-- A path decomposition of `G` with respect to an active vertex set `V`: a nonempty list of bags
`B_0, …, B_{t-1} ⊆ V` covering every vertex of `V` and every edge of `G`, such that the indices of
bags containing any vertex form an interval. -/
def Graph.IsPathDecompositionOn (G : Graph) (V : Finset ℕ) (B : List (Finset ℕ)) : Prop :=
  B ≠ [] ∧
  (∀ i : Fin B.length, B[i] ⊆ V) ∧
  (∀ v ∈ V, ∃ i : Fin B.length, v ∈ B[i]) ∧
  (∀ e ∈ G.edges, ∃ i : Fin B.length, e.1 ∈ B[i] ∧ e.2 ∈ B[i]) ∧
  ∀ v, ∀ i j l : Fin B.length, i ≤ j → j ≤ l → v ∈ B[i] → v ∈ B[l] → v ∈ B[j]

/-- A path decomposition of `G`: a nonempty list of bags `B_0, …, B_{t-1}` (single empty bag for
the empty graph) whose vertices lie in `V(G)`, covering every vertex and every edge of `G`, in
which the indices of the bags containing any vertex form an interval. -/
def Graph.IsPathDecomposition (G : Graph) (B : List (Finset ℕ)) : Prop :=
  B ≠ [] ∧
  (G.n = 0 → B.length = 1) ∧
  (∀ i : Fin B.length, B[i] ⊆ Finset.range G.n) ∧
  (∀ v < G.n, ∃ i : Fin B.length, v ∈ B[i]) ∧
  (∀ e ∈ G.edges, ∃ i : Fin B.length, e.1 ∈ B[i] ∧ e.2 ∈ B[i]) ∧
  ∀ v, ∀ i j l : Fin B.length, i ≤ j → j ≤ l → v ∈ B[i] → v ∈ B[l] → v ∈ B[j]

/-- Every consecutive bag intersection `B_i ∩ B_{i+1}` has size at most `d`. -/
def PathAdhesionAtMost (B : List (Finset ℕ)) (d : ℕ) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < B.length), (B[i]'(Nat.lt_of_succ_lt h) ∩ B[i + 1]'h).card ≤ d

end

public section

lemma Graph.IsPathDecomposition.of_on_range {G : Graph} {B : List (Finset ℕ)}
    (h : G.IsPathDecompositionOn (Finset.range G.n) B) (h0 : G.n = 0 → B.length = 1) :
    G.IsPathDecomposition B :=
  ⟨h.1, h0, h.2.1, fun v hv => h.2.2.1 v (Finset.mem_range.mpr hv), h.2.2.2.1, h.2.2.2.2⟩

end

end MinorDecomp
