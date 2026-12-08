module

public import MinorDecomp.Statement.Society
public import MinorDecomp.Society.Depth
public import MinorDecomp.Society.OrderedBags
public import MinorDecomp.TreeDecomp.Basic
public import MinorDecomp.Planar.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Section 9 definitions: augmented society, permitted pairs, and Wagner's theorem

This file defines the basic objects of Section 9 ("Finding a vortex boundary in the reduced
society") of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

1. **Augmented society graph `F_0`** (`rimAugGraph J Ω`, Theorem 9.1):
   adds a separately flagged cycle `C_Ω` through `Ω` (edge numbers `J.m, …, J.m + |Ω| - 1`) and
   an outer hub vertex `outerHub J = J.n` adjacent to every society vertex of `Ω` (edge numbers
   `J.m + |Ω|, …, J.m + 2|Ω| - 1`).
2. **Theorem 9.1 hypotheses** (`FourNeighbourOff`, `SmallBoundaryBagBound`, `rimParam`,
   `RimHypotheses`).
3. **Vertex-induced residuals and permitted pairs** (`residualGraph`, `edgeSubsetGraph`,
   `exteriorWithHub`, `IsSimpleCycleCopies`, `IsPermittedPair`):
   in a vertex-induced residual `F` of `F_0` on surviving vertices `V_F`, a cycle `C` (with copy
   list `E_C`) and an inside subgraph `H = (W, E_H)` satisfying all conditions of Theorem 9.1,
   where every vertex of `W` retains all its `F_0`-neighbours in `V_F`, and the exterior planarity
   test runs on `F`.
4. **Wagner's theorem interface** (`WagnerStatement`): every simple graph with no `K_5` minor and
   no `K_{3,3}` minor embeds in the sphere (`Graph.EmbedsIn 2 True`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Augmented graph `F_0` of Theorem 9.1 -/

/-- The outer hub vertex `z₀ = J.n` added to `J` in Theorem 9.1. -/
def outerHub (J : Graph) : ℕ := J.n

/-- The fresh inner hub vertex `z_in = J.n + 1` added on `C` in the exterior planarity test
(Theorem 9.1). -/
def freshHub (J : Graph) : ℕ := J.n + 1

/-- The separately flagged cycle edges through `Ω` in cyclic order (Theorem 9.1). -/
def flaggedCycleEdges (Ω : List ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun i : Fin Ω.length =>
    (Ω[i], Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (Fin.pos i)))

/-- The outer-hub spoke edges joining `outerHub J = J.n` to each society vertex of `Ω`
(Theorem 9.1). -/
def outerHubEdges (J : Graph) (Ω : List ℕ) : List (ℕ × ℕ) :=
  Ω.map fun v => (J.n, v)

/-- The augmented graph `F_0` of Theorem 9.1: `J` plus the separately flagged
cycle `C_Ω` through `Ω` (indices `J.m .. J.m + |Ω| - 1`) and the outer hub `J.n` adjacent to
every society vertex of `Ω` (indices `J.m + |Ω| .. J.m + 2|Ω| - 1`). -/
def rimAugGraph (J : Graph) (Ω : List ℕ) : Graph where
  n := J.n + 1
  edges := J.edges ++ flaggedCycleEdges Ω ++ outerHubEdges J Ω

/-! ## Hypotheses of Theorem 9.1 -/

/-- The four-neighbour condition of Theorem 9.1: every nonempty subset of `V(J) \ Ω`
has at least four neighbours in `J`. -/
def FourNeighbourOff (J : Graph) (Ω : List ℕ) : Prop :=
  ∀ U : Finset ℕ, U.Nonempty → U ⊆ Finset.range J.n \ Ω.toFinset → 4 ≤ (J.openNbr U).card

/-- Undirected clique edge list on a finite vertex set `S : Finset ℕ` (all ordered pairs `(u, v)`
with `u, v ∈ S` and `u ≠ v`). -/
noncomputable def rimCliqueEdges (S : Finset ℕ) : List (ℕ × ℕ) :=
  let L := S.toList
  L.flatMap fun u => L.filterMap fun v => if u ≠ v then some (u, v) else none

/-- The small-boundary bag-order hypothesis of Theorem 9.1: for every
`U ⊆ V(J) \ Ω` with `S = N_J(U)` and `|S| ≤ 2d + 1`, the graph `J[U ∪ S] + K_S` admits a tree
decomposition with every bag of order at most `b`. -/
def SmallBoundaryBagBound (J : Graph) (Ω : List ℕ) (d b : ℕ) : Prop :=
  ∀ U : Finset ℕ, U ⊆ Finset.range J.n \ Ω.toFinset →
    let S := J.openNbr U
    S.card ≤ 2 * d + 1 →
    ∃ D : TreeDecomp,
      D.IsTreeDecompositionOn (U ∪ S) (TreeDecomp.edgesIn J (U ∪ S) ++ rimCliqueEdges S) ∧
      ∀ t : Fin D.k, (D.bag t).card ≤ b

/-- Parameter `p = 1 + max {3(2d + 1), b}` of Theorem 9.1. -/
def rimParam (d b : ℕ) : ℕ :=
  1 + max (3 * (2 * d + 1)) b

/-- All hypotheses of **Theorem 9.1 (Finding a vortex boundary)**. -/
def RimHypotheses (J : Graph) (Ω : List ℕ) (d b : ℕ) : Prop :=
  (Society.mk J Ω).IsValid ∧
  4 ≤ Ω.length ∧
  (∃ R : Rendition, R.IsRendition ⟨J, Ω⟩ ∧ R.IsCylindrical ∧ R.DepthAtMost ⟨J, Ω⟩ d) ∧
  ¬ (rimAugGraph J Ω).EmbedsIn 2 True ∧
  FourNeighbourOff J Ω ∧
  SmallBoundaryBagBound J Ω d b

/-! ## Vertex-induced residuals, inside subgraphs, exterior with hub, and permitted pairs -/

/-- The subgraph of `G` keeping vertex range `G.n` and exactly the edge copies whose indices
belong to `E : Finset ℕ`. -/
def edgeSubsetGraph (G : Graph) (E : Finset ℕ) : Graph where
  n := G.n
  edges := (List.finRange G.m).filterMap fun j => if j.1 ∈ E then some (G.edge j) else none

/-- The vertex-induced residual of `F₀` on surviving vertices `V_F ⊆ Finset.range F₀.n`,
retaining original vertex IDs `0, …, F₀.n - 1` and all edges of `F₀` with both ends in `V_F`. -/
def residualGraph (F₀ : Graph) (V_F : Finset ℕ) : Graph where
  n := F₀.n
  edges := TreeDecomp.edgesIn F₀ V_F

/-- The exterior graph of a candidate pair `(C, W, E_H)` in the residual `F = F_0[V_F]` together
with a fresh hub `freshHub J = J.n + 1` adjacent to all vertices of `C` (Theorem 9.1).

It keeps every surviving edge copy `j` of `F_0` outside `E_H` whose endpoints both lie in
`V_F \ (W \ C.toFinset)`, plus one spoke `(J.n + 1, c)` for each `c ∈ C`. -/
def exteriorWithHub (J : Graph) (Ω : List ℕ) (V_F : Finset ℕ) (C : List ℕ)
    (W E_H : Finset ℕ) : Graph :=
  let F₀ := rimAugGraph J Ω
  let V_ext := V_F \ (W \ C.toFinset)
  { n := J.n + 2
    edges :=
      ((List.finRange F₀.m).filterMap fun j =>
        let e := F₀.edge j
        if j.1 ∉ E_H ∧ e.1 ∈ V_ext ∧ e.2 ∈ V_ext then some e else none) ++
      C.map fun c => (freshHub J, c) }

/-- `(C, E_C)` is a simple cycle of length at least `4` in `F₀` on surviving vertices `V_F`, using
only edge copies with index `< maxEdge`. -/
def IsSimpleCycleCopies (F₀ : Graph) (maxEdge : ℕ) (V_F : Finset ℕ) (C E_C : List ℕ) : Prop :=
  4 ≤ C.length ∧
  C.Nodup ∧
  (∀ v ∈ C, v ∈ V_F ∧ v < F₀.n) ∧
  E_C.length = C.length ∧
  E_C.Nodup ∧
  ∀ i : Fin C.length,
    ∃ h : E_C.getD i.1 0 < F₀.m,
      E_C.getD i.1 0 < maxEdge ∧
      Joins (F₀.edge ⟨E_C.getD i.1 0, h⟩) C[i]
        (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)))

/-- **Permitted pair** in a vertex-induced residual `F = F_0[V_F]` of `F_0 = rimAugGraph J Ω`
(Section 9, "Finding the two sets", and Theorem 9.1):

* `(C, E_C)` is a simple cycle of at least `4` society vertices in `J` plus its flagged cycle `C_Ω`,
  with vertices in `V_F ∩ V(J)` and distinct edge copy identifiers `< J.m + |Ω|`;
* `H = (W, E_H)` is a subgraph of `J` with `C ⊆ W ⊆ V_F ∩ V(J)`;
* every vertex in `W \ C` avoids `Ω` and has all its original edges in `E_H`;
* no copy in `E_C` belongs to `E_H`;
* every vertex of `W` retains all its `F_0`-neighbours in `V_F`;
* the society `(H, C)` has depth at most `d` in the cyclic order of `C`;
* erasing `E_H` and `W \ C` from `F` and adding a fresh hub adjacent to `C` yields a planar graph. -/
def IsPermittedPair (J : Graph) (Ω : List ℕ) (d : ℕ) (V_F : Finset ℕ)
    (C E_C : List ℕ) (W E_H : Finset ℕ) : Prop :=
  let F₀ := rimAugGraph J Ω
  IsSimpleCycleCopies F₀ (J.m + Ω.length) V_F C E_C ∧
  (∀ v ∈ C, v < J.n) ∧
  W ⊆ V_F ∧
  (∀ v ∈ W, v < J.n) ∧
  C.toFinset ⊆ W ∧
  (∀ v ∈ W, v ∉ C → v ∉ Ω) ∧
  (∀ j ∈ E_H, ∃ h : j < J.m, (J.edge ⟨j, h⟩).1 ∈ W ∧ (J.edge ⟨j, h⟩).2 ∈ W) ∧
  Disjoint E_H E_C.toFinset ∧
  (∀ j : Fin J.m,
    (((J.edge j).1 ∈ W ∧ (J.edge j).1 ∉ C) ∨ ((J.edge j).2 ∈ W ∧ (J.edge j).2 ∉ C)) →
      j.1 ∈ E_H) ∧
  (∀ v ∈ W, ∀ u < F₀.n, F₀.adj.Adj v u → u ∈ V_F) ∧
  (Society.mk (edgeSubsetGraph J E_H) C).depth ≤ d ∧
  (exteriorWithHub J Ω V_F C W E_H).EmbedsIn 2 True

/-- **Wagner's theorem** (Kuratowski's theorem in minor form, used in Claims 9.C–9.E and Theorem
9.1): every simple graph excluding `K_5` (`completeGraph 5`) and `K_{3,3}` (`completeBipartite 3 3`)
as minors embeds in the sphere (`Graph.EmbedsIn 2 True`). -/
def WagnerStatement : Prop :=
  ∀ G : Graph, G.IsSimple →
    ¬ (completeGraph 5).HasMinor G →
    ¬ (completeBipartite 3 3).HasMinor G →
    G.EmbedsIn 2 True

end

/-! ## Basic structural lemmas -/

public section

@[simp] theorem flaggedCycleEdges_length (Ω : List ℕ) :
    (flaggedCycleEdges Ω).length = Ω.length := by
  simp [flaggedCycleEdges]

@[simp] theorem outerHubEdges_length (J : Graph) (Ω : List ℕ) :
    (outerHubEdges J Ω).length = Ω.length := by
  simp [outerHubEdges]

@[simp] theorem rimAugGraph_n (J : Graph) (Ω : List ℕ) :
    (rimAugGraph J Ω).n = J.n + 1 := rfl

theorem rimAugGraph_m (J : Graph) (Ω : List ℕ) :
    (rimAugGraph J Ω).m = J.m + Ω.length + Ω.length := by
  simp [rimAugGraph, Graph.m]; omega

theorem mem_flaggedCycleEdges_iff {Ω : List ℕ} {e : ℕ × ℕ} :
    e ∈ flaggedCycleEdges Ω ↔
      ∃ i : Fin Ω.length, e = (Ω[i], Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (Fin.pos i))) := by
  simp [flaggedCycleEdges, eq_comm]

theorem mem_outerHubEdges_iff {J : Graph} {Ω : List ℕ} {e : ℕ × ℕ} :
    e ∈ outerHubEdges J Ω ↔ ∃ v ∈ Ω, e = (J.n, v) := by
  simp [outerHubEdges, eq_comm]

theorem rimAugGraph_isValid {J : Graph} {Ω : List ℕ} (hS : (Society.mk J Ω).IsValid) :
    (rimAugGraph J Ω).IsValid := by
  obtain ⟨hJ, _, hΩlt⟩ := hS
  dsimp only at hJ hΩlt
  intro e he
  simp only [rimAugGraph_n]
  simp only [rimAugGraph, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨h1, h2⟩ := hJ e he
    exact ⟨by omega, by omega⟩
  · rw [mem_flaggedCycleEdges_iff] at he
    obtain ⟨i, rfl⟩ := he
    have h1 := hΩlt (Ω[i.1]'i.2) (List.getElem_mem i.2)
    have h2 := hΩlt (Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (Fin.pos i))) (List.getElem_mem _)
    exact ⟨by simp [Fin.getElem_fin]; omega, by omega⟩
  · rw [mem_outerHubEdges_iff] at he
    obtain ⟨v, hv, rfl⟩ := he
    have := hΩlt v hv
    exact ⟨by omega, by omega⟩

theorem rimAugGraph_edge_orig {J : Graph} {Ω : List ℕ} {j : ℕ} (hj : j < J.m) :
    (rimAugGraph J Ω).edge ⟨j, by rw [rimAugGraph_m]; omega⟩ = J.edge ⟨j, hj⟩ := by
  simp only [Graph.edge, rimAugGraph]
  have hj' : j < J.edges.length := hj
  rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left hj']
  rfl

theorem rimAugGraph_edge_flagged {J : Graph} {Ω : List ℕ} {i : ℕ} (hi : i < Ω.length) :
    (rimAugGraph J Ω).edge ⟨J.m + i, by rw [rimAugGraph_m]; omega⟩ =
      (Ω[i]'hi, Ω[(i + 1) % Ω.length]'(Nat.mod_lt _ (by omega))) := by
  simp only [Graph.edge, rimAugGraph]
  rw [List.getElem_append_left (by simp [Graph.m]; omega),
      List.getElem_append_right (by simp [Graph.m])]
  simp [flaggedCycleEdges, Graph.m]

theorem rimAugGraph_edge_hub {J : Graph} {Ω : List ℕ} {i : ℕ} (hi : i < Ω.length) :
    (rimAugGraph J Ω).edge ⟨J.m + Ω.length + i, by rw [rimAugGraph_m]; omega⟩ =
      (J.n, Ω[i]'hi) := by
  simp only [Graph.edge, rimAugGraph]
  rw [List.getElem_append_right (by simp [Graph.m])]
  simp [outerHubEdges, Graph.m]

theorem rimAugGraph_adj_of_J {J : Graph} {Ω : List ℕ} {u v : ℕ} (h : J.adj.Adj u v) :
    (rimAugGraph J Ω).adj.Adj u v := by
  obtain ⟨hne, e, he, hj⟩ := h
  exact ⟨hne, e, List.mem_append_left _ (List.mem_append_left _ he), hj⟩

theorem rimAugGraph_adj_iff {J : Graph} {Ω : List ℕ} {u v : ℕ} :
    (rimAugGraph J Ω).adj.Adj u v ↔
      J.adj.Adj u v ∨
      (u ≠ v ∧ ∃ i : Fin Ω.length,
        Joins (Ω[i], Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (Fin.pos i))) u v) ∨
      (u ≠ v ∧ ((u = J.n ∧ v ∈ Ω) ∨ (v = J.n ∧ u ∈ Ω))) := by
  simp only [Graph.adj, rimAugGraph, List.mem_append]
  constructor
  · rintro ⟨hne, e, (he | he) | he, hj⟩
    · exact Or.inl ⟨hne, e, he, hj⟩
    · rw [mem_flaggedCycleEdges_iff] at he
      obtain ⟨i, rfl⟩ := he
      exact Or.inr (Or.inl ⟨hne, i, hj⟩)
    · rw [mem_outerHubEdges_iff] at he
      obtain ⟨w, hw, rfl⟩ := he
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨hne, Or.inl ⟨rfl, hw⟩⟩)
      · exact Or.inr (Or.inr ⟨hne, Or.inr ⟨rfl, hw⟩⟩)
  · rintro (⟨hne, e, he, hj⟩ | ⟨hne, i, hj⟩ | ⟨hne, ⟨rfl, hv⟩ | ⟨rfl, hu⟩⟩)
    · exact ⟨hne, e, Or.inl (Or.inl he), hj⟩
    · exact ⟨hne, _, Or.inl (Or.inr (mem_flaggedCycleEdges_iff.mpr ⟨i, rfl⟩)), hj⟩
    · exact ⟨hne, (J.n, v), Or.inr (mem_outerHubEdges_iff.mpr ⟨v, hv, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, (J.n, u), Or.inr (mem_outerHubEdges_iff.mpr ⟨u, hu, rfl⟩), Or.inr ⟨rfl, rfl⟩⟩

theorem mem_rimCliqueEdges_iff {S : Finset ℕ} {e : ℕ × ℕ} :
    e ∈ rimCliqueEdges S ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 := by
  simp only [rimCliqueEdges, List.mem_flatMap, List.mem_filterMap, Finset.mem_toList]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    split_ifs at h with hne
    simp only [Option.some.injEq] at h
    subst h; exact ⟨hu, hv, hne⟩
  · rintro ⟨h1, h2, hne⟩
    exact ⟨e.1, h1, e.2, h2, by simp [hne]⟩

theorem edgeSubsetGraph_isValid {G : Graph} (hG : G.IsValid) (E : Finset ℕ) :
    (edgeSubsetGraph G E).IsValid := by
  intro e he
  simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and] at he
  obtain ⟨j, hj⟩ := he
  split_ifs at hj with hmem
  simp only [Option.some.injEq] at hj
  subst hj
  exact hG (G.edge j) (List.getElem_mem j.2)

theorem edgeSubsetGraph_adj_iff {G : Graph} {E : Finset ℕ} {u v : ℕ} :
    (edgeSubsetGraph G E).adj.Adj u v ↔
      u ≠ v ∧ ∃ j : Fin G.m, j.1 ∈ E ∧ Joins (G.edge j) u v := by
  simp only [Graph.adj, edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨hne, e, ⟨j, hj⟩, hJ⟩
    split_ifs at hj with hmem
    simp only [Option.some.injEq] at hj
    subst hj
    exact ⟨hne, j, hmem, hJ⟩
  · rintro ⟨hne, j, hmem, hJ⟩
    exact ⟨hne, G.edge j, ⟨j, by simp [hmem]⟩, hJ⟩

theorem edgeSubsetGraph_adj_le {G : Graph} {E : Finset ℕ} :
    (edgeSubsetGraph G E).adj ≤ G.adj := by
  intro u v h
  rw [edgeSubsetGraph_adj_iff] at h
  obtain ⟨hne, j, _, hJ⟩ := h
  exact ⟨hne, G.edge j, List.getElem_mem j.2, hJ⟩

theorem residualGraph_isValid {F₀ : Graph} (hF₀ : F₀.IsValid) (V_F : Finset ℕ) :
    (residualGraph F₀ V_F).IsValid := by
  intro e he
  rw [residualGraph, TreeDecomp.mem_edgesIn] at he
  exact hF₀ e he.1

theorem residualGraph_adj_iff {F₀ : Graph} {V_F : Finset ℕ} {u v : ℕ} :
    (residualGraph F₀ V_F).adj.Adj u v ↔ u ∈ V_F ∧ v ∈ V_F ∧ F₀.adj.Adj u v := by
  simp only [Graph.adj, residualGraph, TreeDecomp.mem_edgesIn]
  constructor
  · rintro ⟨hne, e, ⟨he, h1, h2⟩, hJ⟩
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2, hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨h2, h1, hne, e, he, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨hu, hv, hne, e, he, hJ⟩
    refine ⟨hne, e, ⟨he, ?_, ?_⟩, hJ⟩
    · rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

theorem exteriorWithHub_isValid {J : Graph} {Ω : List ℕ} (hS : (Society.mk J Ω).IsValid)
    {V_F : Finset ℕ} {C : List ℕ} (hC : ∀ v ∈ C, v < J.n) (W E_H : Finset ℕ) :
    (exteriorWithHub J Ω V_F C W E_H).IsValid := by
  have hF₀ := rimAugGraph_isValid hS
  intro e he
  simp only [exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange,
    true_and, List.mem_map] at he
  rcases he with ⟨j, hj⟩ | ⟨c, hc, rfl⟩
  · split_ifs at hj with hcnd
    simp only [Option.some.injEq] at hj
    subst hj
    obtain ⟨h1, h2⟩ := hF₀ ((rimAugGraph J Ω).edge j) (List.getElem_mem j.2)
    simp only [rimAugGraph_n] at h1 h2
    change ((rimAugGraph J Ω).edge j).1 < J.n + 2 ∧ ((rimAugGraph J Ω).edge j).2 < J.n + 2
    exact ⟨by omega, by omega⟩
  · change freshHub J < J.n + 2 ∧ c < J.n + 2
    exact ⟨by unfold freshHub; omega, by have := hC c hc; omega⟩

/-- Any permitted pair in `F_0` itself (with `V_F = Finset.range (rimAugGraph J Ω).n`) has
intactness automatically satisfied. -/
theorem isPermittedPair_full_iff {J : Graph} {Ω : List ℕ} (hS : (Society.mk J Ω).IsValid)
    {d : ℕ} {C E_C : List ℕ} {W E_H : Finset ℕ} :
    IsPermittedPair J Ω d (Finset.range (rimAugGraph J Ω).n) C E_C W E_H ↔
      IsSimpleCycleCopies (rimAugGraph J Ω) (J.m + Ω.length)
        (Finset.range (rimAugGraph J Ω).n) C E_C ∧
      (∀ v ∈ C, v < J.n) ∧
      (∀ v ∈ W, v < J.n) ∧
      C.toFinset ⊆ W ∧
      (∀ v ∈ W, v ∉ C → v ∉ Ω) ∧
      (∀ j ∈ E_H, ∃ h : j < J.m, (J.edge ⟨j, h⟩).1 ∈ W ∧ (J.edge ⟨j, h⟩).2 ∈ W) ∧
      Disjoint E_H E_C.toFinset ∧
      (∀ j : Fin J.m,
        (((J.edge j).1 ∈ W ∧ (J.edge j).1 ∉ C) ∨ ((J.edge j).2 ∈ W ∧ (J.edge j).2 ∉ C)) →
          j.1 ∈ E_H) ∧
      (Society.mk (edgeSubsetGraph J E_H) C).depth ≤ d ∧
      (exteriorWithHub J Ω (Finset.range (rimAugGraph J Ω).n) C W E_H).EmbedsIn 2 True := by
  have _ := hS
  unfold IsPermittedPair
  constructor
  · rintro ⟨h1, h2, _, h4, h5, h6, h7, h8, h9, _, h11, h12⟩
    exact ⟨h1, h2, h4, h5, h6, h7, h8, h9, h11, h12⟩
  · rintro ⟨h1, h2, h4, h5, h6, h7, h8, h9, h11, h12⟩
    refine ⟨h1, h2, fun v hv => Finset.mem_range.mpr (by rw [rimAugGraph_n]; have := h4 v hv; omega),
      h4, h5, h6, h7, h8, h9, fun _ _ u hu _ => Finset.mem_range.mpr hu, h11, h12⟩

end

end MinorDecomp
