module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Sym.Sym2

/-!
# Graphs, minor models and tree decompositions

This file defines the graph notions in the statement of Theorem 2.1 of M. Hajiaghayi and
M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), Section 2.1 ("Main results") and Section 4 ("Definitions and data representation"):

> Let `G` be the input graph, and let `N` denote its number of vertices plus its number of edges,
> the adjacency-list input size.

> An `H`-model gives disjoint connected vertex sets for the vertices of `H` and an original
> joining edge for each edge of `H`.

> A tree decomposition consists of a tree `T` and a vertex set `B_t`, called a bag, for each node
> `t` of `T`. The bags cover all vertices. Some bag contains both ends of each edge. For each
> vertex, the bags containing it induce a connected subtree. For the empty graph use a single
> empty bag. […] For an edge `tt'` of `T`, the adhesion set is `B_t ∩ B_{t'}`. The largest
> adhesion-set size is the adhesion of the tree, zero for a single bag. The torso at `t` is
> `G[B_t]` with each incident adhesion set made into a clique. It includes the added clique edges
> even if these are absent from the input graph.

How the definitions read the paper:

* A graph is given as the input of the algorithm: vertices `0, …, n - 1` and a list of edges,
  each a pair of ends. Edge number `j` is `edges[j]`, so edges are numbered in input order, as in
  Section 4 ("Number vertices, edges and incidences in input order"). The paper reads the input as
  adjacency lists. A program builds them from the edge list in time `O(N)` (the adjacency arrays of
  `WordRAM/Std`), so the time bounds are the same. The decomposition
  input and the target `H` are simple (`Graph.IsSimple`): no loops and no two edges with the same
  ends. The input of the society algorithm may have loops and parallel edges (`Graph.IsValid`).
* `Graph.adj` is the simple graph on `ℕ` of the adjacencies, used for connectivity and torsos.
* A minor model (`MinorModel`) lists a branch set of vertices of `G` for each vertex of `H`, and
  for each edge of `H` the number of an edge of `G` that joins the two branch sets.
* A tree decomposition (`TreeDecomp`) lists the bag of each node `0, …, k - 1` and the edges of
  the tree, each once and none a loop. Its tree is the simple graph of these edges on `Fin k`, and
  Mathlib's `SimpleGraph.IsTree` asks it to be connected and acyclic, so `k ≥ 1`. The empty graph
  has a single empty bag, as Section 4 asks.
* The torso at a node (`TreeDecomp.torso`) has the bag as vertex set. Two vertices of the bag
  are adjacent when they are adjacent in `G`, or both lie in the bag of a neighbour of the node.

The file also fixes how graphs, models and decompositions are written as lists of words.
-/

@[expose] public section

namespace MinorDecomp

/-- The edge `e` joins `u` and `v`: its ends are `u` and `v`, in either order. -/
def Joins (e : ℕ × ℕ) (u v : ℕ) : Prop :=
  (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)

/-- A finite graph given by adjacency lists: vertices `0, …, n - 1` and a list of edges, each a
pair of ends. Edge number `j` is `edges[j]`. -/
structure Graph where
  /-- The number of vertices. -/
  n : ℕ
  /-- The edges. Edge number `j` is `edges[j]`. -/
  edges : List (ℕ × ℕ)

namespace Graph

/-- The number of edges. -/
def m (G : Graph) : ℕ :=
  G.edges.length

/-- The input size `N = |V(G)| + |E(G)|` (Section 2.1). -/
def size (G : Graph) : ℕ :=
  G.n + G.m

/-- Edge number `j`. -/
def edge (G : Graph) (j : Fin G.m) : ℕ × ℕ :=
  G.edges[j.1]'j.2

/-- The ends of every edge are vertices. Loops and parallel edges are allowed. -/
def IsValid (G : Graph) : Prop :=
  ∀ e ∈ G.edges, e.1 < G.n ∧ e.2 < G.n

/-- The graph is simple: its edges have ends among the vertices, no edge is a loop, and no two
edges have the same ends. -/
def IsSimple (G : Graph) : Prop :=
  G.IsValid ∧ (∀ e ∈ G.edges, e.1 ≠ e.2) ∧ (G.edges.map fun e => s(e.1, e.2)).Nodup

/-- The adjacency of `G`, as a simple graph on `ℕ`: `u` and `v` are adjacent when they are
distinct and some edge joins them. -/
def adj (G : Graph) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ∃ e ∈ G.edges, Joins e u v
  symm := ⟨fun _ _ ⟨h, e, he, hj⟩ => ⟨Ne.symm h, e, he, Or.symm hj⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- The set `X` is connected in `G`: it is nonempty and the subgraph `G[X]` it induces is
connected. -/
def IsConnectedSet (G : Graph) (X : Set ℕ) : Prop :=
  (G.adj.induce X).Connected

end Graph

/-! ## Minor models -/

/-- An `H`-minor model in `G`: a branch set of vertices of `G` for each vertex of `H`
(`branch[x]` for vertex `x`), and for each edge of `H` the number of an edge of `G`
(`edge[j]` for edge number `j` of `H`). -/
structure MinorModel where
  /-- The branch set of vertex `x` of `H` is `branch[x]`. -/
  branch : List (List ℕ)
  /-- The edge of `G` for edge number `j` of `H` is edge number `edge[j]` of `G`. -/
  edge : List ℕ

namespace MinorModel

/-- The branch set of vertex `x` of `H`. -/
def branchSet (M : MinorModel) (x : ℕ) : Set ℕ :=
  {v | v ∈ M.branch.getD x []}

/-- `M` is an `H`-model in `G` (Section 4): the branch sets of the vertices of `H` are pairwise
disjoint, connected sets of vertices of `G`, and for each edge `xy` of `H` the chosen edge of `G`
has one end in the branch set of `x` and the other in the branch set of `y`. -/
def IsModel (H G : Graph) (M : MinorModel) : Prop :=
  M.branch.length = H.n ∧ M.edge.length = H.m ∧
  (∀ x < H.n, ∀ v ∈ M.branchSet x, v < G.n) ∧
  (∀ x < H.n, G.IsConnectedSet (M.branchSet x)) ∧
  (∀ x < H.n, ∀ y < H.n, x ≠ y → Disjoint (M.branchSet x) (M.branchSet y)) ∧
  ∀ j : Fin H.m, ∃ h : M.edge.getD j 0 < G.m,
    ∃ a ∈ M.branchSet (H.edge j).1, ∃ b ∈ M.branchSet (H.edge j).2,
      Joins (G.edge ⟨M.edge.getD j 0, h⟩) a b

end MinorModel

/-- `G` has an `H`-minor model, that is, `H` is a minor of `G`. -/
def Graph.HasMinor (H G : Graph) : Prop :=
  ∃ M : MinorModel, M.IsModel H G

/-! ## Tree decompositions and torsos -/

/-- A tree decomposition: the bag of each node `t = 0, …, k - 1` is `bags[t]`, and `treeEdges`
lists the edges of the tree, each a pair of nodes. -/
structure TreeDecomp where
  /-- The bag of node `t` is `bags[t]`. -/
  bags : List (List ℕ)
  /-- The edges of the tree, each a pair of nodes. -/
  treeEdges : List (ℕ × ℕ)

namespace TreeDecomp

/-- The number of nodes. -/
def k (D : TreeDecomp) : ℕ :=
  D.bags.length

/-- The bag `B_t` of node `t`. -/
def bag (D : TreeDecomp) (t : ℕ) : Finset ℕ :=
  (D.bags.getD t []).toFinset

/-- The tree, as a simple graph on the nodes. -/
def tree (D : TreeDecomp) : SimpleGraph (Fin D.k) where
  Adj s t := s ≠ t ∧ ∃ e ∈ D.treeEdges, Joins e s t
  symm := ⟨fun _ _ ⟨h, e, he, hj⟩ => ⟨Ne.symm h, e, he, Or.symm hj⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- `D` is a tree decomposition of `G` (Section 4): the list of tree edges has no loop and no
edge twice, its tree is a tree, the empty graph has a single bag ("For the empty graph use a single
empty bag"), the bags cover all vertices of `G` and contain only vertices of `G`, some bag contains
both ends of each edge, and for each vertex the nodes whose bags contain it induce a connected
subtree. -/
def IsTreeDecomposition (G : Graph) (D : TreeDecomp) : Prop :=
  (∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2) ∧
  (D.treeEdges.map fun e => s(e.1, e.2)).Nodup ∧ D.tree.IsTree ∧ (G.n = 0 → D.k = 1) ∧
  (∀ t : Fin D.k, ∀ v ∈ D.bag t, v < G.n) ∧
  (∀ v < G.n, ∃ t : Fin D.k, v ∈ D.bag t) ∧
  (∀ e ∈ G.edges, ∃ t : Fin D.k, e.1 ∈ D.bag t ∧ e.2 ∈ D.bag t) ∧
  ∀ v < G.n, (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Connected

/-- The adhesion of `D` is at most `a`: every adhesion set `B_s ∩ B_t` on a tree edge `st` has
at most `a` vertices. -/
def AdhesionAtMost (D : TreeDecomp) (a : ℕ) : Prop :=
  ∀ s t : Fin D.k, D.tree.Adj s t → (D.bag s ∩ D.bag t).card ≤ a

/-- The torso at node `t` (Section 4): the graph on the bag `B_t` in which two distinct vertices
are adjacent when they are adjacent in `G`, or both lie in an adhesion set `B_t ∩ B_s` of a
neighbour `s` of `t`. Its vertex set is `D.bag t`. -/
def torso (G : Graph) (D : TreeDecomp) (t : Fin D.k) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ u ∈ D.bag t ∧ v ∈ D.bag t ∧
    (G.adj.Adj u v ∨ ∃ s : Fin D.k, D.tree.Adj t s ∧ u ∈ D.bag s ∧ v ∈ D.bag s)
  symm := ⟨fun _ _ ⟨h, hu, hv, h'⟩ =>
    ⟨Ne.symm h, hv, hu, h'.imp G.adj.adj_symm fun ⟨s, hs, hu, hv⟩ => ⟨s, hs, hv, hu⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

end TreeDecomp

/-! ## Words -/

/-- A list of words, written with its length first. -/
def encList (l : List ℕ) : List ℕ :=
  l.length :: l

/-- A list of lists of words, written with its length first, then each list with its length. -/
def encLists (ls : List (List ℕ)) : List ℕ :=
  ls.length :: ls.flatMap encList

/-- A list of pairs of words, written with its length first, then each pair. -/
def encPairs (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.length :: ps.flatMap fun p => [p.1, p.2]

/-- The graph written as a list of words: `n`, `m`, then the ends of each edge in order. This is
the input of the decomposition algorithm. -/
def Graph.encode (G : Graph) : List ℕ :=
  G.n :: encPairs G.edges

/-- The model written as words: the branch sets, then the edge numbers. -/
def MinorModel.encode (M : MinorModel) : List ℕ :=
  encLists M.branch ++ encList M.edge

/-- The tree decomposition written as words: the bags, then the tree edges. -/
def TreeDecomp.encode (D : TreeDecomp) : List ℕ :=
  encLists D.bags ++ encPairs D.treeEdges

end MinorDecomp
