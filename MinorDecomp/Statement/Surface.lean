module

public import MinorDecomp.Statement.Graph
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Surfaces, almost embeddings and the decomposition

This file defines the surface notions in Theorem 2.1 of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026), and the
output of the decomposition algorithm. Section 4 ("Definitions and data representation") reads:

> For a nonnegative integer `h`, a surface has Euler genus `2h` for `h` handles and `h` for `h`
> crosscaps. We use closed surfaces and surfaces obtained from them by removing open disks.

> For a graph `J`, let `b` denote the number of vortices in an almost embedding. The almost
> embedding supplies an apex set `A`, a surface `Σ`, and subgraphs `J_0, …, J_b` covering `J - A`.
> The base `J_0` is embedded without crossings. For each vortex index `i`, a closed disk meets the
> embedded base exactly in the vertices of `V(J_0) ∩ V(J_i)`. Write `Ω_i` for their supplied
> cyclic order on its boundary. The closed disks are pairwise disjoint, and so are the vortex
> graphs `J_i`. A path decomposition of each `J_i` has one bag per vertex in a linearization of
> `Ω_i`. The bag of a vertex contains it. All vertices satisfy the usual connected-occurrence
> condition. The bounds concern `|A|`, Euler genus, `b`, and maximum bag size [DFHT05, Definition
> 5.2].

## Surfaces as maps

A surface and a graph drawn in it are given combinatorially, as a *map*: a finite set of flags
with three permutations `τ₀, τ₁, τ₂` (`Map`). A flag stands for a vertex, an edge at it and a face
at both. `τ₀` changes the vertex, `τ₁` the edge and `τ₂` the face, keeping the other two. The
vertices of the map are the orbits of `⟨τ₁, τ₂⟩`, its edges the orbits of `⟨τ₀, τ₂⟩` (four
flags each) and its faces the orbits of `⟨τ₀, τ₁⟩`. A map whose three permutations are
involutions without fixed points, with `τ₀τ₂ = τ₂τ₀` without fixed points, and whose flags are
all connected (`Map.IsClosed`), is the map of a graph embedded in a closed connected surface with
every face an open disk. The surface has Euler characteristic `V - E + F` (`Map.eulerChar`; its
Euler genus is `2 - V + E - F`), and it is orientable exactly when the flags can be colored with
two colors so that each `τᵢ` changes the color (`Map.IsOrientable`). This is the standard
correspondence between maps and cellular embeddings (S. Lins, *Graph-encoded maps*, J. Combin.
Theory Ser. B 32 (1982); B. Mohar and C. Thomassen, *Graphs on Surfaces*, Section 3.3). By the
classification of surfaces, the Euler characteristic and orientability determine the surface.
Section 4 of the paper stores "each surface embedding and rendition as a closed cellular map,
given by a signed rotation system of a connected graph"; a signed rotation system and the flags of
a map describe the same map.

* **A graph embeds in a surface** (`Graph.EmbedsIn`) when it is a subgraph of the graph of a map
  of that surface. A graph embedded in a surface is a subgraph of a graph whose embedding has only
  open disks as faces (add edges and vertices), so this is the topological notion.
* **The base `J_0` embedded without crossings** is given by a map whose vertices are labeled
  (`BaseMap`): a labeled vertex is a vertex of `J_0`, and an edge marked *real* is the edge of
  `J_0` joining the labels of its ends. The other vertices and edges of the map are not part of
  `J_0`; they only cut the surface into disks. So `J_0` is read off from the map.
* **The closed disk of a vortex** is given by a face of the map whose boundary meets the vertices
  of `Ω_i` at corners in their cyclic order (`NodeMap.AppearsAround`). A closed disk inside that
  face, touching its boundary at these corners only, meets the base exactly in these vertices, in
  their order. The vortices use distinct faces, so their disks are pairwise disjoint (the vertices
  of distinct `Ω_i` are distinct, since the graphs `J_i` are disjoint). Conversely, the disks of an
  almost embedding give such a map: draw the boundary of each disk as a cycle through the vertices
  of its `Ω_i`, and add edges until every face is a disk.

The orientation of a disk boundary is not defined on a nonorientable surface, so the cyclic order
of a vortex is read in either direction.

## The decomposition

The torso of a node includes the edges added at its adhesions (Section 4). An almost embedding
covers all edges of the torso, added ones included. It does not mark which edges were added
("A torso drawing must also identify every edge added at an adhesion", Section 4): since `G` is
simple, an edge of the torso was added exactly when it is not an edge of `G`.

The output of the decomposition (`Decomposition`) is a tree decomposition, and for each node
either nothing (a torso of bounded order) or an almost embedding of its torso
(`AlmostEmbedding`). `Decomposition.IsValid H G β` says that it is a tree decomposition of `G` of
adhesion at most `β`, and that every torso has at most `β` vertices or has an almost embedding
with at most `β` apices, Euler genus at most `β`, at most `β` vortices and vortex bags of at most
`β` vertices, in a surface in which `H` does not embed. These are the bounds of an almost
embedding in Section 4, and Theorem 2.1 asks for all structural bounds to be computable functions
of `H`. The bound on the Euler genus also follows from the fact that `H` does not embed in the
surface, since every graph embeds in all surfaces of large enough Euler genus.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Maps -/

/-- A map: flags `0, …, F - 1` and three permutations `τ₀, τ₁, τ₂` of them. -/
structure Map where
  /-- The number of flags. -/
  F : ℕ
  /-- `τ₀`: the flag at the other vertex of the same edge and face. -/
  t0 : Fin F → Fin F
  /-- `τ₁`: the flag at the other edge of the same vertex and face. -/
  t1 : Fin F → Fin F
  /-- `τ₂`: the flag at the other face of the same vertex and edge. -/
  t2 : Fin F → Fin F

namespace Map

/-- One step `x → τᵢ x`, for any `i`. -/
def step (M : Map) (x y : Fin M.F) : Prop :=
  y = M.t0 x ∨ y = M.t1 x ∨ y = M.t2 x

/-- One step that keeps the vertex: `x → τ₁ x` or `x → τ₂ x`. -/
def vStep (M : Map) (x y : Fin M.F) : Prop :=
  y = M.t1 x ∨ y = M.t2 x

/-- One step that keeps the edge: `x → τ₀ x` or `x → τ₂ x`. -/
def eStep (M : Map) (x y : Fin M.F) : Prop :=
  y = M.t0 x ∨ y = M.t2 x

/-- One step that keeps the face: `x → τ₀ x` or `x → τ₁ x`. -/
def fStep (M : Map) (x y : Fin M.F) : Prop :=
  y = M.t0 x ∨ y = M.t1 x

/-- The map is the map of a graph cellularly embedded in a closed connected surface: there is a
flag, `τ₀`, `τ₁`, `τ₂` are involutions without fixed points, `τ₀τ₂ = τ₂τ₀` has no fixed points,
and any two flags are joined by steps. -/
def IsClosed (M : Map) : Prop :=
  0 < M.F ∧
  (∀ x, M.t0 (M.t0 x) = x ∧ M.t1 (M.t1 x) = x ∧ M.t2 (M.t2 x) = x) ∧
  (∀ x, M.t0 x ≠ x ∧ M.t1 x ≠ x ∧ M.t2 x ≠ x) ∧
  (∀ x, M.t0 (M.t2 x) = M.t2 (M.t0 x) ∧ M.t0 x ≠ M.t2 x) ∧
  ∀ x y, Relation.EqvGen M.step x y

/-- The flags `x` and `y` are at the same vertex. -/
def SameVertex (M : Map) (x y : Fin M.F) : Prop :=
  Quot.mk M.vStep x = Quot.mk M.vStep y

/-- The flags `x` and `y` are on the same edge. -/
def SameEdge (M : Map) (x y : Fin M.F) : Prop :=
  Quot.mk M.eStep x = Quot.mk M.eStep y

/-- The flags `x` and `y` are in the same face. -/
def SameFace (M : Map) (x y : Fin M.F) : Prop :=
  Quot.mk M.fStep x = Quot.mk M.fStep y

/-- The Euler characteristic `V - E + F` of the surface: vertices, edges and faces are the
orbits of `⟨τ₁, τ₂⟩`, `⟨τ₀, τ₂⟩` and `⟨τ₀, τ₁⟩`. -/
noncomputable def eulerChar (M : Map) : ℤ :=
  (Nat.card (Quot M.vStep) : ℤ) - Nat.card (Quot M.eStep) + Nat.card (Quot M.fStep)

/-- The surface is orientable: the flags can be colored with two colors so that each of `τ₀`,
`τ₁`, `τ₂` changes the color. -/
def IsOrientable (M : Map) : Prop :=
  ∃ c : Fin M.F → Bool, ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x

/-- One corner forward along the boundary of a face: `τ₁τ₀`. -/
def faceStep (M : Map) (x : Fin M.F) : Fin M.F :=
  M.t1 (M.t0 x)

/-- The number of corners of the face of `x`: the period of `x` under `τ₁τ₀`. The corners of
the face, in order around it, are those of the flags `(τ₁τ₀)^j x` for `j` below this number. -/
noncomputable def faceLength (M : Map) (x : Fin M.F) : ℕ :=
  Function.minimalPeriod M.faceStep x

end Map

/-- The graph `H` embeds in the closed surface of Euler characteristic `χ` that is orientable
exactly when `o` holds: `H` is a subgraph of the graph of a map of that surface. Distinct
vertices of `H` go to distinct vertices of the map, distinct edges to distinct edges, and the
edge for `uv` joins the vertices for `u` and `v`. -/
def Graph.EmbedsIn (H : Graph) (χ : ℤ) (o : Prop) : Prop :=
  ∃ M : Map, M.IsClosed ∧ M.eulerChar = χ ∧ (M.IsOrientable ↔ o) ∧
    ∃ (φ : ℕ → Fin M.F) (ψ : Fin H.m → Fin M.F),
      (∀ u < H.n, ∀ v < H.n, M.SameVertex (φ u) (φ v) → u = v) ∧
      (∀ i j, M.SameEdge (ψ i) (ψ j) → i = j) ∧
      ∀ j, M.SameVertex (ψ j) (φ (H.edge j).1) ∧ M.SameVertex (M.t0 (ψ j)) (φ (H.edge j).2)

/-! ## Maps with labeled vertices -/

/-- A map whose vertices may carry labels: `lab x = some v` says that the vertex of flag `x` is
the vertex `v` of the graph, and `lab x = none` that it is an added vertex of the map. -/
structure NodeMap extends Map where
  /-- The label of the vertex of each flag. -/
  lab : Fin F → Option ℕ

namespace NodeMap

/-- The map is closed, the label is the same at all flags of a vertex, and distinct vertices of
the map have distinct labels. -/
def IsValid (M : NodeMap) : Prop :=
  M.IsClosed ∧ (∀ x, M.lab (M.t1 x) = M.lab x ∧ M.lab (M.t2 x) = M.lab x) ∧
  ∀ x y v, M.lab x = some v → M.lab y = some v → M.SameVertex x y

/-- The vertex `v` is a labeled vertex of the map. -/
def IsNode (M : NodeMap) (v : ℕ) : Prop :=
  ∃ x, M.lab x = some v

/-- The vertices `ω[0], ω[1], …` appear at distinct corners of the face of `x₀`, in this cyclic
order: for some flag `x` of that face, read in either direction, they are the labels of
`(τ₁τ₀)^{j₀} x, (τ₁τ₀)^{j₁} x, …` with `j₀ < j₁ < ⋯` below the number of corners. -/
def AppearsAround (M : NodeMap) (x₀ : Fin M.F) (ω : List ℕ) : Prop :=
  ∃ x, M.SameFace x₀ x ∧ ∃ pos : Fin ω.length → ℕ, StrictMono pos ∧
    (∀ i, pos i < M.faceLength x) ∧ ∀ i, M.lab (M.faceStep^[pos i] x) = some (ω[i]'i.2)

end NodeMap

/-- A map with labeled vertices and real edges: the map of the base `J_0` of an almost
embedding. `real x` says that the edge of flag `x` is an edge of `J_0`. -/
structure BaseMap extends NodeMap where
  /-- Whether the edge of each flag is an edge of the base. -/
  real : Fin F → Bool

namespace BaseMap

/-- The labels are valid, a real edge is real at all its flags, its ends are labeled vertices
with distinct labels, and distinct real edges join distinct pairs of labels. -/
def IsValid (M : BaseMap) : Prop :=
  M.toNodeMap.IsValid ∧ (∀ x, M.real (M.t0 x) = M.real x ∧ M.real (M.t2 x) = M.real x) ∧
  (∀ x, M.real x = true → M.lab x ≠ none ∧ M.lab (M.t0 x) ≠ none ∧ M.lab x ≠ M.lab (M.t0 x)) ∧
  ∀ x y, M.real x = true → M.real y = true →
    s(M.lab x, M.lab (M.t0 x)) = s(M.lab y, M.lab (M.t0 y)) → M.SameEdge x y

/-- `u` and `v` are adjacent in the base: some real edge has ends labeled `u` and `v`. -/
def BaseAdj (M : BaseMap) (u v : ℕ) : Prop :=
  ∃ x, M.real x = true ∧ M.lab x = some u ∧ M.lab (M.t0 x) = some v

end BaseMap

/-! ## Almost embeddings -/

/-- A vortex `J_i` of an almost embedding: the vertices `Ω_i` it shares with the base, in cyclic
order, its vertices and edges, a path decomposition with one bag per vertex of `Ω_i` (`bags[j]` for
`sites[j]`), and a flag of the face of the map that holds its closed disk. -/
structure Vortex where
  /-- The vertices of `Ω_i`, in their cyclic order. -/
  sites : List ℕ
  /-- The vertices of `J_i`. -/
  verts : List ℕ
  /-- The edges of `J_i`. -/
  edges : List (ℕ × ℕ)
  /-- The bag of `sites[j]` is `bags[j]`. -/
  bags : List (List ℕ)
  /-- A flag of the face that holds the closed disk of the vortex. -/
  face : ℕ

/-- The bags are a path decomposition of the vortex with one bag per vertex of `Ω_i`, in the order
of `Ω_i`: the bag of such a vertex contains it, the bags cover the vertices and edges of `J_i`, and
the bags containing a vertex are consecutive. -/
def Vortex.IsPathDecomposition (W : Vortex) : Prop :=
  W.bags.length = W.sites.length ∧
  (∀ j : Fin W.sites.length, W.sites[j]'j.2 ∈ W.bags.getD j []) ∧
  (∀ b ∈ W.bags, ∀ v ∈ b, v ∈ W.verts) ∧
  (∀ v ∈ W.verts, ∃ b ∈ W.bags, v ∈ b) ∧
  (∀ e ∈ W.edges, ∃ b ∈ W.bags, e.1 ∈ b ∧ e.2 ∈ b) ∧
  ∀ v i j l, i ≤ j → j ≤ l → v ∈ W.bags.getD i [] → v ∈ W.bags.getD l [] → v ∈ W.bags.getD j []

/-- An almost embedding: the apex set `A`, the map of the base `J_0` (which also gives the surface
`Σ`), and the vortices `J_1, …, J_b`. -/
structure AlmostEmbedding where
  /-- The apex set `A`. -/
  apex : List ℕ
  /-- The map of the base. -/
  map : BaseMap
  /-- The vortices. -/
  vortices : List Vortex

namespace AlmostEmbedding

/-- `E` is an almost embedding of the graph `J` with vertex set `V` (Section 4), in the surface of
its map: the apices are vertices of `J`; the base and the vortices are subgraphs of `J - A` that
cover it; the vortices are pairwise disjoint; the vertices of `Ω_i` of each vortex are distinct
and are the vertices it shares with the base; each vortex has a path decomposition with one bag
per vertex of `Ω_i`; and each vortex has its own face, around which the vertices of `Ω_i` appear in
their cyclic order. -/
def IsAlmostEmbedding (J : SimpleGraph ℕ) (V : Finset ℕ) (E : AlmostEmbedding) : Prop :=
  E.map.IsValid ∧
  (∀ a ∈ E.apex, a ∈ V) ∧
  (∀ v, E.map.IsNode v → v ∈ V ∧ v ∉ E.apex) ∧
  (∀ u v, E.map.BaseAdj u v → J.Adj u v) ∧
  (∀ W ∈ E.vortices, (∀ v ∈ W.verts, v ∈ V ∧ v ∉ E.apex) ∧
    ∀ e ∈ W.edges, e.1 ∈ W.verts ∧ e.2 ∈ W.verts ∧ J.Adj e.1 e.2) ∧
  (∀ v ∈ V, v ∉ E.apex → E.map.IsNode v ∨ ∃ W ∈ E.vortices, v ∈ W.verts) ∧
  (∀ u v, J.Adj u v → u ∉ E.apex → v ∉ E.apex →
    E.map.BaseAdj u v ∨ ∃ W ∈ E.vortices, ∃ e ∈ W.edges, Joins e u v) ∧
  (∀ i j : Fin E.vortices.length, i ≠ j →
    ∀ v ∈ (E.vortices[i]'i.2).verts, v ∉ (E.vortices[j]'j.2).verts) ∧
  (∀ W ∈ E.vortices, W.sites.Nodup ∧ ∀ v, v ∈ W.sites ↔ E.map.IsNode v ∧ v ∈ W.verts) ∧
  (∀ W ∈ E.vortices, W.IsPathDecomposition) ∧
  (∀ W ∈ E.vortices, ∃ h : W.face < E.map.F, E.map.AppearsAround ⟨W.face, h⟩ W.sites) ∧
  ∀ i j : Fin E.vortices.length, i ≠ j → ∀ (hi : (E.vortices[i]'i.2).face < E.map.F)
    (hj : (E.vortices[j]'j.2).face < E.map.F),
    ¬ E.map.SameFace ⟨(E.vortices[i]'i.2).face, hi⟩ ⟨(E.vortices[j]'j.2).face, hj⟩

/-- The bounds on an almost embedding (Section 4: "The bounds concern `|A|`, Euler genus, `b`,
and maximum bag size"): at most `β` apices, Euler genus `2 - χ` at most `β`, at most `β`
vortices, and vortex bags of at most `β` vertices. Distinct vortices use distinct faces, so the
list of vortices has no repetition. -/
def BoundedBy (E : AlmostEmbedding) (β : ℕ) : Prop :=
  E.apex.toFinset.card ≤ β ∧ 2 - E.map.eulerChar ≤ β ∧ E.vortices.length ≤ β ∧
    ∀ W ∈ E.vortices, ∀ b ∈ W.bags, b.toFinset.card ≤ β

end AlmostEmbedding

/-! ## The decomposition -/

/-- The output of the decomposition algorithm when it finds no minor model: a tree decomposition,
and for each node `t` either `none` (the torso has bounded order) or an almost embedding of the
torso at `t` (`embeddings[t]`). -/
structure Decomposition where
  /-- The tree decomposition. -/
  td : TreeDecomp
  /-- The almost embedding of the torso at node `t`, if any, is `embeddings[t]`. -/
  embeddings : List (Option AlmostEmbedding)

/-- `D` is a decomposition as in Theorem 2.1 (ii), with all bounds at most `β`: a tree
decomposition of `G` of adhesion at most `β` in which every torso has at most `β` vertices or has
an almost embedding within the bounds `β` (`AlmostEmbedding.BoundedBy`), in a surface in which `H`
does not embed. -/
def Decomposition.IsValid (H G : Graph) (β : ℕ) (D : Decomposition) : Prop :=
  D.td.IsTreeDecomposition G ∧ D.td.AdhesionAtMost β ∧ D.embeddings.length = D.td.k ∧
  ∀ t : Fin D.td.k, match D.embeddings.getD t none with
    | none => (D.td.bag t).card ≤ β
    | some E => E.IsAlmostEmbedding (D.td.torso G t) (D.td.bag t) ∧ E.BoundedBy β ∧
        ¬ H.EmbedsIn E.map.eulerChar E.map.IsOrientable

/-! ## Words -/

/-- The map written as words: `F`, then `τ₀`, `τ₁` and `τ₂` as lists of flags. -/
def Map.encode (M : Map) : List ℕ :=
  M.F :: (List.ofFn fun x => (M.t0 x : ℕ)) ++ (List.ofFn fun x => (M.t1 x : ℕ)) ++
    List.ofFn fun x => (M.t2 x : ℕ)

/-- A label as a word: `0` for no label, `v + 1` for the label `v`. -/
def labCode : Option ℕ → ℕ
  | some v => v + 1
  | none => 0

/-- The map with labels written as words: the map, then the label of each flag. -/
def NodeMap.encode (M : NodeMap) : List ℕ :=
  M.toMap.encode ++ List.ofFn fun x => labCode (M.lab x)

/-- The base map written as words: the map with labels, then `1` for each flag of a real edge
and `0` for the others. -/
def BaseMap.encode (M : BaseMap) : List ℕ :=
  M.toNodeMap.encode ++ List.ofFn fun x => (M.real x).toNat

/-- The vortex written as words: the vertices of `Ω_i`, its vertices, edges and bags, and the
flag of its face. -/
def Vortex.encode (W : Vortex) : List ℕ :=
  encList W.sites ++ encList W.verts ++ encPairs W.edges ++ encLists W.bags ++ [W.face]

/-- The almost embedding written as words: the apices, the base map, then the vortices. -/
def AlmostEmbedding.encode (E : AlmostEmbedding) : List ℕ :=
  encList E.apex ++ E.map.encode ++ E.vortices.length :: E.vortices.flatMap Vortex.encode

/-- The decomposition written as words: the tree decomposition, then for each node `0` (no almost
embedding) or `1` followed by its almost embedding. -/
def Decomposition.encode (D : Decomposition) : List ℕ :=
  D.td.encode ++ D.embeddings.length :: D.embeddings.flatMap fun
    | none => [0]
    | some E => 1 :: E.encode

/-- `out` is a correct answer of the decomposition algorithm for the target `H` on `G`, with all
structural bounds at most `β` (Theorem 2.1). Either `out` is `0` followed by an `H`-minor model in
`G`, or `G` has no `H`-minor model and `out` is `1` followed by a decomposition as in (ii). -/
def IsDecompositionAnswer (H G : Graph) (β : ℕ) (out : List ℕ) : Prop :=
  (∃ M : MinorModel, M.IsModel H G ∧ out = 0 :: M.encode) ∨
  (¬ H.HasMinor G ∧ ∃ D : Decomposition, D.IsValid H G β ∧ out = 1 :: D.encode)

end MinorDecomp
