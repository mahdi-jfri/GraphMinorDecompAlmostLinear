module

public import MinorDecomp.Statement.Surface

/-!
# Societies, crooked transactions and cylindrical renditions

This file defines the notions in Theorem 2.2 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026). Section 2.1 ("Main results")
reads:

> A society `(G,Ω)` consists of a graph and a cyclic order `Ω` on a subset of its vertices. An
> `Ω`-path has distinct ends in `Ω` and no internal vertex there. A transaction is a family of
> disjoint `Ω`-paths between two disjoint intervals of `Ω`. Its order is its number of paths. It
> is crooked if no path has consecutive ends in the cyclic order of all transaction ends. A
> rendition describes the graph in a surface using cell disks, with all crossings confined to
> cells and distinct cells meeting only at boundary vertices. A cell incident with at least four
> boundary vertices is a vortex. A cylindrical rendition is a disk rendition with one
> distinguished cell and no other vortex. Its depth is the maximum transaction order in its
> vortex, with respect to that cell's boundary order, and is zero if it has no vortex.

and Section 4 ("Cells and renditions"):

> A surface decomposition consists of a drawing, possibly with crossings, and cell disks as in
> [TW24, Definition 12]. Their boundaries meet the drawing only at vertices, called nodes.
> Distinct disks meet only at common nodes. Each edge interior belongs to one disk. Each node
> denotes a different graph vertex. A cell keeps its own vertex and edge lists, so even a cell with
> three nodes can contain a nonplanar graph. Its attachment vertices are its boundary nodes, in
> their cyclic order.
>
> On a surface with one boundary component, the drawing is a rendition of a society `(G,Ω)` if the
> nodes on that component are precisely the vertices of `Ω` in their given order. The society of
> each vortex uses its attachment vertices in cyclic order. A society's depth is its largest
> transaction order, or zero if there is none.

How the definitions read the paper:

* A society (`Society`) is a graph, which may have loops and parallel edges, with a list of
  distinct vertices, the cyclic order `Ω` (`sites`).
* A path (`Path`) lists its vertices and the numbers of its edges, so that parallel edges are
  told apart. An interval of `Ω` (`IsSegment`) is a set of cyclically consecutive vertices of `Ω`.
* `Transaction.IsTransactionIn G V E Ω` is a transaction of the society on `Ω` in the subgraph of
  `G` with vertices `V` and edge numbers `E`: disjoint `Ω`-paths, each with one end in each of two
  disjoint intervals. For the society itself, `V` and `E` are all vertices and edges; for a
  vortex they are the vertices and edges of the cell.
* A transaction is crooked (`Transaction.IsCrooked`) when the two ends of no path are
  consecutive among all the ends, in the cyclic order of `Ω`. This is the crooked transaction of
  [TW24, Section 2.1] and [KTW, Section 3], which have no peripheral path: no interval contains
  both ends of one path and no end of another path. The paper's list of crooked bijections ("Paths
  on allowed pairs", Section 11.4) uses the same reading.
* A rendition in a disk (`Rendition`) is given, as the almost embeddings of
  `MinorDecomp/Statement/Surface.lean`, by a map of the sphere whose labeled vertices are the
  nodes. One face holds the outside of the disk, and its boundary meets the vertices of `Ω` at
  corners in the order of `Ω`. Each cell has its own face, whose boundary meets the attachment
  vertices of the cell at corners in their cyclic order, and lists its vertices and edges. A closed
  disk in the outer face touching its boundary at the vertices of `Ω` only is the outside of the
  disk `Δ` of the rendition; a closed disk in the face of a cell touching it at the attachment
  vertices only is the cell. The graph of the cell is drawn in its disk, with crossings. The cells
  follow [TW24, Definition 12] ([KTW, Definition 2.4]): the disks have disjoint interiors, their
  boundaries meet the drawing only in vertices, two disks meet only in vertices, and every edge
  lies inside one disk. The nodes are the vertices outside the interiors of all disks, so a node
  may lie in no cell. So every edge is in exactly one cell, every vertex that is not a node is in
  some cell, and a vertex that is a node, or lies in two cells, is an attachment vertex of each
  cell that contains it. Conversely, a rendition gives such a map: draw the boundary of each cell
  and of `Δ` as a cycle through its nodes, and add edges until every face is a disk.
* A rendition is cylindrical (`Rendition.IsCylindrical`) when every cell other than the
  distinguished cell `center` has at most three attachment vertices. Its depth is at most `d`
  (`Rendition.DepthAtMost`) when every transaction of the society of a vortex, on its attachment
  vertices, has order at most `d`.

The file also fixes how societies, transactions and renditions are written as words.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Societies and transactions -/

/-- A society `(G, Ω)`: a graph and a list of distinct vertices, in their cyclic order `Ω`. -/
structure Society where
  /-- The graph `G`. -/
  graph : Graph
  /-- The vertices of `Ω`, in their cyclic order. -/
  sites : List ℕ

namespace Society

/-- The graph is valid (loops and parallel edges are allowed), and the vertices of `Ω` are
distinct vertices of the graph. -/
def IsValid (S : Society) : Prop :=
  S.graph.IsValid ∧ S.sites.Nodup ∧ ∀ v ∈ S.sites, v < S.graph.n

/-- The input size `N = |V(G)| + |E(G)|`. -/
def size (S : Society) : ℕ :=
  S.graph.size

/-- The society written as words: the graph, then the vertices of `Ω`. This is the input of the
society algorithm. -/
def encode (S : Society) : List ℕ :=
  S.graph.encode ++ encList S.sites

end Society

/-- A path: its vertices in order, and the number of the edge between each two consecutive
vertices. -/
structure Path where
  /-- The vertices, in order. -/
  verts : List ℕ
  /-- `edges[i]` is the number of the edge from `verts[i]` to `verts[i + 1]`. -/
  edges : List ℕ

namespace Path

/-- The first end. -/
def first (P : Path) : ℕ :=
  P.verts.headD 0

/-- The last end. -/
def last (P : Path) : ℕ :=
  P.verts.getLastD 0

/-- The internal vertices: all but the two ends. -/
def inner (P : Path) : List ℕ :=
  P.verts.tail.dropLast

/-- `P` is a path in the subgraph of `G` with vertices `V` and edge numbers `E`: its vertices are
distinct and in `V`, and each of its edges is an edge of `G` in `E` joining the two consecutive
vertices. -/
def IsPathIn (G : Graph) (V E : Set ℕ) (P : Path) : Prop :=
  P.verts ≠ [] ∧ P.verts.Nodup ∧ P.edges.length + 1 = P.verts.length ∧ (∀ v ∈ P.verts, v ∈ V) ∧
  ∀ i : Fin P.edges.length, ∃ h : P.edges[i]'i.2 < G.m, P.edges[i]'i.2 ∈ E ∧
    Joins (G.edge ⟨P.edges[i]'i.2, h⟩) (P.verts.getD i 0) (P.verts.getD (i + 1) 0)

end Path

/-- `A` is an interval of the cyclic order `Ω`: a set of cyclically consecutive vertices of `Ω`. -/
def IsSegment (Ω : List ℕ) (A : Set ℕ) : Prop :=
  ∃ i len, len ≤ Ω.length ∧ A = {v | ∃ j < len, Ω.getD ((i + j) % Ω.length) 0 = v}

/-- A transaction: a list of paths. -/
structure Transaction where
  /-- The paths. -/
  paths : List Path

namespace Transaction

/-- `T` is a transaction of the society on `Ω` in the subgraph of `G` with vertices `V` and edge
numbers `E`: its paths are pairwise disjoint paths of the subgraph, with internal vertices outside
`Ω` (`Ω`-paths), and for two disjoint intervals `A` and `B` of `Ω`, each path has one end in `A`
and the other in `B`. Its order is the number of its paths. -/
def IsTransactionIn (G : Graph) (V E : Set ℕ) (Ω : List ℕ) (T : Transaction) : Prop :=
  (∀ P ∈ T.paths, P.IsPathIn G V E ∧ ∀ v ∈ P.inner, v ∉ Ω) ∧
  (∀ i j : Fin T.paths.length, i ≠ j → ∀ v ∈ (T.paths[i]'i.2).verts, v ∉ (T.paths[j]'j.2).verts) ∧
  ∃ A B, IsSegment Ω A ∧ IsSegment Ω B ∧ Disjoint A B ∧
    ∀ P ∈ T.paths, (P.first ∈ A ∧ P.last ∈ B) ∨ (P.first ∈ B ∧ P.last ∈ A)

/-- `T` is a transaction of the society `S`. -/
def IsTransaction (S : Society) (T : Transaction) : Prop :=
  T.IsTransactionIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} S.sites

/-- The ends of all paths. -/
def ends (T : Transaction) : List ℕ :=
  T.paths.flatMap fun P => [P.first, P.last]

end Transaction

/-- Going forward from position `i` to position `j` of a cyclic order, position `k` is passed
strictly between them. -/
def CyclicBetween (i j k : ℕ) : Prop :=
  if i < j then i < k ∧ k < j else i < k ∨ k < j

/-- `x` and `y` are consecutive among the vertices `ends`, in the cyclic order `Ω`: going around
`Ω` from one of them to the other, in one of the two directions, passes no vertex of `ends`. -/
def ConsecutiveIn (Ω ends : List ℕ) (x y : ℕ) : Prop :=
  (∀ z ∈ ends, ¬ CyclicBetween (Ω.idxOf x) (Ω.idxOf y) (Ω.idxOf z)) ∨
  (∀ z ∈ ends, ¬ CyclicBetween (Ω.idxOf y) (Ω.idxOf x) (Ω.idxOf z))

/-- The transaction is crooked: no path has two ends that are consecutive among the ends of all
paths, in the cyclic order `Ω`. -/
def Transaction.IsCrooked (Ω : List ℕ) (T : Transaction) : Prop :=
  ∀ P ∈ T.paths, ¬ ConsecutiveIn Ω T.ends P.first P.last

/-! ## Renditions -/

/-- A cell of a rendition: its attachment vertices in their cyclic order, its vertices and the
numbers of its edges, and a flag of the face of the map that holds it. -/
structure Cell where
  /-- The attachment vertices, in their cyclic order. -/
  ports : List ℕ
  /-- The vertices of the cell, attachment vertices included. -/
  verts : List ℕ
  /-- The numbers of the edges of the cell. -/
  edges : List ℕ
  /-- A flag of the face that holds the cell. -/
  face : ℕ

/-- A rendition in a disk: a map of the sphere whose labeled vertices are the nodes, a flag of
the face that holds the outside of the disk, the cells, and the distinguished cell `center`. -/
structure Rendition where
  /-- The map, with the nodes as labels. -/
  map : NodeMap
  /-- A flag of the face that holds the outside of the disk. -/
  outer : ℕ
  /-- The cells. -/
  cells : List Cell
  /-- The distinguished cell of a cylindrical rendition. -/
  center : ℕ

namespace Rendition

/-- `R` is a rendition of the society `S` in a disk (Section 4): the map is a map of the sphere
whose labels are vertices of `G`; the vertices of `Ω` appear in their order around the outer face;
each cell has distinct attachment vertices that appear in their order around its own face,
different from the outer face and from the faces of the other cells; every edge of `G` is in
exactly one cell, together with its ends; every vertex of `G` is a node or is in some cell; a node
in a cell is an attachment vertex of it; and a vertex in two cells is a node. -/
def IsRendition (S : Society) (R : Rendition) : Prop :=
  R.map.IsValid ∧ R.map.eulerChar = 2 ∧ (∀ v, R.map.IsNode v → v < S.graph.n) ∧
  (∃ h : R.outer < R.map.F, R.map.AppearsAround ⟨R.outer, h⟩ S.sites) ∧
  (∀ c ∈ R.cells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v < S.graph.n) ∧
    ∃ h : c.face < R.map.F, R.map.AppearsAround ⟨c.face, h⟩ c.ports) ∧
  (∀ c ∈ R.cells, ∀ (hc : c.face < R.map.F) (ho : R.outer < R.map.F),
    ¬ R.map.SameFace ⟨c.face, hc⟩ ⟨R.outer, ho⟩) ∧
  (∀ i j : Fin R.cells.length, i ≠ j → ∀ (hi : (R.cells[i]'i.2).face < R.map.F)
    (hj : (R.cells[j]'j.2).face < R.map.F),
    ¬ R.map.SameFace ⟨(R.cells[i]'i.2).face, hi⟩ ⟨(R.cells[j]'j.2).face, hj⟩) ∧
  (∀ c ∈ R.cells, ∀ j ∈ c.edges, ∃ h : j < S.graph.m,
    (S.graph.edge ⟨j, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨j, h⟩).2 ∈ c.verts) ∧
  (∀ j < S.graph.m, ∃ i : Fin R.cells.length, j ∈ (R.cells[i]'i.2).edges ∧
    ∀ i' : Fin R.cells.length, j ∈ (R.cells[i']'i'.2).edges → i' = i) ∧
  (∀ v < S.graph.n, R.map.IsNode v ∨ ∃ c ∈ R.cells, v ∈ c.verts) ∧
  (∀ c ∈ R.cells, ∀ v ∈ c.verts, R.map.IsNode v → v ∈ c.ports) ∧
  ∀ i j : Fin R.cells.length, i ≠ j →
    ∀ v ∈ (R.cells[i]'i.2).verts, v ∈ (R.cells[j]'j.2).verts → R.map.IsNode v

/-- The rendition is cylindrical: `center` is a cell, and every other cell is a non-vortex cell,
with at most three attachment vertices. -/
def IsCylindrical (R : Rendition) : Prop :=
  R.center < R.cells.length ∧
    ∀ i : Fin R.cells.length, i.1 ≠ R.center → (R.cells[i]'i.2).ports.length ≤ 3

/-- The depth of the rendition is at most `d`: for every vortex (a cell with at least four
attachment vertices), every transaction of its society, on its attachment vertices in their cyclic
order, has order at most `d`. -/
def DepthAtMost (S : Society) (R : Rendition) (d : ℕ) : Prop :=
  ∀ c ∈ R.cells, 4 ≤ c.ports.length → ∀ T : Transaction,
    T.IsTransactionIn S.graph {v | v ∈ c.verts} {j | j ∈ c.edges} c.ports → T.paths.length ≤ d

end Rendition

/-! ## Words -/

/-- The path written as words: its vertices, then its edge numbers. -/
def Path.encode (P : Path) : List ℕ :=
  encList P.verts ++ encList P.edges

/-- The transaction written as words: the number of paths, then each path. -/
def Transaction.encode (T : Transaction) : List ℕ :=
  T.paths.length :: T.paths.flatMap Path.encode

/-- The cell written as words: its attachment vertices, vertices, edge numbers, and the flag of
its face. -/
def Cell.encode (c : Cell) : List ℕ :=
  encList c.ports ++ encList c.verts ++ encList c.edges ++ [c.face]

/-- The rendition written as words: the map with labels, the flag of the outer face, the cells,
and the distinguished cell. -/
def Rendition.encode (R : Rendition) : List ℕ :=
  R.map.encode ++ R.outer :: R.cells.length :: R.cells.flatMap Cell.encode ++ [R.center]

/-- `out` is a correct answer of the society algorithm for the order `q` on `S` (Theorem 2.2).
Either `out` is `0` followed by a crooked transaction of order `q`, or `out` is `1` followed by a
cylindrical rendition of depth at most `36q - 32`. -/
def IsSocietyAnswer (q : ℕ) (S : Society) (out : List ℕ) : Prop :=
  (∃ T : Transaction, T.IsTransaction S ∧ T.IsCrooked S.sites ∧ T.paths.length = q ∧
    out = 0 :: T.encode) ∨
  (∃ R : Rendition, R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S (36 * q - 32) ∧
    out = 1 :: R.encode)

end MinorDecomp
