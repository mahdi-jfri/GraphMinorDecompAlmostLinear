module

public import MinorDecomp.Grid.Basic
public import MinorDecomp.Statement.Society
public import MinorDecomp.Nest.Defs
import MinorDecomp.Wram.FastArithHook

/-!
# Elementary walls, walls, pegs, and subwalls

This file defines elementary walls, walls (subdivisions of elementary walls), pegs, outer
boundaries, and subwalls in general form on `Graph` (`MinorDecomp/Statement/Graph.lean`),
following `[FLPSZ]` (Fomin, Lokshtanov, Panolan, Saurabh, and Zehavi, `arXiv:1904.02944v2`,
Section 3.2, Definitions 3.5–3.6 and Observations 3.4–3.5, pp. 16–17):

* **Elementary `h × r`-wall** (`elemWallAdj`, `elemWallVerts`): obtained from
  `grid h (2 * r)` by deleting vertical edges `(i, j) — (i + 1, j)` with `i % 2 ≠ j % 2` and then
  removing the two degree-1 corner vertices (`(0, 2r - 1)` and `(h - 1, if h % 2 = 0 then 2r - 1
  else 0)`).
* **Rows, columns, outer boundary, and pegs** (`elemWallRow`, `elemWallCol`,
  `elemWallOuterBoundary`, `elemWallPegs`): the `h` horizontal paths `R_0, …, R_{h - 1}`, the `r`
  vertex-disjoint vertical paths `C_0, …, C_{r - 1}`, the outer boundary cycle
  `Z = R_0 ∪ C_0 ∪ R_{h - 1} ∪ C_{r - 1}`, and the degree-2 vertices of `Z` in the elementary wall.
* **Subdivisions / walls in a graph `G`** (`Wall G h r`): a wall of height `h` and width `r` as a
  subgraph of `G`, given as a subdivision of the elementary `h × r`-wall (injective branch-vertex
  map `ϕ` and internally vertex-disjoint edge paths `φ` avoiding `ϕ(V)` internally), together with
  its induced rows, columns, outer boundary, and pegs.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Elementary wall vertices and edges -/

/-- Whether coordinate `(i, j)` in the `h × (2 * r)` grid is one of the two degree-1 corner
vertices deleted in the elementary `h × r`-wall (`[FLPSZ, Definition 3.5]`, p. 16).
In 0-indexed coordinates (`i < h`, `j < 2 * r`), keeping vertical edges with `i % 2 = j % 2`
leaves degree 1 at `(0, 2 * r - 1)` and at `(h - 1, if h % 2 = 0 then 2 * r - 1 else 0)`. -/
def isElemWallCorner (h r i j : ℕ) : Bool :=
  (i == 0 && j == 2 * r - 1) ||
  (i == h - 1 && j == (if h % 2 = 0 then 2 * r - 1 else 0))

/-- The active grid coordinates of the elementary `h × r`-wall. -/
def elemWallCoords (h r : ℕ) : List (ℕ × ℕ) :=
  (List.range h).flatMap fun i =>
    ((List.range (2 * r)).filter fun j => !isElemWallCorner h r i j).map fun j => (i, j)

/-- The active vertex indices (in `grid h (2 * r)` numbering) of the elementary `h × r`-wall. -/
def elemWallVerts (h r : ℕ) : Finset ℕ :=
  ((elemWallCoords h r).map fun p => gridVertex (2 * r) p.1 p.2).toFinset

/-- Whether the grid edge between `(i₁, j₁)` and `(i₂, j₂)` belongs to the elementary `h × r`-wall:
all horizontal edges between non-corner vertices, and vertical edges `(i, j) — (i + 1, j)` with
`i % 2 = j % 2` between non-corner vertices. -/
def isElemWallEdge (h r : ℕ) (i₁ j₁ i₂ j₂ : ℕ) : Prop :=
  i₁ < h ∧ j₁ < 2 * r ∧ i₂ < h ∧ j₂ < 2 * r ∧
  isElemWallCorner h r i₁ j₁ = false ∧ isElemWallCorner h r i₂ j₂ = false ∧
  ((i₁ = i₂ ∧ (j₁ + 1 = j₂ ∨ j₂ + 1 = j₁)) ∨
   (j₁ = j₂ ∧ ((i₁ + 1 = i₂ ∧ i₁ % 2 = j₁ % 2) ∨ (i₂ + 1 = i₁ ∧ i₂ % 2 = j₁ % 2))))

/-- The simple graph of the elementary `h × r`-wall on `grid h (2 * r)` vertex numbers
(`gridVertex (2 * r) i j`). -/
def elemWallAdj (h r : ℕ) : SimpleGraph ℕ where
  Adj u v := ∃ i₁ j₁ i₂ j₂, u = gridVertex (2 * r) i₁ j₁ ∧ v = gridVertex (2 * r) i₂ j₂ ∧
    isElemWallEdge h r i₁ j₁ i₂ j₂
  symm := ⟨fun _ _ ⟨i₁, j₁, i₂, j₂, hu, hv, h1, h2, h3, h4, hc1, hc2, hdir⟩ =>
    ⟨i₂, j₂, i₁, j₁, hv, hu, h3, h4, h1, h2, hc2, hc1, by
      rcases hdir with ⟨heq, hstep⟩ | ⟨heq, hstep⟩
      · exact Or.inl ⟨heq.symm, hstep.symm⟩
      · exact Or.inr ⟨heq.symm, by rw [← heq]; exact hstep.symm⟩⟩⟩
  loopless := ⟨fun _ ⟨i₁, j₁, i₂, j₂, hu, hv, h1, h2, h3, h4, _, _, hdir⟩ => by
    have ⟨hi, hj⟩ := gridVertex_inj h2 h4 (hu.symm.trans hv)
    rcases hdir with ⟨_, hstep⟩ | ⟨_, hstep⟩
    · omega
    · omega⟩

/-! ## Rows, columns, outer boundary, and pegs of the elementary wall -/

/-- Row `i` (`i < h`) of the elementary `h × r`-wall, in grid vertex numbering: the horizontal path
of non-corner vertices in row `i`. -/
def elemWallRow (h r i : ℕ) : List ℕ :=
  ((List.range (2 * r)).filter fun j => !isElemWallCorner h r i j).map
    fun j => gridVertex (2 * r) i j

/-- Column `c` (`c < r`) of the elementary `h × r`-wall, in grid vertex numbering (`[FLPSZ]`, p. 16):
the unique vertical path zigzagging between grid columns `2 * c` and `2 * c + 1` from row `0` to
row `h - 1`. At each row `i`:
- if `i` is even, visit `(i, 2c)` (and if `i > 0`, also enter from `(i, 2c + 1)` first);
- if `i` is odd, visit `(i, 2c)` then `(i, 2c + 1)` (stepping down on `2c + 1` if `i + 1 < h`). -/
def elemWallCol (h r c : ℕ) : List ℕ :=
  (List.range h).flatMap fun i =>
    if i % 2 = 0 then
      if i = 0 then [gridVertex (2 * r) 0 (2 * c)]
      else if i + 1 = h then [gridVertex (2 * r) i (2 * c + 1)]
      else [gridVertex (2 * r) i (2 * c + 1), gridVertex (2 * r) i (2 * c)]
    else
      if i + 1 = h then [gridVertex (2 * r) i (2 * c)]
      else [gridVertex (2 * r) i (2 * c), gridVertex (2 * r) i (2 * c + 1)]

/-- The outer boundary vertices of the elementary `h × r`-wall (`Z = R_0 ∪ C_0 ∪ R_{h-1} ∪ C_{r-1}`,
`[FLPSZ]`, p. 16): all vertices in rows `0` and `h - 1`, and columns `0` and `r - 1`. -/
def elemWallOuterBoundary (h r : ℕ) : Finset ℕ :=
  (elemWallRow h r 0).toFinset ∪ (elemWallRow h r (h - 1)).toFinset ∪
    (elemWallCol h r 0).toFinset ∪ (elemWallCol h r (r - 1)).toFinset

/-- A vertex `v ∈ elemWallVerts h r` is a *peg* of the elementary `h × r`-wall when it lies on
the outer boundary and has degree `2` in `elemWallAdj h r` (`[FLPSZ]`, p. 16). -/
def IsElemWallPeg (h r v : ℕ) : Prop :=
  v ∈ elemWallOuterBoundary h r ∧
    (∃ a b, a ≠ b ∧ (elemWallAdj h r).Adj v a ∧ (elemWallAdj h r).Adj v b ∧
      ∀ w, (elemWallAdj h r).Adj v w → w = a ∨ w = b)

/-! ## Walls and subwalls in an arbitrary graph `G` -/

/-- A topological minor model (subdivision) of a simple graph `H` on vertex set `VH : Finset ℕ` in
a graph `G` (`[FLPSZ]`, Section 3.1, p. 14): an injective vertex map `ϕ : ℕ → ℕ` and, for every
edge `u ~ v` of `H`, a simple path in `G` between `ϕ u` and `ϕ v`, such that distinct edge-paths
are internally vertex-disjoint and avoid `ϕ '' VH` internally. -/
structure Subdivision (H : SimpleGraph ℕ) (VH : Finset ℕ) (G : Graph) where
  /-- Branch-vertex injection `ϕ : VH → V(G)`. -/
  vertMap : ℕ → ℕ
  /-- Edge-path map `φ(e)` (indexed by unordered edge `e : Sym2 ℕ`). -/
  edgePath : Sym2 ℕ → Path
  /-- `ϕ` maps `VH` into `{0, …, G.n - 1}`. -/
  vertMap_lt : ∀ u ∈ VH, vertMap u < G.n
  /-- `ϕ` is injective on `VH`. -/
  vertMap_inj : ∀ u ∈ VH, ∀ v ∈ VH, vertMap u = vertMap v → u = v
  /-- Each edge `u ~ v` of `H` (with `u, v ∈ VH`) maps to a valid path in `G` whose ends are
  `{ϕ u, ϕ v}`. -/
  edgePath_valid : ∀ u ∈ VH, ∀ v ∈ VH, H.Adj u v →
    let P := edgePath s(u, v)
    P.IsPathIn G {x | x < G.n} {e | e < G.m} ∧
      ((P.first = vertMap u ∧ P.last = vertMap v) ∨
       (P.first = vertMap v ∧ P.last = vertMap u))
  /-- Distinct edges of `H` map to internally vertex-disjoint paths. -/
  edgePath_disjoint : ∀ u₁ ∈ VH, ∀ v₁ ∈ VH, H.Adj u₁ v₁ →
    ∀ u₂ ∈ VH, ∀ v₂ ∈ VH, H.Adj u₂ v₂ →
    s(u₁, v₁) ≠ s(u₂, v₂) →
    ∀ x ∈ (edgePath s(u₁, v₁)).inner, x ∉ (edgePath s(u₂, v₂)).verts
  /-- No branch vertex `ϕ w` is an internal vertex of any edge-path. -/
  inner_disjoint_verts : ∀ u ∈ VH, ∀ v ∈ VH, H.Adj u v →
    ∀ w ∈ VH, vertMap w ∉ (edgePath s(u, v)).inner

namespace Subdivision

/-- The vertex set of the realization of a subdivision in `G`. -/
def verts {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph} (S : Subdivision H VH G) : Set ℕ :=
  {x | (∃ u ∈ VH, x = S.vertMap u) ∨
    ∃ u ∈ VH, ∃ v ∈ VH, H.Adj u v ∧ x ∈ (S.edgePath s(u, v)).verts}

/-- The edge-index set of the realization of a subdivision in `G`. -/
def edges {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph} (S : Subdivision H VH G) : Set ℕ :=
  {e | ∃ u ∈ VH, ∃ v ∈ VH, H.Adj u v ∧ e ∈ (S.edgePath s(u, v)).edges}

end Subdivision

/-- An `h × r`-wall in a graph `G` (`[FLPSZ]`, Section 3.2, p. 16): a subdivision of the elementary
`h × r`-wall in `G`, together with its outer boundary cycle `D` (tracing `R_0 ∪ C_0 ∪ R_{h-1} ∪
C_{r-1}`) and pegs. -/
structure Wall (G : Graph) (h r : ℕ) where
  /-- The underlying subdivision of the elementary `h × r`-wall in `G`. -/
  subdiv : Subdivision (elemWallAdj h r) (elemWallVerts h r) G
  /-- The outer boundary cycle `D` of the wall in `G` (tracing the subdivision of the outer
  boundary of the elementary wall). -/
  outerBoundary : Cycle
  /-- `D` is a valid cycle of `G` contained in the wall realization. -/
  outerBoundary_valid : outerBoundary.IsCycleIn G
  /-- Every vertex of `D` belongs to the wall realization. -/
  outerBoundary_verts : ∀ v ∈ outerBoundary.verts, v ∈ subdiv.verts
  /-- Every peg image lies on `D`. -/
  pegs_on_boundary : ∀ v, IsElemWallPeg h r v → subdiv.vertMap v ∈ outerBoundary.verts

namespace Wall

/-- The vertex set of a wall `W` in `G`. -/
def verts {G : Graph} {h r : ℕ} (W : Wall G h r) : Set ℕ :=
  W.subdiv.verts

/-- The edge-index set of a wall `W` in `G`. -/
def edges {G : Graph} {h r : ℕ} (W : Wall G h r) : Set ℕ :=
  W.subdiv.edges

/-- The set of vertices of row `i` (`i < h`) of the wall `W` (images of row-`i` branch vertices
and edge-paths along row `i`). -/
def rowVerts {G : Graph} {h r : ℕ} (W : Wall G h r) (i : ℕ) : Set ℕ :=
  {x | (∃ u ∈ elemWallRow h r i, x = W.subdiv.vertMap u) ∨
    ∃ u ∈ elemWallRow h r i, ∃ v ∈ elemWallRow h r i,
      (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).verts}

end Wall

end

/-! ## Elementary wall observations (Observations 3.4 and 3.5) -/

public section

lemma mem_elemWallCoords_iff {h r i j : ℕ} :
    (i, j) ∈ elemWallCoords h r ↔ i < h ∧ j < 2 * r ∧ isElemWallCorner h r i j = false := by
  simp only [elemWallCoords, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.not_eq_true']
  constructor
  · rintro ⟨i', hi', j', ⟨hj', hc⟩, hpair⟩
    cases hpair
    exact ⟨hi', hj', hc⟩
  · rintro ⟨hi, hj, hc⟩
    exact ⟨i, hi, j, ⟨hj, hc⟩, rfl⟩

lemma isElemWallCorner_eq_false_iff {h r i j : ℕ} :
    isElemWallCorner h r i j = false ↔
      ¬ (i = 0 ∧ j = 2 * r - 1) ∧
      ¬ (i = h - 1 ∧ j = if h % 2 = 0 then 2 * r - 1 else 0) := by
  simp only [isElemWallCorner, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq, not_and_or]

end

end MinorDecomp
