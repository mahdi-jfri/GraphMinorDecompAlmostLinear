module

public import MinorDecomp.Statement.Society
public import MinorDecomp.Society.Depth
import MinorDecomp.Maps.Basic
import MinorDecomp.Maps.Faces
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Renditions on closed surfaces

This file defines renditions of graphs on closed surfaces, matching the paper's definitions in
Section 2 and Section 4 ("Cells and renditions") of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

> A *rendition* describes the graph in a surface using cell disks, with all crossings confined to
> cells and distinct cells meeting only at boundary vertices. A cell incident with at least four
> boundary vertices is a vortex. A *cylindrical rendition* is a disk rendition with one distinguished
> cell and no other vortex. Its depth is the maximum transaction order in its vortex, with respect to
> that cell's boundary order, and is zero if it has no vortex.

> A surface decomposition consists of a drawing, possibly with crossings, and cell disks as in
> [TW24, Definition 12]. Their boundaries meet the drawing only at vertices, called nodes.
> Distinct disks meet only at common nodes. Each edge interior belongs to one disk. Each node
> denotes a different graph vertex. A cell keeps its own vertex and edge lists, so even a cell with
> three nodes can contain a nonplanar graph. Its attachment vertices are its boundary nodes, in
> their cyclic order. […] The society of each vortex uses its attachment vertices in cyclic order.
> A society's depth is its largest transaction order, or zero if there is none. The breadth is the
> number of vortices. The depth of a rendition is the maximum depth of its vortex societies, and is
> zero when there are no vortices.

## Main definitions

* `Cell.IsOrdinary`, `Cell.IsVortex`: a cell is ordinary iff it has at most three terminals, and a
  vortex iff it has at least four terminals.
* `SurfaceRendition`: a closed map `map : NodeMap` (whose labeled vertices are the nodes) and a
  list of cells `cells : List Cell`.
* `SurfaceRendition.IsRenditionOn G V R`: `R` is a rendition of the induced subgraph `G[V]` on a
  closed surface, keeping original vertex labels in `V` and original edge numbers of `G[V]`.
  Specialized to `SurfaceRendition.IsRenditionOff G A R` (`V = Finset.range G.n \ A`, for `G - A`).
* `SurfaceRendition.vortices`, `SurfaceRendition.ordinaryCells`, `SurfaceRendition.breadth`: the
  vortex cells, non-vortex cells, and number of vortices.
* `SurfaceRendition.DepthAtMost`: every vortex cell `c` has `(c.toSociety G).depth` at most the
  given bound.
* `SurfaceRendition.DisjointVortexDisks`: distinct vortex cells occupy distinct faces and share no
  terminals (equivalently, in a valid rendition, no vertices).

## Main results

* `SurfaceRendition.depthAtMost_iff_transactions`: `SurfaceRendition.DepthAtMost` is equivalent
  to transaction order bounds.
* `SurfaceRendition.DisjointVortexDisks.verts_disjoint`: in a valid rendition, disjoint closed
  vortex disks imply disjoint vortex vertex sets.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Non-vortex cells and vortices -/

/-- A cell is ordinary when it has at most three terminals (Section 2: "A cell with at most three
boundary vertices is ordinary"). -/
def Cell.IsOrdinary (c : Cell) : Prop :=
  c.ports.length ≤ 3

/-- A cell is a vortex when it is not ordinary, i.e., has at least four terminals (Section 2:
"The other cells are vortices"). -/
def Cell.IsVortex (c : Cell) : Prop :=
  4 ≤ c.ports.length

/-! ## Surface renditions -/

/-- A rendition of a graph on a closed surface (Section 4, "Cells and renditions"): a closed map
whose labeled vertices are the nodes, together with its cells. -/
structure SurfaceRendition where
  /-- The closed map of the surface, with the nodes as labels. -/
  map : NodeMap
  /-- The cells of the rendition. -/
  cells : List Cell

namespace SurfaceRendition

/-- `R` is a rendition of the induced subgraph `G[V]` on a closed surface (Section 4, following
`Rendition.IsRendition` without the outer face or society vertices):
- `R.map` is a valid closed map whose labeled vertices (nodes) lie in `V`;
- each cell has distinct terminals inside its vertex list (all in `V`) appearing in cyclic order
  around its own face;
- distinct cells occupy distinct faces;
- every edge number listed in a cell is an edge of `G` with both ends in that cell;
- every edge of `G` with both ends in `V` belongs to a unique cell;
- every vertex in `V` is a node or lies in some cell;
- every node lying in a cell is a terminal of it; and
- any vertex lying in two distinct cells is a node. -/
def IsRenditionOn (G : Graph) (V : Finset ℕ) (R : SurfaceRendition) : Prop :=
  R.map.IsValid ∧
  (∀ v, R.map.IsNode v → v ∈ V) ∧
  (∀ c ∈ R.cells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v ∈ V) ∧
    ∃ h : c.face < R.map.F, R.map.AppearsAround ⟨c.face, h⟩ c.ports) ∧
  (∀ i j : Fin R.cells.length, i ≠ j → ∀ (hi : R.cells[i].face < R.map.F)
    (hj : R.cells[j].face < R.map.F),
    ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩) ∧
  (∀ c ∈ R.cells, ∀ j ∈ c.edges, ∃ h : j < G.m,
    (G.edge ⟨j, h⟩).1 ∈ c.verts ∧ (G.edge ⟨j, h⟩).2 ∈ c.verts) ∧
  (∀ j : Fin G.m, (G.edge j).1 ∈ V → (G.edge j).2 ∈ V →
    ∃ i : Fin R.cells.length, j.1 ∈ R.cells[i].edges ∧
      ∀ i' : Fin R.cells.length, j.1 ∈ R.cells[i'].edges → i' = i) ∧
  (∀ v ∈ V, R.map.IsNode v ∨ ∃ c ∈ R.cells, v ∈ c.verts) ∧
  (∀ c ∈ R.cells, ∀ v ∈ c.verts, R.map.IsNode v → v ∈ c.ports) ∧
  ∀ i j : Fin R.cells.length, i ≠ j →
    ∀ v ∈ R.cells[i].verts, v ∈ R.cells[j].verts → R.map.IsNode v

/-- `R` is a rendition of `G - A` on a closed surface, preserving original vertex labels in
`V(G) \ A` and original edge numbers of `G - A`. -/
def IsRenditionOff (G : Graph) (A : Finset ℕ) (R : SurfaceRendition) : Prop :=
  R.IsRenditionOn G (Finset.range G.n \ A)

/-- The vortex cells of `R`: all cells with at least four terminals. -/
def vortices (R : SurfaceRendition) : List Cell :=
  R.cells.filter fun c => decide (4 ≤ c.ports.length)

/-- The non-vortex cells of `R`: all cells with at most three terminals. -/
def ordinaryCells (R : SurfaceRendition) : List Cell :=
  R.cells.filter fun c => decide (c.ports.length ≤ 3)

/-- The breadth of `R`: the number of vortices (Section 4: "The breadth counts the vortices"). -/
def breadth (R : SurfaceRendition) : ℕ :=
  R.vortices.length

/-- `R` has depth at most `d` with respect to `G`: every vortex cell's society has depth at most
`d`. -/
def DepthAtMost (G : Graph) (R : SurfaceRendition) (d : ℕ) : Prop :=
  ∀ c ∈ R.vortices, (c.toSociety G).depth ≤ d

/-- The closed vortex disks of `R` are pairwise disjoint: distinct vortex cells occupy distinct
faces of `R.map` and share no terminals (in our combinatorial map encoding, a closed disk inside a
cell's face meets the rest of the drawing only at the corners of its terminals, so two closed vortex
disks in distinct faces are disjoint iff they share no terminal). -/
def DisjointVortexDisks (R : SurfaceRendition) : Prop :=
  ∀ i j : Fin R.cells.length, i ≠ j → R.cells[i].IsVortex → R.cells[j].IsVortex →
    (∀ v ∈ R.cells[i].ports, v ∉ R.cells[j].ports) ∧
    ∀ (hi : R.cells[i].face < R.map.F) (hj : R.cells[j].face < R.map.F),
      ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩

end SurfaceRendition

end

public section

/-! ## Basic cell and list lemmas -/

lemma Cell.isVortex_iff_not_isOrdinary (c : Cell) : c.IsVortex ↔ ¬ c.IsOrdinary := by
  unfold Cell.IsVortex Cell.IsOrdinary
  omega

lemma SurfaceRendition.mem_vortices_iff {R : SurfaceRendition} {c : Cell} :
    c ∈ R.vortices ↔ c ∈ R.cells ∧ c.IsVortex := by
  simp [SurfaceRendition.vortices, Cell.IsVortex]

lemma SurfaceRendition.mem_ordinaryCells_iff {R : SurfaceRendition} {c : Cell} :
    c ∈ R.ordinaryCells ↔ c ∈ R.cells ∧ c.IsOrdinary := by
  simp [SurfaceRendition.ordinaryCells, Cell.IsOrdinary]

/-! ## Accessors and structural properties of `SurfaceRendition.IsRenditionOn` -/

namespace SurfaceRendition

section IsRenditionOn

variable {G : Graph} {V : Finset ℕ} {R : SurfaceRendition}

lemma IsRenditionOn.node_mem (hR : R.IsRenditionOn G V) {v : ℕ} (hv : R.map.IsNode v) : v ∈ V :=
  hR.2.1 v hv

lemma IsRenditionOn.cell_ports_nodup (hR : R.IsRenditionOn G V) {c : Cell} (hc : c ∈ R.cells) :
    c.ports.Nodup :=
  (hR.2.2.1 c hc).1

lemma IsRenditionOn.cell_ports_subset_verts (hR : R.IsRenditionOn G V) {c : Cell}
    (hc : c ∈ R.cells) {v : ℕ} (hv : v ∈ c.ports) : v ∈ c.verts :=
  (hR.2.2.1 c hc).2.1 v hv

lemma IsRenditionOn.cell_verts_subset (hR : R.IsRenditionOn G V) {c : Cell} (hc : c ∈ R.cells)
    {v : ℕ} (hv : v ∈ c.verts) : v ∈ V :=
  (hR.2.2.1 c hc).2.2.1 v hv

lemma IsRenditionOn.cell_appearsAround (hR : R.IsRenditionOn G V) {c : Cell} (hc : c ∈ R.cells) :
    ∃ h : c.face < R.map.F, R.map.AppearsAround ⟨c.face, h⟩ c.ports :=
  (hR.2.2.1 c hc).2.2.2

lemma IsRenditionOn.distinct_faces (hR : R.IsRenditionOn G V) {i j : Fin R.cells.length}
    (hij : i ≠ j) (hi : R.cells[i].face < R.map.F) (hj : R.cells[j].face < R.map.F) :
    ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩ :=
  hR.2.2.2.1 i j hij hi hj

lemma IsRenditionOn.cell_edge_ends (hR : R.IsRenditionOn G V) {c : Cell} (hc : c ∈ R.cells)
    {j : ℕ} (hj : j ∈ c.edges) :
    ∃ h : j < G.m, (G.edge ⟨j, h⟩).1 ∈ c.verts ∧ (G.edge ⟨j, h⟩).2 ∈ c.verts :=
  hR.2.2.2.2.1 c hc j hj

lemma IsRenditionOn.edge_unique_cell (hR : R.IsRenditionOn G V) (j : Fin G.m)
    (h1 : (G.edge j).1 ∈ V) (h2 : (G.edge j).2 ∈ V) :
    ∃ i : Fin R.cells.length, j.1 ∈ R.cells[i].edges ∧
      ∀ i' : Fin R.cells.length, j.1 ∈ R.cells[i'].edges → i' = i :=
  hR.2.2.2.2.2.1 j h1 h2

lemma IsRenditionOn.vert_covered (hR : R.IsRenditionOn G V) {v : ℕ} (hv : v ∈ V) :
    R.map.IsNode v ∨ ∃ c ∈ R.cells, v ∈ c.verts :=
  hR.2.2.2.2.2.2.1 v hv

lemma IsRenditionOn.node_in_cell_is_port (hR : R.IsRenditionOn G V) {c : Cell} (hc : c ∈ R.cells)
    {v : ℕ} (hv : v ∈ c.verts) (hn : R.map.IsNode v) : v ∈ c.ports :=
  hR.2.2.2.2.2.2.2.1 c hc v hv hn

lemma IsRenditionOn.shared_vert_is_node (hR : R.IsRenditionOn G V) {i j : Fin R.cells.length}
    (hij : i ≠ j) {v : ℕ} (hi : v ∈ R.cells[i].verts) (hj : v ∈ R.cells[j].verts) :
    R.map.IsNode v :=
  hR.2.2.2.2.2.2.2.2 i j hij v hi hj

/-- Every terminal of a cell in a valid surface rendition is a node of the map. -/
lemma IsRenditionOn.port_isNode (hR : R.IsRenditionOn G V) {c : Cell} (hc : c ∈ R.cells)
    {v : ℕ} (hv : v ∈ c.ports) : R.map.IsNode v := by
  obtain ⟨hf, x, _, pos, _, _, hlab⟩ := hR.cell_appearsAround hc
  rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
  exact ⟨R.map.faceStep^[pos ⟨k, hk⟩] x, hlab ⟨k, hk⟩⟩

/-- In a valid surface rendition, the list `R.cells` has no duplicate cells (distinct indices
occupy distinct faces). -/
lemma IsRenditionOn.cells_nodup (hR : R.IsRenditionOn G V) : R.cells.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  by_contra hij
  obtain ⟨hfi, _⟩ := hR.cell_appearsAround (List.getElem_mem i.2)
  obtain ⟨hfj, _⟩ := hR.cell_appearsAround (List.getElem_mem j.2)
  have hface : (⟨R.cells[i].face, hfi⟩ : Fin R.map.F) = ⟨R.cells[j].face, hfj⟩ :=
    Fin.ext (congrArg Cell.face heq)
  exact hR.distinct_faces hij hfi hfj (hface ▸ R.map.toMap.sameFace_refl _)

/-- Distinct cells in `R.cells` have distinct faces. -/
lemma IsRenditionOn.distinct_faces_of_ne (hR : R.IsRenditionOn G V) {c₁ c₂ : Cell}
    (hc₁ : c₁ ∈ R.cells) (hc₂ : c₂ ∈ R.cells) (hne : c₁ ≠ c₂)
    (h1 : c₁.face < R.map.F) (h2 : c₂.face < R.map.F) :
    ¬ R.map.SameFace ⟨c₁.face, h1⟩ ⟨c₂.face, h2⟩ := by
  rcases List.mem_iff_getElem.mp hc₁ with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hc₂ with ⟨j, hj, rfl⟩
  have hij : (⟨i, hi⟩ : Fin R.cells.length) ≠ ⟨j, hj⟩ := fun h => by
    have : i = j := congrArg Fin.val h
    subst this
    exact hne rfl
  exact hR.distinct_faces hij h1 h2

/-- Any vertex belonging to two distinct cells `c₁ ≠ c₂` of `R` is a node (and hence a terminal of
both cells). -/
lemma IsRenditionOn.shared_vert_is_node_of_ne (hR : R.IsRenditionOn G V) {c₁ c₂ : Cell}
    (hc₁ : c₁ ∈ R.cells) (hc₂ : c₂ ∈ R.cells) (hne : c₁ ≠ c₂) {v : ℕ}
    (hv₁ : v ∈ c₁.verts) (hv₂ : v ∈ c₂.verts) : R.map.IsNode v := by
  rcases List.mem_iff_getElem.mp hc₁ with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hc₂ with ⟨j, hj, rfl⟩
  have hij : (⟨i, hi⟩ : Fin R.cells.length) ≠ ⟨j, hj⟩ := fun h => by
    have : i = j := congrArg Fin.val h
    subst this
    exact hne rfl
  exact hR.shared_vert_is_node hij hv₁ hv₂

end IsRenditionOn

/-! ## Depth characterization -/

private lemma Path.mem_verts_of_edge' {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) (hge : 2 ≤ P.verts.length) {v : ℕ} (hv : v ∈ P.verts) :
    ∃ i : Fin P.edges.length, ∃ h : P.edges[i] < G.m, P.edges[i] ∈ E ∧
      ((G.edge ⟨P.edges[i], h⟩).1 = v ∨ (G.edge ⟨P.edges[i], h⟩).2 = v) := by
  rcases hP with ⟨_, _, hlen, _, hedges⟩
  rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
  by_cases hke : k < P.edges.length
  · obtain ⟨h, hE, hJ⟩ := hedges ⟨k, hke⟩
    refine ⟨⟨k, hke⟩, h, hE, ?_⟩
    rw [List.getD_eq_getElem _ _ hk] at hJ
    rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · have hkpred : k - 1 < P.edges.length := by omega
    obtain ⟨h, hE, hJ⟩ := hedges ⟨k - 1, hkpred⟩
    refine ⟨⟨k - 1, hkpred⟩, h, hE, ?_⟩
    have hidx : (k - 1) + 1 = k := by omega
    rw [hidx, List.getD_eq_getElem _ _ hk] at hJ
    rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl h1

private lemma exists_transaction_cellSociety_iff_on {G : Graph} {V : Finset ℕ}
    {R : SurfaceRendition} (hR : R.IsRenditionOn G V) (hV : V ⊆ Finset.range G.n)
    {c : Cell} (hc : c ∈ R.cells) {k : ℕ} :
    (∃ T : Transaction, T.IsTransactionIn G {v | v ∈ c.verts} {j | j ∈ c.edges} c.ports ∧
      T.paths.length = k) ↔
    (∃ T : Transaction, T.IsTransaction (c.toSociety G) ∧ T.paths.length = k) := by
  have hc_lt : ∀ v ∈ c.verts, v < G.n := fun v hv => Finset.mem_range.mp (hV (hR.cell_verts_subset hc hv))
  constructor
  · rintro ⟨T, ⟨hpaths, hdisj, A, B, hA, hB, hAB, hends⟩, hlen⟩
    let mapPath : Path → Path := fun P => ⟨P.verts, P.edges.map fun e => c.edges.idxOf e⟩
    refine ⟨⟨T.paths.map mapPath⟩, ⟨?_, ?_, A, B, hA, hB, hAB, ?_⟩, by simp [hlen]⟩
    · intro P' hP'
      rw [List.mem_map] at hP'
      rcases hP' with ⟨P, hP, rfl⟩
      rcases hpaths P hP with ⟨⟨hne, hnd, hplen, hVp, hedges⟩, hinner⟩
      refine ⟨⟨hne, hnd, by simp [mapPath, hplen], fun v hv => hc_lt v (hVp v hv), ?_⟩, hinner⟩
      intro i
      have hi : i.1 < P.edges.length := by simpa [mapPath] using i.2
      obtain ⟨hjm, hje, hJ⟩ := hedges ⟨i.1, hi⟩
      have hidx : c.edges.idxOf P.edges[i.1] < (c.toSociety G).graph.m := by
        simp only [Cell.toSociety, Graph.m, List.length_map]
        exact List.idxOf_lt_length_iff.mpr hje
      have hget : (mapPath P).edges[i] = c.edges.idxOf P.edges[i.1] := by simp [mapPath]
      refine ⟨hget ▸ hidx, hget ▸ hidx, ?_⟩
      have hedge_eq : (c.toSociety G).graph.edge ⟨(mapPath P).edges[i], hget ▸ hidx⟩ =
          G.edge ⟨P.edges[i.1], hjm⟩ := by
        simp only [Graph.edge, Cell.toSociety, List.getElem_map, hget, List.getElem_idxOf]
        exact List.getD_eq_getElem _ _ hjm
      rw [hedge_eq]
      exact hJ
    · intro i j hij v hvi hvj
      have hi : i.1 < T.paths.length := by simpa using i.2
      have hj : j.1 < T.paths.length := by simpa using j.2
      have hne : (⟨i.1, hi⟩ : Fin T.paths.length) ≠ ⟨j.1, hj⟩ :=
        fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp only [Fin.getElem_fin, List.getElem_map, mapPath] at hvi hvj
      exact hdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne v hvi hvj
    · intro P' hP'
      rw [List.mem_map] at hP'
      rcases hP' with ⟨P, hP, rfl⟩
      exact hends P hP
  · rintro ⟨T, ⟨hpaths, hdisj, A, B, hA, hB, hAB, hends⟩, hlen⟩
    let unmapPath : Path → Path := fun P => ⟨P.verts, P.edges.map fun idx => c.edges.getD idx 0⟩
    refine ⟨⟨T.paths.map unmapPath⟩, ⟨?_, ?_, A, B, hA, hB, hAB, ?_⟩, by simp [hlen]⟩
    · intro P' hP'
      rw [List.mem_map] at hP'
      rcases hP' with ⟨P, hP, rfl⟩
      rcases hpaths P hP with ⟨⟨hne, hnd, hplen, hVp, hedges⟩, hinner⟩
      have hfl_ne : P.first ≠ P.last := by
        intro hfl
        rcases hends P hP with ⟨hf, hl⟩ | ⟨hf, hl⟩
        · exact Set.disjoint_left.mp hAB hf (hfl ▸ hl)
        · exact Set.disjoint_left.mp hAB hl (hfl ▸ hf)
      have hge2 : 2 ≤ P.verts.length := by
        cases hv : P.verts with
        | nil => exact (hne hv).elim
        | cons a l =>
          cases l with
          | nil =>
            exfalso
            apply hfl_ne
            simp [Path.first, Path.last, hv]
          | cons b l' => simp
      have hV_cell : ∀ v ∈ P.verts, v ∈ c.verts := by
        intro v hv
        obtain ⟨i, hi_lt, _, hve⟩ := Path.mem_verts_of_edge' ⟨hne, hnd, hplen, hVp, hedges⟩ hge2 hv
        have hi_clen : P.edges[i] < c.edges.length := by simpa [Cell.toSociety, Graph.m] using hi_lt
        have hj_mem : c.edges[P.edges[i]]'hi_clen ∈ c.edges := List.getElem_mem hi_clen
        obtain ⟨hjm, h1, h2⟩ := hR.cell_edge_ends hc hj_mem
        have hedge_eq : (c.toSociety G).graph.edge ⟨P.edges[i], hi_lt⟩ =
            G.edge ⟨c.edges[P.edges[i]]'hi_clen, hjm⟩ := by
          simp only [Graph.edge, Cell.toSociety, List.getElem_map]
          rw [List.getD_eq_getElem _ _ hjm]
        rw [hedge_eq] at hve
        rcases hve with rfl | rfl
        · exact h1
        · exact h2
      refine ⟨⟨hne, hnd, by simp [unmapPath, hplen], hV_cell, ?_⟩, hinner⟩
      intro i
      have hi : i.1 < P.edges.length := by simpa [unmapPath] using i.2
      obtain ⟨hidx_lt, _, hJ⟩ := hedges ⟨i.1, hi⟩
      have hi_clen : P.edges[i.1] < c.edges.length := by
        simpa [Cell.toSociety, Graph.m] using hidx_lt
      have hget : (unmapPath P).edges[i] = c.edges[P.edges[i.1]]'hi_clen := by
        simp only [Fin.getElem_fin, unmapPath, List.getElem_map]
        exact List.getD_eq_getElem _ _ hi_clen
      have hj_mem : c.edges[P.edges[i.1]]'hi_clen ∈ c.edges := List.getElem_mem hi_clen
      obtain ⟨hjm, _, _⟩ := hR.cell_edge_ends hc hj_mem
      refine ⟨hget ▸ hjm, hget ▸ hj_mem, ?_⟩
      have hedge_eq : G.edge ⟨(unmapPath P).edges[i], hget ▸ hjm⟩ =
          (c.toSociety G).graph.edge ⟨P.edges[i.1], hidx_lt⟩ := by
        simp only [Graph.edge, Cell.toSociety, List.getElem_map, hget]
        exact (List.getD_eq_getElem _ _ hjm).symm
      rw [hedge_eq]
      exact hJ
    · intro i j hij v hvi hvj
      have hi : i.1 < T.paths.length := by simpa using i.2
      have hj : j.1 < T.paths.length := by simpa using j.2
      have hne : (⟨i.1, hi⟩ : Fin T.paths.length) ≠ ⟨j.1, hj⟩ :=
        fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp only [Fin.getElem_fin, List.getElem_map, unmapPath] at hvi hvj
      exact hdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne v hvi hvj
    · intro P' hP'
      rw [List.mem_map] at hP'
      rcases hP' with ⟨P, hP, rfl⟩
      exact hends P hP

/-- `R.DepthAtMost G d` agrees with the transaction-order characterization of `Rendition.DepthAtMost`
on every vortex cell. -/
theorem depthAtMost_iff_transactions {G : Graph} {V : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOn G V) (hV : V ⊆ Finset.range G.n) (d : ℕ) :
    R.DepthAtMost G d ↔
      ∀ c ∈ R.cells, c.IsVortex → ∀ T : Transaction,
        T.IsTransactionIn G {v | v ∈ c.verts} {j | j ∈ c.edges} c.ports → T.paths.length ≤ d := by
  constructor
  · intro h c hc hvo T hT
    have hcV : c ∈ R.vortices := mem_vortices_iff.mpr ⟨hc, hvo⟩
    obtain ⟨T', hT', hlen⟩ := (exists_transaction_cellSociety_iff_on hR hV hc).mp ⟨T, hT, rfl⟩
    exact hlen ▸ (Society.depth_le_iff.mp (h c hcV) T' hT')
  · intro h c hcV
    rcases mem_vortices_iff.mp hcV with ⟨hc, hvo⟩
    rw [Society.depth_le_iff]
    intro T hT
    obtain ⟨T', hT', hlen⟩ := (exists_transaction_cellSociety_iff_on hR hV hc).mpr ⟨T, hT, rfl⟩
    exact hlen ▸ h c hc hvo T' hT'

/-! ## Pairwise disjoint closed vortex disks -/

/-- In a valid surface rendition with pairwise disjoint closed vortex disks, distinct vortex cells
have disjoint vertex sets. -/
theorem DisjointVortexDisks.verts_disjoint {G : Graph} {V : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOn G V) (hD : R.DisjointVortexDisks)
    {c₁ c₂ : Cell} (hc₁ : c₁ ∈ R.cells) (hc₂ : c₂ ∈ R.cells) (hne : c₁ ≠ c₂)
    (hv₁ : c₁.IsVortex) (hv₂ : c₂.IsVortex) {v : ℕ} (h1 : v ∈ c₁.verts) : v ∉ c₂.verts := by
  intro h2
  have hnode : R.map.IsNode v := hR.shared_vert_is_node_of_ne hc₁ hc₂ hne h1 h2
  have hp1 : v ∈ c₁.ports := hR.node_in_cell_is_port hc₁ h1 hnode
  have hp2 : v ∈ c₂.ports := hR.node_in_cell_is_port hc₂ h2 hnode
  rcases List.mem_iff_getElem.mp hc₁ with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hc₂ with ⟨j, hj, rfl⟩
  have hij : (⟨i, hi⟩ : Fin R.cells.length) ≠ ⟨j, hj⟩ := fun h => by
    have : i = j := congrArg Fin.val h
    subst this
    exact hne rfl
  exact (hD ⟨i, hi⟩ ⟨j, hj⟩ hij hv₁ hv₂).1 v hp1 hp2

/-- In a valid surface rendition, `R.vortices` has no duplicate entries. -/
lemma IsRenditionOn.vortices_nodup {G : Graph} {V : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOn G V) : R.vortices.Nodup :=
  hR.cells_nodup.filter _

/-- Indexed version of `verts_disjoint` over `R.vortices`. -/
theorem DisjointVortexDisks.vortices_verts_disjoint {G : Graph} {V : Finset ℕ}
    {R : SurfaceRendition} (hR : R.IsRenditionOn G V) (hD : R.DisjointVortexDisks)
    {i j : Fin R.vortices.length} (hij : i ≠ j) {v : ℕ}
    (h1 : v ∈ R.vortices[i].verts) : v ∉ R.vortices[j].verts := by
  have hi_mem := mem_vortices_iff.mp (List.getElem_mem i.2)
  have hj_mem := mem_vortices_iff.mp (List.getElem_mem j.2)
  have hne : R.vortices[i] ≠ R.vortices[j] := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hR.vortices_nodup
    exact hij (hinj heq)
  exact hD.verts_disjoint hR hi_mem.1 hj_mem.1 hne hi_mem.2 hj_mem.2 h1

/-- Indexed distinct-faces property over `R.vortices`. -/
theorem IsRenditionOn.vortices_faces_distinct {G : Graph} {V : Finset ℕ}
    {R : SurfaceRendition} (hR : R.IsRenditionOn G V)
    {i j : Fin R.vortices.length} (hij : i ≠ j)
    (hi : R.vortices[i].face < R.map.F) (hj : R.vortices[j].face < R.map.F) :
    ¬ R.map.SameFace ⟨R.vortices[i].face, hi⟩ ⟨R.vortices[j].face, hj⟩ := by
  have hi_mem := mem_vortices_iff.mp (List.getElem_mem i.2)
  have hj_mem := mem_vortices_iff.mp (List.getElem_mem j.2)
  have hne : R.vortices[i] ≠ R.vortices[j] := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hR.vortices_nodup
    exact hij (hinj heq)
  exact hR.distinct_faces_of_ne hi_mem.1 hj_mem.1 hne hi hj

end SurfaceRendition

end

end MinorDecomp
