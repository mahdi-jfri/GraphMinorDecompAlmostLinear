module

public import MinorDecomp.Nest.Lemma107Full
public import MinorDecomp.Nest.ChildMapLemmas
public import MinorDecomp.Nest.CycleSplit
import MinorDecomp.Wram.FastArithHook

/-!
# The input of the last step of Lemma 10.7

Lemma 10.7 (`lem:band-step`, Section 10) ends the same way for every kind of band.
The proof traces the level cycles `D_1, …, D_{3n+2}` of each opening in a sphere, reads the closed
insides and the vortex from the sides of the traces, and cuts the child cylinders
from the sphere. This file states what a kind must supply for this last step, so
that the planar kind and the letter kinds can share it.

* `BandSphere G n`: one opening as a traced sphere. A map `M` of the sphere with an opening face
  `fOpen` and an outside face `fOut`, the cells of the graph with their refinements, the level
  cycles `D i` and their traces `Γ i`. The traces separate `fOpen` from `fOut` and are nested.
  The closed inside of level `i` (`insideV`, `insideE`) is read from the `fOpen` side of `Γ i`,
  and the vortex (`coreV`, `coreE`) from the `fOpen` side of the top trace.
* `BandSphereData`: the data of the whole band. The deletions, the cycle index and the outstanding
  graph as in `BandPicture`, one `BandSphere` per opening, the gap radial paths and the middle
  paths, and a host rendition. The host is drawn on the surface of the band. It holds everything
  outside the vortices of the openings, with one vortex cell per opening bounded by the top trace.
  For a letter the host is not a sphere, so the kind supplies it beside the spheres.

For the planar kind the sphere of an opening must not hold the closed level-`3n` inside of the
other opening (`foreign`). So the planar kind cuts its two-opening sphere along the top trace of
the other opening first.

The step itself (`BandSphereData → BandPicture` and the `BandChildren` of every assignment) is in
the files `Nest/Lemma107Band*.lean` that import this one.
-/

namespace MinorDecomp

@[expose] public section

/-! ## One opening as a traced sphere -/

/-- **One opening as a traced sphere**. The level `i : Fin (3n + 2)` is the
paper's `D_{i+1}`, and the top level `3n + 1` is `D_{3n+2}`.

* `M`: a valid map of the sphere whose labels are vertices of `G`. `fOpen` is the face of the
  opening and `fOut` a face outside the band. `ports` are the opening nodes, in order around
  `fOpen`.
* `cells`: the cells of `G` drawn in `M`, each with its refinement (`refs`). These are the
  conditions of `extractSphereChildCylinder` for cells that are all refined.
* `D i`: the level cycles, disjoint cycles of `G` whose edges lie in the cells. `Γ i`: the trace of
  `D i`, a cycle of `M` whose labels are the nodes of `D i`, with the chord of each cell crossed
  by `D i` on it (`PieceChordMatch`). Each trace separates `fOpen` from `fOut`, and the `fOpen`
  side of `Γ i` lies in the `fOpen` side of `Γ j` for `i < j`. -/
structure BandSphere (G : Graph) (n : ℕ) where
  /-- The map of the sphere. -/
  M : NodeMap
  valid : M.IsValid
  sphere : M.eulerChar = 2
  /-- The face of the opening. -/
  fOpen : Fin M.F
  /-- A face outside the band. -/
  fOut : Fin M.F
  nodes_lt : ∀ v, M.IsNode v → v < G.n
  /-- The cells of `G` drawn in `M`. -/
  cells : List Cell
  /-- The refinement of each cell. -/
  refs : ∀ k : Fin cells.length, CellRefinement M cells[k]
  cell_ord : ∀ c ∈ cells, c.ports.length ≤ 3
  cell_nd : ∀ c ∈ cells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ ∀ v ∈ c.verts, v < G.n
  cell_faces : ∀ k₁ k₂ : Fin cells.length, k₁ ≠ k₂ →
    ¬ M.SameFace (refs k₁).faceA (refs k₂).faceA ∧ ¬ M.SameFace (refs k₁).faceA (refs k₂).faceB ∧
    ¬ M.SameFace (refs k₁).faceB (refs k₂).faceA ∧ ¬ M.SameFace (refs k₁).faceB (refs k₂).faceB
  cell_open : ∀ k : Fin cells.length,
    ¬ M.SameFace (refs k).faceA fOpen ∧ ¬ M.SameFace (refs k).faceB fOpen
  cell_chords : ∀ k₁ k₂ : Fin cells.length, k₁ ≠ k₂ →
    ∀ a ∈ cells[k₁].ports, ∀ b ∈ cells[k₁].ports, a ≠ b →
    ∀ a' ∈ cells[k₂].ports, ∀ b' ∈ cells[k₂].ports, a' ≠ b' →
      ¬ M.SameEdge ((refs k₁).chord a b) ((refs k₂).chord a' b')
  cell_edges : ∀ c ∈ cells, ∀ e ∈ c.edges,
    ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts
  cell_edisj : ∀ k₁ k₂ : Fin cells.length, k₁ ≠ k₂ →
    ∀ e, e ∈ cells[k₁].edges → e ∉ cells[k₂].edges
  cell_np : ∀ c ∈ cells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports
  cell_sh : ∀ k₁ k₂ : Fin cells.length, k₁ ≠ k₂ →
    ∀ v ∈ cells[k₁].verts, v ∈ cells[k₂].verts → M.IsNode v
  /-- The opening nodes, in order around `fOpen`. -/
  ports : List ℕ
  ports_nodup : ports.Nodup
  ports_app : M.AppearsAround fOpen ports
  /-- The level cycles `D_1, …, D_{3n+2}`. -/
  D : Fin (3 * n + 2) → Cycle
  /-- The traces of the level cycles. -/
  Γ : Fin (3 * n + 2) → List (Fin M.F)
  D_cyc : ∀ i, (D i).IsCycleIn G
  D_disj : ∀ i j, i ≠ j → Disjoint {v | v ∈ (D i).verts} {v | v ∈ (D j).verts}
  D_cov : ∀ i, ∀ e ∈ (D i).edges, ∃ k : Fin cells.length, e ∈ cells[k].edges
  /-- The opening nodes are off the first level cycle. -/
  ports_off : ∀ v ∈ ports, v ∉ (D ⟨0, by wr_omega⟩).verts
  Γ_cyc : ∀ i, M.IsCycle (Γ i)
  Γ_len : ∀ i, 4 ≤ (Γ i).length
  Γ_lab : ∀ i, ∀ c ∈ Γ i,
    (∃ v ∈ (D i).verts, M.lab c = some v) ∧ ∃ v ∈ (D i).verts, M.lab (M.t0 c) = some v
  Γ_nodes : ∀ i v, (∃ c ∈ Γ i, M.lab c = some v) ↔ v ∈ (D i).verts ∧ M.IsNode v
  Γ_match : ∀ i, PieceChordMatch G M cells refs (D i) (Γ i)
  /-- Each trace separates the opening from the outside. -/
  Γ_sep : ∀ i, ¬ M.SameFaceSide (Γ i) fOpen fOut
  /-- The traces are nested: the opening side of `Γ i` lies in the opening side of `Γ j`. -/
  Γ_nested : ∀ i j, i < j → ∀ z, M.SameFaceSide (Γ i) z fOpen → M.SameFaceSide (Γ j) z fOpen

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-- The top level `3n + 1`, the paper's `D_{3n+2}`. -/
def top (n : ℕ) : Fin (3 * n + 2) := ⟨3 * n + 1, by wr_omega⟩

/-- The vertices of the closed inside of level `i`: the labels on the opening
side of `Γ i`, the vertices of the cells whose face `faceA` is on that side, and the cycle
`D i`. A cell crossed by `Γ i` lies on the side of its face `faceA`. -/
def insideV (i : Fin (3 * n + 2)) : Set ℕ :=
  {v | (∃ z, onChosenSide B.M.toMap (B.Γ i) B.fOpen z ∧ B.M.lab z = some v) ∨
    (∃ k : Fin B.cells.length, onChosenSide B.M.toMap (B.Γ i) B.fOpen (B.refs k).faceA ∧
      v ∈ B.cells[k].verts) ∨
    v ∈ (B.D i).verts}

/-- The edges of the closed inside of level `i`: the edges of the cells whose face `faceA` is on
the opening side of `Γ i`, and the edges of `D i`. -/
def insideE (i : Fin (3 * n + 2)) : Set ℕ :=
  {e | (∃ k : Fin B.cells.length, onChosenSide B.M.toMap (B.Γ i) B.fOpen (B.refs k).faceA ∧
      e ∈ B.cells[k].edges) ∨
    e ∈ (B.D i).edges}

/-- The vertices of the vortex at the top level: the labels on the opening side
of the top trace or on it, and the vertices of the cells whose face `faceA` is on the opening side.
This is the vertex set of the child of `extractSphereChildCylinder` without its center. -/
def coreV : Set ℕ :=
  {v | (∃ z, (onChosenSide B.M.toMap (B.Γ (top n)) B.fOpen z ∨ B.M.OnCycle (B.Γ (top n)) z) ∧
      B.M.lab z = some v) ∨
    ∃ k : Fin B.cells.length, onChosenSide B.M.toMap (B.Γ (top n)) B.fOpen (B.refs k).faceA ∧
      v ∈ B.cells[k].verts}

/-- The edges of the vortex at the top level: the edges of the cells whose face `faceA` is on the
opening side of the top trace. -/
def coreE : Set ℕ :=
  {e | ∃ k : Fin B.cells.length, onChosenSide B.M.toMap (B.Γ (top n)) B.fOpen (B.refs k).faceA ∧
    e ∈ B.cells[k].edges}

/-- The nodes of the top trace, in its order. -/
def topList : List ℕ :=
  (B.Γ (top n)).map fun c => (B.M.lab c).getD 0

end BandSphere

/-! ## The host -/

/-- The vertices of the host: the vertices of `G - Z` outside the outstanding graph and outside
the vortices, except the nodes of the top traces, which bound the vortex cells. -/
def bandHostV (G : Graph) {n k : ℕ} (Z : Finset ℕ) (Vout : Set ℕ)
    (sph : Fin k → BandSphere G n) : Set ℕ :=
  {v | v < G.n ∧ v ∉ Z ∧ v ∉ Vout ∧ ∀ o, v ∈ (sph o).coreV → v ∈ (sph o).topList}

/-- The edges of the host: the edges of `G - Z` outside the outstanding graph and the vortices. -/
def bandHostE (G : Graph) {n k : ℕ} (Z : Finset ℕ) (Eout : Set ℕ)
    (sph : Fin k → BandSphere G n) : Set ℕ :=
  {e | ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∉ Z ∧ (G.edge ⟨e, h⟩).2 ∉ Z ∧ e ∉ Eout ∧
    ∀ o, e ∉ (sph o).coreE}

/-! ## The input of the last step -/

/-- **The input of the last step of Lemma 10.7**, for the same parameters as
`BandPicture`.

* `Z`, `g`, `Vout`, `Eout`: as in `BandPicture`. The opening nodes of `o` are `(sph o).ports`.
* `sph o`: the traced sphere of opening `o`. Its level cycles are the cycles `D_i` of the paper.
  It avoids `Z`, its cells miss the outstanding edges, and it meets the outstanding graph only at
  the opening nodes of `o`. Its closed level-`3n` inside is not drawn in the sphere of another
  opening (`foreign`), and the top closed insides of different openings are disjoint.
* The enclosures, the parts of the cycles and the contacts of the gap radial paths are as in
  `BandPicture`, for the insides read from the spheres.
* Gap radial path `k` of `o` enters the sphere at `enter o k`, a node of the sphere on the top cycle
  or with a flag outside the top trace. From there to `cut o k` it runs in the cells and is
  orthogonal to every level cycle. Before `cut o k` it misses the other openings. Its last node on
  the top cycle is `join o k`, a node of the sphere, and the nodes of the top cycle on the radial
  paths come in the order of the terminals of the vortex cell.
* The middle paths and the guards are as in `BandPicture`.
* `host`: a rendition of the host graph (`bandHostV`, `bandHostE`) with boundary `S.sites` on the
  surface of the band. Its cells are ordinary except one vortex cell `hole o` per opening, whose
  terminals and vertices are the nodes of the top trace of `o`, in its order or reversed. -/
structure BandSphereData (D : ℕ → ℕ) (p n : ℕ) {S : Society} {R : Rendition}
    (T : TracedMap S R) (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (c : ℕ)
    (κ : BandKind) (r : ℕ) (blk : Fin (κ.blocks * r) → Fin K) (L Gd : List Path)
    (gpairs : List (ℕ × ℕ)) (nG : Fin κ.openings → ℕ)
    (gap : (o : Fin κ.openings) → Fin (nG o) → Fin K) where
  /-- The deletions. -/
  Z : Finset ℕ
  Z_card : Z.card ≤ D p
  Z_nonsociety : ∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites
  /-- The cycle index `g`. -/
  g : ℕ
  g_lt : g + 3 * n + 3 < s
  crop_lt : c < g
  g_le : g + 3 * n + 3 ≤ c + D p * n
  /-- The outstanding vertices, opening nodes and isolates included. -/
  Vout : Set ℕ
  /-- The outstanding edges. -/
  Eout : Set ℕ
  Vout_sub : ∀ v ∈ Vout, v < S.graph.n ∧ v ∉ Z
  Eout_sub : ∀ e ∈ Eout, ∃ h : e < S.graph.m,
    (S.graph.edge ⟨e, h⟩).1 ∈ Vout ∧ (S.graph.edge ⟨e, h⟩).2 ∈ Vout
  /-- The traced sphere of each opening. -/
  sph : Fin κ.openings → BandSphere S.graph n
  contact : ∀ e (h : e < S.graph.m), (S.graph.edge ⟨e, h⟩).1 ∉ Z →
    (S.graph.edge ⟨e, h⟩).2 ∉ Z → e ∉ Eout →
    ((S.graph.edge ⟨e, h⟩).1 ∈ Vout → ∃ o, (S.graph.edge ⟨e, h⟩).1 ∈ (sph o).ports) ∧
    ((S.graph.edge ⟨e, h⟩).2 ∈ Vout → ∃ o, (S.graph.edge ⟨e, h⟩).2 ∈ (sph o).ports)
  ports_Vout : ∀ o, ∀ v ∈ (sph o).ports, v ∈ Vout
  sph_Z : ∀ o, (∀ v, (sph o).M.IsNode v → v ∉ Z) ∧ ∀ c ∈ (sph o).cells, ∀ v ∈ c.verts, v ∉ Z
  cells_Eout : ∀ o, ∀ c ∈ (sph o).cells, ∀ e ∈ c.edges, e ∉ Eout
  /-- The sphere of `o` meets the outstanding graph only at the opening nodes of `o`. -/
  Vout_meet : ∀ o, ∀ v ∈ Vout, ((sph o).M.IsNode v ∨ ∃ c ∈ (sph o).cells, v ∈ c.verts) →
    v ∈ (sph o).ports
  /-- The society vertices are outside the outstanding graph and the top closed insides. -/
  sites_out : ∀ v ∈ S.sites, v ∉ Vout ∧ ∀ o, v ∉ (sph o).insideV (BandSphere.top n)
  /-- The top closed insides of different openings are disjoint. -/
  top_disj : ∀ o o', o ≠ o' →
    Disjoint ((sph o).insideV (BandSphere.top n)) ((sph o').insideV (BandSphere.top n))
  /-- The sphere of `o` does not draw the closed level-`3n` inside of another opening. -/
  foreign : ∀ o o', o ≠ o' → ∀ v ∈ (sph o').insideV ⟨3 * n, by wr_omega⟩,
    ¬ (sph o).M.IsNode v ∧ ∀ c ∈ (sph o).cells, v ∉ c.verts
  Dcyc_parts : ∀ o (i : Fin (3 * n + 2)), ∀ v ∈ ((sph o).D i).verts,
    v ∈ (C ⟨g + i.1 + 1, by have := i.2; wr_omega⟩).verts ∨ ∃ Q ∈ L, v ∈ Q.verts
  /-- The closed inside of level `i + 1` lies in the inner graph `I(C_{g+i+2})` for
  `i + 1 ≤ 3n`. -/
  enclose : ∀ o (i : Fin (3 * n + 2)) (hi : i.1 < 3 * n),
    (∀ v ∈ (sph o).insideV i,
      v ∈ (T.ringInner hR arcChoice hN ⟨g + i.1 + 2, by wr_omega⟩).verts) ∧
    ∀ e ∈ (sph o).insideE i, e ∈ (T.ringInner hR arcChoice hN ⟨g + i.1 + 2, by wr_omega⟩).edges
  /-- The outstanding graph lies in the inner graph `I(C_{g+2})`. -/
  enclose_out : (∀ v ∈ Vout, v ∈ (T.ringInner hR arcChoice hN ⟨g + 2, by wr_omega⟩).verts) ∧
    ∀ e ∈ Eout, e ∈ (T.ringInner hR arcChoice hN ⟨g + 2, by wr_omega⟩).edges
  /-- The index on the radial path of gap radial path `k` of its first opening node. -/
  cut : (o : Fin κ.openings) → Fin (nG o) → ℕ
  /-- The index on the radial path of gap radial path `k` of its last node on `D_{3n+2}`. -/
  join : (o : Fin κ.openings) → Fin (nG o) → ℕ
  /-- The index on the radial path of gap radial path `k` where it enters the sphere of `o`. -/
  enter : (o : Fin κ.openings) → Fin (nG o) → ℕ
  enter_le : ∀ o k, enter o k ≤ join o k
  join_lt_cut : ∀ o k, join o k < cut o k ∧ cut o k < (P (gap o k)).verts.length
  cut_opening : ∀ o k, (P (gap o k)).verts.getD (cut o k) 0 ∈ (sph o).ports ∧
    (P (gap o k)).verts.getD (cut o k) 0 ∈ (C ⟨g, by wr_omega⟩).verts ∧
    ∀ j < cut o k, ∀ o', (P (gap o k)).verts.getD j 0 ∉ (sph o').ports
  /-- Up to `cut`, a gap radial path meets each cycle of its opening in its contact with the cycle,
  and its whole contact with that cycle comes before `cut`. -/
  contacts : ∀ o k (i : Fin (3 * n + 2)),
    (∀ j ≤ cut o k, ((P (gap o k)).verts.getD j 0 ∈ ((sph o).D i).verts ↔
      (P (gap o k)).verts.getD j 0 ∈ (C ⟨g + i.1 + 1, by have := i.2; wr_omega⟩).verts)) ∧
    ∀ j < (P (gap o k)).verts.length,
      (P (gap o k)).verts.getD j 0 ∈ (C ⟨g + i.1 + 1, by have := i.2; wr_omega⟩).verts →
      j < cut o k
  /-- Up to `cut`, a gap radial path misses `Z` and the top closed insides of the other openings. -/
  ray_off : ∀ o k, ∀ j ≤ cut o k, (P (gap o k)).verts.getD j 0 ∉ Z ∧
    ∀ o', o' ≠ o → (P (gap o k)).verts.getD j 0 ∉ (sph o').insideV (BandSphere.top n)
  /-- A gap radial path enters the sphere at a node on the top cycle or with a flag on the side of
  `fOut` of the top trace. For the planar kind it enters at its society end, a label of the outer
  face. For a letter it enters at its first node of the child sphere after its last contact with the
  cycle of `D_{3n+3}`. -/
  enter_out : ∀ o k, (sph o).M.IsNode ((P (gap o k)).verts.getD (enter o k) 0) ∧
    ((P (gap o k)).verts.getD (enter o k) 0 ∈ ((sph o).D (BandSphere.top n)).verts ∨
      ∃ z, (sph o).M.lab z = some ((P (gap o k)).verts.getD (enter o k) 0) ∧
        (sph o).M.SameFaceSide ((sph o).Γ (BandSphere.top n)) z (sph o).fOut)
  /-- From `enter` to `cut`, a gap radial path runs in the cells of the sphere. -/
  ray_cells : ∀ o k, ∀ e ∈ ((P (gap o k)).subpath (enter o k) (cut o k)).edges,
    ∃ k' : Fin (sph o).cells.length, e ∈ (sph o).cells[k'].edges
  /-- From `enter` to `cut`, a gap radial path is orthogonal to every level cycle of its opening. -/
  ray_orth : ∀ o k (i : Fin (3 * n + 2)),
    IsOrthogonalToCycle ((P (gap o k)).subpath (enter o k) (cut o k)) ((sph o).D i)
  /-- `join` is the last node of `D_{3n+2}` on the radial path before `cut`, for the rendition and
  for the sphere. -/
  join_last : ∀ o k,
    (P (gap o k)).verts.getD (join o k) 0 ∈ ((sph o).D (BandSphere.top n)).verts ∧
    R.map.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
    (sph o).M.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
    ∀ j, join o k < j → j ≤ cut o k →
      (P (gap o k)).verts.getD j 0 ∈ ((sph o).D (BandSphere.top n)).verts →
      ¬ R.map.IsNode ((P (gap o k)).verts.getD j 0) ∧
      ¬ (sph o).M.IsNode ((P (gap o k)).verts.getD j 0)
  /-- The contacts of the gap radial paths of an opening appear on each of its cycles in gap order,
  up to orientation. -/
  gap_order : ∀ o i,
    CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) ((sph o).D i)).last)
      ((sph o).D i).verts ∨
    CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) ((sph o).D i)).last)
      ((sph o).D i).verts.reverse
  /-- The leg of a gap radial path misses the closed inner graph of the cycle `C (g + 3n + 1)`. -/
  leg_outside : ∀ o k, ∀ v ∈ ((P (gap o k)).subpath 0 (join o k)).verts,
    v ∉ (T.ringClosedInner hR arcChoice hN ⟨g + 3 * n + 1, by wr_omega⟩).verts
  /-- The middle paths: `n` paths of each family of `L`. -/
  sel : Fin κ.families → Fin n → Fin r
  sel_mono : ∀ φ, StrictMono (sel φ)
  rail_avoid : ∀ φ t,
    (∀ v ∈ (letterPath L r φ.1 (sel φ t).1).verts, v ∉ Z ∧ v ∉ Vout ∧
      ∀ o, v ∉ (sph o).insideV (BandSphere.top n) ∧
        ∀ k, v ∉ ((P (gap o k)).subpath 0 (cut o k)).verts) ∧
    ∀ e ∈ (letterPath L r φ.1 (sel φ t).1).edges, e ∉ Eout
  /-- The guards miss the rectangles, as in `BandPicture`. -/
  guard_meets : ∀ j (hj : j < gpairs.length), ∀ o i, ∀ v ∈ (Gd.getD j ⟨[], []⟩).verts,
    v ∈ (sph o).insideV i →
    v ∈ Vout ∨ ∃ a ∈ [(gpairs[j]'hj).1, (gpairs[j]'hj).2], ∃ ha : a < K,
      κ.InGap r blk o.1 a ∧ ∃ q < (P ⟨a, ha⟩).verts.length, (P ⟨a, ha⟩).verts.getD q 0 = v ∧
        ((∀ q' < q, (P ⟨a, ha⟩).verts.getD q' 0 ∉ (sph o).ports) ∨
          v ∈ (sph o).insideV ⟨0, by wr_omega⟩)
  /-- The host rendition. -/
  host : Rendition
  /-- The vortex cell of each opening in the host. -/
  hole : Fin κ.openings → Fin host.cells.length
  host_rend : host.IsBorderedRenditionOn S.graph (bandHostV S.graph Z Vout sph)
    (bandHostE S.graph Z Eout sph) S.sites
  host_euler : host.map.eulerChar = κ.eulerChar
  host_orient : host.map.IsOrientable ↔ κ.isOrientable = true
  hole_inj : Function.Injective hole
  hole_disj : ∀ o₁ o₂, o₁ ≠ o₂ →
    ∀ (h₁ : host.cells[hole o₁].face < host.map.F) (h₂ : host.cells[hole o₂].face < host.map.F)
      (z₁ z₂ : Fin host.map.F), host.map.SameFace ⟨_, h₁⟩ z₁ → host.map.SameFace ⟨_, h₂⟩ z₂ →
      ¬ host.map.SameVertex z₁ z₂
  host_ordinary : ∀ i : Fin host.cells.length, (∀ o, i ≠ hole o) → host.cells[i].IsOrdinary
  /-- Whether the terminals of the vortex cell of `o` read the top trace backwards. -/
  rev : Fin κ.openings → Bool
  hole_ports : ∀ o, host.cells[hole o].ports =
    if rev o then (sph o).topList.reverse else (sph o).topList
  hole_verts : ∀ o, host.cells[hole o].verts = host.cells[hole o].ports
  hole_edges : ∀ o, host.cells[hole o].edges = []
  /-- The nodes of the top cycle on the gap radial paths come in the order of the terminals of the
  vortex cell. -/
  top_order : ∀ o (w : Fin (nG o) → ℕ),
    (∀ k, w k ∈ ((P (gap o k)).subpath (enter o k) (cut o k)).verts ∧
      w k ∈ ((sph o).D (BandSphere.top n)).verts ∧ (sph o).M.IsNode (w k)) →
    (List.ofFn w).Sublist host.cells[hole o].ports

end

end MinorDecomp
