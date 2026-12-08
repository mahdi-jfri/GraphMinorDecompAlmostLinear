module

public import MinorDecomp.Statement.Society
public import MinorDecomp.Maps.Faces
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Grounded cycles, subgraphs, and cell ownership in disk renditions

This file introduces the foundational graph and rendition definitions for Section 10
("Preserve the outer radial paths", Claim 10.A and Lemma 10.3) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

* `Cycle` and `Cycle.IsCycleIn G C`: a simple cycle in a graph `G` (allowing parallel-edge digons
  of length `2` and loops of length `1`, matching `Map.IsCycle`), listing vertices and edge numbers
  in cyclic order.
* `Subgraph`, `Subgraph.IsSubgraphOf`, `Path.toSubgraph`, `Cycle.toSubgraph`, `unionPaths`,
  `AgreesOn`, `IsCoterminal`: vertex/edge subgraphs and coterminality of linkages with selected
  radial paths on an outer graph (`[KTW, Definition 2.17]`).
* `Rendition.cellOfEdge`, `Rendition.IsGrounded`, `Rendition.AvoidsCenter`: cell ownership of
  edges and grounded cycles ("A grounded cycle uses edges in at least two cells, all ordinary";
  `[TW24, Definition 23]`).
* Structural lemmas on grounded cycles: every cell switch occurs at a node; a grounded cycle has
  at least two nodes and at least two transition nodes; any grounded cycle has at most one maximal
  passage through any non-vortex cell; two vertex-disjoint grounded cycles traverse disjoint sets of
  non-vortex cells.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Cycles in graphs -/

/-- A cycle in a graph: its vertices in cyclic order and the edge numbers joining consecutive
vertices (`edges[i]` joins `verts[i]` and `verts[(i + 1) % verts.length]`). -/
structure Cycle where
  /-- The vertices of the cycle, in cyclic order. -/
  verts : List ℕ
  /-- `edges[i]` is the edge number joining `verts[i]` to `verts[(i + 1) % verts.length]`. -/
  edges : List ℕ

namespace Cycle

/-- `C` is a simple cycle of `G` (allowing digons of length `2` and loops of length `1`):
`C.verts` is nonempty and duplicate-free, `C.edges` has the same length and is duplicate-free,
all vertices are `< G.n`, and each `edges[i]` is an edge of `G` joining `verts[i]` and
`verts[(i + 1) % length]`. -/
def IsCycleIn (G : Graph) (C : Cycle) : Prop :=
  0 < C.verts.length ∧
  C.edges.length = C.verts.length ∧
  C.verts.Nodup ∧
  C.edges.Nodup ∧
  (∀ v ∈ C.verts, v < G.n) ∧
  ∀ i : Fin C.edges.length, ∃ h : C.edges[i] < G.m,
    Joins (G.edge ⟨C.edges[i], h⟩)
      (C.verts.getD i.1 0) (C.verts.getD ((i.1 + 1) % C.verts.length) 0)

/-- Reversing the orientation of a cycle: `verts` is reversed and `edges` is rotated/reversed so
that edge `i` still joins `verts'[i]` to `verts'[(i + 1) % L]`. -/
def reverse (C : Cycle) : Cycle where
  verts := C.verts.reverse
  edges := (C.edges.rotate (C.edges.length - 1)).reverse

end Cycle

/-! ## Subgraphs and coterminality -/

/-- A subgraph of `G` specified by a set of vertices and a set of edge numbers. -/
structure Subgraph where
  /-- Vertex set of the subgraph. -/
  verts : Set ℕ
  /-- Edge-index set of the subgraph. -/
  edges : Set ℕ

namespace Subgraph

/-- `H` is a valid subgraph of `G`: its vertices are `< G.n`, its edges are `< G.m`, and every edge
in `H.edges` has both endpoints in `H.verts`. -/
def IsSubgraphOf (G : Graph) (H : Subgraph) : Prop :=
  (∀ v ∈ H.verts, v < G.n) ∧
  (∀ e ∈ H.edges, ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ H.verts ∧ (G.edge ⟨e, h⟩).2 ∈ H.verts)

/-- Union of two subgraphs. -/
def union (H₁ H₂ : Subgraph) : Subgraph where
  verts := H₁.verts ∪ H₂.verts
  edges := H₁.edges ∪ H₂.edges

/-- Two subgraphs `H₁, H₂` agree in vertices and edges on a region `W`. -/
def AgreesOn (H₁ H₂ W : Subgraph) : Prop :=
  H₁.verts ∩ W.verts = H₂.verts ∩ W.verts ∧ H₁.edges ∩ W.edges = H₂.edges ∩ W.edges

end Subgraph

/-- The subgraph formed by a single path. -/
def Path.toSubgraph (P : Path) : Subgraph where
  verts := {v | v ∈ P.verts}
  edges := {e | e ∈ P.edges}

/-- The subgraph formed by a single cycle. -/
def Cycle.toSubgraph (C : Cycle) : Subgraph where
  verts := {v | v ∈ C.verts}
  edges := {e | e ∈ C.edges}

/-- The union subgraph of a list of paths. -/
def unionPaths (Ps : List Path) : Subgraph where
  verts := {v | ∃ P ∈ Ps, v ∈ P.verts}
  edges := {e | ∃ P ∈ Ps, e ∈ P.edges}

/-- A linkage `L` is *coterminal* with selected radial paths `Rs` on `O` when their unions intersect
`O` in the same vertices and edges (`[KTW, Definition 2.17]`). -/
def IsCoterminal (L Rs : List Path) (O : Subgraph) : Prop :=
  Subgraph.AgreesOn (unionPaths L) (unionPaths Rs) O

/-! ## Cell ownership and grounded cycles -/

namespace Rendition

/-- A cycle `C` is *grounded* in a rendition `R` of `S` when it is a simple cycle of `S.graph`
using edges in at least two cells, all ordinary (Section 10; `[TW24, Definition 23]`). -/
def IsGrounded (S : Society) (R : Rendition) (C : Cycle) : Prop :=
  C.IsCycleIn S.graph ∧
  (∀ e ∈ C.edges, ∀ c ∈ R.cells, e ∈ c.edges → c.ports.length ≤ 3) ∧
  ∃ i₁ i₂ : Fin R.cells.length, i₁ ≠ i₂ ∧
    (∃ e₁ ∈ C.edges, e₁ ∈ R.cells[i₁].edges) ∧
    (∃ e₂ ∈ C.edges, e₂ ∈ R.cells[i₂].edges)

/-- A cycle `C` uses no edge of the distinguished cell `R.center`. -/
def AvoidsCenter (R : Rendition) (C : Cycle) : Prop :=
  ∀ h : R.center < R.cells.length, ∀ e ∈ C.edges, e ∉ R.cells[R.center].edges

/-- The unique cell index owning edge `j < S.graph.m` in a valid rendition `R` of `S`. -/
noncomputable def cellOfEdge {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {j : ℕ} (hj : j < S.graph.m) : Fin R.cells.length :=
  (hR.2.2.2.2.2.2.2.2.1 j hj).choose

/-- The cell index owning the `(t % L)`-th edge of a cycle `C` in `S.graph`. -/
noncomputable def cycleCellAt {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) (t : ℕ) : Fin R.cells.length :=
  cellOfEdge hR (hC.2.2.2.2.2 ⟨t % C.verts.length, by rw [hC.2.1]; exact Nat.mod_lt _ hC.1⟩).choose

/-- The nodes of `R.map` visited by cycle `C`, in cyclic order along `C`. -/
noncomputable def cycleNodes (R : Rendition) (C : Cycle) : List ℕ :=
  letI := Classical.decPred R.map.IsNode
  C.verts.filter (fun v => decide (R.map.IsNode v))

/-- Position `k` of a grounded cycle `C` is a *transition position* if the incoming edge
`C.edges[(k + L - 1) % L]` and outgoing edge `C.edges[k]` belong to different cells of `R`. -/
def IsTransitionPos {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) (k : Fin C.verts.length) : Prop :=
  cycleCellAt hR hC (k.1 + C.verts.length - 1) ≠ cycleCellAt hR hC k.1

/-- The transition nodes of a grounded cycle `C`: the vertices at transition positions, in cyclic
order along `C` (used for the standard nest track of `[KTW, Definition 2.14]`). -/
noncomputable def transitionNodes {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) : List ℕ :=
  letI := Classical.decPred (IsTransitionPos hR hC)
  ((List.finRange C.verts.length).filter (fun k => decide (IsTransitionPos hR hC k))).map
    (fun k => C.verts[k.1]'k.2)

end Rendition

end

/-! ## Basic lemmas on `Cycle`, `Subgraph`, and `Rendition` -/

public section

namespace Cycle

theorem IsCycleIn.edge_lt {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    (i : Fin C.edges.length) : C.edges[i] < G.m :=
  (hC.2.2.2.2.2 i).choose

theorem IsCycleIn.edge_joins {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    (i : Fin C.edges.length) :
    Joins (G.edge ⟨C.edges[i], hC.edge_lt i⟩)
      (C.verts[i.1]'(hC.2.1 ▸ i.2))
      (C.verts[(i.1 + 1) % C.verts.length]'(Nat.mod_lt _ hC.1)) := by
  have hj := (hC.2.2.2.2.2 i).choose_spec
  have hi : i.1 < C.verts.length := hC.2.1 ▸ i.2
  have hmod : (i.1 + 1) % C.verts.length < C.verts.length := Nat.mod_lt _ hC.1
  simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hmod] at hj
  exact hj

theorem IsCycleIn.mem_edges_lt {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    {e : ℕ} (he : e ∈ C.edges) : e < G.m := by
  rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
  exact hC.edge_lt ⟨i, hi⟩

theorem IsCycleIn.reverse {G : Graph} {C : Cycle} (hC : C.IsCycleIn G) :
    C.reverse.IsCycleIn G := by
  rcases hC with ⟨hpos, hlen, hvnd, hend, hbound, hjoins⟩
  have hlen' : C.reverse.edges.length = C.reverse.verts.length := by
    simp [Cycle.reverse, hlen]
  refine ⟨by simpa [Cycle.reverse] using hpos, hlen',
    List.nodup_reverse.mpr hvnd,
    List.nodup_reverse.mpr (List.nodup_rotate.mpr hend),
    fun v hv => hbound v (List.mem_reverse.mp hv), ?_⟩
  intro ⟨i, hi⟩
  have hiL : i < C.verts.length := by simp [Cycle.reverse, hlen] at hi; exact hi
  let j : ℕ := (C.verts.length - 1 - i + (C.verts.length - 1)) % C.verts.length
  have hjL : j < C.edges.length := by rw [hlen]; exact Nat.mod_lt _ hpos
  have hedge_eq : C.reverse.edges[i]'hi = C.edges[j]'hjL := by
    simp only [Cycle.reverse, List.getElem_reverse, List.length_rotate, List.getElem_rotate,
      hlen, j]
  obtain ⟨hlt, hj_joins⟩ := hjoins ⟨j, hjL⟩
  refine ⟨hedge_eq ▸ hlt, ?_⟩
  have heq_edge : G.edge ⟨C.reverse.edges[(⟨i, hi⟩ : Fin C.reverse.edges.length)], hedge_eq ▸ hlt⟩ =
      G.edge ⟨C.edges[(⟨j, hjL⟩ : Fin C.edges.length)], hlt⟩ := by
    congr 1; exact Fin.ext hedge_eq
  rw [heq_edge]
  have hmod1 : (j + 1) % C.verts.length = C.verts.length - 1 - i := by
    dsimp only [j]
    rw [Nat.mod_add_mod]
    have hsum : C.verts.length - 1 - i + (C.verts.length - 1) + 1 =
        (C.verts.length - 1 - i) + C.verts.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : j = C.verts.length - 1 - ((i + 1) % C.verts.length) := by
    dsimp only [j]
    by_cases hlast : i + 1 = C.verts.length
    · have h1 : C.verts.length - 1 - i = 0 := by omega
      rw [hlast, Nat.mod_self, h1, Nat.zero_add, Nat.sub_zero, Nat.mod_eq_of_lt (by omega)]
    · have hlt' : i + 1 < C.verts.length := by omega
      rw [Nat.mod_eq_of_lt hlt']
      have hsum : C.verts.length - 1 - i + (C.verts.length - 1) =
          (C.verts.length - 1 - (i + 1)) + C.verts.length := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hi_rev : i < C.reverse.verts.length := by simpa [Cycle.reverse] using hiL
  have hi1_rev : (i + 1) % C.reverse.verts.length < C.reverse.verts.length :=
    Nat.mod_lt _ (by simpa [Cycle.reverse] using hpos)
  rw [List.getD_eq_getElem _ _ hi_rev, List.getD_eq_getElem _ _ hi1_rev]
  simp only [Cycle.reverse, List.length_reverse, List.getElem_reverse]
  simp only [List.getD_eq_getElem _ _ (by omega : j < C.verts.length), hmod1,
      List.getD_eq_getElem _ _ (by omega : C.verts.length - 1 - i < C.verts.length)] at hj_joins
  simp only [← hmod2]
  exact hj_joins.symm

end Cycle

namespace Subgraph

theorem agreesOn_mono {H₁ H₂ W₁ W₂ : Subgraph} (h : AgreesOn H₁ H₂ W₂)
    (hv : W₁.verts ⊆ W₂.verts) (he : W₁.edges ⊆ W₂.edges) : AgreesOn H₁ H₂ W₁ := by
  refine ⟨?_, ?_⟩
  · ext x; constructor <;> intro ⟨hx1, hx2⟩
    · have : x ∈ H₁.verts ∩ W₂.verts := ⟨hx1, hv hx2⟩
      rw [h.1] at this; exact ⟨this.1, hx2⟩
    · have : x ∈ H₂.verts ∩ W₂.verts := ⟨hx1, hv hx2⟩
      rw [← h.1] at this; exact ⟨this.1, hx2⟩
  · ext x; constructor <;> intro ⟨hx1, hx2⟩
    · have : x ∈ H₁.edges ∩ W₂.edges := ⟨hx1, he hx2⟩
      rw [h.2] at this; exact ⟨this.1, hx2⟩
    · have : x ∈ H₂.edges ∩ W₂.edges := ⟨hx1, he hx2⟩
      rw [← h.2] at this; exact ⟨this.1, hx2⟩

end Subgraph

namespace Rendition

/-! ## Cell ownership lemmas -/

theorem IsRendition.map_valid {S : Society} {R : Rendition} (hR : R.IsRendition S) :
    R.map.IsValid := hR.1

theorem IsRendition.map_sphere {S : Society} {R : Rendition} (hR : R.IsRendition S) :
    R.map.eulerChar = 2 := hR.2.1

theorem IsRendition.node_lt {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {v : ℕ} (hv : R.map.IsNode v) : v < S.graph.n := hR.2.2.1 v hv

theorem IsRendition.outer_appears {S : Society} {R : Rendition} (hR : R.IsRendition S) :
    ∃ h : R.outer < R.map.F, R.map.AppearsAround ⟨R.outer, h⟩ S.sites := hR.2.2.2.1

theorem IsRendition.cell_props {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {c : Cell} (hc : c ∈ R.cells) :
    c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v < S.graph.n) ∧
      ∃ h : c.face < R.map.F, R.map.AppearsAround ⟨c.face, h⟩ c.ports :=
  hR.2.2.2.2.1 c hc

theorem IsRendition.cell_ne_outer {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {c : Cell} (hc : c ∈ R.cells) (hcf : c.face < R.map.F) (ho : R.outer < R.map.F) :
    ¬ R.map.SameFace ⟨c.face, hcf⟩ ⟨R.outer, ho⟩ :=
  hR.2.2.2.2.2.1 c hc hcf ho

theorem IsRendition.cells_face_disjoint {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {i j : Fin R.cells.length} (hij : i ≠ j)
    (hi : R.cells[i].face < R.map.F) (hj : R.cells[j].face < R.map.F) :
    ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩ :=
  hR.2.2.2.2.2.2.1 i j hij hi hj

theorem IsRendition.edge_ends_in_cell {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {c : Cell} (hc : c ∈ R.cells) {j : ℕ} (hj : j ∈ c.edges) :
    ∃ h : j < S.graph.m, (S.graph.edge ⟨j, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨j, h⟩).2 ∈ c.verts :=
  hR.2.2.2.2.2.2.2.1 c hc j hj

theorem IsRendition.node_in_cell_is_port {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {c : Cell} (hc : c ∈ R.cells) {v : ℕ} (hv : v ∈ c.verts) (hn : R.map.IsNode v) :
    v ∈ c.ports :=
  hR.2.2.2.2.2.2.2.2.2.2.1 c hc v hv hn

theorem IsRendition.shared_vert_is_node {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {i j : Fin R.cells.length} (hij : i ≠ j) {v : ℕ}
    (hi : v ∈ R.cells[i].verts) (hj : v ∈ R.cells[j].verts) :
    R.map.IsNode v :=
  hR.2.2.2.2.2.2.2.2.2.2.2 i j hij v hi hj

theorem IsRendition.site_isNode {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {v : ℕ} (hv : v ∈ S.sites) : R.map.IsNode v := by
  obtain ⟨_, x, _, pos, _, _, hlab⟩ := hR.outer_appears
  rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
  exact ⟨R.map.faceStep^[pos ⟨k, hk⟩] x, hlab ⟨k, hk⟩⟩

theorem cellOfEdge_mem {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {j : ℕ} (hj : j < S.graph.m) :
    j ∈ R.cells[cellOfEdge hR hj].edges :=
  (hR.2.2.2.2.2.2.2.2.1 j hj).choose_spec.1

theorem cellOfEdge_unique {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {j : ℕ} (hj : j < S.graph.m) {i : Fin R.cells.length} (hi : j ∈ R.cells[i].edges) :
    i = cellOfEdge hR hj :=
  (hR.2.2.2.2.2.2.2.2.1 j hj).choose_spec.2 i hi

theorem cellOfEdge_eq_iff {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {j : ℕ} (hj : j < S.graph.m) {i : Fin R.cells.length} :
    cellOfEdge hR hj = i ↔ j ∈ R.cells[i].edges :=
  ⟨fun h => h ▸ cellOfEdge_mem hR hj, fun h => (cellOfEdge_unique hR hj h).symm⟩

theorem cellOfEdge_ends_mem {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {j : ℕ} (hj : j < S.graph.m) {u v : ℕ} (hJ : Joins (S.graph.edge ⟨j, hj⟩) u v) :
    u ∈ R.cells[cellOfEdge hR hj].verts ∧ v ∈ R.cells[cellOfEdge hR hj].verts := by
  obtain ⟨h', h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem (cellOfEdge hR hj).2)
    (cellOfEdge_mem hR hj)
  rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

theorem cycleCellAt_congr {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) {t₁ t₂ : ℕ}
    (h : t₁ % C.verts.length = t₂ % C.verts.length) :
    cycleCellAt hR hC t₁ = cycleCellAt hR hC t₂ := by
  unfold cycleCellAt
  have hfin : (⟨t₁ % C.verts.length, by rw [hC.2.1]; exact Nat.mod_lt _ hC.1⟩ : Fin C.edges.length) =
      ⟨t₂ % C.verts.length, by rw [hC.2.1]; exact Nat.mod_lt _ hC.1⟩ := Fin.ext h
  rw [cellOfEdge_eq_iff]
  have hm := cellOfEdge_mem hR (hC.edge_lt ⟨t₂ % C.verts.length, by rw [hC.2.1]; exact Nat.mod_lt _ hC.1⟩)
  simpa [hfin] using hm

theorem cycleCellAt_eq_of_lt {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) {k : ℕ} (hk : k < C.verts.length) :
    cycleCellAt hR hC k = cellOfEdge hR (hC.edge_lt ⟨k, hC.2.1.symm ▸ hk⟩) := by
  unfold cycleCellAt
  rw [cellOfEdge_eq_iff]
  have hm := cellOfEdge_mem hR (hC.edge_lt ⟨k, hC.2.1.symm ▸ hk⟩)
  have hfin : (⟨k % C.verts.length, by rw [hC.2.1]; exact Nat.mod_lt _ hC.1⟩ : Fin C.edges.length) =
      ⟨k, hC.2.1.symm ▸ hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  simpa [hfin] using hm

theorem cycleCellAt_add_length {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) (t : ℕ) :
    cycleCellAt hR hC (t + C.verts.length) = cycleCellAt hR hC t :=
  cycleCellAt_congr hR hC (Nat.add_mod_right t C.verts.length)

theorem cycleCellAt_ends_mem {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) (t : ℕ) :
    C.verts[t % C.verts.length]'(Nat.mod_lt _ hC.1) ∈ R.cells[cycleCellAt hR hC t].verts ∧
    C.verts[(t + 1) % C.verts.length]'(Nat.mod_lt _ hC.1) ∈ R.cells[cycleCellAt hR hC t].verts := by
  let idx : Fin C.edges.length := ⟨t % C.verts.length, by rw [hC.2.1]; exact Nat.mod_lt _ hC.1⟩
  have hj := hC.edge_joins idx
  have hm := cellOfEdge_ends_mem hR (hC.edge_lt idx) hj
  have hmod : (t % C.verts.length + 1) % C.verts.length = (t + 1) % C.verts.length :=
    Nat.mod_add_mod t C.verts.length 1
  refine ⟨hm.1, ?_⟩
  have h2 := hm.2
  simp only [idx, hmod] at h2
  exact h2

theorem isTransitionPos_of_ne {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) {t : ℕ}
    (hne : cycleCellAt hR hC t ≠ cycleCellAt hR hC (t + 1)) :
    IsTransitionPos hR hC ⟨(t + 1) % C.verts.length, Nat.mod_lt _ hC.1⟩ := by
  unfold IsTransitionPos
  dsimp only
  have hL : 0 < C.verts.length := hC.1
  have hprev : ((t + 1) % C.verts.length + C.verts.length - 1) % C.verts.length = t % C.verts.length := by
    have h1 : (t + 1) % C.verts.length + C.verts.length - 1 =
        (t + 1) % C.verts.length + (C.verts.length - 1) := by omega
    rw [h1, Nat.mod_add_mod]
    have h2 : t + 1 + (C.verts.length - 1) = t + C.verts.length := by omega
    rw [h2, Nat.add_mod_right]
  rw [cycleCellAt_congr hR hC hprev, cycleCellAt_congr hR hC (Nat.mod_mod _ _)]
  exact hne

/-! ## Structural lemmas on grounded cycles -/

theorem IsGrounded.length_ge_two {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hG : IsGrounded S R C) : 2 ≤ C.verts.length := by
  rcases hG with ⟨hC, _, i₁, i₂, hne, ⟨e₁, he₁, hc₁⟩, ⟨e₂, he₂, hc₂⟩⟩
  have h1 : e₁ ≠ e₂ := by
    intro heq; subst heq
    have hj := hC.mem_edges_lt he₁
    exact hne ((cellOfEdge_unique hR hj hc₁).trans (cellOfEdge_unique hR hj hc₂).symm)
  rcases List.mem_iff_getElem.mp he₁ with ⟨a, ha, rfl⟩
  rcases List.mem_iff_getElem.mp he₂ with ⟨b, hb, rfl⟩
  have hab : a ≠ b := fun h => h1 (by subst h; rfl)
  have hEL := hC.2.1
  omega

theorem isTransitionPos_isNode {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) {k : Fin C.verts.length}
    (ht : IsTransitionPos hR hC k) : R.map.IsNode (C.verts[k.1]'k.2) := by
  have hL : 0 < C.verts.length := hC.1
  have hprev_next : (k.1 + C.verts.length - 1 + 1) % C.verts.length = k.1 := by
    have hsum : k.1 + C.verts.length - 1 + 1 = k.1 + C.verts.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
  have hv_prev : C.verts[k.1]'k.2 ∈ R.cells[cycleCellAt hR hC (k.1 + C.verts.length - 1)].verts := by
    have := (cycleCellAt_ends_mem hR hC (k.1 + C.verts.length - 1)).2
    simpa [hprev_next] using this
  have hv_curr : C.verts[k.1]'k.2 ∈ R.cells[cycleCellAt hR hC k.1].verts := by
    have := (cycleCellAt_ends_mem hR hC k.1).1
    simpa [Nat.mod_eq_of_lt k.2] using this
  exact hR.shared_vert_is_node ht hv_prev hv_curr

theorem transitionNodes_sublist_cycleNodes {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) :
    (transitionNodes hR hC).Sublist (cycleNodes R C) := by
  classical
  unfold transitionNodes cycleNodes
  have hmap : C.verts = (List.finRange C.verts.length).map (fun k => C.verts[k.1]'k.2) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  conv_rhs => rw [hmap, List.filter_map]
  apply List.Sublist.map
  have hsub : ∀ (l : List (Fin C.verts.length)),
      (l.filter (fun k => decide (IsTransitionPos hR hC k))).Sublist
      (l.filter (fun k => decide (R.map.IsNode (C.verts[k.1]'k.2)))) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons]
      by_cases h1 : IsTransitionPos hR hC a
      · have h2 : R.map.IsNode (C.verts[a.1]'a.2) := isTransitionPos_isNode hR hC h1
        simp only [h1, h2, decide_true, ↓reduceIte]
        exact List.Sublist.cons_cons a ih
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact List.Sublist.cons a ih
        · exact ih
  exact hsub (List.finRange C.verts.length)

theorem cycleNodes_sublist_verts (R : Rendition) (C : Cycle) :
    (cycleNodes R C).Sublist C.verts :=
  List.filter_sublist

/-- A grounded cycle has at least two transition positions (since it uses edges in at least two
distinct cells, the cyclic sequence of cell owners must switch at least twice). -/
theorem IsGrounded.exists_two_transitionPos {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hG : IsGrounded S R C) :
    ∃ k₁ k₂ : Fin C.verts.length, k₁ ≠ k₂ ∧
      IsTransitionPos hR hG.1 k₁ ∧ IsTransitionPos hR hG.1 k₂ := by
  have hC := hG.1
  have hL : 0 < C.verts.length := hC.1
  have hEL : C.edges.length = C.verts.length := hC.2.1
  rcases hG.2.2 with ⟨i₁, i₂, hi12, ⟨e₁, he₁, hce₁⟩, ⟨e₂, he₂, hce₂⟩⟩
  rcases List.mem_iff_getElem.mp he₁ with ⟨a, ha, rfl⟩
  rcases List.mem_iff_getElem.mp he₂ with ⟨b, hb, rfl⟩
  have haL : a < C.verts.length := by omega
  have hbL : b < C.verts.length := by omega
  let f : ℕ → Fin R.cells.length := cycleCellAt hR hC
  have hfa : f a = i₁ := by
    dsimp only [f]; rw [cycleCellAt_eq_of_lt hR hC haL, cellOfEdge_eq_iff]; exact hce₁
  have hfb : f b = i₂ := by
    dsimp only [f]; rw [cycleCellAt_eq_of_lt hR hC hbL, cellOfEdge_eq_iff]; exact hce₂
  have find_switch : ∀ (x y : ℕ), x < y → f x ≠ f y →
      ∃ t, x < t ∧ t ≤ y ∧ f (t - 1) = f x ∧ f t ≠ f x := by
    intro x y hxy hne
    have hex : ∃ d, d < y - x ∧ f (x + d + 1) ≠ f x := ⟨y - x - 1, by omega, by
      have : x + (y - x - 1) + 1 = y := by omega
      rw [this]; exact hne.symm⟩
    classical
    let d := Nat.find hex
    have hd_spec := Nat.find_spec hex
    refine ⟨x + d + 1, by omega, by omega, ?_, hd_spec.2⟩
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hnot := Nat.find_min hex (show d - 1 < d by omega)
      push Not at hnot
      have hprev := hnot (by omega)
      have heq : x + d + 1 - 1 = x + (d - 1) + 1 := by omega
      rwa [heq]
  have hab : a ≠ b := fun h => hi12 (hfa.symm.trans ((congrArg f h).trans hfb))
  let b' := if a < b then b else b + C.verts.length
  have hb'_gt : a < b' := by dsimp only [b']; split_ifs <;> omega
  have hb'_lt : b' < a + C.verts.length := by dsimp only [b']; split_ifs <;> omega
  have hfb' : f b' = i₂ := by
    dsimp only [b']
    split_ifs
    · exact hfb
    · exact (cycleCellAt_add_length hR hC b).trans hfb
  have hfaL : f (a + C.verts.length) = i₁ := (cycleCellAt_add_length hR hC a).trans hfa
  obtain ⟨t₁, ht1a, ht1b, ht1p, ht1n⟩ := find_switch a b' hb'_gt (by rw [hfa, hfb']; exact hi12)
  obtain ⟨t₂, ht2a, ht2b, ht2p, ht2n⟩ := find_switch b' (a + C.verts.length) (by omega)
    (by rw [hfb', hfaL]; exact hi12.symm)
  have ht1_trans : IsTransitionPos hR hC ⟨t₁ % C.verts.length, Nat.mod_lt _ hL⟩ := by
    have h := isTransitionPos_of_ne hR hC (t := t₁ - 1)
      (by rw [Nat.sub_add_cancel (by omega)]; exact fun heq => ht1n (heq.symm.trans ht1p))
    have hfin : (⟨(t₁ - 1 + 1) % C.verts.length, Nat.mod_lt _ hL⟩ : Fin C.verts.length) =
        ⟨t₁ % C.verts.length, Nat.mod_lt _ hL⟩ := Fin.ext (by rw [Nat.sub_add_cancel (by omega)])
    rwa [hfin] at h
  have ht2_trans : IsTransitionPos hR hC ⟨t₂ % C.verts.length, Nat.mod_lt _ hL⟩ := by
    have h := isTransitionPos_of_ne hR hC (t := t₂ - 1)
      (by rw [Nat.sub_add_cancel (by omega)]; exact fun heq => ht2n (heq.symm.trans ht2p))
    have hfin : (⟨(t₂ - 1 + 1) % C.verts.length, Nat.mod_lt _ hL⟩ : Fin C.verts.length) =
        ⟨t₂ % C.verts.length, Nat.mod_lt _ hL⟩ := Fin.ext (by rw [Nat.sub_add_cancel (by omega)])
    rwa [hfin] at h
  refine ⟨⟨t₁ % C.verts.length, Nat.mod_lt _ hL⟩, ⟨t₂ % C.verts.length, Nat.mod_lt _ hL⟩,
    ?_, ht1_trans, ht2_trans⟩
  intro heq
  have hmod : t₁ % C.verts.length = t₂ % C.verts.length := congrArg Fin.val heq
  have h1 : (t₁ + (t₂ - t₁)) % C.verts.length = t₁ % C.verts.length := by
    rw [Nat.add_sub_of_le (by omega), hmod]
  have h2 : (t₁ % C.verts.length + (t₂ - t₁)) % C.verts.length = t₁ % C.verts.length := by
    rwa [Nat.mod_add_mod]
  set r := t₁ % C.verts.length
  have hr : r < C.verts.length := Nat.mod_lt _ hL
  by_cases hsum : r + (t₂ - t₁) < C.verts.length
  · rw [Nat.mod_eq_of_lt hsum] at h2; omega
  · have hsub : (r + (t₂ - t₁)) % C.verts.length = r + (t₂ - t₁) - C.verts.length := by
      have hs : r + (t₂ - t₁) = (r + (t₂ - t₁) - C.verts.length) + C.verts.length := by omega
      conv_lhs => rw [hs]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at h2; omega

theorem IsGrounded.transitionNodes_length_ge_two {S : Society} {R : Rendition}
    (hR : R.IsRendition S) {C : Cycle} (hG : IsGrounded S R C) :
    2 ≤ (transitionNodes hR hG.1).length := by
  classical
  obtain ⟨k₁, k₂, hne, ht₁, ht₂⟩ := hG.exists_two_transitionPos hR
  unfold transitionNodes
  rw [List.length_map]
  set l := (List.finRange C.verts.length).filter (fun k => decide (IsTransitionPos hR hG.1 k))
  have hm₁ : k₁ ∈ l := List.mem_filter.mpr ⟨List.mem_finRange k₁, decide_eq_true ht₁⟩
  have hm₂ : k₂ ∈ l := List.mem_filter.mpr ⟨List.mem_finRange k₂, decide_eq_true ht₂⟩
  rcases List.mem_iff_getElem.mp hm₁ with ⟨i₁, hi₁, hget₁⟩
  rcases List.mem_iff_getElem.mp hm₂ with ⟨i₂, hi₂, hget₂⟩
  have hi_ne : i₁ ≠ i₂ := fun h => hne (by rw [← hget₁, ← hget₂]; congr 1)
  omega

theorem IsGrounded.cycleNodes_length_ge_two {S : Society} {R : Rendition}
    (hR : R.IsRendition S) {C : Cycle} (hG : IsGrounded S R C) :
    2 ≤ (cycleNodes R C).length :=
  le_trans (hG.transitionNodes_length_ge_two hR)
    (transitionNodes_sublist_cycleNodes hR hG.1).length_le

/-- Between two positions of `C` with no transition position strictly between them, all
edges belong to the same cell. -/
theorem same_cell_between_transitions {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) (start len : ℕ)
    (hno : ∀ d, 0 < d → d < len →
      ¬ IsTransitionPos hR hC ⟨(start + d) % C.verts.length, Nat.mod_lt _ hC.1⟩) :
    ∀ d, d < len → cycleCellAt hR hC (start + d) = cycleCellAt hR hC start := by
  intro d hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hnt : ¬ IsTransitionPos hR hC ⟨(start + (d + 1)) % C.verts.length, Nat.mod_lt _ hC.1⟩ :=
      hno (d + 1) (by omega) hd
    have hstep : cycleCellAt hR hC (start + d) = cycleCellAt hR hC (start + (d + 1)) := by
      by_contra hne
      exact hnt (isTransitionPos_of_ne hR hC hne)
    exact hstep.symm.trans (ih (by omega))

/-- Every grounded cycle using an edge of cell `i` uses at least two distinct terminals of cell `i`
(the entry and exit transition nodes of a maximal passage through `i`). -/
theorem IsGrounded.two_ports_of_mem_cell {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hG : IsGrounded S R C) {i : Fin R.cells.length}
    {e : ℕ} (heC : e ∈ C.edges) (hei : e ∈ R.cells[i].edges) :
    ∃ u v : ℕ, u ≠ v ∧ u ∈ C.verts ∧ v ∈ C.verts ∧ u ∈ R.cells[i].ports ∧ v ∈ R.cells[i].ports := by
  have hC := hG.1
  have hL : 0 < C.verts.length := hC.1
  have hEL : C.edges.length = C.verts.length := hC.2.1
  rcases List.mem_iff_getElem.mp heC with ⟨a, ha, rfl⟩
  have haL : a < C.verts.length := by omega
  let f : ℕ → Fin R.cells.length := cycleCellAt hR hC
  have hfa : f a = i := by
    dsimp only [f]; rw [cycleCellAt_eq_of_lt hR hC haL, cellOfEdge_eq_iff]; exact hei
  obtain ⟨i₁, i₂, hi12, ⟨e₁, he₁, hc₁⟩, ⟨e₂, he₂, hc₂⟩⟩ := hG.2.2
  have hex_other : ∃ b : ℕ, b < C.verts.length ∧ f b ≠ i := by
    by_cases h1 : i₁ = i
    · rcases List.mem_iff_getElem.mp he₂ with ⟨b, hb, rfl⟩
      have hbL : b < C.verts.length := by omega
      exact ⟨b, hbL, by
        dsimp only [f]; rw [cycleCellAt_eq_of_lt hR hC hbL, (cellOfEdge_eq_iff hR _).mpr hc₂]
        exact fun h => hi12 (h1.trans h.symm)⟩
    · rcases List.mem_iff_getElem.mp he₁ with ⟨b, hb, rfl⟩
      have hbL : b < C.verts.length := by omega
      exact ⟨b, hbL, by
        dsimp only [f]; rw [cycleCellAt_eq_of_lt hR hC hbL, (cellOfEdge_eq_iff hR _).mpr hc₁]
        exact h1⟩
  obtain ⟨b, hbL, hfb⟩ := hex_other
  -- Walk forward from `a` to find the first exit from `i`.
  have hex_fwd : ∃ d, d < C.verts.length ∧ f (a + d) ≠ i := by
    refine ⟨(b + C.verts.length - a) % C.verts.length, Nat.mod_lt _ hL, ?_⟩
    have hmod : (a + (b + C.verts.length - a) % C.verts.length) % C.verts.length = b % C.verts.length := by
      rw [Nat.add_mod_mod]
      have : a + (b + C.verts.length - a) = b + C.verts.length := by omega
      rw [this, Nat.add_mod_right]
    dsimp only [f]
    rw [cycleCellAt_congr hR hC hmod]
    exact hfb
  classical
  let df := Nat.find hex_fwd
  have hdf_spec := Nat.find_spec hex_fwd
  have hdf_pos : 0 < df := by
    by_contra h0
    have hdf0 : df = 0 := by omega
    have hne : f (a + df) ≠ i := hdf_spec.2
    rw [hdf0, Nat.add_zero] at hne
    exact hne hfa
  have hdf_prev : f (a + df - 1) = i := by
    have hnot := Nat.find_min hex_fwd (show df - 1 < df by omega)
    push Not at hnot
    have hprev := hnot (by omega)
    have heq : a + (df - 1) = a + df - 1 := by omega
    rwa [heq] at hprev
  -- Walk backward from `a` to find the first entry into `i`.
  have hex_bwd : ∃ d, d < C.verts.length ∧ f (a + C.verts.length - d) ≠ i := by
    refine ⟨(a + C.verts.length - b) % C.verts.length, Nat.mod_lt _ hL, ?_⟩
    have heq : (a + C.verts.length - (a + C.verts.length - b) % C.verts.length) % C.verts.length =
        b % C.verts.length := by
      have h1 : (a + C.verts.length - b) % C.verts.length =
          if b ≤ a then a - b else a + C.verts.length - b := by
        split_ifs with hle
        · have : a + C.verts.length - b = (a - b) + C.verts.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      split_ifs with hle
      · have : a + C.verts.length - (a - b) = b + C.verts.length := by omega
        rw [this, Nat.add_mod_right]
      · have : a + C.verts.length - (a + C.verts.length - b) = b := by omega
        rw [this]
    dsimp only [f]
    rw [cycleCellAt_congr hR hC heq]
    exact hfb
  let db := Nat.find hex_bwd
  have hdb_spec := Nat.find_spec hex_bwd
  have hdb_pos : 0 < db := by
    by_contra h0
    have hdb0 : db = 0 := by omega
    have hne : f (a + C.verts.length - db) ≠ i := hdb_spec.2
    rw [hdb0, Nat.sub_zero] at hne
    exact hne ((cycleCellAt_add_length hR hC a).trans hfa)
  have hdb_prev : f (a + C.verts.length - (db - 1)) = i := by
    have hnot := Nat.find_min hex_bwd (show db - 1 < db by omega)
    push Not at hnot
    exact hnot (by omega)
  let k₁ : Fin C.verts.length := ⟨(a + C.verts.length - (db - 1)) % C.verts.length, Nat.mod_lt _ hL⟩
  let k₂ : Fin C.verts.length := ⟨(a + df) % C.verts.length, Nat.mod_lt _ hL⟩
  have hk₁_ne_k₂ : k₁ ≠ k₂ := by
    intro heq
    have hmod := congrArg Fin.val heq
    dsimp only [k₁, k₂] at hmod
    have hsum_le : df + db ≤ C.verts.length := by
      by_contra hgt
      have hnot := Nat.find_min hex_fwd (show C.verts.length - db < df by omega)
      push Not at hnot
      have heq_idx : a + (C.verts.length - db) = a + C.verts.length - db := by omega
      exact hdb_spec.2 (heq_idx ▸ hnot (by omega))
    have hadd : (a + C.verts.length - (db - 1) + (df + db - 1)) % C.verts.length =
        (a + df) % C.verts.length := by
      have : a + C.verts.length - (db - 1) + (df + db - 1) = (a + df) + C.verts.length := by omega
      rw [this, Nat.add_mod_right]
    have hadd' : ((a + C.verts.length - (db - 1)) % C.verts.length + (df + db - 1)) % C.verts.length =
        (a + df) % C.verts.length := by
      rwa [Nat.mod_add_mod]
    rw [hmod] at hadd'
    set r := (a + df) % C.verts.length
    have hr : r < C.verts.length := Nat.mod_lt _ hL
    by_cases hs : r + (df + db - 1) < C.verts.length
    · rw [Nat.mod_eq_of_lt hs] at hadd'; omega
    · have hsub : (r + (df + db - 1)) % C.verts.length = r + (df + db - 1) - C.verts.length := by
        have hx : r + (df + db - 1) = (r + (df + db - 1) - C.verts.length) + C.verts.length := by omega
        conv_lhs => rw [hx]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hadd'; omega
  have hk₁_trans : IsTransitionPos hR hC k₁ := by
    have hne : f (a + C.verts.length - db) ≠ f (a + C.verts.length - db + 1) := by
      have hsucc : a + C.verts.length - db + 1 = a + C.verts.length - (db - 1) := by omega
      rw [hsucc, hdb_prev]; exact hdb_spec.2
    have h := isTransitionPos_of_ne hR hC hne
    have hfin : (⟨(a + C.verts.length - db + 1) % C.verts.length, Nat.mod_lt _ hL⟩ : Fin C.verts.length) = k₁ :=
      Fin.ext (by dsimp only [k₁]; congr 1; omega)
    rwa [hfin] at h
  have hk₂_trans : IsTransitionPos hR hC k₂ := by
    have hne : f (a + df - 1) ≠ f (a + df - 1 + 1) := by
      rw [Nat.sub_add_cancel (by omega), hdf_prev]; exact hdf_spec.2.symm
    have h := isTransitionPos_of_ne hR hC hne
    have hfin : (⟨(a + df - 1 + 1) % C.verts.length, Nat.mod_lt _ hL⟩ : Fin C.verts.length) = k₂ :=
      Fin.ext (by dsimp only [k₂]; rw [Nat.sub_add_cancel (by omega)])
    rwa [hfin] at h
  have hv₁_cell : C.verts[k₁.1]'k₁.2 ∈ R.cells[i].verts := by
    have hm := (cycleCellAt_ends_mem hR hC (a + C.verts.length - (db - 1))).1
    have hce : cycleCellAt hR hC (a + C.verts.length - (db - 1)) = i := hdb_prev
    simp only [hce] at hm
    exact hm
  have hv₂_cell : C.verts[k₂.1]'k₂.2 ∈ R.cells[i].verts := by
    have hm := (cycleCellAt_ends_mem hR hC (a + df - 1)).2
    have hce : cycleCellAt hR hC (a + df - 1) = i := hdf_prev
    simp only [hce, Nat.sub_add_cancel (by omega : 1 ≤ a + df)] at hm
    exact hm
  refine ⟨C.verts[k₁.1]'k₁.2, C.verts[k₂.1]'k₂.2, ?_,
    List.getElem_mem k₁.2, List.getElem_mem k₂.2,
    hR.node_in_cell_is_port (List.getElem_mem i.2) hv₁_cell (isTransitionPos_isNode hR hC hk₁_trans),
    hR.node_in_cell_is_port (List.getElem_mem i.2) hv₂_cell (isTransitionPos_isNode hR hC hk₂_trans)⟩
  intro heq
  exact hk₁_ne_k₂ (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.2.1).mp heq))

/-- A grounded cycle has at most one maximal passage through any non-vortex cell: if two transition
positions `k₁, k₂` both enter cell `i`, then `k₁ = k₂`. -/
theorem IsGrounded.unique_passage_in_cell {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hG : IsGrounded S R C) {i : Fin R.cells.length}
    {k₁ k₂ : Fin C.verts.length}
    (ht₁ : IsTransitionPos hR hG.1 k₁) (ht₂ : IsTransitionPos hR hG.1 k₂)
    (he₁ : cycleCellAt hR hG.1 k₁.1 = i) (he₂ : cycleCellAt hR hG.1 k₂.1 = i) :
    k₁ = k₂ := by
  by_contra hne
  have hC := hG.1
  have hL : 0 < C.verts.length := hC.1
  have hEL : C.edges.length = C.verts.length := hC.2.1
  have hord : R.cells[i].ports.length ≤ 3 := by
    have hm := cellOfEdge_mem hR (hC.edge_lt ⟨k₁.1, hEL.symm ▸ k₁.2⟩)
    have hce : cellOfEdge hR (hC.edge_lt ⟨k₁.1, hEL.symm ▸ k₁.2⟩) = i :=
      (cycleCellAt_eq_of_lt hR hC k₁.2).symm.trans he₁
    simp only [hce] at hm
    exact hG.2.1 _ (List.getElem_mem _) R.cells[i] (List.getElem_mem i.2) hm
  let f : ℕ → Fin R.cells.length := cycleCellAt hR hC
  let d12 := (k₂.1 + C.verts.length - k₁.1) % C.verts.length
  let d21 := (k₁.1 + C.verts.length - k₂.1) % C.verts.length
  have hd12_eq : d12 = if k₁.1 < k₂.1 then k₂.1 - k₁.1 else k₂.1 + C.verts.length - k₁.1 := by
    dsimp only [d12]
    split_ifs with hlt
    · have : k₂.1 + C.verts.length - k₁.1 = (k₂.1 - k₁.1) + C.verts.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have : k₂.1 < k₁.1 := by omega
      exact Nat.mod_eq_of_lt (by omega)
  have hd21_eq : d21 = if k₂.1 < k₁.1 then k₁.1 - k₂.1 else k₁.1 + C.verts.length - k₂.1 := by
    dsimp only [d21]
    split_ifs with hlt
    · have : k₁.1 + C.verts.length - k₂.1 = (k₁.1 - k₂.1) + C.verts.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have : k₁.1 < k₂.1 := by omega
      exact Nat.mod_eq_of_lt (by omega)
  have hd12_pos : 0 < d12 := by rw [hd12_eq]; split_ifs <;> omega
  have hd21_pos : 0 < d21 := by rw [hd21_eq]; split_ifs <;> omega
  have hd_sum : d12 + d21 = C.verts.length := by
    rw [hd12_eq, hd21_eq]; split_ifs <;> omega
  have hprev_k2 : f (k₁.1 + (d12 - 1)) ≠ i := by
    have heq : (k₁.1 + (d12 - 1)) % C.verts.length = (k₂.1 + C.verts.length - 1) % C.verts.length := by
      rw [hd12_eq]
      split_ifs with hlt
      · have h2 : k₁.1 + (k₂.1 - k₁.1 - 1) = k₂.1 - 1 := by omega
        have h3 : k₂.1 + C.verts.length - 1 = (k₂.1 - 1) + C.verts.length := by omega
        rw [h2, h3, Nat.add_mod_right]
      · have h2 : k₁.1 + (k₂.1 + C.verts.length - k₁.1 - 1) = k₂.1 + C.verts.length - 1 := by omega
        rw [h2]
    dsimp only [f]
    rw [cycleCellAt_congr hR hC heq, ← he₂]
    exact ht₂
  have hprev_k1 : f (k₂.1 + (d21 - 1)) ≠ i := by
    have heq : (k₂.1 + (d21 - 1)) % C.verts.length = (k₁.1 + C.verts.length - 1) % C.verts.length := by
      rw [hd21_eq]
      split_ifs with hlt
      · have h2 : k₂.1 + (k₁.1 - k₂.1 - 1) = k₁.1 - 1 := by omega
        have h3 : k₁.1 + C.verts.length - 1 = (k₁.1 - 1) + C.verts.length := by omega
        rw [h2, h3, Nat.add_mod_right]
      · have h2 : k₂.1 + (k₁.1 + C.verts.length - k₂.1 - 1) = k₁.1 + C.verts.length - 1 := by omega
        rw [h2]
    dsimp only [f]
    rw [cycleCellAt_congr hR hC heq, ← he₁]
    exact ht₁
  classical
  have hex1 : ∃ d, d < d12 ∧ f (k₁.1 + d) ≠ i := ⟨d12 - 1, by omega, hprev_k2⟩
  have hex2 : ∃ d, d < d21 ∧ f (k₂.1 + d) ≠ i := ⟨d21 - 1, by omega, hprev_k1⟩
  let a₁ := Nat.find hex1
  let a₂ := Nat.find hex2
  have ha₁ := Nat.find_spec hex1
  have ha₂ := Nat.find_spec hex2
  have ha₁_pos : 0 < a₁ := by
    by_contra h0
    have h0' : a₁ = 0 := by omega
    have hne1 : f (k₁.1 + a₁) ≠ i := ha₁.2
    rw [h0', Nat.add_zero] at hne1
    exact hne1 he₁
  have ha₂_pos : 0 < a₂ := by
    by_contra h0
    have h0' : a₂ = 0 := by omega
    have hne2 : f (k₂.1 + a₂) ≠ i := ha₂.2
    rw [h0', Nat.add_zero] at hne2
    exact hne2 he₂
  have ha₁_prev : f (k₁.1 + a₁ - 1) = i := by
    have hnot := Nat.find_min hex1 (show a₁ - 1 < a₁ by omega)
    push Not at hnot
    have heq : k₁.1 + (a₁ - 1) = k₁.1 + a₁ - 1 := by omega
    exact heq ▸ hnot (by omega)
  have ha₂_prev : f (k₂.1 + a₂ - 1) = i := by
    have hnot := Nat.find_min hex2 (show a₂ - 1 < a₂ by omega)
    push Not at hnot
    have heq : k₂.1 + (a₂ - 1) = k₂.1 + a₂ - 1 := by omega
    exact heq ▸ hnot (by omega)
  let m₁ : Fin C.verts.length := ⟨(k₁.1 + a₁) % C.verts.length, Nat.mod_lt _ hL⟩
  let m₂ : Fin C.verts.length := ⟨(k₂.1 + a₂) % C.verts.length, Nat.mod_lt _ hL⟩
  have ho_k₁ : (k₁.1 + C.verts.length - k₁.1) % C.verts.length = 0 := by
    have : k₁.1 + C.verts.length - k₁.1 = C.verts.length := by omega
    rw [this, Nat.mod_self]
  have ho_m₁ : (m₁.1 + C.verts.length - k₁.1) % C.verts.length = a₁ := by
    dsimp only [m₁]
    have h1 : (k₁.1 + a₁) % C.verts.length + C.verts.length - k₁.1 =
        (k₁.1 + a₁) % C.verts.length + (C.verts.length - k₁.1) := by omega
    rw [h1, Nat.mod_add_mod]
    have h2 : k₁.1 + a₁ + (C.verts.length - k₁.1) = a₁ + C.verts.length := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have ho_k₂ : (k₂.1 + C.verts.length - k₁.1) % C.verts.length = d12 := rfl
  have ho_m₂ : (m₂.1 + C.verts.length - k₁.1) % C.verts.length = d12 + a₂ := by
    dsimp only [m₂]
    have h1 : (k₂.1 + a₂) % C.verts.length + C.verts.length - k₁.1 =
        (k₂.1 + a₂) % C.verts.length + (C.verts.length - k₁.1) := by omega
    rw [h1, Nat.mod_add_mod]
    have h2 : (k₂.1 + a₂ + (C.verts.length - k₁.1)) % C.verts.length =
        ((k₂.1 + C.verts.length - k₁.1) + a₂) % C.verts.length := by
      congr 1; omega
    rw [h2, ← Nat.mod_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hdist_pos : k₁ ≠ m₁ ∧ k₁ ≠ k₂ ∧ k₁ ≠ m₂ ∧ m₁ ≠ k₂ ∧ m₁ ≠ m₂ ∧ k₂ ≠ m₂ := by
    have hne_of_off : ∀ p q : Fin C.verts.length,
        (p.1 + C.verts.length - k₁.1) % C.verts.length ≠
        (q.1 + C.verts.length - k₁.1) % C.verts.length → p ≠ q :=
      fun p q h heq => h (heq ▸ rfl)
    refine ⟨hne_of_off _ _ (by rw [ho_k₁, ho_m₁]; omega), hne,
      hne_of_off _ _ (by rw [ho_k₁, ho_m₂]; omega),
      hne_of_off _ _ (by rw [ho_m₁, ho_k₂]; omega),
      hne_of_off _ _ (by rw [ho_m₁, ho_m₂]; omega),
      hne_of_off _ _ (by rw [ho_k₂, ho_m₂]; omega)⟩
  have hport_entry : ∀ k : Fin C.verts.length, IsTransitionPos hR hC k →
      f k.1 = i → C.verts[k.1]'k.2 ∈ R.cells[i].ports := by
    intro k hk hce
    have hm := (cycleCellAt_ends_mem hR hC k.1).1
    have hmod : k.1 % C.verts.length = k.1 := Nat.mod_eq_of_lt k.2
    have hce' : cycleCellAt hR hC k.1 = i := hce
    simp only [hce', hmod] at hm
    exact hR.node_in_cell_is_port (List.getElem_mem i.2) hm (isTransitionPos_isNode hR hC hk)
  have hport_exit : ∀ (k : Fin C.verts.length) (a : ℕ), 0 < a → f (k.1 + a - 1) = i → f (k.1 + a) ≠ i →
      C.verts[(k.1 + a) % C.verts.length]'(Nat.mod_lt _ hL) ∈ R.cells[i].ports := by
    intro k a hap hpr hnx
    let m : Fin C.verts.length := ⟨(k.1 + a) % C.verts.length, Nat.mod_lt _ hL⟩
    have htm : IsTransitionPos hR hC m := by
      have hne' : f (k.1 + a - 1) ≠ f (k.1 + a - 1 + 1) := by
        rw [Nat.sub_add_cancel (by omega), hpr]; exact hnx.symm
      have h := isTransitionPos_of_ne hR hC hne'
      have hfin : (⟨(k.1 + a - 1 + 1) % C.verts.length, Nat.mod_lt _ hL⟩ : Fin C.verts.length) = m :=
        Fin.ext (by dsimp only [m]; rw [Nat.sub_add_cancel (by omega)])
      rwa [hfin] at h
    have hm := (cycleCellAt_ends_mem hR hC (k.1 + a - 1)).2
    have hpr' : cycleCellAt hR hC (k.1 + a - 1) = i := hpr
    simp only [hpr', Nat.sub_add_cancel (by omega : 1 ≤ k.1 + a)] at hm
    exact hR.node_in_cell_is_port (List.getElem_mem i.2) hm (isTransitionPos_isNode hR hC htm)
  have hp1 := hport_entry k₁ ht₁ he₁
  have hp2 := hport_exit k₁ a₁ ha₁_pos ha₁_prev ha₁.2
  have hp3 := hport_entry k₂ ht₂ he₂
  have hp4 := hport_exit k₂ a₂ ha₂_pos ha₂_prev ha₂.2
  have hinj : ∀ p q : Fin C.verts.length, p ≠ q → C.verts[p.1]'p.2 ≠ C.verts[q.1]'q.2 :=
    fun p q hpq h => hpq (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.2.1).mp h))
  let v1 := C.verts[k₁.1]'k₁.2
  let v2 := C.verts[m₁.1]'m₁.2
  let v3 := C.verts[k₂.1]'k₂.2
  let v4 := C.verts[m₂.1]'m₂.2
  have hsub : ({v1, v2, v3, v4} : Finset ℕ) ⊆ R.cells[i].ports.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [List.mem_toFinset]
    rcases hx with rfl | rfl | rfl | rfl
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
  have hcard4 : ({v1, v2, v3, v4} : Finset ℕ).card = 4 := by
    have h1 : v1 ∉ ({v2, v3, v4} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hinj _ _ hdist_pos.1, hinj _ _ hdist_pos.2.1, hinj _ _ hdist_pos.2.2.1⟩
    have h2 : v2 ∉ ({v3, v4} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hinj _ _ hdist_pos.2.2.2.1, hinj _ _ hdist_pos.2.2.2.2.1⟩
    have h3 : v3 ∉ ({v4} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      exact hinj _ _ hdist_pos.2.2.2.2.2
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hle : 4 ≤ R.cells[i].ports.length := calc
    4 = ({v1, v2, v3, v4} : Finset ℕ).card := hcard4.symm
    _ ≤ R.cells[i].ports.toFinset.card := Finset.card_le_card hsub
    _ ≤ R.cells[i].ports.length := List.toFinset_card_le _
  omega

end Rendition

end

end MinorDecomp
