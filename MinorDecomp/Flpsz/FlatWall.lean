module

public import MinorDecomp.Grid.Wall
public import MinorDecomp.Plane.CycleSides
public import MinorDecomp.Plane.NonAlternating
public import MinorDecomp.Maps.Faces
public import MinorDecomp.Lean.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Flat walls, `C`-flat graphs, flaps, flatness tuples, and Observation 3.7

This file formalizes the flat-wall definitions and Observation 3.7 of `[FLPSZ]` (Fomin, Lokshtanov,
Panolan, Saurabh, and Zehavi, *Hitting Topological Minors is FPT*, `arXiv:1904.02944v2`, Section
3.2, Definitions 3.7–3.12 and Observations 3.7–3.8, pp. 17–19):

* `FinSimpleGraph`: a finite simple graph on a `Finset ℕ` of vertices (matching `[FLPSZ]`, Section
  3.1: graphs without multiple edges or self-loops), with subgraph order `≤`, union, intersection,
  vertex deletion, induced subgraphs, clique completion, and embedding from `MinorDecomp.Graph`.
* `PlaneGraph`: a simple plane graph realized as a valid sphere `BaseMap` (`eulerChar = 2`) with a
  distinguished outer face `outerFace`. Cycle sides (`InStrictInner`, `InClosedInner`), outer-face
  bounding cycles (`BoundsOuterFace`), and finite triangular faces (`HasFiniteTriangleFace`) are
  defined directly from `Map.SameFaceSide` (`MinorDecomp/Plane/CycleSides.lean`).
* `CFlatDecomp` (**Definition 3.9**, p. 17): a `C`-flat decomposition `(G₀, G₁, …, G_k, G̃)` of a
  graph `G` with outer cycle `C`, where `G₁, …, G_k` are the flaps.
* `CFlatDecomp.IsNormalized` and `CFlatDecomp.exists_normalized` (**Observation 3.7**, p. 18):
  normalizing any `C`-flat decomposition so that every flap `G_i` satisfies:
  - Condition (6): every `u ∈ V(G_i) \ V(G₀)` reaches every `v ∈ V(G₀) ∩ V(G_i)` by a path in `G_i`
    with all internal vertices in `V(G_i) \ V(G₀)`,
  - Condition (6') (used for `[FLPSZ]` Observation 3.7 and Claim 9.1): every flap has
    nonempty interior `V(G_i) \ V(G₀) ≠ ∅` and every edge of `G_i` touches `V(G_i) \ V(G₀)`,
  - Condition (7): edge-minimality of `G̃` (every edge in `E(G̃) \ E(G₀)` lies in `V(G_i) ∩ V(G₀)`
    for some flap `G_i`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Finite simple graphs on `ℕ` -/

/-- A finite simple graph on a finite subset `verts : Finset ℕ` of vertices (`[FLPSZ]`, Section
3.1, p. 14). -/
structure FinSimpleGraph where
  /-- The vertex set `V(G)`. -/
  verts : Finset ℕ
  /-- The adjacency relation `E(G)`. -/
  adj : SimpleGraph ℕ
  /-- Every edge has both endpoints in `verts`. -/
  adj_verts : ∀ u v, adj.Adj u v → u ∈ verts ∧ v ∈ verts

namespace FinSimpleGraph

/-- Convert a valid `MinorDecomp.Graph` to a `FinSimpleGraph` on `{0, …, G.n - 1}`. -/
def ofGraph (G : Graph) (hG : G.IsValid) : FinSimpleGraph where
  verts := Finset.range G.n
  adj := G.adj
  adj_verts _ _ h := ⟨Finset.mem_range.mpr (hG.adj_lt h).1, Finset.mem_range.mpr (hG.adj_lt h).2⟩

/-- Subgraph relation `H ≤ G`: `V(H) ⊆ V(G)` and `E(H) ⊆ E(G)`. -/
def IsSubgraph (H G : FinSimpleGraph) : Prop :=
  H.verts ⊆ G.verts ∧ H.adj ≤ G.adj

/-- Union `G₁ ∪ G₂` of two finite simple graphs. -/
def union (G₁ G₂ : FinSimpleGraph) : FinSimpleGraph where
  verts := G₁.verts ∪ G₂.verts
  adj := G₁.adj ⊔ G₂.adj
  adj_verts u v h := by
    rcases h with h | h
    · exact ⟨Finset.mem_union_left _ (G₁.adj_verts u v h).1,
        Finset.mem_union_left _ (G₁.adj_verts u v h).2⟩
    · exact ⟨Finset.mem_union_right _ (G₂.adj_verts u v h).1,
        Finset.mem_union_right _ (G₂.adj_verts u v h).2⟩

/-- Intersection `G₁ ∩ G₂` of two finite simple graphs. -/
def inter (G₁ G₂ : FinSimpleGraph) : FinSimpleGraph where
  verts := G₁.verts ∩ G₂.verts
  adj := G₁.adj ⊓ G₂.adj
  adj_verts u v h :=
    ⟨Finset.mem_inter.mpr ⟨(G₁.adj_verts u v h.1).1, (G₂.adj_verts u v h.2).1⟩,
     Finset.mem_inter.mpr ⟨(G₁.adj_verts u v h.1).2, (G₂.adj_verts u v h.2).2⟩⟩

/-- Induced subgraph `G[U]` on `V(G) ∩ U`. -/
def induce (G : FinSimpleGraph) (U : Finset ℕ) : FinSimpleGraph where
  verts := G.verts ∩ U
  adj :=
    { Adj := fun u v => G.adj.Adj u v ∧ u ∈ U ∧ v ∈ U
      symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => G.adj.loopless.irrefl _ h⟩ }
  adj_verts u v h :=
    ⟨Finset.mem_inter.mpr ⟨(G.adj_verts u v h.1).1, h.2.1⟩,
     Finset.mem_inter.mpr ⟨(G.adj_verts u v h.1).2, h.2.2⟩⟩

/-- Deleting a set `Z` of vertices from `G`: `G \ Z = G[V(G) \ Z]`. -/
def deleteVerts (G : FinSimpleGraph) (Z : Finset ℕ) : FinSimpleGraph :=
  G.induce (G.verts \ Z)

/-- Deleting a single vertex `v` from `G`: `G \ v`. -/
def deleteVert (G : FinSimpleGraph) (v : ℕ) : FinSimpleGraph :=
  G.deleteVerts {v}

/-- Adding a clique on `S ∩ V(G)` to `G`. -/
def addClique (G : FinSimpleGraph) (S : Finset ℕ) : FinSimpleGraph where
  verts := G.verts
  adj :=
    { Adj := fun u v => G.adj.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S ∧ u ∈ G.verts ∧ v ∈ G.verts)
      symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm)
        (fun ⟨hne, hu, hv, huG, hvG⟩ => Or.inr ⟨hne.symm, hv, hu, hvG, huG⟩)⟩
      loopless := ⟨fun _ h => h.elim (fun h => G.adj.loopless.irrefl _ h) (fun ⟨hne, _⟩ => hne rfl)⟩ }
  adj_verts u v h := h.elim (G.adj_verts u v) fun ⟨_, _, _, huG, hvG⟩ => ⟨huG, hvG⟩

/-- A separation `(G₁, G₂)` of `G` (`[FLPSZ, Definition 3.1]`, p. 14): `G₁, G₂` are subgraphs with
`G = G₁ ∪ G₂` and `E(G₁) ∩ E(G₂) = ∅`. Its order is `(G₁.verts ∩ G₂.verts).card`. -/
def IsSep (G G₁ G₂ : FinSimpleGraph) : Prop :=
  G₁.IsSubgraph G ∧ G₂.IsSubgraph G ∧
  G.verts = G₁.verts ∪ G₂.verts ∧
  (∀ u v, G.adj.Adj u v ↔ G₁.adj.Adj u v ∨ G₂.adj.Adj u v) ∧
  (∀ u v, ¬ (G₁.adj.Adj u v ∧ G₂.adj.Adj u v))

end FinSimpleGraph

/-! ## Plane graphs on sphere `BaseMap`s -/

/-- A simple plane graph (`[FLPSZ]`, Section 3.1, p. 15), represented combinatorially by a valid
sphere `BaseMap` (`eulerChar = 2`) with a distinguished outer face `outerFace`. Its vertices are
the labeled nodes `map.IsNode`, and its edges are the real edges `map.BaseAdj`. -/
structure PlaneGraph where
  /-- The underlying sphere `BaseMap`. -/
  map : BaseMap
  /-- A flag of the distinguished outer (unbounded) face. -/
  outerFace : Fin map.F
  /-- `map` is a valid `BaseMap`. -/
  map_valid : map.IsValid
  /-- `map` embeds in the sphere (`eulerChar = 2`). -/
  map_sphere : map.eulerChar = 2

namespace PlaneGraph

/-- The vertex predicate of `Γ`: `v` is a labeled node of `Γ.map`. -/
def HasVert (Γ : PlaneGraph) (v : ℕ) : Prop :=
  Γ.map.IsNode v

/-- The vertex set of `Γ` as a `Finset ℕ`. -/
def verts (Γ : PlaneGraph) : Finset ℕ :=
  (Finset.univ : Finset (Fin Γ.map.F)).biUnion fun x =>
    match Γ.map.lab x with
    | some v => {v}
    | none => ∅

/-- The underlying simple adjacency of `Γ` (`BaseAdj`). -/
def adj (Γ : PlaneGraph) : SimpleGraph ℕ where
  Adj u v := Γ.map.BaseAdj u v
  symm := ⟨fun u v ⟨x, hreal, hu, hv⟩ =>
    ⟨Γ.map.t0 x, by rw [(Γ.map_valid.2.1 x).1]; exact hreal, hv,
      by rw [Γ.map_valid.1.1.t0_t0]; exact hu⟩⟩
  loopless := ⟨fun u ⟨x, hreal, hu, hv⟩ =>
    (Γ.map_valid.2.2.1 x hreal).2.2 (hu.trans hv.symm)⟩

/-- View a `PlaneGraph` as a `FinSimpleGraph`. -/
def toFinSimpleGraph (Γ : PlaneGraph) : FinSimpleGraph where
  verts := Γ.verts
  adj := Γ.adj
  adj_verts u v := by
    rintro ⟨x, _, hu, hv⟩
    constructor
    · exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, by simp [hu]⟩
    · exact Finset.mem_biUnion.mpr ⟨Γ.map.t0 x, Finset.mem_univ _, by simp [hv]⟩

/-- A vertex `v` lies on the outer face boundary of `Γ`. -/
def OnOuterFace (Γ : PlaneGraph) (v : ℕ) : Prop :=
  ∃ x : Fin Γ.map.F, Γ.map.toMap.SameFace Γ.outerFace x ∧ Γ.map.lab x = some v

/-- A cycle `C` of flags in `Γ` whose edges are all real edges of `Γ`. -/
def IsRealCycle (Γ : PlaneGraph) (C : List (Fin Γ.map.F)) : Prop :=
  Γ.map.toMap.IsCycle C ∧ ∀ c ∈ C, Γ.map.real c = true

/-- Vertex `v` lies on the cycle `C` in `Γ`. -/
def OnCycleVert (Γ : PlaneGraph) (C : List (Fin Γ.map.F)) (v : ℕ) : Prop :=
  ∃ c ∈ C, Γ.map.lab c = some v

/-- Vertex `v` lies in the strict interior face of cycle `C` in `Γ` (not on `C`, and on the side
of `C` opposite to `Γ.outerFace`). -/
def InStrictInner (Γ : PlaneGraph) (C : List (Fin Γ.map.F)) (v : ℕ) : Prop :=
  Γ.HasVert v ∧ ¬ Γ.OnCycleVert C v ∧
  ∃ x : Fin Γ.map.F, Γ.map.lab x = some v ∧ ¬ Γ.map.toMap.SameFaceSide C Γ.outerFace x

/-- Vertex `v` lies in the closed inner face of cycle `C` in `Γ` (`OnCycleVert` or `InStrictInner`;
matching `[FLPSZ]`, p. 15: "The union of `C` and interior-face of `C` is called the inner-face of
`C`"). -/
def InClosedInner (Γ : PlaneGraph) (C : List (Fin Γ.map.F)) (v : ℕ) : Prop :=
  Γ.OnCycleVert C v ∨ Γ.InStrictInner C v

/-- Cycle `C` bounds the outer face of `Γ`: `C` is a real cycle and every flag of `Γ.outerFace`
lies on an edge of `C`. -/
def BoundsOuterFace (Γ : PlaneGraph) (C : List (Fin Γ.map.F)) : Prop :=
  Γ.IsRealCycle C ∧ ∀ z : Fin Γ.map.F, Γ.map.toMap.SameFace Γ.outerFace z → Γ.map.toMap.OnCycle C z

/-- Some finite (non-outer) face of `Γ` is a triangle with vertices `u, v, w` and real edges
(`[FLPSZ, Definition 3.9(4)]`, p. 17 footnote). -/
def HasFiniteTriangleFace (Γ : PlaneGraph) (u v w : ℕ) : Prop :=
  ∃ f : Fin Γ.map.F, ¬ Γ.map.toMap.SameFace f Γ.outerFace ∧
    Γ.map.toMap.faceLength f = 3 ∧
    Γ.map.toNodeMap.AppearsAround f [u, v, w] ∧
    ∀ z : Fin Γ.map.F, Γ.map.toMap.SameFace f z → Γ.map.real z = true

end PlaneGraph

/-! ## `X`-reductions and `C`-flat graphs (Definitions 3.7–3.9, Observation 3.7) -/

/-- A `C`-flat decomposition of `G` (`[FLPSZ, Definition 3.9]`, p. 17): subgraphs `G₀` and flaps
`flaps = [G₁, …, G_k]` of `G` together with a plane supergraph `plane = G̃` of `G₀` whose outer
face is bounded by the cycle `outerCycle = C`. -/
structure CFlatDecomp (G : FinSimpleGraph) where
  /-- The planar base subgraph `G₀`. -/
  G0 : FinSimpleGraph
  /-- The list of flaps `[G₁, …, G_k]`. -/
  flaps : List FinSimpleGraph
  /-- The plane supergraph `G̃` of `G₀`. -/
  plane : PlaneGraph
  /-- The outer boundary cycle `C` in `G̃`. -/
  outerCycle : List (Fin plane.map.F)
  /-- Condition (1a): `G₀` and every flap `G_i` are subgraphs of `G`. -/
  G0_sub : G0.IsSubgraph G
  flaps_sub : ∀ H ∈ flaps, H.IsSubgraph G
  /-- Condition (1b): `V(G) = V(G₀) ∪ ⋃_i V(G_i)`. -/
  verts_cover : ∀ v ∈ G.verts, v ∈ G0.verts ∨ ∃ H ∈ flaps, v ∈ H.verts
  /-- Condition (1c): every edge of `G` belongs to `G₀` or some flap `G_i`. -/
  edges_cover : ∀ u v, G.adj.Adj u v → G0.adj.Adj u v ∨ ∃ H ∈ flaps, H.adj.Adj u v
  /-- Condition (1d): `G₀` and the flaps are pairwise edge-disjoint. -/
  G0_flap_edge_disj : ∀ H ∈ flaps, ∀ u v, ¬ (G0.adj.Adj u v ∧ H.adj.Adj u v)
  flaps_edge_disj : ∀ i j : Fin flaps.length, i ≠ j →
    ∀ u v, ¬ (flaps[i].adj.Adj u v ∧ flaps[j].adj.Adj u v)
  /-- Condition (2): `C` is a subgraph of `G₀`. -/
  outerCycle_in_G0 : ∀ c ∈ outerCycle,
    ∃ u v, plane.map.lab c = some u ∧ plane.map.lab (plane.map.t0 c) = some v ∧ G0.adj.Adj u v
  /-- Condition (3): `G₀ ⊆ G̃`, `V(G̃) = V(G₀)`, and `C` bounds the outer face of `G̃`. -/
  G0_verts_eq : G0.verts = plane.verts
  G0_adj_le_plane : G0.adj ≤ plane.adj
  outerCycle_bounds : plane.BoundsOuterFace outerCycle
  /-- Condition (4): each flap attaches to `G₀` at `≤ 3` vertices, forming an edge (if 2) or a
  finite triangular face (if 3) of `G̃`. -/
  flap_attach_card : ∀ H ∈ flaps, (H.verts ∩ G0.verts).card ≤ 3
  flap_attach_two : ∀ H ∈ flaps, ∀ u v,
    H.verts ∩ G0.verts = {u, v} → u ≠ v → plane.adj.Adj u v
  flap_attach_three : ∀ H ∈ flaps, ∀ u v w,
    H.verts ∩ G0.verts = {u, v, w} → u ≠ v → u ≠ w → v ≠ w →
    plane.HasFiniteTriangleFace u v w
  /-- Condition (5): distinct flaps intersect only inside `V(G₀)`. -/
  flaps_inter_G0 : ∀ i j : Fin flaps.length, i ≠ j →
    flaps[i].verts ∩ flaps[j].verts ⊆ G0.verts

namespace CFlatDecomp

/-- The attachment (port) set `V(H) ∩ V(G₀)` of a flap `H`. -/
def ports {G : FinSimpleGraph} (D : CFlatDecomp G) (H : FinSimpleGraph) : Finset ℕ :=
  H.verts ∩ D.G0.verts

/-- The interior vertices `V(H) \ V(G₀)` of a flap `H`. -/
def interior {G : FinSimpleGraph} (D : CFlatDecomp G) (H : FinSimpleGraph) : Finset ℕ :=
  H.verts \ D.G0.verts

/-- A `C`-flat decomposition is *normalized* when it satisfies Conditions (6) and (7) of
`[FLPSZ, Observation 3.7]` (p. 18), together with the nonempty-interior condition (6') needed so
Condition (6) is non-vacuous in Claim 9.1:
- (6) Every interior vertex `u ∈ V(H) \ V(G₀)` reaches every port `v ∈ V(H) ∩ V(G₀)` via a path in
  `H` whose internal vertices all lie in `V(H) \ V(G₀)`.
- (6') Every flap `H` has nonempty interior `V(H) \ V(G₀) ≠ ∅`, and every edge of `H` has at least
  one endpoint in `V(H) \ V(G₀)`.
- (7) Edge-minimality of `G̃`: every virtual edge `{u, v} ∈ E(G̃) \ E(G₀)` lies in `V(H) ∩ V(G₀)`
  for some flap `H`. -/
def IsNormalized {G : FinSimpleGraph} (D : CFlatDecomp G) : Prop :=
  (∀ H ∈ D.flaps, (D.interior H).Nonempty) ∧
  (∀ H ∈ D.flaps, ∀ u v, H.adj.Adj u v → u ∈ D.interior H ∨ v ∈ D.interior H) ∧
  (∀ H ∈ D.flaps, ∀ u ∈ D.interior H, ∀ v ∈ D.ports H,
    ∃ p : H.adj.Walk u v, ∀ w ∈ p.support.dropLast, w ∈ D.interior H) ∧
  (∀ u v, D.plane.adj.Adj u v → ¬ D.G0.adj.Adj u v →
    ∃ H ∈ D.flaps, u ∈ D.ports H ∧ v ∈ D.ports H)

end CFlatDecomp

namespace FlatnessTuple

end FlatnessTuple

end

/-! ## Plane graph separation lemmas -/

public section

namespace PlaneGraph

lemma mem_verts_iff (Γ : PlaneGraph) (v : ℕ) : v ∈ Γ.verts ↔ Γ.HasVert v := by
  simp only [verts, HasVert, NodeMap.IsNode, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx⟩
    cases hlab : Γ.map.lab x with
    | none => simp [hlab] at hx
    | some u =>
      simp only [hlab, Finset.mem_singleton] at hx
      exact ⟨x, hx ▸ hlab⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by simp [hx]⟩

/-- In a `PlaneGraph`, if `v` is in `InStrictInner C`, then every flag at `v` lies on the inner
side of `C` (`¬ SameFaceSide C outerFace x`). -/
theorem inStrictInner_forall (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.map.toMap.IsCycle C) {v : ℕ}
    (hv : Γ.InStrictInner C v) {x : Fin Γ.map.F} (hx : Γ.map.lab x = some v) :
    ¬ Γ.map.toMap.SameFaceSide C Γ.outerFace x := by
  rcases hv with ⟨_, hnotC, x₀, hx₀, hside₀⟩
  intro hside
  have hsv : Γ.map.toMap.SameVertex x₀ x := Γ.map_valid.1.2.2 x₀ x v hx₀ hx
  have hnotC_v : ∀ c ∈ C, ¬ Γ.map.toMap.SameVertex c x₀ := by
    intro c hc hsc
    have hlab_eq : Γ.map.lab c = Γ.map.lab x₀ :=
      NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 hsc
    exact hnotC ⟨c, hc, hlab_eq.trans hx₀⟩
  have hsame : Γ.map.toMap.SameFaceSide C x₀ x :=
    Map.sameFaceSide_of_sameVertex_not_on_cycle Γ.map_valid.1.1 hC hnotC_v hsv
  exact hside₀ (Relation.EqvGen.trans _ _ _ hside hsame.symm)

/-- No edge of `Γ` joins a vertex in `InStrictInner C` to a vertex outside `InClosedInner C`. -/
theorem adj_closedInner_of_strictInner (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.map.toMap.IsCycle C) {u v : ℕ}
    (hu : Γ.InStrictInner C u) (hadj : Γ.adj.Adj u v) : Γ.InClosedInner C v := by
  by_cases hvC : Γ.OnCycleVert C v
  · exact Or.inl hvC
  · right
    rcases hadj with ⟨x, hreal, hxu, hxv⟩
    refine ⟨⟨Γ.map.t0 x, hxv⟩, hvC, Γ.map.t0 x, hxv, ?_⟩
    intro hside_v
    have hside_u : ¬ Γ.map.toMap.SameFaceSide C Γ.outerFace x := Γ.inStrictInner_forall hC hu hxu
    have hstep : Γ.map.toMap.SameFaceSide C x (Γ.map.t0 x) :=
      Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    exact hside_u (Relation.EqvGen.trans _ _ _ hside_v hstep.symm)

/-- No vertex on the outer face of `Γ` can lie in the strict interior of any cycle `C`. -/
theorem not_inStrictInner_of_onOuterFace (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.map.toMap.IsCycle C) {v : ℕ}
    (houter : Γ.OnOuterFace v) : ¬ Γ.InStrictInner C v := by
  intro hv
  rcases houter with ⟨x, hsf, hlab⟩
  have hside : Γ.map.toMap.SameFaceSide C Γ.outerFace x :=
    (Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ hf => Or.inl hf
  exact Γ.inStrictInner_forall hC hv hlab hside

/-- A vertex on a finite triangular face `{u, v, w}` has all three edges of the triangle in `Γ`. -/
theorem hasFiniteTriangleFace_adj (Γ : PlaneGraph) {u v w : ℕ}
    (h : Γ.HasFiniteTriangleFace u v w) :
    Γ.adj.Adj u v ∧ Γ.adj.Adj v w ∧ Γ.adj.Adj w u := by
  rcases h with ⟨f, _, hlen, ⟨x, hfx, pos, hmono, hpos_lt, hpos_lab⟩, hreal⟩
  have hM := Γ.map_valid.1.1
  have hlenx : Γ.map.toMap.faceLength x = 3 := by
    rw [hM.faceLength_eq_of_sameFace hfx, hlen]
  have hp0 : pos ⟨0, by simp⟩ = 0 := by
    have h01 := hmono (show (⟨0, by simp⟩ : Fin [u, v, w].length) < ⟨1, by simp⟩ from by simp)
    have h12 := hmono (show (⟨1, by simp⟩ : Fin [u, v, w].length) < ⟨2, by simp⟩ from by simp)
    have h2lt := hpos_lt ⟨2, by simp⟩
    omega
  have hp1 : pos ⟨1, by simp⟩ = 1 := by
    have h01 := hmono (show (⟨0, by simp⟩ : Fin [u, v, w].length) < ⟨1, by simp⟩ from by simp)
    have h12 := hmono (show (⟨1, by simp⟩ : Fin [u, v, w].length) < ⟨2, by simp⟩ from by simp)
    have h2lt := hpos_lt ⟨2, by simp⟩
    omega
  have hp2 : pos ⟨2, by simp⟩ = 2 := by
    have h01 := hmono (show (⟨0, by simp⟩ : Fin [u, v, w].length) < ⟨1, by simp⟩ from by simp)
    have h12 := hmono (show (⟨1, by simp⟩ : Fin [u, v, w].length) < ⟨2, by simp⟩ from by simp)
    have h2lt := hpos_lt ⟨2, by simp⟩
    omega
  have hlab0 : Γ.map.lab x = some u := by
    have h0 := hpos_lab ⟨0, by simp⟩
    rw [hp0] at h0
    exact h0
  have hlab1 : Γ.map.lab (Γ.map.toMap.faceStep x) = some v := by
    have h1 := hpos_lab ⟨1, by simp⟩
    rw [hp1] at h1
    exact h1
  have hlab2 : Γ.map.lab (Γ.map.toMap.faceStep (Γ.map.toMap.faceStep x)) = some w := by
    have h2 := hpos_lab ⟨2, by simp⟩
    rw [hp2] at h2
    exact h2
  have hlab3 : Γ.map.toMap.faceStep (Γ.map.toMap.faceStep (Γ.map.toMap.faceStep x)) = x := by
    have hper := Γ.map.toMap.faceStep_iterate_faceLength x
    rw [hlenx] at hper
    simpa [Function.iterate_succ_apply'] using hper
  have ht1_lab : ∀ y, Γ.map.lab (Γ.map.t1 y) = Γ.map.lab y := fun y => (Γ.map_valid.1.2.1 y).1
  have hsf0 : Γ.map.toMap.SameFace f x := hfx
  have hsf1 : Γ.map.toMap.SameFace f (Γ.map.toMap.faceStep x) :=
    hfx.trans (Γ.map.toMap.sameFace_faceStep_iterate x 1)
  have hsf2 : Γ.map.toMap.SameFace f (Γ.map.toMap.faceStep (Γ.map.toMap.faceStep x)) :=
    hfx.trans (Γ.map.toMap.sameFace_faceStep_iterate x 2)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨x, hreal x hsf0, hlab0, ?_⟩
    rw [← ht1_lab (Γ.map.t0 x)]
    exact hlab1
  · refine ⟨Γ.map.toMap.faceStep x, hreal _ hsf1, hlab1, ?_⟩
    rw [← ht1_lab (Γ.map.t0 _)]
    exact hlab2
  · refine ⟨Γ.map.toMap.faceStep (Γ.map.toMap.faceStep x), hreal _ hsf2, hlab2, ?_⟩
    rw [← ht1_lab (Γ.map.t0 _)]
    change Γ.map.lab (Γ.map.toMap.faceStep (Γ.map.toMap.faceStep (Γ.map.toMap.faceStep x))) = some u
    rw [hlab3]
    exact hlab0

end PlaneGraph

/-! ## Observation 3.7: Normalizing a `C`-flat decomposition -/

namespace CFlatDecomp

private def normG0 {G : FinSimpleGraph} (D : CFlatDecomp G) : FinSimpleGraph where
  verts := D.G0.verts
  adj :=
    { Adj := fun u v => G.adj.Adj u v ∧ u ∈ D.G0.verts ∧ v ∈ D.G0.verts
      symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => G.adj.loopless.irrefl _ h⟩ }
  adj_verts _ _ := fun ⟨_, hu, hv⟩ => ⟨hu, hv⟩

open Classical in
private noncomputable def normBuildFlap (V0 : Finset ℕ) (H : FinSimpleGraph) (K : Finset ℕ) :
    FinSimpleGraph :=
  let S := (H.verts ∩ V0).filter fun v => ∃ u ∈ K, H.adj.Adj u v
  { verts := K ∪ S
    adj :=
      { Adj := fun x y => H.adj.Adj x y ∧ ((x ∈ K ∧ y ∈ K ∪ S) ∨ (y ∈ K ∧ x ∈ K ∪ S))
        symm := ⟨fun _ _ ⟨h, hmem⟩ => ⟨h.symm, hmem.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => H.adj.loopless.irrefl _ h⟩ }
    adj_verts := fun _ _ ⟨_, hmem⟩ => by
      rcases hmem with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · exact ⟨Finset.mem_union_left _ hx, hy⟩
      · exact ⟨hx, Finset.mem_union_left _ hy⟩ }

private noncomputable def normCompSets (V0 : Finset ℕ) (H : FinSimpleGraph) : Finset (Finset ℕ) := by
  classical
  let intV := H.verts \ V0
  exact intV.image fun x =>
    intV.filter fun y =>
      ∃ (hx : x ∈ (intV : Set ℕ)) (hy : y ∈ (intV : Set ℕ)),
        (H.adj.induce (intV : Set ℕ)).Reachable ⟨x, hx⟩ ⟨y, hy⟩

private noncomputable def normFlapPairs {G : FinSimpleGraph} (D : CFlatDecomp G) :
    List (Fin D.flaps.length × Finset ℕ) :=
  (List.finRange D.flaps.length).flatMap fun i =>
    (normCompSets D.G0.verts D.flaps[i]).toList.map fun K => (i, K)

private noncomputable def normFlaps {G : FinSimpleGraph} (D : CFlatDecomp G) :
    List FinSimpleGraph :=
  (normFlapPairs D).map fun p => normBuildFlap D.G0.verts D.flaps[p.1] p.2

private theorem normCompSets_mem_iff (V0 : Finset ℕ) (H : FinSimpleGraph) (K : Finset ℕ)
    (hK : K ∈ normCompSets V0 H) :
    K.Nonempty ∧ K ⊆ H.verts \ V0 ∧
    (∀ x ∈ K, ∀ y ∈ H.verts \ V0,
      (∃ (hx : x ∈ ((H.verts \ V0 : Finset ℕ) : Set ℕ))
         (hy : y ∈ ((H.verts \ V0 : Finset ℕ) : Set ℕ)),
        (H.adj.induce ((H.verts \ V0 : Finset ℕ) : Set ℕ)).Reachable ⟨x, hx⟩ ⟨y, hy⟩) ↔
        y ∈ K) := by
  classical
  simp only [normCompSets, Finset.mem_image] at hK
  rcases hK with ⟨x₀, hx₀, rfl⟩
  refine ⟨⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀, hx₀, SimpleGraph.Reachable.refl _⟩⟩,
    Finset.filter_subset _ _, ?_⟩
  intro x hx y hy
  have hx' := Finset.mem_filter.mp hx
  rcases hx'.2 with ⟨hx₀', hx_in, hrx₀x⟩
  constructor
  · rintro ⟨hx_in', hy_in, hrxy⟩
    exact Finset.mem_filter.mpr ⟨hy, hx₀', hy_in, hrx₀x.trans hrxy⟩
  · intro hyK
    have hy' := Finset.mem_filter.mp hyK
    rcases hy'.2 with ⟨_, hy_in, hrx₀y⟩
    exact ⟨hx_in, hy_in, hrx₀x.symm.trans hrx₀y⟩

private theorem normCompSets_disj (V0 : Finset ℕ) (H : FinSimpleGraph) (K₁ K₂ : Finset ℕ)
    (h1 : K₁ ∈ normCompSets V0 H) (h2 : K₂ ∈ normCompSets V0 H) (hne : K₁ ≠ K₂) :
    Disjoint K₁ K₂ := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  apply hne
  ext y
  have h1' := (normCompSets_mem_iff V0 H K₁ h1).2.2 x hx1
  have h2' := (normCompSets_mem_iff V0 H K₂ h2).2.2 x hx2
  constructor
  · intro hy1
    have hyV := (normCompSets_mem_iff V0 H K₁ h1).2.1 hy1
    exact (h2' y hyV).mp ((h1' y hyV).mpr hy1)
  · intro hy2
    have hyV := (normCompSets_mem_iff V0 H K₂ h2).2.1 hy2
    exact (h1' y hyV).mp ((h2' y hyV).mpr hy2)

open Classical in
private theorem normBuildFlap_ports (V0 : Finset ℕ) (H : FinSimpleGraph) (K : Finset ℕ)
    (hK : K ⊆ H.verts \ V0) :
    (normBuildFlap V0 H K).verts ∩ V0 =
      (H.verts ∩ V0).filter fun v => ∃ u ∈ K, H.adj.Adj u v := by
  ext v
  simp only [normBuildFlap, Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hvK | hvS, hv0⟩
    · exact absurd hv0 (Finset.mem_sdiff.mp (hK hvK)).2
    · exact hvS
  · rintro ⟨⟨hvH, hv0⟩, hex⟩
    exact ⟨Or.inr ⟨⟨hvH, hv0⟩, hex⟩, hv0⟩

open Classical in
private theorem normBuildFlap_int (V0 : Finset ℕ) (H : FinSimpleGraph) (K : Finset ℕ)
    (hK : K ⊆ H.verts \ V0) :
    (normBuildFlap V0 H K).verts \ V0 = K := by
  ext v
  simp only [normBuildFlap, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hvK | ⟨⟨_, hv0⟩, _⟩, hnot0⟩
    · exact hvK
    · exact absurd hv0 hnot0
  · intro hvK
    exact ⟨Or.inl hvK, (Finset.mem_sdiff.mp (hK hvK)).2⟩

private theorem normFlapPairs_nodup {G : FinSimpleGraph} (D : CFlatDecomp G) :
    (normFlapPairs D).Nodup := by
  unfold normFlapPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (Finset.nodup_toList _).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  exact List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne p hp₁ hp₂ => by
    simp only [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, hpair⟩
    exact hne (Prod.mk.inj hpair).1.symm) (List.nodup_finRange _)

private theorem normFlaps_edge_disj {G : FinSimpleGraph} (D : CFlatDecomp G) :
    ∀ a b : Fin (normFlaps D).length, a ≠ b →
      ∀ u v, ¬ ((normFlaps D)[a].adj.Adj u v ∧ (normFlaps D)[b].adj.Adj u v) := by
  intro a b hab u v ⟨ha, hb⟩
  have hpa : a.1 < (normFlapPairs D).length := by simpa [normFlaps] using a.2
  have hpb : b.1 < (normFlapPairs D).length := by simpa [normFlaps] using b.2
  have ha_eq : (normFlaps D)[a] = normBuildFlap D.G0.verts D.flaps[((normFlapPairs D)[a.1]'hpa).1]
      ((normFlapPairs D)[a.1]'hpa).2 := by
    change (List.map (fun p => normBuildFlap D.G0.verts D.flaps[p.1] p.2) (normFlapPairs D))[a.1]'a.2 = _
    exact List.getElem_map _
  have hb_eq : (normFlaps D)[b] = normBuildFlap D.G0.verts D.flaps[((normFlapPairs D)[b.1]'hpb).1]
      ((normFlapPairs D)[b.1]'hpb).2 := by
    change (List.map (fun p => normBuildFlap D.G0.verts D.flaps[p.1] p.2) (normFlapPairs D))[b.1]'b.2 = _
    exact List.getElem_map _
  have ha' : (normBuildFlap D.G0.verts D.flaps[((normFlapPairs D)[a.1]'hpa).1]
      ((normFlapPairs D)[a.1]'hpa).2).adj.Adj u v := ha_eq ▸ ha
  have hb' : (normBuildFlap D.G0.verts D.flaps[((normFlapPairs D)[b.1]'hpb).1]
      ((normFlapPairs D)[b.1]'hpb).2).adj.Adj u v := hb_eq ▸ hb
  have hp₁_mem : (normFlapPairs D)[a.1]'hpa ∈ normFlapPairs D := List.getElem_mem hpa
  have hp₂_mem : (normFlapPairs D)[b.1]'hpb ∈ normFlapPairs D := List.getElem_mem hpb
  have hpne : (normFlapPairs D)[a.1]'hpa ≠ (normFlapPairs D)[b.1]'hpb := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp (normFlapPairs_nodup D)
    have hfin : (⟨a.1, hpa⟩ : Fin (normFlapPairs D).length) = ⟨b.1, hpb⟩ := hinj heq
    have hval : a.1 = b.1 := congrArg (fun k : Fin (normFlapPairs D).length => k.1) hfin
    exact hab (Fin.ext hval)
  have hK_of_mem : ∀ p ∈ normFlapPairs D, p.2 ∈ normCompSets D.G0.verts D.flaps[p.1] := by
    intro p hp
    simp only [normFlapPairs, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hp
    rcases hp with ⟨i, _, K, hK, rfl⟩
    exact hK
  have hK₁ := hK_of_mem _ hp₁_mem
  have hK₂ := hK_of_mem _ hp₂_mem
  rcases hpa_eq : (normFlapPairs D)[a.1]'hpa with ⟨i₁, K₁⟩
  rcases hpb_eq : (normFlapPairs D)[b.1]'hpb with ⟨i₂, K₂⟩
  simp only [hpa_eq] at ha' hpne hK₁
  simp only [hpb_eq] at hb' hpne hK₂
  by_cases hi : i₁ = i₂
  · subst hi
    have hKne : K₁ ≠ K₂ := fun hK => hpne (Prod.ext rfl hK)
    have hdisj := normCompSets_disj D.G0.verts D.flaps[i₁] K₁ K₂ hK₁ hK₂ hKne
    have hK₁_sub := (normCompSets_mem_iff D.G0.verts D.flaps[i₁] K₁ hK₁).2.1
    have hK₂_sub := (normCompSets_mem_iff D.G0.verts D.flaps[i₁] K₂ hK₂).2.1
    rcases ha'.2 with ⟨hu1, _⟩ | ⟨hv1, _⟩ <;> rcases hb'.2 with ⟨hu2, _⟩ | ⟨hv2, _⟩
    · exact Finset.disjoint_left.mp hdisj hu1 hu2
    · have hv_int := hK₂_sub hv2
      have hadj_ind : (D.flaps[i₁].adj.induce ((D.flaps[i₁].verts \ D.G0.verts : Finset ℕ) : Set ℕ)).Adj
          ⟨u, hK₁_sub hu1⟩ ⟨v, hv_int⟩ := ha'.1
      have hv1' : v ∈ K₁ := ((normCompSets_mem_iff D.G0.verts D.flaps[i₁] K₁ hK₁).2.2 u hu1 v hv_int).mp
        ⟨hK₁_sub hu1, hv_int, SimpleGraph.Adj.reachable hadj_ind⟩
      exact Finset.disjoint_left.mp hdisj hv1' hv2
    · have hu_int := hK₂_sub hu2
      have hadj_ind : (D.flaps[i₁].adj.induce ((D.flaps[i₁].verts \ D.G0.verts : Finset ℕ) : Set ℕ)).Adj
          ⟨v, hK₁_sub hv1⟩ ⟨u, hu_int⟩ := ha'.1.symm
      have hu1' : u ∈ K₁ := ((normCompSets_mem_iff D.G0.verts D.flaps[i₁] K₁ hK₁).2.2 v hv1 u hu_int).mp
        ⟨hK₁_sub hv1, hu_int, SimpleGraph.Adj.reachable hadj_ind⟩
      exact Finset.disjoint_left.mp hdisj hu1' hu2
    · exact Finset.disjoint_left.mp hdisj hv1 hv2
  · exact D.flaps_edge_disj i₁ i₂ hi u v ⟨ha'.1, hb'.1⟩

private theorem normFlaps_inter_G0 {G : FinSimpleGraph} (D : CFlatDecomp G) :
    ∀ a b : Fin (normFlaps D).length, a ≠ b →
      (normFlaps D)[a].verts ∩ (normFlaps D)[b].verts ⊆ (normG0 D).verts := by
  classical
  intro a b hab x hx
  have hpa : a.1 < (normFlapPairs D).length := by simpa [normFlaps] using a.2
  have hpb : b.1 < (normFlapPairs D).length := by simpa [normFlaps] using b.2
  have ha_eq : (normFlaps D)[a] = normBuildFlap D.G0.verts D.flaps[((normFlapPairs D)[a.1]'hpa).1]
      ((normFlapPairs D)[a.1]'hpa).2 := by
    change (List.map (fun p => normBuildFlap D.G0.verts D.flaps[p.1] p.2) (normFlapPairs D))[a.1]'a.2 = _
    exact List.getElem_map _
  have hb_eq : (normFlaps D)[b] = normBuildFlap D.G0.verts D.flaps[((normFlapPairs D)[b.1]'hpb).1]
      ((normFlapPairs D)[b.1]'hpb).2 := by
    change (List.map (fun p => normBuildFlap D.G0.verts D.flaps[p.1] p.2) (normFlapPairs D))[b.1]'b.2 = _
    exact List.getElem_map _
  have hx1_mem : x ∈ (normBuildFlap D.G0.verts D.flaps[((normFlapPairs D)[a.1]'hpa).1]
      ((normFlapPairs D)[a.1]'hpa).2).verts := ha_eq ▸ (Finset.mem_inter.mp hx).1
  have hx2_mem : x ∈ (normBuildFlap D.G0.verts D.flaps[((normFlapPairs D)[b.1]'hpb).1]
      ((normFlapPairs D)[b.1]'hpb).2).verts := hb_eq ▸ (Finset.mem_inter.mp hx).2
  have hp₁_mem : (normFlapPairs D)[a.1]'hpa ∈ normFlapPairs D := List.getElem_mem hpa
  have hp₂_mem : (normFlapPairs D)[b.1]'hpb ∈ normFlapPairs D := List.getElem_mem hpb
  have hpne : (normFlapPairs D)[a.1]'hpa ≠ (normFlapPairs D)[b.1]'hpb := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp (normFlapPairs_nodup D)
    have hfin : (⟨a.1, hpa⟩ : Fin (normFlapPairs D).length) = ⟨b.1, hpb⟩ := hinj heq
    have hval : a.1 = b.1 := congrArg (fun k : Fin (normFlapPairs D).length => k.1) hfin
    exact hab (Fin.ext hval)
  have hK_of_mem : ∀ p ∈ normFlapPairs D, p.2 ∈ normCompSets D.G0.verts D.flaps[p.1] := by
    intro p hp
    simp only [normFlapPairs, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hp
    rcases hp with ⟨i, _, K, hK, rfl⟩
    exact hK
  have hK₁ := hK_of_mem _ hp₁_mem
  have hK₂ := hK_of_mem _ hp₂_mem
  rcases hpa_eq : (normFlapPairs D)[a.1]'hpa with ⟨i₁, K₁⟩
  rcases hpb_eq : (normFlapPairs D)[b.1]'hpb with ⟨i₂, K₂⟩
  simp only [hpa_eq] at hx1_mem hpne hK₁
  simp only [hpb_eq] at hx2_mem hpne hK₂
  by_contra hx0
  have hx1 : x ∈ K₁ := by
    rcases Finset.mem_union.mp hx1_mem with hxK | hxS
    · exact hxK
    · exact absurd (Finset.mem_inter.mp (Finset.mem_filter.mp hxS).1).2 hx0
  have hx2 : x ∈ K₂ := by
    rcases Finset.mem_union.mp hx2_mem with hxK | hxS
    · exact hxK
    · exact absurd (Finset.mem_inter.mp (Finset.mem_filter.mp hxS).1).2 hx0
  by_cases hi : i₁ = i₂
  · subst hi
    exact Finset.disjoint_left.mp
      (normCompSets_disj D.G0.verts D.flaps[i₁] K₁ K₂ hK₁ hK₂ (fun h => hpne (Prod.ext rfl h)))
      hx1 hx2
  · have hxH₁ := (Finset.mem_sdiff.mp ((normCompSets_mem_iff _ _ _ hK₁).2.1 hx1)).1
    have hxH₂ := (Finset.mem_sdiff.mp ((normCompSets_mem_iff _ _ _ hK₂).2.1 hx2)).1
    exact hx0 (D.flaps_inter_G0 i₁ i₂ hi (Finset.mem_inter.mpr ⟨hxH₁, hxH₂⟩))

private theorem normG0_adj_le_plane {G : FinSimpleGraph} (D : CFlatDecomp G) :
    (normG0 D).adj ≤ D.plane.adj := by
  intro u v ⟨hGuv, hu, hv⟩
  rcases D.edges_cover u v hGuv with h0 | ⟨H, hH, hHuv⟩
  · exact D.G0_adj_le_plane h0
  · have huP : u ∈ H.verts ∩ D.G0.verts := Finset.mem_inter.mpr ⟨(H.adj_verts u v hHuv).1, hu⟩
    have hvP : v ∈ H.verts ∩ D.G0.verts := Finset.mem_inter.mpr ⟨(H.adj_verts u v hHuv).2, hv⟩
    have hne : u ≠ v := G.adj.ne_of_adj hGuv
    have hcard := D.flap_attach_card H hH
    have hsub : ({u, v} : Finset ℕ) ⊆ H.verts ∩ D.G0.verts := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : 2 ≤ (H.verts ∩ D.G0.verts).card := by
      calc 2 = ({u, v} : Finset ℕ).card := (Finset.card_pair hne).symm
        _ ≤ (H.verts ∩ D.G0.verts).card := Finset.card_le_card hsub
    have hcases : (H.verts ∩ D.G0.verts).card = 2 ∨ (H.verts ∩ D.G0.verts).card = 3 := by omega
    rcases hcases with hc2 | hc3
    · have heq : H.verts ∩ D.G0.verts = {u, v} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hc2])).symm
      exact D.flap_attach_two H hH u v heq hne
    · have hdiff_pos : 0 < ((H.verts ∩ D.G0.verts) \ {u, v}).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc3, Finset.card_pair hne]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
      have hw_mem := (Finset.mem_sdiff.mp hw).1
      have hw_not := (Finset.mem_sdiff.mp hw).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
      have hsub3 : ({u, v, w} : Finset ℕ) ⊆ H.verts ∩ D.G0.verts := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3_lhs : ({u, v, w} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne, Ne.symm hw_not.1]),
            Finset.card_pair (Ne.symm hw_not.2)]
      have heq : H.verts ∩ D.G0.verts = {u, v, w} :=
        (Finset.eq_of_subset_of_card_le hsub3 (by rw [hcard3_lhs, hc3])).symm
      exact (D.plane.hasFiniteTriangleFace_adj
        (D.flap_attach_three H hH u v w heq hne (Ne.symm hw_not.1) (Ne.symm hw_not.2))).1

/-- **Observation 3.7** (`[FLPSZ]`, p. 18, mathematical content, with the nonempty-interior
condition (6')): every `C`-flat decomposition `(G₀, G₁, …, G_k, G̃)` of
`G` can be normalized to a `C`-flat decomposition of `G` with the same underlying `Map` and
`outerCycle`, satisfying Conditions (6), (6'), and (7). -/
theorem exists_normalized {G : FinSimpleGraph} (D : CFlatDecomp G) :
    ∃ D' : CFlatDecomp G, D'.IsNormalized ∧ D'.G0.verts = D.G0.verts ∧
      D'.plane.map.toNodeMap = D.plane.map.toNodeMap ∧
      D'.plane.outerFace.1 = D.plane.outerFace.1 ∧
      D'.outerCycle.map Fin.val = D.outerCycle.map Fin.val ∧
      D'.plane.adj ≤ D.plane.adj := by
  classical
  let G0' := normG0 D
  have hG0'_le_plane : G0'.adj ≤ D.plane.adj := normG0_adj_le_plane D
  let buildFlap := normBuildFlap D.G0.verts
  let compSets := normCompSets D.G0.verts
  let newFlapPairs := normFlapPairs D
  let newFlaps := normFlaps D
  have hK_mem_iff := normCompSets_mem_iff D.G0.verts
  have hK_disj_or_eq := normCompSets_disj D.G0.verts
  have hK_ports_sub := normBuildFlap_ports D.G0.verts
  have hK_int_eq := normBuildFlap_int D.G0.verts
  -- Step 3: Prune virtual edges of `D.plane` not needed by `G0'` or any surviving flap in `newFlaps`.
  let keepEdge (u v : ℕ) : Prop :=
    G0'.adj.Adj u v ∨ ∃ F ∈ newFlaps, u ∈ F.verts ∩ D.G0.verts ∧ v ∈ F.verts ∩ D.G0.verts
  let map' : BaseMap :=
    { toNodeMap := D.plane.map.toNodeMap
      real := fun x =>
        if D.plane.map.real x then
          match D.plane.map.lab x, D.plane.map.lab (D.plane.map.t0 x) with
          | some u, some v => decide (keepEdge u v)
          | _, _ => false
        else false }
  have hmap'_valid : map'.IsValid := by
    refine ⟨D.plane.map_valid.1, ?_, ?_, ?_⟩
    · intro x
      have h0 := (D.plane.map_valid.2.1 x).1
      have h2 := (D.plane.map_valid.2.1 x).2
      have hlab2 := (D.plane.map_valid.1.2.1 x).2
      have hlab20 : D.plane.map.lab (D.plane.map.t0 (D.plane.map.t2 x)) =
          D.plane.map.lab (D.plane.map.t0 x) := by
        rw [D.plane.map_valid.1.1.t0_t2]
        exact (D.plane.map_valid.1.2.1 (D.plane.map.t0 x)).2
      have hsym : ∀ u v, keepEdge u v ↔ keepEdge v u := fun u v => by
        simp only [keepEdge, G0'.adj.adj_comm, and_comm]
      constructor
      · simp only [map', h0, D.plane.map_valid.1.1.t0_t0]
        split_ifs
        · cases D.plane.map.lab x with
          | none => cases D.plane.map.lab (D.plane.map.t0 x) <;> rfl
          | some u =>
            cases D.plane.map.lab (D.plane.map.t0 x) with
            | none => rfl
            | some v => exact decide_eq_decide.mpr (hsym v u)
        · rfl
      · simp only [map', h2, hlab2, hlab20]
    · intro x hx
      have hreal : D.plane.map.real x = true := by
        by_contra h
        simp [map', h] at hx
      exact D.plane.map_valid.2.2.1 x hreal
    · intro x y hx hy hpair
      have hrx : D.plane.map.real x = true := by by_contra h; simp [map', h] at hx
      have hry : D.plane.map.real y = true := by by_contra h; simp [map', h] at hy
      exact D.plane.map_valid.2.2.2 x y hrx hry hpair
  let plane' : PlaneGraph :=
    { map := map'
      outerFace := D.plane.outerFace
      map_valid := hmap'_valid
      map_sphere := D.plane.map_sphere }
  have hplane'_adj_iff : ∀ u v, plane'.adj.Adj u v ↔ D.plane.adj.Adj u v ∧ keepEdge u v := by
    intro u v
    constructor
    · rintro ⟨x, hreal', hxu, hxv⟩
      have hreal : D.plane.map.real x = true := by by_contra h; simp [plane', map', h] at hreal'
      have hkeep : keepEdge u v := by
        simp only [plane', map', hreal, ↓reduceIte] at hreal'
        rw [hxu, hxv] at hreal'
        exact of_decide_eq_true hreal'
      exact ⟨⟨x, hreal, hxu, hxv⟩, hkeep⟩
    · rintro ⟨⟨x, hreal, hxu, hxv⟩, hkeep⟩
      exact ⟨x, by simp [plane', map', hreal, hxu, hxv, hkeep], hxu, hxv⟩
  -- Build the normalized `CFlatDecomp G`.
  have hpairs_nodup : newFlapPairs.Nodup := normFlapPairs_nodup D
  have hD'_exists : ∃ D' : CFlatDecomp G, D'.G0 = G0' ∧ D'.flaps = newFlaps ∧
      D'.plane = plane' ∧ D'.outerCycle.map Fin.val = D.outerCycle.map Fin.val := by
    refine ⟨{
      G0 := G0'
      flaps := newFlaps
      plane := plane'
      outerCycle := D.outerCycle
      G0_sub := ⟨D.G0_sub.1, fun _ _ h => h.1⟩
      flaps_sub := by
        intro F hF
        simp only [newFlaps, normFlaps, List.mem_map] at hF
        rcases hF with ⟨⟨i, K⟩, hmem, rfl⟩
        simp only [normFlapPairs, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with ⟨j, _, K', hK', hpair⟩
        cases hpair
        have hH := D.flaps_sub D.flaps[i] (List.getElem_mem i.2)
        have hKsub := (hK_mem_iff D.flaps[i] K hK').2.1
        refine ⟨fun v hv => ?_, fun u v huv => hH.2 huv.1⟩
        simp only [normBuildFlap, Finset.mem_union, Finset.mem_filter, Finset.mem_inter] at hv
        rcases hv with hvK | ⟨⟨hvH, _⟩, _⟩
        · exact hH.1 (Finset.mem_sdiff.mp (hKsub hvK)).1
        · exact hH.1 hvH
      verts_cover := by
        intro v hv
        by_cases hv0 : v ∈ D.G0.verts
        · exact Or.inl hv0
        · right
          rcases D.verts_cover v hv with h0 | ⟨H, hH, hvH⟩
          · exact absurd h0 hv0
          · rcases List.mem_iff_getElem.mp hH with ⟨idx, hidx, rfl⟩
            let intV := D.flaps[idx].verts \ D.G0.verts
            have hv_int : v ∈ intV := Finset.mem_sdiff.mpr ⟨hvH, hv0⟩
            let K := intV.filter fun y =>
              ∃ (hx : v ∈ (intV : Set ℕ)) (hy : y ∈ (intV : Set ℕ)),
                (D.flaps[idx].adj.induce (intV : Set ℕ)).Reachable ⟨v, hx⟩ ⟨y, hy⟩
            have hK_mem : K ∈ compSets D.flaps[idx] := by
              simp only [compSets, normCompSets, Finset.mem_image]
              exact ⟨v, hv_int, rfl⟩
            refine ⟨buildFlap D.flaps[idx] K, ?_, ?_⟩
            · refine List.mem_map.mpr ⟨(⟨idx, hidx⟩, K), ?_, rfl⟩
              exact List.mem_flatMap.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _,
                List.mem_map.mpr ⟨K, Finset.mem_toList.mpr hK_mem, rfl⟩⟩
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hv_int, hv_int, hv_int, SimpleGraph.Reachable.refl _⟩)
      edges_cover := by
        intro u v huv
        by_cases h0 : u ∈ D.G0.verts ∧ v ∈ D.G0.verts
        · exact Or.inl ⟨huv, h0.1, h0.2⟩
        · right
          rcases D.edges_cover u v huv with hG0 | ⟨H, hH, hHuv⟩
          · exact absurd (D.G0.adj_verts u v hG0) h0
          · rcases List.mem_iff_getElem.mp hH with ⟨idx, hidx, rfl⟩
            have hstep_in : ∀ a b, D.flaps[idx].adj.Adj a b → a ∉ D.G0.verts →
                ∃ F ∈ newFlaps, F.adj.Adj a b := by
              intro a b hab ha0
              let intV := D.flaps[idx].verts \ D.G0.verts
              have ha_int : a ∈ intV := Finset.mem_sdiff.mpr ⟨(D.flaps[idx].adj_verts a b hab).1, ha0⟩
              let K := intV.filter fun y =>
                ∃ (hx : a ∈ (intV : Set ℕ)) (hy : y ∈ (intV : Set ℕ)),
                  (D.flaps[idx].adj.induce (intV : Set ℕ)).Reachable ⟨a, hx⟩ ⟨y, hy⟩
              have hK_mem : K ∈ compSets D.flaps[idx] := by
                simp only [compSets, normCompSets, Finset.mem_image]
                exact ⟨a, ha_int, rfl⟩
              have haK : a ∈ K :=
                Finset.mem_filter.mpr ⟨ha_int, ha_int, ha_int, SimpleGraph.Reachable.refl _⟩
              refine ⟨buildFlap D.flaps[idx] K, ?_, hab, Or.inl ⟨haK, ?_⟩⟩
              · refine List.mem_map.mpr ⟨(⟨idx, hidx⟩, K), ?_, rfl⟩
                exact List.mem_flatMap.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _,
                  List.mem_map.mpr ⟨K, Finset.mem_toList.mpr hK_mem, rfl⟩⟩
              · by_cases hb0 : b ∈ D.G0.verts
                · exact Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(D.flaps[idx].adj_verts a b hab).2, hb0⟩,
                      a, haK, hab⟩)
                · have hb_int : b ∈ intV :=
                    Finset.mem_sdiff.mpr ⟨(D.flaps[idx].adj_verts a b hab).2, hb0⟩
                  have hadj_ind : (D.flaps[idx].adj.induce (intV : Set ℕ)).Adj ⟨a, ha_int⟩ ⟨b, hb_int⟩ := hab
                  exact Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨hb_int, ha_int, hb_int,
                      SimpleGraph.Adj.reachable hadj_ind⟩)
            by_cases hu0 : u ∈ D.G0.verts
            · have hv0 : v ∉ D.G0.verts := fun hv0 => h0 ⟨hu0, hv0⟩
              obtain ⟨F, hF, hFvu⟩ := hstep_in v u hHuv.symm hv0
              exact ⟨F, hF, hFvu.symm⟩
            · exact hstep_in u v hHuv hu0
      G0_flap_edge_disj := by
        intro F hF u v ⟨h0, hFuv⟩
        simp only [newFlaps, normFlaps, List.mem_map] at hF
        rcases hF with ⟨⟨i, K⟩, hmem, rfl⟩
        simp only [normFlapPairs, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with ⟨_, _, _, hK', hpair⟩
        cases hpair
        have hKsub := (hK_mem_iff D.flaps[i] K hK').2.1
        rcases hFuv.2 with ⟨huK, _⟩ | ⟨hvK, _⟩
        · exact (Finset.mem_sdiff.mp (hKsub huK)).2 h0.2.1
        · exact (Finset.mem_sdiff.mp (hKsub hvK)).2 h0.2.2
      flaps_edge_disj := normFlaps_edge_disj D
      outerCycle_in_G0 := by
        intro c hc
        obtain ⟨u, v, hu, hv, h0⟩ := D.outerCycle_in_G0 c hc
        exact ⟨u, v, hu, hv, D.G0_sub.2 h0, D.G0.adj_verts u v h0⟩
      G0_verts_eq := D.G0_verts_eq
      G0_adj_le_plane := by
        intro u v h0
        rw [hplane'_adj_iff]
        exact ⟨hG0'_le_plane h0, Or.inl h0⟩
      outerCycle_bounds := by
        refine ⟨⟨D.outerCycle_bounds.1.1, fun c hc => ?_⟩, D.outerCycle_bounds.2⟩
        obtain ⟨u, v, hu, hv, h0⟩ := D.outerCycle_in_G0 c hc
        have hreal := D.outerCycle_bounds.1.2 c hc
        have hkeep : keepEdge u v := Or.inl ⟨D.G0_sub.2 h0, D.G0.adj_verts u v h0⟩
        simp [plane', map', hreal, hu, hv, hkeep]
      flap_attach_card := by
        intro F hF
        simp only [newFlaps, normFlaps, List.mem_map] at hF
        rcases hF with ⟨⟨i, K⟩, hmem, rfl⟩
        simp only [normFlapPairs, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with ⟨_, _, _, hK, hpair⟩
        cases hpair
        change ((normBuildFlap D.G0.verts D.flaps[i] K).verts ∩ D.G0.verts).card ≤ 3
        rw [hK_ports_sub D.flaps[i] K (hK_mem_iff _ _ hK).2.1]
        exact (Finset.card_filter_le _ _).trans (D.flap_attach_card D.flaps[i] (List.getElem_mem i.2))
      flap_attach_two := by
        intro F hF u v heq hne
        rw [hplane'_adj_iff]
        refine ⟨?_, Or.inr ⟨F, hF, by change u ∈ F.verts ∩ G0'.verts; rw [heq]; simp,
          by change v ∈ F.verts ∩ G0'.verts; rw [heq]; simp⟩⟩
        simp only [newFlaps, normFlaps, List.mem_map] at hF
        rcases hF with ⟨⟨i, K⟩, hmem, rfl⟩
        simp only [normFlapPairs, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with ⟨_, _, _, hK, hpair⟩
        cases hpair
        change (normBuildFlap D.G0.verts D.flaps[i] K).verts ∩ D.G0.verts = {u, v} at heq
        have hports_eq := hK_ports_sub D.flaps[i] K (hK_mem_iff _ _ hK).2.1
        have hsub : ({u, v} : Finset ℕ) ⊆ D.flaps[i].verts ∩ D.G0.verts := by
          rw [← heq, hports_eq]; exact Finset.filter_subset _ _
        have hcard := D.flap_attach_card D.flaps[i] (List.getElem_mem i.2)
        have hcard2 : 2 ≤ (D.flaps[i].verts ∩ D.G0.verts).card := by
          calc 2 = ({u, v} : Finset ℕ).card := (Finset.card_pair hne).symm
            _ ≤ (D.flaps[i].verts ∩ D.G0.verts).card := Finset.card_le_card hsub
        have hcases : (D.flaps[i].verts ∩ D.G0.verts).card = 2 ∨
            (D.flaps[i].verts ∩ D.G0.verts).card = 3 := by omega
        rcases hcases with hc2 | hc3
        · have heqH : D.flaps[i].verts ∩ D.G0.verts = {u, v} :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hc2])).symm
          exact D.flap_attach_two D.flaps[i] (List.getElem_mem i.2) u v heqH hne
        · have hdiff_pos : 0 < ((D.flaps[i].verts ∩ D.G0.verts) \ {u, v}).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc3, Finset.card_pair hne]; omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
          have hw_mem := (Finset.mem_sdiff.mp hw).1
          have hw_not := (Finset.mem_sdiff.mp hw).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
          have hsub3 : ({u, v, w} : Finset ℕ) ⊆ D.flaps[i].verts ∩ D.G0.verts := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hsub (by simp)
            · exact hsub (by simp)
            · exact hw_mem
          have hcard3_lhs : ({u, v, w} : Finset ℕ).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne, Ne.symm hw_not.1]),
                Finset.card_pair (Ne.symm hw_not.2)]
          have heqH : D.flaps[i].verts ∩ D.G0.verts = {u, v, w} :=
            (Finset.eq_of_subset_of_card_le hsub3 (by rw [hcard3_lhs, hc3])).symm
          exact (D.plane.hasFiniteTriangleFace_adj
            (D.flap_attach_three D.flaps[i] (List.getElem_mem i.2) u v w heqH hne
              (Ne.symm hw_not.1) (Ne.symm hw_not.2))).1
      flap_attach_three := by
        intro F hF u v w heq huv huw hvw
        have hF_mem := hF
        simp only [newFlaps, normFlaps, List.mem_map] at hF
        rcases hF with ⟨⟨i, K⟩, hmem, rfl⟩
        simp only [normFlapPairs, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hmem
        rcases hmem with ⟨_, _, _, hK, hpair⟩
        cases hpair
        change (normBuildFlap D.G0.verts D.flaps[i] K).verts ∩ D.G0.verts = {u, v, w} at heq
        have hports_eq := hK_ports_sub D.flaps[i] K (hK_mem_iff _ _ hK).2.1
        have hsub : ({u, v, w} : Finset ℕ) ⊆ D.flaps[i].verts ∩ D.G0.verts := by
          rw [← heq, hports_eq]; exact Finset.filter_subset _ _
        have hcard3 : ({u, v, w} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
        have heqH : D.flaps[i].verts ∩ D.G0.verts = {u, v, w} :=
          (Finset.eq_of_subset_of_card_le hsub
            (by rw [hcard3]; exact D.flap_attach_card D.flaps[i] (List.getElem_mem i.2))).symm
        obtain ⟨f, hf_ne, hf_len, hf_app, hf_real⟩ :=
          D.flap_attach_three D.flaps[i] (List.getElem_mem i.2) u v w heqH huv huw hvw
        refine ⟨f, hf_ne, hf_len, hf_app, fun z hfz => ?_⟩
        have hrz : D.plane.map.real z = true := hf_real z hfz
        -- Both endpoints of `z` lie on the triangle face `f`, hence in `{u, v, w}`.
        have hM := D.plane.map_valid.1.1
        rcases hf_app with ⟨x, hfx, pos, hmono, hpos_lt, hpos_lab⟩
        have hlenx : D.plane.map.toMap.faceLength x = 3 := by
          rw [hM.faceLength_eq_of_sameFace hfx, hf_len]
        have hp0 : pos ⟨0, by simp⟩ = 0 := by
          have := hmono (show (⟨0, by simp⟩ : Fin [u, v, w].length) < ⟨1, by simp⟩ from by simp)
          have := hmono (show (⟨1, by simp⟩ : Fin [u, v, w].length) < ⟨2, by simp⟩ from by simp)
          have := hpos_lt ⟨2, by simp⟩; omega
        have hp1 : pos ⟨1, by simp⟩ = 1 := by
          have := hmono (show (⟨0, by simp⟩ : Fin [u, v, w].length) < ⟨1, by simp⟩ from by simp)
          have := hmono (show (⟨1, by simp⟩ : Fin [u, v, w].length) < ⟨2, by simp⟩ from by simp)
          have := hpos_lt ⟨2, by simp⟩; omega
        have hp2 : pos ⟨2, by simp⟩ = 2 := by
          have := hmono (show (⟨0, by simp⟩ : Fin [u, v, w].length) < ⟨1, by simp⟩ from by simp)
          have := hmono (show (⟨1, by simp⟩ : Fin [u, v, w].length) < ⟨2, by simp⟩ from by simp)
          have := hpos_lt ⟨2, by simp⟩; omega
        have hlab0 : D.plane.map.lab (D.plane.map.toMap.faceStep^[0] x) = some u := by
          have h0 := hpos_lab ⟨0, by simp⟩; rw [hp0] at h0; exact h0
        have hlab1 : D.plane.map.lab (D.plane.map.toMap.faceStep^[1] x) = some v := by
          have h1 := hpos_lab ⟨1, by simp⟩; rw [hp1] at h1; exact h1
        have hlab2 : D.plane.map.lab (D.plane.map.toMap.faceStep^[2] x) = some w := by
          have h2 := hpos_lab ⟨2, by simp⟩; rw [hp2] at h2; exact h2
        have hlab_in : ∀ y : Fin D.plane.map.F, D.plane.map.toMap.SameFace f y →
            ∃ a ∈ ({u, v, w} : Finset ℕ), D.plane.map.lab y = some a := by
          intro y hfy
          have hxy : D.plane.map.toMap.SameFace x y := hfx.symm.trans hfy
          rcases (hM.sameFace_iff_orbits).mp hxy with ⟨m, rfl⟩ | ⟨m, hm⟩
          · have hmod := D.plane.map.toMap.faceStep_iterate_mod_faceLength x m
            rw [← hmod, hlenx]
            have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
            rcases hm3 with hm0 | hm1 | hm2
            · exact ⟨u, by simp, by rw [hm0]; exact hlab0⟩
            · exact ⟨v, by simp, by rw [hm1]; exact hlab1⟩
            · exact ⟨w, by simp, by rw [hm2]; exact hlab2⟩
          · have hy' : D.plane.map.lab y = D.plane.map.lab (D.plane.map.t1 y) :=
              (D.plane.map_valid.1.2.1 y).1.symm
            have ht1_orb : D.plane.map.toMap.SameFaceOrbit x (D.plane.map.t1 y) := by
              rw [← hm]
              have ht1t0 : D.plane.map.t1 (D.plane.map.toMap.faceStep^[m] (D.plane.map.t0 x)) =
                  D.plane.map.toMap.faceStepInv^[m] (D.plane.map.toMap.faceStep x) := by
                rw [hM.t1_faceStep_iterate m (D.plane.map.t0 x)]; rfl
              rw [ht1t0]
              have hinv_orb : D.plane.map.toMap.SameFaceOrbit (D.plane.map.toMap.faceStep x)
                  (D.plane.map.toMap.faceStepInv^[m] (D.plane.map.toMap.faceStep x)) :=
                hM.sameFaceOrbit_symm ⟨m, hM.faceStep_iterate_faceStepInv m (D.plane.map.toMap.faceStep x)⟩
              exact Map.sameFaceOrbit_trans ⟨1, rfl⟩ hinv_orb
            rcases ht1_orb with ⟨m', hm'⟩
            rw [hy', ← hm', ← D.plane.map.toMap.faceStep_iterate_mod_faceLength x m', hlenx]
            have hm3 : m' % 3 = 0 ∨ m' % 3 = 1 ∨ m' % 3 = 2 := by omega
            rcases hm3 with hm0 | hm1 | hm2
            · exact ⟨u, by simp, by rw [hm0]; exact hlab0⟩
            · exact ⟨v, by simp, by rw [hm1]; exact hlab1⟩
            · exact ⟨w, by simp, by rw [hm2]; exact hlab2⟩
        obtain ⟨a, ha_mem, ha_lab⟩ := hlab_in z hfz
        obtain ⟨b, hb_mem, hb_lab⟩ := hlab_in (D.plane.map.t0 z) (hfz.trans (D.plane.map.toMap.sameFace_t0 z))
        have hkeep : keepEdge a b := Or.inr ⟨buildFlap D.flaps[i] K, hF_mem,
          by rw [heq]; exact ha_mem, by rw [heq]; exact hb_mem⟩
        simp [plane', map', hrz, ha_lab, hb_lab, hkeep]
      flaps_inter_G0 := normFlaps_inter_G0 D
    }, rfl, rfl, rfl, rfl⟩
  obtain ⟨D', hG0'_eq, hflaps_eq, hplane_eq, hcyc_eq⟩ := hD'_exists
  refine ⟨D', ?_, by rw [hG0'_eq]; rfl, by rw [hplane_eq], by rw [hplane_eq], hcyc_eq, ?_⟩
  · -- Verify `D'.IsNormalized`.
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro F hF
      rw [hflaps_eq] at hF
      simp only [newFlaps, normFlaps, List.mem_map] at hF
      rcases hF with ⟨⟨i, K⟩, hmem, rfl⟩
      simp only [normFlapPairs, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hmem
      rcases hmem with ⟨_, _, _, hK, hpair⟩; cases hpair
      rw [interior, hG0'_eq]
      change ((normBuildFlap D.G0.verts D.flaps[i] K).verts \ D.G0.verts).Nonempty
      rw [hK_int_eq D.flaps[i] K (hK_mem_iff _ _ hK).2.1]
      exact (hK_mem_iff _ _ hK).1
    · intro F hF u v huv
      rw [hflaps_eq] at hF
      simp only [newFlaps, normFlaps, List.mem_map] at hF
      rcases hF with ⟨⟨i, K⟩, hmem, rfl⟩
      simp only [normFlapPairs, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hmem
      rcases hmem with ⟨_, _, _, hK, hpair⟩; cases hpair
      rw [interior, hG0'_eq]
      change u ∈ (buildFlap D.flaps[i] K).verts \ D.G0.verts ∨ v ∈ (buildFlap D.flaps[i] K).verts \ D.G0.verts
      rw [hK_int_eq D.flaps[i] K (hK_mem_iff _ _ hK).2.1]
      exact huv.2.imp And.left And.left
    · intro F hF u hu v hv
      rw [hflaps_eq] at hF
      simp only [newFlaps, normFlaps, List.mem_map] at hF
      rcases hF with ⟨⟨i, K⟩, hmem, rfl⟩
      simp only [normFlapPairs, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hmem
      rcases hmem with ⟨_, _, _, hK, hpair⟩; cases hpair
      have hKinfo := hK_mem_iff D.flaps[i] K hK
      rw [interior, hG0'_eq] at hu
      change u ∈ (buildFlap D.flaps[i] K).verts \ D.G0.verts at hu
      rw [hK_int_eq D.flaps[i] K hKinfo.2.1] at hu
      rw [ports, hG0'_eq] at hv
      change v ∈ (buildFlap D.flaps[i] K).verts ∩ D.G0.verts at hv
      rw [hK_ports_sub D.flaps[i] K hKinfo.2.1] at hv
      obtain ⟨u', hu'K, hu'v⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨_, _, hreach⟩ := (hKinfo.2.2 u hu u' (hKinfo.2.1 hu'K)).mpr hu'K
      obtain ⟨w⟩ := hreach
      -- Lift the induced walk `w` in `K` to a walk in `buildFlap D.flaps[i] K` and append edge `(u', v)`.
      have hlift : ∀ {a b : ↥(((D.flaps[i].verts \ D.G0.verts : Finset ℕ) : Set ℕ))}
          (p : (D.flaps[i].adj.induce ((D.flaps[i].verts \ D.G0.verts : Finset ℕ) : Set ℕ)).Walk a b),
          a.1 ∈ K →
          ∃ q : (buildFlap D.flaps[i] K).adj.Walk a.1 b.1, ∀ z ∈ q.support, z ∈ K := by
        intro a b p
        induction p with
        | nil =>
          intro haK
          refine ⟨.nil, fun z hz => ?_⟩
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          exact hz ▸ haK
        | @cons a b c hab rest ih =>
          intro haK
          have hbK : b.1 ∈ K :=
            (hKinfo.2.2 a.1 haK b.1 b.2).mp ⟨a.2, b.2, SimpleGraph.Adj.reachable hab⟩
          obtain ⟨q, hq⟩ := ih hbK
          have hab' : (buildFlap D.flaps[i] K).adj.Adj a.1 b.1 :=
            ⟨hab, Or.inl ⟨haK, Finset.mem_union_left _ hbK⟩⟩
          exact ⟨.cons hab' q, fun z hz => by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact haK
            · exact hq z hz⟩
      obtain ⟨q, hqK⟩ := hlift w hu
      have huv' : (buildFlap D.flaps[i] K).adj.Adj u' v :=
        ⟨hu'v, Or.inl ⟨hu'K, Finset.mem_union_right _ hv⟩⟩
      refine ⟨q.concat huv', fun z hz => ?_⟩
      rw [interior, hG0'_eq]
      change z ∈ (normBuildFlap D.G0.verts D.flaps[i] K).verts \ D.G0.verts
      rw [hK_int_eq D.flaps[i] K hKinfo.2.1]
      rw [SimpleGraph.Walk.support_concat, List.dropLast_concat] at hz
      exact hqK z hz
    · intro u v huv hnot0
      rw [hplane_eq, hplane'_adj_iff] at huv
      rw [hG0'_eq] at hnot0
      rcases huv.2 with h0 | ⟨F, hF, hu, hv⟩
      · exact absurd h0 hnot0
      · exact ⟨F, hflaps_eq ▸ hF, by rw [ports, hG0'_eq]; exact hu, by rw [ports, hG0'_eq]; exact hv⟩
  · intro u v huv
    rw [hplane_eq, hplane'_adj_iff] at huv
    exact huv.1

end CFlatDecomp

end

end MinorDecomp
