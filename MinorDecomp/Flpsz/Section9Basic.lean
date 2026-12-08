module

public import MinorDecomp.Flpsz.FlatWall
import MinorDecomp.Society.Peel
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Section 9 of `[FLPSZ]`: Unique Linkage (`Proposition92Statement`) and Corollary 9.1

This file formalizes the first half of Section 9 of `[FLPSZ]` (Fomin, Lokshtanov, Panolan, Saurabh,
and Zehavi, *Hitting Topological Minors is FPT*, `arXiv:1904.02944v2`, pp. 43–45):

* `SameEffectOn`: equal effect of two subgraphs `L, L'` on a vertex set `Z` (p. 43; `[RS12, (3.1)]`).
* `PlaneGraph.IsConcentric`: concentric cycles `(C₀, …, C_s)` in a plane graph (**Definition 9.1**,
  p. 43), together with nesting of their closed/strict inner faces (`IsConcentric.inStrictInner_lt`).
* `PlaneGraph.IsInsulated`: `m`-insulation of a vertex `v` from `Y` by a plane graph `Γ`
  (**Definition 9.2**, p. 43, plane case).
* `Proposition92Statement (h : ℕ → ℕ) : Prop`: the plane case of **Proposition 9.2** (`[FLPSZ]`,
  p. 44; `[RS12, (3.1)]`), keeping the exterior-preservation clause `(L'.inter K).IsSubgraph L`.
* `PlaneGraph.restrictToCycle`: restricting a `PlaneGraph` to the closed inner face of a real
  cycle `C` (via `NodeMap.peelToConnectedSubgraph`), preserving `eulerChar = 2` and inner
  concentric cycles.
* `DisPathsSol`: internally vertex-disjoint (and terminal-avoiding) paths realizing a list of
  terminal pairs `T : List (ℕ × ℕ)`.
* `corollary_9_1`: **Corollary 9.1** (`[FLPSZ]`, p. 44), proved from `Proposition92Statement h`
  with the bound `s = h (2 * T.length) + 1`
  and preserving exterior vertices and edges `(P'.toGraph.inter K').IsSubgraph P.toGraph` (and in
  particular `(P'.toGraph.inter K).IsSubgraph P.toGraph`).
-/

namespace MinorDecomp

/-! ## Basic helpers for `FinSimpleGraph` and simple paths -/

namespace FinSimpleGraph

@[ext]
public theorem ext {G₁ G₂ : FinSimpleGraph} (hv : G₁.verts = G₂.verts) (ha : G₁.adj = G₂.adj) :
    G₁ = G₂ := by
  cases G₁; cases G₂; simp only [mk.injEq]; exact ⟨hv, ha⟩

public theorem IsSubgraph.trans {G₁ G₂ G₃ : FinSimpleGraph}
    (h12 : G₁.IsSubgraph G₂) (h23 : G₂.IsSubgraph G₃) : G₁.IsSubgraph G₃ :=
  ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩

public theorem le_union_left (G₁ G₂ : FinSimpleGraph) : G₁.IsSubgraph (G₁.union G₂) :=
  ⟨Finset.subset_union_left, fun _ _ h => Or.inl h⟩

public theorem le_union_right (G₁ G₂ : FinSimpleGraph) : G₂.IsSubgraph (G₁.union G₂) :=
  ⟨Finset.subset_union_right, fun _ _ h => Or.inr h⟩

public theorem induce_le (G : FinSimpleGraph) (U : Finset ℕ) : (G.induce U).IsSubgraph G :=
  ⟨Finset.inter_subset_left, fun _ _ h => h.1⟩

public theorem deleteVerts_le (G : FinSimpleGraph) (Z : Finset ℕ) :
    (G.deleteVerts Z).IsSubgraph G :=
  G.induce_le _

public theorem mem_deleteVerts_verts {G : FinSimpleGraph} {Z : Finset ℕ} {v : ℕ} :
    v ∈ (G.deleteVerts Z).verts ↔ v ∈ G.verts ∧ v ∉ Z := by
  simp [deleteVerts, induce]

public theorem mem_deleteVert_verts {G : FinSimpleGraph} {x v : ℕ} :
    v ∈ (G.deleteVert x).verts ↔ v ∈ G.verts ∧ v ≠ x := by
  simp [deleteVert, deleteVerts, induce]

public theorem deleteVerts_adj_iff {G : FinSimpleGraph} {Z : Finset ℕ} {u v : ℕ} :
    (G.deleteVerts Z).adj.Adj u v ↔ G.adj.Adj u v ∧ u ∉ Z ∧ v ∉ Z := by
  constructor
  · rintro ⟨h, hu, hv⟩
    exact ⟨h, (Finset.mem_sdiff.mp hu).2, (Finset.mem_sdiff.mp hv).2⟩
  · rintro ⟨h, hu, hv⟩
    exact ⟨h, Finset.mem_sdiff.mpr ⟨(G.adj_verts u v h).1, hu⟩,
      Finset.mem_sdiff.mpr ⟨(G.adj_verts u v h).2, hv⟩⟩

public theorem deleteVert_adj_iff {G : FinSimpleGraph} {x u v : ℕ} :
    (G.deleteVert x).adj.Adj u v ↔ G.adj.Adj u v ∧ u ≠ x ∧ v ≠ x := by
  simpa [deleteVert] using (deleteVerts_adj_iff (G := G) (Z := {x}) (u := u) (v := v))

end FinSimpleGraph

/-! ## Definitions: effect on `Z`, concentric cycles, `m`-insulation, Proposition 9.2 -/

@[expose] public section

/-- Two subgraphs `L, L'` have the *same effect on `Z`* (`[FLPSZ]`, Section 9, p. 43;
`[RS12, (3.1)]`): they contain the same subset of `Z`, and two vertices of `Z ∩ V(L)` lie in the
same connected component of `L` iff they lie in the same connected component of `L'`. -/
def SameEffectOn (L L' : FinSimpleGraph) (Z : Finset ℕ) : Prop :=
  (∀ z ∈ Z, z ∈ L.verts ↔ z ∈ L'.verts) ∧
  (∀ u ∈ Z, ∀ v ∈ Z, u ∈ L.verts → v ∈ L.verts →
    (L.adj.Reachable u v ↔ L'.adj.Reachable u v))

/-- A sequence `C : Fin (s + 1) → List (Fin Γ.map.F)` of `s + 1` real cycles in `Γ` is
*concentric* (`[FLPSZ, Definition 9.1]`, p. 43) if the cycles are pairwise vertex-disjoint and for
every `i < s`, every vertex of `C i` lies in the strict interior face of `C (i + 1)`. -/
def PlaneGraph.IsConcentric (Γ : PlaneGraph) (s : ℕ)
    (C : Fin (s + 1) → List (Fin Γ.map.F)) : Prop :=
  (∀ i : Fin (s + 1), Γ.IsRealCycle (C i)) ∧
  (∀ i j : Fin (s + 1), i ≠ j → ∀ v, ¬ (Γ.OnCycleVert (C i) v ∧ Γ.OnCycleVert (C j) v)) ∧
  (∀ (i : ℕ) (hi : i < s), ∀ v,
    Γ.OnCycleVert (C ⟨i, by omega⟩) v → Γ.InStrictInner (C ⟨i + 1, by omega⟩) v)

/-- Vertex `v ∈ V(Γ)` is `m`-insulated from `Y` by `Γ` (`[FLPSZ, Definition 9.2]`, p. 43, plane
case): `m ≥ 1` and there exist `m` real cycles `D₀, …, D_{m-1}` in `Γ` whose closed inner faces
`Δ₀ ⊊ Δ₁ ⊊ … ⊊ Δ_{m-1}` contain `v` strictly inside `Δ₀` and satisfy `Y ∩ Δ_{m-1} = ∅`. -/
def PlaneGraph.IsInsulated (Γ : PlaneGraph) (m : ℕ) (Y : Finset ℕ) (v : ℕ) : Prop :=
  0 < m ∧ v ∈ Γ.verts ∧
  ∃ D : Fin m → List (Fin Γ.map.F),
    (∀ i, Γ.IsRealCycle (D i)) ∧
    (∀ hm : 0 < m, Γ.InStrictInner (D ⟨0, hm⟩) v) ∧
    (∀ (i : ℕ) (hi : i + 1 < m), ∀ u,
      Γ.InClosedInner (D ⟨i, by omega⟩) u → Γ.InStrictInner (D ⟨i + 1, hi⟩) u) ∧
    (∀ hm : 0 < m, ∀ y ∈ Y, ¬ Γ.InClosedInner (D ⟨m - 1, by omega⟩) y)

/-- **Proposition 9.2** (`[FLPSZ]`, p. 44; `[RS12, (3.1)]`), in the plane case used by `[FLPSZ]`
and keeping the exterior-preservation clause `(L'.inter K).IsSubgraph L`:
for every `p : ℕ`, `h p ≥ 1`, and for every graph `G = Γ ∪ K` where `Γ` is a plane graph whose
intersection `V(Γ) ∩ V(K)` lies on `Γ.outerFace`, every vertex `v ∈ V(Γ)` that is `h p`-insulated
from `V(Γ) ∩ V(K)` by `Γ`, every `Z ⊆ V(K)` with `|Z| ≤ p`, and every subgraph `L ≤ G`, there is a
subgraph `L' ≤ G \ v` with the same effect on `Z` as `L` and `L' ∩ K ⊆ L`. -/
def Proposition92Statement (h : ℕ → ℕ) : Prop :=
  (∀ p, 1 ≤ h p) ∧
  ∀ (p : ℕ) (G K : FinSimpleGraph) (Γ : PlaneGraph),
    G = Γ.toFinSimpleGraph.union K →
    (∀ u ∈ Γ.verts ∩ K.verts, Γ.OnOuterFace u) →
    ∀ (v : ℕ), Γ.IsInsulated (h p) (Γ.verts ∩ K.verts) v →
    ∀ (Z : Finset ℕ), Z ⊆ K.verts → Z.card ≤ p →
    ∀ (L : FinSimpleGraph), L.IsSubgraph G →
    ∃ L' : FinSimpleGraph,
      L'.IsSubgraph (G.deleteVert v) ∧
      SameEffectOn L L' Z ∧
      (L'.inter K).IsSubgraph L

/-- The set of terminal vertices `T⋆ = ⋃_{(s, t) ∈ T} {s, t}` of a `Dis-Paths` instance. -/
def terminals (T : List (ℕ × ℕ)) : Finset ℕ :=
  (T.flatMap fun p => [p.1, p.2]).toFinset

/-- A solution to the `Dis-Paths` instance `(G, T)` (`[FLPSZ]`, Section 9, p. 43): a family of
`T.length` simple paths in `G`, one from `T[i].1` to `T[i].2` for each `i`, that are pairwise
internally vertex-disjoint, edge-disjoint, and avoid all terminals `terminals T` as internal
vertices. -/
structure DisPathsSol (G : FinSimpleGraph) (T : List (ℕ × ℕ)) where
  /-- For each terminal pair `T[i] = (s, t)`, a walk from `s` to `t` in `G`. -/
  path : ∀ i : Fin T.length, G.adj.Walk T[i].1 T[i].2
  /-- Every terminal lies in `V(G)`. -/
  terminals_in : ∀ t ∈ terminals T, t ∈ G.verts
  /-- Each walk is a simple path. -/
  isPath : ∀ i : Fin T.length, (path i).IsPath
  /-- Internal vertices of every path avoid all terminals `terminals T`. -/
  intern_avoid_terminals : ∀ (i : Fin T.length) (v : ℕ),
    v ∈ (path i).support.tail.dropLast → v ∉ terminals T
  /-- Distinct paths are internally vertex-disjoint. -/
  intern_disjoint : ∀ (i j : Fin T.length), i ≠ j → ∀ v : ℕ,
    v ∈ (path i).support.tail.dropLast → v ∉ (path j).support.tail.dropLast
  /-- Distinct paths are edge-disjoint. -/
  edge_disjoint : ∀ (i j : Fin T.length), i ≠ j → ∀ e : Sym2 ℕ,
    e ∈ (path i).edges → e ∉ (path j).edges

/-- The subgraph `𝒫 ≤ G` formed by the union of all paths and terminals of a `DisPathsSol`. -/
def DisPathsSol.toGraph {G : FinSimpleGraph} {T : List (ℕ × ℕ)} (P : DisPathsSol G T) :
    FinSimpleGraph where
  verts := terminals T ∪ Finset.univ.biUnion fun i : Fin T.length => (P.path i).support.toFinset
  adj :=
    { Adj := fun u v => ∃ i : Fin T.length, s(u, v) ∈ (P.path i).edges
      symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun u ⟨i, h⟩ => G.adj.loopless.irrefl u ((P.path i).adj_of_mem_edges h)⟩ }
  adj_verts u v := by
    rintro ⟨i, hi⟩
    exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr ((P.path i).fst_mem_support_of_mem_edges hi)⟩),
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr ((P.path i).snd_mem_support_of_mem_edges hi)⟩)⟩

end

/-! ## Basic properties of `terminals`, `DisPathsSol`, and concentric cycles -/

public section

theorem mem_terminals_fst {T : List (ℕ × ℕ)} (i : Fin T.length) : T[i].1 ∈ terminals T := by
  simp only [terminals, List.mem_toFinset, List.mem_flatMap]
  exact ⟨T[i], List.getElem_mem i.2, by simp⟩

theorem mem_terminals_snd {T : List (ℕ × ℕ)} (i : Fin T.length) : T[i].2 ∈ terminals T := by
  simp only [terminals, List.mem_toFinset, List.mem_flatMap]
  exact ⟨T[i], List.getElem_mem i.2, by simp⟩

theorem DisPathsSol.toGraph_le {G : FinSimpleGraph} {T : List (ℕ × ℕ)} (P : DisPathsSol G T) :
    P.toGraph.IsSubgraph G := by
  have hmem_v : ∀ {x y : ℕ} (w : G.adj.Walk x y), x ∈ G.verts →
      ∀ z ∈ w.support, z ∈ G.verts := by
    intro x y w hx z hz
    induction w with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ hx
    | @cons p q r hpq w' ih =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hx
      · exact ih (G.adj_verts p q hpq).2 hz
  refine ⟨fun v hv => ?_, fun u v ⟨i, hi⟩ => (P.path i).adj_of_mem_edges hi⟩
  rcases Finset.mem_union.mp hv with ht | hbi
  · exact P.terminals_in v ht
  · rcases Finset.mem_biUnion.mp hbi with ⟨i, _, hmem⟩
    exact hmem_v (P.path i) (P.terminals_in _ (mem_terminals_fst i)) v (List.mem_toFinset.mp hmem)

theorem PlaneGraph.onCycleVert_of_onCycle (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.map.toMap.IsCycle C) {z : Fin Γ.map.F} (hz : Γ.map.toMap.OnCycle C z)
    {v : ℕ} (hlab : Γ.map.lab z = some v) : Γ.OnCycleVert C v := by
  rcases hz with ⟨c, hc, hse⟩
  rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
  have hM := Γ.map_valid.1.1
  rcases (Γ.map.toMap.sameEdge_iff hM).mp hse with h | h | h | h
  · exact ⟨C[i], List.getElem_mem hi, h ▸ hlab⟩
  · have hnext := hC.2.2.2 ⟨i, hi⟩
    have hlab_eq := NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 hnext
    exact ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1), List.getElem_mem _,
      hlab_eq.symm.trans (h ▸ hlab)⟩
  · have hlab2 := (Γ.map_valid.1.2.1 C[i]).2
    exact ⟨C[i], List.getElem_mem hi, hlab2.symm.trans (h ▸ hlab)⟩
  · have hnext := hC.2.2.2 ⟨i, hi⟩
    have hlab_eq := NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 hnext
    have hlab2 : Γ.map.lab (Γ.map.t0 (Γ.map.t2 C[i])) = Γ.map.lab (Γ.map.t0 C[i]) := by
      rw [hM.t0_t2]; exact (Γ.map_valid.1.2.1 (Γ.map.t0 C[i])).2
    exact ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1), List.getElem_mem _,
      hlab_eq.symm.trans (hlab2.symm.trans (h ▸ hlab))⟩

/-- If every vertex of cycle `C₁` lies in the strict interior of `C₂`, then every flag on the outer
side of `C₂` also lies on the outer side of `C₁`. -/
theorem PlaneGraph.sameFaceSide_mono (Γ : PlaneGraph) {C₁ C₂ : List (Fin Γ.map.F)}
    (hC₁ : Γ.IsRealCycle C₁) (hC₂ : Γ.IsRealCycle C₂)
    (hin : ∀ v, Γ.OnCycleVert C₁ v → Γ.InStrictInner C₂ v)
    {z : Fin Γ.map.F} (hside : Γ.map.toMap.SameFaceSide C₂ Γ.outerFace z) :
    Γ.map.toMap.SameFaceSide C₁ Γ.outerFace z := by
  have hwalk : ∀ a b : Fin Γ.map.F,
      Γ.map.toMap.SameFaceSide C₂ a b →
      Γ.map.toMap.SameFaceSide C₂ Γ.outerFace a →
      Γ.map.toMap.SameFaceSide C₁ a b := by
    intro a b hab
    induction hab with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm x y hxy ih =>
      intro hy
      exact (ih (Relation.EqvGen.trans _ _ _ hy hxy.symm)).symm
    | trans x y w hxy hyw ih1 ih2 =>
      intro hx
      exact Relation.EqvGen.trans _ _ _ (ih1 hx) (ih2 (Relation.EqvGen.trans _ _ _ hx hxy))
    | rel x y hxy =>
      intro hx
      rcases hxy with hf | ⟨rfl, _⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl hf)
      · refine Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun hon1 => ?_⟩)
        rcases hon1 with ⟨c, hc, hse⟩
        have hreal_c : Γ.map.real c = true := hC₁.2 c hc
        have hreal_x : Γ.map.real x = true := by
          have hM := Γ.map_valid.1.1
          rcases (Γ.map.toMap.sameEdge_iff hM).mp hse with h | h | h | h
          · rw [h]; exact hreal_c
          · rw [h, (Γ.map_valid.2.1 c).1]; exact hreal_c
          · rw [h, (Γ.map_valid.2.1 c).2]; exact hreal_c
          · rw [h, (Γ.map_valid.2.1 (Γ.map.t2 c)).1, (Γ.map_valid.2.1 c).2]; exact hreal_c
        obtain ⟨u, hlab_x⟩ := Option.ne_none_iff_exists'.mp (Γ.map_valid.2.2.1 x hreal_x).1
        have hu1 : Γ.OnCycleVert C₁ u := Γ.onCycleVert_of_onCycle hC₁.1 ⟨c, hc, hse⟩ hlab_x
        exact Γ.inStrictInner_forall hC₂.1 (hin u hu1) hlab_x hx
  exact hwalk Γ.outerFace z hside (Relation.EqvGen.refl _)

/-- If every vertex of `C₁` lies in `InStrictInner C₂`, then the entire closed inner face of `C₁`
lies in `InStrictInner C₂`. -/
theorem PlaneGraph.inStrictInner_of_inClosedInner (Γ : PlaneGraph) {C₁ C₂ : List (Fin Γ.map.F)}
    (hC₁ : Γ.IsRealCycle C₁) (hC₂ : Γ.IsRealCycle C₂)
    (hin : ∀ v, Γ.OnCycleVert C₁ v → Γ.InStrictInner C₂ v)
    {v : ℕ} (hv : Γ.InClosedInner C₁ v) : Γ.InStrictInner C₂ v := by
  rcases hv with hon1 | hstr1
  · exact hin v hon1
  · rcases hstr1 with ⟨hv_node, hnot1, x, hlab_x, hside1⟩
    have hnot2 : ¬ Γ.OnCycleVert C₂ v := by
      rintro ⟨c, hc, hlab_c⟩
      have hcov := (Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hC₂.1).2.2 c hc Γ.outerFace
      rcases hcov with hside_c | hside_t2
      · have h1 := Γ.sameFaceSide_mono hC₁ hC₂ hin hside_c
        exact Γ.inStrictInner_forall hC₁.1 ⟨hv_node, hnot1, x, hlab_x, hside1⟩ hlab_c h1
      · have h1 := Γ.sameFaceSide_mono hC₁ hC₂ hin hside_t2
        have hlab_t2 : Γ.map.lab (Γ.map.t2 c) = some v :=
          (Γ.map_valid.1.2.1 c).2.trans hlab_c
        exact Γ.inStrictInner_forall hC₁.1 ⟨hv_node, hnot1, x, hlab_x, hside1⟩ hlab_t2 h1
    refine ⟨hv_node, hnot2, x, hlab_x, fun hside2 => hside1 (Γ.sameFaceSide_mono hC₁ hC₂ hin hside2)⟩

/-- In a sequence of concentric cycles `C 0, …, C s`, for every `i < j`, the closed inner face of
`C i` is contained in the strict interior face of `C j`. -/
theorem PlaneGraph.IsConcentric.inStrictInner_lt {Γ : PlaneGraph} {s : ℕ}
    {C : Fin (s + 1) → List (Fin Γ.map.F)} (hconc : Γ.IsConcentric s C)
    {i j : ℕ} (hij : i < j) (hj : j ≤ s) {v : ℕ}
    (hv : Γ.InClosedInner (C ⟨i, by omega⟩) v) :
    Γ.InStrictInner (C ⟨j, by omega⟩) v := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hij' : i = j
    · subst hij'
      exact Γ.inStrictInner_of_inClosedInner (hconc.1 ⟨i, by omega⟩) (hconc.1 ⟨i + 1, by omega⟩)
        (hconc.2.2 i (by omega)) hv
    · have hprev : Γ.InStrictInner (C ⟨j, by omega⟩) v := ih (by omega) (by omega) hv
      exact Γ.inStrictInner_of_inClosedInner (hconc.1 ⟨j, by omega⟩) (hconc.1 ⟨j + 1, by omega⟩)
        (hconc.2.2 j (by omega)) (Or.inr hprev)

end

/-! ## Restricting a `PlaneGraph` to the closed inner face of a real cycle -/

section RestrictToCycle

/-- Extended form of `PlaneGraph.restrictToCycle` that also exposes `Γ'.BoundsOuterFace C'`
and exact flag-by-flag label preservation along `C'`. -/
public theorem PlaneGraph.restrictToCycle_full (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.IsRealCycle C) :
    ∃ (Γ' : PlaneGraph) (C' : List (Fin Γ'.map.F)),
      (∀ v, v ∈ Γ'.verts ↔ Γ.InClosedInner C v) ∧
      Γ'.toFinSimpleGraph.IsSubgraph Γ.toFinSimpleGraph ∧
      (∀ u v, Γ.adj.Adj u v → (Γ.InStrictInner C u ∨ Γ.InStrictInner C v) → Γ'.adj.Adj u v) ∧
      (∀ v, Γ'.OnOuterFace v ↔ Γ.OnCycleVert C v) ∧
      Γ'.IsRealCycle C' ∧
      (∀ v, Γ'.OnCycleVert C' v ↔ Γ.OnCycleVert C v) ∧
      (∀ v, Γ'.InStrictInner C' v ↔ Γ.InStrictInner C v) ∧
      (∀ v, Γ'.InClosedInner C' v ↔ Γ.InClosedInner C v) ∧
      (∀ D : List (Fin Γ.map.F), Γ.IsRealCycle D →
        (∀ v, Γ.OnCycleVert D v → Γ.InStrictInner C v) →
        ∃ D' : List (Fin Γ'.map.F),
          Γ'.IsRealCycle D' ∧
          (∀ v, Γ'.OnCycleVert D' v ↔ Γ.OnCycleVert D v) ∧
          (∀ v, Γ'.InStrictInner D' v ↔ Γ.InStrictInner D v) ∧
          (∀ v, Γ'.InClosedInner D' v ↔ Γ.InClosedInner D v)) ∧
      Γ'.BoundsOuterFace C' ∧
      ∃ hlen : C'.length = C.length,
        ∀ (i : ℕ) (hi : i < C.length),
          Γ'.map.lab (C'[i]'(hlen.symm ▸ hi)) = Γ.map.lab (C[i]'hi) := by
  classical
  let M := Γ.map.toMap
  have hM : M.IsClosed := Γ.map_valid.1.1
  let keep : Fin Γ.map.F → Prop := fun z =>
    M.OnCycle C z ∨ ¬ M.SameFaceSide C Γ.outerFace z
  have hkeep_se : ∀ a b, M.SameEdge a b → (keep a ↔ keep b) := by
    intro a b hab
    have hon : M.OnCycle C a ↔ M.OnCycle C b := by
      constructor
      · rintro ⟨c, hc, hca⟩; exact ⟨c, hc, hca.trans hab⟩
      · rintro ⟨c, hc, hcb⟩; exact ⟨c, hc, hcb.trans hab.symm⟩
    by_cases ha : M.OnCycle C a
    · simp only [keep, ha, hon.mp ha, true_or]
    · have hb : ¬ M.OnCycle C b := fun h => ha (hon.mpr h)
      have hside : M.SameFaceSide C a b := by
        rcases (M.sameEdge_iff hM).mp hab with rfl | rfl | rfl | rfl
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, ha⟩)
        · exact Relation.EqvGen.trans _ (M.t2 a) _
            (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, ha⟩))
            (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
      simp only [keep, ha, hb, false_or]
      exact ⟨fun h h' => h (Relation.EqvGen.trans _ _ _ h' hside.symm),
        fun h h' => h (Relation.EqvGen.trans _ _ _ h' hside)⟩
  have hkeep_ne : ∃ z, keep z :=
    ⟨C[0]'hC.1.1, Or.inl ⟨C[0]'hC.1.1, List.getElem_mem hC.1.1, M.sameEdge_refl _⟩⟩
  -- Every kept flag reaches `C[0]` by a walk in `M.graph` using only kept edges.
  have hreach_C0 : ∀ a : Fin Γ.map.F, keep a →
      ∃ w : M.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep (C[0]'hC.1.1)),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin Γ.map.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
    -- Helper: walk along `C` from `C[C.length - k]` to `C[0]` (for `1 ≤ k ≤ C.length`).
    have hC_walk : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ C.length),
        ∃ w : M.graph.Walk (Quot.mk M.vStep (C[C.length - k]'(by omega)))
          (Quot.mk M.vStep (C[0]'hC.1.1)),
          ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin Γ.map.F, keep z ∧
            ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
             (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
      intro k
      induction k with
      | zero => intro hk1 _; omega
      | succ k ih =>
        intro _ hk2
        let idx := C.length - (k + 1)
        have hidx : idx < C.length := by omega
        have hstep_sv : M.SameVertex (M.t0 (C[idx]'hidx))
            (C[(idx + 1) % C.length]'(Nat.mod_lt _ hC.1.1)) := hC.1.2.2.2 ⟨idx, hidx⟩
        have hkeep_c : keep (C[idx]'hidx) :=
          Or.inl ⟨C[idx]'hidx, List.getElem_mem hidx, M.sameEdge_refl _⟩
        have hne_v : Quot.mk M.vStep (C[idx]'hidx) ≠ Quot.mk M.vStep (M.t0 (C[idx]'hidx)) := by
          intro heq
          have hne_lab := (Γ.map_valid.2.2.1 (C[idx]'hidx) (hC.2 _ (List.getElem_mem hidx))).2.2
          exact hne_lab (NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 heq)
        have hadj : M.graph.Adj (Quot.mk M.vStep (C[idx]'hidx))
            (Quot.mk M.vStep (C[(idx + 1) % C.length]'(Nat.mod_lt _ hC.1.1))) := by
          refine ⟨fun h => hne_v (h.trans hstep_sv.symm), C[idx]'hidx, Or.inl ⟨rfl, hstep_sv⟩⟩
        by_cases hk0 : k = 0
        · have hmod0 : (idx + 1) % C.length = 0 := by
            have : idx + 1 = C.length := by omega
            rw [this, Nat.mod_self]
          have hstep0 : Quot.mk M.vStep (M.t0 (C[idx]'hidx)) = Quot.mk M.vStep (C[0]'hC.1.1) := by
            simpa [Map.SameVertex, hmod0] using hstep_sv
          have hadj0 : M.graph.Adj (Quot.mk M.vStep (C[idx]'hidx)) (Quot.mk M.vStep (C[0]'hC.1.1)) := by
            simpa [hmod0] using hadj
          refine ⟨SimpleGraph.Walk.cons hadj0 SimpleGraph.Walk.nil, fun u v huv => ?_⟩
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton,
            Sym2.eq_iff] at huv
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨C[idx]'hidx, hkeep_c, Or.inl ⟨rfl, hstep0⟩⟩
          · exact ⟨C[idx]'hidx, hkeep_c, Or.inr ⟨rfl, hstep0⟩⟩
        · obtain ⟨w_rest, hw_rest⟩ := ih (by omega) (by omega)
          have hmod : (idx + 1) % C.length = C.length - k := by
            have hlt : idx + 1 < C.length := by omega
            rw [Nat.mod_eq_of_lt hlt]; omega
          have hstep' : Quot.mk M.vStep (M.t0 (C[idx]'hidx)) =
              Quot.mk M.vStep (C[C.length - k]'(by omega)) := by
            simpa [Map.SameVertex, hmod] using hstep_sv
          have hadj' : M.graph.Adj (Quot.mk M.vStep (C[idx]'hidx))
              (Quot.mk M.vStep (C[C.length - k]'(by omega))) := by
            simpa [hmod] using hadj
          refine ⟨SimpleGraph.Walk.cons hadj' w_rest, fun u v huv => ?_⟩
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at huv
          rcases huv with heq | htail
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨C[idx]'hidx, hkeep_c, Or.inl ⟨rfl, hstep'⟩⟩
            · exact ⟨C[idx]'hidx, hkeep_c, Or.inr ⟨rfl, hstep'⟩⟩
          · exact hw_rest u v htail
    have hC_any : ∀ c ∈ C,
        ∃ w : M.graph.Walk (Quot.mk M.vStep c) (Quot.mk M.vStep (C[0]'hC.1.1)),
          ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin Γ.map.F, keep z ∧
            ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
             (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
      intro c hc
      rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      have hget : C[C.length - (C.length - i)]'(by omega) = C[i]'hi := by congr 1; omega
      have := hC_walk (C.length - i) (by omega) (by omega)
      exact hget ▸ this
    intro a ha
    by_cases haC : ∃ c ∈ C, M.SameVertex c a
    · rcases haC with ⟨c, hc, hsv⟩
      obtain ⟨w, hw⟩ := hC_any c hc
      have hq : Quot.mk M.vStep c = Quot.mk M.vStep a := hsv
      rw [← hq]
      exact ⟨w, hw⟩
    · push Not at haC
      have ha_not_on : ¬ M.OnCycle C a := by
        rintro ⟨c, hc, hse⟩
        rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
        rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
        · exact haC C[i] (List.getElem_mem hi) (by rw [h]; exact M.sameVertex_refl _)
        · exact haC (C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1.1)) (List.getElem_mem _)
            ((hC.1.2.2.2 ⟨i, hi⟩).symm.trans (by rw [h]; exact M.sameVertex_refl _))
        · exact haC C[i] (List.getElem_mem hi) ((M.sameVertex_t2 _).trans (by rw [h]))
        · have ht02 : M.SameVertex (M.t0 C[i]) (M.t0 (M.t2 C[i])) := by
            rw [hM.t0_t2]; exact M.sameVertex_t2 _
          exact haC (C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1.1)) (List.getElem_mem _)
            ((hC.1.2.2.2 ⟨i, hi⟩).symm.trans (ht02.trans (by rw [h])))
      have ha_in : ¬ M.SameFaceSide C Γ.outerFace a := ha.resolve_left ha_not_on
      -- Take any walk in `M.graph` from `a` to `C[0]` (exists since `M` is connected).
      have hreach_all : ∀ x y : Fin Γ.map.F,
          Nonempty (M.graph.Walk (Quot.mk M.vStep x) (Quot.mk M.vStep y)) := by
        intro x y
        induction hM.connected x y with
        | refl _ => exact ⟨SimpleGraph.Walk.nil⟩
        | symm _ _ _ ih => obtain ⟨w⟩ := ih; exact ⟨w.reverse⟩
        | trans _ _ _ _ _ ih1 ih2 => obtain ⟨w1⟩ := ih1; obtain ⟨w2⟩ := ih2; exact ⟨w1.append w2⟩
        | rel u v huv =>
          rcases huv with rfl | rfl | rfl
          · by_cases hsame : Quot.mk M.vStep u = Quot.mk M.vStep (M.t0 u)
            · rw [hsame]; exact ⟨SimpleGraph.Walk.nil⟩
            · exact ⟨SimpleGraph.Walk.cons ⟨hsame, u, Or.inl ⟨rfl, rfl⟩⟩ SimpleGraph.Walk.nil⟩
          · rw [M.sameVertex_t1 u]; exact ⟨SimpleGraph.Walk.nil⟩
          · rw [M.sameVertex_t2 u]; exact ⟨SimpleGraph.Walk.nil⟩
      obtain ⟨w0⟩ := hreach_all a (C[0]'hC.1.1)
      -- Induct on `w0`: stop at the first vertex on `C`; every step before it stays in `¬ SameFaceSide`.
      have hpref : ∀ {u v : Quot M.vStep} (w : M.graph.Walk u v),
          v = Quot.mk M.vStep (C[0]'hC.1.1) →
          ∀ (fa : Fin Γ.map.F), Quot.mk M.vStep fa = u →
          (∀ c ∈ C, ¬ M.SameVertex c fa) → ¬ M.SameFaceSide C Γ.outerFace fa →
          ∃ w' : M.graph.Walk u v,
            ∀ p q, s(p, q) ∈ w'.edges → ∃ z : Fin Γ.map.F, keep z ∧
              ((Quot.mk M.vStep z = p ∧ Quot.mk M.vStep (M.t0 z) = q) ∨
               (Quot.mk M.vStep z = q ∧ Quot.mk M.vStep (M.t0 z) = p)) := by
        intro u v w
        induction w with
        | nil =>
          intro hv fa hfa hnot _
          exact absurd (hv.symm.trans hfa.symm) (hnot (C[0]'hC.1.1) (List.getElem_mem hC.1.1))
        | @cons p q r hpq rest ih =>
          intro hr fa hfa hnot hside
          obtain ⟨_, z, hz1, hz2⟩ := (hM.graph_adj_iff).mp hpq
          have hfa_z : M.SameFaceSide C fa z :=
            Map.sameFaceSide_of_sameVertex_not_on_cycle hM hC.1 hnot (hfa.trans hz1.symm)
          have hz_in : ¬ M.SameFaceSide C Γ.outerFace z := fun h =>
            hside (Relation.EqvGen.trans _ _ _ h hfa_z.symm)
          have hz_keep : keep z := Or.inr hz_in
          by_cases hqC : ∃ c ∈ C, Quot.mk M.vStep c = q
          · rcases hqC with ⟨c, hc, rfl⟩
            obtain ⟨wc, hwc⟩ := hC_any c hc
            subst hr
            refine ⟨SimpleGraph.Walk.cons hpq wc, fun x y hxy => ?_⟩
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hxy
            rcases hxy with heq | htail
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨z, hz_keep, Or.inl ⟨hz1, hz2⟩⟩
              · exact ⟨z, hz_keep, Or.inr ⟨hz1, hz2⟩⟩
            · exact hwc x y htail
          · push Not at hqC
            have hstep : M.SameFaceSide C z (M.t0 z) :=
              Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
            have ht0_in : ¬ M.SameFaceSide C Γ.outerFace (M.t0 z) := fun h =>
              hz_in (Relation.EqvGen.trans _ _ _ h hstep.symm)
            obtain ⟨wr, hwr⟩ := ih hr (M.t0 z) hz2 (fun c hc h => hqC c hc (h.trans hz2)) ht0_in
            refine ⟨SimpleGraph.Walk.cons hpq wr, fun x y hxy => ?_⟩
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hxy
            rcases hxy with heq | htail
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨z, hz_keep, Or.inl ⟨hz1, hz2⟩⟩
              · exact ⟨z, hz_keep, Or.inr ⟨hz1, hz2⟩⟩
            · exact hwr x y htail
      exact hpref w0 rfl a rfl haC ha_in
  have hkeep_conn : ∀ a b : Fin Γ.map.F, keep a → keep b →
      ∃ w : M.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin Γ.map.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
    intro a b ha hb
    obtain ⟨wa, hwa⟩ := hreach_C0 a ha
    obtain ⟨wb, hwb⟩ := hreach_C0 b hb
    refine ⟨wa.append wb.reverse, fun u v huv => ?_⟩
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at huv
    rcases huv with h1 | h2
    · exact hwa u v h1
    · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h2
      exact hwb u v h2
  -- Peel `Γ.map.toNodeMap` down to `keep`.
  obtain ⟨M', e, hM'_val, hM'_χ, hlab, ht0, ht2, hsv, hse, hface⟩ :=
    NodeMap.peelToConnectedSubgraph Γ.map_valid.1 Γ.map_sphere hkeep_se hkeep_ne hkeep_conn
  -- Helper rewrites for `e.symm`.
  have hlab_symm : ∀ z' : Fin M'.F, M'.lab z' = Γ.map.lab (e.symm z').1 := fun z' => by
    have := hlab (e.symm z'); simpa using this
  have ht0_symm : ∀ z' : Fin M'.F, (e.symm (M'.t0 z')).1 = M.t0 (e.symm z').1 := fun z' => by
    have := ht0 (e.symm z'); simpa using this
  have ht2_symm : ∀ z' : Fin M'.F, (e.symm (M'.t2 z')).1 = M.t2 (e.symm z').1 := fun z' => by
    have := ht2 (e.symm z'); simpa using this
  have hsv_symm : ∀ a b : Fin M'.F, M'.SameVertex a b ↔ M.SameVertex (e.symm a).1 (e.symm b).1 :=
    fun a b => by simpa using hsv (e.symm a) (e.symm b)
  have hse_symm : ∀ a b : Fin M'.F, M'.SameEdge a b ↔ M.SameEdge (e.symm a).1 (e.symm b).1 :=
    fun a b => by simpa using hse (e.symm a) (e.symm b)
  -- Build the `BaseMap` on `M'`.
  let map' : BaseMap :=
    { toNodeMap := M'
      real := fun z' => Γ.map.real (e.symm z').1 }
  have hmap'_val : map'.IsValid := by
    refine ⟨hM'_val, fun z' => ⟨?_, ?_⟩, fun z' hz' => ?_, fun a b ha hb hpair => ?_⟩
    · simp only [map', ht0_symm z']; exact (Γ.map_valid.2.1 _).1
    · simp only [map', ht2_symm z']; exact (Γ.map_valid.2.1 _).2
    · have hreal := Γ.map_valid.2.2.1 (e.symm z').1 hz'
      refine ⟨?_, ?_, ?_⟩
      · simpa only [map', hlab_symm z'] using hreal.1
      · simpa only [map', hlab_symm (M'.t0 z'), ht0_symm z'] using hreal.2.1
      · simpa only [map', hlab_symm z', hlab_symm (M'.t0 z'), ht0_symm z'] using hreal.2.2
    · refine (hse_symm a b).mpr (Γ.map_valid.2.2.2 (e.symm a).1 (e.symm b).1 ha hb ?_)
      simpa only [map', hlab_symm, ht0_symm] using hpair
  -- Pick `outerFace'` on the outer side of `C[0]`.
  let c₀ : Fin Γ.map.F := C[0]'hC.1.1
  have hc₀_on : M.OnCycle C c₀ := ⟨c₀, List.getElem_mem hC.1.1, M.sameEdge_refl _⟩
  have hcov₀ := (Map.cycle_two_sides hM Γ.map_sphere hC.1).2.2 c₀ (List.getElem_mem hC.1.1) Γ.outerFace
  let f₀ : Fin Γ.map.F := if M.SameFaceSide C Γ.outerFace c₀ then c₀ else M.t2 c₀
  have hf₀_on : M.OnCycle C f₀ := by
    dsimp only [f₀]; split_ifs
    · exact hc₀_on
    · exact ⟨c₀, List.getElem_mem hC.1.1, M.sameEdge_t2 c₀⟩
  have hf₀_outer : M.SameFaceSide C Γ.outerFace f₀ := by
    dsimp only [f₀]; split_ifs with h
    · exact h
    · exact hcov₀.resolve_left h
  let outerFace' : Fin map'.F := e ⟨f₀, Or.inl hf₀_on⟩
  let Γ' : PlaneGraph :=
    { map := map'
      outerFace := outerFace'
      map_valid := hmap'_val
      map_sphere := hM'_χ }
  -- Lift `C` to `C'` in `Γ'`.
  let C' : List (Fin Γ'.map.F) := C.attach.map fun ⟨c, hc⟩ => e ⟨c, Or.inl ⟨c, hc, M.sameEdge_refl c⟩⟩
  have hC'_len : C'.length = C.length := by simp [C']
  have hC'_get : ∀ (i : ℕ) (hi : i < C.length),
      (e.symm (C'[i]'(by rw [hC'_len]; exact hi))).1 = C[i] := by
    intro i hi; simp [C']
  have hC'_cyc : Γ'.map.toMap.IsCycle C' := by
    refine ⟨by rw [hC'_len]; exact hC.1.1, ?_, ?_, ?_⟩
    · intro i j hij hsame
      rw [hsv_symm] at hsame
      have hi' : i.1 < C.length := by omega
      have hj' : j.1 < C.length := by omega
      change M.SameVertex (e.symm (C'[i.1]'i.2)).1 (e.symm (C'[j.1]'j.2)).1 at hsame
      rw [hC'_get i.1 hi', hC'_get j.1 hj'] at hsame
      exact hC.1.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) hsame
    · intro i j hij hsame
      rw [hse_symm] at hsame
      have hi' : i.1 < C.length := by omega
      have hj' : j.1 < C.length := by omega
      change M.SameEdge (e.symm (C'[i.1]'i.2)).1 (e.symm (C'[j.1]'j.2)).1 at hsame
      rw [hC'_get i.1 hi', hC'_get j.1 hj'] at hsame
      exact hC.1.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) hsame
    · intro i
      have hi' : i.1 < C.length := by omega
      have hmod_lt : (i.1 + 1) % C.length < C.length := Nat.mod_lt _ hC.1.1
      rw [hsv_symm, ht0_symm]
      change M.SameVertex (M.t0 (e.symm (C'[i.1]'i.2)).1)
        (e.symm (C'[(i.1 + 1) % C'.length]'(Nat.mod_lt _ (Fin.pos i)))).1
      rw [hC'_get i.1 hi']
      have hget : (e.symm (C'[(i.1 + 1) % C'.length]'(Nat.mod_lt _ (Fin.pos i)))).1 =
          C[(i.1 + 1) % C.length]'hmod_lt := by
        simpa only [hC'_len] using hC'_get ((i.1 + 1) % C.length) hmod_lt
      rw [hget]
      exact hC.1.2.2.2 ⟨i.1, hi'⟩
  have hOnCycle_C'_iff : ∀ z' : Fin Γ'.map.F,
      Γ'.map.toMap.OnCycle C' z' ↔ M.OnCycle C (e.symm z').1 := by
    intro z'
    constructor
    · rintro ⟨c', hc', hse'⟩
      rcases List.mem_iff_getElem.mp hc' with ⟨i, hi, rfl⟩
      rw [hse_symm, hC'_get i (by omega)] at hse'
      exact ⟨C[i]'(by omega), List.getElem_mem _, hse'⟩
    · rintro ⟨c, hc, hse'⟩
      rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      refine ⟨C'[i]'(by rw [hC'_len]; exact hi), List.getElem_mem _, ?_⟩
      rw [hse_symm, hC'_get i hi]; exact hse'
  -- Key face-preservation fact: every flag `z'` with `¬ outerSide z'` has its entire `M`-face kept & untouched!
  let outerSide : Fin Γ'.map.F → Prop := fun z' => M.SameFaceSide C Γ.outerFace (e.symm z').1
  have hinner_face_untouched : ∀ z' : Fin Γ'.map.F, ¬ outerSide z' →
      ∀ w' : Fin Γ'.map.F, Γ'.map.toMap.SameFace z' w' ↔ M.SameFace (e.symm z').1 (e.symm w').1 := by
    intro z' hno w'
    have hall : ∀ w : Fin Γ.map.F, M.SameFace (e.symm z').1 w → keep w := fun w hfw => by
      right; intro hside
      have hsf_side : M.SameFaceSide C (e.symm z').1 w :=
        (Map.sameFace_iff_eqvGen.mp hfw).mono fun _ _ hf => Or.inl hf
      exact hno (Relation.EqvGen.trans _ _ _ hside hsf_side.symm)
    have hsf := (hface (e.symm z') hall).2.2.1 (e.symm w')
    simpa using hsf
  -- `outerSide` is invariant under `Γ'.map.toMap.faceStepOff (OnCycle C')`!
  have houterSide_inv : ∀ a b : Fin Γ'.map.F,
      Γ'.map.toMap.faceStepOff (Γ'.map.toMap.OnCycle C') a b →
      (outerSide a ↔ outerSide b) := by
    intro a b hab
    rcases hab with hf | ⟨rfl, hnotC'⟩
    · have hsf' : Γ'.map.toMap.SameFace a b := Quot.sound hf
      constructor
      · intro ha; by_contra hb
        have hsfM := (hinner_face_untouched b hb a).mp hsf'.symm
        have hsf_side : M.SameFaceSide C (e.symm b).1 (e.symm a).1 :=
          (Map.sameFace_iff_eqvGen.mp hsfM).mono fun _ _ h => Or.inl h
        exact hb (Relation.EqvGen.trans _ _ _ ha hsf_side.symm)
      · intro hb; by_contra ha
        have hsfM := (hinner_face_untouched a ha b).mp hsf'
        have hsf_side : M.SameFaceSide C (e.symm a).1 (e.symm b).1 :=
          (Map.sameFace_iff_eqvGen.mp hsfM).mono fun _ _ h => Or.inl h
        exact ha (Relation.EqvGen.trans _ _ _ hb hsf_side.symm)
    · have hnotC : ¬ M.OnCycle C (e.symm a).1 := fun h => hnotC' ((hOnCycle_C'_iff a).mpr h)
      have hstep : M.SameFaceSide C (e.symm a).1 (e.symm (Γ'.map.t2 a)).1 := by
        rw [ht2_symm]; exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnotC⟩)
      exact ⟨fun ha => Relation.EqvGen.trans _ _ _ ha hstep,
        fun hb => Relation.EqvGen.trans _ _ _ hb hstep.symm⟩
  have houterSide_of_sameFaceSide : ∀ a b : Fin Γ'.map.F,
      Γ'.map.toMap.SameFaceSide C' a b → (outerSide a ↔ outerSide b) := by
    intro a b h
    induction h with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel _ _ hr => exact houterSide_inv _ _ hr
  have houterSide_outerFace' : outerSide Γ'.outerFace := by
    dsimp only [outerSide, Γ', outerFace']; simpa using hf₀_outer
  have houterSide_onCycle : ∀ z' : Fin Γ'.map.F, outerSide z' → Γ'.map.toMap.OnCycle C' z' := by
    intro z' hoz
    exact (hOnCycle_C'_iff z').mpr ((e.symm z').2.resolve_right (fun hn => hn hoz))
  have houterSide_iff_sameFace : ∀ z' : Fin Γ'.map.F,
      outerSide z' ↔ Γ'.map.toMap.SameFace Γ'.outerFace z' := by
    intro z'
    constructor
    · intro hoz
      -- First show `Γ'.map.toMap.SameFaceSide C' Γ'.outerFace z'`.
      let c₀' : Fin Γ'.map.F := C'[0]'(by rw [hC'_len]; exact hC.1.1)
      have hc₀'_mem : c₀' ∈ C' := List.getElem_mem _
      have hc₀'_val : (e.symm c₀').1 = c₀ := hC'_get 0 hC.1.1
      have hside_z : Γ'.map.toMap.SameFaceSide C' Γ'.outerFace z' := by
        have hcov' := (Map.cycle_two_sides hM'_val.1 hM'_χ hC'_cyc).2.2 c₀' hc₀'_mem z'
        have hsep₀ := (Map.cycle_two_sides hM Γ.map_sphere hC.1).2.1 c₀ (List.getElem_mem hC.1.1)
        by_cases hco : outerSide c₀'
        · have hf0_eq : Γ'.outerFace = c₀' := by
            apply e.symm.injective; apply Subtype.ext
            have hco' : M.SameFaceSide C Γ.outerFace c₀ := by simpa [outerSide, hc₀'_val] using hco
            have h1 : (e.symm Γ'.outerFace).1 = f₀ := by simp [Γ', outerFace']
            rw [h1, hc₀'_val]; simp [f₀, hco']
          have hnot_t2 : ¬ outerSide (Γ'.map.t2 c₀') := by
            intro ht2
            have hco' : M.SameFaceSide C Γ.outerFace c₀ := by simpa [outerSide, hc₀'_val] using hco
            have ht2' : M.SameFaceSide C Γ.outerFace (M.t2 c₀) := by
              change M.SameFaceSide C Γ.outerFace (e.symm (Γ'.map.t2 c₀')).1 at ht2
              rwa [ht2_symm, hc₀'_val] at ht2
            exact hsep₀ (Relation.EqvGen.trans _ _ _ hco'.symm ht2')
          rcases hcov' with h1 | h2
          · exact hf0_eq ▸ h1.symm
          · exact absurd ((houterSide_of_sameFaceSide _ _ h2).mp hoz) hnot_t2
        · have hf0_eq : Γ'.outerFace = Γ'.map.t2 c₀' := by
            apply e.symm.injective; apply Subtype.ext
            have hco' : ¬ M.SameFaceSide C Γ.outerFace c₀ := by simpa [outerSide, hc₀'_val] using hco
            have h1 : (e.symm Γ'.outerFace).1 = f₀ := by simp [Γ', outerFace']
            rw [h1, ht2_symm, hc₀'_val]; simp [f₀, hco']
          rcases hcov' with h1 | h2
          · exact absurd ((houterSide_of_sameFaceSide _ _ h1).mp hoz) hco
          · exact hf0_eq ▸ h2.symm
      -- Every node along a `faceStepOff (OnCycle C')` chain from `outerFace'` has `outerSide`,
      -- hence `OnCycle C'`, so only `fStep` transitions occur.
      have hwalk_sf : ∀ a b : Fin Γ'.map.F,
          Γ'.map.toMap.SameFaceSide C' a b → outerSide a → Γ'.map.toMap.SameFace a b := by
        intro a b hab
        induction hab with
        | refl _ => intro _; exact Map.sameFace_refl _ _
        | symm x y hxy ih =>
          intro hy; exact (ih ((houterSide_of_sameFaceSide _ _ hxy.symm).mp hy)).symm
        | trans x y w hxy hyw ih1 ih2 =>
          intro hx
          exact (ih1 hx).trans (ih2 ((houterSide_of_sameFaceSide _ _ hxy).mp hx))
        | rel x y hxy =>
          intro hx
          rcases hxy with hf | ⟨_, hnotC'⟩
          · exact Quot.sound hf
          · exact absurd (houterSide_onCycle x hx) hnotC'
      exact hwalk_sf Γ'.outerFace z' hside_z houterSide_outerFace'
    · intro hsf
      exact (houterSide_of_sameFaceSide Γ'.outerFace z'
        ((Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ hf => Or.inl hf)).mp houterSide_outerFace'
  -- Prove `C'` properties in `Γ'`.
  have hC'_real : Γ'.IsRealCycle C' := by
    refine ⟨hC'_cyc, fun c' hc' => ?_⟩
    rcases List.mem_iff_getElem.mp hc' with ⟨i, hi, rfl⟩
    dsimp only [Γ', map']
    rw [hC'_get i (by omega)]
    exact hC.2 _ (List.getElem_mem _)
  have hOnVert_C' : ∀ v, Γ'.OnCycleVert C' v ↔ Γ.OnCycleVert C v := by
    intro v
    constructor
    · rintro ⟨c', hc', hlab'⟩
      rcases List.mem_iff_getElem.mp hc' with ⟨i, hi, rfl⟩
      refine ⟨C[i]'(by omega), List.getElem_mem _, ?_⟩
      rw [← hC'_get i (by omega)]; exact (hlab_symm _).symm.trans hlab'
    · rintro ⟨c, hc, hlabc⟩
      rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      refine ⟨C'[i]'(by rw [hC'_len]; exact hi), List.getElem_mem _, ?_⟩
      rw [hlab_symm, hC'_get i hi]; exact hlabc
  have hC'_side_iff : ∀ z' : Fin Γ'.map.F,
      Γ'.map.toMap.SameFaceSide C' Γ'.outerFace z' ↔ outerSide z' := fun z' =>
    ⟨fun h => (houterSide_of_sameFaceSide Γ'.outerFace z' h).mp houterSide_outerFace',
     fun h => (Map.sameFace_iff_eqvGen.mp ((houterSide_iff_sameFace z').mp h)).mono
       fun _ _ hf => Or.inl hf⟩
  have hStrict_C' : ∀ v, Γ'.InStrictInner C' v ↔ Γ.InStrictInner C v := by
    intro v
    constructor
    · rintro ⟨_, hnotC', z', hlab', hside'⟩
      refine ⟨⟨(e.symm z').1, (hlab_symm z').symm.trans hlab'⟩,
        fun h => hnotC' ((hOnVert_C' v).mpr h), (e.symm z').1,
        (hlab_symm z').symm.trans hlab', fun h => hside' ((hC'_side_iff z').mpr h)⟩
    · rintro ⟨_, hnotC, x, hlabx, hnoC⟩
      let z' : Fin Γ'.map.F := e ⟨x, Or.inr hnoC⟩
      have hlab' : Γ'.map.lab z' = some v := (hlab _).trans hlabx
      refine ⟨⟨z', hlab'⟩, fun h => hnotC ((hOnVert_C' v).mp h), z', hlab', fun h => ?_⟩
      exact hnoC (by simpa [z', outerSide] using (hC'_side_iff z').mp h)
  -- Assemble all conclusions of `restrictToCycle_full`.
  refine ⟨Γ', C', ?_, ?_, ?_, ?_, hC'_real, hOnVert_C', hStrict_C',
    fun v => or_congr (hOnVert_C' v) (hStrict_C' v), ?_,
    ⟨hC'_real, fun z' hsf' => houterSide_onCycle z' ((houterSide_iff_sameFace z').mpr hsf')⟩,
    hC'_len, fun i hi => by
      have := hlab_symm (C'[i]'(hC'_len.symm ▸ hi))
      rw [hC'_get i hi] at this
      exact this⟩
  · -- `v ∈ Γ'.verts ↔ Γ.InClosedInner C v`
    intro v
    rw [PlaneGraph.mem_verts_iff]
    constructor
    · rintro ⟨z', hlab'⟩
      have hlabM : Γ.map.lab (e.symm z').1 = some v := (hlab_symm z').symm.trans hlab'
      by_cases hvC : Γ.OnCycleVert C v
      · exact Or.inl hvC
      · right
        refine ⟨⟨(e.symm z').1, hlabM⟩, hvC, (e.symm z').1, hlabM, ?_⟩
        rcases (e.symm z').2 with hon | hno
        · exact absurd (Γ.onCycleVert_of_onCycle hC.1 hon hlabM) hvC
        · exact hno
    · rintro (⟨c, hc, hlabc⟩ | ⟨_, _, x, hlabx, hno⟩)
      · refine ⟨e ⟨c, Or.inl ⟨c, hc, M.sameEdge_refl c⟩⟩, ?_⟩
        exact (hlab ⟨c, _⟩).trans hlabc
      · refine ⟨e ⟨x, Or.inr hno⟩, ?_⟩
        exact (hlab ⟨x, _⟩).trans hlabx
  · -- `Γ'.toFinSimpleGraph.IsSubgraph Γ.toFinSimpleGraph`
    refine ⟨fun v hv => ?_, fun u v ⟨z', hreal', hu', hv'⟩ => ?_⟩
    · rcases (PlaneGraph.mem_verts_iff Γ' v).mp hv with ⟨z', hlab'⟩
      exact (PlaneGraph.mem_verts_iff Γ v).mpr ⟨(e.symm z').1, (hlab_symm z').symm.trans hlab'⟩
    · refine ⟨(e.symm z').1, hreal', (hlab_symm z').symm.trans hu', ?_⟩
      rw [← ht0_symm z']; exact (hlab_symm (M'.t0 z')).symm.trans hv'
  · -- Edges incident to `InStrictInner C` are preserved in `Γ'`.
    intro u v ⟨x, hreal, hxu, hxv⟩ hstr
    have hno : ¬ M.SameFaceSide C Γ.outerFace x := by
      rcases hstr with hu | hv
      · exact Γ.inStrictInner_forall hC.1 hu hxu
      · intro hside
        exact Γ.inStrictInner_forall hC.1 hv hxv
          (Relation.EqvGen.trans _ _ _ hside (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
    refine ⟨e ⟨x, Or.inr hno⟩, ?_, (hlab ⟨x, Or.inr hno⟩).trans hxu, ?_⟩
    · dsimp only [Γ', map']; simp [hreal]
    · change M'.lab (M'.t0 (e ⟨x, Or.inr hno⟩)) = some v
      rw [hlab_symm, ht0_symm]
      simpa using hxv
  · -- `Γ'.OnOuterFace v ↔ Γ.OnCycleVert C v`
    intro v
    constructor
    · rintro ⟨z', hsf', hlab'⟩
      have hoz := (houterSide_iff_sameFace z').mpr hsf'
      have honM := (hOnCycle_C'_iff z').mp (houterSide_onCycle z' hoz)
      exact Γ.onCycleVert_of_onCycle hC.1 honM ((hlab_symm z').symm.trans hlab')
    · rintro ⟨c, hc, hlabc⟩
      have hcov := (Map.cycle_two_sides hM Γ.map_sphere hC.1).2.2 c hc Γ.outerFace
      rcases hcov with h1 | h2
      · let z' : Fin Γ'.map.F := e ⟨c, Or.inl ⟨c, hc, M.sameEdge_refl c⟩⟩
        have hoz : outerSide z' := by dsimp only [outerSide, z']; simpa using h1
        exact ⟨z', (houterSide_iff_sameFace z').mp hoz, (hlab _).trans hlabc⟩
      · let z' : Fin Γ'.map.F := e ⟨M.t2 c, Or.inl ⟨c, hc, M.sameEdge_t2 c⟩⟩
        have hoz : outerSide z' := by dsimp only [outerSide, z']; simpa using h2
        refine ⟨z', (houterSide_iff_sameFace z').mp hoz, (hlab _).trans ?_⟩
        exact (Γ.map_valid.1.2.1 c).2.trans hlabc
  · -- Inner real cycle `D ⊆ InStrictInner C` lifts to `D'` in `Γ'`, preserving `InStrictInner`.
    intro D hD hD_in
    have hD_keep : ∀ d ∈ D, ¬ M.SameFaceSide C Γ.outerFace d := by
      intro d hd
      obtain ⟨u, hlu⟩ := Option.ne_none_iff_exists'.mp (Γ.map_valid.2.2.1 d (hD.2 d hd)).1
      exact Γ.inStrictInner_forall hC.1 (hD_in u ⟨d, hd, hlu⟩) hlu
    let D' : List (Fin Γ'.map.F) := D.attach.map fun ⟨d, hd⟩ => e ⟨d, Or.inr (hD_keep d hd)⟩
    have hD'_len : D'.length = D.length := by simp [D']
    have hD'_get : ∀ (i : ℕ) (hi : i < D.length),
        (e.symm (D'[i]'(by rw [hD'_len]; exact hi))).1 = D[i] := by
      intro i hi; simp [D']
    have hD'_real : Γ'.IsRealCycle D' := by
      refine ⟨⟨by rw [hD'_len]; exact hD.1.1, ?_, ?_, ?_⟩, ?_⟩
      · intro i j hij hsame
        rw [hsv_symm] at hsame
        have hi' : i.1 < D.length := by omega
        have hj' : j.1 < D.length := by omega
        change M.SameVertex (e.symm (D'[i.1]'i.2)).1 (e.symm (D'[j.1]'j.2)).1 at hsame
        rw [hD'_get i.1 hi', hD'_get j.1 hj'] at hsame
        exact hD.1.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) hsame
      · intro i j hij hsame
        rw [hse_symm] at hsame
        have hi' : i.1 < D.length := by omega
        have hj' : j.1 < D.length := by omega
        change M.SameEdge (e.symm (D'[i.1]'i.2)).1 (e.symm (D'[j.1]'j.2)).1 at hsame
        rw [hD'_get i.1 hi', hD'_get j.1 hj'] at hsame
        exact hD.1.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) hsame
      · intro i
        have hi' : i.1 < D.length := by omega
        have hmod_lt : (i.1 + 1) % D.length < D.length := Nat.mod_lt _ hD.1.1
        rw [hsv_symm, ht0_symm]
        change M.SameVertex (M.t0 (e.symm (D'[i.1]'i.2)).1)
          (e.symm (D'[(i.1 + 1) % D'.length]'(Nat.mod_lt _ (Fin.pos i)))).1
        rw [hD'_get i.1 hi']
        have hget : (e.symm (D'[(i.1 + 1) % D'.length]'(Nat.mod_lt _ (Fin.pos i)))).1 =
            D[(i.1 + 1) % D.length]'hmod_lt := by
          simpa only [hD'_len] using hD'_get ((i.1 + 1) % D.length) hmod_lt
        rw [hget]
        exact hD.1.2.2.2 ⟨i.1, hi'⟩
      · intro d' hd'
        rcases List.mem_iff_getElem.mp hd' with ⟨i, hi, rfl⟩
        dsimp only [Γ', map']
        rw [hD'_get i (by omega)]
        exact hD.2 _ (List.getElem_mem _)
    have hOnCycle_D'_iff : ∀ z' : Fin Γ'.map.F,
        Γ'.map.toMap.OnCycle D' z' ↔ M.OnCycle D (e.symm z').1 := by
      intro z'
      constructor
      · rintro ⟨d', hd', hse'⟩
        rcases List.mem_iff_getElem.mp hd' with ⟨i, hi, rfl⟩
        rw [hse_symm, hD'_get i (by omega)] at hse'
        exact ⟨D[i]'(by omega), List.getElem_mem _, hse'⟩
      · rintro ⟨d, hd, hse'⟩
        rcases List.mem_iff_getElem.mp hd with ⟨i, hi, rfl⟩
        refine ⟨D'[i]'(by rw [hD'_len]; exact hi), List.getElem_mem _, ?_⟩
        rw [hse_symm, hD'_get i hi]; exact hse'
    have hOnVert_D' : ∀ v, Γ'.OnCycleVert D' v ↔ Γ.OnCycleVert D v := by
      intro v
      constructor
      · rintro ⟨d', hd', hlab'⟩
        rcases List.mem_iff_getElem.mp hd' with ⟨i, hi, rfl⟩
        refine ⟨D[i]'(by omega), List.getElem_mem _, ?_⟩
        rw [← hD'_get i (by omega)]; exact (hlab_symm _).symm.trans hlab'
      · rintro ⟨d, hd, hlabd⟩
        rcases List.mem_iff_getElem.mp hd with ⟨i, hi, rfl⟩
        refine ⟨D'[i]'(by rw [hD'_len]; exact hi), List.getElem_mem _, ?_⟩
        rw [hlab_symm, hD'_get i hi]; exact hlabd
    -- `SameFaceSide D' Γ'.outerFace z' ↔ SameFaceSide D Γ.outerFace (e.symm z').1`
    have hD_side_iff : ∀ z' : Fin Γ'.map.F,
        Γ'.map.toMap.SameFaceSide D' Γ'.outerFace z' ↔
        M.SameFaceSide D Γ.outerFace (e.symm z').1 := by
      intro z'
      constructor
      · intro hside'
        have hstep : ∀ a b : Fin Γ'.map.F,
            Γ'.map.toMap.faceStepOff (Γ'.map.toMap.OnCycle D') a b →
            M.SameFaceSide D (e.symm a).1 (e.symm b).1 := by
          intro a b hab
          rcases hab with hf | ⟨rfl, hnotD'⟩
          · have hsf' : Γ'.map.toMap.SameFace a b := Quot.sound hf
            by_cases ha : outerSide a
            · have hb : outerSide b :=
                (houterSide_of_sameFaceSide a b (Relation.EqvGen.rel _ _ (Or.inl hf))).mp ha
              exact Relation.EqvGen.trans _ Γ.outerFace _
                (Γ.sameFaceSide_mono hD hC hD_in ha).symm
                (Γ.sameFaceSide_mono hD hC hD_in hb)
            · have hsfM := (hinner_face_untouched a ha b).mp hsf'
              exact (Map.sameFace_iff_eqvGen.mp hsfM).mono fun _ _ h => Or.inl h
          · rw [ht2_symm]
            exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun h => hnotD' ((hOnCycle_D'_iff a).mpr h)⟩)
        have hrel_gen : ∀ a b : Fin Γ'.map.F, Γ'.map.toMap.SameFaceSide D' a b →
            M.SameFaceSide D (e.symm a).1 (e.symm b).1 := by
          intro a b hab
          induction hab with
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          | rel _ _ hr => exact hstep _ _ hr
        exact Relation.EqvGen.trans _ (e.symm Γ'.outerFace).1 _
          (Γ.sameFaceSide_mono hD hC hD_in houterSide_outerFace') (hrel_gen Γ'.outerFace z' hside')
      · intro hsideM
        -- Map every `w : Fin M.F` to `Γ'.outerFace` if `SameFaceSide C outerFace w`, else `e ⟨w, _⟩`.
        let g : Fin Γ.map.F → Fin Γ'.map.F := fun w =>
          if hw : M.SameFaceSide C Γ.outerFace w then Γ'.outerFace else e ⟨w, Or.inr hw⟩
        have hg_step : ∀ a b : Fin Γ.map.F,
            M.faceStepOff (M.OnCycle D) a b →
            Γ'.map.toMap.SameFaceSide D' (g a) (g b) := by
          intro a b hab
          rcases hab with hf | ⟨rfl, hnotD⟩
          · have hsfM : M.SameFace a b := Quot.sound hf
            have hsameC : M.SameFaceSide C Γ.outerFace a ↔ M.SameFaceSide C Γ.outerFace b :=
              let h := Relation.EqvGen.rel (r := M.faceStepOff (M.OnCycle C)) a b (Or.inl hf)
              ⟨fun ha => Relation.EqvGen.trans _ _ _ ha h, fun hb => Relation.EqvGen.trans _ _ _ hb h.symm⟩
            by_cases ha : M.SameFaceSide C Γ.outerFace a
            · have hb := hsameC.mp ha
              simp only [g, ha, hb, ↓reduceDIte]; exact Relation.EqvGen.refl _
            · have hb : ¬ M.SameFaceSide C Γ.outerFace b := fun h => ha (hsameC.mpr h)
              simp only [g, ha, hb, ↓reduceDIte]
              have hno_ea : ¬ outerSide (e ⟨a, Or.inr ha⟩) := by
                dsimp only [outerSide]; simpa using ha
              have hsf' : Γ'.map.toMap.SameFace (e ⟨a, Or.inr ha⟩) (e ⟨b, Or.inr hb⟩) :=
                (hinner_face_untouched (e ⟨a, Or.inr ha⟩) hno_ea (e ⟨b, Or.inr hb⟩)).mpr
                  (by simpa using hsfM)
              exact (Map.sameFace_iff_eqvGen.mp hsf').mono fun _ _ h => Or.inl h
          · by_cases honC : M.OnCycle C a
            · have hka : keep a := Or.inl honC
              have hkb : keep (M.t2 a) := Or.inl (by
                rcases honC with ⟨c, hc, hse'⟩; exact ⟨c, hc, hse'.trans (M.sameEdge_t2 a)⟩)
              have ht2_ea : Γ'.map.t2 (e ⟨a, hka⟩) = e ⟨M.t2 a, hkb⟩ := by
                apply e.symm.injective; apply Subtype.ext; rw [ht2_symm]; simp
              have hnotD' : ¬ Γ'.map.toMap.OnCycle D' (e ⟨a, hka⟩) := by
                rw [hOnCycle_D'_iff]; simpa using hnotD
              have hstep_ea : Γ'.map.toMap.SameFaceSide D' (e ⟨a, hka⟩) (e ⟨M.t2 a, hkb⟩) := by
                rw [← ht2_ea]; exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnotD'⟩)
              have hg_to : ∀ (w : Fin Γ.map.F) (hw : keep w),
                  Γ'.map.toMap.SameFaceSide D' (g w) (e ⟨w, hw⟩) := by
                intro w hw
                by_cases hwo : M.SameFaceSide C Γ.outerFace w
                · simp only [g, hwo, ↓reduceDIte]
                  have hsf' := (houterSide_iff_sameFace (e ⟨w, hw⟩)).mp (by dsimp only [outerSide]; simpa using hwo)
                  exact (Map.sameFace_iff_eqvGen.mp hsf').mono fun _ _ h => Or.inl h
                · simp only [g, hwo, ↓reduceDIte]; exact Relation.EqvGen.refl _
              exact Relation.EqvGen.trans _ _ _ (hg_to a hka)
                (Relation.EqvGen.trans _ _ _ hstep_ea (hg_to (M.t2 a) hkb).symm)
            · have hsameC : M.SameFaceSide C Γ.outerFace a ↔ M.SameFaceSide C Γ.outerFace (M.t2 a) :=
                let h := Relation.EqvGen.rel (r := M.faceStepOff (M.OnCycle C)) a (M.t2 a) (Or.inr ⟨rfl, honC⟩)
                ⟨fun ha => Relation.EqvGen.trans _ _ _ ha h, fun hb => Relation.EqvGen.trans _ _ _ hb h.symm⟩
              by_cases ha : M.SameFaceSide C Γ.outerFace a
              · have hb := hsameC.mp ha
                simp only [g, ha, hb, ↓reduceDIte]; exact Relation.EqvGen.refl _
              · have hb : ¬ M.SameFaceSide C Γ.outerFace (M.t2 a) := fun h => ha (hsameC.mpr h)
                simp only [g, ha, hb, ↓reduceDIte]
                have ht2_ea : Γ'.map.t2 (e ⟨a, Or.inr ha⟩) = e ⟨M.t2 a, Or.inr hb⟩ := by
                  apply e.symm.injective; apply Subtype.ext; rw [ht2_symm]; simp
                have hnotD' : ¬ Γ'.map.toMap.OnCycle D' (e ⟨a, Or.inr ha⟩) := by
                  rw [hOnCycle_D'_iff]; simpa using hnotD
                rw [← ht2_ea]; exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnotD'⟩)
        have hrel'_gen : ∀ a b : Fin Γ.map.F, M.SameFaceSide D a b →
            Γ'.map.toMap.SameFaceSide D' (g a) (g b) := by
          intro a b hab
          induction hab with
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          | rel _ _ hr => exact hg_step _ _ hr
        have hrel' := hrel'_gen Γ.outerFace (e.symm z').1 hsideM
        have hg_out : g Γ.outerFace = Γ'.outerFace := by
          simp only [g, show M.SameFaceSide C Γ.outerFace Γ.outerFace from Relation.EqvGen.refl _,
            ↓reduceDIte]
        rw [hg_out] at hrel'
        by_cases hoz : outerSide z'
        · have hsf' := (houterSide_iff_sameFace z').mp hoz
          exact (Map.sameFace_iff_eqvGen.mp hsf').mono fun _ _ h => Or.inl h
        · have hg_z : g (e.symm z').1 = z' := by
            simp only [g, show ¬ M.SameFaceSide C Γ.outerFace (e.symm z').1 from hoz, ↓reduceDIte]
            exact e.apply_symm_apply z'
          rwa [hg_z] at hrel'
    have hStrict_D' : ∀ v, Γ'.InStrictInner D' v ↔ Γ.InStrictInner D v := by
      intro v
      constructor
      · rintro ⟨_, hnotD', z', hlab', hside'⟩
        refine ⟨⟨(e.symm z').1, (hlab_symm z').symm.trans hlab'⟩,
          fun h => hnotD' ((hOnVert_D' v).mpr h), (e.symm z').1,
          (hlab_symm z').symm.trans hlab', fun h => hside' ((hD_side_iff z').mpr h)⟩
      · intro hvD
        have hvC : Γ.InStrictInner C v := Γ.inStrictInner_of_inClosedInner hD hC hD_in (Or.inr hvD)
        rcases hvD with ⟨_, hnotD, x, hlabx, hsideM⟩
        have hnoC : ¬ M.SameFaceSide C Γ.outerFace x := Γ.inStrictInner_forall hC.1 hvC hlabx
        let z' : Fin Γ'.map.F := e ⟨x, Or.inr hnoC⟩
        have hlab' : Γ'.map.lab z' = some v := (hlab _).trans hlabx
        refine ⟨⟨z', hlab'⟩, fun h => hnotD ((hOnVert_D' v).mp h), z', hlab', fun h => ?_⟩
        exact hsideM (by simpa [z'] using (hD_side_iff z').mp h)
    refine ⟨D', hD'_real, hOnVert_D', hStrict_D', fun v => ?_⟩
    exact or_congr (hOnVert_D' v) (hStrict_D' v)

/-- Restricting a `PlaneGraph` `Γ` to the closed inner face of a real cycle `C` (via
`NodeMap.peelToConnectedSubgraph`): produces a `PlaneGraph` `Γ'` on `InClosedInner C` whose
outer face consists precisely of `C`, containing every edge of `Γ` incident to `InStrictInner C`,
and preserving every inner real cycle `D ⊆ InStrictInner C` along with its strict and closed inner
faces. -/
public theorem PlaneGraph.restrictToCycle (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.IsRealCycle C) :
    ∃ (Γ' : PlaneGraph) (C' : List (Fin Γ'.map.F)),
      (∀ v, v ∈ Γ'.verts ↔ Γ.InClosedInner C v) ∧
      Γ'.toFinSimpleGraph.IsSubgraph Γ.toFinSimpleGraph ∧
      (∀ u v, Γ.adj.Adj u v → (Γ.InStrictInner C u ∨ Γ.InStrictInner C v) → Γ'.adj.Adj u v) ∧
      (∀ v, Γ'.OnOuterFace v ↔ Γ.OnCycleVert C v) ∧
      Γ'.IsRealCycle C' ∧
      (∀ v, Γ'.OnCycleVert C' v ↔ Γ.OnCycleVert C v) ∧
      (∀ v, Γ'.InStrictInner C' v ↔ Γ.InStrictInner C v) ∧
      (∀ v, Γ'.InClosedInner C' v ↔ Γ.InClosedInner C v) ∧
      (∀ D : List (Fin Γ.map.F), Γ.IsRealCycle D →
        (∀ v, Γ.OnCycleVert D v → Γ.InStrictInner C v) →
        ∃ D' : List (Fin Γ'.map.F),
          Γ'.IsRealCycle D' ∧
          (∀ v, Γ'.OnCycleVert D' v ↔ Γ.OnCycleVert D v) ∧
          (∀ v, Γ'.InStrictInner D' v ↔ Γ.InStrictInner D v) ∧
          (∀ v, Γ'.InClosedInner D' v ↔ Γ.InClosedInner D v)) := by
  obtain ⟨Γ', C', h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _⟩ := Γ.restrictToCycle_full hC
  exact ⟨Γ', C', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end RestrictToCycle

/-! ## Walk-splitting helper and Corollary 9.1 -/

section Corollary91

/-- Splitting a walk `w` of length `≥ 2` into its first edge `(s, a)`, its internal subwalk
`q : G.adj.Walk a b` whose support equals `w.support.tail.dropLast`, and its last edge `(b, t)`. -/
public theorem walk_split_ends {G : FinSimpleGraph} {s t : ℕ} (w : G.adj.Walk s t)
    (hlen : 2 ≤ w.length) :
    ∃ (a b : ℕ) (_hsa : G.adj.Adj s a) (_hbt : G.adj.Adj b t) (q : G.adj.Walk a b),
      q.support = w.support.tail.dropLast ∧
      s(s, a) ∈ w.edges ∧ s(b, t) ∈ w.edges ∧
      (∀ e ∈ q.edges, e ∈ w.edges) ∧
      (w.IsPath → q.IsPath) := by
  cases w with
  | nil => simp at hlen
  | @cons _ a _ hsa rest =>
    have hrest_pos : 1 ≤ rest.length := by
      simp only [SimpleGraph.Walk.length_cons] at hlen; omega
    cases hrev : rest.reverse with
    | nil =>
      have := congrArg SimpleGraph.Walk.length hrev
      rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
      omega
    | @cons _ b _ htb qrev =>
      have hrest_eq : rest = qrev.reverse.concat htb.symm := by
        have h1 : rest.reverse.reverse = (SimpleGraph.Walk.cons htb qrev).reverse :=
          congrArg SimpleGraph.Walk.reverse hrev
        rw [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons,
            ← SimpleGraph.Walk.concat_eq_append] at h1
        exact h1
      let q := qrev.reverse
      refine ⟨a, b, hsa, htb.symm, q, ?_, ?_, ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_cons, List.tail_cons, hrest_eq,
            SimpleGraph.Walk.support_concat, List.dropLast_concat]
      · simp [SimpleGraph.Walk.edges_cons]
      · rw [SimpleGraph.Walk.edges_cons, hrest_eq, SimpleGraph.Walk.edges_concat]
        simp
      · intro e he
        rw [SimpleGraph.Walk.edges_cons, hrest_eq, SimpleGraph.Walk.edges_concat]
        refine List.mem_cons_of_mem _ ?_
        rw [List.concat_eq_append]
        exact List.mem_append_left _ he
      · intro hp
        have hp_rest : rest.IsPath := hp.of_cons
        rw [SimpleGraph.Walk.isPath_def] at hp_rest ⊢
        rw [hrest_eq, SimpleGraph.Walk.support_concat] at hp_rest
        exact (List.nodup_append.mp hp_rest).1

/-- Lifting a walk from a subgraph `H ≤ G` to `G`, preserving support, edges, and `IsPath`. -/
public def walk_lift {H G : FinSimpleGraph} (hle : H.IsSubgraph G) {u v : ℕ}
    (w : H.adj.Walk u v) : G.adj.Walk u v :=
  w.map (SimpleGraph.Hom.ofLE hle.2)

public theorem walk_lift_support {H G : FinSimpleGraph} (hle : H.IsSubgraph G) {u v : ℕ}
    (w : H.adj.Walk u v) : (walk_lift hle w).support = w.support := by
  simp [walk_lift]

public theorem walk_lift_edges {H G : FinSimpleGraph} (hle : H.IsSubgraph G) {u v : ℕ}
    (w : H.adj.Walk u v) : (walk_lift hle w).edges = w.edges := by
  simp [walk_lift]

open Classical in
private theorem cor91_restrict_setup {G K : FinSimpleGraph} {Γ : PlaneGraph}
    (hunion : G = Γ.toFinSimpleGraph.union K)
    (houter : ∀ u ∈ Γ.verts ∩ K.verts, Γ.OnOuterFace u)
    {m : ℕ} (hm : 1 ≤ m)
    {C : Fin (m + 2) → List (Fin Γ.map.F)}
    (hconc : Γ.IsConcentric (m + 1) C)
    {v : ℕ} (hv : Γ.InClosedInner (C ⟨0, by omega⟩) v) :
    let Cs := C ⟨m + 1, by omega⟩
    let K' := G.induce (G.verts.filter fun w => ¬ Γ.InStrictInner Cs w)
    ∃ Γ' : PlaneGraph,
      K.IsSubgraph K' ∧
      G = Γ'.toFinSimpleGraph.union K' ∧
      (∀ u ∈ Γ'.verts ∩ K'.verts, Γ'.OnOuterFace u) ∧
      Γ'.IsInsulated m (Γ'.verts ∩ K'.verts) v := by
  let s := m + 1
  let Cs := C ⟨s, by omega⟩
  have hCs : Γ.IsRealCycle Cs := hconc.1 ⟨s, by omega⟩
  obtain ⟨Γ', _, hΓ'_verts, hΓ'_sub, hΓ'_edges, hΓ'_outer, _, _, _, _, hΓ'_inner⟩ :=
    Γ.restrictToCycle hCs
  let K' : FinSimpleGraph := G.induce (G.verts.filter fun w => ¬ Γ.InStrictInner Cs w)
  have hK'_verts : ∀ w, w ∈ K'.verts ↔ w ∈ G.verts ∧ ¬ Γ.InStrictInner Cs w := by
    intro w; simp [K', FinSimpleGraph.induce]
  have hK_le_K' : K.IsSubgraph K' := by
    have hK_le_G : K.IsSubgraph G := hunion ▸ FinSimpleGraph.le_union_right _ _
    have hK_not_str : ∀ w ∈ K.verts, ¬ Γ.InStrictInner Cs w := by
      intro w hwK hstr
      have hwΓ : w ∈ Γ.verts := (PlaneGraph.mem_verts_iff Γ w).mpr hstr.1
      exact Γ.not_inStrictInner_of_onOuterFace hCs.1 (houter w (Finset.mem_inter.mpr ⟨hwΓ, hwK⟩)) hstr
    refine ⟨fun w hw => (hK'_verts w).mpr ⟨hK_le_G.1 hw, hK_not_str w hw⟩,
      fun u w huw => ⟨hK_le_G.2 huw,
        Finset.mem_filter.mpr ⟨hK_le_G.1 (K.adj_verts u w huw).1, hK_not_str u (K.adj_verts u w huw).1⟩,
        Finset.mem_filter.mpr ⟨hK_le_G.1 (K.adj_verts u w huw).2, hK_not_str w (K.adj_verts u w huw).2⟩⟩⟩
  have hG_eq : G = Γ'.toFinSimpleGraph.union K' := by
    have hΓ_le_G : Γ.toFinSimpleGraph.IsSubgraph G := hunion ▸ FinSimpleGraph.le_union_left _ _
    apply FinSimpleGraph.ext
    · ext w
      simp only [FinSimpleGraph.union, Finset.mem_union, hK'_verts]
      constructor
      · intro hwG
        by_cases hstr : Γ.InStrictInner Cs w
        · left; exact (hΓ'_verts w).mpr (Or.inr hstr)
        · right; exact ⟨hwG, hstr⟩
      · rintro (hwΓ' | ⟨hwG, _⟩)
        · exact hΓ_le_G.1 (hΓ'_sub.1 hwΓ')
        · exact hwG
    · ext u w
      simp only [FinSimpleGraph.union, SimpleGraph.sup_adj]
      constructor
      · intro huw
        by_cases hstr : Γ.InStrictInner Cs u ∨ Γ.InStrictInner Cs w
        · left
          have huw_Γ : Γ.adj.Adj u w := by
            rw [hunion] at huw
            rcases huw with hΓ | hK
            · exact hΓ
            · exfalso
              rcases hstr with hu | hw
              · have huΓ := (PlaneGraph.mem_verts_iff Γ u).mpr hu.1
                exact Γ.not_inStrictInner_of_onOuterFace hCs.1
                  (houter u (Finset.mem_inter.mpr ⟨huΓ, (K.adj_verts u w hK).1⟩)) hu
              · have hwΓ := (PlaneGraph.mem_verts_iff Γ w).mpr hw.1
                exact Γ.not_inStrictInner_of_onOuterFace hCs.1
                  (houter w (Finset.mem_inter.mpr ⟨hwΓ, (K.adj_verts u w hK).2⟩)) hw
          exact hΓ'_edges u w huw_Γ hstr
        · push Not at hstr
          right
          exact ⟨huw,
            Finset.mem_filter.mpr ⟨(G.adj_verts u w huw).1, hstr.1⟩,
            Finset.mem_filter.mpr ⟨(G.adj_verts u w huw).2, hstr.2⟩⟩
      · rintro (hΓ' | hK')
        · exact hΓ_le_G.2 (hΓ'_sub.2 hΓ')
        · exact hK'.1
  have houter' : ∀ u ∈ Γ'.verts ∩ K'.verts, Γ'.OnOuterFace u := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huΓ', huK'⟩
    have hcl := (hΓ'_verts u).mp huΓ'
    have hnot := ((hK'_verts u).mp huK').2
    exact (hΓ'_outer u).mpr (hcl.resolve_right hnot)
  have hv_ins : Γ'.IsInsulated m (Γ'.verts ∩ K'.verts) v := by
    have hv_str_s : Γ.InStrictInner Cs v := hconc.inStrictInner_lt (by omega) (le_refl s) hv
    have hv_in_Γ' : v ∈ Γ'.verts := (hΓ'_verts v).mpr (Or.inr hv_str_s)
    have hlift_ex : ∀ i : Fin m,
        ∃ D' : List (Fin Γ'.map.F),
          Γ'.IsRealCycle D' ∧
          (∀ w, Γ'.OnCycleVert D' w ↔ Γ.OnCycleVert (C ⟨i.1 + 1, by omega⟩) w) ∧
          (∀ w, Γ'.InStrictInner D' w ↔ Γ.InStrictInner (C ⟨i.1 + 1, by omega⟩) w) ∧
          (∀ w, Γ'.InClosedInner D' w ↔ Γ.InClosedInner (C ⟨i.1 + 1, by omega⟩) w) := by
      intro i
      exact hΓ'_inner (C ⟨i.1 + 1, by omega⟩) (hconc.1 ⟨i.1 + 1, by omega⟩)
        (fun w hw => hconc.inStrictInner_lt (by omega) (le_refl s) (Or.inl hw))
    choose D' hD'_real hD'_on hD'_str hD'_cl using hlift_ex
    refine ⟨by omega, hv_in_Γ', D', hD'_real, ?_, ?_, ?_⟩
    · intro hm0
      rw [hD'_str ⟨0, hm0⟩]
      exact hconc.inStrictInner_lt (i := 0) (j := 1) (by omega) (by omega) hv
    · intro i hi u hu
      rw [hD'_cl ⟨i, by omega⟩] at hu
      rw [hD'_str ⟨i + 1, hi⟩]
      exact hconc.inStrictInner_lt (i := i + 1) (j := i + 2) (by omega) (by omega) hu
    · intro hm0 y hy hy_cl
      rw [hD'_cl ⟨m - 1, by omega⟩] at hy_cl
      have hy_str : Γ.InStrictInner Cs y :=
        hconc.inStrictInner_lt (i := (m - 1) + 1) (j := s) (by omega) (le_refl s) hy_cl
      exact ((hK'_verts y).mp (Finset.mem_inter.mp hy).2).2 hy_str
  exact ⟨Γ', hK_le_K', hG_eq, houter', hv_ins⟩

private theorem walk_length_lt_two {G : FinSimpleGraph} {u v : ℕ} (w : G.adj.Walk u v)
    (h : ¬ 2 ≤ w.length) :
    (u = v ∧ w.support = [u] ∧ w.edges = []) ∨
    (G.adj.Adj u v ∧ w.support = [u, v] ∧ w.edges = [s(u, v)]) := by
  cases w with
  | nil => exact Or.inl ⟨rfl, rfl, rfl⟩
  | @cons _ b _ hab rest =>
    cases rest with
    | nil => exact Or.inr ⟨hab, rfl, rfl⟩
    | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at h; omega

private theorem walk_endpoints_ne_of_isPath {G : FinSimpleGraph} {u v : ℕ} (w : G.adj.Walk u v)
    (hp : w.IsPath) (hlen : 1 ≤ w.length) : u ≠ v := by
  cases w with
  | nil => simp at hlen
  | cons _ rest =>
    intro heq
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 (heq ▸ rest.end_mem_support)

private theorem cor91_reconstruct {G K' L L' : FinSimpleGraph} {T : List (ℕ × ℕ)} {v : ℕ}
    (P : DisPathsSol G T)
    (aEnd bEnd : ∀ i : Fin T.length, 2 ≤ (P.path i).length → ℕ)
    (hsaEnd : ∀ i (hi : 2 ≤ (P.path i).length), G.adj.Adj T[i].1 (aEnd i hi))
    (hbtEnd : ∀ i (hi : 2 ≤ (P.path i).length), G.adj.Adj (bEnd i hi) T[i].2)
    (qInt : ∀ i (hi : 2 ≤ (P.path i).length), G.adj.Walk (aEnd i hi) (bEnd i hi))
    (hqSpec : ∀ i (hi : 2 ≤ (P.path i).length),
      (qInt i hi).support = (P.path i).support.tail.dropLast ∧
      s(T[i].1, aEnd i hi) ∈ (P.path i).edges ∧ s(bEnd i hi, T[i].2) ∈ (P.path i).edges ∧
      (∀ e ∈ (qInt i hi).edges, e ∈ (P.path i).edges) ∧ (qInt i hi).IsPath)
    (Z : Finset ℕ)
    (hZ_a : ∀ i (hi : 2 ≤ (P.path i).length), aEnd i hi ∈ Z)
    (hZ_b : ∀ i (hi : 2 ≤ (P.path i).length), bEnd i hi ∈ Z)
    (hL_verts : ∀ i (hi : 2 ≤ (P.path i).length), aEnd i hi ∈ L.verts ∧ bEnd i hi ∈ L.verts)
    (hL_reach : ∀ i (hi : 2 ≤ (P.path i).length), L.adj.Reachable (aEnd i hi) (bEnd i hi))
    (hL_comp : ∀ (i j : Fin T.length) (hi : 2 ≤ (P.path i).length) (hj : 2 ≤ (P.path j).length)
      {x y : ℕ}, x ∈ (qInt i hi).support → y ∈ (qInt j hj).support →
      L.adj.Reachable x y → i = j)
    (hL_le_P : L.IsSubgraph P.toGraph)
    (hL'_sub : L'.IsSubgraph (G.deleteVert v))
    (hEff : SameEffectOn L L' Z)
    (hL'_ext : (L'.inter K').IsSubgraph L)
    (hL'_avoid_T : ∀ t ∈ terminals T, t ∉ L'.verts)
    (hv_not_T : v ∉ terminals T) :
    ∃ P' : DisPathsSol (G.deleteVert v) T,
      (P'.toGraph.inter K').IsSubgraph P.toGraph := by
  classical
  have hq'_ex : ∀ (i : Fin T.length) (hi : 2 ≤ (P.path i).length),
      ∃ q' : L'.adj.Walk (aEnd i hi) (bEnd i hi), q'.IsPath := by
    intro i hi
    have hreachL' := (hEff.2 _ (hZ_a i hi) _ (hZ_b i hi) (hL_verts i hi).1 (hL_verts i hi).2).mp
      (hL_reach i hi)
    obtain ⟨w⟩ := hreachL'
    exact ⟨w.toPath.1, w.toPath.2⟩
  let qNew (i : Fin T.length) (hi : 2 ≤ (P.path i).length) :
      L'.adj.Walk (aEnd i hi) (bEnd i hi) := (hq'_ex i hi).choose
  have hqNew_isPath (i : Fin T.length) (hi : 2 ≤ (P.path i).length) :
      (qNew i hi).IsPath := (hq'_ex i hi).choose_spec
  have hqNew_mem_L' : ∀ (i : Fin T.length) (hi : 2 ≤ (P.path i).length) {x : ℕ},
      x ∈ (qNew i hi).support → x ∈ L'.verts := by
    intro i hi x hx
    have haL' : aEnd i hi ∈ L'.verts := (hEff.1 _ (hZ_a i hi)).mp (hL_verts i hi).1
    have hmem_w : ∀ {u w : ℕ} (p : L'.adj.Walk u w), u ∈ L'.verts → ∀ z ∈ p.support, z ∈ L'.verts := by
      intro u w p hu z hz
      induction p with
      | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu
      | @cons p' q' r' hpq rest ih =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hu
        · exact ih (L'.adj_verts p' q' hpq).2 hz
    exact hmem_w (qNew i hi) haL' x hx
  have hEdge_del : ∀ (i : Fin T.length) (hi : 2 ≤ (P.path i).length),
      (G.deleteVert v).adj.Adj T[i].1 (aEnd i hi) ∧ (G.deleteVert v).adj.Adj (bEnd i hi) T[i].2 := by
    intro i hi
    have ha_ne : aEnd i hi ≠ v :=
      (FinSimpleGraph.mem_deleteVert_verts.mp (hL'_sub.1 (hqNew_mem_L' i hi (qNew i hi).start_mem_support))).2
    have hb_ne : bEnd i hi ≠ v :=
      (FinSimpleGraph.mem_deleteVert_verts.mp (hL'_sub.1 (hqNew_mem_L' i hi (qNew i hi).end_mem_support))).2
    have hs_ne : T[i].1 ≠ v := fun h => hv_not_T (h ▸ mem_terminals_fst i)
    have ht_ne : T[i].2 ≠ v := fun h => hv_not_T (h ▸ mem_terminals_snd i)
    exact ⟨FinSimpleGraph.deleteVert_adj_iff.mpr ⟨hsaEnd i hi, hs_ne, ha_ne⟩,
      FinSimpleGraph.deleteVert_adj_iff.mpr ⟨hbtEnd i hi, hb_ne, ht_ne⟩⟩
  have hshort_lift : ∀ (i : Fin T.length), ¬ 2 ≤ (P.path i).length →
      ∃ w : (G.deleteVert v).adj.Walk T[i].1 T[i].2,
        w.support = (P.path i).support ∧ w.edges = (P.path i).edges ∧ w.IsPath := by
    intro i hle
    rcases walk_length_lt_two (P.path i) hle with ⟨heq, hsupp, hedge⟩ | ⟨hab, hsupp, hedge⟩
    · refine ⟨SimpleGraph.Walk.copy (.nil : (G.deleteVert v).adj.Walk T[i].1 T[i].1) rfl heq,
        by simp [hsupp], by simp [hedge],
        by rw [SimpleGraph.Walk.isPath_def]; simp⟩
    · have ha_ne : T[i].1 ≠ v := fun h => hv_not_T (h ▸ mem_terminals_fst i)
      have hb_ne : T[i].2 ≠ v := fun h => hv_not_T (h ▸ mem_terminals_snd i)
      have hab' : (G.deleteVert v).adj.Adj T[i].1 T[i].2 :=
        FinSimpleGraph.deleteVert_adj_iff.mpr ⟨hab, ha_ne, hb_ne⟩
      refine ⟨.cons hab' .nil, by simp [hsupp], by simp [hedge], ?_⟩
      rw [SimpleGraph.Walk.isPath_def]; simp; exact (G.deleteVert v).adj.ne_of_adj hab'
  let pathNew (i : Fin T.length) : (G.deleteVert v).adj.Walk T[i].1 T[i].2 :=
    if hi : 2 ≤ (P.path i).length then
      SimpleGraph.Walk.cons (hEdge_del i hi).1
        ((walk_lift hL'_sub (qNew i hi)).concat (hEdge_del i hi).2)
    else
      (hshort_lift i hi).choose
  have hpathNew_intern : ∀ (i : Fin T.length),
      (pathNew i).support.tail.dropLast =
        if hi : 2 ≤ (P.path i).length then (qNew i hi).support else [] := by
    intro i
    dsimp only [pathNew]
    split_ifs with hi
    · rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_concat,
          List.dropLast_concat, walk_lift_support]
    · rw [(hshort_lift i hi).choose_spec.1]
      rcases walk_length_lt_two (P.path i) hi with ⟨_, hsupp, _⟩ | ⟨_, hsupp, _⟩ <;> simp [hsupp]
  have hqNew_disj : ∀ (i j : Fin T.length) (hi : 2 ≤ (P.path i).length) (hj : 2 ≤ (P.path j).length),
      i ≠ j → ∀ x, x ∈ (qNew i hi).support → x ∉ (qNew j hj).support := by
    intro i j hi hj hne x hxi hxj
    have hri : L'.adj.Reachable (aEnd i hi) x := ⟨(qNew i hi).takeUntil x hxi⟩
    have hrj : L'.adj.Reachable x (aEnd j hj) := ⟨((qNew j hj).takeUntil x hxj).reverse⟩
    have hrijL := (hEff.2 _ (hZ_a i hi) _ (hZ_a j hj) (hL_verts i hi).1 (hL_verts j hj).1).mpr
      (hri.trans hrj)
    exact hne (hL_comp i j hi hj (qInt i hi).start_mem_support (qInt j hj).start_mem_support hrijL)
  let P' : DisPathsSol (G.deleteVert v) T :=
    { path := pathNew
      terminals_in := fun t ht => FinSimpleGraph.mem_deleteVert_verts.mpr
        ⟨P.terminals_in t ht, fun h => hv_not_T (h ▸ ht)⟩
      isPath := by
        intro i
        dsimp only [pathNew]
        split_ifs with hi
        · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
              SimpleGraph.Walk.support_concat, walk_lift_support]
          have hs_not : T[i].1 ∉ (qNew i hi).support := fun h =>
            hL'_avoid_T T[i].1 (mem_terminals_fst i) (hqNew_mem_L' i hi h)
          have ht_not : T[i].2 ∉ (qNew i hi).support := fun h =>
            hL'_avoid_T T[i].2 (mem_terminals_snd i) (hqNew_mem_L' i hi h)
          have hst_ne : T[i].1 ≠ T[i].2 :=
            walk_endpoints_ne_of_isPath (P.path i) (P.isPath i) (by omega)
          rw [List.nodup_cons, List.mem_append, List.mem_singleton, List.nodup_append]
          exact ⟨fun h => h.elim hs_not hst_ne, (hqNew_isPath i hi).support_nodup,
            List.nodup_singleton _, fun x hx y hy hxy => by
              simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact ht_not hx⟩
        · exact (hshort_lift i hi).choose_spec.2.2
      intern_avoid_terminals := by
        intro i x hx
        rw [hpathNew_intern i] at hx
        split_ifs at hx with hi
        · intro ht; exact hL'_avoid_T x ht (hqNew_mem_L' i hi hx)
        · simp at hx
      intern_disjoint := by
        intro i j hij x hxi hxj
        rw [hpathNew_intern i] at hxi
        rw [hpathNew_intern j] at hxj
        split_ifs at hxi with hi
        · split_ifs at hxj with hj
          · exact hqNew_disj i j hi hj hij x hxi hxj
          · simp at hxj
        · simp at hxi
      edge_disjoint := by
        intro i j hij e hei hej
        have hedge_cases : ∀ (k : Fin T.length) (ek : Sym2 ℕ), ek ∈ (pathNew k).edges →
            (∃ hk : 2 ≤ (P.path k).length, ∃ x ∈ (qNew k hk).support, x ∈ ek) ∨
            (¬ 2 ≤ (P.path k).length ∧ ek ∈ (P.path k).edges ∧ ∀ x ∈ ek, x ∈ terminals T) := by
          intro k ek hek
          dsimp only [pathNew] at hek
          split_ifs at hek with hk
          · left
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons, SimpleGraph.Walk.edges_concat,
                List.concat_eq_append, List.mem_append, List.mem_singleton, walk_lift_edges] at hek
            rcases hek with rfl | hq | rfl
            · exact ⟨hk, aEnd k hk, (qNew k hk).start_mem_support, by simp⟩
            · induction ek using Sym2.ind with
              | _ u w => exact ⟨hk, u, (qNew k hk).fst_mem_support_of_mem_edges hq, by simp⟩
            · exact ⟨hk, bEnd k hk, (qNew k hk).end_mem_support, by simp⟩
          · right
            refine ⟨hk, (hshort_lift k hk).choose_spec.2.1 ▸ hek, fun x hx => ?_⟩
            have hek' : ek ∈ (P.path k).edges := (hshort_lift k hk).choose_spec.2.1 ▸ hek
            rcases walk_length_lt_two (P.path k) hk with ⟨_, _, hedge⟩ | ⟨_, _, hedge⟩
            · rw [hedge] at hek'; simp at hek'
            · rw [hedge, List.mem_singleton] at hek'
              rw [hek', Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · exact mem_terminals_fst k
              · exact mem_terminals_snd k
        rcases hedge_cases i e hei with ⟨hi, x, hxi, hxe⟩ | ⟨hni, heiP, hTi⟩
        · rcases hedge_cases j e hej with ⟨hj, y, hyj, hye⟩ | ⟨_, _, hTj⟩
          · have hne_xy : x ≠ y := fun h => hqNew_disj i j hi hj hij x hxi (h ▸ hyj)
            have he_eq : e = s(x, y) := by
              induction e using Sym2.ind with
              | _ a b =>
                simp only [Sym2.mem_iff] at hxe hye
                rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl
                · exact (hne_xy rfl).elim
                · rfl
                · exact Sym2.eq_swap
                · exact (hne_xy rfl).elim
            dsimp only [pathNew] at hei
            simp only [hi, ↓reduceDIte, SimpleGraph.Walk.edges_cons, List.mem_cons,
              SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
              walk_lift_edges] at hei
            rcases hei with h1 | hq | h2
            · rw [he_eq, Sym2.eq_iff] at h1
              rcases h1 with ⟨hxT, _⟩ | ⟨_, hyT⟩
              · exact hL'_avoid_T x (hxT ▸ mem_terminals_fst i) (hqNew_mem_L' i hi hxi)
              · exact hL'_avoid_T y (hyT ▸ mem_terminals_fst i) (hqNew_mem_L' j hj hyj)
            · have hyi : y ∈ (qNew i hi).support :=
                (qNew i hi).snd_mem_support_of_mem_edges (he_eq ▸ hq)
              exact hqNew_disj i j hi hj hij y hyi hyj
            · rw [he_eq] at h2
              simp only [List.not_mem_nil, or_false, Sym2.eq_iff] at h2
              rcases h2 with ⟨_, hyT⟩ | ⟨hxT, _⟩
              · exact hL'_avoid_T y (hyT ▸ mem_terminals_snd i) (hqNew_mem_L' j hj hyj)
              · exact hL'_avoid_T x (hxT ▸ mem_terminals_snd i) (hqNew_mem_L' i hi hxi)
          · exact hL'_avoid_T x (hTj x hxe) (hqNew_mem_L' i hi hxi)
        · rcases hedge_cases j e hej with ⟨hj, y, hyj, hye⟩ | ⟨_, hejP, _⟩
          · exact hL'_avoid_T y (hTi y hye) (hqNew_mem_L' j hj hyj)
          · exact P.edge_disjoint i j hij e heiP hejP }
  refine ⟨P', fun x hx => ?_, fun u w ⟨⟨i, hi_e⟩, huw_K'⟩ => ?_⟩
  · rcases Finset.mem_inter.mp hx with ⟨hxP', hxK'⟩
    rcases Finset.mem_union.mp hxP' with hxT | hxbi
    · exact Finset.mem_union_left _ hxT
    · rcases Finset.mem_biUnion.mp hxbi with ⟨i, _, hxi⟩
      have hmem := List.mem_toFinset.mp hxi
      dsimp only [P', pathNew] at hmem
      split_ifs at hmem with hi
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_concat,
            List.mem_append, List.mem_singleton, walk_lift_support] at hmem
        rcases hmem with rfl | hq | rfl
        · exact Finset.mem_union_left _ (mem_terminals_fst i)
        · exact hL_le_P.1 (hL'_ext.1 (Finset.mem_inter.mpr ⟨hqNew_mem_L' i hi hq, hxK'⟩))
        · exact Finset.mem_union_left _ (mem_terminals_snd i)
      · have hsupp := (hshort_lift i hi).choose_spec.1
        rw [hsupp] at hmem
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hmem⟩)
  · dsimp only [P', pathNew] at hi_e
    split_ifs at hi_e with hi
    · rw [SimpleGraph.Walk.edges_cons, List.mem_cons, SimpleGraph.Walk.edges_concat,
          List.concat_eq_append, List.mem_append, List.mem_singleton, walk_lift_edges] at hi_e
      rcases hi_e with h1 | hq | h2
      · exact ⟨i, h1 ▸ (hqSpec i hi).2.1⟩
      · have hadjL' : L'.adj.Adj u w := (qNew i hi).adj_of_mem_edges hq
        exact hL_le_P.2 (hL'_ext.2 ⟨hadjL', huw_K'⟩)
      · exact ⟨i, h2 ▸ (hqSpec i hi).2.2.1⟩
    · exact ⟨i, (hshort_lift i hi).choose_spec.2.1 ▸ hi_e⟩

open Classical in
/-- **Corollary 9.1** (`[FLPSZ]`, p. 44), proved from `Proposition92Statement h` with the
concentric-cycle count `s = h (2 * k) + 1` (for `T.length ≤ k`) and
preserving all vertices and edges outside `InStrictInner (C s)` (hence in `K` as well).

Let `G = Γ ∪ K` where `Γ` is a plane graph with `V(Γ) ∩ V(K)` on `Γ.outerFace`. Let
`C 0, …, C (h (2 * k) + 1)` be concentric cycles in `Γ` such that no terminal of `T` lies in
`InClosedInner (C s)`. Then for every vertex `v ∈ InClosedInner (C 0)` and every `Dis-Paths`
solution `P` in `G` with `T.length ≤ k`, there exists a `Dis-Paths` solution `P'` in `G \ v` such
that:
1. `(P'.toGraph.inter K').IsSubgraph P.toGraph` where `K' = G[V(G) \ InStrictInner (C s)]`,
2. in particular `(P'.toGraph.inter K).IsSubgraph P.toGraph`. -/
public theorem corollary_9_1 {h : ℕ → ℕ} (hProp92 : Proposition92Statement h)
    {G K : FinSimpleGraph} {Γ : PlaneGraph}
    (hunion : G = Γ.toFinSimpleGraph.union K)
    (houter : ∀ u ∈ Γ.verts ∩ K.verts, Γ.OnOuterFace u)
    {T : List (ℕ × ℕ)} {k : ℕ} (hk : T.length ≤ k)
    {C : Fin (h (2 * k) + 2) → List (Fin Γ.map.F)}
    (hconc : Γ.IsConcentric (h (2 * k) + 1) C)
    (hnoTerm : ∀ t ∈ terminals T, ¬ Γ.InClosedInner (C ⟨h (2 * k) + 1, by omega⟩) t)
    {v : ℕ} (hv : Γ.InClosedInner (C ⟨0, by omega⟩) v)
    (P : DisPathsSol G T) :
    ∃ P' : DisPathsSol (G.deleteVert v) T,
      (P'.toGraph.inter (G.induce (G.verts.filter fun w =>
        ¬ Γ.InStrictInner (C ⟨h (2 * k) + 1, by omega⟩) w))).IsSubgraph P.toGraph ∧
      (P'.toGraph.inter K).IsSubgraph P.toGraph := by
  let s := h (2 * k) + 1
  let Cs := C ⟨s, by omega⟩
  have hCs : Γ.IsRealCycle Cs := hconc.1 ⟨s, by omega⟩
  have hh_pos : 1 ≤ h (2 * k) := hProp92.1 (2 * k)
  let K' : FinSimpleGraph := G.induce (G.verts.filter fun w => ¬ Γ.InStrictInner Cs w)
  have hK'_verts : ∀ w, w ∈ K'.verts ↔ w ∈ G.verts ∧ ¬ Γ.InStrictInner Cs w := by
    intro w; simp [K', FinSimpleGraph.induce]
  obtain ⟨Γ', hK_le_K', hG_eq, houter', hv_ins⟩ :=
    cor91_restrict_setup hunion houter hh_pos hconc hv
  have hsplit : ∀ (i : Fin T.length), 2 ≤ (P.path i).length →
      ∃ (a b : ℕ) (hsa : G.adj.Adj T[i].1 a) (hbt : G.adj.Adj b T[i].2) (q : G.adj.Walk a b),
        q.support = (P.path i).support.tail.dropLast ∧
        s(T[i].1, a) ∈ (P.path i).edges ∧ s(b, T[i].2) ∈ (P.path i).edges ∧
        (∀ e ∈ q.edges, e ∈ (P.path i).edges) ∧ q.IsPath := by
    intro i hi
    obtain ⟨a, b, hsa, hbt, q, hsupp, he1, he2, hqe, hqp⟩ := walk_split_ends (P.path i) hi
    exact ⟨a, b, hsa, hbt, q, hsupp, he1, he2, hqe, hqp (P.isPath i)⟩
  let aEnd (i : Fin T.length) (hi : 2 ≤ (P.path i).length) : ℕ := (hsplit i hi).choose
  let bEnd (i : Fin T.length) (hi : 2 ≤ (P.path i).length) : ℕ := (hsplit i hi).choose_spec.choose
  let hsaEnd (i : Fin T.length) (hi : 2 ≤ (P.path i).length) : G.adj.Adj T[i].1 (aEnd i hi) :=
    (hsplit i hi).choose_spec.choose_spec.choose
  let hbtEnd (i : Fin T.length) (hi : 2 ≤ (P.path i).length) : G.adj.Adj (bEnd i hi) T[i].2 :=
    (hsplit i hi).choose_spec.choose_spec.choose_spec.choose
  let qInt (i : Fin T.length) (hi : 2 ≤ (P.path i).length) : G.adj.Walk (aEnd i hi) (bEnd i hi) :=
    (hsplit i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hqSpec (i : Fin T.length) (hi : 2 ≤ (P.path i).length) :=
    (hsplit i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let Z : Finset ℕ := (Finset.univ : Finset (Fin T.length)).biUnion fun i =>
    if hi : 2 ≤ (P.path i).length then {aEnd i hi, bEnd i hi} else ∅
  have hZ_card : Z.card ≤ 2 * k := by
    calc Z.card ≤ ∑ i : Fin T.length,
          (if hi : 2 ≤ (P.path i).length then ({aEnd i hi, bEnd i hi} : Finset ℕ) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin T.length, 2 := Finset.sum_le_sum fun i _ => by
          split_ifs
          · exact Finset.card_le_two
          · simp
      _ = 2 * T.length := by simp [Nat.mul_comm]
      _ ≤ 2 * k := Nat.mul_le_mul_left 2 hk
  have hZ_sub_K' : Z ⊆ K'.verts := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hzi⟩
    split_ifs at hzi with hi
    · have hadj_term : ∃ t ∈ terminals T, G.adj.Adj t z := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzi
        rcases hzi with rfl | rfl
        · exact ⟨T[i].1, mem_terminals_fst i, hsaEnd i hi⟩
        · exact ⟨T[i].2, mem_terminals_snd i, (hbtEnd i hi).symm⟩
      rcases hadj_term with ⟨t, ht, htz⟩
      refine (hK'_verts z).mpr ⟨(G.adj_verts t z htz).2, fun hz_str => ?_⟩
      have hzt_Γ : Γ.adj.Adj z t := by
        have hzt := htz.symm
        rw [hunion] at hzt
        rcases hzt with hΓ | hK
        · exact hΓ
        · exfalso
          have hzΓ := (PlaneGraph.mem_verts_iff Γ z).mpr hz_str.1
          exact Γ.not_inStrictInner_of_onOuterFace hCs.1
            (houter z (Finset.mem_inter.mpr ⟨hzΓ, (K.adj_verts z t hK).1⟩)) hz_str
      exact hnoTerm t ht (Γ.adj_closedInner_of_strictInner hCs.1 hz_str hzt_Γ)
    · simp at hzi
  let L : FinSimpleGraph :=
    { verts := (Finset.univ : Finset (Fin T.length)).biUnion fun i =>
        ((P.path i).support.tail.dropLast).toFinset
      adj :=
        { Adj := fun u w => ∃ (i : Fin T.length) (hi : 2 ≤ (P.path i).length),
            s(u, w) ∈ (qInt i hi).edges
          symm := ⟨fun _ _ ⟨i, hi, he⟩ => ⟨i, hi, by rwa [Sym2.eq_swap]⟩⟩
          loopless := ⟨fun u ⟨i, hi, he⟩ => G.adj.loopless.irrefl u ((qInt i hi).adj_of_mem_edges he)⟩ }
      adj_verts := fun u w ⟨i, hi, he⟩ => by
        have hsupp := (hqSpec i hi).1
        exact ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            List.mem_toFinset.mpr (hsupp ▸ (qInt i hi).fst_mem_support_of_mem_edges he)⟩,
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            List.mem_toFinset.mpr (hsupp ▸ (qInt i hi).snd_mem_support_of_mem_edges he)⟩⟩ }
  have hL_le_P : L.IsSubgraph P.toGraph := by
    refine ⟨fun w hw => ?_, fun u w ⟨i, hi, he⟩ => ⟨i, (hqSpec i hi).2.2.2.1 _ he⟩⟩
    rcases Finset.mem_biUnion.mp hw with ⟨i, _, hwi⟩
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩)
    have hmem := List.mem_toFinset.mp hwi
    exact List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_of_mem_dropLast hmem))
  have hL_le_G : L.IsSubgraph G := hL_le_P.trans P.toGraph_le
  have hL_avoid_T : ∀ t ∈ terminals T, t ∉ L.verts := by
    intro t ht htL
    rcases Finset.mem_biUnion.mp htL with ⟨i, _, hti⟩
    exact P.intern_avoid_terminals i t (List.mem_toFinset.mp hti) ht
  obtain ⟨L', hL'_sub, hEff, hL'_ext⟩ :=
    hProp92.2 (2 * k) G K' Γ' hG_eq houter' v hv_ins Z hZ_sub_K' hZ_card L hL_le_G
  have hT_sub_K' : ∀ t ∈ terminals T, t ∈ K'.verts := fun t ht =>
    (hK'_verts t).mpr ⟨P.terminals_in t ht, fun hstr => hnoTerm t ht (Or.inr hstr)⟩
  have hL'_avoid_T : ∀ t ∈ terminals T, t ∉ L'.verts := fun t ht htL' =>
    hL_avoid_T t ht (hL'_ext.1 (Finset.mem_inter.mpr ⟨htL', hT_sub_K' t ht⟩))
  have hv_not_T : v ∉ terminals T := fun hvT =>
    hnoTerm v hvT (Or.inr (hconc.inStrictInner_lt (by omega) (le_refl s) hv))
  have hL_comp : ∀ (i j : Fin T.length) (hi : 2 ≤ (P.path i).length) (hj : 2 ≤ (P.path j).length)
      {x y : ℕ}, x ∈ (qInt i hi).support → y ∈ (qInt j hj).support →
      L.adj.Reachable x y → i = j := by
    intro i j hi hj x y hx hy hreach
    have hinv : ∀ u w, L.adj.Adj u w →
        (u ∈ (qInt i hi).support ↔ w ∈ (qInt i hi).support) := by
      rintro u w ⟨m, hm, he⟩
      have hu_m : u ∈ (P.path m).support.tail.dropLast :=
        (hqSpec m hm).1 ▸ (qInt m hm).fst_mem_support_of_mem_edges he
      have hw_m : w ∈ (P.path m).support.tail.dropLast :=
        (hqSpec m hm).1 ▸ (qInt m hm).snd_mem_support_of_mem_edges he
      constructor
      · intro hu_i
        have hmi : m = i := by
          by_contra hne
          exact P.intern_disjoint m i hne u hu_m ((hqSpec i hi).1 ▸ hu_i)
        subst hmi; exact (hqSpec m hm).1.symm ▸ hw_m
      · intro hw_i
        have hmi : m = i := by
          by_contra hne
          exact P.intern_disjoint m i hne w hw_m ((hqSpec i hi).1 ▸ hw_i)
        subst hmi; exact (hqSpec m hm).1.symm ▸ hu_m
    have hy_in_i : y ∈ (qInt i hi).support := by
      have hstay : ∀ {a b : ℕ} (w : L.adj.Walk a b),
          a ∈ (qInt i hi).support → b ∈ (qInt i hi).support := by
        intro a b w
        induction w with
        | nil => exact fun h => h
        | @cons p q r hpq rest ih => exact fun hp => ih ((hinv p q hpq).mp hp)
      obtain ⟨w⟩ := hreach
      exact hstay w hx
    by_contra hne
    exact P.intern_disjoint i j hne y ((hqSpec i hi).1 ▸ hy_in_i) ((hqSpec j hj).1 ▸ hy)
  have hL_reach : ∀ i (hi : 2 ≤ (P.path i).length), L.adj.Reachable (aEnd i hi) (bEnd i hi) := by
    intro i hi
    have hlift : ∀ {u w : ℕ} (p : G.adj.Walk u w),
        (∀ e ∈ p.edges, e ∈ (qInt i hi).edges) → L.adj.Reachable u w := by
      intro u w p hp
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab rest ih =>
        have hstep : L.adj.Adj a b := ⟨i, hi, hp _ (by simp [SimpleGraph.Walk.edges_cons])⟩
        exact (SimpleGraph.Adj.reachable hstep).trans
          (ih fun e he => hp e (List.mem_cons_of_mem _ he))
    exact hlift (qInt i hi) fun _ h => h
  obtain ⟨P', hP'_ext_K'⟩ := cor91_reconstruct P aEnd bEnd hsaEnd hbtEnd qInt hqSpec Z
    (fun i hi => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [hi]⟩)
    (fun i hi => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [hi]⟩)
    (fun i hi => ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        List.mem_toFinset.mpr ((hqSpec i hi).1 ▸ (qInt i hi).start_mem_support)⟩,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        List.mem_toFinset.mpr ((hqSpec i hi).1 ▸ (qInt i hi).end_mem_support)⟩⟩)
    hL_reach hL_comp hL_le_P hL'_sub hEff hL'_ext hL'_avoid_T hv_not_T
  have hP'_inter_sub : (P'.toGraph.inter K).IsSubgraph (P'.toGraph.inter K') :=
    ⟨Finset.inter_subset_inter_left hK_le_K'.1, fun _ _ h => ⟨h.1, hK_le_K'.2 h.2⟩⟩
  exact ⟨P', hP'_ext_K', hP'_inter_sub.trans hP'_ext_K'⟩

end Corollary91

end MinorDecomp
