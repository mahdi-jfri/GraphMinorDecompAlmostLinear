module

public import MinorDecomp.Society.Disk
public import MinorDecomp.Society.Improper
public import MinorDecomp.Society.Peel
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.1 (`Cylinder`) — Relabeling, Hit-Branch Conversion, and Multigraph Rendition Lift

This file supplies the first half of the pure mathematical foundations for **Lemma 8.1
(`Cylinder`)** of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

1. **Vertex-permutation relabeling** (`relabelGraph`, `relabelSociety`, `relabelCell`,
   `relabelRendition`, `relabelPath`, `relabelTransaction`): preserves `Society.IsValid`,
   `Graph.adj`, `Society.HasProperCross`, improper crooked transactions, `Rendition.IsRendition`,
   `Rendition.IsCylindrical`, `Rendition.DepthAtMost`, and `Society.HasOrdinaryRendition`.
2. **Simple-shadow to multigraph cylindrical rendition lift**
   (`exists_cylindrical_of_simpleShadow`): lifts a depth-`d` cylindrical rendition of a simple
   shadow `T_simp` (`T_simp.n = T.n`, `T_simp.adj = T.adj`) back to the multigraph `T` ("Apply the
   result to the simple shadow and return each parallel copy to its own edge group"), placing loops
   at cell-covered vertices in their existing cell and loops at node-only vertices in fresh monogon
   cells created by `NodeMap.addLoop`.
3. **Depth arithmetic** (`cyl_depth_bound`): `(3 * u + 7) + 2 * (3 / 2) + 6 +
   2 * ((2 * (3 * u + 7) + 1) / 2) + 6 ≤ 18 * u + 4` for all `4 ≤ u`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Section 1: Vertex-permutation relabeling -/

/-- Relabel all edge endpoints of `G` by a function `f : ℕ → ℕ`, preserving vertex count `G.n`
and edge indices `0, …, G.m - 1`. -/
def relabelGraph (f : ℕ → ℕ) (G : Graph) : Graph where
  n := G.n
  edges := G.edges.map fun e => (f e.1, f e.2)

/-- Relabel a society `(G, Ω)` by `f : ℕ → ℕ`. -/
def relabelSociety (f : ℕ → ℕ) (S : Society) : Society where
  graph := relabelGraph f S.graph
  sites := S.sites.map f

/-- Relabel a cell's terminals and vertices by `f : ℕ → ℕ`, preserving edge indices and face flag.
-/
def relabelCell (f : ℕ → ℕ) (c : Cell) : Cell where
  ports := c.ports.map f
  verts := c.verts.map f
  edges := c.edges
  face := c.face

/-- Relabel a rendition's node labels and cell vertex/port lists by `f : ℕ → ℕ`, preserving the
combinatorial map, edge indices, outer flag, and `center`. -/
def relabelRendition (f : ℕ → ℕ) (R : Rendition) : Rendition where
  map := R.map.relabel f
  outer := R.outer
  cells := R.cells.map (relabelCell f)
  center := R.center

/-- Relabel a path's vertices by `f : ℕ → ℕ`, preserving edge indices. -/
def relabelPath (f : ℕ → ℕ) (P : Path) : Path where
  verts := P.verts.map f
  edges := P.edges

/-- Relabel a transaction's paths by `f : ℕ → ℕ`. -/
def relabelTransaction (f : ℕ → ℕ) (T : Transaction) : Transaction where
  paths := T.paths.map (relabelPath f)

/-- A vertex bijection on `{0, …, n - 1}` given by forward and inverse maps `f, g : ℕ → ℕ`. -/
def IsVertPerm (n : ℕ) (f g : ℕ → ℕ) : Prop :=
  (∀ v < n, f v < n) ∧
  (∀ v < n, g v < n) ∧
  (∀ v < n, g (f v) = v) ∧
  (∀ v < n, f (g v) = v)

end

public section

theorem IsVertPerm.symm {n : ℕ} {f g : ℕ → ℕ} (h : IsVertPerm n f g) : IsVertPerm n g f :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem IsVertPerm.injOn {n : ℕ} {f g : ℕ → ℕ} (h : IsVertPerm n f g) {u v : ℕ}
    (hu : u < n) (hv : v < n) (heq : f u = f v) : u = v := by
  have := congrArg g heq
  rwa [h.2.2.1 u hu, h.2.2.1 v hv] at this

@[simp] theorem relabelGraph_n (f : ℕ → ℕ) (G : Graph) : (relabelGraph f G).n = G.n := rfl

@[simp] theorem relabelGraph_m (f : ℕ → ℕ) (G : Graph) : (relabelGraph f G).m = G.m := by
  simp [relabelGraph, Graph.m]

@[simp] theorem relabelGraph_size (f : ℕ → ℕ) (G : Graph) : (relabelGraph f G).size = G.size := by
  simp [Graph.size]

theorem relabelGraph_edge (f : ℕ → ℕ) (G : Graph) (j : Fin (relabelGraph f G).m) :
    (relabelGraph f G).edge j =
      (f (G.edge ⟨j.1, by simpa using j.2⟩).1, f (G.edge ⟨j.1, by simpa using j.2⟩).2) := by
  simp only [relabelGraph, Graph.edge, List.getElem_map]; rfl

theorem relabelGraph_isValid {G : Graph} {f : ℕ → ℕ}
    (hG : G.IsValid) (hf : ∀ v < G.n, f v < G.n) : (relabelGraph f G).IsValid := by
  intro e he
  simp only [relabelGraph, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  obtain ⟨h1, h2⟩ := hG e₀ he₀
  exact ⟨hf _ h1, hf _ h2⟩

theorem relabelSociety_isValid {S : Society} {f g : ℕ → ℕ}
    (hS : S.IsValid) (hfg : IsVertPerm S.graph.n f g) : (relabelSociety f S).IsValid := by
  refine ⟨relabelGraph_isValid hS.1 hfg.1, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ hS.2.1
    intro u hu v hv heq
    exact hfg.injOn (hS.2.2 u hu) (hS.2.2 v hv) heq
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact hfg.1 u (hS.2.2 u hu)

theorem relabelGraph_adj_iff {G : Graph} {f g : ℕ → ℕ}
    (hG : G.IsValid) (hfg : IsVertPerm G.n f g) {u v : ℕ} (hu : u < G.n) (hv : v < G.n) :
    (relabelGraph f G).adj.Adj (f u) (f v) ↔ G.adj.Adj u v := by
  constructor
  · rintro ⟨hne, e, he, hj⟩
    simp only [relabelGraph, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    obtain ⟨h1, h2⟩ := hG e₀ he₀
    refine ⟨fun h => hne (congrArg f h), e₀, he₀, ?_⟩
    rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨hfg.injOn h1 hu ha, hfg.injOn h2 hv hb⟩
    · exact Or.inr ⟨hfg.injOn h1 hv ha, hfg.injOn h2 hu hb⟩
  · rintro ⟨hne, e₀, he₀, hj⟩
    refine ⟨fun h => hne (hfg.injOn hu hv h), (f e₀.1, f e₀.2),
      List.mem_map.mpr ⟨e₀, he₀, rfl⟩, ?_⟩
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

theorem relabelGraph_comp {f g : ℕ → ℕ} {G : Graph} (hG : G.IsValid)
    (hfg : ∀ v < G.n, g (f v) = v) :
    relabelGraph g (relabelGraph f G) = G := by
  cases G with
  | mk n edges =>
    simp only [relabelGraph, List.map_map, Graph.mk.injEq, true_and]
    conv_rhs => rw [← List.map_id edges]
    refine List.map_congr_left fun e he => ?_
    obtain ⟨h1, h2⟩ := hG e he
    simp [hfg _ h1, hfg _ h2]

theorem relabelSociety_comp {f g : ℕ → ℕ} {S : Society} (hS : S.IsValid)
    (hfg : ∀ v < S.graph.n, g (f v) = v) :
    relabelSociety g (relabelSociety f S) = S := by
  cases S with
  | mk G Ω =>
    simp only [relabelSociety, Society.mk.injEq]
    refine ⟨relabelGraph_comp hS.1 hfg, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id Ω]
    exact List.map_congr_left fun v hv => hfg v (hS.2.2 v hv)

/-! ### Path and transaction relabeling -/

private lemma relabelPath_first {f : ℕ → ℕ} {P : Path} (hne : P.verts ≠ []) :
    (relabelPath f P).first = f P.first := by
  cases hv : P.verts with
  | nil => exact (hne hv).elim
  | cons a tl => simp [relabelPath, Path.first, hv]

private lemma relabelPath_last {f : ℕ → ℕ} {P : Path} (hne : P.verts ≠ []) :
    (relabelPath f P).last = f P.last := by
  have hgl : ∀ (l : List ℕ) (d : ℕ), l ≠ [] → (l.map f).getLastD (f d) = f (l.getLastD d) := by
    intro l
    induction l with
    | nil => intro _ h; exact (h rfl).elim
    | cons a tl ih =>
      intro d _
      cases tl with
      | nil => simp
      | cons b tl' =>
        change (f a :: (b :: tl').map f).getLastD (f d) = f ((a :: b :: tl').getLastD d)
        rw [List.getLastD_cons, List.getLastD_cons]
        exact ih a (List.cons_ne_nil b tl')
  unfold Path.last relabelPath
  cases hv : P.verts with
  | nil => exact (hne hv).elim
  | cons a tl =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      change (f a :: (b :: tl').map f).getLastD 0 = f ((a :: b :: tl').getLastD 0)
      rw [List.getLastD_cons, List.getLastD_cons]
      exact hgl (b :: tl') a (List.cons_ne_nil b tl')

private lemma relabelPath_inner {f : ℕ → ℕ} (P : Path) :
    (relabelPath f P).inner = P.inner.map f := by
  unfold relabelPath Path.inner
  cases P.verts with
  | nil => simp
  | cons a tl =>
    simp only [List.map_cons, List.tail_cons]
    induction tl with
    | nil => simp
    | cons b tl' ih =>
      cases tl' with
      | nil => simp
      | cons c tl'' =>
        simp only [List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
        congr 1

theorem relabelPath_isPathIn {G : Graph} {V E : Set ℕ} {P : Path} {f g : ℕ → ℕ}
    (hV : ∀ v ∈ V, v < G.n) (hfg : IsVertPerm G.n f g)
    (hP : P.IsPathIn G V E) :
    (relabelPath f P).IsPathIn (relabelGraph f G) (f '' V) E := by
  obtain ⟨hne, hnd, hlen, hmemV, hedges⟩ := hP
  refine ⟨by simp [relabelPath, hne], ?_, by simp [relabelPath, hlen], ?_, ?_⟩
  · refine List.Nodup.map_on ?_ hnd
    intro u hu v hv heq
    exact hfg.injOn (hV u (hmemV u hu)) (hV v (hmemV v hv)) heq
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ⟨u, hmemV u hu, rfl⟩
  · intro ⟨i, hi⟩
    have hi' : i < P.edges.length := hi
    obtain ⟨he_lt, heE, hjoin⟩ := hedges ⟨i, hi'⟩
    have he_lt' : (relabelPath f P).edges[i]'hi < (relabelGraph f G).m := by
      simpa [relabelPath] using he_lt
    refine ⟨he_lt', heE, ?_⟩
    have hv1 : i < P.verts.length := by omega
    have hv2 : i + 1 < P.verts.length := by omega
    have hg1 : (relabelPath f P).verts.getD i 0 = f (P.verts.getD i 0) := by
      dsimp only [relabelPath]
      rw [List.getD_eq_getElem (P.verts.map f) 0 (by simp [hv1]), List.getElem_map,
        List.getD_eq_getElem P.verts 0 hv1]
    have hg2 : (relabelPath f P).verts.getD (i + 1) 0 = f (P.verts.getD (i + 1) 0) := by
      dsimp only [relabelPath]
      rw [List.getD_eq_getElem (P.verts.map f) 0 (by simp [hv2]), List.getElem_map,
        List.getD_eq_getElem P.verts 0 hv2]
    rw [hg1, hg2, relabelGraph_edge]
    rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg f h1, congrArg f h2⟩
    · exact Or.inr ⟨congrArg f h1, congrArg f h2⟩

theorem isSegment_map_image {Ω : List ℕ} {A : Set ℕ} {f : ℕ → ℕ}
    (hA : IsSegment Ω A) : IsSegment (Ω.map f) (f '' A) := by
  obtain ⟨i, len, hlen, rfl⟩ := hA
  refine ⟨i, len, by simpa using hlen, ?_⟩
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
    have hΩpos : 0 < Ω.length := by omega
    have hmod : (i + j) % Ω.length < Ω.length := Nat.mod_lt _ hΩpos
    refine ⟨j, hj, ?_⟩
    rw [List.length_map, List.getD_eq_getElem (Ω.map f) 0 (by simpa using hmod), List.getElem_map,
      List.getD_eq_getElem Ω 0 hmod]
  · rintro ⟨j, hj, rfl⟩
    have hΩpos : 0 < Ω.length := by omega
    have hmod : (i + j) % Ω.length < Ω.length := Nat.mod_lt _ hΩpos
    refine ⟨Ω.getD ((i + j) % Ω.length) 0, ⟨j, hj, rfl⟩, ?_⟩
    rw [List.length_map, List.getD_eq_getElem (Ω.map f) 0 (by simpa using hmod), List.getElem_map,
      List.getD_eq_getElem Ω 0 hmod]

theorem relabelTransaction_isTransactionIn {G : Graph} {V E : Set ℕ} {Ω : List ℕ} {T : Transaction}
    {f g : ℕ → ℕ} (hV : ∀ v ∈ V, v < G.n) (hΩ : ∀ v ∈ Ω, v < G.n)
    (hfg : IsVertPerm G.n f g)
    (hT : T.IsTransactionIn G V E Ω) :
    (relabelTransaction f T).IsTransactionIn (relabelGraph f G) (f '' V) E (Ω.map f) := by
  obtain ⟨hpaths, hdisj, A, B, hA, hB, hAB, hends⟩ := hT
  refine ⟨?_, ?_, f '' A, f '' B, isSegment_map_image hA, isSegment_map_image hB, ?_, ?_⟩
  · intro P' hP'
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
    obtain ⟨hPin, hprop⟩ := hpaths P hP
    refine ⟨relabelPath_isPathIn hV hfg hPin, fun v hv hmem => ?_⟩
    rw [relabelPath_inner] at hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨w, hw, hfw⟩ := List.mem_map.mp hmem
    have hu_in_V : u ∈ V := hPin.2.2.2.1 u (by
      have := List.dropLast_subset _ hu
      cases hvs : P.verts with
      | nil => exact (hPin.1 hvs).elim
      | cons a tl =>
        rw [hvs, List.tail_cons] at this; exact List.mem_cons_of_mem a this)
    have heq := hfg.injOn (hΩ w hw) (hV u hu_in_V) hfw
    exact hprop u hu (heq ▸ hw)
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij v hvi hvj
    have hi' : i < T.paths.length := by simpa [relabelTransaction] using hi
    have hj' : j < T.paths.length := by simpa [relabelTransaction] using hj
    have hij' : (⟨i, hi'⟩ : Fin T.paths.length) ≠ ⟨j, hj'⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
    simp only [relabelTransaction, Fin.getElem_fin, List.getElem_map, relabelPath, List.mem_map] at hvi hvj
    obtain ⟨u1, hu1, rfl⟩ := hvi
    obtain ⟨u2, hu2, hfu⟩ := hvj
    have hu1_lt := hV u1 ((hpaths _ (List.getElem_mem hi')).1.2.2.2.1 u1 hu1)
    have hu2_lt := hV u2 ((hpaths _ (List.getElem_mem hj')).1.2.2.2.1 u2 hu2)
    have hEq := hfg.injOn hu2_lt hu1_lt hfu
    exact hdisj ⟨i, hi'⟩ ⟨j, hj'⟩ hij' u1 hu1 (hEq ▸ hu2)
  · rw [Set.disjoint_left]
    rintro _ ⟨u1, hu1, rfl⟩ ⟨u2, hu2, hfu⟩
    have hu1_mem : u1 ∈ Ω := by
      obtain ⟨i, len, hlen, rfl⟩ := hA
      obtain ⟨j, hj, rfl⟩ := hu1
      have hpos : 0 < Ω.length := by omega
      have hmod := Nat.mod_lt (i + j) hpos
      rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
    have hu2_mem : u2 ∈ Ω := by
      obtain ⟨i, len, hlen, rfl⟩ := hB
      obtain ⟨j, hj, rfl⟩ := hu2
      have hpos : 0 < Ω.length := by omega
      have hmod := Nat.mod_lt (i + j) hpos
      rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
    have hEq := hfg.injOn (hΩ u2 hu2_mem) (hΩ u1 hu1_mem) hfu
    exact Set.disjoint_left.mp hAB hu1 (hEq ▸ hu2)
  · intro P' hP'
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
    have hne := (hpaths P hP).1.1
    rw [relabelPath_first hne, relabelPath_last hne]
    rcases hends P hP with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact Or.inl ⟨⟨P.first, ha, rfl⟩, ⟨P.last, hb, rfl⟩⟩
    · exact Or.inr ⟨⟨P.first, hb, rfl⟩, ⟨P.last, ha, rfl⟩⟩

theorem relabelTransaction_isImproperTransaction {S : Society} {T : Transaction} {f g : ℕ → ℕ}
    (hS : S.IsValid) (hfg : IsVertPerm S.graph.n f g)
    (hT : T.IsImproperTransaction S) :
    (relabelTransaction f T).IsImproperTransaction (relabelSociety f S) := by
  obtain ⟨hpaths, hdisj, A, B, hA, hB, hAB, hends⟩ := hT
  have himg : f '' {v | v < S.graph.n} = {v | v < (relabelGraph f S.graph).n} := by
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, relabelGraph_n]
    exact ⟨fun ⟨u, hu, hfu⟩ => hfu ▸ hfg.1 u hu, fun hv => ⟨g v, hfg.2.1 v hv, hfg.2.2.2 v hv⟩⟩
  refine ⟨?_, ?_, f '' A, f '' B, isSegment_map_image hA, isSegment_map_image hB, ?_, ?_⟩
  · intro P' hP'
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
    have h := relabelPath_isPathIn (V := {v | v < S.graph.n}) (fun _ hv => hv) hfg (hpaths P hP)
    rw [himg] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i => by
      obtain ⟨hlt, hmem, hj⟩ := h.2.2.2.2 i
      exact ⟨hlt, by simpa [relabelSociety] using hmem, hj⟩⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij v hvi hvj
    have hi' : i < T.paths.length := by simpa [relabelTransaction] using hi
    have hj' : j < T.paths.length := by simpa [relabelTransaction] using hj
    have hij' : (⟨i, hi'⟩ : Fin T.paths.length) ≠ ⟨j, hj'⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
    simp only [relabelTransaction, Fin.getElem_fin, List.getElem_map, relabelPath, List.mem_map] at hvi hvj
    obtain ⟨u1, hu1, rfl⟩ := hvi
    obtain ⟨u2, hu2, hfu⟩ := hvj
    have hu1_lt : u1 < S.graph.n := (hpaths _ (List.getElem_mem hi')).2.2.2.1 u1 hu1
    have hu2_lt : u2 < S.graph.n := (hpaths _ (List.getElem_mem hj')).2.2.2.1 u2 hu2
    exact hdisj ⟨i, hi'⟩ ⟨j, hj'⟩ hij' u1 hu1 ((hfg.injOn hu2_lt hu1_lt hfu) ▸ hu2)
  · rw [Set.disjoint_left]
    rintro _ ⟨u1, hu1, rfl⟩ ⟨u2, hu2, hfu⟩
    have hu1_mem : u1 ∈ S.sites := by
      obtain ⟨i, len, hlen, rfl⟩ := hA; obtain ⟨j, hj, rfl⟩ := hu1
      have hpos : 0 < S.sites.length := by omega
      have hmod := Nat.mod_lt (i + j) hpos
      rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
    have hu2_mem : u2 ∈ S.sites := by
      obtain ⟨i, len, hlen, rfl⟩ := hB; obtain ⟨j, hj, rfl⟩ := hu2
      have hpos : 0 < S.sites.length := by omega
      have hmod := Nat.mod_lt (i + j) hpos
      rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
    exact Set.disjoint_left.mp hAB hu1 ((hfg.injOn (hS.2.2 u2 hu2_mem) (hS.2.2 u1 hu1_mem) hfu) ▸ hu2)
  · intro P' hP'
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
    have hne := (hpaths P hP).1
    rw [relabelPath_first hne, relabelPath_last hne]
    rcases hends P hP with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact Or.inl ⟨⟨P.first, ha, rfl⟩, ⟨P.last, hb, rfl⟩⟩
    · exact Or.inr ⟨⟨P.first, hb, rfl⟩, ⟨P.last, ha, rfl⟩⟩

private lemma idxOf_map_of_injOn {Ω : List ℕ} {f g : ℕ → ℕ} {n : ℕ}
    (hΩ : ∀ v ∈ Ω, v < n) (hfg : IsVertPerm n f g) {x : ℕ} (hx : x ∈ Ω) :
    (Ω.map f).idxOf (f x) = Ω.idxOf x := by
  induction Ω with
  | nil => simp at hx
  | cons a tl ih =>
    simp only [List.map_cons, List.idxOf_cons]
    have ha : a < n := hΩ a (List.mem_cons_self ..)
    have htl : ∀ v ∈ tl, v < n := fun v hv => hΩ v (List.mem_cons_of_mem a hv)
    have hx_lt : x < n := hΩ x hx
    by_cases hax : a = x
    · subst hax; simp
    · have hfax : f a ≠ f x := fun h => hax (hfg.injOn ha hx_lt h)
      have hx_tl : x ∈ tl := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      simp [beq_false_of_ne hax, beq_false_of_ne hfax, ih htl hx_tl]

theorem relabelTransaction_isCrooked {S : Society} {T : Transaction} {f g : ℕ → ℕ}
    (hS : S.IsValid) (hfg : IsVertPerm S.graph.n f g)
    (hT : T.IsImproperTransaction S) (hcr : T.IsCrooked S.sites) :
    (relabelTransaction f T).IsCrooked (relabelSociety f S).sites := by
  have hseg : ∀ {A : Set ℕ}, IsSegment S.sites A → ∀ {v : ℕ}, v ∈ A → v ∈ S.sites := by
    intro A ⟨i, len, hlen, hAeq⟩ v hv
    rw [hAeq] at hv; obtain ⟨j, hj, hEq⟩ := hv
    have hpos : 0 < S.sites.length := by omega
    have hmod := Nat.mod_lt (i + j) hpos
    rw [← hEq, List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
  have hends_mem : ∀ z ∈ T.ends, z ∈ S.sites := by
    intro z hz
    simp only [Transaction.ends, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hz
    obtain ⟨P, hP, rfl | rfl⟩ := hz
    · obtain ⟨A, B, hA, hB, _, hends⟩ := hT.2.2
      rcases hends P hP with ⟨ha, _⟩ | ⟨hb, _⟩
      · exact hseg hA ha
      · exact hseg hB hb
    · obtain ⟨A, B, hA, hB, _, hends⟩ := hT.2.2
      rcases hends P hP with ⟨_, hb⟩ | ⟨_, ha⟩
      · exact hseg hB hb
      · exact hseg hA ha
  have hends_map : (relabelTransaction f T).ends = T.ends.map f := by
    simp only [Transaction.ends, relabelTransaction, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun P hP => ?_
    have hne := (hT.1 P hP).1
    simp [relabelPath_first hne, relabelPath_last hne]
  intro P' hP' hcons
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
  have hne := (hT.1 P hP).1
  have hP1 : P.first ∈ S.sites := hends_mem P.first
    (List.mem_flatMap.mpr ⟨P, hP, by simp⟩)
  have hP2 : P.last ∈ S.sites := hends_mem P.last
    (List.mem_flatMap.mpr ⟨P, hP, by simp⟩)
  apply hcr P hP
  simp only [ConsecutiveIn, relabelSociety, relabelPath_first hne, relabelPath_last hne,
    hends_map, idxOf_map_of_injOn hS.2.2 hfg hP1, idxOf_map_of_injOn hS.2.2 hfg hP2] at hcons
  rcases hcons with h1 | h2
  · left; intro z hz
    have := h1 (f z) (List.mem_map_of_mem hz)
    rwa [idxOf_map_of_injOn hS.2.2 hfg (hends_mem z hz)] at this
  · right; intro z hz
    have := h2 (f z) (List.mem_map_of_mem hz)
    rwa [idxOf_map_of_injOn hS.2.2 hfg (hends_mem z hz)] at this

theorem relabelSociety_improperCrooked_iff {S : Society} {f g : ℕ → ℕ} {u : ℕ}
    (hS : S.IsValid) (hfg : IsVertPerm S.graph.n f g) :
    (∃ T : Transaction, T.IsImproperTransaction (relabelSociety f S) ∧
        T.IsCrooked (relabelSociety f S).sites ∧ T.paths.length = u) ↔
    (∃ T : Transaction, T.IsImproperTransaction S ∧ T.IsCrooked S.sites ∧ T.paths.length = u) := by
  constructor
  · rintro ⟨T, hT, hcr, hlen⟩
    have hS' := relabelSociety_isValid hS hfg
    have hT' := relabelTransaction_isImproperTransaction hS' hfg.symm hT
    have hcr' := relabelTransaction_isCrooked hS' hfg.symm hT hcr
    rw [relabelSociety_comp hS hfg.2.2.1] at hT' hcr'
    exact ⟨relabelTransaction g T, hT', hcr', by simpa [relabelTransaction] using hlen⟩
  · rintro ⟨T, hT, hcr, hlen⟩
    exact ⟨relabelTransaction f T,
      relabelTransaction_isImproperTransaction hS hfg hT,
      relabelTransaction_isCrooked hS hfg hT hcr,
      by simpa [relabelTransaction] using hlen⟩

/-! ### Rendition relabeling -/

theorem relabelRendition_isRendition {S : Society} {R : Rendition} {f g : ℕ → ℕ}
    (hfg : IsVertPerm S.graph.n f g) (hR : R.IsRendition S) :
    (relabelRendition f R).IsRendition (relabelSociety f S) := by
  obtain ⟨hM, heul, hNlt, ⟨ho, hAout⟩, hcells, hnotOut, hdisjF, hce, hedgeUniq, hvCov, hnodeP, htwoC⟩ := hR
  have hM' : (R.map.relabel f).IsValid := by
    refine ⟨hM.1, fun z => ⟨congrArg (Option.map f) (hM.2.1 z).1,
      congrArg (Option.map f) (hM.2.1 z).2⟩, ?_⟩
    intro a b v ha hb
    dsimp only [NodeMap.relabel] at ha hb
    cases hla : R.map.lab a with
    | none => simp [hla] at ha
    | some u₁ =>
      cases hlb : R.map.lab b with
      | none => simp [hlb] at hb
      | some u₂ =>
        simp only [hla, hlb, Option.map_some, Option.some.injEq] at ha hb
        have hu1 : u₁ < S.graph.n := hNlt u₁ ⟨a, hla⟩
        have hu2 : u₂ < S.graph.n := hNlt u₂ ⟨b, hlb⟩
        have hu : u₁ = u₂ := hfg.injOn hu1 hu2 (ha.trans hb.symm)
        exact hM.2.2 a b u₁ hla (hu ▸ hlb)
  refine ⟨hM', heul, ?_, ⟨ho, NodeMap.relabel_appearsAround hAout f⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := (NodeMap.relabel_isNode_iff R.map f v).mp hv
    exact hfg.1 u (hNlt u hu)
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hnd, hpv, hvlt, hf, hAp⟩ := hcells c hc
    refine ⟨?_, ?_, ?_, hf, NodeMap.relabel_appearsAround hAp f⟩
    · refine List.Nodup.map_on ?_ hnd
      intro u hu v hv heq
      exact hfg.injOn (hvlt u (hpv u hu)) (hvlt v (hpv v hv)) heq
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact List.mem_map_of_mem (hpv u hu)
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact hfg.1 u (hvlt u hu)
  · intro c' hc' hcF hoF
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact hnotOut c hc hcF hoF
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij hiF hjF
    have hi' : i < R.cells.length := by simpa [relabelRendition] using hi
    have hj' : j < R.cells.length := by simpa [relabelRendition] using hj
    have hij' : (⟨i, hi'⟩ : Fin R.cells.length) ≠ ⟨j, hj'⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
    simp only [relabelRendition, Fin.getElem_fin, List.getElem_map, relabelCell] at hiF hjF ⊢
    exact hdisjF ⟨i, hi'⟩ ⟨j, hj'⟩ hij' hiF hjF
  · intro c' hc' j hj
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hjm, h1, h2⟩ := hce c hc j hj
    refine ⟨by simpa [relabelSociety] using hjm, ?_, ?_⟩
    · dsimp only [relabelSociety]; rw [relabelGraph_edge]; exact List.mem_map_of_mem h1
    · dsimp only [relabelSociety]; rw [relabelGraph_edge]; exact List.mem_map_of_mem h2
  · intro j hj
    have hj' : j < S.graph.m := by simpa [relabelSociety] using hj
    obtain ⟨i, hi_mem, hi_uniq⟩ := hedgeUniq j hj'
    refine ⟨⟨i.1, by simp [relabelRendition, i.2]⟩,
      by simp only [relabelRendition, Fin.getElem_fin, List.getElem_map, relabelCell]; exact hi_mem, ?_⟩
    intro ⟨i', hi'_bd⟩ hi'
    have hi'_lt : i' < R.cells.length := by simpa [relabelRendition] using hi'_bd
    have hmem : j ∈ (R.cells[i']'hi'_lt).edges := by
      simp only [relabelRendition, Fin.getElem_fin, List.getElem_map, relabelCell] at hi'
      exact hi'
    exact Fin.ext (Fin.mk.inj (hi_uniq ⟨i', hi'_lt⟩ hmem))
  · intro v hv
    have hgv : g v < S.graph.n := hfg.2.1 v hv
    rcases hvCov (g v) hgv with hnode | ⟨c, hc, hmem⟩
    · left
      exact (NodeMap.relabel_isNode_iff R.map f v).mpr ⟨g v, hnode, hfg.2.2.2 v hv⟩
    · right
      exact ⟨relabelCell f c, List.mem_map_of_mem hc,
        List.mem_map.mpr ⟨g v, hmem, hfg.2.2.2 v hv⟩⟩
  · intro c' hc' v hv hnode
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hv
    obtain ⟨u2, hu2, hfu⟩ := (NodeMap.relabel_isNode_iff R.map f (f u1)).mp hnode
    have hu1_lt := (hcells c hc).2.2.1 u1 hu1
    have hu2_lt := hNlt u2 hu2
    have hEq := hfg.injOn hu2_lt hu1_lt hfu
    exact List.mem_map_of_mem (hnodeP c hc u1 hu1 (hEq ▸ hu2))
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij v hvi hvj
    have hi' : i < R.cells.length := by simpa [relabelRendition] using hi
    have hj' : j < R.cells.length := by simpa [relabelRendition] using hj
    have hij' : (⟨i, hi'⟩ : Fin R.cells.length) ≠ ⟨j, hj'⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
    simp only [relabelRendition, Fin.getElem_fin, List.getElem_map, relabelCell, List.mem_map] at hvi hvj
    obtain ⟨u1, hu1, rfl⟩ := hvi
    obtain ⟨u2, hu2, hfu⟩ := hvj
    have hu1_lt := (hcells _ (List.getElem_mem hi')).2.2.1 u1 hu1
    have hu2_lt := (hcells _ (List.getElem_mem hj')).2.2.1 u2 hu2
    have hEq := hfg.injOn hu2_lt hu1_lt hfu
    exact (NodeMap.relabel_isNode_iff R.map f (f u1)).mpr
      ⟨u1, htwoC ⟨i, hi'⟩ ⟨j, hj'⟩ hij' u1 hu1 (hEq ▸ hu2), rfl⟩

theorem relabelRendition_isCylindrical {f : ℕ → ℕ} {R : Rendition} (h : R.IsCylindrical) :
    (relabelRendition f R).IsCylindrical := by
  refine ⟨by simpa [relabelRendition] using h.1, fun ⟨i, hi⟩ hne => ?_⟩
  have hi' : i < R.cells.length := by simpa [relabelRendition] using hi
  simpa [relabelRendition, relabelCell] using h.2 ⟨i, hi'⟩ hne

theorem relabelRendition_isOrdinary {f : ℕ → ℕ} {R : Rendition} (h : R.IsOrdinary) :
    (relabelRendition f R).IsOrdinary := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  simpa [relabelCell] using h c hc

theorem relabelRendition_depthAtMost {S : Society} {R : Rendition} {f g : ℕ → ℕ} {d : ℕ}
    (hS : S.IsValid) (hfg : IsVertPerm S.graph.n f g)
    (hR : R.IsRendition S) (hd : R.DepthAtMost S d) :
    (relabelRendition f R).DepthAtMost (relabelSociety f S) d := by
  intro c' hc' h4 T hT
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  have h4' : 4 ≤ c.ports.length := by simpa [relabelCell] using h4
  have hS' := relabelSociety_isValid hS hfg
  have hcv : ∀ v ∈ (relabelCell f c).verts, v < (relabelGraph f S.graph).n := by
    intro v hv; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact hfg.1 u ((hR.2.2.2.2.1 c hc).2.2.1 u hu)
  have hcp : ∀ v ∈ (relabelCell f c).ports, v < (relabelGraph f S.graph).n := by
    intro v hv; exact hcv v (by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact List.mem_map_of_mem ((hR.2.2.2.2.1 c hc).2.1 u hu))
  have hT_back := relabelTransaction_isTransactionIn (f := g) (g := f) hcv hcp hfg.symm hT
  have hgV : g '' {v | v ∈ (relabelCell f c).verts} = {v | v ∈ c.verts} := by
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, relabelCell, List.mem_map]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rwa [hfg.2.2.1 u ((hR.2.2.2.2.1 c hc).2.2.1 u hu)]
    · intro hv
      exact ⟨f v, ⟨v, hv, rfl⟩, hfg.2.2.1 v ((hR.2.2.2.2.1 c hc).2.2.1 v hv)⟩
  have hgP : (relabelCell f c).ports.map g = c.ports := by
    simp only [relabelCell, List.map_map]
    conv_rhs => rw [← List.map_id c.ports]
    exact List.map_congr_left fun u hu =>
      hfg.2.2.1 u ((hR.2.2.2.2.1 c hc).2.2.1 u ((hR.2.2.2.2.1 c hc).2.1 u hu))
  change Transaction.IsTransactionIn (relabelGraph g (relabelGraph f S.graph))
    (g '' {v | v ∈ (relabelCell f c).verts}) {j | j ∈ (relabelCell f c).edges}
    ((relabelCell f c).ports.map g) (relabelTransaction g T) at hT_back
  rw [relabelGraph_comp hS.1 hfg.2.2.1, hgV, hgP] at hT_back
  have hle := hd c hc h4' (relabelTransaction g T) hT_back
  simpa [relabelTransaction] using hle

theorem relabelSociety_hasOrdinaryRendition_iff {S : Society} {f g : ℕ → ℕ}
    (hS : S.IsValid) (hfg : IsVertPerm S.graph.n f g) :
    (relabelSociety f S).HasOrdinaryRendition ↔ S.HasOrdinaryRendition := by
  constructor
  · rintro ⟨R, hR, hOrd⟩
    have hR' := relabelRendition_isRendition (S := relabelSociety f S) (by simpa [relabelSociety] using hfg.symm) hR
    rw [relabelSociety_comp hS hfg.2.2.1] at hR'
    exact ⟨relabelRendition g R, hR', relabelRendition_isOrdinary hOrd⟩
  · rintro ⟨R, hR, hOrd⟩
    exact ⟨relabelRendition f R, relabelRendition_isRendition hfg hR, relabelRendition_isOrdinary hOrd⟩

theorem relabelSociety_hasProperCross_iff {S : Society} {f g : ℕ → ℕ}
    (hS : S.IsValid) (hfg : IsVertPerm S.graph.n f g) :
    (relabelSociety f S).HasProperCross ↔ S.HasProperCross := by
  have hS' := relabelSociety_isValid hS hfg
  rw [← not_iff_not]
  have h1 := lemma_8_3_iff hS'
  have h2 := lemma_8_3_iff hS
  rw [← h1, ← h2]
  exact relabelSociety_hasOrdinaryRendition_iff hS hfg

/-! ## Section 2: Simple-shadow to multigraph cylindrical rendition lift -/

/-- Add a single 1-terminal loop cell at vertex `v` (which must be a node of `R.map`) carrying edge
list `es`, using `NodeMap.addLoop` on an arbitrary flag labeled `v`. -/
private noncomputable def addNodeLoopCell (R : Rendition) (v : ℕ) (es : List ℕ)
    (x : Fin R.map.F) : Rendition where
  map := R.map.addLoop x
  outer := R.outer
  cells := R.cells ++ [⟨[v], [v], es, R.map.F + 2⟩]
  center := R.center

private theorem addNodeLoopCell_step {S : Society} {R : Rendition} {v : ℕ} {es : List ℕ}
    {x : Fin R.map.F} {d : ℕ} (hS_v : v < S.graph.n)
    (hx : R.map.lab x = some v)
    (hv_not_cell : ∀ c ∈ R.cells, v ∉ c.verts)
    (hes : ∀ j ∈ es, ∃ h : j < S.graph.m, (S.graph.edge ⟨j, h⟩).1 = v ∧ (S.graph.edge ⟨j, h⟩).2 = v)
    (hes_new : ∀ j ∈ es, ∀ c ∈ R.cells, j ∉ c.edges)
    (hM : R.map.IsValid) (heul : R.map.eulerChar = 2) (hNlt : ∀ u, R.map.IsNode u → u < S.graph.n)
    (hOut : ∃ h : R.outer < R.map.F, R.map.AppearsAround ⟨R.outer, h⟩ S.sites)
    (hCells : ∀ c ∈ R.cells, c.ports.Nodup ∧ (∀ u ∈ c.ports, u ∈ c.verts) ∧
      (∀ u ∈ c.verts, u < S.graph.n) ∧ ∃ h : c.face < R.map.F, R.map.AppearsAround ⟨c.face, h⟩ c.ports)
    (hNotOut : ∀ c ∈ R.cells, ∀ (hc : c.face < R.map.F) (ho : R.outer < R.map.F),
      ¬ R.map.SameFace ⟨c.face, hc⟩ ⟨R.outer, ho⟩)
    (hDisjF : ∀ i j : Fin R.cells.length, i ≠ j → ∀ (hi : R.cells[i].face < R.map.F)
      (hj : R.cells[j].face < R.map.F), ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩)
    (hCE : ∀ c ∈ R.cells, ∀ j ∈ c.edges, ∃ h : j < S.graph.m,
      (S.graph.edge ⟨j, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨j, h⟩).2 ∈ c.verts)
    (hDisjE : ∀ i j : Fin R.cells.length, i ≠ j → ∀ e ∈ R.cells[i].edges, e ∉ R.cells[j].edges)
    (hVCov : ∀ u < S.graph.n, R.map.IsNode u ∨ ∃ c ∈ R.cells, u ∈ c.verts)
    (hNodeP : ∀ c ∈ R.cells, ∀ u ∈ c.verts, R.map.IsNode u → u ∈ c.ports)
    (hTwoC : ∀ i j : Fin R.cells.length, i ≠ j →
      ∀ u ∈ R.cells[i].verts, u ∈ R.cells[j].verts → R.map.IsNode u)
    (hCyl : R.IsCylindrical) (hDep : R.DepthAtMost S d) :
    let R' := addNodeLoopCell R v es x
    R'.map.IsValid ∧ R'.map.eulerChar = 2 ∧ (∀ u, R'.map.IsNode u → u < S.graph.n) ∧
    (∃ h : R'.outer < R'.map.F, R'.map.AppearsAround ⟨R'.outer, h⟩ S.sites) ∧
    (∀ c ∈ R'.cells, c.ports.Nodup ∧ (∀ u ∈ c.ports, u ∈ c.verts) ∧
      (∀ u ∈ c.verts, u < S.graph.n) ∧ ∃ h : c.face < R'.map.F, R'.map.AppearsAround ⟨c.face, h⟩ c.ports) ∧
    (∀ c ∈ R'.cells, ∀ (hc : c.face < R'.map.F) (ho : R'.outer < R'.map.F),
      ¬ R'.map.SameFace ⟨c.face, hc⟩ ⟨R'.outer, ho⟩) ∧
    (∀ i j : Fin R'.cells.length, i ≠ j → ∀ (hi : R'.cells[i].face < R'.map.F)
      (hj : R'.cells[j].face < R'.map.F), ¬ R'.map.SameFace ⟨R'.cells[i].face, hi⟩ ⟨R'.cells[j].face, hj⟩) ∧
    (∀ c ∈ R'.cells, ∀ j ∈ c.edges, ∃ h : j < S.graph.m,
      (S.graph.edge ⟨j, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨j, h⟩).2 ∈ c.verts) ∧
    (∀ i j : Fin R'.cells.length, i ≠ j → ∀ e ∈ R'.cells[i].edges, e ∉ R'.cells[j].edges) ∧
    (∀ u < S.graph.n, R'.map.IsNode u ∨ ∃ c ∈ R'.cells, u ∈ c.verts) ∧
    (∀ c ∈ R'.cells, ∀ u ∈ c.verts, R'.map.IsNode u → u ∈ c.ports) ∧
    (∀ i j : Fin R'.cells.length, i ≠ j →
      ∀ u ∈ R'.cells[i].verts, u ∈ R'.cells[j].verts → R'.map.IsNode u) ∧
    R'.IsCylindrical ∧ R'.DepthAtMost S d := by
  dsimp only
  let R' := addNodeLoopCell R v es x
  obtain ⟨ho, hAout⟩ := hOut
  have hM' := R.map.addLoop_isValid hM x
  have heul' := (R.map.addLoop_eulerChar hM x).trans heul
  have hF' : R'.map.F = R.map.F + 4 := rfl
  have ho' : R.outer < R'.map.F := by rw [hF']; omega
  have hf2 : R.map.F + 2 < R'.map.F := by rw [hF']; omega
  refine ⟨hM', heul', fun u hu => hNlt u ((R.map.addLoop_isNode_iff x u).mp hu),
    ⟨ho', R.map.addLoop_appearsAround_all hM x ⟨R.outer, ho⟩ hAout⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨hnd, hpv, hvlt, hf, hAp⟩ := hCells c hc
      exact ⟨hnd, hpv, hvlt, by rw [hF']; omega,
        R.map.addLoop_appearsAround_all hM x ⟨c.face, hf⟩ hAp⟩
    · simp only [List.mem_singleton] at hc; subst hc
      exact ⟨List.nodup_singleton v, fun _ h => h,
        fun u hu => by simp only [List.mem_singleton] at hu; exact hu ▸ hS_v,
        hf2, R.map.addLoop_monogon_appearsAround_singleton x hx⟩
  · intro c hc hcF hoF
    rcases List.mem_append.mp hc with hc | hc
    · have hcOld : c.face < R.map.F := (hCells c hc).2.2.2.1
      intro hsf
      exact hNotOut c hc hcOld ho
        ((Map.sameFace_addLoop_old_iff hM.1 x (u := ⟨c.face, hcOld⟩) (v := ⟨R.outer, ho⟩)).mp hsf)
    · simp only [List.mem_singleton] at hc; subst hc
      exact Map.addLoop_not_sameFace_new2_old hM.1 x ⟨R.outer, ho⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij hiF hjF
    have hlen : (addNodeLoopCell R v es x).cells.length = R.cells.length + 1 := by simp [addNodeLoopCell]
    simp only [Fin.getElem_fin] at hiF hjF
    by_cases hil : i < R.cells.length <;> by_cases hjl : j < R.cells.length
    · have hiOld : R.cells[i].face < R.map.F := (hCells _ (List.getElem_mem hil)).2.2.2.1
      have hjOld : R.cells[j].face < R.map.F := (hCells _ (List.getElem_mem hjl)).2.2.2.1
      have hij' : (⟨i, hil⟩ : Fin R.cells.length) ≠ ⟨j, hjl⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
      intro hsf; simp only [Fin.getElem_fin] at hsf
      have h1 : ((addNodeLoopCell R v es x).cells[i]'hi).face = R.cells[i].face := by
        simp [addNodeLoopCell, List.getElem_append_left hil]
      have h2 : ((addNodeLoopCell R v es x).cells[j]'hj).face = R.cells[j].face := by
        simp [addNodeLoopCell, List.getElem_append_left hjl]
      have hf1 : (⟨((addNodeLoopCell R v es x).cells[i]'hi).face, hiF⟩ : Fin (R.map.toMap.addLoop x).F) =
          R.map.oldFlag ⟨R.cells[i].face, hiOld⟩ := Fin.ext h1
      have hf2 : (⟨((addNodeLoopCell R v es x).cells[j]'hj).face, hjF⟩ : Fin (R.map.toMap.addLoop x).F) =
          R.map.oldFlag ⟨R.cells[j].face, hjOld⟩ := Fin.ext h2
      have hsf' : (R.map.toMap.addLoop x).SameFace (R.map.oldFlag ⟨R.cells[i].face, hiOld⟩)
          (R.map.oldFlag ⟨R.cells[j].face, hjOld⟩) := hf1 ▸ hf2 ▸ hsf
      exact hDisjF ⟨i, hil⟩ ⟨j, hjl⟩ hij' hiOld hjOld
        ((Map.sameFace_addLoop_old_iff hM.1 x).mp hsf')
    · have hjEq : j = R.cells.length := by omega
      have hiOld : R.cells[i].face < R.map.F := (hCells _ (List.getElem_mem hil)).2.2.2.1
      intro hsf; simp only [Fin.getElem_fin] at hsf
      have h1 : ((addNodeLoopCell R v es x).cells[i]'hi).face = R.cells[i].face := by
        simp [addNodeLoopCell, List.getElem_append_left hil]
      have h2 : ((addNodeLoopCell R v es x).cells[j]'hj).face = R.map.F + 2 := by
        simp [addNodeLoopCell, hjEq]
      have hf1 : (⟨((addNodeLoopCell R v es x).cells[i]'hi).face, hiF⟩ : Fin (R.map.toMap.addLoop x).F) =
          R.map.oldFlag ⟨R.cells[i].face, hiOld⟩ := Fin.ext h1
      have hf2 : (⟨((addNodeLoopCell R v es x).cells[j]'hj).face, hjF⟩ : Fin (R.map.toMap.addLoop x).F) =
          R.map.newFlag2 := Fin.ext h2
      have hsf' : (R.map.toMap.addLoop x).SameFace R.map.newFlag2 (R.map.oldFlag ⟨R.cells[i].face, hiOld⟩) :=
        (hf1 ▸ hf2 ▸ hsf).symm
      exact Map.addLoop_not_sameFace_new2_old hM.1 x ⟨R.cells[i].face, hiOld⟩ hsf'
    · have hiEq : i = R.cells.length := by omega
      have hjOld : R.cells[j].face < R.map.F := (hCells _ (List.getElem_mem hjl)).2.2.2.1
      intro hsf; simp only [Fin.getElem_fin] at hsf
      have h1 : ((addNodeLoopCell R v es x).cells[i]'hi).face = R.map.F + 2 := by
        simp [addNodeLoopCell, hiEq]
      have h2 : ((addNodeLoopCell R v es x).cells[j]'hj).face = R.cells[j].face := by
        simp [addNodeLoopCell, List.getElem_append_left hjl]
      have hf1 : (⟨((addNodeLoopCell R v es x).cells[i]'hi).face, hiF⟩ : Fin (R.map.toMap.addLoop x).F) =
          R.map.newFlag2 := Fin.ext h1
      have hf2 : (⟨((addNodeLoopCell R v es x).cells[j]'hj).face, hjF⟩ : Fin (R.map.toMap.addLoop x).F) =
          R.map.oldFlag ⟨R.cells[j].face, hjOld⟩ := Fin.ext h2
      have hsf' : (R.map.toMap.addLoop x).SameFace R.map.newFlag2 (R.map.oldFlag ⟨R.cells[j].face, hjOld⟩) :=
        hf1 ▸ hf2 ▸ hsf
      exact Map.addLoop_not_sameFace_new2_old hM.1 x ⟨R.cells[j].face, hjOld⟩ hsf'
    · exfalso; exact hij (Fin.ext (show i = j by omega))
  · intro c hc j hj
    rcases List.mem_append.mp hc with hc | hc
    · exact hCE c hc j hj
    · simp only [List.mem_singleton] at hc; subst hc
      obtain ⟨hlt, h1, h2⟩ := hes j hj
      exact ⟨hlt, by simp [h1], by simp [h2]⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij e hei hej
    have hlen : (addNodeLoopCell R v es x).cells.length = R.cells.length + 1 := by simp [addNodeLoopCell]
    simp only [Fin.getElem_fin] at hei hej
    by_cases hil : i < R.cells.length <;> by_cases hjl : j < R.cells.length
    · have h1 : R'.cells[i] = R.cells[i] := by simp [R', addNodeLoopCell, List.getElem_append_left hil]
      have h2 : R'.cells[j] = R.cells[j] := by simp [R', addNodeLoopCell, List.getElem_append_left hjl]
      change e ∈ R'.cells[i].edges at hei; change e ∈ R'.cells[j].edges at hej
      rw [h1] at hei; rw [h2] at hej
      exact hDisjE ⟨i, hil⟩ ⟨j, hjl⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) e hei hej
    · have hjEq : j = R.cells.length := by omega
      have h1 : R'.cells[i] = R.cells[i] := by simp [R', addNodeLoopCell, List.getElem_append_left hil]
      have h2 : R'.cells[j] = ⟨[v], [v], es, R.map.F + 2⟩ := by simp [R', addNodeLoopCell, hjEq]
      change e ∈ R'.cells[i].edges at hei; change e ∈ R'.cells[j].edges at hej
      rw [h1] at hei; rw [h2] at hej
      exact hes_new e hej _ (List.getElem_mem hil) hei
    · have hiEq : i = R.cells.length := by omega
      have h1 : R'.cells[i] = ⟨[v], [v], es, R.map.F + 2⟩ := by simp [R', addNodeLoopCell, hiEq]
      have h2 : R'.cells[j] = R.cells[j] := by simp [R', addNodeLoopCell, List.getElem_append_left hjl]
      change e ∈ R'.cells[i].edges at hei; change e ∈ R'.cells[j].edges at hej
      rw [h1] at hei; rw [h2] at hej
      exact hes_new e hei _ (List.getElem_mem hjl) hej
    · exact hij (Fin.ext (show i = j by omega))
  · intro u hu
    rcases hVCov u hu with hnode | ⟨c, hc, hmem⟩
    · exact Or.inl ((R.map.addLoop_isNode_iff x u).mpr hnode)
    · exact Or.inr ⟨c, List.mem_append_left _ hc, hmem⟩
  · intro c hc u hu hnode
    rcases List.mem_append.mp hc with hc | hc
    · exact hNodeP c hc u hu ((R.map.addLoop_isNode_iff x u).mp hnode)
    · simp only [List.mem_singleton] at hc; subst hc; exact hu
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij u hui huj
    have hlen : (addNodeLoopCell R v es x).cells.length = R.cells.length + 1 := by simp [addNodeLoopCell]
    simp only [Fin.getElem_fin] at hui huj
    by_cases hil : i < R.cells.length <;> by_cases hjl : j < R.cells.length
    · have h1 : R'.cells[i] = R.cells[i] := by simp [R', addNodeLoopCell, List.getElem_append_left hil]
      have h2 : R'.cells[j] = R.cells[j] := by simp [R', addNodeLoopCell, List.getElem_append_left hjl]
      change u ∈ R'.cells[i].verts at hui; change u ∈ R'.cells[j].verts at huj
      rw [h1] at hui; rw [h2] at huj
      exact (R.map.addLoop_isNode_iff x u).mpr
        (hTwoC ⟨i, hil⟩ ⟨j, hjl⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) u hui huj)
    · have hjEq : j = R.cells.length := by omega
      have h1 : R'.cells[i] = R.cells[i] := by simp [R', addNodeLoopCell, List.getElem_append_left hil]
      have h2 : R'.cells[j] = ⟨[v], [v], es, R.map.F + 2⟩ := by simp [R', addNodeLoopCell, hjEq]
      change u ∈ R'.cells[i].verts at hui; change u ∈ R'.cells[j].verts at huj
      rw [h1] at hui; rw [h2] at huj
      simp only [List.mem_singleton] at huj; subst huj
      exact absurd hui (hv_not_cell _ (List.getElem_mem hil))
    · have hiEq : i = R.cells.length := by omega
      have h1 : R'.cells[i] = ⟨[v], [v], es, R.map.F + 2⟩ := by simp [R', addNodeLoopCell, hiEq]
      have h2 : R'.cells[j] = R.cells[j] := by simp [R', addNodeLoopCell, List.getElem_append_left hjl]
      change u ∈ R'.cells[i].verts at hui; change u ∈ R'.cells[j].verts at huj
      rw [h1] at hui; rw [h2] at huj
      simp only [List.mem_singleton] at hui; subst hui
      exact absurd huj (hv_not_cell _ (List.getElem_mem hjl))
    · exact absurd (Fin.ext (show i = j by omega)) hij
  · refine ⟨by have := hCyl.1; simp [addNodeLoopCell]; omega, fun ⟨i, hi⟩ hne => ?_⟩
    change R'.cells[i].ports.length ≤ 3
    by_cases hil : i < R.cells.length
    · have h1 : R'.cells[i] = R.cells[i] := by simp [R', addNodeLoopCell, List.getElem_append_left hil]
      rw [h1]; exact hCyl.2 ⟨i, hil⟩ hne
    · have hiEq : i = R.cells.length := by simp [addNodeLoopCell] at hi; omega
      have h1 : R'.cells[i] = ⟨[v], [v], es, R.map.F + 2⟩ := by simp [R', addNodeLoopCell, hiEq]
      rw [h1]; simp
  · intro c hc h4 T hT
    rcases List.mem_append.mp hc with hc | hc
    · exact hDep c hc h4 T hT
    · simp only [List.mem_singleton] at hc; subst hc; simp at h4

/-- Lift a depth-`d` cylindrical rendition of a simple shadow `T_simp` (`T_simp.n = T.n`,
`T_simp.adj = T.adj`) to the multigraph `T`: parallel non-loop copies share the
cell of their simple representative, loops at vertices already in a cell join one such cell, and
loops at node-only vertices each receive a fresh 1-terminal monogon cell via `NodeMap.addLoop`. -/
theorem exists_cylindrical_of_simpleShadow {T T_simp : Graph} {Ω : List ℕ} {d : ℕ}
    (hT : T.IsValid) (hn : T_simp.n = T.n) (hadj : T_simp.adj = T.adj)
    {R_simp : Rendition}
    (hR : R_simp.IsRendition ⟨T_simp, Ω⟩) (hCyl : R_simp.IsCylindrical)
    (hDep : R_simp.DepthAtMost ⟨T_simp, Ω⟩ d) :
    ∃ R : Rendition, R.IsRendition ⟨T, Ω⟩ ∧ R.IsCylindrical ∧ R.DepthAtMost ⟨T, Ω⟩ d := by
  classical
  -- Step 1: assign each `T`-edge to either an existing cell `i < R_simp.cells.length` or (for
  -- loops at node-only vertices) `none`.
  have hcell_of_nonloop : ∀ j : Fin T.m, (T.edge j).1 ≠ (T.edge j).2 →
      ∃ i : Fin R_simp.cells.length,
        (T.edge j).1 ∈ R_simp.cells[i].verts ∧ (T.edge j).2 ∈ R_simp.cells[i].verts ∧
        ∃ k : Fin T_simp.m, k.1 ∈ R_simp.cells[i].edges ∧
          Joins (T_simp.edge k) (T.edge j).1 (T.edge j).2 := by
    intro j hne
    have hadjT : T.adj.Adj (T.edge j).1 (T.edge j).2 :=
      ⟨hne, T.edge j, List.getElem_mem j.2, Or.inl ⟨rfl, rfl⟩⟩
    have hadjS : T_simp.adj.Adj (T.edge j).1 (T.edge j).2 := hadj.symm ▸ hadjT
    obtain ⟨_, e, he, hj⟩ := hadjS
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he
    obtain ⟨i, hi_mem, _⟩ := hR.2.2.2.2.2.2.2.2.1 k hk
    obtain ⟨_, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem i.2) k hi_mem
    have hke' : T_simp.edge ⟨k, hk⟩ = e := hke
    rw [← hke'] at hj
    rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨i, ha ▸ h1, hb ▸ h2, ⟨k, hk⟩, hi_mem, Or.inl ⟨ha, hb⟩⟩
    · exact ⟨i, hb ▸ h2, ha ▸ h1, ⟨k, hk⟩, hi_mem, Or.inr ⟨ha, hb⟩⟩
  let cellOf : Fin T.m → Option (Fin R_simp.cells.length) := fun j =>
    if hne : (T.edge j).1 ≠ (T.edge j).2 then
      some (hcell_of_nonloop j hne).choose
    else if hv : ∃ i : Fin R_simp.cells.length, (T.edge j).1 ∈ R_simp.cells[i].verts then
      some hv.choose
    else none
  let baseCells : List Cell :=
    (List.finRange R_simp.cells.length).map fun i =>
      { R_simp.cells[i] with
        edges := ((List.finRange T.m).filter fun j => decide (cellOf j = some i)).map Fin.val }
  let R₀ : Rendition := ⟨R_simp.map, R_simp.outer, baseCells, R_simp.center⟩
  have hR0_len : R₀.cells.length = R_simp.cells.length := by simp [R₀, baseCells]
  have hR0_get : ∀ i : Fin R_simp.cells.length,
      (R₀.cells[i.1]'(by rw [hR0_len]; exact i.2)).ports = R_simp.cells[i].ports ∧
      (R₀.cells[i.1]'(by rw [hR0_len]; exact i.2)).verts = R_simp.cells[i].verts ∧
      (R₀.cells[i.1]'(by rw [hR0_len]; exact i.2)).face = R_simp.cells[i].face := by
    intro i; simp [R₀, baseCells]
  have hR0_edges : ∀ (i : Fin R_simp.cells.length) (e : ℕ),
      e ∈ (R₀.cells[i.1]'(by rw [hR0_len]; exact i.2)).edges ↔
        ∃ h : e < T.m, cellOf ⟨e, h⟩ = some i := by
    intro i e
    simp only [R₀, baseCells, List.getElem_map, List.getElem_finRange, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨j, hj, hje⟩ => hje ▸ ⟨j.2, hj⟩, fun ⟨h, hc⟩ => ⟨⟨e, h⟩, hc, rfl⟩⟩
  have hR0_ce : ∀ c ∈ R₀.cells, ∀ j ∈ c.edges, ∃ h : j < T.m,
      (T.edge ⟨j, h⟩).1 ∈ c.verts ∧ (T.edge ⟨j, h⟩).2 ∈ c.verts := by
    intro c hc j hj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hi' : i < R_simp.cells.length := by rwa [hR0_len] at hi
    obtain ⟨hjm, hcell⟩ := (hR0_edges ⟨i, hi'⟩ j).mp hj
    rw [(hR0_get ⟨i, hi'⟩).2.1]
    refine ⟨hjm, ?_⟩
    simp only [cellOf] at hcell
    split_ifs at hcell with hne hv
    · have hspec := (hcell_of_nonloop ⟨j, hjm⟩ hne).choose_spec
      have hiEq : (hcell_of_nonloop ⟨j, hjm⟩ hne).choose = ⟨i, hi'⟩ := Option.some.inj hcell
      exact hiEq ▸ ⟨hspec.1, hspec.2.1⟩
    · have hspec := hv.choose_spec
      have hiEq : hv.choose = ⟨i, hi'⟩ := Option.some.inj hcell
      have heq : (T.edge ⟨j, hjm⟩).1 = (T.edge ⟨j, hjm⟩).2 := by push Not at hne; exact hne
      exact ⟨hiEq ▸ hspec, heq ▸ hiEq ▸ hspec⟩
  -- Depth of R₀ is ≤ d because every non-loop edge of baseCells[i] has a simple representative
  -- in R_simp.cells[i]!
  have hR0_dep : R₀.DepthAtMost ⟨T, Ω⟩ d := by
    intro c hc h4 Tr hTr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hi' : i < R_simp.cells.length := by rwa [hR0_len] at hi
    have hports_eq := (hR0_get ⟨i, hi'⟩).1
    have hverts_eq := (hR0_get ⟨i, hi'⟩).2.1
    rw [hports_eq] at h4 hTr
    rw [hverts_eq] at hTr
    -- Map each path of Tr to a path of R_simp.cells[i] by replacing each edge index with its simple rep
    have hrep : ∀ e : ℕ, e ∈ (R₀.cells[i]'hi).edges → ∀ u v : ℕ, u ≠ v →
        (∃ h : e < T.m, Joins (T.edge ⟨e, h⟩) u v) →
        ∃ k : Fin T_simp.m, k.1 ∈ R_simp.cells[i].edges ∧ Joins (T_simp.edge k) u v := by
      intro e he u v huv ⟨hem, hj⟩
      obtain ⟨_, hcell⟩ := (hR0_edges ⟨i, hi'⟩ e).mp he
      have hne : (T.edge ⟨e, hem⟩).1 ≠ (T.edge ⟨e, hem⟩).2 := by
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact huv.symm
      dsimp only [cellOf] at hcell
      rw [dite_eq_left hne] at hcell
      have hcell := Option.some.inj hcell
      obtain ⟨_, _, k, hk_mem, hk_join⟩ := (hcell_of_nonloop ⟨e, hem⟩ hne).choose_spec
      rw [hcell] at hk_mem
      refine ⟨k, hk_mem, ?_⟩
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hk_join
      · exact hk_join.symm
    let liftPath : Path → Path := fun P =>
      ⟨P.verts, List.ofFn fun idx : Fin P.edges.length =>
        let e := P.edges[idx]
        let u := P.verts.getD idx.1 0
        let v := P.verts.getD (idx.1 + 1) 0
        if h : e ∈ (R₀.cells[i]'hi).edges ∧ u ≠ v ∧ ∃ hm : e < T.m, Joins (T.edge ⟨e, hm⟩) u v then
          (hrep e h.1 u v h.2.1 h.2.2).choose.1
        else 0⟩
    let Tr' : Transaction := ⟨Tr.paths.map liftPath⟩
    have hTr'_valid : Tr'.IsTransactionIn T_simp {v | v ∈ R_simp.cells[i].verts}
        {j | j ∈ R_simp.cells[i].edges} R_simp.cells[i].ports := by
      obtain ⟨hpaths, hdisj, A, B, hA, hB, hAB, hends⟩ := hTr
      refine ⟨?_, ?_, A, B, hA, hB, hAB, ?_⟩
      · intro P' hP'
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
        obtain ⟨⟨hne, hnd, hlen, hmv, hedge⟩, hprop⟩ := hpaths P hP
        refine ⟨⟨hne, hnd, by simp [liftPath, hlen], hmv, ?_⟩, hprop⟩
        intro ⟨idx, hidx⟩
        have hidx' : idx < P.edges.length := by simpa [liftPath] using hidx
        obtain ⟨hm, he_mem, hjoin⟩ := hedge ⟨idx, hidx'⟩
        have hne_uv : P.verts.getD idx 0 ≠ P.verts.getD (idx + 1) 0 := by
          have h1 : idx < P.verts.length := by omega
          have h2 : idx + 1 < P.verts.length := by omega
          rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
          intro hEq
          have := (List.Nodup.getElem_inj_iff hnd).mp hEq
          omega
        have hcond : P.edges[idx] ∈ (R₀.cells[i]'hi).edges ∧
            P.verts.getD idx 0 ≠ P.verts.getD (idx + 1) 0 ∧
            ∃ hm' : P.edges[idx] < T.m, Joins (T.edge ⟨P.edges[idx], hm'⟩)
              (P.verts.getD idx 0) (P.verts.getD (idx + 1) 0) :=
          ⟨he_mem, hne_uv, hm, hjoin⟩
        let idxF : Fin (liftPath P).edges.length := ⟨idx, hidx⟩
        have hval : (liftPath P).edges[idxF] = (hrep _ hcond.1 _ _ hcond.2.1 hcond.2.2).choose.1 := by
          simp only [idxF, liftPath, Fin.getElem_fin, List.getElem_ofFn, dite_eq_left hcond]
        have hspec := (hrep _ hcond.1 _ _ hcond.2.1 hcond.2.2).choose_spec
        refine ⟨by change (liftPath P).edges[idxF] < T_simp.m; rw [hval]; exact (hrep _ hcond.1 _ _ hcond.2.1 hcond.2.2).choose.2,
          by change (liftPath P).edges[idxF] ∈ R_simp.cells[i].edges; rw [hval]; exact hspec.1, ?_⟩
        have hfin : (⟨(liftPath P).edges[idxF],
            by rw [hval]; exact (hrep _ hcond.1 _ _ hcond.2.1 hcond.2.2).choose.2⟩ : Fin T_simp.m) =
            (hrep _ hcond.1 _ _ hcond.2.1 hcond.2.2).choose := Fin.ext hval
        change Joins (T_simp.edge ⟨(liftPath P).edges[idxF], _⟩) _ _
        rw [hfin]; exact hspec.2
      · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
        have ha' : a < Tr.paths.length := by simpa [Tr'] using ha
        have hb' : b < Tr.paths.length := by simpa [Tr'] using hb
        simpa [Tr', liftPath] using hdisj ⟨a, ha'⟩ ⟨b, hb'⟩ (fun h => hab (Fin.ext (Fin.mk.inj h)))
      · intro P' hP'
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
        simpa [liftPath, Path.first, Path.last] using hends P hP
    have hle := hDep (R_simp.cells[i]'hi') (List.getElem_mem hi') h4 Tr' hTr'_valid
    simpa [Tr'] using hle
  -- Step 2: inductively add 1-terminal monogon cells for all node-only vertices `vs` carrying
  -- loops.
  let uncovVerts : List ℕ :=
    (List.range T.n).filter fun v => decide (∀ c ∈ R_simp.cells, v ∉ c.verts)
  let loopsAt : ℕ → List ℕ := fun v =>
    ((List.finRange T.m).filter fun j =>
      decide ((T.edge j).1 = v ∧ (T.edge j).2 = v)).map Fin.val
  -- Helper invariant over a suffix `vs` of `uncovVerts`
  have hAddAll : ∀ (vs : List ℕ), vs.Nodup →
      (∀ v ∈ vs, v < T.n ∧ ∀ c ∈ R₀.cells, v ∉ c.verts) →
      ∃ R : Rendition,
        R.map.IsValid ∧ R.map.eulerChar = 2 ∧ (∀ u, R.map.IsNode u → u < T.n) ∧
        (∃ h : R.outer < R.map.F, R.map.AppearsAround ⟨R.outer, h⟩ Ω) ∧
        (∀ c ∈ R.cells, c.ports.Nodup ∧ (∀ u ∈ c.ports, u ∈ c.verts) ∧
          (∀ u ∈ c.verts, u < T.n) ∧ ∃ h : c.face < R.map.F, R.map.AppearsAround ⟨c.face, h⟩ c.ports) ∧
        (∀ c ∈ R.cells, ∀ (hc : c.face < R.map.F) (ho : R.outer < R.map.F),
          ¬ R.map.SameFace ⟨c.face, hc⟩ ⟨R.outer, ho⟩) ∧
        (∀ i j : Fin R.cells.length, i ≠ j → ∀ (hi : R.cells[i].face < R.map.F)
          (hj : R.cells[j].face < R.map.F), ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩) ∧
        (∀ c ∈ R.cells, ∀ j ∈ c.edges, ∃ h : j < T.m,
          (T.edge ⟨j, h⟩).1 ∈ c.verts ∧ (T.edge ⟨j, h⟩).2 ∈ c.verts) ∧
        (∀ i j : Fin R.cells.length, i ≠ j → ∀ e ∈ R.cells[i].edges, e ∉ R.cells[j].edges) ∧
        (∀ u < T.n, R.map.IsNode u ∨ ∃ c ∈ R.cells, u ∈ c.verts) ∧
        (∀ c ∈ R.cells, ∀ u ∈ c.verts, R.map.IsNode u → u ∈ c.ports) ∧
        (∀ i j : Fin R.cells.length, i ≠ j →
          ∀ u ∈ R.cells[i].verts, u ∈ R.cells[j].verts → R.map.IsNode u) ∧
        (∀ c ∈ R.cells, ∀ u ∈ c.verts, u ∉ vs → ∀ w ∈ vs, u ≠ w) ∧
        (∀ w, (∃ c ∈ R.cells, w ∈ c.verts) ↔ (∃ c ∈ R₀.cells, w ∈ c.verts) ∨ w ∈ vs) ∧
        (∀ e, (∃ c ∈ R.cells, e ∈ c.edges) ↔
          (∃ c ∈ R₀.cells, e ∈ c.edges) ∨ (∃ v ∈ vs, e ∈ loopsAt v)) ∧
        R.IsCylindrical ∧ R.DepthAtMost ⟨T, Ω⟩ d := by
    intro vs
    induction vs with
    | nil =>
      intro _ _
      refine ⟨R₀, hR.1, hR.2.1, fun u hu => hn ▸ hR.2.2.1 u hu, hR.2.2.2.1, ?_, ?_, ?_,
        hR0_ce, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ hw => by simp at hw,
        fun _ => by simp, fun _ => by simp, ?_, hR0_dep⟩
      · intro c hc
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have hi' : i < R_simp.cells.length := by rwa [hR0_len] at hi
        obtain ⟨hnd, hpv, hvlt, hf, hAp⟩ := hR.2.2.2.2.1 _ (List.getElem_mem hi')
        rw [(hR0_get ⟨i, hi'⟩).1, (hR0_get ⟨i, hi'⟩).2.1, (hR0_get ⟨i, hi'⟩).2.2]
        exact ⟨hnd, hpv, fun u hu => hn ▸ hvlt u hu, hf, hAp⟩
      · intro c hc hcF hoF
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have hi' : i < R_simp.cells.length := by rwa [hR0_len] at hi
        have hfe := (hR0_get ⟨i, hi'⟩).2.2
        simpa [hfe] using hR.2.2.2.2.2.1 _ (List.getElem_mem hi') (hfe ▸ hcF) hoF
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hij hiF hjF
        have hi' : i < R_simp.cells.length := by rwa [hR0_len] at hi
        have hj' : j < R_simp.cells.length := by rwa [hR0_len] at hj
        have h1 := (hR0_get ⟨i, hi'⟩).2.2; have h2 := (hR0_get ⟨j, hj'⟩).2.2
        simpa [h1, h2] using hR.2.2.2.2.2.2.1 ⟨i, hi'⟩ ⟨j, hj'⟩
          (fun h => hij (Fin.ext (Fin.mk.inj h))) (h1 ▸ hiF) (h2 ▸ hjF)
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hij e hei hej
        have hi' : i < R_simp.cells.length := by rwa [hR0_len] at hi
        have hj' : j < R_simp.cells.length := by rwa [hR0_len] at hj
        obtain ⟨hm, hc1⟩ := (hR0_edges ⟨i, hi'⟩ e).mp hei
        obtain ⟨_, hc2⟩ := (hR0_edges ⟨j, hj'⟩ e).mp hej
        have hEq : (⟨i, hi'⟩ : Fin R_simp.cells.length) = ⟨j, hj'⟩ := Option.some.inj (hc1.symm.trans hc2)
        exact hij (Fin.ext (Fin.mk.inj hEq))
      · intro u hu
        rcases hR.2.2.2.2.2.2.2.2.2.1 u (hn.symm ▸ hu) with hnode | ⟨c, hc, hmem⟩
        · exact Or.inl hnode
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          exact Or.inr ⟨R₀.cells[i]'(by rw [hR0_len]; exact hi), List.getElem_mem _,
            by rw [(hR0_get ⟨i, hi⟩).2.1]; exact hmem⟩
      · intro c hc u hu hnode
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have hi' : i < R_simp.cells.length := by rwa [hR0_len] at hi
        rw [(hR0_get ⟨i, hi'⟩).1]; rw [(hR0_get ⟨i, hi'⟩).2.1] at hu
        exact hR.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hi') u hu hnode
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hij u hui huj
        have hi' : i < R_simp.cells.length := by rwa [hR0_len] at hi
        have hj' : j < R_simp.cells.length := by rwa [hR0_len] at hj
        simp only [Fin.getElem_fin] at hui huj
        rw [(hR0_get ⟨i, hi'⟩).2.1] at hui; rw [(hR0_get ⟨j, hj'⟩).2.1] at huj
        exact hR.2.2.2.2.2.2.2.2.2.2.2 ⟨i, hi'⟩ ⟨j, hj'⟩
          (fun h => hij (Fin.ext (Fin.mk.inj h))) u hui huj
      · refine ⟨by rw [hR0_len]; exact hCyl.1, fun ⟨i, hi⟩ hne => ?_⟩
        have hi' : i < R_simp.cells.length := by rwa [hR0_len] at hi
        simp only [Fin.getElem_fin]
        rw [(hR0_get ⟨i, hi'⟩).1]; exact hCyl.2 ⟨i, hi'⟩ hne
    | cons v tl ih =>
      intro hnd hvs
      obtain ⟨hv_not_tl, hnd_tl⟩ := List.nodup_cons.mp hnd
      obtain ⟨R1, hM1, heul1, hNlt1, hOut1, hCells1, hNotOut1, hDisjF1, hCE1, hDisjE1,
        hVCov1, hNodeP1, hTwoC1, _, hVset1, hEset1, hCyl1, hDep1⟩ :=
        ih hnd_tl (fun u hu => hvs u (List.mem_cons_of_mem v hu))
      obtain ⟨hv_lt, hv_not0⟩ := hvs v (List.mem_cons_self ..)
      have hv_not1 : ∀ c ∈ R1.cells, v ∉ c.verts := fun c hc hmem => by
        rcases (hVset1 v).mp ⟨c, hc, hmem⟩ with ⟨c0, hc0, hmem0⟩ | hvtl
        · exact hv_not0 c0 hc0 hmem0
        · exact hv_not_tl hvtl
      have hv_node : R1.map.IsNode v := (hVCov1 v hv_lt).resolve_right (fun ⟨c, hc, hmem⟩ => hv_not1 c hc hmem)
      obtain ⟨x, hx⟩ := hv_node
      have hes : ∀ j ∈ loopsAt v, ∃ h : j < T.m, (T.edge ⟨j, h⟩).1 = v ∧ (T.edge ⟨j, h⟩).2 = v := by
        intro j hj
        simp only [loopsAt, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hj
        obtain ⟨k, ⟨h1, h2⟩, rfl⟩ := hj
        exact ⟨k.2, h1, h2⟩
      have hes_new : ∀ j ∈ loopsAt v, ∀ c ∈ R1.cells, j ∉ c.edges := by
        intro j hj c hc hje
        obtain ⟨hm, h1, h2⟩ := hes j hj
        rcases (hEset1 j).mp ⟨c, hc, hje⟩ with ⟨c0, hc0, hje0⟩ | ⟨w, hw, hlw⟩
        · obtain ⟨_, he1, _⟩ := hR0_ce c0 hc0 j hje0
          exact hv_not0 c0 hc0 (h1 ▸ he1)
        · simp only [loopsAt, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq] at hlw
          obtain ⟨k, ⟨hk1, _⟩, hkEq⟩ := hlw
          have hkfin : k = ⟨j, hm⟩ := Fin.ext hkEq
          rw [hkfin] at hk1
          exact hv_not_tl ((h1.symm.trans hk1) ▸ hw)
      have hStep := addNodeLoopCell_step (S := ⟨T, Ω⟩) (d := d) hv_lt hx hv_not1 hes hes_new
        hM1 heul1 hNlt1 hOut1 hCells1 hNotOut1 hDisjF1 hCE1 hDisjE1 hVCov1 hNodeP1 hTwoC1 hCyl1 hDep1
      refine ⟨addNodeLoopCell R1 v (loopsAt v) x,
        hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1,
        hStep.2.2.2.2.2.2.1, hStep.2.2.2.2.2.2.2.1, hStep.2.2.2.2.2.2.2.2.1,
        hStep.2.2.2.2.2.2.2.2.2.1, hStep.2.2.2.2.2.2.2.2.2.2.1, hStep.2.2.2.2.2.2.2.2.2.2.2.1,
        fun _ _ _ _ hnot w hw => fun hEq => hnot (hEq ▸ hw), ?_, ?_,
        hStep.2.2.2.2.2.2.2.2.2.2.2.2.1, hStep.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · intro w; constructor
        · rintro ⟨c, hc, hmem⟩
          rcases List.mem_append.mp hc with hc1 | hc2
          · rcases (hVset1 w).mp ⟨c, hc1, hmem⟩ with h0 | htl
            · exact Or.inl h0
            · exact Or.inr (List.mem_cons_of_mem v htl)
          · simp only [List.mem_singleton] at hc2; subst hc2
            simp only [List.mem_singleton] at hmem; subst hmem
            exact Or.inr (List.mem_cons_self ..)
        · rintro (h0 | hmem)
          · obtain ⟨c, hc, hw⟩ := (hVset1 w).mpr (Or.inl h0)
            exact ⟨c, List.mem_append_left _ hc, hw⟩
          · rcases List.mem_cons.mp hmem with rfl | htl
            · exact ⟨⟨[w], [w], loopsAt w, R1.map.F + 2⟩, List.mem_append_right _ (by simp), by simp⟩
            · obtain ⟨c, hc, hw⟩ := (hVset1 w).mpr (Or.inr htl)
              exact ⟨c, List.mem_append_left _ hc, hw⟩
      · intro e; constructor
        · rintro ⟨c, hc, hmem⟩
          rcases List.mem_append.mp hc with hc1 | hc2
          · rcases (hEset1 e).mp ⟨c, hc1, hmem⟩ with h0 | ⟨w, hw, hlw⟩
            · exact Or.inl h0
            · exact Or.inr ⟨w, List.mem_cons_of_mem v hw, hlw⟩
          · simp only [List.mem_singleton] at hc2; subst hc2
            exact Or.inr ⟨v, List.mem_cons_self .., hmem⟩
        · rintro (h0 | ⟨w, hw, hlw⟩)
          · obtain ⟨c, hc, he⟩ := (hEset1 e).mpr (Or.inl h0)
            exact ⟨c, List.mem_append_left _ hc, he⟩
          · rcases List.mem_cons.mp hw with rfl | htl
            · exact ⟨⟨[w], [w], loopsAt w, R1.map.F + 2⟩, List.mem_append_right _ (by simp), hlw⟩
            · obtain ⟨c, hc, he⟩ := (hEset1 e).mpr (Or.inr ⟨w, htl, hlw⟩)
              exact ⟨c, List.mem_append_left _ hc, he⟩
  have huncov_nd : uncovVerts.Nodup := List.Nodup.filter _ List.nodup_range
  have huncov_spec : ∀ v ∈ uncovVerts, v < T.n ∧ ∀ c ∈ R₀.cells, v ∉ c.verts := by
    intro v hv
    simp only [uncovVerts, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
    refine ⟨hv.1, fun c hc hmem => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hi' : i < R_simp.cells.length := by rwa [hR0_len] at hi
    rw [(hR0_get ⟨i, hi'⟩).2.1] at hmem
    exact hv.2 _ (List.getElem_mem hi') hmem
  obtain ⟨R, hM, heul, hNlt, hOut, hCells, hNotOut, hDisjF, hCE, hDisjE,
    hVCov, hNodeP, hTwoC, _, _, hEset, hCyl', hDep'⟩ := hAddAll uncovVerts huncov_nd huncov_spec
  refine ⟨R, ⟨hM, heul, hNlt, hOut, hCells, hNotOut, hDisjF, hCE, ?_, hVCov, hNodeP, hTwoC⟩,
    hCyl', hDep'⟩
  intro j hj
  have hcov : ∃ c ∈ R.cells, j ∈ c.edges := by
    rw [hEset]
    cases hc : cellOf ⟨j, hj⟩ with
    | some i =>
      left
      exact ⟨R₀.cells[i.1]'(by rw [hR0_len]; exact i.2), List.getElem_mem _,
        (hR0_edges i j).mpr ⟨hj, hc⟩⟩
    | none =>
      right
      simp only [cellOf] at hc
      split_ifs at hc with hne hv
      push Not at hne hv
      have h1lt : (T.edge ⟨j, hj⟩).1 < T.n := (hT _ (List.getElem_mem hj)).1
      refine ⟨(T.edge ⟨j, hj⟩).1, ?_, ?_⟩
      · simp only [uncovVerts, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨h1lt, fun c hc_mem hmem => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc_mem
          exact hv ⟨i, hi⟩ hmem⟩
      · simp only [loopsAt, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        exact ⟨⟨j, hj⟩, ⟨rfl, hne.symm⟩, rfl⟩
  obtain ⟨c, hc, hje⟩ := hcov
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  refine ⟨⟨i, hi⟩, hje, fun i' hi' => ?_⟩
  by_contra hne
  exact hDisjE i' ⟨i, hi⟩ hne j hi' hje

/-! ## Section 3: Lemma 8.1 depth arithmetic -/

/-- Final depth bound of Lemma 8.1: starting at `d = 3 * u + 7`, lifting
first through `s₁ = 3` (`d + 8`) and then through `s₂ = 2 * d + 1` (`3 * d + 14 = 9 * u + 35`)
stays within `18 * u + 4` for every `4 ≤ u`. -/
theorem cyl_depth_bound {u : ℕ} (hu : 4 ≤ u) :
    let d := 3 * u + 7
    (d + 2 * (3 / 2) + 6) + 2 * ((2 * d + 1) / 2) + 6 ≤ 18 * u + 4 := by
  omega

end

end MinorDecomp
