module

public import MinorDecomp.Maps.KeepSurface
public import MinorDecomp.Maps.PasteFace
public import MinorDecomp.Maps.Surfaces
public import MinorDecomp.Planar.Statement
public import MinorDecomp.Grid.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Sum
import MinorDecomp.Wram.FastArithHook

/-!
# Underlying graphs of closed maps and slitting along a cut-graph

This file provides the combinatorial map primitives used in the proof of **Lemma 10.9**
(`\label{lem:surface-constants}`, Section 10):

1. **`graphOfMap M`**: the loopless underlying graph of a closed map `M` (vertices
   `Fin V ≃ Quot M.vStep`, non-loop edges from `Quot M.eStep`), with:
   - `embedsIn_implies_hasMinor_graphOfMap`: if `H.IsSimple` and `H.EmbedsIn χ o`, then
     `H.HasMinor (graphOfMap M)` for a closed map `M` on `(χ, o)`.
   - `graphOfMap_hasMinor_addEdge`: `Map.addEdge` preserves `graphOfMap` as a minor.
   - `graphOfMap_hasMinor_subdivideEdge`: `Map.subdivideEdge` preserves `graphOfMap` as a minor.
2. **`Map.slit M hM K hKt0 hKt2`**: slitting a closed map `M` along an edge-invariant subset
   `K : Fin M.F → Bool`, doubling every `K`-flag into a boundary flag `inr x` while keeping all
   old flags `inl x` and all old faces intact. We prove:
   - `slit_t0_t0`, `slit_t1_t1`, `slit_t2_t2`, `slit_no_fixed`, `slit_t0_t2`: all closed-map
     axioms except connectivity.
   - `slit_sameFace_inl_iff` and `slit_not_sameFace_inl_inr`: old faces are unchanged and disjoint
     from new boundary faces.
   - `slit_isSimpleFace_inr`: when all new boundary flags form one face `f_∞`, that face is simple
     (`Map.IsSimpleFace`).
   - `slit_eulerChar`: Euler characteristic formula when `M.slit K` is closed with one boundary
     face `f_∞`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. Underlying graph `graphOfMap M` of a closed map -/

/-- Canonical enumeration of the vertices `Quot M.vStep` of a map `M`. -/
noncomputable def mapVertEquiv (M : Map) : Fin (Nat.card (Quot M.vStep)) ≃ Quot M.vStep :=
  (Finite.equivFinOfCardEq rfl).symm

/-- Canonical enumeration of the edges `Quot M.eStep` of a map `M`. -/
noncomputable def mapEdgeEquiv (M : Map) : Fin (Nat.card (Quot M.eStep)) ≃ Quot M.eStep :=
  (Finite.equivFinOfCardEq rfl).symm

/-- Vertex index in `Fin (Nat.card (Quot M.vStep))` of a flag `x` of `M`. -/
noncomputable def mapVertOf (M : Map) (x : Fin M.F) : Fin (Nat.card (Quot M.vStep)) :=
  (mapVertEquiv M).symm (Quot.mk M.vStep x)

/-- The loopless underlying graph of a combinatorial map `M`: vertices `0, …, V - 1` and one edge
per non-loop `eStep`-orbit joining the vertices of its two ends. -/
noncomputable def graphOfMap (M : Map) : Graph :=
  letI := Classical.decEq ℕ
  { n := Nat.card (Quot M.vStep)
    edges := (List.finRange (Nat.card (Quot M.eStep))).filterMap fun j =>
      let x : Fin M.F := (Quot.exists_rep (mapEdgeEquiv M j)).choose
      let u := (mapVertOf M x).1
      let v := (mapVertOf M (M.t0 x)).1
      if u ≠ v then some (u, v) else none }

end

public section

theorem mapVertOf_eq_iff (M : Map) (x y : Fin M.F) :
    mapVertOf M x = mapVertOf M y ↔ M.SameVertex x y := by
  simp [mapVertOf, Map.SameVertex]

theorem graphOfMap_isValid (M : Map) : (graphOfMap M).IsValid := by
  intro e he
  simp only [graphOfMap, List.mem_filterMap, List.mem_finRange, true_and] at he
  obtain ⟨j, hj⟩ := he
  split_ifs at hj
  cases hj
  exact ⟨(mapVertOf M _).2, (mapVertOf M _).2⟩

/-- In a closed map `M`, every flag `x` with distinct endpoints `¬ M.SameVertex x (M.t0 x)` gives
an adjacency in `graphOfMap M` between `mapVertOf M x` and `mapVertOf M (M.t0 x)`. -/
theorem graphOfMap_adj_of_flag {M : Map} (hM : M.IsClosed) {x : Fin M.F}
    (hnl : ¬ M.SameVertex x (M.t0 x)) :
    (graphOfMap M).adj.Adj (mapVertOf M x).1 (mapVertOf M (M.t0 x)).1 := by
  have hne : (mapVertOf M x).1 ≠ (mapVertOf M (M.t0 x)).1 := fun h =>
    hnl ((mapVertOf_eq_iff M x (M.t0 x)).mp (Fin.ext h))
  refine ⟨hne, ?_⟩
  let j : Fin (Nat.card (Quot M.eStep)) := (mapEdgeEquiv M).symm (Quot.mk M.eStep x)
  let r : Fin M.F := (Quot.exists_rep (mapEdgeEquiv M j)).choose
  have hr : M.SameEdge r x := by
    have hq : Quot.mk M.eStep r = mapEdgeEquiv M j :=
      (Quot.exists_rep (mapEdgeEquiv M j)).choose_spec
    simpa [j, Map.SameEdge] using hq
  have hjoins : Joins ((mapVertOf M r).1, (mapVertOf M (M.t0 r)).1)
      (mapVertOf M x).1 (mapVertOf M (M.t0 x)).1 := by
    rcases (M.sameEdge_iff hM).mp hr with h | h | h | h
    · rw [h]; exact Or.inl ⟨rfl, rfl⟩
    · rw [h, hM.t0_t0]; exact Or.inr ⟨rfl, rfl⟩
    · left
      have h1 : mapVertOf M r = mapVertOf M x :=
        (mapVertOf_eq_iff M _ _).mpr (by rw [h]; exact M.sameVertex_t2 r)
      have h2 : mapVertOf M (M.t0 r) = mapVertOf M (M.t0 x) :=
        (mapVertOf_eq_iff M _ _).mpr (by rw [h, hM.t0_t2]; exact M.sameVertex_t2 (M.t0 r))
      exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    · right
      have h1 : mapVertOf M r = mapVertOf M (M.t0 x) :=
        (mapVertOf_eq_iff M _ _).mpr (by rw [h, hM.t0_t0]; exact M.sameVertex_t2 r)
      have h2 : mapVertOf M (M.t0 r) = mapVertOf M x :=
        (mapVertOf_eq_iff M _ _).mpr (by rw [h, hM.t0_t2]; exact M.sameVertex_t2 (M.t0 r))
      exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
  have hne_r : (mapVertOf M r).1 ≠ (mapVertOf M (M.t0 r)).1 := by
    rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  refine ⟨((mapVertOf M r).1, (mapVertOf M (M.t0 r)).1), ?_, hjoins⟩
  simp only [graphOfMap, List.mem_filterMap, List.mem_finRange, true_and]
  exact ⟨j, by simp [r, hne_r]⟩

/-- Every edge of `graphOfMap M` is witnessed by some non-loop flag `r : Fin M.F`. -/
theorem graphOfMap_edge_flag {M : Map} (j : Fin (graphOfMap M).m) :
    ∃ r : Fin M.F, ¬ M.SameVertex r (M.t0 r) ∧
      ((graphOfMap M).edge j).1 = (mapVertOf M r).1 ∧
      ((graphOfMap M).edge j).2 = (mapVertOf M (M.t0 r)).1 := by
  have hmem : (graphOfMap M).edge j ∈ (graphOfMap M).edges := List.getElem_mem j.2
  simp only [graphOfMap, List.mem_filterMap, List.mem_finRange, true_and] at hmem
  obtain ⟨k, hk⟩ := hmem
  split_ifs at hk with hne
  have hk' := Option.some.inj hk
  let r : Fin M.F := (Quot.exists_rep (mapEdgeEquiv M k)).choose
  have hnl : ¬ M.SameVertex r (M.t0 r) := fun h =>
    hne (congrArg Fin.val ((mapVertOf_eq_iff M r (M.t0 r)).mpr h))
  exact ⟨r, hnl, (congrArg Prod.fst hk').symm, (congrArg Prod.snd hk').symm⟩

private lemma isConnectedSet_singleton (G : Graph) (v : ℕ) : G.IsConnectedSet {v} := by
  have : Nonempty {x | x ∈ ({v} : Set ℕ)} := ⟨⟨v, rfl⟩⟩
  refine SimpleGraph.Connected.mk (fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_)
  have ha' : a = v := ha
  have hb' : b = v := hb
  have heq : (⟨a, ha⟩ : {x | x ∈ ({v} : Set ℕ)}) = ⟨b, hb⟩ := Subtype.ext (ha'.trans hb'.symm)
  rw [heq]

private lemma isConnectedSet_pair {G : Graph} {u v : ℕ} (hadj : G.adj.Adj u v) :
    G.IsConnectedSet {w | w ∈ [u, v]} := by
  have : Nonempty {w | w ∈ [u, v]} := ⟨⟨u, by simp⟩⟩
  refine SimpleGraph.Connected.mk (fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_)
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable hadj
  · exact SimpleGraph.Adj.reachable hadj.symm
  · exact SimpleGraph.Reachable.refl _

/-- Every simple graph `H` embedded in a closed map `M` is a minor of `graphOfMap M`. -/
theorem hasMinor_graphOfMap_of_embed {H : Graph} (hH : H.IsSimple) {M : Map} (hM : M.IsClosed)
    (φ : ℕ → Fin M.F) (ψ : Fin H.m → Fin M.F)
    (hφ_inj : ∀ u < H.n, ∀ v < H.n, M.SameVertex (φ u) (φ v) → u = v)
    (hψ_inc : ∀ j : Fin H.m,
      M.SameVertex (ψ j) (φ (H.edge j).1) ∧ M.SameVertex (M.t0 (ψ j)) (φ (H.edge j).2)) :
    H.HasMinor (graphOfMap M) := by
  let B : Fin H.n → List ℕ := fun u => [(mapVertOf M (φ u.1)).1]
  obtain ⟨mod, hmod, _⟩ := exists_minorModel_of_branches (G := graphOfMap M) hH.1 B
    (fun u v hv => by
      simp only [B, List.mem_singleton] at hv; subst hv; exact (mapVertOf M (φ u.1)).2)
    (fun u => by
      have hs : {v | v ∈ B u} = {(mapVertOf M (φ u.1)).1} := by ext v; simp [B]
      rw [hs]; exact isConnectedSet_singleton _ _)
    (fun u v huv => by
      rw [Set.disjoint_left]
      intro w hwu hwv
      simp only [B, Set.mem_ofPred_eq, List.mem_singleton] at hwu hwv
      have heq : mapVertOf M (φ u.1) = mapVertOf M (φ v.1) := Fin.ext (hwu.symm.trans hwv)
      exact huv (Fin.ext (hφ_inj u.1 u.2 v.1 v.2 ((mapVertOf_eq_iff M _ _).mp heq))))
    (fun j => by
      have hval := hH.1 (H.edge j) (List.getElem_mem j.2)
      have hnl_H := hH.2.1 (H.edge j) (List.getElem_mem j.2)
      refine ⟨hval.1, hval.2, (mapVertOf M (φ (H.edge j).1)).1, by simp [B],
        (mapVertOf M (φ (H.edge j).2)).1, by simp [B], ?_⟩
      have hnl : ¬ M.SameVertex (ψ j) (M.t0 (ψ j)) := fun hsame =>
        hnl_H (hφ_inj _ hval.1 _ hval.2 (((hψ_inc j).1.symm.trans hsame).trans (hψ_inc j).2))
      have hadj := graphOfMap_adj_of_flag hM hnl
      have h1 : mapVertOf M (ψ j) = mapVertOf M (φ (H.edge j).1) :=
        (mapVertOf_eq_iff M _ _).mpr (hψ_inc j).1
      have h2 : mapVertOf M (M.t0 (ψ j)) = mapVertOf M (φ (H.edge j).2) :=
        (mapVertOf_eq_iff M _ _).mpr (hψ_inc j).2
      rwa [h1, h2] at hadj)
  exact ⟨mod, hmod⟩

/-- If `H.EmbedsIn χ o` and `H.IsSimple`, then `H` is a minor of `graphOfMap M` for some closed
map `M` of Euler characteristic `χ` and orientability `o`. -/
theorem embedsIn_implies_hasMinor_graphOfMap {H : Graph} (hH : H.IsSimple) {χ : ℤ} {o : Prop}
    (hemb : H.EmbedsIn χ o) :
    ∃ M : Map, M.IsClosed ∧ M.eulerChar = χ ∧ (M.IsOrientable ↔ o) ∧ H.HasMinor (graphOfMap M) := by
  rcases hemb with ⟨M, hM, hχ, ho, φ, ψ, hφ_inj, _, hψ_inc⟩
  exact ⟨M, hM, hχ, ho, hasMinor_graphOfMap_of_embed hH hM φ ψ hφ_inj hψ_inc⟩

/-- Adding an edge inside a face (`Map.addEdge`) preserves `graphOfMap M` as a minor. -/
theorem graphOfMap_hasMinor_addEdge {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (graphOfMap M).HasMinor (graphOfMap (M.addEdge x y)) := by
  have hM' : (M.addEdge x y).IsClosed := M.addEdge_isClosed hM hxy hne
  let rep : Fin (graphOfMap M).n → Fin M.F := fun u =>
    (Quot.exists_rep (mapVertEquiv M u)).choose
  have hrep : ∀ u, mapVertOf M (rep u) = u := fun u => by
    unfold mapVertOf
    rw [(Quot.exists_rep (mapVertEquiv M u)).choose_spec]
    exact (mapVertEquiv M).symm_apply_apply u
  let B : Fin (graphOfMap M).n → List ℕ := fun u =>
    [(mapVertOf (M.addEdge x y) (M.oldFlag (rep u))).1]
  obtain ⟨mod, hmod, _⟩ := exists_minorModel_of_branches (G := graphOfMap (M.addEdge x y))
    (graphOfMap_isValid M) B
    (fun u v hv => by simp only [B, List.mem_singleton] at hv; subst hv; exact (mapVertOf _ _).2)
    (fun u => by
      have hs : {v | v ∈ B u} = {(mapVertOf (M.addEdge x y) (M.oldFlag (rep u))).1} := by
        ext v; simp [B]
      rw [hs]; exact isConnectedSet_singleton _ _)
    (fun u v huv => by
      rw [Set.disjoint_left]
      intro w hwu hwv
      simp only [B, Set.mem_ofPred_eq, List.mem_singleton] at hwu hwv
      have hsame' : (M.addEdge x y).SameVertex (M.oldFlag (rep u)) (M.oldFlag (rep v)) :=
        (mapVertOf_eq_iff _ _ _).mp (Fin.ext (hwu.symm.trans hwv))
      have hsame : M.SameVertex (rep u) (rep v) :=
        (M.sameVertex_addEdge_old_iff hM hxy hne).mp hsame'
      have hu : u = v := by rw [← hrep u, ← hrep v]; exact (mapVertOf_eq_iff M _ _).mpr hsame
      exact huv hu)
    (fun j => by
      obtain ⟨r, hnl, h1, h2⟩ := graphOfMap_edge_flag j
      have hval := graphOfMap_isValid M ((graphOfMap M).edge j) (List.getElem_mem j.2)
      let u1 : Fin (graphOfMap M).n := ⟨((graphOfMap M).edge j).1, hval.1⟩
      let u2 : Fin (graphOfMap M).n := ⟨((graphOfMap M).edge j).2, hval.2⟩
      have hsv1 : M.SameVertex (rep u1) r := (mapVertOf_eq_iff M _ _).mp (by
        rw [hrep]; exact Fin.ext h1)
      have hsv2 : M.SameVertex (rep u2) (M.t0 r) := (mapVertOf_eq_iff M _ _).mp (by
        rw [hrep]; exact Fin.ext h2)
      have hnl' : ¬ (M.addEdge x y).SameVertex (M.oldFlag r) ((M.addEdge x y).t0 (M.oldFlag r)) := by
        change ¬ (M.addEdge x y).SameVertex (M.oldFlag r) (M.extT0 (M.oldFlag r))
        rw [M.extT0_old]
        exact fun h => hnl ((M.sameVertex_addEdge_old_iff hM hxy hne).mp h)
      have hadj := graphOfMap_adj_of_flag hM' hnl'
      have heq1 : mapVertOf (M.addEdge x y) (M.oldFlag (rep u1)) =
          mapVertOf (M.addEdge x y) (M.oldFlag r) :=
        (mapVertOf_eq_iff _ _ _).mpr ((M.sameVertex_addEdge_old_iff hM hxy hne).mpr hsv1)
      have heq2 : mapVertOf (M.addEdge x y) (M.oldFlag (rep u2)) =
          mapVertOf (M.addEdge x y) ((M.addEdge x y).t0 (M.oldFlag r)) := by
        change mapVertOf (M.addEdge x y) (M.oldFlag (rep u2)) =
          mapVertOf (M.addEdge x y) (M.extT0 (M.oldFlag r))
        rw [M.extT0_old]
        exact (mapVertOf_eq_iff _ _ _).mpr ((M.sameVertex_addEdge_old_iff hM hxy hne).mpr hsv2)
      refine ⟨hval.1, hval.2, (mapVertOf (M.addEdge x y) (M.oldFlag (rep u1))).1, by simp [B, u1],
        (mapVertOf (M.addEdge x y) (M.oldFlag (rep u2))).1, by simp [B, u2], ?_⟩
      rwa [heq1, heq2])
  exact ⟨mod, hmod⟩

/-- Subdividing an edge (`Map.subdivideEdge`) preserves `graphOfMap M` as a minor (absorbing the
new degree-2 vertex into the `x`-endpoint of the subdivided edge). -/
theorem graphOfMap_hasMinor_subdivideEdge {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    (graphOfMap M).HasMinor (graphOfMap (M.subdivideEdge x)) := by
  have hM' : (M.subdivideEdge x).IsClosed := M.subdivideEdge_isClosed hM x
  let M' := M.subdivideEdge x
  let rep : Fin (graphOfMap M).n → Fin M.F := fun u =>
    (Quot.exists_rep (mapVertEquiv M u)).choose
  have hrep : ∀ u, mapVertOf M (rep u) = u := fun u => by
    unfold mapVertOf
    rw [(Quot.exists_rep (mapVertEquiv M u)).choose_spec]
    exact (mapVertEquiv M).symm_apply_apply u
  let ux : Fin (graphOfMap M).n := mapVertOf M x
  have hnew_not_old : ∀ z : Fin M.F, ¬ M'.SameVertex (M.oldFlag z) M.newFlag0 := by
    intro z hsame
    have hdeg := M.subdivideEdge_newVertex_deg2 x
    -- `newFlag0`'s vertex orbit contains only `{newFlag0, newFlag1, newFlag2, newFlag3}`!
    have hcls : ∀ a b : Fin M'.F, M'.vStep a b → ((a.1 < M.F) ↔ (b.1 < M.F)) := by
      rintro a _ (rfl | rfl)
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · simp [M', Map.subdivideEdge, Map.oldFlag, w.2, (M.t1 w).2]
        · simp [M', Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
        · simp [M', Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
        · simp [M', Map.subdivideEdge, Map.newFlag2, Map.newFlag3]
        · simp [M', Map.subdivideEdge, Map.newFlag2, Map.newFlag3]
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change (M.oldFlag w).1 < M.F ↔ (M.extT2 (M.oldFlag w)).1 < M.F
          rw [M.extT2_old]; simp [Map.oldFlag, w.2, (M.t2 w).2]
        · change M.newFlag0.1 < M.F ↔ (M.extT2 M.newFlag0).1 < M.F
          rw [M.extT2_new0]; simp [Map.newFlag0, Map.newFlag2]
        · change M.newFlag1.1 < M.F ↔ (M.extT2 M.newFlag1).1 < M.F
          rw [M.extT2_new1]; simp [Map.newFlag1, Map.newFlag3]
        · change M.newFlag2.1 < M.F ↔ (M.extT2 M.newFlag2).1 < M.F
          rw [M.extT2_new2]; simp [Map.newFlag0, Map.newFlag2]
        · change M.newFlag3.1 < M.F ↔ (M.extT2 M.newFlag3).1 < M.F
          rw [M.extT2_new3]; simp [Map.newFlag1, Map.newFlag3]
    have hiff_all : ∀ a b : Fin M'.F, Relation.EqvGen M'.vStep a b → ((a.1 < M.F) ↔ (b.1 < M.F)) := by
      intro a b heqv
      induction heqv with
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel a b hab => exact hcls a b hab
    have hiff := hiff_all _ _ (Map.sameVertex_iff_eqvGen.mp hsame)
    have h1 : (M.oldFlag z).1 < M.F := z.2
    have h2 : M.newFlag0.1 < M.F := hiff.mp h1
    simp [Map.newFlag0] at h2
  have hadj_x_new : (graphOfMap M').adj.Adj (mapVertOf M' (M.oldFlag x)).1 (mapVertOf M' M.newFlag0).1 := by
    have ht0 : M'.t0 (M.oldFlag x) = M.newFlag0 := by simp [M', Map.subdivideEdge, Map.oldFlag, x.2]
    have hnl : ¬ M'.SameVertex (M.oldFlag x) (M'.t0 (M.oldFlag x)) := by
      rw [ht0]; exact hnew_not_old x
    have hadj := graphOfMap_adj_of_flag (M := M') hM' hnl
    rwa [ht0] at hadj
  let B : Fin (graphOfMap M).n → List ℕ := fun u =>
    if u = ux then [(mapVertOf M' (M.oldFlag (rep u))).1, (mapVertOf M' M.newFlag0).1]
    else [(mapVertOf M' (M.oldFlag (rep u))).1]
  have hmem_old : ∀ u : Fin (graphOfMap M).n, (mapVertOf M' (M.oldFlag (rep u))).1 ∈ B u := fun u => by
    dsimp only [B]; split_ifs <;> simp
  obtain ⟨mod, hmod, _⟩ := exists_minorModel_of_branches (G := graphOfMap M')
    (graphOfMap_isValid M) B
    (fun u v hv => by
      dsimp only [B] at hv
      split_ifs at hv
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> exact (mapVertOf M' _).2
      · simp only [List.mem_singleton] at hv; subst hv; exact (mapVertOf M' _).2)
    (fun u => by
      dsimp only [B]
      split_ifs with hu
      · subst hu
        have hsv : M.SameVertex (rep ux) x := (mapVertOf_eq_iff M _ _).mp (hrep ux)
        have heq : mapVertOf M' (M.oldFlag (rep ux)) = mapVertOf M' (M.oldFlag x) :=
          (mapVertOf_eq_iff M' _ _).mpr ((M.sameVertex_subdivideEdge_old_iff x).mpr hsv)
        rw [heq]
        exact isConnectedSet_pair hadj_x_new
      · have hs : {v | v ∈ [(mapVertOf M' (M.oldFlag (rep u))).1]} =
            {(mapVertOf M' (M.oldFlag (rep u))).1} := by ext v; simp
        rw [hs]; exact isConnectedSet_singleton _ _)
    (fun u v huv => by
      rw [Set.disjoint_left]
      intro w hwu hwv
      have hdisj_old : (mapVertOf M' (M.oldFlag (rep u))).1 ≠ (mapVertOf M' (M.oldFlag (rep v))).1 := fun h => by
        have hsame' := (mapVertOf_eq_iff M' _ _).mp (Fin.ext h)
        have hsame := (M.sameVertex_subdivideEdge_old_iff x).mp hsame'
        exact huv (by rw [← hrep u, ← hrep v]; exact (mapVertOf_eq_iff M _ _).mpr hsame)
      have hne_new : ∀ z : Fin (graphOfMap M).n,
          (mapVertOf M' (M.oldFlag (rep z))).1 ≠ (mapVertOf M' M.newFlag0).1 := fun z h =>
        hnew_not_old (rep z) ((mapVertOf_eq_iff M' _ _).mp (Fin.ext h))
      dsimp only [B] at hwu hwv
      split_ifs at hwu hwv with hu hv hv
      · exact huv (hu.trans hv.symm)
      · simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hwu hwv
        rcases hwu with rfl | rfl
        · exact hdisj_old hwv
        · exact (hne_new v) hwv.symm
      · simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hwu hwv
        rcases hwv with rfl | rfl
        · exact hdisj_old hwu.symm
        · exact (hne_new u) hwu.symm
      · simp only [Set.mem_ofPred_eq, List.mem_singleton] at hwu hwv
        exact hdisj_old (hwu.symm.trans hwv))
    (fun j => by
      obtain ⟨r, hnl, h1, h2⟩ := graphOfMap_edge_flag j
      have hval := graphOfMap_isValid M ((graphOfMap M).edge j) (List.getElem_mem j.2)
      let u1 : Fin (graphOfMap M).n := ⟨((graphOfMap M).edge j).1, hval.1⟩
      let u2 : Fin (graphOfMap M).n := ⟨((graphOfMap M).edge j).2, hval.2⟩
      have hsv1 : M.SameVertex (rep u1) r := (mapVertOf_eq_iff M _ _).mp (by rw [hrep]; exact Fin.ext h1)
      have hsv2 : M.SameVertex (rep u2) (M.t0 r) := (mapVertOf_eq_iff M _ _).mp (by rw [hrep]; exact Fin.ext h2)
      refine ⟨hval.1, hval.2, ?_⟩
      by_cases hsameE : M.SameEdge x r
      · -- Edge `r` IS the subdivided edge `x`: `newFlag0` (in `B ux`) is adjacent to `M.oldFlag (M.t0 x)`!
        have ht0_t0x : M'.t0 (M.oldFlag (M.t0 x)) = M.newFlag1 := by
          simp [M', Map.subdivideEdge, Map.oldFlag, (M.t0 x).2, hM.t0_ne x]
        have hsv_01 : M'.SameVertex M.newFlag0 M.newFlag1 := by
          have : M'.t1 M.newFlag0 = M.newFlag1 := by simp [M', Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
          rw [← this]; exact M'.sameVertex_t1 _
        have hnl1 : ¬ M'.SameVertex (M.oldFlag (M.t0 x)) (M'.t0 (M.oldFlag (M.t0 x))) := by
          rw [ht0_t0x]; exact fun h => hnew_not_old (M.t0 x) (h.trans hsv_01.symm)
        have hadj_new_t0x : (graphOfMap M').adj.Adj (mapVertOf M' M.newFlag0).1
            (mapVertOf M' (M.oldFlag (M.t0 x))).1 := by
          have h := (graphOfMap_adj_of_flag hM' hnl1).symm
          have h01 : mapVertOf M' (M'.t0 (M.oldFlag (M.t0 x))) = mapVertOf M' M.newFlag0 := by
            rw [ht0_t0x]; exact (mapVertOf_eq_iff M' _ _).mpr hsv_01.symm
          rwa [h01] at h
        have hmem_new : (mapVertOf M' M.newFlag0).1 ∈ B ux := by simp [B]
        rcases (M.sameEdge_iff hM).mp hsameE with h | h | h | h
        · have hu1 : u1 = ux := by
            rw [← hrep u1]; exact (mapVertOf_eq_iff M _ _).mpr (hsv1.trans (by rw [h]))
          have heq2 : mapVertOf M' (M.oldFlag (rep u2)) = mapVertOf M' (M.oldFlag (M.t0 x)) :=
            (mapVertOf_eq_iff M' _ _).mpr ((M.sameVertex_subdivideEdge_old_iff x).mpr (hsv2.trans (by rw [h])))
          refine ⟨(mapVertOf M' M.newFlag0).1, by change _ ∈ B u1; rw [hu1]; exact hmem_new,
            (mapVertOf M' (M.oldFlag (rep u2))).1, hmem_old u2, by rw [heq2]; exact hadj_new_t0x⟩
        · have hu2 : u2 = ux := by
            have : M.SameVertex (rep u2) x := hsv2.trans (by rw [h, hM.t0_t0])
            rw [← hrep u2]; exact (mapVertOf_eq_iff M _ _).mpr this
          have heq1 : mapVertOf M' (M.oldFlag (rep u1)) = mapVertOf M' (M.oldFlag (M.t0 x)) :=
            (mapVertOf_eq_iff M' _ _).mpr ((M.sameVertex_subdivideEdge_old_iff x).mpr (hsv1.trans (by rw [h])))
          refine ⟨(mapVertOf M' (M.oldFlag (rep u1))).1, hmem_old u1,
            (mapVertOf M' M.newFlag0).1, by change _ ∈ B u2; rw [hu2]; exact hmem_new, by rw [heq1]; exact hadj_new_t0x.symm⟩
        · have hu1 : u1 = ux := by
            have : M.SameVertex (rep u1) x := hsv1.trans (by rw [h]; exact (M.sameVertex_t2 x).symm)
            rw [← hrep u1]; exact (mapVertOf_eq_iff M _ _).mpr this
          have heq2 : mapVertOf M' (M.oldFlag (rep u2)) = mapVertOf M' (M.oldFlag (M.t0 x)) :=
            (mapVertOf_eq_iff M' _ _).mpr ((M.sameVertex_subdivideEdge_old_iff x).mpr
              (hsv2.trans (by rw [h, hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm)))
          refine ⟨(mapVertOf M' M.newFlag0).1, by change _ ∈ B u1; rw [hu1]; exact hmem_new,
            (mapVertOf M' (M.oldFlag (rep u2))).1, hmem_old u2, by rw [heq2]; exact hadj_new_t0x⟩
        · have hu2 : u2 = ux := by
            have : M.SameVertex (rep u2) x := hsv2.trans (by rw [h, hM.t0_t0]; exact (M.sameVertex_t2 x).symm)
            rw [← hrep u2]; exact (mapVertOf_eq_iff M _ _).mpr this
          have heq1 : mapVertOf M' (M.oldFlag (rep u1)) = mapVertOf M' (M.oldFlag (M.t0 x)) :=
            (mapVertOf_eq_iff M' _ _).mpr ((M.sameVertex_subdivideEdge_old_iff x).mpr
              (hsv1.trans (by rw [h, hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm)))
          refine ⟨(mapVertOf M' (M.oldFlag (rep u1))).1, hmem_old u1,
            (mapVertOf M' M.newFlag0).1, by change _ ∈ B u2; rw [hu2]; exact hmem_new, by rw [heq1]; exact hadj_new_t0x.symm⟩
      · -- Edge `r` is NOT the subdivided edge `x`: `M'.t0 (M.oldFlag r) = M.oldFlag (M.t0 r)`.
        have ht0_r : M'.t0 (M.oldFlag r) = M.oldFlag (M.t0 r) := by
          have hne1 : r ≠ x := fun h => hsameE (by rw [h]; exact M.sameEdge_refl x)
          have hne2 : r ≠ M.t0 x := fun h => hsameE (by rw [h]; exact M.sameEdge_t0 x)
          have hne3 : r ≠ M.t2 x := fun h => hsameE (by rw [h]; exact M.sameEdge_t2 x)
          have hne4 : r ≠ M.t0 (M.t2 x) := fun h => hsameE (by rw [h]; exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _))
          simp [M', Map.subdivideEdge, Map.oldFlag, r.2, hne1, hne2, hne3, hne4]
        have hnl' : ¬ M'.SameVertex (M.oldFlag r) (M'.t0 (M.oldFlag r)) := by
          rw [ht0_r]; exact fun h => hnl ((M.sameVertex_subdivideEdge_old_iff x).mp h)
        have hadj := graphOfMap_adj_of_flag hM' hnl'
        have heq1 : mapVertOf M' (M.oldFlag (rep u1)) = mapVertOf M' (M.oldFlag r) :=
          (mapVertOf_eq_iff M' _ _).mpr ((M.sameVertex_subdivideEdge_old_iff x).mpr hsv1)
        have heq2 : mapVertOf M' (M.oldFlag (rep u2)) = mapVertOf M' (M'.t0 (M.oldFlag r)) := by
          rw [ht0_r]; exact (mapVertOf_eq_iff M' _ _).mpr ((M.sameVertex_subdivideEdge_old_iff x).mpr hsv2)
        refine ⟨(mapVertOf M' (M.oldFlag (rep u1))).1, hmem_old u1,
          (mapVertOf M' (M.oldFlag (rep u2))).1, hmem_old u2, by rwa [heq1, heq2]⟩)
  exact ⟨mod, hmod⟩

/-! ## 2. Slitting a closed map along a cut-graph (`Map.slit`) -/

section Slit

/-- The first positive step `k ≥ 1` where `M.vertexStep^[k] x` hits `K`. -/
@[expose] noncomputable def walkOutSteps (M : Map) (hM : M.IsClosed) (K : Fin M.F → Bool)
    (x : { z : Fin M.F // K z = true }) : ℕ := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ K (M.vertexStep^[k] x.1) = true := by
    let d := Function.minimalPeriod M.vertexStep x.1
    have hd : 0 < d := hM.vertexStep_pos_period x.1
    refine ⟨d, by omega, ?_⟩
    have hper : M.vertexStep^[d] x.1 = x.1 := Function.iterate_minimalPeriod
    rw [hper]; exact x.2
  exact Nat.find hex

theorem walkOutSteps_pos {M : Map} (hM : M.IsClosed) (K : Fin M.F → Bool)
    (x : { z : Fin M.F // K z = true }) : 1 ≤ walkOutSteps M hM K x := by
  classical
  exact (Nat.find_spec (p := fun k => 1 ≤ k ∧ K (M.vertexStep^[k] x.1) = true) _).1

theorem walkOutSteps_hit {M : Map} (hM : M.IsClosed) (K : Fin M.F → Bool)
    (x : { z : Fin M.F // K z = true }) :
    K (M.vertexStep^[walkOutSteps M hM K x] x.1) = true := by
  classical
  exact (Nat.find_spec (p := fun k => 1 ≤ k ∧ K (M.vertexStep^[k] x.1) = true) _).2

theorem walkOutSteps_min {M : Map} (hM : M.IsClosed) (K : Fin M.F → Bool)
    (x : { z : Fin M.F // K z = true }) {j : ℕ} (hj1 : 1 ≤ j) (hjlt : j < walkOutSteps M hM K x) :
    K (M.vertexStep^[j] x.1) = false := by
  classical
  have hnot := Nat.find_min (p := fun k => 1 ≤ k ∧ K (M.vertexStep^[k] x.1) = true) _ hjlt
  cases h : K (M.vertexStep^[j] x.1)
  · rfl
  · exact absurd ⟨hj1, h⟩ hnot

/-- The boundary `τ₁` involution on `{z // K z = true}`: walk around the vertex of `x` through
non-`K` edges until the first `K`-flag `M.t1 (M.vertexStep^[k₀ - 1] x)`. -/
@[expose] noncomputable def walkOut (M : Map) (hM : M.IsClosed) (K : Fin M.F → Bool)
    (hKt2 : ∀ z, K (M.t2 z) = K z) (x : { z : Fin M.F // K z = true }) :
    { z : Fin M.F // K z = true } :=
  let k := walkOutSteps M hM K x
  ⟨M.t1 (M.vertexStep^[k - 1] x.1), by
    have hk : 1 ≤ k := walkOutSteps_pos hM K x
    have hhit := walkOutSteps_hit hM K x
    have hsucc : M.vertexStep^[k] x.1 = M.t2 (M.t1 (M.vertexStep^[k - 1] x.1)) := by
      have hk' : (k - 1) + 1 = k := by omega
      conv_lhs => rw [← hk', Function.iterate_succ_apply']
      rfl
    rw [hsucc, hKt2] at hhit
    exact hhit⟩

/-- Helper: stepping `M.vertexStep` backward along `M.t1 (M.vertexStep^[m] z)`. -/
private lemma vertexStep_iterate_t1_vertexStep {M : Map} (hM : M.IsClosed) (z : Fin M.F) :
    ∀ j m : ℕ, j ≤ m →
      M.vertexStep^[j] (M.t1 (M.vertexStep^[m] z)) =
        if j = 0 then M.t1 (M.vertexStep^[m] z)
        else M.t2 (M.vertexStep^[m + 1 - j] z) := by
  intro j
  induction j with
  | zero => intro m _; rfl
  | succ j ih =>
    intro m hjm
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [Function.iterate_succ_apply', ih m (by omega)]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, Nat.add_sub_cancel]
      change M.t2 (M.t1 (M.t1 (M.vertexStep^[m] z))) = M.t2 (M.vertexStep^[m] z)
      rw [hM.t1_t1]
    · simp only [hj0, ↓reduceIte]
      have hm1 : (m - j) + 1 = m + 1 - j := by omega
      have hstep : M.vertexStep^[m + 1 - j] z = M.t2 (M.t1 (M.vertexStep^[m - j] z)) := by
        rw [← hm1, Function.iterate_succ_apply']; rfl
      rw [hstep]
      change M.t2 (M.t1 (M.t2 (M.t2 (M.t1 (M.vertexStep^[m - j] z))))) =
        M.t2 (M.vertexStep^[m + 1 - (j + 1)] z)
      rw [hM.t2_t2, hM.t1_t1]
      congr 2; omega

theorem walkOut_involutive {M : Map} (hM : M.IsClosed) (K : Fin M.F → Bool)
    (hKt2 : ∀ z, K (M.t2 z) = K z) (x : { z : Fin M.F // K z = true }) :
    walkOut M hM K hKt2 (walkOut M hM K hKt2 x) = x := by
  let k := walkOutSteps M hM K x
  have hk : 1 ≤ k := walkOutSteps_pos hM K x
  let y := walkOut M hM K hKt2 x
  have hy_val : y.1 = M.t1 (M.vertexStep^[k - 1] x.1) := rfl
  -- Check `walkOutSteps M hM K y = k`!
  have hstep_y : ∀ j, 1 ≤ j → j ≤ k →
      M.vertexStep^[j] y.1 = M.t2 (M.vertexStep^[k - j] x.1) := by
    intro j hj1 hjk
    by_cases hjlt : j ≤ k - 1
    · rw [hy_val, vertexStep_iterate_t1_vertexStep hM x.1 j (k - 1) hjlt]
      simp only [show j ≠ 0 by omega, ↓reduceIte]
      congr 2; omega
    · have hjeq : j = k := by omega
      subst hjeq
      have hsucc : M.vertexStep^[k] y.1 = M.vertexStep (M.vertexStep^[k - 1] y.1) := by
        have hk' : (k - 1) + 1 = k := by omega
        conv_lhs => rw [← hk', Function.iterate_succ_apply']
      rw [hsucc, hy_val, vertexStep_iterate_t1_vertexStep hM x.1 (k - 1) (k - 1) le_rfl]
      by_cases hk1 : k = 1
      · rw [hk1]
        simp only [Nat.sub_self, ↓reduceIte, Function.iterate_zero, id_eq]
        change M.t2 (M.t1 (M.t1 x.1)) = M.t2 x.1
        rw [hM.t1_t1]
      · simp only [show k - 1 ≠ 0 by omega, ↓reduceIte, show k - 1 + 1 - (k - 1) = 1 by omega,
          Function.iterate_one, Nat.sub_self, Function.iterate_zero, id_eq]
        change M.t2 (M.t1 (M.t2 (M.t2 (M.t1 x.1)))) = M.t2 x.1
        rw [hM.t2_t2, hM.t1_t1]
  have hky : walkOutSteps M hM K y = k := by
    apply le_antisymm
    · classical
      refine Nat.find_min' _ ⟨hk, ?_⟩
      rw [hstep_y k hk le_rfl, Nat.sub_self, Function.iterate_zero, id_eq, hKt2]
      exact x.2
    · by_contra hlt
      push Not at hlt
      have hpos := walkOutSteps_pos hM K y
      have hhit := walkOutSteps_hit hM K y
      rw [hstep_y (walkOutSteps M hM K y) hpos (le_of_lt hlt), hKt2] at hhit
      have hmin := walkOutSteps_min hM K x (j := k - walkOutSteps M hM K y) (by omega) (by omega)
      rw [hmin] at hhit; cases hhit
  apply Subtype.ext
  change M.t1 (M.vertexStep^[walkOutSteps M hM K y - 1] y.1) = x.1
  rw [hky]
  by_cases hk1 : k = 1
  · rw [hk1]
    simp only [Nat.sub_self, Function.iterate_zero, id_eq, hy_val, hk1]
    exact hM.t1_t1 x.1
  · rw [hstep_y (k - 1) (by omega) (by omega), show k - (k - 1) = 1 by omega, Function.iterate_one]
    change M.t1 (M.t2 (M.t2 (M.t1 x.1))) = x.1
    rw [hM.t2_t2, hM.t1_t1]

theorem walkOut_ne {M : Map} (hM : M.IsClosed) (K : Fin M.F → Bool)
    (hKt2 : ∀ z, K (M.t2 z) = K z) (x : { z : Fin M.F // K z = true }) :
    walkOut M hM K hKt2 x ≠ x := by
  intro heq
  have hval := congrArg Subtype.val heq
  change M.t1 (M.vertexStep^[walkOutSteps M hM K x - 1] x.1) = x.1 at hval
  have ht1 : M.vertexStep^[walkOutSteps M hM K x - 1] x.1 = M.t1 x.1 :=
    hM.t1_injective (by rw [hval, hM.t1_t1])
  exact hM.not_sameVertexOrbit_t1 x.1 ⟨walkOutSteps M hM K x - 1, ht1⟩

/-- Flag type of `M.slit K`: old flags `Fin M.F` plus new boundary flags `{z : Fin M.F // K z = true}`. -/
abbrev SlitFlags (M : Map) (K : Fin M.F → Bool) :=
  Fin M.F ⊕ { z : Fin M.F // K z = true }

/-- Canonical bijection between `Fin (Nat.card (SlitFlags M K))` and `SlitFlags M K`. -/
@[expose] noncomputable def slitEquiv (M : Map) (K : Fin M.F → Bool) :
    Fin (Nat.card (SlitFlags M K)) ≃ SlitFlags M K :=
  (Finite.equivFinOfCardEq rfl).symm

/-- Slitting a closed map `M` along an edge-invariant subset `K : Fin M.F → Bool`
(`K (M.t0 z) = K z`, `K (M.t2 z) = K z`). -/
@[expose] noncomputable def Map.slit (M : Map) (hM : M.IsClosed) (K : Fin M.F → Bool)
    (hKt0 : ∀ z, K (M.t0 z) = K z) (hKt2 : ∀ z, K (M.t2 z) = K z) : Map where
  F := Nat.card (SlitFlags M K)
  t0 z :=
    let e := slitEquiv M K
    e.symm <| match e z with
      | Sum.inl x => Sum.inl (M.t0 x)
      | Sum.inr x => Sum.inr ⟨M.t0 x.1, by rw [hKt0]; exact x.2⟩
  t1 z :=
    let e := slitEquiv M K
    e.symm <| match e z with
      | Sum.inl x => Sum.inl (M.t1 x)
      | Sum.inr x => Sum.inr (walkOut M hM K hKt2 x)
  t2 z :=
    let e := slitEquiv M K
    e.symm <| match e z with
      | Sum.inl x => if h : K x = true then Sum.inr ⟨x, h⟩ else Sum.inl (M.t2 x)
      | Sum.inr x => Sum.inl x.1

/-- Embed an old flag `x : Fin M.F` into `M.slit`. -/
@[expose] noncomputable def slitInl (M : Map) (hM : M.IsClosed) (K : Fin M.F → Bool)
    (hKt0 : ∀ z, K (M.t0 z) = K z) (hKt2 : ∀ z, K (M.t2 z) = K z) (x : Fin M.F) :
    Fin (M.slit hM K hKt0 hKt2).F :=
  (slitEquiv M K).symm (Sum.inl x)

/-- Embed a new boundary flag `x : {z // K z = true}` into `M.slit`. -/
@[expose] noncomputable def slitInr (M : Map) (hM : M.IsClosed) (K : Fin M.F → Bool)
    (hKt0 : ∀ z, K (M.t0 z) = K z) (hKt2 : ∀ z, K (M.t2 z) = K z)
    (x : { z : Fin M.F // K z = true }) : Fin (M.slit hM K hKt0 hKt2).F :=
  (slitEquiv M K).symm (Sum.inr x)

section SlitProps

variable {M : Map} (hM : M.IsClosed) (K : Fin M.F → Bool)
  (hKt0 : ∀ z, K (M.t0 z) = K z) (hKt2 : ∀ z, K (M.t2 z) = K z)

theorem slit_t0_inl (x : Fin M.F) :
    (M.slit hM K hKt0 hKt2).t0 (slitInl M hM K hKt0 hKt2 x) = slitInl M hM K hKt0 hKt2 (M.t0 x) := by
  simp [Map.slit, slitInl]

theorem slit_t0_inr (x : { z : Fin M.F // K z = true }) :
    (M.slit hM K hKt0 hKt2).t0 (slitInr M hM K hKt0 hKt2 x) =
      slitInr M hM K hKt0 hKt2 ⟨M.t0 x.1, by rw [hKt0]; exact x.2⟩ := by
  simp [Map.slit, slitInr]

theorem slit_t1_inl (x : Fin M.F) :
    (M.slit hM K hKt0 hKt2).t1 (slitInl M hM K hKt0 hKt2 x) = slitInl M hM K hKt0 hKt2 (M.t1 x) := by
  simp [Map.slit, slitInl]

theorem slit_t1_inr (x : { z : Fin M.F // K z = true }) :
    (M.slit hM K hKt0 hKt2).t1 (slitInr M hM K hKt0 hKt2 x) =
      slitInr M hM K hKt0 hKt2 (walkOut M hM K hKt2 x) := by
  simp [Map.slit, slitInr]

theorem slit_t2_inl_pos {x : Fin M.F} (hx : K x = true) :
    (M.slit hM K hKt0 hKt2).t2 (slitInl M hM K hKt0 hKt2 x) =
      slitInr M hM K hKt0 hKt2 ⟨x, hx⟩ := by
  simp [Map.slit, slitInl, slitInr, hx]

theorem slit_t2_inl_neg {x : Fin M.F} (hx : K x = false) :
    (M.slit hM K hKt0 hKt2).t2 (slitInl M hM K hKt0 hKt2 x) =
      slitInl M hM K hKt0 hKt2 (M.t2 x) := by
  simp [Map.slit, slitInl, hx]

theorem slit_t2_inr (x : { z : Fin M.F // K z = true }) :
    (M.slit hM K hKt0 hKt2).t2 (slitInr M hM K hKt0 hKt2 x) =
      slitInl M hM K hKt0 hKt2 x.1 := by
  simp [Map.slit, slitInl, slitInr]

theorem slit_cases (z : Fin (M.slit hM K hKt0 hKt2).F) :
    (∃ x : Fin M.F, z = slitInl M hM K hKt0 hKt2 x) ∨
    (∃ x : { z : Fin M.F // K z = true }, z = slitInr M hM K hKt0 hKt2 x) := by
  rcases h : slitEquiv M K z with x | x
  · left; exact ⟨x, ((slitEquiv M K).symm_apply_apply z).symm.trans (congrArg _ h)⟩
  · right; exact ⟨x, ((slitEquiv M K).symm_apply_apply z).symm.trans (congrArg _ h)⟩

theorem slitInl_inj {x y : Fin M.F} :
    slitInl M hM K hKt0 hKt2 x = slitInl M hM K hKt0 hKt2 y ↔ x = y := by
  unfold slitInl
  exact (slitEquiv M K).symm.injective.eq_iff.trans (by simp)

theorem slitInr_inj {x y : { z : Fin M.F // K z = true }} :
    slitInr M hM K hKt0 hKt2 x = slitInr M hM K hKt0 hKt2 y ↔ x = y := by
  unfold slitInr
  exact (slitEquiv M K).symm.injective.eq_iff.trans (by simp)

theorem slitInl_ne_slitInr (x : Fin M.F) (y : { z : Fin M.F // K z = true }) :
    slitInl M hM K hKt0 hKt2 x ≠ slitInr M hM K hKt0 hKt2 y := by
  intro h; have := (slitEquiv M K).symm.injective h; cases this

/-- All non-connectivity closed-map axioms hold unconditionally for `M.slit K`. -/
theorem slit_axioms :
    let S := M.slit hM K hKt0 hKt2
    0 < S.F ∧
    (∀ z, S.t0 (S.t0 z) = z ∧ S.t1 (S.t1 z) = z ∧ S.t2 (S.t2 z) = z) ∧
    (∀ z, S.t0 z ≠ z ∧ S.t1 z ≠ z ∧ S.t2 z ≠ z) ∧
    (∀ z, S.t0 (S.t2 z) = S.t2 (S.t0 z) ∧ S.t0 z ≠ S.t2 z) := by
  let S := M.slit hM K hKt0 hKt2
  have hF : 0 < S.F := by
    have hsum : Nat.card (SlitFlags M K) = M.F + Nat.card { z : Fin M.F // K z = true } := by
      rw [card_sum_eq, Nat.card_fin]
    have := hM.F_pos
    change 0 < Nat.card (SlitFlags M K)
    omega
  refine ⟨hF, ?_, ?_, ?_⟩
  · intro z
    rcases slit_cases hM K hKt0 hKt2 z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [slit_t0_inl, slit_t0_inl, hM.t0_t0]
      · rw [slit_t1_inl, slit_t1_inl, hM.t1_t1]
      · cases hx : K x
        · rw [slit_t2_inl_neg hM K hKt0 hKt2 hx,
              slit_t2_inl_neg hM K hKt0 hKt2 (by rw [hKt2, hx]), hM.t2_t2]
        · rw [slit_t2_inl_pos hM K hKt0 hKt2 hx, slit_t2_inr]
    · refine ⟨?_, ?_, ?_⟩
      · rw [slit_t0_inr, slit_t0_inr]; congr 1; exact Subtype.ext (hM.t0_t0 x.1)
      · rw [slit_t1_inr, slit_t1_inr, walkOut_involutive]
      · rw [slit_t2_inr, slit_t2_inl_pos hM K hKt0 hKt2 x.2]
  · intro z
    rcases slit_cases hM K hKt0 hKt2 z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [slit_t0_inl]; exact (slitInl_inj hM K hKt0 hKt2).ne.mpr (hM.t0_ne x)
      · rw [slit_t1_inl]; exact (slitInl_inj hM K hKt0 hKt2).ne.mpr (hM.t1_ne x)
      · cases hx : K x
        · rw [slit_t2_inl_neg hM K hKt0 hKt2 hx]; exact (slitInl_inj hM K hKt0 hKt2).ne.mpr (hM.t2_ne x)
        · rw [slit_t2_inl_pos hM K hKt0 hKt2 hx]; exact (slitInl_ne_slitInr hM K hKt0 hKt2 _ _).symm
    · refine ⟨?_, ?_, ?_⟩
      · rw [slit_t0_inr]; intro h
        have := congrArg Subtype.val ((slitInr_inj hM K hKt0 hKt2).mp h)
        exact hM.t0_ne x.1 this
      · rw [slit_t1_inr]; intro h
        exact walkOut_ne hM K hKt2 x ((slitInr_inj hM K hKt0 hKt2).mp h)
      · rw [slit_t2_inr]; exact slitInl_ne_slitInr hM K hKt0 hKt2 _ _
  · intro z
    rcases slit_cases hM K hKt0 hKt2 z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · cases hx : K x
      · have hx0 : K (M.t0 x) = false := by rw [hKt0, hx]
        refine ⟨?_, ?_⟩
        · rw [slit_t2_inl_neg hM K hKt0 hKt2 hx, slit_t0_inl, slit_t0_inl,
              slit_t2_inl_neg hM K hKt0 hKt2 hx0, hM.t0_t2]
        · rw [slit_t0_inl, slit_t2_inl_neg hM K hKt0 hKt2 hx]
          exact (slitInl_inj hM K hKt0 hKt2).ne.mpr (hM.t0_ne_t2 x)
      · have hx0 : K (M.t0 x) = true := by rw [hKt0, hx]
        refine ⟨?_, ?_⟩
        · rw [slit_t2_inl_pos hM K hKt0 hKt2 hx, slit_t0_inr, slit_t0_inl,
              slit_t2_inl_pos hM K hKt0 hKt2 hx0]
        · rw [slit_t0_inl, slit_t2_inl_pos hM K hKt0 hKt2 hx]
          exact slitInl_ne_slitInr hM K hKt0 hKt2 _ _
    · refine ⟨?_, ?_⟩
      · rw [slit_t2_inr, slit_t0_inl, slit_t0_inr, slit_t2_inr]
      · rw [slit_t0_inr, slit_t2_inr]
        exact (slitInl_ne_slitInr hM K hKt0 hKt2 _ _).symm

/-- Old flags and new boundary flags never share a face in `M.slit K`. -/
theorem slit_not_sameFace_inl_inr (x : Fin M.F) (y : { z : Fin M.F // K z = true }) :
    ¬ (M.slit hM K hKt0 hKt2).SameFace
        (slitInl M hM K hKt0 hKt2 x) (slitInr M hM K hKt0 hKt2 y) := by
  let S := M.slit hM K hKt0 hKt2
  let isL : Fin S.F → Bool := fun z => match slitEquiv M K z with | Sum.inl _ => true | Sum.inr _ => false
  have hinv : ∀ a b, S.fStep a b → isL a = isL b := by
    rintro a _ (rfl | rfl)
    · rcases slit_cases hM K hKt0 hKt2 a with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · rw [slit_t0_inl]; simp [isL, slitInl]
      · rw [slit_t0_inr]; simp [isL, slitInr]
    · rcases slit_cases hM K hKt0 hKt2 a with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · rw [slit_t1_inl]; simp [isL, slitInl]
      · rw [slit_t1_inr]; simp [isL, slitInr]
  intro hsf
  have heq := eqvGen_cls_eq isL hinv (Map.sameFace_iff_eqvGen.mp hsf)
  simp [isL, slitInl, slitInr] at heq

/-- Two old flags share a face in `M.slit K` iff they share a face in `M`. -/
theorem slit_sameFace_inl_iff (x y : Fin M.F) :
    (M.slit hM K hKt0 hKt2).SameFace
      (slitInl M hM K hKt0 hKt2 x) (slitInl M hM K hKt0 hKt2 y) ↔ M.SameFace x y := by
  let S := M.slit hM K hKt0 hKt2
  constructor
  · intro hsf
    let cls : Fin S.F → Option (Quot M.fStep) := fun z =>
      match slitEquiv M K z with | Sum.inl u => some (Quot.mk M.fStep u) | Sum.inr _ => none
    have hinv : ∀ a b, S.fStep a b → cls a = cls b := by
      rintro a _ (rfl | rfl)
      · rcases slit_cases hM K hKt0 hKt2 a with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · rw [slit_t0_inl]; simp only [cls, slitInl, Equiv.apply_symm_apply]; exact congrArg some (M.sameFace_t0 u)
        · rw [slit_t0_inr]; simp [cls, slitInr]
      · rcases slit_cases hM K hKt0 hKt2 a with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · rw [slit_t1_inl]; simp only [cls, slitInl, Equiv.apply_symm_apply]; exact congrArg some (M.sameFace_t1 u)
        · rw [slit_t1_inr]; simp [cls, slitInr]
    have heq := eqvGen_cls_eq cls hinv (Map.sameFace_iff_eqvGen.mp hsf)
    simp only [cls, slitInl, Equiv.apply_symm_apply, Option.some.injEq] at heq
    exact heq
  · intro hsf
    rw [Map.sameFace_iff_eqvGen]
    exact eqvGen_map (slitInl M hM K hKt0 hKt2) (fun a b hab => by
      rcases hab with rfl | rfl
      · exact Or.inl (slit_t0_inl hM K hKt0 hKt2 a).symm
      · exact Or.inr (slit_t1_inl hM K hKt0 hKt2 a).symm) (Map.sameFace_iff_eqvGen.mp hsf)

/-- Vertex-step invariance on `M.slit K`: the only `inr` flags in the same vertex of `M.slit K`
as `slitInr x` are `slitInr x` and `slitInr (walkOut x)`. -/
theorem slit_sameVertex_inr_iff (x y : { z : Fin M.F // K z = true }) :
    (M.slit hM K hKt0 hKt2).SameVertex
      (slitInr M hM K hKt0 hKt2 x) (slitInr M hM K hKt0 hKt2 y) ↔
      y = x ∨ y = walkOut M hM K hKt2 x := by
  let S := M.slit hM K hKt0 hKt2
  constructor
  · intro hsv
    -- Define the sector of `x`: `{inr x, inr (walkOut x)}` plus `{inl (M.vertexStep^[j] x), inl (M.t1 (M.vertexStep^[j] x))}`
    -- for `0 ≤ j < k = walkOutSteps M hM K x`. It is closed under `S.vStep`!
    let k := walkOutSteps M hM K x
    have hk : 1 ≤ k := walkOutSteps_pos hM K x
    let inSec : Fin S.F → Bool := fun z =>
      open Classical in
      match slitEquiv M K z with
      | Sum.inr w => decide (w = x ∨ w = walkOut M hM K hKt2 x)
      | Sum.inl u => decide (∃ j < k, u = M.vertexStep^[j] x.1 ∨ u = M.t1 (M.vertexStep^[j] x.1))
    have hinv : ∀ a b, S.vStep a b → inSec a = inSec b := by
      rintro a _ (rfl | rfl)
      · rcases slit_cases hM K hKt0 hKt2 a with ⟨u, rfl⟩ | ⟨w, rfl⟩
        · rw [slit_t1_inl]
          simp only [inSec, slitInl, Equiv.apply_symm_apply, decide_eq_decide]
          constructor <;> rintro ⟨j, hj, h1 | h2⟩
          · exact ⟨j, hj, Or.inr (by rw [h1])⟩
          · exact ⟨j, hj, Or.inl (by rw [h2, hM.t1_t1])⟩
          · exact ⟨j, hj, Or.inr (by rw [← h1, hM.t1_t1])⟩
          · exact ⟨j, hj, Or.inl (hM.t1_injective h2)⟩
        · rw [slit_t1_inr]
          simp only [inSec, slitInr, Equiv.apply_symm_apply, decide_eq_decide]
          constructor
          · rintro (rfl | rfl)
            · exact Or.inr rfl
            · exact Or.inl (walkOut_involutive hM K hKt2 x)
          · rintro (h | h)
            · right; rw [← h, walkOut_involutive]
            · left; exact (walkOut_involutive hM K hKt2 w).symm.trans (congrArg _ h |>.trans (walkOut_involutive hM K hKt2 x))
      · rcases slit_cases hM K hKt0 hKt2 a with ⟨u, rfl⟩ | ⟨w, rfl⟩
        · cases hu : K u
          · rw [slit_t2_inl_neg hM K hKt0 hKt2 hu]
            simp only [inSec, slitInl, Equiv.apply_symm_apply, decide_eq_decide]
            constructor
            · rintro ⟨j, hj, rfl | rfl⟩
              · have hjpos : 1 ≤ j := by
                  by_contra h0; have hj0 : j = 0 := by omega
                  subst hj0; simp [x.2] at hu
                refine ⟨j - 1, by omega, Or.inr ?_⟩
                have hsucc : M.vertexStep^[j] x.1 = M.t2 (M.t1 (M.vertexStep^[j - 1] x.1)) := by
                  have h' : (j - 1) + 1 = j := by omega
                  conv_lhs => rw [← h', Function.iterate_succ_apply']
                  rfl
                rw [hsucc, hM.t2_t2]
              · have hlt : j + 1 < k := by
                  by_contra hge
                  have heq : j + 1 = k := by omega
                  have hhit := walkOutSteps_hit hM K x
                  have hsucc : M.vertexStep^[k] x.1 = M.t2 (M.t1 (M.vertexStep^[j] x.1)) := by
                    rw [← heq, Function.iterate_succ_apply']; rfl
                  rw [hsucc, hKt2, hu] at hhit; cases hhit
                exact ⟨j + 1, hlt, Or.inl (by rw [Function.iterate_succ_apply']; rfl)⟩
            · rintro ⟨j, hj, h1 | h2⟩
              · have hjpos : 1 ≤ j := by
                  by_contra h0; have hj0 : j = 0 := by omega
                  subst hj0; simp only [Function.iterate_zero, id_eq] at h1
                  have hku : K u = true := by rw [← hKt2, h1]; exact x.2
                  rw [hu] at hku; cases hku
                refine ⟨j - 1, by omega, Or.inr ?_⟩
                have hsucc : M.vertexStep^[j] x.1 = M.t2 (M.t1 (M.vertexStep^[j - 1] x.1)) := by
                  have h' : (j - 1) + 1 = j := by omega
                  conv_lhs => rw [← h', Function.iterate_succ_apply']
                  rfl
                rw [hsucc] at h1; exact hM.t2_injective h1
              · have hlt : j + 1 < k := by
                  by_contra hge
                  have heq : j + 1 = k := by omega
                  have hhit := walkOutSteps_hit hM K x
                  have hsucc : M.vertexStep^[k] x.1 = M.t2 (M.t1 (M.vertexStep^[j] x.1)) := by
                    rw [← heq, Function.iterate_succ_apply']; rfl
                  rw [hsucc, ← h2, hM.t2_t2, hu] at hhit; cases hhit
                refine ⟨j + 1, hlt, Or.inl ?_⟩
                rw [Function.iterate_succ_apply']; change u = M.t2 (M.t1 _)
                rw [← h2, hM.t2_t2]
          · rw [slit_t2_inl_pos hM K hKt0 hKt2 hu]
            simp only [inSec, slitInl, slitInr, Equiv.apply_symm_apply, decide_eq_decide]
            constructor
            · rintro ⟨j, hj, h1 | h2⟩
              · have hj0 : j = 0 := by
                  by_contra hne
                  have hmin := walkOutSteps_min hM K x (j := j) (by omega) hj
                  rw [← h1, hu] at hmin; cases hmin
                subst hj0; left; exact Subtype.ext h1
              · have hjk : j = k - 1 := by
                  by_contra hne
                  have hmin := walkOutSteps_min hM K x (j := j + 1) (by omega) (by omega)
                  have hsucc : M.vertexStep^[j + 1] x.1 = M.t2 u := by
                    rw [Function.iterate_succ_apply']; change M.t2 (M.t1 _) = M.t2 u; rw [← h2]
                  rw [hsucc, hKt2, hu] at hmin; cases hmin
                subst hjk; right; exact Subtype.ext h2
            · rintro (h1 | h2)
              · exact ⟨0, hk, Or.inl (congrArg Subtype.val h1)⟩
              · exact ⟨k - 1, by omega, Or.inr (congrArg Subtype.val h2)⟩
        · rw [slit_t2_inr]
          simp only [inSec, slitInl, slitInr, Equiv.apply_symm_apply, decide_eq_decide]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨0, hk, Or.inl rfl⟩
            · exact ⟨k - 1, by omega, Or.inr rfl⟩
          · rintro ⟨j, hj, h1 | h2⟩
            · have hj0 : j = 0 := by
                by_contra hne
                have hmin := walkOutSteps_min hM K x (j := j) (by omega) hj
                rw [← h1, w.2] at hmin; cases hmin
              subst hj0; left; exact Subtype.ext h1
            · have hjk : j = k - 1 := by
                by_contra hne
                have hmin := walkOutSteps_min hM K x (j := j + 1) (by omega) (by omega)
                have hsucc : M.vertexStep^[j + 1] x.1 = M.t2 w.1 := by
                  rw [Function.iterate_succ_apply']; change M.t2 (M.t1 _) = M.t2 w.1; rw [← h2]
                rw [hsucc, hKt2, w.2] at hmin; cases hmin
              subst hjk; right; exact Subtype.ext h2
    have heq := eqvGen_cls_eq inSec hinv (Map.sameVertex_iff_eqvGen.mp hsv)
    have hx_t : inSec (slitInr M hM K hKt0 hKt2 x) = true := by
      simp [inSec, slitInr]
    rw [hx_t] at heq
    have hy_t : inSec (slitInr M hM K hKt0 hKt2 y) = true := heq.symm
    simpa [inSec, slitInr] using hy_t
  · rintro (rfl | rfl)
    · exact S.sameVertex_refl _
    · rw [← slit_t1_inr hM K hKt0 hKt2 x]
      exact S.sameVertex_t1 _

/-- Whenever `M.slit K` is closed and all `inr` flags lie in one face, that outer face is simple
(`Map.IsSimpleFace`). -/
theorem slit_isSimpleFace_inr (hS : (M.slit hM K hKt0 hKt2).IsClosed)
    (x₀ : { z : Fin M.F // K z = true }) :
    (M.slit hM K hKt0 hKt2).IsSimpleFace (slitInr M hM K hKt0 hKt2 x₀) := by
  let S := M.slit hM K hKt0 hKt2
  let f₀ := slitInr M hM K hKt0 hKt2 x₀
  refine ⟨?_, ?_⟩
  · intro z hsf hsf2
    rcases slit_cases hM K hKt0 hKt2 z with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact slit_not_sameFace_inl_inr hM K hKt0 hKt2 u x₀ hsf.symm
    · rw [slit_t2_inr] at hsf2
      exact slit_not_sameFace_inl_inr hM K hKt0 hKt2 u.1 x₀ hsf2.symm
  · intro i j hsv
    have hiter_inr : ∀ m, ∃ w : { z : Fin M.F // K z = true },
        S.faceStep^[m] f₀ = slitInr M hM K hKt0 hKt2 w := by
      intro m
      induction m with
      | zero => exact ⟨x₀, rfl⟩
      | succ m ih =>
        obtain ⟨w, hw⟩ := ih
        rw [Function.iterate_succ_apply', hw]
        refine ⟨walkOut M hM K hKt2 ⟨M.t0 w.1, by rw [hKt0]; exact w.2⟩, ?_⟩
        change S.t1 (S.t0 (slitInr M hM K hKt0 hKt2 w)) = _
        rw [slit_t0_inr, slit_t1_inr]
    obtain ⟨wi, hwi⟩ := hiter_inr i.1
    obtain ⟨wj, hwj⟩ := hiter_inr j.1
    rw [hwi, hwj, slit_sameVertex_inr_iff] at hsv
    rcases hsv with heq | heq
    · have hflag : S.faceStep^[i.1] f₀ = S.faceStep^[j.1] f₀ := by rw [hwi, hwj, heq]
      exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 j.2).mp hflag)
    · exfalso
      have ht1 : S.faceStep^[j.1] f₀ = S.t1 (S.faceStep^[i.1] f₀) := by
        rw [hwj, hwi, heq, slit_t1_inr]
      have hsame_orb : S.SameFaceOrbit (S.faceStep^[i.1] f₀) (S.t1 (S.faceStep^[i.1] f₀)) := by
        rw [← ht1]
        have h1 : S.SameFaceOrbit f₀ (S.faceStep^[i.1] f₀) := ⟨i.1, rfl⟩
        have h2 : S.SameFaceOrbit f₀ (S.faceStep^[j.1] f₀) := ⟨j.1, rfl⟩
        rcases hS.sameFaceOrbit_symm h1 with ⟨a, ha⟩
        rcases h2 with ⟨b, hb⟩
        exact ⟨b + a, by rw [Function.iterate_add_apply, ha, hb]⟩
      exact hS.not_sameFaceOrbit_t1 _ hsame_orb

end SlitProps

end Slit

end

end MinorDecomp
