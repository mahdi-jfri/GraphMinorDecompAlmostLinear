module

public import MinorDecomp.Lean.Defs
import GraphMinor.Menger.SimpleGraph
import Mathlib.Data.Set.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Menger's theorem for `Graph`

This file bridges `GraphMinor.Menger.exists_disjointPaths` (from the `GraphMinor` package) to the
statement's `Graph` type and the shared separator and disjoint-path definitions in
`MinorDecomp/Lean/Defs.lean`.

Main definitions (for induced subgraphs `G[V]`):
* `Graph.IsSeparatorIn G V X₁ X₂ S`: `S ⊆ V` intersects every `(X₁, X₂)`-path whose vertices lie
  in `V`.
* `Graph.IsMinSeparatorIn G V X₁ X₂ S`: `S` is a minimum-size `(X₁, X₂)`-separator in `G[V]`.
* `Graph.HasDisjointPathsIn G V X₁ X₂ k`: `G` has `k` pairwise vertex-disjoint `(X₁, X₂)`-paths
  whose vertices all lie in `V`.

Main results:
* `Graph.exists_disjointPathsIn_of_separatorIn` and `Graph.card_le_of_disjointPathsIn_and_separatorIn`,
  combined in `Graph.menger_in`: Menger's theorem in `G[V]` for any allowed vertex set `V`.
* `Graph.exists_disjointPaths_of_separator` and `Graph.menger`: Menger's theorem in a valid graph
  `G` for vertex sets `X₁, X₂ ⊆ Finset.range G.n`.
* `Graph.isSeparator_iff_not_reachable`: equivalence between `Graph.IsSeparator` and separation of
  connected components of `G - S`.
-/

namespace MinorDecomp

namespace Graph

/-! ## Separators and disjoint paths in an induced subgraph `G[V]` -/

@[expose] public section

/-- `S` is an `(X₁, X₂)`-separator in the induced subgraph `G[V]`: `S ⊆ V` and `S` meets every
`(X₁, X₂)`-path of `G` whose vertices all lie in `V`. -/
def IsSeparatorIn (G : Graph) (V X₁ X₂ S : Finset ℕ) : Prop :=
  S ⊆ V ∧
  ∀ u ∈ X₁, ∀ v ∈ X₂, ∀ p : G.adj.Walk u v, p.IsPath →
    (∀ w ∈ p.support, w ∈ V) → ∃ w ∈ p.support, w ∈ S

/-- `S` is a minimum-size `(X₁, X₂)`-separator in `G[V]`. -/
def IsMinSeparatorIn (G : Graph) (V X₁ X₂ S : Finset ℕ) : Prop :=
  G.IsSeparatorIn V X₁ X₂ S ∧ ∀ S', G.IsSeparatorIn V X₁ X₂ S' → S.card ≤ S'.card

/-- `G[V]` has `k` pairwise vertex-disjoint `(X₁, X₂)`-paths (all vertices in `V`). -/
def HasDisjointPathsIn (G : Graph) (V X₁ X₂ : Finset ℕ) (k : ℕ) : Prop :=
  ∃ P : Fin k → G.XYPath X₁ X₂,
    (∀ i : Fin k, ∀ w ∈ (P i).walk.support, w ∈ V) ∧
    ∀ i j : Fin k, i ≠ j → ∀ v, v ∈ (P i).walk.support → v ∉ (P j).walk.support

end

public section

lemma isSeparatorIn_iff_walk {G : Graph} {V X₁ X₂ S : Finset ℕ} :
    G.IsSeparatorIn V X₁ X₂ S ↔
      S ⊆ V ∧
      ∀ u ∈ X₁, ∀ v ∈ X₂, ∀ p : G.adj.Walk u v,
        (∀ w ∈ p.support, w ∈ V) → ∃ w ∈ p.support, w ∈ S := by
  classical
  constructor
  · rintro ⟨hS, hsep⟩
    refine ⟨hS, fun u hu v hv p hpV => ?_⟩
    have hpathV : ∀ w ∈ p.toPath.1.support, w ∈ V :=
      fun w hw => hpV w (p.support_toPath_subset_support hw)
    obtain ⟨w, hw, hwS⟩ := hsep u hu v hv p.toPath.1 p.toPath.2 hpathV
    exact ⟨w, p.support_toPath_subset_support hw, hwS⟩
  · rintro ⟨hS, hsep⟩
    exact ⟨hS, fun u hu v hv p _ hpV => hsep u hu v hv p hpV⟩

lemma HasDisjointPathsIn.toHasDisjointPaths {G : Graph} {V X₁ X₂ : Finset ℕ} {k : ℕ}
    (h : G.HasDisjointPathsIn V X₁ X₂ k) : G.HasDisjointPaths X₁ X₂ k :=
  let ⟨P, _, hdisj⟩ := h
  ⟨P, hdisj⟩

lemma HasDisjointPaths.mono_k {G : Graph} {X₁ X₂ : Finset ℕ} {k k' : ℕ}
    (h : G.HasDisjointPaths X₁ X₂ k) (hle : k' ≤ k) : G.HasDisjointPaths X₁ X₂ k' := by
  rcases h with ⟨P, hdisj⟩
  refine ⟨fun i => P (Fin.castLE hle i), fun i j hij => ?_⟩
  exact hdisj (Fin.castLE hle i) (Fin.castLE hle j) (fun heq => hij (Fin.castLE_injective hle heq))

lemma HasDisjointPathsIn.mono_k {G : Graph} {V X₁ X₂ : Finset ℕ} {k k' : ℕ}
    (h : G.HasDisjointPathsIn V X₁ X₂ k) (hle : k' ≤ k) : G.HasDisjointPathsIn V X₁ X₂ k' := by
  rcases h with ⟨P, hV, hdisj⟩
  refine ⟨fun i => P (Fin.castLE hle i), fun i => hV (Fin.castLE hle i), fun i j hij => ?_⟩
  exact hdisj (Fin.castLE hle i) (Fin.castLE hle j) (fun heq => hij (Fin.castLE_injective hle heq))

/-- Weak duality (pigeonhole) in `G[V]`: `k` pairwise vertex-disjoint `(X₁, X₂)`-paths in `G[V]`
require every `(X₁, X₂)`-separator in `G[V]` to have at least `k` vertices. -/
theorem card_le_of_disjointPathsIn_and_separatorIn {G : Graph} {V X₁ X₂ S : Finset ℕ} {k : ℕ}
    (hP : G.HasDisjointPathsIn V X₁ X₂ k) (hS : G.IsSeparatorIn V X₁ X₂ S) : k ≤ S.card := by
  classical
  rcases hP with ⟨P, hV, hdisj⟩
  have hhit : ∀ i : Fin k, ∃ w ∈ (P i).walk.support, w ∈ S := fun i =>
    hS.2 (P i).start (P i).start_mem (P i).finish (P i).finish_mem (P i).walk (P i).isPath (hV i)
  choose f hf_supp hf_mem using hhit
  have hinj : Function.Injective (fun i : Fin k => (⟨f i, hf_mem i⟩ : S)) := by
    intro i j hij
    by_contra hne
    have hfeq : f i = f j := congrArg Subtype.val hij
    exact hdisj i j hne (f i) (hf_supp i) (hfeq ▸ hf_supp j)
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa using hcard

end

/-! ## Lifting and projecting walks on induced subgraphs -/

private lemma liftWalk_induce {G : Graph} {V : Set ℕ} {u v : ℕ}
    (p : G.adj.Walk u v) (hp : ∀ w ∈ p.support, w ∈ V) :
    ∃ p' : (G.adj.induce V).Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩,
      p'.support.map Subtype.val = p.support := by
  induction p with
  | nil =>
    exact ⟨.nil, rfl⟩
  | @cons a b c hab rest ih =>
    have hrest : ∀ w ∈ rest.support, w ∈ V :=
      fun w hw => hp w (List.mem_cons_of_mem a hw)
    obtain ⟨p', hp'⟩ := ih hrest
    have hab' : (G.adj.induce V).Adj ⟨a, hp a (SimpleGraph.Walk.start_mem_support _)⟩
        ⟨b, hrest b rest.start_mem_support⟩ := hab
    refine ⟨SimpleGraph.Walk.cons hab' p', ?_⟩
    simp [hp']

private lemma IsValid.mem_range_of_mem_support {G : Graph} (hG : G.IsValid) {u v : ℕ}
    (p : G.adj.Walk u v) (hu : u < G.n) : ∀ w ∈ p.support, w < G.n := by
  induction p with
  | nil =>
    intro w hw
    simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact hw ▸ hu
  | @cons a b c hab rest ih =>
    intro w hw
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hu
    · exact ih (hG.adj_lt hab).2 w hw

/-! ## Menger's theorem in `G[V]` and in `G` -/

public section

/-- Menger's theorem in `G[V]`: if every `(X₁, X₂)`-separator in `G[V]` has size at least `k`,
then `G[V]` contains `k` pairwise vertex-disjoint `(X₁, X₂)`-paths. Proved from
`GraphMinor.Menger.exists_disjointPaths`. -/
theorem exists_disjointPathsIn_of_separatorIn {G : Graph} {V X₁ X₂ : Finset ℕ} {k : ℕ}
    (h : ∀ S : Finset ℕ, G.IsSeparatorIn V X₁ X₂ S → k ≤ S.card) :
    G.HasDisjointPathsIn V X₁ X₂ k := by
  classical
  let K : SimpleGraph ↥(V : Set ℕ) := G.adj.induce (V : Set ℕ)
  let A' : Set ↥(V : Set ℕ) := {x | x.1 ∈ X₁}
  let B' : Set ↥(V : Set ℕ) := {x | x.1 ∈ X₂}
  have hfin : Finite ↥(V : Set ℕ) := V.finite_toSet.to_subtype
  have hsep : ∀ S' : Set ↥(V : Set ℕ),
      (∀ P : GraphMinor.PathFromTo K A' B', ∃ x ∈ P.walk.support, x ∈ S') → k ≤ S'.ncard := by
    intro S' hS'
    let S : Finset ℕ := V.filter fun v => ∃ hv : v ∈ V, (⟨v, hv⟩ : ↥(V : Set ℕ)) ∈ S'
    have hS_sep : G.IsSeparatorIn V X₁ X₂ S := by
      refine ⟨Finset.filter_subset _ V, fun u hu v hv p hp hpV => ?_⟩
      obtain ⟨p', hp'_supp⟩ := liftWalk_induce (V := (V : Set ℕ)) p (fun w hw => hpV w hw)
      have hp'_path : p'.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        exact List.Nodup.of_map Subtype.val (hp'_supp.symm ▸ hp.support_nodup)
      obtain ⟨x, hx_supp, hx_S'⟩ := hS' ⟨_, _, p', hp'_path, hu, hv⟩
      refine ⟨x.1, ?_, ?_⟩
      · rw [← hp'_supp]
        exact List.mem_map_of_mem hx_supp
      · exact Finset.mem_filter.mpr ⟨x.2, x.2, hx_S'⟩
    have hcard_eq : S.card = S'.ncard := by
      have hset : (S : Set ℕ) = Subtype.val '' S' := by
        ext v
        simp only [S, Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨hv, _, hvS'⟩
          exact ⟨⟨v, hv⟩, hvS', rfl⟩
        · rintro ⟨⟨w, hw⟩, hwS', rfl⟩
          exact ⟨hw, hw, hwS'⟩
      rw [← Set.ncard_coe_finset S, hset, Set.ncard_image_of_injective S' Subtype.val_injective]
    exact hcard_eq ▸ h S hS_sep
  obtain ⟨P, hP⟩ := GraphMinor.Menger.exists_disjointPaths K A' B' hfin k hsep
  let hom : K →g G.adj := ⟨Subtype.val, fun hadj => hadj⟩
  let Q : Fin k → G.XYPath X₁ X₂ := fun i =>
    { start := (P i).first.1
      finish := (P i).last.1
      start_mem := (P i).first_mem
      finish_mem := (P i).last_mem
      walk := (P i).walk.map hom
      isPath := (P i).isPath.map Subtype.val_injective }
  refine ⟨Q, ?_, ?_⟩
  · intro i w hw
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨x, _, rfl⟩
    exact x.2
  · intro i j hij v hvi hvj
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hvi hvj
    rcases hvi with ⟨xi, hxi, rfl⟩
    rcases hvj with ⟨xj, hxj, hxeq⟩
    have hsub : xi = xj := Subtype.ext hxeq.symm
    exact Set.disjoint_left.mp (hP hij) hxi (hsub ▸ hxj)

/-- Menger's theorem in `G[V]` (both directions): `G[V]` has `k` pairwise vertex-disjoint
`(X₁, X₂)`-paths iff every `(X₁, X₂)`-separator in `G[V]` has size at least `k`. -/
theorem menger_in {G : Graph} {V X₁ X₂ : Finset ℕ} {k : ℕ} :
    G.HasDisjointPathsIn V X₁ X₂ k ↔
      ∀ S : Finset ℕ, G.IsSeparatorIn V X₁ X₂ S → k ≤ S.card :=
  ⟨fun hP _ hS => card_le_of_disjointPathsIn_and_separatorIn hP hS,
    exists_disjointPathsIn_of_separatorIn⟩

/-- For a valid graph `G` and `X₁, X₂ ⊆ V(G)`, separating in `G[V(G)]` agrees with
`Graph.IsSeparator`. -/
lemma isSeparatorIn_range_iff {G : Graph} (hG : G.IsValid) {X₁ X₂ S : Finset ℕ}
    (h₁ : X₁ ⊆ Finset.range G.n) :
    G.IsSeparatorIn (Finset.range G.n) X₁ X₂ S ↔ G.IsSeparator X₁ X₂ S := by
  constructor
  · rintro ⟨hS, hsep⟩
    refine ⟨hS, fun u hu v hv p hp => ?_⟩
    have hpV : ∀ w ∈ p.support, w ∈ Finset.range G.n := fun w hw =>
      Finset.mem_range.mpr (hG.mem_range_of_mem_support p (Finset.mem_range.mp (h₁ hu)) w hw)
    exact hsep u hu v hv p hp hpV
  · rintro ⟨hS, hsep⟩
    exact ⟨hS, fun u hu v hv p hp _ => hsep u hu v hv p hp⟩

/-- For a valid graph `G` and `X₁ ⊆ V(G)`, disjoint `(X₁, X₂)`-paths in `G[V(G)]` agree with
`Graph.HasDisjointPaths`. -/
lemma hasDisjointPathsIn_range_iff {G : Graph} (hG : G.IsValid) {X₁ X₂ : Finset ℕ}
    (h₁ : X₁ ⊆ Finset.range G.n) {k : ℕ} :
    G.HasDisjointPathsIn (Finset.range G.n) X₁ X₂ k ↔ G.HasDisjointPaths X₁ X₂ k := by
  constructor
  · exact HasDisjointPathsIn.toHasDisjointPaths
  · rintro ⟨P, hdisj⟩
    refine ⟨P, fun i w hw => ?_, hdisj⟩
    exact Finset.mem_range.mpr
      (hG.mem_range_of_mem_support (P i).walk (Finset.mem_range.mp (h₁ (P i).start_mem)) w hw)

/-- Menger's theorem for a valid `Graph`: if `X₁ ⊆ V(G)` and every `(X₁, X₂)`-separator in `G` has
size at least `k`, then `G` has `k` pairwise vertex-disjoint `(X₁, X₂)`-paths. -/
theorem exists_disjointPaths_of_separator {G : Graph} (hG : G.IsValid) {X₁ X₂ : Finset ℕ}
    (h₁ : X₁ ⊆ Finset.range G.n) {k : ℕ}
    (h : ∀ S : Finset ℕ, G.IsSeparator X₁ X₂ S → k ≤ S.card) :
    G.HasDisjointPaths X₁ X₂ k := by
  rw [← hasDisjointPathsIn_range_iff hG h₁]
  refine exists_disjointPathsIn_of_separatorIn fun S hS => h S ?_
  rwa [← isSeparatorIn_range_iff hG h₁]

/-- Menger's theorem for a valid `Graph` (both directions): for `X₁ ⊆ V(G)`, `G` has `k` pairwise
vertex-disjoint `(X₁, X₂)`-paths iff every `(X₁, X₂)`-separator in `G` has size at least `k`. -/
theorem menger {G : Graph} (hG : G.IsValid) {X₁ X₂ : Finset ℕ}
    (h₁ : X₁ ⊆ Finset.range G.n) {k : ℕ} :
    G.HasDisjointPaths X₁ X₂ k ↔ ∀ S : Finset ℕ, G.IsSeparator X₁ X₂ S → k ≤ S.card :=
  ⟨fun hP _ hS => card_le_of_disjointPaths_and_separator hP hS,
    exists_disjointPaths_of_separator hG h₁⟩

/-- In a valid graph `G` with `X₁, X₂ ⊆ V(G)`, `S ⊆ V(G)` is an `(X₁, X₂)`-separator iff no
connected component of `G - S` meets both `X₁ \ S` and `X₂ \ S`. -/
lemma isSeparator_iff_not_reachable {G : Graph} (hG : G.IsValid) {X₁ X₂ S : Finset ℕ}
    (h₁ : X₁ ⊆ Finset.range G.n) (h₂ : X₂ ⊆ Finset.range G.n) :
    G.IsSeparator X₁ X₂ S ↔
      S ⊆ Finset.range G.n ∧
      ∀ (u : ℕ) (hu : u ∈ X₁ \ S) (v : ℕ) (hv : v ∈ X₂ \ S),
        ¬ (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ S}).Reachable
            ⟨u, Finset.mem_range.mp (h₁ (Finset.mem_sdiff.mp hu).1), (Finset.mem_sdiff.mp hu).2⟩
            ⟨v, Finset.mem_range.mp (h₂ (Finset.mem_sdiff.mp hv).1), (Finset.mem_sdiff.mp hv).2⟩ := by
  rw [isSeparator_iff_walk]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hsep u hu v hv hreach
    rcases hreach with ⟨p⟩
    let hom : G.adj.induce {w : ℕ | w < G.n ∧ w ∉ S} →g G.adj := ⟨Subtype.val, fun h => h⟩
    obtain ⟨w, hw, hwS⟩ := hsep u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 (p.map hom)
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨x, _, rfl⟩
    exact x.2.2 hwS
  · intro hnot u hu v hv p
    by_contra hall
    push Not at hall
    have hpV : ∀ w ∈ p.support, w ∈ {w : ℕ | w < G.n ∧ w ∉ S} := fun w hw =>
      ⟨hG.mem_range_of_mem_support p (Finset.mem_range.mp (h₁ hu)) w hw, hall w hw⟩
    obtain ⟨p', _⟩ := liftWalk_induce p hpV
    have hu_notS : u ∉ S := hall u p.start_mem_support
    have hv_notS : v ∉ S := hall v p.end_mem_support
    exact hnot u (Finset.mem_sdiff.mpr ⟨hu, hu_notS⟩) v (Finset.mem_sdiff.mpr ⟨hv, hv_notS⟩) ⟨p'⟩

end

end Graph

end MinorDecomp
