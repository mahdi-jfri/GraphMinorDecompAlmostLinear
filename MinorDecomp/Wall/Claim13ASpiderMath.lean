module

public import GraphMinor.GM13.Explicit
public import GraphMinor.GM13.Section9b
public import GraphMinor.GM13.Section9Forest
import MinorDecomp.Wram.FastArithHook

/-!
# Local-Minimality Star Theorem for Graph Minors XIII, (9.2) and (9.4)

This file strengthens **Graph Minors XIII, (9.2)** (`GraphMinor.GM13.theorem_9_2_explicit`) so that
it applies to any **locally minimal** `PartialSpiderForest` `F` (no single spider can be deleted,
and no single leaf of a `≥ 3`-leaf spider can be erased, while keeping all `k` subwalls covered)
rather than requiring global minimality over all spider forests in `G`:

* `PartialSpiderForest.IsLocallyMinimal`: the two local non-redundancy conditions checkable in
  `O(k^3)` time on the leaf table of `F`.
* `localMin_spiderForest_sound_center` and `localMin_spiderForest_sound_leaf`: every spider with
  `≥ l` leaves has its unique center `c` as the center of an `(l, m)`-star over `H` in `G`, and
  every vertex `v ∈ V(H)` appearing as a leaf of `≥ l` spiders is the center of an `(l, m)`-star
  over `H` in `G`.
* `localMin_spiderForest_exists_high_deg`: if `G` has no `K_p`-minor and `F` is a locally minimal
  `PartialSpiderForest` covering `k = theorem_9_2_boundK l m p` subwalls at pairwise distance
  `≥ r = theorem_9_2_boundR l m p`, then at least one such high-degree center or leaf MUST exist.

This lets our linear-time Word-RAM implementation of Algorithm (9.4) build a `PartialSpiderForest`
in `k` BFS passes, greedily prune redundant leaves/spiders until `IsLocallyMinimal` holds, and
directly read off a certified `(l, m)`-star center `v` in `O(k^2)` time.
-/

@[expose] public section

namespace MinorDecomp.Wall

open Set Function Classical
open GraphMinor GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM13 GraphMinor.GM16

local notation "V(" G ")" => _root_.Graph.vertexSet G
local notation "E(" G ")" => _root_.Graph.edgeSet G

universe u v

variable {α : Type u} {β : Type v}

/-! ## Local minimality of a `PartialSpiderForest` -/

/-- A `PartialSpiderForest` `F` covering the first `m` subwalls is *locally minimal* when:
1. deleting any single spider `j₀` leaves some subwall `i < m` uncovered, and
2. erasing any single leaf `w₀` from a spider `j₀` with `≥ 3` leaves leaves some `i < m` uncovered.
Notice that both conditions depend solely on the leaf sets `(F.spiders j).leaves`. -/
def IsLocallyMinimal {G : _root_.Graph α β} {H : DrawnWall α β} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall α β} (F : PartialSpiderForest G H H_sub m) : Prop :=
  (∀ j₀ : Fin F.t, ¬ ∀ i : Fin k, i.1 < m →
    ∃ j' : Fin F.t, j' ≠ j₀ ∧ F.SpiderCovers j' i) ∧
  (∀ (j₀ : Fin F.t) (w₀ : α), 3 ≤ (F.spiders j₀).leaves.card → w₀ ∈ (F.spiders j₀).leaves →
    ¬ ∀ i : Fin k, i.1 < m →
      (∃ j' : Fin F.t, j' ≠ j₀ ∧ F.SpiderCovers j' i) ∨
      (∃ v ∈ (F.spiders j₀).leaves.erase w₀, ∃ u ∈ (F.spiders j₀).leaves.erase w₀,
        v ∈ (H_sub i).insideVerts ∧ u ∉ V((H_sub i).graph)))

namespace IsLocallyMinimal

variable {G : _root_.Graph α β} {H : DrawnWall α β} {k m : ℕ}
  {H_sub : Fin k → GM13.Wall α β}

/-- Every spider `j₀` of a locally minimal `PartialSpiderForest` uniquely covers some `i < m`. -/
theorem spider_covers_some {F : PartialSpiderForest G H H_sub m}
    (hloc : IsLocallyMinimal F) (j₀ : Fin F.t) :
    ∃ i : Fin k, i.1 < m ∧ F.SpiderCovers j₀ i ∧
      ∀ j' : Fin F.t, j' ≠ j₀ → ¬ F.SpiderCovers j' i := by
  by_contra h_none
  refine hloc.1 j₀ (fun i hi => ?_)
  by_cases hcov : F.SpiderCovers j₀ i
  · by_contra h_no_other
    exact h_none ⟨i, hi, hcov, fun j' hj' hcov' => h_no_other ⟨j', hj', hcov'⟩⟩
  · obtain ⟨j, v, u, hv, hu, hvin, huout⟩ := F.covers i hi
    have hj_ne : j ≠ j₀ := fun h => hcov (h ▸ ⟨v, hv, u, hu, hvin, huout⟩)
    exact ⟨j, hj_ne, v, hv, u, hu, hvin, huout⟩

/-- Every spider `j` of a locally minimal `PartialSpiderForest` has at least one leaf outside
`V(H_i)` for every `i : Fin k`. -/
theorem spider_has_leaf_outside
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    {F : PartialSpiderForest G H H_sub m} (hloc : IsLocallyMinimal F)
    (j : Fin F.t) (i : Fin k) :
    ∃ u ∈ (F.spiders j).leaves, u ∉ V((H_sub i).graph) := by
  obtain ⟨i', _, ⟨v', hv', u', hu', hvin', huout'⟩, _⟩ := spider_covers_some hloc j
  by_cases hii' : i = i'
  · subst hii'; exact ⟨u', hu', huout'⟩
  · exact ⟨v', hv', Set.disjoint_left.mp (hdisj (Ne.symm hii')) ((H_sub i').insideVerts_subset hvin')⟩

/-- If spider `j` does not cover `H_i`, no vertex of `(F.spiders j).tree` is inside `H_i`. -/
theorem no_inside_leaf_of_not_covers
    (hsub : ∀ i : Fin k, (H_sub i).IsSubwallOf H.toWall)
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    {F : PartialSpiderForest G H H_sub m} (hloc : IsLocallyMinimal F)
    {j : Fin F.t} {i : Fin k} (hnot : ¬ F.SpiderCovers j i) :
    ∀ x ∈ V((F.spiders j).tree), x ∉ (H_sub i).insideVerts := by
  intro x hxTree hxIn
  have hxHi : x ∈ V((H_sub i).graph) := (H_sub i).insideVerts_subset hxIn
  have hxH : x ∈ V(H.graph) := (hsub i).graph_le'.vertexSet_mono hxHi
  have hxLeaf : x ∈ (F.spiders j).leaves := by
    have h : x ∈ V((F.spiders j).tree) ∩ V(H.graph) := ⟨hxTree, hxH⟩
    rwa [← (F.spiders j).leaves_spec.2] at h
  obtain ⟨u, huLeaf, huOut⟩ := spider_has_leaf_outside hdisj hloc j i
  exact hnot ⟨x, hxLeaf, u, huLeaf, hxIn, huOut⟩

/-- In a locally minimal `PartialSpiderForest`, if `3 ≤ leaves.card` and `v ∈ leaves ∩ inside(H_i)`
with `u₀ ∈ leaves \ V(H_i)`, every other leaf `w ≠ v` lies outside `V(H_i)`. -/
theorem unique_leaf_in_subwall_of_three_leaves
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    {F : PartialSpiderForest G H H_sub m} (hloc : IsLocallyMinimal F)
    {j : Fin F.t} (h3 : 3 ≤ (F.spiders j).leaves.card)
    {i : Fin k} {v u₀ : α}
    (hv_leaf : v ∈ (F.spiders j).leaves) (hu₀_leaf : u₀ ∈ (F.spiders j).leaves)
    (hv_in : v ∈ (H_sub i).insideVerts) (hu₀_out : u₀ ∉ V((H_sub i).graph)) :
    ∀ w ∈ (F.spiders j).leaves, w ≠ v → w ∈ V(H.graph) \ V((H_sub i).graph) := by
  intro w hw_leaf hwv
  have hw_H : w ∈ V(H.graph) := ((F.spiders j).mem_tree_and_wall_of_mem_leaves hw_leaf).2
  refine ⟨hw_H, fun hw_Hi => ?_⟩
  refine hloc.2 j w h3 hw_leaf (fun i' hi' => ?_)
  obtain ⟨j', v', u', hv', hu', hvin', huout'⟩ := F.covers i' hi'
  by_cases hj' : j' = j
  · subst j'
    refine Or.inr ?_
    by_cases hii' : i' = i
    · subst i'
      have hu₀_ne_w : u₀ ≠ w := fun h => hu₀_out (h ▸ hw_Hi)
      exact ⟨v, Finset.mem_erase.mpr ⟨hwv.symm, hv_leaf⟩,
        u₀, Finset.mem_erase.mpr ⟨hu₀_ne_w, hu₀_leaf⟩, hv_in, hu₀_out⟩
    · have hv'_Hi' : v' ∈ V((H_sub i').graph) := (H_sub i').insideVerts_subset hvin'
      have hv'_ne_w : v' ≠ w := fun h =>
        Set.disjoint_left.mp (hdisj hii') hv'_Hi' (h ▸ hw_Hi)
      have hv_Hi : v ∈ V((H_sub i).graph) := (H_sub i).insideVerts_subset hv_in
      have hv_not_Hi' : v ∉ V((H_sub i').graph) :=
        Set.disjoint_left.mp (hdisj (Ne.symm hii')) hv_Hi
      exact ⟨v', Finset.mem_erase.mpr ⟨hv'_ne_w, hv'⟩,
        v, Finset.mem_erase.mpr ⟨hwv.symm, hv_leaf⟩, hvin', hv_not_Hi'⟩
  · exact Or.inl ⟨j', hj', v', hv', u', hu', hvin', huout'⟩

/-- Every leaf of a `≥ 3`-leaf spider in a locally minimal `PartialSpiderForest` is essential. -/
theorem all_leaves_essential_of_three_leaves
    (hsub : ∀ i : Fin k, (H_sub i).IsSubwallOf H.toWall)
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    {F : PartialSpiderForest G H H_sub m} (hloc : IsLocallyMinimal F)
    {j : Fin F.t} (h3 : 3 ≤ (F.spiders j).leaves.card) :
    ∀ w₀ ∈ (F.spiders j).leaves, ∃ i : Fin k, F.isEssential j w₀ i := by
  intro w₀ hw₀
  have hex_i : ∃ i : Fin k, i.1 < m ∧
      (∀ j' : Fin F.t, j' ≠ j → ¬ F.SpiderCovers j' i) ∧
      ¬ (∃ v ∈ (F.spiders j).leaves.erase w₀, ∃ u ∈ (F.spiders j).leaves.erase w₀,
          v ∈ (H_sub i).insideVerts ∧ u ∉ V((H_sub i).graph)) := by
    by_contra h_all
    refine hloc.2 j w₀ h3 hw₀ (fun i hi => ?_)
    by_contra h_neither
    exact h_all ⟨i, hi, fun j' hj' hcov => h_neither (Or.inl ⟨j', hj', hcov⟩),
      fun hcov' => h_neither (Or.inr hcov')⟩
  obtain ⟨i, hi_lt, hno_other, hno_er⟩ := hex_i
  obtain ⟨j_cov, v, u₀, hv_leaf, hu₀_leaf, hv_in, hu₀_out⟩ := F.covers i hi_lt
  have hj_eq : j_cov = j := by
    by_contra hne
    exact hno_other j_cov hne ⟨v, hv_leaf, u₀, hu₀_leaf, hv_in, hu₀_out⟩
  subst j_cov
  have huniq := unique_leaf_in_subwall_of_three_leaves hdisj hloc h3 hv_leaf hu₀_leaf hv_in hu₀_out
  have hw₀_eq_v : w₀ = v := by
    by_contra hne
    have hv_er : v ∈ (F.spiders j).leaves.erase w₀ := Finset.mem_erase.mpr ⟨Ne.symm hne, hv_leaf⟩
    have hcard_er1 : 2 ≤ ((F.spiders j).leaves.erase w₀).card := by
      rw [Finset.card_erase_of_mem hw₀]; omega
    have hcard_er2 : 1 ≤ (((F.spiders j).leaves.erase w₀).erase v).card := by
      rw [Finset.card_erase_of_mem hv_er]; omega
    obtain ⟨u', hu'_er⟩ := Finset.card_pos.mp (by omega : 0 < (((F.spiders j).leaves.erase w₀).erase v).card)
    have hu'_er1 : u' ∈ (F.spiders j).leaves.erase w₀ := Finset.mem_of_mem_erase hu'_er
    have hu'_ne_v : u' ≠ v := (Finset.mem_erase.mp hu'_er).1
    have hu'_leaf : u' ∈ (F.spiders j).leaves := Finset.mem_of_mem_erase hu'_er1
    have hu'_out : u' ∉ V((H_sub i).graph) := (huniq u' hu'_leaf hu'_ne_v).2
    exact hno_er ⟨v, hv_er, u', hu'_er1, hv_in, hu'_out⟩
  subst w₀
  refine ⟨i, hi_lt, hw₀, hv_in, ?_, ?_, huniq⟩
  · intro j' hj' hmem
    exact no_inside_leaf_of_not_covers hsub hdisj hloc (hno_other j' hj') v hmem hv_in
  · intro j' x hxTree hxIn
    by_cases hj' : j' = j
    · subst j'
      have hxHi : x ∈ V((H_sub i).graph) := (H_sub i).insideVerts_subset hxIn
      have hxH : x ∈ V(H.graph) := (hsub i).graph_le'.vertexSet_mono hxHi
      have hxLeaf : x ∈ (F.spiders j).leaves := by
        have h : x ∈ V((F.spiders j).tree) ∩ V(H.graph) := ⟨hxTree, hxH⟩
        rwa [← (F.spiders j).leaves_spec.2] at h
      by_contra hne
      exact (huniq x hxLeaf hne).2 hxHi
    · exact False.elim (no_inside_leaf_of_not_covers hsub hdisj hloc (hno_other j' hj') x hxTree hxIn)

/-- Every 2-leaf spider in a locally minimal `PartialSpiderForest` has at least one essential leaf. -/
theorem exists_essential_leaf_of_two_leaves
    (hsub : ∀ i : Fin k, (H_sub i).IsSubwallOf H.toWall)
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    {F : PartialSpiderForest G H H_sub m} (hloc : IsLocallyMinimal F)
    {j : Fin F.t} (h2 : (F.spiders j).leaves.card = 2) :
    ∃ v ∈ (F.spiders j).leaves, ∃ i : Fin k, F.isEssential j v i := by
  obtain ⟨i, hi_lt, ⟨v, hv_leaf, u, hu_leaf, hv_in, hu_out⟩, hno_other⟩ :=
    spider_covers_some hloc j
  have hvu : v ≠ u := fun h => hu_out (h ▸ (H_sub i).insideVerts_subset hv_in)
  obtain ⟨w₁, w₂, hw₁₂, hL_eq⟩ := Finset.card_eq_two.mp h2
  have huniq : ∀ w ∈ (F.spiders j).leaves, w ≠ v → w ∈ V(H.graph) \ V((H_sub i).graph) := by
    intro w hw_leaf hwv
    have hw_H : w ∈ V(H.graph) := ((F.spiders j).mem_tree_and_wall_of_mem_leaves hw_leaf).2
    have hwu : w = u := by
      rw [hL_eq] at hv_leaf hu_leaf hw_leaf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_leaf hu_leaf hw_leaf
      rcases hv_leaf with rfl | rfl <;> rcases hu_leaf with rfl | rfl <;>
        rcases hw_leaf with rfl | rfl
      all_goals first | rfl | exact absurd rfl hvu | exact absurd rfl hwv
    exact ⟨hw_H, hwu ▸ hu_out⟩
  refine ⟨v, hv_leaf, i, hi_lt, hv_leaf, hv_in, ?_, ?_, huniq⟩
  · intro j' hj' hmem
    exact no_inside_leaf_of_not_covers hsub hdisj hloc (hno_other j' hj') v hmem hv_in
  · intro j' x hxTree hxIn
    by_cases hj' : j' = j
    · subst j'
      have hxHi : x ∈ V((H_sub i).graph) := (H_sub i).insideVerts_subset hxIn
      have hxH : x ∈ V(H.graph) := (hsub i).graph_le'.vertexSet_mono hxHi
      have hxLeaf : x ∈ (F.spiders j).leaves := by
        have h : x ∈ V((F.spiders j).tree) ∩ V(H.graph) := ⟨hxTree, hxH⟩
        rwa [← (F.spiders j).leaves_spec.2] at h
      by_contra hne
      exact (huniq x hxLeaf hne).2 hxHi
    · exact False.elim (no_inside_leaf_of_not_covers hsub hdisj hloc (hno_other j' hj') x hxTree hxIn)

/-! ## Soundness of high-degree centers and leaves (Claim (3) for locally minimal forests) -/

/-- **Soundness (shared leaf case):** In a locally minimal `PartialSpiderForest`, if vertex `v`
is a leaf of at least `l ≥ 3` distinct spiders and `m ≤ r`, then `v` is the center of an
`(l, m)`-star over `H` in `G`. -/
theorem sound_leaf {l mStar r : ℕ}
    (hHG : H.graph ≤ G) (hl : 3 ≤ l) (hrm : mStar ≤ r)
    (hsub : ∀ i : Fin k, (H_sub i).IsSubwallOf H.toWall)
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    (hdist : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ →
      r ≤ wallSubgraphDist H (H_sub i₁).graph (H_sub i₂).graph)
    {F : PartialSpiderForest G H H_sub k} (hloc : IsLocallyMinimal F)
    {v : α} {T : Finset (Fin F.t)} (hlT : l ≤ T.card) (hvT : ∀ j ∈ T, v ∈ (F.spiders j).leaves) :
    ∃ S : _root_.Graph α β, IsLMStarOver G H l mStar S v := by
  let embT : Fin l ↪ T := (Fin.castLEEmb hlT).trans T.equivFin.symm.toEmbedding
  let j_of : Fin l → Fin F.t := fun a => (embT a).1
  have hj_inj : Function.Injective j_of := fun a b hab => embT.injective (Subtype.ext hab)
  have hv_leaf : ∀ a : Fin l, v ∈ (F.spiders (j_of a)).leaves := fun a => hvT (j_of a) (embT a).2
  have hv_H : v ∈ V(H.graph) :=
    ((F.spiders (j_of ⟨0, by omega⟩)).mem_tree_and_wall_of_mem_leaves (hv_leaf ⟨0, by omega⟩)).2
  have hv_not_ess : ∀ (a : Fin l) (i : Fin k), ¬ F.isEssential (j_of a) v i := by
    intro a i hess
    let b : Fin l := if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hab : b ≠ a := by
      intro h; have hval : b.val = a.val := congrArg Fin.val h
      by_cases ha0 : a.val = 0 <;> simp [b, ha0] at hval
      exact ha0 hval.symm
    have hv_in_b : v ∈ V((F.spiders (j_of b)).tree) :=
      ((F.spiders (j_of b)).mem_tree_and_wall_of_mem_leaves (hv_leaf b)).1
    exact (F.isEssential_spec hess).2.2.1 (j_of b) (hj_inj.ne hab) hv_in_b
  have hex_other : ∀ a : Fin l,
      ∃ (u_a : α) (i_a : Fin k), u_a ∈ (F.spiders (j_of a)).leaves ∧ u_a ≠ v ∧
        F.isEssential (j_of a) u_a i_a := by
    intro a
    have hcard_ge_2 := (F.spiders (j_of a)).leaves_spec.1
    by_cases hcard3 : 3 ≤ (F.spiders (j_of a)).leaves.card
    · obtain ⟨i_v, hi_v⟩ := all_leaves_essential_of_three_leaves hsub hdisj hloc hcard3 v (hv_leaf a)
      exact False.elim (hv_not_ess a i_v hi_v)
    · have hcard2 : (F.spiders (j_of a)).leaves.card = 2 := by omega
      obtain ⟨u_a, hu_a, i_a, hess_a⟩ := exists_essential_leaf_of_two_leaves hsub hdisj hloc hcard2
      exact ⟨u_a, i_a, hu_a, fun h => hv_not_ess a i_a (h ▸ hess_a), hess_a⟩
  choose u i_of hu_leaf hu_ne_v hu_ess using hex_other
  let P : Fin l → _root_.Graph α β := fun a => (F.spiders (j_of a)).leafPath v (u a)
  refine ⟨subgraphSUnion G (Set.range P), ⟨hl, hHG, hHG.vertexSet_mono hv_H, P, u, rfl, ?_, ?_, ?_⟩⟩
  · intro a
    obtain ⟨_, hHPath⟩ := (F.spiders (j_of a)).leafPath_spec (hv_leaf a) (hu_leaf a) (hu_ne_v a).symm
    rcases hHPath with ⟨_, hPath, _, _, hu_H, hinter, hE_disj⟩
    exact ⟨hPath, hu_ne_v a, hu_H, hinter.subset, hE_disj⟩
  · intro a b hab
    obtain ⟨hPa_le, hHPath_a⟩ :=
      (F.spiders (j_of a)).leafPath_spec (hv_leaf a) (hu_leaf a) (hu_ne_v a).symm
    obtain ⟨hPb_le, hHPath_b⟩ :=
      (F.spiders (j_of b)).leafPath_spec (hv_leaf b) (hu_leaf b) (hu_ne_v b).symm
    ext z; simp only [mem_inter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hza, hzb⟩ => ?_, fun hz => hz ▸ ⟨hHPath_a.2.1.left_mem, hHPath_b.2.1.left_mem⟩⟩
    have hzH : z ∈ V(H.graph) :=
      F.inter_subset_wall (j_of a) (j_of b) (hj_inj.ne hab)
        ⟨hPa_le.vertexSet_mono hza, hPb_le.vertexSet_mono hzb⟩
    have hza_end : z = v ∨ z = u a := by
      have : z ∈ V(P a) ∩ V(H.graph) := ⟨hza, hzH⟩
      rwa [hHPath_a.2.2.2.2.2.1, mem_insert_iff, mem_singleton_iff] at this
    rcases hza_end with rfl | rfl
    · rfl
    · exact False.elim ((F.isEssential_spec (hu_ess a)).2.2.1 (j_of b) (hj_inj.ne hab.symm)
        (hPb_le.vertexSet_mono hzb))
  · intro a b hab
    have hua_ne_ub : u a ≠ u b := by
      intro h
      exact (F.isEssential_spec (hu_ess a)).2.2.1 (j_of b) (hj_inj.ne hab.symm)
        (h ▸ ((F.spiders (j_of b)).mem_tree_and_wall_of_mem_leaves (hu_leaf b)).1)
    have hi_ne : i_of a ≠ i_of b := essential_subwall_ne_of_ne F (hu_ess a) (hu_ess b) hua_ne_ub
    exact hrm.trans (le_dist_of_le_wallSubgraphDist (hdist (i_of a) (i_of b) hi_ne)
      (F.isEssential_spec (hu_ess a)).2.1.1 (F.isEssential_spec (hu_ess b)).2.1.1)

/-! ## Completeness: if `G` has no `K_p`-minor, a high-degree center or leaf MUST exist -/

/-- Claim (4) of (9.2) using only `IsLocallyMinimal`. -/
theorem claim_4 {l n : ℕ}
    (hl : 3 ≤ l) (hkn : n * (l - 1) ^ 2 ≤ k)
    (hsub : ∀ i : Fin k, (H_sub i).IsSubwallOf H.toWall)
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    {F : PartialSpiderForest G H H_sub k} (hloc : IsLocallyMinimal F)
    (hleaves_le : ∀ j : Fin F.t, (F.spiders j).leaves.card ≤ l - 1)
    (hdeg_le : ∀ v : α, (Finset.univ.filter (fun j : Fin F.t => v ∈ (F.spiders j).leaves)).card ≤ l - 1) :
    ∃ (σ : Fin n ↪ Fin k) (Q : Fin n → _root_.Graph α β) (s t : Fin n → α),
      (∀ a : Fin n, (∃ j : Fin F.t, Q a ≤ (F.spiders j).tree) ∧
        IsHPathWithEnds G H.graph (Q a) (s a) (t a)) ∧
      Pairwise (fun a₁ a₂ : Fin n => Disjoint V(Q a₁) V(Q a₂)) ∧
      (∀ a : Fin n, s a ∈ (H_sub (σ a)).insideVerts ∧
        t a ∈ V(H.graph) \ V((H_sub (σ a)).graph)) ∧
      (∀ a b : Fin n, b ≠ a →
        s b ∉ (H_sub (σ a)).insideVerts ∧ t b ∉ (H_sub (σ a)).insideVerts) := by
  have hex_ess : ∀ j : Fin F.t, ∃ v ∈ (F.spiders j).leaves, ∃ i : Fin k, F.isEssential j v i := by
    intro j
    have hcard2 := (F.spiders j).leaves_spec.1
    by_cases hcard3 : 3 ≤ (F.spiders j).leaves.card
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (F.spiders j).leaves.card)
      obtain ⟨i, hi⟩ := all_leaves_essential_of_three_leaves hsub hdisj hloc hcard3 u hu
      exact ⟨u, hu, i, hi⟩
    · exact exists_essential_leaf_of_two_leaves hsub hdisj hloc (by omega)
  choose v_ess hv_ess_leaf i_ess hv_ess using hex_ess
  have hdeg_conflict : ∀ j ∈ (Finset.univ : Finset (Fin F.t)),
      (Finset.univ.filter (fun j' : Fin F.t =>
        j' ≠ j ∧ ¬ Disjoint V((F.spiders j).tree) V((F.spiders j').tree))).card ≤ l - 2 := by
    intro j _
    have hcard2 := (F.spiders j).leaves_spec.1
    by_cases hcard3 : 3 ≤ (F.spiders j).leaves.card
    · have hempty : Finset.univ.filter (fun j' : Fin F.t =>
          j' ≠ j ∧ ¬ Disjoint V((F.spiders j).tree) V((F.spiders j').tree)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j' _ ⟨hne, hndisj⟩
        rcases Set.not_disjoint_iff.mp hndisj with ⟨x, hxj, hxj'⟩
        have hxH : x ∈ V(H.graph) := F.inter_subset_wall j j' hne.symm ⟨hxj, hxj'⟩
        have hx_leaf : x ∈ (F.spiders j).leaves := by
          have h : x ∈ V((F.spiders j).tree) ∩ V(H.graph) := ⟨hxj, hxH⟩
          rwa [← (F.spiders j).leaves_spec.2] at h
        obtain ⟨_, hx_ess⟩ := all_leaves_essential_of_three_leaves hsub hdisj hloc hcard3 x hx_leaf
        exact (F.isEssential_spec hx_ess).2.2.1 j' hne hxj'
      rw [hempty, Finset.card_empty]; omega
    · have heq2 : (F.spiders j).leaves.card = 2 := by omega
      have hcard_erase : ((F.spiders j).leaves.erase (v_ess j)).card = 1 := by
        rw [Finset.card_erase_of_mem (hv_ess_leaf j), heq2]
      obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hcard_erase
      have hw₀_mem : w₀ ∈ (F.spiders j).leaves :=
        Finset.mem_of_mem_erase (hw₀_eq ▸ Finset.mem_singleton_self w₀)
      have hsub_filter :
          Finset.univ.filter (fun j' : Fin F.t =>
            j' ≠ j ∧ ¬ Disjoint V((F.spiders j).tree) V((F.spiders j').tree)) ⊆
          (Finset.univ.filter (fun j' : Fin F.t => w₀ ∈ (F.spiders j').leaves)).erase j := by
        intro j' hj'
        rw [Finset.mem_filter] at hj'
        rcases hj'.2 with ⟨hne, hndisj⟩
        rcases Set.not_disjoint_iff.mp hndisj with ⟨x, hxj, hxj'⟩
        have hxH : x ∈ V(H.graph) := F.inter_subset_wall j j' hne.symm ⟨hxj, hxj'⟩
        have hx_leaf_j : x ∈ (F.spiders j).leaves := by
          have h : x ∈ V((F.spiders j).tree) ∩ V(H.graph) := ⟨hxj, hxH⟩
          rwa [← (F.spiders j).leaves_spec.2] at h
        have hx_leaf_j' : x ∈ (F.spiders j').leaves := by
          have h : x ∈ V((F.spiders j').tree) ∩ V(H.graph) := ⟨hxj', hxH⟩
          rwa [← (F.spiders j').leaves_spec.2] at h
        have hx_ne : x ≠ v_ess j := fun h => (F.isEssential_spec (hv_ess j)).2.2.1 j' hne (h ▸ hxj')
        have hx_w₀ : x = w₀ := by
          have hx_er : x ∈ (F.spiders j).leaves.erase (v_ess j) := Finset.mem_erase.mpr ⟨hx_ne, hx_leaf_j⟩
          rwa [hw₀_eq, Finset.mem_singleton] at hx_er
        subst hx_w₀
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ j', hx_leaf_j'⟩⟩
      have hj_in : j ∈ Finset.univ.filter (fun j' : Fin F.t => w₀ ∈ (F.spiders j').leaves) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hw₀_mem⟩
      have hcard_le1 := Finset.card_le_card hsub_filter
      have hcard_er := Finset.card_erase_of_mem hj_in
      have hdeg_w₀ := hdeg_le w₀
      omega
  have hsym : ∀ ⦃j j' : Fin F.t⦄,
      ¬ Disjoint V((F.spiders j).tree) V((F.spiders j').tree) →
        ¬ Disjoint V((F.spiders j').tree) V((F.spiders j).tree) := fun _ _ h hd => h hd.symm
  obtain ⟨J, _, hJ_card, hJ_disj⟩ :=
    exists_independent_finset_card_mul_ge
      (fun j j' : Fin F.t => ¬ Disjoint V((F.spiders j).tree) V((F.spiders j').tree))
      hsym Finset.univ (l - 2) hdeg_conflict
  have hJ_card' : F.t ≤ (l - 1) * J.card := by
    have hd1 : l - 2 + 1 = l - 1 := by omega
    simpa [hd1] using hJ_card
  have hsubwall_has_inside_leaf :
      ∀ i : Fin k, ∃ j : Fin F.t, ∃ v ∈ (F.spiders j).leaves, v ∈ (H_sub i).insideVerts := by
    intro i; obtain ⟨j, u, _, hu, _, hu_in, _⟩ := F.covers i i.2; exact ⟨j, u, hu, hu_in⟩
  choose j_sub w_sub hw_sub_leaf hw_sub_in using hsubwall_has_inside_leaf
  have hw_sub_inj : Function.Injective w_sub := by
    intro i₁ i₂ heq; by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hw_sub_in i₁).1 (heq ▸ (hw_sub_in i₂).1)
  have hw_sub_mem : Finset.univ.image w_sub ⊆
      Finset.univ.biUnion (fun j : Fin F.t => (F.spiders j).leaves) := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨j_sub i, Finset.mem_univ _, hw_sub_leaf i⟩
  have hk_le_t : k ≤ (l - 1) * F.t := by
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (Finset.univ.image w_sub).card := (Finset.card_image_of_injective _ hw_sub_inj).symm
      _ ≤ (Finset.univ.biUnion (fun j : Fin F.t => (F.spiders j).leaves)).card :=
          Finset.card_le_card hw_sub_mem
      _ ≤ ∑ j : Fin F.t, (F.spiders j).leaves.card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin F.t, (l - 1) := Finset.sum_le_sum (fun j _ => hleaves_le j)
      _ = F.t * (l - 1) := by simp
      _ = (l - 1) * F.t := Nat.mul_comm _ _
  have hn_le_J : n ≤ J.card := by
    have hmul : n * (l - 1) ^ 2 ≤ J.card * (l - 1) ^ 2 := by
      calc n * (l - 1) ^ 2 ≤ k := hkn
        _ ≤ (l - 1) * F.t := hk_le_t
        _ ≤ (l - 1) * ((l - 1) * J.card) := Nat.mul_le_mul_left _ hJ_card'
        _ = J.card * (l - 1) ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega : 0 < l - 1))
  let embJ : Fin n ↪ J := (Fin.castLEEmb hn_le_J).trans J.equivFin.symm.toEmbedding
  let j_pick : Fin n → Fin F.t := fun a => (embJ a).1
  have hj_pick_inj : Function.Injective j_pick := fun a b hab => embJ.injective (Subtype.ext hab)
  let s : Fin n → α := fun a => v_ess (j_pick a)
  have hex_t : ∀ a : Fin n, ∃ u ∈ (F.spiders (j_pick a)).leaves, u ≠ s a := by
    intro a
    have hcard2 := (F.spiders (j_pick a)).leaves_spec.1
    have hpos : 0 < ((F.spiders (j_pick a)).leaves.erase (s a)).card := by
      rw [Finset.card_erase_of_mem (hv_ess_leaf (j_pick a))]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, Finset.mem_of_mem_erase hu, (Finset.mem_erase.mp hu).1⟩
  choose t ht_leaf ht_ne_s using hex_t
  let σ_fn : Fin n → Fin k := fun a => i_ess (j_pick a)
  have hσ_inj : Function.Injective σ_fn := by
    intro a₁ a₂ heq
    by_contra hne
    have hs1_ess := F.isEssential_spec (hv_ess (j_pick a₁))
    have hs2_ess := F.isEssential_spec (hv_ess (j_pick a₂))
    have hs2_tree : s a₂ ∈ V((F.spiders (j_pick a₂)).tree) :=
      ((F.spiders (j_pick a₂)).mem_tree_and_wall_of_mem_leaves (hv_ess_leaf (j_pick a₂))).1
    have hseq : s a₂ = s a₁ :=
      hs1_ess.2.2.2.1 (j_pick a₂) (s a₂) hs2_tree (by change s a₂ ∈ (H_sub (σ_fn a₁)).insideVerts; rw [heq]; exact hs2_ess.2.1)
    have hs1_in2 : v_ess (j_pick a₁) ∈ V((F.spiders (j_pick a₂)).tree) := by
      change s a₁ ∈ _; rw [← hseq]; exact hs2_tree
    exact hs1_ess.2.2.1 (j_pick a₂) (hj_pick_inj.ne (Ne.symm hne)) hs1_in2
  let σ : Fin n ↪ Fin k := ⟨σ_fn, hσ_inj⟩
  let Q : Fin n → _root_.Graph α β := fun a => (F.spiders (j_pick a)).leafPath (s a) (t a)
  refine ⟨σ, Q, s, t, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨hle, hHP⟩ := (F.spiders (j_pick a)).leafPath_spec (hv_ess_leaf (j_pick a)) (ht_leaf a) (ht_ne_s a).symm
    exact ⟨⟨j_pick a, hle⟩, hHP⟩
  · intro a₁ a₂ hne
    have hdisj_tree : Disjoint V((F.spiders (j_pick a₁)).tree) V((F.spiders (j_pick a₂)).tree) := by
      by_contra hndisj
      exact hJ_disj (j_pick a₁) (embJ a₁).2 (j_pick a₂) (embJ a₂).2 (hj_pick_inj.ne hne) hndisj
    have h1 := ((F.spiders (j_pick a₁)).leafPath_spec (hv_ess_leaf (j_pick a₁)) (ht_leaf a₁) (ht_ne_s a₁).symm).1.vertexSet_mono
    have h2 := ((F.spiders (j_pick a₂)).leafPath_spec (hv_ess_leaf (j_pick a₂)) (ht_leaf a₂) (ht_ne_s a₂).symm).1.vertexSet_mono
    exact hdisj_tree.mono h1 h2
  · intro a
    have hess := F.isEssential_spec (hv_ess (j_pick a))
    exact ⟨hess.2.1, hess.2.2.2.2 (t a) (ht_leaf a) (ht_ne_s a)⟩
  · intro a b hba
    have hess := F.isEssential_spec (hv_ess (j_pick a))
    have hne_j : j_pick b ≠ j_pick a := hj_pick_inj.ne hba
    have hs_not : s b ∉ (H_sub (σ a)).insideVerts := fun hin => by
      have hsb_tree := ((F.spiders (j_pick b)).mem_tree_and_wall_of_mem_leaves (hv_ess_leaf (j_pick b))).1
      have hsb_eq : s b = s a := hess.2.2.2.1 (j_pick b) (s b) hsb_tree hin
      have hsa_inb : v_ess (j_pick a) ∈ V((F.spiders (j_pick b)).tree) := by
        change s a ∈ _; rw [← hsb_eq]; exact hsb_tree
      exact hess.2.2.1 (j_pick b) hne_j hsa_inb
    have ht_not : t b ∉ (H_sub (σ a)).insideVerts := fun hin => by
      have htb_tree := ((F.spiders (j_pick b)).mem_tree_and_wall_of_mem_leaves (ht_leaf b)).1
      have htb_eq : t b = s a := hess.2.2.2.1 (j_pick b) (t b) htb_tree hin
      have hsa_inb : v_ess (j_pick a) ∈ V((F.spiders (j_pick b)).tree) := by
        change s a ∈ _; rw [← htb_eq]; exact htb_tree
      exact hess.2.2.1 (j_pick b) hne_j hsa_inb
    exact ⟨hs_not, ht_not⟩

/-- **Completeness of local minimality for (9.2):** Given a `K_p`-minor-free graph `G`, a Fig. 1
drawn wall `H` in `G`, `k = theorem_9_2_boundK l m p` subwalls at pairwise distance
`≥ r = theorem_9_2_boundR l m p`, and ANY locally minimal `PartialSpiderForest F` covering them,
`F` MUST contain either a spider with `≥ l` leaves or a wall vertex belonging to `≥ l` spiders. -/
theorem exists_high_deg_or_Kp
    {l mStar p : ℕ} (hl : 3 ≤ l)
    {G : _root_.Graph α β} {H : DrawnWall α β}
    {H_sub : Fin (theorem_9_2_boundK l mStar p) → GM13.Wall α β}
    (hfig : H.IsFigure1) (hHG : IsWallIn G H.toWall)
    (hsub : ∀ i, (H_sub i).IsSubwallOf H.toWall)
    (hdist : ∀ i j, i ≠ j →
      theorem_9_2_boundR l mStar p ≤ wallSubgraphDist H (H_sub i).graph (H_sub j).graph)
    {F : PartialSpiderForest G H H_sub (theorem_9_2_boundK l mStar p)}
    (hloc : IsLocallyMinimal F) :
    ((∃ j : Fin F.t, l ≤ (F.spiders j).leaves.card) ∨
      (∃ (v : α) (T : Finset (Fin F.t)), l ≤ T.card ∧ ∀ j ∈ T, v ∈ (F.spiders j).leaves)) ∨
    HasGraphModel (GM16.completeGraph p) G := by
  let V := GM07.vModelExplicit
  have hV : ∀ a b c k, GM07.vModel a b c k ≤ V a b c k :=
    GM07.vModel_le_vModelExplicit_of GM07.wExplicitStatement_holds
  let r₀ := theorem_7_4_bound V p
  let r₁ := 2 * r₀
  let k₉₁ := theorem_9_1_boundK p
  let r₉₁ := theorem_9_1_boundROf V p
  let n₁ := 3 * p.choose 2
  let n₂ := k₉₁ + 1
  let n₃ := 4 * p.choose 2 + 1
  let n := n₂ + n₁ * (n₃ + 1)
  let r := theorem_9_2_boundR l mStar p
  let k := theorem_9_2_boundK l mStar p
  by_cases hp : p < 2
  · exact Or.inr (hasGraphModel_completeGraph_of_lt_two hp hHG)
  · by_cases hhigh :
        (∃ j : Fin F.t, l ≤ (F.spiders j).leaves.card) ∨
        (∃ (v : α) (T : Finset (Fin F.t)), l ≤ T.card ∧ ∀ j ∈ T, v ∈ (F.spiders j).leaves)
    · exact Or.inl hhigh
    · push Not at hhigh
      have hr_enlarge : r₉₁ + 12 * r₁ + 64 ≤ r :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hr_pos : 0 < r := lt_of_lt_of_le (by omega) hr_enlarge
      have hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)) :=
        fun i₁ i₂ hne => disjoint_of_pos_wallSubgraphDist (lt_of_lt_of_le hr_pos (hdist i₁ i₂ hne))
      have hleaves_le : ∀ j : Fin F.t, (F.spiders j).leaves.card ≤ l - 1 := by
        intro j; have := hhigh.1 j; omega
      have hdeg_le : ∀ v : α,
          (Finset.univ.filter (fun j : Fin F.t => v ∈ (F.spiders j).leaves)).card ≤ l - 1 := by
        intro v; by_contra hgt
        obtain ⟨j, hj⟩ := hhigh.2 v (Finset.univ.filter (fun j : Fin F.t => v ∈ (F.spiders j).leaves)) (by omega)
        exact hj.2 (Finset.mem_filter.mp hj.1).2
      obtain ⟨σ, Q, s, t, hQ_spec, hQ_disj, hst_in_out, _⟩ :=
        claim_4 hl le_rfl hsub hdisj hloc hleaves_le hdeg_le
      have hQ_path : ∀ a : Fin n, IsHPathWithEnds G H.graph (Q a) (s a) (t a) := fun a => (hQ_spec a).2
      have hs_dist : ∀ a₁ a₂ : Fin n, a₁ ≠ a₂ → r ≤ H.dist (s a₁) (s a₂) := fun a₁ a₂ hne =>
        le_dist_of_le_wallSubgraphDist (hdist (σ a₁) (σ a₂) (σ.injective.ne hne))
          (hst_in_out a₁).1.1 (hst_in_out a₂).1.1
      have hr₁_le_r : r₁ ≤ r := le_trans (by omega) hr_enlarge
      have hs_dist_r₁ : ∀ a₁ a₂ : Fin n, a₁ ≠ a₂ → r₁ ≤ H.dist (s a₁) (s a₂) :=
        fun a₁ a₂ hne => hr₁_le_r.trans (hs_dist a₁ a₂ hne)
      have h74 := theorem_7_4_explicitBound.{u, v} V hV p (α := α) (β := β)
      have h91 := theorem_9_1_explicitBound.{u, v} V hV p (α := α) (β := β)
      rcases lemma_9_2_claim_8 (H := H) (r₁ := r₁) (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
          le_rfl s t with
        ⟨I, hI_card, hst_ge, htt_ge⟩ | ⟨I, hI_card, hst_le⟩ | ⟨i₀, I, hi₀_not, hI_card, ht_close⟩
      · exact Or.inr (lemma_9_2_claim_5 hfig hHG
          (fun P s' t' hP hP_disj hfar hst' => h74 G H hfig hHG P s' t' hP hP_disj hfar hst')
          Q s t hQ_path hQ_disj hs_dist_r₁ I (le_of_eq hI_card.symm) hst_ge htt_ge)
      · exact Or.inr (lemma_9_2_claim_6 hfig hHG hr_enlarge H_sub hsub hdist σ
          Q s t hQ_path hQ_disj hst_in_out I (le_of_eq hI_card.symm) hst_le
          (fun H' P' Q' hH'_sub hH'_far hcross hVPQ_inter hVPQ_disj =>
            h91 G H H' P' Q' hfig hHG hH'_sub hH'_far hcross hVPQ_inter hVPQ_disj))
      · have ht₀_H : t i₀ ∈ V(H.graph) := (hst_in_out i₀).2.1
        have hp_pos : 0 < p.choose 2 := Nat.choose_pos (by omega)
        have hn2 : 2 ≤ n := by
          have h1 : 2 ≤ n₁ := by dsimp [n₁]; omega
          have h2 : n₁ ≤ n₁ * (n₃ + 1) := Nat.le_mul_of_pos_right _ (by omega)
          have h3 : n₁ * (n₃ + 1) ≤ n := Nat.le_add_left _ _
          omega
        have hr_far : r₀ + 2 * R_s_9_2 r₁ + 4 * r_hole_9_2 r₁ + 10 ≤ r :=
          (le_max_left _ _).trans (le_max_right _ _)
        exact Or.inr (lemma_9_2_claim_7 hfig hHG
          (fun H' hH'_fig hH'_G P s' t' hP hP_disj hfar hst' =>
            h74 G H' hH'_fig hH'_G P s' t' hP hP_disj hfar hst')
          hn2 hr_far Q s t hQ_path hQ_disj hs_dist i₀ ht₀_H I hi₀_not
          (le_of_eq hI_card.symm) ht_close)

end IsLocallyMinimal

end MinorDecomp.Wall
