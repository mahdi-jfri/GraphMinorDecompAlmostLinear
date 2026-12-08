module

public import MinorDecomp.Lean.MainLemmaSpecs
public import MinorDecomp.Lean.Thm12Collect
public import MinorDecomp.Lean.LocalSearchMath
public import MinorDecomp.Wram.SimpleShadow
import MinorDecomp.Wram.FastArithHook

/-!
# The primal graphs of the torsos (for Theorem 1.2)

In the proof of Theorem 1.2, Korhonen computes, for each internal node
`t` of the decomposition, the primal graph `P(torso(t))`, and runs Main Lemma 4.9 on it. This file
holds the mathematics of this step.

* `torsoLean_ok`: the graph that the program builds from the arena hyperedges of `torso(t)` is
  `P(torso(t))` under the map `vGlob ∘ vertOf` of its vertices, so a `k`-lean tree decomposition of
  it is a right record for Main Lemma 4.8.
* `isUnbreakable_of_torso` is **Claim `themainalgklean:claimunb`**:
  if `torso(t)` is `(s, k)`-unbreakable, then `P(torso(t))` is `(s + k, k)`-unbreakable. The step
  from the hypergraph to its primal graph is `HGraph.IsUnbreakableSet.primal_cut`.
* `card_arena_inc_le`: each arena hyperedge of an internal torso has at most `k + 1` vertices,
  when `k ≥ 1`, the internal adhesions have fewer than `k` vertices and `G` has rank at most `2`.
-/

@[expose] public section

namespace MinorDecomp

open SBDState

/-- A simple graph on `n` vertices has at most `n²` edges: the ends of its edges are distinct
unordered pairs of vertices. -/
lemma Graph.m_le_sq_of_isSimple {G : Graph} (hG : G.IsSimple) : G.m ≤ G.n * G.n := by
  classical
  have hnd := hG.2.2
  have hsub : (G.edges.map fun e => s(e.1, e.2)).toFinset ⊆
      (Finset.range G.n ×ˢ Finset.range G.n).image (fun p => s(p.1, p.2)) := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    have hv := hG.1 e he
    exact Finset.mem_image.mpr ⟨(e.1, e.2), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hv.1, Finset.mem_range.mpr hv.2⟩, rfl⟩
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at h1
  have h2 := Finset.card_image_le (s := Finset.range G.n ×ˢ Finset.range G.n)
    (f := fun p => s(p.1, p.2))
  rw [Finset.card_product, Finset.card_range] at h2
  exact h1.trans h2

/-! ## Claim `themainalgklean:claimunb` on a copy of the primal graph -/

/-- **Claim `themainalgklean:claimunb`**. Let `Pt` be a copy of the
primal graph of a hypergraph `H`, under a bijection `f` from `{0, …, Pt.n - 1}` onto `V(H)`. If
`H` is `(s, k)`-unbreakable, then `Pt` is `(s + k, k)`-unbreakable.

The proof moves a vertex cut `(A, B)` of `Pt` of order `< k` to the vertex cut `(f(A), f(B))` of
`P(H)`, of the same order because `f` is injective. By `HGraph.IsUnbreakableSet.primal_cut`, one of
its sides has fewer than `s + k` vertices. -/
theorem isUnbreakable_of_primal_copy {ι : Type} [DecidableEq ι] {H : HGraph ℕ ι} {Pt : Graph}
    {f : ℕ → ℕ} {s k : ℕ}
    (himage : (Finset.range Pt.n).image f = H.verts)
    (hinj : Set.InjOn f (Finset.range Pt.n))
    (hadj : ∀ u < Pt.n, ∀ v < Pt.n, Pt.adj.Adj u v ↔ H.primalSimple.Adj (f u) (f v))
    (hH : H.IsUnbreakable s k) : Pt.IsUnbreakable (s + k) k := by
  classical
  intro A B hsep hord
  have hA : A ⊆ Finset.range Pt.n := hsep.subset_range_left
  have hB : B ⊆ Finset.range Pt.n := hsep.symm.subset_range_left
  have hinjA : Set.InjOn f (A : Set ℕ) := hinj.mono (Finset.coe_subset.mpr hA)
  have hinjB : Set.InjOn f (B : Set ℕ) := hinj.mono (Finset.coe_subset.mpr hB)
  have hinjAB : Set.InjOn f ((A ∪ B : Finset ℕ) : Set ℕ) :=
    hinj.mono (Finset.coe_subset.mpr (Finset.union_subset hA hB))
  -- The cut `(f(A), f(B))` of `P(H)`.
  have hcover : A.image f ∪ B.image f = H.verts := by
    rw [← Finset.image_union, hsep.1, himage]
  have hinter : A.image f ∩ B.image f = (A ∩ B).image f :=
    (Finset.image_inter_of_injOn A B (by rw [← Finset.coe_union]; exact hinjAB)).symm
  have hcut : ∀ x ∈ A.image f \ B.image f, ∀ y ∈ B.image f \ A.image f,
      ¬ H.primalSimple.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hxA, hxB⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyB, hyA⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hyB
    have huB : u ∉ B := fun h => hxB (Finset.mem_image_of_mem f h)
    have hvA : v ∉ A := fun h => hyA (Finset.mem_image_of_mem f h)
    have hu' : u < Pt.n := Finset.mem_range.mp (hA hu)
    have hv' : v < Pt.n := Finset.mem_range.mp (hB hv)
    exact hsep.2 u (Finset.mem_sdiff.mpr ⟨hu, huB⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvA⟩)
      ((hadj u hu' v hv').mpr hxy)
  have hord' : (A.image f ∩ B.image f).card < k := by
    rw [hinter]
    exact lt_of_le_of_lt Finset.card_image_le hord
  rcases hH.primal_cut hcover hcut hord' with h | h
  · left
    have hsub : A.image f ∩ H.verts = A.image f :=
      Finset.inter_eq_left.mpr (hcover ▸ Finset.subset_union_left)
    rw [hsub, Finset.card_image_of_injOn hinjA] at h
    exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) h
  · right
    have hsub : B.image f ∩ H.verts = B.image f :=
      Finset.inter_eq_left.mpr (hcover ▸ Finset.subset_union_right)
    rw [hsub, Finset.card_image_of_injOn hinjB] at h
    exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) h

/-! ## The primal graph of a torso, built from the arena -/

namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- The arena hyperedges of an internal torso are hyperedges of the arena. -/
lemma torsoArena_mem_edges (hV : S.Valid G) (tN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree tN) {e : ℕ} (he : e ∈ S.torsoArena tN.1) :
    e ∈ S.hg.toHGraph.edges := by
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp he
  exact (hV.arena_edge_of_half tN ht h hh).1

/-- The arena hyperedges of an internal torso have no repeats: the half-edge of `hTorsoE[h]` is
`h` again (`eToH`), and the half-edges of a node have no repeats. -/
lemma torsoArena_nodup (hV : S.Valid G) (tN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree tN) : (S.torsoArena tN.1).Nodup := by
  have hdll := (hV.node_dll tN.1 tN.2.1 tN.2.2).1
  refine List.Nodup.map_on (fun h₁ hh₁ h₂ hh₂ heq => ?_) hdll.nodup
  have e1 := (hV.arena_edge_of_half tN ht h₁ hh₁).2.1
  have e2 := (hV.arena_edge_of_half tN ht h₂ hh₂).2.1
  rw [← e1, ← e2, heq]

/-- The vertices of the arena hyperedges of an internal torso lie in `torsoVertSet`. -/
lemma mem_torsoVertSet_of_inc {tN : S.ActiveNode} {e lv : ℕ} (he : e ∈ S.torsoEdgeSet tN.1)
    (hlv : lv ∈ S.hg.toHGraph.inc e) : lv ∈ S.torsoVertSet tN.1 :=
  HGraph.mem_edgeVerts.mpr ⟨e, he, hlv⟩

/-- **The primal graph of a torso, built from the arena.** Let `H` be the primal graph of the arena
hyperedges of the internal node `t`, with vertex `i` standing for the arena vertex `vertOf i`, and
let `Pt` have the same vertices and edges as `H`. Then `vMap = vGlob ∘ vertOf` is a bijection from
the vertices of `Pt` onto `V(torso(t))`, under which `Pt` is `P(torso(t))`. -/
theorem torso_copy (hVA : S.ValidAdh G) (tN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree tN) {H : Graph} {vertOf idxOf : ℕ → ℕ}
    (hP : HGraph.PrimalGraphOf S.hg.toHGraph (S.torsoEdgeSet tN.1) H vertOf idxOf)
    {Pt : Graph} {vMap : List ℕ} (hn : Pt.n = H.n) (hadjP : Pt.adj = H.adj)
    (hmap : ∀ i < H.n, vMap.getD i 0 = S.vGlob.getD (vertOf i) 0) :
    (Finset.range Pt.n).image (fun u => vMap.getD u 0) = (hVA.1.toSBD.torso tN).verts ∧
    Set.InjOn (fun u => vMap.getD u 0) (Finset.range Pt.n) ∧
    ∀ u < Pt.n, ∀ v < Pt.n,
      Pt.adj.Adj u v ↔ (hVA.1.toSBD.torso tN).primalSimple.Adj (vMap.getD u 0) (vMap.getD v 0) := by
  classical
  have hV := hVA.1
  wr_set f := arenaEdgeNbr hV tN ht
  have hvt : ∀ i < H.n, vertOf i ∈ S.torsoVertSet tN.1 := fun i hi => hP.vert_mem i hi
  have hginj : ∀ i < H.n, ∀ j < H.n,
      S.vGlob.getD (vertOf i) 0 = S.vGlob.getD (vertOf j) 0 → i = j := by
    intro i hi j hj hij
    have := hV.arena_vGlob_inj tN ht _ (hvt i hi) _ (hvt j hj) hij
    rw [← hP.idx_vert i hi, ← hP.idx_vert j hj, this]
  -- A vertex of the torso is in the image of a vertex of the arena in a hyperedge `e`.
  have hinc : ∀ e ∈ S.torsoEdgeSet tN.1,
      (S.hg.toHGraph.inc e).image (fun lv => S.vGlob.getD lv 0) =
        (hV.toSBD.torso tN).inc (f e) := fun e he => arena_inc_image_eq_adh hVA ht he
  have hedges : (hV.toSBD.torso tN).edges = (S.torsoEdgeSet tN.1).image f :=
    (arenaEdgeNbr_image_all hV ht).symm
  refine ⟨?_, ?_, ?_⟩
  · -- The image is `V(torso(t))`.
    ext x
    rw [hn]
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hmap i hi]
      obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp (hP.vert_mem i hi)
      refine HGraph.mem_verts.mpr ⟨f e, hedges ▸ Finset.mem_image_of_mem f he, ?_⟩
      rw [← hinc e he]
      exact Finset.mem_image_of_mem _ hve
    · intro hx
      obtain ⟨s, hs, hxs⟩ := HGraph.mem_verts.mp hx
      rw [hedges] at hs
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      rw [← hinc e he] at hxs
      obtain ⟨lv, hlv, rfl⟩ := Finset.mem_image.mp hxs
      have hlvA : lv ∈ S.hg.toHGraph.edgeVerts (S.torsoEdgeSet tN.1) :=
        HGraph.mem_edgeVerts.mpr ⟨e, he, hlv⟩
      refine ⟨idxOf lv, hP.idx_lt lv hlvA, ?_⟩
      rw [hmap _ (hP.idx_lt lv hlvA), hP.vert_idx lv hlvA]
  · -- The map is injective.
    intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio, hn] at hi hj
    simp only at hij
    rw [hmap i hi, hmap j hj] at hij
    exact hginj i hi j hj hij
  · -- The edges are those of `P(torso(t))`.
    intro u hu v hv
    rw [hn] at hu hv
    rw [hadjP, hP.adj_iff u hu v hv, hmap u hu, hmap v hv]
    constructor
    · rintro ⟨hne, e, he, hue, hve⟩
      refine ⟨fun h => hne (hginj u hu v hv h), f e, hedges ▸ Finset.mem_image_of_mem f he, ?_, ?_⟩
      · rw [← hinc e he]; exact Finset.mem_image_of_mem _ hue
      · rw [← hinc e he]; exact Finset.mem_image_of_mem _ hve
    · rintro ⟨hne, s, hs, hus, hvs⟩
      rw [hedges] at hs
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      rw [← hinc e he] at hus hvs
      obtain ⟨a, ha, hau⟩ := Finset.mem_image.mp hus
      obtain ⟨b, hb, hbv⟩ := Finset.mem_image.mp hvs
      have ha' := hV.arena_vGlob_inj tN ht _ (mem_torsoVertSet_of_inc he ha) _ (hvt u hu) hau
      have hb' := hV.arena_vGlob_inj tN ht _ (mem_torsoVertSet_of_inc he hb) _ (hvt v hv) hbv
      refine ⟨fun h => hne (by rw [h]), e, he, ha' ▸ ha, hb' ▸ hb⟩

/-- **The record of a torso is right.** With `Pt` and `vMap` as in `torso_copy`, a `k`-lean tree
decomposition `D` of `Pt` gives a right record for Main Lemma 4.8. -/
theorem torsoLean_ok (hVA : S.ValidAdh G) (tN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree tN) {H : Graph} {vertOf idxOf : ℕ → ℕ}
    (hP : HGraph.PrimalGraphOf S.hg.toHGraph (S.torsoEdgeSet tN.1) H vertOf idxOf)
    {T : TorsoLean} (hn : T.Pt.n = H.n) (hadjP : T.Pt.adj = H.adj) (hval : T.Pt.IsValid)
    (hlen : T.vMap.length = H.n)
    (hmap : ∀ i < H.n, T.vMap.getD i 0 = S.vGlob.getD (vertOf i) 0) {k : ℕ}
    (hlean : T.D.IsLean T.Pt k) :
    T.Ok (hVA.1.toSBD.torso tN) k :=
  have h := torso_copy hVA tN ht hP hn hadjP hmap
  ⟨hval, by rw [hlen, hn], h.1, h.2.1, h.2.2, hlean⟩

/-- **The size of an arena hyperedge.** When `k ≥ 1`, the adhesions between internal nodes have
fewer than `k` vertices and `G` has rank at most `2`, each arena hyperedge of an internal torso has at most
`k + 1` vertices. Its vertices are the adhesion to a neighbour `s` of `t`. If `s` is internal,
this adhesion has fewer than `k` vertices; if `s` is a leaf, it lies in the hyperedge of `s`,
which has at most `2` vertices. -/
lemma card_arena_inc_le (hVA : S.ValidAdh G) {k : ℕ} (hk : 1 ≤ k) (hS : SmallDWL G k S hVA)
    (hr : G.rank ≤ 2) (tN : S.ActiveNode) (ht : 2 ≤ S.activeTree.degree tN) {e : ℕ}
    (he : e ∈ S.torsoEdgeSet tN.1) : (S.hg.toHGraph.inc e).card ≤ k + 1 := by
  wr_set hV := hVA.1
  wr_set s := arenaEdgeNbr hV tN ht e
  have hadj : S.activeTree.Adj tN s := arenaEdgeNbr_adj hV ht he
  have hsub : S.hg.toHGraph.inc e ⊆ S.torsoVertSet tN.1 := fun lv hlv =>
    mem_torsoVertSet_of_inc he hlv
  have hinj : Set.InjOn (fun lv => S.vGlob.getD lv 0) (S.hg.toHGraph.inc e : Set ℕ) :=
    fun a ha b hb hab => hV.arena_vGlob_inj tN ht a (hsub ha) b (hsub hb) hab
  rw [← Finset.card_image_of_injOn hinj, arena_inc_image_eq_adh hVA ht he]
  by_cases hs : 2 ≤ S.activeTree.degree s
  · exact (Nat.le_succ_of_le (hS s tN hadj.symm hs ht).1.le)
  · have h1 := hV.toSBD.adh_subset_bag_left (s := s) (t := tN) hadj.symm
    unfold SuperbranchDecomp.bag at h1
    split_ifs at h1 with hh
    · have h2 : (G.inc (hV.toSBD.leafVal s hh)).card ≤ G.rank :=
        Finset.le_sup (f := fun e => (G.inc e).card) (hV.toSBD.leafVal_mem s hh)
      exact (Finset.card_le_card h1).trans (h2.trans (by wr_omega))
    · exact absurd (Nat.le_of_lt_succ (Nat.lt_of_not_le hs)) hh

end SBDState

end MinorDecomp
