module

public import MinorDecomp.Planar.Linkage
public import GraphMinor.GM10.Defs
public import GraphMinor.GM10.Defs2
import GraphMinor.GM10.Results
import GraphMinor.GM10.TreeWidthBasic
import GraphMinor.GM10.TangleLemmas
import GraphMinor.GM10.Section12
import GraphMinor.RST94.Section4a
import GraphMinor.RST94.Section4e
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Section 4 of Leaf and Seymour (2015): Tree-width, tangles, and tree left-containment (`4.3`)

This file proves Leaf and Seymour's tree left-containment theorem (`[LeafSeymour15, 4.3]`)
together with the bridge from our `Graph` / `TreeDecomp` definitions to `GraphMinor.GM10`:

1. **Hypergraph and treewidth bridge (`toHypergraph`, `treeWidthPlusOne_ge_of_treewidthGt`):**
   Every valid `G : Graph` embeds as a loopless `GraphMinor.Hypergraph ℕ (Fin G.m)` whose
   skeleton equals `G.adj`. Any `GM10.IsTreeDecomposition` of `toHypergraph G hG` converts into
   a `TreeDecomp` of `G` of the same maximum bag size, so `G.TreewidthGt k` implies
   `k + 2 ≤ GM10.treeWidthPlusOne (toHypergraph G hG)`.
2. **Tangle existence (`exists_tangle_of_treewidthGt`):**
   By `GraphMinor.GM10.theorem_5_2` (`2 * treeWidthPlusOne H ≤ 3 * tangleNumber H`),
   `G.TreewidthGt (3 * w / 2)` yields a tangle `𝒯` of order `w + 1` in `toHypergraph G hG`.
3. **Free boundaries are linked (`isLinkedSet_of_free_boundary`):**
   For any `(A, B) ∈ 𝒯` whose boundary `Z = V(A ∩ B)` is free relative to `𝒯` (of order `θ > |Z|`),
   `Z` is linked in the induced subgraph `induceGraph G B.vertexSet.toFinset`.
4. **Tree left-containment (`ls15_4_3`):**
   Induction on `T.n` via leaf pruning, maximizing `|V(A)|` among order-`w` separations in `𝒯`
   with free boundary left-containing `T - ℓ`, and using `GM10.theorem_12_1` (submodularity of
   tangle rank) together with `RST94.free_of_sep` and `RST94.paths_of_sep` to find a neighbor of
   the parent's boundary vertex whose addition preserves freeness.

## The duality theorem
Leaf and Seymour derive `4.3` from the Seymour–Thomas bramble-treewidth duality (`4.2`, `[ST93]`),
which requires `tw(G) > 3w/2 - 1`. We use the Robertson–Seymour tangle-treewidth duality
(`GraphMinor.GM10.theorem_5_2`), which uses `G.TreewidthGt (3 * w / 2)` (at most `+ 1` larger).
By `MinorDecomp/Planar/Defs.lean`
(`ls15_5_2_to_5_3`), this slack is completely absorbed below `planarForcingBound h = 2^{15h} h^{8h}`,
so the final constant of `[LeafSeymour15, Theorem 1.2]` is unchanged.
-/

namespace MinorDecomp

open GraphMinor GraphMinor.Hypergraph GraphMinor.GM10 GraphMinor.RST94

/-! ## Bridge from `Graph` to `GraphMinor.Hypergraph` -/

/-- Convert a valid `Graph` to a loopless `GraphMinor.Hypergraph ℕ (Fin G.m)` on vertex set
`{0, …, G.n - 1}` whose edges are the non-loop edges of `G`. -/
@[expose] public def toHypergraph (G : Graph) (hG : G.IsValid) : GraphMinor.Hypergraph ℕ (Fin G.m) where
  vertexSet := (Finset.range G.n : Set ℕ)
  edgeSet := {j : Fin G.m | (G.edge j).1 ≠ (G.edge j).2}
  Inc j v := (G.edge j).1 ≠ (G.edge j).2 ∧ (v = (G.edge j).1 ∨ v = (G.edge j).2)
  vertex_mem_of_inc j v h := by
    have he := hG (G.edge j) (List.getElem_mem j.2)
    rcases h.2 with rfl | rfl
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr he.1)
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr he.2)
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := (Finset.range G.n).finite_toSet
  edgeSet_finite := Set.toFinite _

private lemma toHypergraph_skeleton_adj {G : Graph} (hG : G.IsValid) {x y : ℕ} :
    (toHypergraph G hG).skeleton.Adj x y ↔ G.adj.Adj x y := by
  constructor
  · rintro ⟨hne, j, ⟨_, hx⟩, ⟨_, hy⟩⟩
    refine ⟨hne, G.edge j, List.getElem_mem j.2, ?_⟩
    rcases hx with rfl | rfl <;> rcases hy with hy | hy
    · exact absurd hy.symm hne
    · exact Or.inl ⟨rfl, hy.symm⟩
    · exact Or.inr ⟨hy.symm, rfl⟩
    · exact absurd hy.symm hne
  · rintro ⟨hne, e, he, hdir⟩
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp he
    have heq' : G.edge ⟨j, hj⟩ = e := heq
    refine ⟨hne, ⟨j, hj⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [heq']; rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hne; exact hne.symm
    · rw [heq']; rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl rfl; exact Or.inr rfl
    · rw [heq']; rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hne; exact hne.symm
    · rw [heq']; rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr rfl; exact Or.inl rfl

private lemma toHypergraph_ends_eq {G : Graph} (hG : G.IsValid) {j : Fin G.m}
    (hj : j ∈ (toHypergraph G hG).edgeSet) :
    (toHypergraph G hG).ends j = {(G.edge j).1, (G.edge j).2} := by
  ext v
  simp only [Hypergraph.ends, toHypergraph, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩

private lemma toHypergraph_ends_ncard {G : Graph} (hG : G.IsValid) {j : Fin G.m}
    (hj : j ∈ (toHypergraph G hG).edgeSet) :
    ((toHypergraph G hG).ends j).ncard = 2 := by
  rw [toHypergraph_ends_eq hG hj, Set.ncard_pair hj]

/-- Convert a `GM10.IsTreeDecomposition` of `toHypergraph G hG` (for `0 < G.n`) to our
`TreeDecomp` of `G` with the same maximum bag cardinality. -/
private lemma exists_treeDecomp_of_gm10 {G : Graph} (hG : G.IsValid) (hn : 0 < G.n)
    {ι : Type} [Fintype ι] {T : SimpleGraph ι} {τ : ι → GraphMinor.Hypergraph ℕ (Fin G.m)}
    (hTD : GM10.IsTreeDecomposition (toHypergraph G hG) T τ) :
    ∃ D : TreeDecomp, D.IsTreeDecomposition G ∧
      ∀ t : Fin D.k, (D.bag t).card ≤ GM10.treeDecompWidthPlusOne τ := by
  classical
  have : Nonempty ι := hTD.isTree.connected.nonempty
  let k := Fintype.card ι
  have hk_pos : 0 < k := Fintype.card_pos
  let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let bagFin : Fin k → Finset ℕ := fun i => (τ (e i)).vertexSet_finite.toFinset
  let bags : List (List ℕ) := List.ofFn fun i : Fin k => (bagFin i).toList
  let treeEdges : List (ℕ × ℕ) :=
    (List.finRange k).flatMap fun i =>
      (List.finRange k).filterMap fun j =>
        if i.1 < j.1 ∧ T.Adj (e i) (e j) then some (i.1, j.1) else none
  let D : TreeDecomp := { bags := bags, treeEdges := treeEdges }
  have hDk : D.k = k := by simp [D, TreeDecomp.k, bags]
  have hbag_eq : ∀ i : Fin D.k, D.bag i = bagFin ⟨i.1, hDk ▸ i.2⟩ := by
    intro i
    ext v
    have hi : i.1 < k := hDk ▸ i.2
    simp only [TreeDecomp.bag, D, bags, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi,
      ↓reduceDIte, Option.getD_some, List.mem_toFinset, Finset.mem_toList]
  have hmem_te : ∀ p : ℕ × ℕ, p ∈ D.treeEdges ↔
      ∃ (hi : p.1 < k) (hj : p.2 < k), p.1 < p.2 ∧ T.Adj (e ⟨p.1, hi⟩) (e ⟨p.2, hj⟩) := by
    intro p
    simp only [D, treeEdges, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, j, hij⟩
      split_ifs at hij with h
      · cases hij
        exact ⟨i.2, j.2, h.1, h.2⟩
    · rintro ⟨hi, hj, hlt, hadj⟩
      refine ⟨⟨p.1, hi⟩, ⟨p.2, hj⟩, ?_⟩
      simp only [hlt, hadj, and_self, ↓reduceIte]
  have hadj_iff : ∀ s t : Fin D.k, D.tree.Adj s t ↔ T.Adj (e ⟨s.1, hDk ▸ s.2⟩) (e ⟨t.1, hDk ▸ t.2⟩) := by
    intro s t
    constructor
    · rintro ⟨hne, p, hp, hjoins⟩
      rcases (hmem_te p).mp hp with ⟨h1, h2, _, hadj⟩
      rcases hjoins with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · have hs : (⟨p.1, h1⟩ : Fin k) = ⟨s.1, hDk ▸ s.2⟩ := Fin.ext h1'
        have ht : (⟨p.2, h2⟩ : Fin k) = ⟨t.1, hDk ▸ t.2⟩ := Fin.ext h2'
        rwa [hs, ht] at hadj
      · have hs : (⟨p.1, h1⟩ : Fin k) = ⟨t.1, hDk ▸ t.2⟩ := Fin.ext h1'
        have ht : (⟨p.2, h2⟩ : Fin k) = ⟨s.1, hDk ▸ s.2⟩ := Fin.ext h2'
        rw [hs, ht] at hadj; exact hadj.symm
    · intro hadj
      have hne : s ≠ t := fun h => by
        have h' : (⟨s.1, hDk ▸ s.2⟩ : Fin k) = ⟨t.1, hDk ▸ t.2⟩ :=
          Fin.ext (show s.1 = t.1 from congrArg Fin.val h)
        rw [h'] at hadj; exact hadj.ne rfl
      refine ⟨hne, ?_⟩
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact ⟨(s.1, t.1), (hmem_te (s.1, t.1)).mpr ⟨hDk ▸ s.2, hDk ▸ t.2, hlt, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(t.1, s.1), (hmem_te (t.1, s.1)).mpr ⟨hDk ▸ t.2, hDk ▸ s.2, hgt, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
  -- Graph isomorphism `D.tree ≃g T`.
  let iso : D.tree ≃g T :=
    { toEquiv := (finCongr hDk).trans e
      map_rel_iff' := fun {s t} => (hadj_iff s t).symm }
  have hD_tree : D.tree.IsTree := by
    have hconn : D.tree.Connected := by
      refine { nonempty := ⟨⟨0, by omega⟩⟩, preconnected := fun s t => ?_ }
      obtain ⟨w⟩ := hTD.isTree.connected.preconnected (iso s) (iso t)
      exact ⟨(w.map iso.symm.toHom).copy (iso.symm_apply_apply s) (iso.symm_apply_apply t)⟩
    refine ⟨hconn, fun s c hc => ?_⟩
    exact hTD.isTree.isAcyclic (c.map iso.toHom) (hc.map iso.injective)
  have hte_nodup : (D.treeEdges.map fun p => s(p.1, p.2)).Nodup := by
    have hnd_te : D.treeEdges.Nodup := by
      dsimp only [D, treeEdges]
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · refine List.Pairwise.filterMap (f := fun j : Fin k =>
          if i.1 < j.1 ∧ T.Adj (e i) (e j) then some (i.1, j.1) else none) ?_ (List.nodup_finRange k)
        intro j₁ j₂ hne p₁ h₁ p₂ h₂
        split_ifs at h₁ h₂
        cases h₁; cases h₂
        intro heq; exact hne (Fin.ext (congrArg Prod.snd heq))
      · refine List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne p hp₁ hp₂ => ?_) (List.nodup_finRange k)
        simp only [List.mem_filterMap, List.mem_finRange, true_and] at hp₁ hp₂
        rcases hp₁ with ⟨j₁, h₁⟩
        rcases hp₂ with ⟨j₂, h₂⟩
        split_ifs at h₁ h₂
        have hp1 : (i₁.1, j₁.1) = p := Option.some.inj h₁
        have hp2 : (i₂.1, j₂.1) = p := Option.some.inj h₂
        exact hne (Fin.ext (congrArg Prod.fst (hp1.trans hp2.symm)))
    refine (List.nodup_map_iff_inj_on hnd_te).mpr fun p₁ hp₁ p₂ hp₂ hs => ?_
    rcases (hmem_te p₁).mp hp₁ with ⟨_, _, hlt1, _⟩
    rcases (hmem_te p₂).mp hp₂ with ⟨_, _, hlt2, _⟩
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · omega
  refine ⟨D, ⟨?_, hte_nodup, hD_tree, fun h => by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases (hmem_te p).mp hp with ⟨h1, h2, hlt, _⟩
    exact ⟨by omega, by omega, by omega⟩
  · intro t v hv
    rw [hbag_eq t] at hv
    have hv_mem := (Set.Finite.mem_toFinset _).mp hv
    exact Finset.mem_range.mp (Finset.mem_coe.mp ((hTD.le (e ⟨t.1, hDk ▸ t.2⟩)).vertexSet_subset hv_mem))
  · intro v hv
    have hvH : v ∈ (toHypergraph G hG).vertexSet := Finset.mem_coe.mpr (Finset.mem_range.mpr hv)
    obtain ⟨t, ht⟩ := (hTD.vertex_mem_iff).mp hvH
    let i : Fin D.k := iso.symm t
    refine ⟨i, ?_⟩
    rw [hbag_eq i]
    have hie : e ⟨i.1, hDk ▸ i.2⟩ = t := iso.apply_symm_apply t
    exact (Set.Finite.mem_toFinset _).mpr (hie ▸ ht)
  · intro ed hed
    by_cases hloop : ed.1 = ed.2
    · have h1 : ed.1 < G.n := (hG ed hed).1
      have hvH : ed.1 ∈ (toHypergraph G hG).vertexSet := Finset.mem_coe.mpr (Finset.mem_range.mpr h1)
      obtain ⟨t, ht⟩ := (hTD.vertex_mem_iff).mp hvH
      let i : Fin D.k := iso.symm t
      have hie : e ⟨i.1, hDk ▸ i.2⟩ = t := iso.apply_symm_apply t
      have hmem : ed.1 ∈ D.bag i.1 := by rw [hbag_eq i]; exact (Set.Finite.mem_toFinset _).mpr (hie ▸ ht)
      exact ⟨i, hmem, hloop ▸ hmem⟩
    · obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hed
      have hj_mem : (⟨j, hj⟩ : Fin G.m) ∈ (toHypergraph G hG).edgeSet := by
        show (G.edge ⟨j, hj⟩).1 ≠ (G.edge ⟨j, hj⟩).2
        change (G.edges[j]'hj).1 ≠ (G.edges[j]'hj).2
        rw [heq]; exact hloop
      obtain ⟨t, ht⟩ := (hTD.edge_mem_iff).mp hj_mem
      have hends := hTD.ends_subset_vertexSet_of_edge_mem ht
      have h1 : ed.1 ∈ (τ t).vertexSet := hends ⟨by change (G.edges[j]'hj).1 ≠ (G.edges[j]'hj).2; rw [heq]; exact hloop,
        Or.inl (congrArg Prod.fst heq).symm⟩
      have h2 : ed.2 ∈ (τ t).vertexSet := hends ⟨by change (G.edges[j]'hj).1 ≠ (G.edges[j]'hj).2; rw [heq]; exact hloop,
        Or.inr (congrArg Prod.snd heq).symm⟩
      let i : Fin D.k := iso.symm t
      have hie : e ⟨i.1, hDk ▸ i.2⟩ = t := iso.apply_symm_apply t
      refine ⟨i, ?_, ?_⟩
      · rw [hbag_eq i]; exact (Set.Finite.mem_toFinset _).mpr (hie ▸ h1)
      · rw [hbag_eq i]; exact (Set.Finite.mem_toFinset _).mpr (hie ▸ h2)
  · intro v hv
    have hvH : v ∈ (toHypergraph G hG).vertexSet := Finset.mem_coe.mpr (Finset.mem_range.mpr hv)
    obtain ⟨t₀, ht₀⟩ := (hTD.vertex_mem_iff).mp hvH
    have hi₀ : v ∈ D.bag (iso.symm t₀).1 := by
      rw [hbag_eq (iso.symm t₀)]
      exact (Set.Finite.mem_toFinset _).mpr ((iso.apply_symm_apply t₀).symm ▸ ht₀)
    refine { nonempty := ⟨⟨iso.symm t₀, hi₀⟩⟩, preconnected := ?_ }
    rintro ⟨s, hs⟩ ⟨t, ht⟩
    have hsτ : v ∈ (τ (iso s)).vertexSet := by
      change v ∈ D.bag s.1 at hs
      rw [hbag_eq s] at hs; exact (Set.Finite.mem_toFinset _).mp hs
    have htτ : v ∈ (τ (iso t)).vertexSet := by
      change v ∈ D.bag t.1 at ht
      rw [hbag_eq t] at ht; exact (Set.Finite.mem_toFinset _).mp ht
    obtain ⟨p, hp, _⟩ := hTD.isTree.existsUnique_path (iso s) (iso t)
    have hmem_p : ∀ u ∈ p.support, v ∈ (τ u).vertexSet := by
      intro u hu
      have hon : OnTreePath T (iso s) (iso t) u := (GM10.onTreePath_iff_of_isPath hTD.isTree hp).mpr hu
      exact (hTD.inter_le hon).vertexSet_subset ⟨hsτ, htτ⟩
    have hmem_bag : ∀ u : ι, v ∈ (τ u).vertexSet → iso.symm u ∈ {i : Fin D.k | v ∈ D.bag i} := by
      intro u hu
      show v ∈ D.bag (iso.symm u).1
      rw [hbag_eq (iso.symm u)]
      exact (Set.Finite.mem_toFinset _).mpr ((iso.apply_symm_apply u).symm ▸ hu)
    have haux : ∀ {a b : ι} (q : T.Walk a b) (hq : ∀ u ∈ q.support, v ∈ (τ u).vertexSet),
        (D.tree.induce {i : Fin D.k | v ∈ D.bag i}).Reachable
          ⟨iso.symm a, hmem_bag a (hq a q.start_mem_support)⟩
          ⟨iso.symm b, hmem_bag b (hq b q.end_mem_support)⟩ := by
      intro a b q hq
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        have hstep : (D.tree.induce {i : Fin D.k | v ∈ D.bag i}).Adj
            ⟨iso.symm a, hmem_bag a (hq a (by simp))⟩
            ⟨iso.symm b, hmem_bag b (hq b (by simp))⟩ :=
          iso.symm.map_rel_iff.mpr hab
        exact hstep.reachable.trans (ih fun u hu => hq u (List.mem_cons_of_mem _ hu))
    have hreach := haux p hmem_p
    have h1 : (⟨iso.symm (iso s), hmem_bag (iso s) (hmem_p _ p.start_mem_support)⟩ :
        {i : Fin D.k // v ∈ D.bag i}) = ⟨s, hs⟩ := Subtype.ext (iso.symm_apply_apply s)
    have h2 : (⟨iso.symm (iso t), hmem_bag (iso t) (hmem_p _ p.end_mem_support)⟩ :
        {i : Fin D.k // v ∈ D.bag i}) = ⟨t, ht⟩ := Subtype.ext (iso.symm_apply_apply t)
    rwa [h1, h2] at hreach
  · intro t
    rw [hbag_eq t]
    have hcard : (bagFin ⟨t.1, hDk ▸ t.2⟩).card = (τ (e ⟨t.1, hDk ▸ t.2⟩)).vertexSet.ncard := by
      rw [← Set.ncard_coe_finset]
      simp [bagFin]
    rw [hcard]
    exact GM10.ncard_vertexSet_le_treeDecompWidthPlusOne (τ := τ) (e ⟨t.1, hDk ▸ t.2⟩)

/-- `G.TreewidthGt w` implies `0 < G.n` and `w + 2 ≤ GM10.treeWidthPlusOne (toHypergraph G hG)`. -/
private lemma treeWidthPlusOne_ge_of_treewidthGt {G : Graph} (hG : G.IsValid) {w : ℕ}
    (htw : G.TreewidthGt w) : 0 < G.n ∧ w + 2 ≤ GM10.treeWidthPlusOne (toHypergraph G hG) := by
  have hn : 0 < G.n := by
    by_contra h0
    have hGn : G.n = 0 := by omega
    let D0 : TreeDecomp := { bags := [[]], treeEdges := [] }
    have hD0 : D0.IsTreeDecomposition G := by
      refine ⟨fun _ h => by simp [D0] at h, by simp [D0], ?_, fun _ => rfl,
        fun t v hv => by
          have ht0 : t.1 = 0 := by have : t.1 < 1 := t.2; omega
          simp [D0, TreeDecomp.bag, ht0] at hv,
        fun v hv => by omega,
        fun e he => by have := (hG e he).1; omega,
        fun v hv => by omega⟩
      refine ⟨{ preconnected := fun a b => ?_, nonempty := ⟨⟨0, by simp [D0, TreeDecomp.k]⟩⟩ }, fun a c hc => ?_⟩
      · have : a = b := Fin.ext (by have ha : a.1 < 1 := a.2; have hb : b.1 < 1 := b.2; omega)
        subst this; exact SimpleGraph.Reachable.refl _
      · cases c with
        | nil => exact absurd rfl hc.ne_nil
        | cons hadj _ => rcases hadj with ⟨_, _, he, _⟩; simp [D0] at he
    obtain ⟨t, ht⟩ := htw D0 hD0
    have : (D0.bag t.1).card = 0 := by
      have ht0 : t.1 = 0 := by have : t.1 < 1 := t.2; omega
      simp [D0, TreeDecomp.bag, ht0]
    omega
  refine ⟨hn, ?_⟩
  obtain ⟨ι, hfin, T, τ, hTD, hwidth⟩ := GM10.exists_treeDecomposition_eq_treeWidthPlusOne (toHypergraph G hG)
  obtain ⟨D, hD, hD_le⟩ := @exists_treeDecomp_of_gm10 G hG hn ι hfin T τ hTD
  obtain ⟨t, ht⟩ := htw D hD
  have := hD_le t
  omega

/-- From `G.TreewidthGt (3 * w / 2)` (`w ≥ 1`) to a `GM10` tangle of order `w + 1` in `toHypergraph G hG`,
via `GraphMinor.GM10.theorem_5_2`. -/
private lemma exists_tangle_of_treewidthGt {G : Graph} (hG : G.IsValid) {w : ℕ} (hw : 1 ≤ w)
    (htw : G.TreewidthGt (3 * w / 2)) :
    ∃ 𝒯, GM10.IsTangle (toHypergraph G hG) (w + 1) 𝒯 := by
  have ⟨_, htw1⟩ := treeWidthPlusOne_ge_of_treewidthGt hG htw
  have h52 := (GM10.theorem_5_2 (toHypergraph G hG)).2
  have hle : w + 1 ≤ GM10.tangleNumber (toHypergraph G hG) := by omega
  exact GM10.exists_isTangle_of_le_tangleNumber (by omega) hle

/-! ## Hypergraph separation helpers and linkedness of free boundaries -/

/-- Delete a single edge `e` from a hypergraph `B` (keeping all vertices of `B`). -/
private def deleteSingleEdge {α β : Type*} (B : Hypergraph α β) (e : β) : Hypergraph α β where
  vertexSet := B.vertexSet
  edgeSet := B.edgeSet \ {e}
  Inc e' v := e' ≠ e ∧ B.Inc e' v
  vertex_mem_of_inc _ _ h := B.vertex_mem_of_inc h.2
  edge_mem_of_inc _ _ h := ⟨B.edge_mem_of_inc h.2, h.1⟩
  vertexSet_finite := B.vertexSet_finite
  edgeSet_finite := B.edgeSet_finite.subset Set.sdiff_subset

/-- Helper: incidence lifts from a subhypergraph edge. -/
private lemma inc_of_mem_edgeSet {α β : Type*} {A B : Hypergraph α β} (h : A ≤ B)
    {e : β} (he : e ∈ A.edgeSet) {v : α} (hv : B.Inc e v) : A.Inc e v :=
  (Set.ext_iff.mp (h.ends_eq e he) v).mp hv

/-- Convert a separation `(A, B)` of `toHypergraph G hG` to `G.IsSeparation A_fin B_fin`. -/
public lemma hypergraph_sep_to_graph_sep {G : Graph} (hG : G.IsValid)
    {A B : GraphMinor.Hypergraph ℕ (Fin G.m)}
    (hsep : (toHypergraph G hG).IsSeparation A B) :
    G.IsSeparation A.vertexSet_finite.toFinset B.vertexSet_finite.toFinset := by
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Finset.mem_union, Set.Finite.mem_toFinset]
    have hun : (A ∪ B).vertexSet = (toHypergraph G hG).vertexSet := congrArg Hypergraph.vertexSet hsep.union_eq
    change v ∈ (A ∪ B).vertexSet ↔ v ∈ Finset.range G.n
    rw [hun]; exact Finset.mem_coe
  · intro u hu v hv hadj
    simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset] at hu hv
    have hadjH := (toHypergraph_skeleton_adj hG).mpr hadj
    rcases hadjH with ⟨_, j, hju, hjv⟩
    have hjE : j ∈ (toHypergraph G hG).edgeSet := (toHypergraph G hG).edge_mem_of_inc hju
    have hEun : (A ∪ B).edgeSet = (toHypergraph G hG).edgeSet := congrArg Hypergraph.edgeSet hsep.union_eq
    rw [← hEun] at hjE
    rcases hjE with hjA | hjB
    · have hvA : v ∈ A.vertexSet := A.vertex_mem_of_inc (inc_of_mem_edgeSet hsep.left_le hjA hjv)
      exact hv.2 hvA
    · have huB : u ∈ B.vertexSet := B.vertex_mem_of_inc (inc_of_mem_edgeSet hsep.right_le hjB hju)
      exact hu.2 huB

/-- Convert a separator `S ⊆ V(B)` separating `X` from `Y` in `induceGraph G B_fin` into a
hypergraph separation `(C, D)` of `B` with `X ⊆ V(C)`, `Y ⊆ V(D)`, and `V(C ∩ D) = S`. -/
private lemma exists_hypergraph_sep_of_separatorIn {G : Graph} (hG : G.IsValid)
    {B : GraphMinor.Hypergraph ℕ (Fin G.m)} (hBle : B ≤ toHypergraph G hG)
    {X Y S : Finset ℕ}
    (hX : X ⊆ B.vertexSet_finite.toFinset) (hY : Y ⊆ B.vertexSet_finite.toFinset)
    (hS : (induceGraph G B.vertexSet_finite.toFinset).IsSeparatorIn B.vertexSet_finite.toFinset X Y S) :
    ∃ C D : GraphMinor.Hypergraph ℕ (Fin G.m), B.IsSeparation C D ∧
      (X : Set ℕ) ⊆ C.vertexSet ∧ (Y : Set ℕ) ⊆ D.vertexSet ∧
      (C ∩ D).vertexSet = (S : Set ℕ) := by
  classical
  let V := B.vertexSet_finite.toFinset
  let GB := induceGraph G V
  have hGB_valid : GB.IsValid := induceGraph_isValid hG V
  -- Define `L := S ∪ {w ∈ V \ S | reachable in GB[V \ S] from some x ∈ X \ S}` and `R := S ∪ (V \ L)`.
  let L : Finset ℕ := S ∪ V.filter fun w =>
    ∃ (hwV : w ∈ V) (hwS : w ∉ S), ∃ x : ℕ, ∃ (hx : x ∈ X \ S),
      (GB.adj.induce {z : ℕ | z ∈ V ∧ z ∉ S}).Reachable
        ⟨x, hX (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
        ⟨w, hwV, hwS⟩
  let R : Finset ℕ := S ∪ (V \ L)
  have hL_sub : L ⊆ V := Finset.union_subset hS.1 (Finset.filter_subset _ _)
  have hR_sub : R ⊆ V := Finset.union_subset hS.1 Finset.sdiff_subset
  have hLR_inter : L ∩ R = S := by
    ext w; simp only [R, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hwL, hwS | ⟨_, hwnL⟩⟩; exact hwS; exact absurd hwL hwnL
    · intro hwS; exact ⟨Finset.mem_union_left _ hwS, Or.inl hwS⟩
  have hLR_union : L ∪ R = V := by
    ext w; simp only [R, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | h | ⟨h, _⟩); exact hL_sub h; exact hS.1 h; exact h
    · intro hwV; by_cases hwL : w ∈ L; exact Or.inl hwL; exact Or.inr (Or.inr ⟨hwV, hwL⟩)
  have hXL : X ⊆ L := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ hxS
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hX hx, hX hx, hxS, x, Finset.mem_sdiff.mpr ⟨hx, hxS⟩, SimpleGraph.Reachable.refl _⟩)
  have hYR : Y ⊆ R := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact Finset.mem_union_left _ hyS
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hY hy, fun hyL => ?_⟩)
      have hyF := (Finset.mem_union.mp hyL).resolve_left hyS
      rcases (Finset.mem_filter.mp hyF).2 with ⟨_, _, x, hx, ⟨p⟩⟩
      let hom : GB.adj.induce {z : ℕ | z ∈ V ∧ z ∉ S} →g GB.adj := ⟨Subtype.val, fun h => h⟩
      have hwalk := (Graph.isSeparatorIn_iff_walk.mp hS).2 x (Finset.mem_sdiff.mp hx).1 y hy
        (p.map hom) (fun w hw => by
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
          rcases hw with ⟨z, _, rfl⟩; exact z.2.1)
      rcases hwalk with ⟨w, hw, hwS⟩
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
      rcases hw with ⟨z, _, rfl⟩
      exact z.2.2 hwS
  have hno_cross : ∀ j ∈ B.edgeSet, ¬ (∃ u ∈ L \ R, B.Inc j u) ∨ ¬ (∃ v ∈ R \ L, B.Inc j v) := by
    intro j hj
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨⟨u, hu, hju⟩, ⟨v, hv, hjv⟩⟩
    have huL : u ∈ L := (Finset.mem_sdiff.mp hu).1
    have huS : u ∉ S := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ h)
    have hvS : v ∉ S := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ h)
    have huV : u ∈ V := hL_sub huL
    have hvV : v ∈ V := hR_sub (Finset.mem_sdiff.mp hv).1
    have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ huL)
    have hadjG : G.adj.Adj u v := (toHypergraph_skeleton_adj hG).mp
      ⟨huv, j, GM10.inc_of_le hBle hju, GM10.inc_of_le hBle hjv⟩
    have hadjGB : GB.adj.Adj u v := induceGraph_adj_iff.mpr ⟨hadjG, huV, hvV⟩
    have huF := (Finset.mem_union.mp huL).resolve_left huS
    rcases (Finset.mem_filter.mp huF).2 with ⟨_, _, x, hx, hreach⟩
    have hstep : (GB.adj.induce {z : ℕ | z ∈ V ∧ z ∉ S}).Adj ⟨u, huV, huS⟩ ⟨v, hvV, hvS⟩ := hadjGB
    have hvL : v ∈ L := Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hvV, hvV, hvS, x, hx, hreach.trans hstep.reachable⟩)
    exact (Finset.mem_sdiff.mp hv).2 hvL
  -- Build subhypergraphs `C` (on `L`, edges of `B` with all ends in `L`) and `D` (on `R`, remaining edges of `B`).
  let C : GraphMinor.Hypergraph ℕ (Fin G.m) :=
    { vertexSet := (L : Set ℕ)
      edgeSet := {j ∈ B.edgeSet | ∀ v, B.Inc j v → v ∈ L}
      Inc j v := B.Inc j v ∧ ∀ w, B.Inc j w → w ∈ L
      vertex_mem_of_inc j v h := h.2 v h.1
      edge_mem_of_inc j v h := ⟨B.edge_mem_of_inc h.1, h.2⟩
      vertexSet_finite := L.finite_toSet
      edgeSet_finite := B.edgeSet_finite.subset fun _ h => h.1 }
  let D : GraphMinor.Hypergraph ℕ (Fin G.m) :=
    { vertexSet := (R : Set ℕ)
      edgeSet := {j ∈ B.edgeSet | ¬ ∀ v, B.Inc j v → v ∈ L}
      Inc j v := B.Inc j v ∧ ¬ ∀ w, B.Inc j w → w ∈ L
      vertex_mem_of_inc j v h := by
        have hvV : v ∈ V := (Set.Finite.mem_toFinset _).mpr (B.vertex_mem_of_inc h.1)
        have hnotL : ∃ w, B.Inc j w ∧ w ∉ L := by
          have := h.2; push Not at this; exact this
        rcases hnotL with ⟨w, hjw, hwnL⟩
        have hwV : w ∈ V := (Set.Finite.mem_toFinset _).mpr (B.vertex_mem_of_inc hjw)
        have hwRL : w ∈ R \ L := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_union.mp (hLR_union.symm ▸ hwV)).resolve_left hwnL, hwnL⟩
        by_contra hvnR
        have hvLR : v ∈ L \ R := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_union.mp (hLR_union.symm ▸ hvV)).resolve_right hvnR, hvnR⟩
        rcases hno_cross j (B.edge_mem_of_inc h.1) with h1 | h2
        · exact h1 ⟨v, hvLR, h.1⟩
        · exact h2 ⟨w, hwRL, hjw⟩
      edge_mem_of_inc j v h := ⟨B.edge_mem_of_inc h.1, h.2⟩
      vertexSet_finite := R.finite_toSet
      edgeSet_finite := B.edgeSet_finite.subset fun _ h => h.1 }
  have hCle : C ≤ B := ⟨fun v hv => (Set.Finite.mem_toFinset _).mp (hL_sub hv),
    fun _ hj => hj.1, fun j hj => by ext v; exact ⟨fun h => ⟨h, hj.2⟩, fun h => h.1⟩⟩
  have hDle : D ≤ B := ⟨fun v hv => (Set.Finite.mem_toFinset _).mp (hR_sub hv),
    fun _ hj => hj.1, fun j hj => by ext v; exact ⟨fun h => ⟨h, hj.2⟩, fun h => h.1⟩⟩
  have hsepB : B.IsSeparation C D := by
    refine ⟨hCle, hDle, ?_, ?_⟩
    · refine Hypergraph.ext (Set.ext fun v => ?_) (Set.ext fun j => ?_)
        (funext fun j => funext fun x => propext ?_)
      · change v ∈ (L : Set ℕ) ∨ v ∈ (R : Set ℕ) ↔ v ∈ B.vertexSet
        simp only [Finset.mem_coe, ← Finset.mem_union, hLR_union]
        exact Set.Finite.mem_toFinset B.vertexSet_finite
      · change (j ∈ B.edgeSet ∧ ∀ x, B.Inc j x → x ∈ L) ∨
          (j ∈ B.edgeSet ∧ ¬ ∀ x, B.Inc j x → x ∈ L) ↔ j ∈ B.edgeSet
        tauto
      · change (B.Inc j x ∧ ∀ w, B.Inc j w → w ∈ L) ∨
          (B.Inc j x ∧ ¬ ∀ w, B.Inc j w → w ∈ L) ↔ B.Inc j x
        tauto
    · ext j
      change (j ∈ B.edgeSet ∧ ∀ v, B.Inc j v → v ∈ L) ∧ (j ∈ B.edgeSet ∧ ¬ ∀ v, B.Inc j v → v ∈ L) ↔ False
      tauto
  refine ⟨C, D, hsepB, Finset.coe_subset.mpr hXL, Finset.coe_subset.mpr hYR, ?_⟩
  ext v
  change v ∈ (L : Set ℕ) ∧ v ∈ (R : Set ℕ) ↔ v ∈ (S : Set ℕ)
  simp only [Finset.mem_coe, ← Finset.mem_inter, hLR_inter]

/-- **Free boundary is linked in `G[B]`:**
If `(A, B) ∈ 𝒯` for a tangle `𝒯` of order `θ` in `toHypergraph G hG` and `Z = V(A ∩ B)` is free
relative to `𝒯` with `|Z| < θ`, then `Z` is linked in `induceGraph G B.vertexSet.toFinset`. -/
public lemma isLinkedSet_of_free_boundary {G : Graph} (hG : G.IsValid)
    {θ : ℕ} {𝒯 : Set (GraphMinor.Hypergraph ℕ (Fin G.m) × GraphMinor.Hypergraph ℕ (Fin G.m))}
    (h𝒯 : GM10.IsTangle (toHypergraph G hG) θ 𝒯)
    {A B : GraphMinor.Hypergraph ℕ (Fin G.m)}
    (hAB : (A, B) ∈ 𝒯)
    (hfree : GM10.IsFreeSet (toHypergraph G hG) 𝒯 θ (A ∩ B).vertexSet) :
    (induceGraph G B.vertexSet_finite.toFinset).IsLinkedSet
      (A.vertexSet_finite.toFinset ∩ B.vertexSet_finite.toFinset) := by
  classical
  let H := toHypergraph G hG
  let Bf := B.vertexSet_finite.toFinset
  let Zf := A.vertexSet_finite.toFinset ∩ Bf
  have hsepAB := h𝒯.isSeparation hAB
  have hZf_coe : (Zf : Set ℕ) = (A ∩ B).vertexSet := by
    ext v; simp [Zf, Bf]
  have hZf_card : Zf.card = (A ∩ B).vertexSet.ncard := by
    rw [← Set.ncard_coe_finset, hZf_coe]
  have hZ_lt : Zf.card < θ := by rw [hZf_card]; exact h𝒯.order_lt hAB
  refine ⟨?_, ?_⟩
  · intro v hv
    have hvH : v ∈ H.vertexSet := hsepAB.left_le.vertexSet_subset
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp hv).1)
    exact Finset.mem_coe.mp hvH
  · intro X Y hXZ hYZ hXYcard
    have hXB : X ⊆ Bf := hXZ.trans Finset.inter_subset_right
    have hYB : Y ⊆ Bf := hYZ.trans Finset.inter_subset_right
    -- Use `Graph.menger_in` inside `GB := induceGraph G Bf` on vertex set `Bf`!
    let GB := induceGraph G Bf
    have hlink_in : GB.HasDisjointPathsIn Bf X Y X.card := by
      refine Graph.exists_disjointPathsIn_of_separatorIn fun S hS => ?_
      by_contra hlt; push Not at hlt
      obtain ⟨C, D, hCD, hXC, hYD, hCD_S⟩ :=
        exists_hypergraph_sep_of_separatorIn hG hsepAB.right_le hXB hYB hS
      -- Form separations `(A ∪ C, D)` and `(A ∪ D, C)` of `H`!
      have hsep1 : H.IsSeparation (A ∪ C) D := by
        refine ⟨GM10.union_le hsepAB.left_le (hCD.left_le.trans hsepAB.right_le),
          hCD.right_le.trans hsepAB.right_le, ?_, ?_⟩
        · rw [GM10.union_assoc, hCD.union_eq, hsepAB.union_eq]
        · ext j
          simp only [Set.mem_empty_iff_false, iff_false]
          change ¬ ((j ∈ A.edgeSet ∨ j ∈ C.edgeSet) ∧ j ∈ D.edgeSet)
          rintro ⟨hjA | hjC, hjD⟩
          · have : j ∈ (A ∩ B).edgeSet := ⟨hjA, hCD.right_le.edgeSet_subset hjD⟩
            rw [hsepAB.edgeSet_inter_eq] at this; exact this
          · have : j ∈ (C ∩ D).edgeSet := ⟨hjC, hjD⟩
            rw [hCD.edgeSet_inter_eq] at this; exact this
      have hsep2 : H.IsSeparation (A ∪ D) C := by
        refine ⟨GM10.union_le hsepAB.left_le (hCD.right_le.trans hsepAB.right_le),
          hCD.left_le.trans hsepAB.right_le, ?_, ?_⟩
        · rw [GM10.union_assoc, GM10.union_comm D C, hCD.union_eq, hsepAB.union_eq]
        · ext j
          simp only [Set.mem_empty_iff_false, iff_false]
          change ¬ ((j ∈ A.edgeSet ∨ j ∈ D.edgeSet) ∧ j ∈ C.edgeSet)
          rintro ⟨hjA | hjD, hjC⟩
          · have : j ∈ (A ∩ B).edgeSet := ⟨hjA, hCD.left_le.edgeSet_subset hjC⟩
            rw [hsepAB.edgeSet_inter_eq] at this; exact this
          · have : j ∈ (C ∩ D).edgeSet := ⟨hjC, hjD⟩
            rw [hCD.edgeSet_inter_eq] at this; exact this
      -- Bound `separationOrder (A ∪ C) D < Zf.card`!
      have hord1 : separationOrder (A ∪ C) D < Zf.card := by
        let Df := D.vertexSet_finite.toFinset
        have hsub : ((A ∪ C) ∩ D).vertexSet ⊆ ((Zf ∩ Df) ∪ S : Finset ℕ) := by
          rintro v ⟨hvA | hvC, hvD⟩
          · refine Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨?_, ?_⟩))
            · exact Finset.mem_inter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hvA,
                (Set.Finite.mem_toFinset _).mpr (hCD.right_le.vertexSet_subset hvD)⟩
            · exact (Set.Finite.mem_toFinset _).mpr hvD
          · have hvS : v ∈ (S : Set ℕ) := hCD_S ▸ ⟨hvC, hvD⟩
            exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hvS))
        have hcard_le : separationOrder (A ∪ C) D ≤ ((Zf ∩ Df) ∪ S).card := by
          rw [separationOrder, ← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        -- Notice `X ⊆ Zf` and `X ∩ Df ⊆ (Zf ∩ Df) ∩ S` (since `X ⊆ C` ⇒ `X ∩ D ⊆ C ∩ D = S`)!
        have hX_split : X.card ≤ (Zf \ Df).card + ((Zf ∩ Df) ∩ S).card := by
          have h1 : X \ Df ⊆ Zf \ Df := Finset.sdiff_subset_sdiff hXZ (Finset.Subset.refl _)
          have h2 : X ∩ Df ⊆ (Zf ∩ Df) ∩ S := by
            intro v hv
            have hvX := (Finset.mem_inter.mp hv).1
            have hvD := (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp hv).2
            have hvS : v ∈ (S : Set ℕ) := hCD_S ▸ ⟨hXC (Finset.mem_coe.mpr hvX), hvD⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hXZ hvX, (Finset.mem_inter.mp hv).2⟩,
              Finset.mem_coe.mp hvS⟩
          have hadd := Finset.card_sdiff_add_card_inter X Df
          have hc1 := Finset.card_le_card h1
          have hc2 := Finset.card_le_card h2
          omega
        have hZ_split := Finset.card_sdiff_add_card_inter Zf Df
        have hun_add := Finset.card_union_add_card_inter (Zf ∩ Df) S
        omega
      -- Symmetrically, `separationOrder (A ∪ D) C < Zf.card`!
      have hord2 : separationOrder (A ∪ D) C < Zf.card := by
        let Cf := C.vertexSet_finite.toFinset
        have hsub : ((A ∪ D) ∩ C).vertexSet ⊆ ((Zf ∩ Cf) ∪ S : Finset ℕ) := by
          rintro v ⟨hvA | hvD, hvC⟩
          · refine Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨?_, ?_⟩))
            · exact Finset.mem_inter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hvA,
                (Set.Finite.mem_toFinset _).mpr (hCD.left_le.vertexSet_subset hvC)⟩
            · exact (Set.Finite.mem_toFinset _).mpr hvC
          · have hvS : v ∈ (S : Set ℕ) := hCD_S ▸ ⟨hvC, hvD⟩
            exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hvS))
        have hcard_le : separationOrder (A ∪ D) C ≤ ((Zf ∩ Cf) ∪ S).card := by
          rw [separationOrder, ← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        have hY_split : Y.card ≤ (Zf \ Cf).card + ((Zf ∩ Cf) ∩ S).card := by
          have h1 : Y \ Cf ⊆ Zf \ Cf := Finset.sdiff_subset_sdiff hYZ (Finset.Subset.refl _)
          have h2 : Y ∩ Cf ⊆ (Zf ∩ Cf) ∩ S := by
            intro v hv
            have hvY := (Finset.mem_inter.mp hv).1
            have hvC := (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp hv).2
            have hvS : v ∈ (S : Set ℕ) := hCD_S ▸ ⟨hvC, hYD (Finset.mem_coe.mpr hvY)⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hYZ hvY, (Finset.mem_inter.mp hv).2⟩,
              Finset.mem_coe.mp hvS⟩
          have hadd := Finset.card_sdiff_add_card_inter Y Cf
          have hc1 := Finset.card_le_card h1
          have hc2 := Finset.card_le_card h2
          omega
        have hZ_split := Finset.card_sdiff_add_card_inter Zf Cf
        have hun_add := Finset.card_union_add_card_inter (Zf ∩ Cf) S
        omega
      -- By freeness of `Z`, neither `(A ∪ C, D)` nor `(A ∪ D, C)` belongs to `𝒯`, so both reverses do!
      have hnot1 : (A ∪ C, D) ∉ 𝒯 := fun hmem => by
        have := hfree.2.2 hmem (fun v hv => Or.inl hv.1)
        omega
      have hnot2 : (A ∪ D, C) ∉ 𝒯 := fun hmem => by
        have := hfree.2.2 hmem (fun v hv => Or.inl hv.1)
        omega
      have hD_mem : (D, A ∪ C) ∈ 𝒯 := (h𝒯.axiom1 hsep1 (by omega)).resolve_left hnot1
      have hC_mem : (C, A ∪ D) ∈ 𝒯 := (h𝒯.axiom1 hsep2 (by omega)).resolve_left hnot2
      -- Contradicts Tangle Axiom (ii) since `A ∪ C ∪ D = A ∪ B = H`!
      exact h𝒯.axiom2 hAB hC_mem hD_mem (by rw [GM10.union_assoc, hCD.union_eq, hsepAB.union_eq])
    exact hlink_in.toHasDisjointPaths

/-! ## Edge-moving and neighbor-existence helpers for `4.3` -/

/-- Moving a single edge `e ∈ B.edgeSet` whose ends lie in `V(A ∩ B)` from `B` to `A` preserves
`(A, B) ∈ 𝒯` whenever `3 ≤ θ`. -/
private lemma move_single_inter_edge {G : Graph} (hG : G.IsValid)
    {θ : ℕ} (hθ : 3 ≤ θ)
    {𝒯 : Set (GraphMinor.Hypergraph ℕ (Fin G.m) × GraphMinor.Hypergraph ℕ (Fin G.m))}
    (h𝒯 : GM10.IsTangle (toHypergraph G hG) θ 𝒯)
    {A B : GraphMinor.Hypergraph ℕ (Fin G.m)} (hAB : (A, B) ∈ 𝒯)
    {e : Fin G.m} (heB : e ∈ B.edgeSet)
    (hends : (toHypergraph G hG).ends e ⊆ (A ∩ B).vertexSet) :
    let A' := A ∪ edgeHypergraph (toHypergraph G hG) e
    let B' := deleteSingleEdge B e
    (A', B') ∈ 𝒯 ∧ A'.vertexSet = A.vertexSet ∧ B'.vertexSet = B.vertexSet ∧
      B'.edgeSet = B.edgeSet \ {e} := by
  let H := toHypergraph G hG
  have hsepAB := h𝒯.isSeparation hAB
  have heH : e ∈ H.edgeSet := hsepAB.right_le.edgeSet_subset heB
  let Ke := edgeHypergraph H e
  let A' := A ∪ Ke
  let B' := deleteSingleEdge B e
  have hKe_le : Ke ≤ H := ⟨fun _ h => H.vertex_mem_of_inc h, fun _ h => h ▸ heH,
    fun j hj => by
      have hje : j = e := hj
      subst hje; ext v; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩⟩
  have hB'_le_B : B' ≤ B := ⟨Set.Subset.refl _, Set.sdiff_subset,
    fun j hj => by ext v; exact ⟨fun h => ⟨hj.2, h⟩, fun h => h.2⟩⟩
  have hA'_V : A'.vertexSet = A.vertexSet :=
    Set.union_eq_left.mpr (hends.trans Set.inter_subset_left)
  have hB'_V : B'.vertexSet = B.vertexSet := rfl
  have hsep' : H.IsSeparation A' B' := by
    refine ⟨GM10.union_le hsepAB.left_le hKe_le, hB'_le_B.trans hsepAB.right_le, ?_, ?_⟩
    · refine Hypergraph.ext (Set.ext fun x => ?_) (Set.ext fun j => ?_)
        (funext fun j => funext fun v => propext ?_)
      · change x ∈ A'.vertexSet ∨ x ∈ B'.vertexSet ↔ x ∈ H.vertexSet
        have hun : A'.vertexSet ∪ B'.vertexSet = H.vertexSet := by
          rw [hA'_V, hB'_V]; exact congrArg Hypergraph.vertexSet hsepAB.union_eq
        exact Set.ext_iff.mp hun x
      · change (j ∈ A.edgeSet ∨ j = e) ∨ (j ∈ B.edgeSet ∧ j ≠ e) ↔ j ∈ H.edgeSet
        have hun : j ∈ A.edgeSet ∨ j ∈ B.edgeSet ↔ j ∈ H.edgeSet :=
          Set.ext_iff.mp (congrArg Hypergraph.edgeSet hsepAB.union_eq) j
        constructor
        · rintro ((h | rfl) | ⟨h, _⟩); exact hun.mp (Or.inl h); exact heH; exact hun.mp (Or.inr h)
        · intro hj; by_cases hje : j = e
          · exact Or.inl (Or.inr hje)
          · rcases hun.mpr hj with h | h; exact Or.inl (Or.inl h); exact Or.inr ⟨h, hje⟩
      · change (A.Inc j v ∨ (j = e ∧ H.Inc e v)) ∨ (j ≠ e ∧ B.Inc j v) ↔ H.Inc j v
        have hun : A.Inc j v ∨ B.Inc j v ↔ H.Inc j v := by
          have hiff : (A ∪ B).Inc j v ↔ H.Inc j v := by rw [hsepAB.union_eq]
          exact hiff
        constructor
        · rintro ((h | ⟨rfl, h⟩) | ⟨_, h⟩); exact hun.mp (Or.inl h); exact h; exact hun.mp (Or.inr h)
        · intro hjv; by_cases hje : j = e
          · subst hje; exact Or.inl (Or.inr ⟨rfl, hjv⟩)
          · rcases hun.mpr hjv with h | h; exact Or.inl (Or.inl h); exact Or.inr ⟨hje, h⟩
    · ext j
      simp only [Set.mem_empty_iff_false, iff_false]
      change ¬ ((j ∈ A.edgeSet ∨ j = e) ∧ (j ∈ B.edgeSet ∧ j ≠ e))
      rintro ⟨hjA | hje, hjB, hjne⟩
      · have : j ∈ (A ∩ B).edgeSet := ⟨hjA, hjB⟩
        rw [hsepAB.edgeSet_inter_eq] at this; exact this
      · exact hjne hje
  have hord' : separationOrder A' B' = separationOrder A B := by
    simp only [separationOrder, Hypergraph.inter_vertexSet, hA'_V, hB'_V]
  have hKe_mem : (Ke, deleteSingleEdge H e) ∈ 𝒯 := by
    have hsepKe : H.IsSeparation Ke (deleteSingleEdge H e) := by
      refine ⟨hKe_le, ⟨Set.Subset.refl _, Set.sdiff_subset,
        fun j hj => by ext v; exact ⟨fun h => ⟨hj.2, h⟩, fun h => h.2⟩⟩, ?_, ?_⟩
      · refine Hypergraph.ext (Set.ext fun x => ?_) (Set.ext fun j => ?_)
          (funext fun j => funext fun v => propext ?_)
        · change x ∈ H.ends e ∨ x ∈ H.vertexSet ↔ x ∈ H.vertexSet
          exact ⟨fun h => by rcases h with h | h; exact H.vertex_mem_of_inc h; exact h, Or.inr⟩
        · change j = e ∨ (j ∈ H.edgeSet ∧ j ≠ e) ↔ j ∈ H.edgeSet
          constructor
          · rintro (rfl | ⟨h, _⟩); exact heH; exact h
          · intro hj; by_cases hje : j = e; exact Or.inl hje; exact Or.inr ⟨hj, hje⟩
        · change (j = e ∧ H.Inc e v) ∨ (j ≠ e ∧ H.Inc j v) ↔ H.Inc j v
          constructor
          · rintro (⟨rfl, h⟩ | ⟨_, h⟩) <;> exact h
          · intro h; by_cases hje : j = e; exact Or.inl ⟨hje, hje ▸ h⟩; exact Or.inr ⟨hje, h⟩
      · ext j
        simp only [Set.mem_empty_iff_false, iff_false]
        change ¬ (j = e ∧ (j ∈ H.edgeSet ∧ j ≠ e))
        rintro ⟨hje, _, hjne⟩; exact hjne hje
    have hordKe : separationOrder Ke (deleteSingleEdge H e) < θ := by
      have hV : (Ke ∩ deleteSingleEdge H e).vertexSet = H.ends e :=
        Set.inter_eq_left.mpr fun _ h => H.vertex_mem_of_inc h
      rw [separationOrder, hV, toHypergraph_ends_ncard hG heH]; omega
    exact (h𝒯.axiom1 hsepKe hordKe).resolve_right fun hrev => h𝒯.axiom3 hrev rfl
  have hA'B'_mem : (A', B') ∈ 𝒯 := by
    refine (h𝒯.axiom1 hsep' (hord'.symm ▸ h𝒯.order_lt hAB)).resolve_right fun hrev => ?_
    refine h𝒯.axiom2 hAB hrev hKe_mem ?_
    refine Hypergraph.ext (Set.ext fun x => ?_) (Set.ext fun j => ?_)
      (funext fun j => funext fun v => propext ?_)
    · change (x ∈ A.vertexSet ∨ x ∈ B'.vertexSet) ∨ x ∈ H.ends e ↔ x ∈ H.vertexSet
      have hun := Set.ext_iff.mp (congrArg Hypergraph.vertexSet hsepAB.union_eq) x
      rw [hB'_V]
      exact ⟨fun h => by rcases h with (h | h) | h; exact hun.mp (Or.inl h); exact hun.mp (Or.inr h); exact H.vertex_mem_of_inc h,
        fun h => Or.inl (hun.mpr h)⟩
    · change (j ∈ A.edgeSet ∨ (j ∈ B.edgeSet ∧ j ≠ e)) ∨ j = e ↔ j ∈ H.edgeSet
      have hun : j ∈ A.edgeSet ∨ j ∈ B.edgeSet ↔ j ∈ H.edgeSet :=
        Set.ext_iff.mp (congrArg Hypergraph.edgeSet hsepAB.union_eq) j
      constructor
      · rintro ((h | ⟨h, _⟩) | rfl); exact hun.mp (Or.inl h); exact hun.mp (Or.inr h); exact heH
      · intro hj; by_cases hje : j = e
        · exact Or.inr hje
        · rcases hun.mpr hj with h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr ⟨h, hje⟩)
    · change (A.Inc j v ∨ (j ≠ e ∧ B.Inc j v)) ∨ (j = e ∧ H.Inc e v) ↔ H.Inc j v
      have hun : A.Inc j v ∨ B.Inc j v ↔ H.Inc j v := by
        have hiff : (A ∪ B).Inc j v ↔ H.Inc j v := by rw [hsepAB.union_eq]
        exact hiff
      constructor
      · rintro ((h | ⟨_, h⟩) | ⟨rfl, h⟩); exact hun.mp (Or.inl h); exact hun.mp (Or.inr h); exact h
      · intro hjv; by_cases hje : j = e
        · subst hje; exact Or.inr ⟨rfl, hjv⟩
        · rcases hun.mpr hjv with h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr ⟨hje, h⟩)
  exact ⟨hA'B'_mem, hA'_V, hB'_V, rfl⟩

/-- Move ALL edges of `B` with both endpoints in `V(A ∩ B)` from `B` into `A` (for `3 ≤ θ`). -/
private lemma move_all_inter_edges {G : Graph} (hG : G.IsValid)
    {θ : ℕ} (hθ : 3 ≤ θ)
    {𝒯 : Set (GraphMinor.Hypergraph ℕ (Fin G.m) × GraphMinor.Hypergraph ℕ (Fin G.m))}
    (h𝒯 : GM10.IsTangle (toHypergraph G hG) θ 𝒯)
    {A B : GraphMinor.Hypergraph ℕ (Fin G.m)} (hAB : (A, B) ∈ 𝒯) :
    ∃ A' B' : GraphMinor.Hypergraph ℕ (Fin G.m), (A', B') ∈ 𝒯 ∧
      A'.vertexSet = A.vertexSet ∧ B'.vertexSet = B.vertexSet ∧
      ∀ e ∈ B'.edgeSet, ¬ ((toHypergraph G hG).ends e ⊆ (A' ∩ B').vertexSet) := by
  classical
  suffices hind : ∀ (n : ℕ) (A B : GraphMinor.Hypergraph ℕ (Fin G.m)), (A, B) ∈ 𝒯 →
      B.edgeSet.ncard ≤ n →
      ∃ A' B' : GraphMinor.Hypergraph ℕ (Fin G.m), (A', B') ∈ 𝒯 ∧
        A'.vertexSet = A.vertexSet ∧ B'.vertexSet = B.vertexSet ∧
        ∀ e ∈ B'.edgeSet, ¬ ((toHypergraph G hG).ends e ⊆ (A' ∩ B').vertexSet) from
    hind B.edgeSet.ncard A B hAB le_rfl
  intro n
  induction n with
  | zero =>
    intro A B hAB h0
    refine ⟨A, B, hAB, rfl, rfl, fun e heB _ => ?_⟩
    have hpos : 0 < B.edgeSet.ncard := (Set.ncard_pos B.edgeSet_finite).mpr ⟨e, heB⟩
    omega
  | succ n ih =>
    intro A B hAB hle
    by_cases hex : ∃ e ∈ B.edgeSet, (toHypergraph G hG).ends e ⊆ (A ∩ B).vertexSet
    · rcases hex with ⟨e, heB, hends⟩
      obtain ⟨hAB1, hAV1, hBV1, hBE1⟩ := move_single_inter_edge hG hθ h𝒯 hAB heB hends
      have hcard1 : (deleteSingleEdge B e).edgeSet.ncard ≤ n := by
        have : (deleteSingleEdge B e).edgeSet.ncard + 1 = B.edgeSet.ncard := by
          rw [hBE1]; exact Set.ncard_sdiff_singleton_add_one heB B.edgeSet_finite
        omega
      obtain ⟨A', B', hAB', hAV', hBV', hno'⟩ := ih _ _ hAB1 hcard1
      exact ⟨A', B', hAB', hAV'.trans hAV1, hBV'.trans hBV1, hno'⟩
    · push Not at hex
      exact ⟨A, B, hAB, rfl, rfl, hex⟩

/-- If `(A, B) ∈ 𝒯`, `Z = V(A ∩ B)` is free, and `B` has no edge with both ends in `Z`, then
every `u ∈ Z` has a neighbor `v ∈ V(B) \ Z` via an edge of `B`. -/
private lemma exists_right_neighbor_of_free {G : Graph} (hG : G.IsValid)
    {θ : ℕ} {𝒯 : Set (GraphMinor.Hypergraph ℕ (Fin G.m) × GraphMinor.Hypergraph ℕ (Fin G.m))}
    (h𝒯 : GM10.IsTangle (toHypergraph G hG) θ 𝒯)
    {A B : GraphMinor.Hypergraph ℕ (Fin G.m)} (hAB : (A, B) ∈ 𝒯)
    (hfree : GM10.IsFreeSet (toHypergraph G hG) 𝒯 θ (A ∩ B).vertexSet)
    (hno_Z : ∀ e ∈ B.edgeSet, ¬ ((toHypergraph G hG).ends e ⊆ (A ∩ B).vertexSet))
    {u : ℕ} (hu : u ∈ (A ∩ B).vertexSet) :
    ∃ (e : Fin G.m) (v : ℕ), e ∈ B.edgeSet ∧ B.Inc e u ∧ B.Inc e v ∧ v ∈ B.vertexSet ∧ v ∉ A.vertexSet := by
  classical
  let H := toHypergraph G hG
  have hsepAB := h𝒯.isSeparation hAB
  -- Suppose `u` has no incident edge in `B`: then `(A, B \ {u})` is a separation of order `|Z| - 1`!
  have hinc_ex : ∃ e ∈ B.edgeSet, B.Inc e u := by
    by_contra hno; push Not at hno
    let B' := B.deleteVertices {u}
    have hsep' : H.IsSeparation A B' := by
      refine ⟨hsepAB.left_le, (deleteVertices_le B {u}).trans hsepAB.right_le, ?_, ?_⟩
      · refine Hypergraph.ext (Set.ext fun x => ?_) (Set.ext fun j => ?_)
          (funext fun j => funext fun v => propext ?_)
        · change x ∈ A.vertexSet ∨ (x ∈ B.vertexSet ∧ x ∉ ({u} : Set ℕ)) ↔ x ∈ H.vertexSet
          have hun := Set.ext_iff.mp (congrArg Hypergraph.vertexSet hsepAB.union_eq) x
          simp only [Set.mem_singleton_iff] at hun ⊢
          constructor
          · rintro (h | ⟨h, _⟩); exact hun.mp (Or.inl h); exact hun.mp (Or.inr h)
          · intro hw; by_cases hwu : x = u
            · exact Or.inl (hwu ▸ hu.1)
            · rcases hun.mpr hw with h | h; exact Or.inl h; exact Or.inr ⟨h, hwu⟩
        · change j ∈ A.edgeSet ∨ (j ∈ B.edgeSet ∧ ∀ w ∈ ({u} : Set ℕ), ¬ B.Inc j w) ↔ j ∈ H.edgeSet
          have hun := Set.ext_iff.mp (congrArg Hypergraph.edgeSet hsepAB.union_eq) j
          constructor
          · rintro (h | ⟨h, _⟩); exact hun.mp (Or.inl h); exact hun.mp (Or.inr h)
          · intro hj; rcases hun.mpr hj with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h, fun w hw => (Set.mem_singleton_iff.mp hw) ▸ hno j h⟩
        · change A.Inc j v ∨ (B.Inc j v ∧ ∀ w ∈ ({u} : Set ℕ), ¬ B.Inc j w) ↔ H.Inc j v
          have hun : A.Inc j v ∨ B.Inc j v ↔ H.Inc j v := by
            have hiff : (A ∪ B).Inc j v ↔ H.Inc j v := by rw [hsepAB.union_eq]
            exact hiff
          constructor
          · rintro (h | ⟨h, _⟩); exact hun.mp (Or.inl h); exact hun.mp (Or.inr h)
          · intro hjv; rcases hun.mpr hjv with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h, fun w hw => (Set.mem_singleton_iff.mp hw) ▸ hno j (B.edge_mem_of_inc h)⟩
      · ext j
        simp only [Set.mem_empty_iff_false, iff_false]
        change ¬ (j ∈ A.edgeSet ∧ (j ∈ B.edgeSet ∧ ∀ w ∈ ({u} : Set ℕ), ¬ B.Inc j w))
        rintro ⟨hjA, hjB, _⟩
        have : j ∈ (A ∩ B).edgeSet := ⟨hjA, hjB⟩
        rw [hsepAB.edgeSet_inter_eq] at this; exact this
    have hord_lt : separationOrder A B' < (A ∩ B).vertexSet.ncard := by
      have hV : (A ∩ B').vertexSet = (A ∩ B).vertexSet \ {u} := by
        ext w; simp [B', deleteVertices, and_assoc]
      rw [separationOrder, hV]
      have := Set.ncard_sdiff_singleton_add_one hu (A ∩ B).vertexSet_finite
      omega
    have hnot : (A, B') ∉ 𝒯 := fun hmem => by
      have := hfree.2.2 hmem Set.inter_subset_left; omega
    have hrev : (B', A) ∈ 𝒯 := (h𝒯.axiom1 hsep' (hord_lt.trans (h𝒯.order_lt hAB))).resolve_left hnot
    exact h𝒯.axiom2 hAB hrev hAB (by
      rw [hsep'.union_eq]
      refine Hypergraph.ext (Set.ext fun x => ?_) (Set.ext fun j => ?_)
        (funext fun j => funext fun v => propext ?_)
      · change x ∈ H.vertexSet ∨ x ∈ A.vertexSet ↔ x ∈ H.vertexSet
        exact ⟨fun h => by rcases h with h | h; exact h; exact hsepAB.left_le.vertexSet_subset h, Or.inl⟩
      · change j ∈ H.edgeSet ∨ j ∈ A.edgeSet ↔ j ∈ H.edgeSet
        exact ⟨fun h => by rcases h with h | h; exact h; exact hsepAB.left_le.edgeSet_subset h, Or.inl⟩
      · change H.Inc j v ∨ A.Inc j v ↔ H.Inc j v
        exact ⟨fun h => by rcases h with h | h; exact h; exact GM10.inc_of_le hsepAB.left_le h, Or.inl⟩)
  obtain ⟨e, heB, heu⟩ := hinc_ex
  have hnot_sub := hno_Z e heB
  rw [Set.not_subset] at hnot_sub
  obtain ⟨v, hv_end, hv_notZ⟩ := hnot_sub
  have hv_incB : B.Inc e v := inc_of_mem_edgeSet hsepAB.right_le heB hv_end
  have hvB : v ∈ B.vertexSet := B.vertex_mem_of_inc hv_incB
  have hv_notA : v ∉ A.vertexSet := fun hvA => hv_notZ ⟨hvA, hvB⟩
  exact ⟨e, v, heB, heu, hv_incB, hvB, hv_notA⟩

/-! ## Tree leaf-pruning helper -/

/-- Every finite tree on `w + 1 ≥ 2` vertices has a leaf `ℓ < w + 1` with a unique neighbor `p < w + 1`. -/
private lemma exists_leaf_of_graph_tree {T : Graph}
    (hTn : 2 ≤ T.n) (hT_tree : (T.adj.induce {v : ℕ | v < T.n}).IsTree) :
    ∃ (ℓ p : ℕ), ℓ < T.n ∧ p < T.n ∧ ℓ ≠ p ∧ T.adj.Adj ℓ p ∧
      ∀ q < T.n, T.adj.Adj ℓ q → q = p := by
  classical
  let K : SimpleGraph (Fin T.n) :=
    { Adj := fun x y => T.adj.Adj x.1 y.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  let iso : (T.adj.induce {v : ℕ | v < T.n}) ≃g K :=
    { toEquiv :=
        { toFun := fun x => ⟨x.1, x.2⟩
          invFun := fun x => ⟨x.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  have hK_tree : K.IsTree := by
    refine ⟨{ preconnected := fun a b => ?_, nonempty := ⟨⟨0, by omega⟩⟩ }, fun a c hc => ?_⟩
    · obtain ⟨w⟩ := hT_tree.connected.preconnected (iso.symm a) (iso.symm b)
      exact ⟨w.map iso.toHom⟩
    · exact hT_tree.isAcyclic (c.map iso.symm.toHom) (hc.map iso.symm.injective)
  have : Nontrivial (Fin T.n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hsum := K.sum_degrees_eq_twice_card_edges
  have hedges := hK_tree.card_edgeFinset
  have hpos_deg : ∀ x : Fin T.n, 1 ≤ K.degree x := by
    intro x
    obtain ⟨y, hxy⟩ : ∃ y : Fin T.n, y ≠ x := exists_ne x
    obtain ⟨p⟩ := hK_tree.connected.preconnected x y
    cases p with
    | nil => exact absurd rfl hxy.symm
    | @cons _ z _ hxz _ =>
      exact Finset.card_pos.mpr ⟨z, (K.mem_neighborFinset x z).mpr hxz⟩
  have hex_deg1 : ∃ x : Fin T.n, K.degree x = 1 := by
    by_contra hall; push Not at hall
    have hge2 : ∀ x : Fin T.n, 2 ≤ K.degree x := fun x => by
      have := hpos_deg x; have := hall x; omega
    have hsum_ge : 2 * T.n ≤ ∑ x : Fin T.n, K.degree x := by
      calc 2 * T.n = ∑ _x : Fin T.n, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ x : Fin T.n, K.degree x := Finset.sum_le_sum fun x _ => hge2 x
    have hc : Fintype.card (Fin T.n) = T.n := Fintype.card_fin T.n
    rw [hc] at hedges
    omega
  obtain ⟨ℓ, hℓ_deg⟩ := hex_deg1
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hℓ_deg
  have hp_adj : K.Adj ℓ p := (K.mem_neighborFinset ℓ p).mp (hp_eq ▸ Finset.mem_singleton_self p)
  refine ⟨ℓ.1, p.1, ℓ.2, p.2, fun h => hp_adj.ne (Fin.ext h), hp_adj, fun q hq hadj => ?_⟩
  have hmem : (⟨q, hq⟩ : Fin T.n) ∈ K.neighborFinset ℓ := (K.mem_neighborFinset ℓ ⟨q, hq⟩).mpr hadj
  rw [hp_eq, Finset.mem_singleton] at hmem
  exact congrArg Fin.val hmem

private lemma skeleton_mono {α β : Type*} {H₁ H₂ : GraphMinor.Hypergraph α β}
    (h : H₁ ≤ H₂) {u v : α} (hadj : H₁.skeleton.Adj u v) : H₂.skeleton.Adj u v :=
  ⟨hadj.1, hadj.2.choose, GM10.inc_of_le h hadj.2.choose_spec.1, GM10.inc_of_le h hadj.2.choose_spec.2⟩

/-- Re-index a simple graph `T` on `w + 1` vertices after deleting vertex `ℓ < w + 1` into a valid
simple graph `T'` on `w` vertices (`x ↦ if x < ℓ then x else x + 1`). -/
private def deleteVertexGraph (T : Graph) (ℓ : ℕ) : Graph where
  n := T.n - 1
  edges :=
    let dec : ℕ → ℕ := fun x => if x < ℓ then x else x - 1
    (T.edges.filter fun e => e.1 != ℓ && e.2 != ℓ).map fun e => (dec e.1, dec e.2)

/-! ## Core tangle-tree left-containment induction (`ls15_4_3_tangle`) -/

/-- Inductive core of `[LeafSeymour15, 4.3]` via a tangle `𝒯` of order `θ ≥ T.n + 1`. -/
public theorem ls15_4_3_tangle {G : Graph} (hG : G.IsValid)
    {θ : ℕ} {𝒯 : Set (GraphMinor.Hypergraph ℕ (Fin G.m) × GraphMinor.Hypergraph ℕ (Fin G.m))}
    (h𝒯 : GM10.IsTangle (toHypergraph G hG) θ 𝒯) :
    ∀ (w : ℕ) (T : Graph), 1 ≤ w → T.n = w → w + 1 ≤ θ →
      T.IsSimple → (T.adj.induce {v : ℕ | v < T.n}).IsTree →
      ∃ A B : GraphMinor.Hypergraph ℕ (Fin G.m),
        (A, B) ∈ 𝒯 ∧
        separationOrder A B = w ∧
        GM10.IsFreeSet (toHypergraph G hG) 𝒯 θ (A ∩ B).vertexSet ∧
        G.LeftContains A.vertexSet_finite.toFinset B.vertexSet_finite.toFinset T := by
  classical
  let H := toHypergraph G hG
  intro w
  induction w with
  | zero => intro _ hw; omega
  | succ w ih =>
    intro T _ hTn hwθ hT_simp hT_tree
    rcases eq_or_lt_of_le (Nat.zero_le w) with rfl | hw_pos
    · -- Base case `T.n = 1`: pick any free singleton `{v}` via `RST94.exists_free_superset`!
      have hempty : GM10.IsFreeSet H 𝒯 θ ∅ := GM10.isFreeSet_empty H 𝒯 θ
      obtain ⟨Z, _, hZcard, hZfree⟩ := RST94.exists_free_superset h𝒯 hempty (n := 1) (by simp) (by omega)
      obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp hZcard
      have hvH : v ∈ H.vertexSet := hZfree.1 (Set.mem_singleton v)
      have hv_lt : v < G.n := Finset.mem_range.mp (Finset.mem_coe.mp hvH)
      let A : GraphMinor.Hypergraph ℕ (Fin G.m) := vertexHypergraph v
      let B : GraphMinor.Hypergraph ℕ (Fin G.m) := H
      have hsep : H.IsSeparation A B := by
        refine ⟨⟨Set.singleton_subset_iff.mpr hvH, Set.empty_subset _, fun _ h => h.elim⟩,
          le_refl _, ?_, by ext j; simp [A, vertexHypergraph]⟩
        refine Hypergraph.ext (Set.ext fun x => ?_) (Set.ext fun j => ?_)
          (funext fun j => funext fun x => propext ?_)
        · change x ∈ ({v} ∪ H.vertexSet : Set ℕ) ↔ x ∈ H.vertexSet
          rw [Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr hvH)]
        · change j ∈ (∅ : Set (Fin G.m)) ∨ j ∈ H.edgeSet ↔ j ∈ H.edgeSet; simp
        · change False ∨ H.Inc j x ↔ H.Inc j x; simp
      have hAB_V : (A ∩ B).vertexSet = {v} :=
        Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hvH)
      have hord : separationOrder A B = 1 := by
        rw [separationOrder, hAB_V, Set.ncard_singleton]
      have hAB_mem : (A, B) ∈ 𝒯 :=
        (h𝒯.axiom1 hsep (by omega)).resolve_right fun hrev => h𝒯.axiom3 hrev rfl
      refine ⟨A, B, hAB_mem, hord, hAB_V ▸ hZfree, ?_⟩
      -- Verify `G.LeftContains {v} (Finset.range G.n) T`.
      have hAf : A.vertexSet_finite.toFinset = {v} := by ext x; simp [A, vertexHypergraph]
      have hBf : B.vertexSet_finite.toFinset = Finset.range G.n := by ext x; simp [B, H, toHypergraph]
      have hABf : A.vertexSet_finite.toFinset ∩ B.vertexSet_finite.toFinset = {v} := by
        rw [hAf, hBf, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hv_lt))]
      refine ⟨hypergraph_sep_to_graph_sep hG hsep, by rw [hABf, Finset.card_singleton, hTn], ?_⟩
      obtain ⟨M, hM, hMb⟩ := exists_minorModel_of_branches (G := G) hT_simp.1 (fun _ => [v])
        (fun _ x hx => by simp at hx; exact hx ▸ hv_lt)
        (fun _ => by
          refine { nonempty := ⟨⟨v, by simp⟩⟩, preconnected := ?_ }
          rintro ⟨a, ha⟩ ⟨b, hb⟩; simp at ha hb; subst ha; subst hb; exact SimpleGraph.Reachable.refl _)
        (fun x y hne => absurd (Fin.ext (by have := x.2; have := y.2; omega)) hne)
        (fun j => by
          have he := hT_simp.1 (T.edge j) (List.getElem_mem j.2)
          have hll := hT_simp.2.1 (T.edge j) (List.getElem_mem j.2)
          omega)
      refine ⟨M, hM, ?_, ?_⟩
      · intro x hx u hu
        have hu' : u ∈ ([v] : List ℕ) := by
          have h1 := hMb ⟨x, hx⟩
          rw [h1] at hu; exact hu
        simp at hu'; rw [hu', hAf]; exact Finset.mem_singleton_self v
      · intro x hx
        refine ⟨v, ⟨?_, by rw [hABf]; exact Finset.mem_singleton_self v⟩, fun z hz => ?_⟩
        · have h1 := hMb ⟨x, hx⟩
          rw [h1]; simp
        · rw [hABf] at hz; exact Finset.mem_singleton.mp hz.2
    · -- Induction step `T.n = w + 1 ≥ 2`: `3 ≤ θ`!
      have hθ3 : 3 ≤ θ := by omega
      -- Prune a leaf `ℓ` of `T` with unique neighbor `p`.
      obtain ⟨ℓ, p, hℓ_lt, hp_lt, hℓp_ne, hℓp_adj, hℓ_uniq⟩ :=
        exists_leaf_of_graph_tree (by omega) hT_tree
      -- Define embedding `inc : Fin w → ℕ` skipping `ℓ`, and `dec : ℕ → ℕ` inverse on `{v < T.n | v ≠ ℓ}`.
      let inc : ℕ → ℕ := fun x => if x < ℓ then x else x + 1
      let dec : ℕ → ℕ := fun x => if x < ℓ then x else x - 1
      have hinc_lt : ∀ x < w, inc x < T.n := fun x hx => by dsimp [inc]; split_ifs <;> omega
      have hinc_ne : ∀ x, inc x ≠ ℓ := fun x => by dsimp [inc]; split_ifs <;> omega
      have hdec_lt : ∀ x < T.n, x ≠ ℓ → dec x < w := fun x hx hne => by dsimp [dec]; split_ifs <;> omega
      have hdec_inc : ∀ x, dec (inc x) = x := fun x => by dsimp [inc, dec]; split_ifs <;> omega
      have hinc_dec : ∀ x, x ≠ ℓ → inc (dec x) = x := fun x hne => by dsimp [inc, dec]; split_ifs <;> omega
      have hinc_inj : Function.Injective inc := fun x y h => by
        have := congrArg dec h; rwa [hdec_inc, hdec_inc] at this
      let T' := deleteVertexGraph T ℓ
      have hT'n : T'.n = w := by simp [T', deleteVertexGraph, hTn]
      have hT'_adj_iff : ∀ a b, T'.adj.Adj a b ↔
          a < w ∧ b < w ∧ T.adj.Adj (inc a) (inc b) := by
        intro a b
        constructor
        · rintro ⟨hne, e, he, hdir⟩
          rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
          have he₀T : e₀ ∈ T.edges := List.mem_of_mem_filter he₀
          have hneℓ := List.of_mem_filter he₀
          simp only [Bool.and_eq_true, bne_iff_ne] at hneℓ
          have he₀v := hT_simp.1 e₀ he₀T
          have h1 : dec e₀.1 < w := hdec_lt e₀.1 he₀v.1 hneℓ.1
          have h2 : dec e₀.2 < w := hdec_lt e₀.2 he₀v.2 hneℓ.2
          have hne0 : e₀.1 ≠ e₀.2 := hT_simp.2.1 e₀ he₀T
          rcases hdir with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · subst ha; subst hb
            refine ⟨h1, h2, ?_⟩
            rw [hinc_dec e₀.1 hneℓ.1, hinc_dec e₀.2 hneℓ.2]
            exact ⟨hne0, e₀, he₀T, Or.inl ⟨rfl, rfl⟩⟩
          · subst ha; subst hb
            refine ⟨h2, h1, ?_⟩
            rw [hinc_dec e₀.1 hneℓ.1, hinc_dec e₀.2 hneℓ.2]
            exact ⟨hne0.symm, e₀, he₀T, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨ha, hb, ⟨hne, e₀, he₀, hdir⟩⟩
          have hne_ab : a ≠ b := fun h => hne (congrArg inc h)
          have hneℓ : e₀.1 ≠ ℓ ∧ e₀.2 ≠ ℓ := by
            rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1 ▸ hinc_ne a, h2 ▸ hinc_ne b⟩
            · exact ⟨h1 ▸ hinc_ne b, h2 ▸ hinc_ne a⟩
          refine ⟨hne_ab, (dec e₀.1, dec e₀.2),
            List.mem_map.mpr ⟨e₀, List.mem_filter.mpr ⟨he₀, by simp [hneℓ.1, hneℓ.2]⟩, rfl⟩, ?_⟩
          rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by rw [h1, hdec_inc], by rw [h2, hdec_inc]⟩
          · exact Or.inr ⟨by rw [h1, hdec_inc], by rw [h2, hdec_inc]⟩
      have hT'_simp : T'.IsSimple := by
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
          have he₀T := List.mem_of_mem_filter he₀
          have hneℓ := List.of_mem_filter he₀
          simp only [Bool.and_eq_true, bne_iff_ne] at hneℓ
          have hv := hT_simp.1 e₀ he₀T
          exact ⟨by rw [hT'n]; exact hdec_lt e₀.1 hv.1 hneℓ.1,
            by rw [hT'n]; exact hdec_lt e₀.2 hv.2 hneℓ.2⟩
        · intro e he
          rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
          have he₀T := List.mem_of_mem_filter he₀
          have hneℓ := List.of_mem_filter he₀
          simp only [Bool.and_eq_true, bne_iff_ne] at hneℓ
          intro heq
          have := congrArg inc heq
          rw [hinc_dec e₀.1 hneℓ.1, hinc_dec e₀.2 hneℓ.2] at this
          exact hT_simp.2.1 e₀ he₀T this
        · have hnd_f : (T.edges.filter fun e => e.1 != ℓ && e.2 != ℓ).Nodup := by
            have hnd_T : T.edges.Nodup := List.Nodup.of_map (fun e => s(e.1, e.2)) hT_simp.2.2
            exact hnd_T.filter _
          dsimp only [T', deleteVertexGraph]
          rw [List.map_map]
          refine (List.nodup_map_iff_inj_on hnd_f).mpr fun e₁ he₁ e₂ he₂ hs => ?_
          have h1 := List.of_mem_filter he₁; simp only [Bool.and_eq_true, bne_iff_ne] at h1
          have h2 := List.of_mem_filter he₂; simp only [Bool.and_eq_true, bne_iff_ne] at h2
          have hs' : s(e₁.1, e₁.2) = s(e₂.1, e₂.2) := by
            dsimp only [Function.comp_apply] at hs
            rw [Sym2.eq_iff] at hs ⊢
            rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inl ⟨by have := congrArg inc ha; rwa [hinc_dec _ h1.1, hinc_dec _ h2.1] at this,
                by have := congrArg inc hb; rwa [hinc_dec _ h1.2, hinc_dec _ h2.2] at this⟩
            · exact Or.inr ⟨by have := congrArg inc ha; rwa [hinc_dec _ h1.1, hinc_dec _ h2.2] at this,
                by have := congrArg inc hb; rwa [hinc_dec _ h1.2, hinc_dec _ h2.1] at this⟩
          exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hT_simp.2.2)).mp hT_simp.2.2
            e₁ (List.mem_of_mem_filter he₁) e₂ (List.mem_of_mem_filter he₂) hs'
      have hT'_tree : (T'.adj.induce {v : ℕ | v < T'.n}).IsTree := by
        let emb : (T'.adj.induce {v : ℕ | v < T'.n}) →g (T.adj.induce {v : ℕ | v < T.n}) :=
          ⟨fun x => ⟨inc x.1, hinc_lt x.1 (hT'n ▸ x.2)⟩, fun {x y} hxy => (hT'_adj_iff x.1 y.1).mp hxy |>.2.2⟩
        have hemb_inj : Function.Injective emb := fun x y h => Subtype.ext (hinc_inj (congrArg Subtype.val h))
        refine ⟨{ preconnected := fun a b => ?_, nonempty := ⟨⟨0, show 0 < T'.n by rw [hT'n]; omega⟩⟩ }, fun a c hc =>
          hT_tree.isAcyclic (c.map emb) (hc.map hemb_inj)⟩
        obtain ⟨q, hq_path, _⟩ := hT_tree.existsUnique_path (emb a) (emb b)
        -- Since `ℓ` is a leaf of `T` and `emb a ≠ ℓ`, `emb b ≠ ℓ`, `ℓ ∉ q.support`!
        have hno_ℓ : ∀ x ∈ q.support, x.1 ≠ ℓ := by
          intro x hx hxℓ
          have hxa : x ≠ emb a := fun h => hinc_ne a.1 (hxℓ ▸ (congrArg Subtype.val h).symm)
          have hxb : x ≠ emb b := fun h => hinc_ne b.1 (hxℓ ▸ (congrArg Subtype.val h).symm)
          -- Split `q` at `x`: both predecessor and successor on `q` are distinct neighbors of `ℓ`!
          let htake := q.takeUntil x hx
          let hdrop := q.dropUntil x hx
          have h1 : ∃ y₁ ∈ htake.support, (T.adj.induce {v : ℕ | v < T.n}).Adj y₁ x ∧ y₁ ≠ x := by
            cases ht : htake.reverse with
            | nil => exact absurd rfl hxa
            | @cons _ y₁ _ hxy₁ _ =>
              refine ⟨y₁, ?_, hxy₁.symm, hxy₁.ne.symm⟩
              have : y₁ ∈ htake.reverse.support := by rw [ht]; simp
              rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          have h2 : ∃ y₂ ∈ hdrop.support.tail, (T.adj.induce {v : ℕ | v < T.n}).Adj x y₂ := by
            cases hd : hdrop with
            | nil => exact absurd rfl hxb
            | @cons _ y₂ _ hxy₂ _ =>
              refine ⟨y₂, ?_, hxy₂⟩
              rw [SimpleGraph.Walk.support_cons, List.tail_cons]; simp
          rcases h1 with ⟨y₁, hy₁, hadj1, _⟩
          rcases h2 with ⟨y₂, hy₂, hadj2⟩
          have hy1_eq : y₁.1 = p := hℓ_uniq y₁.1 y₁.2 (hxℓ ▸ hadj1.symm)
          have hy2_eq : y₂.1 = p := hℓ_uniq y₂.1 y₂.2 (hxℓ ▸ hadj2)
          have hy12 : y₁ = y₂ := Subtype.ext (hy1_eq.trans hy2_eq.symm)
          have hspec := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec q hx)
          rw [SimpleGraph.Walk.support_append] at hspec
          have hnd := hq_path.support_nodup
          rw [← hspec, List.nodup_append] at hnd
          exact hnd.2.2 y₁ hy₁ y₂ hy₂ hy12
        have hlift : ∀ {u v : {z : ℕ // z < T.n}} (r : (T.adj.induce {z : ℕ | z < T.n}).Walk u v)
            (hr : ∀ x ∈ r.support, x.1 ≠ ℓ),
            (T'.adj.induce {z : ℕ | z < T'.n}).Reachable
              ⟨dec u.1, hT'n.symm ▸ hdec_lt u.1 u.2 (hr u r.start_mem_support)⟩
              ⟨dec v.1, hT'n.symm ▸ hdec_lt v.1 v.2 (hr v r.end_mem_support)⟩ := by
          intro u v r hr
          induction r with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u v z huv _ ih =>
            have hstep : (T'.adj.induce {z : ℕ | z < T'.n}).Adj
                ⟨dec u.1, hT'n.symm ▸ hdec_lt u.1 u.2 (hr u (by simp))⟩
                ⟨dec v.1, hT'n.symm ▸ hdec_lt v.1 v.2 (hr v (by simp))⟩ := by
              show T'.adj.Adj (dec u.1) (dec v.1)
              rw [hT'_adj_iff]
              exact ⟨hdec_lt u.1 u.2 (hr u (by simp)), hdec_lt v.1 v.2 (hr v (by simp)), by
                rw [hinc_dec u.1 (hr u (by simp)), hinc_dec v.1 (hr v (by simp))]; exact huv⟩
            exact hstep.reachable.trans (ih fun x hx => hr x (List.mem_cons_of_mem _ hx))
        have hreach := hlift q hno_ℓ
        have ha' : (⟨dec (emb a).1, hT'n.symm ▸ hdec_lt (emb a).1 (emb a).2 (hno_ℓ _ q.start_mem_support)⟩ :
            {z : ℕ // z < T'.n}) = a := Subtype.ext (hdec_inc a.1)
        have hb' : (⟨dec (emb b).1, hT'n.symm ▸ hdec_lt (emb b).1 (emb b).2 (hno_ℓ _ q.end_mem_support)⟩ :
            {z : ℕ // z < T'.n}) = b := Subtype.ext (hdec_inc b.1)
        rwa [ha', hb'] at hreach
      -- Apply IH to `T'`!
      obtain ⟨A₀, B₀, hAB₀_mem, hAB₀_ord, hAB₀_free, hAB₀_left⟩ :=
        ih T' hw_pos hT'n (by omega) hT'_simp hT'_tree
      -- Maximize `A.vertexSet.ncard` among all `(A, B) ∈ 𝒯` of order `w` with free boundary left-containing `T'`!
      let Good (A B : GraphMinor.Hypergraph ℕ (Fin G.m)) : Prop :=
        (A, B) ∈ 𝒯 ∧ separationOrder A B = w ∧
        GM10.IsFreeSet H 𝒯 θ (A ∩ B).vertexSet ∧
        G.LeftContains A.vertexSet_finite.toFinset B.vertexSet_finite.toFinset T'
      have hgood_bd : ∀ A B, Good A B → A.vertexSet.ncard ≤ G.n := by
        intro A B h
        calc A.vertexSet.ncard ≤ H.vertexSet.ncard :=
              Set.ncard_le_ncard (h𝒯.isSeparation h.1).left_le.vertexSet_subset H.vertexSet_finite
          _ = G.n := by
            rw [show H.vertexSet = (Finset.range G.n : Set ℕ) from rfl,
              Set.ncard_coe_finset, Finset.card_range]
      have hmax_ex : ∃ A B, Good A B ∧ ∀ A' B', Good A' B' → A'.vertexSet.ncard ≤ A.vertexSet.ncard := by
        suffices hup : ∀ d A B, Good A B → G.n - A.vertexSet.ncard ≤ d →
            ∃ Am Bm, Good Am Bm ∧ ∀ A' B', Good A' B' → A'.vertexSet.ncard ≤ Am.vertexSet.ncard from
          hup G.n A₀ B₀ ⟨hAB₀_mem, hAB₀_ord, hAB₀_free, hAB₀_left⟩ (Nat.sub_le _ _)
        intro d
        induction d with
        | zero =>
          intro A B h hle
          exact ⟨A, B, h, fun A' B' h' => (hgood_bd A' B' h').trans (by omega)⟩
        | succ d ihd =>
          intro A B h hle
          by_cases hbest : ∀ A' B', Good A' B' → A'.vertexSet.ncard ≤ A.vertexSet.ncard
          · exact ⟨A, B, h, hbest⟩
          · push Not at hbest
            obtain ⟨A', B', h', hlt⟩ := hbest
            exact ihd A' B' h' (by have := hgood_bd A' B' h'; omega)
      obtain ⟨A₁, B₁, hGood₁, hMax₁⟩ := hmax_ex
      -- Move all `B₁`-edges with both ends in `Z` into `A₁` (preserving `V(A₁)`, `V(B₁)`, and `Good`).
      obtain ⟨A, B, hAB_mem, hAV_eq, hBV_eq, hno_Z⟩ := move_all_inter_edges hG hθ3 h𝒯 hGood₁.1
      have hAB_ord : separationOrder A B = w := by
        simpa only [separationOrder, Hypergraph.inter_vertexSet, hAV_eq, hBV_eq] using hGood₁.2.1
      have hAB_free : GM10.IsFreeSet H 𝒯 θ (A ∩ B).vertexSet := by
        have hV : (A ∩ B).vertexSet = (A₁ ∩ B₁).vertexSet := by
          simp only [Hypergraph.inter_vertexSet, hAV_eq, hBV_eq]
        exact hV.symm ▸ hGood₁.2.2.1
      have hAB_left : G.LeftContains A.vertexSet_finite.toFinset B.vertexSet_finite.toFinset T' := by
        have hAf : A.vertexSet_finite.toFinset = A₁.vertexSet_finite.toFinset := by
          ext x; simp only [Set.Finite.mem_toFinset, hAV_eq]
        have hBf : B.vertexSet_finite.toFinset = B₁.vertexSet_finite.toFinset := by
          ext x; simp only [Set.Finite.mem_toFinset, hBV_eq]
        rw [hAf, hBf]; exact hGood₁.2.2.2
      have hMax : ∀ A' B', Good A' B' → A'.vertexSet.ncard ≤ A.vertexSet.ncard := by
        rw [hAV_eq]; exact hMax₁
      -- Extract the `T'` minor model left-contained in `(A, B)` and the boundary vertex `u₀` of parent `p'`.
      rcases hAB_left with ⟨_, _, M', hM'_model, hM'_inA, hM'_uniq⟩
      let p' : ℕ := dec p
      have hp'_lt : p' < T'.n := hT'n.symm ▸ hdec_lt p hp_lt hℓp_ne.symm
      obtain ⟨u₀, ⟨hu₀_bp, hu₀_Zf⟩, _⟩ := hM'_uniq p' hp'_lt
      have hu₀_Z : u₀ ∈ (A ∩ B).vertexSet := by
        have := Finset.mem_inter.mp hu₀_Zf
        exact ⟨(Set.Finite.mem_toFinset _).mp this.1, (Set.Finite.mem_toFinset _).mp this.2⟩
      -- By `exists_right_neighbor_of_free`, `u₀` has at least one neighbor in `V(B) \ V(A)` via `B`!
      let Z := (A ∩ B).vertexSet
      let Nbr : Finset ℕ := B.vertexSet_finite.toFinset.filter fun v =>
        v ∉ A.vertexSet ∧ ∃ e ∈ B.edgeSet, B.Inc e u₀ ∧ B.Inc e v
      have hNbr_ne : Nbr.Nonempty := by
        obtain ⟨e, v, heB, heu, hev, hvB, hvnA⟩ :=
          exists_right_neighbor_of_free hG h𝒯 hAB_mem hAB_free hno_Z hu₀_Z
        exact ⟨v, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hvB, hvnA, e, heB, heu, hev⟩⟩
      -- Claim: some `v ∈ Nbr` has `IsFreeSet H 𝒯 θ (insert v Z)`!
      have hex_free_nbr : ∃ v ∈ Nbr, GM10.IsFreeSet H 𝒯 θ (insert v Z) := by
        by_contra hno_free; push Not at hno_free
        have hmat := GM10.theorem_12_1_proof H h𝒯
        have hrZ : GM10.tangleRank 𝒯 θ Z = w := by
          have := (GM10.isFreeSet_iff_tangleRank_eq h𝒯).mp hAB_free |>.2
          exact this.trans hAB_ord
        -- By matroid rank submodularity, `tangleRank 𝒯 θ (Z ∪ Nbr) ≤ w`!
        have hr_union : ∀ S : Finset ℕ, S ⊆ Nbr → GM10.tangleRank 𝒯 θ (Z ∪ (S : Set ℕ)) ≤ w := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simpa using hrZ.le
          | @insert v S hvS ihS =>
            intro hsub
            have hvNbr : v ∈ Nbr := hsub (Finset.mem_insert_self v S)
            have hSsub : S ⊆ Nbr := (Finset.subset_insert v S).trans hsub
            have hvH : v ∈ H.vertexSet :=
              (h𝒯.isSeparation hAB_mem).right_le.vertexSet_subset
                ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hvNbr).1)
            have hv_notZ : v ∉ Z := fun h => (Finset.mem_filter.mp hvNbr).2.1 h.1
            have hrv : GM10.tangleRank 𝒯 θ (insert v Z) ≤ w := by
              have hsubH : insert v Z ⊆ H.vertexSet := Set.insert_subset hvH hAB_free.1
              have hle_nc : GM10.tangleRank 𝒯 θ (insert v Z) ≤ (insert v Z).ncard := hmat.le_ncard hsubH
              have hne_nc : GM10.tangleRank 𝒯 θ (insert v Z) ≠ (insert v Z).ncard := fun heq =>
                hno_free v hvNbr ((GM10.isFreeSet_iff_tangleRank_eq h𝒯).mpr ⟨hsubH, heq⟩)
              rw [Set.ncard_insert_of_notMem hv_notZ (A ∩ B).vertexSet_finite,
                show Z.ncard = w from hAB_ord] at hle_nc hne_nc
              omega
            have hZS_sub : Z ∪ (S : Set ℕ) ⊆ H.vertexSet := Set.union_subset hAB_free.1
              (fun x hx => (h𝒯.isSeparation hAB_mem).right_le.vertexSet_subset
                ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp (hSsub (Finset.mem_coe.mp hx))).1))
            have hsubmod : GM10.tangleRank 𝒯 θ ((Z ∪ (S : Set ℕ)) ∪ insert v Z) +
                GM10.tangleRank 𝒯 θ ((Z ∪ (S : Set ℕ)) ∩ insert v Z) ≤
                GM10.tangleRank 𝒯 θ (Z ∪ (S : Set ℕ)) + GM10.tangleRank 𝒯 θ (insert v Z) :=
              hmat.submodular hZS_sub (Set.insert_subset hvH hAB_free.1)
            have hun : (Z ∪ (S : Set ℕ)) ∪ insert v Z = Z ∪ ((insert v S : Finset ℕ) : Set ℕ) := by
              ext x; simp only [Set.mem_union, Set.mem_insert_iff, Finset.coe_insert]; tauto
            have hinter : Z ⊆ (Z ∪ (S : Set ℕ)) ∩ insert v Z :=
              Set.subset_inter Set.subset_union_left (Set.subset_insert v Z)
            have hr_inter : w ≤ GM10.tangleRank 𝒯 θ ((Z ∪ (S : Set ℕ)) ∩ insert v Z) := by
              rw [← hrZ]
              exact hmat.mono hinter (Set.inter_subset_right.trans (Set.insert_subset hvH hAB_free.1))
            have hih := ihS hSsub
            rw [hun] at hsubmod
            omega
        have hr_le_w : GM10.tangleRank 𝒯 θ (Z ∪ (Nbr : Set ℕ)) ≤ w := hr_union Nbr (Finset.Subset.refl _)
        obtain ⟨C, D, hCD_mem, hZN_subC, hCD_ord⟩ :=
          GM10.exists_mem_of_tangleRank_lt (by omega : GM10.tangleRank 𝒯 θ (Z ∪ (Nbr : Set ℕ)) < θ)
        have hZ_subC : Z ⊆ C.vertexSet := Set.subset_union_left.trans hZN_subC
        have hsepAB := h𝒯.isSeparation hAB_mem
        have hsepCD := h𝒯.isSeparation hCD_mem
        -- Form `(A', B') := (A ∪ C, B ∩ D)`!
        let A' := A ∪ C
        let B' := B ∩ D
        have hsepA'B' : H.IsSeparation A' B' := hsepAB.union_inter hsepCD
        have hsub_bd : (A' ∩ B').vertexSet ⊆ (C ∩ D).vertexSet := by
          rintro x ⟨hxA | hxC, hxB, hxD⟩
          · exact ⟨hZ_subC ⟨hxA, hxB⟩, hxD⟩
          · exact ⟨hxC, hxD⟩
        have hord_le : separationOrder A' B' ≤ w := by
          have h1 : separationOrder A' B' ≤ separationOrder C D :=
            Set.ncard_le_ncard hsub_bd (C ∩ D).vertexSet_finite
          omega
        have hA'B'_mem : (A', B') ∈ 𝒯 := by
          refine (h𝒯.axiom1 hsepA'B' (by omega)).resolve_right fun hrev => ?_
          exact h𝒯.axiom2 hAB_mem hCD_mem hrev hsepA'B'.union_eq
        have hord_eq : separationOrder A' B' = w := by
          have hge := hAB_free.2.2 hA'B'_mem (Set.inter_subset_left.trans Set.subset_union_left)
          have hZc : (A ∩ B).vertexSet.ncard = w := hAB_ord
          rw [separationOrder] at hge hord_le ⊢
          omega
        have hZ'_free : GM10.IsFreeSet H 𝒯 θ (A' ∩ B').vertexSet :=
          RST94.free_of_sep h𝒯 hAB_free hA'B'_mem (by rw [hord_eq, show Z.ncard = w from hAB_ord])
            (Set.inter_subset_left.trans Set.subset_union_left)
        -- Use `RST94.paths_of_sep` to obtain `w` vertex-disjoint paths in `A'` from `Z` to `Z' = V(A' ∩ B')`,
        -- which extend the `T'` minor model from `(A, B)` to `(A', B')`!
        obtain ⟨Ps, hPs_disj⟩ := RST94.paths_of_sep h𝒯 hAB_free hA'B'_mem
          (Set.inter_subset_left.trans Set.subset_union_left)
        -- Each `Ps i` has start in `Z`, end in `Z'`, and ALL its vertices after start avoid `A \ Z`!
        have hZ_ncard : Z.ncard = w := hAB_ord
        have hZ'_ncard : (A' ∩ B').vertexSet.ncard = w := hord_eq
        have hPs_start_inj : Function.Injective (fun i => (Ps i).first) := fun i j heq => by
          dsimp only at heq
          by_contra hne
          exact Set.disjoint_left.mp (hPs_disj hne) (Ps i).walk.start_mem_support
            (by rw [heq]; exact (Ps j).walk.start_mem_support)
        have hPs_end_inj : Function.Injective (fun i => (Ps i).last) := fun i j heq => by
          dsimp only at heq
          by_contra hne
          exact Set.disjoint_left.mp (hPs_disj hne) (Ps i).walk.end_mem_support
            (by rw [heq]; exact (Ps j).walk.end_mem_support)
        have hPs_start_surj : ∀ z ∈ Z, ∃ i, (Ps i).first = z := by
          intro z hz
          have himg : Set.range (fun i => (Ps i).first) = Z :=
            Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr fun i => (Ps i).first_mem)
              (by rw [Set.ncard_range_of_injective hPs_start_inj, Nat.card_eq_fintype_card, Fintype.card_fin])
              (A ∩ B).vertexSet_finite
          rw [← himg] at hz; exact hz
        -- Every `Ps i` hits `Z` ONLY at `(Ps i).first`!
        have hPs_hitZ : ∀ i (v : ℕ), v ∈ (Ps i).walk.support → v ∈ Z → v = (Ps i).first := by
          intro i v hv hvZ
          obtain ⟨j, hj⟩ := hPs_start_surj v hvZ
          by_cases hij : i = j
          · subst hij; exact hj.symm
          · exfalso; exact Set.disjoint_left.mp (hPs_disj hij) hv (hj ▸ (Ps j).walk.start_mem_support)
        -- Therefore every `Ps i` avoids `A.vertexSet \ Z`!
        have hPs_avoid_A : ∀ i (v : ℕ), v ∈ (Ps i).walk.support → v ∈ A.vertexSet → v = (Ps i).first := by
          intro i v hv hvA
          by_cases hvB : v ∈ B.vertexSet
          · exact hPs_hitZ i v hv ⟨hvA, hvB⟩
          · exfalso
            -- Walk along `Ps i` from `v ∈ A \ B` to `(Ps i).last ∈ B`: must cross `Z` after `v`, contradicting `hPs_hitZ`!
            let hdrop := (Ps i).walk.dropUntil v hv
            have haux : ∀ {a b : ℕ} (q : A'.skeleton.Walk a b), a ∈ A.vertexSet → a ∉ B.vertexSet →
                b ∈ B.vertexSet → ∃ z ∈ q.support, z ∈ Z := by
              intro a b q ha hnB hbB
              induction q with
              | nil => exact absurd hbB hnB
              | @cons a c d hac _ ihq =>
                by_cases hcB : c ∈ B.vertexSet
                · -- Since `a ∈ A \ B` and `A'.skeleton.Adj a c`, `c ∈ A` (because `H.IsSeparation A B`)!
                  have hacG : G.adj.Adj a c := (toHypergraph_skeleton_adj hG).mp
                    (skeleton_mono hsepA'B'.left_le hac)
                  have hcA : c ∈ A.vertexSet := by
                    by_contra hc_notA
                    exact (hypergraph_sep_to_graph_sep hG hsepAB).2
                      a (Finset.mem_sdiff.mpr ⟨(Set.Finite.mem_toFinset _).mpr ha,
                        fun h => hnB ((Set.Finite.mem_toFinset _).mp h)⟩)
                      c (Finset.mem_sdiff.mpr ⟨(Set.Finite.mem_toFinset _).mpr hcB,
                        fun h => hc_notA ((Set.Finite.mem_toFinset _).mp h)⟩) hacG
                  exact ⟨c, by simp, hcA, hcB⟩
                · have hcA : c ∈ A.vertexSet := by
                    have hcH : c ∈ H.vertexSet := hsepA'B'.left_le.vertexSet_subset
                      (A'.vertex_mem_of_inc hac.2.choose_spec.2)
                    have hun := Set.ext_iff.mp (congrArg Hypergraph.vertexSet hsepAB.union_eq) c
                    exact (hun.mpr hcH).resolve_right hcB
                  obtain ⟨z, hz, hzZ⟩ := ihq hcA hcB hbB
                  exact ⟨z, List.mem_cons_of_mem _ hz, hzZ⟩
            obtain ⟨z, hz_drop, hzZ⟩ := haux hdrop hvA hvB (Ps i).last_mem.2.1
            have hz_eq := hPs_hitZ i z ((Ps i).walk.support_dropUntil_subset_support hv hz_drop) hzZ
            subst hz_eq
            -- `(Ps i).first ∈ hdrop.support`, but `v ≠ (Ps i).first` (since `(Ps i).first ∈ B` and `v ∉ B`)!
            have hne_vf : v ≠ (Ps i).first := fun h => hvB (h ▸ (Ps i).first_mem.2)
            let htake := (Ps i).walk.takeUntil v hv
            have hspec := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec (Ps i).walk hv)
            rw [SimpleGraph.Walk.support_append] at hspec
            have hnd := (Ps i).isPath.support_nodup
            rw [← hspec, List.nodup_append] at hnd
            have htail : (Ps i).first ∈ hdrop.support.tail := by
              have hmem_tail : ∀ {a b : ℕ} (r : A'.skeleton.Walk a b),
                  (Ps i).first ∈ r.support → a ≠ (Ps i).first → (Ps i).first ∈ r.support.tail := by
                intro a b r hr hne
                cases r with
                | nil => exact absurd (List.mem_singleton.mp hr).symm hne
                | @cons _ y _ _ r' =>
                  rw [SimpleGraph.Walk.support_cons] at hr ⊢
                  exact (List.mem_cons.mp hr).resolve_left hne.symm
              exact hmem_tail hdrop hz_drop hne_vf
            exact hnd.2.2 _ htake.start_mem_support _ htail rfl
        -- Also every `Ps i` hits `Z'` ONLY at `(Ps i).last`!
        have hPs_hitZ' : ∀ i (v : ℕ), v ∈ (Ps i).walk.support → v ∈ (A' ∩ B').vertexSet → v = (Ps i).last := by
          intro i v hv hvZ'
          have himg : Set.range (fun j => (Ps j).last) = (A' ∩ B').vertexSet :=
            Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr fun j => (Ps j).last_mem)
              (by rw [Set.ncard_range_of_injective hPs_end_inj, Nat.card_eq_fintype_card, Fintype.card_fin,
                hZ_ncard, hZ'_ncard])
              (A' ∩ B').vertexSet_finite
          rw [← himg] at hvZ'
          obtain ⟨j, hj⟩ := hvZ'
          by_cases hij : i = j
          · subst hij; exact hj.symm
          · exfalso; exact Set.disjoint_left.mp (hPs_disj hij) hv (hj ▸ (Ps j).walk.end_mem_support)
        -- Now build the extended `T'`-minor model `M''` left-contained in `(A', B')`!
        have hex_z : ∀ x : Fin T'.n, ∃ z, z ∈ M'.branchSet x.1 ∧ z ∈ A.vertexSet_finite.toFinset ∩ B.vertexSet_finite.toFinset :=
          fun x => let ⟨z, hz, _⟩ := hM'_uniq x.1 x.2; ⟨z, hz⟩
        choose zOf hzOf_b hzOf_Zf using hex_z
        have hzOf_Z : ∀ x : Fin T'.n, zOf x ∈ Z := fun x =>
          let ⟨h1, h2⟩ := Finset.mem_inter.mp (hzOf_Zf x)
          ⟨(Set.Finite.mem_toFinset _).mp h1, (Set.Finite.mem_toFinset _).mp h2⟩
        let pOf : Fin T'.n → Fin Z.ncard := fun x => (hPs_start_surj (zOf x) (hzOf_Z x)).choose
        have hpOf_start : ∀ x, (Ps (pOf x)).first = zOf x := fun x =>
          (hPs_start_surj (zOf x) (hzOf_Z x)).choose_spec
        have hpOf_inj : Function.Injective pOf := fun x₁ x₂ heq => by
          by_contra hne
          have hz_eq : zOf x₁ = zOf x₂ := by rw [← hpOf_start x₁, ← hpOf_start x₂, heq]
          exact Set.disjoint_left.mp (hM'_model.2.2.2.2.1 x₁.1 x₁.2 x₂.1 x₂.2 (fun h => hne (Fin.ext h)))
            (hzOf_b x₁) (hz_eq ▸ hzOf_b x₂)
        let Bnew : Fin T'.n → List ℕ := fun x => M'.branch.getD x.1 [] ++ (Ps (pOf x)).walk.support
        have hPs_inA' : ∀ i v, v ∈ (Ps i).walk.support → v ∈ A'.vertexSet := by
          intro i v hv
          have hfirst : (Ps i).first ∈ A'.vertexSet := Or.inl (Ps i).first_mem.1
          have haux : ∀ {a b : ℕ} (q : A'.skeleton.Walk a b), a ∈ A'.vertexSet → ∀ w ∈ q.support, w ∈ A'.vertexSet := by
            intro a b q ha
            induction q with
            | nil => intro w hw; simp at hw; exact hw ▸ ha
            | @cons a b c hab _ ihq =>
              intro w hw
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact ha
              · exact ihq (A'.vertex_mem_of_inc hab.2.choose_spec.2) w hw'
          exact haux (Ps i).walk hfirst v hv
        have hPs_walkG : ∀ i, ∃ q : G.adj.Walk (Ps i).first (Ps i).last, q.support = (Ps i).walk.support := by
          intro i
          let emb : A'.skeleton →g G.adj :=
            ⟨id, fun hadj => (toHypergraph_skeleton_adj hG).mp (skeleton_mono hsepA'B'.left_le hadj)⟩
          exact ⟨(Ps i).walk.map emb, by simp [SimpleGraph.Walk.support_map, emb]⟩
        obtain ⟨M'', hM''_model, hM''_b⟩ := exists_minorModel_of_branches (G := G) hT'_simp.1 Bnew
          (fun x v hv => by
            rcases List.mem_append.mp hv with h1 | h2
            · exact hM'_model.2.2.1 x.1 x.2 v h1
            · exact Finset.mem_range.mp (Finset.mem_coe.mp (hsepA'B'.left_le.vertexSet_subset (hPs_inA' _ v h2))))
          (fun x => by
            have hconn1 := hM'_model.2.2.2.1 x.1 x.2
            obtain ⟨qG, hqG⟩ := hPs_walkG (pOf x)
            have hconn2 : G.IsConnectedSet {v | v ∈ (Ps (pOf x)).walk.support} := by
              rw [← hqG]
              have haux : ∀ {a b : ℕ} (q : G.adj.Walk a b), G.IsConnectedSet {v | v ∈ q.support} := by
                intro a b q
                refine { nonempty := ⟨⟨a, q.start_mem_support⟩⟩, preconnected := ?_ }
                have hreach : ∀ {u v : ℕ} (r : G.adj.Walk u v) (hr : ∀ w ∈ r.support, w ∈ q.support),
                    (G.adj.induce {w | w ∈ q.support}).Reachable
                      ⟨u, hr u r.start_mem_support⟩ ⟨v, hr v r.end_mem_support⟩ := by
                  intro u v r hr
                  induction r with
                  | nil => exact SimpleGraph.Reachable.refl _
                  | @cons u v z huv _ ihr =>
                    have hstep : (G.adj.induce {w | w ∈ q.support}).Adj
                        ⟨u, hr u (by simp)⟩ ⟨v, hr v (by simp)⟩ := huv
                    exact hstep.reachable.trans (ihr fun w hw => hr w (List.mem_cons_of_mem _ hw))
                rintro ⟨u, hu⟩ ⟨v, hv⟩
                have h1 := hreach (q.takeUntil u hu) (fun w hw => q.support_takeUntil_subset_support hu hw)
                have h2 := hreach (q.takeUntil v hv) (fun w hw => q.support_takeUntil_subset_support hv hw)
                exact h1.symm.trans h2
              exact haux qG
            refine { nonempty := ⟨⟨zOf x, List.mem_append_left _ (hzOf_b x)⟩⟩, preconnected := ?_ }
            have hlift1 : ∀ {u v : ℕ} (hu : u ∈ M'.branchSet x.1) (hv : v ∈ M'.branchSet x.1),
                (G.adj.induce {w | w ∈ Bnew x}).Reachable
                  ⟨u, List.mem_append_left _ hu⟩ ⟨v, List.mem_append_left _ hv⟩ := by
              intro u v hu hv
              obtain ⟨p⟩ := hconn1.preconnected ⟨u, hu⟩ ⟨v, hv⟩
              let emb : G.adj.induce (M'.branchSet x.1) →g G.adj.induce {w | w ∈ Bnew x} :=
                ⟨fun z => ⟨z.1, List.mem_append_left _ z.2⟩, fun h => h⟩
              exact ⟨p.map emb⟩
            have hlift2 : ∀ {u v : ℕ} (hu : u ∈ (Ps (pOf x)).walk.support) (hv : v ∈ (Ps (pOf x)).walk.support),
                (G.adj.induce {w | w ∈ Bnew x}).Reachable
                  ⟨u, List.mem_append_right _ hu⟩ ⟨v, List.mem_append_right _ hv⟩ := by
              intro u v hu hv
              obtain ⟨p⟩ := hconn2.preconnected ⟨u, hu⟩ ⟨v, hv⟩
              let emb : G.adj.induce {w | w ∈ (Ps (pOf x)).walk.support} →g G.adj.induce {w | w ∈ Bnew x} :=
                ⟨fun z => ⟨z.1, List.mem_append_right _ z.2⟩, fun h => h⟩
              exact ⟨p.map emb⟩
            have hz_ps : zOf x ∈ (Ps (pOf x)).walk.support := hpOf_start x ▸ (Ps (pOf x)).walk.start_mem_support
            rintro ⟨u, hu⟩ ⟨v, hv⟩
            have huz : (G.adj.induce {w | w ∈ Bnew x}).Reachable ⟨u, hu⟩ ⟨zOf x, List.mem_append_left _ (hzOf_b x)⟩ := by
              rcases List.mem_append.mp hu with h1 | h2
              · exact hlift1 h1 (hzOf_b x)
              · exact hlift2 h2 hz_ps
            have hzv : (G.adj.induce {w | w ∈ Bnew x}).Reachable ⟨zOf x, List.mem_append_left _ (hzOf_b x)⟩ ⟨v, hv⟩ := by
              rcases List.mem_append.mp hv with h1 | h2
              · exact hlift1 (hzOf_b x) h1
              · exact hlift2 hz_ps h2
            exact huz.trans hzv)
          (fun x y hne => by
            refine Set.disjoint_left.mpr fun v hvx hvy => ?_
            change v ∈ Bnew x at hvx; change v ∈ Bnew y at hvy
            rcases List.mem_append.mp hvx with hx1 | hx2 <;> rcases List.mem_append.mp hvy with hy1 | hy2
            · exact Set.disjoint_left.mp (hM'_model.2.2.2.2.1 x.1 x.2 y.1 y.2 (fun h => hne (Fin.ext h))) hx1 hy1
            · have hvA : v ∈ A.vertexSet := (Set.Finite.mem_toFinset _).mp (hM'_inA x.1 x.2 v hx1)
              have hveq : v = zOf y := (hPs_avoid_A (pOf y) v hy2 hvA).trans (hpOf_start y)
              exact Set.disjoint_left.mp (hM'_model.2.2.2.2.1 x.1 x.2 y.1 y.2 (fun h => hne (Fin.ext h)))
                hx1 (hveq ▸ hzOf_b y)
            · have hvA : v ∈ A.vertexSet := (Set.Finite.mem_toFinset _).mp (hM'_inA y.1 y.2 v hy1)
              have hveq : v = zOf x := (hPs_avoid_A (pOf x) v hx2 hvA).trans (hpOf_start x)
              exact Set.disjoint_left.mp (hM'_model.2.2.2.2.1 x.1 x.2 y.1 y.2 (fun h => hne (Fin.ext h)))
                (hveq ▸ hzOf_b x) hy1
            · exact Set.disjoint_left.mp (hPs_disj (fun h => hne (hpOf_inj h))) hx2 hy2)
          (fun j => by
            rcases hM'_model.2.2.2.2.2 j with ⟨hk, a, ha, b, hb, hjoins⟩
            have he := hT'_simp.1 (T'.edge j) (List.getElem_mem j.2)
            have hll := hT'_simp.2.1 (T'.edge j) (List.getElem_mem j.2)
            have hab : a ≠ b := fun h => Set.disjoint_left.mp
              (hM'_model.2.2.2.2.1 _ he.1 _ he.2 hll) ha (h ▸ hb)
            exact ⟨he.1, he.2, a, List.mem_append_left _ ha, b, List.mem_append_left _ hb,
              hab, G.edge ⟨M'.edge.getD j 0, hk⟩, List.getElem_mem hk, hjoins⟩)
        have hGood' : Good A' B' := by
          refine ⟨hA'B'_mem, hord_eq, hZ'_free, hypergraph_sep_to_graph_sep hG hsepA'B', ?_, M'', hM''_model, ?_, ?_⟩
          · rw [← Set.ncard_coe_finset]
            have hcoe : ((A'.vertexSet_finite.toFinset ∩ B'.vertexSet_finite.toFinset : Finset ℕ) : Set ℕ) =
                (A' ∩ B').vertexSet := by ext x; simp
            rw [hcoe, hZ'_ncard, hT'n]
          · intro x hx v hv
            have hvB : v ∈ Bnew ⟨x, hx⟩ := by
              rw [hM''_b ⟨x, hx⟩] at hv; exact hv
            rcases List.mem_append.mp hvB with h1 | h2
            · exact (Set.Finite.mem_toFinset _).mpr (Or.inl ((Set.Finite.mem_toFinset _).mp (hM'_inA x hx v h1)))
            · exact (Set.Finite.mem_toFinset _).mpr (hPs_inA' _ v h2)
          · intro x hx
            let xf : Fin T'.n := ⟨x, hx⟩
            refine ⟨(Ps (pOf xf)).last, ⟨?_, ?_⟩, fun z hz => ?_⟩
            · rw [hM''_b xf]; exact List.mem_append_right _ (Ps (pOf xf)).walk.end_mem_support
            · exact Finset.mem_inter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (Ps (pOf xf)).last_mem.1,
                (Set.Finite.mem_toFinset _).mpr (Ps (pOf xf)).last_mem.2⟩
            · have hzB : z ∈ Bnew xf := by
                have hz1 := hz.1; rw [hM''_b xf] at hz1; exact hz1
              have hzZ' : z ∈ (A' ∩ B').vertexSet :=
                ⟨(Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp hz.2).1,
                 (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp hz.2).2⟩
              rcases List.mem_append.mp hzB with h1 | h2
              · -- `z ∈ M'.branchSet x ⊆ A` AND `z ∈ B' ⊆ B` ⇒ `z ∈ Z`, so `z = zOf xf = (Ps (pOf xf)).first`!
                have hzZf : z ∈ A.vertexSet_finite.toFinset ∩ B.vertexSet_finite.toFinset :=
                  Finset.mem_inter.mpr ⟨hM'_inA x hx z h1,
                    (Set.Finite.mem_toFinset _).mpr hzZ'.2.1⟩
                have hz_eq : z = zOf xf := (hM'_uniq x hx).unique ⟨h1, hzZf⟩ ⟨hzOf_b xf, hzOf_Zf xf⟩
                have hz_in_ps : z ∈ (Ps (pOf xf)).walk.support :=
                  hz_eq ▸ hpOf_start xf ▸ (Ps (pOf xf)).walk.start_mem_support
                exact hPs_hitZ' (pOf xf) z hz_in_ps hzZ'
              · exact hPs_hitZ' (pOf xf) z h2 hzZ'
        -- Strictly larger left side `A.vertexSet.ncard < A'.vertexSet.ncard` (since `Nbr` is nonempty and disjoint from `A`)!
        obtain ⟨v₀, hv₀⟩ := hNbr_ne
        have hv₀_notA : v₀ ∉ A.vertexSet := (Finset.mem_filter.mp hv₀).2.1
        have hv₀_inA' : v₀ ∈ A'.vertexSet := Or.inr (hZN_subC (Or.inr (Finset.mem_coe.mpr hv₀)))
        have hlt_A : A.vertexSet.ncard < A'.vertexSet.ncard := by
          refine Set.ncard_lt_ncard ⟨Set.subset_union_left, fun hsub => hv₀_notA (hsub hv₀_inA')⟩
            A'.vertexSet_finite
        have := hMax A' B' hGood'
        omega
      -- Now we have a neighbor `v ∈ Nbr` of `u₀` via an edge `e ∈ B.edgeSet` such that `insert v Z` is FREE!
      obtain ⟨v, hv_Nbr, hv_free⟩ := hex_free_nbr
      have hv_filt := Finset.mem_filter.mp hv_Nbr
      have hvB : v ∈ B.vertexSet := (Set.Finite.mem_toFinset _).mp hv_filt.1
      have hv_notA : v ∉ A.vertexSet := hv_filt.2.1
      obtain ⟨e, heB, heu₀, hev⟩ := hv_filt.2.2
      have hsepAB := h𝒯.isSeparation hAB_mem
      have heH : e ∈ H.edgeSet := hsepAB.right_le.edgeSet_subset heB
      have hKe_ends : H.ends e = {u₀, v} := by
        have h1 : H.Inc e u₀ := GM10.inc_of_le hsepAB.right_le heu₀
        have h2 : H.Inc e v := GM10.inc_of_le hsepAB.right_le hev
        have huv : u₀ ≠ v := fun h => hv_notA (h ▸ hu₀_Z.1)
        have hsub : {u₀, v} ⊆ H.ends e := fun x hx => by
          rcases hx with rfl | rfl; exact h1; exact h2
        exact (Set.eq_of_subset_of_ncard_le hsub (by rw [toHypergraph_ends_ncard hG heH, Set.ncard_pair huv])
          (H.vertexSet_finite.subset fun _ h => H.vertex_mem_of_inc h)).symm
      -- Form `(A_fin, B_fin) := (A ∪ edgeHypergraph H e, deleteSingleEdge B e)`!
      let Ke := edgeHypergraph H e
      let Afin := A ∪ Ke
      let Bfin := deleteSingleEdge B e
      have hKe_le : Ke ≤ H :=
        ⟨fun _ h => H.vertex_mem_of_inc h, fun _ h => h ▸ heH, fun j hj => by
          ext x; change H.Inc j x ↔ j = e ∧ H.Inc e x
          have hje : j = e := hj
          subst hje; simp⟩
      have hBfin_le_B : Bfin ≤ B :=
        ⟨Set.Subset.refl _, Set.sdiff_subset, fun j hj => by
          ext x; change B.Inc j x ↔ j ≠ e ∧ B.Inc j x
          exact ⟨fun h => ⟨hj.2, h⟩, fun h => h.2⟩⟩
      have hAfin_V : Afin.vertexSet = insert v A.vertexSet := by
        change A.vertexSet ∪ H.ends e = insert v A.vertexSet
        rw [hKe_ends]
        ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun h => by rcases h with h | (rfl | rfl); exact Or.inr h; exact Or.inr hu₀_Z.1; exact Or.inl rfl,
          fun h => by rcases h with rfl | h; exact Or.inr (Or.inr rfl); exact Or.inl h⟩
      have hBfin_V : Bfin.vertexSet = B.vertexSet := rfl
      have hZfin_V : (Afin ∩ Bfin).vertexSet = insert v Z := by
        change Afin.vertexSet ∩ Bfin.vertexSet = insert v (A.vertexSet ∩ B.vertexSet)
        rw [hAfin_V, hBfin_V]
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        exact ⟨fun ⟨hx1, hx2⟩ => by rcases hx1 with rfl | hxA; exact Or.inl rfl; exact Or.inr ⟨hxA, hx2⟩,
          fun h => by rcases h with rfl | ⟨hxA, hxB⟩; exact ⟨Or.inl rfl, hvB⟩; exact ⟨Or.inr hxA, hxB⟩⟩
      have hord_fin : separationOrder Afin Bfin = w + 1 := by
        rw [separationOrder, hZfin_V, Set.ncard_insert_of_notMem (s := Z) (fun h => hv_notA h.1)
          (A ∩ B).vertexSet_finite, show Z.ncard = w from hAB_ord]
      have hsep_fin : H.IsSeparation Afin Bfin := by
        refine ⟨GM10.union_le hsepAB.left_le hKe_le, hBfin_le_B.trans hsepAB.right_le, ?_, ?_⟩
        · refine Hypergraph.ext (Set.ext fun x => ?_) (Set.ext fun j => ?_)
            (funext fun j => funext fun x => propext ?_)
          · change x ∈ Afin.vertexSet ∪ Bfin.vertexSet ↔ x ∈ H.vertexSet
            rw [hAfin_V, hBfin_V]
            have hun := Set.ext_iff.mp (congrArg Hypergraph.vertexSet hsepAB.union_eq) x
            simp only [Set.mem_union, Set.mem_insert_iff] at hun ⊢
            exact ⟨fun h => by rcases h with (rfl | h) | h; exact hun.mp (Or.inr hvB); exact hun.mp (Or.inl h); exact hun.mp (Or.inr h),
              fun h => by rcases hun.mpr h with h | h; exact Or.inl (Or.inr h); exact Or.inr h⟩
          · change (j ∈ A.edgeSet ∨ j = e) ∨ (j ∈ B.edgeSet ∧ j ≠ e) ↔ j ∈ H.edgeSet
            have hun := Set.ext_iff.mp (congrArg Hypergraph.edgeSet hsepAB.union_eq) j
            constructor
            · rintro ((h | rfl) | ⟨h, _⟩); exact hun.mp (Or.inl h); exact heH; exact hun.mp (Or.inr h)
            · intro hj; by_cases hje : j = e
              · exact Or.inl (Or.inr hje)
              · rcases hun.mpr hj with h | h; exact Or.inl (Or.inl h); exact Or.inr ⟨h, hje⟩
          · change (A.Inc j x ∨ (j = e ∧ H.Inc e x)) ∨ (j ≠ e ∧ B.Inc j x) ↔ H.Inc j x
            have hun : A.Inc j x ∨ B.Inc j x ↔ H.Inc j x := by
              have hiff : (A ∪ B).Inc j x ↔ H.Inc j x := by rw [hsepAB.union_eq]
              exact hiff
            constructor
            · rintro ((h | ⟨rfl, h⟩) | ⟨_, h⟩); exact hun.mp (Or.inl h); exact h; exact hun.mp (Or.inr h)
            · intro hjx; by_cases hje : j = e
              · subst hje; exact Or.inl (Or.inr ⟨rfl, hjx⟩)
              · rcases hun.mpr hjx with h | h; exact Or.inl (Or.inl h); exact Or.inr ⟨hje, h⟩
        · ext j
          simp only [Hypergraph.inter_edgeSet, Set.mem_inter_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hjA | hje, hjB, hjne⟩
          · have : j ∈ (A ∩ B).edgeSet := ⟨hjA, hjB⟩
            rw [hsepAB.edgeSet_inter_eq] at this; exact this
          · exact hjne hje
      have hKe_mem : (Ke, deleteSingleEdge H e) ∈ 𝒯 := by
        have hsepKe : H.IsSeparation Ke (deleteSingleEdge H e) := by
          refine ⟨hKe_le, ⟨Set.Subset.refl _, Set.sdiff_subset, fun j hj => by
            ext x; change H.Inc j x ↔ j ≠ e ∧ H.Inc j x
            exact ⟨fun h => ⟨hj.2, h⟩, fun h => h.2⟩⟩, ?_, ?_⟩
          · refine Hypergraph.ext (Set.ext fun x => ?_) (Set.ext fun j => ?_)
              (funext fun j => funext fun x => propext ?_)
            · change x ∈ H.ends e ∨ x ∈ H.vertexSet ↔ x ∈ H.vertexSet
              exact ⟨fun h => h.elim (fun hx => H.vertex_mem_of_inc hx) id, Or.inr⟩
            · change j = e ∨ (j ∈ H.edgeSet ∧ j ≠ e) ↔ j ∈ H.edgeSet
              exact ⟨fun h => by rcases h with rfl | ⟨h, _⟩; exact heH; exact h,
                fun h => by by_cases hje : j = e; exact Or.inl hje; exact Or.inr ⟨h, hje⟩⟩
            · change (j = e ∧ H.Inc e x) ∨ (j ≠ e ∧ H.Inc j x) ↔ H.Inc j x
              exact ⟨fun h => by rcases h with ⟨rfl, h⟩ | ⟨_, h⟩ <;> exact h,
                fun h => by by_cases hje : j = e; exact Or.inl ⟨hje, hje ▸ h⟩; exact Or.inr ⟨hje, h⟩⟩
          · ext j
            simp only [Hypergraph.inter_edgeSet, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hje, _, hjne⟩; exact hjne hje
        have hordKe : separationOrder Ke (deleteSingleEdge H e) < θ := by
          have hV : (Ke ∩ deleteSingleEdge H e).vertexSet = H.ends e :=
            Set.inter_eq_left.mpr fun _ h => H.vertex_mem_of_inc h
          rw [separationOrder, hV, toHypergraph_ends_ncard hG heH]; omega
        exact (h𝒯.axiom1 hsepKe hordKe).resolve_right fun hrev => h𝒯.axiom3 hrev rfl
      have hAfinBfin_mem : (Afin, Bfin) ∈ 𝒯 := by
        refine (h𝒯.axiom1 hsep_fin (by omega)).resolve_right fun hrev => ?_
        refine h𝒯.axiom2 hAB_mem hrev hKe_mem ?_
        refine Hypergraph.ext (Set.ext fun x => ?_) (Set.ext fun j => ?_)
          (funext fun j => funext fun x => propext ?_)
        · change (x ∈ A.vertexSet ∨ x ∈ Bfin.vertexSet) ∨ x ∈ H.ends e ↔ x ∈ H.vertexSet
          have hun := Set.ext_iff.mp (congrArg Hypergraph.vertexSet hsepAB.union_eq) x
          rw [hBfin_V]
          exact ⟨fun h => by rcases h with (h | h) | h; exact hun.mp (Or.inl h); exact hun.mp (Or.inr h); exact H.vertex_mem_of_inc h,
            fun h => Or.inl (hun.mpr h)⟩
        · change (j ∈ A.edgeSet ∨ (j ∈ B.edgeSet ∧ j ≠ e)) ∨ j = e ↔ j ∈ H.edgeSet
          have hun := Set.ext_iff.mp (congrArg Hypergraph.edgeSet hsepAB.union_eq) j
          constructor
          · rintro ((h | ⟨h, _⟩) | rfl); exact hun.mp (Or.inl h); exact hun.mp (Or.inr h); exact heH
          · intro hj; by_cases hje : j = e
            · exact Or.inr hje
            · rcases hun.mpr hj with h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr ⟨h, hje⟩)
        · change (A.Inc j x ∨ (j ≠ e ∧ B.Inc j x)) ∨ (j = e ∧ H.Inc e x) ↔ H.Inc j x
          have hun : A.Inc j x ∨ B.Inc j x ↔ H.Inc j x := by
            have hiff : (A ∪ B).Inc j x ↔ H.Inc j x := by rw [hsepAB.union_eq]
            exact hiff
          constructor
          · rintro ((h | ⟨_, h⟩) | ⟨rfl, h⟩); exact hun.mp (Or.inl h); exact hun.mp (Or.inr h); exact h
          · intro hjx; by_cases hje : j = e
            · subst hje; exact Or.inr ⟨rfl, hjx⟩
            · rcases hun.mpr hjx with h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr ⟨hje, h⟩)
      -- Assemble the `T`-minor model left-contained in `(Afin, Bfin)`!
      let Bfinal : Fin T.n → List ℕ := fun x =>
        if hx : x.1 = ℓ then [v] else M'.branch.getD (dec x.1) []
      have hv_ltG : v < G.n := Finset.mem_range.mp (Finset.mem_coe.mp (hsepAB.right_le.vertexSet_subset hvB))
      have hadj_u₀v : G.adj.Adj u₀ v := (toHypergraph_skeleton_adj hG).mp
        ⟨fun h => hv_notA (h ▸ hu₀_Z.1), e, GM10.inc_of_le hsepAB.right_le heu₀, GM10.inc_of_le hsepAB.right_le hev⟩
      obtain ⟨Mfin, hMfin_model, hMfin_b⟩ := exists_minorModel_of_branches (G := G) hT_simp.1 Bfinal
        (fun x z hz => by
          dsimp [Bfinal] at hz; split_ifs at hz with hx
          · simp at hz; exact hz ▸ hv_ltG
          · exact hM'_model.2.2.1 (dec x.1) (hT'n.symm ▸ hdec_lt x.1 x.2 hx) z hz)
        (fun x => by
          dsimp [Bfinal]; split_ifs with hx
          · refine { nonempty := ⟨⟨v, by simp⟩⟩, preconnected := ?_ }
            rintro ⟨a, ha⟩ ⟨b, hb⟩; simp at ha hb; subst ha; subst hb; exact SimpleGraph.Reachable.refl _
          · exact hM'_model.2.2.2.1 (dec x.1) (hT'n.symm ▸ hdec_lt x.1 x.2 hx))
        (fun x y hne => by
          refine Set.disjoint_left.mpr fun z hzx hzy => ?_
          change z ∈ Bfinal x at hzx; change z ∈ Bfinal y at hzy
          by_cases hx : x.1 = ℓ
          · by_cases hy : y.1 = ℓ
            · exact hne (Fin.ext (hx.trans hy.symm))
            · have hzx' : z = v := by simpa [Bfinal, hx] using hzx
              have hzy' : z ∈ M'.branch.getD (dec y.1) [] := by simpa [Bfinal, hy] using hzy
              rw [hzx'] at hzy'
              exact hv_notA ((Set.Finite.mem_toFinset _).mp (hM'_inA (dec y.1) (hT'n.symm ▸ hdec_lt y.1 y.2 hy) v hzy'))
          · by_cases hy : y.1 = ℓ
            · have hzx' : z ∈ M'.branch.getD (dec x.1) [] := by simpa [Bfinal, hx] using hzx
              have hzy' : z = v := by simpa [Bfinal, hy] using hzy
              rw [hzy'] at hzx'
              exact hv_notA ((Set.Finite.mem_toFinset _).mp (hM'_inA (dec x.1) (hT'n.symm ▸ hdec_lt x.1 x.2 hx) v hzx'))
            · have hzx' : z ∈ M'.branch.getD (dec x.1) [] := by simpa [Bfinal, hx] using hzx
              have hzy' : z ∈ M'.branch.getD (dec y.1) [] := by simpa [Bfinal, hy] using hzy
              have hdec_ne : dec x.1 ≠ dec y.1 := fun h => hne (Fin.ext (by
                have := congrArg inc h; rwa [hinc_dec x.1 hx, hinc_dec y.1 hy] at this))
              exact Set.disjoint_left.mp
                (hM'_model.2.2.2.2.1 (dec x.1) (hT'n.symm ▸ hdec_lt x.1 x.2 hx)
                  (dec y.1) (hT'n.symm ▸ hdec_lt y.1 y.2 hy) hdec_ne) hzx' hzy')
        (fun j => by
          have he := hT_simp.1 (T.edge j) (List.getElem_mem j.2)
          have hll := hT_simp.2.1 (T.edge j) (List.getElem_mem j.2)
          by_cases h1 : (T.edge j).1 = ℓ
          · have h2p : (T.edge j).2 = p := hℓ_uniq (T.edge j).2 he.2
              (h1 ▸ ⟨hll, T.edge j, List.getElem_mem j.2, Or.inl ⟨rfl, rfl⟩⟩)
            refine ⟨he.1, he.2, v, ?_, u₀, ?_, hadj_u₀v.symm⟩
            · simp [Bfinal, h1]
            · simp only [Bfinal, h2p, hℓp_ne.symm, ↓reduceDIte]; exact hu₀_bp
          · by_cases h2 : (T.edge j).2 = ℓ
            · have h1p : (T.edge j).1 = p := hℓ_uniq (T.edge j).1 he.1
                (h2 ▸ ⟨hll.symm, T.edge j, List.getElem_mem j.2, Or.inr ⟨rfl, rfl⟩⟩)
              refine ⟨he.1, he.2, u₀, ?_, v, ?_, hadj_u₀v⟩
              · simp only [Bfinal, h1p, hℓp_ne.symm, ↓reduceDIte]; exact hu₀_bp
              · simp [Bfinal, h2]
            · -- Edge of `T'`!
              have heT' : (dec (T.edge j).1, dec (T.edge j).2) ∈ T'.edges :=
                List.mem_map.mpr ⟨T.edge j, List.mem_filter.mpr ⟨List.getElem_mem j.2, by simp [h1, h2]⟩, rfl⟩
              obtain ⟨j', hj', heq'⟩ := List.mem_iff_getElem.mp heT'
              rcases hM'_model.2.2.2.2.2 ⟨j', hj'⟩ with ⟨hk, a, ha, b, hb, hjoins⟩
              have heq1 : (T'.edge ⟨j', hj'⟩).1 = dec (T.edge j).1 := congrArg Prod.fst heq'
              have heq2 : (T'.edge ⟨j', hj'⟩).2 = dec (T.edge j).2 := congrArg Prod.snd heq'
              rw [heq1] at ha; rw [heq2] at hb
              have hab : a ≠ b := fun h => by
                have hdec_ne : dec (T.edge j).1 ≠ dec (T.edge j).2 := fun heq => hll (by
                  have := congrArg inc heq; rwa [hinc_dec _ h1, hinc_dec _ h2] at this)
                exact Set.disjoint_left.mp (hM'_model.2.2.2.2.1 _ (hT'n.symm ▸ hdec_lt _ he.1 h1)
                  _ (hT'n.symm ▸ hdec_lt _ he.2 h2) hdec_ne) ha (h ▸ hb)
              refine ⟨he.1, he.2, a, ?_, b, ?_, hab, G.edge ⟨M'.edge.getD j' 0, hk⟩, List.getElem_mem hk, hjoins⟩
              · simp only [Bfinal, h1, ↓reduceDIte]; exact ha
              · simp only [Bfinal, h2, ↓reduceDIte]; exact hb)
      refine ⟨Afin, Bfin, hAfinBfin_mem, hord_fin, hZfin_V.symm ▸ hv_free,
        hypergraph_sep_to_graph_sep hG hsep_fin, ?_, Mfin, hMfin_model, ?_, ?_⟩
      · rw [← Set.ncard_coe_finset]
        have hcoe : ((Afin.vertexSet_finite.toFinset ∩ Bfin.vertexSet_finite.toFinset : Finset ℕ) : Set ℕ) =
            (Afin ∩ Bfin).vertexSet := by ext x; simp
        rw [hcoe, show (Afin ∩ Bfin).vertexSet.ncard = w + 1 from hord_fin, hTn]
      · intro x hx z hz
        have hzB : z ∈ Bfinal ⟨x, hx⟩ := by
          rw [hMfin_b ⟨x, hx⟩] at hz; exact hz
        dsimp [Bfinal] at hzB
        split_ifs at hzB with hxℓ
        · simp at hzB; rw [hzB]
          exact (Set.Finite.mem_toFinset _).mpr (hAfin_V.symm ▸ Set.mem_insert v _)
        · exact (Set.Finite.mem_toFinset _).mpr (hAfin_V.symm ▸ Set.mem_insert_of_mem v
            ((Set.Finite.mem_toFinset _).mp (hM'_inA (dec x) (hT'n.symm ▸ hdec_lt x hx hxℓ) z hzB)))
      · intro x hx
        by_cases hxℓ : x = ℓ
        · refine ⟨v, ⟨?_, ?_⟩, fun z hz => ?_⟩
          · rw [hMfin_b ⟨x, hx⟩]; simp [Bfinal, hxℓ]
          · exact Finset.mem_inter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (hAfin_V.symm ▸ Set.mem_insert v _),
              (Set.Finite.mem_toFinset _).mpr hvB⟩
          · have hzB : z ∈ Bfinal ⟨x, hx⟩ := by
              have hz1 := hz.1; rw [hMfin_b ⟨x, hx⟩] at hz1; exact hz1
            simp only [Bfinal, hxℓ, ↓reduceDIte, List.mem_singleton] at hzB
            exact hzB
        · obtain ⟨z₀, ⟨hz₀_b, hz₀_Zf⟩, hz₀_uniq⟩ := hM'_uniq (dec x) (hT'n.symm ▸ hdec_lt x hx hxℓ)
          refine ⟨z₀, ⟨?_, ?_⟩, fun z hz => ?_⟩
          · rw [hMfin_b ⟨x, hx⟩]; simp only [Bfinal, hxℓ, ↓reduceDIte]; exact hz₀_b
          · exact Finset.mem_inter.mpr
              ⟨(Set.Finite.mem_toFinset _).mpr (hAfin_V.symm ▸ Set.mem_insert_of_mem v
                ((Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp hz₀_Zf).1)),
               (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp hz₀_Zf).2)⟩
          · have hzB : z ∈ M'.branchSet (dec x) := by
              have h1 : z ∈ Bfinal ⟨x, hx⟩ := by
                have hz1 := hz.1; rw [hMfin_b ⟨x, hx⟩] at hz1; exact hz1
              simp only [Bfinal, hxℓ, ↓reduceDIte] at h1
              exact h1
            have hzA : z ∈ A.vertexSet_finite.toFinset := hM'_inA (dec x) (hT'n.symm ▸ hdec_lt x hx hxℓ) z hzB
            have hzB' : z ∈ B.vertexSet_finite.toFinset :=
              (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp hz.2).2)
            exact hz₀_uniq z ⟨hzB, Finset.mem_inter.mpr ⟨hzA, hzB'⟩⟩

/-! ## Public theorem `ls15_4_3` -/

public section

/-- **Leaf and Seymour (2015), `4.3` (via `GM10` tangles):**
For every simple tree `T` on `w = T.n ≥ 1` vertices and every valid graph `G` with
`G.TreewidthGt (3 * T.n / 2)`, there exists a separation `(A, B)` of `G` of order `T.n` such that
`G.LeftContains A B T` and `A ∩ B` is linked in the induced subgraph `induceGraph G B`. -/
theorem ls15_4_3 {G T : Graph} (hG : G.IsValid) (hT : T.IsSimple)
    (hTn : 1 ≤ T.n) (hT_tree : (T.adj.induce {v : ℕ | v < T.n}).IsTree)
    (htw : G.TreewidthGt (3 * T.n / 2)) :
    ∃ A B : Finset ℕ, G.LeftContains A B T ∧ (induceGraph G B).IsLinkedSet (A ∩ B) := by
  obtain ⟨𝒯, h𝒯⟩ := exists_tangle_of_treewidthGt hG hTn htw
  obtain ⟨A, B, hAB_mem, _, hAB_free, hAB_left⟩ :=
    ls15_4_3_tangle hG h𝒯 T.n T hTn rfl le_rfl hT hT_tree
  exact ⟨A.vertexSet_finite.toFinset, B.vertexSet_finite.toFinset, hAB_left,
    isLinkedSet_of_free_boundary hG h𝒯 hAB_mem hAB_free⟩

end

end MinorDecomp
