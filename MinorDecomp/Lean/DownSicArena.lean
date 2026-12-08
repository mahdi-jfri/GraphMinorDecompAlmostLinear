module

public import MinorDecomp.Lean.DownWLSide
public import MinorDecomp.Lean.DownSicMath
import MinorDecomp.Wram.FastArithHook

/-!
# The internal components of a torso in the arena (for Lemma 9.2)

The program of Lemma 9.2 (`lem:algdownwlsemicon`) works on the arena of the store, where the
torsos of the internal nodes lie side by side. At a node `t` with parent hyperedge `e_p` in its
arena, it finds the internal components of the other hyperedges `A` of the torso, and groups them
by their boundaries. This file moves the facts it needs from the arena to the decomposition:

* the boundary of an internal component `K` of `A` is `V(K) ∩ V(e_p)`
  (`arena_bd_intComp`): the other torsos share no vertex with `torso(t)`;
* a set of arena hyperedges of `torso(t)` that is semi-internally connected in the arena is
  semi-internally connected in `torso(t)` (`arena_sic_torso`);
* Lemma 9.1 for the sides of a torso, by node numbers (`sic_biUnion_sides`): if such a set is
  semi-internally connected in the arena and the side of each of its neighbours towards `t` is
  semi-internally connected in `G`, the union of these sides is semi-internally connected in `G`.
-/

public section

namespace MinorDecomp

open SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- The arena hyperedges of the torso of an active internal node are hyperedges of the arena. -/
lemma SBDState.Valid.torsoEdgeSet_sub (hV : S.Valid G) {tN : S.ActiveNode}
    (ht : 2 ≤ S.activeTree.degree tN) : S.torsoEdgeSet tN.1 ⊆ S.hg.toHGraph.edges := by
  intro e he
  simp only [torsoEdgeSet, List.mem_toFinset, List.mem_map] at he
  obtain ⟨h, hh, rfl⟩ := he
  exact (hV.arena_edge_of_half tN ht h hh).1

/-- **The boundary of an internal component in the arena.** Let `e_p` be an arena hyperedge of
the torso of `t`, and `A` the other arena hyperedges of this torso. The boundary in the arena of
an internal component `K` of `A` is `V(K) ∩ V(e_p)`. -/
theorem arena_bd_intComp (hV : S.Valid G) {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN)
    {ep : ℕ} (hep : ep ∈ S.torsoEdgeSet tN.1) (e : ℕ) :
    S.hg.toHGraph.bd (S.hg.toHGraph.intComp (S.torsoEdgeSet tN.1 \ {ep}) e) =
      S.hg.toHGraph.edgeVerts (S.hg.toHGraph.intComp (S.torsoEdgeSet tN.1 \ {ep}) e) ∩
        S.hg.toHGraph.inc ep := by
  wr_set H := S.hg.toHGraph
  wr_set A := S.torsoEdgeSet tN.1 \ {ep} with hA
  have hTG := hV.torsoEdgeSet_sub ht
  have hAG : A ⊆ H.edges := Finset.sdiff_subset.trans hTG
  rw [H.bd_intComp_eq hAG e]
  ext v
  simp only [Finset.mem_inter]
  refine and_congr_right fun hvK => ⟨fun hvA => ?_, fun hvp => ?_⟩
  · obtain ⟨_, ⟨g, hgG, hgA, hvg⟩⟩ := HGraph.mem_bd.mp hvA
    by_cases hgT : g ∈ S.torsoEdgeSet tN.1
    · have : g = ep := by
        by_contra hne
        exact hgA (Finset.mem_sdiff.mpr ⟨hgT, by simpa using hne⟩)
      rw [← this]; exact hvg
    · exfalso
      obtain ⟨x, hx, hxh, hxe⟩ := hV.arena_edges_cover g hgG
      have hgx : g ∈ S.torsoEdgeSet x.1 :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hxh, hxe⟩)
      have hxt : x ≠ tN := fun h => hgT (h ▸ hgx)
      have hv1 : v ∈ S.torsoVertSet x.1 := HGraph.mem_edgeVerts.mpr ⟨g, hgx, hvg⟩
      obtain ⟨f, hfK, hvf⟩ := HGraph.mem_edgeVerts.mp hvK
      have hfT : f ∈ S.torsoEdgeSet tN.1 := (Finset.mem_sdiff.mp (H.intComp_subset A e hfK)).1
      have hv2 : v ∈ S.torsoVertSet tN.1 := HGraph.mem_edgeVerts.mpr ⟨f, hfT, hvf⟩
      exact Finset.disjoint_left.mp (hV.arena_verts_disj x tN hxt hx ht) hv1 hv2
  · obtain ⟨f, hfK, hvf⟩ := HGraph.mem_edgeVerts.mp hvK
    have hfA : f ∈ A := H.intComp_subset A e hfK
    exact HGraph.mem_bd.mpr ⟨⟨f, hfA, hAG hfA, hvf⟩, ⟨ep, hTG hep, by simp [A], hvp⟩⟩

/-- **From the arena to the torso.** A set of arena hyperedges of the torso of `t` that is
semi-internally connected in the arena is semi-internally connected in `torso(t)`, with its
hyperedges named by the neighbours of `t`. -/
theorem arena_sic_torso (hVA : S.ValidAdh G) {tN : S.ActiveNode}
    (ht : 2 ≤ S.activeTree.degree tN) {C : Finset ℕ} (hC : C ⊆ S.torsoEdgeSet tN.1)
    (hsic : S.hg.toHGraph.IsSemiInternallyConnected C) :
    (hVA.1.toSBD.torso tN).IsSemiInternallyConnected (C.image (arenaEdgeNbr hVA.1 tN ht)) := by
  have hV := hVA.1
  refine HGraph.isSemiInternallyConnected_image (X := S.torsoEdgeSet tN.1)
    (W := (S.torsoVertSet tN.1 : Set ℕ)) (ψ := fun lv => S.vGlob.getD lv 0)
    (arenaEdgeNbr_injOn hV ht) ?_ ?_ ?_ hC hsic
  · intro a ha b hb hab
    exact hV.arena_vGlob_inj tN ht a ha b hb hab
  · intro D hD v hv
    exact ((arena_bd_image_eq_torso_bd hVA ht hD).2.2.2.2 v hv).1
  · intro D hD
    exact ((arena_bd_image_eq_torso_bd hVA ht hD).2.2.1).symm

/-- **Lemma 9.1 on the sides of a torso.** If `C` is a set of hyperedges of the arena of an
internal node `t` that is semi-internally connected in the arena, and the side towards `t` of
the node at the other end of each hyperedge of `C` is semi-internally connected in `G`, then the
union of these sides is semi-internally connected in `G`. -/
theorem sic_biUnion_sides (hVA : S.ValidAdh G) (tN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree tN) {C : Finset ℕ} (hC : C ⊆ S.torsoEdgeSet tN.1)
    (hsic : S.hg.toHGraph.IsSemiInternallyConnected C)
    (hkids : ∀ e ∈ C, G.IsSemiInternallyConnected (sideOf G S (S.nbrOf e) tN.1)) :
    G.IsSemiInternallyConnected (C.biUnion fun e => sideOf G S (S.nbrOf e) tN.1) := by
  classical
  have hV := hVA.1
  wr_set f := arenaEdgeNbr hV tN ht with hf
  have hsubN : C.image f ⊆ hV.toSBD.tree.neighborFinset tN := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (arenaEdgeNbr_adj hV ht (hC he))
  have hnb : ∀ e ∈ C, S.nbrOf e = (f e).1 := fun e he => (arenaEdgeNbr_val hV ht (hC he)).symm
  have hside : ∀ u ∈ C.image f, G.IsSemiInternallyConnected (hV.toSBD.edgeSide u tN) := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    have h1 := hkids e he
    rwa [hnb e he, sideOf_eq hV] at h1
  have key := SuperbranchDecomp.expandTorso_isSemiInternallyConnected hV.toSBD ht hsubN
    (arena_sic_torso hVA ht hC hsic) hside
  have heq1 : hV.toSBD.expandTorso tN (C.image f) =
      (C.image f).biUnion fun s => hV.toSBD.edgeSide s tN := by
    unfold SuperbranchDecomp.expandTorso
    congr 1
    exact Finset.inter_eq_left.mpr hsubN
  convert key using 2
  exact (heq1.trans (biUnion_image_sides hV tN ht hC)).symm

end MinorDecomp
