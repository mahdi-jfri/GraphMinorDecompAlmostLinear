module

public import MinorDecomp.Lean.ML45Bound
public import MinorDecomp.Lean.MainLemmaSpecs
import MinorDecomp.Wram.FastArithHook

/-!
# The conditions of the stage of Main Lemma 4.5 and of `tangleUnbrMain`

The stage spec of Main Lemma 4.5 (`ml45Spec`) states its input `MixedOut` and its output `SAPre`
on the decomposition `hVA.1.toSBD` that the store represents. The program `tangleUnbrMain`
states them on the store itself: its nodes `S.ActiveNode`, its tree `S.activeTree`, and the
torso of a node `t` as the hypergraph `S.torsoHGraph t` on local vertex names. This file turns
one form into the other.

The two forms differ in two ways. First, the degree of a node may be counted with different
instances of `Fintype`, which give the same number (`activeTree_degree_inst`). Second, the store
keeps a copy of each torso on local names, so unbreakability must be carried over to the copy
(`torsoHGraph_isUnbreakable_of_torso`).
-/

@[expose] public section

namespace MinorDecomp

open SBDState HGraph

/-- **The torso of a node in the store is unbreakable when its torso in the decomposition is.**
The store keeps the torso of an internal node `t` as the hypergraph `torsoHGraph t` on local
vertex names. It is a copy of the torso `torso(t)` of the decomposition: the edge `e` goes to the
neighbour `arenaEdgeNbr e` of `t` across it, and the local vertex `lv` goes to its name `vGlob[lv]`
in `G`. Both maps are one-to-one on the torso (`arenaEdgeNbr_injOn`, `arena_vGlob_inj`), the
edge map is onto (`arenaEdgeNbr_image_all`), and the vertices of `e` go to the adhesion of that
neighbour (`arena_inc_image_eq_adh`). So the copy keeps unbreakability
(`connChipCopy_isUnbreakable`). -/
theorem torsoHGraph_isUnbreakable_of_torso {G : HGraph ℕ ℕ} {S : SBDState}
    (hVA : S.ValidAdh G) {t : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree t) {s k : ℕ}
    (hun : (hVA.1.toSBD.torso t).IsUnbreakable s k) :
    (S.torsoHGraph t.1).IsUnbreakable s k := by
  refine connChipCopy_isUnbreakable (em := arenaEdgeNbr hVA.1 t ht)
    (vm := fun lv => S.vGlob.getD lv 0) ?_ ?_ ?_ ?_ hun
  · exact arenaEdgeNbr_image_all hVA.1 ht
  · exact arenaEdgeNbr_injOn hVA.1 ht
  · rw [SBDState.torsoHGraph_verts]
    intro a ha b hb hab
    exact hVA.1.arena_vGlob_inj t ht a ha b hb hab
  · intro e he
    rw [SBDState.torsoHGraph_inc_of_mem he]
    exact arena_inc_image_eq_adh hVA ht he

/-- **The input of Main Lemma 4.5 in the form of `tangleUnbrMain`**: from `MixedOut`, the
internal separations are mixed-`k`-well-linked, each node has at most one neighbour across which
the side is not well-linked, the torsos in the store are `(s, k)`-unbreakable
(`torsoHGraph_isUnbreakable_of_torso`), and the adhesions have at most `2k` vertices. -/
theorem mixedOut_mainPre {G : HGraph ℕ ℕ} {S : SBDState} {k s : ℕ} (h : MixedOut G k s S) :
    ∃ hVA : S.ValidAdh G, S.AllIntSepMixedKWL G hVA.1 k ∧
      (∀ u : S.ActiveNode, S.AtMostOneNonWLNbr G hVA.1 u) ∧
      (∀ u : S.ActiveNode, 2 ≤ S.activeTree.degree u →
        (S.torsoHGraph u.1).IsUnbreakable s k) ∧
      hVA.1.toSBD.adhSize ≤ 2 * k := by
  obtain ⟨hVA, hMix, hOne, hUnbr, hAdh⟩ := h
  refine ⟨hVA, fun x y hxy hx hy => ?_, fun u v₁ v₂ h1 h2 hn1 hn2 => ?_, fun u hu => ?_, hAdh⟩
  · refine hMix x y hxy ?_ ?_
    · convert hx using 1; exact activeTree_degree_inst _ _ _
    · convert hy using 1; exact activeTree_degree_inst _ _ _
  · exact hOne u v₁ v₂ h1.symm h2.symm hn1 hn2
  · refine torsoHGraph_isUnbreakable_of_torso hVA hu (hUnbr u ?_)
    convert hu using 1; exact activeTree_degree_inst _ _ _

/-- **The output of `tangleUnbrMain` is the input `SAPre` of Main Lemma 4.6**: both state that
the internal separations are mixed-`k`-well-linked, the torsos are `k`-tangle-unbreakable, and
the adhesions have at most `2k` vertices. -/
theorem mainPost_sAPre {G : HGraph ℕ ℕ} {S : SBDState} {k : ℕ}
    (h : ∃ hVA : S.ValidAdh G, S.AllIntSepMixedKWL G hVA.1 k ∧
      (∀ z : S.ActiveNode, 2 ≤ S.activeTree.degree z →
        (hVA.1.toSBD.torso z).IsTangleUnbreakable k) ∧
      hVA.1.toSBD.adhSize ≤ 2 * k) :
    SAPre G k S := by
  obtain ⟨hVA, hMix, hTU, hAdh⟩ := h
  refine ⟨hVA, fun x y hxy hx hy => ?_, fun t ht => ?_, hAdh⟩
  · refine hMix x y hxy ?_ ?_
    · convert hx using 1; exact activeTree_degree_inst _ _ _
    · convert hy using 1; exact activeTree_degree_inst _ _ _
  · refine hTU t ?_
    convert ht using 1; exact activeTree_degree_inst _ _ _

/-- The degree `vDeg[v]` of a vertex slot of a valid hypergraph store is at most the number of
edges, since it counts the edges at `v` (`vDeg_eq_card_incEdges`). -/
lemma HGState.Valid.vDeg_le_numEdges {S : HGState} (hV : S.Valid) {v : ℕ} (hv : v < S.capV) :
    S.vDeg.getD v 0 ≤ S.numEdges := by
  rw [hV.vDeg_eq_card_incEdges hv, hV.numEdges_eq]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end MinorDecomp
