module

public import MinorDecomp.Lean.SBDSplitValid
public import MinorDecomp.Lean.SBDSplitFamily
import MinorDecomp.Lean.TDToSBDTree
import MinorDecomp.Lean.UpWL
import MinorDecomp.Lean.DownWLTorso
import MinorDecomp.Lean.SmallAdhesionStep
import MinorDecomp.Lean.SBDContractValid
import MinorDecomp.Wram.FastArithHook

/-!
# The sides of the stored decomposition across a split (Lemma 9.9, Case 3)

Lemma 9.9 keeps the invariant that `ℒ(x→p)` is well-linked for every node `x` outside the prefix
`P`, with `p` the parent of `x`. The program names nodes by their numbers in the store, and these
numbers stay the same across the operations of Section 8. This file names the side `ℒ(x→p)` by the
numbers of `x` and `p` (`sideOf`), and proves what a split of Lemma 8.2 does to the sides:

* an edge `xp` other than the new one keeps its side (`IsSplitState.unsplit_side`), by
  `isSplitOf_edgeSide_eq`;
* the side of the new node `t_C` towards `t` is the union of the sides towards `t` of the
  neighbours of `t` in `C` (`IsSplitState.sideOf_new_eq`, by `isSplitOf_edgeSide_new`);
* this union is well-linked when `C` is well-linked in the arena and these sides are well-linked
  (`wl_biUnion_sides`). This is the transitivity of well-linkedness of the proof of Lemma 9.9
  (Lemma 6.3 for torsos, `expandTorso_isWellLinked_of_mem`).
-/

public section

namespace MinorDecomp

namespace SBDState

open Classical in
/-- The side `ℒ(x→p)` (Korhonen, Section 3.2) of the edge from the node numbered `x` to the node
numbered `p` in the decomposition stored in `S`: the hyperedges of `G` at the leaves on the side
of `x`. It is empty when `S` is not valid or `x` or `p` is not an active node. -/
noncomputable def sideOf (G : HGraph ℕ ℕ) (S : SBDState) (x p : ℕ) : Finset ℕ :=
  if h : S.Valid G ∧ x < S.capN ∧ S.nActive.getD x 0 = 1 ∧ p < S.capN ∧ S.nActive.getD p 0 = 1
  then h.1.toSBD.edgeSide ⟨x, h.2.1, h.2.2.1⟩ ⟨p, h.2.2.2.1, h.2.2.2.2⟩
  else ∅

lemma sideOf_eq {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G) (x p : S.ActiveNode) :
    sideOf G S x.1 p.1 = hV.toSBD.edgeSide x p := by
  unfold sideOf
  rw [dif_pos ⟨hV, x.2.1, x.2.2, p.2.1, p.2.2⟩]

/-- The number of the node at the other end of the arena hyperedge `e` of a torso. -/
@[expose] def nbrOf (S : SBDState) (e : ℕ) : ℕ := S.hNode.getD (S.hOpp.getD (S.eToH.getD e 0) 0) 0

end SBDState

open SBDState

variable {G : HGraph ℕ ℕ} {S S' : SBDState} {t : ℕ} {C mapOut : List ℕ}

lemma biUnion_image_sides (hV : S.Valid G) (tN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree tN) {C : Finset ℕ} (hC : C ⊆ S.torsoEdgeSet tN.1) :
    ((C.image (arenaEdgeNbr hV tN ht)).biUnion fun s => hV.toSBD.edgeSide s tN) =
      C.biUnion fun e => sideOf G S (S.nbrOf e) tN.1 := by
  classical
  have hnb : ∀ e ∈ C, sideOf G S (S.nbrOf e) tN.1 = hV.toSBD.edgeSide (arenaEdgeNbr hV tN ht e) tN :=
    fun e he => by
      have h1 : S.nbrOf e = (arenaEdgeNbr hV tN ht e).1 := (arenaEdgeNbr_val hV ht (hC he)).symm
      rw [h1]; exact sideOf_eq hV _ _
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_biUnion.mpr ⟨e, he, by rw [hnb e he]; exact hxs⟩
  · intro hx
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ he, by rw [← hnb e he]; exact hxe⟩

/-- **The sides of the unsplit neighbours.** Across a split of Lemma 8.2 of `t` by `C`, a
hyperedge `e` of the arena of `t` outside `C` stays in the arena of `t`, with the same node at its
other end and the same side of that node towards `t`. -/
theorem IsSplitState.unsplit_side (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C mapOut)
    {e : ℕ} (heT : e ∈ S.torsoEdgeSet t) (heNot : e ∉ C) :
    e ∈ S'.torsoEdgeSet t ∧ S'.nbrOf e = S.nbrOf e ∧
      sideOf G S' (S'.nbrOf e) t = sideOf G S (S.nbrOf e) t := by
  obtain ⟨hV', tCN', tN', π, htC, htN, hπ, -, hSO⟩ := isSplitState_valid hVA hSp
  have h := isSplitState_unsplit_edge hVA hSp htC htN hπ hSO heT heNot
  obtain ⟨h1, -, -, h4, h5⟩ := h
  let t0 : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht0 : 2 ≤ S.activeTree.degree t0 := hSO.deg_t
  have ht' : 2 ≤ S'.activeTree.degree tN' := hSO.contracted.deg_v
  have h1' : e ∈ S'.torsoEdgeSet tN'.1 := by rw [htN]; exact h1
  have hn' : S'.nbrOf e = (arenaEdgeNbr hV' tN' ht' e).1 := (arenaEdgeNbr_val hV' ht' h1').symm
  have hn0 : S.nbrOf e = (arenaEdgeNbr hVA.1 t0 ht0 e).1 :=
    (arenaEdgeNbr_val hVA.1 (tN := t0) ht0 heT).symm
  refine ⟨h1, by rw [hn', hn0]; exact h4, ?_⟩
  have e1 : sideOf G S' (S'.nbrOf e) t = hV'.toSBD.edgeSide (arenaEdgeNbr hV' tN' ht' e) tN' := by
    rw [hn', ← sideOf_eq hV', htN]
  have e2 : sideOf G S (S.nbrOf e) t = hVA.1.toSBD.edgeSide (arenaEdgeNbr hVA.1 t0 ht0 e) t0 := by
    rw [hn0, ← sideOf_eq hVA.1]
  rw [e1, e2]
  exact h5

/-- **The side of a new node.** After a split of Lemma 8.2 of `t` by `C`, the side of the new
node towards `t` is the union of the sides towards `t` of the neighbours of `t` along `C`. -/
theorem IsSplitState.sideOf_new_eq (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C mapOut) :
    sideOf G S' S.nodeNext t = C.toFinset.biUnion fun e => sideOf G S (S.nbrOf e) t := by
  classical
  obtain ⟨hV', tCN', tN', π, htC, htN, -, -, hSO⟩ := isSplitState_valid hVA hSp
  let t0 : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht0 : 2 ≤ S.activeTree.degree t0 := hSO.deg_t
  have e0 : sideOf G S' S.nodeNext t = sideOf G S' tCN'.1 tN'.1 := by rw [htC, htN]
  have hCsub : C.toFinset ⊆ S.torsoEdgeSet t0.1 := fun e he => hSp.C_sub e (List.mem_toFinset.mp he)
  rw [e0, sideOf_eq hV' tCN' tN', SuperbranchDecomp.isSplitOf_edgeSide_new hSO]
  exact biUnion_image_sides hVA.1 t0 ht0 hCsub

/-- **Lemma 6.3 on the sides of a torso.** If `C` is a set of hyperedges of the arena of an
internal node `t` that is well-linked in the arena, and the side towards `t` of the node at the
other end of each hyperedge of `C` is well-linked in `G`, then the union of these sides is
well-linked in `G`. -/
theorem wl_biUnion_sides (hVA : S.ValidAdh G) (tN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree tN) {C : Finset ℕ} (hC : C ⊆ S.torsoEdgeSet tN.1)
    (hwlC : S.hg.toHGraph.IsWellLinked C)
    (hkids : ∀ e ∈ C, G.IsWellLinked (sideOf G S (S.nbrOf e) tN.1)) :
    G.IsWellLinked (C.biUnion fun e => sideOf G S (S.nbrOf e) tN.1) := by
  classical
  have hV := hVA.1
  wr_set f := arenaEdgeNbr hV tN ht with hf
  have hsubN : C.image f ⊆ hV.toSBD.tree.neighborFinset tN := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (arenaEdgeNbr_adj hV ht (hC he))
  have hnb : ∀ e ∈ C, S.nbrOf e = (f e).1 := fun e he => (arenaEdgeNbr_val hV ht (hC he)).symm
  have hwl : ∀ u ∈ C.image f, G.IsWellLinked (hV.toSBD.edgeSide u tN) := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    have h1 := hkids e he
    rwa [hnb e he, sideOf_eq hV] at h1
  have key := SuperbranchDecomp.expandTorso_isWellLinked_of_mem hV.toSBD ht hsubN hwl
    (arena_isWellLinked_torso hVA ht hC hwlC)
  have heq1 : hV.toSBD.expandTorso tN (C.image f) =
      (C.image f).biUnion fun s => hV.toSBD.edgeSide s tN := by
    unfold SuperbranchDecomp.expandTorso
    congr 1
    exact Finset.inter_eq_left.mpr hsubN
  convert key using 2
  exact (heq1.trans (biUnion_image_sides hV tN ht hC)).symm

end MinorDecomp
