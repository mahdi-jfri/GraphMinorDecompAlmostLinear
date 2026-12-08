module

public import MinorDecomp.Lean.Defs
import MinorDecomp.Wram.FastArithHook

/-!
# Trees given by their edge lists

The programs of Section 5 write tree decompositions with new tree edges: Lemma 5.4 adds leaves,
and Lemma 5.11 joins each kept node to a kept ancestor. This file gives the facts about the tree
of such a decomposition that these proofs share.

* `TreeDecomp.card_edgeSet_tree`: when the edge list has no loop and no edge twice, the tree
  has as many edges as the list.
* `TreeDecomp.isTree_of_connected`: so a connected tree with one edge less than nodes is a tree.
* `TreeDecomp.connected_of_down`: the tree is connected when every node other than `0` is
  adjacent to a node with a smaller number.
* `TreeDecomp.treeEdges_length_succ`: the edge list of a tree decomposition has one edge less
  than nodes.
-/

public section

namespace MinorDecomp

namespace TreeDecomp

variable {D : TreeDecomp}

/-- The tree edge number `i`, as an edge of the tree. -/
private lemma tree_adj_of_getElem (hE : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2)
    (i : Fin D.treeEdges.length) :
    D.tree.Adj ⟨D.treeEdges[i].1, (hE _ (List.getElem_mem i.2)).1⟩
      ⟨D.treeEdges[i].2, (hE _ (List.getElem_mem i.2)).2.1⟩ :=
  ⟨fun h => (hE _ (List.getElem_mem i.2)).2.2 (congrArg Fin.val h),
    D.treeEdges[i], List.getElem_mem i.2, Or.inl ⟨rfl, rfl⟩⟩

/-- When the edge list has no loop and no edge twice, the tree has as many edges as the list. -/
lemma card_edgeSet_tree (hE : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2)
    (hN : (D.treeEdges.map fun e => s(e.1, e.2)).Nodup) :
    Nat.card D.tree.edgeSet = D.treeEdges.length := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have hc : (Finset.univ : Finset (Fin D.treeEdges.length)).card = D.tree.edgeFinset.card := by
    refine Finset.card_bij (fun (i : Fin D.treeEdges.length) _ => s(
        (⟨D.treeEdges[i].1, (hE _ (List.getElem_mem i.2)).1⟩ : Fin D.k),
        ⟨D.treeEdges[i].2, (hE _ (List.getElem_mem i.2)).2.1⟩)) ?_ ?_ ?_
    · intro i _
      rw [SimpleGraph.mem_edgeFinset]
      exact tree_adj_of_getElem hE i
    · intro i _ j _ hij
      have h := congrArg (Sym2.map Fin.val) hij
      simp only [Sym2.map_mk] at h
      have hi : (D.treeEdges.map fun e => s(e.1, e.2))[i.1]'(by simp) =
          (D.treeEdges.map fun e => s(e.1, e.2))[j.1]'(by simp) := by
        simp only [List.getElem_map]; exact h
      exact Fin.ext ((List.Nodup.getElem_inj_iff hN).mp hi)
    · intro z hz
      rw [SimpleGraph.mem_edgeFinset] at hz
      induction z using Sym2.ind with
      | h a b =>
        obtain ⟨-, e, he, hj⟩ := hz
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact congrArg₂ (fun x y => s(x, y)) (Fin.ext h1) (Fin.ext h2)
        · rw [Sym2.eq_swap]
          exact congrArg₂ (fun x y => s(x, y)) (Fin.ext h2) (Fin.ext h1)
  rw [← hc, Finset.card_univ, Fintype.card_fin]

/-- A connected tree whose edge list has one edge less than nodes, with no loop and no edge
twice, is a tree. -/
lemma isTree_of_connected (hE : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2)
    (hN : (D.treeEdges.map fun e => s(e.1, e.2)).Nodup) (hC : D.tree.Connected)
    (hlen : D.treeEdges.length + 1 = D.k) : D.tree.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hC, ?_⟩
  rw [Nat.card_fin, card_edgeSet_tree hE hN]
  exact hlen

/-- The edge list of a tree decomposition has one edge less than nodes. -/
lemma treeEdges_length_succ {G : Graph} (hD : D.IsTreeDecomposition G) :
    D.treeEdges.length + 1 = D.k := by
  classical
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hD.2.2.1).2
  rw [Nat.card_fin, card_edgeSet_tree hD.1 hD.2.1] at hcard
  exact hcard

/-- The tree is connected when every node other than `0` is adjacent to a node with a smaller
number: by induction on the number, every node is reachable from `0`. -/
lemma connected_of_down (hk : 0 < D.k)
    (h : ∀ x : Fin D.k, 0 < x.1 → ∃ y : Fin D.k, y.1 < x.1 ∧ D.tree.Adj x y) :
    D.tree.Connected := by
  have hreach : ∀ m, ∀ x : Fin D.k, x.1 = m → D.tree.Reachable ⟨0, hk⟩ x := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx
      by_cases h0 : x.1 = 0
      · have : x = ⟨0, hk⟩ := Fin.ext h0
        rw [this]
      · obtain ⟨y, hy, hadj⟩ := h x (Nat.pos_of_ne_zero h0)
        exact (ih y.1 (hx ▸ hy) y rfl).trans hadj.symm.reachable
  have : Nonempty (Fin D.k) := ⟨⟨0, hk⟩⟩
  exact ⟨fun a b => (hreach a.1 a rfl).symm.trans (hreach b.1 b rfl)⟩

end TreeDecomp

end MinorDecomp
