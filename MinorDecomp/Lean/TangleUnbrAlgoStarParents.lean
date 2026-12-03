module

public import MinorDecomp.Lean.TangleUnbrAlgoStarTree

/-!
# Root and parent pointers of the initial star

The initialized root is the center numbered zero. Each other active node
has the tree edge with its own number as parent edge. Its opposite endpoint
is the center, so the root lies in the branch reached through that edge.
This proves the parent-pointer condition needed by the stored superbranch
representation of Lemma 11.4's initial decomposition.
-/

@[expose] public section

namespace MinorDecomp

/-- The active center node of the initialized star. -/
def ConnChipStarInitIn.center (x : ConnChipStarInitIn) (q : ConnChipStarLoopState)
    (h : ConnChipStarLoopInv x.prepared q) (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0) : (x.result q).ActiveNode := by
  refine ⟨0,?_,?_⟩
  · rw [x.result_eq h]
    change 0 < x.loop.S.capN
    wr_omega
  · rw [x.result_active h hlabels hzeroA (by wr_omega)]
    exact ite_eq_left (Nat.zero_le _)

/-- Every noncenter node has a parent edge to the root, and that edge's
root-side branch contains the center. -/
theorem ConnChipStarInitIn.result_parent_facts {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0)
    (z : (x.result q).ActiveNode) (hz : z.1 ≠ 0) :
    let R := x.result q
    let c := x.center q h hlabels hN hzeroA
    let te := R.nParEdge.getD z.1 0
    R.isActiveTE te ∧ R.activeTree.Adj z c ∧
    ((R.hNode.getD (2*te) 0 = z.1 ∧ R.hNode.getD (2*te+1) 0 = c.1) ∨
      (R.hNode.getD (2*te) 0 = c.1 ∧ R.hNode.getD (2*te+1) 0 = z.1)) ∧
    c ∈ treeBranch R.activeTree z c := by
  dsimp only
  have hb := x.result_active_le h hlabels hzeroA z
  obtain ⟨e,he,hze⟩ : ∃ e < x.loop.m, z.1 = e+1 := ⟨z.1-1,by wr_omega,by wr_omega⟩
  have hpar : (x.result q).nParEdge.getD z.1 0 = e+1 := by
    rw [hze]
    exact x.result_leafParent h hS hlabels hN he
  rw [hpar]
  have hc : (x.center q h hlabels hN hzeroA).1 = 0 := rfl
  have hadj : (x.result q).activeTree.Adj z (x.center q h hlabels hN hzeroA) :=
    (x.result_adj_iff h hS hlabels hTE hzeroA hzeroN _ _).mpr (Or.inr ⟨hz,hc⟩)
  refine ⟨(x.result_isActiveTE_iff h hS hlabels hTE).mpr ⟨by wr_omega,by wr_omega⟩,hadj,
    Or.inr ⟨?_,?_⟩,adj_mem_treeBranch (x.result_isTree h hS hlabels hN hTE hzeroA hzeroN) hadj⟩
  · rw [x.result_centerEndpoint h hzeroN,hc]
  · rw [x.result_leafEndpoint h hS hlabels hTE he,hze]

end MinorDecomp
