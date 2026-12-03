module

public import MinorDecomp.Lean.TangleUnbrAlgoStarDegrees
import MinorDecomp.Lean.LocalSearchSplitMath

/-!
# Original hyperedge labels at the initial star's leaves

A noncenter active node is numbered `e+1` for a source edge `e`. The
initializer retains the supplied original edge label at that node. If the
label list enumerates the original hypergraph's edges without repetition,
this gives the leaf bijection required by the superbranch representation.
-/

public section

namespace MinorDecomp

/-- Every leaf of the initialized star has a source-edge index. -/
theorem ConnChipStarInitIn.result_leaf_index {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0) (hm : 3 ≤ x.loop.m)
    (z : (x.result q).ActiveNode) (hz : (x.result q).activeTree.degree z ≤ 1) :
    ∃ e < x.loop.m, z.1 = e+1 := by
  have hn := (x.result_degree_le_one_iff h hS hlabels hN hTE hzeroA hzeroN hm z).mp hz
  have hb := x.result_active_le h hlabels hzeroA z
  exact ⟨z.1-1,by wr_omega,by wr_omega⟩

/-- Every initialized leaf is labelled by an edge of the original hypergraph. -/
theorem ConnChipStarInitIn.result_leaf_mem {G : HGraph ℕ ℕ} {x : ConnChipStarInitIn}
    {q : ConnChipStarLoopState} (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hcover : x.edgeLabels.toFinset = G.edges)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0) (hm : 3 ≤ x.loop.m)
    (z : (x.result q).ActiveNode) (hz : (x.result q).activeTree.degree z ≤ 1) :
    (x.result q).nLeafEdge.getD z.1 0 ∈ G.edges := by
  obtain ⟨e,he,hze⟩ := x.result_leaf_index h hS hlabels hN hTE hzeroA hzeroN hm z hz
  rw [hze,x.result_leafLabel h hS (by wr_omega) (by wr_omega),← hcover]
  apply List.mem_toFinset.mpr
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact List.getElem_mem (by wr_omega)

/-- Distinct leaves retain distinct original hyperedge labels. -/
theorem ConnChipStarInitIn.result_leaf_inj {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hnd : x.edgeLabels.Nodup)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0) (hm : 3 ≤ x.loop.m)
    (z w : (x.result q).ActiveNode) (hz : (x.result q).activeTree.degree z ≤ 1)
    (hw : (x.result q).activeTree.degree w ≤ 1)
    (heq : (x.result q).nLeafEdge.getD z.1 0 = (x.result q).nLeafEdge.getD w.1 0) : z = w := by
  obtain ⟨e,he,hze⟩ := x.result_leaf_index h hS hlabels hN hTE hzeroA hzeroN hm z hz
  obtain ⟨f,hf,hwf⟩ := x.result_leaf_index h hS hlabels hN hTE hzeroA hzeroN hm w hw
  rw [hze,hwf,x.result_leafLabel h hS (by wr_omega) (by wr_omega),
    x.result_leafLabel h hS (by wr_omega) (by wr_omega)] at heq
  have hef := getD_inj_of_nodup hnd (by wr_omega) (by wr_omega) heq
  exact Subtype.ext (by wr_omega)

/-- Every original hyperedge labels one of the initialized leaves. -/
theorem ConnChipStarInitIn.result_leaf_surj {G : HGraph ℕ ℕ} {x : ConnChipStarInitIn}
    {q : ConnChipStarLoopState} (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hcover : x.edgeLabels.toFinset = G.edges)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0)
    {e : ℕ} (he : e ∈ G.edges) :
    ∃ z : (x.result q).ActiveNode,
      (x.result q).activeTree.degree z ≤ 1 ∧ (x.result q).nLeafEdge.getD z.1 0 = e := by
  rw [← hcover,List.mem_toFinset] at he
  obtain ⟨i,hi,hie⟩ := List.mem_iff_getElem.mp he
  have hcap : (x.result q).capN = x.loop.S.capN := by rw [x.result_eq h]; rfl
  let z : (x.result q).ActiveNode := ⟨i+1,by rw [hcap]; wr_omega,by
    rw [x.result_active h hlabels hzeroA (by wr_omega)]
    exact ite_eq_left (by wr_omega)⟩
  refine ⟨z,x.result_leaf_degree_le_one h hS hlabels hTE hzeroA hzeroN z (by change i+1 ≠ 0; wr_omega),?_⟩
  change (x.result q).nLeafEdge.getD (i+1) 0 = e
  rw [x.result_leafLabel h hS (by wr_omega) hi,List.getD_eq_getElem _ _ hi]
  exact hie

end MinorDecomp
