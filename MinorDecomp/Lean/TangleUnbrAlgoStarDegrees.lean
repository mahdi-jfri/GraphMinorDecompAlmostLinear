module

public import MinorDecomp.Lean.TangleUnbrAlgoStarTree

/-!
# Leaf and internal-node degrees of the initial star

Each noncenter active node has at most the center as a neighbor. With at
least three source edges, the center has three distinct leaf neighbors.
These facts give the supercubic condition and identify the leaves and the
unique internal node required by the initial superbranch decomposition.
-/

public section

namespace MinorDecomp

/-- Each noncenter node of the initialized star has degree at most one. -/
theorem ConnChipStarInitIn.result_leaf_degree_le_one {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0)
    (z : (x.result q).ActiveNode) (hz : z.1 ≠ 0) : (x.result q).activeTree.degree z ≤ 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_one.mpr
  intro u hu v hv
  rw [SimpleGraph.mem_neighborFinset,x.result_adj_iff h hS hlabels hTE hzeroA hzeroN] at hu hv
  exact Subtype.ext (by wr_omega)

/-- With at least three source edges, the center has at least three distinct
leaf neighbors. -/
theorem ConnChipStarInitIn.result_center_degree_ge_three {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0) (hm : 3 ≤ x.loop.m)
    (z : (x.result q).ActiveNode) (hz : z.1 = 0) : 3 ≤ (x.result q).activeTree.degree z := by
  classical
  have hcap : (x.result q).capN = x.loop.S.capN := by rw [x.result_eq h]; rfl
  let leaf : Fin 3 → (x.result q).ActiveNode := fun j => ⟨j.1+1,
    by rw [hcap]; have := j.2; wr_omega,
    by rw [x.result_active h hlabels hzeroA (by have := j.2; wr_omega)]
       exact ite_eq_left (by have := j.2; wr_omega)⟩
  have hinj : Function.Injective leaf := by
    intro a b hab
    apply Fin.ext
    have hv := congrArg Subtype.val hab
    change a.1+1 = b.1+1 at hv
    wr_omega
  have hsub : Finset.univ.image leaf ⊆ (x.result q).activeTree.neighborFinset z := by
    intro u hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    rw [SimpleGraph.mem_neighborFinset,x.result_adj_iff h hS hlabels hTE hzeroA hzeroN]
    exact Or.inl ⟨hz,by change j.1+1 ≠ 0; wr_omega⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin,
    SimpleGraph.card_neighborFinset_eq_degree] at hc
  exact hc

/-- For at least three source edges, the initialized active tree is supercubic. -/
theorem ConnChipStarInitIn.result_supercubic {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0) (hm : 3 ≤ x.loop.m)
    (z : (x.result q).ActiveNode) :
    (x.result q).activeTree.degree z ≤ 1 ∨ 3 ≤ (x.result q).activeTree.degree z := by
  by_cases hz : z.1 = 0
  · exact Or.inr (x.result_center_degree_ge_three h hS hlabels hN hTE hzeroA hzeroN hm z hz)
  · exact Or.inl (x.result_leaf_degree_le_one h hS hlabels hTE hzeroA hzeroN z hz)

/-- The leaves of the initialized star are exactly its noncenter nodes. -/
theorem ConnChipStarInitIn.result_degree_le_one_iff {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0) (hm : 3 ≤ x.loop.m)
    (z : (x.result q).ActiveNode) : (x.result q).activeTree.degree z ≤ 1 ↔ z.1 ≠ 0 := by
  constructor
  · intro hd hz
    have := x.result_center_degree_ge_three h hS hlabels hN hTE hzeroA hzeroN hm z hz
    wr_omega
  · exact x.result_leaf_degree_le_one h hS hlabels hTE hzeroA hzeroN z

/-- The center is the initialized star's unique internal node. -/
theorem ConnChipStarInitIn.result_internal_iff {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0) (hm : 3 ≤ x.loop.m)
    (z : (x.result q).ActiveNode) : 2 ≤ (x.result q).activeTree.degree z ↔ z.1 = 0 := by
  constructor
  · intro hd
    by_contra hz
    have := x.result_leaf_degree_le_one h hS hlabels hTE hzeroA hzeroN z hz
    wr_omega
  · intro hz
    have := x.result_center_degree_ge_three h hS hlabels hN hTE hzeroA hzeroN hm z hz
    wr_omega

end MinorDecomp
