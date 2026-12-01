module

public import MinorDecomp.Lean.TangleUnbrAlgoCopyLabels

/-!
# Structural bounds through a chip contraction

Claim 1 in the proof of Korhonen's Lemma 11.4 maintains unbreakability and
torso rank after each split. Expanding a separation of a contracted graph
preserves its order, and can only enlarge the vertex sets on its two sides.
The only new edge is the chip boundary, so its size bounds the new rank.
-/

public section

namespace MinorDecomp

open HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

private theorem contract_edgeVerts_subset {G : HGraph V E} {C : Finset E}
    {B : Finset (Option E)} :
    (G.contractSet C).edgeVerts B ⊆ G.edgeVerts (expandSet C B) := by
  intro v hv
  obtain ⟨x,hx,hvx⟩ := mem_edgeVerts.mp hv
  cases x with
  | none =>
    obtain ⟨⟨e,heC,_,hve⟩,_⟩ := mem_bd.mp hvx
    exact mem_edgeVerts.mpr ⟨e,mem_expandSet.mpr (Or.inl ⟨hx,heC⟩),hve⟩
  | some e =>
    exact mem_edgeVerts.mpr ⟨e,mem_expandSet.mpr (Or.inr hx),hvx⟩

/-- Claim 1 of Lemma 11.4: contracting an edge set preserves
`(s,k)`-unbreakability, as each small-order separation expands to one of
the original graph with at least as many vertices on each side. -/
theorem HGraph.IsUnbreakable.contractSet {G : HGraph V E} {C : Finset E} {s k : ℕ}
    (hun : G.IsUnbreakable s k) (hC : C ⊆ G.edges) :
    (G.contractSet C).IsUnbreakable s k := by
  intro B hB hlam
  have hExpand := expandSet_subset_edges hC hB
  have hOrder : G.lam (expandSet C B) < k := by rwa [lam_contractSet hC hB] at hlam
  rcases hun (expandSet C B) hExpand hOrder with h | h
  · left
    rw [Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts hExpand)] at h
    rw [Finset.inter_eq_left.mpr ((G.contractSet C).edgeVerts_subset_verts hB)]
    exact lt_of_le_of_lt (Finset.card_le_card contract_edgeVerts_subset) h
  · right
    rw [Finset.inter_eq_left.mpr (G.edgeVerts_subset_verts (G.compl_subset _))] at h
    rw [Finset.inter_eq_left.mpr
      ((G.contractSet C).edgeVerts_subset_verts ((G.contractSet C).compl_subset _))]
    have hSub := contract_edgeVerts_subset (G := G) (C := C)
      (B := (G.contractSet C).compl B)
    rw [expandSet_compl hC hB] at hSub
    exact lt_of_le_of_lt (Finset.card_le_card hSub) h

/-- Claim 1 of Lemma 11.4: if the chip boundary has size at most `r`, and
the old rank is at most `r`, then the contracted graph's rank is at most `r`. -/
theorem connChipContract_rank_le {G : HGraph V E} {C : Finset E} {r : ℕ}
    (hr : G.rank ≤ r) (hbd : G.lam C ≤ r) : (G.contractSet C).rank ≤ r := by
  apply Finset.sup_le
  intro x hx
  cases x with
  | none => exact hbd
  | some e =>
    have he := (mem_compl.mp (some_mem_contractSet.mp hx)).1
    exact (Finset.le_sup (f := fun e => (G.inc e).card) he).trans hr

/-- In-place contraction creates no vertex outside the original graph.
The old vertex-label map therefore remains injective on the updated store. -/
theorem connChipContract_verts_subset {G K : HGraph ℕ ℕ} {C : Finset ℕ} {eNew : ℕ}
    (hEdges : K.edges = insert eNew (G.edges \ C))
    (hIncNew : K.inc eNew = G.bd C)
    (hIncOld : ∀ e ∈ G.edges \ C, K.inc e = G.inc e) : K.verts ⊆ G.verts := by
  intro v hv
  obtain ⟨e,he,hve⟩ := HGraph.mem_verts.mp hv
  rw [hEdges] at he
  rcases Finset.mem_insert.mp he with rfl | he
  · rw [hIncNew] at hve
    exact G.bd_subset_verts C hve
  · rw [hIncOld e he] at hve
    exact G.inc_subset_verts (Finset.mem_sdiff.mp he).1 hve

/-- Claim 1 of Lemma 11.4 for the actual in-place contraction output. The
new natural-number edge ID labels the boundary edge `none` in the abstract
contraction. Every surviving edge and vertex keeps its original label. -/
theorem connChipContract_properties {G K : HGraph ℕ ℕ} {C : Finset ℕ}
    {eNew s k r : ℕ}
    (hNew : eNew ∉ G.edges)
    (hEdges : K.edges = insert eNew (G.edges \ C))
    (hIncNew : K.inc eNew = G.bd C)
    (hIncOld : ∀ e ∈ G.edges \ C, K.inc e = G.inc e)
    (hC : C ⊆ G.edges) (hun : G.IsUnbreakable s k)
    (hr : G.rank ≤ r) (hbd : G.lam C ≤ r) :
    K.IsUnbreakable s k ∧ K.rank ≤ r := by
  let em : ℕ → Option ℕ := fun e => if e = eNew then none else some e
  have hImageOld : (G.edges \ C).image em = (G.edges \ C).image some := by
    apply Finset.image_congr
    intro e he
    have hne : e ≠ eNew := fun h => hNew (h ▸ (Finset.mem_sdiff.mp he).1)
    exact ite_eq_right hne
  have hImage : K.edges.image em = (G.contractSet C).edges := by
    rw [hEdges,Finset.image_insert,hImageOld]
    simp only [em,ite_eq_left rfl,HGraph.contractSet]
  have hInj : Set.InjOn em K.edges := by
    intro a ha b hb heq
    by_cases ha' : a = eNew <;> by_cases hb' : b = eNew <;> simp_all [em]
  have hInc : ∀ e ∈ K.edges,
      (K.inc e).image id = (G.contractSet C).inc (em e) := by
    intro e he
    by_cases hne : e = eNew
    · subst e
      simpa only [em,ite_eq_left rfl,HGraph.contractSet,Finset.image_id] using hIncNew
    · have heOld : e ∈ G.edges \ C := by
        rw [hEdges] at he
        exact (Finset.mem_insert.mp he).resolve_left hne
      simpa only [em,ite_eq_right hne,HGraph.contractSet,Finset.image_id] using hIncOld e heOld
  have hVertices : Set.InjOn (id : ℕ → ℕ) (K.verts : Set ℕ) := fun _ _ _ _ h => h
  exact ⟨connChipCopy_isUnbreakable hImage hInj hVertices hInc (hun.contractSet hC),
    (connChipCopy_rank_le hImage hVertices hInc).trans (connChipContract_rank_le hr hbd)⟩

end MinorDecomp
