module

public import MinorDecomp.Lean.TangleUnbrAlgoStarDLL
public import MinorDecomp.Lean.TangleUnbrAlgoStarEdges
public import MinorDecomp.Lean.TangleUnbrAlgoStarNodes

/-!
# Stored half-edge incidence at every initial-star node

The center traversal lists the even half-edges and each leaf traversal lists
its odd half-edge. The endpoint arrays show that these are precisely the
active half-edges at that node. Paired half-edges lead to distinct neighbors.
Together these facts establish the entire `node_dll` condition of the stored
superbranch representation for the initialization in Lemma 11.4.
-/

public section

namespace MinorDecomp

/-- The initialized star satisfies all stored node-DLL conditions: list
validity, degree, incidence coverage, and absence of repeated neighbors. -/
theorem ConnChipStarInitIn.result_node_dll {x : ConnChipStarInitIn} {q : ConnChipStarLoopState}
    (h : ConnChipStarLoopInv x.prepared q) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE) (hm : 1 ≤ x.loop.m)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroHN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroNx : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0)
    {t : ℕ} (ht : t < (x.result q).capN) (hact : (x.result q).nActive.getD t 0 = 1) :
    ValidDLL ((x.result q).nEdgeHead.getD t 0) (x.result q).hPrev (x.result q).hNext
      (2*(x.result q).teNext) ((x.result q).nodeHalfEdges t) ∧
    ((x.result q).nodeHalfEdges t).length = (x.result q).nDeg.getD t 0 ∧
    (∀ a, a ∈ (x.result q).nodeHalfEdges t ↔
      (x.result q).isActiveH a ∧ (x.result q).hNode.getD a 0 = t) ∧
    (∀ a ∈ (x.result q).nodeHalfEdges t, ∀ b ∈ (x.result q).nodeHalfEdges t,
      (x.result q).hNode.getD ((x.result q).hOpp.getD a 0) 0 =
        (x.result q).hNode.getD ((x.result q).hOpp.getD b 0) 0 → a = b) := by
  have htN := x.result_active_le h hlabels hzeroA (⟨t,ht,hact⟩ : (x.result q).ActiveNode)
  change t ≤ x.loop.m at htN
  have hcenter := x.result_centerHalfEdges h hS hlabels hN hTE hm hzeroP hzeroNx
  have hleaf := fun {e} (he : e < x.loop.m) =>
    x.result_leafHalfEdges h hS hlabels hN hTE hzeroP hzeroNx he
  by_cases ht0 : t = 0
  · subst t
    refine ⟨?_,?_,?_,?_⟩
    · rw [hcenter]
      exact x.result_centerDLL h hS hlabels hN hTE hm hzeroP hzeroNx
    · rw [hcenter,x.result_centerDegree h hS hlabels hN]
      simp
    · intro a
      rw [hcenter,List.mem_map,x.result_isActiveH_iff h hS hlabels hTE]
      constructor
      · rintro ⟨e,he,rfl⟩
        exact ⟨⟨e,List.mem_range.mp he,Or.inl rfl⟩,x.result_centerEndpoint h hzeroHN⟩
      · rintro ⟨⟨e,he,rfl | rfl⟩,hn⟩
        · exact ⟨e,List.mem_range.mpr he,rfl⟩
        · rw [x.result_leafEndpoint h hS hlabels hTE he] at hn
          wr_omega
    · intro a ha b hb hab
      rw [hcenter,List.mem_map] at ha hb
      obtain ⟨ea,hea,rfl⟩ := ha
      obtain ⟨eb,heb,rfl⟩ := hb
      have hea' := List.mem_range.mp hea
      have heb' := List.mem_range.mp heb
      rw [x.result_centerOpp h hS hlabels hTE hea',x.result_centerOpp h hS hlabels hTE heb',
        x.result_leafEndpoint h hS hlabels hTE hea',x.result_leafEndpoint h hS hlabels hTE heb'] at hab
      wr_omega
  · obtain ⟨e,rfl⟩ : ∃ e, t = e+1 := ⟨t-1,by wr_omega⟩
    have he : e < x.loop.m := by wr_omega
    refine ⟨?_,?_,?_,?_⟩
    · rw [hleaf he]
      exact x.result_leafDLL h hS hlabels hN hzeroP hzeroNx he
    · rw [hleaf he,x.result_leafDegree h hS hlabels hN he]
      rfl
    · intro a
      rw [hleaf he,List.mem_singleton,x.result_isActiveH_iff h hS hlabels hTE]
      constructor
      · rintro rfl
        exact ⟨⟨e,he,Or.inr rfl⟩,x.result_leafEndpoint h hS hlabels hTE he⟩
      · rintro ⟨⟨f,hf,rfl | rfl⟩,hn⟩
        · rw [x.result_centerEndpoint h hzeroHN] at hn
          wr_omega
        · rw [x.result_leafEndpoint h hS hlabels hTE hf] at hn
          rw [show f = e by wr_omega]
    · intro a ha b hb _
      rw [hleaf he,List.mem_singleton] at ha hb
      rw [ha,hb]

end MinorDecomp
