module

public import MinorDecomp.Lean.TangleUnbrAlgoStarInitDefs
import MinorDecomp.Lean.TangleUnbrAlgoStarParents
import MinorDecomp.Lean.TangleUnbrAlgoStarLeaves
import MinorDecomp.Lean.TangleUnbrAlgoStarNodeDLL
import MinorDecomp.Lean.TangleUnbrAlgoStarVertices
import MinorDecomp.Lean.TangleUnbrAlgoStarAdhesions

/-!
# Stored validity of the initial star in Lemma 11.4

The initialized arrays form a supercubic star with the supplied original
hyperedge labels at its leaves. Its unique internal node owns all arena
edges, whose incidence sets are the singleton source boundaries. The stored
adhesion lists use the same vertices mapped to original labels. The proof
assembles the verified initialization's exact array, tree, list, and arena
facts into the shared stored superbranch representation.
-/

public section

namespace MinorDecomp

/-- The completed initial star is a valid stored superbranch decomposition
when its original edge labels enumerate `G.edges` and its vertex map is
injective and bounded on source vertices. The arrays start with the zero
flags and links of a freshly initialized store. -/
theorem ConnChipStarInitIn.result_valid {G : HGraph ℕ ℕ} {x : ConnChipStarInitIn}
    {q : ConnChipStarLoopState} (h : ConnChipStarLoopInv x.prepared q) (hqi : q.i = x.loop.m)
    (hfinal : (x.result q).StructValid) (hS : x.loop.S.StructValid)
    (hlabels : x.edgeLabels.length = x.loop.m) (hcover : x.edgeLabels.toFinset = G.edges)
    (hnd : x.edgeLabels.Nodup) (hsrcE : x.loop.src.toHGraph.edges = Finset.range x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hE : x.loop.m ≤ x.loop.S.hg.capE) (hm : 3 ≤ x.loop.m)
    (hzeroA : x.loop.S.nActive = List.replicate x.loop.S.capN 0)
    (hzeroHN : x.loop.S.hNode = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroP : x.loop.S.hPrev = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroNx : x.loop.S.hNext = List.replicate (2*x.loop.S.capTE) 0)
    (hzeroIL : x.loop.S.nIsLeaf.getD 0 0 = 0) (hzeroPar : x.loop.S.nParEdge.getD 0 0 = 0)
    (hinj : Set.InjOn (fun v => (x.result q).vGlob.getD v 0) x.loop.src.toHGraph.verts)
    (hbound : ∀ v ∈ x.loop.src.toHGraph.verts,
      v < x.vertexLabels.length ∧ (x.result q).vGlob.getD v 0 < (x.result q).capVG) :
    (x.result q).Valid G := by
  have hm1 : 1 ≤ x.loop.m := by wr_omega
  have hcap : (x.result q).capN = x.loop.S.capN := by rw [x.result_eq h]; rfl
  have hflags : ∀ t < (x.result q).capN,
      (x.result q).nActive.getD t 0 = if t ≤ x.loop.m then 1 else 0 := by
    intro t ht
    exact x.result_active h hlabels hzeroA (by rw [← hcap]; exact ht)
  have hact0 : (x.result q).nActive.getD 0 0 = 1 := by
    rw [x.result_active h hlabels hzeroA (by wr_omega)]
    exact ite_eq_left (Nat.zero_le _)
  have hI := x.result_arenaInv h hqi hfinal
  have hsourceBd : ∀ e < x.loop.m, x.loop.src.toHGraph.bd {e} ⊆ x.loop.src.toHGraph.verts := by
    intro e he v hv
    have heG : e ∈ x.loop.src.toHGraph.edges := by rw [hsrcE]; exact Finset.mem_range.mpr he
    exact x.loop.src.toHGraph.inc_subset_verts heG (x.loop.src.toHGraph.bd_singleton_subset e hv)
  have hadhesion := fun e (he : e < x.loop.m) => hI.adhesion_facts he
    (hinj.mono (hsourceBd e he)) (fun v hv => (hbound v (hsourceBd e he hv)).2)
  let c := x.center q h hlabels hN hzeroA
  have hc : c.1 = 0 := rfl
  have htree := x.result_isTree h hS hlabels hN hTE hzeroA hzeroHN
  have hinternal := x.result_internal_iff h hS hlabels hN hTE hzeroA hzeroHN hm
  have hcenterList := x.result_centerHalfEdges h hS hlabels hN hTE hm1 hzeroP hzeroNx
  exact
    { hfinal with
      root_lt := by change 0 < x.loop.m+1; wr_omega
      root_active := hact0
      active_lt := by
        intro t ht ha
        have hb := x.result_active_le h hlabels hzeroA (⟨t,ht,ha⟩ : (x.result q).ActiveNode)
        change t < x.loop.m+1
        change t ≤ x.loop.m at hb
        wr_omega
      active_bin := by
        intro t ht
        rw [hflags t ht]
        by_cases ht' : t ≤ x.loop.m
        · rw [ite_eq_left ht']; exact Or.inr rfl
        · rw [ite_eq_right ht']; exact Or.inl rfl
      te_valid := by
        intro te hte
        obtain ⟨hpos,hle⟩ := (x.result_isActiveTE_iff h hS hlabels hTE).mp hte
        obtain ⟨e,rfl⟩ : ∃ e, te = e+1 := ⟨te-1,by wr_omega⟩
        have he : e < x.loop.m := by wr_omega
        dsimp only
        rw [x.result_centerEndpoint h hzeroHN,x.result_leafEndpoint h hS hlabels hTE he,
          x.result_centerOpp h hS hlabels hTE he,x.result_leafOpp h hS hlabels hTE he,
          x.result_centerEdge h hS hlabels hTE he,x.result_leafEdge h hS hlabels hTE he]
        have hleafact : (x.result q).nActive.getD (e+1) 0 = 1 := by
          rw [x.result_active h hlabels hzeroA (by wr_omega)]
          exact ite_eq_left (by wr_omega)
        exact ⟨by change 0 < x.loop.m+1; wr_omega,hact0,
          by change e+1 < x.loop.m+1; wr_omega,hleafact,by wr_omega,rfl,rfl,rfl,rfl⟩
      node_dll := fun t ht ha => x.result_node_dll h hS hlabels hN hTE hm1 hzeroA hzeroHN hzeroP hzeroNx ht ha
      isTree := htree
      leaf_flag := by
        intro z
        have hb := x.result_active_le h hlabels hzeroA z
        by_cases hz : z.1 = 0
        · have hf : (x.result q).nIsLeaf.getD z.1 0 = 0 := by rw [hz,x.result_centerFlag h hzeroIL]
          rw [hf,x.result_degree_le_one_iff h hS hlabels hN hTE hzeroA hzeroHN hm z]
          exact ⟨by simp [hz],Or.inl rfl⟩
        · obtain ⟨e,he,hze⟩ : ∃ e < x.loop.m, z.1 = e+1 := ⟨z.1-1,by wr_omega,by wr_omega⟩
          have hf : (x.result q).nIsLeaf.getD z.1 0 = 1 := by rw [hze,x.result_leafFlag h hS hlabels hN he]
          rw [hf,x.result_degree_le_one_iff h hS hlabels hN hTE hzeroA hzeroHN hm z]
          exact ⟨by simp [hz],Or.inr rfl⟩
      supercubic := x.result_supercubic h hS hlabels hN hTE hzeroA hzeroHN hm
      leaf_mem := x.result_leaf_mem h hS hlabels hcover hN hTE hzeroA hzeroHN hm
      leaf_inj := x.result_leaf_inj h hS hlabels hnd hN hTE hzeroA hzeroHN hm
      leaf_surj := fun e he => x.result_leaf_surj h hS hlabels hcover hN hTE hzeroA hzeroHN he
      par_root := x.result_centerParent h hzeroPar
      par_nonroot := by
        intro z hz
        change z.1 ≠ 0 at hz
        obtain ⟨hte,ha,he,hb⟩ := x.result_parent_facts h hS hlabels hN hTE hzeroA hzeroHN z hz
        exact ⟨hte,c,ha,he,hb⟩
      adh_sll := by
        intro te hte
        obtain ⟨hpos,hle⟩ := (x.result_isActiveTE_iff h hS hlabels hTE).mp hte
        obtain ⟨e,rfl⟩ : ∃ e, te = e+1 := ⟨te-1,by wr_omega⟩
        obtain ⟨hs,hl,hn,hb,_⟩ := hadhesion e (by wr_omega)
        exact ⟨hs,hl,hn,hb⟩
      arena_edge_of_half := by
        intro z hz a ha
        have hz0 := (hinternal z).mp hz
        rw [hz0,hcenterList,List.mem_map] at ha
        obtain ⟨e,he,rfl⟩ := ha
        have he' := List.mem_range.mp he
        dsimp only
        rw [x.result_centerArenaEdge h hS hlabels hTE he',x.result_arenaOwner h hS hlabels hE he',
          x.result_centerEdge h hS hlabels hTE he',hI.edges,hI.inc e he',
          (hadhesion e he').2.2.2.2]
        exact ⟨Finset.mem_range.mpr he',rfl,rfl⟩
      arena_edges_cover := by
        intro e he
        rw [hI.edges,Finset.mem_range] at he
        refine ⟨c,(hinternal c).mpr hc,?_,?_⟩
        · rw [hc,x.result_arenaOwner h hS hlabels hE he,hcenterList]
          exact List.mem_map.mpr ⟨e,List.mem_range.mpr he,rfl⟩
        · rw [x.result_arenaOwner h hS hlabels hE he,x.result_centerArenaEdge h hS hlabels hTE he]
      arena_verts_lt := fun e he v hv => x.result_arena_verts_lt h hqi hfinal hsrcE hbound he hv
      arena_verts_disj := by
        intro z w hzw hz hw
        exact False.elim (hzw (Subtype.ext (((hinternal z).mp hz).trans ((hinternal w).mp hw).symm)))
      arena_vGlob_inj := by
        intro z hz v hv w hw heq
        have hz0 := (hinternal z).mp hz
        rw [hz0] at hv hw
        exact x.result_centerVertexMap_inj h hqi hfinal hS hlabels hN hTE hm1 hzeroP hzeroNx hsrcE hinj hv hw heq
      node_size_eq := by
        intro z hz
        rw [(hinternal z).mp hz]
        exact x.result_node_size_center h hqi hfinal hS hlabels hN hTE hm1 hzeroP hzeroNx }

end MinorDecomp
